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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
+ 1 3
= 108 13
imp 109 9
all 110
imp 111 9
v n9
= 24 113
imp 114 9
all 115
imp 116 9
imp 117 69
all 118
all 119
+ 75 3
s 49
* 122 5
s 123
= 121 124
imp 125 9
all 126
imp 127 9
* 3 124
+ 129 39
= 13 130
imp 131 9
all 132
imp 133 9
imp 134 9
imp 128 135
imp 136 9
imp 137 9
imp 120 138
imp 139 9
imp 140 9
imp 22 141
imp 142 9
imp 143 9
all 144
imp 145 9
imp 146 9
all 147
imp 148 9
* 5 122
s 150
+ 151 3
= 152 55
imp 153 9
all 154
imp 155 9
+ 60 150
= 39 157
imp 158 9
all 159
imp 160 9
imp 161 9
imp 156 162
imp 163 9
imp 48 164
imp 117 165
all 166
all 167
= 74 124
imp 169 9
all 170
imp 171 9
+ 129 32
= 13 173
imp 174 9
all 175
imp 176 9
imp 177 9
imp 172 178
imp 179 9
imp 180 9
imp 168 181
imp 182 9
imp 183 9
imp 22 184
imp 185 9
imp 186 9
all 187
imp 188 9
imp 189 9
all 190
imp 191 9
+ 13 3
= 193 39
imp 194 9
all 195
imp 196 9
= 121 5
imp 198 9
all 199
imp 200 9
imp 201 9
imp 197 202
imp 203 9
imp 204 9
imp 192 205
imp 206 9
imp 207 9
imp 149 208
imp 209 9
imp 210 9
all 211
imp 212 9
imp 213 9
all 214
imp 215 9
imp 216 9
all 217
imp 218 9
imp 112 219
all 220
all 221
v n10
= 121 223
imp 224 9
all 225
imp 226 9
= 74 113
imp 228 9
all 229
imp 230 9
* 39 113
+ 232 32
s 233
v n13
* 234 235
s 236
= 24 237
imp 238 9
all 239
imp 240 9
v n14
* 3 237
+ 243 13
= 242 244
imp 245 9
all 246
imp 247 9
imp 248 9
imp 241 249
imp 250 9
v n11
* 234 252
s 253
= 31 254
imp 255 9
all 256
imp 257 9
v n12
* 3 254
+ 260 5
= 259 261
imp 262 9
all 263
imp 264 9
imp 265 9
imp 258 266
imp 267 9
+ 13 5
+ 269 3
v n8
= 270 271
imp 272 9
all 273
imp 274 9
* 5 3
= 276 0
imp 277 9
imp 275 278
imp 279 9
imp 268 280
imp 251 281
imp 231 282
imp 227 283
all 284
all 285
all 286
all 287
imp 168 138
imp 289 9
imp 290 9
imp 22 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 296 9
all 297
imp 298 9
= 24 223
imp 300 9
all 301
imp 302 9
* 113 271
* 304 49
s 305
* 5 306
s 307
+ 308 3
= 309 55
imp 310 9
all 311
imp 312 9
+ 60 307
= 39 314
imp 315 9
all 316
imp 317 9
imp 318 9
imp 313 319
imp 320 9
imp 48 321
imp 303 322
all 323
all 324
s 271
* 326 5
s 327
= 74 328
imp 329 9
all 330
imp 331 9
* 3 328
+ 333 32
= 13 334
imp 335 9
all 336
imp 337 9
imp 338 9
imp 332 339
imp 340 9
imp 341 9
imp 325 342
imp 343 9
imp 344 9
imp 22 345
imp 346 9
imp 347 9
all 348
imp 349 9
imp 350 9
all 351
imp 352 9
= 31 13
imp 354 9
all 355
imp 356 9
= 24 252
imp 358 9
all 359
imp 360 9
v n5
* 23 362
s 363
= 31 364
imp 365 9
all 366
imp 367 9
* 3 364
+ 369 5
= 25 370
imp 371 9
all 372
imp 373 9
imp 374 9
imp 368 375
imp 376 9
s 113
= 31 378
imp 379 9
all 380
imp 381 9
imp 377 382
imp 361 383
all 384
all 385
imp 48 382
imp 361 387
all 388
all 389
= 74 259
imp 391 9
all 392
imp 393 9
* 73 25
s 395
= 24 396
imp 397 9
all 398
imp 399 9
* 3 396
+ 401 13
= 49 402
imp 403 9
all 404
imp 405 9
imp 406 9
imp 400 407
imp 408 9
* 73 39
s 410
= 31 411
imp 412 9
all 413
imp 414 9
* 3 411
+ 416 5
= 362 417
imp 418 9
all 419
imp 420 9
imp 421 9
imp 415 422
imp 423 9
= 5 3
imp 425 9
imp 426 9
imp 424 427
imp 428 9
imp 429 9
imp 409 430
imp 431 9
imp 432 9
imp 394 433
imp 434 9
imp 435 9
all 436
imp 437 9
imp 438 9
all 439
imp 440 9
imp 441 9
all 442
imp 443 9
= 31 252
imp 445 9
all 446
imp 447 9
= 108 7
imp 449 9
all 450
imp 451 9
+ 14 0
= 13 453
imp 454 9
all 455
imp 456 9
imp 457 9
imp 452 458
imp 459 9
s 235
* 461 5
s 462
= 74 463
imp 464 9
all 465
imp 466 9
* 3 463
+ 468 32
= 13 469
imp 470 9
all 471
imp 472 9
imp 473 9
imp 467 474
imp 475 9
= 31 242
imp 477 9
all 478
imp 479 9
= 24 411
imp 481 9
all 482
imp 483 9
+ 416 13
= 362 485
imp 486 9
all 487
imp 488 9
imp 489 9
imp 484 490
imp 491 9
v n20
* 252 493
+ 494 49
s 495
v n24
* 496 497
s 498
= 121 499
imp 500 9
all 501
imp 502 9
v n25
* 3 499
+ 505 39
= 504 506
imp 507 9
all 508
imp 509 9
imp 510 9
imp 503 511
imp 512 9
v n22
* 496 514
s 515
= 74 516
imp 517 9
all 518
imp 519 9
v n23
* 3 516
+ 522 32
= 521 523
imp 524 9
all 525
imp 526 9
imp 527 9
imp 520 528
imp 529 9
* 122 242
s 531
= 24 532
imp 533 9
all 534
imp 535 9
v n15
* 3 532
+ 538 13
= 537 539
imp 540 9
all 541
imp 542 9
imp 543 9
imp 536 544
imp 545 9
v n18
= 193 547
imp 548 9
all 549
imp 550 9
+ 5 3
v n17
= 552 553
imp 551 554
+ 547 3
= 556 13
imp 557 9
all 558
imp 559 9
= 3 0
imp 560 561
imp 562 9
imp 555 563
imp 564 9
* 32 5
* 13 3
+ 566 567
= 39 568
imp 569 9
imp 565 570
imp 571 9
imp 572 9
imp 546 573
imp 574 9
imp 575 9
imp 530 576
imp 577 9
imp 578 9
imp 513 579
imp 580 9
imp 581 9
all 582
imp 583 9
imp 584 9
all 585
imp 586 9
imp 587 9
all 588
imp 589 9
imp 590 9
all 591
imp 592 9
s 269
+ 594 3
s 73
* 596 39
s 597
= 595 598
imp 599 9
all 600
imp 601 9
* 3 598
+ 603 269
= 362 604
imp 605 9
all 606
imp 607 9
imp 608 9
imp 602 609
imp 610 9
imp 611 9
imp 593 612
imp 613 9
imp 614 9
imp 492 615
imp 616 9
imp 617 9
all 618
imp 619 9
imp 620 9
all 621
imp 622 9
imp 480 623
all 624
imp 625 9
imp 476 626
imp 627 9
imp 628 9
imp 460 629
imp 630 9
imp 631 9
all 632
imp 633 9
imp 634 9
all 635
imp 636 9
* 122 259
s 638
= 24 639
imp 640 9
all 641
imp 642 9
* 3 639
+ 644 13
= 235 645
imp 646 9
all 647
imp 648 9
imp 649 9
imp 643 650
imp 651 9
imp 652 573
imp 653 9
imp 654 9
imp 530 655
imp 656 9
imp 657 9
imp 513 658
imp 659 9
imp 660 9
all 661
imp 662 9
imp 663 9
all 664
imp 665 9
imp 666 9
all 667
imp 668 9
imp 669 9
all 670
imp 671 9
imp 672 612
imp 673 9
imp 674 9
imp 492 675
imp 676 9
imp 677 9
all 678
imp 679 9
imp 680 9
all 681
imp 682 9
imp 480 683
all 684
imp 685 9
imp 476 686
imp 687 9
imp 688 9
imp 460 689
imp 690 9
imp 691 9
all 692
imp 693 9
imp 694 9
all 695
imp 696 9
imp 697 9
imp 637 698
imp 699 9
imp 700 9
all 701
imp 702 9
imp 448 703
all 704
imp 705 9
imp 444 706
imp 707 9
imp 708 9
imp 390 709
imp 710 9
imp 711 9
imp 386 712
imp 713 9
imp 714 9
all 715
imp 716 9
imp 717 9
all 718
imp 719 9
imp 720 9
all 721
imp 722 9
imp 723 9
all 724
imp 725 9
imp 357 726
imp 353 727
imp 299 728
imp 288 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
all 739
= 108 223
imp 741 9
all 742
imp 743 9
+ 49 362
= 745 25
= 24 259
imp 747 9
all 748
imp 749 9
* 5 242
s 751
+ 752 3
= 753 55
imp 754 9
all 755
imp 756 9
+ 60 751
= 39 758
imp 759 9
all 760
imp 761 9
imp 762 9
imp 757 763
imp 764 9
imp 48 765
imp 750 766
all 767
all 768
+ 122 3
s 223
* 771 5
s 772
= 770 773
imp 774 9
all 775
imp 776 9
* 3 773
+ 778 49
= 13 779
imp 780 9
all 781
imp 782 9
imp 783 9
imp 777 784
imp 785 9
imp 786 9
imp 769 787
imp 788 9
imp 789 9
imp 22 790
imp 791 9
imp 792 9
all 793
imp 794 9
imp 795 9
all 796
imp 797 9
* 5 461
s 799
+ 800 3
= 801 55
imp 802 9
all 803
imp 804 9
+ 60 799
= 39 806
imp 807 9
all 808
imp 809 9
imp 810 9
imp 805 811
imp 812 9
imp 48 813
imp 750 814
all 815
all 816
s 25
+ 818 3
= 819 773
imp 820 9
all 821
imp 822 9
+ 778 25
= 13 824
imp 825 9
all 826
imp 827 9
imp 828 9
imp 823 829
imp 830 9
imp 831 9
imp 817 832
imp 833 9
imp 834 9
imp 22 835
imp 836 9
imp 837 9
all 838
imp 839 9
imp 840 9
all 841
imp 842 9
imp 303 814
all 844
all 845
s 362
+ 847 3
= 848 328
imp 849 9
all 850
imp 851 9
+ 333 362
= 13 853
imp 854 9
all 855
imp 856 9
imp 857 9
imp 852 858
imp 859 9
imp 860 9
imp 846 861
imp 862 9
imp 863 9
imp 22 864
imp 865 9
imp 866 9
all 867
imp 868 9
imp 869 9
all 870
imp 871 9
* 242 235
s 873
* 5 874
s 875
+ 876 3
= 877 55
imp 878 9
all 879
imp 880 9
+ 60 875
= 39 882
imp 883 9
all 884
imp 885 9
imp 886 9
imp 881 887
imp 888 9
imp 48 889
imp 750 890
all 891
all 892
= 121 773
imp 894 9
all 895
imp 896 9
+ 778 39
= 13 898
imp 899 9
all 900
imp 901 9
imp 902 9
imp 897 903
imp 904 9
imp 905 9
imp 893 906
imp 907 9
imp 908 9
imp 22 909
imp 910 9
imp 911 9
all 912
imp 913 9
imp 914 9
all 915
imp 916 9
imp 361 814
all 918
all 919
* 378 5
s 921
= 74 922
imp 923 9
all 924
imp 925 9
* 3 922
+ 927 32
= 13 928
imp 929 9
all 930
imp 931 9
imp 932 9
imp 926 933
imp 934 9
imp 935 9
imp 920 936
imp 937 9
imp 938 9
imp 22 939
imp 940 9
imp 941 9
all 942
imp 943 9
imp 944 9
all 945
imp 946 9
= 848 32
imp 948 9
all 949
imp 950 9
= 24 5
imp 952 9
all 953
imp 954 9
imp 951 955
imp 947 956
imp 917 957
imp 872 958
imp 843 959
imp 798 960
imp 746 961
imp 744 962
all 963
all 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
= 108 32
imp 974 9
all 975
imp 976 9
= 74 13
imp 978 9
all 979
imp 980 9
= 108 5
imp 982 9
all 983
imp 984 9
= 121 49
imp 986 9
all 987
imp 988 9
= 74 25
imp 990 9
all 991
imp 992 9
* 39 25
+ 994 32
s 995
* 996 223
s 997
= 24 998
imp 999 9
all 1000
imp 1001 9
* 3 998
+ 1003 13
= 252 1004
imp 1005 9
all 1006
imp 1007 9
imp 1008 9
imp 1002 1009
imp 1010 9
* 996 271
s 1012
= 31 1013
imp 1014 9
all 1015
imp 1016 9
* 3 1013
+ 1018 5
= 113 1019
imp 1020 9
all 1021
imp 1022 9
imp 1023 9
imp 1017 1024
imp 1025 9
= 270 362
imp 1027 9
all 1028
imp 1029 9
imp 1030 278
imp 1031 9
imp 1026 1032
imp 1011 1033
imp 993 1034
imp 989 1035
all 1036
all 1037
all 1038
all 1039
+ 362 13
= 1041 39
* 5 304
s 1043
+ 1044 3
= 1045 55
imp 1046 9
all 1047
imp 1048 9
+ 60 1043
= 39 1050
imp 1051 9
all 1052
imp 1053 9
imp 1054 9
imp 1049 1055
imp 1056 9
imp 48 1057
imp 303 1058
all 1059
all 1060
= 121 328
imp 1062 9
all 1063
imp 1064 9
+ 333 39
= 13 1066
imp 1067 9
all 1068
imp 1069 9
imp 1070 9
imp 1065 1071
imp 1072 9
imp 1073 9
imp 1061 1074
imp 1075 9
imp 1076 9
imp 22 1077
imp 1078 9
imp 1079 9
all 1080
imp 1081 9
imp 1082 9
all 1083
imp 1084 9
= 31 122
imp 1086 9
all 1087
imp 1088 9
imp 377 1089
imp 361 1090
all 1091
all 1092
imp 48 1089
imp 361 1094
all 1095
all 1096
v n16
= 193 1098
imp 1099 9
all 1100
imp 1101 9
= 552 537
imp 1102 1103
+ 1098 3
= 1105 13
imp 1106 9
all 1107
imp 1108 9
imp 1109 561
imp 1110 9
imp 1104 1111
imp 1112 9
imp 1113 570
imp 1114 9
imp 1115 9
imp 546 1116
imp 1117 9
imp 1118 9
imp 530 1119
imp 1120 9
imp 1121 9
imp 513 1122
imp 1123 9
imp 1124 9
all 1125
imp 1126 9
imp 1127 9
all 1128
imp 1129 9
imp 1130 9
all 1131
imp 1132 9
imp 1133 9
all 1134
imp 1135 9
imp 1136 612
imp 1137 9
imp 1138 9
imp 492 1139
imp 1140 9
imp 1141 9
all 1142
imp 1143 9
imp 1144 9
all 1145
imp 1146 9
imp 480 1147
all 1148
imp 1149 9
imp 476 1150
imp 1151 9
imp 1152 9
imp 460 1153
imp 1154 9
imp 1155 9
all 1156
imp 1157 9
imp 1158 9
all 1159
imp 1160 9
imp 652 1116
imp 1162 9
imp 1163 9
imp 530 1164
imp 1165 9
imp 1166 9
imp 513 1167
imp 1168 9
imp 1169 9
all 1170
imp 1171 9
imp 1172 9
all 1173
imp 1174 9
imp 1175 9
all 1176
imp 1177 9
imp 1178 9
all 1179
imp 1180 9
imp 1181 612
imp 1182 9
imp 1183 9
imp 492 1184
imp 1185 9
imp 1186 9
all 1187
imp 1188 9
imp 1189 9
all 1190
imp 1191 9
imp 480 1192
all 1193
imp 1194 9
imp 476 1195
imp 1196 9
imp 1197 9
imp 460 1198
imp 1199 9
imp 1200 9
all 1201
imp 1202 9
imp 1203 9
all 1204
imp 1205 9
imp 1206 9
imp 1161 1207
imp 1208 9
imp 1209 9
all 1210
imp 1211 9
imp 448 1212
all 1213
imp 1214 9
imp 444 1215
imp 1216 9
imp 1217 9
imp 1097 1218
imp 1219 9
imp 1220 9
imp 1093 1221
imp 1222 9
imp 1223 9
all 1224
imp 1225 9
imp 1226 9
all 1227
imp 1228 9
imp 1229 9
all 1230
imp 1231 9
imp 1232 9
all 1233
imp 1234 9
imp 1235 9
imp 216 1236
imp 1237 9
imp 1238 9
imp 1085 1239
imp 1240 9
imp 1241 9
imp 1042 1242
imp 1243 9
imp 1244 9
imp 977 1245
imp 1246 9
imp 1247 9
all 1248
imp 1249 9
imp 1250 9
all 1251
imp 1252 9
imp 1253 9
all 1254
imp 1255 9
imp 1040 1256
imp 985 1257
imp 981 1258
imp 977 1259
all 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
imp 973 1267
imp 740 1268
imp 222 1269
imp 107 1270"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 2 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 8 6
imp 73 68
all 74
imp 75 68
all 76
= 5 1
= 25 5
imp 79 68
all 80
imp 81 68
imp 78 82
all 83
all 84
v n3
+ 86 1
= 87 17
imp 88 68
all 89
imp 90 68
= 87 5
imp 92 68
all 93
imp 94 68
imp 82 95
imp 91 96
all 97
all 98
all 99
v n4
+ 101 1
= 102 86
imp 103 68
all 104
imp 105 68
* 101 17
+ 107 1
* 86 5
= 108 109
imp 110 68
all 111
imp 112 68
imp 82 113
imp 106 114
all 115
all 116
all 117
all 118
s 17
+ 120 1
= 121 6
imp 122 68
all 123
imp 124 68
imp 82 125
all 126
all 127
+ 39 1
= 129 6
imp 130 68
all 131
imp 132 68
all 133
s 39
+ 135 1
* 39 5
s 137
= 136 138
imp 139 68
all 140
imp 141 68
* 1 138
+ 143 39
= 17 144
imp 145 68
all 146
imp 147 68
imp 148 68
imp 142 149
imp 150 68
v n6
= 121 152
imp 153 68
all 154
imp 155 68
* 120 86
s 157
= 7 158
imp 159 68
all 160
imp 161 68
* 1 158
+ 163 5
= 101 164
imp 165 68
all 166
imp 167 68
imp 168 68
imp 162 169
imp 170 68
v n7
* 5 172
s 173
+ 174 1
s 120
* 176 86
s 177
= 175 178
imp 179 68
all 180
imp 181 68
* 1 178
+ 183 173
= 101 184
imp 185 68
all 186
imp 187 68
imp 188 68
imp 182 189
imp 190 68
imp 171 191
imp 156 192
all 193
all 194
s 86
+ 196 1
s 101
* 198 5
s 199
= 197 200
imp 201 68
all 202
imp 203 68
* 1 200
+ 205 86
= 17 206
imp 207 68
all 208
imp 209 68
imp 210 68
imp 204 211
imp 212 68
imp 213 68
imp 195 214
imp 215 68
imp 216 68
imp 151 217
imp 218 68
imp 219 68
all 220
imp 221 68
imp 222 68
all 223
imp 224 68
imp 225 68
all 226
imp 227 68
all 228
all 229
imp 230 229
all 231
= 129 17
imp 233 68
all 234
imp 235 68
v n9
= 121 237
imp 238 68
all 239
imp 240 68
imp 241 192
all 242
all 243
+ 198 1
s 172
* 246 5
s 247
= 245 248
imp 249 68
all 250
imp 251 68
* 1 248
+ 253 101
= 17 254
imp 255 68
all 256
imp 257 68
imp 258 68
imp 252 259
imp 260 68
imp 261 68
imp 244 262
imp 263 68
imp 264 68
imp 151 265
imp 266 68
imp 267 68
all 268
imp 269 68
imp 270 68
all 271
imp 272 68
* 5 246
s 274
+ 275 1
= 276 178
imp 277 68
all 278
imp 279 68
+ 183 274
= 101 281
imp 282 68
all 283
imp 284 68
imp 285 68
imp 280 286
imp 287 68
imp 171 288
imp 241 289
all 290
all 291
= 197 248
imp 293 68
all 294
imp 295 68
+ 253 86
= 17 297
imp 298 68
all 299
imp 300 68
imp 301 68
imp 296 302
imp 303 68
imp 304 68
imp 292 305
imp 306 68
imp 307 68
imp 151 308
imp 309 68
imp 310 68
all 311
imp 312 68
imp 313 68
all 314
imp 315 68
= 25 101
imp 317 68
all 318
imp 319 68
= 245 5
imp 321 68
all 322
imp 323 68
imp 324 68
imp 320 325
imp 326 68
imp 327 68
imp 316 328
imp 329 68
imp 330 68
imp 273 331
imp 332 68
imp 333 68
all 334
imp 335 68
imp 336 68
all 337
imp 338 68
imp 339 68
all 340
imp 341 68
imp 236 342
all 343
all 344
imp 345 343
all 346
all 347
v n10
= 245 349
imp 350 68
all 351
imp 352 68
= 197 237
imp 354 68
all 355
imp 356 68
* 101 237
+ 358 86
s 359
v n13
* 360 361
s 362
= 121 363
imp 364 68
all 365
imp 366 68
v n14
* 1 363
+ 369 17
= 368 370
imp 371 68
all 372
imp 373 68
imp 374 68
imp 367 375
imp 376 68
v n11
* 360 378
s 379
= 7 380
imp 381 68
all 382
imp 383 68
v n12
* 1 380
+ 386 5
= 385 387
imp 388 68
all 389
imp 390 68
imp 391 68
imp 384 392
imp 393 68
v n8
= 19 395
imp 396 68
all 397
imp 398 68
= 44 0
imp 400 68
imp 399 401
imp 402 68
imp 394 403
imp 377 404
imp 357 405
imp 353 406
all 407
all 408
all 409
all 410
imp 292 262
imp 412 68
imp 413 68
imp 151 414
imp 415 68
imp 416 68
all 417
imp 418 68
imp 419 68
all 420
imp 421 68
= 121 349
imp 423 68
all 424
imp 425 68
* 237 395
* 427 172
s 428
* 5 429
s 430
+ 431 1
= 432 178
imp 433 68
all 434
imp 435 68
+ 183 430
= 101 437
imp 438 68
all 439
imp 440 68
imp 441 68
imp 436 442
imp 443 68
imp 171 444
imp 426 445
all 446
all 447
s 395
* 449 5
s 450
= 197 451
imp 452 68
all 453
imp 454 68
* 1 451
+ 456 86
= 17 457
imp 458 68
all 459
imp 460 68
imp 461 68
imp 455 462
imp 463 68
imp 464 68
imp 448 465
imp 466 68
imp 467 68
imp 151 468
imp 469 68
imp 470 68
all 471
imp 472 68
imp 473 68
all 474
imp 475 68
= 7 17
imp 477 68
all 478
imp 479 68
= 121 378
imp 481 68
all 482
imp 483 68
v n5
* 120 485
s 486
= 7 487
imp 488 68
all 489
imp 490 68
* 1 487
+ 492 5
= 152 493
imp 494 68
all 495
imp 496 68
imp 497 68
imp 491 498
imp 499 68
s 237
= 7 501
imp 502 68
all 503
imp 504 68
imp 500 505
imp 484 506
all 507
all 508
imp 171 505
imp 484 510
all 511
all 512
= 197 385
imp 514 68
all 515
imp 516 68
* 196 152
s 518
= 121 519
imp 520 68
all 521
imp 522 68
* 1 519
+ 524 17
= 172 525
imp 526 68
all 527
imp 528 68
imp 529 68
imp 523 530
imp 531 68
* 196 101
s 533
= 7 534
imp 535 68
all 536
imp 537 68
* 1 534
+ 539 5
= 485 540
imp 541 68
all 542
imp 543 68
imp 544 68
imp 538 545
imp 546 68
imp 78 68
imp 548 68
imp 547 549
imp 550 68
imp 551 68
imp 532 552
imp 553 68
imp 554 68
imp 517 555
imp 556 68
imp 557 68
all 558
imp 559 68
imp 560 68
all 561
imp 562 68
imp 563 68
all 564
imp 565 68
= 7 378
imp 567 68
all 568
imp 569 68
= 129 138
imp 571 68
all 572
imp 573 68
+ 143 0
= 17 575
imp 576 68
all 577
imp 578 68
imp 579 68
imp 574 580
imp 581 68
s 361
* 583 5
s 584
= 197 585
imp 586 68
all 587
imp 588 68
* 1 585
+ 590 86
= 17 591
imp 592 68
all 593
imp 594 68
imp 595 68
imp 589 596
imp 597 68
= 7 368
imp 599 68
all 600
imp 601 68
= 121 534
imp 603 68
all 604
imp 605 68
+ 539 17
= 485 607
imp 608 68
all 609
imp 610 68
imp 611 68
imp 606 612
imp 613 68
v n20
* 378 615
+ 616 172
s 617
v n24
* 618 619
s 620
= 245 621
imp 622 68
all 623
imp 624 68
v n25
* 1 621
+ 627 101
= 626 628
imp 629 68
all 630
imp 631 68
imp 632 68
imp 625 633
imp 634 68
v n22
* 618 636
s 637
= 197 638
imp 639 68
all 640
imp 641 68
v n23
* 1 638
+ 644 86
= 643 645
imp 646 68
all 647
imp 648 68
imp 649 68
imp 642 650
imp 651 68
* 246 368
s 653
= 121 654
imp 655 68
all 656
imp 657 68
v n15
* 1 654
+ 660 17
= 659 661
imp 662 68
all 663
imp 664 68
imp 665 68
imp 658 666
imp 667 68
v n18
= 25 669
imp 670 68
all 671
imp 672 68
v n17
= 8 674
imp 673 675
+ 669 1
= 677 17
imp 678 68
all 679
imp 680 68
= 1 0
imp 681 682
imp 683 68
imp 676 684
imp 685 68
+ 109 55
= 101 687
imp 688 68
imp 686 689
imp 690 68
imp 691 68
imp 668 692
imp 693 68
imp 694 68
imp 652 695
imp 696 68
imp 697 68
imp 635 698
imp 699 68
imp 700 68
all 701
imp 702 68
imp 703 68
all 704
imp 705 68
imp 706 68
all 707
imp 708 68
imp 709 68
all 710
imp 711 68
s 18
+ 713 1
s 196
* 715 101
s 716
= 714 717
imp 718 68
all 719
imp 720 68
* 1 717
+ 722 18
= 485 723
imp 724 68
all 725
imp 726 68
imp 727 68
imp 721 728
imp 729 68
imp 730 68
imp 712 731
imp 732 68
imp 733 68
imp 614 734
imp 735 68
imp 736 68
all 737
imp 738 68
imp 739 68
all 740
imp 741 68
imp 602 742
all 743
imp 744 68
imp 598 745
imp 746 68
imp 747 68
imp 582 748
imp 749 68
imp 750 68
all 751
imp 752 68
imp 753 68
all 754
imp 755 68
* 246 385
s 757
= 121 758
imp 759 68
all 760
imp 761 68
* 1 758
+ 763 17
= 361 764
imp 765 68
all 766
imp 767 68
imp 768 68
imp 762 769
imp 770 68
imp 771 692
imp 772 68
imp 773 68
imp 652 774
imp 775 68
imp 776 68
imp 635 777
imp 778 68
imp 779 68
all 780
imp 781 68
imp 782 68
all 783
imp 784 68
imp 785 68
all 786
imp 787 68
imp 788 68
all 789
imp 790 68
imp 791 731
imp 792 68
imp 793 68
imp 614 794
imp 795 68
imp 796 68
all 797
imp 798 68
imp 799 68
all 800
imp 801 68
imp 602 802
all 803
imp 804 68
imp 598 805
imp 806 68
imp 807 68
imp 582 808
imp 809 68
imp 810 68
all 811
imp 812 68
imp 813 68
all 814
imp 815 68
imp 816 68
imp 756 817
imp 818 68
imp 819 68
all 820
imp 821 68
imp 570 822
all 823
imp 824 68
imp 566 825
imp 826 68
imp 827 68
imp 513 828
imp 829 68
imp 830 68
imp 509 831
imp 832 68
imp 833 68
all 834
imp 835 68
imp 836 68
all 837
imp 838 68
imp 839 68
all 840
imp 841 68
imp 842 68
all 843
imp 844 68
imp 480 845
imp 476 846
imp 422 847
imp 411 848
all 849
all 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
all 858
imp 859 849
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
all 869
= 129 349
imp 871 68
all 872
imp 873 68
+ 172 485
= 875 152
= 121 385
imp 877 68
all 878
imp 879 68
* 5 368
s 881
+ 882 1
= 883 178
imp 884 68
all 885
imp 886 68
+ 183 881
= 101 888
imp 889 68
all 890
imp 891 68
imp 892 68
imp 887 893
imp 894 68
imp 171 895
imp 880 896
all 897
all 898
+ 246 1
s 349
* 901 5
s 902
= 900 903
imp 904 68
all 905
imp 906 68
* 1 903
+ 908 172
= 17 909
imp 910 68
all 911
imp 912 68
imp 913 68
imp 907 914
imp 915 68
imp 916 68
imp 899 917
imp 918 68
imp 919 68
imp 151 920
imp 921 68
imp 922 68
all 923
imp 924 68
imp 925 68
all 926
imp 927 68
* 5 583
s 929
+ 930 1
= 931 178
imp 932 68
all 933
imp 934 68
+ 183 929
= 101 936
imp 937 68
all 938
imp 939 68
imp 940 68
imp 935 941
imp 942 68
imp 171 943
imp 880 944
all 945
all 946
s 152
+ 948 1
= 949 903
imp 950 68
all 951
imp 952 68
+ 908 152
= 17 954
imp 955 68
all 956
imp 957 68
imp 958 68
imp 953 959
imp 960 68
imp 961 68
imp 947 962
imp 963 68
imp 964 68
imp 151 965
imp 966 68
imp 967 68
all 968
imp 969 68
imp 970 68
all 971
imp 972 68
imp 426 944
all 974
all 975
s 485
+ 977 1
= 978 451
imp 979 68
all 980
imp 981 68
+ 456 485
= 17 983
imp 984 68
all 985
imp 986 68
imp 987 68
imp 982 988
imp 989 68
imp 990 68
imp 976 991
imp 992 68
imp 993 68
imp 151 994
imp 995 68
imp 996 68
all 997
imp 998 68
imp 999 68
all 1000
imp 1001 68
* 368 361
s 1003
* 5 1004
s 1005
+ 1006 1
= 1007 178
imp 1008 68
all 1009
imp 1010 68
+ 183 1005
= 101 1012
imp 1013 68
all 1014
imp 1015 68
imp 1016 68
imp 1011 1017
imp 1018 68
imp 171 1019
imp 880 1020
all 1021
all 1022
= 245 903
imp 1024 68
all 1025
imp 1026 68
+ 908 101
= 17 1028
imp 1029 68
all 1030
imp 1031 68
imp 1032 68
imp 1027 1033
imp 1034 68
imp 1035 68
imp 1023 1036
imp 1037 68
imp 1038 68
imp 151 1039
imp 1040 68
imp 1041 68
all 1042
imp 1043 68
imp 1044 68
all 1045
imp 1046 68
imp 484 944
all 1048
all 1049
* 501 5
s 1051
= 197 1052
imp 1053 68
all 1054
imp 1055 68
* 1 1052
+ 1057 86
= 17 1058
imp 1059 68
all 1060
imp 1061 68
imp 1062 68
imp 1056 1063
imp 1064 68
imp 1065 68
imp 1050 1066
imp 1067 68
imp 1068 68
imp 151 1069
imp 1070 68
imp 1071 68
all 1072
imp 1073 68
imp 1074 68
all 1075
imp 1076 68
= 978 86
imp 1078 68
all 1079
imp 1080 68
= 121 5
imp 1082 68
all 1083
imp 1084 68
imp 1081 1085
imp 1077 1086
imp 1047 1087
imp 1002 1088
imp 973 1089
imp 928 1090
imp 876 1091
imp 874 1092
all 1093
all 1094
all 1095
all 1096
all 1097
all 1098
all 1099
all 1100
all 1101
all 1102
imp 1103 1093
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
= 129 86
imp 1115 68
all 1116
imp 1117 68
= 197 17
imp 1119 68
all 1120
imp 1121 68
= 129 5
imp 1123 68
all 1124
imp 1125 68
= 245 172
imp 1127 68
all 1128
imp 1129 68
= 197 152
imp 1131 68
all 1132
imp 1133 68
* 101 152
+ 1135 86
s 1136
* 1137 349
s 1138
= 121 1139
imp 1140 68
all 1141
imp 1142 68
* 1 1139
+ 1144 17
= 378 1145
imp 1146 68
all 1147
imp 1148 68
imp 1149 68
imp 1143 1150
imp 1151 68
* 1137 395
s 1153
= 7 1154
imp 1155 68
all 1156
imp 1157 68
* 1 1154
+ 1159 5
= 237 1160
imp 1161 68
all 1162
imp 1163 68
imp 1164 68
imp 1158 1165
imp 1166 68
= 19 485
imp 1168 68
all 1169
imp 1170 68
imp 1171 401
imp 1172 68
imp 1167 1173
imp 1152 1174
imp 1134 1175
imp 1130 1176
all 1177
all 1178
all 1179
all 1180
+ 485 17
= 1182 101
* 5 427
s 1184
+ 1185 1
= 1186 178
imp 1187 68
all 1188
imp 1189 68
+ 183 1184
= 101 1191
imp 1192 68
all 1193
imp 1194 68
imp 1195 68
imp 1190 1196
imp 1197 68
imp 171 1198
imp 426 1199
all 1200
all 1201
= 245 451
imp 1203 68
all 1204
imp 1205 68
+ 456 101
= 17 1207
imp 1208 68
all 1209
imp 1210 68
imp 1211 68
imp 1206 1212
imp 1213 68
imp 1214 68
imp 1202 1215
imp 1216 68
imp 1217 68
imp 151 1218
imp 1219 68
imp 1220 68
all 1221
imp 1222 68
imp 1223 68
all 1224
imp 1225 68
= 7 246
imp 1227 68
all 1228
imp 1229 68
imp 500 1230
imp 484 1231
all 1232
all 1233
imp 171 1230
imp 484 1235
all 1236
all 1237
v n16
= 25 1239
imp 1240 68
all 1241
imp 1242 68
= 8 659
imp 1243 1244
+ 1239 1
= 1246 17
imp 1247 68
all 1248
imp 1249 68
imp 1250 682
imp 1251 68
imp 1245 1252
imp 1253 68
imp 1254 689
imp 1255 68
imp 1256 68
imp 668 1257
imp 1258 68
imp 1259 68
imp 652 1260
imp 1261 68
imp 1262 68
imp 635 1263
imp 1264 68
imp 1265 68
all 1266
imp 1267 68
imp 1268 68
all 1269
imp 1270 68
imp 1271 68
all 1272
imp 1273 68
imp 1274 68
all 1275
imp 1276 68
imp 1277 731
imp 1278 68
imp 1279 68
imp 614 1280
imp 1281 68
imp 1282 68
all 1283
imp 1284 68
imp 1285 68
all 1286
imp 1287 68
imp 602 1288
all 1289
imp 1290 68
imp 598 1291
imp 1292 68
imp 1293 68
imp 582 1294
imp 1295 68
imp 1296 68
all 1297
imp 1298 68
imp 1299 68
all 1300
imp 1301 68
imp 771 1257
imp 1303 68
imp 1304 68
imp 652 1305
imp 1306 68
imp 1307 68
imp 635 1308
imp 1309 68
imp 1310 68
all 1311
imp 1312 68
imp 1313 68
all 1314
imp 1315 68
imp 1316 68
all 1317
imp 1318 68
imp 1319 68
all 1320
imp 1321 68
imp 1322 731
imp 1323 68
imp 1324 68
imp 614 1325
imp 1326 68
imp 1327 68
all 1328
imp 1329 68
imp 1330 68
all 1331
imp 1332 68
imp 602 1333
all 1334
imp 1335 68
imp 598 1336
imp 1337 68
imp 1338 68
imp 582 1339
imp 1340 68
imp 1341 68
all 1342
imp 1343 68
imp 1344 68
all 1345
imp 1346 68
imp 1347 68
imp 1302 1348
imp 1349 68
imp 1350 68
all 1351
imp 1352 68
imp 570 1353
all 1354
imp 1355 68
imp 566 1356
imp 1357 68
imp 1358 68
imp 1238 1359
imp 1360 68
imp 1361 68
imp 1234 1362
imp 1363 68
imp 1364 68
all 1365
imp 1366 68
imp 1367 68
all 1368
imp 1369 68
imp 1370 68
all 1371
imp 1372 68
imp 1373 68
all 1374
imp 1375 68
imp 1376 68
imp 339 1377
imp 1378 68
imp 1379 68
imp 1226 1380
imp 1381 68
imp 1382 68
imp 1183 1383
imp 1384 68
imp 1385 68
imp 1118 1386
imp 1387 68
imp 1388 68
all 1389
imp 1390 68
imp 1391 68
all 1392
imp 1393 68
imp 1394 68
all 1395
imp 1396 68
imp 1181 1397
imp 1126 1398
imp 1122 1399
imp 1118 1400
imp 1103 1401
imp 859 1402
imp 345 1403
imp 230 1404
all 1405
all 1406
all 1407
all 1408
all 1409
all 1410
all 1411
= 129 101
imp 1413 68
all 1414
imp 1415 68
= 245 86
imp 1417 68
all 1418
imp 1419 68
= 245 395
imp 1421 68
all 1422
imp 1423 68
= 197 172
imp 1425 68
all 1426
imp 1427 68
* 101 172
+ 1429 86
s 1430
* 1431 378
s 1432
= 121 1433
imp 1434 68
all 1435
imp 1436 68
* 1 1433
+ 1438 17
= 385 1439
imp 1440 68
all 1441
imp 1442 68
imp 1443 68
imp 1437 1444
imp 1445 68
* 1431 237
s 1447
= 7 1448
imp 1449 68
all 1450
imp 1451 68
* 1 1448
+ 1453 5
= 349 1454
imp 1455 68
all 1456
imp 1457 68
imp 1458 68
imp 1452 1459
imp 1460 68
imp 1461 1173
imp 1446 1462
imp 1428 1463
imp 1424 1464
all 1465
all 1466
all 1467
all 1468
+ 152 17
= 1470 485
* 349 395
* 5 1472
s 1473
+ 1474 1
= 1475 178
imp 1476 68
all 1477
imp 1478 68
+ 183 1473
= 101 1480
imp 1481 68
all 1482
imp 1483 68
imp 1484 68
imp 1479 1485
imp 1486 68
imp 171 1487
imp 484 1488
all 1489
all 1490
= 245 1052
imp 1492 68
all 1493
imp 1494 68
+ 1057 101
= 17 1496
imp 1497 68
all 1498
imp 1499 68
imp 1500 68
imp 1495 1501
imp 1502 68
imp 1503 68
imp 1491 1504
imp 1505 68
imp 1506 68
imp 151 1507
imp 1508 68
imp 1509 68
all 1510
imp 1511 68
imp 1512 68
all 1513
imp 1514 68
imp 880 1231
all 1516
all 1517
imp 880 1235
all 1519
all 1520
= 197 361
imp 1522 68
all 1523
imp 1524 68
imp 1525 555
imp 1526 68
imp 1527 68
all 1528
imp 1529 68
imp 1530 68
all 1531
imp 1532 68
imp 1533 68
all 1534
imp 1535 68
= 7 385
imp 1537 68
all 1538
imp 1539 68
s 368
* 1541 5
s 1542
= 197 1543
imp 1544 68
all 1545
imp 1546 68
* 1 1543
+ 1548 86
= 17 1549
imp 1550 68
all 1551
imp 1552 68
imp 1553 68
imp 1547 1554
imp 1555 68
= 7 659
imp 1557 68
all 1558
imp 1559 68
v n21
* 378 1561
+ 1562 172
s 1563
* 1564 626
s 1565
= 245 1566
imp 1567 68
all 1568
imp 1569 68
v n26
* 1 1566
+ 1572 101
= 1571 1573
imp 1574 68
all 1575
imp 1576 68
imp 1577 68
imp 1570 1578
imp 1579 68
* 1564 643
s 1581
= 197 1582
imp 1583 68
all 1584
imp 1585 68
* 1 1582
+ 1587 86
= 619 1588
imp 1589 68
all 1590
imp 1591 68
imp 1592 68
imp 1586 1593
imp 1594 68
imp 1595 1260
imp 1596 68
imp 1597 68
imp 1580 1598
imp 1599 68
imp 1600 68
all 1601
imp 1602 68
imp 1603 68
all 1604
imp 1605 68
imp 1606 68
all 1607
imp 1608 68
imp 1609 68
all 1610
imp 1611 68
imp 1612 731
imp 1613 68
imp 1614 68
imp 614 1615
imp 1616 68
imp 1617 68
all 1618
imp 1619 68
imp 1620 68
all 1621
imp 1622 68
imp 1560 1623
all 1624
imp 1625 68
imp 1556 1626
imp 1627 68
imp 1628 68
imp 582 1629
imp 1630 68
imp 1631 68
all 1632
imp 1633 68
imp 1634 68
all 1635
imp 1636 68
imp 1595 1305
imp 1638 68
imp 1639 68
imp 1580 1640
imp 1641 68
imp 1642 68
all 1643
imp 1644 68
imp 1645 68
all 1646
imp 1647 68
imp 1648 68
all 1649
imp 1650 68
imp 1651 68
all 1652
imp 1653 68
imp 1654 731
imp 1655 68
imp 1656 68
imp 614 1657
imp 1658 68
imp 1659 68
all 1660
imp 1661 68
imp 1662 68
all 1663
imp 1664 68
imp 1560 1665
all 1666
imp 1667 68
imp 1556 1668
imp 1669 68
imp 1670 68
imp 582 1671
imp 1672 68
imp 1673 68
all 1674
imp 1675 68
imp 1676 68
all 1677
imp 1678 68
imp 1679 68
imp 1637 1680
imp 1681 68
imp 1682 68
all 1683
imp 1684 68
imp 1540 1685
all 1686
imp 1687 68
imp 1536 1688
imp 1689 68
imp 1690 68
imp 1521 1691
imp 1692 68
imp 1693 68
imp 1518 1694
imp 1695 68
imp 1696 68
all 1697
imp 1698 68
imp 1699 68
all 1700
imp 1701 68
imp 1702 68
all 1703
imp 1704 68
imp 1705 68
all 1706
imp 1707 68
imp 1708 68
imp 339 1709
imp 1710 68
imp 1711 68
imp 1515 1712
imp 1713 68
imp 1714 68
imp 1471 1715
imp 1716 68
imp 1717 68
imp 1118 1718
imp 1719 68
imp 1720 68
all 1721
imp 1722 68
imp 1723 68
all 1724
imp 1725 68
imp 1726 68
all 1727
imp 1728 68
imp 1469 1729
imp 1126 1730
imp 1420 1731
imp 1416 1732
imp 1103 1733
imp 859 1734
imp 345 1735
imp 230 1736
= 129 485
imp 1738 68
all 1739
imp 1740 68
= 978 17
imp 1742 68
all 1743
imp 1744 68
= 245 237
imp 1746 68
all 1747
imp 1748 68
* 1137 385
s 1750
= 121 1751
imp 1752 68
all 1753
imp 1754 68
* 1 1751
+ 1756 17
= 361 1757
imp 1758 68
all 1759
imp 1760 68
imp 1761 68
imp 1755 1762
imp 1763 68
= 7 1139
imp 1765 68
all 1766
imp 1767 68
+ 1144 5
= 378 1769
imp 1770 68
all 1771
imp 1772 68
imp 1773 68
imp 1768 1774
imp 1775 68
imp 1776 1173
imp 1764 1777
imp 1134 1778
imp 1749 1779
all 1780
all 1781
all 1782
all 1783
+ 172 17
= 1785 101
imp 880 1199
all 1787
all 1788
imp 1789 1036
imp 1790 68
imp 1791 68
imp 151 1792
imp 1793 68
imp 1794 68
all 1795
imp 1796 68
imp 1797 68
all 1798
imp 1799 68
= 7 361
imp 1801 68
all 1802
imp 1803 68
* 618 1571
s 1805
= 245 1806
imp 1807 68
all 1808
imp 1809 68
v n27
* 1 1806
+ 1812 101
= 1811 1813
imp 1814 68
all 1815
imp 1816 68
imp 1817 68
imp 1810 1818
imp 1819 68
= 197 621
imp 1821 68
all 1822
imp 1823 68
+ 627 86
= 626 1825
imp 1826 68
all 1827
imp 1828 68
imp 1829 68
imp 1824 1830
imp 1831 68
imp 1832 1260
imp 1833 68
imp 1834 68
imp 1820 1835
imp 1836 68
imp 1837 68
all 1838
imp 1839 68
imp 1840 68
all 1841
imp 1842 68
imp 1843 68
all 1844
imp 1845 68
imp 1846 68
all 1847
imp 1848 68
imp 1849 731
imp 1850 68
imp 1851 68
imp 614 1852
imp 1853 68
imp 1854 68
all 1855
imp 1856 68
imp 1857 68
all 1858
imp 1859 68
imp 602 1860
all 1861
imp 1862 68
imp 598 1863
imp 1864 68
imp 1865 68
imp 582 1866
imp 1867 68
imp 1868 68
all 1869
imp 1870 68
imp 1871 68
all 1872
imp 1873 68
imp 1832 1305
imp 1875 68
imp 1876 68
imp 1820 1877
imp 1878 68
imp 1879 68
all 1880
imp 1881 68
imp 1882 68
all 1883
imp 1884 68
imp 1885 68
all 1886
imp 1887 68
imp 1888 68
all 1889
imp 1890 68
imp 1891 731
imp 1892 68
imp 1893 68
imp 614 1894
imp 1895 68
imp 1896 68
all 1897
imp 1898 68
imp 1899 68
all 1900
imp 1901 68
imp 602 1902
all 1903
imp 1904 68
imp 598 1905
imp 1906 68
imp 1907 68
imp 582 1908
imp 1909 68
imp 1910 68
all 1911
imp 1912 68
imp 1913 68
all 1914
imp 1915 68
imp 1916 68
imp 1874 1917
imp 1918 68
imp 1919 68
all 1920
imp 1921 68
imp 1804 1922
all 1923
imp 1924 68
imp 566 1925
imp 1926 68
imp 1927 68
imp 1238 1928
imp 1929 68
imp 1930 68
imp 1234 1931
imp 1932 68
imp 1933 68
all 1934
imp 1935 68
imp 1936 68
all 1937
imp 1938 68
imp 1939 68
all 1940
imp 1941 68
imp 1942 68
all 1943
imp 1944 68
imp 1945 68
imp 339 1946
imp 1947 68
imp 1948 68
imp 1800 1949
imp 1950 68
imp 1951 68
imp 1786 1952
imp 1953 68
imp 1954 68
imp 1118 1955
imp 1956 68
imp 1957 68
all 1958
imp 1959 68
imp 1960 68
all 1961
imp 1962 68
imp 1963 68
all 1964
imp 1965 68
imp 1784 1966
imp 1126 1967
imp 1745 1968
imp 1741 1969
imp 1103 1970
imp 859 1971
imp 345 1972
imp 230 1973
all 1974
* 1137 361
s 1976
= 121 1977
imp 1978 68
all 1979
imp 1980 68
* 1 1977
+ 1982 17
= 368 1983
imp 1984 68
all 1985
imp 1986 68
imp 1987 68
imp 1981 1988
imp 1989 68
* 1137 378
s 1991
= 7 1992
imp 1993 68
all 1994
imp 1995 68
* 1 1992
+ 1997 5
= 385 1998
imp 1999 68
all 2000
imp 2001 68
imp 2002 68
imp 1996 2003
imp 2004 68
imp 2005 1173
imp 1990 2006
imp 1134 2007
imp 1130 2008
all 2009
all 2010
all 2011
all 2012
* 618 1811
s 2014
= 245 2015
imp 2016 68
all 2017
imp 2018 68
v n28
* 1 2015
+ 2021 101
= 2020 2022
imp 2023 68
all 2024
imp 2025 68
imp 2026 68
imp 2019 2027
imp 2028 68
* 618 626
s 2030
= 197 2031
imp 2032 68
all 2033
imp 2034 68
* 1 2031
+ 2036 86
= 1571 2037
imp 2038 68
all 2039
imp 2040 68
imp 2041 68
imp 2035 2042
imp 2043 68
imp 2044 1260
imp 2045 68
imp 2046 68
imp 2029 2047
imp 2048 68
imp 2049 68
all 2050
imp 2051 68
imp 2052 68
all 2053
imp 2054 68
imp 2055 68
all 2056
imp 2057 68
imp 2058 68
all 2059
imp 2060 68
imp 2061 731
imp 2062 68
imp 2063 68
imp 614 2064
imp 2065 68
imp 2066 68
all 2067
imp 2068 68
imp 2069 68
all 2070
imp 2071 68
imp 602 2072
all 2073
imp 2074 68
imp 598 2075
imp 2076 68
imp 2077 68
imp 582 2078
imp 2079 68
imp 2080 68
all 2081
imp 2082 68
imp 2083 68
all 2084
imp 2085 68
imp 2044 1305
imp 2087 68
imp 2088 68
imp 2029 2089
imp 2090 68
imp 2091 68
all 2092
imp 2093 68
imp 2094 68
all 2095
imp 2096 68
imp 2097 68
all 2098
imp 2099 68
imp 2100 68
all 2101
imp 2102 68
imp 2103 731
imp 2104 68
imp 2105 68
imp 614 2106
imp 2107 68
imp 2108 68
all 2109
imp 2110 68
imp 2111 68
all 2112
imp 2113 68
imp 602 2114
all 2115
imp 2116 68
imp 598 2117
imp 2118 68
imp 2119 68
imp 582 2120
imp 2121 68
imp 2122 68
all 2123
imp 2124 68
imp 2125 68
all 2126
imp 2127 68
imp 2128 68
imp 2086 2129
imp 2130 68
imp 2131 68
all 2132
imp 2133 68
imp 570 2134
all 2135
imp 2136 68
imp 566 2137
imp 2138 68
imp 2139 68
imp 1238 2140
imp 2141 68
imp 2142 68
imp 1234 2143
imp 2144 68
imp 2145 68
all 2146
imp 2147 68
imp 2148 68
all 2149
imp 2150 68
imp 2151 68
all 2152
imp 2153 68
imp 2154 68
all 2155
imp 2156 68
imp 2157 68
imp 339 2158
imp 2159 68
imp 2160 68
imp 1226 2161
imp 2162 68
imp 2163 68
imp 1183 2164
imp 2165 68
imp 2166 68
imp 1118 2167
imp 2168 68
imp 2169 68
all 2170
imp 2171 68
imp 2172 68
all 2173
imp 2174 68
imp 2175 68
all 2176
imp 2177 68
imp 2013 2178
imp 1126 2179
imp 1122 2180
imp 1118 2181
imp 1103 2182
imp 859 2183
imp 345 2184
imp 230 2185
all 2186
all 2187
* 1137 368
s 2189
= 121 2190
imp 2191 68
all 2192
imp 2193 68
* 1 2190
+ 2195 17
= 659 2196
imp 2197 68
all 2198
imp 2199 68
imp 2200 68
imp 2194 2201
imp 2202 68
= 361 1160
imp 2204 68
all 2205
imp 2206 68
imp 2207 68
imp 1158 2208
imp 2209 68
imp 2210 1173
imp 2203 2211
imp 1134 2212
imp 1130 2213
all 2214
all 2215
all 2216
all 2217
* 618 2020
s 2219
= 245 2220
imp 2221 68
all 2222
imp 2223 68
v n29
* 1 2220
+ 2226 101
= 2225 2227
imp 2228 68
all 2229
imp 2230 68
imp 2231 68
imp 2224 2232
imp 2233 68
= 1811 645
imp 2235 68
all 2236
imp 2237 68
imp 2238 68
imp 642 2239
imp 2240 68
imp 2241 1260
imp 2242 68
imp 2243 68
imp 2234 2244
imp 2245 68
imp 2246 68
all 2247
imp 2248 68
imp 2249 68
all 2250
imp 2251 68
imp 2252 68
all 2253
imp 2254 68
imp 2255 68
all 2256
imp 2257 68
imp 2258 731
imp 2259 68
imp 2260 68
imp 614 2261
imp 2262 68
imp 2263 68
all 2264
imp 2265 68
imp 2266 68
all 2267
imp 2268 68
imp 602 2269
all 2270
imp 2271 68
imp 598 2272
imp 2273 68
imp 2274 68
imp 582 2275
imp 2276 68
imp 2277 68
all 2278
imp 2279 68
imp 2280 68
all 2281
imp 2282 68
imp 2241 1305
imp 2284 68
imp 2285 68
imp 2234 2286
imp 2287 68
imp 2288 68
all 2289
imp 2290 68
imp 2291 68
all 2292
imp 2293 68
imp 2294 68
all 2295
imp 2296 68
imp 2297 68
all 2298
imp 2299 68
imp 2300 731
imp 2301 68
imp 2302 68
imp 614 2303
imp 2304 68
imp 2305 68
all 2306
imp 2307 68
imp 2308 68
all 2309
imp 2310 68
imp 602 2311
all 2312
imp 2313 68
imp 598 2314
imp 2315 68
imp 2316 68
imp 582 2317
imp 2318 68
imp 2319 68
all 2320
imp 2321 68
imp 2322 68
all 2323
imp 2324 68
imp 2325 68
imp 2283 2326
imp 2327 68
imp 2328 68
all 2329
imp 2330 68
imp 570 2331
all 2332
imp 2333 68
imp 566 2334
imp 2335 68
imp 2336 68
imp 1238 2337
imp 2338 68
imp 2339 68
imp 1234 2340
imp 2341 68
imp 2342 68
all 2343
imp 2344 68
imp 2345 68
all 2346
imp 2347 68
imp 2348 68
all 2349
imp 2350 68
imp 2351 68
all 2352
imp 2353 68
imp 2354 68
imp 339 2355
imp 2356 68
imp 2357 68
imp 1226 2358
imp 2359 68
imp 2360 68
imp 1183 2361
imp 2362 68
imp 2363 68
imp 1118 2364
imp 2365 68
imp 2366 68
all 2367
imp 2368 68
imp 2369 68
all 2370
imp 2371 68
imp 2372 68
all 2373
imp 2374 68
imp 2218 2375
imp 1126 2376
imp 1122 2377
imp 1118 2378
imp 1103 2379
imp 859 2380
imp 345 2381
imp 230 2382
all 2383
all 2384
all 2385
* 1137 659
s 2387
= 121 2388
imp 2389 68
all 2390
imp 2391 68
* 1 2388
+ 2393 17
= 1239 2394
imp 2395 68
all 2396
imp 2397 68
imp 2398 68
imp 2392 2399
imp 2400 68
imp 2401 1174
imp 1134 2402
imp 1130 2403
all 2404
all 2405
all 2406
all 2407
* 618 2225
s 2409
= 245 2410
imp 2411 68
all 2412
imp 2413 68
v n30
* 1 2410
+ 2416 101
= 2415 2417
imp 2418 68
all 2419
imp 2420 68
imp 2421 68
imp 2414 2422
imp 2423 68
imp 2424 1263
imp 2425 68
imp 2426 68
all 2427
imp 2428 68
imp 2429 68
all 2430
imp 2431 68
imp 2432 68
all 2433
imp 2434 68
imp 2435 68
all 2436
imp 2437 68
imp 2438 731
imp 2439 68
imp 2440 68
imp 614 2441
imp 2442 68
imp 2443 68
all 2444
imp 2445 68
imp 2446 68
all 2447
imp 2448 68
imp 602 2449
all 2450
imp 2451 68
imp 598 2452
imp 2453 68
imp 2454 68
imp 582 2455
imp 2456 68
imp 2457 68
all 2458
imp 2459 68
imp 2460 68
all 2461
imp 2462 68
imp 2424 1308
imp 2464 68
imp 2465 68
all 2466
imp 2467 68
imp 2468 68
all 2469
imp 2470 68
imp 2471 68
all 2472
imp 2473 68
imp 2474 68
all 2475
imp 2476 68
imp 2477 731
imp 2478 68
imp 2479 68
imp 614 2480
imp 2481 68
imp 2482 68
all 2483
imp 2484 68
imp 2485 68
all 2486
imp 2487 68
imp 602 2488
all 2489
imp 2490 68
imp 598 2491
imp 2492 68
imp 2493 68
imp 582 2494
imp 2495 68
imp 2496 68
all 2497
imp 2498 68
imp 2499 68
all 2500
imp 2501 68
imp 2502 68
imp 2463 2503
imp 2504 68
imp 2505 68
all 2506
imp 2507 68
imp 570 2508
all 2509
imp 2510 68
imp 566 2511
imp 2512 68
imp 2513 68
imp 1238 2514
imp 2515 68
imp 2516 68
imp 1234 2517
imp 2518 68
imp 2519 68
all 2520
imp 2521 68
imp 2522 68
all 2523
imp 2524 68
imp 2525 68
all 2526
imp 2527 68
imp 2528 68
all 2529
imp 2530 68
imp 2531 68
imp 339 2532
imp 2533 68
imp 2534 68
imp 1226 2535
imp 2536 68
imp 2537 68
imp 1183 2538
imp 2539 68
imp 2540 68
imp 1118 2541
imp 2542 68
imp 2543 68
all 2544
imp 2545 68
imp 2546 68
all 2547
imp 2548 68
imp 2549 68
all 2550
imp 2551 68
imp 2408 2552
imp 1126 2553
imp 1122 2554
imp 1118 2555
imp 1103 2556
imp 859 2557
imp 345 2558
imp 230 2559
all 2560
all 2561
all 2562
all 2563
= 674 1145
imp 2565 68
all 2566
imp 2567 68
imp 2568 68
imp 1143 2569
imp 2570 68
imp 2571 1174
imp 1134 2572
imp 1130 2573
all 2574
all 2575
all 2576
all 2577
v n31
= 2579 628
imp 2580 68
all 2581
imp 2582 68
imp 2583 68
imp 625 2584
imp 2585 68
imp 2586 1263
imp 2587 68
imp 2588 68
all 2589
imp 2590 68
imp 2591 68
all 2592
imp 2593 68
imp 2594 68
all 2595
imp 2596 68
imp 2597 68
all 2598
imp 2599 68
imp 2600 731
imp 2601 68
imp 2602 68
imp 614 2603
imp 2604 68
imp 2605 68
all 2606
imp 2607 68
imp 2608 68
all 2609
imp 2610 68
imp 602 2611
all 2612
imp 2613 68
imp 598 2614
imp 2615 68
imp 2616 68
imp 582 2617
imp 2618 68
imp 2619 68
all 2620
imp 2621 68
imp 2622 68
all 2623
imp 2624 68
imp 2586 1308
imp 2626 68
imp 2627 68
all 2628
imp 2629 68
imp 2630 68
all 2631
imp 2632 68
imp 2633 68
all 2634
imp 2635 68
imp 2636 68
all 2637
imp 2638 68
imp 2639 731
imp 2640 68
imp 2641 68
imp 614 2642
imp 2643 68
imp 2644 68
all 2645
imp 2646 68
imp 2647 68
all 2648
imp 2649 68
imp 602 2650
all 2651
imp 2652 68
imp 598 2653
imp 2654 68
imp 2655 68
imp 582 2656
imp 2657 68
imp 2658 68
all 2659
imp 2660 68
imp 2661 68
all 2662
imp 2663 68
imp 2664 68
imp 2625 2665
imp 2666 68
imp 2667 68
all 2668
imp 2669 68
imp 570 2670
all 2671
imp 2672 68
imp 566 2673
imp 2674 68
imp 2675 68
imp 1238 2676
imp 2677 68
imp 2678 68
imp 1234 2679
imp 2680 68
imp 2681 68
all 2682
imp 2683 68
imp 2684 68
all 2685
imp 2686 68
imp 2687 68
all 2688
imp 2689 68
imp 2690 68
all 2691
imp 2692 68
imp 2693 68
imp 339 2694
imp 2695 68
imp 2696 68
imp 1226 2697
imp 2698 68
imp 2699 68
imp 1183 2700
imp 2701 68
imp 2702 68
imp 1118 2703
imp 2704 68
imp 2705 68
all 2706
imp 2707 68
imp 2708 68
all 2709
imp 2710 68
imp 2711 68
all 2712
imp 2713 68
imp 2578 2714
imp 1126 2715
imp 1122 2716
imp 1118 2717
imp 1103 2718
imp 859 2719
imp 345 2720
imp 230 2721
all 2722
all 2723
all 2724
all 2725
all 2726
hyp
spec 1411 152 2728
spec 2727 485 2729
spec 2564 101 2730
spec 2386 86 2731
spec 2188 17 2732
spec 1975 5 2733
spec 1737 1 2734
mp 230 2735 2728
mp 345 2736 2728
mp 859 2737 2728
mp 1103 2738 2728
gen 2739
gen 2740
gen 2741
gen 2742
gen 2743
gen 2744
gen 2745
intro 2746
intro 2747
intro 2748
intro 2749
intro 2750
= 129 54
imp 2752 68
all 2753
imp 2754 68
* 349 237
* 5 2756
s 2757
+ 2758 1
= 2759 178
imp 2760 68
all 2761
imp 2762 68
+ 183 2757
= 101 2764
imp 2765 68
all 2766
imp 2767 68
imp 2768 68
imp 2763 2769
imp 2770 68
imp 171 2771
imp 484 2772
all 2773
all 2774
imp 2775 1504
imp 2776 68
imp 2777 68
imp 151 2778
imp 2779 68
imp 2780 68
all 2781
imp 2782 68
imp 2783 68
all 2784
imp 2785 68
imp 2786 1712
imp 2787 68
imp 2788 68
imp 1471 2789
imp 2790 68
imp 2791 68
imp 1118 2792
imp 2793 68
imp 2794 68
all 2795
imp 2796 68
imp 2797 68
all 2798
imp 2799 68
imp 2800 68
all 2801
imp 2802 68
s 1
+ 86 2804
= 2805 17
= 6 1
imp 2807 68
all 2808
= 2804 2804
spec 2808 2804 2728
refl 2804
law 2812
mp 2810 2811 2813
intro 2814
= 1785 152
* 378 349
* 5 2817
s 2818
+ 2819 1
= 2820 178
imp 2821 68
all 2822
imp 2823 68
+ 183 2818
= 101 2825
imp 2826 68
all 2827
imp 2828 68
imp 2829 68
imp 2824 2830
imp 2831 68
imp 171 2832
imp 880 2833
all 2834
all 2835
imp 2836 1036
imp 2837 68
imp 2838 68
imp 151 2839
imp 2840 68
imp 2841 68
all 2842
imp 2843 68
imp 2844 68
all 2845
imp 2846 68
= 121 361
imp 2848 68
all 2849
imp 2850 68
imp 2851 1231
all 2852
all 2853
imp 2851 1235
all 2855
all 2856
= 197 368
imp 2858 68
all 2859
imp 2860 68
imp 2861 555
imp 2862 68
imp 2863 68
all 2864
imp 2865 68
imp 2866 68
all 2867
imp 2868 68
imp 2869 68
all 2870
imp 2871 68
s 659
* 2873 5
s 2874
= 197 2875
imp 2876 68
all 2877
imp 2878 68
* 1 2875
+ 2880 86
= 17 2881
imp 2882 68
all 2883
imp 2884 68
imp 2885 68
imp 2879 2886
imp 2887 68
= 7 1239
imp 2889 68
all 2890
imp 2891 68
* 378 636
+ 2893 172
s 2894
* 2895 1571
s 2896
= 245 2897
imp 2898 68
all 2899
imp 2900 68
* 1 2897
+ 2902 101
= 1811 2903
imp 2904 68
all 2905
imp 2906 68
imp 2907 68
imp 2901 2908
imp 2909 68
* 2895 619
s 2911
= 197 2912
imp 2913 68
all 2914
imp 2915 68
* 1 2912
+ 2917 86
= 626 2918
imp 2919 68
all 2920
imp 2921 68
imp 2922 68
imp 2916 2923
imp 2924 68
imp 2925 1260
imp 2926 68
imp 2927 68
imp 2910 2928
imp 2929 68
imp 2930 68
all 2931
imp 2932 68
imp 2933 68
all 2934
imp 2935 68
imp 2936 68
all 2937
imp 2938 68
imp 2939 68
all 2940
imp 2941 68
imp 2942 731
imp 2943 68
imp 2944 68
imp 614 2945
imp 2946 68
imp 2947 68
all 2948
imp 2949 68
imp 2950 68
all 2951
imp 2952 68
imp 2892 2953
all 2954
imp 2955 68
imp 2888 2956
imp 2957 68
imp 2958 68
imp 582 2959
imp 2960 68
imp 2961 68
all 2962
imp 2963 68
imp 2964 68
all 2965
imp 2966 68
imp 2925 1305
imp 2968 68
imp 2969 68
imp 2910 2970
imp 2971 68
imp 2972 68
all 2973
imp 2974 68
imp 2975 68
all 2976
imp 2977 68
imp 2978 68
all 2979
imp 2980 68
imp 2981 68
all 2982
imp 2983 68
imp 2984 731
imp 2985 68
imp 2986 68
imp 614 2987
imp 2988 68
imp 2989 68
all 2990
imp 2991 68
imp 2992 68
all 2993
imp 2994 68
imp 2892 2995
all 2996
imp 2997 68
imp 2888 2998
imp 2999 68
imp 3000 68
imp 582 3001
imp 3002 68
imp 3003 68
all 3004
imp 3005 68
imp 3006 68
all 3007
imp 3008 68
imp 3009 68
imp 2967 3010
imp 3011 68
imp 3012 68
all 3013
imp 3014 68
imp 1804 3015
all 3016
imp 3017 68
imp 2872 3018
imp 3019 68
imp 3020 68
imp 2857 3021
imp 3022 68
imp 3023 68
imp 2854 3024
imp 3025 68
imp 3026 68
all 3027
imp 3028 68
imp 3029 68
all 3030
imp 3031 68
imp 3032 68
all 3033
imp 3034 68
imp 3035 68
all 3036
imp 3037 68
imp 3038 68
imp 339 3039
imp 3040 68
imp 3041 68
imp 2847 3042
imp 3043 68
imp 3044 68
imp 2816 3045
imp 3046 68
imp 3047 68
imp 1118 3048
imp 3049 68
imp 3050 68
all 3051
imp 3052 68
imp 3053 68
all 3054
imp 3055 68
imp 3056 68
all 3057
imp 3058 68
imp 1202 465
imp 3060 68
imp 3061 68
imp 151 3062
imp 3063 68
imp 3064 68
all 3065
imp 3066 68
imp 3067 68
all 3068
imp 3069 68
imp 3070 68
all 3071
imp 156 2772
all 3073
all 3074
imp 3075 214
imp 3076 68
imp 3077 68
imp 151 3078
imp 3079 68
imp 3080 68
all 3081
imp 3082 68
imp 3083 68
all 3084
imp 3085 68
imp 3086 68
all 3087
imp 3088 68
* 86 17
spec 231 3090 2728
mp 230 3091 2728
spec 3089 101 3092
+ 395 17
= 3094 172
* 385 378
* 5 3096
s 3097
+ 3098 1
= 3099 178
imp 3100 68
all 3101
imp 3102 68
+ 183 3097
= 101 3104
imp 3105 68
all 3106
imp 3107 68
imp 3108 68
imp 3103 3109
imp 3110 68
imp 171 3111
imp 2851 3112
all 3113
all 3114
s 378
* 3116 5
s 3117
= 245 3118
imp 3119 68
all 3120
imp 3121 68
* 1 3118
+ 3123 101
= 17 3124
imp 3125 68
all 3126
imp 3127 68
imp 3128 68
imp 3122 3129
imp 3130 68
imp 3131 68
imp 3115 3132
imp 3133 68
imp 3134 68
imp 151 3135
imp 3136 68
imp 3137 68
all 3138
imp 3139 68
imp 3140 68
all 3141
imp 3142 68
= 121 368
imp 3144 68
all 3145
imp 3146 68
imp 3147 1231
all 3148
all 3149
imp 3147 1235
all 3151
all 3152
= 197 659
imp 3154 68
all 3155
imp 3156 68
imp 3157 555
imp 3158 68
imp 3159 68
all 3160
imp 3161 68
imp 3162 68
all 3163
imp 3164 68
imp 3165 68
all 3166
imp 3167 68
s 1239
* 3169 5
s 3170
= 197 3171
imp 3172 68
all 3173
imp 3174 68
* 1 3171
+ 3176 86
= 17 3177
imp 3178 68
all 3179
imp 3180 68
imp 3181 68
imp 3175 3182
imp 3183 68
= 7 674
imp 3185 68
all 3186
imp 3187 68
* 378 643
+ 3189 172
s 3190
* 3191 1811
s 3192
= 245 3193
imp 3194 68
all 3195
imp 3196 68
* 1 3193
+ 3198 101
= 2020 3199
imp 3200 68
all 3201
imp 3202 68
imp 3203 68
imp 3197 3204
imp 3205 68
* 3191 626
s 3207
= 197 3208
imp 3209 68
all 3210
imp 3211 68
* 1 3208
+ 3213 86
= 1571 3214
imp 3215 68
all 3216
imp 3217 68
imp 3218 68
imp 3212 3219
imp 3220 68
imp 3221 1260
imp 3222 68
imp 3223 68
imp 3206 3224
imp 3225 68
imp 3226 68
all 3227
imp 3228 68
imp 3229 68
all 3230
imp 3231 68
imp 3232 68
all 3233
imp 3234 68
imp 3235 68
all 3236
imp 3237 68
imp 3238 731
imp 3239 68
imp 3240 68
imp 614 3241
imp 3242 68
imp 3243 68
all 3244
imp 3245 68
imp 3246 68
all 3247
imp 3248 68
imp 3188 3249
all 3250
imp 3251 68
imp 3184 3252
imp 3253 68
imp 3254 68
imp 582 3255
imp 3256 68
imp 3257 68
all 3258
imp 3259 68
imp 3260 68
all 3261
imp 3262 68
imp 3221 1305
imp 3264 68
imp 3265 68
imp 3206 3266
imp 3267 68
imp 3268 68
all 3269
imp 3270 68
imp 3271 68
all 3272
imp 3273 68
imp 3274 68
all 3275
imp 3276 68
imp 3277 68
all 3278
imp 3279 68
imp 3280 731
imp 3281 68
imp 3282 68
imp 614 3283
imp 3284 68
imp 3285 68
all 3286
imp 3287 68
imp 3288 68
all 3289
imp 3290 68
imp 3188 3291
all 3292
imp 3293 68
imp 3184 3294
imp 3295 68
imp 3296 68
imp 582 3297
imp 3298 68
imp 3299 68
all 3300
imp 3301 68
imp 3302 68
all 3303
imp 3304 68
imp 3305 68
imp 3263 3306
imp 3307 68
imp 3308 68
all 3309
imp 3310 68
imp 602 3311
all 3312
imp 3313 68
imp 3168 3314
imp 3315 68
imp 3316 68
imp 3153 3317
imp 3318 68
imp 3319 68
imp 3150 3320
imp 3321 68
imp 3322 68
all 3323
imp 3324 68
imp 3325 68
all 3326
imp 3327 68
imp 3328 68
all 3329
imp 3330 68
imp 3331 68
all 3332
imp 3333 68
imp 3334 68
imp 339 3335
imp 3336 68
imp 3337 68
imp 3143 3338
imp 3339 68
imp 3340 68
imp 3095 3341
imp 3342 68
imp 3343 68
imp 1118 3344
imp 3345 68
imp 3346 68
all 3347
imp 3348 68
imp 3349 68
all 3350
imp 3351 68
imp 3352 68
all 3353
imp 3354 68
imp 426 192
all 3356
all 3357
imp 3358 1215
imp 3359 68
imp 3360 68
imp 151 3361
imp 3362 68
imp 3363 68
all 3364
imp 3365 68
imp 3366 68
all 3367
imp 3368 68
imp 426 289
all 3370
all 3371
imp 3372 465
imp 3373 68
imp 3374 68
imp 151 3375
imp 3376 68
imp 3377 68
all 3378
imp 3379 68
imp 3380 68
all 3381
imp 3382 68
imp 3383 328
imp 3384 68
imp 3385 68
imp 3369 3386
imp 3387 68
imp 3388 68
all 3389
imp 3390 68
imp 3391 68
all 3392
imp 3393 68
imp 3394 68
all 3395
imp 3396 68
imp 1118 3397
imp 345 3398
spec 347 5 2728
spec 3399 1 3400
mp 345 3401 2728
mp 236 3402 2728
+ 237 17
= 3404 395
* 361 385
* 5 3406
s 3407
+ 3408 1
= 3409 178
imp 3410 68
all 3411
imp 3412 68
+ 183 3407
= 101 3414
imp 3415 68
all 3416
imp 3417 68
imp 3418 68
imp 3413 3419
imp 3420 68
imp 171 3421
imp 3147 3422
all 3423
all 3424
s 385
* 3426 5
s 3427
= 245 3428
imp 3429 68
all 3430
imp 3431 68
* 1 3428
+ 3433 101
= 17 3434
imp 3435 68
all 3436
imp 3437 68
imp 3438 68
imp 3432 3439
imp 3440 68
imp 3441 68
imp 3425 3442
imp 3443 68
imp 3444 68
imp 151 3445
imp 3446 68
imp 3447 68
all 3448
imp 3449 68
imp 3450 68
all 3451
imp 3452 68
= 121 659
imp 3454 68
all 3455
imp 3456 68
imp 3457 1231
all 3458
all 3459
imp 3457 1235
all 3461
all 3462
= 197 1239
imp 3464 68
all 3465
imp 3466 68
imp 3467 555
imp 3468 68
imp 3469 68
all 3470
imp 3471 68
imp 3472 68
all 3473
imp 3474 68
imp 3475 68
all 3476
imp 3477 68
s 674
* 3479 5
s 3480
= 197 3481
imp 3482 68
all 3483
imp 3484 68
* 1 3481
+ 3486 86
= 17 3487
imp 3488 68
all 3489
imp 3490 68
imp 3491 68
imp 3485 3492
imp 3493 68
= 7 669
imp 3495 68
all 3496
imp 3497 68
* 378 619
+ 3499 172
s 3500
* 3501 2020
s 3502
= 245 3503
imp 3504 68
all 3505
imp 3506 68
* 1 3503
+ 3508 101
= 2225 3509
imp 3510 68
all 3511
imp 3512 68
imp 3513 68
imp 3507 3514
imp 3515 68
* 3501 1571
s 3517
= 197 3518
imp 3519 68
all 3520
imp 3521 68
* 1 3518
+ 3523 86
= 1811 3524
imp 3525 68
all 3526
imp 3527 68
imp 3528 68
imp 3522 3529
imp 3530 68
imp 3531 1260
imp 3532 68
imp 3533 68
imp 3516 3534
imp 3535 68
imp 3536 68
all 3537
imp 3538 68
imp 3539 68
all 3540
imp 3541 68
imp 3542 68
all 3543
imp 3544 68
imp 3545 68
all 3546
imp 3547 68
imp 3548 731
imp 3549 68
imp 3550 68
imp 614 3551
imp 3552 68
imp 3553 68
all 3554
imp 3555 68
imp 3556 68
all 3557
imp 3558 68
imp 3498 3559
all 3560
imp 3561 68
imp 3494 3562
imp 3563 68
imp 3564 68
imp 582 3565
imp 3566 68
imp 3567 68
all 3568
imp 3569 68
imp 3570 68
all 3571
imp 3572 68
imp 3531 1305
imp 3574 68
imp 3575 68
imp 3516 3576
imp 3577 68
imp 3578 68
all 3579
imp 3580 68
imp 3581 68
all 3582
imp 3583 68
imp 3584 68
all 3585
imp 3586 68
imp 3587 68
all 3588
imp 3589 68
imp 3590 731
imp 3591 68
imp 3592 68
imp 614 3593
imp 3594 68
imp 3595 68
all 3596
imp 3597 68
imp 3598 68
all 3599
imp 3600 68
imp 3498 3601
all 3602
imp 3603 68
imp 3494 3604
imp 3605 68
imp 3606 68
imp 582 3607
imp 3608 68
imp 3609 68
all 3610
imp 3611 68
imp 3612 68
all 3613
imp 3614 68
imp 3615 68
imp 3573 3616
imp 3617 68
imp 3618 68
all 3619
imp 3620 68
imp 1560 3621
all 3622
imp 3623 68
imp 3478 3624
imp 3625 68
imp 3626 68
imp 3463 3627
imp 3628 68
imp 3629 68
imp 3460 3630
imp 3631 68
imp 3632 68
all 3633
imp 3634 68
imp 3635 68
all 3636
imp 3637 68
imp 3638 68
all 3639
imp 3640 68
imp 3641 68
all 3642
imp 3643 68
imp 3644 68
imp 339 3645
imp 3646 68
imp 3647 68
imp 3453 3648
imp 3649 68
imp 3650 68
imp 3405 3651
imp 3652 68
imp 3653 68
imp 1118 3654
imp 3655 68
imp 3656 68
all 3657
imp 3658 68
imp 3659 68
all 3660
imp 3661 68
imp 3662 68
all 3663
imp 3664 68
+ 349 17
= 3666 237
* 5 1003
s 3668
+ 3669 1
= 3670 178
imp 3671 68
all 3672
imp 3673 68
+ 183 3668
= 101 3675
imp 3676 68
all 3677
imp 3678 68
imp 3679 68
imp 3674 3680
imp 3681 68
imp 171 3682
imp 3457 3683
all 3684
all 3685
= 245 585
imp 3687 68
all 3688
imp 3689 68
+ 590 101
= 17 3691
imp 3692 68
all 3693
imp 3694 68
imp 3695 68
imp 3690 3696
imp 3697 68
imp 3698 68
imp 3686 3699
imp 3700 68
imp 3701 68
imp 151 3702
imp 3703 68
imp 3704 68
all 3705
imp 3706 68
imp 3707 68
all 3708
imp 3709 68
= 121 1239
imp 3711 68
all 3712
imp 3713 68
imp 3714 1231
all 3715
all 3716
imp 3714 1235
all 3718
all 3719
= 197 674
imp 3721 68
all 3722
imp 3723 68
imp 3724 555
imp 3725 68
imp 3726 68
all 3727
imp 3728 68
imp 3729 68
all 3730
imp 3731 68
imp 3732 68
all 3733
imp 3734 68
s 669
* 3736 5
s 3737
= 197 3738
imp 3739 68
all 3740
imp 3741 68
* 1 3738
+ 3743 86
= 17 3744
imp 3745 68
all 3746
imp 3747 68
imp 3748 68
imp 3742 3749
imp 3750 68
v n19
= 7 3752
imp 3753 68
all 3754
imp 3755 68
* 378 626
+ 3757 172
s 3758
* 3759 2225
s 3760
= 245 3761
imp 3762 68
all 3763
imp 3764 68
* 1 3761
+ 3766 101
= 2415 3767
imp 3768 68
all 3769
imp 3770 68
imp 3771 68
imp 3765 3772
imp 3773 68
* 3759 1811
s 3775
= 197 3776
imp 3777 68
all 3778
imp 3779 68
* 1 3776
+ 3781 86
= 2020 3782
imp 3783 68
all 3784
imp 3785 68
imp 3786 68
imp 3780 3787
imp 3788 68
imp 3789 1260
imp 3790 68
imp 3791 68
imp 3774 3792
imp 3793 68
imp 3794 68
all 3795
imp 3796 68
imp 3797 68
all 3798
imp 3799 68
imp 3800 68
all 3801
imp 3802 68
imp 3803 68
all 3804
imp 3805 68
imp 3806 731
imp 3807 68
imp 3808 68
imp 614 3809
imp 3810 68
imp 3811 68
all 3812
imp 3813 68
imp 3814 68
all 3815
imp 3816 68
imp 3756 3817
all 3818
imp 3819 68
imp 3751 3820
imp 3821 68
imp 3822 68
imp 582 3823
imp 3824 68
imp 3825 68
all 3826
imp 3827 68
imp 3828 68
all 3829
imp 3830 68
imp 3789 1305
imp 3832 68
imp 3833 68
imp 3774 3834
imp 3835 68
imp 3836 68
all 3837
imp 3838 68
imp 3839 68
all 3840
imp 3841 68
imp 3842 68
all 3843
imp 3844 68
imp 3845 68
all 3846
imp 3847 68
imp 3848 731
imp 3849 68
imp 3850 68
imp 614 3851
imp 3852 68
imp 3853 68
all 3854
imp 3855 68
imp 3856 68
all 3857
imp 3858 68
imp 3756 3859
all 3860
imp 3861 68
imp 3751 3862
imp 3863 68
imp 3864 68
imp 582 3865
imp 3866 68
imp 3867 68
all 3868
imp 3869 68
imp 3870 68
all 3871
imp 3872 68
imp 3873 68
imp 3831 3874
imp 3875 68
imp 3876 68
all 3877
imp 3878 68
imp 2892 3879
all 3880
imp 3881 68
imp 3735 3882
imp 3883 68
imp 3884 68
imp 3720 3885
imp 3886 68
imp 3887 68
imp 3717 3888
imp 3889 68
imp 3890 68
all 3891
imp 3892 68
imp 3893 68
all 3894
imp 3895 68
imp 3896 68
all 3897
imp 3898 68
imp 3899 68
all 3900
imp 3901 68
imp 3902 68
imp 339 3903
imp 3904 68
imp 3905 68
imp 3710 3906
imp 3907 68
imp 3908 68
imp 3667 3909
imp 3910 68
imp 3911 68
imp 1118 3912
imp 3913 68
imp 3914 68
all 3915
imp 3916 68
imp 3917 68
all 3918
imp 3919 68
imp 3920 68
all 3921
imp 3922 68
+ 378 17
= 3924 349
* 659 368
* 5 3926
s 3927
+ 3928 1
= 3929 178
imp 3930 68
all 3931
imp 3932 68
+ 183 3927
= 101 3934
imp 3935 68
all 3936
imp 3937 68
imp 3938 68
imp 3933 3939
imp 3940 68
imp 171 3941
imp 3714 3942
all 3943
all 3944
= 245 1543
imp 3946 68
all 3947
imp 3948 68
+ 1548 101
= 17 3950
imp 3951 68
all 3952
imp 3953 68
imp 3954 68
imp 3949 3955
imp 3956 68
imp 3957 68
imp 3945 3958
imp 3959 68
imp 3960 68
imp 151 3961
imp 3962 68
imp 3963 68
all 3964
imp 3965 68
imp 3966 68
all 3967
imp 3968 68
= 121 674
imp 3970 68
all 3971
imp 3972 68
imp 3973 1231
all 3974
all 3975
imp 3973 1235
all 3977
all 3978
= 197 669
imp 3980 68
all 3981
imp 3982 68
imp 3983 555
imp 3984 68
imp 3985 68
all 3986
imp 3987 68
imp 3988 68
all 3989
imp 3990 68
imp 3991 68
all 3992
imp 3993 68
s 3752
* 3995 5
s 3996
= 197 3997
imp 3998 68
all 3999
imp 4000 68
* 1 3997
+ 4002 86
= 17 4003
imp 4004 68
all 4005
imp 4006 68
imp 4007 68
imp 4001 4008
imp 4009 68
= 7 615
imp 4011 68
all 4012
imp 4013 68
* 378 1571
+ 4015 172
s 4016
* 4017 2415
s 4018
= 245 4019
imp 4020 68
all 4021
imp 4022 68
* 1 4019
+ 4024 101
= 2579 4025
imp 4026 68
all 4027
imp 4028 68
imp 4029 68
imp 4023 4030
imp 4031 68
* 4017 2020
s 4033
= 197 4034
imp 4035 68
all 4036
imp 4037 68
* 1 4034
+ 4039 86
= 2225 4040
imp 4041 68
all 4042
imp 4043 68
imp 4044 68
imp 4038 4045
imp 4046 68
imp 4047 1260
imp 4048 68
imp 4049 68
imp 4032 4050
imp 4051 68
imp 4052 68
all 4053
imp 4054 68
imp 4055 68
all 4056
imp 4057 68
imp 4058 68
all 4059
imp 4060 68
imp 4061 68
all 4062
imp 4063 68
imp 4064 731
imp 4065 68
imp 4066 68
imp 614 4067
imp 4068 68
imp 4069 68
all 4070
imp 4071 68
imp 4072 68
all 4073
imp 4074 68
imp 4014 4075
all 4076
imp 4077 68
imp 4010 4078
imp 4079 68
imp 4080 68
imp 582 4081
imp 4082 68
imp 4083 68
all 4084
imp 4085 68
imp 4086 68
all 4087
imp 4088 68
imp 4047 1305
imp 4090 68
imp 4091 68
imp 4032 4092
imp 4093 68
imp 4094 68
all 4095
imp 4096 68
imp 4097 68
all 4098
imp 4099 68
imp 4100 68
all 4101
imp 4102 68
imp 4103 68
all 4104
imp 4105 68
imp 4106 731
imp 4107 68
imp 4108 68
imp 614 4109
imp 4110 68
imp 4111 68
all 4112
imp 4113 68
imp 4114 68
all 4115
imp 4116 68
imp 4014 4117
all 4118
imp 4119 68
imp 4010 4120
imp 4121 68
imp 4122 68
imp 582 4123
imp 4124 68
imp 4125 68
all 4126
imp 4127 68
imp 4128 68
all 4129
imp 4130 68
imp 4131 68
imp 4089 4132
imp 4133 68
imp 4134 68
all 4135
imp 4136 68
imp 3188 4137
all 4138
imp 4139 68
imp 3994 4140
imp 4141 68
imp 4142 68
imp 3979 4143
imp 4144 68
imp 4145 68
imp 3976 4146
imp 4147 68
imp 4148 68
all 4149
imp 4150 68
imp 4151 68
all 4152
imp 4153 68
imp 4154 68
all 4155
imp 4156 68
imp 4157 68
all 4158
imp 4159 68
imp 4160 68
imp 339 4161
imp 4162 68
imp 4163 68
imp 3969 4164
imp 4165 68
imp 4166 68
imp 3925 4167
imp 4168 68
imp 4169 68
imp 1118 4170
imp 4171 68
imp 4172 68
all 4173
imp 4174 68
imp 4175 68
all 4176
imp 4177 68
imp 4178 68
all 4179
imp 4180 68
* 5 449
s 4182
+ 4183 1
= 4184 178
imp 4185 68
all 4186
imp 4187 68
+ 183 4182
= 101 4189
imp 4190 68
all 4191
imp 4192 68
imp 4193 68
imp 4188 4194
imp 4195 68
imp 171 4196
imp 3147 4197
all 4198
all 4199
= 197 3428
imp 4201 68
all 4202
imp 4203 68
+ 3433 86
= 17 4205
imp 4206 68
all 4207
imp 4208 68
imp 4209 68
imp 4204 4210
imp 4211 68
imp 4212 68
imp 4200 4213
imp 4214 68
imp 4215 68
imp 151 4216
imp 4217 68
imp 4218 68
all 4219
imp 4220 68
imp 4221 68
all 4222
imp 4223 68
imp 4224 68
all 4225
* 5 501
s 4227
+ 4228 1
= 4229 178
imp 4230 68
all 4231
imp 4232 68
+ 183 4227
= 101 4234
imp 4235 68
all 4236
imp 4237 68
imp 4238 68
imp 4233 4239
imp 4240 68
imp 171 4241
imp 156 4242
all 4243
all 4244
imp 4245 214
imp 4246 68
imp 4247 68
imp 151 4248
imp 4249 68
imp 4250 68
all 4251
imp 4252 68
imp 4253 68
all 4254
imp 4255 68
imp 4256 68
all 4257
imp 4258 68
spec 231 120 2728
mp 230 4260 2728
spec 4259 395 4261
+ 385 17
= 4263 378
* 1239 659
* 5 4265
s 4266
+ 4267 1
= 4268 178
imp 4269 68
all 4270
imp 4271 68
+ 183 4266
= 101 4273
imp 4274 68
all 4275
imp 4276 68
imp 4277 68
imp 4272 4278
imp 4279 68
imp 171 4280
imp 3973 4281
all 4282
all 4283
= 245 2875
imp 4285 68
all 4286
imp 4287 68
+ 2880 101
= 17 4289
imp 4290 68
all 4291
imp 4292 68
imp 4293 68
imp 4288 4294
imp 4295 68
imp 4296 68
imp 4284 4297
imp 4298 68
imp 4299 68
imp 151 4300
imp 4301 68
imp 4302 68
all 4303
imp 4304 68
imp 4305 68
all 4306
imp 4307 68
= 121 669
imp 4309 68
all 4310
imp 4311 68
imp 4312 1231
all 4313
all 4314
imp 4312 1235
all 4316
all 4317
= 197 3752
imp 4319 68
all 4320
imp 4321 68
imp 4322 555
imp 4323 68
imp 4324 68
all 4325
imp 4326 68
imp 4327 68
all 4328
imp 4329 68
imp 4330 68
all 4331
imp 4332 68
s 615
* 4334 5
s 4335
= 197 4336
imp 4337 68
all 4338
imp 4339 68
* 1 4336
+ 4341 86
= 17 4342
imp 4343 68
all 4344
imp 4345 68
imp 4346 68
imp 4340 4347
imp 4348 68
= 7 1561
imp 4350 68
all 4351
imp 4352 68
* 378 1811
+ 4354 172
s 4355
* 4356 2579
s 4357
= 245 4358
imp 4359 68
all 4360
imp 4361 68
v n32
* 1 4358
+ 4364 101
= 4363 4365
imp 4366 68
all 4367
imp 4368 68
imp 4369 68
imp 4362 4370
imp 4371 68
* 4356 2225
s 4373
= 197 4374
imp 4375 68
all 4376
imp 4377 68
* 1 4374
+ 4379 86
= 2415 4380
imp 4381 68
all 4382
imp 4383 68
imp 4384 68
imp 4378 4385
imp 4386 68
imp 4387 1260
imp 4388 68
imp 4389 68
imp 4372 4390
imp 4391 68
imp 4392 68
all 4393
imp 4394 68
imp 4395 68
all 4396
imp 4397 68
imp 4398 68
all 4399
imp 4400 68
imp 4401 68
all 4402
imp 4403 68
imp 4404 731
imp 4405 68
imp 4406 68
imp 614 4407
imp 4408 68
imp 4409 68
all 4410
imp 4411 68
imp 4412 68
all 4413
imp 4414 68
imp 4353 4415
all 4416
imp 4417 68
imp 4349 4418
imp 4419 68
imp 4420 68
imp 582 4421
imp 4422 68
imp 4423 68
all 4424
imp 4425 68
imp 4426 68
all 4427
imp 4428 68
imp 4387 1305
imp 4430 68
imp 4431 68
imp 4372 4432
imp 4433 68
imp 4434 68
all 4435
imp 4436 68
imp 4437 68
all 4438
imp 4439 68
imp 4440 68
all 4441
imp 4442 68
imp 4443 68
all 4444
imp 4445 68
imp 4446 731
imp 4447 68
imp 4448 68
imp 614 4449
imp 4450 68
imp 4451 68
all 4452
imp 4453 68
imp 4454 68
all 4455
imp 4456 68
imp 4353 4457
all 4458
imp 4459 68
imp 4349 4460
imp 4461 68
imp 4462 68
imp 582 4463
imp 4464 68
imp 4465 68
all 4466
imp 4467 68
imp 4468 68
all 4469
imp 4470 68
imp 4471 68
imp 4429 4472
imp 4473 68
imp 4474 68
all 4475
imp 4476 68
imp 3498 4477
all 4478
imp 4479 68
imp 4333 4480
imp 4481 68
imp 4482 68
imp 4318 4483
imp 4484 68
imp 4485 68
imp 4315 4486
imp 4487 68
imp 4488 68
all 4489
imp 4490 68
imp 4491 68
all 4492
imp 4493 68
imp 4494 68
all 4495
imp 4496 68
imp 4497 68
all 4498
imp 4499 68
imp 4500 68
imp 339 4501
imp 4502 68
imp 4503 68
imp 4308 4504
imp 4505 68
imp 4506 68
imp 4264 4507
imp 4508 68
imp 4509 68
imp 1118 4510
imp 4511 68
imp 4512 68
all 4513
imp 4514 68
imp 4515 68
all 4516
imp 4517 68
imp 4518 68
all 4519
imp 4520 68
imp 3147 4242
all 4522
all 4523
imp 4524 4213
imp 4525 68
imp 4526 68
imp 151 4527
imp 4528 68
imp 4529 68
all 4530
imp 4531 68
imp 4532 68
all 4533
imp 4534 68
imp 4535 68
all 4536
* 5 901
s 4538
+ 4539 1
= 4540 178
imp 4541 68
all 4542
imp 4543 68
+ 183 4538
= 101 4545
imp 4546 68
all 4547
imp 4548 68
imp 4549 68
imp 4544 4550
imp 4551 68
imp 171 4552
imp 156 4553
all 4554
all 4555
imp 4556 214
imp 4557 68
imp 4558 68
imp 151 4559
imp 4560 68
imp 4561 68
all 4562
imp 4563 68
imp 4564 68
all 4565
imp 4566 68
imp 4567 68
all 4568
imp 4569 68
spec 231 196 2728
mp 230 4571 2728
spec 4570 395 4572
+ 361 17
= 4574 385
* 674 1239
* 5 4576
s 4577
+ 4578 1
= 4579 178
imp 4580 68
all 4581
imp 4582 68
+ 183 4577
= 101 4584
imp 4585 68
all 4586
imp 4587 68
imp 4588 68
imp 4583 4589
imp 4590 68
imp 171 4591
imp 4312 4592
all 4593
all 4594
= 245 3171
imp 4596 68
all 4597
imp 4598 68
+ 3176 101
= 17 4600
imp 4601 68
all 4602
imp 4603 68
imp 4604 68
imp 4599 4605
imp 4606 68
imp 4607 68
imp 4595 4608
imp 4609 68
imp 4610 68
imp 151 4611
imp 4612 68
imp 4613 68
all 4614
imp 4615 68
imp 4616 68
all 4617
imp 4618 68
= 121 3752
imp 4620 68
all 4621
imp 4622 68
imp 4623 1231
all 4624
all 4625
imp 4623 1235
all 4627
all 4628
= 197 615
imp 4630 68
all 4631
imp 4632 68
imp 4633 555
imp 4634 68
imp 4635 68
all 4636
imp 4637 68
imp 4638 68
all 4639
imp 4640 68
imp 4641 68
all 4642
imp 4643 68
s 1561
* 4645 5
s 4646
= 197 4647
imp 4648 68
all 4649
imp 4650 68
* 1 4647
+ 4652 86
= 17 4653
imp 4654 68
all 4655
imp 4656 68
imp 4657 68
imp 4651 4658
imp 4659 68
= 7 636
imp 4661 68
all 4662
imp 4663 68
* 378 2020
+ 4665 172
s 4666
* 4667 4363
s 4668
= 245 4669
imp 4670 68
all 4671
imp 4672 68
v n33
* 1 4669
+ 4675 101
= 4674 4676
imp 4677 68
all 4678
imp 4679 68
imp 4680 68
imp 4673 4681
imp 4682 68
* 4667 2415
s 4684
= 197 4685
imp 4686 68
all 4687
imp 4688 68
* 1 4685
+ 4690 86
= 2579 4691
imp 4692 68
all 4693
imp 4694 68
imp 4695 68
imp 4689 4696
imp 4697 68
imp 4698 1260
imp 4699 68
imp 4700 68
imp 4683 4701
imp 4702 68
imp 4703 68
all 4704
imp 4705 68
imp 4706 68
all 4707
imp 4708 68
imp 4709 68
all 4710
imp 4711 68
imp 4712 68
all 4713
imp 4714 68
imp 4715 731
imp 4716 68
imp 4717 68
imp 614 4718
imp 4719 68
imp 4720 68
all 4721
imp 4722 68
imp 4723 68
all 4724
imp 4725 68
imp 4664 4726
all 4727
imp 4728 68
imp 4660 4729
imp 4730 68
imp 4731 68
imp 582 4732
imp 4733 68
imp 4734 68
all 4735
imp 4736 68
imp 4737 68
all 4738
imp 4739 68
imp 4698 1305
imp 4741 68
imp 4742 68
imp 4683 4743
imp 4744 68
imp 4745 68
all 4746
imp 4747 68
imp 4748 68
all 4749
imp 4750 68
imp 4751 68
all 4752
imp 4753 68
imp 4754 68
all 4755
imp 4756 68
imp 4757 731
imp 4758 68
imp 4759 68
imp 614 4760
imp 4761 68
imp 4762 68
all 4763
imp 4764 68
imp 4765 68
all 4766
imp 4767 68
imp 4664 4768
all 4769
imp 4770 68
imp 4660 4771
imp 4772 68
imp 4773 68
imp 582 4774
imp 4775 68
imp 4776 68
all 4777
imp 4778 68
imp 4779 68
all 4780
imp 4781 68
imp 4782 68
imp 4740 4783
imp 4784 68
imp 4785 68
all 4786
imp 4787 68
imp 3756 4788
all 4789
imp 4790 68
imp 4644 4791
imp 4792 68
imp 4793 68
imp 4629 4794
imp 4795 68
imp 4796 68
imp 4626 4797
imp 4798 68
imp 4799 68
all 4800
imp 4801 68
imp 4802 68
all 4803
imp 4804 68
imp 4805 68
all 4806
imp 4807 68
imp 4808 68
all 4809
imp 4810 68
imp 4811 68
imp 339 4812
imp 4813 68
imp 4814 68
imp 4619 4815
imp 4816 68
imp 4817 68
imp 4575 4818
imp 4819 68
imp 4820 68
imp 1118 4821
imp 4822 68
imp 4823 68
all 4824
imp 4825 68
imp 4826 68
all 4827
imp 4828 68
imp 4829 68
all 4830
imp 4831 68
* 3926 349
s 4833
* 5 4834
s 4835
+ 4836 1
= 4837 178
imp 4838 68
all 4839
imp 4840 68
+ 183 4835
= 101 4842
imp 4843 68
all 4844
imp 4845 68
imp 4846 68
imp 4841 4847
imp 4848 68
imp 171 4849
imp 3714 4850
all 4851
all 4852
imp 1556 68
imp 4853 4854
imp 4855 68
imp 4856 68
imp 151 4857
imp 4858 68
imp 4859 68
all 4860
imp 4861 68
imp 4862 68
all 4863
imp 4864 68
imp 4865 68
all 4866
* 4265 378
s 4868
* 5 4869
s 4870
+ 4871 1
= 4872 178
imp 4873 68
all 4874
imp 4875 68
+ 183 4870
= 101 4877
imp 4878 68
all 4879
imp 4880 68
imp 4881 68
imp 4876 4882
imp 4883 68
imp 171 4884
imp 156 4885
all 4886
all 4887
imp 4888 214
imp 4889 68
imp 4890 68
imp 151 4891
imp 4892 68
imp 4893 68
all 4894
imp 4895 68
imp 4896 68
all 4897
imp 4898 68
imp 4899 68
all 4900
imp 4901 68
* 427 101
s 4903
spec 231 4904 2728
mp 230 4905 2728
spec 4902 349 4906
+ 368 17
= 4908 361
* 669 674
* 5 4910
s 4911
+ 4912 1
= 4913 178
imp 4914 68
all 4915
imp 4916 68
+ 183 4911
= 101 4918
imp 4919 68
all 4920
imp 4921 68
imp 4922 68
imp 4917 4923
imp 4924 68
imp 171 4925
imp 4623 4926
all 4927
all 4928
= 245 3481
imp 4930 68
all 4931
imp 4932 68
+ 3486 101
= 17 4934
imp 4935 68
all 4936
imp 4937 68
imp 4938 68
imp 4933 4939
imp 4940 68
imp 4941 68
imp 4929 4942
imp 4943 68
imp 4944 68
imp 151 4945
imp 4946 68
imp 4947 68
all 4948
imp 4949 68
imp 4950 68
all 4951
imp 4952 68
= 121 615
imp 4954 68
all 4955
imp 4956 68
imp 4957 1231
all 4958
all 4959
imp 4957 1235
all 4961
all 4962
= 197 1561
imp 4964 68
all 4965
imp 4966 68
imp 4967 555
imp 4968 68
imp 4969 68
all 4970
imp 4971 68
imp 4972 68
all 4973
imp 4974 68
imp 4975 68
all 4976
imp 4977 68
s 636
* 4979 5
s 4980
= 197 4981
imp 4982 68
all 4983
imp 4984 68
* 1 4981
+ 4986 86
= 17 4987
imp 4988 68
all 4989
imp 4990 68
imp 4991 68
imp 4985 4992
imp 4993 68
= 7 643
imp 4995 68
all 4996
imp 4997 68
* 378 2225
+ 4999 172
s 5000
* 5001 4674
s 5002
= 245 5003
imp 5004 68
all 5005
imp 5006 68
v n34
* 1 5003
+ 5009 101
= 5008 5010
imp 5011 68
all 5012
imp 5013 68
imp 5014 68
imp 5007 5015
imp 5016 68
* 5001 2579
s 5018
= 197 5019
imp 5020 68
all 5021
imp 5022 68
* 1 5019
+ 5024 86
= 4363 5025
imp 5026 68
all 5027
imp 5028 68
imp 5029 68
imp 5023 5030
imp 5031 68
imp 5032 1260
imp 5033 68
imp 5034 68
imp 5017 5035
imp 5036 68
imp 5037 68
all 5038
imp 5039 68
imp 5040 68
all 5041
imp 5042 68
imp 5043 68
all 5044
imp 5045 68
imp 5046 68
all 5047
imp 5048 68
imp 5049 731
imp 5050 68
imp 5051 68
imp 614 5052
imp 5053 68
imp 5054 68
all 5055
imp 5056 68
imp 5057 68
all 5058
imp 5059 68
imp 4998 5060
all 5061
imp 5062 68
imp 4994 5063
imp 5064 68
imp 5065 68
imp 582 5066
imp 5067 68
imp 5068 68
all 5069
imp 5070 68
imp 5071 68
all 5072
imp 5073 68
imp 5032 1305
imp 5075 68
imp 5076 68
imp 5017 5077
imp 5078 68
imp 5079 68
all 5080
imp 5081 68
imp 5082 68
all 5083
imp 5084 68
imp 5085 68
all 5086
imp 5087 68
imp 5088 68
all 5089
imp 5090 68
imp 5091 731
imp 5092 68
imp 5093 68
imp 614 5094
imp 5095 68
imp 5096 68
all 5097
imp 5098 68
imp 5099 68
all 5100
imp 5101 68
imp 4998 5102
all 5103
imp 5104 68
imp 4994 5105
imp 5106 68
imp 5107 68
imp 582 5108
imp 5109 68
imp 5110 68
all 5111
imp 5112 68
imp 5113 68
all 5114
imp 5115 68
imp 5116 68
imp 5074 5117
imp 5118 68
imp 5119 68
all 5120
imp 5121 68
imp 4014 5122
all 5123
imp 5124 68
imp 4978 5125
imp 5126 68
imp 5127 68
imp 4963 5128
imp 5129 68
imp 5130 68
imp 4960 5131
imp 5132 68
imp 5133 68
all 5134
imp 5135 68
imp 5136 68
all 5137
imp 5138 68
imp 5139 68
all 5140
imp 5141 68
imp 5142 68
all 5143
imp 5144 68
imp 5145 68
imp 339 5146
imp 5147 68
imp 5148 68
imp 4953 5149
imp 5150 68
imp 5151 68
imp 4909 5152
imp 5153 68
imp 5154 68
imp 1118 5155
imp 5156 68
imp 5157 68
all 5158
imp 5159 68
imp 5160 68
all 5161
imp 5162 68
imp 5163 68
all 5164
imp 5165 68
+ 361 237
= 5167 385
imp 3714 192
all 5169
all 5170
imp 5171 3958
imp 5172 68
imp 5173 68
imp 151 5174
imp 5175 68
imp 5176 68
all 5177
imp 5178 68
imp 5179 68
all 5180
imp 5181 68
imp 3714 289
all 5183
all 5184
imp 5185 4854
imp 5186 68
imp 5187 68
imp 151 5188
imp 5189 68
imp 5190 68
all 5191
imp 5192 68
imp 5193 68
all 5194
imp 5195 68
imp 5196 328
imp 5197 68
imp 5198 68
imp 5182 5199
imp 5200 68
imp 5201 68
all 5202
imp 5203 68
imp 5204 68
all 5205
imp 5206 68
imp 5207 4812
imp 5208 68
imp 5209 68
imp 4619 5210
imp 5211 68
imp 5212 68
imp 5168 5213
imp 5214 68
imp 5215 68
imp 874 5216
imp 5217 68
imp 5218 68
all 5219
imp 5220 68
imp 5221 68
all 5222
imp 5223 68
spec 5164 172 2728
= 129 237
imp 5226 68
all 5227
imp 5228 68
+ 385 395
= 5230 378
+ 901 1
= 5232 2875
imp 5233 68
all 5234
imp 5235 68
+ 2880 349
= 17 5237
imp 5238 68
all 5239
imp 5240 68
imp 5241 68
imp 5236 5242
imp 5243 68
imp 5244 68
imp 4284 5245
imp 5246 68
imp 5247 68
imp 151 5248
imp 5249 68
imp 5250 68
all 5251
imp 5252 68
imp 5253 68
all 5254
imp 5255 68
imp 3457 192
all 5257
all 5258
imp 5259 3699
imp 5260 68
imp 5261 68
imp 151 5262
imp 5263 68
imp 5264 68
all 5265
imp 5266 68
imp 5267 68
all 5268
imp 5269 68
imp 3457 289
all 5271
all 5272
imp 598 68
imp 5273 5274
imp 5275 68
imp 5276 68
imp 151 5277
imp 5278 68
imp 5279 68
all 5280
imp 5281 68
imp 5282 68
all 5283
imp 5284 68
= 25 349
imp 5286 68
all 5287
imp 5288 68
= 5232 5
imp 5290 68
all 5291
imp 5292 68
imp 5293 68
imp 5289 5294
imp 5295 68
imp 5296 68
imp 5285 5297
imp 5298 68
imp 5299 68
imp 5270 5300
imp 5301 68
imp 5302 68
all 5303
imp 5304 68
imp 5305 68
all 5306
imp 5307 68
imp 5308 4501
imp 5309 68
imp 5310 68
imp 5256 5311
imp 5312 68
imp 5313 68
imp 5231 5314
imp 5315 68
imp 5316 68
imp 5229 5317
imp 5318 68
imp 5319 68
all 5320
imp 5321 68
spec 5222 152 2728
= 129 395
imp 5324 68
all 5325
imp 5326 68
+ 378 172
= 5328 349
+ 501 1
= 5330 1543
imp 5331 68
all 5332
imp 5333 68
+ 1548 237
= 17 5335
imp 5336 68
all 5337
imp 5338 68
imp 5339 68
imp 5334 5340
imp 5341 68
imp 5342 68
imp 3945 5343
imp 5344 68
imp 5345 68
imp 151 5346
imp 5347 68
imp 5348 68
all 5349
imp 5350 68
imp 5351 68
all 5352
imp 5353 68
* 5 385
s 5355
+ 5356 1
= 5357 178
imp 5358 68
all 5359
imp 5360 68
+ 183 5355
= 101 5362
imp 5363 68
all 5364
imp 5365 68
imp 5366 68
imp 5361 5367
imp 5368 68
imp 171 5369
imp 3147 5370
all 5371
all 5372
imp 5373 3442
imp 5374 68
imp 5375 68
imp 151 5376
imp 5377 68
imp 5378 68
all 5379
imp 5380 68
imp 5381 68
all 5382
imp 5383 68
* 5 3426
s 5385
+ 5386 1
= 5387 178
imp 5388 68
all 5389
imp 5390 68
+ 183 5385
= 101 5392
imp 5393 68
all 5394
imp 5395 68
imp 5396 68
imp 5391 5397
imp 5398 68
imp 171 5399
imp 3147 5400
all 5401
all 5402
imp 5403 4213
imp 5404 68
imp 5405 68
imp 151 5406
imp 5407 68
imp 5408 68
all 5409
imp 5410 68
imp 5411 68
all 5412
imp 5413 68
= 25 237
imp 5415 68
all 5416
imp 5417 68
= 5330 5
imp 5419 68
all 5420
imp 5421 68
imp 5422 68
imp 5418 5423
imp 5424 68
imp 5425 68
imp 5414 5426
imp 5427 68
imp 5428 68
imp 5384 5429
imp 5430 68
imp 5431 68
all 5432
imp 5433 68
imp 5434 68
all 5435
imp 5436 68
= 7 3426
imp 5438 68
all 5439
imp 5440 68
imp 500 5441
imp 3973 5442
all 5443
all 5444
imp 171 5441
imp 3973 5446
all 5447
all 5448
= 25 1561
imp 5450 68
all 5451
imp 5452 68
= 8 615
imp 5453 5454
+ 1561 1
= 5456 17
imp 5457 68
all 5458
imp 5459 68
imp 5460 682
imp 5461 68
imp 5455 5462
imp 5463 68
imp 5464 689
imp 5465 68
imp 5466 68
imp 668 5467
imp 5468 68
imp 5469 68
imp 4047 5470
imp 5471 68
imp 5472 68
imp 4032 5473
imp 5474 68
imp 5475 68
all 5476
imp 5477 68
imp 5478 68
all 5479
imp 5480 68
imp 5481 68
all 5482
imp 5483 68
imp 5484 68
all 5485
imp 5486 68
imp 5487 731
imp 5488 68
imp 5489 68
imp 614 5490
imp 5491 68
imp 5492 68
all 5493
imp 5494 68
imp 5495 68
all 5496
imp 5497 68
imp 4014 5498
all 5499
imp 5500 68
imp 4010 5501
imp 5502 68
imp 5503 68
imp 582 5504
imp 5505 68
imp 5506 68
all 5507
imp 5508 68
imp 5509 68
all 5510
imp 5511 68
imp 771 5467
imp 5513 68
imp 5514 68
imp 4047 5515
imp 5516 68
imp 5517 68
imp 4032 5518
imp 5519 68
imp 5520 68
all 5521
imp 5522 68
imp 5523 68
all 5524
imp 5525 68
imp 5526 68
all 5527
imp 5528 68
imp 5529 68
all 5530
imp 5531 68
imp 5532 731
imp 5533 68
imp 5534 68
imp 614 5535
imp 5536 68
imp 5537 68
all 5538
imp 5539 68
imp 5540 68
all 5541
imp 5542 68
imp 4014 5543
all 5544
imp 5545 68
imp 4010 5546
imp 5547 68
imp 5548 68
imp 582 5549
imp 5550 68
imp 5551 68
all 5552
imp 5553 68
imp 5554 68
all 5555
imp 5556 68
imp 5557 68
imp 5512 5558
imp 5559 68
imp 5560 68
all 5561
imp 5562 68
imp 3188 5563
all 5564
imp 5565 68
imp 3994 5566
imp 5567 68
imp 5568 68
imp 5449 5569
imp 5570 68
imp 5571 68
imp 5445 5572
imp 5573 68
imp 5574 68
all 5575
imp 5576 68
imp 5577 68
all 5578
imp 5579 68
imp 5580 68
all 5581
imp 5582 68
imp 5583 68
all 5584
imp 5585 68
imp 5586 68
imp 5437 5587
imp 5588 68
imp 5589 68
imp 5354 5590
imp 5591 68
imp 5592 68
imp 5329 5593
imp 5594 68
imp 5595 68
imp 5327 5596
imp 5597 68
spec 5320 485 2728
mp 5327 2728 2728
mp 5329 2728 2728
mp 5354 2728 2728
mp 5437 2728 2728
imp 3457 4553
all 5604
all 5605
imp 5606 3699
imp 5607 68
imp 5608 68
imp 151 5609
imp 5610 68
imp 5611 68
all 5612
imp 5613 68
imp 5614 68
all 5615
imp 5616 68
= 245 1239
imp 5618 68
all 5619
imp 5620 68
* 101 659
+ 5622 86
s 5623
* 5624 3752
s 5625
= 121 5626
imp 5627 68
all 5628
imp 5629 68
* 1 5626
+ 5631 17
= 615 5632
imp 5633 68
all 5634
imp 5635 68
imp 5636 68
imp 5630 5637
imp 5638 68
* 5624 674
s 5640
= 7 5641
imp 5642 68
all 5643
imp 5644 68
* 1 5641
+ 5646 5
= 669 5647
imp 5648 68
all 5649
imp 5650 68
imp 5651 68
imp 5645 5652
imp 5653 68
= 19 368
imp 5655 68
all 5656
imp 5657 68
imp 5658 401
imp 5659 68
imp 5654 5660
imp 5639 5661
imp 3157 5662
imp 5621 5663
all 5664
all 5665
all 5666
all 5667
= 245 674
imp 5669 68
all 5670
imp 5671 68
* 101 1239
+ 5673 86
s 5674
* 5675 615
s 5676
= 121 5677
imp 5678 68
all 5679
imp 5680 68
* 1 5677
+ 5682 17
= 1561 5683
imp 5684 68
all 5685
imp 5686 68
imp 5687 68
imp 5681 5688
imp 5689 68
* 5675 669
s 5691
= 7 5692
imp 5693 68
all 5694
imp 5695 68
* 1 5692
+ 5697 5
= 3752 5698
imp 5699 68
all 5700
imp 5701 68
imp 5702 68
imp 5696 5703
imp 5704 68
= 19 659
imp 5706 68
all 5707
imp 5708 68
imp 5709 401
imp 5710 68
imp 5705 5711
imp 5690 5712
imp 3467 5713
imp 5672 5714
all 5715
all 5716
all 5717
all 5718
* 5 3116
s 5720
+ 5721 1
= 5722 178
imp 5723 68
all 5724
imp 5725 68
+ 183 5720
= 101 5727
imp 5728 68
all 5729
imp 5730 68
imp 5731 68
imp 5726 5732
imp 5733 68
imp 171 5734
imp 3714 5735
all 5736
all 5737
= 978 1543
imp 5739 68
all 5740
imp 5741 68
+ 1548 485
= 17 5743
imp 5744 68
all 5745
imp 5746 68
imp 5747 68
imp 5742 5748
imp 5749 68
imp 5750 68
imp 5738 5751
imp 5752 68
imp 5753 68
imp 151 5754
imp 5755 68
imp 5756 68
all 5757
imp 5758 68
imp 5759 68
all 5760
imp 5761 68
imp 3973 4885
all 5763
all 5764
imp 2888 68
imp 5765 5766
imp 5767 68
imp 5768 68
imp 151 5769
imp 5770 68
imp 5771 68
all 5772
imp 5773 68
imp 5774 68
all 5775
imp 5776 68
= 7 86
imp 5778 68
all 5779
imp 5780 68
= 7 583
imp 5782 68
all 5783
imp 5784 68
imp 500 5785
imp 4312 5786
all 5787
all 5788
imp 171 5785
imp 4312 5790
all 5791
all 5792
= 25 636
imp 5794 68
all 5795
imp 5796 68
= 8 1561
imp 5797 5798
+ 636 1
= 5800 17
imp 5801 68
all 5802
imp 5803 68
imp 5804 682
imp 5805 68
imp 5799 5806
imp 5807 68
imp 5808 689
imp 5809 68
imp 5810 68
imp 668 5811
imp 5812 68
imp 5813 68
imp 4387 5814
imp 5815 68
imp 5816 68
imp 4372 5817
imp 5818 68
imp 5819 68
all 5820
imp 5821 68
imp 5822 68
all 5823
imp 5824 68
imp 5825 68
all 5826
imp 5827 68
imp 5828 68
all 5829
imp 5830 68
imp 5831 731
imp 5832 68
imp 5833 68
imp 614 5834
imp 5835 68
imp 5836 68
all 5837
imp 5838 68
imp 5839 68
all 5840
imp 5841 68
imp 4353 5842
all 5843
imp 5844 68
imp 4349 5845
imp 5846 68
imp 5847 68
imp 582 5848
imp 5849 68
imp 5850 68
all 5851
imp 5852 68
imp 5853 68
all 5854
imp 5855 68
imp 771 5811
imp 5857 68
imp 5858 68
imp 4387 5859
imp 5860 68
imp 5861 68
imp 4372 5862
imp 5863 68
imp 5864 68
all 5865
imp 5866 68
imp 5867 68
all 5868
imp 5869 68
imp 5870 68
all 5871
imp 5872 68
imp 5873 68
all 5874
imp 5875 68
imp 5876 731
imp 5877 68
imp 5878 68
imp 614 5879
imp 5880 68
imp 5881 68
all 5882
imp 5883 68
imp 5884 68
all 5885
imp 5886 68
imp 4353 5887
all 5888
imp 5889 68
imp 4349 5890
imp 5891 68
imp 5892 68
imp 582 5893
imp 5894 68
imp 5895 68
all 5896
imp 5897 68
imp 5898 68
all 5899
imp 5900 68
imp 5901 68
imp 5856 5902
imp 5903 68
imp 5904 68
all 5905
imp 5906 68
imp 3498 5907
all 5908
imp 5909 68
imp 4333 5910
imp 5911 68
imp 5912 68
imp 5793 5913
imp 5914 68
imp 5915 68
imp 5789 5916
imp 5917 68
imp 5918 68
all 5919
imp 5920 68
imp 5921 68
all 5922
imp 5923 68
imp 5924 68
all 5925
imp 5926 68
imp 5927 68
all 5928
imp 5929 68
imp 5781 5930
imp 5777 5931
imp 5762 5932
imp 5719 5933
imp 859 5934
= 245 669
imp 5936 68
all 5937
imp 5938 68
* 101 674
+ 5940 86
s 5941
* 5942 1561
s 5943
= 121 5944
imp 5945 68
all 5946
imp 5947 68
* 1 5944
+ 5949 17
= 636 5950
imp 5951 68
all 5952
imp 5953 68
imp 5954 68
imp 5948 5955
imp 5956 68
* 5942 3752
s 5958
= 7 5959
imp 5960 68
all 5961
imp 5962 68
* 1 5959
+ 5964 5
= 615 5965
imp 5966 68
all 5967
imp 5968 68
imp 5969 68
imp 5963 5970
imp 5971 68
= 19 1239
imp 5973 68
all 5974
imp 5975 68
imp 5976 401
imp 5977 68
imp 5972 5978
imp 5957 5979
imp 3724 5980
imp 5939 5981
all 5982
all 5983
all 5984
all 5985
imp 3973 5400
all 5987
all 5988
imp 5989 4297
imp 5990 68
imp 5991 68
imp 151 5992
imp 5993 68
imp 5994 68
all 5995
imp 5996 68
imp 5997 68
all 5998
imp 5999 68
* 4576 385
s 6001
* 5 6002
s 6003
+ 6004 1
= 6005 178
imp 6006 68
all 6007
imp 6008 68
+ 183 6003
= 101 6010
imp 6011 68
all 6012
imp 6013 68
imp 6014 68
imp 6009 6015
imp 6016 68
imp 171 6017
imp 4312 6018
all 6019
all 6020
imp 3184 68
imp 6021 6022
imp 6023 68
imp 6024 68
imp 151 6025
imp 6026 68
imp 6027 68
all 6028
imp 6029 68
imp 6030 68
all 6031
imp 6032 68
= 7 1541
imp 6034 68
all 6035
imp 6036 68
imp 500 6037
imp 4623 6038
all 6039
all 6040
imp 171 6037
imp 4623 6042
all 6043
all 6044
= 25 643
imp 6046 68
all 6047
imp 6048 68
= 8 636
imp 6049 6050
+ 643 1
= 6052 17
imp 6053 68
all 6054
imp 6055 68
imp 6056 682
imp 6057 68
imp 6051 6058
imp 6059 68
imp 6060 689
imp 6061 68
imp 6062 68
imp 668 6063
imp 6064 68
imp 6065 68
imp 4698 6066
imp 6067 68
imp 6068 68
imp 4683 6069
imp 6070 68
imp 6071 68
all 6072
imp 6073 68
imp 6074 68
all 6075
imp 6076 68
imp 6077 68
all 6078
imp 6079 68
imp 6080 68
all 6081
imp 6082 68
imp 6083 731
imp 6084 68
imp 6085 68
imp 614 6086
imp 6087 68
imp 6088 68
all 6089
imp 6090 68
imp 6091 68
all 6092
imp 6093 68
imp 4664 6094
all 6095
imp 6096 68
imp 4660 6097
imp 6098 68
imp 6099 68
imp 582 6100
imp 6101 68
imp 6102 68
all 6103
imp 6104 68
imp 6105 68
all 6106
imp 6107 68
imp 771 6063
imp 6109 68
imp 6110 68
imp 4698 6111
imp 6112 68
imp 6113 68
imp 4683 6114
imp 6115 68
imp 6116 68
all 6117
imp 6118 68
imp 6119 68
all 6120
imp 6121 68
imp 6122 68
all 6123
imp 6124 68
imp 6125 68
all 6126
imp 6127 68
imp 6128 731
imp 6129 68
imp 6130 68
imp 614 6131
imp 6132 68
imp 6133 68
all 6134
imp 6135 68
imp 6136 68
all 6137
imp 6138 68
imp 4664 6139
all 6140
imp 6141 68
imp 4660 6142
imp 6143 68
imp 6144 68
imp 582 6145
imp 6146 68
imp 6147 68
all 6148
imp 6149 68
imp 6150 68
all 6151
imp 6152 68
imp 6153 68
imp 6108 6154
imp 6155 68
imp 6156 68
all 6157
imp 6158 68
imp 3756 6159
all 6160
imp 6161 68
imp 4644 6162
imp 6163 68
imp 6164 68
imp 6045 6165
imp 6166 68
imp 6167 68
imp 6041 6168
imp 6169 68
imp 6170 68
all 6171
imp 6172 68
imp 6173 68
all 6174
imp 6175 68
imp 6176 68
all 6177
imp 6178 68
imp 6179 68
all 6180
imp 6181 68
imp 480 6182
imp 6033 6183
imp 6000 6184
imp 5986 6185
imp 859 6186
all 6187
= 245 3752
imp 6189 68
all 6190
imp 6191 68
* 101 669
+ 6193 86
s 6194
* 6195 636
s 6196
= 121 6197
imp 6198 68
all 6199
imp 6200 68
* 1 6197
+ 6202 17
= 643 6203
imp 6204 68
all 6205
imp 6206 68
imp 6207 68
imp 6201 6208
imp 6209 68
* 6195 615
s 6211
= 7 6212
imp 6213 68
all 6214
imp 6215 68
* 1 6212
+ 6217 5
= 1561 6218
imp 6219 68
all 6220
imp 6221 68
imp 6222 68
imp 6216 6223
imp 6224 68
= 19 674
imp 6226 68
all 6227
imp 6228 68
imp 6229 401
imp 6230 68
imp 6225 6231
imp 6210 6232
imp 3983 6233
imp 6192 6234
all 6235
all 6236
all 6237
all 6238
imp 4312 289
all 6240
all 6241
imp 6242 4608
imp 6243 68
imp 6244 68
imp 151 6245
imp 6246 68
imp 6247 68
all 6248
imp 6249 68
imp 6250 68
all 6251
imp 6252 68
* 4910 172
s 6254
* 5 6255
s 6256
+ 6257 1
= 6258 178
imp 6259 68
all 6260
imp 6261 68
+ 183 6256
= 101 6263
imp 6264 68
all 6265
imp 6266 68
imp 6267 68
imp 6262 6268
imp 6269 68
imp 171 6270
imp 4623 6271
all 6272
all 6273
imp 3494 68
imp 6274 6275
imp 6276 68
imp 6277 68
imp 151 6278
imp 6279 68
imp 6280 68
all 6281
imp 6282 68
imp 6283 68
all 6284
imp 6285 68
imp 4957 506
all 6287
all 6288
imp 4957 510
all 6290
all 6291
imp 5032 695
imp 6293 68
imp 6294 68
imp 5017 6295
imp 6296 68
imp 6297 68
all 6298
imp 6299 68
imp 6300 68
all 6301
imp 6302 68
imp 6303 68
all 6304
imp 6305 68
imp 6306 68
all 6307
imp 6308 68
imp 6309 731
imp 6310 68
imp 6311 68
imp 614 6312
imp 6313 68
imp 6314 68
all 6315
imp 6316 68
imp 6317 68
all 6318
imp 6319 68
imp 4998 6320
all 6321
imp 6322 68
imp 4994 6323
imp 6324 68
imp 6325 68
imp 582 6326
imp 6327 68
imp 6328 68
all 6329
imp 6330 68
imp 6331 68
all 6332
imp 6333 68
imp 5032 774
imp 6335 68
imp 6336 68
imp 5017 6337
imp 6338 68
imp 6339 68
all 6340
imp 6341 68
imp 6342 68
all 6343
imp 6344 68
imp 6345 68
all 6346
imp 6347 68
imp 6348 68
all 6349
imp 6350 68
imp 6351 731
imp 6352 68
imp 6353 68
imp 614 6354
imp 6355 68
imp 6356 68
all 6357
imp 6358 68
imp 6359 68
all 6360
imp 6361 68
imp 4998 6362
all 6363
imp 6364 68
imp 4994 6365
imp 6366 68
imp 6367 68
imp 582 6368
imp 6369 68
imp 6370 68
all 6371
imp 6372 68
imp 6373 68
all 6374
imp 6375 68
imp 6376 68
imp 6334 6377
imp 6378 68
imp 6379 68
all 6380
imp 6381 68
imp 4014 6382
all 6383
imp 6384 68
imp 4978 6385
imp 6386 68
imp 6387 68
imp 6292 6388
imp 6389 68
imp 6390 68
imp 6289 6391
imp 6392 68
imp 6393 68
all 6394
imp 6395 68
imp 6396 68
all 6397
imp 6398 68
imp 6399 68
all 6400
imp 6401 68
imp 6402 68
all 6403
imp 6404 68
imp 480 6405
imp 6286 6406
imp 6253 6407
imp 6239 6408
imp 859 6409
all 6410
all 6411
= 245 615
imp 6413 68
all 6414
imp 6415 68
* 101 3752
+ 6417 86
s 6418
* 6419 643
s 6420
= 121 6421
imp 6422 68
all 6423
imp 6424 68
* 1 6421
+ 6426 17
= 619 6427
imp 6428 68
all 6429
imp 6430 68
imp 6431 68
imp 6425 6432
imp 6433 68
* 6419 1561
s 6435
= 7 6436
imp 6437 68
all 6438
imp 6439 68
* 1 6436
+ 6441 5
= 636 6442
imp 6443 68
all 6444
imp 6445 68
imp 6446 68
imp 6440 6447
imp 6448 68
imp 6449 403
imp 6434 6450
imp 4322 6451
imp 6416 6452
all 6453
all 6454
all 6455
all 6456
imp 4623 289
all 6458
all 6459
imp 6460 4942
imp 6461 68
imp 6462 68
imp 151 6463
imp 6464 68
imp 6465 68
all 6466
imp 6467 68
imp 6468 68
all 6469
imp 6470 68
* 3752 395
* 6472 172
s 6473
* 5 6474
s 6475
+ 6476 1
= 6477 178
imp 6478 68
all 6479
imp 6480 68
+ 183 6475
= 101 6482
imp 6483 68
all 6484
imp 6485 68
imp 6486 68
imp 6481 6487
imp 6488 68
imp 171 6489
imp 4957 6490
all 6491
all 6492
imp 3751 68
imp 6493 6494
imp 6495 68
imp 6496 68
imp 151 6497
imp 6498 68
imp 6499 68
all 6500
imp 6501 68
imp 6502 68
all 6503
imp 6504 68
= 121 1561
imp 6506 68
all 6507
imp 6508 68
imp 6509 506
all 6510
all 6511
imp 6509 510
all 6513
all 6514
= 197 636
imp 6516 68
all 6517
imp 6518 68
imp 6519 555
imp 6520 68
imp 6521 68
all 6522
imp 6523 68
imp 6524 68
all 6525
imp 6526 68
imp 6527 68
all 6528
imp 6529 68
s 643
* 6531 5
s 6532
= 197 6533
imp 6534 68
all 6535
imp 6536 68
* 1 6533
+ 6538 86
= 17 6539
imp 6540 68
all 6541
imp 6542 68
imp 6543 68
imp 6537 6544
imp 6545 68
= 7 619
imp 6547 68
all 6548
imp 6549 68
* 378 2415
+ 6551 172
s 6552
* 6553 5008
s 6554
= 245 6555
imp 6556 68
all 6557
imp 6558 68
v n35
* 1 6555
+ 6561 101
= 6560 6562
imp 6563 68
all 6564
imp 6565 68
imp 6566 68
imp 6559 6567
imp 6568 68
* 6553 4363
s 6570
= 197 6571
imp 6572 68
all 6573
imp 6574 68
* 1 6571
+ 6576 86
= 4674 6577
imp 6578 68
all 6579
imp 6580 68
imp 6581 68
imp 6575 6582
imp 6583 68
imp 6584 695
imp 6585 68
imp 6586 68
imp 6569 6587
imp 6588 68
imp 6589 68
all 6590
imp 6591 68
imp 6592 68
all 6593
imp 6594 68
imp 6595 68
all 6596
imp 6597 68
imp 6598 68
all 6599
imp 6600 68
imp 6601 731
imp 6602 68
imp 6603 68
imp 614 6604
imp 6605 68
imp 6606 68
all 6607
imp 6608 68
imp 6609 68
all 6610
imp 6611 68
imp 6550 6612
all 6613
imp 6614 68
imp 6546 6615
imp 6616 68
imp 6617 68
imp 582 6618
imp 6619 68
imp 6620 68
all 6621
imp 6622 68
imp 6623 68
all 6624
imp 6625 68
imp 6584 774
imp 6627 68
imp 6628 68
imp 6569 6629
imp 6630 68
imp 6631 68
all 6632
imp 6633 68
imp 6634 68
all 6635
imp 6636 68
imp 6637 68
all 6638
imp 6639 68
imp 6640 68
all 6641
imp 6642 68
imp 6643 731
imp 6644 68
imp 6645 68
imp 614 6646
imp 6647 68
imp 6648 68
all 6649
imp 6650 68
imp 6651 68
all 6652
imp 6653 68
imp 6550 6654
all 6655
imp 6656 68
imp 6546 6657
imp 6658 68
imp 6659 68
imp 582 6660
imp 6661 68
imp 6662 68
all 6663
imp 6664 68
imp 6665 68
all 6666
imp 6667 68
imp 6668 68
imp 6626 6669
imp 6670 68
imp 6671 68
all 6672
imp 6673 68
imp 4353 6674
all 6675
imp 6676 68
imp 6530 6677
imp 6678 68
imp 6679 68
imp 6515 6680
imp 6681 68
imp 6682 68
imp 6512 6683
imp 6684 68
imp 6685 68
all 6686
imp 6687 68
imp 6688 68
all 6689
imp 6690 68
imp 6691 68
all 6692
imp 6693 68
imp 6694 68
all 6695
imp 6696 68
imp 480 6697
imp 6505 6698
imp 6471 6699
imp 6457 6700
imp 859 6701
all 6702
all 6703
all 6704
= 245 1561
imp 6706 68
all 6707
imp 6708 68
* 360 619
s 6710
= 121 6711
imp 6712 68
all 6713
imp 6714 68
* 1 6711
+ 6716 17
= 626 6717
imp 6718 68
all 6719
imp 6720 68
imp 6721 68
imp 6715 6722
imp 6723 68
* 360 636
s 6725
= 7 6726
imp 6727 68
all 6728
imp 6729 68
* 1 6726
+ 6731 5
= 643 6732
imp 6733 68
all 6734
imp 6735 68
imp 6736 68
imp 6730 6737
imp 6738 68
imp 6739 403
imp 6724 6740
imp 357 6741
imp 6709 6742
all 6743
all 6744
all 6745
all 6746
imp 6509 445
all 6748
all 6749
imp 4010 68
imp 6750 6751
imp 6752 68
imp 6753 68
imp 151 6754
imp 6755 68
imp 6756 68
all 6757
imp 6758 68
imp 6759 68
all 6760
imp 6761 68
* 618 6560
s 6763
= 245 6764
imp 6765 68
all 6766
imp 6767 68
v n36
* 1 6764
+ 6770 101
= 6769 6771
imp 6772 68
all 6773
imp 6774 68
imp 6775 68
imp 6768 6776
imp 6777 68
* 618 4674
s 6779
= 197 6780
imp 6781 68
all 6782
imp 6783 68
* 1 6780
+ 6785 86
= 5008 6786
imp 6787 68
all 6788
imp 6789 68
imp 6790 68
imp 6784 6791
imp 6792 68
imp 6793 695
imp 6794 68
imp 6795 68
imp 6778 6796
imp 6797 68
imp 6798 68
all 6799
imp 6800 68
imp 6801 68
all 6802
imp 6803 68
imp 6804 68
all 6805
imp 6806 68
imp 6807 68
all 6808
imp 6809 68
imp 6810 731
imp 6811 68
imp 6812 68
imp 614 6813
imp 6814 68
imp 6815 68
all 6816
imp 6817 68
imp 6818 68
all 6819
imp 6820 68
imp 602 6821
all 6822
imp 6823 68
imp 598 6824
imp 6825 68
imp 6826 68
imp 582 6827
imp 6828 68
imp 6829 68
all 6830
imp 6831 68
imp 6832 68
all 6833
imp 6834 68
imp 6793 774
imp 6836 68
imp 6837 68
imp 6778 6838
imp 6839 68
imp 6840 68
all 6841
imp 6842 68
imp 6843 68
all 6844
imp 6845 68
imp 6846 68
all 6847
imp 6848 68
imp 6849 68
all 6850
imp 6851 68
imp 6852 731
imp 6853 68
imp 6854 68
imp 614 6855
imp 6856 68
imp 6857 68
all 6858
imp 6859 68
imp 6860 68
all 6861
imp 6862 68
imp 602 6863
all 6864
imp 6865 68
imp 598 6866
imp 6867 68
imp 6868 68
imp 582 6869
imp 6870 68
imp 6871 68
all 6872
imp 6873 68
imp 6874 68
all 6875
imp 6876 68
imp 6877 68
imp 6835 6878
imp 6879 68
imp 6880 68
all 6881
imp 6882 68
imp 4664 6883
all 6884
imp 6885 68
imp 566 6886
imp 6887 68
imp 6888 68
imp 513 6889
imp 6890 68
imp 6891 68
imp 509 6892
imp 6893 68
imp 6894 68
all 6895
imp 6896 68
imp 6897 68
all 6898
imp 6899 68
imp 6900 68
all 6901
imp 6902 68
imp 6903 68
all 6904
imp 6905 68
imp 480 6906
imp 6762 6907
imp 422 6908
imp 6747 6909
imp 859 6910
all 6911
all 6912
all 6913
all 6914
* 360 626
s 6916
= 121 6917
imp 6918 68
all 6919
imp 6920 68
* 1 6917
+ 6922 17
= 1571 6923
imp 6924 68
all 6925
imp 6926 68
imp 6927 68
imp 6921 6928
imp 6929 68
* 360 643
s 6931
= 7 6932
imp 6933 68
all 6934
imp 6935 68
* 1 6932
+ 6937 5
= 619 6938
imp 6939 68
all 6940
imp 6941 68
imp 6942 68
imp 6936 6943
imp 6944 68
imp 6945 403
imp 6930 6946
imp 357 6947
imp 353 6948
all 6949
all 6950
all 6951
all 6952
* 618 6769
s 6954
= 245 6955
imp 6956 68
all 6957
imp 6958 68
v n37
* 1 6955
+ 6961 101
= 6960 6962
imp 6963 68
all 6964
imp 6965 68
imp 6966 68
imp 6959 6967
imp 6968 68
* 618 5008
s 6970
= 197 6971
imp 6972 68
all 6973
imp 6974 68
* 1 6971
+ 6976 86
= 6560 6977
imp 6978 68
all 6979
imp 6980 68
imp 6981 68
imp 6975 6982
imp 6983 68
imp 6984 695
imp 6985 68
imp 6986 68
imp 6969 6987
imp 6988 68
imp 6989 68
all 6990
imp 6991 68
imp 6992 68
all 6993
imp 6994 68
imp 6995 68
all 6996
imp 6997 68
imp 6998 68
all 6999
imp 7000 68
imp 7001 731
imp 7002 68
imp 7003 68
imp 614 7004
imp 7005 68
imp 7006 68
all 7007
imp 7008 68
imp 7009 68
all 7010
imp 7011 68
imp 602 7012
all 7013
imp 7014 68
imp 598 7015
imp 7016 68
imp 7017 68
imp 582 7018
imp 7019 68
imp 7020 68
all 7021
imp 7022 68
imp 7023 68
all 7024
imp 7025 68
imp 6984 774
imp 7027 68
imp 7028 68
imp 6969 7029
imp 7030 68
imp 7031 68
all 7032
imp 7033 68
imp 7034 68
all 7035
imp 7036 68
imp 7037 68
all 7038
imp 7039 68
imp 7040 68
all 7041
imp 7042 68
imp 7043 731
imp 7044 68
imp 7045 68
imp 614 7046
imp 7047 68
imp 7048 68
all 7049
imp 7050 68
imp 7051 68
all 7052
imp 7053 68
imp 602 7054
all 7055
imp 7056 68
imp 598 7057
imp 7058 68
imp 7059 68
imp 582 7060
imp 7061 68
imp 7062 68
all 7063
imp 7064 68
imp 7065 68
all 7066
imp 7067 68
imp 7068 68
imp 7026 7069
imp 7070 68
imp 7071 68
all 7072
imp 7073 68
imp 570 7074
all 7075
imp 7076 68
imp 566 7077
imp 7078 68
imp 7079 68
imp 513 7080
imp 7081 68
imp 7082 68
imp 509 7083
imp 7084 68
imp 7085 68
all 7086
imp 7087 68
imp 7088 68
all 7089
imp 7090 68
imp 7091 68
all 7092
imp 7093 68
imp 7094 68
all 7095
imp 7096 68
imp 480 7097
imp 476 7098
imp 422 7099
imp 6953 7100
imp 859 7101
all 7102
all 7103
all 7104
all 7105
all 7106
* 360 1571
s 7108
= 121 7109
imp 7110 68
all 7111
imp 7112 68
* 1 7109
+ 7114 17
= 1811 7115
imp 7116 68
all 7117
imp 7118 68
imp 7119 68
imp 7113 7120
imp 7121 68
= 626 387
imp 7123 68
all 7124
imp 7125 68
imp 7126 68
imp 384 7127
imp 7128 68
imp 7129 403
imp 7122 7130
imp 357 7131
imp 353 7132
all 7133
all 7134
all 7135
all 7136
* 618 6960
s 7138
= 245 7139
imp 7140 68
all 7141
imp 7142 68
v n38
* 1 7139
+ 7145 101
= 7144 7146
imp 7147 68
all 7148
imp 7149 68
imp 7150 68
imp 7143 7151
imp 7152 68
= 6769 645
imp 7154 68
all 7155
imp 7156 68
imp 7157 68
imp 642 7158
imp 7159 68
imp 7160 695
imp 7161 68
imp 7162 68
imp 7153 7163
imp 7164 68
imp 7165 68
all 7166
imp 7167 68
imp 7168 68
all 7169
imp 7170 68
imp 7171 68
all 7172
imp 7173 68
imp 7174 68
all 7175
imp 7176 68
imp 7177 731
imp 7178 68
imp 7179 68
imp 614 7180
imp 7181 68
imp 7182 68
all 7183
imp 7184 68
imp 7185 68
all 7186
imp 7187 68
imp 602 7188
all 7189
imp 7190 68
imp 598 7191
imp 7192 68
imp 7193 68
imp 582 7194
imp 7195 68
imp 7196 68
all 7197
imp 7198 68
imp 7199 68
all 7200
imp 7201 68
imp 7160 774
imp 7203 68
imp 7204 68
imp 7153 7205
imp 7206 68
imp 7207 68
all 7208
imp 7209 68
imp 7210 68
all 7211
imp 7212 68
imp 7213 68
all 7214
imp 7215 68
imp 7216 68
all 7217
imp 7218 68
imp 7219 731
imp 7220 68
imp 7221 68
imp 614 7222
imp 7223 68
imp 7224 68
all 7225
imp 7226 68
imp 7227 68
all 7228
imp 7229 68
imp 602 7230
all 7231
imp 7232 68
imp 598 7233
imp 7234 68
imp 7235 68
imp 582 7236
imp 7237 68
imp 7238 68
all 7239
imp 7240 68
imp 7241 68
all 7242
imp 7243 68
imp 7244 68
imp 7202 7245
imp 7246 68
imp 7247 68
all 7248
imp 7249 68
imp 570 7250
all 7251
imp 7252 68
imp 566 7253
imp 7254 68
imp 7255 68
imp 513 7256
imp 7257 68
imp 7258 68
imp 509 7259
imp 7260 68
imp 7261 68
all 7262
imp 7263 68
imp 7264 68
all 7265
imp 7266 68
imp 7267 68
all 7268
imp 7269 68
imp 7270 68
all 7271
imp 7272 68
imp 480 7273
imp 476 7274
imp 422 7275
imp 7137 7276
imp 859 7277
all 7278
all 7279
all 7280
all 7281
all 7282
all 7283
* 360 1811
s 7285
= 121 7286
imp 7287 68
all 7288
imp 7289 68
* 1 7286
+ 7291 17
= 2020 7292
imp 7293 68
all 7294
imp 7295 68
imp 7296 68
imp 7290 7297
imp 7298 68
imp 7299 404
imp 357 7300
imp 353 7301
all 7302
all 7303
all 7304
all 7305
* 618 7144
s 7307
= 245 7308
imp 7309 68
all 7310
imp 7311 68
v n39
* 1 7308
+ 7314 101
= 7313 7315
imp 7316 68
all 7317
imp 7318 68
imp 7319 68
imp 7312 7320
imp 7321 68
imp 7322 698
imp 7323 68
imp 7324 68
all 7325
imp 7326 68
imp 7327 68
all 7328
imp 7329 68
imp 7330 68
all 7331
imp 7332 68
imp 7333 68
all 7334
imp 7335 68
imp 7336 731
imp 7337 68
imp 7338 68
imp 614 7339
imp 7340 68
imp 7341 68
all 7342
imp 7343 68
imp 7344 68
all 7345
imp 7346 68
imp 602 7347
all 7348
imp 7349 68
imp 598 7350
imp 7351 68
imp 7352 68
imp 582 7353
imp 7354 68
imp 7355 68
all 7356
imp 7357 68
imp 7358 68
all 7359
imp 7360 68
imp 7322 777
imp 7362 68
imp 7363 68
all 7364
imp 7365 68
imp 7366 68
all 7367
imp 7368 68
imp 7369 68
all 7370
imp 7371 68
imp 7372 68
all 7373
imp 7374 68
imp 7375 731
imp 7376 68
imp 7377 68
imp 614 7378
imp 7379 68
imp 7380 68
all 7381
imp 7382 68
imp 7383 68
all 7384
imp 7385 68
imp 602 7386
all 7387
imp 7388 68
imp 598 7389
imp 7390 68
imp 7391 68
imp 582 7392
imp 7393 68
imp 7394 68
all 7395
imp 7396 68
imp 7397 68
all 7398
imp 7399 68
imp 7400 68
imp 7361 7401
imp 7402 68
imp 7403 68
all 7404
imp 7405 68
imp 570 7406
all 7407
imp 7408 68
imp 566 7409
imp 7410 68
imp 7411 68
imp 513 7412
imp 7413 68
imp 7414 68
imp 509 7415
imp 7416 68
imp 7417 68
all 7418
imp 7419 68
imp 7420 68
all 7421
imp 7422 68
imp 7423 68
all 7424
imp 7425 68
imp 7426 68
all 7427
imp 7428 68
imp 480 7429
imp 476 7430
imp 422 7431
imp 7306 7432
imp 859 7433
all 7434
all 7435
all 7436
all 7437
all 7438
all 7439
all 7440
= 2225 370
imp 7442 68
all 7443
imp 7444 68
imp 7445 68
imp 367 7446
imp 7447 68
imp 7448 404
imp 357 7449
imp 353 7450
all 7451
all 7452
all 7453
all 7454
v n40
= 7456 628
imp 7457 68
all 7458
imp 7459 68
imp 7460 68
imp 625 7461
imp 7462 68
imp 7463 698
imp 7464 68
imp 7465 68
all 7466
imp 7467 68
imp 7468 68
all 7469
imp 7470 68
imp 7471 68
all 7472
imp 7473 68
imp 7474 68
all 7475
imp 7476 68
imp 7477 731
imp 7478 68
imp 7479 68
imp 614 7480
imp 7481 68
imp 7482 68
all 7483
imp 7484 68
imp 7485 68
all 7486
imp 7487 68
imp 602 7488
all 7489
imp 7490 68
imp 598 7491
imp 7492 68
imp 7493 68
imp 582 7494
imp 7495 68
imp 7496 68
all 7497
imp 7498 68
imp 7499 68
all 7500
imp 7501 68
imp 7463 777
imp 7503 68
imp 7504 68
all 7505
imp 7506 68
imp 7507 68
all 7508
imp 7509 68
imp 7510 68
all 7511
imp 7512 68
imp 7513 68
all 7514
imp 7515 68
imp 7516 731
imp 7517 68
imp 7518 68
imp 614 7519
imp 7520 68
imp 7521 68
all 7522
imp 7523 68
imp 7524 68
all 7525
imp 7526 68
imp 602 7527
all 7528
imp 7529 68
imp 598 7530
imp 7531 68
imp 7532 68
imp 582 7533
imp 7534 68
imp 7535 68
all 7536
imp 7537 68
imp 7538 68
all 7539
imp 7540 68
imp 7541 68
imp 7502 7542
imp 7543 68
imp 7544 68
all 7545
imp 7546 68
imp 570 7547
all 7548
imp 7549 68
imp 566 7550
imp 7551 68
imp 7552 68
imp 513 7553
imp 7554 68
imp 7555 68
imp 509 7556
imp 7557 68
imp 7558 68
all 7559
imp 7560 68
imp 7561 68
all 7562
imp 7563 68
imp 7564 68
all 7565
imp 7566 68
imp 7567 68
all 7568
imp 7569 68
imp 480 7570
imp 476 7571
imp 422 7572
imp 7455 7573
imp 859 7574
all 7575
all 7576
all 7577
all 7578
all 7579
all 7580
all 7581
all 7582
spec 869 659 2728
spec 7583 368 7584
spec 7441 361 7585
spec 7284 385 7586
spec 7107 378 7587
spec 6915 349 7588
spec 6705 237 7589
spec 6412 485 7590
spec 6188 5 7591
spec 5935 1 7592
mp 859 7593 2728
mp 5668 7594 2728
mp 5617 7595 2728
mp 4865 7596 2728
= 900 101
imp 7598 68
all 7599
imp 7600 68
imp 880 4553
all 7602
all 7603
imp 7604 962
imp 7605 68
imp 7606 68
imp 151 7607
imp 7608 68
imp 7609 68
all 7610
imp 7611 68
imp 7612 68
all 7613
imp 7614 68
imp 3714 4553
all 7616
all 7617
imp 7618 5751
imp 7619 68
imp 7620 68
imp 151 7621
imp 7622 68
imp 7623 68
all 7624
imp 7625 68
imp 7626 68
all 7627
imp 7628 68
= 129 2817
imp 7630 68
all 7631
imp 7632 68
= 129 3096
imp 7634 68
all 7635
imp 7636 68
imp 3973 5735
all 7638
all 7639
= 949 2875
imp 7641 68
all 7642
imp 7643 68
+ 2880 152
= 17 7645
imp 7646 68
all 7647
imp 7648 68
imp 7649 68
imp 7644 7650
imp 7651 68
imp 7652 68
imp 7640 7653
imp 7654 68
imp 7655 68
imp 151 7656
imp 7657 68
imp 7658 68
all 7659
imp 7660 68
imp 7661 68
all 7662
imp 7663 68
imp 2851 5735
all 7665
all 7666
= 900 3118
imp 7668 68
all 7669
imp 7670 68
+ 3123 172
= 17 7672
imp 7673 68
all 7674
imp 7675 68
imp 7676 68
imp 7671 7677
imp 7678 68
imp 7679 68
imp 7667 7680
imp 7681 68
imp 7682 68
imp 151 7683
imp 7684 68
imp 7685 68
all 7686
imp 7687 68
imp 7688 68
all 7689
imp 7690 68
imp 5765 4297
imp 7692 68
imp 7693 68
imp 151 7694
imp 7695 68
imp 7696 68
all 7697
imp 7698 68
imp 7699 68
all 7700
imp 7701 68
imp 5738 4854
imp 7703 68
imp 7704 68
imp 151 7705
imp 7706 68
imp 7707 68
all 7708
imp 7709 68
imp 7710 68
all 7711
imp 7712 68
+ 449 1
= 7714 485
imp 7715 68
all 7716
imp 7717 68
imp 7718 1085
imp 7713 7719
imp 7702 7720
imp 7691 7721
imp 7664 7722
imp 5256 7723
imp 5231 7724
imp 7637 7725
imp 1103 7726
= 129 3406
imp 7728 68
all 7729
imp 7730 68
+ 3116 1
= 7732 3171
imp 7733 68
all 7734
imp 7735 68
+ 3176 378
= 17 7737
imp 7738 68
all 7739
imp 7740 68
imp 7741 68
imp 7736 7742
imp 7743 68
imp 7744 68
imp 4595 7745
imp 7746 68
imp 7747 68
imp 151 7748
imp 7749 68
imp 7750 68
all 7751
imp 7752 68
imp 7753 68
all 7754
imp 7755 68
imp 4312 5400
all 7757
all 7758
= 900 3171
imp 7760 68
all 7761
imp 7762 68
+ 3176 172
= 17 7764
imp 7765 68
all 7766
imp 7767 68
imp 7768 68
imp 7763 7769
imp 7770 68
imp 7771 68
imp 7759 7772
imp 7773 68
imp 7774 68
imp 151 7775
imp 7776 68
imp 7777 68
all 7778
imp 7779 68
imp 7780 68
all 7781
imp 7782 68
= 7714 3428
imp 7784 68
all 7785
imp 7786 68
+ 3433 395
= 17 7788
imp 7789 68
all 7790
imp 7791 68
imp 7792 68
imp 7787 7793
imp 7794 68
imp 7795 68
imp 5403 7796
imp 7797 68
imp 7798 68
imp 151 7799
imp 7800 68
imp 7801 68
all 7802
imp 7803 68
imp 7804 68
all 7805
imp 7806 68
imp 6021 4608
imp 7808 68
imp 7809 68
imp 151 7810
imp 7811 68
imp 7812 68
all 7813
imp 7814 68
imp 7815 68
all 7816
imp 7817 68
imp 5989 5766
imp 7819 68
imp 7820 68
imp 151 7821
imp 7822 68
imp 7823 68
all 7824
imp 7825 68
imp 7826 68
all 7827
imp 7828 68
= 5330 152
imp 7830 68
all 7831
imp 7832 68
imp 7833 1085
imp 7829 7834
imp 7818 7835
imp 7807 7836
imp 7783 7837
imp 7756 7838
imp 5168 7839
imp 7731 7840
imp 1103 7841
all 7842
= 129 1003
imp 7844 68
all 7845
imp 7846 68
+ 368 349
= 7848 361
+ 3426 1
= 7850 3481
imp 7851 68
all 7852
imp 7853 68
+ 3486 385
= 17 7855
imp 7856 68
all 7857
imp 7858 68
imp 7859 68
imp 7854 7860
imp 7861 68
imp 7862 68
imp 4929 7863
imp 7864 68
imp 7865 68
imp 151 7866
imp 7867 68
imp 7868 68
all 7869
imp 7870 68
imp 7871 68
all 7872
imp 7873 68
imp 4623 944
all 7875
all 7876
= 7714 3481
imp 7878 68
all 7879
imp 7880 68
+ 3486 395
= 17 7882
imp 7883 68
all 7884
imp 7885 68
imp 7886 68
imp 7881 7887
imp 7888 68
imp 7889 68
imp 7877 7890
imp 7891 68
imp 7892 68
imp 151 7893
imp 7894 68
imp 7895 68
all 7896
imp 7897 68
imp 7898 68
all 7899
imp 7900 68
imp 3457 944
all 7902
all 7903
= 978 585
imp 7905 68
all 7906
imp 7907 68
+ 590 485
= 17 7909
imp 7910 68
all 7911
imp 7912 68
imp 7913 68
imp 7908 7914
imp 7915 68
imp 7916 68
imp 7904 7917
imp 7918 68
imp 7919 68
imp 151 7920
imp 7921 68
imp 7922 68
all 7923
imp 7924 68
imp 7925 68
all 7926
imp 7927 68
* 4910 361
s 7929
* 5 7930
s 7931
+ 7932 1
= 7933 178
imp 7934 68
all 7935
imp 7936 68
+ 183 7931
= 101 7938
imp 7939 68
all 7940
imp 7941 68
imp 7942 68
imp 7937 7943
imp 7944 68
imp 171 7945
imp 4623 7946
all 7947
all 7948
imp 7949 4942
imp 7950 68
imp 7951 68
imp 151 7952
imp 7953 68
imp 7954 68
all 7955
imp 7956 68
imp 7957 68
all 7958
imp 7959 68
imp 4312 944
all 7961
all 7962
imp 7963 6022
imp 7964 68
imp 7965 68
imp 151 7966
imp 7967 68
imp 7968 68
all 7969
imp 7970 68
imp 7971 68
all 7972
imp 7973 68
= 5232 86
imp 7975 68
all 7976
imp 7977 68
imp 7978 1085
imp 7974 7979
imp 7960 7980
imp 7928 7981
imp 7901 7982
imp 7874 7983
imp 7849 7984
imp 7847 7985
imp 1103 7986
all 7987
all 7988
= 129 3926
imp 7990 68
all 7991
imp 7992 68
+ 659 378
= 7994 368
* 3752 669
* 5 7996
s 7997
+ 7998 1
= 7999 178
imp 8000 68
all 8001
imp 8002 68
+ 183 7997
= 101 8004
imp 8005 68
all 8006
imp 8007 68
imp 8008 68
imp 8003 8009
imp 8010 68
imp 171 8011
imp 4957 8012
all 8013
all 8014
+ 583 1
= 8016 3738
imp 8017 68
all 8018
imp 8019 68
+ 3743 361
= 17 8021
imp 8022 68
all 8023
imp 8024 68
imp 8025 68
imp 8020 8026
imp 8027 68
imp 8028 68
imp 8015 8029
imp 8030 68
imp 8031 68
imp 151 8032
imp 8033 68
imp 8034 68
all 8035
imp 8036 68
imp 8037 68
all 8038
imp 8039 68
* 5 1541
s 8041
+ 8042 1
= 8043 178
imp 8044 68
all 8045
imp 8046 68
+ 183 8041
= 101 8048
imp 8049 68
all 8050
imp 8051 68
imp 8052 68
imp 8047 8053
imp 8054 68
imp 171 8055
imp 4957 8056
all 8057
all 8058
= 949 3738
imp 8060 68
all 8061
imp 8062 68
+ 3743 152
= 17 8064
imp 8065 68
all 8066
imp 8067 68
imp 8068 68
imp 8063 8069
imp 8070 68
imp 8071 68
imp 8059 8072
imp 8073 68
imp 8074 68
imp 151 8075
imp 8076 68
imp 8077 68
all 8078
imp 8079 68
imp 8080 68
all 8081
imp 8082 68
imp 3714 8056
all 8084
all 8085
imp 8086 5751
imp 8087 68
imp 8088 68
imp 151 8089
imp 8090 68
imp 8091 68
all 8092
imp 8093 68
imp 8094 68
all 8095
imp 8096 68
* 7996 368
s 8098
* 5 8099
s 8100
+ 8101 1
= 8102 178
imp 8103 68
all 8104
imp 8105 68
+ 183 8100
= 101 8107
imp 8108 68
all 8109
imp 8110 68
imp 8111 68
imp 8106 8112
imp 8113 68
imp 171 8114
imp 4957 8115
all 8116
all 8117
= 245 3738
imp 8119 68
all 8120
imp 8121 68
+ 3743 101
= 17 8123
imp 8124 68
all 8125
imp 8126 68
imp 8127 68
imp 8122 8128
imp 8129 68
imp 8130 68
imp 8118 8131
imp 8132 68
imp 8133 68
imp 151 8134
imp 8135 68
imp 8136 68
all 8137
imp 8138 68
imp 8139 68
all 8140
imp 8141 68
imp 4623 8056
all 8143
all 8144
imp 8145 6275
imp 8146 68
imp 8147 68
imp 151 8148
imp 8149 68
imp 8150 68
all 8151
imp 8152 68
imp 8153 68
all 8154
imp 8155 68
= 7732 86
imp 8157 68
all 8158
imp 8159 68
imp 8160 1085
imp 8156 8161
imp 8142 8162
imp 8097 8163
imp 8083 8164
imp 8040 8165
imp 7995 8166
imp 7993 8167
imp 1103 8168
all 8169
all 8170
all 8171
= 129 4265
imp 8173 68
all 8174
imp 8175 68
+ 1239 385
= 8177 659
* 615 3752
* 5 8179
s 8180
+ 8181 1
= 8182 178
imp 8183 68
all 8184
imp 8185 68
+ 183 8180
= 101 8187
imp 8188 68
all 8189
imp 8190 68
imp 8191 68
imp 8186 8192
imp 8193 68
imp 171 8194
imp 6509 8195
all 8196
all 8197
= 900 3997
imp 8199 68
all 8200
imp 8201 68
+ 4002 172
= 17 8203
imp 8204 68
all 8205
imp 8206 68
imp 8207 68
imp 8202 8208
imp 8209 68
imp 8210 68
imp 8198 8211
imp 8212 68
imp 8213 68
imp 151 8214
imp 8215 68
imp 8216 68
all 8217
imp 8218 68
imp 8219 68
all 8220
imp 8221 68
* 5 2873
s 8223
+ 8224 1
= 8225 178
imp 8226 68
all 8227
imp 8228 68
+ 183 8223
= 101 8230
imp 8231 68
all 8232
imp 8233 68
imp 8234 68
imp 8229 8235
imp 8236 68
imp 171 8237
imp 6509 8238
all 8239
all 8240
= 949 3997
imp 8242 68
all 8243
imp 8244 68
+ 4002 152
= 17 8246
imp 8247 68
all 8248
imp 8249 68
imp 8250 68
imp 8245 8251
imp 8252 68
imp 8253 68
imp 8241 8254
imp 8255 68
imp 8256 68
imp 151 8257
imp 8258 68
imp 8259 68
all 8260
imp 8261 68
imp 8262 68
all 8263
imp 8264 68
imp 3973 8238
all 8266
all 8267
= 978 2875
imp 8269 68
all 8270
imp 8271 68
+ 2880 485
= 17 8273
imp 8274 68
all 8275
imp 8276 68
imp 8277 68
imp 8272 8278
imp 8279 68
imp 8280 68
imp 8268 8281
imp 8282 68
imp 8283 68
imp 151 8284
imp 8285 68
imp 8286 68
all 8287
imp 8288 68
imp 8289 68
all 8290
imp 8291 68
* 8179 659
s 8293
* 5 8294
s 8295
+ 8296 1
= 8297 178
imp 8298 68
all 8299
imp 8300 68
+ 183 8295
= 101 8302
imp 8303 68
all 8304
imp 8305 68
imp 8306 68
imp 8301 8307
imp 8308 68
imp 171 8309
imp 6509 8310
all 8311
all 8312
= 245 3997
imp 8314 68
all 8315
imp 8316 68
+ 4002 101
= 17 8318
imp 8319 68
all 8320
imp 8321 68
imp 8322 68
imp 8317 8323
imp 8324 68
imp 8325 68
imp 8313 8326
imp 8327 68
imp 8328 68
imp 151 8329
imp 8330 68
imp 8331 68
all 8332
imp 8333 68
imp 8334 68
all 8335
imp 8336 68
imp 4957 8238
all 8338
all 8339
imp 8340 6494
imp 8341 68
imp 8342 68
imp 151 8343
imp 8344 68
imp 8345 68
all 8346
imp 8347 68
imp 8348 68
all 8349
imp 8350 68
imp 8351 1086
imp 8337 8352
imp 8292 8353
imp 8265 8354
imp 8222 8355
imp 8178 8356
imp 8176 8357
imp 1103 8358
all 8359
all 8360
all 8361
all 8362
= 129 4576
imp 8364 68
all 8365
imp 8366 68
+ 674 485
= 8368 1239
= 121 636
imp 8370 68
all 8371
imp 8372 68
* 1561 615
* 5 8374
s 8375
+ 8376 1
= 8377 178
imp 8378 68
all 8379
imp 8380 68
+ 183 8375
= 101 8382
imp 8383 68
all 8384
imp 8385 68
imp 8386 68
imp 8381 8387
imp 8388 68
imp 171 8389
imp 8373 8390
all 8391
all 8392
= 900 4336
imp 8394 68
all 8395
imp 8396 68
+ 4341 172
= 17 8398
imp 8399 68
all 8400
imp 8401 68
imp 8402 68
imp 8397 8403
imp 8404 68
imp 8405 68
imp 8393 8406
imp 8407 68
imp 8408 68
imp 151 8409
imp 8410 68
imp 8411 68
all 8412
imp 8413 68
imp 8414 68
all 8415
imp 8416 68
* 5 3169
s 8418
+ 8419 1
= 8420 178
imp 8421 68
all 8422
imp 8423 68
+ 183 8418
= 101 8425
imp 8426 68
all 8427
imp 8428 68
imp 8429 68
imp 8424 8430
imp 8431 68
imp 171 8432
imp 8373 8433
all 8434
all 8435
= 949 4336
imp 8437 68
all 8438
imp 8439 68
+ 4341 152
= 17 8441
imp 8442 68
all 8443
imp 8444 68
imp 8445 68
imp 8440 8446
imp 8447 68
imp 8448 68
imp 8436 8449
imp 8450 68
imp 8451 68
imp 151 8452
imp 8453 68
imp 8454 68
all 8455
imp 8456 68
imp 8457 68
all 8458
imp 8459 68
imp 426 8433
all 8461
all 8462
imp 8463 991
imp 8464 68
imp 8465 68
imp 151 8466
imp 8467 68
imp 8468 68
all 8469
imp 8470 68
imp 8471 68
all 8472
imp 8473 68
* 8374 1239
s 8475
* 5 8476
s 8477
+ 8478 1
= 8479 178
imp 8480 68
all 8481
imp 8482 68
+ 183 8477
= 101 8484
imp 8485 68
all 8486
imp 8487 68
imp 8488 68
imp 8483 8489
imp 8490 68
imp 171 8491
imp 8373 8492
all 8493
all 8494
= 245 4336
imp 8496 68
all 8497
imp 8498 68
+ 4341 101
= 17 8500
imp 8501 68
all 8502
imp 8503 68
imp 8504 68
imp 8499 8505
imp 8506 68
imp 8507 68
imp 8495 8508
imp 8509 68
imp 8510 68
imp 151 8511
imp 8512 68
imp 8513 68
all 8514
imp 8515 68
imp 8516 68
all 8517
imp 8518 68
imp 6509 8433
all 8520
all 8521
imp 8522 6751
imp 8523 68
imp 8524 68
imp 151 8525
imp 8526 68
imp 8527 68
all 8528
imp 8529 68
imp 8530 68
all 8531
imp 8532 68
imp 8533 1086
imp 8519 8534
imp 8474 8535
imp 8460 8536
imp 8417 8537
imp 8369 8538
imp 8367 8539
imp 1103 8540
all 8541
all 8542
all 8543
all 8544
all 8545
= 129 4910
imp 8547 68
all 8548
imp 8549 68
+ 669 485
= 8551 152
= 121 643
imp 8553 68
all 8554
imp 8555 68
* 636 1561
* 5 8557
s 8558
+ 8559 1
= 8560 178
imp 8561 68
all 8562
imp 8563 68
+ 183 8558
= 101 8565
imp 8566 68
all 8567
imp 8568 68
imp 8569 68
imp 8564 8570
imp 8571 68
imp 171 8572
imp 8556 8573
all 8574
all 8575
= 900 4647
imp 8577 68
all 8578
imp 8579 68
+ 4652 172
= 17 8581
imp 8582 68
all 8583
imp 8584 68
imp 8585 68
imp 8580 8586
imp 8587 68
imp 8588 68
imp 8576 8589
imp 8590 68
imp 8591 68
imp 151 8592
imp 8593 68
imp 8594 68
all 8595
imp 8596 68
imp 8597 68
all 8598
imp 8599 68
* 5 3479
s 8601
+ 8602 1
= 8603 178
imp 8604 68
all 8605
imp 8606 68
+ 183 8601
= 101 8608
imp 8609 68
all 8610
imp 8611 68
imp 8612 68
imp 8607 8613
imp 8614 68
imp 171 8615
imp 8556 8616
all 8617
all 8618
= 949 4647
imp 8620 68
all 8621
imp 8622 68
+ 4652 152
= 17 8624
imp 8625 68
all 8626
imp 8627 68
imp 8628 68
imp 8623 8629
imp 8630 68
imp 8631 68
imp 8619 8632
imp 8633 68
imp 8634 68
imp 151 8635
imp 8636 68
imp 8637 68
all 8638
imp 8639 68
imp 8640 68
all 8641
imp 8642 68
imp 426 8616
all 8644
all 8645
imp 8646 991
imp 8647 68
imp 8648 68
imp 151 8649
imp 8650 68
imp 8651 68
all 8652
imp 8653 68
imp 8654 68
all 8655
imp 8656 68
* 8557 674
s 8658
* 5 8659
s 8660
+ 8661 1
= 8662 178
imp 8663 68
all 8664
imp 8665 68
+ 183 8660
= 101 8667
imp 8668 68
all 8669
imp 8670 68
imp 8671 68
imp 8666 8672
imp 8673 68
imp 171 8674
imp 8556 8675
all 8676
all 8677
= 245 4647
imp 8679 68
all 8680
imp 8681 68
+ 4652 101
= 17 8683
imp 8684 68
all 8685
imp 8686 68
imp 8687 68
imp 8682 8688
imp 8689 68
imp 8690 68
imp 8678 8691
imp 8692 68
imp 8693 68
imp 151 8694
imp 8695 68
imp 8696 68
all 8697
imp 8698 68
imp 8699 68
all 8700
imp 8701 68
imp 484 8616
all 8703
all 8704
imp 8705 1066
imp 8706 68
imp 8707 68
imp 151 8708
imp 8709 68
imp 8710 68
all 8711
imp 8712 68
imp 8713 68
all 8714
imp 8715 68
imp 8716 1086
imp 8702 8717
imp 8657 8718
imp 8643 8719
imp 8600 8720
imp 8552 8721
imp 8550 8722
imp 1103 8723
all 8724
all 8725
all 8726
all 8727
all 8728
all 8729
= 129 7996
imp 8731 68
all 8732
imp 8733 68
* 643 636
* 5 8735
s 8736
+ 8737 1
= 8738 178
imp 8739 68
all 8740
imp 8741 68
+ 183 8736
= 101 8743
imp 8744 68
all 8745
imp 8746 68
imp 8747 68
imp 8742 8748
imp 8749 68
imp 171 8750
imp 880 8751
all 8752
all 8753
imp 8754 917
imp 8755 68
imp 8756 68
imp 151 8757
imp 8758 68
imp 8759 68
all 8760
imp 8761 68
imp 8762 68
all 8763
imp 8764 68
* 5 3736
s 8766
+ 8767 1
= 8768 178
imp 8769 68
all 8770
imp 8771 68
+ 183 8766
= 101 8773
imp 8774 68
all 8775
imp 8776 68
imp 8777 68
imp 8772 8778
imp 8779 68
imp 171 8780
imp 880 8781
all 8782
all 8783
imp 8784 962
imp 8785 68
imp 8786 68
imp 151 8787
imp 8788 68
imp 8789 68
all 8790
imp 8791 68
imp 8792 68
all 8793
imp 8794 68
imp 426 8781
all 8796
all 8797
imp 8798 991
imp 8799 68
imp 8800 68
imp 151 8801
imp 8802 68
imp 8803 68
all 8804
imp 8805 68
imp 8806 68
all 8807
imp 8808 68
* 8735 669
s 8810
* 5 8811
s 8812
+ 8813 1
= 8814 178
imp 8815 68
all 8816
imp 8817 68
+ 183 8812
= 101 8819
imp 8820 68
all 8821
imp 8822 68
imp 8823 68
imp 8818 8824
imp 8825 68
imp 171 8826
imp 880 8827
all 8828
all 8829
imp 8830 1036
imp 8831 68
imp 8832 68
imp 151 8833
imp 8834 68
imp 8835 68
all 8836
imp 8837 68
imp 8838 68
all 8839
imp 8840 68
imp 484 8781
all 8842
all 8843
imp 8844 1066
imp 8845 68
imp 8846 68
imp 151 8847
imp 8848 68
imp 8849 68
all 8850
imp 8851 68
imp 8852 68
all 8853
imp 8854 68
imp 8855 1086
imp 8841 8856
imp 8809 8857
imp 8795 8858
imp 8765 8859
imp 876 8860
imp 8734 8861
imp 1103 8862
all 8863
all 8864
all 8865
all 8866
all 8867
all 8868
all 8869
= 129 8179
imp 8871 68
all 8872
imp 8873 68
* 619 643
* 5 8875
s 8876
+ 8877 1
= 8878 178
imp 8879 68
all 8880
imp 8881 68
+ 183 8876
= 101 8883
imp 8884 68
all 8885
imp 8886 68
imp 8887 68
imp 8882 8888
imp 8889 68
imp 171 8890
imp 880 8891
all 8892
all 8893
imp 8894 917
imp 8895 68
imp 8896 68
imp 151 8897
imp 8898 68
imp 8899 68
all 8900
imp 8901 68
imp 8902 68
all 8903
imp 8904 68
* 8875 361
s 8906
* 5 8907
s 8908
+ 8909 1
= 8910 178
imp 8911 68
all 8912
imp 8913 68
+ 183 8908
= 101 8915
imp 8916 68
all 8917
imp 8918 68
imp 8919 68
imp 8914 8920
imp 8921 68
imp 171 8922
imp 880 8923
all 8924
all 8925
imp 8926 1036
imp 8927 68
imp 8928 68
imp 151 8929
imp 8930 68
imp 8931 68
all 8932
imp 8933 68
imp 8934 68
all 8935
imp 8936 68
imp 8937 1087
imp 1002 8938
imp 973 8939
imp 8905 8940
imp 876 8941
imp 8874 8942
imp 1103 8943
all 8944
all 8945
all 8946
all 8947
all 8948
all 8949
all 8950
all 8951
spec 1113 2756 2728
spec 8952 485 8953
spec 8870 378 8954
spec 8730 349 8955
spec 8546 172 8956
spec 8363 152 8957
spec 8172 17 8958
spec 7989 86 8959
spec 7843 1 8960
spec 7727 5 8961
mp 1103 8962 2728
mp 7633 8963 2728
mp 5329 8964 2728
mp 5354 8965 2728
mp 7629 8966 2728
mp 7615 8967 2728
mp 4865 8968 2728
mp 5617 8969 2728
mp 7601 8970 2728
mp 480 7597 8971
mp 5586 5603 8972
intro 8973
mp 5589 5602 8974
intro 8975
mp 5592 5601 8976
intro 8977
mp 5595 5600 8978
intro 8979
mp 5598 5599 8980
intro 8981
mp 5322 5323 8982
intro 8983
mp 5224 5225 8984
intro 8985
mp 5166 2728 8986
intro 8987
gen 8988
mp 4867 4907 8989
intro 8990
dne 8991
mp 4832 2728 8992
intro 8993
gen 8994
mp 4537 4573 8995
intro 8996
dne 8997
mp 4521 2728 8998
intro 8999
gen 9000
mp 4226 4262 9001
intro 9002
dne 9003
intro 9004
mp 324 2728 2728
intro 9006
intro 9007
mp 326 2728 9008
intro 9009
dne 9010
mp 324 9005 9011
intro 9012
mp 320 2728 2728
intro 9014
intro 9015
mp 326 2728 9016
intro 9017
dne 9018
mp 320 9013 9019
intro 9020
mp 327 2728 2728
intro 9022
intro 9023
mp 329 2728 9024
intro 9025
dne 9026
mp 327 9021 9027
intro 9028
mp 316 2728 2728
intro 9030
intro 9031
mp 329 2728 9032
intro 9033
dne 9034
mp 316 9029 9035
intro 9036
mp 330 2728 2728
intro 9038
intro 9039
mp 332 2728 9040
intro 9041
dne 9042
mp 330 9037 9043
intro 9044
mp 273 2728 2728
intro 9046
intro 9047
mp 332 2728 9048
intro 9049
dne 9050
mp 273 9045 9051
intro 9052
mp 333 9053 2728
mp 4181 2728 9054
intro 9055
gen 9056
mp 335 2728 9057
intro 9058
dne 9059
mp 3923 2728 9060
intro 9061
gen 9062
mp 338 2728 9063
intro 9064
dne 9065
mp 3665 2728 9066
intro 9067
gen 9068
mp 341 3403 9069
intro 9070
dne 9071
mp 3355 2728 9072
intro 9073
gen 9074
mp 3072 3093 9075
intro 9076
dne 9077
intro 9078
+ 485 5
= 9080 1
+ 101 6
+ 485 1
= 9080 9083
= 1 120
refl 6
law 9086
subst 9085 6 1 2728 9087
refl 102
law 9089
subst 9084 1 6 9088 9090
subst 9081 9082 86 2728 9091
mp 103 9079 9092
intro 9093
spec 133 5 2728
subst 1126 6 1 2728 9095
mp 1126 9094 9096
mp 3059 2728 9097
intro 9098
gen 9099
mp 2809 2815 9100
intro 9101
dne 9102
intro 9103
= 9082 1
+ 1 86
+ 39 9106
+ 198 5
= 1 9108
= 9108 1
+ 39 86
+ 9111 1
+ 39 101
+ 9113 5
= 9114 1
+ 39 87
+ 101 5
+ 39 9117
= 9118 129
+ 1 101
= 102 9120
spec 15 86 2728
spec 9121 1 9122
refl 9116
law 9124
subst 9119 87 9106 9123 9125
+ 9113 1
+ 39 102
= 9127 9128
+ 39 5
+ 9130 1
+ 39 8
= 9131 9132
all 9133
spec 23 39 2728
spec 9134 86 9135
spec 9129 1 9136
subst 9115 9116 9107 9126 9137
= 9108 13
= 198 1
+ 86 39
spec 9121 39 9122
+ 101 39
= 1 9143
= 9143 1
+ 86 0
s 9146
+ 101 0
s 9148
= 9149 2804
add0 86
law 9151
refl 9147
law 9153
subst 9150 9146 86 9152 9154
addS 86 0
law 9156
subst 9145 9147 196 9155 9157
refl 9141
law 9159
subst 9144 9141 196 9158 9160
subst 9140 9141 9111 9142 9161
refl 197
law 9163
subst 9139 196 9111 9162 9164
subst 9110 9112 9107 9138 9165
subst 9109 197 9107 9166 9164
+ 86 129
+ 101 9130
= 9169 1
+ 101 129
= 9171 9128
+ 485 8
+ 5 9083
= 9173 9174
all 9175
spec 34 86 2728
spec 9176 39 9177
spec 9172 1 9178
subst 9170 9116 9107 9126 9179
= 9082 102
+ 1 39
spec 15 1 2728
spec 14 39 9183
+ 5 39
= 1 9185
= 9185 1
+ 1 0
s 9188
+ 5 0
s 9190
= 9191 2804
add0 1
law 9193
refl 9189
law 9195
subst 9192 9188 1 9194 9196
addS 1 0
law 9198
subst 9187 9189 2804 9197 9199
refl 9182
law 9201
subst 9186 9182 2804 9200 9202
subst 2807 9182 129 9184 9203
refl 2805
law 9205
subst 9181 2804 129 9204 9206
subst 9105 9168 9107 9180 9207
subst 9105 9107 197 9167 9208
subst 9105 197 17 2728 9209
mp 2806 9104 9210
mp 2803 2728 9211
intro 9212
gen 9213
mp 1121 2728 9214
intro 9215
dne 9216
intro 9217
* 39 39
+ 9219 1
= 9220 54
imp 9221 68
all 9222
imp 9223 68
= 129 9219
imp 9225 68
all 9226
imp 9227 68
= 9220 5
imp 9229 68
all 9230
imp 9231 68
imp 9232 1126
imp 9228 9233
imp 82 1126
imp 236 9235
all 9236
spec 99 39 2728
spec 9237 9219 9238
spec 9234 44 9239
= 39 9219
= 39 1
imp 9242 1126
spec 84 39 2728
spec 9243 9219 9244
= 1 9219
spec 41 39 2728
refl 9219
law 9248
subst 9246 9219 39 9247 9249
mp 9241 9245 9250
mp 9228 9240 9251
+ 54 1
= 9253 54
imp 9254 68
all 9255
imp 9256 68
= 9220 3090
imp 9258 68
all 9259
imp 9260 68
+ 3090 1
= 9262 5
imp 9263 68
all 9264
imp 9265 68
imp 9266 9232
imp 9261 9267
= 9220 17
imp 9269 68
all 9270
imp 9271 68
imp 82 9232
imp 9272 9273
all 9274
spec 99 9219 2728
spec 9275 44 9276
spec 9268 44 9277
= 9220 109
imp 9279 68
all 9280
imp 9281 68
imp 1126 9282
imp 1118 9283
* 39 17
+ 9285 1
* 101 5
= 9286 9287
imp 9288 68
all 9289
imp 9290 68
imp 82 9291
imp 1416 9292
all 9293
= 9286 109
imp 9295 68
all 9296
imp 9297 68
imp 82 9298
imp 1118 9299
all 9300
all 9301
spec 118 39 2728
spec 9302 5 9303
spec 9294 39 9304
spec 9284 1 9305
= 102 5
imp 9307 68
all 9308
imp 9309 68
imp 9310 1126
imp 1416 9311
spec 9237 17 9238
spec 9312 5 9313
mp 1118 9314 2728
= 87 196
imp 9316 68
all 9317
imp 9318 68
= 102 198
imp 9320 68
all 9321
imp 9322 68
imp 324 9310
imp 9323 9324
= 9083 17
imp 9326 68
all 9327
imp 9328 68
= 9083 5
imp 9330 68
all 9331
imp 9332 68
imp 82 9333
imp 9329 9334
all 9335
spec 99 17 2728
spec 9336 120 9337
spec 9325 5 9338
spec 76 17 2728
mp 9319 9339 9340
mp 1122 9341 2728
mp 91 9315 9342
mp 236 9306 9343
mp 1126 9344 2728
mp 9224 9278 9345
= 44 44
= 54 1
imp 9348 9266
spec 84 44 2728
spec 9349 44 9350
refl 44
law 9352
mp 9347 9351 9353
mp 9257 9346 9354
mp 9224 9252 9355
mp 2755 9218 9356
intro 9357
intro 9358
intro 9359
intro 9360
intro 9361
intro 9362
intro 9363
intro 9364
gen 9365
gen 9366
gen 9367
gen 9368
gen 9369
gen 9370
gen 9371
mp 1412 2751 9372
intro 9373
= 129 378
imp 9375 68
all 9376
imp 9377 68
+ 395 152
= 9379 172
* 5 659
s 9381
+ 9382 1
= 9383 178
imp 9384 68
all 9385
imp 9386 68
+ 183 9381
= 101 9388
imp 9389 68
all 9390
imp 9391 68
imp 9392 68
imp 9387 9393
imp 9394 68
imp 171 9395
imp 2851 9396
all 9397
all 9398
= 7714 3118
imp 9400 68
all 9401
imp 9402 68
+ 3123 395
= 17 9404
imp 9405 68
all 9406
imp 9407 68
imp 9408 68
imp 9403 9409
imp 9410 68
imp 9411 68
imp 9399 9412
imp 9413 68
imp 9414 68
imp 151 9415
imp 9416 68
imp 9417 68
all 9418
imp 9419 68
imp 9420 68
all 9421
imp 9422 68
imp 2851 8056
all 9424
all 9425
imp 9426 7680
imp 9427 68
imp 9428 68
imp 151 9429
imp 9430 68
imp 9431 68
all 9432
imp 9433 68
imp 9434 68
all 9435
imp 9436 68
imp 484 8056
all 9438
all 9439
= 949 1052
imp 9441 68
all 9442
imp 9443 68
+ 1057 152
= 17 9445
imp 9446 68
all 9447
imp 9448 68
imp 9449 68
imp 9444 9450
imp 9451 68
imp 9452 68
imp 9440 9453
imp 9454 68
imp 9455 68
imp 151 9456
imp 9457 68
imp 9458 68
all 9459
imp 9460 68
imp 9461 68
all 9462
imp 9463 68
s 3926
* 5 9465
s 9466
+ 9467 1
= 9468 178
imp 9469 68
all 9470
imp 9471 68
+ 183 9466
= 101 9473
imp 9474 68
all 9475
imp 9476 68
imp 9477 68
imp 9472 9478
imp 9479 68
imp 171 9480
imp 2851 9481
all 9482
all 9483
= 978 3118
imp 9485 68
all 9486
imp 9487 68
+ 3123 485
= 17 9489
imp 9490 68
all 9491
imp 9492 68
imp 9493 68
imp 9488 9494
imp 9495 68
imp 9496 68
imp 9484 9497
imp 9498 68
imp 9499 68
imp 151 9500
imp 9501 68
imp 9502 68
all 9503
imp 9504 68
imp 9505 68
all 9506
imp 9507 68
imp 880 8056
all 9509
all 9510
= 197 903
imp 9512 68
all 9513
imp 9514 68
+ 908 86
= 17 9516
imp 9517 68
all 9518
imp 9519 68
imp 9520 68
imp 9515 9521
imp 9522 68
imp 9523 68
imp 9511 9524
imp 9525 68
imp 9526 68
imp 151 9527
imp 9528 68
imp 9529 68
all 9530
imp 9531 68
imp 9532 68
all 9533
imp 9534 68
= 949 101
imp 9536 68
all 9537
imp 9538 68
= 197 5
imp 9540 68
all 9541
imp 9542 68
imp 9539 9543
imp 9535 9544
imp 9508 9545
imp 9464 9546
imp 9437 9547
imp 9423 9548
imp 9380 9549
imp 9378 9550
= 129 385
imp 9552 68
all 9553
imp 9554 68
+ 237 172
= 9556 395
* 5 1239
s 9558
+ 9559 1
= 9560 178
imp 9561 68
all 9562
imp 9563 68
+ 183 9558
= 101 9565
imp 9566 68
all 9567
imp 9568 68
imp 9569 68
imp 9564 9570
imp 9571 68
imp 171 9572
imp 3147 9573
all 9574
all 9575
= 5330 3428
imp 9577 68
all 9578
imp 9579 68
+ 3433 237
= 17 9581
imp 9582 68
all 9583
imp 9584 68
imp 9585 68
imp 9580 9586
imp 9587 68
imp 9588 68
imp 9576 9589
imp 9590 68
imp 9591 68
imp 151 9592
imp 9593 68
imp 9594 68
all 9595
imp 9596 68
imp 9597 68
all 9598
imp 9599 68
imp 3147 8238
all 9601
all 9602
imp 9603 7796
imp 9604 68
imp 9605 68
imp 151 9606
imp 9607 68
imp 9608 68
all 9609
imp 9610 68
imp 9611 68
all 9612
imp 9613 68
imp 880 8238
all 9615
all 9616
imp 9617 917
imp 9618 68
imp 9619 68
imp 151 9620
imp 9621 68
imp 9622 68
all 9623
imp 9624 68
imp 9625 68
all 9626
imp 9627 68
s 4265
* 5 9629
s 9630
+ 9631 1
= 9632 178
imp 9633 68
all 9634
imp 9635 68
+ 183 9630
= 101 9637
imp 9638 68
all 9639
imp 9640 68
imp 9641 68
imp 9636 9642
imp 9643 68
imp 171 9644
imp 3147 9645
all 9646
all 9647
imp 9648 3442
imp 9649 68
imp 9650 68
imp 151 9651
imp 9652 68
imp 9653 68
all 9654
imp 9655 68
imp 9656 68
all 9657
imp 9658 68
imp 2851 8238
all 9660
all 9661
= 197 3118
imp 9663 68
all 9664
imp 9665 68
+ 3123 86
= 17 9667
imp 9668 68
all 9669
imp 9670 68
imp 9671 68
imp 9666 9672
imp 9673 68
imp 9674 68
imp 9662 9675
imp 9676 68
imp 9677 68
imp 151 9678
imp 9679 68
imp 9680 68
all 9681
imp 9682 68
imp 9683 68
all 9684
imp 9685 68
= 900 485
imp 9687 68
all 9688
imp 9689 68
imp 9690 1085
imp 9686 9691
imp 9659 9692
imp 9628 9693
imp 9614 9694
imp 9600 9695
imp 9557 9696
imp 9555 9697
all 9698
= 129 361
imp 9700 68
all 9701
imp 9702 68
+ 349 395
= 9704 237
* 5 674
s 9706
+ 9707 1
= 9708 178
imp 9709 68
all 9710
imp 9711 68
+ 183 9706
= 101 9713
imp 9714 68
all 9715
imp 9716 68
imp 9717 68
imp 9712 9718
imp 9719 68
imp 171 9720
imp 3457 9721
all 9722
all 9723
= 5232 585
imp 9725 68
all 9726
imp 9727 68
+ 590 349
= 17 9729
imp 9730 68
all 9731
imp 9732 68
imp 9733 68
imp 9728 9734
imp 9735 68
imp 9736 68
imp 9724 9737
imp 9738 68
imp 9739 68
imp 151 9740
imp 9741 68
imp 9742 68
all 9743
imp 9744 68
imp 9745 68
all 9746
imp 9747 68
imp 3457 8433
all 9749
all 9750
= 5330 585
imp 9752 68
all 9753
imp 9754 68
+ 590 237
= 17 9756
imp 9757 68
all 9758
imp 9759 68
imp 9760 68
imp 9755 9761
imp 9762 68
imp 9763 68
imp 9751 9764
imp 9765 68
imp 9766 68
imp 151 9767
imp 9768 68
imp 9769 68
all 9770
imp 9771 68
imp 9772 68
all 9773
imp 9774 68
imp 2851 8433
all 9776
all 9777
imp 9778 9497
imp 9779 68
imp 9780 68
imp 151 9781
imp 9782 68
imp 9783 68
all 9784
imp 9785 68
imp 9786 68
all 9787
imp 9788 68
s 4576
* 5 9790
s 9791
+ 9792 1
= 9793 178
imp 9794 68
all 9795
imp 9796 68
+ 183 9791
= 101 9798
imp 9799 68
all 9800
imp 9801 68
imp 9802 68
imp 9797 9803
imp 9804 68
imp 171 9805
imp 3457 9806
all 9807
all 9808
imp 9809 3699
imp 9810 68
imp 9811 68
imp 151 9812
imp 9813 68
imp 9814 68
all 9815
imp 9816 68
imp 9817 68
all 9818
imp 9819 68
imp 3147 8433
all 9821
all 9822
imp 9823 4213
imp 9824 68
imp 9825 68
imp 151 9826
imp 9827 68
imp 9828 68
all 9829
imp 9830 68
imp 9831 68
all 9832
imp 9833 68
= 7714 86
imp 9835 68
all 9836
imp 9837 68
imp 9838 1085
imp 9834 9839
imp 9820 9840
imp 9789 9841
imp 9775 9842
imp 9748 9843
imp 9705 9844
imp 9703 9845
all 9846
all 9847
= 129 368
imp 9849 68
all 9850
imp 9851 68
+ 378 237
= 9853 349
* 5 669
s 9855
+ 9856 1
= 9857 178
imp 9858 68
all 9859
imp 9860 68
+ 183 9855
= 101 9862
imp 9863 68
all 9864
imp 9865 68
imp 9866 68
imp 9861 9867
imp 9868 68
imp 171 9869
imp 3714 9870
all 9871
all 9872
= 7732 1543
imp 9874 68
all 9875
imp 9876 68
+ 1548 378
= 17 9878
imp 9879 68
all 9880
imp 9881 68
imp 9882 68
imp 9877 9883
imp 9884 68
imp 9885 68
imp 9873 9886
imp 9887 68
imp 9888 68
imp 151 9889
imp 9890 68
imp 9891 68
all 9892
imp 9893 68
imp 9894 68
all 9895
imp 9896 68
imp 3714 8616
all 9898
all 9899
= 949 1543
imp 9901 68
all 9902
imp 9903 68
+ 1548 152
= 17 9905
imp 9906 68
all 9907
imp 9908 68
imp 9909 68
imp 9904 9910
imp 9911 68
imp 9912 68
imp 9900 9913
imp 9914 68
imp 9915 68
imp 151 9916
imp 9917 68
imp 9918 68
all 9919
imp 9920 68
imp 9921 68
all 9922
imp 9923 68
imp 3147 8616
all 9925
all 9926
= 978 3428
imp 9928 68
all 9929
imp 9930 68
+ 3433 485
= 17 9932
imp 9933 68
all 9934
imp 9935 68
imp 9936 68
imp 9931 9937
imp 9938 68
imp 9939 68
imp 9927 9940
imp 9941 68
imp 9942 68
imp 151 9943
imp 9944 68
imp 9945 68
all 9946
imp 9947 68
imp 9948 68
all 9949
imp 9950 68
s 4910
* 5 9952
s 9953
+ 9954 1
= 9955 178
imp 9956 68
all 9957
imp 9958 68
+ 183 9953
= 101 9960
imp 9961 68
all 9962
imp 9963 68
imp 9964 68
imp 9959 9965
imp 9966 68
imp 171 9967
imp 3714 9968
all 9969
all 9970
imp 9971 3958
imp 9972 68
imp 9973 68
imp 151 9974
imp 9975 68
imp 9976 68
all 9977
imp 9978 68
imp 9979 68
all 9980
imp 9981 68
imp 3457 8616
all 9983
all 9984
imp 9985 5274
imp 9986 68
imp 9987 68
imp 151 9988
imp 9989 68
imp 9990 68
all 9991
imp 9992 68
imp 9993 68
all 9994
imp 9995 68
= 5330 86
imp 9997 68
all 9998
imp 9999 68
imp 10000 1085
imp 9996 10001
imp 9982 10002
imp 9951 10003
imp 9924 10004
imp 9897 10005
imp 9854 10006
imp 9852 10007
all 10008
all 10009
all 10010
= 129 659
imp 10012 68
all 10013
imp 10014 68
+ 385 349
= 10016 378
* 5 3752
s 10018
+ 10019 1
= 10020 178
imp 10021 68
all 10022
imp 10023 68
+ 183 10018
= 101 10025
imp 10026 68
all 10027
imp 10028 68
imp 10029 68
imp 10024 10030
imp 10031 68
imp 171 10032
imp 3973 10033
all 10034
all 10035
= 900 2875
imp 10037 68
all 10038
imp 10039 68
+ 2880 172
= 17 10041
imp 10042 68
all 10043
imp 10044 68
imp 10045 68
imp 10040 10046
imp 10047 68
imp 10048 68
imp 10036 10049
imp 10050 68
imp 10051 68
imp 151 10052
imp 10053 68
imp 10054 68
all 10055
imp 10056 68
imp 10057 68
all 10058
imp 10059 68
imp 3973 8781
all 10061
all 10062
imp 10063 7653
imp 10064 68
imp 10065 68
imp 151 10066
imp 10067 68
imp 10068 68
all 10069
imp 10070 68
imp 10071 68
all 10072
imp 10073 68
imp 3457 8781
all 10075
all 10076
imp 10077 7917
imp 10078 68
imp 10079 68
imp 151 10080
imp 10081 68
imp 10082 68
all 10083
imp 10084 68
imp 10085 68
all 10086
imp 10087 68
s 7996
* 5 10089
s 10090
+ 10091 1
= 10092 178
imp 10093 68
all 10094
imp 10095 68
+ 183 10090
= 101 10097
imp 10098 68
all 10099
imp 10100 68
imp 10101 68
imp 10096 10102
imp 10103 68
imp 171 10104
imp 3973 10105
all 10106
all 10107
imp 10108 4297
imp 10109 68
imp 10110 68
imp 151 10111
imp 10112 68
imp 10113 68
all 10114
imp 10115 68
imp 10116 68
all 10117
imp 10118 68
imp 3714 8781
all 10120
all 10121
imp 10122 4854
imp 10123 68
imp 10124 68
imp 151 10125
imp 10126 68
imp 10127 68
all 10128
imp 10129 68
imp 10130 68
all 10131
imp 10132 68
imp 10133 1086
imp 10119 10134
imp 10088 10135
imp 10074 10136
imp 10060 10137
imp 10017 10138
imp 10015 10139
all 10140
all 10141
all 10142
all 10143
= 129 1239
imp 10145 68
all 10146
imp 10147 68
+ 361 485
= 10149 385
* 5 615
s 10151
+ 10152 1
= 10153 178
imp 10154 68
all 10155
imp 10156 68
+ 183 10151
= 101 10158
imp 10159 68
all 10160
imp 10161 68
imp 10162 68
imp 10157 10163
imp 10164 68
imp 171 10165
imp 4312 10166
all 10167
all 10168
imp 10169 7772
imp 10170 68
imp 10171 68
imp 151 10172
imp 10173 68
imp 10174 68
all 10175
imp 10176 68
imp 10177 68
all 10178
imp 10179 68
* 5 3995
s 10181
+ 10182 1
= 10183 178
imp 10184 68
all 10185
imp 10186 68
+ 183 10181
= 101 10188
imp 10189 68
all 10190
imp 10191 68
imp 10192 68
imp 10187 10193
imp 10194 68
imp 171 10195
imp 4312 10196
all 10197
all 10198
= 949 3171
imp 10200 68
all 10201
imp 10202 68
+ 3176 152
= 17 10204
imp 10205 68
all 10206
imp 10207 68
imp 10208 68
imp 10203 10209
imp 10210 68
imp 10211 68
imp 10199 10212
imp 10213 68
imp 10214 68
imp 151 10215
imp 10216 68
imp 10217 68
all 10218
imp 10219 68
imp 10220 68
all 10221
imp 10222 68
imp 426 10196
all 10224
all 10225
imp 10226 991
imp 10227 68
imp 10228 68
imp 151 10229
imp 10230 68
imp 10231 68
all 10232
imp 10233 68
imp 10234 68
all 10235
imp 10236 68
s 8179
* 5 10238
s 10239
+ 10240 1
= 10241 178
imp 10242 68
all 10243
imp 10244 68
+ 183 10239
= 101 10246
imp 10247 68
all 10248
imp 10249 68
imp 10250 68
imp 10245 10251
imp 10252 68
imp 171 10253
imp 4312 10254
all 10255
all 10256
imp 10257 4608
imp 10258 68
imp 10259 68
imp 151 10260
imp 10261 68
imp 10262 68
all 10263
imp 10264 68
imp 10265 68
all 10266
imp 10267 68
imp 3973 10196
all 10269
all 10270
imp 10271 5766
imp 10272 68
imp 10273 68
imp 151 10274
imp 10275 68
imp 10276 68
all 10277
imp 10278 68
imp 10279 68
all 10280
imp 10281 68
imp 10282 1086
imp 10268 10283
imp 10237 10284
imp 10223 10285
imp 10180 10286
imp 10150 10287
imp 10148 10288
all 10289
all 10290
all 10291
all 10292
all 10293
= 129 674
imp 10295 68
all 10296
imp 10297 68
+ 368 485
= 10299 152
* 5 1561
s 10301
+ 10302 1
= 10303 178
imp 10304 68
all 10305
imp 10306 68
+ 183 10301
= 101 10308
imp 10309 68
all 10310
imp 10311 68
imp 10312 68
imp 10307 10313
imp 10314 68
imp 171 10315
imp 4623 10316
all 10317
all 10318
= 900 3481
imp 10320 68
all 10321
imp 10322 68
+ 3486 172
= 17 10324
imp 10325 68
all 10326
imp 10327 68
imp 10328 68
imp 10323 10329
imp 10330 68
imp 10331 68
imp 10319 10332
imp 10333 68
imp 10334 68
imp 151 10335
imp 10336 68
imp 10337 68
all 10338
imp 10339 68
imp 10340 68
all 10341
imp 10342 68
* 5 4334
s 10344
+ 10345 1
= 10346 178
imp 10347 68
all 10348
imp 10349 68
+ 183 10344
= 101 10351
imp 10352 68
all 10353
imp 10354 68
imp 10355 68
imp 10350 10356
imp 10357 68
imp 171 10358
imp 4623 10359
all 10360
all 10361
= 949 3481
imp 10363 68
all 10364
imp 10365 68
+ 3486 152
= 17 10367
imp 10368 68
all 10369
imp 10370 68
imp 10371 68
imp 10366 10372
imp 10373 68
imp 10374 68
imp 10362 10375
imp 10376 68
imp 10377 68
imp 151 10378
imp 10379 68
imp 10380 68
all 10381
imp 10382 68
imp 10383 68
all 10384
imp 10385 68
imp 426 10359
all 10387
all 10388
imp 10389 991
imp 10390 68
imp 10391 68
imp 151 10392
imp 10393 68
imp 10394 68
all 10395
imp 10396 68
imp 10397 68
all 10398
imp 10399 68
s 8374
* 5 10401
s 10402
+ 10403 1
= 10404 178
imp 10405 68
all 10406
imp 10407 68
+ 183 10402
= 101 10409
imp 10410 68
all 10411
imp 10412 68
imp 10413 68
imp 10408 10414
imp 10415 68
imp 171 10416
imp 4623 10417
all 10418
all 10419
imp 10420 4942
imp 10421 68
imp 10422 68
imp 151 10423
imp 10424 68
imp 10425 68
all 10426
imp 10427 68
imp 10428 68
all 10429
imp 10430 68
imp 484 10359
all 10432
all 10433
imp 10434 1066
imp 10435 68
imp 10436 68
imp 151 10437
imp 10438 68
imp 10439 68
all 10440
imp 10441 68
imp 10442 68
all 10443
imp 10444 68
imp 10445 1086
imp 10431 10446
imp 10400 10447
imp 10386 10448
imp 10343 10449
imp 10300 10450
imp 10298 10451
all 10452
all 10453
all 10454
all 10455
all 10456
all 10457
= 129 669
imp 10459 68
all 10460
imp 10461 68
* 5 636
s 10463
+ 10464 1
= 10465 178
imp 10466 68
all 10467
imp 10468 68
+ 183 10463
= 101 10470
imp 10471 68
all 10472
imp 10473 68
imp 10474 68
imp 10469 10475
imp 10476 68
imp 171 10477
imp 880 10478
all 10479
all 10480
imp 10481 917
imp 10482 68
imp 10483 68
imp 151 10484
imp 10485 68
imp 10486 68
all 10487
imp 10488 68
imp 10489 68
all 10490
imp 10491 68
* 5 4645
s 10493
+ 10494 1
= 10495 178
imp 10496 68
all 10497
imp 10498 68
+ 183 10493
= 101 10500
imp 10501 68
all 10502
imp 10503 68
imp 10504 68
imp 10499 10505
imp 10506 68
imp 171 10507
imp 880 10508
all 10509
all 10510
imp 10511 962
imp 10512 68
imp 10513 68
imp 151 10514
imp 10515 68
imp 10516 68
all 10517
imp 10518 68
imp 10519 68
all 10520
imp 10521 68
imp 426 10508
all 10523
all 10524
imp 10525 991
imp 10526 68
imp 10527 68
imp 151 10528
imp 10529 68
imp 10530 68
all 10531
imp 10532 68
imp 10533 68
all 10534
imp 10535 68
s 8557
* 5 10537
s 10538
+ 10539 1
= 10540 178
imp 10541 68
all 10542
imp 10543 68
+ 183 10538
= 101 10545
imp 10546 68
all 10547
imp 10548 68
imp 10549 68
imp 10544 10550
imp 10551 68
imp 171 10552
imp 880 10553
all 10554
all 10555
imp 10556 1036
imp 10557 68
imp 10558 68
imp 151 10559
imp 10560 68
imp 10561 68
all 10562
imp 10563 68
imp 10564 68
all 10565
imp 10566 68
imp 484 10508
all 10568
all 10569
imp 10570 1066
imp 10571 68
imp 10572 68
imp 151 10573
imp 10574 68
imp 10575 68
all 10576
imp 10577 68
imp 10578 68
all 10579
imp 10580 68
imp 10581 1086
imp 10567 10582
imp 10536 10583
imp 10522 10584
imp 10492 10585
imp 876 10586
imp 10462 10587
all 10588
all 10589
all 10590
all 10591
all 10592
all 10593
all 10594
= 129 3752
imp 10596 68
all 10597
imp 10598 68
* 5 643
s 10600
+ 10601 1
= 10602 178
imp 10603 68
all 10604
imp 10605 68
+ 183 10600
= 101 10607
imp 10608 68
all 10609
imp 10610 68
imp 10611 68
imp 10606 10612
imp 10613 68
imp 171 10614
imp 880 10615
all 10616
all 10617
imp 10618 917
imp 10619 68
imp 10620 68
imp 151 10621
imp 10622 68
imp 10623 68
all 10624
imp 10625 68
imp 10626 68
all 10627
imp 10628 68
* 643 361
s 10630
* 5 10631
s 10632
+ 10633 1
= 10634 178
imp 10635 68
all 10636
imp 10637 68
+ 183 10632
= 101 10639
imp 10640 68
all 10641
imp 10642 68
imp 10643 68
imp 10638 10644
imp 10645 68
imp 171 10646
imp 880 10647
all 10648
all 10649
imp 10650 1036
imp 10651 68
imp 10652 68
imp 151 10653
imp 10654 68
imp 10655 68
all 10656
imp 10657 68
imp 10658 68
all 10659
imp 10660 68
imp 10661 1087
imp 1002 10662
imp 973 10663
imp 10629 10664
imp 876 10665
imp 10599 10666
all 10667
all 10668
all 10669
all 10670
all 10671
all 10672
all 10673
all 10674
spec 1102 237 2728
spec 10675 395 10676
spec 10595 172 10677
spec 10458 152 10678
spec 10294 485 10679
spec 10144 101 10680
spec 10011 86 10681
spec 9848 17 10682
spec 9699 5 10683
spec 9551 1 10684
intro 10685
gen 10686
gen 10687
gen 10688
gen 10689
gen 10690
gen 10691
gen 10692
gen 10693
gen 10694
gen 10695
mp 1114 9374 10696
intro 10697
= 245 378
imp 10699 68
all 10700
imp 10701 68
= 197 349
imp 10703 68
all 10704
imp 10705 68
* 101 349
+ 10707 86
s 10708
* 10709 368
s 10710
= 121 10711
imp 10712 68
all 10713
imp 10714 68
* 1 10711
+ 10716 17
= 659 10717
imp 10718 68
all 10719
imp 10720 68
imp 10721 68
imp 10715 10722
imp 10723 68
* 10709 385
s 10725
= 7 10726
imp 10727 68
all 10728
imp 10729 68
* 1 10726
+ 10731 5
= 361 10732
imp 10733 68
all 10734
imp 10735 68
imp 10736 68
imp 10730 10737
imp 10738 68
= 19 237
imp 10740 68
all 10741
imp 10742 68
imp 10743 401
imp 10744 68
imp 10739 10745
imp 10724 10746
imp 10706 10747
imp 10702 10748
all 10749
all 10750
all 10751
all 10752
imp 426 4197
all 10754
all 10755
imp 10756 991
imp 10757 68
imp 10758 68
imp 151 10759
imp 10760 68
imp 10761 68
all 10762
imp 10763 68
imp 10764 68
all 10765
imp 10766 68
* 2756 395
s 10768
* 5 10769
s 10770
+ 10771 1
= 10772 178
imp 10773 68
all 10774
imp 10775 68
+ 183 10770
= 101 10777
imp 10778 68
all 10779
imp 10780 68
imp 10781 68
imp 10776 10782
imp 10783 68
imp 171 10784
imp 484 10785
all 10786
all 10787
imp 10788 1066
imp 10789 68
imp 10790 68
imp 151 10791
imp 10792 68
imp 10793 68
all 10794
imp 10795 68
imp 10796 68
all 10797
imp 10798 68
= 7 901
imp 10800 68
all 10801
imp 10802 68
imp 500 10803
imp 880 10804
all 10805
all 10806
imp 171 10803
imp 880 10808
all 10809
all 10810
= 25 3752
imp 10812 68
all 10813
imp 10814 68
= 8 669
imp 10815 10816
+ 3752 1
= 10818 17
imp 10819 68
all 10820
imp 10821 68
imp 10822 682
imp 10823 68
imp 10817 10824
imp 10825 68
imp 10826 689
imp 10827 68
imp 10828 68
imp 668 10829
imp 10830 68
imp 10831 68
imp 1595 10832
imp 10833 68
imp 10834 68
imp 1580 10835
imp 10836 68
imp 10837 68
all 10838
imp 10839 68
imp 10840 68
all 10841
imp 10842 68
imp 10843 68
all 10844
imp 10845 68
imp 10846 68
all 10847
imp 10848 68
imp 10849 731
imp 10850 68
imp 10851 68
imp 614 10852
imp 10853 68
imp 10854 68
all 10855
imp 10856 68
imp 10857 68
all 10858
imp 10859 68
imp 1560 10860
all 10861
imp 10862 68
imp 1556 10863
imp 10864 68
imp 10865 68
imp 582 10866
imp 10867 68
imp 10868 68
all 10869
imp 10870 68
imp 10871 68
all 10872
imp 10873 68
imp 771 10829
imp 10875 68
imp 10876 68
imp 1595 10877
imp 10878 68
imp 10879 68
imp 1580 10880
imp 10881 68
imp 10882 68
all 10883
imp 10884 68
imp 10885 68
all 10886
imp 10887 68
imp 10888 68
all 10889
imp 10890 68
imp 10891 68
all 10892
imp 10893 68
imp 10894 731
imp 10895 68
imp 10896 68
imp 614 10897
imp 10898 68
imp 10899 68
all 10900
imp 10901 68
imp 10902 68
all 10903
imp 10904 68
imp 1560 10905
all 10906
imp 10907 68
imp 1556 10908
imp 10909 68
imp 10910 68
imp 582 10911
imp 10912 68
imp 10913 68
all 10914
imp 10915 68
imp 10916 68
all 10917
imp 10918 68
imp 10919 68
imp 10874 10920
imp 10921 68
imp 10922 68
all 10923
imp 10924 68
imp 1540 10925
all 10926
imp 10927 68
imp 1536 10928
imp 10929 68
imp 10930 68
imp 10811 10931
imp 10932 68
imp 10933 68
imp 10807 10934
imp 10935 68
imp 10936 68
all 10937
imp 10938 68
imp 10939 68
all 10940
imp 10941 68
imp 10942 68
all 10943
imp 10944 68
imp 10945 68
all 10946
imp 10947 68
imp 5781 10948
imp 10799 10949
imp 10767 10950
imp 10753 10951
= 245 385
imp 10953 68
all 10954
imp 10955 68
= 197 378
imp 10957 68
all 10958
imp 10959 68
* 101 378
+ 10961 86
s 10962
* 10963 659
s 10964
= 121 10965
imp 10966 68
all 10967
imp 10968 68
* 1 10965
+ 10970 17
= 1239 10971
imp 10972 68
all 10973
imp 10974 68
imp 10975 68
imp 10969 10976
imp 10977 68
* 10963 361
s 10979
= 7 10980
imp 10981 68
all 10982
imp 10983 68
* 1 10980
+ 10985 5
= 368 10986
imp 10987 68
all 10988
imp 10989 68
imp 10990 68
imp 10984 10991
imp 10992 68
= 19 349
imp 10994 68
all 10995
imp 10996 68
imp 10997 401
imp 10998 68
imp 10993 10999
imp 10978 11000
imp 10960 11001
imp 10956 11002
all 11003
all 11004
all 11005
all 11006
imp 484 4242
all 11008
all 11009
imp 11010 1504
imp 11011 68
imp 11012 68
imp 151 11013
imp 11014 68
imp 11015 68
all 11016
imp 11017 68
imp 11018 68
all 11019
imp 11020 68
* 2817 237
s 11022
* 5 11023
s 11024
+ 11025 1
= 11026 178
imp 11027 68
all 11028
imp 11029 68
+ 183 11024
= 101 11031
imp 11032 68
all 11033
imp 11034 68
imp 11035 68
imp 11030 11036
imp 11037 68
imp 171 11038
imp 880 11039
all 11040
all 11041
imp 11042 9524
imp 11043 68
imp 11044 68
imp 151 11045
imp 11046 68
imp 11047 68
all 11048
imp 11049 68
imp 11050 68
all 11051
imp 11052 68
= 7 3116
imp 11054 68
all 11055
imp 11056 68
imp 500 11057
imp 2851 11058
all 11059
all 11060
imp 171 11057
imp 2851 11062
all 11063
all 11064
= 25 615
imp 11066 68
all 11067
imp 11068 68
= 8 3752
imp 11069 11070
+ 615 1
= 11072 17
imp 11073 68
all 11074
imp 11075 68
imp 11076 682
imp 11077 68
imp 11071 11078
imp 11079 68
imp 11080 689
imp 11081 68
imp 11082 68
imp 668 11083
imp 11084 68
imp 11085 68
imp 2925 11086
imp 11087 68
imp 11088 68
imp 2910 11089
imp 11090 68
imp 11091 68
all 11092
imp 11093 68
imp 11094 68
all 11095
imp 11096 68
imp 11097 68
all 11098
imp 11099 68
imp 11100 68
all 11101
imp 11102 68
imp 11103 731
imp 11104 68
imp 11105 68
imp 614 11106
imp 11107 68
imp 11108 68
all 11109
imp 11110 68
imp 11111 68
all 11112
imp 11113 68
imp 2892 11114
all 11115
imp 11116 68
imp 2888 11117
imp 11118 68
imp 11119 68
imp 582 11120
imp 11121 68
imp 11122 68
all 11123
imp 11124 68
imp 11125 68
all 11126
imp 11127 68
imp 771 11083
imp 11129 68
imp 11130 68
imp 2925 11131
imp 11132 68
imp 11133 68
imp 2910 11134
imp 11135 68
imp 11136 68
all 11137
imp 11138 68
imp 11139 68
all 11140
imp 11141 68
imp 11142 68
all 11143
imp 11144 68
imp 11145 68
all 11146
imp 11147 68
imp 11148 731
imp 11149 68
imp 11150 68
imp 614 11151
imp 11152 68
imp 11153 68
all 11154
imp 11155 68
imp 11156 68
all 11157
imp 11158 68
imp 2892 11159
all 11160
imp 11161 68
imp 2888 11162
imp 11163 68
imp 11164 68
imp 582 11165
imp 11166 68
imp 11167 68
all 11168
imp 11169 68
imp 11170 68
all 11171
imp 11172 68
imp 11173 68
imp 11128 11174
imp 11175 68
imp 11176 68
all 11177
imp 11178 68
imp 1804 11179
all 11180
imp 11181 68
imp 2872 11182
imp 11183 68
imp 11184 68
imp 11065 11185
imp 11186 68
imp 11187 68
imp 11061 11188
imp 11189 68
imp 11190 68
all 11191
imp 11192 68
imp 11193 68
all 11194
imp 11195 68
imp 11196 68
all 11197
imp 11198 68
imp 11199 68
all 11200
imp 11201 68
imp 480 11202
imp 11053 11203
imp 11021 11204
imp 11007 11205
all 11206
= 245 361
imp 11208 68
all 11209
imp 11210 68
* 101 385
+ 11212 86
s 11213
* 11214 1239
s 11215
= 121 11216
imp 11217 68
all 11218
imp 11219 68
* 1 11216
+ 11221 17
= 674 11222
imp 11223 68
all 11224
imp 11225 68
imp 11226 68
imp 11220 11227
imp 11228 68
* 11214 368
s 11230
= 7 11231
imp 11232 68
all 11233
imp 11234 68
* 1 11231
+ 11236 5
= 659 11237
imp 11238 68
all 11239
imp 11240 68
imp 11241 68
imp 11235 11242
imp 11243 68
= 19 378
imp 11245 68
all 11246
imp 11247 68
imp 11248 401
imp 11249 68
imp 11244 11250
imp 11229 11251
imp 517 11252
imp 11211 11253
all 11254
all 11255
all 11256
all 11257
imp 880 289
all 11259
all 11260
imp 11261 1036
imp 11262 68
imp 11263 68
imp 151 11264
imp 11265 68
imp 11266 68
all 11267
imp 11268 68
imp 11269 68
all 11270
imp 11271 68
* 3096 172
s 11273
* 5 11274
s 11275
+ 11276 1
= 11277 178
imp 11278 68
all 11279
imp 11280 68
+ 183 11275
= 101 11282
imp 11283 68
all 11284
imp 11285 68
imp 11286 68
imp 11281 11287
imp 11288 68
imp 171 11289
imp 2851 11290
all 11291
all 11292
imp 11293 9675
imp 11294 68
imp 11295 68
imp 151 11296
imp 11297 68
imp 11298 68
all 11299
imp 11300 68
imp 11301 68
all 11302
imp 11303 68
imp 3147 506
all 11305
all 11306
imp 3147 510
all 11308
all 11309
imp 3221 695
imp 11311 68
imp 11312 68
imp 3206 11313
imp 11314 68
imp 11315 68
all 11316
imp 11317 68
imp 11318 68
all 11319
imp 11320 68
imp 11321 68
all 11322
imp 11323 68
imp 11324 68
all 11325
imp 11326 68
imp 11327 731
imp 11328 68
imp 11329 68
imp 614 11330
imp 11331 68
imp 11332 68
all 11333
imp 11334 68
imp 11335 68
all 11336
imp 11337 68
imp 3188 11338
all 11339
imp 11340 68
imp 3184 11341
imp 11342 68
imp 11343 68
imp 582 11344
imp 11345 68
imp 11346 68
all 11347
imp 11348 68
imp 11349 68
all 11350
imp 11351 68
imp 3221 774
imp 11353 68
imp 11354 68
imp 3206 11355
imp 11356 68
imp 11357 68
all 11358
imp 11359 68
imp 11360 68
all 11361
imp 11362 68
imp 11363 68
all 11364
imp 11365 68
imp 11366 68
all 11367
imp 11368 68
imp 11369 731
imp 11370 68
imp 11371 68
imp 614 11372
imp 11373 68
imp 11374 68
all 11375
imp 11376 68
imp 11377 68
all 11378
imp 11379 68
imp 3188 11380
all 11381
imp 11382 68
imp 3184 11383
imp 11384 68
imp 11385 68
imp 582 11386
imp 11387 68
imp 11388 68
all 11389
imp 11390 68
imp 11391 68
all 11392
imp 11393 68
imp 11394 68
imp 11352 11395
imp 11396 68
imp 11397 68
all 11398
imp 11399 68
imp 602 11400
all 11401
imp 11402 68
imp 3168 11403
imp 11404 68
imp 11405 68
imp 11310 11406
imp 11407 68
imp 11408 68
imp 11307 11409
imp 11410 68
imp 11411 68
all 11412
imp 11413 68
imp 11414 68
all 11415
imp 11416 68
imp 11417 68
all 11418
imp 11419 68
imp 11420 68
all 11421
imp 11422 68
imp 480 11423
imp 11304 11424
imp 11272 11425
imp 11258 11426
all 11427
all 11428
= 245 368
imp 11430 68
all 11431
imp 11432 68
* 101 361
+ 11434 86
s 11435
* 11436 674
s 11437
= 121 11438
imp 11439 68
all 11440
imp 11441 68
* 1 11438
+ 11443 17
= 669 11444
imp 11445 68
all 11446
imp 11447 68
imp 11448 68
imp 11442 11449
imp 11450 68
* 11436 659
s 11452
= 7 11453
imp 11454 68
all 11455
imp 11456 68
* 1 11453
+ 11458 5
= 1239 11459
imp 11460 68
all 11461
imp 11462 68
imp 11463 68
imp 11457 11464
imp 11465 68
imp 11466 403
imp 11451 11467
imp 1525 11468
imp 11433 11469
all 11470
all 11471
all 11472
all 11473
imp 2851 289
all 11475
all 11476
imp 11477 3132
imp 11478 68
imp 11479 68
imp 151 11480
imp 11481 68
imp 11482 68
all 11483
imp 11484 68
imp 11485 68
all 11486
imp 11487 68
* 361 395
* 11489 172
s 11490
* 5 11491
s 11492
+ 11493 1
= 11494 178
imp 11495 68
all 11496
imp 11497 68
+ 183 11492
= 101 11499
imp 11500 68
all 11501
imp 11502 68
imp 11503 68
imp 11498 11504
imp 11505 68
imp 171 11506
imp 3147 11507
all 11508
all 11509
imp 11510 4213
imp 11511 68
imp 11512 68
imp 151 11513
imp 11514 68
imp 11515 68
all 11516
imp 11517 68
imp 11518 68
all 11519
imp 11520 68
imp 3457 506
all 11522
all 11523
imp 3457 510
all 11525
all 11526
imp 3531 695
imp 11528 68
imp 11529 68
imp 3516 11530
imp 11531 68
imp 11532 68
all 11533
imp 11534 68
imp 11535 68
all 11536
imp 11537 68
imp 11538 68
all 11539
imp 11540 68
imp 11541 68
all 11542
imp 11543 68
imp 11544 731
imp 11545 68
imp 11546 68
imp 614 11547
imp 11548 68
imp 11549 68
all 11550
imp 11551 68
imp 11552 68
all 11553
imp 11554 68
imp 3498 11555
all 11556
imp 11557 68
imp 3494 11558
imp 11559 68
imp 11560 68
imp 582 11561
imp 11562 68
imp 11563 68
all 11564
imp 11565 68
imp 11566 68
all 11567
imp 11568 68
imp 3531 774
imp 11570 68
imp 11571 68
imp 3516 11572
imp 11573 68
imp 11574 68
all 11575
imp 11576 68
imp 11577 68
all 11578
imp 11579 68
imp 11580 68
all 11581
imp 11582 68
imp 11583 68
all 11584
imp 11585 68
imp 11586 731
imp 11587 68
imp 11588 68
imp 614 11589
imp 11590 68
imp 11591 68
all 11592
imp 11593 68
imp 11594 68
all 11595
imp 11596 68
imp 3498 11597
all 11598
imp 11599 68
imp 3494 11600
imp 11601 68
imp 11602 68
imp 582 11603
imp 11604 68
imp 11605 68
all 11606
imp 11607 68
imp 11608 68
all 11609
imp 11610 68
imp 11611 68
imp 11569 11612
imp 11613 68
imp 11614 68
all 11615
imp 11616 68
imp 1560 11617
all 11618
imp 11619 68
imp 3478 11620
imp 11621 68
imp 11622 68
imp 11527 11623
imp 11624 68
imp 11625 68
imp 11524 11626
imp 11627 68
imp 11628 68
all 11629
imp 11630 68
imp 11631 68
all 11632
imp 11633 68
imp 11634 68
all 11635
imp 11636 68
imp 11637 68
all 11638
imp 11639 68
imp 480 11640
imp 11521 11641
imp 11488 11642
imp 11474 11643
all 11644
all 11645
all 11646
= 245 659
imp 11648 68
all 11649
imp 11650 68
* 360 669
s 11652
= 121 11653
imp 11654 68
all 11655
imp 11656 68
* 1 11653
+ 11658 17
= 3752 11659
imp 11660 68
all 11661
imp 11662 68
imp 11663 68
imp 11657 11664
imp 11665 68
* 360 1239
s 11667
= 7 11668
imp 11669 68
all 11670
imp 11671 68
* 1 11668
+ 11673 5
= 674 11674
imp 11675 68
all 11676
imp 11677 68
imp 11678 68
imp 11672 11679
imp 11680 68
imp 11681 403
imp 11666 11682
imp 357 11683
imp 11651 11684
all 11685
all 11686
all 11687
all 11688
imp 3457 445
all 11690
all 11691
imp 11692 5274
imp 11693 68
imp 11694 68
imp 151 11695
imp 11696 68
imp 11697 68
all 11698
imp 11699 68
imp 11700 68
all 11701
imp 11702 68
= 197 2015
imp 11704 68
all 11705
imp 11706 68
+ 2021 86
= 2020 11708
imp 11709 68
all 11710
imp 11711 68
imp 11712 68
imp 11707 11713
imp 11714 68
imp 11715 695
imp 11716 68
imp 11717 68
imp 2424 11718
imp 11719 68
imp 11720 68
all 11721
imp 11722 68
imp 11723 68
all 11724
imp 11725 68
imp 11726 68
all 11727
imp 11728 68
imp 11729 68
all 11730
imp 11731 68
imp 11732 731
imp 11733 68
imp 11734 68
imp 614 11735
imp 11736 68
imp 11737 68
all 11738
imp 11739 68
imp 11740 68
all 11741
imp 11742 68
imp 602 11743
all 11744
imp 11745 68
imp 598 11746
imp 11747 68
imp 11748 68
imp 582 11749
imp 11750 68
imp 11751 68
all 11752
imp 11753 68
imp 11754 68
all 11755
imp 11756 68
imp 11715 774
imp 11758 68
imp 11759 68
imp 2424 11760
imp 11761 68
imp 11762 68
all 11763
imp 11764 68
imp 11765 68
all 11766
imp 11767 68
imp 11768 68
all 11769
imp 11770 68
imp 11771 68
all 11772
imp 11773 68
imp 11774 731
imp 11775 68
imp 11776 68
imp 614 11777
imp 11778 68
imp 11779 68
all 11780
imp 11781 68
imp 11782 68
all 11783
imp 11784 68
imp 602 11785
all 11786
imp 11787 68
imp 598 11788
imp 11789 68
imp 11790 68
imp 582 11791
imp 11792 68
imp 11793 68
all 11794
imp 11795 68
imp 11796 68
all 11797
imp 11798 68
imp 11799 68
imp 11757 11800
imp 11801 68
imp 11802 68
all 11803
imp 11804 68
imp 2892 11805
all 11806
imp 11807 68
imp 566 11808
imp 11809 68
imp 11810 68
imp 513 11811
imp 11812 68
imp 11813 68
imp 509 11814
imp 11815 68
imp 11816 68
all 11817
imp 11818 68
imp 11819 68
all 11820
imp 11821 68
imp 11822 68
all 11823
imp 11824 68
imp 11825 68
all 11826
imp 11827 68
imp 480 11828
imp 11703 11829
imp 422 11830
imp 11689 11831
all 11832
all 11833
all 11834
all 11835
* 360 3752
s 11837
= 121 11838
imp 11839 68
all 11840
imp 11841 68
* 1 11838
+ 11843 17
= 615 11844
imp 11845 68
all 11846
imp 11847 68
imp 11848 68
imp 11842 11849
imp 11850 68
* 360 674
s 11852
= 7 11853
imp 11854 68
all 11855
imp 11856 68
* 1 11853
+ 11858 5
= 669 11859
imp 11860 68
all 11861
imp 11862 68
imp 11863 68
imp 11857 11864
imp 11865 68
imp 11866 403
imp 11851 11867
imp 357 11868
imp 353 11869
all 11870
all 11871
all 11872
all 11873
* 618 2415
s 11875
= 245 11876
imp 11877 68
all 11878
imp 11879 68
* 1 11876
+ 11881 101
= 2579 11882
imp 11883 68
all 11884
imp 11885 68
imp 11886 68
imp 11880 11887
imp 11888 68
= 197 2220
imp 11890 68
all 11891
imp 11892 68
+ 2226 86
= 2225 11894
imp 11895 68
all 11896
imp 11897 68
imp 11898 68
imp 11893 11899
imp 11900 68
imp 11901 695
imp 11902 68
imp 11903 68
imp 11889 11904
imp 11905 68
imp 11906 68
all 11907
imp 11908 68
imp 11909 68
all 11910
imp 11911 68
imp 11912 68
all 11913
imp 11914 68
imp 11915 68
all 11916
imp 11917 68
imp 11918 731
imp 11919 68
imp 11920 68
imp 614 11921
imp 11922 68
imp 11923 68
all 11924
imp 11925 68
imp 11926 68
all 11927
imp 11928 68
imp 602 11929
all 11930
imp 11931 68
imp 598 11932
imp 11933 68
imp 11934 68
imp 582 11935
imp 11936 68
imp 11937 68
all 11938
imp 11939 68
imp 11940 68
all 11941
imp 11942 68
imp 11901 774
imp 11944 68
imp 11945 68
imp 11889 11946
imp 11947 68
imp 11948 68
all 11949
imp 11950 68
imp 11951 68
all 11952
imp 11953 68
imp 11954 68
all 11955
imp 11956 68
imp 11957 68
all 11958
imp 11959 68
imp 11960 731
imp 11961 68
imp 11962 68
imp 614 11963
imp 11964 68
imp 11965 68
all 11966
imp 11967 68
imp 11968 68
all 11969
imp 11970 68
imp 602 11971
all 11972
imp 11973 68
imp 598 11974
imp 11975 68
imp 11976 68
imp 582 11977
imp 11978 68
imp 11979 68
all 11980
imp 11981 68
imp 11982 68
all 11983
imp 11984 68
imp 11985 68
imp 11943 11986
imp 11987 68
imp 11988 68
all 11989
imp 11990 68
imp 570 11991
all 11992
imp 11993 68
imp 566 11994
imp 11995 68
imp 11996 68
imp 513 11997
imp 11998 68
imp 11999 68
imp 509 12000
imp 12001 68
imp 12002 68
all 12003
imp 12004 68
imp 12005 68
all 12006
imp 12007 68
imp 12008 68
all 12009
imp 12010 68
imp 12011 68
all 12012
imp 12013 68
imp 480 12014
imp 476 12015
imp 422 12016
imp 11874 12017
all 12018
all 12019
all 12020
all 12021
all 12022
* 360 615
s 12024
= 121 12025
imp 12026 68
all 12027
imp 12028 68
* 1 12025
+ 12030 17
= 1561 12031
imp 12032 68
all 12033
imp 12034 68
imp 12035 68
imp 12029 12036
imp 12037 68
= 3752 387
imp 12039 68
all 12040
imp 12041 68
imp 12042 68
imp 384 12043
imp 12044 68
imp 12045 403
imp 12038 12046
imp 357 12047
imp 353 12048
all 12049
all 12050
all 12051
all 12052
* 618 2579
s 12054
= 245 12055
imp 12056 68
all 12057
imp 12058 68
* 1 12055
+ 12060 101
= 4363 12061
imp 12062 68
all 12063
imp 12064 68
imp 12065 68
imp 12059 12066
imp 12067 68
= 2415 645
imp 12069 68
all 12070
imp 12071 68
imp 12072 68
imp 642 12073
imp 12074 68
imp 12075 695
imp 12076 68
imp 12077 68
imp 12068 12078
imp 12079 68
imp 12080 68
all 12081
imp 12082 68
imp 12083 68
all 12084
imp 12085 68
imp 12086 68
all 12087
imp 12088 68
imp 12089 68
all 12090
imp 12091 68
imp 12092 731
imp 12093 68
imp 12094 68
imp 614 12095
imp 12096 68
imp 12097 68
all 12098
imp 12099 68
imp 12100 68
all 12101
imp 12102 68
imp 602 12103
all 12104
imp 12105 68
imp 598 12106
imp 12107 68
imp 12108 68
imp 582 12109
imp 12110 68
imp 12111 68
all 12112
imp 12113 68
imp 12114 68
all 12115
imp 12116 68
imp 12075 774
imp 12118 68
imp 12119 68
imp 12068 12120
imp 12121 68
imp 12122 68
all 12123
imp 12124 68
imp 12125 68
all 12126
imp 12127 68
imp 12128 68
all 12129
imp 12130 68
imp 12131 68
all 12132
imp 12133 68
imp 12134 731
imp 12135 68
imp 12136 68
imp 614 12137
imp 12138 68
imp 12139 68
all 12140
imp 12141 68
imp 12142 68
all 12143
imp 12144 68
imp 602 12145
all 12146
imp 12147 68
imp 598 12148
imp 12149 68
imp 12150 68
imp 582 12151
imp 12152 68
imp 12153 68
all 12154
imp 12155 68
imp 12156 68
all 12157
imp 12158 68
imp 12159 68
imp 12117 12160
imp 12161 68
imp 12162 68
all 12163
imp 12164 68
imp 570 12165
all 12166
imp 12167 68
imp 566 12168
imp 12169 68
imp 12170 68
imp 513 12171
imp 12172 68
imp 12173 68
imp 509 12174
imp 12175 68
imp 12176 68
all 12177
imp 12178 68
imp 12179 68
all 12180
imp 12181 68
imp 12182 68
all 12183
imp 12184 68
imp 12185 68
all 12186
imp 12187 68
imp 480 12188
imp 476 12189
imp 422 12190
imp 12053 12191
all 12192
all 12193
all 12194
all 12195
all 12196
all 12197
* 360 1561
s 12199
= 121 12200
imp 12201 68
all 12202
imp 12203 68
* 1 12200
+ 12205 17
= 636 12206
imp 12207 68
all 12208
imp 12209 68
imp 12210 68
imp 12204 12211
imp 12212 68
imp 12213 404
imp 357 12214
imp 353 12215
all 12216
all 12217
all 12218
all 12219
* 618 4363
s 12221
= 245 12222
imp 12223 68
all 12224
imp 12225 68
* 1 12222
+ 12227 101
= 4674 12228
imp 12229 68
all 12230
imp 12231 68
imp 12232 68
imp 12226 12233
imp 12234 68
imp 12235 698
imp 12236 68
imp 12237 68
all 12238
imp 12239 68
imp 12240 68
all 12241
imp 12242 68
imp 12243 68
all 12244
imp 12245 68
imp 12246 68
all 12247
imp 12248 68
imp 12249 731
imp 12250 68
imp 12251 68
imp 614 12252
imp 12253 68
imp 12254 68
all 12255
imp 12256 68
imp 12257 68
all 12258
imp 12259 68
imp 602 12260
all 12261
imp 12262 68
imp 598 12263
imp 12264 68
imp 12265 68
imp 582 12266
imp 12267 68
imp 12268 68
all 12269
imp 12270 68
imp 12271 68
all 12272
imp 12273 68
imp 12235 777
imp 12275 68
imp 12276 68
all 12277
imp 12278 68
imp 12279 68
all 12280
imp 12281 68
imp 12282 68
all 12283
imp 12284 68
imp 12285 68
all 12286
imp 12287 68
imp 12288 731
imp 12289 68
imp 12290 68
imp 614 12291
imp 12292 68
imp 12293 68
all 12294
imp 12295 68
imp 12296 68
all 12297
imp 12298 68
imp 602 12299
all 12300
imp 12301 68
imp 598 12302
imp 12303 68
imp 12304 68
imp 582 12305
imp 12306 68
imp 12307 68
all 12308
imp 12309 68
imp 12310 68
all 12311
imp 12312 68
imp 12313 68
imp 12274 12314
imp 12315 68
imp 12316 68
all 12317
imp 12318 68
imp 570 12319
all 12320
imp 12321 68
imp 566 12322
imp 12323 68
imp 12324 68
imp 513 12325
imp 12326 68
imp 12327 68
imp 509 12328
imp 12329 68
imp 12330 68
all 12331
imp 12332 68
imp 12333 68
all 12334
imp 12335 68
imp 12336 68
all 12337
imp 12338 68
imp 12339 68
all 12340
imp 12341 68
imp 480 12342
imp 476 12343
imp 422 12344
imp 12220 12345
all 12346
all 12347
all 12348
all 12349
all 12350
all 12351
all 12352
= 643 370
imp 12354 68
all 12355
imp 12356 68
imp 12357 68
imp 367 12358
imp 12359 68
imp 12360 404
imp 357 12361
imp 353 12362
all 12363
all 12364
all 12365
all 12366
= 5008 628
imp 12368 68
all 12369
imp 12370 68
imp 12371 68
imp 625 12372
imp 12373 68
imp 12374 698
imp 12375 68
imp 12376 68
all 12377
imp 12378 68
imp 12379 68
all 12380
imp 12381 68
imp 12382 68
all 12383
imp 12384 68
imp 12385 68
all 12386
imp 12387 68
imp 12388 731
imp 12389 68
imp 12390 68
imp 614 12391
imp 12392 68
imp 12393 68
all 12394
imp 12395 68
imp 12396 68
all 12397
imp 12398 68
imp 602 12399
all 12400
imp 12401 68
imp 598 12402
imp 12403 68
imp 12404 68
imp 582 12405
imp 12406 68
imp 12407 68
all 12408
imp 12409 68
imp 12410 68
all 12411
imp 12412 68
imp 12374 777
imp 12414 68
imp 12415 68
all 12416
imp 12417 68
imp 12418 68
all 12419
imp 12420 68
imp 12421 68
all 12422
imp 12423 68
imp 12424 68
all 12425
imp 12426 68
imp 12427 731
imp 12428 68
imp 12429 68
imp 614 12430
imp 12431 68
imp 12432 68
all 12433
imp 12434 68
imp 12435 68
all 12436
imp 12437 68
imp 602 12438
all 12439
imp 12440 68
imp 598 12441
imp 12442 68
imp 12443 68
imp 582 12444
imp 12445 68
imp 12446 68
all 12447
imp 12448 68
imp 12449 68
all 12450
imp 12451 68
imp 12452 68
imp 12413 12453
imp 12454 68
imp 12455 68
all 12456
imp 12457 68
imp 570 12458
all 12459
imp 12460 68
imp 566 12461
imp 12462 68
imp 12463 68
imp 513 12464
imp 12465 68
imp 12466 68
imp 509 12467
imp 12468 68
imp 12469 68
all 12470
imp 12471 68
imp 12472 68
all 12473
imp 12474 68
imp 12475 68
all 12476
imp 12477 68
imp 12478 68
all 12479
imp 12480 68
imp 480 12481
imp 476 12482
imp 422 12483
imp 12367 12484
all 12485
all 12486
all 12487
all 12488
all 12489
all 12490
all 12491
all 12492
spec 858 237 2728
spec 12493 395 12494
spec 12353 172 12495
spec 12198 152 12496
spec 12023 485 12497
spec 11836 101 12498
spec 11647 86 12499
spec 11429 17 12500
spec 11207 5 12501
spec 10952 1 12502
intro 12503
gen 12504
gen 12505
gen 12506
gen 12507
gen 12508
gen 12509
gen 12510
gen 12511
gen 12512
gen 12513
mp 870 10698 12514
intro 12515
spec 344 5 2728
spec 3398 1 12517
intro 12518
gen 12519
gen 12520
mp 348 12516 12521
intro 12522
spec 229 1 2728
intro 12524
gen 12525
mp 232 12523 12526
intro 12527
imp 71 133
spec 127 0 2728
spec 12529 1 12530
spec 71 1 2728
mp 71 12531 12532
gen 12533
mp 134 12528 12534
intro 12535
= 197 120
imp 12537 68
all 12538
imp 12539 68
spec 12538 1 2728
+ 196 5
= 12542 2804
= 1 17
+ 86 5
= 1 12545
refl 25
law 12547
subst 12546 25 5 2728 12548
refl 5
law 12550
subst 12544 5 25 12549 12551
= 12542 1
+ 1 17
+ 39 12554
s 25
s 12545
= 1 12557
= 12557 1
+ 12554 39
+ 5 86
+ 12561 39
= 12562 1
+ 39 17
+ 1 12564
+ 5 129
= 12566 9132
spec 34 1 2728
spec 33 39 12568
spec 12567 17 12569
+ 17 39
+ 1 12571
+ 5 9141
= 12573 8
= 87 9106
spec 15 17 2728
spec 12575 39 12576
refl 12572
law 12578
subst 12574 12571 12564 12577 12579
+ 12561 1
+ 5 87
= 12581 12582
spec 23 1 2728
spec 22 17 12584
spec 12583 39 12585
subst 12563 12572 12565 12580 12586
subst 12563 12565 12555 12570 12587
s 12554
= 1 12562
+ 12554 0
s 12591
+ 12561 0
s 12593
= 12594 2804
add0 12554
law 12596
refl 12592
law 12598
subst 12595 12591 12554 12597 12599
addS 12554 0
law 12601
subst 12563 12592 12589 12600 12602
refl 12560
law 12604
subst 12590 12560 12589 12603 12605
= 12557 2804
spec 12575 1 12576
refl 12556
law 12609
subst 12607 25 12554 12608 12610
subst 12559 12589 12560 12606 12611
subst 12559 12560 12555 12588 12612
subst 12558 12556 12555 12613 12610
+ 12564 1
+ 9111 5
= 12616 1
+ 39 25
+ 39 12545
= 12619 129
refl 12618
law 12621
subst 12620 25 12554 12608 12622
= 9112 9116
spec 9134 17 9135
spec 12624 1 12625
subst 12617 12618 12555 12623 12626
= 12542 13
= 196 1
= 1 9141
= 9141 1
+ 17 0
s 12632
= 9147 2804
add0 17
law 12635
refl 12633
law 12637
subst 12634 12632 17 12636 12638
addS 17 0
law 12640
subst 12631 12633 120 12639 12641
refl 12571
law 12643
subst 12630 12571 120 12642 12644
subst 12629 12571 12564 12577 12645
refl 121
law 12647
subst 12628 120 12564 12646 12648
subst 12553 12615 12555 12627 12649
subst 12553 12555 12556 12614 12650
subst 12543 25 5 12552 12651
mp 122 12541 12652
intro 12653
mp 12540 2728 12654
intro 12655
gen 12656
mp 81 2728 12657
intro 12658
dne 12659
intro 12660
gen 12661
gen 12662
mp 128 12536 12663
intro 12664
* 485 86
+ 12666 1
= 12667 107
imp 12668 68
all 12669
imp 12670 68
* 152 101
+ 12672 1
= 12673 12666
imp 12674 68
all 12675
imp 12676 68
* 5 86
* 101 1
+ 12678 12679
+ 12666 12680
= 12681 107
spec 12675 12680 2728
* 17 101
+ 12684 49
+ 12672 12685
* 1 86
= 12686 12687
= 1 485
= 1 1470
refl 9080
law 12691
subst 12690 9080 101 2728 12692
refl 101
law 12694
subst 12689 101 9080 12693 12695
* 1470 5
+ 12684 12697
+ 12672 12698
* 1470 1
= 12699 12700
= 1 86
= 1 9117
refl 87
law 12704
subst 12703 87 17 2728 12705
refl 17
law 12707
subst 12702 17 87 12706 12708
= 12699 1
* 1 485
* 86 485
+ 12678 12712
+ 12711 12713
+ 49 12714
* 9080 87
* 1470 9117
= 1 12717
= 12717 1
+ 5 485
* 12720 9106
+ 17 152
+ 5 101
* 12722 12723
= 12724 1
+ 49 12678
+ 12711 12712
+ 12726 12727
* 5 17
+ 12729 12684
* 5 152
+ 12731 1135
+ 12730 12732
= 12733 1
+ 12678 12727
+ 49 12735
+ 12684 12732
+ 12729 12737
+ 12729 1
= 12738 12739
+ 12731 1
+ 12684 12741
+ 12684 1
+ 12731 12743
= 12742 12744
+ 12712 8
+ 12712 1
+ 5 12747
= 12746 12748
all 12749
spec 34 12678 2728
spec 12750 12711 12751
spec 12745 12712 12752
refl 12736
law 12754
subst 12740 12735 12714 12753 12755
+ 12730 1
+ 12729 12743
= 12757 12758
* 17 86
+ 12760 5
+ 12761 1
+ 12760 8
= 12762 12763
all 12764
spec 23 49 2728
spec 12765 12678 12766
spec 12759 12727 12767
subst 12734 12736 12715 12756 12768
* 5 9106
* 485 9106
+ 12770 12771
* 17 12723
* 152 12723
+ 12773 12774
= 12775 1
+ 12726 12771
+ 12730 12774
= 12778 12757
= 12774 1
* 485 1
+ 12781 12666
* 152 5
+ 12783 12672
= 12784 1
+ 12711 12666
+ 12731 12672
= 12787 12741
* 152 1
* 1 152
= 12789 12790
spec 51 485 2728
spec 12791 86 12792
refl 12786
law 12794
subst 12788 12666 12712 12793 12795
+ 1 12672
= 12784 12797
spec 12791 1 12792
refl 12782
law 12800
subst 12798 12781 12711 12799 12801
subst 12785 12786 12727 12796 12802
* 152 8
+ 12783 12789
= 12804 12805
* 172 8
* 172 5
* 172 1
+ 12808 12809
= 12807 12810
all 12811
spec 59 485 2728
spec 12812 1 12813
spec 12806 86 12814
subst 12780 12782 12727 12803 12815
refl 12777
law 12817
subst 12779 12771 12727 12816 12818
+ 1 12774
= 12775 12820
= 12773 1
+ 44 12678
+ 54 12684
+ 1 12684
= 12824 12825
* 1 17
= 55 12827
spec 51 5 2728
spec 12828 1 12829
refl 12823
law 12831
subst 12826 44 49 12830 12832
* 86 8
* 86 1
+ 109 12835
= 12834 12836
all 12837
spec 59 5 2728
spec 12838 1 12839
spec 57 86 12840
subst 12822 12823 12726 12833 12841
refl 12772
law 12843
subst 12821 12770 12726 12842 12844
subst 12776 12777 12728 12819 12845
* 12722 1
+ 55 12789
= 12847 12848
* 12545 1
+ 12835 44
= 12850 12851
all 12852
spec 65 5 2728
spec 12853 485 12854
spec 12849 9106 12855
subst 12725 12772 12728 12846 12856
subst 12725 12728 12715 12769 12857
* 12720 87
* 12722 9117
= 12860 12847
refl 12859
law 12862
subst 12861 87 9106 9123 12863
* 1 9117
= 12717 12865
+ 152 1
+ 1 152
= 12867 12868
spec 15 485 2728
spec 12869 5 12870
refl 12716
law 12872
subst 12866 9080 12720 12871 12873
subst 12719 12859 12721 12864 12874
subst 12719 12721 12715 12858 12875
subst 12718 12716 12715 12876 12873
+ 12711 12678
+ 49 12878
+ 12712 12879
+ 12731 12684
+ 12729 12881
+ 1135 12882
= 12883 1
+ 12712 12878
+ 49 12885
+ 1135 12881
+ 12729 12887
= 12888 12739
= 12887 1
+ 12712 12678
+ 12711 12891
+ 1135 12684
+ 12731 12893
= 12894 12741
+ 1135 1
+ 1 1135
= 12896 12897
spec 15 12712 2728
spec 12898 12678 12899
refl 12892
law 12901
subst 12895 12891 12713 12900 12902
+ 1135 12741
+ 12731 12896
= 12904 12905
* 485 172
+ 12907 8
+ 12907 1
+ 5 12909
= 12908 12910
all 12911
spec 34 12712 2728
spec 12912 12711 12913
spec 12906 12678 12914
subst 12890 12892 12714 12903 12915
refl 12886
law 12917
subst 12889 12885 12714 12916 12918
+ 1135 12739
+ 12729 12896
= 12920 12921
spec 12912 49 12913
spec 12922 12878 12923
subst 12884 12886 12715 12919 12924
* 9080 1
+ 12678 12926
+ 12712 12927
+ 1135 12698
= 12929 12896
= 12698 1
+ 49 12711
+ 12678 12932
+ 12729 12731
+ 12684 12934
= 12935 1
+ 12678 12711
+ 49 12937
+ 12684 12731
+ 12729 12939
= 12940 12739
= 12743 12825
spec 15 12678 2728
spec 12942 12711 12943
refl 12938
law 12945
subst 12941 12937 12878 12944 12946
+ 12684 12739
= 12948 12758
spec 12750 49 12751
spec 12949 12711 12950
subst 12936 12938 12879 12947 12951
= 12698 12743
= 12697 1
* 12720 1
* 12722 5
= 12956 1
+ 44 12781
+ 54 12783
= 12959 1
+ 49 12781
+ 12729 12783
= 12962 12739
refl 12961
law 12964
subst 12963 12781 12711 12799 12965
+ 1 12783
= 12959 12967
refl 12958
law 12969
subst 12968 44 49 12830 12970
subst 12960 12961 12932 12966 12971
spec 12849 1 12855
subst 12957 12958 12932 12972 12973
= 12697 49
refl 12926
law 12976
subst 12975 9080 12720 12871 12977
subst 12954 12955 12932 12974 12978
refl 12927
law 12980
subst 12953 12926 12932 12979 12981
subst 12931 12933 12879 12952 12982
refl 12928
law 12984
subst 12930 12927 12879 12983 12985
+ 1 12698
= 12699 12987
+ 12666 12927
refl 12989
law 12990
subst 12988 12666 12712 12793 12991
subst 12710 12928 12880 12986 12992
subst 12710 12880 12715 12925 12993
subst 12710 12715 12716 12877 12994
subst 12701 87 17 12709 12995
subst 12688 9080 101 12696 12996
mp 12682 12683 12997
intro 12998
mp 12677 2728 12999
intro 13000
gen 13001
mp 90 2728 13002
intro 13003
dne 13004
mp 12671 2728 13005
intro 13006
gen 13007
mp 105 2728 13008
intro 13009
dne 13010
intro 13011
intro 13012
gen 13013
gen 13014
gen 13015
gen 13016
mp 119 12665 13017
intro 13018
= 102 17
imp 13020 68
all 13021
imp 13022 68
= 9083 86
imp 13024 68
all 13025
imp 13026 68
+ 101 8
= 13028 17
spec 13025 8 2728
+ 485 18
= 13031 1
= 13031 13
= 1 101
= 1 1182
refl 9117
law 13036
subst 13035 9117 86 2728 13037
refl 86
law 13039
subst 13034 86 9117 13038 13040
+ 1 12723
+ 9117 1
+ 1182 5
= 1 13044
= 13044 1
+ 12723 1
+ 17 485
+ 13048 5
= 13049 1
+ 5 9120
+ 86 8
= 13052 12582
all 13053
spec 34 5 2728
spec 13054 1 13055
spec 32 101 13056
+ 5 102
+ 17 9080
= 13059 25
+ 1 485
= 9083 13061
spec 15 101 2728
spec 13062 1 13063
refl 13058
law 13065
subst 13060 102 9120 13064 13066
+ 13048 1
+ 17 9083
= 13068 13069
+ 12545 1
= 13071 13052
all 13072
spec 23 5 2728
spec 13073 101 13074
spec 13070 1 13075
subst 13050 13058 13051 13067 13076
subst 13050 13051 13042 13057 13077
= 13044 13
spec 13062 5 13063
refl 13043
law 13081
subst 13079 9117 12723 13080 13082
subst 13046 13047 13042 13078 13083
subst 13045 13043 13042 13084 13082
+ 101 13
+ 5 17
+ 485 13087
= 13088 1
+ 1 9117
+ 5 1182
= 13091 8
refl 13090
law 13093
subst 13092 9117 12723 13080 13094
+ 152 8
+ 5 12867
= 13096 13097
all 13098
spec 34 101 2728
spec 13099 1 13100
spec 9175 5 13101
subst 13089 13090 13042 13095 13102
= 13031 9083
= 25 12554
spec 15 5 2728
spec 13105 1 13106
refl 13028
law 13108
subst 13104 8 13 13107 13109
subst 13032 13086 13042 13103 13110
subst 13032 13042 13043 13085 13111
subst 13033 9117 86 13041 13112
subst 13032 87 17 12709 13113
mp 13029 13030 13114
intro 13115
mp 13027 2728 13116
intro 13117
gen 13118
mp 90 2728 13119
intro 13120
dne 13121
mp 13023 2728 13122
intro 13123
gen 13124
mp 90 2728 13125
intro 13126
dne 13127
intro 13128
intro 13129
gen 13130
gen 13131
gen 13132
mp 100 13019 13133
intro 13134
= 9190 1
spec 80 0 2728
= 12632 1
add0 5
law 13139
subst 13138 5 1 2728 13140
mp 13136 13137 13141
intro 13142
intro 13143
gen 13144
gen 13145
mp 85 13135 13146
intro 13147
= 9182 2804
spec 74 39 2728
= 1 6
subst 13151 2804 129 9204 2813
subst 9187 129 2804 13152 9184
mp 13149 13150 13153
intro 13154
gen 13155
mp 77 13148 13156
intro 13157
spec 69 1 2728
spec 3 1 2728
mp 3 13159 13160
intro 13161
gen 13162
mp 72 13158 13163
intro 13164
+ 86 17
* 13166 5
= 13167 1
* 1 18
* 5 13166
= 13170 1
+ 12827 49
+ 12678 12729
= 13173 1
+ 55 49
+ 109 12729
+ 109 1
= 13176 13177
spec 51 1 2728
spec 50 5 13179
refl 13175
law 13181
subst 13178 49 44 13180 13182
+ 1 12729
= 13173 13184
spec 50 17 13179
refl 13172
law 13187
subst 13185 12827 55 13186 13188
subst 13174 13175 62 13183 13189
* 5 87
+ 12678 44
= 13191 13192
spec 59 1 2728
spec 58 17 13194
spec 13193 5 13195
subst 13171 13172 62 13190 13196
* 13166 1
* 1 13166
= 13198 13199
spec 51 18 2728
spec 13200 1 13201
subst 13168 13169 62 13197 13202
gen 13203
gen 13204
gen 13205
mp 66 13165 13206
intro 13207
+ 5 2804
* 17 13209
* 17 2804
+ 54 13211
= 13210 13212
imp 57 13213
all 13214
* 5 9188
* 5 0
+ 44 13217
= 13216 13218
ind 57
* 17 9190
= 13221 1
+ 44 0
+ 54 0
= 13224 9253
* 17 0
= 1 13226
mul0 5
law 13228
refl 13217
law 13230
subst 13227 13217 0 13229 13231
refl 13223
law 13233
subst 13225 0 13217 13232 13234
= 1 13224
add0 44
law 13237
subst 13236 13223 44 13238 13234
subst 9348 13223 13218 13235 13239
= 13221 55
refl 13216
law 13242
subst 13241 9188 1 9194 13243
subst 13222 44 13218 13240 13244
mp 13219 13220 13245
+ 17 6
* 86 13247
= 13248 1
* 17 9
* 86 713
= 13251 1
+ 53 17
* 86 18
+ 13254 86
= 13255 1
+ 56 17
+ 3090 109
+ 13258 86
= 13259 1
+ 55 17
+ 54 13261
+ 109 86
+ 3090 13263
= 13264 9262
* 86 6
= 1 13266
mulS 17 1
law 13268
refl 13211
law 13270
subst 13267 13211 13261 13269 13271
refl 13262
law 13273
subst 13265 13261 13211 13272 13274
+ 13258 1
+ 3090 13177
= 13276 13277
* 101 86
+ 13279 5
+ 13280 1
+ 13279 8
= 13281 13282
all 13283
spec 23 54 2728
spec 13284 55 13285
spec 13278 17 13286
subst 13260 13262 13212 13275 13287
= 13255 9106
refl 13253
law 13290
subst 13289 53 56 2728 13291
subst 13256 13257 13212 13288 13292
mulS 17 8
law 13294
subst 13252 13253 13212 13293 13295
= 13248 12835
addS 5 1
law 13298
refl 13210
law 13300
subst 13297 13209 9 13299 13301
subst 13249 13250 13212 13296 13302
intro 13303
gen 13304
mp 13215 13246 13305
gen 13306
gen 13307
mp 60 13208 13308
intro 13309
* 5 2804
* 2804 5
= 13311 13312
imp 50 13313
all 13314
* 1 0
= 13316 36
ind 50
= 13217 1
* 0 5
= 1 13320
spec 37 1 2728
refl 36
law 13323
subst 13321 36 0 13322 13324
mul0 1
law 13326
subst 13319 0 36 13325 13327
mp 13317 13318 13328
* 17 6
= 13330 1
+ 44 5
+ 54 17
= 13333 1
+ 49 5
* 6 17
= 1 13336
spec 47 1 2728
spec 46 5 13338
refl 13312
law 13340
subst 13337 13312 13335 13339 13341
= 13333 12554
refl 13332
law 13344
subst 13343 44 49 2728 13345
subst 13334 13335 13312 13342 13346
mulS 5 1
law 13348
subst 13331 13332 13312 13347 13349
intro 13350
gen 13351
mp 13315 13329 13352
gen 13353
mp 52 13310 13354
intro 13355
* 6 2804
+ 13311 2804
= 13357 13358
imp 46 13359
all 13360
* 2804 0
+ 13316 0
= 13362 13363
ind 46
* 6 0
= 13366 1
= 0 1
+ 13217 0
= 1 13369
add0 13316
law 13371
refl 13363
law 13373
subst 13370 13363 13316 13372 13374
= 1 13217
refl 13316
law 13377
subst 13376 13316 0 13327 13378
subst 13368 13316 13363 13375 13379
mul0 2804
law 13381
subst 13367 0 13363 13380 13382
mp 13364 13365 13383
* 120 6
= 13385 1
+ 43 6
* 120 5
+ 13388 120
= 13389 1
+ 45 6
+ 54 5
+ 13392 120
= 13393 1
+ 45 5
s 13395
+ 13392 17
s 13397
= 13398 1
+ 13332 1
s 13400
+ 13333 5
s 13402
= 13403 1
+ 13332 2804
+ 13333 6
+ 1 6
= 13406 13407
= 1 13330
refl 13311
law 13410
subst 13409 13311 13332 13349 13411
refl 13405
law 13413
subst 13408 13332 13311 13412 13414
= 1 13406
addS 13332 1
law 13417
subst 13416 13405 13401 13418 13414
subst 13404 13405 13358 13415 13419
= 13398 2804
+ 13392 1
+ 9253 5
= 13422 13423
+ 3090 5
+ 13425 1
+ 9262 5
= 13426 13427
all 13428
spec 29 44 2728
spec 13429 1 13430
spec 13424 5 13431
refl 13396
law 13433
subst 13421 13395 13400 13432 13434
subst 13399 13401 13358 13420 13435
addS 45 5
law 13437
subst 13394 13396 13358 13436 13438
+ 1 120
= 13389 13440
refl 13387
law 13442
subst 13441 43 45 2728 13443
subst 13390 13391 13358 13439 13444
mulS 6 1
law 13446
subst 13386 13387 13358 13445 13447
intro 13448
gen 13449
mp 13361 13384 13450
gen 13451
mp 48 13356 13452
intro 13453
* 39 2804
= 13455 2804
imp 41 13456
all 13457
* 39 0
= 13459 0
ind 41
mul0 39
law 13462
mp 13460 13461 13463
* 39 6
= 13465 1
+ 40 39
+ 137 39
= 13468 1
+ 40 0
s 13470
+ 137 0
s 13472
= 13473 1
s 40
= 138 2804
refl 13475
law 13477
subst 13476 40 1 2728 13478
= 13473 2804
add0 40
law 13481
refl 13471
law 13483
subst 13480 13470 40 13482 13484
subst 13474 13475 2804 13479 13485
addS 40 0
law 13487
subst 13469 13471 2804 13486 13488
mulS 39 1
law 13490
subst 13466 13467 2804 13489 13491
intro 13492
gen 13493
mp 13458 13464 13494
mp 42 13454 13495
intro 13496
* 0 2804
= 13498 0
imp 37 13499
all 13500
* 0 0
= 13502 0
ind 37
mul0 0
law 13505
mp 13503 13504 13506
* 0 6
= 13508 1
+ 36 0
+ 13320 0
= 13511 1
add0 36
law 13513
subst 13512 36 0 2728 13514
mulS 0 1
law 13516
subst 13509 13510 0 13515 13517
intro 13518
gen 13519
mp 13501 13507 13520
mp 38 13497 13521
intro 13522
+ 86 18
= 13524 1
+ 13166 5
= 13526 1
+ 13087 1
+ 17 86
+ 13529 1
+ 17 87
= 13530 13531
spec 13073 17 13074
spec 13532 1 13533
= 13526 13
spec 12575 5 12576
refl 19
law 13537
subst 13535 18 13087 13536 13538
subst 13527 13528 31 13534 13539
= 1 13526
+ 13166 1
+ 86 25
= 13542 13543
= 13043 13028
all 13545
spec 23 17 2728
spec 13546 5 13547
spec 13544 1 13548
subst 13541 19 20 13549 13538
subst 13525 19 31 13540 13550
gen 13551
gen 13552
gen 13553
mp 35 13523 13554
intro 13555
+ 17 13
+ 12545 17
= 1 13558
spec 13546 1 13547
spec 13072 5 13560
refl 26
law 13562
subst 13559 26 13557 13561 13563
= 13524 87
refl 20
law 13566
subst 13565 8 13 13107 13567
subst 13525 13557 26 13564 13568
subst 13527 20 26 13569 13549
gen 13570
gen 13571
gen 13572
mp 30 13556 13573
intro 13574
+ 18 2804
+ 17 13209
= 13576 13577
imp 21 13578
all 13579
+ 8 0
+ 5 9188
= 13581 13582
ind 21
+ 18 0
= 13585 1
= 18 25
= 1 9190
refl 9188
law 13589
subst 13588 9188 1 9194 13590
refl 8
law 13592
subst 13587 1 9188 13591 13593
add0 8
law 13595
subst 13586 8 13582 13594 13596
mp 13583 13584 13597
+ 13166 6
= 13599 1
s 19
s 13526
= 13602 1
s 20
s 13524
= 13605 1
+ 17 9
+ 86 713
= 13608 87
= 1 13247
refl 13209
law 13611
subst 13610 13209 9 13299 13612
refl 13607
law 13614
subst 13609 9 13209 13613 13615
= 1 13608
addS 17 8
law 13618
subst 13617 13607 13604 13619 13615
subst 13606 13607 13577 13616 13620
= 13602 2804
refl 13601
law 13623
subst 13622 19 20 2728 13624
subst 13603 13604 13577 13621 13625
addS 18 1
law 13627
subst 13600 13601 13577 13626 13628
intro 13629
gen 13630
mp 13580 13598 13631
gen 13632
gen 13633
mp 24 13575 13634
intro 13635
+ 2804 5
= 13209 13637
imp 14 13638
all 13639
= 9188 2
ind 14
+ 0 5
= 1 13643
refl 2
law 13645
subst 13644 2 1 13160 13646
subst 13136 1 2 13647 9194
mp 13641 13642 13648
= 13247 1
= 713 1
s 13
+ 6 17
= 1 13653
spec 11 1 2728
spec 10 5 13655
refl 13637
law 13657
subst 13654 13637 13652 13656 13658
= 713 2804
refl 9
law 13661
subst 13660 8 13 2728 13662
subst 13651 13652 13637 13659 13663
subst 13650 9 13637 13664 13299
intro 13665
gen 13666
mp 13640 13649 13667
gen 13668
mp 16 13636 13669
intro 13670
+ 6 2804
s 13209
= 13672 13673
imp 10 13674
all 13675
+ 2804 0
= 13677 9189
ind 10
+ 6 0
= 13680 1
= 6 2804
subst 13682 1 9188 13591 2813
add0 2804
law 13684
subst 13681 2804 9189 13683 13685
mp 13678 13679 13686
+ 120 6
= 13688 1
s 7
+ 120 5
s 13691
= 13692 1
s 9
s 713
= 13695 2804
refl 13694
law 13697
subst 13696 9 13209 13613 13698
= 13692 2804
refl 13690
law 13701
subst 13700 7 9 2728 13702
subst 13693 13694 13673 13699 13703
addS 6 1
law 13705
subst 13689 13690 13673 13704 13706
intro 13707
gen 13708
mp 13676 13687 13709
gen 13710
mp 12 13671 13711
intro 13712
+ 0 2804
= 13714 2804
imp 3 13715
all 13716
+ 0 0
= 13718 0
ind 3
add0 0
law 13721
mp 13719 13720 13722
+ 0 6
= 13724 1
s 2
s 13643
= 13727 2804
refl 13726
law 13729
subst 13728 2 1 2728 13730
addS 0 1
law 13732
subst 13725 13726 2804 13731 13733
intro 13734
gen 13735
mp 13717 13723 13736
mp 4 13713 13737"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ n2))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ n2)))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n4) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((n12 + n13) + n14) = n6) → False)) → False) → (((n12 * n13) = 0) → False)) → False))))))))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n7))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n7)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ ((n5 * n6) * n7)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ ((n5 * n6) * n7))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n5) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n16 : Nat, ((n10 = ((n16 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ n7)) → False)) → False))))) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n5) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ n7)) → False)) → False))))) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n5) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → (((n15 = n16) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n5) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) → False)) → False) → (((∀ n25 : Nat, ((n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) → False)) → False) → (((∀ n25 : Nat, ((n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n11))) → False)) → False) → (((∀ n25 : Nat, ((n10 = ((n25 * (Nat.succ ((Nat.succ n18) * n11))) + n23)) → False)) → False) → False)) → False) → ((((((((∀ n25 : Nat, (((n23 + n25) = n7) → False)) → False) → ((n23 + n24) = n7)) → ((((∀ n25 : Nat, (((n7 + n25) = n23) → False)) → False) → (n24 = 0)) → False)) → False) → ((n20 = ((n21 * n23) + (n22 * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n5) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) → False)) → False) → (((∀ n25 : Nat, ((n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) → False)) → False) → (((∀ n25 : Nat, ((n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n13))) → False)) → False) → (((∀ n25 : Nat, ((n12 = ((n25 * (Nat.succ ((Nat.succ n18) * n13))) + n23)) → False)) → False) → False)) → False) → ((((((((∀ n25 : Nat, (((n23 + n25) = n7) → False)) → False) → ((n23 + n24) = n7)) → ((((∀ n25 : Nat, (((n7 + n25) = n23) → False)) → False) → (n24 = 0)) → False)) → False) → ((n20 = ((n21 * n23) + (n22 * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → (((n2 + n4) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (n0 * n1)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (n0 * n1))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n9) → False)) → False))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n5) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n4) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n7 * n5) + n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n7 * n5) + n8)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n7 * n5) + n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ ((n7 * n5) + n8)) * n3))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((n9 + n10) + n11) = n6) → False)) → False) → (((n9 * n10) = 0) → False)) → False))))))))) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → (((((n4 + n7) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (n5 * n6))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (n5 * n6)))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n9)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n9))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ n9))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ n9)))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((n10 + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n5) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n16 : Nat, ((n10 = ((n16 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ n9)) → False)) → False))))) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n5) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ n9)) → False)) → False))))) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n5) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → (((n15 = n16) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n5) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) → False)) → False) → (((∀ n25 : Nat, ((n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) → False)) → False) → (((∀ n25 : Nat, ((n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n11))) → False)) → False) → (((∀ n25 : Nat, ((n10 = ((n25 * (Nat.succ ((Nat.succ n18) * n11))) + n23)) → False)) → False) → False)) → False) → ((((((((∀ n25 : Nat, (((n23 + n25) = n9) → False)) → False) → ((n23 + n24) = n9)) → ((((∀ n25 : Nat, (((n9 + n25) = n23) → False)) → False) → (n24 = 0)) → False)) → False) → ((n20 = ((n21 * n23) + (n22 * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n5) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) → False)) → False) → (((∀ n25 : Nat, ((n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) → False)) → False) → (((∀ n25 : Nat, ((n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n13))) → False)) → False) → (((∀ n25 : Nat, ((n12 = ((n25 * (Nat.succ ((Nat.succ n18) * n13))) + n23)) → False)) → False) → False)) → False) → ((((((((∀ n25 : Nat, (((n23 + n25) = n9) → False)) → False) → ((n23 + n24) = n9)) → ((((∀ n25 : Nat, (((n9 + n25) = n23) → False)) → False) → (n24 = 0)) → False)) → False) → ((n20 = ((n21 * n23) + (n22 * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ n2))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ n2)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n3 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n4)) → ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ ((n10 * n5) + n11)) * n3))) + n13)))) → ((∃ n14 : Nat, (((n12 + n13) + n14) = n6)) ∧ ((n12 * n13) = 0)))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n7))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n7)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ ((n5 * n6) * n7)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ ((n5 * n6) * n7))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)))))))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n5)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n16 : Nat, (n10 = ((n16 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ n7))))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n5)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ n7))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n5)) ∧ (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) ∧ ((n15 = n16) → False))))))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n5)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1)))) ∧ (∃ n25 : Nat, (n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)))) ∧ (((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3)))) ∧ (∃ n25 : Nat, (n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)))) ∧ (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n11)))) ∧ (∃ n25 : Nat, (n10 = ((n25 * (Nat.succ ((Nat.succ n18) * n11))) + n23)))) ∧ ((((∃ n25 : Nat, ((n23 + n25) = n7)) → ((n23 + n24) = n7)) ∧ ((∃ n25 : Nat, ((n7 + n25) = n23)) → (n24 = 0))) ∧ (n20 = ((n21 * n23) + (n22 * n24))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n5)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1)))) ∧ (∃ n25 : Nat, (n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)))) ∧ (((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3)))) ∧ (∃ n25 : Nat, (n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)))) ∧ (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n13)))) ∧ (∃ n25 : Nat, (n12 = ((n25 * (Nat.succ ((Nat.succ n18) * n13))) + n23)))) ∧ ((((∃ n25 : Nat, ((n23 + n25) = n7)) → ((n23 + n24) = n7)) ∧ ((∃ n25 : Nat, ((n7 + n25) = n23)) → (n24 = 0))) ∧ (n20 = ((n21 * n23) + (n22 * n24))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20)))))))))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → (((n2 + n4) = n3) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n5)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (n0 * n1)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (n0 * n1))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ n1))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ n1)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)))))))) → ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n7)) → (∃ n10 : Nat, (((Nat.succ n8) + n10) = n9)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n5)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n4)) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n7 * n5) + n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n7 * n5) + n8)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n7 * n5) + n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ ((n7 * n5) + n8)) * n3))) + n10)))) → ((∃ n11 : Nat, (((n9 + n10) + n11) = n6)) ∧ ((n9 * n10) = 0)))))))))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) ∧ (((n4 + n7) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (n5 * n6))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (n5 * n6)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n9)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n9))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ n9))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ n9)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n11)))))))) ∧ ((∃ n12 : Nat, ((n10 + n12) = n8)) ∧ (∃ n12 : Nat, (((Nat.succ n8) + n12) = n11))))))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n5)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n16 : Nat, (n10 = ((n16 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ n9))))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n5)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ n9))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n5)) ∧ (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) ∧ ((n15 = n16) → False))))))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n5)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1)))) ∧ (∃ n25 : Nat, (n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)))) ∧ (((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3)))) ∧ (∃ n25 : Nat, (n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)))) ∧ (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n11)))) ∧ (∃ n25 : Nat, (n10 = ((n25 * (Nat.succ ((Nat.succ n18) * n11))) + n23)))) ∧ ((((∃ n25 : Nat, ((n23 + n25) = n9)) → ((n23 + n24) = n9)) ∧ ((∃ n25 : Nat, ((n9 + n25) = n23)) → (n24 = 0))) ∧ (n20 = ((n21 * n23) + (n22 * n24))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n5)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1)))) ∧ (∃ n25 : Nat, (n0 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n1))) + n21)))) ∧ (((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3)))) ∧ (∃ n25 : Nat, (n2 = ((n25 * (Nat.succ ((Nat.succ ((n14 * n5) + n18)) * n3))) + n22)))) ∧ (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n18) * n13)))) ∧ (∃ n25 : Nat, (n12 = ((n25 * (Nat.succ ((Nat.succ n18) * n13))) + n23)))) ∧ ((((∃ n25 : Nat, ((n23 + n25) = n9)) → ((n23 + n24) = n9)) ∧ ((∃ n25 : Nat, ((n9 + n25) = n23)) → (n24 = 0))) ∧ (n20 = ((n21 * n23) + (n22 * n24))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20)))))))))))))))))))))))))))))))))))))))))))))))) :=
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
