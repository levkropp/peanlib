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
= 2 0
v n0
v n1
+ 5 1
= 4 6
imp 3 7
+ 1 4
= 9 2
bot
imp 10 11
all 12
imp 13 11
s 5
+ 15 4
= 16 2
imp 17 11
all 18
imp 19 11
* 2 4
+ 21 5
v n2
+ 23 1
= 22 24
imp 25 11
all 26
imp 27 11
imp 28 11
imp 20 29
imp 30 11
imp 14 31
imp 32 11
imp 8 33
imp 34 11
= 4 1
imp 35 36
all 37
= 4 5
imp 3 39
= 22 23
imp 41 11
all 42
imp 43 11
imp 44 11
imp 20 45
imp 46 11
imp 14 47
imp 48 11
imp 40 49
imp 50 11
= 4 0
imp 51 52
all 53
imp 38 54
imp 54 38
imp 56 11
imp 55 57
imp 58 11
all 59"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 1 111
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
* 111 1
+ 271 5
= 272 126
imp 273 83
all 274
imp 275 83
imp 276 83
imp 249 277
imp 278 83
imp 270 279
imp 280 83
imp 266 281
imp 282 83
imp 254 283
all 284
all 285
all 286
all 287
= 5 0
= 1 17
imp 289 290
= 215 17
imp 292 83
all 293
imp 294 83
= 7 17
imp 296 83
all 297
imp 298 83
+ 70 5
= 300 111
imp 301 83
all 302
imp 303 83
imp 304 83
imp 299 305
imp 306 83
imp 295 307
imp 308 83
imp 291 309
imp 310 83
imp 311 83
all 312
imp 313 83
all 314
all 315
= 111 5
= 17 1
+ 111 17
= 319 8
imp 318 320
imp 317 321
all 322
all 323
all 324
all 325
imp 172 107
all 327
all 328
s 51
= 330 0
= 1 5
imp 331 332
= 215 330
imp 334 83
all 335
imp 336 83
= 7 330
imp 338 83
all 339
imp 340 83
* 330 1
+ 342 5
= 343 17
imp 344 83
all 345
imp 346 83
imp 347 83
imp 341 348
imp 349 83
imp 337 350
imp 351 83
imp 333 352
imp 353 83
= 1 51
imp 191 355
imp 354 356
all 357
all 358
+ 1 1
= 5 360
imp 361 83
all 362
imp 363 83
= 342 5
imp 365 83
all 366
imp 367 83
imp 364 368
imp 368 364
imp 370 83
imp 369 371
imp 372 83
all 373
= 8 0
imp 375 83
all 376
imp 377 83
imp 378 190
all 379
= 271 17
imp 381 83
all 382
imp 383 83
= 271 18
imp 385 83
all 386
imp 387 83
= 271 5
imp 389 83
all 390
imp 391 83
imp 388 392
imp 384 393
all 394
all 395
all 396
imp 388 384
imp 392 398
all 399
all 400
all 401
+ 17 147
+ 0 271
= 403 404
imp 405 83
all 406
imp 407 83
imp 408 83
all 409
imp 410 83
= 70 5
imp 412 83
all 413
imp 414 83
imp 411 415
all 416
all 417
* 126 5
+ 111 419
* 126 1
+ 17 421
= 420 422
imp 423 83
all 424
imp 425 83
imp 426 83
all 427
imp 428 83
+ 17 419
+ 111 421
= 430 431
imp 432 83
all 433
imp 434 83
imp 435 83
all 436
imp 437 83
imp 429 438
all 439
all 440
all 441
imp 264 289
= 7 126
imp 444 83
all 445
imp 446 83
* 111 17
+ 448 1
= 449 126
imp 450 83
imp 447 451
imp 452 83
imp 453 83
all 454
imp 455 83
imp 270 456
imp 457 83
imp 443 458
imp 459 83
imp 254 460
all 461
all 462
all 463
all 464
imp 289 190
imp 295 257
imp 467 83
imp 466 468
imp 469 83
imp 470 83
all 471
imp 472 83
all 473
all 474
imp 199 299
all 476
all 477
s 126
+ 479 1
v n5
s 481
= 480 482
imp 483 83
all 484
imp 485 83
* 479 5
+ 487 111
= 488 481
* 479 1
+ 490 17
= 491 481
imp 492 203
imp 489 493
imp 486 494
all 495
all 496
all 497
all 498
all 499
all 500
+ 227 1
= 502 481
imp 503 83
all 504
imp 505 83
* 126 111
+ 507 17
= 508 481
imp 509 83
imp 506 510
imp 511 83
= 7 481
imp 513 83
all 514
imp 515 83
+ 419 1
= 517 481
imp 518 83
imp 516 519
imp 520 83
imp 318 83
imp 317 522
imp 523 83
imp 521 524
imp 512 525
all 526
all 527
all 528
all 529
all 530
all 531
imp 283 254
imp 460 533
imp 270 534
all 535
all 536
all 537
all 538
imp 283 251
imp 460 540
all 541
all 542
all 543
all 544
+ 126 271
= 403 546
imp 547 83
all 548
imp 549 83
imp 550 83
all 551
imp 552 83
imp 311 553
all 554
all 555
all 556
= 25 69
imp 558 83
all 559
imp 560 83
imp 219 561
all 562
all 563
imp 191 107
imp 415 565
all 566
all 567
+ 17 126
* 481 5
+ 569 570
+ 17 111
* 481 1
+ 572 573
= 571 574
imp 575 83
all 576
imp 577 83
imp 578 83
all 579
imp 580 83
+ 126 570
+ 111 573
= 582 583
imp 584 83
all 585
imp 586 83
imp 587 83
all 588
imp 589 83
imp 581 590
all 591
all 592
all 593
all 594
imp 590 581
all 596
all 597
all 598
all 599
imp 415 411
all 601
all 602
+ 319 421
= 420 604
imp 605 83
all 606
imp 607 83
imp 608 83
all 609
imp 610 83
imp 611 392
imp 392 611
imp 613 83
imp 612 614
imp 615 83
all 616
all 617
all 618
+ 572 1
= 620 5
imp 621 83
all 622
imp 623 83
imp 185 624
imp 429 625
all 626
all 627
all 628
+ 5 111
= 168 630
imp 631 83
all 632
imp 633 83
imp 634 107
imp 429 635
all 636
all 637
all 638
= 168 111
imp 640 83
all 641
imp 642 83
imp 249 103
imp 643 644
imp 429 645
all 646
all 647
all 648
+ 111 570
+ 17 573
= 650 651
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
= 582 651
imp 659 83
all 660
imp 661 83
imp 662 83
all 663
imp 664 83
imp 658 665
imp 590 666
all 667
all 668
all 669
all 670
+ 17 271
= 403 672
imp 673 83
all 674
imp 675 83
imp 676 83
all 677
imp 678 83
all 679
all 680
* 0 5
+ 111 682
+ 17 48
= 683 684
imp 685 83
all 686
imp 687 83
imp 688 83
all 689
imp 690 83
imp 691 103
imp 103 691
imp 693 83
imp 692 694
imp 695 83
all 696
all 697
= 126 0
= 5 111
imp 699 700
= 215 481
imp 702 83
all 703
imp 704 83
= 168 481
imp 706 83
all 707
imp 708 83
+ 573 17
= 710 126
imp 711 83
all 712
imp 713 83
imp 714 83
imp 709 715
imp 716 83
imp 705 717
imp 718 83
imp 701 719
imp 720 83
imp 699 290
+ 573 5
= 723 111
imp 724 83
all 725
imp 726 83
imp 727 83
imp 516 728
imp 729 83
imp 705 730
imp 731 83
imp 722 732
imp 733 83
v n6
* 735 5
+ 481 736
* 735 1
+ 126 738
= 737 739
imp 740 83
all 741
imp 742 83
imp 743 83
all 744
imp 745 83
imp 746 103
imp 103 746
imp 748 83
imp 747 749
imp 750 83
imp 734 751
imp 721 752
all 753
all 754
all 755
all 756
all 757
imp 264 700
+ 271 17
= 760 126
imp 761 83
all 762
imp 763 83
imp 764 83
imp 643 765
imp 766 83
imp 270 767
imp 768 83
imp 759 769
imp 770 83
imp 283 103
imp 771 772
all 773
all 774
all 775
all 776
= 300 0
imp 778 83
all 779
imp 780 83
imp 781 83
imp 299 782
imp 783 83
imp 295 784
imp 785 83
imp 466 786
imp 787 83
imp 788 190
all 789
all 790
= 70 111
imp 792 83
all 793
imp 794 83
imp 190 795
imp 795 190
imp 797 83
imp 796 798
imp 799 83
imp 311 800
all 801
all 802
all 803
+ 126 69
+ 111 70
= 805 806
imp 807 83
all 808
imp 809 83
imp 810 83
all 811
imp 812 83
imp 289 265
= 300 126
imp 815 83
all 816
imp 817 83
imp 818 83
imp 299 819
imp 820 83
imp 295 821
imp 822 83
imp 814 823
imp 824 83
imp 825 290
all 826
imp 185 827
imp 813 828
all 829
all 830
all 831
imp 354 190
all 833
imp 364 834
imp 834 364
imp 836 83
imp 835 837
imp 838 83
all 839
imp 364 83
imp 354 355
all 842
imp 841 843
imp 843 841
imp 845 83
imp 844 846
imp 847 83
all 848
= 51 360
imp 850 83
all 851
imp 852 83
imp 853 83
* 330 5
+ 111 855
+ 17 342
= 856 857
imp 858 83
all 859
imp 860 83
imp 861 83
all 862
imp 863 83
= 17 360
imp 865 83
all 866
imp 867 83
imp 868 364
imp 364 868
imp 870 83
imp 869 871
imp 872 83
imp 864 873
imp 873 864
imp 875 83
imp 874 876
imp 877 83
all 878
all 879
+ 132 570
+ 319 573
= 881 882
imp 883 83
all 884
imp 885 83
imp 886 83
all 887
imp 888 83
imp 889 590
all 890
all 891
all 892
all 893
imp 590 889
all 895
all 896
all 897
all 898
= 18 360
imp 900 83
all 901
imp 902 83
imp 903 873
imp 873 903
imp 905 83
imp 904 906
imp 907 83
all 908
all 909
+ 5 51
= 911 360
imp 912 83
all 913
imp 914 83
imp 915 841
imp 841 915
imp 917 83
imp 916 918
imp 919 83
all 920
= 5 17
imp 331 922
= 168 330
imp 924 83
all 925
imp 926 83
+ 342 17
= 928 111
imp 929 83
all 930
imp 931 83
imp 932 83
imp 927 933
imp 934 83
imp 337 935
imp 936 83
imp 923 937
imp 938 83
+ 17 51
= 1 940
imp 331 941
+ 111 51
= 343 943
imp 944 83
all 945
imp 946 83
imp 947 83
imp 341 948
imp 949 83
imp 337 950
imp 951 83
imp 942 952
imp 953 83
= 8 51
imp 954 955
imp 939 956
all 957
all 958
all 959
= 1 911
imp 331 961
= 343 940
imp 963 83
all 964
imp 965 83
imp 966 83
imp 341 967
imp 968 83
imp 337 969
imp 970 83
imp 962 971
imp 972 83
imp 973 355
all 974
imp 834 975
imp 975 834
hyp
imp 954 83
all 979
= 1 943
imp 289 981
+ 126 51
= 300 983
imp 984 83
all 985
imp 986 83
imp 987 83
imp 299 988
imp 989 83
imp 295 990
imp 991 83
imp 982 992
imp 993 83
imp 994 83
all 995
imp 996 83
spec 315 911 978
spec 997 330 998
+ 0 51
= 911 1000
= 25 2
imp 1002 264
= 112 8
imp 1004 317
all 1005
spec 40 5 978
spec 1006 0 1007
spec 1003 51 1008
= 940 1
= 18 1
= 1 1000
spec 3 51 978
refl 1000
law 1014
subst 1012 1000 51 1013 1015
= 17 111
imp 331 1017
= 502 330
imp 1019 83
all 1020
imp 1021 83
+ 342 111
= 1023 126
imp 1024 83
all 1025
imp 1026 83
imp 1027 83
imp 1022 1028
imp 1029 83
imp 337 1030
imp 1031 83
imp 1018 1032
imp 1033 83
imp 331 981
= 343 983
imp 1036 83
all 1037
imp 1038 83
imp 1039 83
imp 341 1040
imp 1041 83
imp 337 1042
imp 1043 83
imp 1035 1044
imp 1045 83
= 25 51
imp 1046 1047
imp 1034 1048
= 5 126
imp 331 1050
= 928 481
imp 1052 83
all 1053
imp 1054 83
imp 1055 83
imp 927 1056
imp 1057 83
imp 337 1058
imp 1059 83
imp 1051 1060
imp 1061 83
= 1 983
imp 331 1063
+ 481 51
= 343 1065
imp 1066 83
all 1067
imp 1068 83
imp 1069 83
imp 341 1070
imp 1071 83
imp 337 1072
imp 1073 83
imp 1064 1074
imp 1075 83
imp 1076 955
imp 1062 1077
all 1078
spec 959 17 978
spec 1079 5 1080
spec 1049 1 1081
mp 939 1082 978
mp 954 1083 978
subst 1011 51 1000 1016 1084
= 25 18
imp 1046 355
spec 1087 1 978
mp 954 1088 978
refl 1
law 1090
subst 332 1 51 1089 1091
refl 51
law 1093
subst 355 51 1 1092 1094
refl 8
law 1096
subst 1086 1 51 1095 1097
subst 1010 8 1000 1085 1098
mp 1001 1009 1099
mp 289 978 1100
intro 1101
gen 1102
mp 980 999 1103
intro 1104
dne 1105
intro 1106
gen 1107
intro 1108
mp 977 978 1109
imp 331 290
= 343 111
imp 1112 83
all 1113
imp 1114 83
imp 1115 83
imp 341 1116
imp 1117 83
imp 337 1118
imp 1119 83
imp 1111 1120
imp 1121 83
imp 1122 83
all 1123
imp 825 83
all 1125
imp 1126 83
spec 315 5 978
spec 1127 330 1128
= 5 51
+ 0 5
= 1131 1000
+ 1 51
= 42 1133
= 17 51
imp 1134 1135
+ 1 111
= 1137 13
imp 1138 317
all 1139
spec 46 5 978
spec 1140 51 1141
spec 1136 0 1142
+ 0 17
= 1144 1
+ 5 17
= 1146 1
= 5 940
imp 331 1148
= 928 943
imp 1150 83
all 1151
imp 1152 83
imp 1153 83
imp 927 1154
imp 1155 83
imp 337 1156
imp 1157 83
imp 1149 1158
imp 1159 83
imp 331 700
= 928 126
imp 1162 83
all 1163
imp 1164 83
imp 1165 83
imp 927 1166
imp 1167 83
imp 337 1168
imp 1169 83
imp 1161 1170
imp 1171 83
imp 1046 955
imp 1172 1173
spec 1079 1 1080
spec 1174 5 1175
mp 1122 1176 978
mp 1160 1177 978
subst 1147 51 1000 1016 1178
= 42 1146
imp 331 265
= 343 126
imp 1182 83
all 1183
imp 1184 83
imp 1185 83
imp 341 1186
imp 1187 83
imp 337 1188
imp 1189 83
imp 1181 1190
imp 1191 83
imp 1192 190
spec 1193 1 978
mp 1122 1194 978
subst 332 1 0 1195 1091
refl 0
law 1197
subst 190 0 1 1196 1198
refl 13
law 1200
subst 1180 1 0 1199 1201
subst 1145 13 1000 1179 1202
mp 1132 1143 1203
mp 1130 978 1204
intro 1205
gen 1206
mp 1124 1129 1207
intro 1208
dne 1209
intro 1210
gen 1211
intro 1212
mp 976 1110 1213
intro 1214
gen 1215
intro 1216
= 111 360
imp 1218 83
all 1219
imp 1220 83
imp 1221 83
+ 51 0
add0 51
law 1224
= 18 215
imp 103 1226
imp 1135 1227
= 126 5
= 132 8
imp 318 1230
imp 1229 1231
all 1232
all 1233
spec 325 5 978
spec 1234 1 1235
spec 323 51 1236
spec 1228 0 1237
imp 1192 355
all 1239
imp 1222 1240
imp 1240 1222
imp 1242 83
imp 1241 1243
spec 848 17 978
mp 1241 978 978
intro 1246
intro 1247
mp 1244 1245 1248
intro 1249
dne 1250
mp 1222 1251 978
spec 1239 5 1252
mp 939 1253 978
mp 1130 1238 1254
imp 1046 190
= 943 360
imp 1257 83
all 1258
imp 1259 83
all 1256
imp 1260 1261
imp 1261 1260
imp 1263 83
imp 1262 1264
spec 839 940 978
mp 1262 978 978
intro 1267
intro 1268
mp 1265 1266 1269
intro 1270
dne 1271
imp 1260 1222
imp 1222 1260
imp 1274 83
imp 1273 1275
spec 920 17 978
mp 1274 978 978
intro 1278
intro 1279
mp 1276 1277 1280
intro 1281
dne 1282
mp 1222 1283 978
mp 1260 1272 1284
spec 1256 1 1285
mp 954 1286 978
mp 190 1255 1287
subst 1011 1223 51 1225 1288
mp 955 978 1289
intro 1290
= 18 2
imp 103 1292
imp 264 1293
spec 323 0 1236
spec 1294 51 1295
all 1193
imp 1221 1297
imp 1297 1221
imp 1299 83
imp 1298 1300
spec 839 17 978
mp 1298 978 978
intro 1303
intro 1304
mp 1301 1302 1305
intro 1306
dne 1307
mp 1221 1308 978
spec 1193 5 1309
mp 939 1310 978
mp 289 1296 1311
imp 1260 83
all 1087
imp 1313 1314
imp 1314 1313
imp 1316 83
imp 1315 1317
spec 848 940 978
mp 1315 978 978
intro 1320
intro 1321
mp 1318 1319 1322
intro 1323
dne 1324
mp 1273 978 978
intro 1326
intro 1327
mp 1276 1277 1328
intro 1329
dne 1330
mp 1260 1331 978
mp 1221 1332 978
intro 1333
mp 1313 1325 1334
spec 1087 1 1335
mp 954 1336 978
mp 355 1312 1337
subst 1011 1000 51 1013 1338
mp 955 978 1339
intro 1340
mp 1222 1291 1341
intro 1342
dne 1343
intro 1344
intro 1345
gen 1346
gen 1347
gen 1348
mp 960 1217 1349
intro 1350
imp 364 853
imp 853 364
imp 1353 83
imp 1352 1354
imp 1355 83
imp 915 1356
imp 1356 915
imp 1358 83
imp 1357 1359
spec 909 1 978
spec 908 51 1361
mp 1357 978 978
intro 1363
intro 1364
mp 1360 1362 1365
intro 1366
dne 1367
mp 915 1368 978
mp 1352 978 978
intro 1370
intro 1371
mp 1355 1369 1372
intro 1373
dne 1374
mp 364 1375 978
mp 853 978 1376
intro 1377
intro 1378
mp 916 978 1379
mp 1358 978 978
intro 1381
intro 1382
mp 1360 1362 1383
intro 1384
dne 1385
mp 364 978 978
intro 1387
dne 1388
intro 1389
mp 1352 978 1390
mp 853 978 978
intro 1392
dne 1393
intro 1394
mp 1353 1391 1395
intro 1396
mp 1356 1386 1397
intro 1398
mp 917 1380 1399
intro 1400
gen 1401
mp 921 1351 1402
intro 1403
+ 126 855
= 1405 857
imp 1406 83
all 1407
imp 1408 83
imp 1409 83
all 1410
imp 1411 83
imp 1221 364
imp 364 1221
imp 1414 83
imp 1413 1415
imp 1416 83
imp 1412 1417
imp 1417 1412
imp 1419 83
imp 1418 1420
imp 1421 83
spec 879 5 978
spec 1422 1 1423
mp 874 978 978
intro 1425
intro 1426
mp 877 1424 1427
intro 1428
dne 1429
+ 319 855
+ 17 17
+ 1432 342
= 1431 1433
imp 1434 83
all 1435
imp 1436 83
imp 1437 83
all 1438
imp 1439 83
+ 132 855
+ 319 342
= 1441 1442
imp 1443 83
all 1444
imp 1445 83
imp 1446 83
all 1447
imp 1448 83
+ 111 342
= 1405 1450
imp 1451 83
all 1452
imp 1453 83
imp 1454 83
all 1455
imp 1456 83
imp 1449 1457
+ 481 17
+ 1459 855
= 1460 1442
imp 1461 83
all 1462
imp 1463 83
imp 1464 83
all 1465
imp 1466 83
+ 481 855
= 1468 1450
imp 1469 83
all 1470
imp 1471 83
imp 1472 83
all 1473
imp 1474 83
imp 1467 1475
all 1476
all 1458
all 1478
spec 893 330 978
spec 1479 5 1480
spec 1477 1 1481
spec 1458 1 1482
+ 0 855
= 1484 1433
imp 1485 83
all 1486
imp 1487 83
imp 1488 83
all 1489
imp 1490 83
+ 0 342
= 1431 1492
imp 1493 83
all 1494
imp 1495 83
imp 1496 83
all 1497
imp 1498 83
+ 126 111
+ 1500 855
= 1501 1492
imp 1502 83
all 1503
imp 1504 83
imp 1505 83
all 1506
imp 1507 83
= 1484 857
imp 1509 83
all 1510
imp 1511 83
imp 1512 83
all 1513
imp 1514 83
= 1501 857
imp 1516 83
all 1517
imp 1518 83
imp 1519 83
all 1520
imp 1521 83
imp 1515 1522
imp 1508 1523
+ 481 126
+ 1525 855
= 1526 1450
imp 1527 83
all 1528
imp 1529 83
imp 1530 83
all 1531
imp 1532 83
= 1526 857
imp 1534 83
all 1535
imp 1536 83
imp 1537 83
all 1538
imp 1539 83
imp 864 1540
imp 1533 1541
all 1542
imp 864 1412
imp 1457 1544
all 1545
all 1546
spec 670 330 978
spec 1547 8 1548
spec 1543 0 1549
spec 1524 360 1550
= 342 18
imp 1552 83
all 1553
imp 1554 83
+ 17 855
= 1556 1492
imp 1557 83
all 1558
imp 1559 83
imp 1560 83
all 1561
imp 1562 83
imp 368 1563
spec 602 330 978
spec 1564 8 1565
imp 903 1555
imp 1555 903
imp 1568 83
imp 1567 1569
spec 373 8 978
mp 1567 978 978
intro 1572
intro 1573
mp 1570 1571 1574
intro 1575
dne 1576
mp 903 1577 978
mp 1555 1566 1578
mp 1499 1551 1579
+ 1432 855
= 1581 1492
imp 1582 83
all 1583
imp 1584 83
imp 1585 83
all 1586
imp 1587 83
+ 111 111
+ 1589 855
= 1590 857
imp 1591 83
all 1592
imp 1593 83
imp 1594 83
all 1595
imp 1596 83
+ 1589 342
= 1556 1598
imp 1599 83
all 1600
imp 1601 83
imp 1602 83
all 1603
imp 1604 83
imp 1597 1605
= 1556 1450
imp 1607 83
all 1608
imp 1609 83
imp 1610 83
all 1611
imp 1612 83
imp 864 1613
all 1614
spec 441 330 978
spec 1615 360 1616
spec 1606 0 1617
+ 5 5
= 342 1619
imp 1620 83
all 1621
imp 1622 83
spec 1564 360 1565
= 1619 360
imp 1625 83
all 1626
imp 1627 83
imp 1628 1623
imp 1623 1628
imp 1630 83
imp 1629 1631
spec 373 360 978
mp 1629 978 978
intro 1634
intro 1635
mp 1632 1633 1636
intro 1637
dne 1638
= 360 360
spec 1626 1 978
refl 360
law 1642
mp 1640 1641 1643
intro 1644
mp 1628 1639 1645
mp 1623 1624 1646
mp 1588 1618 1647
mp 1491 1580 1648
mp 1440 1483 1649
mp 864 1430 1650
intro 1651
mp 904 978 1652
mp 1568 978 978
intro 1654
intro 1655
mp 1570 1571 1656
intro 1657
dne 1658
imp 1563 368
spec 417 330 978
spec 1660 8 1661
= 1501 1598
imp 1663 83
all 1664
imp 1665 83
imp 1666 83
all 1667
imp 1668 83
imp 1597 1522
imp 1669 1670
spec 1543 360 1549
spec 1671 0 1672
imp 1457 1449
imp 1475 1467
all 1675
all 1674
all 1677
spec 898 330 978
spec 1678 5 1679
spec 1676 1 1680
spec 1674 1 1681
mp 875 978 978
intro 1683
intro 1684
mp 877 1424 1685
intro 1686
dne 1687
mp 873 1688 978
mp 864 1682 1689
mp 1440 1673 1690
mp 1588 1691 1647
mp 1499 1662 1692
mp 1555 1659 1693
intro 1694
mp 905 1653 1695
intro 1696
gen 1697
gen 1698
mp 910 1404 1699
intro 1700
+ 481 111
+ 1702 736
+ 1500 738
= 1703 1704
imp 1705 83
all 1706
imp 1707 83
imp 1708 83
all 1709
imp 1710 83
+ 735 126
v n7
* 1713 5
+ 1712 1714
* 1713 1
+ 1525 1716
= 1715 1717
imp 1718 83
all 1719
imp 1720 83
imp 1721 83
all 1722
imp 1723 83
* 735 17
+ 1702 1725
= 1726 1704
imp 1727 83
all 1728
imp 1729 83
spec 1722 5 978
spec 1728 1 978
= 1726 1
+ 582 17
+ 481 1725
+ 1735 111
= 1736 1
+ 583 17
+ 126 736
+ 1739 111
= 1740 1
* 1 481
+ 1742 572
+ 1500 736
= 1 1744
= 1744 1
+ 572 1742
+ 111 126
* 5 735
+ 1748 1749
= 1750 1
+ 1742 111
+ 17 1752
+ 1749 1
+ 111 1754
+ 1749 112
= 1755 1756
+ 126 8
+ 5 127
= 1758 1759
all 1760
spec 34 17 978
spec 1761 1742 1762
spec 1757 111 1763
+ 111 1742
+ 17 1765
+ 126 1749
+ 111 1767
= 1768 112
+ 1 126
= 127 1770
spec 15 111 978
spec 1771 1742 1772
refl 1766
law 1774
subst 1769 1765 1752 1773 1775
+ 1748 1
+ 111 127
= 1777 1778
+ 126 5
+ 1780 1
= 1781 1758
all 1782
spec 23 17 978
spec 1783 111 1784
spec 1779 1742 1785
subst 1751 1766 1753 1776 1786
subst 1751 1753 1743 1764 1787
+ 1748 736
= 1789 1777
* 1 735
= 738 1791
spec 66 481 978
spec 1792 1 1793
refl 574
law 1795
subst 1790 573 1742 1794 1796
+ 1 736
= 1744 1798
spec 1771 17 1772
refl 882
law 1801
subst 1799 319 572 1800 1802
subst 1746 574 1747 1797 1803
subst 1746 1747 1743 1788 1804
subst 1745 882 1743 1805 1802
+ 1752 17
+ 1749 126
+ 1808 111
= 1809 1
+ 1742 319
+ 1749 1500
= 1812 1754
refl 1811
law 1814
subst 1813 319 572 1800 1815
+ 1808 1
+ 1749 127
= 1817 1818
* 17 1713
+ 1820 5
+ 1821 1
+ 1820 8
= 1822 1823
all 1824
spec 23 1742 978
spec 1825 111 1826
spec 1819 17 1827
subst 1810 1811 1743 1816 1828
= 1740 1137
= 1739 1
= 1739 127
refl 583
law 1833
subst 1832 573 1742 1794 1834
subst 1831 1765 1752 1773 1835
refl 1738
law 1837
subst 1830 583 1752 1836 1838
subst 1741 1807 1743 1829 1839
subst 1741 1743 882 1806 1840
= 1736 1137
refl 1734
law 1843
subst 1842 582 583 978 1844
subst 1737 1738 882 1841 1845
* 5 481
+ 1847 569
= 1 1736
+ 1847 126
+ 1850 17
* 17 735
+ 1852 481
+ 1853 111
= 1854 1
+ 1847 132
+ 1852 1702
+ 1852 1
= 1857 1858
+ 481 1
+ 1 481
= 1860 1861
spec 15 126 978
spec 1862 17 1863
refl 1856
law 1865
subst 1859 132 569 1864 1866
+ 1853 1
+ 1852 1860
= 1868 1869
* 111 1713
+ 1871 5
+ 1872 1
+ 1871 8
= 1873 1874
all 1875
spec 23 1847 978
spec 1876 126 1877
spec 1870 17 1878
subst 1855 1856 1848 1867 1879
= 1735 1
+ 126 1847
spec 1862 1847 1863
= 1735 1860
spec 1792 5 1793
refl 582
law 1886
subst 1884 570 1847 1885 1887
subst 1881 1882 1850 1883 1888
subst 1842 582 1850 1889 1844
subst 1737 1851 1848 1880 1890
subst 1849 1734 1848 1891 1844
+ 569 1847
+ 111 481
+ 1894 1852
= 1895 1
+ 17 1850
+ 111 1858
+ 1852 112
= 1898 1899
spec 1761 1847 1762
spec 1900 126 1901
+ 17 1882
+ 481 1852
+ 111 1904
= 1905 112
refl 1903
law 1907
subst 1906 1882 1850 1883 1908
+ 1894 1
+ 111 1860
= 1910 1911
spec 1783 126 1784
spec 1912 1847 1913
subst 1896 1903 1897 1909 1914
subst 1896 1897 1848 1902 1915
+ 1894 1725
= 1917 1910
refl 571
law 1919
subst 1918 570 1847 1885 1920
+ 1 1725
= 1726 1922
refl 881
law 1924
subst 1923 132 569 1864 1925
subst 1733 571 1893 1921 1926
subst 1733 1893 1848 1916 1927
subst 1733 1848 1734 1892 1928
subst 1733 1734 882 1846 1929
mp 883 1732 1930
intro 1931
mp 1730 1731 1932
intro 1933
mp 1724 978 1934
intro 1935
gen 1936
mp 586 978 1937
intro 1938
dne 1939
mp 1711 978 1940
intro 1941
gen 1942
mp 589 978 1943
intro 1944
dne 1945
intro 1946
gen 1947
gen 1948
gen 1949
gen 1950
mp 899 1701 1951
intro 1952
+ 735 1714
+ 481 1716
= 1954 1955
imp 1956 83
all 1957
imp 1958 83
imp 1959 83
all 1960
imp 1961 83
= 1735 739
imp 1963 83
all 1964
imp 1965 83
spec 1960 5 978
spec 1964 1 978
+ 17 582
+ 17 583
= 1969 1970
+ 1 1735
+ 1 1739
= 1972 1973
= 1735 1739
imp 1974 1975
* 1713 111
+ 735 1977
+ 1 1978
= 1979 13
= 1978 5
imp 1980 1981
all 1982
spec 46 582 978
spec 1983 583 1984
spec 1976 17 1985
+ 111 1735
= 1987 1
+ 111 1739
= 1 1989
= 1989 1
= 1989 112
refl 1970
law 1993
subst 1992 583 1752 1836 1994
subst 1991 1753 1743 1764 1995
subst 1990 1970 1743 1996 1994
subst 1746 1743 1970 1997 1805
subst 1733 882 1970 1998 978
= 1 1726
subst 2000 881 1848 1928 1925
= 1987 112
refl 1969
law 2003
subst 2002 582 1850 1889 2004
subst 1988 1897 1848 1902 2005
subst 1988 1848 881 2001 2006
subst 1988 881 1970 1999 2007
mp 1971 1986 2008
mp 584 1968 2009
intro 2010
mp 1966 1967 2011
intro 2012
mp 1962 978 2013
intro 2014
gen 2015
mp 885 978 2016
intro 2017
dne 2018
mp 746 978 2019
intro 2020
gen 2021
mp 888 978 2022
intro 2023
dne 2024
intro 2025
gen 2026
gen 2027
gen 2028
gen 2029
mp 894 1953 2030
intro 2031
spec 373 1 978
mp 370 978 978
intro 2034
intro 2035
mp 372 2033 2036
intro 2037
dne 2038
spec 1660 1 1661
= 856 1492
imp 2041 83
all 2042
imp 2043 83
imp 2044 83
all 2045
imp 2046 83
+ 126 342
= 856 2048
imp 2049 83
all 2050
imp 2051 83
imp 2052 83
all 2053
imp 2054 83
imp 1412 864
imp 2055 2056
spec 1547 1 1548
spec 1546 5 2058
spec 2057 0 2059
= 1556 2048
imp 2061 83
all 2062
imp 2063 83
imp 2064 83
all 2065
imp 2066 83
imp 1412 2067
spec 1615 5 1616
spec 2068 1 2069
mp 864 2070 978
mp 1613 2060 2071
= 342 17
imp 2073 83
all 2074
imp 2075 83
spec 1564 5 1565
imp 868 2076
imp 2076 868
imp 2079 83
imp 2078 2080
spec 373 5 978
mp 2078 978 978
intro 2083
intro 2084
mp 2081 2082 2085
intro 2086
dne 2087
mp 868 2088 978
mp 2076 2077 2089
mp 2047 2072 2090
mp 1563 2040 2091
mp 368 2039 2092
intro 2093
mp 869 978 2094
mp 2079 978 978
intro 2096
intro 2097
mp 2081 2082 2098
intro 2099
dne 2100
spec 1660 5 1661
= 1468 857
imp 2103 83
all 2104
imp 2105 83
imp 2106 83
all 2107
imp 2108 83
imp 864 2109
imp 1475 2110
all 2111
spec 1547 5 1548
spec 2112 1 2113
spec 1545 0 2114
spec 1615 1 1616
spec 1614 5 2116
mp 1613 2117 2071
mp 864 2115 2118
spec 1564 1 1565
mp 369 978 978
intro 2121
intro 2122
mp 372 2033 2123
intro 2124
dne 2125
mp 364 2126 978
mp 368 2120 2127
mp 1563 2119 2128
mp 2047 2102 2129
mp 2076 2101 2130
intro 2131
mp 870 2095 2132
intro 2133
intro 2134
mp 874 978 2135
imp 868 83
+ 51 855
= 2138 857
imp 2139 83
all 2140
imp 2141 83
imp 2142 83
all 2143
imp 2144 83
+ 51 342
= 856 2146
imp 2147 83
all 2148
imp 2149 83
imp 2150 83
all 2151
imp 2152 83
= 1405 2146
imp 2154 83
all 2155
imp 2156 83
imp 2157 83
all 2158
imp 2159 83
imp 2145 1412
imp 2160 2161
spec 2112 51 2113
spec 2162 1 2163
spec 1239 1 1252
mp 1122 2165 978
spec 1614 17 2116
+ 481 342
= 1556 2168
imp 2169 83
all 2170
imp 2171 83
imp 2172 83
all 2173
imp 2174 83
imp 1192 2175
= 1 126
imp 289 2177
= 300 481
imp 2179 83
all 2180
imp 2181 83
imp 2182 83
imp 299 2183
imp 2184 83
imp 295 2185
imp 2186 83
imp 2178 2187
imp 2188 83
+ 735 271
= 403 2190
imp 2191 83
all 2192
imp 2193 83
imp 2194 83
all 2195
imp 2196 83
imp 2189 2197
all 2198
spec 556 17 978
spec 2199 330 2200
spec 2176 1 2201
mp 1122 2202 978
mp 2067 2167 2203
subst 2109 1 51 2166 2204
mp 2160 978 2205
intro 2206
gen 2207
mp 1124 1129 2208
intro 2209
dne 2210
mp 2153 2164 2211
= 1556 2146
imp 2213 83
all 2214
imp 2215 83
imp 2216 83
all 2217
imp 2218 83
spec 1614 51 2116
imp 354 83
all 2221
spec 315 1 978
spec 314 330 2223
imp 1122 355
all 2225
imp 2137 2226
imp 2226 2137
imp 2228 83
imp 2227 2229
spec 848 5 978
mp 2227 978 978
intro 2232
intro 2233
mp 2230 2231 2234
intro 2235
dne 2236
imp 1221 868
imp 868 1221
imp 2239 83
imp 2238 2240
mp 2239 978 978
intro 2242
intro 2243
mp 2241 978 2244
intro 2245
dne 2246
mp 868 2247 978
mp 1221 978 2248
intro 2249
mp 2137 2237 2250
spec 2225 1 2251
mp 354 2252 978
imp 1122 2067
+ 481 271
= 403 2255
imp 2256 83
all 2257
imp 2258 83
imp 2259 83
all 2260
imp 2261 83
imp 825 2262
all 2263
spec 556 5 978
spec 2264 330 2265
spec 2254 1 2266
mp 354 2267 978
mp 1613 2117 2268
subst 1412 1 51 2253 2269
mp 2153 978 2270
intro 2271
gen 2272
mp 2222 2224 2273
intro 2274
dne 2275
mp 2219 2220 2276
mp 2145 2212 2277
mp 864 978 2278
intro 2279
= 1405 1492
imp 2281 83
all 2282
imp 2283 83
imp 2284 83
all 2285
imp 2286 83
imp 1515 1412
imp 2287 2288
spec 2112 0 2113
spec 2289 1 2290
mp 2047 2291 2090
spec 1614 0 2116
mp 869 978 978
intro 2294
intro 2295
mp 872 978 2296
intro 2297
dne 2298
mp 868 2299 978
mp 364 2126 2300
mp 368 2120 2301
mp 1563 2293 2302
mp 1515 2292 2303
mp 864 978 2304
intro 2305
mp 2137 2280 2306
intro 2307
dne 2308
intro 2309
mp 875 2136 2310
intro 2311
gen 2312
gen 2313
mp 880 2032 2314
intro 2315
imp 331 355
= 343 51
imp 2318 83
all 2319
imp 2320 83
imp 2321 83
imp 341 2322
imp 2323 83
imp 337 2324
imp 2325 83
imp 2317 2326
imp 2327 83
imp 2328 355
all 2329
imp 854 2330
imp 2330 854
imp 2332 83
imp 2331 2333
spec 848 51 978
mp 2332 978 978
intro 2336
intro 2337
mp 2334 2335 2338
intro 2339
dne 2340
+ 330 1
= 2342 330
imp 2343 83
all 2344
imp 2345 83
= 2138 2146
imp 2347 83
all 2348
imp 2349 83
imp 2350 83
all 2351
imp 2352 83
+ 51 69
+ 51 70
= 2354 2355
imp 2356 83
all 2357
imp 2358 83
imp 2359 83
all 2360
imp 2361 83
= 2342 5
imp 2363 83
all 2364
imp 2365 83
imp 289 355
= 300 51
imp 2368 83
all 2369
imp 2370 83
imp 2371 83
imp 299 2372
imp 2373 83
imp 295 2374
imp 2375 83
imp 2367 2376
imp 2377 83
imp 2378 355
all 2379
imp 2366 2380
imp 2362 2381
= 2354 806
imp 2383 83
all 2384
imp 2385 83
imp 2386 83
all 2387
imp 2388 83
imp 2378 290
all 2390
imp 185 2391
imp 2389 2392
all 2393
spec 831 51 978
spec 2394 51 2395
spec 2382 330 2396
= 1556 857
imp 2398 83
all 2399
imp 2400 83
imp 2401 83
all 2402
imp 2403 83
spec 680 330 978
spec 2404 51 2405
mp 2353 2397 2406
+ 330 0
= 2408 330
spec 2344 0 978
= 2408 1
+ 51 51
= 1 330
= 1 2412
= 2412 1
s 1223
= 2416 192
refl 2416
law 2418
subst 2417 1223 51 1225 2419
addS 51 0
law 2421
subst 2415 2416 330 2420 2422
refl 2412
law 2424
subst 2414 2412 330 2423 2425
refl 330
law 2427
subst 2413 330 2412 2426 2428
+ 2412 0
add0 2412
law 2431
+ 1 0
= 2408 2433
refl 2408
law 2435
subst 2434 330 2412 2426 2436
subst 2411 2430 2412 2432 2437
subst 2411 2412 330 2429 2438
mp 2409 2410 2439
intro 2440
mp 2346 2407 2441
mp 2330 2341 2442
mp 854 2316 2443
intro 2444
imp 1122 356
spec 358 5 978
spec 2446 1 2447
mp 354 2448 978
imp 190 2076
imp 2076 190
imp 2451 83
imp 2450 2452
= 342 111
imp 2454 83
all 2455
imp 2456 83
imp 190 2457
imp 2457 190
imp 2459 83
imp 2458 2460
imp 2461 83
imp 1122 2462
= 70 126
imp 2464 83
all 2465
imp 2466 83
imp 190 2467
imp 2467 190
imp 2469 83
imp 2468 2470
imp 2471 83
imp 825 2472
all 2473
spec 803 5 978
spec 2474 330 2475
spec 2463 1 2476
mp 354 2477 978
mp 2450 978 978
intro 2479
intro 2480
mp 2453 2478 2481
intro 2482
dne 2483
mp 190 2484 978
mp 2076 2101 2485
mp 868 978 2486
intro 2487
mp 191 2449 2488
intro 2489
gen 2490
intro 2491
mp 844 978 2492
= 0 51
= 215 51
imp 2495 83
all 2496
imp 2497 83
= 0 1
imp 2499 83
imp 219 2500
spec 188 0 978
spec 2501 51 2502
spec 225 0 978
mp 2498 2503 2504
spec 2225 1 978
mp 354 2506 978
imp 1122 190
all 2508
imp 868 2509
imp 2509 868
imp 2511 83
imp 2510 2512
spec 839 5 978
mp 2510 978 978
intro 2515
intro 2516
mp 2513 2514 2517
intro 2518
dne 2519
mp 868 2520 978
spec 2508 1 2521
mp 354 2522 978
subst 332 1 0 2523 1091
subst 2499 1 51 2507 2524
mp 2494 2505 2525
mp 83 978 2526
intro 2527
gen 2528
mp 2222 2224 2529
intro 2530
dne 2531
intro 2532
intro 2533
mp 845 2493 2534
intro 2535
gen 2536
mp 849 2445 2537
intro 2538
+ 111 69
+ 0 70
= 2540 2541
imp 2542 83
all 2543
imp 2544 83
imp 2545 83
all 2546
imp 2547 83
imp 311 190
all 2549
imp 219 2550
imp 2548 2551
spec 831 1 978
spec 830 0 2553
spec 2552 330 2554
mp 1563 2555 2128
= 2412 330
spec 335 51 978
mp 2557 2558 2429
intro 2559
mp 337 2556 2560
intro 2561
mp 835 978 2562
spec 2508 1 978
mp 354 2564 978
subst 1412 1 0 2565 2269
mp 2047 978 2566
intro 2567
gen 2568
mp 2222 2224 2569
intro 2570
dne 2571
mp 1563 2040 2572
mp 368 2039 2573
intro 2574
mp 836 2563 2575
intro 2576
gen 2577
mp 840 2539 2578
intro 2579
= 502 17
imp 2581 83
all 2582
imp 2583 83
= 168 126
imp 2585 83
all 2586
imp 2587 83
imp 447 103
imp 2588 2589
imp 658 2590
all 2591
spec 648 5 978
spec 2592 1 2593
spec 646 17 2594
+ 481 147
= 2596 546
imp 2597 83
all 2598
imp 2599 83
imp 2600 83
all 2601
imp 2602 83
+ 735 421
= 420 2604
imp 2605 83
all 2606
imp 2607 83
imp 2608 83
all 2609
imp 2610 83
+ 735 419
= 2612 422
imp 2613 83
all 2614
imp 2615 83
imp 2616 83
all 2617
imp 2618 83
imp 2619 429
imp 2611 2620
+ 111 738
= 1739 2622
imp 2623 83
all 2624
imp 2625 83
imp 2626 83
all 2627
imp 2628 83
+ 111 736
+ 17 738
= 2630 2631
imp 2632 83
all 2633
imp 2634 83
imp 2635 83
all 2636
imp 2637 83
= 1739 2631
imp 2639 83
all 2640
imp 2641 83
imp 2642 83
all 2643
imp 2644 83
imp 2638 2645
imp 2629 2646
all 2647
all 2648
spec 670 5 978
spec 2649 1 2650
spec 668 111 2651
spec 2621 17 2652
imp 264 2177
= 272 481
imp 2655 83
all 2656
imp 2657 83
imp 2658 83
imp 249 2659
imp 2660 83
imp 270 2661
imp 2662 83
imp 2654 2663
imp 2664 83
= 430 2604
imp 2666 83
all 2667
imp 2668 83
imp 2669 83
all 2670
imp 2671 83
imp 2665 2672
= 1 481
imp 289 2674
= 300 735
imp 2676 83
all 2677
imp 2678 83
imp 2679 83
imp 299 2680
imp 2681 83
imp 295 2682
imp 2683 83
imp 2675 2684
imp 2685 83
+ 1713 271
= 403 2687
imp 2688 83
all 2689
imp 2690 83
imp 2691 83
all 2692
imp 2693 83
imp 2686 2694
all 2695
spec 556 111 978
spec 2696 5 2697
spec 2673 1 2698
mp 825 2699 978
mp 2262 2653 2700
mp 2603 2701 978
mp 553 2595 2702
mp 822 978 978
intro 2704
intro 2705
mp 824 978 2706
intro 2707
dne 2708
= 215 227
imp 2710 83
all 2711
imp 2712 83
= 215 479
imp 2714 83
all 2715
imp 2716 83
= 480 5
imp 2718 83
all 2719
imp 2720 83
imp 2721 219
imp 2717 2722
imp 107 219
imp 295 2724
all 2725
spec 124 51 978
spec 2726 167 2727
spec 2723 5 2728
= 2 111
imp 2730 83
all 2731
imp 2732 83
imp 96 225
spec 174 0 978
spec 2734 17 2735
spec 96 17 978
mp 2733 2736 2737
mp 2713 2729 2738
mp 2584 2739 978
mp 295 2709 2740
mp 299 978 978
intro 2742
intro 2743
mp 820 2741 2744
intro 2745
dne 2746
mp 299 2703 2747
mp 2584 2748 978
intro 2749
gen 2750
intro 2751
intro 2752
gen 2753
gen 2754
gen 2755
mp 832 2580 2756
intro 2757
+ 126 147
= 2759 404
imp 2760 83
all 2761
imp 2762 83
imp 2763 83
all 2764
imp 2765 83
+ 0 421
= 430 2767
imp 2768 83
all 2769
imp 2770 83
imp 2771 83
all 2772
imp 2773 83
imp 2774 392
spec 417 5 978
spec 2775 17 2776
+ 481 419
= 2778 422
imp 2779 83
all 2780
imp 2781 83
imp 2782 83
all 2783
imp 2784 83
+ 17 570
= 2786 583
imp 2787 83
all 2788
imp 2789 83
imp 2790 83
all 2791
imp 2792 83
imp 658 2793
all 2794
spec 441 5 978
spec 2795 1 2796
spec 439 17 2797
+ 481 421
= 430 2799
imp 2800 83
all 2801
imp 2802 83
imp 2803 83
all 2804
imp 2805 83
imp 283 2806
spec 2199 5 2200
spec 2807 1 2808
mp 311 2809 978
mp 553 2798 2810
subst 2785 1 0 978 2811
mp 2766 2777 2812
intro 2813
mp 796 978 2814
imp 264 190
= 272 0
imp 2817 83
all 2818
imp 2819 83
imp 2820 83
imp 249 2821
imp 2822 83
imp 270 2823
imp 2824 83
imp 2816 2825
imp 2826 83
imp 2827 83
all 2828
imp 788 83
all 2830
imp 2831 83
spec 315 0 978
spec 2832 5 2833
= 111 0
imp 2835 190
= 215 126
imp 2837 83
all 2838
imp 2839 83
+ 421 5
= 2841 0
imp 2842 83
all 2843
imp 2844 83
imp 2845 83
imp 447 2846
imp 2847 83
imp 2840 2848
imp 2849 83
imp 2836 2850
imp 2851 83
imp 2852 190
spec 790 17 978
spec 2853 1 2854
mp 2827 2855 978
= 2778 2767
imp 2857 83
all 2858
imp 2859 83
imp 2860 83
all 2861
imp 2862 83
imp 2863 103
imp 103 2863
imp 2865 83
imp 2864 2866
= 17 126
imp 2835 2868
= 502 126
imp 2870 83
all 2871
imp 2872 83
+ 421 111
= 2874 481
imp 2875 83
all 2876
imp 2877 83
imp 2878 83
imp 2873 2879
imp 2880 83
imp 2840 2881
imp 2882 83
imp 2869 2883
imp 2884 83
+ 735 570
+ 0 573
= 2886 2887
imp 2888 83
all 2889
imp 2890 83
imp 2891 83
all 2892
imp 2893 83
imp 2894 318
imp 318 2894
imp 2896 83
imp 2895 2897
imp 2898 83
imp 2852 2899
imp 2885 2900
= 5 481
imp 699 2902
= 710 735
imp 2904 83
all 2905
imp 2906 83
imp 2907 83
imp 709 2908
imp 2909 83
imp 705 2910
imp 2911 83
imp 2903 2912
imp 2913 83
imp 699 190
= 723 0
imp 2916 83
all 2917
imp 2918 83
imp 2919 83
imp 516 2920
imp 2921 83
imp 705 2922
imp 2923 83
imp 2915 2924
imp 2925 83
+ 1713 736
+ 0 738
= 2927 2928
imp 2929 83
all 2930
imp 2931 83
imp 2932 83
all 2933
imp 2934 83
imp 2935 103
imp 103 2935
imp 2937 83
imp 2936 2938
imp 2939 83
imp 2926 2940
imp 2914 2941
all 2942
= 481 0
= 5 735
imp 2944 2945
= 215 735
imp 2947 83
all 2948
imp 2949 83
= 168 735
imp 2951 83
all 2952
imp 2953 83
+ 738 17
= 2955 1713
imp 2956 83
all 2957
imp 2958 83
imp 2959 83
imp 2954 2960
imp 2961 83
imp 2950 2962
imp 2963 83
imp 2946 2964
imp 2965 83
imp 2944 290
= 7 735
imp 2968 83
all 2969
imp 2970 83
+ 738 5
= 2972 111
imp 2973 83
all 2974
imp 2975 83
imp 2976 83
imp 2971 2977
imp 2978 83
imp 2950 2979
imp 2980 83
imp 2967 2981
imp 2982 83
v n8
+ 2984 1714
+ 126 1716
= 2985 2986
imp 2987 83
all 2988
imp 2989 83
imp 2990 83
all 2991
imp 2992 83
imp 2993 103
imp 103 2993
imp 2995 83
imp 2994 2996
imp 2997 83
imp 2983 2998
imp 2966 2999
all 3000
all 3001
= 735 0
imp 3003 700
= 215 1713
imp 3005 83
all 3006
imp 3007 83
= 168 1713
imp 3009 83
all 3010
imp 3011 83
+ 1716 17
= 3013 126
imp 3014 83
all 3015
imp 3016 83
imp 3017 83
imp 3012 3018
imp 3019 83
imp 3008 3020
imp 3021 83
imp 3004 3022
imp 3023 83
imp 3003 290
= 7 1713
imp 3026 83
all 3027
imp 3028 83
+ 1716 5
= 3030 111
imp 3031 83
all 3032
imp 3033 83
imp 3034 83
imp 3029 3035
imp 3036 83
imp 3008 3037
imp 3038 83
imp 3025 3039
imp 3040 83
* 2984 5
+ 481 3042
* 2984 1
+ 126 3044
= 3043 3045
imp 3046 83
all 3047
imp 3048 83
imp 3049 83
all 3050
imp 3051 83
imp 3052 103
imp 103 3052
imp 3054 83
imp 3053 3055
imp 3056 83
imp 3041 3057
imp 3024 3058
all 3059
all 3060
all 3061
spec 757 17 978
spec 3062 111 3063
spec 3002 0 3064
spec 2943 5 3065
spec 2901 1 3066
mp 771 3067 978
mp 2827 3068 978
mp 2864 978 978
intro 3070
intro 3071
mp 2867 3069 3072
intro 3073
dne 3074
= 271 126
imp 3076 83
all 3077
imp 3078 83
= 421 5
imp 3080 83
all 3081
imp 3082 83
= 2786 2887
imp 3084 83
all 3085
imp 3086 83
imp 3087 83
all 3088
imp 3089 83
imp 3083 3090
spec 602 17 978
spec 3091 111 3092
mp 3079 3093 978
mp 2863 3075 3094
subst 318 1 0 2856 3095
mp 289 978 3096
intro 3097
gen 3098
mp 2829 2834 3099
intro 3100
dne 3101
intro 3102
mp 797 2815 3103
intro 3104
intro 3105
gen 3106
gen 3107
gen 3108
mp 804 2758 3109
intro 3110
= 0 0
imp 289 3112
+ 70 0
= 3114 0
imp 3115 83
all 3116
imp 3117 83
imp 3118 83
imp 295 3119
imp 3120 83
imp 295 3121
imp 3122 83
imp 3113 3123
imp 3124 83
= 760 0
imp 3126 83
all 3127
imp 3128 83
imp 3129 83
imp 643 3130
imp 3131 83
imp 270 3132
imp 3133 83
imp 443 3134
imp 3135 83
imp 2827 103
imp 3136 3137
imp 2835 289
+ 421 17
= 3140 0
imp 3141 83
all 3142
imp 3143 83
imp 3144 83
imp 2588 3145
imp 3146 83
imp 2840 3147
imp 3148 83
imp 3139 3149
imp 3150 83
imp 2852 103
imp 3151 3152
all 3153
all 3138
all 3155
spec 776 0 978
spec 3156 5 3157
spec 3154 1 3158
spec 3138 0 3159
mp 788 3160 978
intro 1198
mp 3113 978 3162
mp 295 978 978
* 5 0
+ 3165 0
= 3166 0
spec 3116 0 978
* 17 0
+ 3169 0
= 3170 1
+ 0 0
add0 0
law 3173
= 3170 2433
mul0 5
law 3176
refl 3166
law 3178
subst 3175 3165 0 3177 3179
subst 3171 3172 0 3174 3180
mp 3167 3168 3181
intro 3182
mp 3118 3164 3183
intro 3184
intro 3185
mp 3122 3163 3186
intro 3187
mp 3125 3161 3188
intro 3189
gen 3190
gen 3191
mp 791 3111 3192
intro 3193
imp 264 83
imp 2873 762
imp 3196 83
= 3140 481
imp 3198 83
all 3199
imp 3200 83
imp 3201 83
imp 2588 3202
imp 3203 83
= 111 17
imp 506 3199
imp 3206 83
imp 3205 83
imp 103 3208
= 480 481
imp 3210 83
all 3211
imp 3212 83
+ 419 111
= 3214 481
imp 3215 83
imp 3213 3216
imp 3217 83
+ 482 1
= 3219 735
imp 3220 83
all 3221
imp 3222 83
* 481 17
+ 3224 126
= 3225 735
imp 3226 83
imp 3223 3227
imp 3228 83
+ 570 1
= 3230 735
imp 3231 83
imp 2971 3232
imp 3233 83
= 126 1
imp 3235 83
imp 37 3236
imp 3237 83
imp 3234 3238
imp 3229 3239
s 735
+ 3241 1
= 3242 1713
imp 3243 83
all 3244
imp 3245 83
* 735 111
+ 3247 481
= 3248 1713
imp 3249 83
imp 3246 3250
imp 3251 83
+ 736 1
= 3253 1713
imp 3254 83
imp 3029 3255
imp 3256 83
= 481 1
imp 3258 83
imp 317 3259
imp 3260 83
imp 3257 3261
imp 3252 3262
all 3263
= 502 2984
imp 3265 83
all 3266
imp 3267 83
* 1713 126
+ 3269 17
= 3270 2984
imp 3271 83
imp 3268 3272
imp 3273 83
= 7 2984
imp 3275 83
all 3276
imp 3277 83
+ 1714 1
= 3279 2984
imp 3280 83
imp 3278 3281
imp 3282 83
imp 1229 522
imp 3284 83
imp 3283 3285
imp 3274 3286
all 3287
all 3288
v n9
= 502 3290
imp 3291 83
all 3292
imp 3293 83
* 2984 111
+ 3295 17
= 3296 3290
imp 3297 83
imp 3294 3298
imp 3299 83
= 7 3290
imp 3301 83
all 3302
imp 3303 83
+ 3042 1
= 3305 3290
imp 3306 83
imp 3304 3307
imp 3308 83
imp 3309 524
imp 3300 3310
all 3311
all 3312
all 3313
v n10
= 508 3315
imp 3316 83
imp 506 3317
imp 3318 83
= 517 3315
imp 3320 83
imp 516 3321
imp 3322 83
imp 3323 524
imp 3319 3324
all 3325
all 3326
all 3327
all 3328
spec 531 481 978
spec 3329 126 3330
spec 3314 5 3331
spec 3289 111 3332
spec 3264 1 3333
spec 3240 17 3334
mp 3218 3335 978
mp 3207 3336 978
mp 3205 978 978
intro 3338
intro 3339
mp 3209 3337 3340
intro 3341
dne 3342
intro 3343
mp 506 978 978
mp 3198 3345 978
intro 3346
mp 3207 3344 3347
mp 3205 978 3348
intro 3349
gen 3350
mp 3200 978 3351
intro 3352
dne 3353
intro 3354
mp 3201 978 978
intro 3356
intro 3357
mp 3203 978 3358
intro 3359
dne 3360
mp 3201 3355 3361
intro 3362
mp 2588 978 978
intro 3364
intro 3365
mp 3203 978 3366
intro 3367
dne 3368
mp 2588 3363 3369
intro 3370
imp 2835 1050
imp 2840 3204
imp 3373 83
imp 3372 3374
mp 3373 978 978
intro 3376
intro 3377
mp 3375 978 3378
intro 3379
dne 3380
= 0 111
imp 3382 83
= 2 126
imp 3384 83
all 3385
imp 3386 83
imp 2500 219
imp 96 3388
spec 209 0 978
spec 3389 111 3390
spec 96 111 978
mp 3387 3391 3392
subst 190 0 111 978 1198
mp 2835 978 3394
intro 3395
mp 3383 3393 3396
mp 2840 3381 3397
mp 3204 3371 3398
intro 3399
mp 2873 978 978
mp 761 3401 978
intro 3402
mp 3197 3400 3403
mp 37 978 3404
intro 3405
gen 3406
mp 763 978 3407
intro 3408
dne 3409
intro 3410
mp 764 978 978
intro 3412
intro 3413
mp 766 978 3414
intro 3415
dne 3416
mp 764 3411 3417
intro 3418
mp 643 978 978
intro 3420
intro 3421
mp 766 978 3422
intro 3423
dne 3424
mp 643 3419 3425
intro 3426
mp 768 978 978
intro 3428
intro 3429
mp 770 978 3430
intro 3431
dne 3432
= 0 17
imp 3434 83
spec 3389 17 3390
mp 2733 3436 2737
subst 190 0 17 978 1198
mp 264 978 3438
intro 3439
mp 3435 3437 3440
mp 270 3433 3441
mp 767 3427 3442
mp 103 978 3443
intro 3444
mp 266 978 978
intro 3446
intro 3447
mp 282 978 3448
intro 3449
dne 3450
mp 264 3451 978
subst 332 1 111 3452 1091
mp 759 978 978
intro 3454
intro 3455
mp 770 978 3456
intro 3457
dne 3458
mp 264 3459 978
subst 318 111 1 3453 3460
mp 103 978 3461
intro 3462
mp 3195 3445 3463
intro 3464
dne 3465
intro 3466
intro 3467
gen 3468
gen 3469
gen 3470
gen 3471
mp 777 3194 3472
intro 3473
imp 699 83
+ 126 1714
+ 17 1716
= 3476 3477
imp 3478 83
all 3479
imp 3480 83
imp 3481 83
all 3482
imp 3483 83
= 502 735
imp 3485 83
all 3486
imp 3487 83
imp 2971 318
imp 3488 3489
imp 3484 3490
+ 111 3042
+ 17 3044
= 3492 3493
imp 3494 83
all 3495
imp 3496 83
imp 3497 83
all 3498
imp 3499 83
imp 3029 103
imp 3012 3501
imp 3500 3502
all 3503
spec 648 126 978
spec 3504 5 3505
spec 3491 1 3506
= 737 2631
imp 3508 83
all 3509
imp 3510 83
imp 3511 83
all 3512
imp 3513 83
+ 481 738
= 2630 3515
imp 3516 83
all 3517
imp 3518 83
imp 3519 83
all 3520
imp 3521 83
+ 735 1716
= 3476 3523
imp 3524 83
all 3525
imp 3526 83
imp 3527 83
all 3528
imp 3529 83
= 1954 3477
imp 3531 83
all 3532
imp 3533 83
imp 3534 83
all 3535
imp 3536 83
imp 3537 3484
imp 3530 3538
+ 111 3044
= 3043 3540
imp 3541 83
all 3542
imp 3543 83
imp 3544 83
all 3545
imp 3546 83
= 3043 3493
imp 3548 83
all 3549
imp 3550 83
imp 3551 83
all 3552
imp 3553 83
imp 3500 3554
imp 3547 3555
all 3556
* 3290 5
+ 126 3558
* 3290 1
+ 111 3560
= 3559 3561
imp 3562 83
all 3563
imp 3564 83
imp 3565 83
all 3566
imp 3567 83
+ 111 3558
+ 17 3560
= 3569 3570
imp 3571 83
all 3572
imp 3573 83
imp 3574 83
all 3575
imp 3576 83
= 3559 3570
imp 3578 83
all 3579
imp 3580 83
imp 3581 83
all 3582
imp 3583 83
imp 3577 3584
imp 3568 3585
all 3586
all 3587
spec 670 126 978
spec 3588 5 3589
spec 3557 111 3590
spec 3539 1 3591
imp 2944 2177
= 2972 481
imp 3594 83
all 3595
imp 3596 83
imp 3597 83
imp 2971 3598
imp 3599 83
imp 2950 3600
imp 3601 83
imp 3593 3602
imp 3603 83
+ 17 1714
= 3605 3523
imp 3606 83
all 3607
imp 3608 83
imp 3609 83
all 3610
imp 3611 83
imp 3604 3612
spec 2696 126 2697
spec 3613 5 3614
mp 721 3615 978
mp 3522 3592 3616
+ 481 1714
= 3618 3477
imp 3619 83
all 3620
imp 3621 83
imp 3622 83
all 3623
imp 3624 83
imp 3625 3537
imp 1962 3626
+ 1713 3042
= 3628 3540
imp 3629 83
all 3630
imp 3631 83
imp 3632 83
all 3633
imp 3634 83
= 3628 3493
imp 3636 83
all 3637
imp 3638 83
imp 3639 83
all 3640
imp 3641 83
imp 3500 3642
imp 3635 3643
all 3644
spec 3588 111 3589
spec 3645 17 3646
spec 3627 1 3647
mp 746 3648 978
+ 17 736
= 3650 739
imp 3651 83
all 3652
imp 3653 83
imp 3654 83
all 3655
imp 3656 83
+ 111 1714
= 3658 3477
imp 3659 83
all 3660
imp 3661 83
imp 3662 83
all 3663
imp 3664 83
+ 111 1716
= 3605 3666
imp 3667 83
all 3668
imp 3669 83
imp 3670 83
all 3671
imp 3672 83
imp 3665 3673
+ 17 3042
= 3675 3540
imp 3676 83
all 3677
imp 3678 83
imp 3679 83
all 3680
imp 3681 83
imp 3500 3682
all 3683
spec 441 126 978
spec 3684 1 3685
spec 3674 17 3686
imp 2944 265
= 2972 126
imp 3689 83
all 3690
imp 3691 83
imp 3692 83
imp 2971 3693
imp 3694 83
imp 2950 3695
imp 3696 83
imp 3688 3697
imp 3698 83
= 3605 1955
imp 3700 83
all 3701
imp 3702 83
imp 3703 83
all 3704
imp 3705 83
imp 3699 3706
spec 2199 126 2200
spec 3707 1 3708
mp 734 3709 978
mp 3657 3687 3710
mp 2645 3649 3711
mp 3514 3617 3712
mp 2638 3507 3713
mp 718 978 978
intro 3715
intro 3716
mp 720 978 3717
intro 3718
dne 3719
= 0 126
imp 3721 83
= 2 481
imp 3723 83
all 3724
imp 3725 83
spec 3389 126 3390
spec 96 126 978
mp 3726 3727 3728
subst 190 0 126 978 1198
mp 699 978 3730
intro 3731
mp 3722 3729 3732
mp 705 3720 3733
mp 709 978 978
intro 3735
intro 3736
mp 716 3734 3737
intro 3738
dne 3739
mp 709 3714 3740
mp 731 978 978
intro 3742
intro 3743
mp 733 978 3744
intro 3745
dne 3746
mp 705 3747 3733
mp 516 978 978
intro 3749
intro 3750
mp 729 3748 3751
intro 3752
dne 3753
mp 516 3741 3754
mp 103 978 3755
intro 3756
mp 722 978 978
intro 3758
intro 3759
mp 733 978 3760
intro 3761
dne 3762
mp 699 3763 978
subst 332 1 17 3764 1091
+ 481 682
+ 126 48
= 3766 3767
imp 3768 83
all 3769
imp 3770 83
imp 3771 83
all 3772
imp 3773 83
imp 3774 3205
imp 3205 3774
imp 3776 83
imp 3775 3777
+ 735 682
= 3779 684
imp 3780 83
all 3781
imp 3782 83
imp 3783 83
all 3784
imp 3785 83
imp 3786 3235
imp 3235 3786
imp 3788 83
imp 3787 3789
imp 3790 83
spec 697 111 978
spec 3791 17 3792
mp 3775 978 978
intro 3794
intro 3795
mp 3778 3793 3796
intro 3797
dne 3798
+ 735 69
+ 481 70
= 3800 3801
imp 3802 83
all 3803
imp 3804 83
imp 3805 83
all 3806
imp 3807 83
subst 3808 126 0 978 978
mp 3774 3799 3809
subst 3235 17 1 3765 3810
mp 701 978 978
intro 3812
intro 3813
mp 720 978 3814
intro 3815
dne 3816
mp 699 3817 978
subst 318 111 1 3811 3818
mp 103 978 3819
intro 3820
mp 3475 3757 3821
intro 3822
dne 3823
intro 3824
mp 747 978 3825
= 2630 739
imp 3827 83
all 3828
imp 3829 83
imp 3830 83
all 3831
imp 3832 83
= 737 2622
imp 3834 83
all 3835
imp 3836 83
imp 3837 83
all 3838
imp 3839 83
= 1954 2986
imp 3841 83
all 3842
imp 3843 83
imp 3844 83
all 3845
imp 3846 83
imp 3484 3537
imp 3847 3848
spec 3645 5 3646
spec 3849 17 3850
= 3605 2986
imp 3852 83
all 3853
imp 3854 83
imp 3855 83
all 3856
imp 3857 83
imp 3484 3858
spec 3684 5 3685
spec 3859 111 3860
mp 3522 3861 3616
mp 3840 3851 3862
refl 5
law 3864
subst 290 5 1 978 3865
subst 3706 1 5 3866 3710
mp 3833 3863 3867
intro 3868
mp 748 3826 3869
intro 3870
intro 3871
intro 3872
gen 3873
gen 3874
gen 3875
gen 3876
gen 3877
mp 758 3474 3878
intro 3879
* 0 17
+ 126 3881
= 3882 1
= 683 1
+ 17 0
add0 17
law 3886
= 683 112
spec 49 1 978
refl 684
law 3890
subst 3888 48 0 3889 3891
subst 3884 3885 17 3887 3892
subst 3883 684 17 3893 978
= 1 3882
+ 111 0
add0 111
law 3897
= 3882 127
spec 49 5 978
refl 683
law 3901
subst 3899 682 0 3900 3902
subst 3883 3896 111 3898 3903
subst 3895 683 111 3904 3902
subst 3235 683 17 3894 3905
mp 3205 978 3906
intro 3907
gen 3908
mp 687 978 3909
intro 3910
dne 3911
mp 37 978 3912
intro 3913
gen 3914
mp 690 978 3915
intro 3916
dne 3917
intro 3918
mp 692 978 3919
+ 126 682
= 3921 684
imp 3922 83
all 3923
imp 3924 83
imp 3925 83
all 3926
imp 3927 83
+ 17 682
= 3929 684
imp 3930 83
all 3931
imp 3932 83
imp 3933 83
all 3934
imp 3935 83
spec 680 0 978
spec 3936 5 3937
subst 3928 5 1 978 3938
intro 3939
mp 693 3920 3940
intro 3941
gen 3942
gen 3943
mp 698 3880 3944
intro 3945
+ 5 3169
+ 5 70
= 3947 3948
imp 3949 83
all 3950
imp 3951 83
spec 677 0 978
+ 1 3165
= 3954 3954
spec 3950 0 978
refl 3954
law 3957
mp 3955 3956 3958
intro 3959
mp 3952 3953 3960
intro 3961
gen 3962
gen 3963
mp 681 3946 3964
intro 3965
= 3618 2986
imp 3967 83
all 3968
imp 3969 83
imp 3970 83
all 3971
+ 481 3044
= 3628 3973
imp 3974 83
all 3975
imp 3976 83
imp 3977 83
all 3978
imp 3979 83
+ 2984 3558
+ 735 3560
= 3981 3982
imp 3983 83
all 3984
imp 3985 83
imp 3986 83
all 3987
imp 3988 83
* 2984 132
+ 1713 3990
= 3991 3973
imp 3992 83
all 3993
imp 3994 83
spec 3987 134 978
* 1713 134
+ 735 3997
* 1713 25
+ 126 3999
= 3998 4000
spec 3993 25 978
= 3991 1
+ 1978 1714
* 2984 126
+ 1713 4005
* 2984 17
+ 4006 4007
= 4008 1
* 1713 17
+ 481 4010
+ 4011 1714
+ 735 3295
+ 4013 4007
= 4014 1
+ 3618 4010
+ 735 4007
+ 4017 3295
= 4018 1
+ 2986 4010
+ 3043 3295
= 4021 1
* 1 1713
+ 1820 126
+ 4023 4024
* 2984 134
+ 481 4026
= 1 4027
= 4027 1
+ 4023 1820
+ 126 4030
* 5 2984
* 111 2984
+ 4032 4033
+ 481 4034
= 4035 1
+ 126 1820
+ 4023 4037
+ 481 4033
+ 4032 4039
+ 4032 1
= 4040 4041
spec 1862 1820 1863
refl 4038
law 4044
subst 4042 4037 4024 4043 4045
+ 481 4041
+ 4032 1860
= 4047 4048
+ 735 8
+ 735 1
+ 5 4051
= 4050 4052
all 4053
spec 34 126 978
spec 4054 4023 4055
spec 4049 1820 4056
subst 4036 4038 4025 4046 4057
= 4027 1860
= 4026 1
* 1713 42
* 2984 630
= 4062 1
+ 1716 4010
+ 3042 3295
= 4065 1
+ 4023 4010
+ 4032 3295
= 4068 4041
* 1 2984
= 3044 4070
spec 66 1713 978
spec 4071 17 4072
refl 4067
law 4074
subst 4069 4010 1820 4073 4075
+ 1 3295
= 4065 4077
spec 4071 1 4072
refl 4064
law 4080
subst 4078 1716 4023 4079 4081
subst 4066 4067 4030 4076 4082
* 2984 8
+ 3042 3044
= 4084 4085
* 3290 8
+ 3558 3560
= 4087 4088
all 4089
spec 74 1713 978
spec 4090 1 4091
spec 4086 17 4092
subst 4063 4064 4030 4083 4093
= 4026 3044
= 112 1137
spec 15 17 978
spec 4096 1 4097
refl 3999
law 4099
subst 4095 25 42 4098 4100
subst 4060 4061 4030 4094 4101
refl 4000
law 4103
subst 4059 3999 4030 4102 4104
subst 4029 4031 4025 4058 4105
subst 4028 4000 4025 4106 4104
+ 4023 126
+ 4108 1820
+ 4032 481
+ 4110 4033
= 4111 1
+ 4110 1
= 4113 4048
* 17 3290
+ 4115 5
+ 4116 1
+ 4115 8
= 4117 4118
all 4119
spec 23 4023 978
spec 4120 126 4121
spec 4114 1820 4122
subst 4112 4038 4025 4046 4123
+ 4108 4010
+ 4110 3295
= 4126 4113
refl 4125
law 4128
subst 4127 4010 1820 4073 4129
= 4021 4077
= 3043 1
+ 126 4023
spec 1862 4023 1863
= 3043 1860
refl 2986
law 4136
subst 4135 1716 4023 4079 4137
subst 4132 4133 4108 4134 4138
refl 4020
law 4140
subst 4131 2986 4108 4139 4141
subst 4022 4125 4109 4130 4142
subst 4022 4109 4025 4124 4143
subst 4022 4025 4000 4107 4144
= 4018 4077
refl 4016
law 4147
subst 4146 3618 2986 978 4148
subst 4019 4020 4000 4145 4149
* 5 1713
+ 1820 481
+ 4151 4152
= 1 4018
+ 4151 481
+ 4155 1820
* 17 2984
+ 4157 735
+ 4158 4033
= 4159 1
+ 481 1820
+ 4151 4161
+ 735 4033
+ 4157 4163
+ 4157 1
= 4164 4165
+ 1 735
= 4051 4167
spec 15 481 978
spec 4168 1820 4169
refl 4162
law 4171
subst 4166 4161 4152 4170 4172
+ 4158 1
+ 4157 4051
= 4174 4175
* 111 3290
+ 4177 5
+ 4178 1
+ 4177 8
= 4179 4180
all 4181
spec 23 4151 978
spec 4182 481 4183
spec 4176 1820 4184
subst 4160 4162 4153 4173 4185
+ 4155 4010
+ 4158 3295
= 4188 4174
refl 4187
law 4190
subst 4189 4010 1820 4073 4191
= 4017 1
+ 481 4151
spec 4168 4151 4169
= 4017 4051
spec 4071 5 4072
refl 3618
law 4198
subst 4196 1714 4151 4197 4199
subst 4193 4194 4155 4195 4200
subst 4146 3618 4155 4201 4148
subst 4019 4187 4156 4192 4202
subst 4019 4156 4153 4186 4203
subst 4154 4016 4153 4204 4148
+ 4152 4151
+ 4033 735
+ 4207 4157
= 4208 1
+ 1820 4155
+ 4033 4165
+ 4033 1
+ 4157 4212
= 4211 4213
* 126 3290
+ 4215 8
+ 4215 1
+ 5 4217
= 4216 4218
all 4219
spec 34 1820 978
spec 4220 4151 4221
spec 4214 481 4222
+ 1820 4194
+ 735 4157
+ 4033 4225
= 4226 4212
refl 4224
law 4228
subst 4227 4194 4155 4195 4229
+ 4207 1
+ 4033 4051
= 4231 4232
+ 4215 5
+ 4234 1
= 4235 4216
all 4236
spec 23 1820 978
spec 4237 481 4238
spec 4233 4151 4239
subst 4209 4224 4210 4230 4240
subst 4209 4210 4153 4223 4241
+ 4152 1714
+ 4207 4007
= 4244 4231
refl 4243
law 4246
subst 4245 1714 4151 4197 4247
+ 1 4007
= 4014 4249
= 4013 1
= 4013 4051
refl 4011
law 4253
subst 4252 4010 1820 4073 4254
subst 4251 4161 4152 4170 4255
refl 4012
law 4257
subst 4250 4011 4152 4256 4258
subst 4015 4243 4206 4248 4259
subst 4015 4206 4153 4242 4260
subst 4015 4153 4016 4205 4261
subst 4015 4016 4000 4150 4262
= 4008 4249
refl 4004
law 4265
subst 4264 1978 4011 978 4266
subst 4009 4012 4000 4263 4267
+ 1871 735
+ 4151 4269
= 1 4008
+ 4269 4151
* 126 2984
+ 4273 1713
+ 4274 4157
= 4275 1
+ 4151 735
+ 1871 4277
+ 4273 4165
+ 4273 1
+ 4157 4280
= 4279 4281
* 481 3290
+ 4283 8
+ 4283 1
+ 5 4285
= 4284 4286
all 4287
spec 34 1871 978
spec 4288 4151 4289
spec 4282 735 4290
+ 735 4151
+ 1871 4292
+ 1713 4157
+ 4273 4294
= 4295 4280
+ 1713 1
+ 1 1713
= 4297 4298
spec 15 735 978
spec 4299 4151 4300
refl 4293
law 4302
subst 4296 4292 4277 4301 4303
+ 4274 1
+ 4273 4297
= 4305 4306
+ 4283 5
+ 4308 1
= 4309 4284
all 4310
spec 23 1871 978
spec 4311 735 4312
spec 4307 4151 4313
subst 4276 4293 4278 4304 4314
subst 4276 4278 4270 4291 4315
+ 4269 1714
+ 4274 4007
= 4318 4305
refl 4317
law 4320
subst 4319 1714 4151 4197 4321
= 4006 1
+ 735 1871
spec 4299 1871 4300
= 4006 4297
spec 4071 111 4072
refl 1978
law 4328
subst 4326 1977 1871 4327 4329
subst 4323 4324 4269 4325 4330
subst 4264 1978 4269 4331 4266
subst 4009 4317 4272 4322 4332
subst 4009 4272 4270 4316 4333
subst 4271 4004 4270 4334 4266
+ 4151 1871
+ 735 4336
+ 4157 4273
+ 1713 4338
= 4339 1
+ 4151 4324
+ 1713 4273
+ 4157 4342
= 4343 4165
refl 4341
law 4345
subst 4344 4324 4269 4325 4346
+ 1713 4165
+ 4157 4297
= 4348 4349
+ 2984 8
+ 2984 1
+ 5 4352
= 4351 4353
all 4354
spec 34 735 978
spec 4355 4151 4356
spec 4350 1871 4357
subst 4340 4341 4270 4347 4358
= 3991 4297
= 3990 1
* 1713 630
* 2984 569
= 4363 1
+ 1714 1977
+ 4007 4005
= 4366 1
+ 4151 1977
+ 4157 4005
= 4369 4165
refl 4368
law 4371
subst 4370 1977 1871 4327 4372
+ 1 4005
= 4366 4374
refl 4365
law 4376
subst 4375 1714 4151 4197 4377
subst 4367 4368 4336 4373 4378
* 2984 25
+ 4007 3044
= 4380 4381
spec 4090 5 4091
spec 4382 111 4383
subst 4364 4365 4336 4379 4384
= 3990 3044
spec 1771 5 1772
refl 3997
law 4388
subst 4386 134 630 4387 4389
subst 4361 4362 4336 4385 4390
refl 3998
law 4392
subst 4360 3997 4336 4391 4393
subst 4003 4337 4270 4359 4394
subst 4003 4270 4004 4335 4395
subst 4003 4004 4000 4268 4396
mp 4001 4002 4397
intro 4398
mp 3995 3996 4399
intro 4400
mp 3989 978 4401
intro 4402
gen 4403
mp 3969 978 4404
intro 4405
dne 4406
mp 3980 978 4407
intro 4408
gen 4409
mp 3972 978 4410
intro 4411
dne 4412
mp 3847 978 4413
intro 4414
gen 4415
mp 586 978 4416
intro 4417
dne 4418
mp 3840 978 4419
intro 4420
gen 4421
mp 589 978 4422
intro 4423
dne 4424
intro 4425
intro 4426
gen 4427
gen 4428
gen 4429
gen 4430
mp 671 3966 4431
intro 4432
= 8 111
imp 4434 83
all 4435
imp 4436 83
imp 4437 318
imp 120 4438
spec 213 5 978
spec 4439 1 4440
+ 5 126
= 502 4442
imp 4443 83
all 4444
imp 4445 83
imp 4446 120
imp 665 4447
+ 5 481
= 168 4449
imp 4450 83
all 4451
imp 4452 83
imp 4453 107
imp 2638 4454
all 4455
spec 638 17 978
spec 4456 5 4457
spec 4448 1 4458
mp 429 4459 978
= 112 630
imp 4461 83
all 4462
imp 4463 83
= 127 5
imp 4465 83
all 4466
imp 4467 83
= 502 5
imp 4469 83
all 4470
imp 4471 83
imp 4468 4472
imp 2873 4473
= 480 17
imp 4475 83
all 4476
imp 4477 83
imp 107 2721
imp 4478 4479
all 4480
spec 124 6 978
spec 4481 17 4482
spec 4474 42 4483
mp 643 4484 978
= 25 42
spec 4462 1 978
mp 4486 4487 4098
intro 4488
mp 4464 4485 4489
mp 634 4460 4490
mp 107 4441 4491
= 7 572
imp 4493 83
all 4494
imp 4495 83
= 168 4442
imp 4497 83
all 4498
imp 4499 83
imp 4500 107
imp 658 4501
spec 4456 1 4457
spec 4502 5 4503
+ 126 573
= 2786 4505
imp 4506 83
all 4507
imp 4508 83
imp 4509 83
all 4510
imp 4511 83
imp 665 4512
= 3650 2622
imp 4514 83
all 4515
imp 4516 83
imp 4517 83
all 4518
imp 4519 83
imp 2638 4520
all 4521
spec 441 17 978
spec 4522 5 4523
spec 4513 1 4524
mp 429 4525 978
mp 438 4504 4526
= 112 572
imp 4528 83
all 4529
imp 4530 83
imp 4468 185
imp 2588 4532
imp 107 4472
imp 2584 4534
all 4535
spec 124 192 978
spec 4536 17 4537
spec 4533 1146 4538
mp 249 4539 978
= 18 1146
spec 4529 5 978
spec 4096 5 4097
mp 4541 4542 4543
intro 4544
mp 4531 4540 4545
mp 4496 4527 4546
mp 203 4492 4547
intro 4548
intro 4549
intro 4550
gen 4551
gen 4552
gen 4553
mp 649 4433 4554
intro 4555
= 168 17
imp 4557 83
all 4558
imp 4559 83
spec 180 5 978
+ 630 1
= 4562 17
imp 4563 83
all 4564
imp 4565 83
= 502 569
imp 4567 83
all 4568
imp 4569 83
+ 569 1
= 4571 5
imp 4572 83
all 4573
imp 4574 83
imp 4575 4472
imp 4570 4576
spec 4481 42 4482
spec 4577 5 4578
mp 634 4579 978
imp 185 4575
imp 658 4581
+ 17 481
+ 4583 1
= 4584 5
imp 4585 83
all 4586
imp 4587 83
imp 185 4588
imp 2638 4589
all 4590
spec 628 17 978
spec 4591 1 4592
spec 4582 5 4593
mp 438 4594 4526
imp 120 83
imp 4596 249
spec 477 5 978
spec 4597 1 4598
mp 199 4599 978
mp 299 4595 4600
mp 4566 4580 4601
mp 4560 4561 4602
intro 4603
dne 4604
intro 4605
intro 4606
gen 4607
gen 4608
gen 4609
mp 639 4556 4610
intro 4611
= 25 167
imp 4613 83
all 4614
imp 4615 83
= 112 227
imp 4617 83
all 4618
imp 4619 83
imp 4472 120
imp 4620 4621
= 127 17
imp 4623 83
all 4624
imp 4625 83
imp 107 4468
imp 4626 4627
all 4628
spec 124 5 978
spec 4629 6 4630
spec 4622 1 4631
spec 101 5 978
mp 4616 4632 4633
mp 185 4634 978
= 1777 17
imp 4636 83
all 4637
imp 4638 83
= 158 17
imp 4640 83
all 4641
imp 4642 83
= 1777 134
imp 4644 83
all 4645
imp 4646 83
+ 126 481
+ 4648 1
= 4649 132
imp 4650 83
all 4651
imp 4652 83
= 133 5
imp 4654 83
all 4655
imp 4656 83
= 4649 5
imp 4658 83
all 4659
imp 4660 83
imp 4657 4661
imp 4653 4662
+ 481 735
+ 4664 1
= 4665 17
imp 4666 83
all 4667
imp 4668 83
= 4665 5
imp 4670 83
all 4671
imp 4672 83
imp 107 4673
imp 4669 4674
all 4675
spec 124 572 978
spec 4676 25 4677
spec 4663 5 4678
= 112 111
imp 4680 83
all 4681
imp 4682 83
= 127 126
imp 4684 83
all 4685
imp 4686 83
= 1860 5
imp 4688 83
all 4689
imp 4690 83
= 4649 1780
imp 4692 83
all 4693
imp 4694 83
imp 4691 4695
imp 4687 4696
= 1860 481
imp 4698 83
all 4699
imp 4700 83
+ 1459 1
+ 481 5
= 4702 4703
imp 4704 83
all 4705
imp 4706 83
imp 107 4707
imp 4701 4708
all 4709
= 4051 111
imp 4711 83
all 4712
imp 4713 83
+ 735 17
+ 4715 1
= 4716 134
imp 4717 83
all 4718
imp 4719 83
imp 107 4720
imp 4714 4721
all 4722
all 4723
spec 143 17 978
spec 4724 17 4725
spec 4710 111 4726
spec 4697 1 4727
spec 91 17 978
mp 4683 4728 4729
= 573 5
imp 4731 83
all 4732
imp 4733 83
imp 191 4691
imp 4734 4735
spec 567 111 978
spec 4736 1 4737
+ 132 573
= 582 4739
imp 4740 83
all 4741
imp 4742 83
imp 4743 83
all 4744
imp 4745 83
imp 4746 3083
imp 3083 4746
imp 4748 83
imp 4747 4749
+ 1459 738
= 737 4751
imp 4752 83
all 4753
imp 4754 83
imp 4755 83
all 4756
imp 4757 83
imp 4758 4734
imp 4734 4758
imp 4760 83
imp 4759 4761
imp 4762 83
+ 319 1716
= 3658 4764
imp 4765 83
all 4766
imp 4767 83
imp 4768 83
all 4769
imp 4770 83
= 738 5
imp 4772 83
all 4773
imp 4774 83
imp 4771 4775
imp 4775 4771
imp 4777 83
imp 4776 4778
imp 4779 83
all 4780
spec 618 111 978
spec 4781 17 4782
spec 4763 1 4783
mp 4747 978 978
intro 4785
intro 4786
mp 4750 4784 4787
intro 4788
dne 4789
= 1 134
refl 25
law 4792
subst 4791 25 5 978 4793
subst 3514 5 25 4794 978
mp 4746 4790 4795
mp 3083 4738 4796
mp 191 4797 978
mp 4468 4730 4798
mp 4647 4679 4799
= 134 1
imp 4801 4657
spec 109 25 978
spec 4802 5 4803
mp 104 4804 978
mp 4643 4800 4805
intro 4806
= 111 1
imp 4808 83
imp 2721 4809
spec 188 17 978
spec 4810 5 4811
mp 2584 4812 978
= 3896 1
= 3896 112
subst 332 1 0 978 1091
refl 3885
law 4817
subst 4815 0 1 4816 4818
subst 4814 25 5 978 4819
= 1 3896
subst 4821 3885 17 3887 4818
subst 4808 3885 5 4820 4822
mp 37 4813 4823
intro 4824
mp 191 4807 4825
mp 4639 978 4826
intro 4827
gen 4828
mp 106 4635 4829
intro 4830
dne 4831
intro 4832
intro 4833
gen 4834
gen 4835
gen 4836
mp 629 4612 4837
intro 4838
imp 3090 3083
spec 417 17 978
spec 4840 1 4841
+ 319 419
+ 3896 421
= 4843 4844
imp 4845 83
all 4846
imp 4847 83
imp 4848 83
all 4849
imp 4850 83
+ 572 570
+ 3885 573
= 4852 4853
imp 4854 83
all 4855
imp 4856 83
imp 4857 83
all 4858
imp 4859 83
= 650 2887
imp 4861 83
all 4862
imp 4863 83
imp 4864 83
all 4865
imp 4866 83
imp 4860 4867
+ 569 736
+ 572 738
= 4869 4870
imp 4871 83
all 4872
imp 4873 83
imp 4874 83
all 4875
imp 4876 83
imp 4877 2629
all 4878
+ 569 1714
+ 572 1716
= 4880 4881
imp 4882 83
all 4883
imp 4884 83
imp 4885 83
all 4886
imp 4887 83
= 3476 3666
imp 4889 83
all 4890
imp 4891 83
imp 4892 83
all 4893
imp 4894 83
imp 4888 4895
all 4896
all 4897
spec 594 17 978
spec 4898 1 4899
spec 4879 0 4900
spec 4868 5 4901
+ 1500 570
= 4903 651
imp 4904 83
all 4905
imp 4906 83
imp 4907 83
all 4908
imp 4909 83
+ 5 0
= 1 3885
add0 5
law 4913
refl 4911
law 4915
subst 4912 4911 5 4914 4916
spec 4513 8 4524
mp 611 4918 978
subst 4512 8 8 1097 4919
subst 4910 5 4911 4917 4920
mp 4851 4902 4921
mp 2774 4842 4922
intro 4923
mp 612 978 4924
= 4843 431
imp 4926 83
all 4927
imp 4928 83
imp 4929 83
all 4930
imp 4931 83
+ 1500 573
= 2786 4933
imp 4934 83
all 4935
imp 4936 83
imp 4937 83
all 4938
imp 4939 83
imp 4910 4940
spec 4522 8 4523
spec 4941 5 4942
+ 126 0
+ 4944 573
= 2786 4945
imp 4946 83
all 4947
imp 4948 83
imp 4949 83
all 4950
imp 4951 83
imp 4867 4860
imp 2629 4877
all 4954
imp 4895 4888
all 4956
all 4957
spec 599 17 978
spec 4958 1 4959
spec 4955 0 4960
spec 4953 5 4961
spec 3091 1 3092
mp 392 4963 978
mp 2774 4962 4964
subst 4952 8 8 1097 4965
subst 4910 4911 5 4914 4966
mp 4932 4943 4967
intro 4968
mp 613 4925 4969
intro 4970
gen 4971
gen 4972
gen 4973
mp 619 4839 4974
intro 4975
= 420 2767
imp 4977 83
all 4978
imp 4979 83
imp 4980 83
all 4981
imp 4982 83
* 111 0
+ 17 4984
= 4985 404
imp 4986 83
all 4987
imp 4988 83
spec 4981 0 978
= 3947 2541
spec 4987 1 978
= 4985 1
= 147 1
* 1 17
+ 0 147
= 1 4996
= 4996 1
+ 0 4995
spec 3 4995 978
= 4996 2
* 1 111
= 271 5002
spec 66 17 978
spec 5003 1 5004
refl 2541
law 5006
subst 5001 70 4995 5005 5007
subst 4998 4999 4995 5000 5008
subst 4997 2541 4995 5009 5007
subst 4994 4995 2541 5010 5005
= 1 147
refl 70
law 5013
subst 5012 70 5 978 5014
subst 318 70 2541 5011 5015
= 4985 25
mul0 17
law 5018
refl 3947
law 5020
subst 5017 3169 0 5019 5021
subst 4993 4911 5 4914 5022
subst 4993 5 2541 5016 5023
mp 4991 4992 5024
intro 5025
mp 4989 4990 5026
intro 5027
mp 4983 978 5028
intro 5029
gen 5030
mp 414 978 5031
intro 5032
dne 5033
intro 5034
gen 5035
gen 5036
mp 603 4976 5037
intro 5038
+ 1894 736
+ 1748 738
= 5040 5041
imp 5042 83
all 5043
imp 5044 83
imp 5045 83
all 5046
imp 5047 83
+ 126 735
+ 5049 1714
+ 4648 1716
= 5050 5051
imp 5052 83
all 5053
imp 5054 83
imp 5055 83
all 5056
imp 5057 83
= 1917 5041
imp 5059 83
all 5060
imp 5061 83
spec 5056 5 978
spec 5060 1 978
= 1917 1
= 1 1789
= 1789 1
subst 5067 1747 1743 1788 1797
subst 5066 574 1743 5068 1796
subst 1991 1743 574 5069 1996
subst 2002 582 583 978 2004
subst 1988 1970 574 5070 5071
= 1 1987
subst 5073 1969 1848 2006 2004
subst 5065 1893 1848 1916 1921
subst 5065 1848 1969 5074 5075
subst 5065 1969 574 5072 5076
mp 575 5064 5077
intro 5078
mp 5062 5063 5079
intro 5080
mp 5058 978 5081
intro 5082
gen 5083
mp 586 978 5084
intro 5085
dne 5086
mp 5048 978 5087
intro 5088
gen 5089
mp 589 978 5090
intro 5091
dne 5092
intro 5093
gen 5094
gen 5095
gen 5096
gen 5097
mp 600 5039 5098
intro 5099
subst 5067 1743 1970 1997 5068
subst 5065 574 1970 5101 978
= 1 1917
subst 5103 571 1848 5075 1920
subst 1988 1848 571 5104 2006
subst 1988 571 1970 5102 5105
mp 1971 1986 5106
mp 584 1968 5107
intro 5108
mp 1966 1967 5109
intro 5110
mp 1962 978 5111
intro 5112
gen 5113
mp 577 978 5114
intro 5115
dne 5116
mp 746 978 5117
intro 5118
gen 5119
mp 580 978 5120
intro 5121
dne 5122
intro 5123
gen 5124
gen 5125
gen 5126
gen 5127
mp 595 5100 5128
intro 5129
+ 147 1
= 5131 17
imp 5132 83
all 5133
imp 5134 83
= 112 147
imp 5136 83
all 5137
imp 5138 83
= 127 145
imp 5140 83
all 5141
imp 5142 83
= 146 5
imp 5144 83
all 5145
imp 5146 83
imp 5147 4468
imp 5143 5148
= 1860 17
imp 5150 83
all 5151
imp 5152 83
imp 107 4691
imp 5153 5154
all 5155
spec 124 17 978
spec 5156 70 5157
spec 5149 5 5158
= 127 419
imp 5160 83
all 5161
imp 5162 83
imp 219 5163
spec 563 17 978
spec 5164 1 5165
spec 3389 1 3390
spec 96 1 978
mp 96 5167 5168
subst 190 0 1 978 1198
mp 190 978 5170
intro 5171
mp 2500 5169 5172
mp 219 5166 5173
mp 5139 5159 5174
imp 4994 5147
spec 109 70 978
spec 5176 5 5177
mp 412 5178 978
mp 5135 5175 5179
intro 5180
= 147 271
subst 5182 1 0 978 5014
subst 4994 3169 0 5019 5183
subst 318 70 0 5184 5015
mp 289 978 5185
intro 5186
mp 191 5181 5187
mp 116 978 5188
intro 5189
gen 5190
mp 414 978 5191
intro 5192
dne 5193
intro 5194
intro 5195
gen 5196
gen 5197
mp 568 5130 5198
intro 5199
* 17 51
+ 5201 1
= 5202 69
imp 5203 83
all 5204
imp 5205 83
= 25 5201
imp 5207 83
all 5208
imp 5209 83
* 111 51
= 112 5211
imp 5212 83
all 5213
imp 5214 83
+ 5211 1
= 5216 5
imp 5217 83
all 5218
imp 5219 83
imp 5220 120
imp 5215 5221
* 5 51
spec 4629 5223 4630
spec 5222 59 5224
= 5 5223
imp 318 120
spec 109 5 978
spec 5227 5223 5228
= 1 5201
spec 53 5 978
refl 5223
law 5232
subst 5230 5223 5 5231 5233
mp 5226 5229 5234
mp 5210 5225 5235
= 25 17
imp 5237 83
all 5238
imp 5239 83
= 5216 147
imp 5241 83
all 5242
imp 5243 83
imp 219 5244
imp 4683 5245
= 146 419
imp 5247 83
all 5248
imp 5249 83
imp 107 5250
imp 4687 5251
all 5252
= 1860 111
imp 5254 83
all 5255
imp 5256 83
+ 3224 1
= 5258 147
imp 5259 83
all 5260
imp 5261 83
imp 107 5262
imp 5257 5263
all 5264
all 5265
spec 156 5 978
spec 5266 5 5267
spec 5253 51 5268
spec 5246 1 5269
spec 91 5 978
mp 5240 5270 5271
mp 219 5272 978
mp 5206 5236 5273
intro 5274
gen 5275
gen 5276
mp 564 5200 5277
intro 5278
= 5131 126
imp 5280 83
imp 447 5281
imp 5282 83
imp 5283 83
all 5284
imp 5285 83
imp 270 5286
imp 5287 83
imp 2816 5288
imp 5289 83
imp 5290 83
all 5291
= 250 481
imp 5293 83
imp 249 5294
imp 5295 83
imp 5296 83
all 5297
imp 5298 83
imp 295 5299
imp 5300 83
imp 466 5301
imp 5302 83
imp 5303 83
all 5304
imp 5305 83
spec 474 17 978
spec 5306 5 5307
= 420 2799
imp 5309 83
all 5310
imp 5311 83
imp 5312 83
all 5313
imp 5314 83
spec 5313 1 978
+ 111 3169
= 3948 5317
spec 548 0 978
= 403 1
+ 147 17
= 5321 1
+ 126 4984
= 1 5323
= 5323 1
= 5323 127
refl 5317
law 5327
subst 5326 3169 0 5019 5328
subst 5325 3896 111 3898 5329
subst 5324 5317 111 5330 5328
= 146 481
imp 5332 83
imp 516 5333
imp 5334 83
imp 5335 83
all 5336
imp 5337 83
imp 2840 5338
imp 5339 83
imp 3139 5340
imp 5341 83
imp 2835 2177
= 2841 481
imp 5344 83
all 5345
imp 5346 83
imp 5347 83
imp 447 5348
imp 5349 83
imp 2840 5350
imp 5351 83
imp 5343 5352
imp 5353 83
imp 5354 5280
imp 5342 5355
imp 699 289
= 5258 735
imp 5358 83
imp 2971 5359
imp 5360 83
imp 5361 83
all 5362
imp 5363 83
imp 705 5364
imp 5365 83
imp 5357 5366
imp 5367 83
imp 699 2674
= 723 735
imp 5370 83
all 5371
imp 5372 83
imp 5373 83
imp 516 5374
imp 5375 83
imp 705 5376
imp 5377 83
imp 5369 5378
imp 5379 83
imp 5380 518
imp 5368 5381
all 5382
= 449 1713
imp 5384 83
imp 447 5385
imp 5386 83
imp 5387 83
all 5388
imp 5389 83
imp 270 5390
imp 5391 83
imp 443 5392
imp 5393 83
= 1 735
imp 264 5395
= 272 1713
imp 5397 83
all 5398
imp 5399 83
imp 5400 83
imp 249 5401
imp 5402 83
imp 270 5403
imp 5404 83
imp 5396 5405
imp 5406 83
= 250 735
imp 5407 5408
imp 5394 5409
all 5410
all 5411
spec 544 111 978
spec 5412 17 5413
spec 5383 1 5414
spec 5356 5 5415
mp 5290 5416 978
mp 771 5417 978
subst 5322 111 5317 5331 5418
+ 4995 5
= 1 5321
= 5321 42
refl 300
law 5423
subst 5422 70 4995 5005 5424
subst 5421 300 5420 5425 5424
+ 5 4995
spec 15 5 978
spec 4486 4995 5428
= 403 25
refl 3948
law 5431
subst 5430 70 4995 5005 5432
subst 5320 5427 5420 5429 5433
subst 5320 5420 300 5426 5434
subst 5320 300 5317 5419 5435
mp 5318 5319 5436
intro 5437
mp 550 5316 5438
intro 5439
mp 5315 978 5440
intro 5441
gen 5442
mp 5292 5308 5443
intro 5444
dne 5445
intro 5446
gen 5447
gen 5448
gen 5449
mp 557 5279 5450
intro 5451
imp 2835 264
+ 507 1
= 5454 481
imp 5455 83
imp 516 5456
imp 5457 83
imp 5458 83
all 5459
imp 5460 83
imp 2840 5461
imp 5462 83
imp 5453 5463
imp 5464 83
imp 5354 453
imp 5465 5466
imp 2840 5467
imp 5380 521
imp 5368 5469
imp 705 5470
all 5471
imp 5408 83
imp 249 5473
imp 5474 83
imp 5407 5475
imp 5394 5476
imp 270 5477
all 5478
all 5479
spec 538 111 978
spec 5480 17 5481
spec 5472 5 5482
spec 5468 1 5483
mp 270 5484 3441
mp 460 5485 978
mp 283 5486 978
mp 251 978 978
intro 5488
intro 5489
mp 253 5487 5490
intro 5491
dne 5492
mp 251 978 5493
intro 5494
+ 448 5
= 5496 1
spec 3 1 978
= 5496 13
= 448 1
= 448 4995
refl 69
law 5502
subst 5501 17 0 978 5503
subst 5500 682 0 3900 5504
refl 250
law 5506
subst 5499 69 0 5505 5507
subst 5497 2 1 5498 5508
subst 5497 1 111 3452 5509
mp 251 978 5510
intro 5511
mp 3195 5495 5512
intro 5513
dne 5514
intro 5515
intro 5516
gen 5517
gen 5518
gen 5519
gen 5520
mp 545 5452 5521
intro 5522
mp 457 978 978
intro 5524
intro 5525
mp 459 978 5526
intro 5527
dne 5528
mp 270 5529 978
= 5496 126
imp 5531 83
imp 2588 5532
imp 5533 83
* 481 126
+ 5535 1
= 5536 735
imp 5537 83
imp 2971 5538
imp 5539 83
imp 922 83
imp 4808 5541
+ 507 5
= 5543 481
imp 5544 83
imp 709 5545
imp 5546 83
+ 5535 17
= 5548 735
imp 5549 83
imp 3488 5550
imp 5551 83
imp 3234 3285
imp 5552 5553
= 480 1713
imp 5555 83
all 5556
imp 5557 83
* 735 481
+ 5559 111
= 5560 1713
imp 5561 83
imp 5558 5562
imp 5563 83
= 481 5
imp 5565 4809
imp 5566 83
imp 3257 5567
imp 5564 5568
all 5569
* 1713 735
+ 5571 17
= 5572 2984
imp 5573 83
imp 3268 5574
imp 5575 83
= 735 5
imp 5577 522
imp 5578 83
imp 3283 5579
imp 5576 5580
all 5581
all 5582
spec 3314 111 3331
spec 5583 5 5584
spec 5570 1 5585
spec 5554 17 5586
mp 5547 5587 978
mp 3207 5588 978
mp 922 978 978
intro 5590
intro 5591
mp 5542 5589 5592
intro 5593
dne 5594
subst 5540 5 17 5595 978
intro 5596
mp 3207 5597 3347
mp 512 978 5598
intro 5599
gen 5600
mp 3200 978 5601
intro 5602
dne 5603
intro 5604
mp 3201 5605 3361
intro 5606
mp 2588 5607 3369
intro 5608
mp 2840 3381 978
mp 3204 5609 5610
intro 5611
mp 450 978 978
intro 5613
intro 5614
mp 452 978 5615
intro 5616
dne 5617
mp 450 5612 5618
intro 5619
mp 447 978 978
intro 5621
intro 5622
mp 452 978 5623
intro 5624
dne 5625
mp 447 5620 5626
intro 5627
mp 453 5628 978
mp 5534 978 5629
intro 5630
gen 5631
mp 455 5530 5632
intro 5633
dne 5634
intro 5635
intro 5636
intro 5637
gen 5638
gen 5639
gen 5640
gen 5641
mp 539 5523 5642
intro 5643
= 481 192
imp 5645 83
all 5646
spec 220 126 978
spec 2723 126 2728
mp 2713 5649 2738
intro 3345
intro 5651
mp 511 978 5652
intro 5653
dne 5654
mp 506 5650 5655
mp 705 5648 5656
= 126 17
imp 317 83
imp 5658 5659
imp 5660 83
= 480 6
imp 5662 83
all 5663
imp 5664 83
* 192 126
+ 5666 111
= 5667 735
imp 5668 83
imp 5665 5669
imp 5670 83
* 192 17
+ 5672 5
= 5673 735
imp 5674 83
imp 172 5675
imp 5676 83
= 112 481
imp 5678 83
all 5679
imp 5680 83
= 4051 5
imp 5682 83
all 5683
imp 5684 83
= 8 735
imp 5686 83
all 5687
imp 5688 83
imp 5689 3258
imp 5685 5690
spec 213 126 978
spec 5691 17 5692
= 502 167
imp 5694 83
all 5695
imp 5696 83
* 6 111
+ 5698 17
= 5699 1713
+ 58 126
= 5701 1713
= 8 126
imp 5703 83
all 5704
imp 5705 83
imp 5702 5706
imp 5700 5707
imp 5697 5708
= 480 227
imp 5710 83
all 5711
imp 5712 83
* 167 5
+ 5714 111
= 5715 2984
* 167 1
+ 5717 481
= 5718 2984
imp 5719 203
imp 5716 5720
imp 5713 5721
all 5722
= 3219 479
imp 5724 83
all 5725
imp 5726 83
* 227 5
+ 5728 126
= 5729 3290
+ 232 17
= 5731 3290
imp 5732 203
imp 5730 5733
imp 5727 5734
all 5735
all 5736
= 488 3315
= 491 3315
imp 5739 203
imp 5738 5740
imp 486 5741
all 5742
all 5743
all 5744
v n11
= 488 5746
= 491 5746
imp 5748 203
imp 5747 5749
imp 486 5750
all 5751
all 5752
all 5753
all 5754
spec 500 735 978
spec 5755 1 5756
spec 5745 5 5757
spec 5737 111 5758
spec 5723 17 5759
spec 5709 126 5760
mp 172 5761 978
mp 5674 5762 978
mp 5668 5763 978
mp 5257 5693 5764
= 3219 167
imp 5766 83
all 5767
imp 5768 83
* 6 481
+ 5770 126
= 5771 1713
+ 58 17
= 5773 1713
imp 5774 5689
imp 5772 5775
imp 5769 5776
= 3242 227
imp 5778 83
all 5779
imp 5780 83
+ 5714 481
= 5782 2984
+ 5717 111
= 5784 2984
imp 5785 203
imp 5783 5786
imp 5781 5787
all 5788
s 1713
+ 5790 1
= 5791 479
imp 5792 83
all 5793
imp 5794 83
+ 5728 735
= 5796 3290
imp 5797 5733
imp 5795 5798
all 5799
all 5800
spec 5745 111 5757
spec 5801 5 5802
spec 5789 126 5803
spec 5777 17 5804
mp 5665 5805 978
mp 5668 5806 978
mp 5674 5807 978
mp 5681 5765 5808
mp 5658 978 5809
+ 5666 5
= 5667 5811
= 1770 42
imp 5813 5658
= 1861 13
imp 5815 5565
all 5816
spec 46 111 978
spec 5817 5 5818
spec 5814 5666 5819
= 5771 1
= 1713 1
= 5699 5773
refl 126
law 5824
subst 2674 126 17 5809 5825
refl 5673
law 5827
subst 5823 17 126 5826 5828
= 1 5699
subst 5830 5673 735 978 5828
subst 5822 5673 5811 5829 5831
subst 5821 735 5811 5832 978
mp 5812 5820 5833
mp 317 5810 5834
intro 5835
intro 5836
mp 5674 978 978
intro 5838
intro 5839
mp 5676 978 5840
intro 5841
dne 5842
mp 5674 5837 5843
intro 5844
mp 172 978 978
intro 5846
intro 5847
mp 5676 978 5848
intro 5849
dne 5850
mp 172 5845 5851
intro 5852
+ 5002 17
= 5854 1713
imp 5855 83
imp 4472 5856
imp 5857 83
subst 5858 481 192 978 978
mp 5677 5853 5859
intro 5860
mp 5668 978 978
intro 5862
intro 5863
mp 5670 978 5864
intro 5865
dne 5866
mp 5668 5861 5867
intro 5868
mp 5665 978 978
intro 5870
intro 5871
mp 5670 978 5872
intro 5873
dne 5874
mp 5665 5869 5875
intro 5876
= 3219 5
imp 5878 83
all 5879
imp 5880 83
+ 1742 126
= 5882 1713
imp 5883 83
imp 5881 5884
imp 5885 83
subst 5886 481 192 978 978
mp 5671 5877 5887
mp 5661 978 5888
intro 5889
gen 5890
mp 5647 5657 5891
intro 5892
dne 5893
intro 5894
intro 5895
gen 5896
gen 5897
gen 5898
gen 5899
gen 5900
gen 5901
mp 532 5644 5902
intro 5903
* 482 17
+ 5905 126
s 5906
+ 5907 1
= 5908 5906
imp 5909 83
all 5910
imp 5911 83
spec 180 488 978
* 482 5
+ 5914 111
+ 5915 1
= 5916 5906
imp 5917 83
all 5918
imp 5919 83
= 5908 5915
imp 5921 83
all 5922
imp 5923 83
* 3241 111
+ 5925 481
s 5926
+ 5927 1
* 3241 17
+ 5929 126
= 5928 5930
imp 5931 83
all 5932
imp 5933 83
+ 5930 1
= 5935 5
imp 5936 83
all 5937
imp 5938 83
= 5928 5
imp 5940 83
all 5941
imp 5942 83
imp 5939 5943
imp 5934 5944
* 5790 126
+ 5946 735
s 5947
+ 5948 1
= 5949 17
imp 5950 83
all 5951
imp 5952 83
= 5949 5
imp 5954 83
all 5955
imp 5956 83
imp 107 5957
imp 5953 5958
all 5959
s 488
spec 124 5961 978
spec 5960 491 5962
spec 5945 488 5963
+ 5905 482
+ 5965 1
= 5966 5915
imp 5967 83
all 5968
imp 5969 83
= 5908 5965
imp 5971 83
all 5972
imp 5973 83
+ 5925 3241
= 5928 5975
imp 5976 83
all 5977
imp 5978 83
+ 5975 1
= 5980 5
imp 5981 83
all 5982
imp 5983 83
imp 5984 5943
imp 5979 5985
+ 487 479
spec 5960 5987 5962
spec 5986 491 5988
+ 5905 479
+ 5990 1
= 5991 5965
imp 5992 83
all 5993
imp 5994 83
= 5908 5990
imp 5996 83
all 5997
imp 5998 83
+ 5925 482
= 5928 6000
imp 6001 83
all 6002
imp 6003 83
+ 6000 1
= 6005 5
imp 6006 83
all 6007
imp 6008 83
imp 6009 5943
imp 6004 6010
+ 487 227
spec 5960 6012 5962
spec 6011 5987 6013
= 5961 6012
= 5907 1
imp 6016 5943
spec 109 5961 978
spec 6017 6012 6018
= 1 5990
addS 487 111
law 6021
refl 6012
law 6023
subst 6020 6012 5961 6022 6024
mp 6015 6019 6025
mp 5999 6014 6026
+ 5905 1
= 6028 5905
imp 6029 83
all 6030
imp 6031 83
+ 5925 1
= 6033 5925
imp 6034 83
all 6035
imp 6036 83
+ 5925 5
= 6005 6038
imp 6039 83
all 6040
imp 6041 83
imp 5881 6042
imp 6037 6043
+ 5946 1
= 6045 5946
imp 6046 83
all 6047
imp 6048 83
+ 5946 17
+ 6050 1
+ 5946 5
= 6051 6052
imp 6053 83
all 6054
imp 6055 83
imp 107 6056
imp 6049 6057
all 6058
s 2984
* 6060 481
+ 6061 1
= 6062 111
imp 6063 83
all 6064
imp 6065 83
+ 6061 17
+ 6067 1
= 6068 134
imp 6069 83
all 6070
imp 6071 83
imp 107 6072
imp 6066 6073
all 6074
all 6075
spec 143 487 978
spec 6076 487 6077
spec 6059 227 6078
spec 6044 479 6079
spec 91 487 978
mp 6032 6080 6081
mp 486 6082 978
mp 5995 6027 6083
mp 5974 5989 6084
+ 5914 1
= 6086 5915
imp 6087 83
all 6088
imp 6089 83
= 5966 5914
imp 6091 83
all 6092
imp 6093 83
= 5980 5929
imp 6095 83
all 6096
imp 6097 83
+ 5929 1
= 6099 5
imp 6100 83
all 6101
imp 6102 83
imp 6103 5984
imp 6098 6104
+ 5946 5790
+ 6106 1
= 6107 17
imp 6108 83
all 6109
imp 6110 83
= 6107 5
imp 6112 83
all 6113
imp 6114 83
imp 107 6115
imp 6111 6116
all 6117
spec 124 5987 978
spec 6118 490 6119
spec 6105 491 6120
* 482 167
+ 6122 1
= 6123 5914
imp 6124 83
all 6125
imp 6126 83
= 5966 6122
imp 6128 83
all 6129
imp 6130 83
* 3241 227
= 5980 6132
imp 6133 83
all 6134
imp 6135 83
+ 6132 1
= 6137 5
imp 6138 83
all 6139
imp 6140 83
imp 6141 5984
imp 6136 6142
* 479 6
spec 6118 6144 6119
spec 6143 490 6145
= 5987 6144
= 5965 1
imp 6148 5984
spec 109 5987 978
spec 6149 6144 6150
= 1 6122
mulS 479 5
law 6153
refl 6144
law 6155
subst 6152 6144 5987 6154 6156
mp 6147 6151 6157
mp 6131 6146 6158
= 3219 482
imp 6160 83
all 6161
imp 6162 83
= 3242 3241
imp 6164 83
all 6165
imp 6166 83
* 3241 5
= 6137 6168
imp 6169 83
all 6170
imp 6171 83
imp 4472 6172
imp 6167 6173
= 5791 5790
imp 6175 83
all 6176
imp 6177 83
* 5790 17
+ 6179 1
* 5790 5
= 6180 6181
imp 6182 83
all 6183
imp 6184 83
imp 107 6185
imp 6178 6186
all 6187
+ 6060 1
= 6189 111
imp 6190 83
all 6191
imp 6192 83
* 6060 17
+ 6194 1
= 6195 147
imp 6196 83
all 6197
imp 6198 83
imp 107 6199
imp 6193 6200
all 6201
all 6202
spec 156 479 978
spec 6203 479 6204
spec 6188 6 6205
spec 6174 1 6206
spec 91 479 978
mp 6163 6207 6208
mp 185 6209 978
mp 6127 6159 6210
mp 6094 6121 6211
= 491 491
spec 6088 17 978
refl 491
law 6215
mp 6213 6214 6216
intro 6217
mp 6090 6212 6218
mp 5970 6085 6219
mp 5924 5964 6220
= 491 488
= 5915 1
imp 6223 5939
spec 109 491 978
spec 6224 488 6225
= 1 5906
refl 488
law 6228
subst 6227 488 481 978 6229
subst 6223 481 488 6230 978
mp 6222 6226 6231
mp 5920 6221 6232
mp 5912 5913 6233
intro 6234
imp 203 83
spec 477 1 978
spec 476 5 6237
mp 6236 6238 978
mp 185 6235 6239
intro 6240
dne 6241
intro 6242
intro 6243
intro 6244
gen 6245
gen 6246
gen 6247
gen 6248
gen 6249
gen 6250
mp 501 5904 6251
intro 6252
imp 332 83
spec 209 1 978
spec 208 5 6255
imp 4596 4437
spec 205 5 978
spec 6257 1 6258
mp 199 6259 978
mp 203 6256 6260
spec 5227 1 5228
subst 332 1 5 978 1091
mp 103 6262 6263
mp 107 978 6264
intro 6265
mp 6254 6261 6266
intro 6267
gen 6268
gen 6269
mp 478 6253 6270
intro 6271
= 250 126
imp 6273 83
imp 249 6274
imp 6275 83
imp 6276 83
all 6277
imp 6278 83
imp 6279 83
all 6280
imp 6281 83
imp 219 6282
spec 262 5 978
spec 6283 1 6284
mp 219 6285 5173
imp 5292 83
imp 521 83
all 6288
imp 6289 83
imp 2840 6290
imp 6291 83
imp 2836 6292
imp 6293 83
imp 6294 83
all 6295
imp 6296 83
spec 6295 5 978
imp 453 5465
imp 521 5368
all 6300
imp 5475 5394
all 6302
all 6303
spec 464 111 978
spec 6304 17 6305
spec 6301 5 6306
spec 6299 1 6307
mp 254 6308 978
mp 460 6298 6309
intro 6310
mp 6297 978 6311
intro 6312
gen 6313
mp 256 978 6314
intro 6315
dne 6316
mp 6287 978 6317
intro 6318
gen 6319
mp 259 6286 6320
intro 6321
dne 6322
mp 473 978 6323
intro 6324
imp 190 3112
+ 3165 1
= 6327 17
imp 6328 83
imp 299 6329
imp 6330 83
imp 6331 83
all 6332
imp 6333 83
imp 219 6334
imp 6335 83
imp 6326 6336
imp 6337 83
spec 471 0 978
mp 6326 978 3162
spec 2501 1 2502
mp 219 6341 978
mp 2499 6342 4816
intro 6343
dne 6344
intro 6345
mp 6335 6340 6346
intro 6347
mp 6338 6339 6348
intro 6349
mp 473 978 6350
intro 6351
mp 191 6325 6352
intro 6353
dne 6354
gen 6355
gen 6356
mp 475 6272 6357
intro 6358
spec 2501 17 2502
= 215 167
imp 6361 83
all 6362
imp 6363 83
imp 185 219
imp 6364 6365
spec 2726 192 2727
spec 6366 17 6367
spec 2734 1 2735
mp 96 6369 5168
mp 225 6368 6370
mp 249 978 978
intro 6372
intro 6373
mp 253 978 6374
intro 6375
dne 6376
mp 249 6371 6377
mp 270 6360 6378
refl 17
law 6380
subst 265 17 0 978 6381
mp 3434 6379 6382
intro 6383
dne 6384
intro 6385
mp 443 978 6386
spec 454 1 978
mp 254 6388 978
intro 6389
intro 6390
mp 457 6387 6391
intro 6392
intro 6393
gen 6394
gen 6395
gen 6396
gen 6397
mp 465 6359 6398
intro 6399
= 650 4505
imp 6401 83
all 6402
imp 6403 83
imp 6404 83
all 6405
imp 6406 83
= 1739 3515
imp 6408 83
all 6409
imp 6410 83
imp 6411 83
all 6412
imp 6413 83
spec 6412 1 978
= 422 420
spec 6402 5 978
+ 126 3224
= 1 6418
refl 420
law 6420
subst 6419 420 422 978 6421
mp 6416 6417 6422
intro 6423
mp 6404 6415 6424
intro 6425
mp 6414 978 6426
intro 6427
gen 6428
mp 425 978 6429
intro 6430
dne 6431
mp 6407 978 6432
intro 6433
gen 6434
mp 428 978 6435
intro 6436
dne 6437
intro 6438
gen 6439
gen 6440
gen 6441
mp 442 6400 6442
intro 6443
= 421 111
imp 6445 83
all 6446
imp 6447 83
+ 111 145
= 421 6449
imp 6450 83
all 6451
imp 6452 83
= 421 145
imp 6454 83
all 6455
imp 6456 83
= 573 1780
imp 6458 83
all 6459
imp 6460 83
= 573 126
imp 6462 83
all 6463
imp 6464 83
imp 6461 6465
imp 4734 6466
= 738 18
imp 6468 83
all 6469
imp 6470 83
= 738 17
imp 6472 83
all 6473
imp 6474 83
imp 6471 6475
imp 4775 6476
all 6477
spec 401 111 978
spec 6478 17 6479
spec 6467 147 6480
= 147 147
spec 6455 5 978
refl 147
law 6484
mp 6482 6483 6485
intro 6486
mp 6457 6481 6487
= 271 403
spec 6451 1 978
= 419 1
= 1 6449
refl 403
law 6493
subst 6492 403 404 978 6494
+ 0 419
= 1 6496
= 6496 1
+ 0 5002
spec 3 5002 978
= 6496 2
* 1 126
= 421 6502
spec 66 111 978
spec 6503 1 6504
refl 404
law 6506
subst 6501 271 5002 6505 6507
subst 6498 6499 5002 6500 6508
subst 6497 404 5002 6509 6507
subst 6491 5002 404 6510 6505
subst 6491 404 403 6495 6511
mp 6489 6490 6512
intro 6513
mp 6453 6488 6514
mp 6448 978 6515
intro 6516
gen 6517
mp 407 978 6518
intro 6519
dne 6520
mp 384 978 6521
intro 6522
gen 6523
mp 410 978 6524
intro 6525
dne 6526
intro 6527
gen 6528
gen 6529
mp 418 6444 6530
intro 6531
= 271 1146
imp 6533 83
all 6534
imp 6535 83
= 421 17
imp 6537 83
all 6538
imp 6539 83
= 421 18
imp 6541 83
all 6542
imp 6543 83
imp 6544 3083
imp 6540 6545
= 573 17
imp 6547 83
all 6548
imp 6549 83
= 573 18
imp 6551 83
all 6552
imp 6553 83
imp 6554 4734
imp 6550 6555
all 6556
spec 396 17 978
spec 6557 1 6558
spec 6546 5 6559
mp 392 6560 978
spec 4486 1 5428
subst 3083 8 13 6562 978
mp 6536 6561 6563
intro 6564
intro 6565
gen 6566
gen 6567
gen 6568
mp 402 6532 6569
intro 6570
= 421 319
imp 6572 83
all 6573
= 573 111
imp 6575 83
all 6576
imp 6577 83
+ 1500 1
= 6579 126
imp 6580 83
all 6581
imp 6582 83
spec 86 126 978
subst 4775 0 17 6382 6584
intro 6585
= 112 0
imp 6587 83
all 6588
imp 6589 83
spec 379 17 978
+ 0 126
= 1777 6592
imp 6593 83
all 6594
imp 6595 83
= 1781 1131
imp 6597 83
all 6598
imp 6599 83
= 127 0
imp 6601 83
all 6602
imp 6603 83
imp 6600 6604
+ 4703 1
= 6606 18
imp 6607 83
all 6608
imp 6609 83
imp 6610 5153
all 6611
spec 165 17 978
spec 6612 0 6613
spec 6605 111 6614
= 6579 6592
imp 6616 83
all 6617
imp 6618 83
= 1777 1500
imp 6620 83
all 6621
imp 6622 83
= 4649 1525
imp 6624 83
all 6625
imp 6626 83
+ 1525 1
= 6628 5
imp 6629 83
all 6630
imp 6631 83
imp 6632 4661
imp 6627 6633
+ 0 111
spec 4676 319 4677
spec 6634 6635 6636
= 572 319
= 1748 1
imp 6639 4661
spec 109 572 978
spec 6640 319 6641
= 1 1500
refl 319
law 6644
subst 6643 319 572 1800 6645
mp 6638 6642 6646
mp 6623 6637 6647
= 127 6592
imp 6649 83
all 6650
imp 6651 83
= 6628 481
imp 6653 83
all 6654
imp 6655 83
imp 4691 6632
imp 6656 6657
+ 735 481
+ 6659 1
= 6660 17
imp 6661 83
all 6662
imp 6663 83
= 6660 5
imp 6665 83
all 6666
imp 6667 83
imp 107 6668
imp 6664 6669
all 6670
spec 124 319 978
spec 6671 111 6672
spec 6658 6635 6673
mp 6583 6674 978
= 111 6635
imp 3235 4691
spec 109 111 978
spec 6677 6635 6678
= 1 6592
spec 3 111 978
refl 6635
law 6682
subst 6680 6635 111 6681 6683
mp 6676 6679 6684
mp 6652 6675 6685
mp 6619 6648 6686
mp 6596 6615 6687
mp 6590 6591 6688
mp 264 6586 6689
intro 6690
= 3230 126
imp 6692 83
all 6693
imp 6694 83
= 6579 570
imp 6696 83
all 6697
imp 6698 83
= 6628 1725
imp 6700 83
all 6701
imp 6702 83
+ 1725 1
= 6704 5
imp 6705 83
all 6706
imp 6707 83
imp 6708 6632
imp 6703 6709
spec 6671 421 6672
spec 6710 111 6711
= 319 421
= 1500 1
imp 6714 6632
spec 109 319 978
spec 6715 421 6716
= 1 570
refl 421
law 6719
subst 6718 421 319 978 6720
mp 6713 6717 6721
mp 6699 6712 6722
= 5258 126
imp 6724 83
all 6725
imp 6726 83
= 3230 3224
imp 6728 83
all 6729
imp 6730 83
= 6704 3247
imp 6732 83
all 6733
imp 6734 83
+ 3247 1
= 6736 5
imp 6737 83
all 6738
imp 6739 83
imp 6740 6708
imp 6735 6741
+ 1977 1
= 6743 17
imp 6744 83
all 6745
imp 6746 83
= 6743 5
imp 6748 83
all 6749
imp 6750 83
imp 107 6751
imp 6747 6752
all 6753
spec 124 421 978
spec 6754 419 6755
spec 6742 111 6756
= 4051 735
imp 6758 83
all 6759
imp 6760 83
= 6704 736
imp 6762 83
all 6763
imp 6764 83
imp 107 6765
imp 6761 6766
= 4297 1713
imp 6768 83
all 6769
imp 6770 83
+ 4010 1
= 6772 1714
imp 6773 83
all 6774
imp 6775 83
imp 107 6776
imp 6771 6777
all 6778
= 4352 111
imp 6780 83
all 6781
imp 6782 83
+ 4007 1
= 6784 147
imp 6785 83
all 6786
imp 6787 83
imp 107 6788
imp 6783 6789
all 6790
all 6791
spec 156 126 978
spec 6792 126 6793
spec 6779 1 6794
spec 6767 5 6795
spec 91 126 978
mp 4701 6796 6797
mp 203 6798 6260
mp 6731 6757 6799
= 419 111
= 3224 1
imp 6802 6740
spec 109 419 978
spec 6803 111 6804
mp 6801 6805 978
mp 6727 6800 6806
mp 6695 6723 6807
mp 6583 6691 6808
mp 6578 978 6809
intro 6810
= 738 126
imp 6812 83
all 6813
imp 6814 83
spec 6813 1 978
= 4505 1500
= 1798 1770
= 736 126
imp 6818 6819
+ 1 4010
= 6821 13
= 4010 5
imp 6822 6823
all 6824
spec 46 573 978
spec 6825 111 6826
spec 6820 126 6827
= 737 1
+ 3224 573
+ 3247 736
= 6831 1
* 481 25
* 735 134
= 6834 1
= 6834 738
refl 6833
law 6837
subst 6836 25 5 978 6838
subst 6835 570 1500 978 6839
= 1 6834
* 735 112
+ 3247 738
= 6842 6843
* 1713 8
+ 1714 1716
= 6845 6846
all 6847
spec 74 481 978
spec 6848 17 6849
spec 6844 1 6850
subst 6841 6833 6830 6851 6838
subst 6832 6833 1500 6840 6852
= 737 1798
= 1 3247
refl 3224
law 6856
subst 6855 3224 126 978 6857
refl 4505
law 6859
subst 6854 126 3224 6858 6860
subst 6829 6830 1500 6853 6861
mp 6817 6828 6862
mp 6575 6816 6863
intro 6864
mp 6815 978 6865
intro 6866
gen 6867
mp 106 978 6868
intro 6869
dne 6870
mp 6578 978 6871
intro 6872
mp 199 6811 6873
intro 6874
dne 6875
mp 6578 978 6876
intro 6877
gen 6878
mp 6574 978 6879
intro 6880
dne 6881
mp 6540 978 6882
intro 6883
gen 6884
mp 383 978 6885
intro 6886
dne 6887
intro 6888
intro 6889
gen 6890
gen 6891
gen 6892
mp 397 6571 6893
intro 6894
spec 213 1 978
spec 212 0 6896
mp 378 6897 978
mp 96 6898 5168
intro 6899
gen 6900
mp 380 6895 6901
intro 6902
spec 2074 1 978
= 855 1
subst 290 5 360 978 3865
* 2412 1
* 2412 5
= 6908 1
+ 55 55
* 51 5
+ 6911 6911
= 6912 1
+ 1 55
+ 5 6911
= 6915 8
spec 56 1 978
refl 6914
law 6918
subst 6916 55 1 6917 6919
+ 1 6911
= 6912 6921
refl 6910
law 6923
subst 6922 55 1 6917 6924
subst 6913 6914 360 6920 6925
= 6907 6910
+ 51 5
* 6928 1
+ 55 59
= 6929 6930
all 6931
spec 80 51 978
spec 6932 51 6933
spec 6927 1 6934
subst 6909 6910 360 6926 6935
= 855 64
refl 342
law 6938
subst 6937 330 2412 2426 6939
subst 6905 6907 360 6936 6940
subst 6905 360 5 6906 6941
mp 365 6904 6942
intro 6943
mp 2076 978 6944
intro 6945
gen 6946
mp 363 978 6947
intro 6948
dne 6949
intro 6950
mp 369 978 6951
spec 866 1 978
= 1 855
subst 6954 342 5 978 6939
subst 318 342 360 6941 6955
mp 361 6953 6956
intro 6957
mp 868 978 6958
intro 6959
gen 6960
mp 367 978 6961
intro 6962
dne 6963
intro 6964
mp 370 6952 6965
intro 6966
gen 6967
mp 374 6903 6968
intro 6969
imp 955 83
all 6971
imp 6972 83
spec 212 51 6896
spec 328 1 978
spec 327 51 6975
mp 351 978 978
intro 6977
intro 6978
mp 353 978 6979
intro 6980
dne 6981
spec 225 51 978
mp 337 6982 6983
mp 341 978 978
intro 6985
intro 6986
mp 349 6984 6987
intro 6988
dne 6989
mp 341 6976 6990
mp 6973 6974 6991
mp 219 6992 5173
intro 6993
intro 6994
gen 6995
gen 6996
mp 359 6970 6997
intro 6998
+ 940 1
= 7000 911
imp 7001 83
all 7002
imp 7003 83
= 1781 18
imp 7005 83
all 7006
imp 7007 83
imp 7008 4626
all 7009
spec 165 5 978
spec 7010 1 7011
spec 163 51 7012
= 168 911
imp 7014 83
all 7015
imp 7016 83
= 7000 167
imp 7018 83
all 7019
imp 7020 83
+ 943 1
= 7022 227
imp 7023 83
all 7024
imp 7025 83
= 7022 5
imp 7027 83
all 7028
imp 7029 83
imp 4472 7030
imp 7026 7031
+ 983 1
= 7033 17
imp 7034 83
all 7035
imp 7036 83
= 7033 5
imp 7038 83
all 7039
imp 7040 83
imp 107 7041
imp 7037 7042
all 7043
spec 124 911 978
spec 7044 6 7045
spec 7032 1133 7046
= 911 6
imp 1010 7030
spec 109 911 978
spec 7049 6 7050
= 1 167
= 167 1
spec 4486 51 5428
s 4911
s 3885
= 7056 192
refl 7055
law 7058
subst 7057 4911 5 4914 7059
addS 5 0
law 7061
subst 1010 7055 6 7060 7062
refl 911
law 7064
subst 941 911 6 7063 7065
subst 7053 911 6928 7054 7066
refl 6
law 7068
subst 7052 6 6928 7067 7069
subst 1010 6928 6 7070 7054
mp 7048 7051 7071
mp 7021 7047 7072
= 7 911
imp 7074 83
all 7075
imp 7076 83
imp 185 4472
imp 5697 7078
spec 4481 192 4482
spec 7079 1133 7080
mp 172 7081 978
= 192 1133
= 6 1
imp 7084 185
spec 109 192 978
spec 7085 1133 7086
spec 15 1 978
spec 14 51 7088
refl 1133
law 7090
subst 961 1133 215 7089 7091
= 911 1
s 2433
= 7055 192
add0 1
law 7096
refl 7094
law 7098
subst 7095 2433 1 7097 7099
addS 1 0
law 7101
subst 7093 7094 192 7100 7102
subst 961 1133 192 7103 7091
subst 7084 1133 215 7089 7104
subst 7084 215 1133 7092 7105
mp 7083 7087 7106
mp 7077 7082 7107
mp 7017 7073 7108
mp 7004 7013 7109
intro 7110
gen 7111
gen 7112
mp 329 6999 7113
intro 7114
= 572 25
refl 1146
law 7117
subst 7116 17 1 978 7118
= 1500 1137
subst 7120 111 5 978 6645
subst 6714 1146 8 7119 7121
intro 7122
intro 7123
gen 7124
gen 7125
gen 7126
gen 7127
mp 326 7115 7128
intro 7129
imp 283 83
all 7131
imp 7132 83
imp 5354 83
all 7134
imp 7135 83
spec 7134 1 978
imp 453 5354
imp 521 5380
all 7139
imp 5475 5407
all 7141
all 7142
spec 287 111 978
spec 7143 17 7144
spec 7140 5 7145
spec 7138 1 7146
mp 254 7147 978
mp 283 7137 7148
intro 7149
mp 7136 978 7150
intro 7151
gen 7152
mp 256 978 7153
intro 7154
dne 7155
mp 7133 978 7156
intro 7157
gen 7158
mp 259 6286 7159
intro 7160
dne 7161
mp 314 978 7162
intro 7163
= 5 5
imp 190 7165
+ 59 17
= 7167 17
imp 7168 83
all 7169
imp 7170 83
imp 7171 83
imp 185 7172
imp 7173 83
imp 219 7174
imp 7175 83
imp 7166 7176
imp 7177 83
spec 312 5 978
intro 3865
mp 7166 978 7180
mp 7175 7181 6346
intro 7182
mp 7178 7179 7183
intro 7184
mp 314 978 7185
intro 7186
mp 191 7164 7187
intro 7188
dne 7189
gen 7190
gen 7191
mp 316 7130 7192
intro 7193
mp 266 978 6386
mp 249 978 6377
spec 274 5 978
mp 253 978 5490
intro 7198
dne 7199
mp 251 7197 7200
intro 7201
mp 276 7196 7202
intro 7203
intro 7204
mp 280 7195 7205
intro 7206
intro 7207
gen 7208
gen 7209
gen 7210
gen 7211
mp 288 7194 7212
intro 7213
spec 220 1 978
mp 219 7215 978
imp 5286 83
all 7217
imp 7218 83
imp 5299 83
all 7220
imp 7221 83
subst 290 5 192 978 3865
= 7 167
imp 7224 83
all 7225
imp 7226 83
+ 5717 5
= 7228 126
imp 7229 83
all 7230
imp 7231 83
imp 7232 83
imp 7227 7233
imp 7234 83
imp 7235 83
all 7236
spec 244 1 978
spec 243 17 7238
= 7 479
imp 7240 83
all 7241
imp 7242 83
+ 5728 1
= 7244 481
imp 7245 83
imp 7243 7246
imp 7247 83
imp 7248 83
all 7249
imp 7250 83
imp 7251 83
all 7252
imp 7253 83
= 7 482
imp 7255 83
all 7256
imp 7257 83
+ 487 1
= 7259 735
imp 7260 83
imp 7258 7261
imp 7262 83
imp 7263 83
all 7264
imp 7265 83
imp 7266 83
all 7267
imp 7268 83
spec 7267 1 978
= 168 227
imp 7271 83
all 7272
imp 7273 83
imp 7274 7230
imp 7275 83
spec 7249 5 978
mp 7274 978 978
mp 7229 7278 978
intro 7279
mp 7276 7277 7280
intro 7281
mp 7251 7270 7282
intro 7283
mp 7269 978 7284
intro 7285
gen 7286
mp 7231 978 7287
intro 7288
dne 7289
intro 7290
mp 7232 978 978
intro 7292
intro 7293
mp 7234 978 7294
intro 7295
dne 7296
mp 7232 7291 7297
intro 7298
mp 7227 978 978
intro 7300
intro 7301
mp 7234 978 7302
intro 7303
dne 7304
mp 7227 7299 7305
intro 7306
mp 7235 7307 978
mp 7254 978 7308
intro 7309
gen 7310
mp 7237 7239 7311
intro 7312
dne 7313
subst 7222 192 5 7223 7314
mp 7219 978 7315
intro 7316
gen 7317
mp 195 7216 7318
intro 7319
dne 7320
intro 7321
gen 7322
gen 7323
mp 263 7214 7324
intro 7325
= 233 167
imp 7327 83
all 7328
imp 7329 83
imp 7330 83
imp 231 7331
imp 7332 83
imp 7333 83
all 7334
imp 7335 83
imp 243 7336
all 7337
= 7228 0
imp 7339 83
all 7340
imp 7341 83
imp 7342 83
imp 7227 7343
imp 7344 83
imp 7345 83
all 7346
imp 7347 83
ind 243
+ 58 0
= 7350 0
imp 7351 83
all 7352
imp 7353 83
imp 7354 83
imp 225 7355
imp 7356 83
spec 7346 0 978
spec 225 1 978
mp 225 978 7359
* 192 0
+ 7361 0
= 7362 0
spec 7352 0 978
* 6 0
+ 7365 0
= 7366 1
mul0 192
law 7368
add0 7361
law 7370
subst 7367 7361 0 7369 7371
mp 7363 7364 7372
intro 7373
mp 7354 7360 7374
intro 7375
mp 7357 7358 7376
intro 7377
mp 7348 7349 7378
+ 490 5
= 7380 227
imp 7381 83
all 7382
imp 7383 83
imp 7384 83
imp 7243 7385
imp 7386 83
imp 7387 83
all 7388
imp 7389 83
mp 237 978 978
intro 7391
intro 7392
mp 239 978 7393
intro 7394
dne 7395
* 482 1
+ 7397 5
= 7398 479
imp 7399 83
all 7400
imp 7401 83
imp 7402 83
imp 7258 7403
imp 7404 83
imp 7405 83
all 7406
imp 7407 83
= 6 227
imp 7409 83
s 167
+ 7411 1
= 7412 479
imp 7413 83
all 7414
imp 7415 83
+ 490 167
= 7417 227
imp 7418 83
all 7419
imp 7420 83
imp 7421 83
imp 7416 7422
imp 7423 83
spec 7406 6 978
= 168 479
imp 7426 83
all 7427
imp 7428 83
imp 7053 83
s 227
+ 7431 1
= 7432 5
imp 7433 83
all 7434
imp 7435 83
imp 7430 7436
imp 4472 7437
spec 209 6 978
spec 7438 227 7439
mp 7429 7440 978
mp 7410 7441 978
mp 7416 978 7442
+ 232 6
= 7444 167
spec 7419 1 978
+ 487 167
= 7447 1
s 233
+ 487 17
s 7450
= 7451 192
refl 7449
law 7453
subst 7452 233 17 978 7454
addS 232 5
law 7456
subst 7448 7449 167 7455 7457
mp 7445 7446 7458
intro 7459
mp 7421 7443 7460
intro 7461
mp 7424 7425 7462
intro 7463
mp 7408 978 7464
intro 7465
+ 490 0
= 7467 227
imp 7468 83
all 7469
imp 7470 83
imp 7471 83
imp 2717 7472
imp 7473 83
spec 7406 0 978
spec 225 111 978
mp 2717 978 7476
* 227 192
+ 7478 0
= 7479 167
spec 7469 192 978
+ 6144 0
= 7482 1
+ 232 227
= 5987 1
+ 64 1
+ 64 167
= 7486 7487
= 1 479
subst 7052 6 227 978 7069
refl 227
law 7491
subst 7489 227 6 7490 7492
+ 58 6
refl 7494
law 7495
subst 7488 6 227 7493 7496
subst 7485 7444 167 7458 7497
mulS 227 1
law 7499
add0 7478
law 7501
subst 7483 7478 7484 7500 7502
subst 7483 7484 167 7498 7503
mp 7480 7481 7504
intro 7505
mp 7471 7477 7506
intro 7507
mp 7474 7475 7508
intro 7509
mp 7408 978 7510
intro 7511
mp 7410 7466 7512
intro 7513
dne 7514
mp 7408 978 7515
intro 7516
gen 7517
mp 236 7396 7518
intro 7519
dne 7520
intro 7521
mp 231 978 978
intro 7523
intro 7524
mp 239 978 7525
intro 7526
dne 7527
mp 231 7522 7528
mp 7390 978 7529
intro 7530
gen 7531
mp 242 978 7532
intro 7533
dne 7534
intro 7535
gen 7536
mp 7338 7379 7537
gen 7538
mp 245 7326 7539
intro 7540
gen 6370
mp 226 7541 7542
intro 7543
spec 197 1 978
mp 191 7545 6344
intro 7546
gen 7547
mp 221 7544 7548
intro 7549
spec 4481 1 4482
spec 4535 5 7551
imp 522 4472
imp 120 7553
spec 209 5 978
spec 7554 1 7555
mp 107 7556 978
mp 186 7557 978
mp 185 7552 7558
mp 203 7559 978
mp 4560 4561 7560
intro 7561
dne 7562
intro 7563
intro 7564
gen 7565
gen 7566
mp 214 7550 7567
intro 7568
mp 191 7545 978
= 480 111
imp 7571 83
all 7572
imp 7573 83
spec 7572 1 978
+ 479 5
= 7576 1
= 1 132
refl 134
law 7579
subst 7578 134 17 978 7580
subst 265 17 134 7581 6381
= 7576 127
+ 51 1137
+ 111 192
+ 126 6
= 1 7586
= 7586 1
+ 111 215
+ 126 6928
= 7590 1
+ 51 112
+ 51 1780
= 7593 215
spec 1771 1 1772
refl 7592
law 7596
subst 7594 112 1137 7595 7597
+ 126 215
+ 51 127
= 7599 7600
+ 481 8
+ 5 1860
= 7602 7603
all 7604
spec 34 111 978
spec 7605 51 7606
spec 7601 1 7607
subst 7591 7592 7584 7598 7608
= 7586 127
refl 7585
law 7611
subst 7610 192 215 7105 7612
subst 7588 7589 7584 7609 7613
subst 7587 7585 7584 7614 7612
+ 51 111
+ 7616 1
+ 51 126
+ 7618 5
= 7619 1
+ 7618 1
= 7621 7600
+ 6928 1
+ 51 8
= 7623 7624
all 7625
spec 23 51 978
spec 7626 111 7627
spec 7622 1 7628
subst 7620 7592 7584 7598 7629
= 7576 13
= 479 1
spec 1771 51 1772
= 983 1
s 3896
s 4944
= 7636 192
refl 7635
law 7638
subst 7637 3896 111 3898 7639
addS 111 0
law 7641
subst 7634 7635 227 7640 7642
refl 943
law 7644
subst 1063 943 227 7643 7645
subst 7632 943 7616 7633 7646
refl 502
law 7648
subst 7631 227 7616 7647 7649
subst 7577 7617 7584 7630 7650
subst 7577 7584 7585 7615 7651
subst 7583 192 5 7223 7652
subst 7577 134 17 7582 7653
mp 2581 7575 7654
intro 7655
mp 7574 978 7656
intro 7657
gen 7658
mp 195 7570 7659
intro 7660
dne 7661
mp 2584 978 7662
intro 7663
= 111 112
subst 7665 0 1 4816 4822
subst 4808 25 5 978 7666
mp 37 978 7667
intro 7668
dne 7669
mp 2584 978 7670
intro 7671
mp 191 7664 7672
intro 7673
dne 7674
mp 2584 978 7675
intro 7676
gen 7677
mp 106 978 7678
intro 7679
dne 7680
intro 7681
intro 7682
gen 7683
gen 7684
mp 210 7569 7685
intro 7686
imp 185 83
= 8 167
imp 7689 83
all 7690
imp 7691 83
imp 7688 7692
all 7693
imp 205 7694
all 7695
imp 96 83
imp 7697 378
all 7698
ind 205
mp 96 978 5168
intro 7701
dne 7702
intro 7703
gen 7704
mp 7699 7700 7705
= 25 227
imp 7707 83
all 7708
imp 7709 83
= 8 479
imp 7711 83
all 7712
imp 7713 83
spec 174 1 978
spec 173 17 7715
imp 4468 83
imp 7717 5706
spec 7718 1 978
imp 4468 5665
spec 174 17 978
spec 7720 1 7721
mp 120 7722 978
subst 2721 192 5 7223 7723
mp 2584 978 7724
intro 7725
mp 4596 7719 7726
mp 4437 7716 7727
subst 7714 192 5 7223 7728
mp 7710 978 7729
intro 7730
gen 7731
mp 195 7570 7732
intro 7733
dne 7734
mp 7692 978 7735
intro 7736
= 8 227
imp 7738 83
all 7739
imp 7740 83
spec 96 6 978
subst 7741 0 1 4816 7742
mp 7692 978 7743
intro 7744
mp 191 7737 7745
intro 7746
dne 7747
intro 7748
gen 7749
intro 7750
gen 7751
mp 7696 7706 7752
mp 206 7687 7753
intro 7754
= 192 0
imp 7756 83
= 6 192
imp 7758 83
all 7759
imp 7760 83
imp 7757 7761
imp 197 7762
all 7763
imp 3112 83
= 0 192
imp 7766 83
all 7767
imp 7768 83
imp 7765 7769
ind 197
mp 3112 978 1198
intro 7772
dne 7773
intro 7774
mp 7770 7771 7775
= 192 192
spec 7759 1 978
refl 192
law 7779
mp 7777 7778 7780
intro 7781
intro 7782
intro 7783
gen 7784
mp 7764 7776 7785
mp 198 7755 7786
intro 7787
mp 185 7552 978
spec 109 1 978
spec 108 5 7790
mp 332 7791 3866
mp 203 7789 7792
mp 4560 4561 7793
intro 7794
intro 7795
gen 7796
gen 7797
mp 189 7788 7798
intro 7799
nz 1
law 7801
+ 5 192
= 7803 4911
+ 1 6
= 7805 2433
= 6 0
imp 7806 7807
+ 1 167
= 7809 13
= 167 5
imp 7810 7811
all 7812
spec 46 192 978
spec 7813 0 7814
spec 7808 5 7815
+ 17 6
= 7817 1
+ 167 5
= 7819 1
subst 7820 5 4911 4917 978
+ 51 13
= 1 7819
+ 51 17
+ 7824 5
= 7825 1
+ 51 18
= 7827 215
refl 7624
law 7829
subst 7828 8 13 6562 7830
+ 7824 1
+ 51 25
= 7832 7833
spec 7626 5 7627
spec 7834 1 7835
subst 7826 7624 7822 7831 7836
= 7819 13
refl 7
law 7839
subst 7838 6 6928 7067 7840
subst 7820 7623 7822 7837 7841
subst 7823 7 7822 7842 7840
+ 5 215
+ 17 6928
= 7845 1
+ 17 215
= 7847 7833
+ 111 8
+ 5 112
= 7849 7850
all 7851
spec 34 5 978
spec 7852 51 7853
spec 7848 1 7854
subst 7846 7624 7822 7831 7855
= 7817 25
refl 7803
law 7858
subst 7857 192 215 7105 7859
subst 7818 7844 7822 7856 7860
subst 7818 7822 7 7843 7861
subst 7818 7 4911 7821 7862
mp 7804 7816 7863
mp 7756 7802 7864
mp 83 978 7865
intro 7866
gen 7867
mp 178 978 7868
intro 7869
dne 7870
intro 7871
gen 7872
mp 181 7800 7873
intro 7874
spec 5695 1 978
+ 227 5
= 7877 192
subst 290 5 25 4794 3865
= 7877 1
+ 51 42
s 25
s 134
= 1 7883
= 7883 1
+ 42 51
+ 630 51
= 7887 1
+ 1 7824
= 7844 7624
spec 34 1 978
spec 33 51 7891
spec 7890 17 7892
+ 1 940
+ 5 943
= 7895 8
spec 4096 51 4097
refl 7894
law 7898
subst 7896 940 7824 7897 7899
= 4562 7850
spec 23 1 978
spec 22 17 7902
spec 7901 51 7903
subst 7888 7894 7889 7900 7904
subst 7888 7889 7881 7893 7905
s 42
= 1 7887
+ 42 0
s 7909
+ 630 0
s 7911
= 7912 192
add0 42
law 7914
refl 7910
law 7916
subst 7913 7909 42 7915 7917
addS 42 0
law 7919
subst 7888 7910 7907 7918 7920
refl 7886
law 7922
subst 7908 7886 7907 7921 7923
= 7883 192
refl 7882
law 7926
subst 7925 25 42 4098 7927
subst 7885 7907 7886 7924 7928
subst 7885 7886 7881 7906 7929
subst 7884 7882 7881 7930 7927
+ 7616 5
= 7932 1
+ 51 134
= 7934 215
refl 7833
law 7936
subst 7935 25 42 4098 7937
= 7617 7592
spec 7626 17 7627
spec 7939 1 7940
subst 7933 7833 7881 7938 7941
= 7877 13
= 227 1
= 943 1
= 7635 192
refl 7056
law 7947
subst 7946 3885 17 3887 7948
addS 17 0
law 7950
subst 7945 7056 167 7949 7951
refl 940
law 7953
subst 981 940 167 7952 7954
subst 7944 940 7824 7897 7955
refl 168
law 7957
subst 7943 167 7824 7956 7958
subst 7880 7832 7881 7942 7959
subst 7880 7881 7882 7931 7960
subst 7878 25 5 7879 7961
mp 169 7876 7962
intro 7963
mp 5697 978 7964
intro 7965
gen 7966
mp 106 978 7967
intro 7968
dne 7969
intro 7970
gen 7971
gen 7972
mp 175 7875 7973
intro 7974
spec 129 1 978
+ 112 5
= 7977 18
= 1781 112
= 1780 111
imp 7979 7980
= 4702 8
= 1459 5
imp 7982 7983
all 7984
spec 40 112 978
spec 7985 17 7986
spec 7981 5 7987
+ 1780 17
= 7989 1
+ 1 630
+ 132 5
= 1 7992
= 7992 1
+ 569 5
= 7995 1
+ 5 1137
spec 7852 1 7853
spec 32 111 7998
+ 17 1780
= 8000 25
refl 7850
law 8002
subst 8001 112 1137 7595 8003
+ 17 127
= 4571 8005
= 158 7849
all 8007
spec 23 5 978
spec 8008 111 8009
spec 8006 1 8010
subst 7996 7850 7997 8004 8011
subst 7996 7997 7991 7999 8012
= 7992 13
refl 158
law 8015
subst 8014 134 630 4387 8016
subst 7994 4562 7991 8013 8017
subst 7993 158 7991 8018 8016
+ 1137 5
+ 4442 17
= 8021 1
+ 1 134
+ 5 132
= 8024 8
refl 8023
law 8026
subst 8025 134 630 4387 8027
+ 4442 1
= 8029 1759
spec 22 111 7902
spec 8030 5 8031
subst 8022 8023 7991 8028 8032
= 7989 42
refl 7977
law 8035
subst 8034 112 1137 7595 8036
subst 7990 8020 7991 8033 8037
subst 7990 7991 158 8019 8038
subst 7990 158 18 978 8039
mp 7978 7988 8040
mp 113 7976 8041
intro 8042
mp 131 978 8043
intro 8044
gen 8045
mp 161 978 8046
intro 8047
dne 8048
intro 8049
gen 8050
gen 8051
gen 8052
mp 166 7975 8053
intro 8054
* 481 111
+ 8056 1
= 8057 145
imp 8058 83
all 8059
imp 8060 83
* 735 126
+ 8062 1
= 8063 8056
imp 8064 83
all 8065
imp 8066 83
* 5 111
+ 8068 421
+ 8056 8069
= 8070 145
spec 8065 8069 978
* 17 126
+ 8073 64
+ 8062 8074
= 8075 5002
= 1 4715
refl 4703
law 8078
subst 8077 4703 126 978 8079
subst 2674 126 4703 8080 5825
* 4715 5
+ 8073 8082
+ 8062 8083
* 4715 1
= 8084 8085
= 1 1780
refl 112
law 8088
subst 8087 112 17 978 8089
subst 265 17 112 8090 6381
= 8084 1
* 111 481
+ 8068 8093
+ 1742 8094
+ 64 8095
* 4703 112
* 4715 1780
= 1 8098
= 8098 1
* 4449 1137
+ 17 735
* 8102 4442
= 8103 1
+ 64 8068
+ 1742 8093
+ 8105 8106
* 5 17
+ 8108 8073
* 126 735
+ 1749 8110
+ 8109 8111
= 8112 1
+ 8068 8106
+ 64 8114
+ 8073 8111
+ 8108 8116
+ 8108 1
= 8117 8118
+ 8073 1754
+ 8073 1
+ 1749 8121
= 8120 8122
+ 8093 8
+ 8093 1
+ 5 8125
= 8124 8126
all 8127
spec 34 8068 978
spec 8128 1742 8129
spec 8123 8093 8130
refl 8115
law 8132
subst 8119 8114 8095 8131 8133
+ 8109 1
+ 8108 8121
= 8135 8136
* 17 111
+ 8138 5
+ 8139 1
+ 8138 8
= 8140 8141
all 8142
spec 23 64 978
spec 8143 8068 8144
spec 8137 8106 8145
subst 8113 8115 8096 8134 8146
* 5 1137
* 481 1137
+ 8148 8149
* 17 4442
* 735 4442
+ 8151 8152
= 8153 1
+ 8105 8149
+ 8109 8152
= 8156 8135
= 8152 1
+ 573 8056
+ 736 8062
= 8160 1
+ 1742 8056
+ 1749 8062
= 8163 1754
spec 1792 111 1793
refl 8162
law 8166
subst 8164 8056 8093 8165 8167
+ 1 8062
= 8160 8169
refl 8159
law 8171
subst 8170 573 1742 1794 8172
subst 8161 8162 8106 8168 8173
* 735 8
+ 736 738
= 8175 8176
spec 6848 1 6849
spec 8177 111 8178
subst 8158 8159 8106 8174 8179
refl 8155
law 8181
subst 8157 8149 8106 8180 8182
+ 1 8152
= 8153 8184
= 8151 1
+ 59 8068
+ 69 8073
+ 1 8073
= 8188 8189
= 70 4995
spec 66 5 978
spec 8191 1 8192
refl 8187
law 8194
subst 8190 59 64 8193 8195
* 111 8
+ 147 271
= 8197 8198
all 8199
spec 74 5 978
spec 8200 1 8201
spec 72 111 8202
subst 8186 8187 8105 8196 8203
refl 8150
law 8205
subst 8185 8148 8105 8204 8206
subst 8154 8155 8107 8183 8207
* 8102 1
+ 70 738
= 8209 8210
* 134 1
+ 271 59
= 8212 8213
all 8214
spec 80 5 978
spec 8215 481 8216
spec 8211 1137 8217
subst 8104 8150 8107 8208 8218
subst 8104 8107 8096 8147 8219
* 4449 112
* 8102 1780
= 8222 8209
refl 8221
law 8224
subst 8223 112 1137 7595 8225
* 1 1780
= 8098 8227
spec 4168 5 4169
refl 8097
law 8230
subst 8228 4703 4449 8229 8231
subst 8100 8221 8101 8226 8232
subst 8100 8101 8096 8220 8233
subst 8099 8097 8096 8234 8231
+ 1742 8068
+ 64 8236
+ 8093 8237
+ 1749 8073
+ 8108 8239
+ 8110 8240
= 8241 1
+ 8093 8236
+ 64 8243
+ 8110 8239
+ 8108 8245
= 8246 8118
= 8245 1
+ 8093 8068
+ 1742 8249
+ 8110 8073
+ 1749 8251
= 8252 1754
+ 8110 1
+ 1 8110
= 8254 8255
spec 15 8093 978
spec 8256 8068 8257
refl 8250
law 8259
subst 8253 8249 8094 8258 8260
+ 8110 1754
+ 1749 8254
= 8262 8263
* 481 1713
+ 8265 8
+ 8265 1
+ 5 8267
= 8266 8268
all 8269
spec 34 8093 978
spec 8270 1742 8271
spec 8264 8068 8272
subst 8248 8250 8095 8261 8273
refl 8244
law 8275
subst 8247 8243 8095 8274 8276
+ 8110 8118
+ 8108 8254
= 8278 8279
spec 8270 64 8271
spec 8280 8236 8281
subst 8242 8244 8096 8277 8282
* 4703 1
+ 8068 8284
+ 8093 8285
+ 8110 8083
= 8287 8254
= 8083 1
+ 64 1742
+ 8068 8290
+ 8108 1749
+ 8073 8292
= 8293 1
+ 8068 1742
+ 64 8295
+ 8073 1749
+ 8108 8297
= 8298 8118
= 8121 8189
spec 15 8068 978
spec 8300 1742 8301
refl 8296
law 8303
subst 8299 8295 8236 8302 8304
+ 8073 8118
= 8306 8136
spec 8128 64 8129
spec 8307 1742 8308
subst 8294 8296 8237 8305 8309
= 8083 8121
= 8082 1
* 4449 1
* 8102 5
= 8314 1
+ 59 573
+ 69 736
= 8317 1
+ 64 573
+ 8108 736
= 8320 8118
refl 8319
law 8322
subst 8321 573 1742 1794 8323
= 8317 1798
refl 8316
law 8326
subst 8325 59 64 8193 8327
subst 8318 8319 8290 8324 8328
spec 8211 1 8217
subst 8315 8316 8290 8329 8330
= 8082 64
refl 8284
law 8333
subst 8332 4703 4449 8229 8334
subst 8312 8313 8290 8331 8335
refl 8285
law 8337
subst 8311 8284 8290 8336 8338
subst 8289 8291 8237 8310 8339
refl 8286
law 8341
subst 8288 8285 8237 8340 8342
+ 1 8083
= 8084 8344
+ 8056 8285
refl 8346
law 8347
subst 8345 8056 8093 8165 8348
subst 8092 8286 8238 8343 8349
subst 8092 8238 8096 8283 8350
subst 8092 8096 8097 8235 8351
subst 8086 112 17 8091 8352
subst 8076 4703 126 8081 8353
mp 8071 8072 8354
intro 8355
mp 8067 978 8356
intro 8357
gen 8358
mp 115 978 8359
intro 8360
dne 8361
mp 8061 978 8362
intro 8363
gen 8364
mp 130 978 8365
intro 8366
dne 8367
intro 8368
intro 8369
gen 8370
gen 8371
gen 8372
gen 8373
mp 157 8055 8374
intro 8375
+ 1702 1
= 8377 132
imp 8378 83
all 8379
imp 8380 83
+ 1712 1
= 8382 1702
imp 8383 83
all 8384
imp 8385 83
+ 1702 8
= 8387 132
spec 8384 8 978
+ 1712 18
= 8390 1137
= 8390 4716
= 8390 1
+ 5 1894
+ 1 8394
+ 4703 112
+ 4715 1780
= 1 8397
= 8397 1
+ 4449 1137
+ 8102 4442
= 8401 1
+ 1 1894
+ 5 8403
spec 32 1894 7998
+ 481 1137
+ 5 8406
+ 735 4442
+ 17 8408
= 8409 25
= 8408 1
+ 1 1702
+ 5 1712
= 8413 8
spec 4168 111 4169
refl 8412
law 8416
subst 8414 1702 1894 8415 8417
+ 1713 8
+ 5 4297
= 8419 8420
all 8421
spec 34 481 978
spec 8422 1 8423
spec 4053 111 8424
subst 8411 8412 8403 8418 8425
refl 8407
law 8427
subst 8410 8406 8403 8426 8428
+ 8102 1
+ 17 4051
= 8430 8431
spec 8008 481 8009
spec 8432 1137 8433
subst 8402 8407 8404 8429 8434
subst 8402 8404 8395 8405 8435
+ 4449 112
+ 8102 1780
= 8438 8430
refl 8437
law 8440
subst 8439 112 1137 7595 8441
+ 1 1780
= 8397 8443
refl 8396
law 8445
subst 8444 4703 4449 8229 8446
subst 8399 8437 8400 8442 8447
subst 8399 8400 8395 8436 8448
subst 8398 8396 8395 8449 8446
+ 1894 13
+ 5049 1146
= 8452 1
+ 1 4449
+ 111 8454
+ 5 8102
+ 126 8456
= 8457 1
+ 111 4449
+ 1 8459
+ 126 8102
+ 5 8461
= 8462 8
+ 126 25
= 8464 8005
spec 7605 5 7606
spec 8465 481 8466
refl 8460
law 8468
subst 8463 8459 8394 8467 8469
spec 7605 1 7606
spec 1760 4449 8471
subst 8458 8460 8395 8470 8472
+ 481 13
+ 111 8474
+ 735 1146
+ 126 8476
= 8477 127
= 8476 1
+ 1 4703
+ 5 4715
= 8481 8
refl 8480
law 8483
subst 8482 4703 4449 8229 8484
spec 4053 5 8424
subst 8479 8480 8454 8485 8486
refl 8475
law 8488
subst 8478 8474 8454 8487 8489
+ 5049 1
+ 126 4051
= 8491 8492
= 6606 7602
all 8494
spec 23 111 978
spec 8495 481 8496
spec 8493 13 8497
subst 8453 8475 8455 8490 8498
subst 8453 8455 8395 8473 8499
+ 1894 8
+ 5049 18
= 8502 8491
refl 8501
law 8504
subst 8503 8 13 6562 8505
+ 1 18
= 8390 8507
refl 8387
law 8509
subst 8508 1702 1894 8415 8510
subst 8393 8501 8451 8506 8511
subst 8393 8451 8395 8500 8512
subst 8393 8395 8396 8450 8513
subst 8392 112 17 8091 8514
subst 8391 4703 126 8081 8515
mp 8388 8389 8516
intro 8517
mp 8386 978 8518
intro 8519
gen 8520
mp 115 978 8521
intro 8522
dne 8523
mp 8381 978 8524
intro 8525
gen 8526
mp 130 978 8527
intro 8528
dne 8529
intro 8530
intro 8531
gen 8532
gen 8533
gen 8534
gen 8535
mp 144 8376 8536
intro 8537
= 1758 17
spec 5255 8 978
+ 481 18
= 8541 1
= 8541 13
= 1 1459
refl 1780
law 8545
subst 8544 1780 111 978 8546
refl 111
law 8548
subst 2177 111 1780 8547 8549
+ 1 4442
+ 1459 5
= 1 8552
= 8552 1
+ 4583 5
= 8555 1
+ 5 1770
spec 32 126 7998
+ 17 4703
= 8559 25
spec 1862 1 1863
refl 1759
law 8562
subst 8560 127 1770 8561 8563
+ 17 1860
= 4584 8565
spec 8008 126 8009
spec 8566 1 8567
subst 8556 1759 8557 8564 8568
subst 8556 8557 8551 8558 8569
= 8552 13
spec 1862 5 1863
refl 1781
law 8573
subst 8571 1780 4442 8572 8574
subst 8554 8029 8551 8570 8575
subst 8553 1781 8551 8576 8574
+ 126 13
+ 481 1146
= 8579 1
+ 5 1459
= 8581 8
refl 8443
law 8583
subst 8582 1780 4442 8572 8584
spec 4054 1 4055
spec 7604 5 8586
subst 8580 8443 8551 8585 8587
= 8541 1860
refl 1758
law 8590
subst 8589 8 13 6562 8591
subst 8542 8578 8551 8588 8592
subst 8542 8551 1781 8577 8593
subst 8543 1780 111 8550 8594
subst 8542 112 17 8091 8595
mp 8539 8540 8596
intro 8597
mp 5257 978 8598
intro 8599
gen 8600
mp 115 978 8601
intro 8602
dne 8603
mp 4626 978 8604
intro 8605
gen 8606
mp 115 978 8607
intro 8608
dne 8609
intro 8610
intro 8611
gen 8612
gen 8613
gen 8614
mp 125 8538 8615
intro 8616
= 4911 1
spec 105 0 978
= 3885 1
subst 8620 5 1 978 4914
mp 8618 8619 8621
intro 8622
intro 8623
gen 8624
gen 8625
mp 110 8617 8626
intro 8627
= 1133 192
spec 99 51 978
= 1 6
subst 8631 192 215 7105 7780
subst 7093 215 192 8632 7089
mp 8629 8630 8633
intro 8634
gen 8635
mp 102 8628 8636
intro 8637
spec 94 1 978
mp 3 8639 5498
intro 8640
gen 8641
mp 97 8638 8642
intro 8643
= 2433 1
spec 89 0 978
mp 8645 8646 7097
intro 8647
gen 8648
mp 92 8644 8649
intro 8650
* 1 0
= 8652 0
spec 84 0 978
mul0 1
law 8655
mp 8653 8654 8656
intro 8657
gen 8658
mp 87 8651 8659
intro 8660
* 319 5
= 8662 1
* 1 18
* 5 319
= 8665 1
+ 4995 64
+ 8068 8108
= 8668 1
+ 70 64
+ 147 8108
= 8671 5131
spec 66 1 978
spec 65 5 8673
refl 8670
law 8675
subst 8672 64 59 8674 8676
+ 1 8108
= 8668 8678
spec 65 17 8673
refl 8667
law 8681
subst 8679 4995 70 8680 8682
subst 8669 8670 77 8677 8683
* 5 112
+ 8068 59
= 8685 8686
spec 74 1 978
spec 73 17 8688
spec 8687 5 8689
subst 8666 8667 77 8684 8690
* 319 1
* 1 319
= 8692 8693
spec 66 18 978
spec 8694 1 8695
subst 8663 8664 77 8691 8696
gen 8697
gen 8698
gen 8699
mp 81 8661 8700
intro 8701
* 17 7803
* 17 192
+ 69 8704
= 8703 8705
imp 72 8706
all 8707
* 5 2433
+ 59 3165
= 8709 8710
ind 72
* 17 4911
= 8713 1
= 69 1
+ 59 0
+ 69 0
= 8717 250
= 1 3169
refl 3165
law 8720
subst 8719 3165 0 3177 8721
refl 8716
law 8723
subst 8718 0 3165 8722 8724
= 1 8717
add0 59
law 8727
subst 8726 8716 59 8728 8724
subst 8715 8716 8710 8725 8729
= 8713 70
refl 8709
law 8732
subst 8731 2433 1 7097 8733
subst 8714 59 8710 8730 8734
mp 8711 8712 8735
* 111 7817
= 8737 1
* 17 9
s 18
* 111 8740
= 8741 1
+ 68 17
* 111 18
+ 8744 111
= 8745 1
+ 71 17
+ 448 147
+ 8748 111
= 8749 1
+ 70 17
+ 69 8751
+ 147 111
+ 448 8753
= 8754 449
* 111 6
= 1 8756
mulS 17 1
law 8758
refl 8704
law 8760
subst 8757 8704 8751 8759 8761
refl 8752
law 8763
subst 8755 8751 8704 8762 8764
+ 8748 1
+ 448 5131
= 8766 8767
+ 5543 1
+ 507 8
= 8769 8770
all 8771
spec 23 69 978
spec 8772 70 8773
spec 8768 17 8774
subst 8750 8752 8705 8765 8775
= 8745 1137
refl 8743
law 8778
subst 8777 68 71 978 8779
subst 8746 8747 8705 8776 8780
mulS 17 8
law 8782
subst 8742 8743 8705 8781 8783
= 8737 271
addS 5 1
law 8786
refl 8703
law 8788
subst 8785 7803 9 8787 8789
subst 8738 8739 8705 8784 8790
intro 8791
gen 8792
mp 8708 8736 8793
gen 8794
gen 8795
mp 75 8702 8796
intro 8797
* 5 192
* 192 5
= 8799 8800
imp 65 8801
all 8802
= 8652 48
ind 65
= 3165 1
= 1 682
refl 48
law 8808
subst 8807 48 0 3889 8809
subst 8806 0 48 8810 8656
mp 8804 8805 8811
* 17 6
= 8813 1
+ 59 5
+ 69 17
= 8816 1
+ 64 5
* 6 17
= 1 8819
spec 62 1 978
spec 61 5 8821
refl 8800
law 8823
subst 8820 8800 8818 8822 8824
= 8816 42
refl 8815
law 8827
subst 8826 59 64 978 8828
subst 8817 8818 8800 8825 8829
mulS 5 1
law 8831
subst 8814 8815 8800 8830 8832
intro 8833
gen 8834
mp 8803 8812 8835
gen 8836
mp 67 8798 8837
intro 8838
* 6 192
+ 8799 192
= 8840 8841
imp 61 8842
all 8843
+ 8652 0
= 7361 8845
ind 61
= 7365 1
= 1 3166
add0 8652
law 8850
refl 8845
law 8852
subst 8849 8845 8652 8851 8853
= 1 3165
refl 8652
law 8856
subst 8855 8652 0 8656 8857
subst 2499 8652 8845 8854 8858
subst 8848 0 8845 8859 7369
mp 8846 8847 8860
* 167 6
= 8862 1
+ 5714 167
= 8864 1
+ 60 6
+ 69 5
+ 8867 167
= 8868 1
+ 60 5
s 8870
+ 8867 17
s 8872
= 8873 1
+ 8815 1
s 8875
+ 8816 5
s 8877
= 8878 1
+ 8815 192
+ 8816 6
= 8881 7805
= 1 8813
refl 8799
law 8884
subst 8883 8799 8815 8832 8885
refl 8880
law 8887
subst 8882 8815 8799 8886 8888
= 1 8881
addS 8815 1
law 8891
subst 8890 8880 8876 8892 8888
subst 8879 8880 8841 8889 8893
= 8873 192
+ 8867 1
+ 250 5
= 8896 8897
+ 5496 1
+ 449 5
= 8899 8900
all 8901
spec 29 59 978
spec 8902 1 8903
spec 8898 5 8904
refl 8871
law 8906
subst 8895 8870 8875 8905 8907
subst 8874 8876 8841 8894 8908
addS 60 5
law 8910
subst 8869 8871 8841 8909 8911
= 8864 7809
subst 8913 58 60 978 7496
subst 8865 8866 8841 8912 8914
mulS 6 1
law 8916
subst 8863 7494 8841 8915 8917
intro 8918
gen 8919
mp 8844 8861 8920
gen 8921
mp 63 8839 8922
intro 8923
* 51 192
= 8925 192
imp 56 8926
all 8927
* 51 0
= 8929 0
ind 56
mul0 51
law 8932
mp 8930 8931 8933
* 51 6
= 8935 1
+ 55 51
+ 6911 51
= 8938 1
+ 55 0
s 8940
+ 6911 0
s 8942
= 8943 1
s 55
s 6911
= 8946 192
refl 8945
law 8948
subst 8947 55 1 978 8949
= 8943 192
add0 55
law 8952
refl 8941
law 8954
subst 8951 8940 55 8953 8955
subst 8944 8945 192 8950 8956
addS 55 0
law 8958
subst 8939 8941 192 8957 8959
mulS 51 1
law 8961
subst 8936 8937 192 8960 8962
intro 8963
gen 8964
mp 8928 8934 8965
mp 57 8924 8966
intro 8967
= 5223 1
+ 8652 1
+ 3165 5
= 8971 1
= 8971 13
refl 8970
law 8974
subst 8973 8652 0 8656 8975
subst 8972 2 1 5498 8976
mulS 1 0
law 8978
subst 8969 8970 1 8977 8979
gen 8980
mp 54 8968 8981
intro 8982
* 0 192
= 8984 0
imp 49 8985
all 8986
* 0 0
= 8988 0
ind 49
mul0 0
law 8991
mp 8989 8990 8992
* 0 6
= 8994 1
+ 48 0
+ 682 0
= 8997 1
add0 48
law 8999
subst 8998 48 0 978 9000
mulS 0 1
law 9002
subst 8995 8996 0 9001 9003
intro 9004
gen 9005
mp 8987 8993 9006
mp 50 8983 9007
intro 9008
= 112 25
imp 9010 3205
= 127 8
imp 9012 1229
all 9013
spec 40 17 978
spec 9014 5 9015
spec 9011 1 9016
= 630 1
spec 14 5 7088
subst 9018 13 8 9019 978
subst 4801 42 8 9020 4098
mp 36 9017 9021
intro 9022
gen 9023
gen 9024
gen 9025
mp 47 9009 9026
intro 9027
+ 17 192
= 9029 7803
imp 9030 37
imp 38 9031
all 9032
= 4911 2433
imp 9034 103
ind 38
subst 8620 2433 1 7097 978
subst 318 4911 1 9037 4917
intro 9038
mp 9035 9036 9039
= 7882 9
inj 25 8
law 9042
+ 111 6
= 9044 1
subst 9045 7803 9 8787 978
= 1 9044
addS 17 1
law 9048
refl 9029
law 9050
subst 9047 9029 7882 9049 9051
subst 7885 9029 9 9046 9052
mp 9041 9043 9053
mp 36 978 9054
intro 9055
intro 9056
gen 9057
mp 9033 9040 9058
gen 9059
gen 9060
mp 41 9028 9061
intro 9062
+ 111 18
= 9064 1
+ 319 5
= 9066 1
+ 1146 1
+ 17 112
= 620 9069
spec 8008 17 8009
spec 9070 1 9071
= 9066 13
refl 19
law 9074
subst 9073 18 1146 4543 9075
subst 9067 9068 31 9072 9076
= 1 9066
+ 319 1
+ 111 25
= 9079 9080
spec 1783 5 1784
spec 9081 1 9082
subst 9078 19 20 9083 9075
subst 9065 19 31 9077 9084
gen 9085
gen 9086
gen 9087
mp 35 9063 9088
intro 9089
+ 17 13
+ 134 17
= 1 9092
spec 1783 1 1784
spec 8007 5 9094
refl 26
law 9096
subst 9093 26 9091 9095 9097
= 9064 112
refl 20
law 9100
subst 9099 8 13 6562 9101
subst 9065 9091 26 9098 9102
subst 9067 20 26 9103 9083
gen 9104
gen 9105
gen 9106
mp 30 9090 9107
intro 9108
+ 18 192
+ 17 7803
= 9110 9111
imp 21 9112
all 9113
+ 8 0
+ 5 2433
= 9115 9116
ind 21
+ 18 0
= 9119 1
= 18 25
= 1 4911
refl 2433
law 9123
subst 9122 2433 1 7097 9124
subst 9121 1 2433 9125 1097
add0 8
law 9127
subst 9120 8 9116 9126 9128
mp 9117 9118 9129
+ 319 6
= 9131 1
s 19
s 9066
= 9134 1
s 20
s 9064
= 9137 1
+ 17 9
+ 111 8740
= 9140 112
= 1 7817
subst 9142 7803 9 8787 7859
refl 9139
law 9144
subst 9141 9 7803 9143 9145
= 1 9140
addS 17 8
law 9148
subst 9147 9139 9136 9149 9145
subst 9138 9139 9111 9146 9150
= 9134 192
refl 9133
law 9153
subst 9152 19 20 978 9154
subst 9135 9136 9111 9151 9155
addS 18 1
law 9157
subst 9132 9133 9111 9156 9158
intro 9159
gen 9160
mp 9114 9130 9161
gen 9162
gen 9163
mp 24 9109 9164
intro 9165
+ 192 5
= 7803 9167
imp 14 9168
all 9169
= 2433 2
ind 14
= 1 1131
refl 2
law 9174
subst 9173 2 1 5498 9175
subst 8618 1 2 9176 7097
mp 9171 9172 9177
= 8740 1
s 13
+ 6 17
= 1 9181
spec 11 1 978
spec 10 5 9183
refl 9167
law 9185
subst 9182 9167 9180 9184 9186
= 8740 192
refl 9
law 9189
subst 9188 8 13 978 9190
subst 9179 9180 9167 9187 9191
subst 7818 9 9167 9192 8787
intro 9193
gen 9194
mp 9170 9178 9195
gen 9196
mp 16 9166 9197
intro 9198
+ 6 192
s 7803
= 9200 9201
imp 10 9202
all 9203
+ 192 0
= 9205 7094
ind 10
+ 6 0
= 9208 1
subst 7758 1 2433 9125 7780
add0 192
law 9211
subst 9209 192 7094 9210 9212
mp 9206 9207 9213
+ 167 6
= 9215 1
s 7
s 7819
= 9218 1
s 9
s 8740
= 9221 192
refl 9220
law 9223
subst 9222 9 7803 9143 9224
= 9218 192
refl 9217
law 9227
subst 9226 7 9 978 9228
subst 9219 9220 9201 9225 9229
addS 6 1
law 9231
subst 9216 9217 9201 9230 9232
intro 9233
gen 9234
mp 9204 9214 9235
gen 9236
mp 12 9199 9237
intro 9238
+ 0 192
= 9240 192
imp 3 9241
all 9242
= 3172 0
ind 3
mp 9244 9245 3174
+ 0 6
= 9247 1
s 2
s 1131
= 9250 192
refl 9249
law 9252
subst 9251 2 1 978 9253
addS 0 1
law 9255
subst 9248 9249 192 9254 9256
intro 9257
gen 9258
mp 9243 9246 9259
mp 4 9239 9260"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))))))) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0)))) ∧ ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = (n0 + (Nat.succ 0))))))) → (n1 = (Nat.succ 0))))))) :=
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
