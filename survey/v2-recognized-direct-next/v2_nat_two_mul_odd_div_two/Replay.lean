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
= 4 5
imp 3 6
+ 1 4
= 8 2
bot
imp 9 10
all 11
imp 12 10
s 5
+ 14 4
= 15 2
imp 16 10
all 17
imp 18 10
* 2 4
+ 20 5
v n2
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 7 31
imp 32 10
= 4 1
imp 33 34
all 35
= 5 0
imp 3 37
* 2 22
+ 39 4
v n3
= 40 41
imp 42 10
imp 19 43
imp 44 10
imp 45 10
all 46
imp 47 10
imp 13 48
imp 49 10
imp 38 50
imp 51 10
= 8 41
imp 53 10
all 54
imp 55 10
= 8 22
imp 56 57
+ 41 4
= 59 1
imp 60 10
all 61
imp 62 10
= 4 0
imp 63 64
imp 65 10
imp 58 66
imp 67 10
* 2 5
= 69 4
imp 68 70
imp 52 71
all 72
all 73
imp 36 74
all 75"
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
imp 172 107
all 317
all 318
s 51
= 320 0
= 1 5
imp 321 322
= 215 320
imp 324 83
all 325
imp 326 83
= 7 320
imp 328 83
all 329
imp 330 83
* 320 1
+ 332 5
= 333 17
imp 334 83
all 335
imp 336 83
imp 337 83
imp 331 338
imp 339 83
imp 327 340
imp 341 83
imp 323 342
imp 343 83
= 1 51
imp 191 345
imp 344 346
all 347
all 348
+ 1 1
= 5 350
imp 351 83
all 352
imp 353 83
= 332 5
imp 355 83
all 356
imp 357 83
imp 354 358
imp 358 354
imp 360 83
imp 359 361
imp 362 83
all 363
= 8 0
imp 365 83
all 366
imp 367 83
imp 368 190
all 369
= 271 17
imp 371 83
all 372
imp 373 83
= 271 18
imp 375 83
all 376
imp 377 83
= 271 5
imp 379 83
all 380
imp 381 83
imp 378 382
imp 374 383
all 384
all 385
all 386
imp 378 374
imp 382 388
all 389
all 390
all 391
+ 17 147
+ 0 271
= 393 394
imp 395 83
all 396
imp 397 83
imp 398 83
all 399
imp 400 83
= 70 5
imp 402 83
all 403
imp 404 83
imp 401 405
all 406
all 407
* 126 5
+ 111 409
* 126 1
+ 17 411
= 410 412
imp 413 83
all 414
imp 415 83
imp 416 83
all 417
imp 418 83
+ 17 409
+ 111 411
= 420 421
imp 422 83
all 423
imp 424 83
imp 425 83
all 426
imp 427 83
imp 419 428
all 429
all 430
all 431
imp 264 289
= 7 126
imp 434 83
all 435
imp 436 83
* 111 17
+ 438 1
= 439 126
imp 440 83
imp 437 441
imp 442 83
imp 443 83
all 444
imp 445 83
imp 270 446
imp 447 83
imp 433 448
imp 449 83
imp 254 450
all 451
all 452
all 453
all 454
imp 289 190
imp 295 257
imp 457 83
imp 456 458
imp 459 83
imp 460 83
all 461
imp 462 83
all 463
all 464
imp 199 299
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 409 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 283 254
imp 450 525
imp 270 526
all 527
all 528
all 529
all 530
imp 283 251
imp 450 532
all 533
all 534
all 535
all 536
+ 126 271
= 393 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 311 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 405 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 405 401
all 593
all 594
+ 111 17
+ 596 411
= 410 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 382
imp 382 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 419 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 419 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 419 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 271
= 393 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 290
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 264 693
+ 271 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 283 103
imp 764 765
all 766
all 767
all 768
all 769
= 300 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 299 775
imp 776 83
imp 295 777
imp 778 83
imp 456 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 311 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 289 265
= 300 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 299 812
imp 813 83
imp 295 814
imp 815 83
imp 807 816
imp 817 83
imp 818 290
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 344 190
all 826
imp 354 827
imp 827 354
imp 829 83
imp 828 830
imp 831 83
all 832
imp 354 83
imp 344 345
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 320 5
+ 843 51
= 332 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 350
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 332 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
imp 321 190
+ 843 1
= 870 17
imp 871 83
imp 331 872
imp 873 83
imp 874 83
all 875
imp 876 83
imp 327 877
imp 878 83
imp 869 879
imp 880 83
= 858 5
imp 881 882
all 883
imp 862 884
all 885
imp 862 836
imp 836 862
imp 888 83
imp 887 889
imp 890 83
all 891
+ 51 843
= 893 215
* 320 17
+ 1 895
= 896 13
= 895 5
imp 897 898
* 320 111
+ 1 900
= 901 13
= 900 5
imp 902 903
all 904
hyp
spec 46 843 906
spec 905 1 907
spec 899 51 908
+ 51 895
= 910 1
+ 895 51
= 912 1
+ 51 5
= 1 914
imp 270 292
= 112 51
imp 917 83
all 918
imp 919 83
imp 920 190
imp 921 83
imp 916 922
mp 916 906 906
intro 924
intro 925
mp 923 906 926
intro 927
dne 928
+ 912 1
= 930 111
imp 931 83
all 932
imp 933 83
= 215 912
imp 935 83
all 936
imp 937 83
+ 900 51
= 215 939
imp 940 83
all 941
imp 942 83
+ 939 1
= 944 5
imp 945 83
all 946
imp 947 83
imp 948 219
imp 943 949
imp 107 219
imp 295 951
all 952
spec 124 51 906
spec 953 844 954
spec 950 17 955
= 893 844
spec 936 843 906
+ 5 5
+ 51 959
= 1 912
+ 959 51
+ 17 17
+ 963 51
= 964 1
+ 5 914
+ 17 215
+ 51 25
= 967 968
+ 111 8
+ 5 112
= 970 971
all 972
spec 34 5 906
spec 973 51 974
spec 969 5 975
+ 5 51
+ 5 977
+ 17 51
+ 17 979
= 980 25
= 25 42
spec 15 5 906
spec 982 51 983
refl 978
law 985
subst 981 977 914 984 986
+ 963 1
+ 17 25
= 988 989
= 158 970
all 991
spec 23 5 906
spec 992 5 993
spec 990 51 994
subst 965 978 966 987 995
subst 965 966 960 976 996
+ 1 51
= 912 998
= 895 1
+ 51 51
* 1001 5
* 1001 17
= 1003 1
* 51 5
+ 1005 1005
* 51 17
+ 1007 1007
= 1008 1
+ 5 1005
+ 17 1007
= 1011 25
spec 56 5 906
refl 1010
law 1014
subst 1012 1005 5 1013 1015
+ 1 1007
= 1008 1017
refl 1006
law 1019
subst 1018 1005 5 1013 1020
subst 1009 1010 959 1016 1021
* 1001 1
+ 55 55
= 1023 1024
* 914 1
+ 55 59
= 1026 1027
all 1028
spec 80 51 906
spec 1029 51 1030
spec 1025 5 1031
subst 1004 1006 959 1022 1032
* 1 17
= 895 1034
= 1 1001
= 1001 1
+ 51 0
s 1038
= 1039 192
add0 51
law 1041
refl 1039
law 1043
subst 1040 1038 51 1042 1044
addS 51 0
law 1046
subst 1037 1039 320 1045 1047
refl 1001
law 1049
subst 1036 1001 320 1048 1050
refl 843
law 1052
subst 1035 320 1001 1051 1053
subst 1000 1002 959 1033 1054
refl 844
law 1056
subst 999 843 959 1055 1057
subst 913 962 960 997 1058
subst 961 844 960 1059 1057
= 910 215
refl 893
law 1062
subst 1061 843 959 1055 1063
subst 911 960 844 1060 1064
mp 957 958 1065
intro 1066
mp 938 956 1067
= 844 17
imp 913 948
spec 109 844 906
spec 1070 17 1071
imp 321 289
+ 895 1
= 1074 111
imp 1075 83
imp 331 1076
imp 1077 83
imp 1078 83
all 1079
imp 1080 83
imp 327 1081
imp 1082 83
imp 1073 1083
imp 1084 83
= 870 126
imp 1086 83
imp 331 1087
imp 1088 83
imp 1089 83
all 1090
imp 1091 83
imp 327 1092
imp 1093 83
imp 869 1094
imp 1095 83
= 858 111
imp 1096 1097
= 111 858
imp 1099 83
all 1100
imp 1101 83
spec 885 17 906
imp 321 265
= 333 126
imp 1105 83
all 1106
imp 1107 83
imp 1108 83
imp 331 1109
imp 1110 83
imp 327 1111
imp 1112 83
imp 1104 1113
imp 1114 83
imp 1115 345
all 1116
imp 1102 1117
imp 1117 1102
imp 1119 83
imp 1118 1120
spec 891 17 906
mp 1119 906 906
intro 1123
intro 1124
mp 1121 1122 1125
intro 1126
dne 1127
mp 1117 1128 906
mp 1102 1103 1129
spec 1098 5 1130
mp 1085 1131 906
mp 1069 1072 1132
mp 934 1068 1133
mp 270 929 1134
refl 215
law 1136
subst 915 215 17 1135 1137
subst 913 17 215 1138 1132
subst 911 844 215 1139 1065
mp 894 909 1140
intro 1141
intro 1142
gen 1143
gen 1144
intro 1145
gen 1146
intro 1147
spec 841 1 906
mp 837 906 906
intro 1150
intro 1151
mp 840 1149 1152
intro 1153
dne 1154
spec 867 1 906
mp 864 906 906
intro 1157
intro 1158
mp 866 1156 1159
intro 1160
dne 1161
mp 862 1162 906
mp 834 1155 1163
intro 1164
mp 887 906 1165
mp 863 906 906
intro 1167
intro 1168
mp 866 1156 1169
intro 1170
dne 1171
mp 838 906 906
intro 1173
intro 1174
mp 840 1149 1175
intro 1176
dne 1177
mp 836 1178 906
mp 834 1172 1179
intro 1180
mp 888 1166 1181
intro 1182
gen 1183
mp 892 1148 1184
intro 1185
= 844 1
imp 321 290
= 333 111
imp 1189 83
all 1190
imp 1191 83
imp 1192 83
imp 331 1193
imp 1194 83
imp 327 1195
imp 1196 83
imp 1188 1197
imp 1198 83
imp 1199 83
all 1200
imp 818 83
all 1202
imp 1203 83
spec 315 5 906
spec 1204 320 1205
imp 321 264
+ 900 1
= 1208 126
imp 1209 83
imp 331 1210
imp 1211 83
imp 1212 83
all 1213
imp 1214 83
imp 327 1215
imp 1216 83
imp 1207 1217
imp 1218 83
imp 1115 1075
imp 1219 1220
= 1074 471
imp 1222 83
imp 331 1223
imp 1224 83
imp 1225 83
all 1226
imp 1227 83
imp 327 1228
imp 1229 83
imp 1073 1230
imp 1231 83
= 1 126
imp 321 1233
= 333 471
imp 1235 83
all 1236
imp 1237 83
imp 1238 83
imp 331 1239
imp 1240 83
imp 327 1241
imp 1242 83
imp 1234 1243
imp 1244 83
imp 1245 1086
imp 1232 1246
all 1247
= 439 728
imp 1249 83
imp 437 1250
imp 1251 83
imp 1252 83
all 1253
imp 1254 83
imp 270 1255
imp 1256 83
imp 433 1257
imp 1258 83
= 1 471
imp 264 1260
= 272 728
imp 1262 83
all 1263
imp 1264 83
imp 1265 83
imp 249 1266
imp 1267 83
imp 270 1268
imp 1269 83
imp 1261 1270
imp 1271 83
= 250 471
imp 1272 1273
imp 1259 1274
all 1275
all 1276
spec 536 17 906
spec 1277 320 1278
spec 1248 5 1279
spec 1221 1 1280
mp 1085 1281 906
mp 1199 1282 906
= 912 1074
= 111 350
imp 1285 83
all 1286
imp 1287 83
imp 1288 83
imp 1289 1117
imp 1117 1289
imp 1291 83
imp 1290 1292
spec 841 17 906
mp 1290 906 906
intro 1295
intro 1296
mp 1293 1294 1297
intro 1298
dne 1299
imp 1289 1102
imp 1102 1289
imp 1302 83
imp 1301 1303
spec 867 17 906
mp 1302 906 906
intro 1306
intro 1307
mp 1304 1305 1308
intro 1309
dne 1310
mp 1102 1311 906
mp 1289 1300 1312
spec 1116 1 1313
mp 1199 1314 906
refl 1
law 1316
subst 322 1 51 1315 1317
subst 1284 51 1 1318 1057
subst 913 870 17 1283 1319
mp 1069 906 1320
intro 1321
gen 1322
mp 1201 1206 1323
intro 1324
dne 1325
refl 858
law 1327
subst 1187 858 5 1326 1328
intro 1329
gen 1330
intro 1331
gen 1332
mp 886 1186 1333
intro 1334
imp 881 83
all 1336
spec 464 1 906
spec 463 320 1338
= 17 858
imp 1340 83
all 1341
imp 1342 83
= 17 844
spec 1100 5 906
mp 1289 1300 906
spec 1116 1 1346
mp 1199 1347 906
subst 322 1 51 1348 1317
subst 1284 51 1 1349 1057
subst 913 870 17 1283 1350
subst 961 844 17 1351 1057
mp 1344 1345 1352
intro 1353
mp 1102 906 1354
intro 1355
gen 1356
mp 1201 1206 1357
intro 1358
dne 1359
mp 1343 906 1360
intro 1361
gen 1362
mp 1337 1339 1363
intro 1364
dne 1365
intro 1366
mp 863 906 1367
= 17 350
imp 1369 83
all 1370
imp 1371 83
imp 1372 83
refl 5
law 1374
subst 290 5 858 906 1375
spec 856 1 906
subst 834 858 5 1376 1377
mp 1373 906 1378
intro 1379
gen 1380
mp 861 906 1381
intro 1382
dne 1383
intro 1384
mp 864 1368 1385
intro 1386
gen 1387
mp 868 1335 1388
intro 1389
spec 850 1 906
imp 855 849
imp 849 855
imp 1393 83
imp 1392 1394
spec 363 858 906
mp 1392 906 906
intro 1397
intro 1398
mp 1395 1396 1399
intro 1400
dne 1401
mp 855 1402 906
mp 849 1391 1403
intro 1404
gen 1405
mp 857 1390 1406
intro 1407
= 332 912
imp 1409 83
spec 847 5 906
spec 1410 1 1411
mp 845 1412 906
mp 83 906 1413
intro 1414
gen 1415
mp 847 906 1416
intro 1417
dne 1418
intro 1419
gen 1420
mp 851 1408 1421
intro 1422
imp 203 83
s 912
+ 1425 1
= 1426 912
imp 1427 83
all 1428
imp 1429 83
spec 180 844 906
= 930 912
imp 1432 83
all 1433
imp 1434 83
s 939
+ 1436 1
= 1437 939
imp 1438 83
all 1439
imp 1440 83
= 1437 5
imp 1442 83
all 1443
imp 1444 83
imp 948 1445
imp 1441 1446
* 320 126
+ 1448 51
s 1449
+ 1450 1
= 1451 17
imp 1452 83
all 1453
imp 1454 83
= 1451 5
imp 1456 83
all 1457
imp 1458 83
imp 107 1459
imp 1455 1460
all 1461
s 844
spec 124 1463 906
spec 1462 844 1464
spec 1447 844 1465
* 320 167
+ 1467 1
= 1468 912
imp 1469 83
all 1470
imp 1471 83
= 1426 1467
imp 1473 83
all 1474
imp 1475 83
* 320 227
= 1437 1477
imp 1478 83
all 1479
imp 1480 83
+ 1477 1
= 1482 5
imp 1483 83
all 1484
imp 1485 83
imp 1486 1445
imp 1481 1487
* 320 6
spec 1462 1489 1464
spec 1488 844 1490
= 1463 1489
= 1425 1
imp 1493 1445
spec 109 1463 906
spec 1494 1489 1495
+ 51 960
= 1 1467
= 1467 1
* 1001 914
+ 51 17
* 1001 1501
= 1502 1
+ 914 914
+ 1501 1501
= 1505 1
+ 51 966
+ 17 1501
+ 51 1508
= 1509 215
refl 1507
law 1511
subst 1510 966 960 976 1512
+ 1501 1
= 1514 968
+ 914 1
+ 51 8
= 1516 1517
all 1518
spec 23 51 906
spec 1519 5 1520
spec 1515 914 1521
subst 1506 1507 1497 1513 1522
* 51 914
+ 1524 1524
* 51 1501
+ 1526 1526
= 1527 1
+ 914 1524
+ 1501 1526
= 1530 1514
= 1526 1
* 51 51
+ 1533 1005
+ 1533 1007
= 1535 1
+ 51 1005
+ 51 1007
= 1538 215
refl 1537
law 1540
subst 1539 1005 5 1013 1541
= 1535 1017
spec 56 51 906
refl 1534
law 1545
subst 1543 1533 51 1544 1546
subst 1536 1537 914 1542 1547
* 51 215
+ 1533 55
= 1549 1550
* 51 8
+ 1005 55
= 1552 1553
all 1554
spec 74 51 906
spec 1555 51 1556
spec 1551 5 1557
subst 1532 1534 914 1548 1558
refl 1529
law 1560
subst 1531 1524 914 1559 1561
+ 1 1526
= 1527 1563
refl 1525
law 1565
subst 1564 1524 914 1559 1566
subst 1528 1529 1504 1562 1567
spec 1025 914 1031
subst 1503 1525 1504 1568 1569
subst 1503 1504 1497 1523 1570
* 1001 6
* 1001 167
= 1573 1023
= 167 1
= 1 979
= 979 1
+ 5 0
s 1578
+ 17 0
s 1580
= 1581 192
add0 5
law 1583
refl 1579
law 1585
subst 1582 1578 5 1584 1586
addS 5 0
law 1588
subst 1577 1579 6 1587 1589
refl 977
law 1591
subst 1576 977 6 1590 1592
subst 1575 977 914 984 1593
refl 1572
law 1595
subst 1574 6 914 1594 1596
* 1 167
= 1467 1598
refl 1489
law 1600
subst 1599 320 1001 1051 1601
subst 1499 1572 1500 1597 1602
subst 1499 1500 1497 1571 1603
subst 1498 1489 1497 1604 1601
+ 960 51
+ 51 963
+ 1607 51
= 1608 1
+ 51 962
+ 51 964
= 1611 215
refl 1610
law 1613
subst 1612 962 960 997 1614
+ 1607 1
+ 51 988
= 1616 1617
spec 1519 959 1520
spec 1618 51 1619
subst 1609 1610 1497 1615 1620
s 960
= 1 1608
+ 960 0
s 1624
+ 1607 0
s 1626
= 1627 192
add0 960
law 1629
refl 1625
law 1631
subst 1628 1624 960 1630 1632
addS 960 0
law 1634
subst 1609 1625 1622 1633 1635
refl 1606
law 1637
subst 1623 1606 1622 1636 1638
= 1425 192
refl 1463
law 1641
subst 1640 844 960 1059 1642
subst 1493 1622 1606 1639 1643
subst 1493 1606 1497 1621 1644
subst 1493 1497 1489 1605 1645
mp 1492 1496 1646
mp 1476 1491 1647
= 870 912
imp 1649 83
all 1650
imp 1651 83
= 1468 843
imp 1653 83
all 1654
imp 1655 83
= 1482 895
imp 1657 83
all 1658
imp 1659 83
= 1074 5
imp 1661 83
all 1662
imp 1663 83
imp 1664 1486
imp 1660 1665
* 320 469
+ 1667 1
= 1668 17
imp 1669 83
all 1670
imp 1671 83
= 1668 5
imp 1673 83
all 1674
imp 1675 83
imp 107 1676
imp 1672 1677
all 1678
spec 124 1489 906
spec 1679 332 1680
spec 1666 844 1681
+ 320 1
= 1683 320
imp 1684 83
all 1685
imp 1686 83
= 492 5
imp 1688 83
all 1689
imp 1690 83
= 1482 843
imp 1692 83
all 1693
imp 1694 83
imp 1691 1695
imp 1687 1696
= 1074 843
imp 1698 83
all 1699
imp 1700 83
imp 107 1701
imp 1687 1702
all 1703
= 1683 111
imp 1705 83
all 1706
imp 1707 83
= 1074 147
imp 1709 83
all 1710
imp 1711 83
imp 107 1712
imp 1708 1713
all 1714
all 1715
spec 156 320 906
spec 1716 320 1717
spec 1704 6 1718
spec 1697 1 1719
spec 91 320 906
mp 1687 1720 1721
spec 467 1 906
spec 466 5 1723
mp 1424 1724 906
mp 185 1722 1725
mp 1656 1682 1726
= 843 1
imp 1728 1664
spec 109 332 906
spec 1729 844 1730
mp 845 1731 906
mp 1652 1727 1732
mp 1472 1648 1733
mp 1430 1466 1734
spec 91 844 906
mp 1435 1735 1736
mp 1430 1431 1737
mp 83 906 1738
intro 1739
s 895
+ 1741 1
= 1742 895
imp 1743 83
all 1744
imp 1745 83
spec 180 843 906
= 1074 895
imp 1748 83
all 1749
imp 1750 83
s 900
+ 1752 1
= 1753 900
imp 1754 83
all 1755
imp 1756 83
= 1208 5
imp 1758 83
all 1759
imp 1760 83
= 1753 5
imp 1762 83
all 1763
imp 1764 83
imp 1761 1765
imp 1757 1766
s 1448
+ 1768 1
= 1769 17
imp 1770 83
all 1771
imp 1772 83
= 1769 5
imp 1774 83
all 1775
imp 1776 83
imp 107 1777
imp 1773 1778
all 1779
s 843
spec 124 1781 906
spec 1780 843 1782
spec 1767 843 1783
= 870 895
imp 1785 83
all 1786
imp 1787 83
= 1742 843
imp 1789 83
all 1790
imp 1791 83
= 1753 895
imp 1793 83
all 1794
imp 1795 83
imp 1664 1765
imp 1796 1797
spec 1780 332 1782
spec 1798 843 1799
= 1781 332
= 1741 1
imp 1802 1765
spec 109 1781 906
spec 1803 332 1804
= 1 843
refl 332
law 1807
subst 1806 332 844 906 1808
s 959
= 1 964
+ 959 0
s 1812
+ 963 0
s 1814
= 1815 192
add0 959
law 1817
refl 1813
law 1819
subst 1816 1812 959 1818 1820
addS 959 0
law 1822
subst 965 1813 1810 1821 1823
refl 962
law 1825
subst 1811 962 1810 1824 1826
= 1741 192
refl 1781
law 1829
subst 1828 843 959 1055 1830
subst 1802 1810 962 1827 1831
subst 1802 962 960 997 1832
subst 1802 960 844 1060 1833
subst 1802 844 332 1809 1834
mp 1801 1805 1835
mp 1792 1800 1836
spec 1704 1 1718
spec 1703 5 1838
mp 1687 1839 1721
mp 203 1840 906
mp 1788 1837 1841
mp 1746 1784 1842
spec 91 843 906
mp 1751 1843 1844
mp 1746 1747 1845
mp 83 906 1846
intro 1847
mp 1424 1740 1848
intro 1849
dne 1850
intro 1851
gen 1852
gen 1853
mp 848 1423 1854
intro 1855
imp 1199 346
spec 348 5 906
spec 1857 1 1858
mp 344 1859 906
= 332 17
imp 1861 83
all 1862
imp 1863 83
imp 1372 1864
imp 1864 1372
imp 1866 83
imp 1865 1867
spec 363 5 906
mp 1866 906 906
intro 1870
intro 1871
mp 1868 1869 1872
intro 1873
dne 1874
imp 190 1864
imp 1864 190
imp 1877 83
imp 1876 1878
= 332 111
imp 1880 83
all 1881
imp 1882 83
imp 190 1883
imp 1883 190
imp 1885 83
imp 1884 1886
imp 1887 83
imp 1199 1888
= 70 126
imp 1890 83
all 1891
imp 1892 83
imp 190 1893
imp 1893 190
imp 1895 83
imp 1894 1896
imp 1897 83
imp 818 1898
all 1899
spec 796 5 906
spec 1900 320 1901
spec 1889 1 1902
mp 344 1903 906
mp 1876 906 906
intro 1905
intro 1906
mp 1879 1904 1907
intro 1908
dne 1909
mp 190 1910 906
mp 1864 1875 1911
mp 1372 906 1912
intro 1913
mp 191 1860 1914
intro 1915
gen 1916
intro 1917
mp 837 906 1918
imp 344 83
all 1920
spec 315 1 906
spec 314 320 1922
= 0 51
= 215 51
imp 1925 83
all 1926
imp 1927 83
= 0 1
imp 1929 83
imp 219 1930
spec 188 0 906
spec 1931 51 1932
spec 225 0 906
mp 1928 1933 1934
imp 1199 345
spec 1936 1 906
mp 344 1937 906
imp 1199 190
all 1939
imp 1372 1940
imp 1940 1372
imp 1942 83
imp 1941 1943
spec 832 5 906
mp 1941 906 906
intro 1946
intro 1947
mp 1944 1945 1948
intro 1949
dne 1950
mp 1372 1951 906
spec 1939 1 1952
mp 344 1953 906
subst 322 1 0 1954 1317
subst 1929 1 51 1938 1955
mp 1924 1935 1956
mp 83 906 1957
intro 1958
gen 1959
mp 1921 1923 1960
intro 1961
dne 1962
intro 1963
intro 1964
mp 838 1919 1965
intro 1966
gen 1967
mp 842 1856 1968
intro 1969
+ 17 843
+ 0 332
= 1971 1972
imp 1973 83
all 1974
imp 1975 83
imp 1976 83
all 1977
imp 1978 83
+ 111 69
+ 0 70
= 1980 1981
imp 1982 83
all 1983
imp 1984 83
imp 1985 83
all 1986
imp 1987 83
imp 311 190
all 1989
imp 219 1990
imp 1988 1991
spec 824 1 906
spec 823 0 1993
spec 1992 320 1994
imp 358 1979
spec 594 320 906
spec 1996 1 1997
spec 363 1 906
mp 359 906 906
intro 2000
intro 2001
mp 362 1999 2002
intro 2003
dne 2004
mp 354 2005 906
mp 358 1998 2006
mp 1979 1995 2007
= 1001 320
spec 325 51 906
= 1 320
refl 320
law 2012
subst 2011 320 1001 1051 2013
mp 2009 2010 2014
intro 2015
mp 327 2008 2016
intro 2017
mp 828 906 2018
mp 360 906 906
intro 2020
intro 2021
mp 362 1999 2022
intro 2023
dne 2024
imp 1979 358
spec 407 320 906
spec 2026 1 2027
+ 111 843
= 2029 1972
imp 2030 83
all 2031
imp 2032 83
imp 2033 83
all 2034
imp 2035 83
+ 126 843
+ 17 332
= 2037 2038
imp 2039 83
all 2040
imp 2041 83
imp 2042 83
all 2043
imp 2044 83
spec 1939 1 906
mp 344 2046 906
+ 111 332
= 1971 2048
imp 2049 83
all 2050
imp 2051 83
imp 2052 83
all 2053
imp 2054 83
= 2029 2038
imp 2056 83
all 2057
imp 2058 83
imp 2059 83
all 2060
imp 2061 83
imp 2062 2055
all 2063
spec 431 320 906
spec 2064 1 2065
spec 2063 5 2066
+ 126 332
= 1971 2068
imp 2069 83
all 2070
imp 2071 83
imp 2072 83
all 2073
imp 2074 83
imp 1199 2075
+ 471 271
= 393 2077
imp 2078 83
all 2079
imp 2080 83
imp 2081 83
all 2082
imp 2083 83
imp 818 2084
all 2085
spec 548 5 906
spec 2086 320 2087
spec 2076 1 2088
mp 344 2089 906
mp 2055 2067 2090
subst 2045 1 0 2047 2091
mp 2036 906 2092
intro 2093
gen 2094
mp 1921 1923 2095
intro 2096
dne 2097
mp 1979 2028 2098
mp 358 2025 2099
intro 2100
mp 829 2019 2101
intro 2102
gen 2103
mp 833 1970 2104
intro 2105
= 492 17
imp 2107 83
all 2108
imp 2109 83
= 168 126
imp 2111 83
all 2112
imp 2113 83
imp 437 103
imp 2114 2115
imp 651 2116
all 2117
spec 641 5 906
spec 2118 1 2119
spec 639 17 2120
+ 471 147
= 2122 538
imp 2123 83
all 2124
imp 2125 83
imp 2126 83
all 2127
imp 2128 83
+ 728 411
= 410 2130
imp 2131 83
all 2132
imp 2133 83
imp 2134 83
all 2135
imp 2136 83
+ 728 409
= 2138 412
imp 2139 83
all 2140
imp 2141 83
imp 2142 83
all 2143
imp 2144 83
imp 2145 419
imp 2137 2146
+ 126 729
+ 111 731
= 2148 2149
imp 2150 83
all 2151
imp 2152 83
imp 2153 83
all 2154
imp 2155 83
+ 111 729
+ 17 731
= 2157 2158
imp 2159 83
all 2160
imp 2161 83
imp 2162 83
all 2163
imp 2164 83
= 2148 2158
imp 2166 83
all 2167
imp 2168 83
imp 2169 83
all 2170
imp 2171 83
imp 2165 2172
imp 2156 2173
all 2174
all 2175
spec 663 5 906
spec 2176 1 2177
spec 661 111 2178
spec 2147 17 2179
imp 264 1233
= 272 471
imp 2182 83
all 2183
imp 2184 83
imp 2185 83
imp 249 2186
imp 2187 83
imp 270 2188
imp 2189 83
imp 2181 2190
imp 2191 83
= 420 2130
imp 2193 83
all 2194
imp 2195 83
imp 2196 83
all 2197
imp 2198 83
imp 2192 2199
imp 289 1260
= 300 728
imp 2202 83
all 2203
imp 2204 83
imp 2205 83
imp 299 2206
imp 2207 83
imp 295 2208
imp 2209 83
imp 2201 2210
imp 2211 83
v n7
+ 2213 271
= 393 2214
imp 2215 83
all 2216
imp 2217 83
imp 2218 83
all 2219
imp 2220 83
imp 2212 2221
all 2222
spec 548 111 906
spec 2223 5 2224
spec 2200 1 2225
mp 818 2226 906
mp 2084 2180 2227
mp 2129 2228 906
mp 545 2121 2229
mp 815 906 906
intro 2231
intro 2232
mp 817 906 2233
intro 2234
dne 2235
= 215 227
imp 2237 83
all 2238
imp 2239 83
= 215 469
imp 2241 83
all 2242
imp 2243 83
= 470 5
imp 2245 83
all 2246
imp 2247 83
imp 2248 219
imp 2244 2249
spec 953 167 954
spec 2250 5 2251
= 2 111
imp 2253 83
all 2254
imp 2255 83
imp 96 225
spec 174 0 906
spec 2257 17 2258
spec 96 17 906
mp 2256 2259 2260
mp 2240 2252 2261
mp 2110 2262 906
mp 295 2236 2263
mp 299 906 906
intro 2265
intro 2266
mp 813 2264 2267
intro 2268
dne 2269
mp 299 2230 2270
mp 2110 2271 906
intro 2272
gen 2273
intro 2274
intro 2275
gen 2276
gen 2277
gen 2278
mp 825 2106 2279
intro 2280
+ 126 147
= 2282 394
imp 2283 83
all 2284
imp 2285 83
imp 2286 83
all 2287
imp 2288 83
+ 0 411
= 420 2290
imp 2291 83
all 2292
imp 2293 83
imp 2294 83
all 2295
imp 2296 83
imp 2297 382
spec 407 5 906
spec 2298 17 2299
+ 471 409
= 2301 412
imp 2302 83
all 2303
imp 2304 83
imp 2305 83
all 2306
imp 2307 83
+ 17 562
= 2309 575
imp 2310 83
all 2311
imp 2312 83
imp 2313 83
all 2314
imp 2315 83
imp 651 2316
all 2317
spec 431 5 906
spec 2318 1 2319
spec 429 17 2320
+ 471 411
= 420 2322
imp 2323 83
all 2324
imp 2325 83
imp 2326 83
all 2327
imp 2328 83
imp 283 2329
imp 289 1233
= 300 471
imp 2332 83
all 2333
imp 2334 83
imp 2335 83
imp 299 2336
imp 2337 83
imp 295 2338
imp 2339 83
imp 2331 2340
imp 2341 83
+ 728 271
= 393 2343
imp 2344 83
all 2345
imp 2346 83
imp 2347 83
all 2348
imp 2349 83
imp 2342 2350
all 2351
spec 548 17 906
spec 2352 5 2353
spec 2330 1 2354
mp 311 2355 906
mp 545 2321 2356
subst 2308 1 0 906 2357
mp 2289 2300 2358
intro 2359
mp 789 906 2360
imp 264 190
= 272 0
imp 2363 83
all 2364
imp 2365 83
imp 2366 83
imp 249 2367
imp 2368 83
imp 270 2369
imp 2370 83
imp 2362 2371
imp 2372 83
imp 2373 83
all 2374
imp 781 83
all 2376
imp 2377 83
spec 315 0 906
spec 2378 5 2379
= 111 0
imp 2381 190
= 215 126
imp 2383 83
all 2384
imp 2385 83
+ 411 5
= 2387 0
imp 2388 83
all 2389
imp 2390 83
imp 2391 83
imp 437 2392
imp 2393 83
imp 2386 2394
imp 2395 83
imp 2382 2396
imp 2397 83
imp 2398 190
spec 783 17 906
spec 2399 1 2400
mp 2373 2401 906
= 2301 2290
imp 2403 83
all 2404
imp 2405 83
imp 2406 83
all 2407
imp 2408 83
imp 2409 103
imp 103 2409
imp 2411 83
imp 2410 2412
= 17 126
imp 2381 2414
= 492 126
imp 2416 83
all 2417
imp 2418 83
+ 411 111
= 2420 471
imp 2421 83
all 2422
imp 2423 83
imp 2424 83
imp 2419 2425
imp 2426 83
imp 2386 2427
imp 2428 83
imp 2415 2429
imp 2430 83
+ 728 562
+ 0 565
= 2432 2433
imp 2434 83
all 2435
imp 2436 83
imp 2437 83
all 2438
imp 2439 83
imp 2440 513
imp 513 2440
imp 2442 83
imp 2441 2443
imp 2444 83
imp 2398 2445
imp 2431 2446
= 5 471
imp 692 2448
= 703 728
imp 2450 83
all 2451
imp 2452 83
imp 2453 83
imp 702 2454
imp 2455 83
imp 698 2456
imp 2457 83
imp 2449 2458
imp 2459 83
imp 692 190
= 716 0
imp 2462 83
all 2463
imp 2464 83
imp 2465 83
imp 506 2466
imp 2467 83
imp 698 2468
imp 2469 83
imp 2461 2470
imp 2471 83
+ 2213 729
+ 0 731
= 2473 2474
imp 2475 83
all 2476
imp 2477 83
imp 2478 83
all 2479
imp 2480 83
imp 2481 103
imp 103 2481
imp 2483 83
imp 2482 2484
imp 2485 83
imp 2472 2486
imp 2460 2487
all 2488
= 471 0
= 5 728
imp 2490 2491
= 215 728
imp 2493 83
all 2494
imp 2495 83
= 168 728
imp 2497 83
all 2498
imp 2499 83
+ 731 17
= 2501 2213
imp 2502 83
all 2503
imp 2504 83
imp 2505 83
imp 2500 2506
imp 2507 83
imp 2496 2508
imp 2509 83
imp 2492 2510
imp 2511 83
imp 2490 290
= 7 728
imp 2514 83
all 2515
imp 2516 83
+ 731 5
= 2518 111
imp 2519 83
all 2520
imp 2521 83
imp 2522 83
imp 2517 2523
imp 2524 83
imp 2496 2525
imp 2526 83
imp 2513 2527
imp 2528 83
v n8
* 2213 5
+ 2530 2531
* 2213 1
+ 126 2533
= 2532 2534
imp 2535 83
all 2536
imp 2537 83
imp 2538 83
all 2539
imp 2540 83
imp 2541 103
imp 103 2541
imp 2543 83
imp 2542 2544
imp 2545 83
imp 2529 2546
imp 2512 2547
all 2548
all 2549
= 728 0
imp 2551 693
= 215 2213
imp 2553 83
all 2554
imp 2555 83
= 168 2213
imp 2557 83
all 2558
imp 2559 83
+ 2533 17
= 2561 126
imp 2562 83
all 2563
imp 2564 83
imp 2565 83
imp 2560 2566
imp 2567 83
imp 2556 2568
imp 2569 83
imp 2552 2570
imp 2571 83
imp 2551 290
= 7 2213
imp 2574 83
all 2575
imp 2576 83
+ 2533 5
= 2578 111
imp 2579 83
all 2580
imp 2581 83
imp 2582 83
imp 2577 2583
imp 2584 83
imp 2556 2585
imp 2586 83
imp 2573 2587
imp 2588 83
* 2530 5
+ 471 2590
* 2530 1
+ 126 2592
= 2591 2593
imp 2594 83
all 2595
imp 2596 83
imp 2597 83
all 2598
imp 2599 83
imp 2600 103
imp 103 2600
imp 2602 83
imp 2601 2603
imp 2604 83
imp 2589 2605
imp 2572 2606
all 2607
all 2608
all 2609
spec 750 17 906
spec 2610 111 2611
spec 2550 0 2612
spec 2489 5 2613
spec 2447 1 2614
mp 764 2615 906
mp 2373 2616 906
mp 2410 906 906
intro 2618
intro 2619
mp 2413 2617 2620
intro 2621
dne 2622
= 271 126
imp 2624 83
all 2625
imp 2626 83
= 411 5
imp 2628 83
all 2629
imp 2630 83
= 2309 2433
imp 2632 83
all 2633
imp 2634 83
imp 2635 83
all 2636
imp 2637 83
imp 2631 2638
spec 594 17 906
spec 2639 111 2640
mp 2627 2641 906
mp 2409 2623 2642
subst 513 1 0 2402 2643
mp 289 906 2644
intro 2645
gen 2646
mp 2375 2380 2647
intro 2648
dne 2649
intro 2650
mp 790 2361 2651
intro 2652
intro 2653
gen 2654
gen 2655
gen 2656
mp 797 2281 2657
intro 2658
= 0 0
imp 289 2660
+ 70 0
= 2662 0
imp 2663 83
all 2664
imp 2665 83
imp 2666 83
imp 295 2667
imp 2668 83
imp 295 2669
imp 2670 83
imp 2661 2671
imp 2672 83
= 753 0
imp 2674 83
all 2675
imp 2676 83
imp 2677 83
imp 636 2678
imp 2679 83
imp 270 2680
imp 2681 83
imp 433 2682
imp 2683 83
imp 2373 103
imp 2684 2685
imp 2381 289
+ 411 17
= 2688 0
imp 2689 83
all 2690
imp 2691 83
imp 2692 83
imp 2114 2693
imp 2694 83
imp 2386 2695
imp 2696 83
imp 2687 2697
imp 2698 83
imp 2398 103
imp 2699 2700
all 2701
all 2686
all 2703
spec 769 0 906
spec 2704 5 2705
spec 2702 1 2706
spec 2686 0 2707
mp 781 2708 906
refl 0
law 2710
intro 2711
mp 2661 906 2712
mp 295 906 906
* 5 0
+ 2715 0
= 2716 0
spec 2664 0 906
* 17 0
+ 2719 0
= 2720 1
+ 0 0
add0 0
law 2723
+ 1 0
= 2720 2725
mul0 5
law 2727
refl 2716
law 2729
subst 2726 2715 0 2728 2730
subst 2721 2722 0 2724 2731
mp 2717 2718 2732
intro 2733
mp 2666 2714 2734
intro 2735
intro 2736
mp 2670 2713 2737
intro 2738
mp 2673 2709 2739
intro 2740
gen 2741
gen 2742
mp 784 2659 2743
intro 2744
imp 264 83
imp 2419 755
imp 2747 83
= 2688 471
imp 2749 83
all 2750
imp 2751 83
imp 2752 83
imp 2114 2753
imp 2754 83
= 111 17
imp 496 2750
imp 2757 83
imp 2756 83
imp 103 2759
= 470 471
imp 2761 83
all 2762
imp 2763 83
+ 409 111
= 2765 471
imp 2766 83
imp 2764 2767
imp 2768 83
+ 472 1
= 2770 728
imp 2771 83
all 2772
imp 2773 83
* 471 17
+ 2775 126
= 2776 728
imp 2777 83
imp 2774 2778
imp 2779 83
+ 562 1
= 2781 728
imp 2782 83
imp 2517 2783
imp 2784 83
= 126 1
imp 2786 83
imp 37 2787
imp 2788 83
imp 2785 2789
imp 2780 2790
s 728
+ 2792 1
= 2793 2213
imp 2794 83
all 2795
imp 2796 83
* 728 111
+ 2798 471
= 2799 2213
imp 2800 83
imp 2797 2801
imp 2802 83
+ 729 1
= 2804 2213
imp 2805 83
imp 2577 2806
imp 2807 83
= 471 1
imp 2809 83
imp 512 2810
imp 2811 83
imp 2808 2812
imp 2803 2813
all 2814
= 492 2530
imp 2816 83
all 2817
imp 2818 83
* 2213 126
+ 2820 17
= 2821 2530
imp 2822 83
imp 2819 2823
imp 2824 83
= 7 2530
imp 2826 83
all 2827
imp 2828 83
+ 2531 1
= 2830 2530
imp 2831 83
imp 2829 2832
imp 2833 83
= 126 5
imp 2835 514
imp 2836 83
imp 2834 2837
imp 2825 2838
all 2839
all 2840
v n9
= 492 2842
imp 2843 83
all 2844
imp 2845 83
* 2530 111
+ 2847 17
= 2848 2842
imp 2849 83
imp 2846 2850
imp 2851 83
= 7 2842
imp 2853 83
all 2854
imp 2855 83
+ 2590 1
= 2857 2842
imp 2858 83
imp 2856 2859
imp 2860 83
imp 2861 516
imp 2852 2862
all 2863
all 2864
all 2865
v n10
= 498 2867
imp 2868 83
imp 496 2869
imp 2870 83
= 507 2867
imp 2872 83
imp 506 2873
imp 2874 83
imp 2875 516
imp 2871 2876
all 2877
all 2878
all 2879
all 2880
spec 523 471 906
spec 2881 126 2882
spec 2866 5 2883
spec 2841 111 2884
spec 2815 1 2885
spec 2791 17 2886
mp 2769 2887 906
mp 2758 2888 906
mp 2756 906 906
intro 2890
intro 2891
mp 2760 2889 2892
intro 2893
dne 2894
intro 2895
mp 496 906 906
mp 2749 2897 906
intro 2898
mp 2758 2896 2899
mp 2756 906 2900
intro 2901
gen 2902
mp 2751 906 2903
intro 2904
dne 2905
intro 2906
mp 2752 906 906
intro 2908
intro 2909
mp 2754 906 2910
intro 2911
dne 2912
mp 2752 2907 2913
intro 2914
mp 2114 906 906
intro 2916
intro 2917
mp 2754 906 2918
intro 2919
dne 2920
mp 2114 2915 2921
intro 2922
= 5 126
imp 2381 2924
imp 2386 2755
imp 2926 83
imp 2925 2927
mp 2926 906 906
intro 2929
intro 2930
mp 2928 906 2931
intro 2932
dne 2933
= 0 111
imp 2935 83
= 2 126
imp 2937 83
all 2938
imp 2939 83
imp 1930 219
imp 96 2941
spec 209 0 906
spec 2942 111 2943
spec 96 111 906
mp 2940 2944 2945
subst 190 0 111 906 2711
mp 2381 906 2947
intro 2948
mp 2936 2946 2949
mp 2386 2934 2950
mp 2755 2923 2951
intro 2952
mp 2419 906 906
mp 754 2954 906
intro 2955
mp 2748 2953 2956
mp 37 906 2957
intro 2958
gen 2959
mp 756 906 2960
intro 2961
dne 2962
intro 2963
mp 757 906 906
intro 2965
intro 2966
mp 759 906 2967
intro 2968
dne 2969
mp 757 2964 2970
intro 2971
mp 636 906 906
intro 2973
intro 2974
mp 759 906 2975
intro 2976
dne 2977
mp 636 2972 2978
intro 2979
mp 761 906 906
intro 2981
intro 2982
mp 763 906 2983
intro 2984
dne 2985
= 0 17
imp 2987 83
spec 2942 17 2943
mp 2256 2989 2260
subst 190 0 17 906 2711
mp 264 906 2991
intro 2992
mp 2988 2990 2993
mp 270 2986 2994
mp 760 2980 2995
mp 103 906 2996
intro 2997
mp 266 906 906
intro 2999
intro 3000
mp 282 906 3001
intro 3002
dne 3003
mp 264 3004 906
subst 322 1 111 3005 1317
mp 752 906 906
intro 3007
intro 3008
mp 763 906 3009
intro 3010
dne 3011
mp 264 3012 906
subst 513 111 1 3006 3013
mp 103 906 3014
intro 3015
mp 2746 2998 3016
intro 3017
dne 3018
intro 3019
intro 3020
gen 3021
gen 3022
gen 3023
gen 3024
mp 770 2745 3025
intro 3026
imp 692 83
+ 126 2531
+ 17 2533
= 3029 3030
imp 3031 83
all 3032
imp 3033 83
imp 3034 83
all 3035
imp 3036 83
= 492 728
imp 3038 83
all 3039
imp 3040 83
imp 2517 513
imp 3041 3042
imp 3037 3043
+ 111 2590
+ 17 2592
= 3045 3046
imp 3047 83
all 3048
imp 3049 83
imp 3050 83
all 3051
imp 3052 83
imp 2577 103
imp 2560 3054
imp 3053 3055
all 3056
spec 641 126 906
spec 3057 5 3058
spec 3044 1 3059
= 730 2158
imp 3061 83
all 3062
imp 3063 83
imp 3064 83
all 3065
imp 3066 83
+ 471 731
= 2157 3068
imp 3069 83
all 3070
imp 3071 83
imp 3072 83
all 3073
imp 3074 83
+ 728 2533
= 3029 3076
imp 3077 83
all 3078
imp 3079 83
imp 3080 83
all 3081
imp 3082 83
+ 728 2531
= 3084 3030
imp 3085 83
all 3086
imp 3087 83
imp 3088 83
all 3089
imp 3090 83
imp 3091 3037
imp 3083 3092
+ 111 2592
= 2591 3094
imp 3095 83
all 3096
imp 3097 83
imp 3098 83
all 3099
imp 3100 83
= 2591 3046
imp 3102 83
all 3103
imp 3104 83
imp 3105 83
all 3106
imp 3107 83
imp 3053 3108
imp 3101 3109
all 3110
* 2842 5
+ 126 3112
* 2842 1
+ 111 3114
= 3113 3115
imp 3116 83
all 3117
imp 3118 83
imp 3119 83
all 3120
imp 3121 83
+ 111 3112
+ 17 3114
= 3123 3124
imp 3125 83
all 3126
imp 3127 83
imp 3128 83
all 3129
imp 3130 83
= 3113 3124
imp 3132 83
all 3133
imp 3134 83
imp 3135 83
all 3136
imp 3137 83
imp 3131 3138
imp 3122 3139
all 3140
all 3141
spec 663 126 906
spec 3142 5 3143
spec 3111 111 3144
spec 3093 1 3145
imp 2490 1233
= 2518 471
imp 3148 83
all 3149
imp 3150 83
imp 3151 83
imp 2517 3152
imp 3153 83
imp 2496 3154
imp 3155 83
imp 3147 3156
imp 3157 83
+ 17 2531
= 3159 3076
imp 3160 83
all 3161
imp 3162 83
imp 3163 83
all 3164
imp 3165 83
imp 3158 3166
spec 2223 126 2224
spec 3167 5 3168
mp 714 3169 906
mp 3075 3146 3170
+ 471 2533
= 3084 3172
imp 3173 83
all 3174
imp 3175 83
imp 3176 83
all 3177
imp 3178 83
+ 471 2531
= 3180 3030
imp 3181 83
all 3182
imp 3183 83
imp 3184 83
all 3185
imp 3186 83
imp 3187 3091
imp 3179 3188
+ 2213 2590
= 3190 3094
imp 3191 83
all 3192
imp 3193 83
imp 3194 83
all 3195
imp 3196 83
= 3190 3046
imp 3198 83
all 3199
imp 3200 83
imp 3201 83
all 3202
imp 3203 83
imp 3053 3204
imp 3197 3205
all 3206
spec 3142 111 3143
spec 3207 17 3208
spec 3189 1 3209
mp 739 3210 906
+ 17 729
= 3212 732
imp 3213 83
all 3214
imp 3215 83
imp 3216 83
all 3217
imp 3218 83
+ 111 2531
= 3220 3030
imp 3221 83
all 3222
imp 3223 83
imp 3224 83
all 3225
imp 3226 83
+ 111 2533
= 3159 3228
imp 3229 83
all 3230
imp 3231 83
imp 3232 83
all 3233
imp 3234 83
imp 3227 3235
+ 17 2590
= 3237 3094
imp 3238 83
all 3239
imp 3240 83
imp 3241 83
all 3242
imp 3243 83
imp 3053 3244
all 3245
spec 431 126 906
spec 3246 1 3247
spec 3236 17 3248
imp 2490 265
= 2518 126
imp 3251 83
all 3252
imp 3253 83
imp 3254 83
imp 2517 3255
imp 3256 83
imp 2496 3257
imp 3258 83
imp 3250 3259
imp 3260 83
= 3159 3172
imp 3262 83
all 3263
imp 3264 83
imp 3265 83
all 3266
imp 3267 83
imp 3261 3268
spec 2352 126 2353
spec 3269 1 3270
mp 727 3271 906
mp 3219 3249 3272
mp 2172 3211 3273
mp 3067 3171 3274
mp 2165 3060 3275
mp 711 906 906
intro 3277
intro 3278
mp 713 906 3279
intro 3280
dne 3281
= 0 126
imp 3283 83
= 2 471
imp 3285 83
all 3286
imp 3287 83
spec 2942 126 2943
spec 96 126 906
mp 3288 3289 3290
subst 190 0 126 906 2711
mp 692 906 3292
intro 3293
mp 3284 3291 3294
mp 698 3282 3295
mp 702 906 906
intro 3297
intro 3298
mp 709 3296 3299
intro 3300
dne 3301
mp 702 3276 3302
mp 724 906 906
intro 3304
intro 3305
mp 726 906 3306
intro 3307
dne 3308
mp 698 3309 3295
mp 506 906 906
intro 3311
intro 3312
mp 722 3310 3313
intro 3314
dne 3315
mp 506 3303 3316
mp 103 906 3317
intro 3318
mp 715 906 906
intro 3320
intro 3321
mp 726 906 3322
intro 3323
dne 3324
mp 692 3325 906
subst 322 1 17 3326 1317
+ 471 675
+ 126 48
= 3328 3329
imp 3330 83
all 3331
imp 3332 83
imp 3333 83
all 3334
imp 3335 83
imp 3336 2756
imp 2756 3336
imp 3338 83
imp 3337 3339
+ 728 675
= 3341 677
imp 3342 83
all 3343
imp 3344 83
imp 3345 83
all 3346
imp 3347 83
imp 3348 2786
imp 2786 3348
imp 3350 83
imp 3349 3351
imp 3352 83
spec 690 111 906
spec 3353 17 3354
mp 3337 906 906
intro 3356
intro 3357
mp 3340 3355 3358
intro 3359
dne 3360
+ 728 69
+ 471 70
= 3362 3363
imp 3364 83
all 3365
imp 3366 83
imp 3367 83
all 3368
imp 3369 83
subst 3370 126 0 906 906
mp 3336 3361 3371
subst 2786 17 1 3327 3372
mp 694 906 906
intro 3374
intro 3375
mp 713 906 3376
intro 3377
dne 3378
mp 692 3379 906
subst 513 111 1 3373 3380
mp 103 906 3381
intro 3382
mp 3028 3319 3383
intro 3384
dne 3385
intro 3386
mp 740 906 3387
= 2157 732
imp 3389 83
all 3390
imp 3391 83
imp 3392 83
all 3393
imp 3394 83
= 730 2149
imp 3396 83
all 3397
imp 3398 83
imp 3399 83
all 3400
imp 3401 83
= 3084 2534
imp 3403 83
all 3404
imp 3405 83
imp 3406 83
all 3407
imp 3408 83
imp 3037 3091
imp 3409 3410
spec 3207 5 3208
spec 3411 17 3412
= 3159 2534
imp 3414 83
all 3415
imp 3416 83
imp 3417 83
all 3418
imp 3419 83
imp 3037 3420
spec 3246 5 3247
spec 3421 111 3422
mp 3075 3423 3170
mp 3402 3413 3424
subst 290 5 1 906 1375
subst 3268 1 5 3426 3272
mp 3395 3425 3427
intro 3428
mp 741 3388 3429
intro 3430
intro 3431
intro 3432
gen 3433
gen 3434
gen 3435
gen 3436
gen 3437
mp 751 3027 3438
intro 3439
* 0 17
+ 126 3441
= 3442 1
= 676 1
add0 17
law 3445
= 676 112
spec 49 1 906
refl 677
law 3449
subst 3447 48 0 3448 3450
subst 3444 1580 17 3446 3451
subst 3443 677 17 3452 906
= 1 3442
+ 111 0
add0 111
law 3456
= 3442 127
spec 49 5 906
refl 676
law 3460
subst 3458 675 0 3459 3461
subst 3443 3455 111 3457 3462
subst 3454 676 111 3463 3461
subst 2786 676 17 3453 3464
mp 2756 906 3465
intro 3466
gen 3467
mp 680 906 3468
intro 3469
dne 3470
mp 37 906 3471
intro 3472
gen 3473
mp 683 906 3474
intro 3475
dne 3476
intro 3477
mp 685 906 3478
+ 126 675
= 3480 677
imp 3481 83
all 3482
imp 3483 83
imp 3484 83
all 3485
imp 3486 83
+ 17 675
= 3488 677
imp 3489 83
all 3490
imp 3491 83
imp 3492 83
all 3493
imp 3494 83
spec 673 0 906
spec 3495 5 3496
subst 3487 5 1 906 3497
intro 3498
mp 686 3479 3499
intro 3500
gen 3501
gen 3502
mp 691 3440 3503
intro 3504
+ 5 2719
+ 5 70
= 3506 3507
imp 3508 83
all 3509
imp 3510 83
spec 670 0 906
+ 1 2715
= 3513 3513
spec 3509 0 906
refl 3513
law 3516
mp 3514 3515 3517
intro 3518
mp 3511 3512 3519
intro 3520
gen 3521
gen 3522
mp 674 3505 3523
intro 3524
= 3180 2534
imp 3526 83
all 3527
imp 3528 83
imp 3529 83
all 3530
+ 471 2592
= 3190 3532
imp 3533 83
all 3534
imp 3535 83
imp 3536 83
all 3537
imp 3538 83
+ 2530 3112
+ 728 3114
= 3540 3541
imp 3542 83
all 3543
imp 3544 83
imp 3545 83
all 3546
imp 3547 83
* 2530 132
+ 2213 3549
= 3550 3532
imp 3551 83
all 3552
imp 3553 83
spec 3546 134 906
* 2213 134
+ 728 3556
* 2213 25
+ 126 3558
= 3557 3559
spec 3552 25 906
= 3550 1
* 2213 111
+ 728 3563
+ 3564 2531
* 2530 126
+ 2213 3566
* 2530 17
+ 3567 3568
= 3569 1
* 2213 17
+ 471 3571
+ 3572 2531
+ 728 2847
+ 3574 3568
= 3575 1
+ 3180 3571
+ 728 3568
+ 3578 2847
= 3579 1
+ 2534 3571
+ 2591 2847
= 3582 1
* 1 2213
* 17 2213
+ 3585 126
+ 3584 3586
* 2530 134
+ 471 3588
= 1 3589
= 3589 1
+ 3584 3585
+ 126 3592
* 5 2530
* 111 2530
+ 3594 3595
+ 471 3596
= 3597 1
+ 126 3585
+ 3584 3599
+ 471 3595
+ 3594 3601
+ 3594 1
= 3602 3603
+ 471 1
+ 1 471
= 3605 3606
spec 15 126 906
spec 3607 3585 3608
refl 3600
law 3610
subst 3604 3599 3586 3609 3611
+ 471 3603
+ 3594 3605
= 3613 3614
+ 728 8
+ 728 1
+ 5 3617
= 3616 3618
all 3619
spec 34 126 906
spec 3620 3584 3621
spec 3615 3585 3622
subst 3598 3600 3587 3612 3623
= 3589 3605
= 3588 1
* 2213 42
* 2530 623
= 3628 1
+ 2533 3571
+ 2590 2847
= 3631 1
+ 3584 3571
+ 3594 2847
= 3634 3603
* 1 2530
= 2592 3636
spec 66 2213 906
spec 3637 17 3638
refl 3633
law 3640
subst 3635 3571 3585 3639 3641
+ 1 2847
= 3631 3643
spec 3637 1 3638
refl 3630
law 3646
subst 3644 2533 3584 3645 3647
subst 3632 3633 3592 3642 3648
* 2530 8
+ 2590 2592
= 3650 3651
* 2842 8
+ 3112 3114
= 3653 3654
all 3655
spec 74 2213 906
spec 3656 1 3657
spec 3652 17 3658
subst 3629 3630 3592 3649 3659
= 3588 2592
+ 1 111
= 112 3662
spec 15 17 906
spec 3663 1 3664
refl 3558
law 3666
subst 3661 25 42 3665 3667
subst 3626 3627 3592 3660 3668
refl 3559
law 3670
subst 3625 3558 3592 3669 3671
subst 3591 3593 3587 3624 3672
subst 3590 3559 3587 3673 3671
+ 3584 126
+ 3675 3585
+ 3594 471
+ 3677 3595
= 3678 1
+ 3677 1
= 3680 3614
* 17 2842
+ 3682 5
+ 3683 1
+ 3682 8
= 3684 3685
all 3686
spec 23 3584 906
spec 3687 126 3688
spec 3681 3585 3689
subst 3679 3600 3587 3612 3690
+ 3675 3571
+ 3677 2847
= 3693 3680
refl 3692
law 3695
subst 3694 3571 3585 3639 3696
= 3582 3643
= 2591 1
+ 126 3584
spec 3607 3584 3608
= 2591 3605
refl 2534
law 3703
subst 3702 2533 3584 3645 3704
subst 3699 3700 3675 3701 3705
refl 3581
law 3707
subst 3698 2534 3675 3706 3708
subst 3583 3692 3676 3697 3709
subst 3583 3676 3587 3691 3710
subst 3583 3587 3559 3674 3711
= 3579 3643
refl 3577
law 3714
subst 3713 3180 2534 906 3715
subst 3580 3581 3559 3712 3716
* 5 2213
+ 3585 471
+ 3718 3719
= 1 3579
+ 3718 471
+ 3722 3585
* 17 2530
+ 3724 728
+ 3725 3595
= 3726 1
+ 471 3585
+ 3718 3728
+ 728 3595
+ 3724 3730
+ 3724 1
= 3731 3732
+ 1 728
= 3617 3734
spec 15 471 906
spec 3735 3585 3736
refl 3729
law 3738
subst 3733 3728 3719 3737 3739
+ 3725 1
+ 3724 3617
= 3741 3742
* 111 2842
+ 3744 5
+ 3745 1
+ 3744 8
= 3746 3747
all 3748
spec 23 3718 906
spec 3749 471 3750
spec 3743 3585 3751
subst 3727 3729 3720 3740 3752
+ 3722 3571
+ 3725 2847
= 3755 3741
refl 3754
law 3757
subst 3756 3571 3585 3639 3758
= 3578 1
+ 471 3718
spec 3735 3718 3736
= 3578 3617
spec 3637 5 3638
refl 3180
law 3765
subst 3763 2531 3718 3764 3766
subst 3760 3761 3722 3762 3767
subst 3713 3180 3722 3768 3715
subst 3580 3754 3723 3759 3769
subst 3580 3723 3720 3753 3770
subst 3721 3577 3720 3771 3715
+ 3719 3718
+ 3595 728
+ 3774 3724
= 3775 1
+ 3585 3722
+ 3595 3732
+ 3595 1
+ 3724 3779
= 3778 3780
* 126 2842
+ 3782 8
+ 3782 1
+ 5 3784
= 3783 3785
all 3786
spec 34 3585 906
spec 3787 3718 3788
spec 3781 471 3789
+ 3585 3761
+ 728 3724
+ 3595 3792
= 3793 3779
refl 3791
law 3795
subst 3794 3761 3722 3762 3796
+ 3774 1
+ 3595 3617
= 3798 3799
+ 3782 5
+ 3801 1
= 3802 3783
all 3803
spec 23 3585 906
spec 3804 471 3805
spec 3800 3718 3806
subst 3776 3791 3777 3797 3807
subst 3776 3777 3720 3790 3808
+ 3719 2531
+ 3774 3568
= 3811 3798
refl 3810
law 3813
subst 3812 2531 3718 3764 3814
+ 1 3568
= 3575 3816
= 3574 1
= 3574 3617
refl 3572
law 3820
subst 3819 3571 3585 3639 3821
subst 3818 3728 3719 3737 3822
refl 3573
law 3824
subst 3817 3572 3719 3823 3825
subst 3576 3810 3773 3815 3826
subst 3576 3773 3720 3809 3827
subst 3576 3720 3577 3772 3828
subst 3576 3577 3559 3717 3829
= 3569 3816
refl 3565
law 3832
subst 3831 3564 3572 906 3833
subst 3570 3573 3559 3830 3834
* 111 2213
+ 3836 728
+ 3718 3837
= 1 3569
+ 3837 3718
* 126 2530
+ 3841 2213
+ 3842 3724
= 3843 1
+ 3718 728
+ 3836 3845
+ 3841 3732
+ 3841 1
+ 3724 3848
= 3847 3849
* 471 2842
+ 3851 8
+ 3851 1
+ 5 3853
= 3852 3854
all 3855
spec 34 3836 906
spec 3856 3718 3857
spec 3850 728 3858
+ 728 3718
+ 3836 3860
+ 2213 3724
+ 3841 3862
= 3863 3848
+ 2213 1
+ 1 2213
= 3865 3866
spec 15 728 906
spec 3867 3718 3868
refl 3861
law 3870
subst 3864 3860 3845 3869 3871
+ 3842 1
+ 3841 3865
= 3873 3874
+ 3851 5
+ 3876 1
= 3877 3852
all 3878
spec 23 3836 906
spec 3879 728 3880
spec 3875 3718 3881
subst 3844 3861 3846 3872 3882
subst 3844 3846 3838 3859 3883
+ 3837 2531
+ 3842 3568
= 3886 3873
refl 3885
law 3888
subst 3887 2531 3718 3764 3889
= 3567 1
+ 728 3836
spec 3867 3836 3868
= 3567 3865
spec 3637 111 3638
refl 3564
law 3896
subst 3894 3563 3836 3895 3897
subst 3891 3892 3837 3893 3898
subst 3831 3564 3837 3899 3833
subst 3570 3885 3840 3890 3900
subst 3570 3840 3838 3884 3901
subst 3839 3565 3838 3902 3833
+ 3718 3836
+ 728 3904
+ 3724 3841
+ 2213 3906
= 3907 1
+ 3718 3892
+ 2213 3841
+ 3724 3910
= 3911 3732
refl 3909
law 3913
subst 3912 3892 3837 3893 3914
+ 2213 3732
+ 3724 3865
= 3916 3917
+ 2530 8
+ 2530 1
+ 5 3920
= 3919 3921
all 3922
spec 34 728 906
spec 3923 3718 3924
spec 3918 3836 3925
subst 3908 3909 3838 3915 3926
= 3550 3865
= 3549 1
* 2213 623
* 2530 561
= 3931 1
+ 2531 3563
+ 3568 3566
= 3934 1
+ 3718 3563
+ 3724 3566
= 3937 3732
refl 3936
law 3939
subst 3938 3563 3836 3895 3940
+ 1 3566
= 3934 3942
refl 3933
law 3944
subst 3943 2531 3718 3764 3945
subst 3935 3936 3904 3941 3946
* 2530 25
+ 3568 2592
= 3948 3949
spec 3656 5 3657
spec 3950 111 3951
subst 3932 3933 3904 3947 3952
= 3549 2592
+ 1 126
= 127 3955
spec 15 111 906
spec 3956 5 3957
refl 3556
law 3959
subst 3954 134 623 3958 3960
subst 3929 3930 3904 3953 3961
refl 3557
law 3963
subst 3928 3556 3904 3962 3964
subst 3562 3905 3838 3927 3965
subst 3562 3838 3565 3903 3966
subst 3562 3565 3559 3835 3967
mp 3560 3561 3968
intro 3969
mp 3554 3555 3970
intro 3971
mp 3548 906 3972
intro 3973
gen 3974
mp 3528 906 3975
intro 3976
dne 3977
mp 3539 906 3978
intro 3979
gen 3980
mp 3531 906 3981
intro 3982
dne 3983
mp 3409 906 3984
intro 3985
gen 3986
mp 578 906 3987
intro 3988
dne 3989
mp 3402 906 3990
intro 3991
gen 3992
mp 581 906 3993
intro 3994
dne 3995
intro 3996
intro 3997
gen 3998
gen 3999
gen 4000
gen 4001
mp 664 3525 4002
intro 4003
= 8 111
imp 4005 83
all 4006
imp 4007 83
imp 4008 513
imp 120 4009
spec 213 5 906
spec 4010 1 4011
+ 5 126
= 492 4013
imp 4014 83
all 4015
imp 4016 83
imp 4017 120
imp 658 4018
+ 5 471
= 168 4020
imp 4021 83
all 4022
imp 4023 83
imp 4024 107
imp 2165 4025
all 4026
spec 631 17 906
spec 4027 5 4028
spec 4019 1 4029
mp 419 4030 906
= 112 623
imp 4032 83
all 4033
imp 4034 83
= 127 5
imp 4036 83
all 4037
imp 4038 83
imp 4039 1691
imp 2419 4040
= 470 17
imp 4042 83
all 4043
imp 4044 83
imp 107 2248
imp 4045 4046
all 4047
spec 124 6 906
spec 4048 17 4049
spec 4041 42 4050
mp 636 4051 906
spec 4033 1 906
mp 982 4053 3665
intro 4054
mp 4035 4052 4055
mp 627 4031 4056
mp 107 4012 4057
= 7 564
imp 4059 83
all 4060
imp 4061 83
= 168 4013
imp 4063 83
all 4064
imp 4065 83
imp 4066 107
imp 651 4067
spec 4027 1 4028
spec 4068 5 4069
+ 126 565
= 2309 4071
imp 4072 83
all 4073
imp 4074 83
imp 4075 83
all 4076
imp 4077 83
imp 658 4078
= 3212 2149
imp 4080 83
all 4081
imp 4082 83
imp 4083 83
all 4084
imp 4085 83
imp 2165 4086
all 4087
spec 431 17 906
spec 4088 5 4089
spec 4079 1 4090
mp 419 4091 906
mp 428 4070 4092
= 112 564
imp 4094 83
all 4095
imp 4096 83
imp 4039 185
imp 2114 4098
+ 5 17
imp 107 1691
imp 2110 4101
all 4102
spec 124 192 906
spec 4103 17 4104
spec 4099 4100 4105
mp 249 4106 906
= 18 4100
spec 4095 5 906
spec 3663 5 3664
mp 4108 4109 4110
intro 4111
mp 4097 4107 4112
mp 4062 4093 4113
mp 203 4058 4114
intro 4115
intro 4116
intro 4117
gen 4118
gen 4119
gen 4120
mp 642 4004 4121
intro 4122
= 168 17
imp 4124 83
all 4125
imp 4126 83
spec 180 5 906
+ 623 1
= 4129 17
imp 4130 83
all 4131
imp 4132 83
= 492 561
imp 4134 83
all 4135
imp 4136 83
+ 561 1
= 4138 5
imp 4139 83
all 4140
imp 4141 83
imp 4142 1691
imp 4137 4143
spec 4048 42 4049
spec 4144 5 4145
mp 627 4146 906
imp 185 4142
imp 651 4148
+ 17 471
+ 4150 1
= 4151 5
imp 4152 83
all 4153
imp 4154 83
imp 185 4155
imp 2165 4156
all 4157
spec 621 17 906
spec 4158 1 4159
spec 4149 5 4160
mp 428 4161 4092
imp 120 83
imp 4163 249
spec 467 5 906
spec 4164 1 4165
mp 199 4166 906
mp 299 4162 4167
mp 4133 4147 4168
mp 4127 4128 4169
intro 4170
dne 4171
intro 4172
intro 4173
gen 4174
gen 4175
gen 4176
mp 632 4123 4177
intro 4178
= 25 167
imp 4180 83
all 4181
imp 4182 83
= 112 227
imp 4184 83
all 4185
imp 4186 83
imp 1691 120
imp 4187 4188
= 127 17
imp 4190 83
all 4191
imp 4192 83
imp 107 4039
imp 4193 4194
all 4195
spec 124 5 906
spec 4196 6 4197
spec 4189 1 4198
spec 101 5 906
mp 4183 4199 4200
mp 185 4201 906
+ 111 126
+ 4203 1
= 4204 17
imp 4205 83
all 4206
imp 4207 83
= 158 17
imp 4209 83
all 4210
imp 4211 83
= 4204 134
imp 4213 83
all 4214
imp 4215 83
+ 126 471
+ 4217 1
= 4218 132
imp 4219 83
all 4220
imp 4221 83
= 133 5
imp 4223 83
all 4224
imp 4225 83
= 4218 5
imp 4227 83
all 4228
imp 4229 83
imp 4226 4230
imp 4222 4231
+ 471 728
+ 4233 1
= 4234 17
imp 4235 83
all 4236
imp 4237 83
= 4234 5
imp 4239 83
all 4240
imp 4241 83
imp 107 4242
imp 4238 4243
all 4244
spec 124 564 906
spec 4245 25 4246
spec 4232 5 4247
= 112 111
imp 4249 83
all 4250
imp 4251 83
= 127 126
imp 4253 83
all 4254
imp 4255 83
= 3605 5
imp 4257 83
all 4258
imp 4259 83
+ 126 5
= 4218 4261
imp 4262 83
all 4263
imp 4264 83
imp 4260 4265
imp 4256 4266
= 3605 471
imp 4268 83
all 4269
imp 4270 83
+ 471 17
+ 4272 1
+ 471 5
= 4273 4274
imp 4275 83
all 4276
imp 4277 83
imp 107 4278
imp 4271 4279
all 4280
= 3617 111
imp 4282 83
all 4283
imp 4284 83
+ 728 17
+ 4286 1
= 4287 134
imp 4288 83
all 4289
imp 4290 83
imp 107 4291
imp 4285 4292
all 4293
all 4294
spec 143 17 906
spec 4295 17 4296
spec 4281 111 4297
spec 4267 1 4298
spec 91 17 906
mp 4252 4299 4300
= 565 5
imp 4302 83
all 4303
imp 4304 83
imp 191 4260
imp 4305 4306
spec 559 111 906
spec 4307 1 4308
+ 132 565
= 574 4310
imp 4311 83
all 4312
imp 4313 83
imp 4314 83
all 4315
imp 4316 83
imp 4317 2631
imp 2631 4317
imp 4319 83
imp 4318 4320
+ 4272 731
= 730 4322
imp 4323 83
all 4324
imp 4325 83
imp 4326 83
all 4327
imp 4328 83
imp 4329 4305
imp 4305 4329
imp 4331 83
imp 4330 4332
imp 4333 83
+ 596 2533
= 3220 4335
imp 4336 83
all 4337
imp 4338 83
imp 4339 83
all 4340
imp 4341 83
= 731 5
imp 4343 83
all 4344
imp 4345 83
imp 4342 4346
imp 4346 4342
imp 4348 83
imp 4347 4349
imp 4350 83
all 4351
spec 611 111 906
spec 4352 17 4353
spec 4334 1 4354
mp 4318 906 906
intro 4356
intro 4357
mp 4321 4355 4358
intro 4359
dne 4360
= 1 134
refl 25
law 4363
subst 4362 25 5 906 4364
subst 3067 5 25 4365 906
mp 4317 4361 4366
mp 2631 4309 4367
mp 191 4368 906
mp 4039 4301 4369
mp 4216 4248 4370
= 134 1
imp 4372 4226
spec 109 25 906
spec 4373 5 4374
mp 104 4375 906
mp 4212 4371 4376
intro 4377
= 111 1
imp 4379 83
imp 2248 4380
spec 188 17 906
spec 4381 5 4382
mp 2110 4383 906
= 3455 1
= 3455 112
subst 322 1 0 906 1317
refl 1580
law 4388
subst 4386 0 1 4387 4389
subst 4385 25 5 906 4390
= 1 3455
subst 4392 1580 17 3446 4389
subst 4379 1580 5 4391 4393
mp 37 4384 4394
intro 4395
mp 191 4378 4396
mp 4208 906 4397
intro 4398
gen 4399
mp 106 4202 4400
intro 4401
dne 4402
intro 4403
intro 4404
gen 4405
gen 4406
gen 4407
mp 622 4179 4408
intro 4409
imp 2638 2631
spec 407 17 906
spec 4411 1 4412
+ 596 409
+ 3455 411
= 4414 4415
imp 4416 83
all 4417
imp 4418 83
imp 4419 83
all 4420
imp 4421 83
+ 564 562
+ 1580 565
= 4423 4424
imp 4425 83
all 4426
imp 4427 83
imp 4428 83
all 4429
imp 4430 83
= 643 2433
imp 4432 83
all 4433
imp 4434 83
imp 4435 83
all 4436
imp 4437 83
imp 4431 4438
+ 561 729
+ 564 731
= 4440 4441
imp 4442 83
all 4443
imp 4444 83
imp 4445 83
all 4446
imp 4447 83
imp 4448 2156
all 4449
+ 561 2531
+ 564 2533
= 4451 4452
imp 4453 83
all 4454
imp 4455 83
imp 4456 83
all 4457
imp 4458 83
= 3029 3228
imp 4460 83
all 4461
imp 4462 83
imp 4463 83
all 4464
imp 4465 83
imp 4459 4466
all 4467
all 4468
spec 586 17 906
spec 4469 1 4470
spec 4450 0 4471
spec 4439 5 4472
+ 126 111
+ 4474 562
= 4475 644
imp 4476 83
all 4477
imp 4478 83
imp 4479 83
all 4480
imp 4481 83
= 1 1580
refl 1578
law 4484
subst 4483 1578 5 1584 4485
refl 8
law 4487
spec 4079 8 4090
mp 604 4489 906
subst 4078 8 8 4488 4490
subst 4482 5 1578 4486 4491
mp 4422 4473 4492
mp 2297 4413 4493
intro 4494
mp 605 906 4495
= 4414 421
imp 4497 83
all 4498
imp 4499 83
imp 4500 83
all 4501
imp 4502 83
+ 4474 565
= 2309 4504
imp 4505 83
all 4506
imp 4507 83
imp 4508 83
all 4509
imp 4510 83
imp 4482 4511
spec 4088 8 4089
spec 4512 5 4513
+ 126 0
+ 4515 565
= 2309 4516
imp 4517 83
all 4518
imp 4519 83
imp 4520 83
all 4521
imp 4522 83
imp 4438 4431
imp 2156 4448
all 4525
imp 4466 4459
all 4527
all 4528
spec 591 17 906
spec 4529 1 4530
spec 4526 0 4531
spec 4524 5 4532
spec 2639 1 2640
mp 382 4534 906
mp 2297 4533 4535
subst 4523 8 8 4488 4536
subst 4482 1578 5 1584 4537
mp 4503 4514 4538
intro 4539
mp 606 4496 4540
intro 4541
gen 4542
gen 4543
gen 4544
mp 612 4410 4545
intro 4546
= 410 2290
imp 4548 83
all 4549
imp 4550 83
imp 4551 83
all 4552
imp 4553 83
* 111 0
+ 17 4555
= 4556 394
imp 4557 83
all 4558
imp 4559 83
spec 4552 0 906
= 3506 1981
spec 4558 1 906
= 4556 1
= 147 1
+ 0 147
= 1 4566
= 4566 1
+ 0 1034
spec 3 1034 906
= 4566 2
* 1 111
= 271 4572
spec 66 17 906
spec 4573 1 4574
refl 1981
law 4576
subst 4571 70 1034 4575 4577
subst 4568 4569 1034 4570 4578
subst 4567 1981 1034 4579 4577
subst 4565 1034 1981 4580 4575
= 1 147
refl 70
law 4583
subst 4582 70 5 906 4584
subst 513 70 1981 4581 4585
= 4556 25
mul0 17
law 4588
refl 3506
law 4590
subst 4587 2719 0 4589 4591
subst 4564 1578 5 1584 4592
subst 4564 5 1981 4586 4593
mp 4562 4563 4594
intro 4595
mp 4560 4561 4596
intro 4597
mp 4554 906 4598
intro 4599
gen 4600
mp 404 906 4601
intro 4602
dne 4603
intro 4604
gen 4605
gen 4606
mp 595 4547 4607
intro 4608
+ 111 471
+ 4610 729
+ 4203 731
= 4611 4612
imp 4613 83
all 4614
imp 4615 83
imp 4616 83
all 4617
imp 4618 83
+ 126 728
+ 4620 2531
+ 4217 2533
= 4621 4622
imp 4623 83
all 4624
imp 4625 83
imp 4626 83
all 4627
imp 4628 83
* 728 17
+ 4610 4630
= 4631 4612
imp 4632 83
all 4633
imp 4634 83
spec 4627 5 906
spec 4633 1 906
= 4631 1
+ 17 574
+ 471 4630
+ 111 4640
= 4641 1
+ 17 575
+ 111 2148
= 4644 1
* 1 471
+ 4646 564
+ 4203 729
= 1 4648
= 4648 1
+ 564 4646
* 5 728
+ 4203 4652
= 4653 1
+ 4646 111
+ 17 4655
+ 4652 1
+ 111 4657
+ 4652 112
= 4658 4659
+ 126 8
+ 5 127
= 4661 4662
all 4663
spec 34 17 906
spec 4664 4646 4665
spec 4660 111 4666
+ 111 4646
+ 17 4668
+ 126 4652
+ 111 4670
= 4671 112
spec 3956 4646 3957
refl 4669
law 4674
subst 4672 4668 4655 4673 4675
+ 111 127
= 4204 4677
+ 4261 1
= 4679 4661
all 4680
spec 23 17 906
spec 4681 111 4682
spec 4678 4646 4683
subst 4654 4669 4656 4676 4684
subst 4654 4656 4647 4667 4685
= 4648 4204
* 1 728
= 731 4688
spec 66 471 906
spec 4689 1 4690
refl 566
law 4692
subst 4687 565 4646 4691 4693
subst 4650 4651 4647 4686 4694
subst 4649 566 4647 4695 4693
= 4644 112
= 2148 1
= 2148 127
refl 575
law 4700
subst 4699 565 4646 4691 4701
subst 4698 4668 4655 4673 4702
refl 4643
law 4704
subst 4697 575 4655 4703 4705
subst 4645 4656 4647 4667 4706
subst 4645 4647 566 4696 4707
= 4641 112
refl 4639
law 4710
subst 4709 574 575 906 4711
subst 4642 4643 566 4708 4712
* 5 471
+ 4714 561
= 1 4641
+ 4714 126
+ 17 4717
* 17 728
+ 4719 1
+ 111 4720
+ 4719 112
= 4721 4722
spec 4664 4714 4665
spec 4723 126 4724
= 4640 1
+ 126 4714
spec 3607 4714 3608
= 4640 3605
spec 4689 5 4690
refl 574
law 4731
subst 4729 562 4714 4730 4732
subst 4726 4727 4717 4728 4733
subst 4709 574 4717 4734 4711
subst 4642 4718 4715 4725 4735
subst 4716 4639 4715 4736 4711
+ 561 4714
+ 4610 4719
= 4739 1
+ 17 4727
+ 471 4719
+ 111 4742
= 4743 112
refl 4741
law 4745
subst 4744 4727 4717 4728 4746
+ 4610 1
+ 111 3605
= 4748 4749
spec 4681 126 4682
spec 4750 4714 4751
subst 4740 4741 4718 4747 4752
subst 4740 4718 4715 4725 4753
= 4631 4748
refl 563
law 4756
subst 4755 562 4714 4730 4757
subst 4638 4738 4715 4754 4758
subst 4638 4715 4639 4737 4759
subst 4638 4639 566 4713 4760
mp 567 4637 4761
intro 4762
mp 4635 4636 4763
intro 4764
mp 4629 906 4765
intro 4766
gen 4767
mp 578 906 4768
intro 4769
dne 4770
mp 4619 906 4771
intro 4772
gen 4773
mp 581 906 4774
intro 4775
dne 4776
intro 4777
gen 4778
gen 4779
gen 4780
gen 4781
mp 592 4609 4782
intro 4783
= 4640 732
imp 4785 83
all 4786
imp 4787 83
spec 3177 5 906
spec 4786 1 906
= 4639 4643
+ 1 4640
+ 1 2148
= 4792 4793
= 4640 2148
imp 4794 4795
+ 1 3564
= 4797 13
= 3564 5
imp 4798 4799
all 4800
spec 46 574 906
spec 4801 575 4802
spec 4796 17 4803
= 1 4644
subst 4805 4643 4647 4707 4705
subst 4650 4647 4643 4806 4695
subst 4638 566 4643 4807 906
= 1 4631
subst 4809 563 4715 4759 4757
subst 4642 4715 563 4810 4736
subst 4642 563 4643 4808 4811
mp 4791 4804 4812
mp 576 4790 4813
intro 4814
mp 4788 4789 4815
intro 4816
mp 3179 906 4817
intro 4818
gen 4819
mp 569 906 4820
intro 4821
dne 4822
mp 739 906 4823
intro 4824
gen 4825
mp 572 906 4826
intro 4827
dne 4828
intro 4829
gen 4830
gen 4831
gen 4832
gen 4833
mp 587 4784 4834
intro 4835
+ 147 1
= 4837 17
imp 4838 83
all 4839
imp 4840 83
= 112 147
imp 4842 83
all 4843
imp 4844 83
= 127 145
imp 4846 83
all 4847
imp 4848 83
= 146 5
imp 4850 83
all 4851
imp 4852 83
imp 4853 4039
imp 4849 4854
= 3605 17
imp 4856 83
all 4857
imp 4858 83
imp 107 4260
imp 4859 4860
all 4861
spec 124 17 906
spec 4862 70 4863
spec 4855 5 4864
= 127 409
imp 4866 83
all 4867
imp 4868 83
imp 219 4869
spec 555 17 906
spec 4870 1 4871
spec 2942 1 2943
spec 96 1 906
mp 96 4873 4874
subst 190 0 1 906 2711
mp 190 906 4876
intro 4877
mp 1930 4875 4878
mp 219 4872 4879
mp 4845 4865 4880
imp 4565 4853
spec 109 70 906
spec 4882 5 4883
mp 402 4884 906
mp 4841 4881 4885
intro 4886
= 147 271
subst 4888 1 0 906 4584
subst 4565 2719 0 4589 4889
subst 513 70 0 4890 4585
mp 289 906 4891
intro 4892
mp 191 4887 4893
mp 116 906 4894
intro 4895
gen 4896
mp 404 906 4897
intro 4898
dne 4899
intro 4900
intro 4901
gen 4902
gen 4903
mp 560 4836 4904
intro 4905
* 17 51
+ 4907 1
= 4908 69
imp 4909 83
all 4910
imp 4911 83
= 25 4907
imp 4913 83
all 4914
imp 4915 83
* 111 51
= 112 4917
imp 4918 83
all 4919
imp 4920 83
+ 4917 1
= 4922 5
imp 4923 83
all 4924
imp 4925 83
imp 4926 120
imp 4921 4927
* 5 51
spec 4196 4929 4197
spec 4928 59 4930
= 5 4929
imp 513 120
spec 109 5 906
spec 4933 4929 4934
= 1 4907
spec 53 5 906
refl 4929
law 4938
subst 4936 4929 5 4937 4939
mp 4932 4935 4940
mp 4916 4931 4941
= 25 17
imp 4943 83
all 4944
imp 4945 83
= 4922 147
imp 4947 83
all 4948
imp 4949 83
imp 219 4950
imp 4252 4951
= 146 409
imp 4953 83
all 4954
imp 4955 83
imp 107 4956
imp 4256 4957
all 4958
= 3605 111
imp 4960 83
all 4961
imp 4962 83
+ 2775 1
= 4964 147
imp 4965 83
all 4966
imp 4967 83
imp 107 4968
imp 4963 4969
all 4970
all 4971
spec 156 5 906
spec 4972 5 4973
spec 4959 51 4974
spec 4952 1 4975
spec 91 5 906
mp 4946 4976 4977
mp 219 4978 906
mp 4912 4942 4979
intro 4980
gen 4981
gen 4982
mp 556 4906 4983
intro 4984
= 4837 126
imp 4986 83
imp 437 4987
imp 4988 83
imp 4989 83
all 4990
imp 4991 83
imp 270 4992
imp 4993 83
imp 2362 4994
imp 4995 83
imp 4996 83
all 4997
imp 1273 83
imp 249 4999
imp 5000 83
imp 5001 83
all 5002
imp 5003 83
imp 295 5004
imp 5005 83
imp 456 5006
imp 5007 83
imp 5008 83
all 5009
imp 5010 83
spec 464 17 906
spec 5011 5 5012
= 410 2322
imp 5014 83
all 5015
imp 5016 83
imp 5017 83
all 5018
imp 5019 83
spec 5018 1 906
+ 111 2719
= 3507 5022
spec 540 0 906
= 393 1
+ 147 17
= 5026 1
+ 126 4555
= 1 5028
= 5028 1
= 5028 127
refl 5022
law 5032
subst 5031 2719 0 4589 5033
subst 5030 3455 111 3457 5034
subst 5029 5022 111 5035 5033
= 146 471
imp 5037 83
imp 506 5038
imp 5039 83
imp 5040 83
all 5041
imp 5042 83
imp 2386 5043
imp 5044 83
imp 2687 5045
imp 5046 83
imp 2381 1233
= 2387 471
imp 5049 83
all 5050
imp 5051 83
imp 5052 83
imp 437 5053
imp 5054 83
imp 2386 5055
imp 5056 83
imp 5048 5057
imp 5058 83
imp 5059 4986
imp 5047 5060
imp 692 289
= 4964 728
imp 5063 83
imp 2517 5064
imp 5065 83
imp 5066 83
all 5067
imp 5068 83
imp 698 5069
imp 5070 83
imp 5062 5071
imp 5072 83
imp 692 1260
= 716 728
imp 5075 83
all 5076
imp 5077 83
imp 5078 83
imp 506 5079
imp 5080 83
imp 698 5081
imp 5082 83
imp 5074 5083
imp 5084 83
imp 5085 508
imp 5073 5086
all 5087
= 439 2213
imp 5089 83
imp 437 5090
imp 5091 83
imp 5092 83
all 5093
imp 5094 83
imp 270 5095
imp 5096 83
imp 433 5097
imp 5098 83
= 1 728
imp 264 5100
= 272 2213
imp 5102 83
all 5103
imp 5104 83
imp 5105 83
imp 249 5106
imp 5107 83
imp 270 5108
imp 5109 83
imp 5101 5110
imp 5111 83
= 250 728
imp 5112 5113
imp 5099 5114
all 5115
all 5116
spec 536 111 906
spec 5117 17 5118
spec 5088 1 5119
spec 5061 5 5120
mp 4996 5121 906
mp 764 5122 906
subst 5027 111 5022 5036 5123
+ 1034 5
= 1 5026
= 5026 42
refl 300
law 5128
subst 5127 70 1034 4575 5129
subst 5126 300 5125 5130 5129
+ 5 1034
spec 982 1034 983
= 393 25
refl 3507
law 5135
subst 5134 70 1034 4575 5136
subst 5025 5132 5125 5133 5137
subst 5025 5125 300 5131 5138
subst 5025 300 5022 5124 5139
mp 5023 5024 5140
intro 5141
mp 542 5021 5142
intro 5143
mp 5020 906 5144
intro 5145
gen 5146
mp 4998 5013 5147
intro 5148
dne 5149
intro 5150
gen 5151
gen 5152
gen 5153
mp 549 4985 5154
intro 5155
imp 2381 264
+ 497 1
= 5158 471
imp 5159 83
imp 506 5160
imp 5161 83
imp 5162 83
all 5163
imp 5164 83
imp 2386 5165
imp 5166 83
imp 5157 5167
imp 5168 83
imp 5059 443
imp 5169 5170
imp 2386 5171
imp 5085 511
imp 5073 5173
imp 698 5174
all 5175
imp 5113 83
imp 249 5177
imp 5178 83
imp 5112 5179
imp 5099 5180
imp 270 5181
all 5182
all 5183
spec 530 111 906
spec 5184 17 5185
spec 5176 5 5186
spec 5172 1 5187
mp 270 5188 2994
mp 450 5189 906
mp 283 5190 906
mp 251 906 906
intro 5192
intro 5193
mp 253 5191 5194
intro 5195
dne 5196
mp 251 906 5197
intro 5198
+ 438 5
= 5200 1
spec 3 1 906
= 5200 13
= 438 1
= 438 1034
refl 69
law 5206
subst 5205 17 0 906 5207
subst 5204 675 0 3459 5208
refl 250
law 5210
subst 5203 69 0 5209 5211
subst 5201 2 1 5202 5212
subst 5201 1 111 3005 5213
mp 251 906 5214
intro 5215
mp 2746 5199 5216
intro 5217
dne 5218
intro 5219
intro 5220
gen 5221
gen 5222
gen 5223
gen 5224
mp 537 5156 5225
intro 5226
mp 447 906 906
intro 5228
intro 5229
mp 449 906 5230
intro 5231
dne 5232
mp 270 5233 906
= 5200 126
imp 5235 83
imp 2114 5236
imp 5237 83
* 471 126
+ 5239 1
= 5240 728
imp 5241 83
imp 2517 5242
imp 5243 83
= 5 17
imp 5245 83
imp 4379 5246
+ 497 5
= 5248 471
imp 5249 83
imp 702 5250
imp 5251 83
+ 5239 17
= 5253 728
imp 5254 83
imp 3041 5255
imp 5256 83
imp 2785 2837
imp 5257 5258
= 470 2213
imp 5260 83
all 5261
imp 5262 83
* 728 471
+ 5264 111
= 5265 2213
imp 5266 83
imp 5263 5267
imp 5268 83
= 471 5
imp 5270 4380
imp 5271 83
imp 2808 5272
imp 5269 5273
all 5274
* 2213 728
+ 5276 17
= 5277 2530
imp 5278 83
imp 2819 5279
imp 5280 83
= 728 5
imp 5282 514
imp 5283 83
imp 2834 5284
imp 5281 5285
all 5286
all 5287
spec 2866 111 2883
spec 5288 5 5289
spec 5275 1 5290
spec 5259 17 5291
mp 5252 5292 906
mp 2758 5293 906
mp 5245 906 906
intro 5295
intro 5296
mp 5247 5294 5297
intro 5298
dne 5299
subst 5244 5 17 5300 906
intro 5301
mp 2758 5302 2899
mp 502 906 5303
intro 5304
gen 5305
mp 2751 906 5306
intro 5307
dne 5308
intro 5309
mp 2752 5310 2913
intro 5311
mp 2114 5312 2921
intro 5313
mp 2386 2934 906
mp 2755 5314 5315
intro 5316
mp 440 906 906
intro 5318
intro 5319
mp 442 906 5320
intro 5321
dne 5322
mp 440 5317 5323
intro 5324
mp 437 906 906
intro 5326
intro 5327
mp 442 906 5328
intro 5329
dne 5330
mp 437 5325 5331
intro 5332
mp 443 5333 906
mp 5238 906 5334
intro 5335
gen 5336
mp 445 5234 5337
intro 5338
dne 5339
intro 5340
intro 5341
intro 5342
gen 5343
gen 5344
gen 5345
gen 5346
mp 531 5227 5347
intro 5348
= 471 192
imp 5350 83
all 5351
spec 220 126 906
spec 2250 126 2251
mp 2240 5354 2261
intro 2897
intro 5356
mp 501 906 5357
intro 5358
dne 5359
mp 496 5355 5360
mp 698 5353 5361
= 126 17
imp 512 83
imp 5363 5364
imp 5365 83
= 470 6
imp 5367 83
all 5368
imp 5369 83
* 192 126
+ 5371 111
= 5372 728
imp 5373 83
imp 5370 5374
imp 5375 83
* 192 17
+ 5377 5
= 5378 728
imp 5379 83
imp 172 5380
imp 5381 83
= 112 471
imp 5383 83
all 5384
imp 5385 83
= 3617 5
imp 5387 83
all 5388
imp 5389 83
= 8 728
imp 5391 83
all 5392
imp 5393 83
imp 5394 2809
imp 5390 5395
spec 213 126 906
spec 5396 17 5397
= 492 167
imp 5399 83
all 5400
imp 5401 83
* 6 111
+ 5403 17
= 5404 2213
+ 58 126
= 5406 2213
= 8 126
imp 5408 83
all 5409
imp 5410 83
imp 5407 5411
imp 5405 5412
imp 5402 5413
= 470 227
imp 5415 83
all 5416
imp 5417 83
* 167 5
+ 5419 111
= 5420 2530
* 167 1
+ 5422 471
= 5423 2530
imp 5424 203
imp 5421 5425
imp 5418 5426
all 5427
= 2770 469
imp 5429 83
all 5430
imp 5431 83
* 227 5
+ 5433 126
= 5434 2842
+ 232 17
= 5436 2842
imp 5437 203
imp 5435 5438
imp 5432 5439
all 5440
all 5441
= 478 2867
= 481 2867
imp 5444 203
imp 5443 5445
imp 476 5446
all 5447
all 5448
all 5449
v n11
= 478 5451
= 481 5451
imp 5453 203
imp 5452 5454
imp 476 5455
all 5456
all 5457
all 5458
all 5459
spec 490 728 906
spec 5460 1 5461
spec 5450 5 5462
spec 5442 111 5463
spec 5428 17 5464
spec 5414 126 5465
mp 172 5466 906
mp 5379 5467 906
mp 5373 5468 906
mp 4963 5398 5469
= 2770 167
imp 5471 83
all 5472
imp 5473 83
* 6 471
+ 5475 126
= 5476 2213
+ 58 17
= 5478 2213
imp 5479 5394
imp 5477 5480
imp 5474 5481
= 2793 227
imp 5483 83
all 5484
imp 5485 83
+ 5419 471
= 5487 2530
+ 5422 111
= 5489 2530
imp 5490 203
imp 5488 5491
imp 5486 5492
all 5493
s 2213
+ 5495 1
= 5496 469
imp 5497 83
all 5498
imp 5499 83
+ 5433 728
= 5501 2842
imp 5502 5438
imp 5500 5503
all 5504
all 5505
spec 5450 111 5462
spec 5506 5 5507
spec 5494 126 5508
spec 5482 17 5509
mp 5370 5510 906
mp 5373 5511 906
mp 5379 5512 906
mp 5386 5470 5513
mp 5363 906 5514
+ 5371 5
= 5372 5516
= 3955 42
imp 5518 5363
= 3606 13
imp 5520 5270
all 5521
spec 46 111 906
spec 5522 5 5523
spec 5519 5371 5524
= 5476 1
= 2213 1
= 5404 5478
refl 126
law 5529
subst 1260 126 17 5514 5530
refl 5378
law 5532
subst 5528 17 126 5531 5533
= 1 5404
subst 5535 5378 728 906 5533
subst 5527 5378 5516 5534 5536
subst 5526 728 5516 5537 906
mp 5517 5525 5538
mp 512 5515 5539
intro 5540
intro 5541
mp 5379 906 906
intro 5543
intro 5544
mp 5381 906 5545
intro 5546
dne 5547
mp 5379 5542 5548
intro 5549
mp 172 906 906
intro 5551
intro 5552
mp 5381 906 5553
intro 5554
dne 5555
mp 172 5550 5556
intro 5557
+ 4572 17
= 5559 2213
imp 5560 83
imp 1691 5561
imp 5562 83
subst 5563 471 192 906 906
mp 5382 5558 5564
intro 5565
mp 5373 906 906
intro 5567
intro 5568
mp 5375 906 5569
intro 5570
dne 5571
mp 5373 5566 5572
intro 5573
mp 5370 906 906
intro 5575
intro 5576
mp 5375 906 5577
intro 5578
dne 5579
mp 5370 5574 5580
intro 5581
= 2770 5
imp 5583 83
all 5584
imp 5585 83
+ 4646 126
= 5587 2213
imp 5588 83
imp 5586 5589
imp 5590 83
subst 5591 471 192 906 906
mp 5376 5582 5592
mp 5366 906 5593
intro 5594
gen 5595
mp 5352 5362 5596
intro 5597
dne 5598
intro 5599
intro 5600
gen 5601
gen 5602
gen 5603
gen 5604
gen 5605
gen 5606
mp 524 5349 5607
intro 5608
* 472 17
+ 5610 126
s 5611
+ 5612 1
= 5613 5611
imp 5614 83
all 5615
imp 5616 83
spec 180 478 906
* 472 5
+ 5619 111
+ 5620 1
= 5621 5611
imp 5622 83
all 5623
imp 5624 83
= 5613 5620
imp 5626 83
all 5627
imp 5628 83
* 2792 111
+ 5630 471
s 5631
+ 5632 1
* 2792 17
+ 5634 126
= 5633 5635
imp 5636 83
all 5637
imp 5638 83
+ 5635 1
= 5640 5
imp 5641 83
all 5642
imp 5643 83
= 5633 5
imp 5645 83
all 5646
imp 5647 83
imp 5644 5648
imp 5639 5649
* 5495 126
+ 5651 728
s 5652
+ 5653 1
= 5654 17
imp 5655 83
all 5656
imp 5657 83
= 5654 5
imp 5659 83
all 5660
imp 5661 83
imp 107 5662
imp 5658 5663
all 5664
s 478
spec 124 5666 906
spec 5665 481 5667
spec 5650 478 5668
+ 5610 472
+ 5670 1
= 5671 5620
imp 5672 83
all 5673
imp 5674 83
= 5613 5670
imp 5676 83
all 5677
imp 5678 83
+ 5630 2792
= 5633 5680
imp 5681 83
all 5682
imp 5683 83
+ 5680 1
= 5685 5
imp 5686 83
all 5687
imp 5688 83
imp 5689 5648
imp 5684 5690
+ 477 469
spec 5665 5692 5667
spec 5691 481 5693
+ 5610 469
+ 5695 1
= 5696 5670
imp 5697 83
all 5698
imp 5699 83
= 5613 5695
imp 5701 83
all 5702
imp 5703 83
+ 5630 472
= 5633 5705
imp 5706 83
all 5707
imp 5708 83
+ 5705 1
= 5710 5
imp 5711 83
all 5712
imp 5713 83
imp 5714 5648
imp 5709 5715
+ 477 227
spec 5665 5717 5667
spec 5716 5692 5718
= 5666 5717
= 5612 1
imp 5721 5648
spec 109 5666 906
spec 5722 5717 5723
= 1 5695
addS 477 111
law 5726
refl 5717
law 5728
subst 5725 5717 5666 5727 5729
mp 5720 5724 5730
mp 5704 5719 5731
+ 5610 1
= 5733 5610
imp 5734 83
all 5735
imp 5736 83
+ 5630 1
= 5738 5630
imp 5739 83
all 5740
imp 5741 83
+ 5630 5
= 5710 5743
imp 5744 83
all 5745
imp 5746 83
imp 5586 5747
imp 5742 5748
+ 5651 1
= 5750 5651
imp 5751 83
all 5752
imp 5753 83
+ 5651 17
+ 5755 1
+ 5651 5
= 5756 5757
imp 5758 83
all 5759
imp 5760 83
imp 107 5761
imp 5754 5762
all 5763
s 2530
* 5765 471
+ 5766 1
= 5767 111
imp 5768 83
all 5769
imp 5770 83
+ 5766 17
+ 5772 1
= 5773 134
imp 5774 83
all 5775
imp 5776 83
imp 107 5777
imp 5771 5778
all 5779
all 5780
spec 143 477 906
spec 5781 477 5782
spec 5764 227 5783
spec 5749 469 5784
spec 91 477 906
mp 5737 5785 5786
mp 476 5787 906
mp 5700 5732 5788
mp 5679 5694 5789
+ 5619 1
= 5791 5620
imp 5792 83
all 5793
imp 5794 83
= 5671 5619
imp 5796 83
all 5797
imp 5798 83
= 5685 5634
imp 5800 83
all 5801
imp 5802 83
+ 5634 1
= 5804 5
imp 5805 83
all 5806
imp 5807 83
imp 5808 5689
imp 5803 5809
+ 5651 5495
+ 5811 1
= 5812 17
imp 5813 83
all 5814
imp 5815 83
= 5812 5
imp 5817 83
all 5818
imp 5819 83
imp 107 5820
imp 5816 5821
all 5822
spec 124 5692 906
spec 5823 480 5824
spec 5810 481 5825
* 472 167
+ 5827 1
= 5828 5619
imp 5829 83
all 5830
imp 5831 83
= 5671 5827
imp 5833 83
all 5834
imp 5835 83
* 2792 227
= 5685 5837
imp 5838 83
all 5839
imp 5840 83
+ 5837 1
= 5842 5
imp 5843 83
all 5844
imp 5845 83
imp 5846 5689
imp 5841 5847
* 469 6
spec 5823 5849 5824
spec 5848 480 5850
= 5692 5849
= 5670 1
imp 5853 5689
spec 109 5692 906
spec 5854 5849 5855
= 1 5827
mulS 469 5
law 5858
refl 5849
law 5860
subst 5857 5849 5692 5859 5861
mp 5852 5856 5862
mp 5836 5851 5863
= 2770 472
imp 5865 83
all 5866
imp 5867 83
= 2793 2792
imp 5869 83
all 5870
imp 5871 83
* 2792 5
= 5842 5873
imp 5874 83
all 5875
imp 5876 83
imp 1691 5877
imp 5872 5878
= 5496 5495
imp 5880 83
all 5881
imp 5882 83
* 5495 17
+ 5884 1
* 5495 5
= 5885 5886
imp 5887 83
all 5888
imp 5889 83
imp 107 5890
imp 5883 5891
all 5892
+ 5765 1
= 5894 111
imp 5895 83
all 5896
imp 5897 83
* 5765 17
+ 5899 1
= 5900 147
imp 5901 83
all 5902
imp 5903 83
imp 107 5904
imp 5898 5905
all 5906
all 5907
spec 156 469 906
spec 5908 469 5909
spec 5893 6 5910
spec 5879 1 5911
spec 91 469 906
mp 5868 5912 5913
mp 185 5914 906
mp 5832 5864 5915
mp 5799 5826 5916
= 481 481
spec 5793 17 906
refl 481
law 5920
mp 5918 5919 5921
intro 5922
mp 5795 5917 5923
mp 5675 5790 5924
mp 5629 5669 5925
= 481 478
= 5620 1
imp 5928 5644
spec 109 481 906
spec 5929 478 5930
= 1 5611
refl 478
law 5933
subst 5932 478 471 906 5934
subst 5928 471 478 5935 906
mp 5927 5931 5936
mp 5625 5926 5937
mp 5617 5618 5938
intro 5939
mp 185 5940 1725
intro 5941
dne 5942
intro 5943
intro 5944
intro 5945
gen 5946
gen 5947
gen 5948
gen 5949
gen 5950
gen 5951
mp 491 5609 5952
intro 5953
imp 322 83
spec 209 1 906
spec 208 5 5956
imp 4163 4008
spec 205 5 906
spec 5958 1 5959
mp 199 5960 906
mp 203 5957 5961
spec 4933 1 4934
subst 322 1 5 906 1317
mp 103 5963 5964
mp 107 906 5965
intro 5966
mp 5955 5962 5967
intro 5968
gen 5969
gen 5970
mp 468 5954 5971
intro 5972
= 250 126
imp 5974 83
imp 249 5975
imp 5976 83
imp 5977 83
all 5978
imp 5979 83
imp 5980 83
all 5981
imp 5982 83
imp 219 5983
spec 262 5 906
spec 5984 1 5985
mp 219 5986 4879
imp 4998 83
imp 511 83
all 5989
imp 5990 83
imp 2386 5991
imp 5992 83
imp 2382 5993
imp 5994 83
imp 5995 83
all 5996
imp 5997 83
spec 5996 5 906
imp 443 5169
imp 511 5073
all 6001
imp 5179 5099
all 6003
all 6004
spec 454 111 906
spec 6005 17 6006
spec 6002 5 6007
spec 6000 1 6008
mp 254 6009 906
mp 450 5999 6010
intro 6011
mp 5998 906 6012
intro 6013
gen 6014
mp 256 906 6015
intro 6016
dne 6017
mp 5988 906 6018
intro 6019
gen 6020
mp 259 5987 6021
intro 6022
dne 6023
mp 463 906 6024
intro 6025
imp 190 2660
+ 2715 1
= 6028 17
imp 6029 83
imp 299 6030
imp 6031 83
imp 6032 83
all 6033
imp 6034 83
imp 219 6035
imp 6036 83
imp 6027 6037
imp 6038 83
spec 461 0 906
mp 6027 906 2712
spec 1931 1 1932
mp 219 6042 906
mp 1929 6043 4387
intro 6044
dne 6045
intro 6046
mp 6036 6041 6047
intro 6048
mp 6039 6040 6049
intro 6050
mp 463 906 6051
intro 6052
mp 191 6026 6053
intro 6054
dne 6055
gen 6056
gen 6057
mp 465 5973 6058
intro 6059
spec 1931 17 1932
= 215 167
imp 6062 83
all 6063
imp 6064 83
imp 185 219
imp 6065 6066
spec 953 192 954
spec 6067 17 6068
spec 2257 1 2258
mp 96 6070 4874
mp 225 6069 6071
mp 249 906 906
intro 6073
intro 6074
mp 253 906 6075
intro 6076
dne 6077
mp 249 6072 6078
mp 270 6061 6079
refl 17
law 6081
subst 265 17 0 906 6082
mp 2987 6080 6083
intro 6084
dne 6085
intro 6086
mp 433 906 6087
spec 444 1 906
mp 254 6089 906
intro 6090
intro 6091
mp 447 6088 6092
intro 6093
intro 6094
gen 6095
gen 6096
gen 6097
gen 6098
mp 455 6060 6099
intro 6100
= 643 4071
imp 6102 83
all 6103
imp 6104 83
imp 6105 83
all 6106
imp 6107 83
= 2148 3068
imp 6109 83
all 6110
imp 6111 83
imp 6112 83
all 6113
imp 6114 83
spec 6113 1 906
= 412 410
spec 6103 5 906
+ 126 2775
= 1 6119
refl 410
law 6121
subst 6120 410 412 906 6122
mp 6117 6118 6123
intro 6124
mp 6105 6116 6125
intro 6126
mp 6115 906 6127
intro 6128
gen 6129
mp 415 906 6130
intro 6131
dne 6132
mp 6108 906 6133
intro 6134
gen 6135
mp 418 906 6136
intro 6137
dne 6138
intro 6139
gen 6140
gen 6141
gen 6142
mp 432 6101 6143
intro 6144
= 411 111
imp 6146 83
all 6147
imp 6148 83
+ 111 145
= 411 6150
imp 6151 83
all 6152
imp 6153 83
= 411 145
imp 6155 83
all 6156
imp 6157 83
= 565 4261
imp 6159 83
all 6160
imp 6161 83
= 565 126
imp 6163 83
all 6164
imp 6165 83
imp 6162 6166
imp 4305 6167
= 731 18
imp 6169 83
all 6170
imp 6171 83
= 731 17
imp 6173 83
all 6174
imp 6175 83
imp 6172 6176
imp 4346 6177
all 6178
spec 391 111 906
spec 6179 17 6180
spec 6168 147 6181
= 147 147
spec 6156 5 906
refl 147
law 6185
mp 6183 6184 6186
intro 6187
mp 6158 6182 6188
= 271 393
spec 6152 1 906
= 409 1
= 1 6150
refl 393
law 6194
subst 6193 393 394 906 6195
+ 0 409
= 1 6197
= 6197 1
+ 0 4572
spec 3 4572 906
= 6197 2
* 1 126
= 411 6203
spec 66 111 906
spec 6204 1 6205
refl 394
law 6207
subst 6202 271 4572 6206 6208
subst 6199 6200 4572 6201 6209
subst 6198 394 4572 6210 6208
subst 6192 4572 394 6211 6206
subst 6192 394 393 6196 6212
mp 6190 6191 6213
intro 6214
mp 6154 6189 6215
mp 6149 906 6216
intro 6217
gen 6218
mp 397 906 6219
intro 6220
dne 6221
mp 374 906 6222
intro 6223
gen 6224
mp 400 906 6225
intro 6226
dne 6227
intro 6228
gen 6229
gen 6230
mp 408 6145 6231
intro 6232
= 271 4100
imp 6234 83
all 6235
imp 6236 83
= 411 17
imp 6238 83
all 6239
imp 6240 83
= 411 18
imp 6242 83
all 6243
imp 6244 83
imp 6245 2631
imp 6241 6246
= 565 17
imp 6248 83
all 6249
imp 6250 83
= 565 18
imp 6252 83
all 6253
imp 6254 83
imp 6255 4305
imp 6251 6256
all 6257
spec 386 17 906
spec 6258 1 6259
spec 6247 5 6260
mp 382 6261 906
spec 982 1 983
subst 2631 8 13 6263 906
mp 6237 6262 6264
intro 6265
intro 6266
gen 6267
gen 6268
gen 6269
mp 392 6233 6270
intro 6271
= 411 596
imp 6273 83
all 6274
= 565 111
imp 6276 83
all 6277
imp 6278 83
+ 4474 1
= 6280 126
imp 6281 83
all 6282
imp 6283 83
spec 86 126 906
subst 4346 0 17 6083 6285
intro 6286
= 112 0
imp 6288 83
all 6289
imp 6290 83
spec 369 17 906
+ 0 126
= 4204 6293
imp 6294 83
all 6295
imp 6296 83
+ 0 5
= 4679 6298
imp 6299 83
all 6300
imp 6301 83
= 127 0
imp 6303 83
all 6304
imp 6305 83
imp 6302 6306
+ 4274 1
= 6308 18
imp 6309 83
all 6310
imp 6311 83
imp 6312 4859
all 6313
spec 165 17 906
spec 6314 0 6315
spec 6307 111 6316
= 6280 6293
imp 6318 83
all 6319
imp 6320 83
= 4204 4474
imp 6322 83
all 6323
imp 6324 83
+ 471 126
= 4218 6326
imp 6327 83
all 6328
imp 6329 83
+ 6326 1
= 6331 5
imp 6332 83
all 6333
imp 6334 83
imp 6335 4230
imp 6330 6336
+ 0 111
spec 4245 596 4246
spec 6337 6338 6339
= 564 596
= 4203 1
imp 6342 4230
spec 109 564 906
spec 6343 596 6344
= 1 4474
spec 3956 17 3957
refl 596
law 6348
subst 6346 596 564 6347 6349
mp 6341 6345 6350
mp 6325 6340 6351
= 127 6293
imp 6353 83
all 6354
imp 6355 83
= 6331 471
imp 6357 83
all 6358
imp 6359 83
imp 4260 6335
imp 6360 6361
+ 728 471
+ 6363 1
= 6364 17
imp 6365 83
all 6366
imp 6367 83
= 6364 5
imp 6369 83
all 6370
imp 6371 83
imp 107 6372
imp 6368 6373
all 6374
spec 124 596 906
spec 6375 111 6376
spec 6362 6338 6377
mp 6284 6378 906
= 111 6338
imp 2786 4260
spec 109 111 906
spec 6381 6338 6382
= 1 6293
spec 3 111 906
refl 6338
law 6386
subst 6384 6338 111 6385 6387
mp 6380 6383 6388
mp 6356 6379 6389
mp 6321 6352 6390
mp 6297 6317 6391
mp 6291 6292 6392
mp 264 6287 6393
intro 6394
= 2781 126
imp 6396 83
all 6397
imp 6398 83
= 6280 562
imp 6400 83
all 6401
imp 6402 83
= 6331 4630
imp 6404 83
all 6405
imp 6406 83
+ 4630 1
= 6408 5
imp 6409 83
all 6410
imp 6411 83
imp 6412 6335
imp 6407 6413
spec 6375 411 6376
spec 6414 111 6415
= 596 411
= 4474 1
imp 6418 6335
spec 109 596 906
spec 6419 411 6420
= 1 562
refl 411
law 6423
subst 6422 411 596 906 6424
mp 6417 6421 6425
mp 6403 6416 6426
= 4964 126
imp 6428 83
all 6429
imp 6430 83
= 2781 2775
imp 6432 83
all 6433
imp 6434 83
= 6408 2798
imp 6436 83
all 6437
imp 6438 83
+ 2798 1
= 6440 5
imp 6441 83
all 6442
imp 6443 83
imp 6444 6412
imp 6439 6445
+ 3563 1
= 6447 17
imp 6448 83
all 6449
imp 6450 83
= 6447 5
imp 6452 83
all 6453
imp 6454 83
imp 107 6455
imp 6451 6456
all 6457
spec 124 411 906
spec 6458 409 6459
spec 6446 111 6460
= 3617 728
imp 6462 83
all 6463
imp 6464 83
= 6408 729
imp 6466 83
all 6467
imp 6468 83
imp 107 6469
imp 6465 6470
= 3865 2213
imp 6472 83
all 6473
imp 6474 83
+ 3571 1
= 6476 2531
imp 6477 83
all 6478
imp 6479 83
imp 107 6480
imp 6475 6481
all 6482
= 3920 111
imp 6484 83
all 6485
imp 6486 83
+ 3568 1
= 6488 147
imp 6489 83
all 6490
imp 6491 83
imp 107 6492
imp 6487 6493
all 6494
all 6495
spec 156 126 906
spec 6496 126 6497
spec 6483 1 6498
spec 6471 5 6499
spec 91 126 906
mp 4271 6500 6501
mp 203 6502 5961
mp 6435 6461 6503
= 409 111
= 2775 1
imp 6506 6444
spec 109 409 906
spec 6507 111 6508
mp 6505 6509 906
mp 6431 6504 6510
mp 6399 6427 6511
mp 6284 6395 6512
mp 6279 906 6513
intro 6514
= 731 126
imp 6516 83
all 6517
imp 6518 83
spec 6517 1 906
= 4071 4474
+ 1 729
= 6522 3955
= 729 126
imp 6523 6524
+ 1 3571
= 6526 13
= 3571 5
imp 6527 6528
all 6529
spec 46 565 906
spec 6530 111 6531
spec 6525 126 6532
= 730 1
+ 2775 565
+ 2798 729
= 6536 1
* 471 25
* 728 134
= 6539 1
= 6539 731
refl 6538
law 6542
subst 6541 25 5 906 6543
subst 6540 562 4474 906 6544
= 1 6539
* 728 112
+ 2798 731
= 6547 6548
* 2213 8
+ 2531 2533
= 6550 6551
all 6552
spec 74 471 906
spec 6553 17 6554
spec 6549 1 6555
subst 6546 6538 6535 6556 6543
subst 6537 6538 4474 6545 6557
= 730 6522
= 1 2798
refl 2775
law 6561
subst 6560 2775 126 906 6562
refl 4071
law 6564
subst 6559 126 2775 6563 6565
subst 6534 6535 4474 6558 6566
mp 6521 6533 6567
mp 6276 6520 6568
intro 6569
mp 6519 906 6570
intro 6571
gen 6572
mp 106 906 6573
intro 6574
dne 6575
mp 6279 906 6576
intro 6577
mp 199 6515 6578
intro 6579
dne 6580
mp 6279 906 6581
intro 6582
gen 6583
mp 6275 906 6584
intro 6585
dne 6586
mp 6241 906 6587
intro 6588
gen 6589
mp 373 906 6590
intro 6591
dne 6592
intro 6593
intro 6594
gen 6595
gen 6596
gen 6597
mp 387 6272 6598
intro 6599
spec 213 1 906
spec 212 0 6601
mp 368 6602 906
mp 96 6603 4874
intro 6604
gen 6605
mp 370 6600 6606
intro 6607
spec 1862 1 906
subst 290 5 350 906 1375
= 1002 1
= 1006 1
+ 1 55
= 1010 8
spec 56 1 906
refl 6613
law 6616
subst 6614 55 1 6615 6617
+ 1 1005
= 1006 6619
refl 1024
law 6621
subst 6620 55 1 6615 6622
subst 6612 6613 350 6618 6623
spec 1025 1 1031
subst 6611 1024 350 6624 6625
= 843 64
subst 6627 320 1001 1051 1808
subst 1728 1023 350 6626 6628
subst 1728 350 5 6610 6629
mp 355 6609 6630
intro 6631
mp 1864 906 6632
intro 6633
gen 6634
mp 353 906 6635
intro 6636
dne 6637
intro 6638
mp 359 906 6639
spec 1370 1 906
subst 1806 332 5 906 1808
subst 513 332 350 6629 6642
mp 351 6641 6643
intro 6644
mp 1372 906 6645
intro 6646
gen 6647
mp 357 906 6648
intro 6649
dne 6650
intro 6651
mp 360 6640 6652
intro 6653
gen 6654
mp 364 6608 6655
intro 6656
= 8 51
imp 6658 83
all 6659
imp 6660 83
spec 212 51 6601
spec 318 1 906
spec 317 51 6663
mp 341 906 906
intro 6665
intro 6666
mp 343 906 6667
intro 6668
dne 6669
spec 225 51 906
mp 327 6670 6671
mp 331 906 906
intro 6673
intro 6674
mp 339 6672 6675
intro 6676
dne 6677
mp 331 6664 6678
mp 6661 6662 6679
mp 219 6680 4879
intro 6681
intro 6682
gen 6683
gen 6684
mp 349 6657 6685
intro 6686
+ 979 1
= 6688 977
imp 6689 83
all 6690
imp 6691 83
= 4679 18
imp 6693 83
all 6694
imp 6695 83
imp 6696 4193
all 6697
spec 165 5 906
spec 6698 1 6699
spec 163 51 6700
= 168 977
imp 6702 83
all 6703
imp 6704 83
= 6688 167
imp 6706 83
all 6707
imp 6708 83
+ 111 51
+ 6710 1
= 6711 227
imp 6712 83
all 6713
imp 6714 83
= 6711 5
imp 6716 83
all 6717
imp 6718 83
imp 1691 6719
imp 6715 6720
+ 126 51
+ 6722 1
= 6723 17
imp 6724 83
all 6725
imp 6726 83
= 6723 5
imp 6728 83
all 6729
imp 6730 83
imp 107 6731
imp 6727 6732
all 6733
spec 124 977 906
spec 6734 6 6735
spec 6721 998 6736
= 977 6
imp 1577 6719
spec 109 977 906
spec 6739 6 6740
= 1 167
refl 6
law 6743
subst 6742 6 914 1594 6744
subst 1577 914 6 6745 984
mp 6738 6741 6746
mp 6709 6737 6747
= 7 977
imp 6749 83
all 6750
imp 6751 83
imp 185 1691
imp 5402 6753
spec 4048 192 4049
spec 6754 998 6755
mp 172 6756 906
= 192 998
= 6 1
imp 6759 185
spec 109 192 906
spec 6760 998 6761
= 1 977
spec 15 1 906
spec 14 51 6764
refl 998
law 6766
subst 6763 998 215 6765 6767
= 977 1
s 2725
= 1579 192
add0 1
law 6772
refl 6770
law 6774
subst 6771 2725 1 6773 6775
addS 1 0
law 6777
subst 6769 6770 192 6776 6778
subst 6763 998 192 6779 6767
subst 6759 998 215 6765 6780
subst 6759 215 998 6768 6781
mp 6758 6762 6782
mp 6752 6757 6783
mp 6705 6748 6784
mp 6692 6701 6785
intro 6786
gen 6787
gen 6788
mp 319 6687 6789
intro 6790
imp 283 83
all 6792
imp 6793 83
imp 5059 83
all 6795
imp 6796 83
spec 6795 1 906
imp 443 5059
imp 511 5085
all 6800
imp 5179 5112
all 6802
all 6803
spec 287 111 906
spec 6804 17 6805
spec 6801 5 6806
spec 6799 1 6807
mp 254 6808 906
mp 283 6798 6809
intro 6810
mp 6797 906 6811
intro 6812
gen 6813
mp 256 906 6814
intro 6815
dne 6816
mp 6794 906 6817
intro 6818
gen 6819
mp 259 5987 6820
intro 6821
dne 6822
mp 314 906 6823
intro 6824
= 5 5
imp 190 6826
+ 59 17
= 6828 17
imp 6829 83
all 6830
imp 6831 83
imp 6832 83
imp 185 6833
imp 6834 83
imp 219 6835
imp 6836 83
imp 6827 6837
imp 6838 83
spec 312 5 906
intro 1375
mp 6827 906 6841
mp 6836 6842 6047
intro 6843
mp 6839 6840 6844
intro 6845
mp 314 906 6846
intro 6847
mp 191 6825 6848
intro 6849
dne 6850
gen 6851
gen 6852
mp 316 6791 6853
intro 6854
mp 266 906 6087
mp 249 906 6078
spec 274 5 906
mp 253 906 5194
intro 6859
dne 6860
mp 251 6858 6861
intro 6862
mp 276 6857 6863
intro 6864
intro 6865
mp 280 6856 6866
intro 6867
intro 6868
gen 6869
gen 6870
gen 6871
gen 6872
mp 288 6855 6873
intro 6874
spec 220 1 906
mp 219 6876 906
imp 4992 83
all 6878
imp 6879 83
imp 5004 83
all 6881
imp 6882 83
subst 290 5 192 906 1375
= 7 167
imp 6885 83
all 6886
imp 6887 83
+ 5422 5
= 6889 126
imp 6890 83
all 6891
imp 6892 83
imp 6893 83
imp 6888 6894
imp 6895 83
imp 6896 83
all 6897
spec 244 1 906
spec 243 17 6899
= 7 469
imp 6901 83
all 6902
imp 6903 83
+ 5433 1
= 6905 471
imp 6906 83
imp 6904 6907
imp 6908 83
imp 6909 83
all 6910
imp 6911 83
imp 6912 83
all 6913
imp 6914 83
= 7 472
imp 6916 83
all 6917
imp 6918 83
+ 477 1
= 6920 728
imp 6921 83
imp 6919 6922
imp 6923 83
imp 6924 83
all 6925
imp 6926 83
imp 6927 83
all 6928
imp 6929 83
spec 6928 1 906
= 168 227
imp 6932 83
all 6933
imp 6934 83
imp 6935 6891
imp 6936 83
spec 6910 5 906
mp 6935 906 906
mp 6890 6939 906
intro 6940
mp 6937 6938 6941
intro 6942
mp 6912 6931 6943
intro 6944
mp 6930 906 6945
intro 6946
gen 6947
mp 6892 906 6948
intro 6949
dne 6950
intro 6951
mp 6893 906 906
intro 6953
intro 6954
mp 6895 906 6955
intro 6956
dne 6957
mp 6893 6952 6958
intro 6959
mp 6888 906 906
intro 6961
intro 6962
mp 6895 906 6963
intro 6964
dne 6965
mp 6888 6960 6966
intro 6967
mp 6896 6968 906
mp 6915 906 6969
intro 6970
gen 6971
mp 6898 6900 6972
intro 6973
dne 6974
subst 6883 192 5 6884 6975
mp 6880 906 6976
intro 6977
gen 6978
mp 195 6877 6979
intro 6980
dne 6981
intro 6982
gen 6983
gen 6984
mp 263 6875 6985
intro 6986
= 233 167
imp 6988 83
all 6989
imp 6990 83
imp 6991 83
imp 231 6992
imp 6993 83
imp 6994 83
all 6995
imp 6996 83
imp 243 6997
all 6998
= 6889 0
imp 7000 83
all 7001
imp 7002 83
imp 7003 83
imp 6888 7004
imp 7005 83
imp 7006 83
all 7007
imp 7008 83
ind 243
+ 58 0
= 7011 0
imp 7012 83
all 7013
imp 7014 83
imp 7015 83
imp 225 7016
imp 7017 83
spec 7007 0 906
spec 225 1 906
mp 225 906 7020
* 192 0
+ 7022 0
= 7023 0
spec 7013 0 906
* 6 0
+ 7026 0
= 7027 1
mul0 192
law 7029
add0 7022
law 7031
subst 7028 7022 0 7030 7032
mp 7024 7025 7033
intro 7034
mp 7015 7021 7035
intro 7036
mp 7018 7019 7037
intro 7038
mp 7009 7010 7039
+ 480 5
= 7041 227
imp 7042 83
all 7043
imp 7044 83
imp 7045 83
imp 6904 7046
imp 7047 83
imp 7048 83
all 7049
imp 7050 83
mp 237 906 906
intro 7052
intro 7053
mp 239 906 7054
intro 7055
dne 7056
* 472 1
+ 7058 5
= 7059 469
imp 7060 83
all 7061
imp 7062 83
imp 7063 83
imp 6919 7064
imp 7065 83
imp 7066 83
all 7067
imp 7068 83
= 6 227
imp 7070 83
s 167
+ 7072 1
= 7073 469
imp 7074 83
all 7075
imp 7076 83
+ 480 167
= 7078 227
imp 7079 83
all 7080
imp 7081 83
imp 7082 83
imp 7077 7083
imp 7084 83
spec 7067 6 906
= 168 469
imp 7087 83
all 7088
imp 7089 83
imp 1575 83
s 227
+ 7092 1
= 7093 5
imp 7094 83
all 7095
imp 7096 83
imp 7091 7097
imp 1691 7098
spec 209 6 906
spec 7099 227 7100
mp 7090 7101 906
mp 7071 7102 906
mp 7077 906 7103
+ 232 6
= 7105 167
spec 7080 1 906
+ 477 167
= 7108 1
s 233
+ 477 17
s 7111
= 7112 192
refl 7110
law 7114
subst 7113 233 17 906 7115
addS 232 5
law 7117
subst 7109 7110 167 7116 7118
mp 7106 7107 7119
intro 7120
mp 7082 7104 7121
intro 7122
mp 7085 7086 7123
intro 7124
mp 7069 906 7125
intro 7126
+ 480 0
= 7128 227
imp 7129 83
all 7130
imp 7131 83
imp 7132 83
imp 2244 7133
imp 7134 83
spec 7067 0 906
spec 225 111 906
mp 2244 906 7137
* 227 192
+ 7139 0
= 7140 167
spec 7130 192 906
+ 5849 0
= 7143 1
+ 232 227
= 5692 1
+ 64 1
+ 64 167
= 7147 7148
= 1 469
subst 6742 6 227 906 6744
refl 227
law 7152
subst 7150 227 6 7151 7153
+ 58 6
refl 7155
law 7156
subst 7149 6 227 7154 7157
subst 7146 7105 167 7119 7158
mulS 227 1
law 7160
add0 7139
law 7162
subst 7144 7139 7145 7161 7163
subst 7144 7145 167 7159 7164
mp 7141 7142 7165
intro 7166
mp 7132 7138 7167
intro 7168
mp 7135 7136 7169
intro 7170
mp 7069 906 7171
intro 7172
mp 7071 7127 7173
intro 7174
dne 7175
mp 7069 906 7176
intro 7177
gen 7178
mp 236 7057 7179
intro 7180
dne 7181
intro 7182
mp 231 906 906
intro 7184
intro 7185
mp 239 906 7186
intro 7187
dne 7188
mp 231 7183 7189
mp 7051 906 7190
intro 7191
gen 7192
mp 242 906 7193
intro 7194
dne 7195
intro 7196
gen 7197
mp 6999 7040 7198
gen 7199
mp 245 6987 7200
intro 7201
gen 6071
mp 226 7202 7203
intro 7204
spec 197 1 906
mp 191 7206 6045
intro 7207
gen 7208
mp 221 7205 7209
intro 7210
spec 4048 1 4049
spec 4102 5 7212
imp 514 1691
imp 120 7214
spec 209 5 906
spec 7215 1 7216
mp 107 7217 906
mp 186 7218 906
mp 185 7213 7219
mp 203 7220 906
mp 4127 4128 7221
intro 7222
dne 7223
intro 7224
intro 7225
gen 7226
gen 7227
mp 214 7211 7228
intro 7229
mp 191 7206 906
= 470 111
imp 7232 83
all 7233
imp 7234 83
spec 7233 1 906
+ 469 5
= 7237 1
= 1 132
refl 134
law 7240
subst 7239 134 17 906 7241
subst 265 17 134 7242 6082
= 7237 127
+ 51 3662
+ 111 192
+ 126 6
= 1 7247
= 7247 1
+ 111 215
+ 126 914
= 7251 1
+ 51 112
+ 51 4261
= 7254 215
spec 3956 1 3957
refl 7253
law 7257
subst 7255 112 3662 7256 7258
+ 126 215
+ 51 127
= 7260 7261
+ 471 8
+ 5 3605
= 7263 7264
all 7265
spec 34 111 906
spec 7266 51 7267
spec 7262 1 7268
subst 7252 7253 7245 7259 7269
= 7247 127
refl 7246
law 7272
subst 7271 192 215 6781 7273
subst 7249 7250 7245 7270 7274
subst 7248 7246 7245 7275 7273
+ 51 111
+ 7277 1
+ 51 126
+ 7279 5
= 7280 1
+ 7279 1
= 7282 7261
spec 1519 111 1520
spec 7283 1 7284
subst 7281 7253 7245 7259 7285
= 7237 13
= 469 1
spec 3956 51 3957
= 1 6722
= 6722 1
s 3455
s 4515
= 7293 192
refl 7292
law 7295
subst 7294 3455 111 3457 7296
addS 111 0
law 7298
subst 7291 7292 227 7297 7299
refl 6710
law 7301
subst 7290 6710 227 7300 7302
subst 7288 6710 7277 7289 7303
refl 492
law 7305
subst 7287 227 7277 7304 7306
subst 7238 7278 7245 7286 7307
subst 7238 7245 7246 7276 7308
subst 7244 192 5 6884 7309
subst 7238 134 17 7243 7310
mp 2107 7236 7311
intro 7312
mp 7235 906 7313
intro 7314
gen 7315
mp 195 7231 7316
intro 7317
dne 7318
mp 2110 906 7319
intro 7320
= 111 112
subst 7322 0 1 4387 4393
subst 4379 25 5 906 7323
mp 37 906 7324
intro 7325
dne 7326
mp 2110 906 7327
intro 7328
mp 191 7321 7329
intro 7330
dne 7331
mp 2110 906 7332
intro 7333
gen 7334
mp 106 906 7335
intro 7336
dne 7337
intro 7338
intro 7339
gen 7340
gen 7341
mp 210 7230 7342
intro 7343
imp 185 83
= 8 167
imp 7346 83
all 7347
imp 7348 83
imp 7345 7349
all 7350
imp 205 7351
all 7352
imp 96 83
imp 7354 368
all 7355
ind 205
mp 96 906 4874
intro 7358
dne 7359
intro 7360
gen 7361
mp 7356 7357 7362
= 25 227
imp 7364 83
all 7365
imp 7366 83
= 8 469
imp 7368 83
all 7369
imp 7370 83
spec 174 1 906
spec 173 17 7372
imp 4039 83
imp 7374 5411
spec 7375 1 906
imp 4039 5370
spec 174 17 906
spec 7377 1 7378
mp 120 7379 906
subst 2248 192 5 6884 7380
mp 2110 906 7381
intro 7382
mp 4163 7376 7383
mp 4008 7373 7384
subst 7371 192 5 6884 7385
mp 7367 906 7386
intro 7387
gen 7388
mp 195 7231 7389
intro 7390
dne 7391
mp 7349 906 7392
intro 7393
= 8 227
imp 7395 83
all 7396
imp 7397 83
spec 96 6 906
subst 7398 0 1 4387 7399
mp 7349 906 7400
intro 7401
mp 191 7394 7402
intro 7403
dne 7404
intro 7405
gen 7406
intro 7407
gen 7408
mp 7353 7363 7409
mp 206 7344 7410
intro 7411
= 192 0
imp 7413 83
= 6 192
imp 7415 83
all 7416
imp 7417 83
imp 7414 7418
imp 197 7419
all 7420
imp 2660 83
= 0 192
imp 7423 83
all 7424
imp 7425 83
imp 7422 7426
ind 197
mp 2660 906 2711
intro 7429
dne 7430
intro 7431
mp 7427 7428 7432
= 192 192
spec 7416 1 906
refl 192
law 7436
mp 7434 7435 7437
intro 7438
intro 7439
intro 7440
gen 7441
mp 7421 7433 7442
mp 198 7412 7443
intro 7444
mp 185 7213 906
spec 109 1 906
spec 108 5 7447
mp 322 7448 3426
mp 203 7446 7449
mp 4127 4128 7450
intro 7451
intro 7452
gen 7453
gen 7454
mp 189 7445 7455
intro 7456
nz 1
law 7458
+ 5 192
= 7460 1578
+ 1 6
= 7462 2725
= 6 0
imp 7463 7464
+ 1 167
= 7466 13
= 167 5
imp 7467 7468
all 7469
spec 46 192 906
spec 7470 0 7471
spec 7465 5 7472
+ 17 6
= 7474 1
+ 167 5
= 7476 1
subst 7477 5 1578 4486 906
+ 51 13
= 1 7476
+ 1501 5
= 7481 1
+ 51 18
= 7483 215
refl 1517
law 7485
subst 7484 8 13 6263 7486
spec 1515 1 1521
subst 7482 1517 7479 7487 7488
= 7476 13
refl 7
law 7491
subst 7490 6 914 1594 7492
subst 7477 1516 7479 7489 7493
subst 7480 7 7479 7494 7492
+ 5 215
+ 17 914
= 7497 1
spec 969 1 975
subst 7498 1517 7479 7487 7499
= 7474 25
refl 7460
law 7502
subst 7501 192 215 6781 7503
subst 7475 7496 7479 7500 7504
subst 7475 7479 7 7495 7505
subst 7475 7 1578 7478 7506
mp 7461 7473 7507
mp 7413 7459 7508
mp 83 906 7509
intro 7510
gen 7511
mp 178 906 7512
intro 7513
dne 7514
intro 7515
gen 7516
mp 181 7457 7517
intro 7518
spec 5400 1 906
+ 227 5
= 7521 192
subst 290 5 25 4365 1375
= 7521 1
+ 51 42
s 25
s 134
= 1 7527
= 7527 1
+ 42 51
+ 623 51
= 7531 1
+ 1 1501
= 7496 1517
spec 34 1 906
spec 33 51 7535
spec 7534 17 7536
+ 1 979
+ 5 6710
= 7539 8
spec 3663 51 3664
refl 7538
law 7542
subst 7540 979 1501 7541 7543
= 4129 971
spec 23 1 906
spec 22 17 7546
spec 7545 51 7547
subst 7532 7538 7533 7544 7548
subst 7532 7533 7525 7537 7549
s 42
= 1 7531
+ 42 0
s 7553
+ 623 0
s 7555
= 7556 192
add0 42
law 7558
refl 7554
law 7560
subst 7557 7553 42 7559 7561
addS 42 0
law 7563
subst 7532 7554 7551 7562 7564
refl 7530
law 7566
subst 7552 7530 7551 7565 7567
= 7527 192
refl 7526
law 7570
subst 7569 25 42 3665 7571
subst 7529 7551 7530 7568 7572
subst 7529 7530 7525 7550 7573
subst 7528 7526 7525 7574 7571
+ 7277 5
= 7576 1
+ 51 134
= 7578 215
refl 968
law 7580
subst 7579 25 42 3665 7581
= 7278 7253
spec 1519 17 1520
spec 7583 1 7584
subst 7577 968 7525 7582 7585
= 7521 13
= 227 1
= 1 6710
= 6710 1
= 7292 192
refl 1581
law 7592
subst 7591 1580 17 3446 7593
addS 17 0
law 7595
subst 7590 1581 167 7594 7596
refl 979
law 7598
subst 7589 979 167 7597 7599
subst 7588 979 1501 7541 7600
refl 168
law 7602
subst 7587 167 1501 7601 7603
subst 7524 1514 7525 7586 7604
subst 7524 7525 7526 7575 7605
subst 7522 25 5 7523 7606
mp 169 7520 7607
intro 7608
mp 5402 906 7609
intro 7610
gen 7611
mp 106 906 7612
intro 7613
dne 7614
intro 7615
gen 7616
gen 7617
mp 175 7519 7618
intro 7619
spec 129 1 906
+ 112 5
= 7622 18
= 4679 112
= 4261 111
imp 7624 7625
= 4273 8
= 4272 5
imp 7627 7628
all 7629
spec 40 112 906
spec 7630 17 7631
spec 7626 5 7632
+ 4261 17
= 7634 1
+ 1 623
+ 132 5
= 1 7637
= 7637 1
+ 561 5
= 7640 1
+ 5 3662
spec 973 1 974
spec 32 111 7643
+ 17 4261
= 7645 25
refl 971
law 7647
subst 7646 112 3662 7256 7648
+ 17 127
= 4138 7650
spec 992 111 993
spec 7651 1 7652
subst 7641 971 7642 7649 7653
subst 7641 7642 7636 7644 7654
= 7637 13
refl 158
law 7657
subst 7656 134 623 3958 7658
subst 7639 4129 7636 7655 7659
subst 7638 158 7636 7660 7658
+ 3662 5
+ 4013 17
= 7663 1
+ 1 134
+ 5 132
= 7666 8
refl 7665
law 7668
subst 7667 134 623 3958 7669
+ 4013 1
= 7671 4662
spec 22 111 7546
spec 7672 5 7673
subst 7664 7665 7636 7670 7674
= 7634 42
refl 7622
law 7677
subst 7676 112 3662 7256 7678
subst 7635 7662 7636 7675 7679
subst 7635 7636 158 7661 7680
subst 7635 158 18 906 7681
mp 7623 7633 7682
mp 113 7621 7683
intro 7684
mp 131 906 7685
intro 7686
gen 7687
mp 161 906 7688
intro 7689
dne 7690
intro 7691
gen 7692
gen 7693
gen 7694
mp 166 7620 7695
intro 7696
* 471 111
+ 7698 1
= 7699 145
imp 7700 83
all 7701
imp 7702 83
* 728 126
+ 7704 1
= 7705 7698
imp 7706 83
all 7707
imp 7708 83
* 5 111
+ 7710 411
+ 7698 7711
= 7712 145
spec 7707 7711 906
* 17 126
+ 7715 64
+ 7704 7716
= 7717 4572
= 1 4286
refl 4274
law 7720
subst 7719 4274 126 906 7721
subst 1260 126 4274 7722 5530
* 4286 5
+ 7715 7724
+ 7704 7725
* 4286 1
= 7726 7727
= 1 4261
refl 112
law 7730
subst 7729 112 17 906 7731
subst 265 17 112 7732 6082
= 7726 1
* 111 471
+ 7710 7735
+ 4646 7736
+ 64 7737
* 4274 112
* 4286 4261
= 1 7740
= 7740 1
* 4020 3662
+ 17 728
* 7744 4013
= 7745 1
+ 64 7710
+ 4646 7735
+ 7747 7748
* 5 17
+ 7750 7715
* 126 728
+ 4652 7752
+ 7751 7753
= 7754 1
+ 7710 7748
+ 64 7756
+ 7715 7753
+ 7750 7758
+ 7750 1
= 7759 7760
+ 7715 4657
+ 7715 1
+ 4652 7763
= 7762 7764
+ 7735 8
+ 7735 1
+ 5 7767
= 7766 7768
all 7769
spec 34 7710 906
spec 7770 4646 7771
spec 7765 7735 7772
refl 7757
law 7774
subst 7761 7756 7737 7773 7775
+ 7751 1
+ 7750 7763
= 7777 7778
* 17 111
+ 7780 5
+ 7781 1
+ 7780 8
= 7782 7783
all 7784
spec 23 64 906
spec 7785 7710 7786
spec 7779 7748 7787
subst 7755 7757 7738 7776 7788
* 5 3662
* 471 3662
+ 7790 7791
* 17 4013
* 728 4013
+ 7793 7794
= 7795 1
+ 7747 7791
+ 7751 7794
= 7798 7777
= 7794 1
+ 565 7698
+ 729 7704
= 7802 1
+ 4646 7698
+ 4652 7704
= 7805 4657
spec 4689 111 4690
refl 7804
law 7808
subst 7806 7698 7735 7807 7809
+ 1 7704
= 7802 7811
refl 7801
law 7813
subst 7812 565 4646 4691 7814
subst 7803 7804 7748 7810 7815
* 728 8
+ 729 731
= 7817 7818
spec 6553 1 6554
spec 7819 111 7820
subst 7800 7801 7748 7816 7821
refl 7797
law 7823
subst 7799 7791 7748 7822 7824
+ 1 7794
= 7795 7826
= 7793 1
+ 59 7710
+ 69 7715
+ 1 7715
= 7830 7831
= 70 1034
spec 66 5 906
spec 7833 1 7834
refl 7829
law 7836
subst 7832 59 64 7835 7837
* 111 8
+ 147 271
= 7839 7840
all 7841
spec 74 5 906
spec 7842 1 7843
spec 72 111 7844
subst 7828 7829 7747 7838 7845
refl 7792
law 7847
subst 7827 7790 7747 7846 7848
subst 7796 7797 7749 7825 7849
* 7744 1
+ 70 731
= 7851 7852
* 134 1
+ 271 59
= 7854 7855
all 7856
spec 80 5 906
spec 7857 471 7858
spec 7853 3662 7859
subst 7746 7792 7749 7850 7860
subst 7746 7749 7738 7789 7861
* 4020 112
* 7744 4261
= 7864 7851
refl 7863
law 7866
subst 7865 112 3662 7256 7867
* 1 4261
= 7740 7869
spec 3735 5 3736
refl 7739
law 7872
subst 7870 4274 4020 7871 7873
subst 7742 7863 7743 7868 7874
subst 7742 7743 7738 7862 7875
subst 7741 7739 7738 7876 7873
+ 4646 7710
+ 64 7878
+ 7735 7879
+ 4652 7715
+ 7750 7881
+ 7752 7882
= 7883 1
+ 7735 7878
+ 64 7885
+ 7752 7881
+ 7750 7887
= 7888 7760
= 7887 1
+ 7735 7710
+ 4646 7891
+ 7752 7715
+ 4652 7893
= 7894 4657
+ 7752 1
+ 1 7752
= 7896 7897
spec 15 7735 906
spec 7898 7710 7899
refl 7892
law 7901
subst 7895 7891 7736 7900 7902
+ 7752 4657
+ 4652 7896
= 7904 7905
* 471 2213
+ 7907 8
+ 7907 1
+ 5 7909
= 7908 7910
all 7911
spec 34 7735 906
spec 7912 4646 7913
spec 7906 7710 7914
subst 7890 7892 7737 7903 7915
refl 7886
law 7917
subst 7889 7885 7737 7916 7918
+ 7752 7760
+ 7750 7896
= 7920 7921
spec 7912 64 7913
spec 7922 7878 7923
subst 7884 7886 7738 7919 7924
* 4274 1
+ 7710 7926
+ 7735 7927
+ 7752 7725
= 7929 7896
= 7725 1
+ 64 4646
+ 7710 7932
+ 7750 4652
+ 7715 7934
= 7935 1
+ 7710 4646
+ 64 7937
+ 7715 4652
+ 7750 7939
= 7940 7760
= 7763 7831
spec 15 7710 906
spec 7942 4646 7943
refl 7938
law 7945
subst 7941 7937 7878 7944 7946
+ 7715 7760
= 7948 7778
spec 7770 64 7771
spec 7949 4646 7950
subst 7936 7938 7879 7947 7951
= 7725 7763
= 7724 1
* 4020 1
* 7744 5
= 7956 1
+ 59 565
+ 69 729
= 7959 1
+ 64 565
+ 7750 729
= 7962 7760
refl 7961
law 7964
subst 7963 565 4646 4691 7965
= 7959 6522
refl 7958
law 7968
subst 7967 59 64 7835 7969
subst 7960 7961 7932 7966 7970
spec 7853 1 7859
subst 7957 7958 7932 7971 7972
= 7724 64
refl 7926
law 7975
subst 7974 4274 4020 7871 7976
subst 7954 7955 7932 7973 7977
refl 7927
law 7979
subst 7953 7926 7932 7978 7980
subst 7931 7933 7879 7952 7981
refl 7928
law 7983
subst 7930 7927 7879 7982 7984
+ 1 7725
= 7726 7986
+ 7698 7927
refl 7988
law 7989
subst 7987 7698 7735 7807 7990
subst 7734 7928 7880 7985 7991
subst 7734 7880 7738 7925 7992
subst 7734 7738 7739 7877 7993
subst 7728 112 17 7733 7994
subst 7718 4274 126 7723 7995
mp 7713 7714 7996
intro 7997
mp 7709 906 7998
intro 7999
gen 8000
mp 115 906 8001
intro 8002
dne 8003
mp 7703 906 8004
intro 8005
gen 8006
mp 130 906 8007
intro 8008
dne 8009
intro 8010
intro 8011
gen 8012
gen 8013
gen 8014
gen 8015
mp 157 7697 8016
intro 8017
+ 471 111
+ 8019 1
= 8020 132
imp 8021 83
all 8022
imp 8023 83
+ 728 126
+ 8025 1
= 8026 8019
imp 8027 83
all 8028
imp 8029 83
+ 8019 8
= 8031 132
spec 8028 8 906
+ 8025 18
= 8034 3662
= 8034 4287
= 8034 1
+ 5 4610
+ 1 8038
+ 4274 112
+ 4286 4261
= 1 8041
= 8041 1
+ 4020 3662
+ 7744 4013
= 8045 1
+ 1 4610
+ 5 8047
spec 32 4610 7643
+ 471 3662
+ 5 8050
+ 728 4013
+ 17 8052
= 8053 25
= 8052 1
+ 1 8019
+ 5 8025
= 8057 8
spec 3735 111 3736
refl 8056
law 8060
subst 8058 8019 4610 8059 8061
+ 2213 8
+ 5 3865
= 8063 8064
all 8065
spec 34 471 906
spec 8066 1 8067
spec 3619 111 8068
subst 8055 8056 8047 8062 8069
refl 8051
law 8071
subst 8054 8050 8047 8070 8072
+ 7744 1
+ 17 3617
= 8074 8075
spec 992 471 993
spec 8076 3662 8077
subst 8046 8051 8048 8073 8078
subst 8046 8048 8039 8049 8079
+ 4020 112
+ 7744 4261
= 8082 8074
refl 8081
law 8084
subst 8083 112 3662 7256 8085
+ 1 4261
= 8041 8087
refl 8040
law 8089
subst 8088 4274 4020 7871 8090
subst 8043 8081 8044 8086 8091
subst 8043 8044 8039 8080 8092
subst 8042 8040 8039 8093 8090
+ 4610 13
+ 4620 4100
= 8096 1
+ 1 4020
+ 111 8098
+ 5 7744
+ 126 8100
= 8101 1
+ 111 4020
+ 1 8103
+ 126 7744
+ 5 8105
= 8106 8
+ 126 25
= 8108 7650
spec 7266 5 7267
spec 8109 471 8110
refl 8104
law 8112
subst 8107 8103 8038 8111 8113
spec 7266 1 7267
spec 4663 4020 8115
subst 8102 8104 8039 8114 8116
+ 471 13
+ 111 8118
+ 728 4100
+ 126 8120
= 8121 127
= 8120 1
+ 1 4274
+ 5 4286
= 8125 8
refl 8124
law 8127
subst 8126 4274 4020 7871 8128
spec 3619 5 8068
subst 8123 8124 8098 8129 8130
refl 8119
law 8132
subst 8122 8118 8098 8131 8133
+ 4620 1
+ 126 3617
= 8135 8136
= 6308 7263
all 8138
spec 23 111 906
spec 8139 471 8140
spec 8137 13 8141
subst 8097 8119 8099 8134 8142
subst 8097 8099 8039 8117 8143
+ 4610 8
+ 4620 18
= 8146 8135
refl 8145
law 8148
subst 8147 8 13 6263 8149
+ 1 18
= 8034 8151
refl 8031
law 8153
subst 8152 8019 4610 8059 8154
subst 8037 8145 8095 8150 8155
subst 8037 8095 8039 8144 8156
subst 8037 8039 8040 8094 8157
subst 8036 112 17 7733 8158
subst 8035 4274 126 7723 8159
mp 8032 8033 8160
intro 8161
mp 8030 906 8162
intro 8163
gen 8164
mp 115 906 8165
intro 8166
dne 8167
mp 8024 906 8168
intro 8169
gen 8170
mp 130 906 8171
intro 8172
dne 8173
intro 8174
intro 8175
gen 8176
gen 8177
gen 8178
gen 8179
mp 144 8018 8180
intro 8181
= 4661 17
spec 4961 8 906
+ 471 18
= 8185 1
= 8185 13
= 1 4272
refl 4261
law 8189
subst 8188 4261 111 906 8190
refl 111
law 8192
subst 1233 111 4261 8191 8193
+ 1 4013
+ 4272 5
= 1 8196
= 8196 1
+ 4150 5
= 8199 1
+ 5 3955
spec 32 126 7643
+ 17 4274
= 8203 25
spec 3607 1 3608
refl 4662
law 8206
subst 8204 127 3955 8205 8207
+ 17 3605
= 4151 8209
spec 992 126 993
spec 8210 1 8211
subst 8200 4662 8201 8208 8212
subst 8200 8201 8195 8202 8213
= 8196 13
spec 3607 5 3608
refl 4679
law 8217
subst 8215 4261 4013 8216 8218
subst 8198 7671 8195 8214 8219
subst 8197 4679 8195 8220 8218
+ 126 13
+ 471 4100
= 8223 1
+ 5 4272
= 8225 8
refl 8087
law 8227
subst 8226 4261 4013 8216 8228
spec 3620 1 3621
spec 7265 5 8230
subst 8224 8087 8195 8229 8231
= 8185 3605
refl 4661
law 8234
subst 8233 8 13 6263 8235
subst 8186 8222 8195 8232 8236
subst 8186 8195 4679 8221 8237
subst 8187 4261 111 8194 8238
subst 8186 112 17 7733 8239
mp 8183 8184 8240
intro 8241
mp 4963 906 8242
intro 8243
gen 8244
mp 115 906 8245
intro 8246
dne 8247
mp 4193 906 8248
intro 8249
gen 8250
mp 115 906 8251
intro 8252
dne 8253
intro 8254
intro 8255
gen 8256
gen 8257
gen 8258
mp 125 8182 8259
intro 8260
= 1578 1
spec 105 0 906
= 1580 1
subst 8264 5 1 906 1584
mp 8262 8263 8265
intro 8266
intro 8267
gen 8268
gen 8269
mp 110 8261 8270
intro 8271
= 998 192
spec 99 51 906
= 1 6
subst 8275 192 215 6781 7437
subst 6769 215 192 8276 6765
mp 8273 8274 8277
intro 8278
gen 8279
mp 102 8272 8280
intro 8281
spec 94 1 906
mp 3 8283 5202
intro 8284
gen 8285
mp 97 8282 8286
intro 8287
= 2725 1
spec 89 0 906
mp 8289 8290 6773
intro 8291
gen 8292
mp 92 8288 8293
intro 8294
* 1 0
= 8296 0
spec 84 0 906
mul0 1
law 8299
mp 8297 8298 8300
intro 8301
gen 8302
mp 87 8295 8303
intro 8304
* 596 5
= 8306 1
* 1 18
* 5 596
= 8309 1
+ 1034 64
+ 7710 7750
= 8312 1
+ 70 64
+ 147 7750
= 8315 4837
spec 66 1 906
spec 65 5 8317
refl 8314
law 8319
subst 8316 64 59 8318 8320
+ 1 7750
= 8312 8322
spec 65 17 8317
refl 8311
law 8325
subst 8323 1034 70 8324 8326
subst 8313 8314 77 8321 8327
* 5 112
+ 7710 59
= 8329 8330
spec 74 1 906
spec 73 17 8332
spec 8331 5 8333
subst 8310 8311 77 8328 8334
* 596 1
* 1 596
= 8336 8337
spec 66 18 906
spec 8338 1 8339
subst 8307 8308 77 8335 8340
gen 8341
gen 8342
gen 8343
mp 81 8305 8344
intro 8345
* 17 7460
* 17 192
+ 69 8348
= 8347 8349
imp 72 8350
all 8351
* 5 2725
+ 59 2715
= 8353 8354
ind 72
* 17 1578
= 8357 1
= 69 1
+ 59 0
+ 69 0
= 8361 250
= 1 2719
refl 2715
law 8364
subst 8363 2715 0 2728 8365
refl 8360
law 8367
subst 8362 0 2715 8366 8368
= 1 8361
add0 59
law 8371
subst 8370 8360 59 8372 8368
subst 8359 8360 8354 8369 8373
= 8357 70
refl 8353
law 8376
subst 8375 2725 1 6773 8377
subst 8358 59 8354 8374 8378
mp 8355 8356 8379
* 111 7474
= 8381 1
* 17 9
s 18
* 111 8384
= 8385 1
+ 68 17
* 111 18
+ 8388 111
= 8389 1
+ 71 17
+ 438 147
+ 8392 111
= 8393 1
+ 70 17
+ 69 8395
+ 147 111
+ 438 8397
= 8398 439
* 111 6
= 1 8400
mulS 17 1
law 8402
refl 8348
law 8404
subst 8401 8348 8395 8403 8405
refl 8396
law 8407
subst 8399 8395 8348 8406 8408
+ 8392 1
+ 438 4837
= 8410 8411
+ 5248 1
+ 497 8
= 8413 8414
all 8415
spec 23 69 906
spec 8416 70 8417
spec 8412 17 8418
subst 8394 8396 8349 8409 8419
= 8389 3662
refl 8387
law 8422
subst 8421 68 71 906 8423
subst 8390 8391 8349 8420 8424
mulS 17 8
law 8426
subst 8386 8387 8349 8425 8427
= 8381 271
addS 5 1
law 8430
refl 8347
law 8432
subst 8429 7460 9 8431 8433
subst 8382 8383 8349 8428 8434
intro 8435
gen 8436
mp 8352 8380 8437
gen 8438
gen 8439
mp 75 8346 8440
intro 8441
* 5 192
* 192 5
= 8443 8444
imp 65 8445
all 8446
= 8296 48
ind 65
= 2715 1
= 1 675
refl 48
law 8452
subst 8451 48 0 3448 8453
subst 8450 0 48 8454 8300
mp 8448 8449 8455
* 17 6
= 8457 1
+ 59 5
+ 69 17
= 8460 1
+ 64 5
* 6 17
= 1 8463
spec 62 1 906
spec 61 5 8465
refl 8444
law 8467
subst 8464 8444 8462 8466 8468
= 8460 42
refl 8459
law 8471
subst 8470 59 64 906 8472
subst 8461 8462 8444 8469 8473
mulS 5 1
law 8475
subst 8458 8459 8444 8474 8476
intro 8477
gen 8478
mp 8447 8456 8479
gen 8480
mp 67 8442 8481
intro 8482
* 6 192
+ 8443 192
= 8484 8485
imp 61 8486
all 8487
+ 8296 0
= 7022 8489
ind 61
= 7026 1
= 1 2716
add0 8296
law 8494
refl 8489
law 8496
subst 8493 8489 8296 8495 8497
= 1 2715
refl 8296
law 8500
subst 8499 8296 0 8300 8501
subst 1929 8296 8489 8498 8502
subst 8492 0 8489 8503 7030
mp 8490 8491 8504
* 167 6
= 8506 1
+ 5419 167
= 8508 1
+ 60 6
+ 69 5
+ 8511 167
= 8512 1
+ 60 5
s 8514
+ 8511 17
s 8516
= 8517 1
+ 8459 1
s 8519
+ 8460 5
s 8521
= 8522 1
+ 8459 192
+ 8460 6
= 8525 7462
= 1 8457
refl 8443
law 8528
subst 8527 8443 8459 8476 8529
refl 8524
law 8531
subst 8526 8459 8443 8530 8532
= 1 8525
addS 8459 1
law 8535
subst 8534 8524 8520 8536 8532
subst 8523 8524 8485 8533 8537
= 8517 192
+ 8511 1
+ 250 5
= 8540 8541
+ 5200 1
+ 439 5
= 8543 8544
all 8545
spec 29 59 906
spec 8546 1 8547
spec 8542 5 8548
refl 8515
law 8550
subst 8539 8514 8519 8549 8551
subst 8518 8520 8485 8538 8552
addS 60 5
law 8554
subst 8513 8515 8485 8553 8555
= 8508 7466
subst 8557 58 60 906 7157
subst 8509 8510 8485 8556 8558
mulS 6 1
law 8560
subst 8507 7155 8485 8559 8561
intro 8562
gen 8563
mp 8488 8505 8564
gen 8565
mp 63 8483 8566
intro 8567
* 51 192
= 8569 192
imp 56 8570
all 8571
* 51 0
= 8573 0
ind 56
mul0 51
law 8576
mp 8574 8575 8577
* 51 6
= 8579 1
+ 55 51
+ 1005 51
= 8582 1
+ 55 0
s 8584
+ 1005 0
s 8586
= 8587 1
s 55
s 1005
= 8590 192
refl 8589
law 8592
subst 8591 55 1 906 8593
= 8587 192
add0 55
law 8596
refl 8585
law 8598
subst 8595 8584 55 8597 8599
subst 8588 8589 192 8594 8600
addS 55 0
law 8602
subst 8583 8585 192 8601 8603
mulS 51 1
law 8605
subst 8580 8581 192 8604 8606
intro 8607
gen 8608
mp 8572 8578 8609
mp 57 8568 8610
intro 8611
= 4929 1
+ 8296 1
+ 2715 5
= 8615 1
= 8615 13
refl 8614
law 8618
subst 8617 8296 0 8300 8619
subst 8616 2 1 5202 8620
mulS 1 0
law 8622
subst 8613 8614 1 8621 8623
gen 8624
mp 54 8612 8625
intro 8626
* 0 192
= 8628 0
imp 49 8629
all 8630
* 0 0
= 8632 0
ind 49
mul0 0
law 8635
mp 8633 8634 8636
* 0 6
= 8638 1
+ 48 0
+ 675 0
= 8641 1
add0 48
law 8643
subst 8642 48 0 906 8644
mulS 0 1
law 8646
subst 8639 8640 0 8645 8647
intro 8648
gen 8649
mp 8631 8637 8650
mp 50 8627 8651
intro 8652
= 112 25
imp 8654 2756
= 127 8
imp 8656 2835
all 8657
spec 40 17 906
spec 8658 5 8659
spec 8655 1 8660
= 623 1
spec 14 5 6764
subst 8662 13 8 8663 906
subst 4372 42 8 8664 3665
mp 36 8661 8665
intro 8666
gen 8667
gen 8668
gen 8669
mp 47 8653 8670
intro 8671
+ 17 192
= 8673 7460
imp 8674 37
imp 38 8675
all 8676
= 1578 2725
imp 8678 103
ind 38
subst 8264 2725 1 6773 906
subst 513 1578 1 8681 4486
intro 8682
mp 8679 8680 8683
= 7526 9
inj 25 8
law 8686
+ 111 6
= 8688 1
subst 8689 7460 9 8431 906
= 1 8688
addS 17 1
law 8692
refl 8673
law 8694
subst 8691 8673 7526 8693 8695
subst 7529 8673 9 8690 8696
mp 8685 8687 8697
mp 36 906 8698
intro 8699
intro 8700
gen 8701
mp 8677 8684 8702
gen 8703
gen 8704
mp 41 8672 8705
intro 8706
+ 111 18
= 8708 1
+ 596 5
= 8710 1
+ 4100 1
+ 17 112
= 613 8713
spec 992 17 993
spec 8714 1 8715
= 8710 13
refl 19
law 8718
subst 8717 18 4100 4110 8719
subst 8711 8712 31 8716 8720
= 1 8710
+ 596 1
+ 111 25
= 8723 8724
spec 4681 5 4682
spec 8725 1 8726
subst 8722 19 20 8727 8719
subst 8709 19 31 8721 8728
gen 8729
gen 8730
gen 8731
mp 35 8707 8732
intro 8733
+ 17 13
+ 134 17
= 1 8736
spec 4681 1 4682
spec 991 5 8738
refl 26
law 8740
subst 8737 26 8735 8739 8741
= 8708 112
refl 20
law 8744
subst 8743 8 13 6263 8745
subst 8709 8735 26 8742 8746
subst 8711 20 26 8747 8727
gen 8748
gen 8749
gen 8750
mp 30 8734 8751
intro 8752
+ 18 192
+ 17 7460
= 8754 8755
imp 21 8756
all 8757
+ 8 0
+ 5 2725
= 8759 8760
ind 21
+ 18 0
= 8763 1
= 18 25
= 1 1578
refl 2725
law 8767
subst 8766 2725 1 6773 8768
subst 8765 1 2725 8769 4488
add0 8
law 8771
subst 8764 8 8760 8770 8772
mp 8761 8762 8773
+ 596 6
= 8775 1
s 19
s 8710
= 8778 1
s 20
s 8708
= 8781 1
+ 17 9
+ 111 8384
= 8784 112
= 1 7474
subst 8786 7460 9 8431 7503
refl 8783
law 8788
subst 8785 9 7460 8787 8789
= 1 8784
addS 17 8
law 8792
subst 8791 8783 8780 8793 8789
subst 8782 8783 8755 8790 8794
= 8778 192
refl 8777
law 8797
subst 8796 19 20 906 8798
subst 8779 8780 8755 8795 8799
addS 18 1
law 8801
subst 8776 8777 8755 8800 8802
intro 8803
gen 8804
mp 8758 8774 8805
gen 8806
gen 8807
mp 24 8753 8808
intro 8809
+ 192 5
= 7460 8811
imp 14 8812
all 8813
= 2725 2
ind 14
= 1 6298
refl 2
law 8818
subst 8817 2 1 5202 8819
subst 8262 1 2 8820 6773
mp 8815 8816 8821
= 8384 1
s 13
+ 6 17
= 1 8825
spec 11 1 906
spec 10 5 8827
refl 8811
law 8829
subst 8826 8811 8824 8828 8830
= 8384 192
refl 9
law 8833
subst 8832 8 13 906 8834
subst 8823 8824 8811 8831 8835
subst 7475 9 8811 8836 8431
intro 8837
gen 8838
mp 8814 8822 8839
gen 8840
mp 16 8810 8841
intro 8842
+ 6 192
s 7460
= 8844 8845
imp 10 8846
all 8847
+ 192 0
= 8849 6770
ind 10
+ 6 0
= 8852 1
subst 7415 1 2725 8769 7437
add0 192
law 8855
subst 8853 192 6770 8854 8856
mp 8850 8851 8857
+ 167 6
= 8859 1
s 7
s 7476
= 8862 1
s 9
s 8384
= 8865 192
refl 8864
law 8867
subst 8866 9 7460 8787 8868
= 8862 192
refl 8861
law 8871
subst 8870 7 9 906 8872
subst 8863 8864 8845 8869 8873
addS 6 1
law 8875
subst 8860 8861 8845 8874 8876
intro 8877
gen 8878
mp 8848 8858 8879
gen 8880
mp 12 8843 8881
intro 8882
+ 0 192
= 8884 192
imp 3 8885
all 8886
= 2722 0
ind 3
mp 8888 8889 2724
+ 0 6
= 8891 1
s 2
s 6298
= 8894 192
refl 8893
law 8896
subst 8895 2 1 906 8897
addS 0 1
law 8899
subst 8892 8893 192 8898 8900
intro 8901
gen 8902
mp 8887 8890 8903
mp 4 8883 8904"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n1) = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0))))) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0))) → (((Nat.succ (Nat.succ 0)) * n1) = n2))))))) :=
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
