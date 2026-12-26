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
  peanis_table% "v n1
v n0
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
= 2 11
imp 12 5
all 13
imp 14 5
= 1 10
imp 15 16
imp 8 17
all 18
* 11 1
+ 20 10
= 0 21
imp 22 5
all 23
imp 24 5
imp 19 25
all 26"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 212
all 236
= 231 6
imp 238 89
all 239
imp 240 89
all 241
s 127
= 7 243
imp 244 89
all 245
imp 246 89
* 243 1
+ 248 5
= 249 17
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
imp 256 89
all 257
imp 258 89
all 259
all 260
= 7 127
imp 262 89
all 263
imp 264 89
+ 69 1
= 266 127
imp 267 89
imp 265 268
imp 269 89
imp 270 89
all 271
imp 272 89
imp 273 89
all 274
imp 275 89
imp 235 276
all 277
all 278
= 17 0
= 5 0
imp 280 281
= 231 127
imp 283 89
all 284
imp 285 89
= 7 142
imp 287 89
all 288
imp 289 89
* 127 17
+ 291 1
= 292 142
imp 293 89
imp 290 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 286 299
imp 300 89
imp 282 301
imp 302 89
imp 270 303
all 304
all 305
all 306
all 307
imp 281 206
= 231 17
imp 310 89
all 311
imp 312 89
imp 313 273
imp 314 89
imp 309 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
all 321
= 1 127
imp 280 323
* 127 1
+ 325 5
= 326 142
imp 327 89
all 328
imp 329 89
imp 330 89
imp 265 331
imp 332 89
imp 286 333
imp 334 89
imp 324 335
imp 336 89
imp 270 337
all 338
all 339
all 340
all 341
= 1 17
imp 281 343
= 7 17
imp 345 89
all 346
imp 347 89
+ 70 5
= 349 127
imp 350 89
all 351
imp 352 89
imp 353 89
imp 348 354
imp 355 89
imp 313 356
imp 357 89
imp 344 358
imp 359 89
imp 360 89
all 361
imp 362 89
all 363
all 364
imp 188 123
all 366
all 367
s 51
= 369 0
= 1 5
imp 370 371
= 231 369
imp 373 89
all 374
imp 375 89
= 7 369
imp 377 89
all 378
imp 379 89
* 369 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 376 389
imp 390 89
imp 372 391
imp 392 89
= 1 51
imp 207 394
imp 393 395
all 396
all 397
+ 1 1
= 5 399
imp 400 89
all 401
imp 402 89
= 381 5
imp 404 89
all 405
imp 406 89
imp 403 407
imp 407 403
imp 409 89
imp 408 410
imp 411 89
all 412
= 8 0
imp 414 89
all 415
imp 416 89
imp 417 206
all 418
= 325 17
imp 420 89
all 421
imp 422 89
= 325 18
imp 424 89
all 425
imp 426 89
= 325 5
imp 428 89
all 429
imp 430 89
imp 427 431
imp 423 432
all 433
all 434
all 435
imp 427 423
imp 431 437
all 438
all 439
all 440
+ 17 163
+ 0 325
= 442 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
= 70 5
imp 451 89
all 452
imp 453 89
imp 450 454
all 455
all 456
* 142 5
+ 127 458
* 142 1
+ 17 460
= 459 461
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
+ 17 458
+ 127 460
= 469 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 468 477
all 478
all 479
all 480
imp 215 348
all 482
all 483
s 142
+ 485 1
v n5
s 487
= 486 488
imp 489 89
all 490
imp 491 89
* 485 5
+ 493 127
= 494 487
* 485 1
+ 496 17
= 497 487
imp 498 219
imp 495 499
imp 492 500
all 501
all 502
all 503
all 504
all 505
all 506
+ 243 1
= 508 487
imp 509 89
all 510
imp 511 89
* 142 127
+ 513 17
= 514 487
imp 515 89
imp 512 516
imp 517 89
= 7 487
imp 519 89
all 520
imp 521 89
+ 458 1
= 523 487
imp 524 89
imp 522 525
imp 526 89
= 127 5
= 17 1
imp 529 89
imp 528 530
imp 531 89
imp 527 532
imp 518 533
all 534
all 535
all 536
all 537
all 538
all 539
imp 337 270
imp 303 541
imp 286 542
all 543
all 544
all 545
all 546
imp 337 267
imp 303 548
all 549
all 550
all 551
all 552
+ 142 325
= 442 554
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 360 561
all 562
all 563
all 564
= 25 69
imp 566 89
all 567
imp 568 89
imp 235 569
all 570
all 571
imp 207 123
imp 454 573
all 574
all 575
+ 17 142
* 487 5
+ 577 578
+ 17 127
* 487 1
+ 580 581
= 579 582
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
+ 142 578
+ 127 581
= 590 591
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
imp 589 598
all 599
all 600
all 601
all 602
imp 598 589
all 604
all 605
all 606
all 607
imp 454 450
all 609
all 610
+ 127 17
+ 612 460
= 459 613
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
imp 620 431
imp 431 620
imp 622 89
imp 621 623
imp 624 89
all 625
all 626
all 627
+ 580 1
= 629 5
imp 630 89
all 631
imp 632 89
imp 201 633
imp 468 634
all 635
all 636
all 637
+ 5 127
= 184 639
imp 640 89
all 641
imp 642 89
imp 643 123
imp 468 644
all 645
all 646
all 647
= 184 127
imp 649 89
all 650
imp 651 89
imp 265 119
imp 652 653
imp 468 654
all 655
all 656
all 657
+ 127 578
+ 17 581
= 659 660
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
= 590 660
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
imp 673 89
imp 667 674
imp 598 675
all 676
all 677
all 678
all 679
+ 17 325
= 442 681
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
all 688
all 689
* 0 5
+ 127 691
+ 17 48
= 692 693
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 119
imp 119 700
imp 702 89
imp 701 703
imp 704 89
all 705
all 706
= 142 0
= 5 127
imp 708 709
= 231 487
imp 711 89
all 712
imp 713 89
= 184 487
imp 715 89
all 716
imp 717 89
+ 581 17
= 719 142
imp 720 89
all 721
imp 722 89
imp 723 89
imp 718 724
imp 725 89
imp 714 726
imp 727 89
imp 710 728
imp 729 89
imp 708 343
+ 581 5
= 732 127
imp 733 89
all 734
imp 735 89
imp 736 89
imp 522 737
imp 738 89
imp 714 739
imp 740 89
imp 731 741
imp 742 89
v n6
* 744 5
+ 487 745
* 744 1
+ 142 747
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 119
imp 119 755
imp 757 89
imp 756 758
imp 759 89
imp 743 760
imp 730 761
all 762
all 763
all 764
all 765
all 766
imp 280 709
+ 325 17
= 769 142
imp 770 89
all 771
imp 772 89
imp 773 89
imp 652 774
imp 775 89
imp 286 776
imp 777 89
imp 768 778
imp 779 89
imp 337 119
imp 780 781
all 782
all 783
all 784
all 785
= 349 0
imp 787 89
all 788
imp 789 89
imp 790 89
imp 348 791
imp 792 89
imp 313 793
imp 794 89
imp 309 795
imp 796 89
imp 797 206
all 798
all 799
= 70 127
imp 801 89
all 802
imp 803 89
imp 206 804
imp 804 206
imp 806 89
imp 805 807
imp 808 89
imp 360 809
all 810
all 811
all 812
+ 142 69
+ 127 70
= 814 815
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 281 323
= 349 142
imp 824 89
all 825
imp 826 89
imp 827 89
imp 348 828
imp 829 89
imp 313 830
imp 831 89
imp 823 832
imp 833 89
imp 834 343
all 835
imp 201 836
imp 822 837
all 838
all 839
all 840
imp 393 206
all 842
imp 403 843
imp 843 403
imp 845 89
imp 844 846
imp 847 89
all 848
imp 403 89
imp 393 394
all 851
imp 850 852
imp 852 850
imp 854 89
imp 853 855
imp 856 89
all 857
* 369 5
+ 859 51
= 381 860
imp 861 89
all 862
all 863
imp 863 89
imp 865 89
all 866
= 860 399
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
+ 381 51
= 5 874
imp 875 89
all 876
imp 877 89
imp 850 878
imp 878 850
imp 880 89
imp 879 881
imp 882 89
all 883
= 59 127
imp 885 89
all 886
imp 887 89
= 59 17
imp 889 89
all 890
imp 891 89
imp 892 394
imp 888 893
all 894
imp 888 394
imp 892 896
all 897
imp 895 898
all 899
all 900
= 48 5
imp 902 89
all 903
imp 904 89
imp 905 206
all 906
imp 892 119
imp 454 908
all 909
all 910
= 59 51
imp 912 89
all 913
imp 914 89
imp 915 394
all 916
= 325 69
imp 918 89
all 919
imp 920 89
imp 423 921
all 922
all 923
all 924
+ 291 51
= 59 926
imp 927 89
all 928
imp 929 89
imp 930 893
all 931
all 932
all 933
= 59 369
imp 935 89
all 936
imp 937 89
imp 938 893
all 939
imp 940 878
imp 878 940
imp 942 89
imp 941 943
imp 944 89
all 945
imp 938 394
imp 892 947
all 948
imp 949 878
imp 878 949
imp 951 89
imp 950 952
imp 953 89
all 954
hyp
spec 954 1 956
mp 950 956 956
intro 958
intro 959
mp 953 957 960
intro 961
dne 962
mp 949 963 956
intro 964
gen 965
intro 966
spec 945 1 956
mp 941 956 956
intro 969
intro 970
mp 944 968 971
intro 972
dne 973
spec 900 1 956
spec 899 369 975
mp 949 976 956
mp 940 974 977
intro 978
mp 950 956 979
imp 940 949
spec 900 369 956
spec 981 1 982
mp 942 956 956
intro 984
intro 985
mp 944 968 986
intro 987
dne 988
mp 878 989 956
mp 940 983 990
intro 991
mp 951 980 992
intro 993
gen 994
mp 955 967 995
intro 996
spec 883 1 956
mp 879 956 956
intro 999
intro 1000
mp 882 998 1001
intro 1002
dne 1003
= 51 369
+ 369 1
= 1006 369
imp 1007 89
all 1008
imp 1009 89
= 1006 5
imp 1011 89
all 1012
imp 1013 89
= 51 1
imp 1015 89
imp 1014 1016
spec 204 51 956
spec 1017 369 1018
+ 369 0
= 1020 369
spec 1008 0 956
= 1020 1
+ 51 51
= 1 369
= 1 1024
= 1024 1
+ 51 0
s 1028
= 1029 208
add0 51
law 1031
refl 1029
law 1033
subst 1030 1028 51 1032 1034
addS 51 0
law 1036
subst 1027 1029 369 1035 1037
refl 1024
law 1039
subst 1026 1024 369 1038 1040
refl 369
law 1042
subst 1025 369 1024 1041 1043
+ 1024 0
add0 1024
law 1046
+ 1 0
= 1020 1048
refl 1020
law 1050
subst 1049 369 1024 1041 1051
subst 1023 1045 1024 1047 1052
subst 1023 1024 369 1044 1053
mp 1021 1022 1054
intro 1055
mp 1010 1019 1056
= 381 369
imp 1058 89
all 1059
imp 1060 89
spec 939 369 956
spec 92 369 956
mp 1061 1062 1063
spec 412 1 956
mp 408 956 956
intro 1066
intro 1067
mp 411 1065 1068
intro 1069
dne 1070
mp 403 1071 956
mp 407 1064 1072
subst 1025 369 51 1073 1043
mp 1005 1057 1074
intro 1075
mp 850 1004 1076
intro 1077
mp 941 956 1078
imp 938 896
all 1080
* 1 369
+ 1082 51
* 5 369
+ 1084 51
= 1085 1
refl 5
law 1087
subst 343 5 874 956 1088
+ 51 399
= 1 860
= 860 1
+ 399 51
+ 5 5
+ 1094 51
= 1095 1
+ 1 231
+ 5 231
+ 51 8
= 1098 1099
spec 34 1 956
spec 33 51 1101
spec 1100 1 1102
+ 1 51
+ 1 1104
+ 5 51
+ 5 1106
= 1107 8
spec 15 1 956
spec 14 51 1109
refl 1105
law 1111
subst 1108 1104 231 1110 1112
+ 1094 1
+ 5 8
= 1114 1115
spec 23 1 956
spec 22 1 1117
spec 1116 51 1118
subst 1096 1105 1097 1113 1119
subst 1096 1097 1090 1103 1120
= 860 1104
= 859 1
* 1024 1
* 1024 5
= 1125 1
+ 55 55
* 51 5
+ 1128 1128
= 1129 1
+ 1 55
+ 5 1128
= 1132 8
spec 56 1 956
refl 1131
law 1135
subst 1133 55 1 1134 1136
+ 1 1128
= 1129 1138
refl 1127
law 1140
subst 1139 55 1 1134 1141
subst 1130 1131 399 1137 1142
= 1124 1127
+ 51 5
* 1145 1
+ 55 59
= 1146 1147
all 1148
spec 80 51 956
spec 1149 51 1150
spec 1144 1 1151
subst 1126 1127 399 1143 1152
= 859 64
refl 381
law 1155
subst 1154 369 1024 1041 1156
subst 1123 1124 399 1153 1157
refl 874
law 1159
subst 1122 381 399 1158 1160
subst 1092 1093 1090 1121 1161
subst 1091 874 1090 1162 1160
= 1085 1104
= 1084 1
* 1 1024
* 5 1024
= 1167 1
+ 52 52
* 5 51
+ 1170 1170
= 1171 1
+ 1 52
+ 5 1170
= 1174 8
spec 53 1 956
refl 1173
law 1177
subst 1175 52 1 1176 1178
+ 1 1170
= 1171 1180
refl 1169
law 1182
subst 1181 52 1 1176 1183
subst 1172 1173 399 1179 1184
* 5 231
+ 1170 59
= 1186 1187
spec 74 1 956
spec 73 51 1189
spec 1188 51 1190
subst 1168 1169 399 1185 1191
= 1084 59
refl 1082
law 1194
subst 1193 369 1024 1041 1195
subst 1165 1166 399 1192 1196
refl 1083
law 1198
subst 1164 1082 399 1197 1199
subst 1086 1093 1090 1121 1200
subst 1086 1090 874 1163 1201
subst 1086 874 5 1089 1202
* 17 369
+ 1204 51
= 59 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 947
all 1210
* 127 369
+ 1212 51
= 59 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 893
all 1218
imp 1217 394
imp 892 1220
all 1221
imp 1219 1222
spec 900 1083 956
spec 1223 369 1224
spec 933 1 956
spec 932 369 1226
mp 1211 1225 1227
subst 940 1083 5 1203 1228
mp 1081 956 1229
intro 1230
gen 1231
mp 877 956 1232
intro 1233
dne 1234
intro 1235
mp 942 1079 1236
intro 1237
gen 1238
mp 946 997 1239
intro 1240
spec 916 1 956
= 59 291
imp 1243 89
all 1244
imp 1245 89
= 70 513
imp 1247 89
all 1248
imp 1249 89
+ 513 5
= 70 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 454
imp 1250 1256
spec 435 1 956
spec 434 69 1258
spec 1257 51 1259
* 5 17
= 1 291
* 1 127
= 325 1263
spec 66 17 956
spec 1264 5 1265
refl 69
law 1267
subst 1262 69 1261 1266 1268
= 70 163
imp 1270 89
all 1271
imp 1272 89
imp 804 1273
spec 924 1 956
spec 923 5 1275
spec 1274 17 1276
mp 892 1277 956
subst 454 1261 69 1269 1278
mp 1246 1260 1279
mp 930 1280 956
mp 915 1242 1281
intro 1282
intro 1283
gen 1284
gen 1285
gen 1286
mp 934 1241 1287
intro 1288
= 460 291
imp 1290 89
all 1291
imp 1292 89
* 127 64
= 1294 69
spec 1291 64 956
* 142 1261
= 1297 1
* 325 5
* 458 17
* 1 17
= 1300 1301
refl 1299
law 1303
subst 1302 325 17 956 1304
= 1 1300
* 458 1
* 142 59
= 1307 1308
* 578 1
* 487 59
= 1310 1311
all 1312
spec 86 127 956
spec 1313 1 1314
spec 1309 5 1315
subst 1306 1299 1294 1316 1304
subst 1298 1299 69 1305 1317
mp 1295 1296 1318
intro 1319
mp 1293 956 1320
intro 1321
gen 1322
mp 422 956 1323
intro 1324
dne 1325
intro 1326
gen 1327
gen 1328
gen 1329
mp 925 1289 1330
intro 1331
spec 910 1 956
spec 909 51 1333
mp 915 1334 956
spec 97 1 956
mp 97 1335 1336
intro 1337
gen 1338
mp 917 1332 1339
intro 1340
imp 281 89
= 8 127
imp 1343 89
all 1344
imp 1345 89
imp 1346 529
imp 136 1347
spec 229 5 956
spec 1348 1 1349
imp 207 136
imp 431 1351
spec 575 5 956
spec 1352 1 1353
mp 454 1354 956
mp 207 1355 956
mp 123 1350 1356
spec 575 1 956
spec 574 5 1358
mp 892 1359 956
mp 1342 1360 956
mp 219 1357 1361
mp 119 956 1362
intro 1363
subst 343 5 0 956 1088
subst 119 0 5 1365 956
intro 1366
= 48 17
imp 1368 89
all 1369
imp 1370 89
spec 906 5 956
subst 888 1 0 956 956
mp 1371 1372 1373
mp 281 1367 1374
refl 1
law 1376
subst 371 1 5 1375 1377
mp 119 956 1378
intro 1379
mp 207 1364 1380
intro 1381
dne 1382
mp 119 956 1383
intro 1384
subst 371 1 0 956 1377
subst 529 0 1 1386 956
intro 1387
spec 906 1 956
subst 892 5 0 956 956
mp 905 1389 1390
mp 206 1388 1391
mp 119 956 1392
intro 1393
mp 1342 1385 1394
intro 1395
dne 1396
intro 1397
intro 1398
gen 1399
gen 1400
mp 911 1341 1401
intro 1402
spec 49 1 956
= 1 691
refl 48
law 1406
subst 1405 48 5 956 1407
subst 529 48 0 1404 1408
mp 281 956 1409
intro 1410
gen 1411
mp 904 956 1412
intro 1413
dne 1414
intro 1415
gen 1416
mp 907 1403 1417
intro 1418
= 59 142
imp 1420 89
all 1421
imp 1422 89
imp 1423 896
spec 1424 1 956
mp 888 1425 956
mp 892 1426 956
intro 1427
intro 1428
gen 1429
intro 1430
gen 1431
gen 1432
mp 901 1419 1433
intro 1434
imp 370 206
+ 859 1
= 1437 17
imp 1438 89
imp 380 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 376 1444
imp 1445 89
imp 1436 1446
imp 1447 89
imp 1448 89
all 1449
spec 321 1 956
spec 320 369 1451
= 17 874
imp 1453 89
all 1454
imp 1455 89
imp 370 343
= 382 127
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 380 1462
imp 1463 89
imp 376 1464
imp 1465 89
imp 1457 1466
imp 1467 89
imp 1468 89
all 1469
imp 834 89
all 1471
imp 1472 89
spec 364 5 956
spec 1473 369 1474
= 127 874
imp 1476 89
all 1477
imp 1478 89
= 17 860
spec 1477 5 956
* 369 17
+ 1482 51
= 1 1483
= 1483 1
imp 370 281
+ 1482 1
= 1487 127
imp 1488 89
imp 380 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 376 1494
imp 1495 89
imp 1486 1496
imp 1497 89
imp 370 280
* 369 127
+ 1500 1
= 1501 142
imp 1502 89
imp 380 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 376 1508
imp 1509 89
imp 1499 1510
imp 1511 89
imp 370 323
= 382 142
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 380 1518
imp 1519 89
imp 376 1520
imp 1521 89
imp 1513 1522
imp 1523 89
imp 1524 1488
imp 1512 1525
= 1487 487
imp 1527 89
imp 380 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 376 1533
imp 1534 89
imp 1486 1535
imp 1536 89
= 1 142
imp 370 1538
= 382 487
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 380 1544
imp 1545 89
imp 376 1546
imp 1547 89
imp 1539 1548
imp 1549 89
= 1437 142
imp 1550 1551
imp 1537 1552
all 1553
= 292 744
imp 1555 89
imp 290 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 286 1561
imp 1562 89
imp 282 1563
imp 1564 89
= 1 487
imp 280 1566
= 326 744
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 265 1572
imp 1573 89
imp 286 1574
imp 1575 89
imp 1567 1576
imp 1577 89
= 266 487
imp 1578 1579
imp 1565 1580
all 1581
all 1582
spec 552 17 956
spec 1583 369 1584
spec 1554 5 1585
spec 1526 1 1586
mp 1498 1587 956
mp 1468 1588 956
= 1483 1487
imp 1524 394
= 127 399
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1591
imp 1596 1597
imp 1597 1596
imp 1599 89
imp 1598 1600
spec 857 17 956
mp 1598 956 956
intro 1603
intro 1604
mp 1601 1602 1605
intro 1606
dne 1607
mp 1596 1608 956
spec 1591 1 1609
mp 1468 1610 956
subst 371 1 51 1611 1377
refl 860
law 1613
subst 1590 51 1 1612 1614
subst 1485 1437 17 1589 1615
subst 1484 860 17 1616 1614
mp 1480 1481 1617
intro 1618
mp 1479 956 1619
intro 1620
gen 1621
mp 1470 1475 1622
intro 1623
dne 1624
mp 1456 956 1625
intro 1626
gen 1627
mp 1450 1452 1628
intro 1629
dne 1630
intro 1631
mp 879 956 1632
= 17 399
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
spec 872 1 956
subst 850 874 5 1089 1639
mp 1638 956 1640
intro 1641
gen 1642
mp 877 956 1643
intro 1644
dne 1645
intro 1646
mp 880 1633 1647
intro 1648
gen 1649
mp 884 1435 1650
intro 1651
spec 866 1 956
imp 871 865
imp 865 871
imp 1655 89
imp 1654 1656
spec 412 874 956
mp 1654 956 956
intro 1659
intro 1660
mp 1657 1658 1661
intro 1662
dne 1663
mp 871 1664 956
mp 865 1653 1665
intro 1666
gen 1667
mp 873 1652 1668
intro 1669
= 381 1483
imp 1671 89
spec 863 5 956
spec 1672 1 1673
mp 861 1674 956
mp 89 956 1675
intro 1676
gen 1677
mp 863 956 1678
intro 1679
dne 1680
intro 1681
gen 1682
mp 867 1670 1683
intro 1684
imp 219 89
s 1483
+ 1687 1
= 1688 1483
imp 1689 89
all 1690
imp 1691 89
spec 196 860 956
+ 1483 1
= 1694 1483
imp 1695 89
all 1696
imp 1697 89
+ 1500 51
s 1699
+ 1700 1
= 1701 1699
imp 1702 89
all 1703
imp 1704 89
+ 1699 1
= 1706 5
imp 1707 89
all 1708
imp 1709 89
= 1701 5
imp 1711 89
all 1712
imp 1713 89
imp 1710 1714
imp 1705 1715
* 369 142
+ 1717 51
s 1718
+ 1719 1
= 1720 17
imp 1721 89
all 1722
imp 1723 89
= 1720 5
imp 1725 89
all 1726
imp 1727 89
imp 123 1728
imp 1724 1729
all 1730
s 860
spec 140 1732 956
spec 1731 860 1733
spec 1716 860 1734
* 369 183
+ 1736 1
= 1737 1483
imp 1738 89
all 1739
imp 1740 89
= 1688 1736
imp 1742 89
all 1743
imp 1744 89
* 369 243
= 1701 1746
imp 1747 89
all 1748
imp 1749 89
+ 1746 1
= 1751 5
imp 1752 89
all 1753
imp 1754 89
imp 1755 1714
imp 1750 1756
* 369 6
spec 1731 1758 1733
spec 1757 860 1759
= 1732 1758
= 1687 1
imp 1762 1714
spec 125 1732 956
spec 1763 1758 1764
+ 51 1094
+ 51 1766
= 1 1736
= 1736 1
* 1024 1145
+ 51 17
* 1024 1771
= 1772 1
+ 1145 1145
+ 1771 1771
= 1775 1
+ 5 1145
+ 51 1777
+ 17 1771
+ 51 1779
= 1780 231
+ 17 231
+ 51 25
= 1782 1783
+ 127 8
+ 5 128
= 1785 1786
all 1787
spec 34 5 956
spec 1788 51 1789
spec 1784 5 1790
refl 1778
law 1792
subst 1781 1777 1766 1791 1793
+ 1771 1
= 1795 1783
+ 1145 1
= 1797 1099
all 1798
spec 23 51 956
spec 1799 5 1800
spec 1796 1145 1801
subst 1776 1778 1767 1794 1802
* 51 1145
+ 1804 1804
* 51 1771
+ 1806 1806
= 1807 1
+ 1145 1804
+ 1771 1806
= 1810 1795
= 1806 1
* 51 51
+ 1813 1128
* 51 17
+ 1813 1815
= 1816 1
+ 51 1128
+ 51 1815
= 1819 231
spec 56 5 956
refl 1818
law 1822
subst 1820 1128 5 1821 1823
+ 1 1815
= 1816 1825
spec 56 51 956
refl 1814
law 1828
subst 1826 1813 51 1827 1829
subst 1817 1818 1145 1824 1830
* 51 231
+ 1813 55
= 1832 1833
* 51 8
+ 1128 55
= 1835 1836
all 1837
spec 74 51 956
spec 1838 51 1839
spec 1834 5 1840
subst 1812 1814 1145 1831 1841
refl 1809
law 1843
subst 1811 1804 1145 1842 1844
+ 1 1806
= 1807 1846
refl 1805
law 1848
subst 1847 1804 1145 1842 1849
subst 1808 1809 1774 1845 1850
spec 1144 1145 1151
subst 1773 1805 1774 1851 1852
subst 1773 1774 1767 1803 1853
* 1024 6
* 1024 183
= 1856 1124
= 183 1
= 25 42
spec 15 5 956
spec 1859 51 1860
+ 17 51
= 1 1862
= 1862 1
+ 5 0
s 1865
+ 17 0
s 1867
= 1868 208
add0 5
law 1870
refl 1866
law 1872
subst 1869 1865 5 1871 1873
addS 5 0
law 1875
subst 1864 1866 6 1874 1876
refl 1106
law 1878
subst 1863 1106 6 1877 1879
subst 1858 1106 1145 1861 1880
refl 1855
law 1882
subst 1857 6 1145 1881 1883
* 1 183
= 1736 1885
refl 1758
law 1887
subst 1886 369 1024 1041 1888
subst 1769 1855 1770 1884 1889
subst 1769 1770 1767 1854 1890
subst 1768 1758 1767 1891 1888
+ 1766 51
+ 17 17
+ 51 1894
+ 1895 51
= 1896 1
+ 51 1095
+ 1894 51
+ 51 1899
= 1900 231
= 1899 1
+ 17 1862
= 1903 25
refl 1107
law 1905
subst 1904 1106 1145 1861 1906
+ 1894 1
+ 17 25
= 1908 1909
= 174 1785
all 1911
spec 23 5 956
spec 1912 5 1913
spec 1910 51 1914
subst 1902 1107 1777 1907 1915
subst 1902 1777 1766 1791 1916
refl 1898
law 1918
subst 1901 1095 1766 1917 1919
+ 1895 1
+ 51 1908
= 1921 1922
spec 1799 1094 1800
spec 1923 51 1924
subst 1897 1898 1767 1920 1925
s 1766
= 1 1896
+ 1766 0
s 1929
+ 1895 0
s 1931
= 1932 208
add0 1766
law 1934
refl 1930
law 1936
subst 1933 1929 1766 1935 1937
addS 1766 0
law 1939
subst 1897 1930 1927 1938 1940
refl 1893
law 1942
subst 1928 1893 1927 1941 1943
= 1687 208
= 1483 1104
= 1482 1
* 1024 17
= 1948 1
+ 1815 1815
= 1950 1
+ 17 1815
= 1952 25
refl 1132
law 1954
subst 1953 1128 5 1821 1955
= 1950 1825
refl 1129
law 1958
subst 1957 1128 5 1821 1959
subst 1951 1132 1094 1956 1960
spec 1144 5 1151
subst 1949 1129 1094 1961 1962
= 1482 1301
refl 859
law 1965
subst 1964 369 1024 1041 1966
subst 1947 1125 1094 1963 1967
subst 1946 859 1094 1968 1614
subst 1485 1095 1766 1917 1969
refl 1732
law 1971
subst 1945 860 1766 1970 1972
subst 1762 1927 1893 1944 1973
subst 1762 1893 1767 1926 1974
subst 1762 1767 1758 1892 1975
mp 1761 1765 1976
mp 1745 1760 1977
= 1437 1483
imp 1979 89
all 1980
imp 1981 89
= 1737 859
imp 1983 89
all 1984
imp 1985 89
= 1751 1482
imp 1987 89
all 1988
imp 1989 89
= 1487 5
imp 1991 89
all 1992
imp 1993 89
imp 1994 1755
imp 1990 1995
* 369 485
+ 1997 1
= 1998 17
imp 1999 89
all 2000
imp 2001 89
= 1998 5
imp 2003 89
all 2004
imp 2005 89
imp 123 2006
imp 2002 2007
all 2008
spec 140 1758 956
spec 2009 381 2010
spec 1996 860 2011
= 508 5
imp 2013 89
all 2014
imp 2015 89
= 1751 859
imp 2017 89
all 2018
imp 2019 89
imp 2016 2020
imp 1010 2021
= 1487 859
imp 2023 89
all 2024
imp 2025 89
imp 123 2026
imp 1010 2027
all 2028
= 1006 127
imp 2030 89
all 2031
imp 2032 89
= 1487 163
imp 2034 89
all 2035
imp 2036 89
imp 123 2037
imp 2033 2038
all 2039
all 2040
spec 172 369 956
spec 2041 369 2042
spec 2029 6 2043
spec 2022 1 2044
spec 107 369 956
mp 1010 2045 2046
spec 483 1 956
spec 482 5 2048
mp 1686 2049 956
mp 201 2047 2050
mp 1986 2012 2051
imp 1123 1994
spec 125 381 956
spec 2053 860 2054
mp 861 2055 956
mp 1982 2052 2056
mp 1741 1978 2057
mp 1692 1735 2058
spec 107 860 956
mp 1698 2059 2060
mp 1692 1693 2061
mp 89 956 2062
intro 2063
s 1482
+ 2065 1
= 2066 1482
imp 2067 89
all 2068
imp 2069 89
spec 196 859 956
= 1487 1482
imp 2072 89
all 2073
imp 2074 89
s 1500
+ 2076 1
= 2077 1500
imp 2078 89
all 2079
imp 2080 89
= 1501 5
imp 2082 89
all 2083
imp 2084 89
= 2077 5
imp 2086 89
all 2087
imp 2088 89
imp 2085 2089
imp 2081 2090
s 1717
+ 2092 1
= 2093 17
imp 2094 89
all 2095
imp 2096 89
= 2093 5
imp 2098 89
all 2099
imp 2100 89
imp 123 2101
imp 2097 2102
all 2103
s 859
spec 140 2105 956
spec 2104 859 2106
spec 2091 859 2107
= 1437 1482
imp 2109 89
all 2110
imp 2111 89
= 2066 859
imp 2113 89
all 2114
imp 2115 89
= 2077 1482
imp 2117 89
all 2118
imp 2119 89
imp 1994 2089
imp 2120 2121
spec 2104 381 2106
spec 2122 859 2123
= 2105 381
= 2065 1
imp 2126 2089
spec 125 2105 956
spec 2127 381 2128
= 1 859
subst 2130 381 860 956 1156
subst 1484 860 1766 1970 1614
s 1094
= 1 1899
+ 1094 0
s 2135
+ 1894 0
s 2137
= 2138 208
add0 1094
law 2140
refl 2136
law 2142
subst 2139 2135 1094 2141 2143
addS 1094 0
law 2145
subst 1902 2136 2133 2144 2146
refl 1095
law 2148
subst 2134 1095 2133 2147 2149
= 2065 208
refl 2105
law 2152
subst 2151 859 1094 1968 2153
subst 2126 2133 1095 2150 2154
subst 2126 1095 1766 1917 2155
subst 2126 1766 860 2132 2156
subst 2126 860 381 2131 2157
mp 2125 2129 2158
mp 2116 2124 2159
spec 2029 1 2043
spec 2028 5 2161
mp 1010 2162 2046
mp 219 2163 956
mp 2112 2160 2164
mp 2070 2108 2165
spec 107 859 956
mp 2075 2166 2167
mp 2070 2071 2168
mp 89 956 2169
intro 2170
mp 1686 2064 2171
intro 2172
dne 2173
intro 2174
gen 2175
gen 2176
mp 864 1685 2177
intro 2178
imp 1468 395
spec 397 5 956
spec 2180 1 2181
mp 393 2182 956
= 381 17
imp 2184 89
all 2185
imp 2186 89
imp 1637 2187
imp 2187 1637
imp 2189 89
imp 2188 2190
spec 412 5 956
mp 2189 956 956
intro 2193
intro 2194
mp 2191 2192 2195
intro 2196
dne 2197
imp 206 2187
imp 2187 206
imp 2200 89
imp 2199 2201
= 381 127
imp 2203 89
all 2204
imp 2205 89
imp 206 2206
imp 2206 206
imp 2208 89
imp 2207 2209
imp 2210 89
imp 1468 2211
= 70 142
imp 2213 89
all 2214
imp 2215 89
imp 206 2216
imp 2216 206
imp 2218 89
imp 2217 2219
imp 2220 89
imp 834 2221
all 2222
spec 812 5 956
spec 2223 369 2224
spec 2212 1 2225
mp 393 2226 956
mp 2199 956 956
intro 2228
intro 2229
mp 2202 2227 2230
intro 2231
dne 2232
mp 206 2233 956
mp 2187 2198 2234
mp 1637 956 2235
intro 2236
mp 207 2183 2237
intro 2238
gen 2239
intro 2240
mp 853 956 2241
imp 393 89
all 2243
spec 364 1 956
spec 363 369 2245
= 0 51
= 231 51
imp 2248 89
all 2249
imp 2250 89
= 0 1
imp 2252 89
imp 235 2253
spec 204 0 956
spec 2254 51 2255
spec 241 0 956
mp 2251 2256 2257
imp 1468 394
spec 2259 1 956
mp 393 2260 956
imp 1468 206
all 2262
imp 1637 2263
imp 2263 1637
imp 2265 89
imp 2264 2266
spec 848 5 956
mp 2264 956 956
intro 2269
intro 2270
mp 2267 2268 2271
intro 2272
dne 2273
mp 1637 2274 956
spec 2262 1 2275
mp 393 2276 956
subst 371 1 0 2277 1377
subst 2252 1 51 2261 2278
mp 2247 2258 2279
mp 89 956 2280
intro 2281
gen 2282
mp 2244 2246 2283
intro 2284
dne 2285
intro 2286
intro 2287
mp 854 2242 2288
intro 2289
gen 2290
mp 858 2179 2291
intro 2292
+ 17 859
+ 0 381
= 2294 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
+ 127 69
+ 0 70
= 2303 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 360 206
all 2312
imp 235 2313
imp 2311 2314
spec 840 1 956
spec 839 0 2316
spec 2315 369 2317
imp 407 2302
spec 610 369 956
spec 2319 1 2320
mp 407 2321 1072
mp 2302 2318 2322
= 1024 369
spec 374 51 956
mp 2324 2325 1044
intro 2326
mp 376 2323 2327
intro 2328
mp 844 956 2329
mp 409 956 956
intro 2331
intro 2332
mp 411 1065 2333
intro 2334
dne 2335
imp 2302 407
spec 456 369 956
spec 2337 1 2338
+ 127 859
= 2340 2295
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
+ 142 859
+ 17 381
= 2348 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
spec 2262 1 956
mp 393 2357 956
+ 127 381
= 2294 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
= 2340 2349
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 2366
all 2374
spec 480 369 956
spec 2375 1 2376
spec 2374 5 2377
+ 142 381
= 2294 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 1468 2386
+ 487 325
= 442 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 834 2395
all 2396
spec 564 5 956
spec 2397 369 2398
spec 2387 1 2399
mp 393 2400 956
mp 2366 2378 2401
subst 2356 1 0 2358 2402
mp 2347 956 2403
intro 2404
gen 2405
mp 2244 2246 2406
intro 2407
dne 2408
mp 2302 2339 2409
mp 407 2336 2410
intro 2411
mp 845 2330 2412
intro 2413
gen 2414
mp 849 2293 2415
intro 2416
= 508 17
imp 2418 89
all 2419
imp 2420 89
= 184 142
imp 2422 89
all 2423
imp 2424 89
imp 290 119
imp 2425 2426
imp 667 2427
all 2428
spec 657 5 956
spec 2429 1 2430
spec 655 17 2431
+ 487 163
= 2433 554
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
+ 744 460
= 459 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
+ 744 458
= 2449 461
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 468
imp 2448 2457
+ 142 745
+ 127 747
= 2459 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
+ 127 745
+ 17 747
= 2468 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
= 2459 2469
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2476 2483
imp 2467 2484
all 2485
all 2486
spec 679 5 956
spec 2487 1 2488
spec 677 127 2489
spec 2458 17 2490
imp 280 1538
= 326 487
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 265 2497
imp 2498 89
imp 286 2499
imp 2500 89
imp 2492 2501
imp 2502 89
= 469 2441
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2503 2510
imp 281 1566
= 349 744
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 348 2517
imp 2518 89
imp 313 2519
imp 2520 89
imp 2512 2521
imp 2522 89
v n7
+ 2524 325
= 442 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2523 2532
all 2533
spec 564 127 956
spec 2534 5 2535
spec 2511 1 2536
mp 834 2537 956
mp 2395 2491 2538
mp 2440 2539 956
mp 561 2432 2540
mp 831 956 956
intro 2542
intro 2543
mp 833 956 2544
intro 2545
dne 2546
= 231 243
imp 2548 89
all 2549
imp 2550 89
= 231 485
imp 2552 89
all 2553
imp 2554 89
= 486 5
imp 2556 89
all 2557
imp 2558 89
imp 2559 235
imp 2555 2560
imp 123 235
imp 313 2562
all 2563
spec 140 51 956
spec 2564 183 2565
spec 2561 5 2566
= 2 127
imp 2568 89
all 2569
imp 2570 89
imp 112 241
spec 190 0 956
spec 2572 17 2573
spec 112 17 956
mp 2571 2574 2575
mp 2551 2567 2576
mp 2421 2577 956
mp 313 2547 2578
mp 348 956 956
intro 2580
intro 2581
mp 829 2579 2582
intro 2583
dne 2584
mp 348 2541 2585
mp 2421 2586 956
intro 2587
gen 2588
intro 2589
intro 2590
gen 2591
gen 2592
gen 2593
mp 841 2417 2594
intro 2595
+ 142 163
= 2597 443
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
+ 0 460
= 469 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 431
spec 456 5 956
spec 2613 17 2614
+ 487 458
= 2616 461
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
+ 17 578
= 2624 591
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 667 2631
all 2632
spec 480 5 956
spec 2633 1 2634
spec 478 17 2635
+ 487 460
= 469 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 337 2644
imp 281 1538
= 349 487
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 348 2651
imp 2652 89
imp 313 2653
imp 2654 89
imp 2646 2655
imp 2656 89
+ 744 325
= 442 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2657 2665
all 2666
spec 564 17 956
spec 2667 5 2668
spec 2645 1 2669
mp 360 2670 956
mp 561 2636 2671
subst 2623 1 0 956 2672
mp 2604 2615 2673
intro 2674
mp 805 956 2675
imp 280 206
= 326 0
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 265 2682
imp 2683 89
imp 286 2684
imp 2685 89
imp 2677 2686
imp 2687 89
imp 2688 89
all 2689
imp 797 89
all 2691
imp 2692 89
spec 364 0 956
spec 2693 5 2694
= 127 0
imp 2696 206
= 231 142
imp 2698 89
all 2699
imp 2700 89
+ 460 5
= 2702 0
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 290 2707
imp 2708 89
imp 2701 2709
imp 2710 89
imp 2697 2711
imp 2712 89
imp 2713 206
spec 799 17 956
spec 2714 1 2715
mp 2688 2716 956
= 2616 2605
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 119
imp 119 2724
imp 2726 89
imp 2725 2727
= 17 142
imp 2696 2729
= 508 142
imp 2731 89
all 2732
imp 2733 89
+ 460 127
= 2735 487
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2701 2742
imp 2743 89
imp 2730 2744
imp 2745 89
+ 744 578
+ 0 581
= 2747 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 529
imp 529 2755
imp 2757 89
imp 2756 2758
imp 2759 89
imp 2713 2760
imp 2746 2761
= 5 487
imp 708 2763
= 719 744
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 718 2769
imp 2770 89
imp 714 2771
imp 2772 89
imp 2764 2773
imp 2774 89
imp 708 206
= 732 0
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 522 2781
imp 2782 89
imp 714 2783
imp 2784 89
imp 2776 2785
imp 2786 89
+ 2524 745
+ 0 747
= 2788 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 119
imp 119 2796
imp 2798 89
imp 2797 2799
imp 2800 89
imp 2787 2801
imp 2775 2802
all 2803
= 487 0
= 5 744
imp 2805 2806
= 231 744
imp 2808 89
all 2809
imp 2810 89
= 184 744
imp 2812 89
all 2813
imp 2814 89
+ 747 17
= 2816 2524
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2815 2821
imp 2822 89
imp 2811 2823
imp 2824 89
imp 2807 2825
imp 2826 89
imp 2805 343
= 7 744
imp 2829 89
all 2830
imp 2831 89
+ 747 5
= 2833 127
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
imp 2811 2840
imp 2841 89
imp 2828 2842
imp 2843 89
v n8
* 2524 5
+ 2845 2846
* 2524 1
+ 142 2848
= 2847 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 119
imp 119 2856
imp 2858 89
imp 2857 2859
imp 2860 89
imp 2844 2861
imp 2827 2862
all 2863
all 2864
= 744 0
imp 2866 709
= 231 2524
imp 2868 89
all 2869
imp 2870 89
= 184 2524
imp 2872 89
all 2873
imp 2874 89
+ 2848 17
= 2876 142
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2871 2883
imp 2884 89
imp 2867 2885
imp 2886 89
imp 2866 343
= 7 2524
imp 2889 89
all 2890
imp 2891 89
+ 2848 5
= 2893 127
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2892 2898
imp 2899 89
imp 2871 2900
imp 2901 89
imp 2888 2902
imp 2903 89
* 2845 5
+ 487 2905
* 2845 1
+ 142 2907
= 2906 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 119
imp 119 2915
imp 2917 89
imp 2916 2918
imp 2919 89
imp 2904 2920
imp 2887 2921
all 2922
all 2923
all 2924
spec 766 17 956
spec 2925 127 2926
spec 2865 0 2927
spec 2804 5 2928
spec 2762 1 2929
mp 780 2930 956
mp 2688 2931 956
mp 2725 956 956
intro 2933
intro 2934
mp 2728 2932 2935
intro 2936
dne 2937
= 325 142
imp 2939 89
all 2940
imp 2941 89
= 460 5
imp 2943 89
all 2944
imp 2945 89
= 2624 2748
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2946 2953
spec 610 17 956
spec 2954 127 2955
mp 2942 2956 956
mp 2724 2938 2957
subst 529 1 0 2717 2958
mp 281 956 2959
intro 2960
gen 2961
mp 2690 2695 2962
intro 2963
dne 2964
intro 2965
mp 806 2676 2966
intro 2967
intro 2968
gen 2969
gen 2970
gen 2971
mp 813 2596 2972
intro 2973
= 0 0
imp 281 2975
+ 70 0
= 2977 0
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 313 2982
imp 2983 89
imp 313 2984
imp 2985 89
imp 2976 2986
imp 2987 89
= 769 0
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 652 2993
imp 2994 89
imp 286 2995
imp 2996 89
imp 282 2997
imp 2998 89
imp 2688 119
imp 2999 3000
imp 2696 281
+ 460 17
= 3003 0
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 2425 3008
imp 3009 89
imp 2701 3010
imp 3011 89
imp 3002 3012
imp 3013 89
imp 2713 119
imp 3014 3015
all 3016
all 3001
all 3018
spec 785 0 956
spec 3019 5 3020
spec 3017 1 3021
spec 3001 0 3022
mp 797 3023 956
refl 0
law 3025
intro 3026
mp 2976 956 3027
mp 313 956 956
* 5 0
+ 3030 0
= 3031 0
spec 2979 0 956
* 17 0
+ 3034 0
= 3035 1
+ 0 0
add0 0
law 3038
= 3035 1048
mul0 5
law 3041
refl 3031
law 3043
subst 3040 3030 0 3042 3044
subst 3036 3037 0 3039 3045
mp 3032 3033 3046
intro 3047
mp 2981 3029 3048
intro 3049
intro 3050
mp 2985 3028 3051
intro 3052
mp 2988 3024 3053
intro 3054
gen 3055
gen 3056
mp 800 2974 3057
intro 3058
imp 280 89
imp 2734 771
imp 3061 89
= 3003 487
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 2425 3067
imp 3068 89
= 127 17
imp 512 3064
imp 3071 89
imp 3070 89
imp 119 3073
= 486 487
imp 3075 89
all 3076
imp 3077 89
+ 458 127
= 3079 487
imp 3080 89
imp 3078 3081
imp 3082 89
+ 488 1
= 3084 744
imp 3085 89
all 3086
imp 3087 89
* 487 17
+ 3089 142
= 3090 744
imp 3091 89
imp 3088 3092
imp 3093 89
+ 578 1
= 3095 744
imp 3096 89
imp 2832 3097
imp 3098 89
= 142 1
imp 3100 89
imp 37 3101
imp 3102 89
imp 3099 3103
imp 3094 3104
s 744
+ 3106 1
= 3107 2524
imp 3108 89
all 3109
imp 3110 89
* 744 127
+ 3112 487
= 3113 2524
imp 3114 89
imp 3111 3115
imp 3116 89
+ 745 1
= 3118 2524
imp 3119 89
imp 2892 3120
imp 3121 89
= 487 1
imp 3123 89
imp 528 3124
imp 3125 89
imp 3122 3126
imp 3117 3127
all 3128
= 508 2845
imp 3130 89
all 3131
imp 3132 89
* 2524 142
+ 3134 17
= 3135 2845
imp 3136 89
imp 3133 3137
imp 3138 89
= 7 2845
imp 3140 89
all 3141
imp 3142 89
+ 2846 1
= 3144 2845
imp 3145 89
imp 3143 3146
imp 3147 89
= 142 5
imp 3149 530
imp 3150 89
imp 3148 3151
imp 3139 3152
all 3153
all 3154
v n9
= 508 3156
imp 3157 89
all 3158
imp 3159 89
* 2845 127
+ 3161 17
= 3162 3156
imp 3163 89
imp 3160 3164
imp 3165 89
= 7 3156
imp 3167 89
all 3168
imp 3169 89
+ 2905 1
= 3171 3156
imp 3172 89
imp 3170 3173
imp 3174 89
imp 3175 532
imp 3166 3176
all 3177
all 3178
all 3179
v n10
= 514 3181
imp 3182 89
imp 512 3183
imp 3184 89
= 523 3181
imp 3186 89
imp 522 3187
imp 3188 89
imp 3189 532
imp 3185 3190
all 3191
all 3192
all 3193
all 3194
spec 539 487 956
spec 3195 142 3196
spec 3180 5 3197
spec 3155 127 3198
spec 3129 1 3199
spec 3105 17 3200
mp 3083 3201 956
mp 3072 3202 956
mp 3070 956 956
intro 3204
intro 3205
mp 3074 3203 3206
intro 3207
dne 3208
intro 3209
mp 512 956 956
mp 3063 3211 956
intro 3212
mp 3072 3210 3213
mp 3070 956 3214
intro 3215
gen 3216
mp 3065 956 3217
intro 3218
dne 3219
intro 3220
mp 3066 956 956
intro 3222
intro 3223
mp 3068 956 3224
intro 3225
dne 3226
mp 3066 3221 3227
intro 3228
mp 2425 956 956
intro 3230
intro 3231
mp 3068 956 3232
intro 3233
dne 3234
mp 2425 3229 3235
intro 3236
= 5 142
imp 2696 3238
imp 2701 3069
imp 3240 89
imp 3239 3241
mp 3240 956 956
intro 3243
intro 3244
mp 3242 956 3245
intro 3246
dne 3247
= 0 127
imp 3249 89
= 2 142
imp 3251 89
all 3252
imp 3253 89
imp 2253 235
imp 112 3255
spec 225 0 956
spec 3256 127 3257
spec 112 127 956
mp 3254 3258 3259
subst 206 0 127 956 3026
mp 2696 956 3261
intro 3262
mp 3250 3260 3263
mp 2701 3248 3264
mp 3069 3237 3265
intro 3266
mp 2734 956 956
mp 770 3268 956
intro 3269
mp 3062 3267 3270
mp 37 956 3271
intro 3272
gen 3273
mp 772 956 3274
intro 3275
dne 3276
intro 3277
mp 773 956 956
intro 3279
intro 3280
mp 775 956 3281
intro 3282
dne 3283
mp 773 3278 3284
intro 3285
mp 652 956 956
intro 3287
intro 3288
mp 775 956 3289
intro 3290
dne 3291
mp 652 3286 3292
intro 3293
mp 777 956 956
intro 3295
intro 3296
mp 779 956 3297
intro 3298
dne 3299
= 0 17
imp 3301 89
spec 3256 17 3257
mp 2571 3303 2575
subst 206 0 17 956 3026
mp 280 956 3305
intro 3306
mp 3302 3304 3307
mp 286 3300 3308
mp 776 3294 3309
mp 119 956 3310
intro 3311
mp 324 956 956
intro 3313
intro 3314
mp 336 956 3315
intro 3316
dne 3317
mp 280 3318 956
subst 371 1 127 3319 1377
mp 768 956 956
intro 3321
intro 3322
mp 779 956 3323
intro 3324
dne 3325
mp 280 3326 956
subst 529 127 1 3320 3327
mp 119 956 3328
intro 3329
mp 3060 3312 3330
intro 3331
dne 3332
intro 3333
intro 3334
gen 3335
gen 3336
gen 3337
gen 3338
mp 786 3059 3339
intro 3340
imp 708 89
+ 142 2846
+ 17 2848
= 3343 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
= 508 744
imp 3352 89
all 3353
imp 3354 89
imp 2832 529
imp 3355 3356
imp 3351 3357
+ 127 2905
+ 17 2907
= 3359 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 2892 119
imp 2875 3368
imp 3367 3369
all 3370
spec 657 142 956
spec 3371 5 3372
spec 3358 1 3373
= 746 2469
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
+ 487 747
= 2468 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
+ 744 2848
= 3343 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
+ 744 2846
= 3398 3344
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 3351
imp 3397 3406
+ 127 2907
= 2906 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
= 2906 3360
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3367 3422
imp 3415 3423
all 3424
* 3156 5
+ 142 3426
* 3156 1
+ 127 3428
= 3427 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
+ 127 3426
+ 17 3428
= 3437 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
= 3427 3438
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3445 3452
imp 3436 3453
all 3454
all 3455
spec 679 142 956
spec 3456 5 3457
spec 3425 127 3458
spec 3407 1 3459
imp 2805 1538
= 2833 487
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 2832 3466
imp 3467 89
imp 2811 3468
imp 3469 89
imp 3461 3470
imp 3471 89
+ 17 2846
= 3473 3390
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3472 3480
spec 2534 142 2535
spec 3481 5 3482
mp 730 3483 956
mp 3389 3460 3484
+ 487 2848
= 3398 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
+ 487 2846
= 3494 3344
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 3405
imp 3493 3502
+ 2524 2905
= 3504 3408
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
= 3504 3360
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3367 3518
imp 3511 3519
all 3520
spec 3456 127 3457
spec 3521 17 3522
spec 3503 1 3523
mp 755 3524 956
+ 17 745
= 3526 748
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
+ 127 2846
= 3534 3344
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
+ 127 2848
= 3473 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3541 3549
+ 17 2905
= 3551 3408
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3367 3558
all 3559
spec 480 142 956
spec 3560 1 3561
spec 3550 17 3562
imp 2805 323
= 2833 142
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 2832 3569
imp 3570 89
imp 2811 3571
imp 3572 89
imp 3564 3573
imp 3574 89
= 3473 3486
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3575 3582
spec 2667 142 2668
spec 3583 1 3584
mp 743 3585 956
mp 3533 3563 3586
mp 2483 3525 3587
mp 3381 3485 3588
mp 2476 3374 3589
mp 727 956 956
intro 3591
intro 3592
mp 729 956 3593
intro 3594
dne 3595
= 0 142
imp 3597 89
= 2 487
imp 3599 89
all 3600
imp 3601 89
spec 3256 142 3257
spec 112 142 956
mp 3602 3603 3604
subst 206 0 142 956 3026
mp 708 956 3606
intro 3607
mp 3598 3605 3608
mp 714 3596 3609
mp 718 956 956
intro 3611
intro 3612
mp 725 3610 3613
intro 3614
dne 3615
mp 718 3590 3616
mp 740 956 956
intro 3618
intro 3619
mp 742 956 3620
intro 3621
dne 3622
mp 714 3623 3609
mp 522 956 956
intro 3625
intro 3626
mp 738 3624 3627
intro 3628
dne 3629
mp 522 3617 3630
mp 119 956 3631
intro 3632
mp 731 956 956
intro 3634
intro 3635
mp 742 956 3636
intro 3637
dne 3638
mp 708 3639 956
subst 371 1 17 3640 1377
+ 487 691
+ 142 48
= 3642 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 3070
imp 3070 3650
imp 3652 89
imp 3651 3653
+ 744 691
= 3655 693
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 3100
imp 3100 3662
imp 3664 89
imp 3663 3665
imp 3666 89
spec 706 127 956
spec 3667 17 3668
mp 3651 956 956
intro 3670
intro 3671
mp 3654 3669 3672
intro 3673
dne 3674
+ 744 69
+ 487 70
= 3676 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
subst 3684 142 0 956 956
mp 3650 3675 3685
subst 3100 17 1 3641 3686
mp 710 956 956
intro 3688
intro 3689
mp 729 956 3690
intro 3691
dne 3692
mp 708 3693 956
subst 529 127 1 3687 3694
mp 119 956 3695
intro 3696
mp 3342 3633 3697
intro 3698
dne 3699
intro 3700
mp 756 956 3701
= 2468 748
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
= 746 2460
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
= 3398 2849
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3351 3405
imp 3723 3724
spec 3521 5 3522
spec 3725 17 3726
= 3473 2849
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3351 3734
spec 3560 5 3561
spec 3735 127 3736
mp 3389 3737 3484
mp 3716 3727 3738
subst 343 5 1 956 1088
subst 3582 1 5 3740 3586
mp 3709 3739 3741
intro 3742
mp 757 3702 3743
intro 3744
intro 3745
intro 3746
gen 3747
gen 3748
gen 3749
gen 3750
gen 3751
mp 767 3341 3752
intro 3753
* 0 17
+ 142 3755
= 3756 1
= 692 1
add0 17
law 3759
= 692 128
refl 693
law 3762
subst 3761 48 0 1404 3763
subst 3758 1867 17 3760 3764
subst 3757 693 17 3765 956
= 1 3756
+ 127 0
add0 127
law 3769
= 3756 143
spec 49 5 956
refl 692
law 3773
subst 3771 691 0 3772 3774
subst 3757 3768 127 3770 3775
subst 3767 692 127 3776 3774
subst 3100 692 17 3766 3777
mp 3070 956 3778
intro 3779
gen 3780
mp 696 956 3781
intro 3782
dne 3783
mp 37 956 3784
intro 3785
gen 3786
mp 699 956 3787
intro 3788
dne 3789
intro 3790
mp 701 956 3791
+ 142 691
= 3793 693
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
+ 17 691
= 3801 693
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
spec 689 0 956
spec 3808 5 3809
subst 3800 5 1 956 3810
intro 3811
mp 702 3792 3812
intro 3813
gen 3814
gen 3815
mp 707 3754 3816
intro 3817
+ 5 3034
+ 5 70
= 3819 3820
imp 3821 89
all 3822
imp 3823 89
spec 686 0 956
+ 1 3030
= 3826 3826
spec 3822 0 956
refl 3826
law 3829
mp 3827 3828 3830
intro 3831
mp 3824 3825 3832
intro 3833
gen 3834
gen 3835
mp 690 3818 3836
intro 3837
= 3494 2849
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
+ 487 2907
= 3504 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
+ 2845 3426
+ 744 3428
= 3853 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
* 2845 148
+ 2524 3862
= 3863 3845
imp 3864 89
all 3865
imp 3866 89
spec 3859 150 956
* 2524 150
+ 744 3869
* 2524 25
+ 142 3871
= 3870 3872
spec 3865 25 956
= 3863 1
* 2524 127
+ 744 3876
+ 3877 2846
* 2845 142
+ 2524 3879
* 2845 17
+ 3880 3881
= 3882 1
* 2524 17
+ 487 3884
+ 3885 2846
+ 744 3161
+ 3887 3881
= 3888 1
+ 3494 3884
+ 744 3881
+ 3891 3161
= 3892 1
+ 2849 3884
+ 2906 3161
= 3895 1
* 1 2524
* 17 2524
+ 3898 142
+ 3897 3899
* 2845 150
+ 487 3901
= 1 3902
= 3902 1
+ 3897 3898
+ 142 3905
* 5 2845
* 127 2845
+ 3907 3908
+ 487 3909
= 3910 1
+ 142 3898
+ 3897 3912
+ 487 3908
+ 3907 3914
+ 3907 1
= 3915 3916
+ 487 1
+ 1 487
= 3918 3919
spec 15 142 956
spec 3920 3898 3921
refl 3913
law 3923
subst 3917 3912 3899 3922 3924
+ 487 3916
+ 3907 3918
= 3926 3927
+ 744 8
+ 744 1
+ 5 3930
= 3929 3931
all 3932
spec 34 142 956
spec 3933 3897 3934
spec 3928 3898 3935
subst 3911 3913 3900 3925 3936
= 3902 3918
= 3901 1
* 2524 42
* 2845 639
= 3941 1
+ 2848 3884
+ 2905 3161
= 3944 1
+ 3897 3884
+ 3907 3161
= 3947 3916
* 1 2845
= 2907 3949
spec 66 2524 956
spec 3950 17 3951
refl 3946
law 3953
subst 3948 3884 3898 3952 3954
+ 1 3161
= 3944 3956
spec 3950 1 3951
refl 3943
law 3959
subst 3957 2848 3897 3958 3960
subst 3945 3946 3905 3955 3961
* 2845 8
+ 2905 2907
= 3963 3964
* 3156 8
+ 3426 3428
= 3966 3967
all 3968
spec 74 2524 956
spec 3969 1 3970
spec 3965 17 3971
subst 3942 3943 3905 3962 3972
= 3901 2907
+ 1 127
= 128 3975
spec 15 17 956
spec 3976 1 3977
refl 3871
law 3979
subst 3974 25 42 3978 3980
subst 3939 3940 3905 3973 3981
refl 3872
law 3983
subst 3938 3871 3905 3982 3984
subst 3904 3906 3900 3937 3985
subst 3903 3872 3900 3986 3984
+ 3897 142
+ 3988 3898
+ 3907 487
+ 3990 3908
= 3991 1
+ 3990 1
= 3993 3927
* 17 3156
+ 3995 5
+ 3996 1
+ 3995 8
= 3997 3998
all 3999
spec 23 3897 956
spec 4000 142 4001
spec 3994 3898 4002
subst 3992 3913 3900 3925 4003
+ 3988 3884
+ 3990 3161
= 4006 3993
refl 4005
law 4008
subst 4007 3884 3898 3952 4009
= 3895 3956
= 2906 1
+ 142 3897
spec 3920 3897 3921
= 2906 3918
refl 2849
law 4016
subst 4015 2848 3897 3958 4017
subst 4012 4013 3988 4014 4018
refl 3894
law 4020
subst 4011 2849 3988 4019 4021
subst 3896 4005 3989 4010 4022
subst 3896 3989 3900 4004 4023
subst 3896 3900 3872 3987 4024
= 3892 3956
refl 3890
law 4027
subst 4026 3494 2849 956 4028
subst 3893 3894 3872 4025 4029
* 5 2524
+ 3898 487
+ 4031 4032
= 1 3892
+ 4031 487
+ 4035 3898
* 17 2845
+ 4037 744
+ 4038 3908
= 4039 1
+ 487 3898
+ 4031 4041
+ 744 3908
+ 4037 4043
+ 4037 1
= 4044 4045
+ 1 744
= 3930 4047
spec 15 487 956
spec 4048 3898 4049
refl 4042
law 4051
subst 4046 4041 4032 4050 4052
+ 4038 1
+ 4037 3930
= 4054 4055
* 127 3156
+ 4057 5
+ 4058 1
+ 4057 8
= 4059 4060
all 4061
spec 23 4031 956
spec 4062 487 4063
spec 4056 3898 4064
subst 4040 4042 4033 4053 4065
+ 4035 3884
+ 4038 3161
= 4068 4054
refl 4067
law 4070
subst 4069 3884 3898 3952 4071
= 3891 1
+ 487 4031
spec 4048 4031 4049
= 3891 3930
spec 3950 5 3951
refl 3494
law 4078
subst 4076 2846 4031 4077 4079
subst 4073 4074 4035 4075 4080
subst 4026 3494 4035 4081 4028
subst 3893 4067 4036 4072 4082
subst 3893 4036 4033 4066 4083
subst 4034 3890 4033 4084 4028
+ 4032 4031
+ 3908 744
+ 4087 4037
= 4088 1
+ 3898 4035
+ 3908 4045
+ 3908 1
+ 4037 4092
= 4091 4093
* 142 3156
+ 4095 8
+ 4095 1
+ 5 4097
= 4096 4098
all 4099
spec 34 3898 956
spec 4100 4031 4101
spec 4094 487 4102
+ 3898 4074
+ 744 4037
+ 3908 4105
= 4106 4092
refl 4104
law 4108
subst 4107 4074 4035 4075 4109
+ 4087 1
+ 3908 3930
= 4111 4112
+ 4095 5
+ 4114 1
= 4115 4096
all 4116
spec 23 3898 956
spec 4117 487 4118
spec 4113 4031 4119
subst 4089 4104 4090 4110 4120
subst 4089 4090 4033 4103 4121
+ 4032 2846
+ 4087 3881
= 4124 4111
refl 4123
law 4126
subst 4125 2846 4031 4077 4127
+ 1 3881
= 3888 4129
= 3887 1
= 3887 3930
refl 3885
law 4133
subst 4132 3884 3898 3952 4134
subst 4131 4041 4032 4050 4135
refl 3886
law 4137
subst 4130 3885 4032 4136 4138
subst 3889 4123 4086 4128 4139
subst 3889 4086 4033 4122 4140
subst 3889 4033 3890 4085 4141
subst 3889 3890 3872 4030 4142
= 3882 4129
refl 3878
law 4145
subst 4144 3877 3885 956 4146
subst 3883 3886 3872 4143 4147
* 127 2524
+ 4149 744
+ 4031 4150
= 1 3882
+ 4150 4031
* 142 2845
+ 4154 2524
+ 4155 4037
= 4156 1
+ 4031 744
+ 4149 4158
+ 4154 4045
+ 4154 1
+ 4037 4161
= 4160 4162
* 487 3156
+ 4164 8
+ 4164 1
+ 5 4166
= 4165 4167
all 4168
spec 34 4149 956
spec 4169 4031 4170
spec 4163 744 4171
+ 744 4031
+ 4149 4173
+ 2524 4037
+ 4154 4175
= 4176 4161
+ 2524 1
+ 1 2524
= 4178 4179
spec 15 744 956
spec 4180 4031 4181
refl 4174
law 4183
subst 4177 4173 4158 4182 4184
+ 4155 1
+ 4154 4178
= 4186 4187
+ 4164 5
+ 4189 1
= 4190 4165
all 4191
spec 23 4149 956
spec 4192 744 4193
spec 4188 4031 4194
subst 4157 4174 4159 4185 4195
subst 4157 4159 4151 4172 4196
+ 4150 2846
+ 4155 3881
= 4199 4186
refl 4198
law 4201
subst 4200 2846 4031 4077 4202
= 3880 1
+ 744 4149
spec 4180 4149 4181
= 3880 4178
spec 3950 127 3951
refl 3877
law 4209
subst 4207 3876 4149 4208 4210
subst 4204 4205 4150 4206 4211
subst 4144 3877 4150 4212 4146
subst 3883 4198 4153 4203 4213
subst 3883 4153 4151 4197 4214
subst 4152 3878 4151 4215 4146
+ 4031 4149
+ 744 4217
+ 4037 4154
+ 2524 4219
= 4220 1
+ 4031 4205
+ 2524 4154
+ 4037 4223
= 4224 4045
refl 4222
law 4226
subst 4225 4205 4150 4206 4227
+ 2524 4045
+ 4037 4178
= 4229 4230
+ 2845 8
+ 2845 1
+ 5 4233
= 4232 4234
all 4235
spec 34 744 956
spec 4236 4031 4237
spec 4231 4149 4238
subst 4221 4222 4151 4228 4239
= 3863 4178
= 3862 1
* 2524 639
* 2845 577
= 4244 1
+ 2846 3876
+ 3881 3879
= 4247 1
+ 4031 3876
+ 4037 3879
= 4250 4045
refl 4249
law 4252
subst 4251 3876 4149 4208 4253
+ 1 3879
= 4247 4255
refl 4246
law 4257
subst 4256 2846 4031 4077 4258
subst 4248 4249 4217 4254 4259
* 2845 25
+ 3881 2907
= 4261 4262
spec 3969 5 3970
spec 4263 127 4264
subst 4245 4246 4217 4260 4265
= 3862 2907
+ 1 142
= 143 4268
spec 15 127 956
spec 4269 5 4270
refl 3869
law 4272
subst 4267 150 639 4271 4273
subst 4242 4243 4217 4266 4274
refl 3870
law 4276
subst 4241 3869 4217 4275 4277
subst 3875 4218 4151 4240 4278
subst 3875 4151 3878 4216 4279
subst 3875 3878 3872 4148 4280
mp 3873 3874 4281
intro 4282
mp 3867 3868 4283
intro 4284
mp 3861 956 4285
intro 4286
gen 4287
mp 3841 956 4288
intro 4289
dne 4290
mp 3852 956 4291
intro 4292
gen 4293
mp 3844 956 4294
intro 4295
dne 4296
mp 3723 956 4297
intro 4298
gen 4299
mp 594 956 4300
intro 4301
dne 4302
mp 3716 956 4303
intro 4304
gen 4305
mp 597 956 4306
intro 4307
dne 4308
intro 4309
intro 4310
gen 4311
gen 4312
gen 4313
gen 4314
mp 680 3838 4315
intro 4316
+ 5 142
= 508 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 136
imp 674 4323
+ 5 487
= 184 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 123
imp 2476 4330
all 4331
spec 647 17 956
spec 4332 5 4333
spec 4324 1 4334
mp 468 4335 956
= 128 639
imp 4337 89
all 4338
imp 4339 89
= 143 5
imp 4341 89
all 4342
imp 4343 89
imp 4344 2016
imp 2734 4345
= 486 17
imp 4347 89
all 4348
imp 4349 89
imp 123 2559
imp 4350 4351
all 4352
spec 140 6 956
spec 4353 17 4354
spec 4346 42 4355
mp 652 4356 956
spec 4338 1 956
mp 1859 4358 3978
intro 4359
mp 4340 4357 4360
mp 643 4336 4361
mp 123 1350 4362
= 7 580
imp 4364 89
all 4365
imp 4366 89
= 184 4318
imp 4368 89
all 4369
imp 4370 89
imp 4371 123
imp 667 4372
spec 4332 1 4333
spec 4373 5 4374
+ 142 581
= 2624 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 674 4383
= 3526 2460
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 2476 4391
all 4392
spec 480 17 956
spec 4393 5 4394
spec 4384 1 4395
mp 468 4396 956
mp 477 4375 4397
= 128 580
imp 4399 89
all 4400
imp 4401 89
imp 4344 201
imp 2425 4403
+ 5 17
imp 123 2016
imp 2421 4406
all 4407
spec 140 208 956
spec 4408 17 4409
spec 4404 4405 4410
mp 265 4411 956
= 18 4405
spec 4400 5 956
spec 3976 5 3977
mp 4413 4414 4415
intro 4416
mp 4402 4412 4417
mp 4367 4398 4418
mp 219 4363 4419
intro 4420
intro 4421
intro 4422
gen 4423
gen 4424
gen 4425
mp 658 4317 4426
intro 4427
= 184 17
imp 4429 89
all 4430
imp 4431 89
spec 196 5 956
+ 639 1
= 4434 17
imp 4435 89
all 4436
imp 4437 89
= 508 577
imp 4439 89
all 4440
imp 4441 89
+ 577 1
= 4443 5
imp 4444 89
all 4445
imp 4446 89
imp 4447 2016
imp 4442 4448
spec 4353 42 4354
spec 4449 5 4450
mp 643 4451 956
imp 201 4447
imp 667 4453
+ 17 487
+ 4455 1
= 4456 5
imp 4457 89
all 4458
imp 4459 89
imp 201 4460
imp 2476 4461
all 4462
spec 637 17 956
spec 4463 1 4464
spec 4454 5 4465
mp 477 4466 4397
imp 136 89
imp 4468 265
spec 483 5 956
spec 4469 1 4470
mp 215 4471 956
mp 348 4467 4472
mp 4438 4452 4473
mp 4432 4433 4474
intro 4475
dne 4476
intro 4477
intro 4478
gen 4479
gen 4480
gen 4481
mp 648 4428 4482
intro 4483
= 25 183
imp 4485 89
all 4486
imp 4487 89
= 128 243
imp 4489 89
all 4490
imp 4491 89
imp 2016 136
imp 4492 4493
= 143 17
imp 4495 89
all 4496
imp 4497 89
imp 123 4344
imp 4498 4499
all 4500
spec 140 5 956
spec 4501 6 4502
spec 4494 1 4503
spec 117 5 956
mp 4488 4504 4505
mp 201 4506 956
+ 127 142
+ 4508 1
= 4509 17
imp 4510 89
all 4511
imp 4512 89
= 174 17
imp 4514 89
all 4515
imp 4516 89
= 4509 150
imp 4518 89
all 4519
imp 4520 89
+ 142 487
+ 4522 1
= 4523 148
imp 4524 89
all 4525
imp 4526 89
= 149 5
imp 4528 89
all 4529
imp 4530 89
= 4523 5
imp 4532 89
all 4533
imp 4534 89
imp 4531 4535
imp 4527 4536
+ 487 744
+ 4538 1
= 4539 17
imp 4540 89
all 4541
imp 4542 89
= 4539 5
imp 4544 89
all 4545
imp 4546 89
imp 123 4547
imp 4543 4548
all 4549
spec 140 580 956
spec 4550 25 4551
spec 4537 5 4552
= 128 127
imp 4554 89
all 4555
imp 4556 89
= 143 142
imp 4558 89
all 4559
imp 4560 89
= 3918 5
imp 4562 89
all 4563
imp 4564 89
+ 142 5
= 4523 4566
imp 4567 89
all 4568
imp 4569 89
imp 4565 4570
imp 4561 4571
= 3918 487
imp 4573 89
all 4574
imp 4575 89
+ 487 17
+ 4577 1
+ 487 5
= 4578 4579
imp 4580 89
all 4581
imp 4582 89
imp 123 4583
imp 4576 4584
all 4585
= 3930 127
imp 4587 89
all 4588
imp 4589 89
+ 744 17
+ 4591 1
= 4592 150
imp 4593 89
all 4594
imp 4595 89
imp 123 4596
imp 4590 4597
all 4598
all 4599
spec 159 17 956
spec 4600 17 4601
spec 4586 127 4602
spec 4572 1 4603
spec 107 17 956
mp 4557 4604 4605
= 581 5
imp 4607 89
all 4608
imp 4609 89
imp 207 4565
imp 4610 4611
spec 575 127 956
spec 4612 1 4613
+ 148 581
= 590 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 2946
imp 2946 4622
imp 4624 89
imp 4623 4625
+ 4577 747
= 746 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 4610
imp 4610 4634
imp 4636 89
imp 4635 4637
imp 4638 89
+ 612 2848
= 3534 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
= 747 5
imp 4648 89
all 4649
imp 4650 89
imp 4647 4651
imp 4651 4647
imp 4653 89
imp 4652 4654
imp 4655 89
all 4656
spec 627 127 956
spec 4657 17 4658
spec 4639 1 4659
mp 4623 956 956
intro 4661
intro 4662
mp 4626 4660 4663
intro 4664
dne 4665
= 1 150
refl 25
law 4668
subst 4667 25 5 956 4669
subst 3381 5 25 4670 956
mp 4622 4666 4671
mp 2946 4614 4672
mp 207 4673 956
mp 4344 4606 4674
mp 4521 4553 4675
= 150 1
imp 4677 4531
spec 125 25 956
spec 4678 5 4679
mp 120 4680 956
mp 4517 4676 4681
intro 4682
= 127 1
imp 4684 89
imp 2559 4685
spec 204 17 956
spec 4686 5 4687
mp 2421 4688 956
= 3768 1
= 3768 128
refl 1867
law 4692
subst 4691 0 1 1386 4693
subst 4690 25 5 956 4694
= 1 3768
subst 4696 1867 17 3760 4693
subst 4684 1867 5 4695 4697
mp 37 4689 4698
intro 4699
mp 207 4683 4700
mp 4513 956 4701
intro 4702
gen 4703
mp 122 4507 4704
intro 4705
dne 4706
intro 4707
intro 4708
gen 4709
gen 4710
gen 4711
mp 638 4484 4712
intro 4713
imp 2953 2946
spec 456 17 956
spec 4715 1 4716
+ 612 458
+ 3768 460
= 4718 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
+ 580 578
+ 1867 581
= 4727 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
= 659 2748
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4735 4742
+ 577 745
+ 580 747
= 4744 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 2467
all 4753
+ 577 2846
+ 580 2848
= 4755 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
= 3343 3542
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4763 4770
all 4771
all 4772
spec 602 17 956
spec 4773 1 4774
spec 4754 0 4775
spec 4743 5 4776
+ 142 127
+ 4778 578
= 4779 660
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
= 1 1867
refl 1865
law 4788
subst 4787 1865 5 1871 4789
refl 8
law 4791
spec 4384 8 4395
mp 620 4793 956
subst 4383 8 8 4792 4794
subst 4786 5 1865 4790 4795
mp 4726 4777 4796
mp 2612 4717 4797
intro 4798
mp 621 956 4799
= 4718 470
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
+ 4778 581
= 2624 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4786 4815
spec 4393 8 4394
spec 4816 5 4817
+ 142 0
+ 4819 581
= 2624 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4742 4735
imp 2467 4752
all 4829
imp 4770 4763
all 4831
all 4832
spec 607 17 956
spec 4833 1 4834
spec 4830 0 4835
spec 4828 5 4836
spec 2954 1 2955
mp 431 4838 956
mp 2612 4837 4839
subst 4827 8 8 4792 4840
subst 4786 1865 5 1871 4841
mp 4807 4818 4842
intro 4843
mp 622 4800 4844
intro 4845
gen 4846
gen 4847
gen 4848
mp 628 4714 4849
intro 4850
= 459 2605
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
* 127 0
+ 17 4859
= 4860 443
imp 4861 89
all 4862
imp 4863 89
spec 4856 0 956
= 3819 2304
spec 4862 1 956
= 4860 1
= 163 1
+ 0 163
= 1 4870
= 4870 1
+ 0 1301
spec 3 1301 956
= 4870 2
spec 1264 1 1265
refl 2304
law 4877
subst 4875 70 1301 4876 4878
subst 4872 4873 1301 4874 4879
subst 4871 2304 1301 4880 4878
subst 4869 1301 2304 4881 4876
= 1 163
refl 70
law 4884
subst 4883 70 5 956 4885
subst 529 70 2304 4882 4886
= 4860 25
mul0 17
law 4889
refl 3819
law 4891
subst 4888 3034 0 4890 4892
subst 4868 1865 5 1871 4893
subst 4868 5 2304 4887 4894
mp 4866 4867 4895
intro 4896
mp 4864 4865 4897
intro 4898
mp 4858 956 4899
intro 4900
gen 4901
mp 453 956 4902
intro 4903
dne 4904
intro 4905
gen 4906
gen 4907
mp 611 4851 4908
intro 4909
+ 127 487
+ 4911 745
+ 4508 747
= 4912 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
+ 142 744
+ 4921 2846
+ 4522 2848
= 4922 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
* 744 17
+ 4911 4931
= 4932 4913
imp 4933 89
all 4934
imp 4935 89
spec 4928 5 956
spec 4934 1 956
= 4932 1
+ 17 590
+ 487 4931
+ 127 4941
= 4942 1
+ 17 591
+ 127 2459
= 4945 1
* 1 487
+ 4947 580
+ 4508 745
= 1 4949
= 4949 1
+ 580 4947
* 5 744
+ 4508 4953
= 4954 1
+ 4947 127
+ 17 4956
+ 4953 1
+ 127 4958
+ 4953 128
= 4959 4960
+ 142 8
+ 5 143
= 4962 4963
all 4964
spec 34 17 956
spec 4965 4947 4966
spec 4961 127 4967
+ 127 4947
+ 17 4969
+ 142 4953
+ 127 4971
= 4972 128
spec 4269 4947 4270
refl 4970
law 4975
subst 4973 4969 4956 4974 4976
+ 127 143
= 4509 4978
+ 4566 1
= 4980 4962
all 4981
spec 23 17 956
spec 4982 127 4983
spec 4979 4947 4984
subst 4955 4970 4957 4977 4985
subst 4955 4957 4948 4968 4986
= 4949 4509
* 1 744
= 747 4989
spec 66 487 956
spec 4990 1 4991
refl 582
law 4993
subst 4988 581 4947 4992 4994
subst 4951 4952 4948 4987 4995
subst 4950 582 4948 4996 4994
= 4945 128
= 2459 1
= 2459 143
refl 591
law 5001
subst 5000 581 4947 4992 5002
subst 4999 4969 4956 4974 5003
refl 4944
law 5005
subst 4998 591 4956 5004 5006
subst 4946 4957 4948 4968 5007
subst 4946 4948 582 4997 5008
= 4942 128
refl 4940
law 5011
subst 5010 590 591 956 5012
subst 4943 4944 582 5009 5013
* 5 487
+ 5015 577
= 1 4942
+ 5015 142
+ 17 5018
* 17 744
+ 5020 1
+ 127 5021
+ 5020 128
= 5022 5023
spec 4965 5015 4966
spec 5024 142 5025
= 4941 1
+ 142 5015
spec 3920 5015 3921
= 4941 3918
spec 4990 5 4991
refl 590
law 5032
subst 5030 578 5015 5031 5033
subst 5027 5028 5018 5029 5034
subst 5010 590 5018 5035 5012
subst 4943 5019 5016 5026 5036
subst 5017 4940 5016 5037 5012
+ 577 5015
+ 4911 5020
= 5040 1
+ 17 5028
+ 487 5020
+ 127 5043
= 5044 128
refl 5042
law 5046
subst 5045 5028 5018 5029 5047
+ 4911 1
+ 127 3918
= 5049 5050
spec 4982 142 4983
spec 5051 5015 5052
subst 5041 5042 5019 5048 5053
subst 5041 5019 5016 5026 5054
= 4932 5049
refl 579
law 5057
subst 5056 578 5015 5031 5058
subst 4939 5039 5016 5055 5059
subst 4939 5016 4940 5038 5060
subst 4939 4940 582 5014 5061
mp 583 4938 5062
intro 5063
mp 4936 4937 5064
intro 5065
mp 4930 956 5066
intro 5067
gen 5068
mp 594 956 5069
intro 5070
dne 5071
mp 4920 956 5072
intro 5073
gen 5074
mp 597 956 5075
intro 5076
dne 5077
intro 5078
gen 5079
gen 5080
gen 5081
gen 5082
mp 608 4910 5083
intro 5084
= 4941 748
imp 5086 89
all 5087
imp 5088 89
spec 3491 5 956
spec 5087 1 956
= 4940 4944
+ 1 4941
+ 1 2459
= 5093 5094
= 4941 2459
imp 5095 5096
+ 1 3877
= 5098 13
= 3877 5
imp 5099 5100
all 5101
spec 46 590 956
spec 5102 591 5103
spec 5097 17 5104
= 1 4945
subst 5106 4944 4948 5008 5006
subst 4951 4948 4944 5107 4996
subst 4939 582 4944 5108 956
= 1 4932
subst 5110 579 5016 5060 5058
subst 4943 5016 579 5111 5037
subst 4943 579 4944 5109 5112
mp 5092 5105 5113
mp 592 5091 5114
intro 5115
mp 5089 5090 5116
intro 5117
mp 3493 956 5118
intro 5119
gen 5120
mp 585 956 5121
intro 5122
dne 5123
mp 755 956 5124
intro 5125
gen 5126
mp 588 956 5127
intro 5128
dne 5129
intro 5130
gen 5131
gen 5132
gen 5133
gen 5134
mp 603 5085 5135
intro 5136
+ 163 1
= 5138 17
imp 5139 89
all 5140
imp 5141 89
= 128 163
imp 5143 89
all 5144
imp 5145 89
= 143 161
imp 5147 89
all 5148
imp 5149 89
= 162 5
imp 5151 89
all 5152
imp 5153 89
imp 5154 4344
imp 5150 5155
= 3918 17
imp 5157 89
all 5158
imp 5159 89
imp 123 4565
imp 5160 5161
all 5162
spec 140 17 956
spec 5163 70 5164
spec 5156 5 5165
= 143 458
imp 5167 89
all 5168
imp 5169 89
imp 235 5170
spec 571 17 956
spec 5171 1 5172
spec 3256 1 3257
spec 112 1 956
mp 112 5174 5175
subst 206 0 1 956 3026
mp 206 956 5177
intro 5178
mp 2253 5176 5179
mp 235 5173 5180
mp 5146 5166 5181
imp 4869 5154
spec 125 70 956
spec 5183 5 5184
mp 451 5185 956
mp 5142 5182 5186
intro 5187
= 163 325
subst 5189 1 0 956 4885
subst 4869 3034 0 4890 5190
subst 529 70 0 5191 4886
mp 281 956 5192
intro 5193
mp 207 5188 5194
mp 132 956 5195
intro 5196
gen 5197
mp 453 956 5198
intro 5199
dne 5200
intro 5201
intro 5202
gen 5203
gen 5204
mp 576 5137 5205
intro 5206
* 17 51
+ 5208 1
= 5209 69
imp 5210 89
all 5211
imp 5212 89
= 25 5208
imp 5214 89
all 5215
imp 5216 89
* 127 51
= 128 5218
imp 5219 89
all 5220
imp 5221 89
+ 5218 1
= 5223 5
imp 5224 89
all 5225
imp 5226 89
imp 5227 136
imp 5222 5228
spec 4501 1170 4502
spec 5229 59 5230
= 5 1170
imp 529 136
spec 125 5 956
spec 5233 1170 5234
= 1 5208
spec 53 5 956
refl 1170
law 5238
subst 5236 1170 5 5237 5239
mp 5232 5235 5240
mp 5217 5231 5241
= 25 17
imp 5243 89
all 5244
imp 5245 89
= 5223 163
imp 5247 89
all 5248
imp 5249 89
imp 235 5250
imp 4557 5251
= 162 458
imp 5253 89
all 5254
imp 5255 89
imp 123 5256
imp 4561 5257
all 5258
= 3918 127
imp 5260 89
all 5261
imp 5262 89
+ 3089 1
= 5264 163
imp 5265 89
all 5266
imp 5267 89
imp 123 5268
imp 5263 5269
all 5270
all 5271
spec 172 5 956
spec 5272 5 5273
spec 5259 51 5274
spec 5252 1 5275
spec 107 5 956
mp 5246 5276 5277
mp 235 5278 956
mp 5213 5242 5279
intro 5280
gen 5281
gen 5282
mp 572 5207 5283
intro 5284
= 5138 142
imp 5286 89
imp 290 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 286 5292
imp 5293 89
imp 2677 5294
imp 5295 89
imp 5296 89
all 5297
imp 1579 89
imp 265 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 313 5304
imp 5305 89
imp 309 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
spec 321 17 956
spec 5311 5 5312
= 459 2637
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
spec 5318 1 956
+ 127 3034
= 3820 5322
spec 556 0 956
= 442 1
+ 163 17
= 5326 1
+ 142 4859
= 1 5328
= 5328 1
= 5328 143
refl 5322
law 5332
subst 5331 3034 0 4890 5333
subst 5330 3768 127 3770 5334
subst 5329 5322 127 5335 5333
= 162 487
imp 5337 89
imp 522 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 2701 5343
imp 5344 89
imp 3002 5345
imp 5346 89
imp 2696 1538
= 2702 487
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 290 5353
imp 5354 89
imp 2701 5355
imp 5356 89
imp 5348 5357
imp 5358 89
imp 5359 5286
imp 5347 5360
imp 708 281
= 5264 744
imp 5363 89
imp 2832 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 714 5369
imp 5370 89
imp 5362 5371
imp 5372 89
imp 708 1566
= 732 744
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 522 5379
imp 5380 89
imp 714 5381
imp 5382 89
imp 5374 5383
imp 5384 89
imp 5385 524
imp 5373 5386
all 5387
= 292 2524
imp 5389 89
imp 290 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 286 5395
imp 5396 89
imp 282 5397
imp 5398 89
= 1 744
imp 280 5400
= 326 2524
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 265 5406
imp 5407 89
imp 286 5408
imp 5409 89
imp 5401 5410
imp 5411 89
= 266 744
imp 5412 5413
imp 5399 5414
all 5415
all 5416
spec 552 127 956
spec 5417 17 5418
spec 5388 1 5419
spec 5361 5 5420
mp 5296 5421 956
mp 780 5422 956
subst 5327 127 5322 5336 5423
+ 1301 5
= 1 5326
= 5326 42
refl 349
law 5428
subst 5427 70 1301 4876 5429
subst 5426 349 5425 5430 5429
+ 5 1301
spec 1859 1301 1860
= 442 25
refl 3820
law 5435
subst 5434 70 1301 4876 5436
subst 5325 5432 5425 5433 5437
subst 5325 5425 349 5431 5438
subst 5325 349 5322 5424 5439
mp 5323 5324 5440
intro 5441
mp 558 5321 5442
intro 5443
mp 5320 956 5444
intro 5445
gen 5446
mp 5298 5313 5447
intro 5448
dne 5449
intro 5450
gen 5451
gen 5452
gen 5453
mp 565 5285 5454
intro 5455
imp 2696 280
+ 513 1
= 5458 487
imp 5459 89
imp 522 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 2701 5465
imp 5466 89
imp 5457 5467
imp 5468 89
imp 5359 296
imp 5469 5470
imp 2701 5471
imp 5385 527
imp 5373 5473
imp 714 5474
all 5475
imp 5413 89
imp 265 5477
imp 5478 89
imp 5412 5479
imp 5399 5480
imp 286 5481
all 5482
all 5483
spec 546 127 956
spec 5484 17 5485
spec 5476 5 5486
spec 5472 1 5487
mp 286 5488 3308
mp 303 5489 956
mp 337 5490 956
mp 267 956 956
intro 5492
intro 5493
mp 269 5491 5494
intro 5495
dne 5496
mp 267 956 5497
intro 5498
+ 291 5
= 5500 1
spec 3 1 956
= 5500 13
= 291 1
= 291 1301
subst 5505 17 0 956 1268
subst 5504 691 0 3772 5506
refl 266
law 5508
subst 5503 69 0 5507 5509
subst 5501 2 1 5502 5510
subst 5501 1 127 3319 5511
mp 267 956 5512
intro 5513
mp 3060 5499 5514
intro 5515
dne 5516
intro 5517
intro 5518
gen 5519
gen 5520
gen 5521
gen 5522
mp 553 5456 5523
intro 5524
mp 300 956 956
intro 5526
intro 5527
mp 302 956 5528
intro 5529
dne 5530
mp 286 5531 956
= 5500 142
imp 5533 89
imp 2425 5534
imp 5535 89
* 487 142
+ 5537 1
= 5538 744
imp 5539 89
imp 2832 5540
imp 5541 89
= 5 17
imp 5543 89
imp 4684 5544
= 1251 487
imp 5546 89
imp 718 5547
imp 5548 89
+ 5537 17
= 5550 744
imp 5551 89
imp 3355 5552
imp 5553 89
imp 3099 3151
imp 5554 5555
= 486 2524
imp 5557 89
all 5558
imp 5559 89
* 744 487
+ 5561 127
= 5562 2524
imp 5563 89
imp 5560 5564
imp 5565 89
= 487 5
imp 5567 4685
imp 5568 89
imp 3122 5569
imp 5566 5570
all 5571
* 2524 744
+ 5573 17
= 5574 2845
imp 5575 89
imp 3133 5576
imp 5577 89
= 744 5
imp 5579 530
imp 5580 89
imp 3148 5581
imp 5578 5582
all 5583
all 5584
spec 3180 127 3197
spec 5585 5 5586
spec 5572 1 5587
spec 5556 17 5588
mp 5549 5589 956
mp 3072 5590 956
mp 5543 956 956
intro 5592
intro 5593
mp 5545 5591 5594
intro 5595
dne 5596
subst 5542 5 17 5597 956
intro 5598
mp 3072 5599 3213
mp 518 956 5600
intro 5601
gen 5602
mp 3065 956 5603
intro 5604
dne 5605
intro 5606
mp 3066 5607 3227
intro 5608
mp 2425 5609 3235
intro 5610
mp 2701 3248 956
mp 3069 5611 5612
intro 5613
mp 293 956 956
intro 5615
intro 5616
mp 295 956 5617
intro 5618
dne 5619
mp 293 5614 5620
intro 5621
mp 290 956 956
intro 5623
intro 5624
mp 295 956 5625
intro 5626
dne 5627
mp 290 5622 5628
intro 5629
mp 296 5630 956
mp 5536 956 5631
intro 5632
gen 5633
mp 298 5532 5634
intro 5635
dne 5636
intro 5637
intro 5638
intro 5639
gen 5640
gen 5641
gen 5642
gen 5643
mp 547 5525 5644
intro 5645
= 487 208
imp 5647 89
all 5648
spec 236 142 956
spec 2561 142 2566
mp 2551 5651 2576
intro 3211
intro 5653
mp 517 956 5654
intro 5655
dne 5656
mp 512 5652 5657
mp 714 5650 5658
= 142 17
imp 528 89
imp 5660 5661
imp 5662 89
= 486 6
imp 5664 89
all 5665
imp 5666 89
* 208 142
+ 5668 127
= 5669 744
imp 5670 89
imp 5667 5671
imp 5672 89
* 208 17
+ 5674 5
= 5675 744
imp 5676 89
imp 188 5677
imp 5678 89
= 128 487
imp 5680 89
all 5681
imp 5682 89
= 3930 5
imp 5684 89
all 5685
imp 5686 89
= 8 744
imp 5688 89
all 5689
imp 5690 89
imp 5691 3123
imp 5687 5692
spec 229 142 956
spec 5693 17 5694
= 508 183
imp 5696 89
all 5697
imp 5698 89
* 6 127
+ 5700 17
= 5701 2524
+ 58 142
= 5703 2524
= 8 142
imp 5705 89
all 5706
imp 5707 89
imp 5704 5708
imp 5702 5709
imp 5699 5710
= 486 243
imp 5712 89
all 5713
imp 5714 89
* 183 5
+ 5716 127
= 5717 2845
* 183 1
+ 5719 487
= 5720 2845
imp 5721 219
imp 5718 5722
imp 5715 5723
all 5724
= 3084 485
imp 5726 89
all 5727
imp 5728 89
* 243 5
+ 5730 142
= 5731 3156
+ 248 17
= 5733 3156
imp 5734 219
imp 5732 5735
imp 5729 5736
all 5737
all 5738
= 494 3181
= 497 3181
imp 5741 219
imp 5740 5742
imp 492 5743
all 5744
all 5745
all 5746
v n11
= 494 5748
= 497 5748
imp 5750 219
imp 5749 5751
imp 492 5752
all 5753
all 5754
all 5755
all 5756
spec 506 744 956
spec 5757 1 5758
spec 5747 5 5759
spec 5739 127 5760
spec 5725 17 5761
spec 5711 142 5762
mp 188 5763 956
mp 5676 5764 956
mp 5670 5765 956
mp 5263 5695 5766
= 3084 183
imp 5768 89
all 5769
imp 5770 89
* 6 487
+ 5772 142
= 5773 2524
+ 58 17
= 5775 2524
imp 5776 5691
imp 5774 5777
imp 5771 5778
= 3107 243
imp 5780 89
all 5781
imp 5782 89
+ 5716 487
= 5784 2845
+ 5719 127
= 5786 2845
imp 5787 219
imp 5785 5788
imp 5783 5789
all 5790
s 2524
+ 5792 1
= 5793 485
imp 5794 89
all 5795
imp 5796 89
+ 5730 744
= 5798 3156
imp 5799 5735
imp 5797 5800
all 5801
all 5802
spec 5747 127 5759
spec 5803 5 5804
spec 5791 142 5805
spec 5779 17 5806
mp 5667 5807 956
mp 5670 5808 956
mp 5676 5809 956
mp 5683 5767 5810
mp 5660 956 5811
+ 5668 5
= 5669 5813
= 4268 42
imp 5815 5660
= 3919 13
imp 5817 5567
all 5818
spec 46 127 956
spec 5819 5 5820
spec 5816 5668 5821
= 5773 1
= 2524 1
= 5701 5775
refl 142
law 5826
subst 1566 142 17 5811 5827
refl 5675
law 5829
subst 5825 17 142 5828 5830
= 1 5701
subst 5832 5675 744 956 5830
subst 5824 5675 5813 5831 5833
subst 5823 744 5813 5834 956
mp 5814 5822 5835
mp 528 5812 5836
intro 5837
intro 5838
mp 5676 956 956
intro 5840
intro 5841
mp 5678 956 5842
intro 5843
dne 5844
mp 5676 5839 5845
intro 5846
mp 188 956 956
intro 5848
intro 5849
mp 5678 956 5850
intro 5851
dne 5852
mp 188 5847 5853
intro 5854
+ 1263 17
= 5856 2524
imp 5857 89
imp 2016 5858
imp 5859 89
subst 5860 487 208 956 956
mp 5679 5855 5861
intro 5862
mp 5670 956 956
intro 5864
intro 5865
mp 5672 956 5866
intro 5867
dne 5868
mp 5670 5863 5869
intro 5870
mp 5667 956 956
intro 5872
intro 5873
mp 5672 956 5874
intro 5875
dne 5876
mp 5667 5871 5877
intro 5878
= 3084 5
imp 5880 89
all 5881
imp 5882 89
+ 4947 142
= 5884 2524
imp 5885 89
imp 5883 5886
imp 5887 89
subst 5888 487 208 956 956
mp 5673 5879 5889
mp 5663 956 5890
intro 5891
gen 5892
mp 5649 5659 5893
intro 5894
dne 5895
intro 5896
intro 5897
gen 5898
gen 5899
gen 5900
gen 5901
gen 5902
gen 5903
mp 540 5646 5904
intro 5905
* 488 17
+ 5907 142
s 5908
+ 5909 1
= 5910 5908
imp 5911 89
all 5912
imp 5913 89
spec 196 494 956
* 488 5
+ 5916 127
+ 5917 1
= 5918 5908
imp 5919 89
all 5920
imp 5921 89
= 5910 5917
imp 5923 89
all 5924
imp 5925 89
* 3106 127
+ 5927 487
s 5928
+ 5929 1
* 3106 17
+ 5931 142
= 5930 5932
imp 5933 89
all 5934
imp 5935 89
+ 5932 1
= 5937 5
imp 5938 89
all 5939
imp 5940 89
= 5930 5
imp 5942 89
all 5943
imp 5944 89
imp 5941 5945
imp 5936 5946
* 5792 142
+ 5948 744
s 5949
+ 5950 1
= 5951 17
imp 5952 89
all 5953
imp 5954 89
= 5951 5
imp 5956 89
all 5957
imp 5958 89
imp 123 5959
imp 5955 5960
all 5961
s 494
spec 140 5963 956
spec 5962 497 5964
spec 5947 494 5965
+ 5907 488
+ 5967 1
= 5968 5917
imp 5969 89
all 5970
imp 5971 89
= 5910 5967
imp 5973 89
all 5974
imp 5975 89
+ 5927 3106
= 5930 5977
imp 5978 89
all 5979
imp 5980 89
+ 5977 1
= 5982 5
imp 5983 89
all 5984
imp 5985 89
imp 5986 5945
imp 5981 5987
+ 493 485
spec 5962 5989 5964
spec 5988 497 5990
+ 5907 485
+ 5992 1
= 5993 5967
imp 5994 89
all 5995
imp 5996 89
= 5910 5992
imp 5998 89
all 5999
imp 6000 89
+ 5927 488
= 5930 6002
imp 6003 89
all 6004
imp 6005 89
+ 6002 1
= 6007 5
imp 6008 89
all 6009
imp 6010 89
imp 6011 5945
imp 6006 6012
+ 493 243
spec 5962 6014 5964
spec 6013 5989 6015
= 5963 6014
= 5909 1
imp 6018 5945
spec 125 5963 956
spec 6019 6014 6020
= 1 5992
addS 493 127
law 6023
refl 6014
law 6025
subst 6022 6014 5963 6024 6026
mp 6017 6021 6027
mp 6001 6016 6028
+ 5907 1
= 6030 5907
imp 6031 89
all 6032
imp 6033 89
+ 5927 1
= 6035 5927
imp 6036 89
all 6037
imp 6038 89
+ 5927 5
= 6007 6040
imp 6041 89
all 6042
imp 6043 89
imp 5883 6044
imp 6039 6045
+ 5948 1
= 6047 5948
imp 6048 89
all 6049
imp 6050 89
+ 5948 17
+ 6052 1
+ 5948 5
= 6053 6054
imp 6055 89
all 6056
imp 6057 89
imp 123 6058
imp 6051 6059
all 6060
s 2845
* 6062 487
+ 6063 1
= 6064 127
imp 6065 89
all 6066
imp 6067 89
+ 6063 17
+ 6069 1
= 6070 150
imp 6071 89
all 6072
imp 6073 89
imp 123 6074
imp 6068 6075
all 6076
all 6077
spec 159 493 956
spec 6078 493 6079
spec 6061 243 6080
spec 6046 485 6081
spec 107 493 956
mp 6034 6082 6083
mp 492 6084 956
mp 5997 6029 6085
mp 5976 5991 6086
+ 5916 1
= 6088 5917
imp 6089 89
all 6090
imp 6091 89
= 5968 5916
imp 6093 89
all 6094
imp 6095 89
= 5982 5931
imp 6097 89
all 6098
imp 6099 89
+ 5931 1
= 6101 5
imp 6102 89
all 6103
imp 6104 89
imp 6105 5986
imp 6100 6106
+ 5948 5792
+ 6108 1
= 6109 17
imp 6110 89
all 6111
imp 6112 89
= 6109 5
imp 6114 89
all 6115
imp 6116 89
imp 123 6117
imp 6113 6118
all 6119
spec 140 5989 956
spec 6120 496 6121
spec 6107 497 6122
* 488 183
+ 6124 1
= 6125 5916
imp 6126 89
all 6127
imp 6128 89
= 5968 6124
imp 6130 89
all 6131
imp 6132 89
* 3106 243
= 5982 6134
imp 6135 89
all 6136
imp 6137 89
+ 6134 1
= 6139 5
imp 6140 89
all 6141
imp 6142 89
imp 6143 5986
imp 6138 6144
* 485 6
spec 6120 6146 6121
spec 6145 496 6147
= 5989 6146
= 5967 1
imp 6150 5986
spec 125 5989 956
spec 6151 6146 6152
= 1 6124
mulS 485 5
law 6155
refl 6146
law 6157
subst 6154 6146 5989 6156 6158
mp 6149 6153 6159
mp 6133 6148 6160
= 3084 488
imp 6162 89
all 6163
imp 6164 89
= 3107 3106
imp 6166 89
all 6167
imp 6168 89
* 3106 5
= 6139 6170
imp 6171 89
all 6172
imp 6173 89
imp 2016 6174
imp 6169 6175
= 5793 5792
imp 6177 89
all 6178
imp 6179 89
* 5792 17
+ 6181 1
* 5792 5
= 6182 6183
imp 6184 89
all 6185
imp 6186 89
imp 123 6187
imp 6180 6188
all 6189
+ 6062 1
= 6191 127
imp 6192 89
all 6193
imp 6194 89
* 6062 17
+ 6196 1
= 6197 163
imp 6198 89
all 6199
imp 6200 89
imp 123 6201
imp 6195 6202
all 6203
all 6204
spec 172 485 956
spec 6205 485 6206
spec 6190 6 6207
spec 6176 1 6208
spec 107 485 956
mp 6165 6209 6210
mp 201 6211 956
mp 6129 6161 6212
mp 6096 6123 6213
= 497 497
spec 6090 17 956
refl 497
law 6217
mp 6215 6216 6218
intro 6219
mp 6092 6214 6220
mp 5972 6087 6221
mp 5926 5966 6222
= 497 494
= 5917 1
imp 6225 5941
spec 125 497 956
spec 6226 494 6227
= 1 5908
refl 494
law 6230
subst 6229 494 487 956 6231
subst 6225 487 494 6232 956
mp 6224 6228 6233
mp 5922 6223 6234
mp 5914 5915 6235
intro 6236
mp 201 6237 2050
intro 6238
dne 6239
intro 6240
intro 6241
intro 6242
gen 6243
gen 6244
gen 6245
gen 6246
gen 6247
gen 6248
mp 507 5906 6249
intro 6250
imp 371 89
spec 225 1 956
spec 224 5 6253
imp 4468 1346
spec 221 5 956
spec 6255 1 6256
mp 215 6257 956
mp 219 6254 6258
spec 5233 1 5234
subst 371 1 5 956 1377
mp 119 6260 6261
mp 123 956 6262
intro 6263
mp 6252 6259 6264
intro 6265
gen 6266
gen 6267
mp 484 6251 6268
intro 6269
= 659 4376
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
= 2459 3382
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
spec 6282 1 956
= 461 459
spec 6272 5 956
+ 142 3089
= 1 6288
refl 459
law 6290
subst 6289 459 461 956 6291
mp 6286 6287 6292
intro 6293
mp 6274 6285 6294
intro 6295
mp 6284 956 6296
intro 6297
gen 6298
mp 464 956 6299
intro 6300
dne 6301
mp 6277 956 6302
intro 6303
gen 6304
mp 467 956 6305
intro 6306
dne 6307
intro 6308
gen 6309
gen 6310
gen 6311
mp 481 6270 6312
intro 6313
= 460 127
imp 6315 89
all 6316
imp 6317 89
+ 127 161
= 460 6319
imp 6320 89
all 6321
imp 6322 89
= 460 161
imp 6324 89
all 6325
imp 6326 89
= 581 4566
imp 6328 89
all 6329
imp 6330 89
= 581 142
imp 6332 89
all 6333
imp 6334 89
imp 6331 6335
imp 4610 6336
= 747 18
imp 6338 89
all 6339
imp 6340 89
= 747 17
imp 6342 89
all 6343
imp 6344 89
imp 6341 6345
imp 4651 6346
all 6347
spec 440 127 956
spec 6348 17 6349
spec 6337 163 6350
= 163 163
spec 6325 5 956
refl 163
law 6354
mp 6352 6353 6355
intro 6356
mp 6327 6351 6357
= 325 442
spec 6321 1 956
= 458 1
= 1 6319
refl 442
law 6363
subst 6362 442 443 956 6364
+ 0 458
= 1 6366
= 6366 1
+ 0 1263
spec 3 1263 956
= 6366 2
* 1 142
= 460 6372
spec 66 127 956
spec 6373 1 6374
refl 443
law 6376
subst 6371 325 1263 6375 6377
subst 6368 6369 1263 6370 6378
subst 6367 443 1263 6379 6377
subst 6361 1263 443 6380 6375
subst 6361 443 442 6365 6381
mp 6359 6360 6382
intro 6383
mp 6323 6358 6384
mp 6318 956 6385
intro 6386
gen 6387
mp 446 956 6388
intro 6389
dne 6390
mp 423 956 6391
intro 6392
gen 6393
mp 449 956 6394
intro 6395
dne 6396
intro 6397
gen 6398
gen 6399
mp 457 6314 6400
intro 6401
= 325 4405
imp 6403 89
all 6404
imp 6405 89
= 460 17
imp 6407 89
all 6408
imp 6409 89
= 460 18
imp 6411 89
all 6412
imp 6413 89
imp 6414 2946
imp 6410 6415
= 581 17
imp 6417 89
all 6418
imp 6419 89
= 581 18
imp 6421 89
all 6422
imp 6423 89
imp 6424 4610
imp 6420 6425
all 6426
spec 435 17 956
spec 6427 1 6428
spec 6416 5 6429
mp 431 6430 956
spec 1859 1 1860
subst 2946 8 13 6432 956
mp 6406 6431 6433
intro 6434
intro 6435
gen 6436
gen 6437
gen 6438
mp 441 6402 6439
intro 6440
= 460 612
imp 6442 89
all 6443
= 581 127
imp 6445 89
all 6446
imp 6447 89
+ 4778 1
= 6449 142
imp 6450 89
all 6451
imp 6452 89
refl 17
law 6454
subst 323 17 0 956 6455
spec 102 142 956
subst 4651 0 17 6456 6457
intro 6458
= 128 0
imp 6460 89
all 6461
imp 6462 89
spec 418 17 956
+ 0 142
= 4509 6465
imp 6466 89
all 6467
imp 6468 89
+ 0 5
= 4980 6470
imp 6471 89
all 6472
imp 6473 89
= 143 0
imp 6475 89
all 6476
imp 6477 89
imp 6474 6478
+ 4579 1
= 6480 18
imp 6481 89
all 6482
imp 6483 89
imp 6484 5160
all 6485
spec 181 17 956
spec 6486 0 6487
spec 6479 127 6488
= 6449 6465
imp 6490 89
all 6491
imp 6492 89
= 4509 4778
imp 6494 89
all 6495
imp 6496 89
+ 487 142
= 4523 6498
imp 6499 89
all 6500
imp 6501 89
+ 6498 1
= 6503 5
imp 6504 89
all 6505
imp 6506 89
imp 6507 4535
imp 6502 6508
+ 0 127
spec 4550 612 4551
spec 6509 6510 6511
= 580 612
= 4508 1
imp 6514 4535
spec 125 580 956
spec 6515 612 6516
= 1 4778
spec 4269 17 4270
refl 612
law 6520
subst 6518 612 580 6519 6521
mp 6513 6517 6522
mp 6497 6512 6523
= 143 6465
imp 6525 89
all 6526
imp 6527 89
= 6503 487
imp 6529 89
all 6530
imp 6531 89
imp 4565 6507
imp 6532 6533
+ 744 487
+ 6535 1
= 6536 17
imp 6537 89
all 6538
imp 6539 89
= 6536 5
imp 6541 89
all 6542
imp 6543 89
imp 123 6544
imp 6540 6545
all 6546
spec 140 612 956
spec 6547 127 6548
spec 6534 6510 6549
mp 6453 6550 956
= 127 6510
imp 3100 4565
spec 125 127 956
spec 6553 6510 6554
= 1 6465
spec 3 127 956
refl 6510
law 6558
subst 6556 6510 127 6557 6559
mp 6552 6555 6560
mp 6528 6551 6561
mp 6493 6524 6562
mp 6469 6489 6563
mp 6463 6464 6564
mp 280 6459 6565
intro 6566
= 3095 142
imp 6568 89
all 6569
imp 6570 89
= 6449 578
imp 6572 89
all 6573
imp 6574 89
= 6503 4931
imp 6576 89
all 6577
imp 6578 89
+ 4931 1
= 6580 5
imp 6581 89
all 6582
imp 6583 89
imp 6584 6507
imp 6579 6585
spec 6547 460 6548
spec 6586 127 6587
= 612 460
= 4778 1
imp 6590 6507
spec 125 612 956
spec 6591 460 6592
= 1 578
refl 460
law 6595
subst 6594 460 612 956 6596
mp 6589 6593 6597
mp 6575 6588 6598
= 5264 142
imp 6600 89
all 6601
imp 6602 89
= 3095 3089
imp 6604 89
all 6605
imp 6606 89
= 6580 3112
imp 6608 89
all 6609
imp 6610 89
+ 3112 1
= 6612 5
imp 6613 89
all 6614
imp 6615 89
imp 6616 6584
imp 6611 6617
+ 3876 1
= 6619 17
imp 6620 89
all 6621
imp 6622 89
= 6619 5
imp 6624 89
all 6625
imp 6626 89
imp 123 6627
imp 6623 6628
all 6629
spec 140 460 956
spec 6630 458 6631
spec 6618 127 6632
= 3930 744
imp 6634 89
all 6635
imp 6636 89
= 6580 745
imp 6638 89
all 6639
imp 6640 89
imp 123 6641
imp 6637 6642
= 4178 2524
imp 6644 89
all 6645
imp 6646 89
+ 3884 1
= 6648 2846
imp 6649 89
all 6650
imp 6651 89
imp 123 6652
imp 6647 6653
all 6654
= 4233 127
imp 6656 89
all 6657
imp 6658 89
+ 3881 1
= 6660 163
imp 6661 89
all 6662
imp 6663 89
imp 123 6664
imp 6659 6665
all 6666
all 6667
spec 172 142 956
spec 6668 142 6669
spec 6655 1 6670
spec 6643 5 6671
spec 107 142 956
mp 4576 6672 6673
mp 219 6674 6258
mp 6607 6633 6675
= 458 127
= 3089 1
imp 6678 6616
spec 125 458 956
spec 6679 127 6680
mp 6677 6681 956
mp 6603 6676 6682
mp 6571 6599 6683
mp 6453 6567 6684
mp 6448 956 6685
intro 6686
= 747 142
imp 6688 89
all 6689
imp 6690 89
spec 6689 1 956
= 4376 4778
+ 1 745
= 6694 4268
= 745 142
imp 6695 6696
+ 1 3884
= 6698 13
= 3884 5
imp 6699 6700
all 6701
spec 46 581 956
spec 6702 127 6703
spec 6697 142 6704
= 746 1
+ 3089 581
+ 3112 745
= 6708 1
* 487 25
* 744 150
= 6711 1
= 6711 747
refl 6710
law 6714
subst 6713 25 5 956 6715
subst 6712 578 4778 956 6716
= 1 6711
* 744 128
+ 3112 747
= 6719 6720
* 2524 8
+ 2846 2848
= 6722 6723
all 6724
spec 74 487 956
spec 6725 17 6726
spec 6721 1 6727
subst 6718 6710 6707 6728 6715
subst 6709 6710 4778 6717 6729
= 746 6694
= 1 3112
refl 3089
law 6733
subst 6732 3089 142 956 6734
refl 4376
law 6736
subst 6731 142 3089 6735 6737
subst 6706 6707 4778 6730 6738
mp 6693 6705 6739
mp 6445 6692 6740
intro 6741
mp 6691 956 6742
intro 6743
gen 6744
mp 122 956 6745
intro 6746
dne 6747
mp 6448 956 6748
intro 6749
mp 215 6687 6750
intro 6751
dne 6752
mp 6448 956 6753
intro 6754
gen 6755
mp 6444 956 6756
intro 6757
dne 6758
mp 6410 956 6759
intro 6760
gen 6761
mp 422 956 6762
intro 6763
dne 6764
intro 6765
intro 6766
gen 6767
gen 6768
gen 6769
mp 436 6441 6770
intro 6771
spec 229 1 956
spec 228 0 6773
mp 417 6774 956
mp 112 6775 5175
intro 6776
gen 6777
mp 419 6772 6778
intro 6779
spec 2185 1 956
subst 343 5 399 956 1088
subst 1123 399 5 6782 1158
mp 404 6781 6783
intro 6784
mp 2187 956 6785
intro 6786
gen 6787
mp 402 956 6788
intro 6789
dne 6790
intro 6791
mp 408 956 6792
spec 1635 1 956
subst 2130 381 5 956 1156
subst 529 381 399 1158 6795
mp 400 6794 6796
intro 6797
mp 1637 956 6798
intro 6799
gen 6800
mp 406 956 6801
intro 6802
dne 6803
intro 6804
mp 409 6793 6805
intro 6806
gen 6807
mp 413 6780 6808
intro 6809
= 8 51
imp 6811 89
all 6812
imp 6813 89
spec 228 51 6773
spec 367 1 956
spec 366 51 6816
mp 390 956 956
intro 6818
intro 6819
mp 392 956 6820
intro 6821
dne 6822
spec 241 51 956
mp 376 6823 6824
mp 380 956 956
intro 6826
intro 6827
mp 388 6825 6828
intro 6829
dne 6830
mp 380 6817 6831
mp 6814 6815 6832
mp 235 6833 5180
intro 6834
intro 6835
gen 6836
gen 6837
mp 398 6810 6838
intro 6839
+ 1862 1
= 6841 1106
imp 6842 89
all 6843
imp 6844 89
= 4980 18
imp 6846 89
all 6847
imp 6848 89
imp 6849 4498
all 6850
spec 181 5 956
spec 6851 1 6852
spec 179 51 6853
= 184 1106
imp 6855 89
all 6856
imp 6857 89
= 6841 183
imp 6859 89
all 6860
imp 6861 89
+ 127 51
+ 6863 1
= 6864 243
imp 6865 89
all 6866
imp 6867 89
= 6864 5
imp 6869 89
all 6870
imp 6871 89
imp 2016 6872
imp 6868 6873
+ 142 51
+ 6875 1
= 6876 17
imp 6877 89
all 6878
imp 6879 89
= 6876 5
imp 6881 89
all 6882
imp 6883 89
imp 123 6884
imp 6880 6885
all 6886
spec 140 1106 956
spec 6887 6 6888
spec 6874 1104 6889
= 1106 6
imp 1864 6872
spec 125 1106 956
spec 6892 6 6893
= 1 183
refl 6
law 6896
subst 6895 6 1145 1881 6897
subst 1864 1145 6 6898 1861
mp 6891 6894 6899
mp 6862 6890 6900
= 7 1106
imp 6902 89
all 6903
imp 6904 89
imp 201 2016
imp 5699 6906
spec 4353 208 4354
spec 6907 1104 6908
mp 188 6909 956
= 208 1104
= 6 1
imp 6912 201
spec 125 208 956
spec 6913 1104 6914
= 1 1106
refl 1104
law 6917
subst 6916 1104 231 1110 6918
= 1106 1
s 1048
= 1866 208
add0 1
law 6923
refl 6921
law 6925
subst 6922 1048 1 6924 6926
addS 1 0
law 6928
subst 6920 6921 208 6927 6929
subst 6916 1104 208 6930 6918
subst 6912 1104 231 1110 6931
subst 6912 231 1104 6919 6932
mp 6911 6915 6933
mp 6905 6910 6934
mp 6858 6901 6935
mp 6845 6854 6936
intro 6937
gen 6938
gen 6939
mp 368 6840 6940
intro 6941
= 266 142
imp 6943 89
imp 265 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 235 6952
spec 278 5 956
spec 6953 1 6954
mp 235 6955 5180
imp 337 89
all 6957
imp 6958 89
imp 5359 89
all 6960
imp 6961 89
spec 6960 1 956
imp 296 5359
imp 527 5385
all 6965
imp 5479 5412
all 6967
all 6968
spec 341 127 956
spec 6969 17 6970
spec 6966 5 6971
spec 6964 1 6972
mp 270 6973 956
mp 337 6963 6974
intro 6975
mp 6962 956 6976
intro 6977
gen 6978
mp 272 956 6979
intro 6980
dne 6981
mp 6959 956 6982
intro 6983
gen 6984
mp 275 6956 6985
intro 6986
dne 6987
mp 363 956 6988
intro 6989
= 5 5
imp 206 6991
+ 59 17
= 6993 17
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 201 6998
imp 6999 89
imp 235 7000
imp 7001 89
imp 6992 7002
imp 7003 89
spec 361 5 956
intro 1088
mp 6992 956 7006
spec 2254 1 2255
mp 235 7008 956
mp 2252 7009 1386
intro 7010
dne 7011
intro 7012
mp 7001 7007 7013
intro 7014
mp 7004 7005 7015
intro 7016
mp 363 956 7017
intro 7018
mp 207 6990 7019
intro 7020
dne 7021
gen 7022
gen 7023
mp 365 6942 7024
intro 7025
spec 2254 17 2255
= 231 183
imp 7028 89
all 7029
imp 7030 89
imp 201 235
imp 7031 7032
spec 2564 208 2565
spec 7033 17 7034
spec 2572 1 2573
mp 112 7036 5175
mp 241 7035 7037
mp 265 956 956
intro 7039
intro 7040
mp 269 956 7041
intro 7042
dne 7043
mp 265 7038 7044
mp 286 7027 7045
mp 3301 7046 6456
intro 7047
dne 7048
intro 7049
mp 324 956 7050
mp 265 956 7044
spec 328 5 956
mp 269 956 5494
intro 7054
dne 7055
mp 267 7053 7056
intro 7057
mp 330 7052 7058
intro 7059
intro 7060
mp 334 7051 7061
intro 7062
intro 7063
gen 7064
gen 7065
gen 7066
gen 7067
mp 342 7026 7068
intro 7069
imp 5298 89
imp 527 89
all 7072
imp 7073 89
imp 2701 7074
imp 7075 89
imp 2697 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
spec 7079 5 956
imp 296 5469
imp 527 5373
all 7084
imp 5479 5399
all 7086
all 7087
spec 307 127 956
spec 7088 17 7089
spec 7085 5 7090
spec 7083 1 7091
mp 270 7092 956
mp 303 7082 7093
intro 7094
mp 7081 956 7095
intro 7096
gen 7097
mp 272 956 7098
intro 7099
dne 7100
mp 7071 956 7101
intro 7102
gen 7103
mp 275 6956 7104
intro 7105
dne 7106
mp 320 956 7107
intro 7108
imp 206 2975
+ 3030 1
= 7111 17
imp 7112 89
imp 348 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 235 7118
imp 7119 89
imp 7110 7120
imp 7121 89
spec 318 0 956
mp 7110 956 3027
mp 7119 7124 7013
intro 7125
mp 7122 7123 7126
intro 7127
mp 320 956 7128
intro 7129
mp 207 7109 7130
intro 7131
dne 7132
gen 7133
gen 7134
mp 322 7070 7135
intro 7136
mp 282 956 7050
spec 297 1 956
mp 270 7139 956
intro 7140
intro 7141
mp 300 7138 7142
intro 7143
intro 7144
gen 7145
gen 7146
gen 7147
gen 7148
mp 308 7137 7149
intro 7150
spec 236 1 956
mp 235 7152 956
imp 5292 89
all 7154
imp 7155 89
imp 5304 89
all 7157
imp 7158 89
subst 343 5 208 956 1088
= 7 183
imp 7161 89
all 7162
imp 7163 89
+ 5719 5
= 7165 142
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7164 7170
imp 7171 89
imp 7172 89
all 7173
spec 260 1 956
spec 259 17 7175
= 7 485
imp 7177 89
all 7178
imp 7179 89
+ 5730 1
= 7181 487
imp 7182 89
imp 7180 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
= 7 488
imp 7192 89
all 7193
imp 7194 89
+ 493 1
= 7196 744
imp 7197 89
imp 7195 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
spec 7204 1 956
= 184 243
imp 7208 89
all 7209
imp 7210 89
imp 7211 7167
imp 7212 89
spec 7186 5 956
mp 7211 956 956
mp 7166 7215 956
intro 7216
mp 7213 7214 7217
intro 7218
mp 7188 7207 7219
intro 7220
mp 7206 956 7221
intro 7222
gen 7223
mp 7168 956 7224
intro 7225
dne 7226
intro 7227
mp 7169 956 956
intro 7229
intro 7230
mp 7171 956 7231
intro 7232
dne 7233
mp 7169 7228 7234
intro 7235
mp 7164 956 956
intro 7237
intro 7238
mp 7171 956 7239
intro 7240
dne 7241
mp 7164 7236 7242
intro 7243
mp 7172 7244 956
mp 7191 956 7245
intro 7246
gen 7247
mp 7174 7176 7248
intro 7249
dne 7250
subst 7159 208 5 7160 7251
mp 7156 956 7252
intro 7253
gen 7254
mp 211 7153 7255
intro 7256
dne 7257
intro 7258
gen 7259
gen 7260
mp 279 7151 7261
intro 7262
= 249 183
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 247 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 259 7273
all 7274
= 7165 0
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7164 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
ind 259
+ 58 0
= 7287 0
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 241 7292
imp 7293 89
spec 7283 0 956
spec 241 1 956
mp 241 956 7296
* 208 0
+ 7298 0
= 7299 0
spec 7289 0 956
* 6 0
+ 7302 0
= 7303 1
mul0 208
law 7305
add0 7298
law 7307
subst 7304 7298 0 7306 7308
mp 7300 7301 7309
intro 7310
mp 7291 7297 7311
intro 7312
mp 7294 7295 7313
intro 7314
mp 7285 7286 7315
+ 496 5
= 7317 243
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7180 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
mp 253 956 956
intro 7328
intro 7329
mp 255 956 7330
intro 7331
dne 7332
* 488 1
+ 7334 5
= 7335 485
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7195 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
= 6 243
imp 7346 89
s 183
+ 7348 1
= 7349 485
imp 7350 89
all 7351
imp 7352 89
+ 496 183
= 7354 243
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7353 7359
imp 7360 89
spec 7343 6 956
= 184 485
imp 7363 89
all 7364
imp 7365 89
imp 1858 89
s 243
+ 7368 1
= 7369 5
imp 7370 89
all 7371
imp 7372 89
imp 7367 7373
imp 2016 7374
spec 225 6 956
spec 7375 243 7376
mp 7366 7377 956
mp 7347 7378 956
mp 7353 956 7379
+ 248 6
= 7381 183
spec 7356 1 956
+ 493 183
= 7384 1
s 249
+ 493 17
s 7387
= 7388 208
refl 7386
law 7390
subst 7389 249 17 956 7391
addS 248 5
law 7393
subst 7385 7386 183 7392 7394
mp 7382 7383 7395
intro 7396
mp 7358 7380 7397
intro 7398
mp 7361 7362 7399
intro 7400
mp 7345 956 7401
intro 7402
+ 496 0
= 7404 243
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 2555 7409
imp 7410 89
spec 7343 0 956
spec 241 127 956
mp 2555 956 7413
* 243 208
+ 7415 0
= 7416 183
spec 7406 208 956
+ 6146 0
= 7419 1
+ 248 243
= 5989 1
+ 64 1
+ 64 183
= 7423 7424
= 1 485
subst 6895 6 243 956 6897
refl 243
law 7428
subst 7426 243 6 7427 7429
+ 58 6
refl 7431
law 7432
subst 7425 6 243 7430 7433
subst 7422 7381 183 7395 7434
mulS 243 1
law 7436
add0 7415
law 7438
subst 7420 7415 7421 7437 7439
subst 7420 7421 183 7435 7440
mp 7417 7418 7441
intro 7442
mp 7408 7414 7443
intro 7444
mp 7411 7412 7445
intro 7446
mp 7345 956 7447
intro 7448
mp 7347 7403 7449
intro 7450
dne 7451
mp 7345 956 7452
intro 7453
gen 7454
mp 252 7333 7455
intro 7456
dne 7457
intro 7458
mp 247 956 956
intro 7460
intro 7461
mp 255 956 7462
intro 7463
dne 7464
mp 247 7459 7465
mp 7327 956 7466
intro 7467
gen 7468
mp 258 956 7469
intro 7470
dne 7471
intro 7472
gen 7473
mp 7275 7316 7474
gen 7475
mp 261 7263 7476
intro 7477
gen 7037
mp 242 7478 7479
intro 7480
spec 213 1 956
mp 207 7482 7011
intro 7483
gen 7484
mp 237 7481 7485
intro 7486
spec 4353 1 4354
spec 4407 5 7488
imp 530 2016
imp 136 7490
spec 225 5 956
spec 7491 1 7492
mp 123 7493 956
mp 202 7494 956
mp 201 7489 7495
mp 219 7496 956
mp 4432 4433 7497
intro 7498
dne 7499
intro 7500
intro 7501
gen 7502
gen 7503
mp 230 7487 7504
intro 7505
mp 207 7482 956
= 486 127
imp 7508 89
all 7509
imp 7510 89
spec 7509 1 956
+ 485 5
= 7513 1
= 1 148
refl 150
law 7516
subst 7515 150 17 956 7517
subst 323 17 150 7518 6455
= 7513 143
+ 51 3975
+ 127 208
+ 142 6
= 1 7523
= 7523 1
+ 127 231
+ 142 1145
= 7527 1
+ 51 128
+ 51 4566
= 7530 231
spec 4269 1 4270
refl 7529
law 7533
subst 7531 128 3975 7532 7534
+ 142 231
+ 51 143
= 7536 7537
+ 487 8
+ 5 3918
= 7539 7540
all 7541
spec 34 127 956
spec 7542 51 7543
spec 7538 1 7544
subst 7528 7529 7521 7535 7545
= 7523 143
refl 7522
law 7548
subst 7547 208 231 6932 7549
subst 7525 7526 7521 7546 7550
subst 7524 7522 7521 7551 7549
+ 51 127
+ 7553 1
+ 51 142
+ 7555 5
= 7556 1
+ 7555 1
= 7558 7537
spec 1799 127 1800
spec 7559 1 7560
subst 7557 7529 7521 7535 7561
= 7513 13
= 485 1
spec 4269 51 4270
= 1 6875
= 6875 1
s 3768
s 4819
= 7569 208
refl 7568
law 7571
subst 7570 3768 127 3770 7572
addS 127 0
law 7574
subst 7567 7568 243 7573 7575
refl 6863
law 7577
subst 7566 6863 243 7576 7578
subst 7564 6863 7553 7565 7579
refl 508
law 7581
subst 7563 243 7553 7580 7582
subst 7514 7554 7521 7562 7583
subst 7514 7521 7522 7552 7584
subst 7520 208 5 7160 7585
subst 7514 150 17 7519 7586
mp 2418 7512 7587
intro 7588
mp 7511 956 7589
intro 7590
gen 7591
mp 211 7507 7592
intro 7593
dne 7594
mp 2421 956 7595
intro 7596
= 127 128
subst 7598 0 1 1386 4697
subst 4684 25 5 956 7599
mp 37 956 7600
intro 7601
dne 7602
mp 2421 956 7603
intro 7604
mp 207 7597 7605
intro 7606
dne 7607
mp 2421 956 7608
intro 7609
gen 7610
mp 122 956 7611
intro 7612
dne 7613
intro 7614
intro 7615
gen 7616
gen 7617
mp 226 7506 7618
intro 7619
imp 201 89
= 8 183
imp 7622 89
all 7623
imp 7624 89
imp 7621 7625
all 7626
imp 221 7627
all 7628
imp 112 89
imp 7630 417
all 7631
ind 221
mp 112 956 5175
intro 7634
dne 7635
intro 7636
gen 7637
mp 7632 7633 7638
= 25 243
imp 7640 89
all 7641
imp 7642 89
= 8 485
imp 7644 89
all 7645
imp 7646 89
spec 190 1 956
spec 189 17 7648
imp 4344 89
imp 7650 5708
spec 7651 1 956
imp 4344 5667
spec 190 17 956
spec 7653 1 7654
mp 136 7655 956
subst 2559 208 5 7160 7656
mp 2421 956 7657
intro 7658
mp 4468 7652 7659
mp 1346 7649 7660
subst 7647 208 5 7160 7661
mp 7643 956 7662
intro 7663
gen 7664
mp 211 7507 7665
intro 7666
dne 7667
mp 7625 956 7668
intro 7669
= 8 243
imp 7671 89
all 7672
imp 7673 89
spec 112 6 956
subst 7674 0 1 1386 7675
mp 7625 956 7676
intro 7677
mp 207 7670 7678
intro 7679
dne 7680
intro 7681
gen 7682
intro 7683
gen 7684
mp 7629 7639 7685
mp 222 7620 7686
intro 7687
= 208 0
imp 7689 89
= 6 208
imp 7691 89
all 7692
imp 7693 89
imp 7690 7694
imp 213 7695
all 7696
imp 2975 89
= 0 208
imp 7699 89
all 7700
imp 7701 89
imp 7698 7702
ind 213
mp 2975 956 3026
intro 7705
dne 7706
intro 7707
mp 7703 7704 7708
= 208 208
spec 7692 1 956
refl 208
law 7712
mp 7710 7711 7713
intro 7714
intro 7715
intro 7716
gen 7717
mp 7697 7709 7718
mp 214 7688 7719
intro 7720
mp 201 7489 956
spec 125 1 956
spec 124 5 7723
mp 371 7724 3740
mp 219 7722 7725
mp 4432 4433 7726
intro 7727
intro 7728
gen 7729
gen 7730
mp 205 7721 7731
intro 7732
nz 1
law 7734
+ 5 208
= 7736 1865
+ 1 6
= 7738 1048
= 6 0
imp 7739 7740
+ 1 183
= 7742 13
= 183 5
imp 7743 7744
all 7745
spec 46 208 956
spec 7746 0 7747
spec 7741 5 7748
+ 17 6
= 7750 1
+ 183 5
= 7752 1
subst 7753 5 1865 4790 956
+ 51 13
= 1 7752
+ 1771 5
= 7757 1
+ 51 18
= 7759 231
refl 1099
law 7761
subst 7760 8 13 6432 7762
spec 1796 1 1801
subst 7758 1099 7755 7763 7764
= 7752 13
refl 7
law 7767
subst 7766 6 1145 1881 7768
subst 7753 1797 7755 7765 7769
subst 7756 7 7755 7770 7768
+ 17 1145
= 7772 1
spec 1784 1 1790
subst 7773 1099 7755 7763 7774
= 7750 25
refl 7736
law 7777
subst 7776 208 231 6932 7778
subst 7751 1098 7755 7775 7779
subst 7751 7755 7 7771 7780
subst 7751 7 1865 7754 7781
mp 7737 7749 7782
mp 7689 7735 7783
mp 89 956 7784
intro 7785
gen 7786
mp 194 956 7787
intro 7788
dne 7789
intro 7790
gen 7791
mp 197 7733 7792
intro 7793
spec 5697 1 956
+ 243 5
= 7796 208
subst 343 5 25 4670 1088
= 7796 1
+ 51 42
s 25
s 150
= 1 7802
= 7802 1
+ 42 51
+ 639 51
= 7806 1
+ 1 1771
spec 1100 17 1102
+ 1 1862
+ 5 6863
= 7811 8
spec 3976 51 3977
refl 7810
law 7814
subst 7812 1862 1771 7813 7815
= 4434 1786
spec 22 17 1117
spec 7817 51 7818
subst 7807 7810 7808 7816 7819
subst 7807 7808 7800 7809 7820
s 42
= 1 7806
+ 42 0
s 7824
+ 639 0
s 7826
= 7827 208
add0 42
law 7829
refl 7825
law 7831
subst 7828 7824 42 7830 7832
addS 42 0
law 7834
subst 7807 7825 7822 7833 7835
refl 7805
law 7837
subst 7823 7805 7822 7836 7838
= 7802 208
refl 7801
law 7841
subst 7840 25 42 3978 7842
subst 7804 7822 7805 7839 7843
subst 7804 7805 7800 7821 7844
subst 7803 7801 7800 7845 7842
+ 7553 5
= 7847 1
+ 51 150
= 7849 231
refl 1783
law 7851
subst 7850 25 42 3978 7852
= 7554 7529
spec 1799 17 1800
spec 7854 1 7855
subst 7848 1783 7800 7853 7856
= 7796 13
= 243 1
= 1 6863
= 6863 1
= 7568 208
refl 1868
law 7863
subst 7862 1867 17 3760 7864
addS 17 0
law 7866
subst 7861 1868 183 7865 7867
refl 1862
law 7869
subst 7860 1862 183 7868 7870
subst 7859 1862 1771 7813 7871
refl 184
law 7873
subst 7858 183 1771 7872 7874
subst 7799 1795 7800 7857 7875
subst 7799 7800 7801 7846 7876
subst 7797 25 5 7798 7877
mp 185 7795 7878
intro 7879
mp 5699 956 7880
intro 7881
gen 7882
mp 122 956 7883
intro 7884
dne 7885
intro 7886
gen 7887
gen 7888
mp 191 7794 7889
intro 7890
spec 145 1 956
+ 128 5
= 7893 18
= 4980 128
= 4566 127
imp 7895 7896
= 4578 8
= 4577 5
imp 7898 7899
all 7900
spec 40 128 956
spec 7901 17 7902
spec 7897 5 7903
+ 4566 17
= 7905 1
+ 1 639
+ 148 5
= 1 7908
= 7908 1
+ 577 5
= 7911 1
+ 5 3975
spec 1788 1 1789
spec 32 127 7914
+ 17 4566
= 7916 25
refl 1786
law 7918
subst 7917 128 3975 7532 7919
+ 17 143
= 4443 7921
spec 1912 127 1913
spec 7922 1 7923
subst 7912 1786 7913 7920 7924
subst 7912 7913 7907 7915 7925
= 7908 13
refl 174
law 7928
subst 7927 150 639 4271 7929
subst 7910 4434 7907 7926 7930
subst 7909 174 7907 7931 7929
+ 3975 5
+ 4318 17
= 7934 1
+ 1 150
+ 5 148
= 7937 8
refl 7936
law 7939
subst 7938 150 639 4271 7940
+ 4318 1
= 7942 4963
spec 22 127 1117
spec 7943 5 7944
subst 7935 7936 7907 7941 7945
= 7905 42
refl 7893
law 7948
subst 7947 128 3975 7532 7949
subst 7906 7933 7907 7946 7950
subst 7906 7907 174 7932 7951
subst 7906 174 18 956 7952
mp 7894 7904 7953
mp 129 7892 7954
intro 7955
mp 147 956 7956
intro 7957
gen 7958
mp 177 956 7959
intro 7960
dne 7961
intro 7962
gen 7963
gen 7964
gen 7965
mp 182 7891 7966
intro 7967
* 487 127
+ 7969 1
= 7970 161
imp 7971 89
all 7972
imp 7973 89
* 744 142
+ 7975 1
= 7976 7969
imp 7977 89
all 7978
imp 7979 89
* 5 127
+ 7981 460
+ 7969 7982
= 7983 161
spec 7978 7982 956
* 17 142
+ 7986 64
+ 7975 7987
= 7988 1263
= 1 4591
refl 4579
law 7991
subst 7990 4579 142 956 7992
subst 1566 142 4579 7993 5827
* 4591 5
+ 7986 7995
+ 7975 7996
* 4591 1
= 7997 7998
= 1 4566
refl 128
law 8001
subst 8000 128 17 956 8002
subst 323 17 128 8003 6455
= 7997 1
* 127 487
+ 7981 8006
+ 4947 8007
+ 64 8008
* 4579 128
* 4591 4566
= 1 8011
= 8011 1
* 4325 3975
+ 17 744
* 8015 4318
= 8016 1
+ 64 7981
+ 4947 8006
+ 8018 8019
+ 1261 7986
* 142 744
+ 4953 8022
+ 8021 8023
= 8024 1
+ 7981 8019
+ 64 8026
+ 7986 8023
+ 1261 8028
+ 1261 1
= 8029 8030
+ 7986 4958
+ 7986 1
+ 4953 8033
= 8032 8034
+ 8006 8
+ 8006 1
+ 5 8037
= 8036 8038
all 8039
spec 34 7981 956
spec 8040 4947 8041
spec 8035 8006 8042
refl 8027
law 8044
subst 8031 8026 8008 8043 8045
+ 8021 1
+ 1261 8033
= 8047 8048
* 17 127
+ 8050 5
+ 8051 1
+ 8050 8
= 8052 8053
all 8054
spec 23 64 956
spec 8055 7981 8056
spec 8049 8019 8057
subst 8025 8027 8009 8046 8058
* 5 3975
* 487 3975
+ 8060 8061
* 17 4318
* 744 4318
+ 8063 8064
= 8065 1
+ 8018 8061
+ 8021 8064
= 8068 8047
= 8064 1
+ 581 7969
+ 745 7975
= 8072 1
+ 4947 7969
+ 4953 7975
= 8075 4958
spec 4990 127 4991
refl 8074
law 8078
subst 8076 7969 8006 8077 8079
+ 1 7975
= 8072 8081
refl 8071
law 8083
subst 8082 581 4947 4992 8084
subst 8073 8074 8019 8080 8085
* 744 8
+ 745 747
= 8087 8088
spec 6725 1 6726
spec 8089 127 8090
subst 8070 8071 8019 8086 8091
refl 8067
law 8093
subst 8069 8061 8019 8092 8094
+ 1 8064
= 8065 8096
= 8063 1
+ 59 7981
+ 69 7986
+ 1 7986
= 8100 8101
= 70 1301
spec 66 5 956
spec 8103 1 8104
refl 8099
law 8106
subst 8102 59 64 8105 8107
* 127 8
+ 163 325
= 8109 8110
all 8111
spec 74 5 956
spec 8112 1 8113
spec 72 127 8114
subst 8098 8099 8018 8108 8115
refl 8062
law 8117
subst 8097 8060 8018 8116 8118
subst 8066 8067 8020 8095 8119
* 8015 1
+ 70 747
= 8121 8122
* 150 1
+ 325 59
= 8124 8125
all 8126
spec 80 5 956
spec 8127 487 8128
spec 8123 3975 8129
subst 8017 8062 8020 8120 8130
subst 8017 8020 8009 8059 8131
* 4325 128
* 8015 4566
= 8134 8121
refl 8133
law 8136
subst 8135 128 3975 7532 8137
* 1 4566
= 8011 8139
spec 4048 5 4049
refl 8010
law 8142
subst 8140 4579 4325 8141 8143
subst 8013 8133 8014 8138 8144
subst 8013 8014 8009 8132 8145
subst 8012 8010 8009 8146 8143
+ 4947 7981
+ 64 8148
+ 8006 8149
+ 4953 7986
+ 1261 8151
+ 8022 8152
= 8153 1
+ 8006 8148
+ 64 8155
+ 8022 8151
+ 1261 8157
= 8158 8030
= 8157 1
+ 8006 7981
+ 4947 8161
+ 8022 7986
+ 4953 8163
= 8164 4958
+ 8022 1
+ 1 8022
= 8166 8167
spec 15 8006 956
spec 8168 7981 8169
refl 8162
law 8171
subst 8165 8161 8007 8170 8172
+ 8022 4958
+ 4953 8166
= 8174 8175
* 487 2524
+ 8177 8
+ 8177 1
+ 5 8179
= 8178 8180
all 8181
spec 34 8006 956
spec 8182 4947 8183
spec 8176 7981 8184
subst 8160 8162 8008 8173 8185
refl 8156
law 8187
subst 8159 8155 8008 8186 8188
+ 8022 8030
+ 1261 8166
= 8190 8191
spec 8182 64 8183
spec 8192 8148 8193
subst 8154 8156 8009 8189 8194
* 4579 1
+ 7981 8196
+ 8006 8197
+ 8022 7996
= 8199 8166
= 7996 1
+ 64 4947
+ 7981 8202
+ 1261 4953
+ 7986 8204
= 8205 1
+ 7981 4947
+ 64 8207
+ 7986 4953
+ 1261 8209
= 8210 8030
= 8033 8101
spec 15 7981 956
spec 8212 4947 8213
refl 8208
law 8215
subst 8211 8207 8148 8214 8216
+ 7986 8030
= 8218 8048
spec 8040 64 8041
spec 8219 4947 8220
subst 8206 8208 8149 8217 8221
= 7996 8033
= 7995 1
* 4325 1
* 8015 5
= 8226 1
+ 59 581
+ 69 745
= 8229 1
+ 64 581
+ 1261 745
= 8232 8030
refl 8231
law 8234
subst 8233 581 4947 4992 8235
= 8229 6694
refl 8228
law 8238
subst 8237 59 64 8105 8239
subst 8230 8231 8202 8236 8240
spec 8123 1 8129
subst 8227 8228 8202 8241 8242
= 7995 64
refl 8196
law 8245
subst 8244 4579 4325 8141 8246
subst 8224 8225 8202 8243 8247
refl 8197
law 8249
subst 8223 8196 8202 8248 8250
subst 8201 8203 8149 8222 8251
refl 8198
law 8253
subst 8200 8197 8149 8252 8254
+ 1 7996
= 7997 8256
+ 7969 8197
refl 8258
law 8259
subst 8257 7969 8006 8077 8260
subst 8005 8198 8150 8255 8261
subst 8005 8150 8009 8195 8262
subst 8005 8009 8010 8147 8263
subst 7999 128 17 8004 8264
subst 7989 4579 142 7994 8265
mp 7984 7985 8266
intro 8267
mp 7980 956 8268
intro 8269
gen 8270
mp 131 956 8271
intro 8272
dne 8273
mp 7974 956 8274
intro 8275
gen 8276
mp 146 956 8277
intro 8278
dne 8279
intro 8280
intro 8281
gen 8282
gen 8283
gen 8284
gen 8285
mp 173 7968 8286
intro 8287
+ 487 127
+ 8289 1
= 8290 148
imp 8291 89
all 8292
imp 8293 89
+ 744 142
+ 8295 1
= 8296 8289
imp 8297 89
all 8298
imp 8299 89
+ 8289 8
= 8301 148
spec 8298 8 956
+ 8295 18
= 8304 3975
= 8304 4592
= 8304 1
+ 5 4911
+ 1 8308
+ 4579 128
+ 4591 4566
= 1 8311
= 8311 1
+ 4325 3975
+ 8015 4318
= 8315 1
+ 1 4911
+ 5 8317
spec 32 4911 7914
+ 487 3975
+ 5 8320
+ 744 4318
+ 17 8322
= 8323 25
= 8322 1
+ 1 8289
+ 5 8295
= 8327 8
spec 4048 127 4049
refl 8326
law 8330
subst 8328 8289 4911 8329 8331
+ 2524 8
+ 5 4178
= 8333 8334
all 8335
spec 34 487 956
spec 8336 1 8337
spec 3932 127 8338
subst 8325 8326 8317 8332 8339
refl 8321
law 8341
subst 8324 8320 8317 8340 8342
+ 8015 1
+ 17 3930
= 8344 8345
spec 1912 487 1913
spec 8346 3975 8347
subst 8316 8321 8318 8343 8348
subst 8316 8318 8309 8319 8349
+ 4325 128
+ 8015 4566
= 8352 8344
refl 8351
law 8354
subst 8353 128 3975 7532 8355
+ 1 4566
= 8311 8357
refl 8310
law 8359
subst 8358 4579 4325 8141 8360
subst 8313 8351 8314 8356 8361
subst 8313 8314 8309 8350 8362
subst 8312 8310 8309 8363 8360
+ 4911 13
+ 4921 4405
= 8366 1
+ 1 4325
+ 127 8368
+ 5 8015
+ 142 8370
= 8371 1
+ 127 4325
+ 1 8373
+ 142 8015
+ 5 8375
= 8376 8
+ 142 25
= 8378 7921
spec 7542 5 7543
spec 8379 487 8380
refl 8374
law 8382
subst 8377 8373 8308 8381 8383
spec 7542 1 7543
spec 4964 4325 8385
subst 8372 8374 8309 8384 8386
+ 487 13
+ 127 8388
+ 744 4405
+ 142 8390
= 8391 143
= 8390 1
+ 1 4579
+ 5 4591
= 8395 8
refl 8394
law 8397
subst 8396 4579 4325 8141 8398
spec 3932 5 8338
subst 8393 8394 8368 8399 8400
refl 8389
law 8402
subst 8392 8388 8368 8401 8403
+ 4921 1
+ 142 3930
= 8405 8406
= 6480 7539
all 8408
spec 23 127 956
spec 8409 487 8410
spec 8407 13 8411
subst 8367 8389 8369 8404 8412
subst 8367 8369 8309 8387 8413
+ 4911 8
+ 4921 18
= 8416 8405
refl 8415
law 8418
subst 8417 8 13 6432 8419
+ 1 18
= 8304 8421
refl 8301
law 8423
subst 8422 8289 4911 8329 8424
subst 8307 8415 8365 8420 8425
subst 8307 8365 8309 8414 8426
subst 8307 8309 8310 8364 8427
subst 8306 128 17 8004 8428
subst 8305 4579 142 7994 8429
mp 8302 8303 8430
intro 8431
mp 8300 956 8432
intro 8433
gen 8434
mp 131 956 8435
intro 8436
dne 8437
mp 8294 956 8438
intro 8439
gen 8440
mp 146 956 8441
intro 8442
dne 8443
intro 8444
intro 8445
gen 8446
gen 8447
gen 8448
gen 8449
mp 160 8288 8450
intro 8451
= 4962 17
spec 5261 8 956
+ 487 18
= 8455 1
= 8455 13
= 1 4577
refl 4566
law 8459
subst 8458 4566 127 956 8460
refl 127
law 8462
subst 1538 127 4566 8461 8463
+ 1 4318
+ 4577 5
= 1 8466
= 8466 1
+ 4455 5
= 8469 1
+ 5 4268
spec 32 142 7914
+ 17 4579
= 8473 25
spec 3920 1 3921
refl 4963
law 8476
subst 8474 143 4268 8475 8477
+ 17 3918
= 4456 8479
spec 1912 142 1913
spec 8480 1 8481
subst 8470 4963 8471 8478 8482
subst 8470 8471 8465 8472 8483
= 8466 13
spec 3920 5 3921
refl 4980
law 8487
subst 8485 4566 4318 8486 8488
subst 8468 7942 8465 8484 8489
subst 8467 4980 8465 8490 8488
+ 142 13
+ 487 4405
= 8493 1
+ 5 4577
= 8495 8
refl 8357
law 8497
subst 8496 4566 4318 8486 8498
spec 3933 1 3934
spec 7541 5 8500
subst 8494 8357 8465 8499 8501
= 8455 3918
refl 4962
law 8504
subst 8503 8 13 6432 8505
subst 8456 8492 8465 8502 8506
subst 8456 8465 4980 8491 8507
subst 8457 4566 127 8464 8508
subst 8456 128 17 8004 8509
mp 8453 8454 8510
intro 8511
mp 5263 956 8512
intro 8513
gen 8514
mp 131 956 8515
intro 8516
dne 8517
mp 4498 956 8518
intro 8519
gen 8520
mp 131 956 8521
intro 8522
dne 8523
intro 8524
intro 8525
gen 8526
gen 8527
gen 8528
mp 141 8452 8529
intro 8530
= 1865 1
spec 121 0 956
= 1867 1
subst 8534 5 1 956 1871
mp 8532 8533 8535
intro 8536
intro 8537
gen 8538
gen 8539
mp 126 8531 8540
intro 8541
= 1104 208
spec 115 51 956
= 1 6
subst 8545 208 231 6932 7713
subst 6920 231 208 8546 1110
mp 8543 8544 8547
intro 8548
gen 8549
mp 118 8542 8550
intro 8551
spec 110 1 956
mp 3 8553 5502
intro 8554
gen 8555
mp 113 8552 8556
intro 8557
= 1048 1
spec 105 0 956
mp 8559 8560 6924
intro 8561
gen 8562
mp 108 8558 8563
intro 8564
* 1 0
= 8566 0
spec 100 0 956
mul0 1
law 8569
mp 8567 8568 8570
intro 8571
gen 8572
mp 103 8565 8573
intro 8574
spec 95 1 956
mp 56 8576 1134
intro 8577
gen 8578
mp 98 8575 8579
intro 8580
spec 90 51 956
mp 53 8582 1176
intro 8583
gen 8584
mp 93 8581 8585
intro 8586
* 69 208
* 5 208
* 17 8589
= 8588 8590
imp 84 8591
all 8592
* 59 0
* 5 8566
= 8594 8595
ind 84
* 69 0
= 8598 1
= 3034 70
= 1 3030
refl 8566
law 8602
subst 8601 8566 0 8570 8603
refl 3030
law 8605
subst 8600 0 8566 8604 8606
= 1 3034
subst 8608 3030 0 3042 8606
subst 2252 3030 8595 8607 8609
mul0 59
law 8611
subst 8599 0 8595 8610 8612
mp 8596 8597 8613
* 291 6
= 8615 1
+ 82 69
* 291 5
+ 8618 291
= 8619 1
+ 83 69
* 127 69
+ 8622 291
= 8623 1
+ 59 5
* 17 8625
+ 69 17
* 127 8627
= 8628 325
* 17 6
= 1 8630
mulS 5 1
law 8632
refl 8589
law 8634
subst 8631 8589 8625 8633 8635
refl 8626
law 8637
subst 8629 8625 8589 8636 8638
= 1 8628
* 127 266
+ 8622 325
= 8641 8642
* 142 8
+ 458 460
= 8644 8645
all 8646
spec 74 17 956
spec 8647 59 8648
spec 8643 5 8649
subst 8640 8626 8621 8650 8638
subst 8624 8626 8590 8639 8651
+ 1 291
= 8619 8653
refl 8617
law 8655
subst 8654 82 83 956 8656
subst 8620 8621 8590 8652 8657
mulS 69 1
law 8659
subst 8616 8617 8590 8658 8660
intro 8661
gen 8662
mp 8593 8614 8663
gen 8664
gen 8665
mp 87 8587 8666
intro 8667
* 612 5
= 8669 1
* 1 18
* 5 612
= 8672 1
+ 1301 64
+ 7981 1261
= 8675 1
+ 70 64
+ 163 1261
= 8678 5138
spec 66 1 956
spec 65 5 8680
refl 8677
law 8682
subst 8679 64 59 8681 8683
+ 1 1261
= 8675 8685
spec 65 17 8680
refl 8674
law 8688
subst 8686 1301 70 8687 8689
subst 8676 8677 77 8684 8690
* 5 128
+ 7981 59
= 8692 8693
spec 73 17 1189
spec 8694 5 8695
subst 8673 8674 77 8691 8696
* 612 1
* 1 612
= 8698 8699
spec 66 18 956
spec 8700 1 8701
subst 8670 8671 77 8697 8702
gen 8703
gen 8704
gen 8705
mp 81 8668 8706
intro 8707
* 17 7736
* 17 208
+ 69 8710
= 8709 8711
imp 72 8712
all 8713
* 5 1048
+ 59 3030
= 8715 8716
ind 72
* 17 1865
= 8719 1
= 69 1
+ 59 0
+ 69 0
= 8723 266
refl 8722
law 8725
subst 8724 0 3030 8609 8726
= 1 8723
add0 59
law 8729
subst 8728 8722 59 8730 8726
subst 8721 8722 8716 8727 8731
= 8719 70
refl 8715
law 8734
subst 8733 1048 1 6924 8735
subst 8720 59 8716 8732 8736
mp 8717 8718 8737
* 127 7750
= 8739 1
* 17 9
s 18
* 127 8742
= 8743 1
+ 68 17
* 127 18
+ 8746 127
= 8747 1
+ 71 17
+ 291 163
+ 8750 127
= 8751 1
+ 70 17
+ 69 8753
+ 163 127
+ 291 8755
= 8756 292
* 127 6
= 1 8758
mulS 17 1
law 8760
refl 8710
law 8762
subst 8759 8710 8753 8761 8763
refl 8754
law 8765
subst 8757 8753 8710 8764 8766
+ 8750 1
+ 291 5138
= 8768 8769
+ 1251 1
+ 513 8
= 8771 8772
all 8773
spec 23 69 956
spec 8774 70 8775
spec 8770 17 8776
subst 8752 8754 8711 8767 8777
= 8747 3975
refl 8745
law 8780
subst 8779 68 71 956 8781
subst 8748 8749 8711 8778 8782
mulS 17 8
law 8784
subst 8744 8745 8711 8783 8785
= 8739 325
addS 5 1
law 8788
refl 8709
law 8790
subst 8787 7736 9 8789 8791
subst 8740 8741 8711 8786 8792
intro 8793
gen 8794
mp 8714 8738 8795
gen 8796
gen 8797
mp 75 8708 8798
intro 8799
* 208 5
= 8589 8801
imp 65 8802
all 8803
= 8566 48
ind 65
= 3030 1
subst 1405 48 0 1404 1407
subst 8807 0 48 8808 8570
mp 8805 8806 8809
= 8630 1
= 8627 1
+ 64 5
* 6 17
= 1 8814
spec 62 1 956
spec 61 5 8816
refl 8801
law 8818
subst 8815 8801 8813 8817 8819
= 8627 42
refl 8625
law 8822
subst 8821 59 64 956 8823
subst 8812 8813 8801 8820 8824
subst 8811 8625 8801 8825 8633
intro 8826
gen 8827
mp 8804 8810 8828
gen 8829
mp 67 8800 8830
intro 8831
* 6 208
+ 8589 208
= 8833 8834
imp 61 8835
all 8836
+ 8566 0
= 7298 8838
ind 61
= 7302 1
= 1 3031
add0 8566
law 8843
refl 8838
law 8845
subst 8842 8838 8566 8844 8846
subst 2252 8566 8838 8847 8604
subst 8841 0 8838 8848 7306
mp 8839 8840 8849
* 183 6
= 8851 1
+ 5716 183
= 8853 1
+ 60 6
+ 69 5
+ 8856 183
= 8857 1
+ 60 5
s 8859
+ 8856 17
s 8861
= 8862 1
+ 8625 1
s 8864
+ 8627 5
s 8866
= 8867 1
+ 8625 208
+ 8627 6
= 8870 7738
refl 8869
law 8872
subst 8871 8625 8589 8636 8873
= 1 8870
addS 8625 1
law 8876
subst 8875 8869 8865 8877 8873
subst 8868 8869 8834 8874 8878
= 8862 208
+ 8856 1
+ 266 5
= 8881 8882
+ 5500 1
+ 292 5
= 8884 8885
all 8886
spec 29 59 956
spec 8887 1 8888
spec 8883 5 8889
refl 8860
law 8891
subst 8880 8859 8864 8890 8892
subst 8863 8865 8834 8879 8893
addS 60 5
law 8895
subst 8858 8860 8834 8894 8896
= 8853 7742
subst 8898 58 60 956 7433
subst 8854 8855 8834 8897 8899
mulS 6 1
law 8901
subst 8852 7431 8834 8900 8902
intro 8903
gen 8904
mp 8837 8850 8905
gen 8906
mp 63 8832 8907
intro 8908
* 51 208
= 8910 208
imp 56 8911
all 8912
* 51 0
= 8914 0
ind 56
mul0 51
law 8917
mp 8915 8916 8918
* 51 6
= 8920 1
+ 55 51
+ 1128 51
= 8923 1
+ 55 0
s 8925
+ 1128 0
s 8927
= 8928 1
s 55
s 1128
= 8931 208
refl 8930
law 8933
subst 8932 55 1 956 8934
= 8928 208
add0 55
law 8937
refl 8926
law 8939
subst 8936 8925 55 8938 8940
subst 8929 8930 208 8935 8941
addS 55 0
law 8943
subst 8924 8926 208 8942 8944
mulS 51 1
law 8946
subst 8921 8922 208 8945 8947
intro 8948
gen 8949
mp 8913 8919 8950
mp 57 8909 8951
intro 8952
= 1170 1
+ 8566 1
+ 3030 5
= 8956 1
= 8956 13
refl 8955
law 8959
subst 8958 8566 0 8570 8960
subst 8957 2 1 5502 8961
mulS 1 0
law 8963
subst 8954 8955 1 8962 8964
gen 8965
mp 54 8953 8966
intro 8967
* 0 208
= 8969 0
imp 49 8970
all 8971
* 0 0
= 8973 0
ind 49
mul0 0
law 8976
mp 8974 8975 8977
* 0 6
= 8979 1
+ 48 0
+ 691 0
= 8982 1
add0 48
law 8984
subst 8983 48 0 956 8985
mulS 0 1
law 8987
subst 8980 8981 0 8986 8988
intro 8989
gen 8990
mp 8972 8978 8991
mp 50 8968 8992
intro 8993
= 128 25
imp 8995 3070
= 143 8
imp 8997 3149
all 8998
spec 40 17 956
spec 8999 5 9000
spec 8996 1 9001
= 639 1
spec 14 5 1109
subst 9003 13 8 9004 956
subst 4677 42 8 9005 3978
mp 36 9002 9006
intro 9007
gen 9008
gen 9009
gen 9010
mp 47 8994 9011
intro 9012
+ 17 208
= 9014 7736
imp 9015 37
imp 38 9016
all 9017
= 1865 1048
imp 9019 119
ind 38
subst 8534 1048 1 6924 956
subst 529 1865 1 9022 4790
intro 9023
mp 9020 9021 9024
= 7801 9
inj 25 8
law 9027
+ 127 6
= 9029 1
subst 9030 7736 9 8789 956
= 1 9029
addS 17 1
law 9033
refl 9014
law 9035
subst 9032 9014 7801 9034 9036
subst 7804 9014 9 9031 9037
mp 9026 9028 9038
mp 36 956 9039
intro 9040
intro 9041
gen 9042
mp 9018 9025 9043
gen 9044
gen 9045
mp 41 9013 9046
intro 9047
+ 127 18
= 9049 1
+ 612 5
= 9051 1
+ 4405 1
+ 17 128
= 629 9054
spec 1912 17 1913
spec 9055 1 9056
= 9051 13
refl 19
law 9059
subst 9058 18 4405 4415 9060
subst 9052 9053 31 9057 9061
= 1 9051
+ 612 1
+ 127 25
= 9064 9065
spec 4982 5 4983
spec 9066 1 9067
subst 9063 19 20 9068 9060
subst 9050 19 31 9062 9069
gen 9070
gen 9071
gen 9072
mp 35 9048 9073
intro 9074
+ 17 13
+ 150 17
= 1 9077
spec 4982 1 4983
spec 1911 5 9079
refl 26
law 9081
subst 9078 26 9076 9080 9082
= 9049 128
refl 20
law 9085
subst 9084 8 13 6432 9086
subst 9050 9076 26 9083 9087
subst 9052 20 26 9088 9068
gen 9089
gen 9090
gen 9091
mp 30 9075 9092
intro 9093
+ 18 208
+ 17 7736
= 9095 9096
imp 21 9097
all 9098
+ 8 0
+ 5 1048
= 9100 9101
ind 21
+ 18 0
= 9104 1
= 18 25
= 1 1865
refl 1048
law 9108
subst 9107 1048 1 6924 9109
subst 9106 1 1048 9110 4792
add0 8
law 9112
subst 9105 8 9101 9111 9113
mp 9102 9103 9114
+ 612 6
= 9116 1
s 19
s 9051
= 9119 1
s 20
s 9049
= 9122 1
+ 17 9
+ 127 8742
= 9125 128
= 1 7750
subst 9127 7736 9 8789 7778
refl 9124
law 9129
subst 9126 9 7736 9128 9130
= 1 9125
addS 17 8
law 9133
subst 9132 9124 9121 9134 9130
subst 9123 9124 9096 9131 9135
= 9119 208
refl 9118
law 9138
subst 9137 19 20 956 9139
subst 9120 9121 9096 9136 9140
addS 18 1
law 9142
subst 9117 9118 9096 9141 9143
intro 9144
gen 9145
mp 9099 9115 9146
gen 9147
gen 9148
mp 24 9094 9149
intro 9150
+ 208 5
= 7736 9152
imp 14 9153
all 9154
= 1048 2
ind 14
= 1 6470
refl 2
law 9159
subst 9158 2 1 5502 9160
subst 8532 1 2 9161 6924
mp 9156 9157 9162
= 8742 1
s 13
+ 6 17
= 1 9166
spec 11 1 956
spec 10 5 9168
refl 9152
law 9170
subst 9167 9152 9165 9169 9171
= 8742 208
refl 9
law 9174
subst 9173 8 13 956 9175
subst 9164 9165 9152 9172 9176
subst 7751 9 9152 9177 8789
intro 9178
gen 9179
mp 9155 9163 9180
gen 9181
mp 16 9151 9182
intro 9183
+ 6 208
s 7736
= 9185 9186
imp 10 9187
all 9188
+ 208 0
= 9190 6921
ind 10
+ 6 0
= 9193 1
subst 7691 1 1048 9110 7713
add0 208
law 9196
subst 9194 208 6921 9195 9197
mp 9191 9192 9198
+ 183 6
= 9200 1
s 7
s 7752
= 9203 1
s 9
s 8742
= 9206 208
refl 9205
law 9208
subst 9207 9 7736 9128 9209
= 9203 208
refl 9202
law 9212
subst 9211 7 9 956 9213
subst 9204 9205 9186 9210 9214
addS 6 1
law 9216
subst 9201 9202 9186 9215 9217
intro 9218
gen 9219
mp 9189 9199 9220
gen 9221
mp 12 9184 9222
intro 9223
+ 0 208
= 9225 208
imp 3 9226
all 9227
= 3037 0
ind 3
mp 9229 9230 3039
+ 0 6
= 9232 1
s 2
s 6470
= 9235 208
refl 9234
law 9237
subst 9236 2 1 956 9238
addS 0 1
law 9240
subst 9233 9234 208 9239 9241
intro 9242
gen 9243
mp 9228 9231 9244
mp 4 9224 9245"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ (Nat.succ 0)))) → (n1 = (Nat.succ 0))))) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) :=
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
