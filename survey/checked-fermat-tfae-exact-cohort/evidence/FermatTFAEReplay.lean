-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FermatTFAEReplay.verified and all legacy semantic outputs.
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



namespace FermatTFAEReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n5
z
= 0 1
bot
imp 2 3
v n4
= 5 1
imp 6 3
v n3
= 8 1
imp 9 3
s 1
s 11
v n0
+ 12 13
v n1
* 11 15
s 16
= 14 17
imp 18 3
all 19
imp 20 3
v n2
* 13 17
+ 23 11
= 22 24
imp 25 3
all 26
imp 27 3
imp 28 3
imp 21 29
imp 30 3
s 22
+ 32 13
v n11
= 33 34
imp 35 3
all 36
imp 37 3
s 15
+ 39 13
* 32 8
s 41
= 40 42
imp 43 3
all 44
imp 45 3
* 13 42
+ 47 15
= 5 48
imp 49 3
all 50
imp 51 3
imp 52 3
imp 46 53
imp 54 3
v n10
* 15 56
s 57
+ 58 13
s 32
* 60 8
s 61
= 59 62
imp 63 3
all 64
imp 65 3
* 13 62
+ 67 57
= 5 68
imp 69 3
all 70
imp 71 3
imp 72 3
imp 66 73
imp 74 3
imp 55 75
imp 38 76
all 77
all 78
s 0
+ 80 13
v n9
s 82
* 83 15
s 84
= 81 85
imp 86 3
all 87
imp 88 3
* 13 85
+ 90 0
= 22 91
imp 92 3
all 93
imp 94 3
imp 95 3
imp 89 96
imp 97 3
imp 98 3
imp 79 99
imp 100 3
imp 101 3
imp 31 102
imp 103 3
imp 104 3
all 105
imp 106 3
imp 107 3
all 108
imp 109 3
* 15 82
s 111
+ 112 13
= 113 62
imp 114 3
all 115
imp 116 3
+ 67 111
= 5 118
imp 119 3
all 120
imp 121 3
imp 122 3
imp 117 123
imp 124 3
imp 55 125
imp 38 126
all 127
all 128
s 5
+ 130 13
= 131 85
imp 132 3
all 133
imp 134 3
+ 90 5
= 22 136
imp 137 3
all 138
imp 139 3
imp 140 3
imp 135 141
imp 142 3
imp 143 3
imp 129 144
imp 145 3
imp 146 3
imp 31 147
imp 148 3
imp 149 3
all 150
imp 151 3
imp 152 3
all 153
imp 154 3
v n8
* 15 156
s 157
+ 158 13
= 159 62
imp 160 3
all 161
imp 162 3
+ 67 157
= 5 164
imp 165 3
all 166
imp 167 3
imp 168 3
imp 163 169
imp 170 3
imp 55 171
imp 38 172
all 173
all 174
s 8
+ 176 13
= 177 85
imp 178 3
all 179
imp 180 3
+ 90 8
= 22 182
imp 183 3
all 184
imp 185 3
imp 186 3
imp 181 187
imp 188 3
imp 189 3
imp 175 190
imp 191 3
imp 192 3
imp 31 193
imp 194 3
imp 195 3
all 196
imp 197 3
imp 198 3
all 199
imp 200 3
+ 22 15
= 202 13
imp 203 3
imp 201 204
imp 155 205
imp 110 206
imp 10 207
imp 7 208
imp 4 209
all 210
all 211
all 212
all 213
all 214
all 215
v n12
= 217 1
imp 218 3
= 34 1
imp 220 3
= 56 1
imp 222 3
v n18
= 33 224
imp 225 3
all 226
imp 227 3
v n17
* 15 229
s 230
+ 231 13
= 232 62
imp 233 3
all 234
imp 235 3
+ 67 230
= 5 237
imp 238 3
all 239
imp 240 3
imp 241 3
imp 236 242
imp 243 3
imp 55 244
imp 228 245
all 246
all 247
s 217
+ 249 13
v n16
s 251
* 252 15
s 253
= 250 254
imp 255 3
all 256
imp 257 3
* 13 254
+ 259 217
= 22 260
imp 261 3
all 262
imp 263 3
imp 264 3
imp 258 265
imp 266 3
imp 267 3
imp 248 268
imp 269 3
imp 270 3
imp 31 271
imp 272 3
imp 273 3
all 274
imp 275 3
imp 276 3
all 277
imp 278 3
* 15 251
s 280
+ 281 13
= 282 62
imp 283 3
all 284
imp 285 3
+ 67 280
= 5 287
imp 288 3
all 289
imp 290 3
imp 291 3
imp 286 292
imp 293 3
imp 55 294
imp 228 295
all 296
all 297
s 34
+ 299 13
= 300 254
imp 301 3
all 302
imp 303 3
+ 259 34
= 22 305
imp 306 3
all 307
imp 308 3
imp 309 3
imp 304 310
imp 311 3
imp 312 3
imp 298 313
imp 314 3
imp 315 3
imp 31 316
imp 317 3
imp 318 3
all 319
imp 320 3
imp 321 3
all 322
imp 323 3
v n15
* 15 325
s 326
+ 327 13
= 328 62
imp 329 3
all 330
imp 331 3
+ 67 326
= 5 333
imp 334 3
all 335
imp 336 3
imp 337 3
imp 332 338
imp 339 3
imp 55 340
imp 228 341
all 342
all 343
s 56
+ 345 13
= 346 254
imp 347 3
all 348
imp 349 3
+ 259 56
= 22 351
imp 352 3
all 353
imp 354 3
imp 355 3
imp 350 356
imp 357 3
imp 358 3
imp 344 359
imp 360 3
imp 361 3
imp 31 362
imp 363 3
imp 364 3
all 365
imp 366 3
imp 367 3
all 368
imp 369 3
= 12 1
v n6
v n13
= 372 373
imp 371 374
+ 11 13
= 376 12
imp 377 3
all 378
imp 379 3
v n7
s 381
+ 382 13
= 383 12
imp 384 3
all 385
imp 386 3
* 12 13
+ 388 381
v n14
= 389 390
imp 391 3
all 392
imp 393 3
imp 394 3
imp 387 395
imp 396 3
imp 380 397
imp 398 3
imp 375 399
imp 400 3
+ 0 5
= 402 82
* 0 5
= 404 1
= 372 1
imp 406 6
imp 407 3
imp 405 408
imp 409 3
imp 410 3
imp 403 411
imp 412 3
+ 8 22
= 414 156
* 8 22
= 416 1
= 22 1
imp 406 418
imp 419 3
imp 417 420
imp 421 3
imp 422 3
imp 415 423
imp 424 3
+ 15 13
= 426 381
* 15 13
= 428 1
= 13 1
imp 406 430
imp 431 3
imp 429 432
imp 433 3
imp 434 3
imp 427 435
imp 436 3
+ 0 8
+ 438 13
+ 5 22
+ 440 15
= 439 441
imp 442 3
imp 437 443
imp 425 444
imp 413 445
imp 401 446
imp 370 447
imp 324 448
imp 279 449
imp 223 450
imp 221 451
imp 219 452
all 453
all 454
all 455
all 456
all 457
all 458
all 459
all 460
all 461
all 462
all 463
all 464
all 465
imp 216 466
imp 466 216
imp 468 3
imp 467 469
imp 470 3
= 224 1
imp 472 3
= 229 1
imp 474 3
= 251 1
imp 476 3
= 325 1
imp 478 3
= 390 1
imp 480 3
= 373 1
imp 482 3
v n24
= 33 484
imp 485 3
all 486
imp 487 3
v n23
* 15 489
s 490
+ 491 13
= 492 62
imp 493 3
all 494
imp 495 3
+ 67 490
= 5 497
imp 498 3
all 499
imp 500 3
imp 501 3
imp 496 502
imp 503 3
imp 55 504
imp 488 505
all 506
all 507
s 325
+ 509 13
v n22
s 511
* 512 15
s 513
= 510 514
imp 515 3
all 516
imp 517 3
* 13 514
+ 519 325
= 22 520
imp 521 3
all 522
imp 523 3
imp 524 3
imp 518 525
imp 526 3
imp 527 3
imp 508 528
imp 529 3
imp 530 3
imp 31 531
imp 532 3
imp 533 3
all 534
imp 535 3
imp 536 3
all 537
imp 538 3
* 15 511
s 540
+ 541 13
= 542 62
imp 543 3
all 544
imp 545 3
+ 67 540
= 5 547
imp 548 3
all 549
imp 550 3
imp 551 3
imp 546 552
imp 553 3
imp 55 554
imp 488 555
all 556
all 557
s 390
+ 559 13
= 560 514
imp 561 3
all 562
imp 563 3
+ 519 390
= 22 565
imp 566 3
all 567
imp 568 3
imp 569 3
imp 564 570
imp 571 3
imp 572 3
imp 558 573
imp 574 3
imp 575 3
imp 31 576
imp 577 3
imp 578 3
all 579
imp 580 3
imp 581 3
all 582
imp 583 3
v n21
* 15 585
s 586
+ 587 13
= 588 62
imp 589 3
all 590
imp 591 3
+ 67 586
= 5 593
imp 594 3
all 595
imp 596 3
imp 597 3
imp 592 598
imp 599 3
imp 55 600
imp 488 601
all 602
all 603
s 373
+ 605 13
= 606 514
imp 607 3
all 608
imp 609 3
+ 519 373
= 22 611
imp 612 3
all 613
imp 614 3
imp 615 3
imp 610 616
imp 617 3
imp 618 3
imp 604 619
imp 620 3
imp 621 3
imp 31 622
imp 623 3
imp 624 3
all 625
imp 626 3
imp 627 3
all 628
imp 629 3
v n20
* 15 631
s 632
+ 633 13
= 634 62
imp 635 3
all 636
imp 637 3
+ 67 632
= 5 639
imp 640 3
all 641
imp 642 3
imp 643 3
imp 638 644
imp 645 3
imp 55 646
imp 488 647
all 648
all 649
= 250 514
imp 651 3
all 652
imp 653 3
+ 519 217
= 22 655
imp 656 3
all 657
imp 658 3
imp 659 3
imp 654 660
imp 661 3
imp 662 3
imp 650 663
imp 664 3
imp 665 3
imp 31 666
imp 667 3
imp 668 3
all 669
imp 670 3
imp 671 3
all 672
imp 673 3
v n19
* 15 675
s 676
+ 677 13
= 678 62
imp 679 3
all 680
imp 681 3
+ 67 676
= 5 683
imp 684 3
all 685
imp 686 3
imp 687 3
imp 682 688
imp 689 3
imp 55 690
imp 488 691
all 692
all 693
= 300 514
imp 695 3
all 696
imp 697 3
+ 519 34
= 22 699
imp 700 3
all 701
imp 702 3
imp 703 3
imp 698 704
imp 705 3
imp 706 3
imp 694 707
imp 708 3
imp 709 3
imp 31 710
imp 711 3
imp 712 3
all 713
imp 714 3
imp 715 3
all 716
imp 717 3
* 15 224
s 719
+ 720 13
= 721 62
imp 722 3
all 723
imp 724 3
+ 67 719
= 5 726
imp 727 3
all 728
imp 729 3
imp 730 3
imp 725 731
imp 732 3
imp 55 733
imp 488 734
all 735
all 736
= 346 514
imp 738 3
all 739
imp 740 3
+ 519 56
= 22 742
imp 743 3
all 744
imp 745 3
imp 746 3
imp 741 747
imp 748 3
imp 749 3
imp 737 750
imp 751 3
imp 752 3
imp 31 753
imp 754 3
imp 755 3
all 756
imp 757 3
imp 758 3
all 759
imp 760 3
= 372 675
imp 371 762
= 389 631
imp 764 3
all 765
imp 766 3
imp 767 3
imp 387 768
imp 769 3
imp 380 770
imp 771 3
imp 763 772
imp 773 3
= 402 217
imp 775 411
imp 776 3
= 414 34
imp 778 423
imp 779 3
= 426 56
imp 781 435
imp 782 3
* 156 381
* 0 784
* 82 381
* 8 786
+ 785 787
* 82 156
* 13 789
+ 788 790
* 5 784
* 22 786
+ 792 793
* 15 789
+ 794 795
= 791 796
imp 797 3
imp 783 798
imp 780 799
imp 777 800
imp 774 801
imp 761 802
imp 718 803
imp 674 804
imp 630 805
imp 584 806
imp 539 807
imp 483 808
imp 481 809
imp 479 810
imp 477 811
imp 475 812
imp 473 813
all 814
all 815
all 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
all 832
imp 216 833
imp 833 216
imp 835 3
imp 834 836
imp 837 3
imp 838 3
imp 471 839
imp 840 3
all 841"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 17
imp 217 89
all 218
imp 219 89
= 216 5
imp 221 89
all 222
imp 223 89
= 216 69
imp 225 89
all 226
imp 227 89
imp 224 228
imp 220 229
all 230
all 231
= 18 1
= 69 0
= 17 1
= 5 0
imp 236 89
imp 235 237
imp 238 89
imp 239 89
= 17 0
imp 241 187
imp 242 89
imp 240 243
imp 234 244
imp 233 245
all 246
all 247
all 248
= 7 17
imp 250 89
all 251
imp 252 89
imp 200 253
all 254
all 255
s 127
+ 257 1
v n5
s 259
= 258 260
imp 261 89
all 262
imp 263 89
* 257 5
+ 265 112
= 266 259
* 257 1
+ 268 17
= 269 259
imp 270 204
imp 267 271
imp 264 272
all 273
all 274
all 275
all 276
all 277
all 278
s 112
= 169 280
imp 281 89
all 282
imp 283 89
* 280 1
+ 285 17
= 286 127
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
= 7 280
imp 294 89
all 295
imp 296 89
+ 285 5
= 298 127
imp 299 89
all 300
imp 301 89
imp 302 89
imp 297 303
imp 304 89
imp 305 104
imp 293 306
all 307
all 308
all 309
all 310
* 168 112
s 312
= 7 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 5
= 127 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
* 313 1
+ 327 5
= 328 127
imp 329 89
all 330
imp 331 89
imp 332 89
imp 317 333
imp 334 89
imp 326 335
all 336
all 337
all 338
all 339
* 280 127
s 341
= 169 342
imp 343 89
all 344
imp 345 89
* 1 342
+ 347 17
= 259 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 346 353
imp 354 89
= 7 342
imp 356 89
all 357
imp 358 89
+ 347 5
= 259 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 359 365
imp 366 89
imp 367 104
imp 355 368
all 369
all 370
all 371
all 372
all 373
s 51
+ 375 1
* 51 5
s 377
= 376 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 51
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
= 169 0
imp 392 89
all 393
imp 394 89
v n6
* 5 396
s 397
+ 398 1
s 168
* 400 112
s 401
= 399 402
imp 403 89
all 404
imp 405 89
* 1 402
+ 407 397
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 406 413
imp 414 89
imp 326 415
imp 395 416
all 417
all 418
+ 280 1
= 420 378
imp 421 89
all 422
imp 423 89
+ 383 112
= 17 425
imp 426 89
all 427
imp 428 89
imp 429 89
imp 424 430
imp 431 89
imp 432 89
imp 419 433
imp 434 89
imp 435 89
imp 391 436
imp 437 89
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
= 1 51
imp 444 445
all 446
all 447
= 216 6
imp 449 89
all 450
imp 451 89
all 452
= 298 17
imp 454 89
all 455
imp 456 89
imp 457 89
imp 297 458
imp 459 89
imp 460 89
all 461
imp 462 89
all 463
all 464
imp 335 326
all 466
all 467
all 468
all 469
imp 326 89
all 471
imp 472 89
all 473
all 474
all 475
s 396
= 169 477
imp 478 89
all 479
imp 480 89
v n7
* 5 482
s 483
+ 484 1
= 485 402
imp 486 89
all 487
imp 488 89
+ 407 483
= 127 490
imp 491 89
all 492
imp 493 89
imp 494 89
imp 489 495
imp 496 89
imp 326 497
imp 481 498
all 499
all 500
s 257
* 502 5
s 503
= 420 504
imp 505 89
all 506
imp 507 89
* 1 504
+ 509 112
= 17 510
imp 511 89
all 512
imp 513 89
imp 514 89
imp 508 515
imp 516 89
imp 517 89
imp 501 518
imp 519 89
imp 520 89
imp 391 521
imp 522 89
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
= 169 482
imp 530 89
all 531
imp 532 89
v n8
* 5 534
s 535
+ 536 1
= 537 402
imp 538 89
all 539
imp 540 89
+ 407 535
= 127 542
imp 543 89
all 544
imp 545 89
imp 546 89
imp 541 547
imp 548 89
imp 326 549
imp 533 550
all 551
all 552
* 260 5
s 554
= 420 555
imp 556 89
all 557
imp 558 89
* 1 555
+ 560 112
= 17 561
imp 562 89
all 563
imp 564 89
imp 565 89
imp 559 566
imp 567 89
imp 568 89
imp 553 569
imp 570 89
imp 571 89
imp 391 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
* 1 112
= 5 581
imp 582 89
imp 580 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 529 588
all 589
all 590
all 591
= 169 396
imp 593 89
all 594
imp 595 89
imp 596 498
all 597
all 598
s 265
= 420 600
imp 601 89
all 602
imp 603 89
* 1 600
+ 605 112
= 17 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 604 611
imp 612 89
imp 613 89
imp 599 614
imp 615 89
imp 616 89
imp 391 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 224
all 626
all 627
imp 224 628
all 629
= 259 0
imp 631 89
= 127 0
imp 633 89
= 112 0
imp 635 89
v n11
= 169 637
imp 638 89
all 639
imp 640 89
v n10
* 5 642
s 643
+ 644 1
= 645 402
imp 646 89
all 647
imp 648 89
+ 407 643
= 127 650
imp 651 89
all 652
imp 653 89
imp 654 89
imp 649 655
imp 656 89
imp 326 657
imp 641 658
all 659
all 660
+ 260 1
v n9
s 663
* 664 5
s 665
= 662 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 259
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
imp 679 89
imp 661 680
imp 681 89
imp 682 89
imp 391 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 688 89
all 689
imp 690 89
* 5 663
s 692
+ 693 1
= 694 402
imp 695 89
all 696
imp 697 89
+ 407 692
= 127 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 698 704
imp 705 89
imp 326 706
imp 641 707
all 708
all 709
= 258 666
imp 711 89
all 712
imp 713 89
+ 671 127
= 17 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 714 720
imp 721 89
imp 722 89
imp 710 723
imp 724 89
imp 725 89
imp 391 726
imp 727 89
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 641 550
all 735
all 736
= 420 666
imp 738 89
all 739
imp 740 89
+ 671 112
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
imp 749 89
imp 737 750
imp 751 89
imp 752 89
imp 391 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 233 89
imp 761 762
imp 734 763
imp 691 764
imp 636 765
imp 634 766
imp 632 767
all 768
all 769
all 770
all 771
all 772
all 773
v n12
= 775 0
imp 776 89
= 637 0
imp 778 89
= 642 0
imp 780 89
v n18
= 169 782
imp 783 89
all 784
imp 785 89
v n17
* 5 787
s 788
+ 789 1
= 790 402
imp 791 89
all 792
imp 793 89
+ 407 788
= 127 795
imp 796 89
all 797
imp 798 89
imp 799 89
imp 794 800
imp 801 89
imp 326 802
imp 786 803
all 804
all 805
s 775
+ 807 1
v n16
s 809
* 810 5
s 811
= 808 812
imp 813 89
all 814
imp 815 89
* 1 812
+ 817 775
= 17 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 816 823
imp 824 89
imp 825 89
imp 806 826
imp 827 89
imp 828 89
imp 391 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
* 5 809
s 838
+ 839 1
= 840 402
imp 841 89
all 842
imp 843 89
+ 407 838
= 127 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 844 850
imp 851 89
imp 326 852
imp 786 853
all 854
all 855
s 637
+ 857 1
= 858 812
imp 859 89
all 860
imp 861 89
+ 817 637
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 862 868
imp 869 89
imp 870 89
imp 856 871
imp 872 89
imp 873 89
imp 391 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
v n15
* 5 883
s 884
+ 885 1
= 886 402
imp 887 89
all 888
imp 889 89
+ 407 884
= 127 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 890 896
imp 897 89
imp 326 898
imp 786 899
all 900
all 901
s 642
+ 903 1
= 904 812
imp 905 89
all 906
imp 907 89
+ 817 642
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
imp 916 89
imp 902 917
imp 918 89
imp 919 89
imp 391 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
= 375 0
v n13
= 396 930
imp 929 931
= 216 375
imp 933 89
all 934
imp 935 89
s 482
+ 937 1
= 938 375
imp 939 89
all 940
imp 941 89
* 375 1
+ 943 482
v n14
= 944 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 942 950
imp 951 89
imp 936 952
imp 953 89
imp 932 954
imp 955 89
+ 259 127
= 957 663
* 259 127
= 959 0
= 396 0
imp 961 633
imp 962 89
imp 960 963
imp 964 89
imp 965 89
imp 958 966
imp 967 89
+ 112 17
= 969 534
* 112 17
= 971 0
imp 961 241
imp 973 89
imp 972 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
= 8 482
= 59 0
imp 961 191
imp 982 89
imp 981 983
imp 984 89
imp 985 89
imp 980 986
imp 987 89
+ 259 112
+ 989 1
+ 133 5
= 990 991
imp 992 89
imp 988 993
imp 979 994
imp 968 995
imp 956 996
imp 928 997
imp 882 998
imp 837 999
imp 781 1000
imp 779 1001
imp 777 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
imp 774 1016
all 1017
imp 224 197
all 1019
= 7 112
imp 1021 89
all 1022
imp 1023 89
+ 69 1
= 1025 112
imp 1026 89
imp 1024 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 224 1035
all 1036
all 1037
= 1 112
imp 241 1039
= 216 112
imp 1041 89
all 1042
imp 1043 89
* 112 1
+ 1045 5
= 1046 127
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1024 1051
imp 1052 89
imp 1044 1053
imp 1054 89
imp 1040 1055
imp 1056 89
imp 1029 1057
all 1058
all 1059
all 1060
all 1061
= 1 17
imp 236 1063
+ 70 5
= 1065 112
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 253 1070
imp 1071 89
imp 220 1072
imp 1073 89
imp 1064 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
all 1079
all 1080
imp 1016 774
all 1082
* 5 259
s 1084
+ 1085 1
= 1086 402
imp 1087 89
all 1088
imp 1089 89
+ 407 1084
= 127 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1090 1096
imp 1097 89
imp 326 1098
imp 395 1099
all 1100
all 1101
imp 391 89
imp 1102 1103
imp 1104 89
imp 1105 89
imp 391 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
all 1114
= 1045 17
imp 1116 89
all 1117
imp 1118 89
= 1045 69
imp 1120 89
all 1121
imp 1122 89
imp 1119 1123
all 1124
all 1125
all 1126
imp 173 108
all 1128
all 1129
= 25 69
imp 1131 89
all 1132
imp 1133 89
imp 224 1134
all 1135
all 1136
= 8 112
imp 1138 89
all 1139
imp 1140 89
= 59 17
imp 1142 89
all 1143
imp 1144 89
imp 1141 1145
imp 224 1146
all 1147
imp 121 89
imp 1148 1149
imp 1150 89
imp 1151 89
imp 224 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
all 1157
all 1158
* 5 5
* 5 1160
s 1161
= 58 1162
imp 1163 89
all 1164
imp 1165 89
imp 224 1166
all 1167
* 971 59
* 148 70
= 1169 1170
all 1171
all 1172
all 1173
all 1174
= 216 127
imp 1176 89
all 1177
imp 1178 89
= 8 127
imp 1180 89
all 1181
imp 1182 89
= 59 259
imp 1184 89
all 1185
imp 1186 89
imp 1183 1187
imp 224 1188
all 1189
= 25 112
imp 1191 89
all 1192
imp 1193 89
* 168 259
s 1195
* 1196 5
* 280 259
s 1198
* 1199 1
s 1200
= 1197 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 253 1208
imp 1194 1209
imp 1190 1210
imp 1179 1211
all 1212
all 1213
all 1214
all 1215
s 70
* 5 1217
+ 1218 1
* 17 1219
s 1220
s 69
* 1222 1217
= 1221 1223
all 1224
all 1225
all 1226
= 59 112
imp 1228 89
all 1229
imp 1230 89
imp 204 1231
imp 224 1232
all 1233
* 6 127
s 1235
* 1236 1
* 342 17
s 1238
= 1237 1239
imp 1240 89
all 1241
imp 1242 89
imp 1024 1243
all 1244
imp 1245 89
all 1246
imp 1247 89
imp 1234 1248
imp 220 1249
all 1250
all 1251
s 285
+ 971 5
* 1253 1254
+ 17 1255
* 1 1254
+ 1257 17
* 1258 280
+ 1259 5
= 1256 1260
all 1261
all 1262
all 1263
all 1264
* 342 1
= 1266 5
imp 1267 89
all 1268
imp 1269 89
+ 259 5
= 1271 348
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 346 1276
imp 1277 89
imp 1270 1278
imp 355 1279
all 1280
all 1281
all 1282
all 1283
all 1284
= 59 127
imp 1286 89
all 1287
imp 1288 89
imp 1141 1289
imp 224 1290
all 1291
= 5 348
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 346 1297
imp 1298 89
= 169 259
imp 1300 89
all 1301
imp 1302 89
* 168 396
s 1304
= 7 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 5
= 482 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
= 112 1311
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1309 1323
imp 1324 89
imp 1318 1325
imp 1303 1326
all 1327
all 1328
imp 1329 89
imp 1299 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1141 1335
imp 1292 1336
imp 1044 1337
all 1338
all 1339
all 1340
all 1341
imp 326 1183
all 1343
all 1344
all 1345
all 1346
= 128 5
imp 1348 89
all 1349
imp 1350 89
* 168 127
s 1352
= 7 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 5
= 112 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1318 1366
imp 1303 1367
all 1368
all 1369
imp 1370 89
all 1371
imp 1372 89
imp 1351 1373
imp 1148 1374
imp 224 1375
all 1376
all 1377
all 1378
all 1379
* 168 482
s 1381
= 7 1382
imp 1383 89
all 1384
imp 1385 89
* 1 1382
+ 1387 5
= 534 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1386 1393
imp 1394 89
imp 1395 326
imp 596 1396
all 1397
all 1398
imp 1399 89
imp 613 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
all 1408
all 1409
all 1410
all 1411
* 168 534
s 1413
= 7 1414
imp 1415 89
all 1416
imp 1417 89
* 1 1414
+ 1419 5
= 663 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1418 1425
imp 1426 89
imp 1427 1318
imp 1303 1428
all 1429
all 1430
= 169 112
imp 1432 89
all 1433
imp 1434 89
= 259 1359
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1357 1440
imp 1441 89
imp 1442 1318
imp 1435 1443
imp 1431 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1451
* 112 259
s 1453
+ 1454 1
= 1455 504
imp 1456 89
all 1457
imp 1458 89
+ 509 1453
= 17 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1459 1465
imp 1466 89
imp 1467 89
imp 501 1468
imp 1469 89
imp 1470 89
imp 391 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 625 1479
all 1480
all 1481
all 1482
imp 533 707
all 1484
all 1485
= 258 555
imp 1487 89
all 1488
imp 1489 89
+ 560 127
= 17 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 1498 89
imp 1486 1499
imp 1500 89
imp 1501 89
imp 391 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
* 663 534
* 5 1511
s 1512
+ 1513 1
= 1514 402
imp 1515 89
all 1516
imp 1517 89
+ 407 1512
= 127 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 326 1526
imp 533 1527
all 1528
all 1529
* 127 112
s 1531
+ 1532 1
= 1533 555
imp 1534 89
all 1535
imp 1536 89
+ 560 1531
= 17 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1537 1543
imp 1544 89
imp 1545 89
imp 1530 1546
imp 1547 89
imp 1548 89
imp 391 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 580 1557
imp 1510 1558
all 1559
all 1560
all 1561
all 1562
all 1563
= 18 112
imp 633 236
imp 1566 89
imp 234 1567
imp 1568 89
imp 1569 89
imp 1565 1570
imp 1571 89
= 77 1045
* 70 59
= 1574 0
imp 633 981
imp 1576 89
imp 1575 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
imp 1572 1582
all 1583
all 1584
all 1585
all 1586
all 1587
= 782 0
imp 1589 89
= 787 0
imp 1591 89
= 809 0
imp 1593 89
= 883 0
imp 1595 89
= 945 0
imp 1597 89
= 930 0
imp 1599 89
v n24
= 169 1601
imp 1602 89
all 1603
imp 1604 89
v n23
* 5 1606
s 1607
+ 1608 1
= 1609 402
imp 1610 89
all 1611
imp 1612 89
+ 407 1607
= 127 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1613 1619
imp 1620 89
imp 326 1621
imp 1605 1622
all 1623
all 1624
s 883
+ 1626 1
v n22
s 1628
* 1629 5
s 1630
= 1627 1631
imp 1632 89
all 1633
imp 1634 89
* 1 1631
+ 1636 883
= 17 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1635 1642
imp 1643 89
imp 1644 89
imp 1625 1645
imp 1646 89
imp 1647 89
imp 391 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
* 5 1628
s 1657
+ 1658 1
= 1659 402
imp 1660 89
all 1661
imp 1662 89
+ 407 1657
= 127 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1663 1669
imp 1670 89
imp 326 1671
imp 1605 1672
all 1673
all 1674
s 945
+ 1676 1
= 1677 1631
imp 1678 89
all 1679
imp 1680 89
+ 1636 945
= 17 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1681 1687
imp 1688 89
imp 1689 89
imp 1675 1690
imp 1691 89
imp 1692 89
imp 391 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
v n21
* 5 1702
s 1703
+ 1704 1
= 1705 402
imp 1706 89
all 1707
imp 1708 89
+ 407 1703
= 127 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 326 1717
imp 1605 1718
all 1719
all 1720
s 930
+ 1722 1
= 1723 1631
imp 1724 89
all 1725
imp 1726 89
+ 1636 930
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1721 1736
imp 1737 89
imp 1738 89
imp 391 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
v n20
* 5 1748
s 1749
+ 1750 1
= 1751 402
imp 1752 89
all 1753
imp 1754 89
+ 407 1749
= 127 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 326 1763
imp 1605 1764
all 1765
all 1766
= 808 1631
imp 1768 89
all 1769
imp 1770 89
+ 1636 775
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 1779 89
imp 1767 1780
imp 1781 89
imp 1782 89
imp 391 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
v n19
* 5 1792
s 1793
+ 1794 1
= 1795 402
imp 1796 89
all 1797
imp 1798 89
+ 407 1793
= 127 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1799 1805
imp 1806 89
imp 326 1807
imp 1605 1808
all 1809
all 1810
= 858 1631
imp 1812 89
all 1813
imp 1814 89
+ 1636 637
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1815 1821
imp 1822 89
imp 1823 89
imp 1811 1824
imp 1825 89
imp 1826 89
imp 391 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
* 5 782
s 1836
+ 1837 1
= 1838 402
imp 1839 89
all 1840
imp 1841 89
+ 407 1836
= 127 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
imp 326 1850
imp 1605 1851
all 1852
all 1853
= 904 1631
imp 1855 89
all 1856
imp 1857 89
+ 1636 642
= 17 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1858 1864
imp 1865 89
imp 1866 89
imp 1854 1867
imp 1868 89
imp 1869 89
imp 391 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
= 396 1792
imp 929 1879
= 944 1748
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 942 1885
imp 1886 89
imp 936 1887
imp 1888 89
imp 1880 1889
imp 1890 89
= 957 775
imp 1892 966
imp 1893 89
= 969 637
imp 1895 977
imp 1896 89
= 8 642
imp 1898 986
imp 1899 89
* 534 482
* 259 1901
* 663 482
* 112 1903
+ 1902 1904
* 1 1511
+ 1905 1906
* 127 1901
* 17 1903
+ 1908 1909
+ 1910 1512
= 1907 1911
imp 1912 89
imp 1900 1913
imp 1897 1914
imp 1894 1915
imp 1891 1916
imp 1878 1917
imp 1835 1918
imp 1791 1919
imp 1747 1920
imp 1701 1921
imp 1656 1922
imp 1600 1923
imp 1598 1924
imp 1596 1925
imp 1594 1926
imp 1592 1927
imp 1590 1928
all 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
all 1936
all 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
all 1945
all 1946
all 1947
imp 1016 1948
all 1949
* 5 51
s 1951
+ 1952 1
= 1953 402
imp 1954 89
all 1955
imp 1956 89
+ 407 1951
= 127 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 326 1965
imp 1303 1966
all 1967
all 1968
* 280 5
s 1970
= 376 1971
imp 1972 89
all 1973
imp 1974 89
* 1 1971
+ 1976 51
= 17 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1975 1982
imp 1983 89
imp 1984 89
imp 1969 1985
imp 1986 89
imp 1987 89
imp 391 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
all 1996
imp 1948 774
all 1998
imp 774 1948
imp 1998 89
imp 2000 2001
imp 2002 89
imp 1082 89
imp 1017 2004
imp 2005 89
hyp
spec 1017 1 2007
mp 774 2008 2007
intro 2009
mp 1017 2007 2010
spec 1082 1 2007
mp 1016 2012 2007
intro 2013
mp 1082 2011 2014
intro 2015
mp 2006 2007 2016
spec 1949 1 2007
mp 1016 2018 2009
intro 2019
mp 2000 2007 2020
spec 1998 1 2007
mp 1948 2022 2007
intro 2023
mp 1998 2021 2024
intro 2025
mp 2003 2017 2026
intro 2027
gen 2028
intro 2029
= 1 482
imp 929 2031
= 7 375
imp 2033 89
all 2034
imp 2035 89
+ 943 5
= 2037 534
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2036 2042
imp 2043 89
imp 936 2044
imp 2045 89
imp 2032 2046
imp 2047 89
imp 2048 89
all 2049
= 1 534
imp 236 2051
= 1065 663
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 253 2057
imp 2058 89
imp 220 2059
imp 2060 89
imp 2052 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
spec 1080 396 2007
spec 2066 375 2067
* 51 51
* 112 2069
* 17 2069
+ 2070 2071
* 0 2069
+ 2072 2073
+ 2073 2073
* 5 2069
+ 2075 2076
= 2074 2077
+ 5 0
= 2079 5
* 5 0
= 2081 0
= 0 0
imp 191 2083
imp 2084 89
imp 2082 2085
imp 2086 89
imp 2087 89
imp 2080 2088
imp 2089 89
+ 17 0
= 2091 17
* 17 0
= 2093 0
imp 2094 2085
imp 2095 89
imp 2096 89
imp 2092 2097
imp 2098 89
+ 112 0
= 2100 112
* 112 0
= 2102 0
imp 2103 2085
imp 2104 89
imp 2105 89
imp 2101 2106
imp 2107 89
= 169 775
imp 2109 89
all 2110
imp 2111 89
imp 2112 1966
all 2113
all 2114
* 903 5
s 2116
= 376 2117
imp 2118 89
all 2119
imp 2120 89
* 1 2117
+ 2122 51
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2121 2128
imp 2129 89
imp 2130 89
imp 2115 2131
imp 2132 89
imp 2133 89
imp 391 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2112 707
all 2143
all 2144
= 258 2117
imp 2146 89
all 2147
imp 2148 89
+ 2122 127
= 17 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2149 2155
imp 2156 89
imp 2157 89
imp 2145 2158
imp 2159 89
imp 2160 89
imp 391 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2112 658
all 2170
all 2171
= 662 2117
imp 2173 89
all 2174
imp 2175 89
+ 2122 259
= 17 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2176 2182
imp 2183 89
imp 2184 89
imp 2172 2185
imp 2186 89
imp 2187 89
imp 391 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
* 5 637
s 2197
+ 2198 1
= 2199 402
imp 2200 89
all 2201
imp 2202 89
+ 407 2197
= 127 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2203 2209
imp 2210 89
imp 326 2211
imp 2112 2212
all 2213
all 2214
+ 477 1
= 2216 2117
imp 2217 89
all 2218
imp 2219 89
+ 2122 396
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
imp 2215 2229
imp 2230 89
imp 2231 89
imp 391 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
= 51 0
imp 2241 89
imp 961 89
= 482 0
imp 2244 89
= 169 930
imp 2246 89
all 2247
imp 2248 89
* 5 775
s 2250
+ 2251 1
= 2252 402
imp 2253 89
all 2254
imp 2255 89
+ 407 2250
= 127 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 326 2264
imp 2249 2265
all 2266
all 2267
* 857 5
s 2269
= 938 2270
imp 2271 89
all 2272
imp 2273 89
* 1 2270
+ 2275 482
= 17 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2274 2281
imp 2282 89
imp 2283 89
imp 2268 2284
imp 2285 89
imp 2286 89
imp 391 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2249 2212
all 2296
all 2297
= 2216 2270
imp 2299 89
all 2300
imp 2301 89
+ 2275 396
= 17 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
imp 2310 89
imp 2298 2311
imp 2312 89
imp 2313 89
imp 391 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2249 658
all 2323
all 2324
= 662 2270
imp 2326 89
all 2327
imp 2328 89
+ 2275 259
= 17 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2329 2335
imp 2336 89
imp 2337 89
imp 2325 2338
imp 2339 89
imp 2340 89
imp 391 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2249 1966
all 2350
all 2351
= 376 2270
imp 2353 89
all 2354
imp 2355 89
+ 2275 51
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
imp 2364 89
imp 2352 2365
imp 2366 89
imp 2367 89
imp 391 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
= 5 534
imp 929 2377
= 169 375
imp 2379 89
all 2380
imp 2381 89
+ 943 17
= 2383 663
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2382 2388
imp 2389 89
imp 936 2390
imp 2391 89
imp 2378 2392
imp 2393 89
+ 127 0
= 2395 127
* 127 0
= 2397 0
imp 236 2083
imp 2399 89
imp 2398 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2103 2400
imp 2406 89
imp 2407 89
imp 2101 2408
imp 2409 89
= 25 17
= 70 0
imp 236 191
imp 2413 89
imp 2412 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
* 127 2069
+ 2420 2070
* 1 2069
+ 2421 2422
+ 2075 2071
= 2423 2424
imp 2425 89
imp 2419 2426
imp 2410 2427
imp 2405 2428
imp 2394 2429
imp 2376 2430
imp 2376 2431
imp 2376 2432
imp 2349 2433
imp 2322 2434
imp 2295 2435
imp 2242 2436
imp 2242 2437
imp 2242 2438
imp 632 2439
imp 2243 2440
imp 2245 2441
= 534 0
imp 2443 89
= 169 945
imp 2445 89
all 2446
imp 2447 89
* 5 930
s 2449
+ 2450 1
= 2451 402
imp 2452 89
all 2453
imp 2454 89
+ 407 2449
= 127 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 326 2463
imp 2448 2464
all 2465
all 2466
s 534
+ 2468 1
* 807 5
s 2470
= 2469 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 534
= 17 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
imp 2484 89
imp 2467 2485
imp 2486 89
imp 2487 89
imp 391 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2448 2265
all 2497
all 2498
= 938 2471
imp 2500 89
all 2501
imp 2502 89
+ 2476 482
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 2511 89
imp 2499 2512
imp 2513 89
imp 2514 89
imp 391 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2448 2212
all 2524
all 2525
= 2216 2471
imp 2527 89
all 2528
imp 2529 89
+ 2476 396
= 17 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2530 2536
imp 2537 89
imp 2538 89
imp 2526 2539
imp 2540 89
imp 2541 89
imp 391 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2448 1966
all 2551
all 2552
= 376 2471
imp 2554 89
all 2555
imp 2556 89
+ 2476 51
= 17 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2557 2563
imp 2564 89
imp 2565 89
imp 2553 2566
imp 2567 89
imp 2568 89
imp 391 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
= 17 663
imp 929 2578
= 420 375
imp 2580 89
all 2581
imp 2582 89
+ 943 112
= 2584 642
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 936 2591
imp 2592 89
imp 2579 2593
imp 2594 89
+ 259 0
= 2596 259
* 259 0
= 2598 0
imp 241 2083
imp 2600 89
imp 2599 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
imp 2398 2601
imp 2607 89
imp 2608 89
imp 2396 2609
imp 2610 89
imp 241 191
imp 2612 89
imp 981 2613
imp 2614 89
imp 2615 89
imp 1138 2616
imp 2617 89
* 259 2069
+ 2619 2420
+ 2620 2422
= 2621 2077
imp 2622 89
imp 2618 2623
imp 2611 2624
imp 2606 2625
imp 2595 2626
imp 2577 2627
imp 2577 2628
imp 2577 2629
imp 2550 2630
imp 2523 2631
imp 2496 2632
imp 2242 2633
imp 2242 2634
imp 2242 2635
imp 2243 2636
imp 2245 2637
imp 2444 2638
all 2639
= 663 0
imp 2641 89
= 169 883
imp 2643 89
all 2644
imp 2645 89
* 5 945
s 2647
+ 2648 1
= 2649 402
imp 2650 89
all 2651
imp 2652 89
+ 407 2647
= 127 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 326 2661
imp 2646 2662
all 2663
all 2664
+ 664 1
* 1722 5
s 2667
= 2666 2668
imp 2669 89
all 2670
imp 2671 89
* 1 2668
+ 2673 663
= 17 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2672 2679
imp 2680 89
imp 2681 89
imp 2665 2682
imp 2683 89
imp 2684 89
imp 391 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2646 2464
all 2694
all 2695
= 2469 2668
imp 2697 89
all 2698
imp 2699 89
+ 2673 534
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 2708 89
imp 2696 2709
imp 2710 89
imp 2711 89
imp 391 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2646 2265
all 2721
all 2722
= 938 2668
imp 2724 89
all 2725
imp 2726 89
+ 2673 482
= 17 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2727 2733
imp 2734 89
imp 2735 89
imp 2723 2736
imp 2737 89
imp 2738 89
imp 391 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2646 1966
all 2748
all 2749
= 376 2668
imp 2751 89
all 2752
imp 2753 89
+ 2673 51
= 17 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2754 2760
imp 2761 89
imp 2762 89
imp 2750 2763
imp 2764 89
imp 2765 89
imp 391 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
= 112 642
imp 929 2775
= 258 375
imp 2777 89
all 2778
imp 2779 89
+ 943 127
= 2781 637
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
imp 936 2788
imp 2789 89
imp 2776 2790
imp 2791 89
+ 396 0
= 2793 396
* 396 0
= 2795 0
imp 635 2083
imp 2797 89
imp 2796 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
+ 259 17
= 2804 259
* 259 17
= 2806 0
imp 635 241
imp 2808 89
imp 2807 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
imp 635 191
imp 2815 89
imp 981 2816
imp 2817 89
imp 2818 89
imp 1180 2819
imp 2820 89
* 396 2069
+ 2822 2619
+ 2823 2422
+ 2073 2071
+ 2825 2076
= 2824 2826
imp 2827 89
imp 2821 2828
imp 2814 2829
imp 2803 2830
imp 2792 2831
imp 2774 2832
imp 2774 2833
imp 2774 2834
imp 2747 2835
imp 2720 2836
imp 2693 2837
imp 2242 2838
imp 2242 2839
imp 2242 2840
imp 2245 2841
imp 2444 2842
imp 2642 2843
all 2844
all 2845
= 169 809
imp 2847 89
all 2848
imp 2849 89
imp 2850 899
all 2851
all 2852
* 1676 5
s 2854
= 904 2855
imp 2856 89
all 2857
imp 2858 89
* 1 2855
+ 2860 642
= 17 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2859 2866
imp 2867 89
imp 2868 89
imp 2853 2869
imp 2870 89
imp 2871 89
imp 391 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2850 2662
all 2881
all 2882
= 2666 2855
imp 2884 89
all 2885
imp 2886 89
+ 2860 663
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2887 2893
imp 2894 89
imp 2895 89
imp 2883 2896
imp 2897 89
imp 2898 89
imp 391 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2850 2464
all 2908
all 2909
= 2469 2855
imp 2911 89
all 2912
imp 2913 89
+ 2860 534
= 17 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2914 2920
imp 2921 89
imp 2922 89
imp 2910 2923
imp 2924 89
imp 2925 89
imp 391 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2850 1966
all 2935
all 2936
= 376 2855
imp 2938 89
all 2939
imp 2940 89
+ 2860 51
= 17 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2941 2947
imp 2948 89
imp 2949 89
imp 2937 2950
imp 2951 89
imp 2952 89
imp 391 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
= 127 637
imp 929 2962
= 662 375
imp 2964 89
all 2965
imp 2966 89
+ 943 259
= 2968 775
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2967 2973
imp 2974 89
imp 936 2975
imp 2976 89
imp 2963 2977
imp 2978 89
+ 482 0
= 2980 482
* 482 0
= 2982 0
imp 633 2083
imp 2984 89
imp 2983 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
= 969 396
imp 633 241
imp 2992 89
imp 972 2993
imp 2994 89
imp 2995 89
imp 2991 2996
imp 2997 89
= 8 259
imp 633 191
imp 3000 89
imp 981 3001
imp 3002 89
imp 3003 89
imp 2999 3004
imp 3005 89
* 482 2069
+ 3007 2070
+ 3008 2422
= 3009 2826
imp 3010 89
imp 3006 3011
imp 2998 3012
imp 2990 3013
imp 2979 3014
imp 2961 3015
imp 2961 3016
imp 2961 3017
imp 2934 3018
imp 2907 3019
imp 2880 3020
imp 2242 3021
imp 2242 3022
imp 2242 3023
imp 2444 3024
imp 2642 3025
imp 781 3026
all 3027
all 3028
all 3029
= 169 787
imp 3031 89
all 3032
imp 3033 89
imp 3034 853
all 3035
all 3036
* 1626 5
s 3038
= 858 3039
imp 3040 89
all 3041
imp 3042 89
* 1 3039
+ 3044 637
= 17 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
imp 3052 89
imp 3037 3053
imp 3054 89
imp 3055 89
imp 391 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3034 899
all 3065
all 3066
= 904 3039
imp 3068 89
all 3069
imp 3070 89
+ 3044 642
= 17 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
imp 3079 89
imp 3067 3080
imp 3081 89
imp 3082 89
imp 391 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3034 2662
all 3092
all 3093
= 2666 3039
imp 3095 89
all 3096
imp 3097 89
+ 3044 663
= 17 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3098 3104
imp 3105 89
imp 3106 89
imp 3094 3107
imp 3108 89
imp 3109 89
imp 391 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3034 1966
all 3119
all 3120
= 376 3039
imp 3122 89
all 3123
imp 3124 89
+ 3044 51
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3125 3131
imp 3132 89
imp 3133 89
imp 3121 3134
imp 3135 89
imp 3136 89
imp 391 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
= 259 775
imp 929 3146
= 2216 375
imp 3148 89
all 3149
imp 3150 89
+ 943 396
= 3152 930
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 936 3159
imp 3160 89
imp 3147 3161
imp 3162 89
+ 534 127
= 3164 534
* 534 127
= 3166 0
imp 631 633
imp 3168 89
imp 3167 3169
imp 3170 89
imp 3171 89
imp 3165 3172
imp 3173 89
= 969 482
imp 631 241
imp 3176 89
imp 972 3177
imp 3178 89
imp 3179 89
imp 3175 3180
imp 3181 89
= 8 396
imp 631 191
imp 3184 89
imp 981 3185
imp 3186 89
imp 3187 89
imp 3183 3188
imp 3189 89
* 534 2069
+ 3191 2070
+ 3192 2422
+ 2420 2071
+ 3194 2076
= 3193 3195
imp 3196 89
imp 3190 3197
imp 3182 3198
imp 3174 3199
imp 3163 3200
imp 3145 3201
imp 3145 3202
imp 3145 3203
imp 3118 3204
imp 3091 3205
imp 3064 3206
imp 2242 3207
imp 2242 3208
imp 2242 3209
imp 2642 3210
imp 781 3211
imp 779 3212
all 3213
all 3214
all 3215
all 3216
imp 786 1966
all 3218
all 3219
= 376 812
imp 3221 89
all 3222
imp 3223 89
+ 817 51
= 17 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3224 3230
imp 3231 89
imp 3232 89
imp 3220 3233
imp 3234 89
imp 3235 89
imp 391 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
+ 2619 2070
+ 3245 2422
= 3246 3195
imp 3247 89
imp 988 3248
imp 979 3249
imp 968 3250
imp 956 3251
imp 3244 3252
imp 3244 3253
imp 3244 3254
imp 928 3255
imp 882 3256
imp 837 3257
imp 2242 3258
imp 2242 3259
imp 2242 3260
imp 781 3261
imp 779 3262
imp 777 3263
all 3264
all 3265
all 3266
all 3267
all 3268
= 169 1792
imp 3270 89
all 3271
imp 3272 89
imp 3273 1851
all 3274
all 3275
s 787
* 3277 5
s 3278
= 1723 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 930
= 17 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 3292 89
imp 3276 3293
imp 3294 89
imp 3295 89
imp 391 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3273 803
all 3305
all 3306
= 808 3279
imp 3308 89
all 3309
imp 3310 89
+ 3284 775
= 17 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3311 3317
imp 3318 89
imp 3319 89
imp 3307 3320
imp 3321 89
imp 3322 89
imp 391 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3273 853
all 3332
all 3333
= 858 3279
imp 3335 89
all 3336
imp 3337 89
+ 3284 637
= 17 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3338 3344
imp 3345 89
imp 3346 89
imp 3334 3347
imp 3348 89
imp 3349 89
imp 391 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3273 1966
all 3359
all 3360
= 376 3279
imp 3362 89
all 3363
imp 3364 89
+ 3284 51
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 89
imp 3361 3374
imp 3375 89
imp 3376 89
imp 391 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
= 396 945
imp 929 3386
= 944 883
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 942 3392
imp 3393 89
imp 936 3394
imp 3395 89
imp 3387 3396
imp 3397 89
= 957 642
imp 3399 966
imp 3400 89
= 969 663
imp 3402 977
imp 3403 89
= 8 534
imp 3405 986
imp 3406 89
imp 3407 3248
imp 3404 3408
imp 3401 3409
imp 3398 3410
imp 3385 3411
imp 3385 3412
imp 3385 3413
imp 3358 3414
imp 3331 3415
imp 3304 3416
imp 2242 3417
imp 2242 3418
imp 2242 3419
imp 779 3420
imp 777 3421
imp 1600 3422
all 3423
all 3424
all 3425
all 3426
all 3427
all 3428
= 169 1748
imp 3430 89
all 3431
imp 3432 89
imp 3433 1808
all 3434
all 3435
s 782
* 3437 5
s 3438
= 1677 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 945
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
imp 3452 89
imp 3436 3453
imp 3454 89
imp 3455 89
imp 391 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3433 1851
all 3465
all 3466
= 1723 3439
imp 3468 89
all 3469
imp 3470 89
+ 3444 930
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 89
imp 3467 3480
imp 3481 89
imp 3482 89
imp 391 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3433 803
all 3492
all 3493
= 808 3439
imp 3495 89
all 3496
imp 3497 89
+ 3444 775
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3498 3504
imp 3505 89
imp 3506 89
imp 3494 3507
imp 3508 89
imp 3509 89
imp 391 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3433 1966
all 3519
all 3520
= 376 3439
imp 3522 89
all 3523
imp 3524 89
+ 3444 51
= 17 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
imp 3533 89
imp 3521 3534
imp 3535 89
imp 3536 89
imp 391 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
= 904 3439
imp 3546 89
all 3547
imp 3548 89
+ 3444 642
= 17 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3549 3555
imp 3556 89
imp 3557 89
imp 3521 3558
imp 3559 89
imp 3560 89
imp 391 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
= 396 883
imp 929 3570
= 944 809
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 942 3576
imp 3577 89
imp 936 3578
imp 3579 89
imp 3571 3580
imp 3581 89
= 957 637
imp 3583 966
imp 3584 89
= 969 642
imp 3586 977
imp 3587 89
= 8 663
imp 3589 986
imp 3590 89
* 51 482
* 259 3592
* 112 3592
+ 3593 3594
+ 3595 2422
* 127 3592
* 17 3592
+ 3597 3598
+ 3599 2076
= 3596 3600
imp 3601 89
imp 3591 3602
imp 3588 3603
imp 3585 3604
imp 3582 3605
imp 3569 3606
imp 3545 3607
imp 3545 3608
imp 3518 3609
imp 3491 3610
imp 3464 3611
imp 2242 3612
imp 2242 3613
imp 2242 3614
imp 777 3615
imp 1600 3616
imp 1598 3617
all 3618
all 3619
all 3620
all 3621
all 3622
all 3623
all 3624
= 169 1702
imp 3626 89
all 3627
imp 3628 89
imp 3629 1764
all 3630
all 3631
s 1792
* 3633 5
s 3634
= 1627 3635
imp 3636 89
all 3637
imp 3638 89
* 1 3635
+ 3640 883
= 17 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3639 3646
imp 3647 89
imp 3648 89
imp 3632 3649
imp 3650 89
imp 3651 89
imp 391 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3629 1808
all 3661
all 3662
= 1677 3635
imp 3664 89
all 3665
imp 3666 89
+ 3640 945
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 3675 89
imp 3663 3676
imp 3677 89
imp 3678 89
imp 391 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3629 1851
all 3688
all 3689
= 1723 3635
imp 3691 89
all 3692
imp 3693 89
+ 3640 930
= 17 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3694 3700
imp 3701 89
imp 3702 89
imp 3690 3703
imp 3704 89
imp 3705 89
imp 391 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3629 1966
all 3715
all 3716
= 376 3635
imp 3718 89
all 3719
imp 3720 89
+ 3640 51
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
imp 3729 89
imp 3717 3730
imp 3731 89
imp 3732 89
imp 391 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
= 858 3635
imp 3742 89
all 3743
imp 3744 89
+ 3640 637
= 17 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3745 3751
imp 3752 89
imp 3753 89
imp 3717 3754
imp 3755 89
imp 3756 89
imp 391 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
= 904 3635
imp 3766 89
all 3767
imp 3768 89
+ 3640 642
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 3777 89
imp 3717 3778
imp 3779 89
imp 3780 89
imp 391 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
= 396 809
imp 929 3790
= 944 787
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 942 3796
imp 3797 89
imp 936 3798
imp 3799 89
imp 3791 3800
imp 3801 89
+ 1902 3594
* 51 534
* 1 3804
+ 3803 3805
+ 1908 3598
* 5 3804
+ 3807 3808
= 3806 3809
imp 3810 89
imp 1900 3811
imp 1897 3812
imp 1894 3813
imp 3802 3814
imp 3789 3815
imp 3765 3816
imp 3741 3817
imp 3714 3818
imp 3687 3819
imp 3660 3820
imp 2242 3821
imp 2242 3822
imp 2242 3823
imp 1600 3824
imp 1598 3825
imp 1596 3826
all 3827
all 3828
all 3829
all 3830
all 3831
all 3832
all 3833
all 3834
= 169 1628
imp 3836 89
all 3837
imp 3838 89
imp 3839 1718
all 3840
all 3841
+ 810 1
s 1748
* 3844 5
s 3845
= 3843 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 809
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
imp 3859 89
imp 3842 3860
imp 3861 89
imp 3862 89
imp 391 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3839 1764
all 3872
all 3873
= 1627 3846
imp 3875 89
all 3876
imp 3877 89
+ 3851 883
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3878 3884
imp 3885 89
imp 3886 89
imp 3874 3887
imp 3888 89
imp 3889 89
imp 391 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3839 1808
all 3899
all 3900
= 1677 3846
imp 3902 89
all 3903
imp 3904 89
+ 3851 945
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3913 89
imp 3901 3914
imp 3915 89
imp 3916 89
imp 391 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3839 1966
all 3926
all 3927
= 808 3846
imp 3929 89
all 3930
imp 3931 89
+ 3851 775
= 17 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3932 3938
imp 3939 89
imp 3940 89
imp 3928 3941
imp 3942 89
imp 3943 89
imp 391 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
= 858 3846
imp 3953 89
all 3954
imp 3955 89
+ 3851 637
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
imp 3964 89
imp 3928 3965
imp 3966 89
imp 3967 89
imp 391 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
= 904 3846
imp 3977 89
all 3978
imp 3979 89
+ 3851 642
= 17 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 89
imp 3928 3989
imp 3990 89
imp 3991 89
imp 391 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
= 396 787
imp 929 4001
= 944 782
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 942 4007
imp 4008 89
imp 936 4009
imp 4010 89
imp 4002 4011
imp 4012 89
= 957 930
imp 4014 966
imp 4015 89
= 969 775
imp 4017 977
imp 4018 89
= 8 637
imp 4020 986
imp 4021 89
imp 4022 1913
imp 4019 4023
imp 4016 4024
imp 4013 4025
imp 4000 4026
imp 3976 4027
imp 3952 4028
imp 3925 4029
imp 3898 4030
imp 3871 4031
imp 2242 4032
imp 2242 4033
imp 2242 4034
imp 1598 4035
imp 1596 4036
imp 1594 4037
all 4038
all 4039
all 4040
all 4041
all 4042
all 4043
all 4044
all 4045
all 4046
= 169 1606
imp 4048 89
all 4049
imp 4050 89
imp 4051 1672
all 4052
all 4053
+ 3277 1
s 1702
* 4056 5
s 4057
= 4055 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 787
= 17 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
imp 4071 89
imp 4054 4072
imp 4073 89
imp 4074 89
imp 391 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4051 1718
all 4084
all 4085
= 3843 4058
imp 4087 89
all 4088
imp 4089 89
+ 4063 809
= 17 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 89
imp 4086 4099
imp 4100 89
imp 4101 89
imp 391 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4051 1764
all 4111
all 4112
= 1723 4058
imp 4114 89
all 4115
imp 4116 89
+ 4063 930
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4117 4123
imp 4124 89
imp 4125 89
imp 4113 4126
imp 4127 89
imp 4128 89
imp 391 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4051 1966
all 4138
all 4139
= 808 4058
imp 4141 89
all 4142
imp 4143 89
+ 4063 775
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4144 4150
imp 4151 89
imp 4152 89
imp 4140 4153
imp 4154 89
imp 4155 89
imp 391 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
= 858 4058
imp 4165 89
all 4166
imp 4167 89
+ 4063 637
= 17 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4176 89
imp 4140 4177
imp 4178 89
imp 4179 89
imp 391 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
= 904 4058
imp 4189 89
all 4190
imp 4191 89
+ 4063 642
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 4200 89
imp 4140 4201
imp 4202 89
imp 4203 89
imp 391 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
= 396 782
imp 929 4213
= 944 1792
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 942 4219
imp 4220 89
imp 936 4221
imp 4222 89
imp 4214 4223
imp 4224 89
= 957 945
imp 4226 966
imp 4227 89
= 969 930
imp 4229 977
imp 4230 89
imp 4231 1914
imp 4228 4232
imp 4225 4233
imp 4212 4234
imp 4188 4235
imp 4164 4236
imp 4137 4237
imp 4110 4238
imp 4083 4239
imp 2242 4240
imp 2242 4241
imp 2242 4242
imp 1596 4243
imp 1594 4244
imp 1592 4245
all 4246
all 4247
all 4248
all 4249
all 4250
all 4251
all 4252
all 4253
all 4254
all 4255
+ 3437 1
= 4257 1631
imp 4258 89
all 4259
imp 4260 89
+ 1636 782
= 17 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
imp 4269 89
imp 1625 4270
imp 4271 89
imp 4272 89
imp 391 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 1605 1966
all 4282
all 4283
imp 4284 1780
imp 4285 89
imp 4286 89
imp 391 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4284 1824
imp 4296 89
imp 4297 89
imp 391 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4284 1867
imp 4307 89
imp 4308 89
imp 391 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
= 957 883
imp 4318 966
imp 4319 89
imp 4320 1915
imp 1891 4321
imp 4317 4322
imp 4306 4323
imp 4295 4324
imp 1747 4325
imp 1701 4326
imp 4281 4327
imp 2242 4328
imp 2242 4329
imp 2242 4330
imp 1594 4331
imp 1592 4332
imp 1590 4333
all 4334
all 4335
all 4336
all 4337
all 4338
all 4339
all 4340
all 4341
all 4342
all 4343
all 4344
= 1792 0
imp 4346 89
v n25
= 169 4348
imp 4349 89
all 4350
imp 4351 89
* 5 1601
s 4353
+ 4354 1
= 4355 402
imp 4356 89
all 4357
imp 4358 89
+ 407 4353
= 127 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4359 4365
imp 4366 89
imp 326 4367
imp 4352 4368
all 4369
all 4370
s 1606
* 4372 5
s 4373
= 1627 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 883
= 17 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
imp 4387 89
imp 4371 4388
imp 4389 89
imp 4390 89
imp 391 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4352 1622
all 4400
all 4401
= 1677 4374
imp 4403 89
all 4404
imp 4405 89
+ 4379 945
= 17 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
imp 4414 89
imp 4402 4415
imp 4416 89
imp 4417 89
imp 391 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4352 1672
all 4427
all 4428
= 1723 4374
imp 4430 89
all 4431
imp 4432 89
+ 4379 930
= 17 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4433 4439
imp 4440 89
imp 4441 89
imp 4429 4442
imp 4443 89
imp 4444 89
imp 391 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4352 1966
all 4454
all 4455
= 808 4374
imp 4457 89
all 4458
imp 4459 89
+ 4379 775
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4460 4466
imp 4467 89
imp 4468 89
imp 4456 4469
imp 4470 89
imp 4471 89
imp 391 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
= 858 4374
imp 4481 89
all 4482
imp 4483 89
+ 4379 637
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 89
imp 4456 4493
imp 4494 89
imp 4495 89
imp 391 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
= 904 4374
imp 4505 89
all 4506
imp 4507 89
+ 4379 642
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 4516 89
imp 4456 4517
imp 4518 89
imp 4519 89
imp 391 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
= 396 1748
imp 929 4529
= 944 1702
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 942 4535
imp 4536 89
imp 936 4537
imp 4538 89
imp 4530 4539
imp 4540 89
imp 4541 1916
imp 4528 4542
imp 4504 4543
imp 4480 4544
imp 4453 4545
imp 4426 4546
imp 4399 4547
imp 2242 4548
imp 2242 4549
imp 2242 4550
imp 1592 4551
imp 1590 4552
imp 4347 4553
all 4554
all 4555
all 4556
all 4557
all 4558
all 4559
all 4560
all 4561
all 4562
all 4563
all 4564
all 4565
= 1748 0
imp 4567 89
v n26
= 169 4569
imp 4570 89
all 4571
imp 4572 89
* 5 4348
s 4574
+ 4575 1
= 4576 402
imp 4577 89
all 4578
imp 4579 89
+ 407 4574
= 127 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4580 4586
imp 4587 89
imp 326 4588
imp 4573 4589
all 4590
all 4591
s 1601
* 4593 5
s 4594
= 1627 4595
imp 4596 89
all 4597
imp 4598 89
* 1 4595
+ 4600 883
= 17 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4599 4606
imp 4607 89
imp 4608 89
imp 4592 4609
imp 4610 89
imp 4611 89
imp 391 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4573 4368
all 4621
all 4622
= 1677 4595
imp 4624 89
all 4625
imp 4626 89
+ 4600 945
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4627 4633
imp 4634 89
imp 4635 89
imp 4623 4636
imp 4637 89
imp 4638 89
imp 391 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4573 1622
all 4648
all 4649
= 1723 4595
imp 4651 89
all 4652
imp 4653 89
+ 4600 930
= 17 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
imp 4662 89
imp 4650 4663
imp 4664 89
imp 4665 89
imp 391 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4573 1966
all 4675
all 4676
= 808 4595
imp 4678 89
all 4679
imp 4680 89
+ 4600 775
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 89
imp 4677 4690
imp 4691 89
imp 4692 89
imp 391 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
= 858 4595
imp 4702 89
all 4703
imp 4704 89
+ 4600 637
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
imp 4713 89
imp 4677 4714
imp 4715 89
imp 4716 89
imp 391 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4573 1851
all 4726
all 4727
= 904 4595
imp 4729 89
all 4730
imp 4731 89
+ 4600 642
= 17 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4740 89
imp 4728 4741
imp 4742 89
imp 4743 89
imp 391 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
= 396 1702
imp 929 4753
= 944 1628
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 942 4759
imp 4760 89
imp 936 4761
imp 4762 89
imp 4754 4763
imp 4764 89
imp 4765 1916
imp 4752 4766
imp 4725 4767
imp 4701 4768
imp 4674 4769
imp 4647 4770
imp 4620 4771
imp 1600 4772
imp 2242 4773
imp 2242 4774
imp 1590 4775
imp 4347 4776
imp 4568 4777
all 4778
all 4779
all 4780
all 4781
all 4782
all 4783
all 4784
all 4785
all 4786
all 4787
all 4788
all 4789
all 4790
= 1702 0
imp 4792 89
v n27
= 169 4794
imp 4795 89
all 4796
imp 4797 89
* 5 4569
s 4799
+ 4800 1
= 4801 402
imp 4802 89
all 4803
imp 4804 89
+ 407 4799
= 127 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4805 4811
imp 4812 89
imp 326 4813
imp 4798 4814
all 4815
all 4816
s 4348
* 4818 5
s 4819
= 1627 4820
imp 4821 89
all 4822
imp 4823 89
* 1 4820
+ 4825 883
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4824 4831
imp 4832 89
imp 4833 89
imp 4817 4834
imp 4835 89
imp 4836 89
imp 391 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4798 4589
all 4846
all 4847
= 1677 4820
imp 4849 89
all 4850
imp 4851 89
+ 4825 945
= 17 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4852 4858
imp 4859 89
imp 4860 89
imp 4848 4861
imp 4862 89
imp 4863 89
imp 391 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4798 4368
all 4873
all 4874
= 1723 4820
imp 4876 89
all 4877
imp 4878 89
+ 4825 930
= 17 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
imp 4887 89
imp 4875 4888
imp 4889 89
imp 4890 89
imp 391 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4798 1966
all 4900
all 4901
= 808 4820
imp 4903 89
all 4904
imp 4905 89
+ 4825 775
= 17 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4906 4912
imp 4913 89
imp 4914 89
imp 4902 4915
imp 4916 89
imp 4917 89
imp 391 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4798 1808
all 4927
all 4928
= 858 4820
imp 4930 89
all 4931
imp 4932 89
+ 4825 637
= 17 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4933 4939
imp 4940 89
imp 4941 89
imp 4929 4942
imp 4943 89
imp 4944 89
imp 391 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4798 1851
all 4954
all 4955
= 904 4820
imp 4957 89
all 4958
imp 4959 89
+ 4825 642
= 17 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4960 4966
imp 4967 89
imp 4968 89
imp 4956 4969
imp 4970 89
imp 4971 89
imp 391 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
= 396 1628
imp 929 4981
= 944 1606
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 942 4987
imp 4988 89
imp 936 4989
imp 4990 89
imp 4982 4991
imp 4992 89
imp 4993 1916
imp 4980 4994
imp 4953 4995
imp 4926 4996
imp 4899 4997
imp 4872 4998
imp 4845 4999
imp 1600 5000
imp 1598 5001
imp 2242 5002
imp 4347 5003
imp 4568 5004
imp 4793 5005
all 5006
all 5007
all 5008
all 5009
all 5010
all 5011
all 5012
all 5013
all 5014
all 5015
all 5016
all 5017
all 5018
all 5019
= 1628 0
imp 5021 89
v n28
= 169 5023
imp 5024 89
all 5025
imp 5026 89
* 5 4794
s 5028
+ 5029 1
= 5030 402
imp 5031 89
all 5032
imp 5033 89
+ 407 5028
= 127 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5034 5040
imp 5041 89
imp 326 5042
imp 5027 5043
all 5044
all 5045
s 4569
* 5047 5
s 5048
= 1627 5049
imp 5050 89
all 5051
imp 5052 89
* 1 5049
+ 5054 883
= 17 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5053 5060
imp 5061 89
imp 5062 89
imp 5046 5063
imp 5064 89
imp 5065 89
imp 391 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5027 4814
all 5075
all 5076
= 1677 5049
imp 5078 89
all 5079
imp 5080 89
+ 5054 945
= 17 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5081 5087
imp 5088 89
imp 5089 89
imp 5077 5090
imp 5091 89
imp 5092 89
imp 391 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5027 4589
all 5102
all 5103
= 1723 5049
imp 5105 89
all 5106
imp 5107 89
+ 5054 930
= 17 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5108 5114
imp 5115 89
imp 5116 89
imp 5104 5117
imp 5118 89
imp 5119 89
imp 391 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5027 1764
all 5129
all 5130
= 808 5049
imp 5132 89
all 5133
imp 5134 89
+ 5054 775
= 17 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5135 5141
imp 5142 89
imp 5143 89
imp 5131 5144
imp 5145 89
imp 5146 89
imp 391 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5027 1808
all 5156
all 5157
= 858 5049
imp 5159 89
all 5160
imp 5161 89
+ 5054 637
= 17 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5162 5168
imp 5169 89
imp 5170 89
imp 5158 5171
imp 5172 89
imp 5173 89
imp 391 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5027 1851
all 5183
all 5184
= 904 5049
imp 5186 89
all 5187
imp 5188 89
+ 5054 642
= 17 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5189 5195
imp 5196 89
imp 5197 89
imp 5185 5198
imp 5199 89
imp 5200 89
imp 391 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
= 396 1606
imp 929 5210
= 944 1601
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 942 5216
imp 5217 89
imp 936 5218
imp 5219 89
imp 5211 5220
imp 5221 89
imp 5222 1916
imp 5209 5223
imp 5182 5224
imp 5155 5225
imp 5128 5226
imp 5101 5227
imp 5074 5228
imp 1600 5229
imp 1598 5230
imp 1596 5231
imp 4568 5232
imp 4793 5233
imp 5022 5234
all 5235
all 5236
all 5237
all 5238
all 5239
all 5240
all 5241
all 5242
all 5243
all 5244
all 5245
all 5246
all 5247
all 5248
all 5249
= 1606 0
imp 5251 89
v n29
= 169 5253
imp 5254 89
all 5255
imp 5256 89
* 5 5023
s 5258
+ 5259 1
= 5260 402
imp 5261 89
all 5262
imp 5263 89
+ 407 5258
= 127 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5264 5270
imp 5271 89
imp 326 5272
imp 5257 5273
all 5274
all 5275
s 4794
* 5277 5
s 5278
= 1627 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 883
= 17 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
imp 5292 89
imp 5276 5293
imp 5294 89
imp 5295 89
imp 391 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5257 5043
all 5305
all 5306
= 1677 5279
imp 5308 89
all 5309
imp 5310 89
+ 5284 945
= 17 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
imp 5319 89
imp 5307 5320
imp 5321 89
imp 5322 89
imp 391 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5257 1718
all 5332
all 5333
= 1723 5279
imp 5335 89
all 5336
imp 5337 89
+ 5284 930
= 17 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5338 5344
imp 5345 89
imp 5346 89
imp 5334 5347
imp 5348 89
imp 5349 89
imp 391 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5257 1764
all 5359
all 5360
= 808 5279
imp 5362 89
all 5363
imp 5364 89
+ 5284 775
= 17 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5365 5371
imp 5372 89
imp 5373 89
imp 5361 5374
imp 5375 89
imp 5376 89
imp 391 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5257 1808
all 5386
all 5387
= 858 5279
imp 5389 89
all 5390
imp 5391 89
+ 5284 637
= 17 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
imp 5400 89
imp 5388 5401
imp 5402 89
imp 5403 89
imp 391 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5257 1851
all 5413
all 5414
= 904 5279
imp 5416 89
all 5417
imp 5418 89
+ 5284 642
= 17 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5419 5425
imp 5426 89
imp 5427 89
imp 5415 5428
imp 5429 89
imp 5430 89
imp 391 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
= 396 1601
imp 929 5440
= 944 4348
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 942 5446
imp 5447 89
imp 936 5448
imp 5449 89
imp 5441 5450
imp 5451 89
imp 5452 1916
imp 5439 5453
imp 5412 5454
imp 5385 5455
imp 5358 5456
imp 5331 5457
imp 5304 5458
imp 1600 5459
imp 1598 5460
imp 1596 5461
imp 1594 5462
imp 5022 5463
imp 5252 5464
all 5465
all 5466
all 5467
all 5468
all 5469
all 5470
all 5471
all 5472
all 5473
all 5474
all 5475
all 5476
all 5477
all 5478
all 5479
all 5480
= 1601 0
imp 5482 89
v n30
= 169 5484
imp 5485 89
all 5486
imp 5487 89
* 5 5253
s 5489
+ 5490 1
= 5491 402
imp 5492 89
all 5493
imp 5494 89
+ 407 5489
= 127 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5495 5501
imp 5502 89
imp 326 5503
imp 5488 5504
all 5505
all 5506
s 5023
* 5508 5
s 5509
= 1627 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 883
= 17 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
imp 5523 89
imp 5507 5524
imp 5525 89
imp 5526 89
imp 391 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5488 1672
all 5536
all 5537
= 1677 5510
imp 5539 89
all 5540
imp 5541 89
+ 5515 945
= 17 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
imp 5550 89
imp 5538 5551
imp 5552 89
imp 5553 89
imp 391 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5488 1718
all 5563
all 5564
= 1723 5510
imp 5566 89
all 5567
imp 5568 89
+ 5515 930
= 17 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 89
imp 5565 5578
imp 5579 89
imp 5580 89
imp 391 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5488 1764
all 5590
all 5591
= 808 5510
imp 5593 89
all 5594
imp 5595 89
+ 5515 775
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5596 5602
imp 5603 89
imp 5604 89
imp 5592 5605
imp 5606 89
imp 5607 89
imp 391 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5488 1808
all 5617
all 5618
= 858 5510
imp 5620 89
all 5621
imp 5622 89
+ 5515 637
= 17 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5623 5629
imp 5630 89
imp 5631 89
imp 5619 5632
imp 5633 89
imp 5634 89
imp 391 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5488 1851
all 5644
all 5645
= 904 5510
imp 5647 89
all 5648
imp 5649 89
+ 5515 642
= 17 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5650 5656
imp 5657 89
imp 5658 89
imp 5646 5659
imp 5660 89
imp 5661 89
imp 391 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
= 396 4348
imp 929 5671
= 944 4569
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 942 5677
imp 5678 89
imp 936 5679
imp 5680 89
imp 5672 5681
imp 5682 89
imp 5683 1916
imp 5670 5684
imp 5643 5685
imp 5616 5686
imp 5589 5687
imp 5562 5688
imp 5535 5689
imp 1600 5690
imp 1598 5691
imp 1596 5692
imp 1594 5693
imp 1592 5694
imp 5483 5695
all 5696
all 5697
all 5698
all 5699
all 5700
all 5701
all 5702
all 5703
all 5704
all 5705
all 5706
all 5707
all 5708
all 5709
all 5710
all 5711
all 5712
v n31
= 169 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 1622
all 5719
all 5720
s 5253
* 5722 5
s 5723
= 1627 5724
imp 5725 89
all 5726
imp 5727 89
* 1 5724
+ 5729 883
= 17 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5728 5735
imp 5736 89
imp 5737 89
imp 5721 5738
imp 5739 89
imp 5740 89
imp 391 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5718 1672
all 5750
all 5751
= 1677 5724
imp 5753 89
all 5754
imp 5755 89
+ 5729 945
= 17 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
imp 5764 89
imp 5752 5765
imp 5766 89
imp 5767 89
imp 391 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5718 1718
all 5777
all 5778
= 1723 5724
imp 5780 89
all 5781
imp 5782 89
+ 5729 930
= 17 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5783 5789
imp 5790 89
imp 5791 89
imp 5779 5792
imp 5793 89
imp 5794 89
imp 391 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5718 1764
all 5804
all 5805
= 808 5724
imp 5807 89
all 5808
imp 5809 89
+ 5729 775
= 17 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5810 5816
imp 5817 89
imp 5818 89
imp 5806 5819
imp 5820 89
imp 5821 89
imp 391 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5718 1808
all 5831
all 5832
= 858 5724
imp 5834 89
all 5835
imp 5836 89
+ 5729 637
= 17 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5837 5843
imp 5844 89
imp 5845 89
imp 5833 5846
imp 5847 89
imp 5848 89
imp 391 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5718 1851
all 5858
all 5859
= 904 5724
imp 5861 89
all 5862
imp 5863 89
+ 5729 642
= 17 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
imp 5872 89
imp 5860 5873
imp 5874 89
imp 5875 89
imp 391 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
= 396 4569
imp 929 5885
= 944 4794
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 942 5891
imp 5892 89
imp 936 5893
imp 5894 89
imp 5886 5895
imp 5896 89
imp 5897 1916
imp 5884 5898
imp 5857 5899
imp 5830 5900
imp 5803 5901
imp 5776 5902
imp 5749 5903
imp 1600 5904
imp 1598 5905
imp 1596 5906
imp 1594 5907
imp 1592 5908
imp 1590 5909
all 5910
all 5911
all 5912
all 5913
all 5914
all 5915
all 5916
all 5917
all 5918
all 5919
all 5920
all 5921
all 5922
all 5923
all 5924
all 5925
all 5926
all 5927
spec 5928 396 2007
spec 5713 259 5929
spec 5481 127 5930
spec 5250 51 5931
spec 5020 51 5932
spec 4791 51 5933
spec 4566 112 5934
spec 4345 17 5935
spec 4256 5 5936
spec 4047 51 5937
spec 3835 51 5938
spec 3625 51 5939
spec 3429 1 5940
spec 3269 112 5941
spec 3217 0 5942
spec 3030 17 5943
spec 2846 0 5944
spec 2640 5 5945
spec 2442 0 5946
mp 2243 5947 2007
mp 632 5948 2007
mp 634 5949 2007
= 0 51
= 216 51
imp 5952 89
all 5953
imp 5954 89
= 0 1
imp 5956 89
imp 224 5957
spec 189 0 2007
spec 5958 51 5959
+ 51 0
= 5961 51
spec 5953 0 2007
add0 51
law 5964
mp 5962 5963 5965
intro 5966
mp 5955 5960 5967
refl 51
law 5969
subst 445 51 0 2007 5970
mp 5951 5968 5971
intro 5972
mp 2242 5950 5973
mp 2242 5974 5973
mp 2242 5975 5973
mp 2240 5976 2007
mp 2196 5977 2007
mp 2169 5978 2007
spec 1996 482 2007
mp 2142 5979 5980
mp 2142 5981 5980
mp 2142 5982 5980
mp 2048 5983 2007
add0 112
law 5985
mp 2101 2007 5986
mul0 112
law 5988
mp 2103 2007 5989
refl 0
law 5991
intro 5992
mp 2084 5990 5993
intro 5994
mp 2105 5987 5995
intro 5996
mp 2108 5984 5997
add0 17
law 5999
mp 2092 2007 6000
mul0 17
law 6002
mp 2094 2007 6003
mp 2084 6004 5993
intro 6005
mp 2096 6001 6006
intro 6007
mp 2099 5998 6008
add0 5
law 6010
mp 2080 2007 6011
mul0 5
law 6013
mp 2082 2007 6014
mp 2084 6015 5993
intro 6016
mp 2087 6012 6017
intro 6018
mp 2090 6009 6019
+ 2421 2073
= 6021 1
+ 127 112
= 6023 1
= 1 2424
= 2424 1
+ 0 5
spec 3 5 2007
+ 0 2076
+ 0 2071
= 6030 2
= 2071 1
spec 53 5 2007
= 2071 70
spec 56 51 2007
refl 2076
law 6036
subst 6034 2069 51 6035 6037
subst 6032 1951 5 6033 6038
refl 6029
law 6040
subst 6031 2076 5 6039 6041
+ 1 2071
= 2424 6043
= 2075 1
+ 0 0
add0 0
law 6047
+ 0 2073
= 6049 2
= 2073 1
* 0 51
spec 49 51 2007
= 2073 48
refl 2073
law 6055
subst 6054 2069 51 6035 6056
subst 6051 6052 0 6053 6057
refl 6049
law 6059
subst 6050 2073 0 6058 6060
+ 1 2073
= 2075 6062
refl 2075
law 6064
subst 6063 2073 0 6058 6065
subst 6045 6049 6046 6061 6066
subst 6045 6046 0 6048 6067
refl 2077
law 6069
subst 6044 2075 0 6068 6070
subst 6026 6029 6027 6042 6071
subst 6026 6027 5 6028 6072
subst 6025 2077 5 6073 6070
subst 6024 5 2077 6074 2007
+ 17 112
= 1 6023
+ 1 127
= 128 6078
spec 15 112 2007
spec 6079 17 6080
refl 969
law 6082
subst 6077 969 6076 6081 6083
+ 6076 0
add0 6076
law 6086
+ 6076 2073
+ 112 127
+ 6089 2073
+ 6089 1
= 6090 6091
refl 6088
law 6093
subst 6092 2073 0 6058 6094
= 6021 6062
= 2421 1
+ 112 2071
+ 127 2070
= 6099 128
= 2070 1
* 17 51
spec 53 17 2007
= 2070 1045
refl 2071
law 6105
subst 6104 2069 51 6035 6106
subst 6101 6102 17 6103 6107
refl 6098
law 6109
subst 6100 2071 17 6108 6110
+ 1 2070
= 2421 6112
= 2420 1
* 112 51
spec 53 112 2007
* 127 1
= 2420 6117
refl 2070
law 6119
subst 6118 2069 51 6035 6120
subst 6114 6115 112 6116 6121
refl 2072
law 6123
subst 6113 2070 112 6122 6124
subst 6097 6098 969 6111 6125
subst 6097 969 6076 6081 6126
refl 2074
law 6128
subst 6096 2072 6076 6127 6129
subst 6022 6088 6085 6095 6130
subst 6022 6085 6076 6087 6131
subst 6022 6076 969 6084 6132
subst 6022 969 2077 6075 6133
mp 2078 6020 6134
mp 89 2007 6135
intro 6136
gen 6137
mp 2050 2068 6138
intro 6139
dne 6140
intro 6141
intro 6142
intro 6143
intro 6144
intro 6145
intro 6146
intro 6147
gen 6148
gen 6149
gen 6150
gen 6151
gen 6152
gen 6153
intro 6154
gen 6155
mp 1999 2030 6156
intro 6157
= 169 260
imp 6159 89
all 6160
imp 6161 89
imp 6162 1966
all 6163
all 6164
s 280
* 6166 5
s 6167
= 376 6168
imp 6169 89
all 6170
imp 6171 89
* 1 6168
+ 6173 51
= 17 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6172 6179
imp 6180 89
imp 6181 89
imp 6165 6182
imp 6183 89
imp 6184 89
imp 391 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 1996 6193
all 6194
imp 395 1966
all 6196
all 6197
imp 6198 1103
imp 6199 89
imp 6200 89
imp 391 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
ind 1996
spec 1114 51 2007
mp 6209 6210 6211
imp 481 1966
all 6213
all 6214
imp 6215 518
imp 6216 89
imp 6217 89
imp 391 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 596 1966
all 6227
all 6228
imp 6229 614
imp 6230 89
imp 6231 89
imp 391 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
s 6115
+ 6241 1
= 6242 504
imp 6243 89
all 6244
imp 6245 89
+ 509 6115
= 17 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6246 6252
imp 6253 89
imp 6254 89
imp 6215 6255
imp 6256 89
imp 6257 89
imp 391 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6240 6266
all 6267
spec 1482 51 2007
spec 6268 1 6269
spec 6267 51 6270
mp 1996 6271 2007
subst 6226 2069 51 6035 6272
intro 6273
gen 6274
mp 6195 6212 6275
mp 1997 6158 6276
intro 6277
+ 1512 1906
* 642 1511
= 6279 6280
* 1512 1906
= 6282 0
= 1906 0
imp 961 6284
imp 6285 89
imp 6283 6286
imp 6287 89
imp 6288 89
imp 6281 6289
imp 6290 89
+ 1904 1909
* 637 1903
= 6292 6293
* 1904 1909
= 6295 0
= 1909 0
imp 961 6297
imp 6298 89
imp 6296 6299
imp 6300 89
imp 6301 89
imp 6294 6302
imp 6303 89
+ 1902 1908
* 775 1901
= 6305 6306
* 1902 1908
= 6308 0
= 1908 0
imp 961 6310
imp 6311 89
imp 6309 6312
imp 6313 89
imp 6314 89
imp 6307 6315
imp 6316 89
* 1748 1792
* 1702 6318
* 5 6319
s 6320
+ 6321 1
= 6322 402
imp 6323 89
all 6324
imp 6325 89
+ 407 6320
= 127 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6326 6332
imp 6333 89
imp 326 6334
imp 1605 6335
all 6336
all 6337
* 775 637
* 930 6339
s 6340
+ 6341 1
= 6342 1631
imp 6343 89
all 6344
imp 6345 89
+ 1636 6340
= 17 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6346 6352
imp 6353 89
imp 6354 89
imp 6338 6355
imp 6356 89
imp 6357 89
imp 391 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
* 1748 782
* 1628 6367
* 5 6368
s 6369
+ 6370 1
= 6371 402
imp 6372 89
all 6373
imp 6374 89
+ 407 6369
= 127 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 326 6383
imp 1605 6384
all 6385
all 6386
* 775 642
* 945 6388
s 6389
+ 6390 1
= 6391 1631
imp 6392 89
all 6393
imp 6394 89
+ 1636 6389
= 17 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 6403 89
imp 6387 6404
imp 6405 89
imp 6406 89
imp 391 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
* 1792 782
* 1606 6416
* 5 6417
s 6418
+ 6419 1
= 6420 402
imp 6421 89
all 6422
imp 6423 89
+ 407 6418
= 127 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6424 6430
imp 6431 89
imp 326 6432
imp 1605 6433
all 6434
all 6435
* 637 642
* 883 6437
s 6438
+ 6439 1
= 6440 1631
imp 6441 89
all 6442
imp 6443 89
+ 1636 6438
= 17 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6444 6450
imp 6451 89
imp 6452 89
imp 6436 6453
imp 6454 89
imp 6455 89
imp 391 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
* 883 945
* 809 6465
= 6466 0
imp 6467 89
* 883 930
* 787 6469
= 6470 0
imp 6471 89
* 945 930
* 782 6473
= 6474 0
imp 6475 89
* 1792 6465
= 6477 0
imp 6478 89
* 809 945
* 782 6480
= 6481 0
imp 6482 89
* 809 883
* 787 6484
= 6485 0
imp 6486 89
* 1601 6318
* 5 6488
s 6489
+ 6490 1
= 6491 402
imp 6492 89
all 6493
imp 6494 89
+ 407 6489
= 127 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6495 6501
imp 6502 89
imp 326 6503
imp 4352 6504
all 6505
all 6506
* 809 6339
s 6508
+ 6509 1
= 6510 4374
imp 6511 89
all 6512
imp 6513 89
+ 4379 6508
= 17 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6514 6520
imp 6521 89
imp 6522 89
imp 6507 6523
imp 6524 89
imp 6525 89
imp 391 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
* 1702 1792
* 1606 6535
* 5 6536
s 6537
+ 6538 1
= 6539 402
imp 6540 89
all 6541
imp 6542 89
+ 407 6537
= 127 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6543 6549
imp 6550 89
imp 326 6551
imp 4352 6552
all 6553
all 6554
* 930 637
* 883 6556
s 6557
+ 6558 1
= 6559 4374
imp 6560 89
all 6561
imp 6562 89
+ 4379 6557
= 17 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 89
imp 6555 6572
imp 6573 89
imp 6574 89
imp 391 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
* 1702 1748
* 1628 6584
* 5 6585
s 6586
+ 6587 1
= 6588 402
imp 6589 89
all 6590
imp 6591 89
+ 407 6586
= 127 6593
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 6592 6598
imp 6599 89
imp 326 6600
imp 4352 6601
all 6602
all 6603
* 930 775
* 945 6605
s 6606
+ 6607 1
= 6608 4374
imp 6609 89
all 6610
imp 6611 89
+ 4379 6606
= 17 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6612 6618
imp 6619 89
imp 6620 89
imp 6604 6621
imp 6622 89
imp 6623 89
imp 391 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
= 482 1748
imp 929 6633
= 2469 375
imp 6635 89
all 6636
imp 6637 89
+ 943 534
= 6639 1702
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6638 6644
imp 6645 89
imp 936 6646
imp 6647 89
imp 6634 6648
imp 6649 89
* 396 1511
* 259 1511
+ 6651 6652
* 930 1511
= 6653 6654
* 6651 6652
= 6656 0
= 6652 0
imp 2244 6658
imp 6659 89
imp 6657 6660
imp 6661 89
imp 6662 89
imp 6655 6663
imp 6664 89
* 642 534
* 127 6666
* 112 6666
+ 6667 6668
* 775 6666
= 6669 6670
* 6667 6668
= 6672 0
= 6668 0
imp 2244 6674
imp 6675 89
imp 6673 6676
imp 6677 89
imp 6678 89
imp 6671 6679
imp 6680 89
* 642 663
* 17 6682
+ 6683 1
* 637 6682
= 6684 6685
* 6683 1
= 6687 0
imp 2244 191
imp 6689 89
imp 6688 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
+ 6651 6667
+ 6696 1
+ 6652 6668
+ 6698 6683
= 6697 6699
imp 6700 89
imp 6695 6701
imp 6681 6702
imp 6665 6703
imp 6650 6704
imp 6632 6705
imp 6583 6706
imp 6534 6707
imp 6487 6708
imp 6483 6709
imp 6479 6710
* 1748 6484
= 6712 0
imp 6713 89
* 787 883
* 1792 6715
= 6716 0
imp 6717 89
* 787 809
* 782 6719
= 6720 0
imp 6721 89
* 4348 6584
* 5 6723
s 6724
+ 6725 1
= 6726 402
imp 6727 89
all 6728
imp 6729 89
+ 407 6724
= 127 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 326 6738
imp 4573 6739
all 6740
all 6741
* 787 6605
s 6743
+ 6744 1
= 6745 4595
imp 6746 89
all 6747
imp 6748 89
+ 4600 6743
= 17 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
imp 6757 89
imp 6742 6758
imp 6759 89
imp 6760 89
imp 391 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
* 1628 1748
* 1601 6770
* 5 6771
s 6772
+ 6773 1
= 6774 402
imp 6775 89
all 6776
imp 6777 89
+ 407 6772
= 127 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6778 6784
imp 6785 89
imp 326 6786
imp 4573 6787
all 6788
all 6789
* 945 775
* 809 6791
s 6792
+ 6793 1
= 6794 4595
imp 6795 89
all 6796
imp 6797 89
+ 4600 6792
= 17 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6798 6804
imp 6805 89
imp 6806 89
imp 6790 6807
imp 6808 89
imp 6809 89
imp 391 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
* 1628 1702
* 1606 6819
* 5 6820
s 6821
+ 6822 1
= 6823 402
imp 6824 89
all 6825
imp 6826 89
+ 407 6821
= 127 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6827 6833
imp 6834 89
imp 326 6835
imp 4573 6836
all 6837
all 6838
* 883 6473
s 6840
+ 6841 1
= 6842 4595
imp 6843 89
all 6844
imp 6845 89
+ 4600 6840
= 17 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6846 6852
imp 6853 89
imp 6854 89
imp 6839 6855
imp 6856 89
imp 6857 89
imp 391 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
= 534 1702
imp 929 6867
= 2666 375
imp 6869 89
all 6870
imp 6871 89
+ 943 663
= 6873 1628
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 936 6880
imp 6881 89
imp 6868 6882
imp 6883 89
* 482 6682
* 396 6682
+ 6885 6886
* 945 6682
= 6887 6888
* 6885 6886
= 6890 0
= 6886 0
imp 2443 6892
imp 6893 89
imp 6891 6894
imp 6895 89
imp 6896 89
imp 6889 6897
imp 6898 89
* 637 663
* 259 6900
* 127 6900
+ 6901 6902
* 930 6900
= 6903 6904
* 6901 6902
= 6906 0
= 6902 0
imp 2443 6908
imp 6909 89
imp 6907 6910
imp 6911 89
imp 6912 89
imp 6905 6913
imp 6914 89
* 775 6437
= 8 6916
imp 2443 191
imp 6918 89
imp 981 6919
imp 6920 89
imp 6921 89
imp 6917 6922
imp 6923 89
+ 6885 6901
+ 6925 1
+ 6886 6902
+ 6927 5
= 6926 6928
imp 6929 89
imp 6924 6930
imp 6915 6931
imp 6899 6932
imp 6884 6933
imp 6866 6934
imp 6818 6935
imp 6769 6936
imp 6722 6937
imp 6718 6938
imp 6714 6939
all 6940
* 1702 6719
= 6942 0
imp 6943 89
* 782 809
* 1748 6945
= 6946 0
imp 6947 89
* 782 787
* 1792 6949
= 6950 0
imp 6951 89
* 4569 6819
* 5 6953
s 6954
+ 6955 1
= 6956 402
imp 6957 89
all 6958
imp 6959 89
+ 407 6954
= 127 6961
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 6960 6966
imp 6967 89
imp 326 6968
imp 4798 6969
all 6970
all 6971
s 6474
+ 6973 1
= 6974 4820
imp 6975 89
all 6976
imp 6977 89
+ 4825 6474
= 17 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6978 6984
imp 6985 89
imp 6986 89
imp 6972 6987
imp 6988 89
imp 6989 89
imp 391 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
* 1606 1702
* 4348 6999
* 5 7000
s 7001
+ 7002 1
= 7003 402
imp 7004 89
all 7005
imp 7006 89
+ 407 7001
= 127 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
imp 326 7015
imp 4798 7016
all 7017
all 7018
s 6470
+ 7020 1
= 7021 4820
imp 7022 89
all 7023
imp 7024 89
+ 4825 6470
= 17 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7025 7031
imp 7032 89
imp 7033 89
imp 7019 7034
imp 7035 89
imp 7036 89
imp 391 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
* 1606 1628
* 1601 7046
* 5 7047
s 7048
+ 7049 1
= 7050 402
imp 7051 89
all 7052
imp 7053 89
+ 407 7048
= 127 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
imp 326 7062
imp 4798 7063
all 7064
all 7065
s 6466
+ 7067 1
= 7068 4820
imp 7069 89
all 7070
imp 7071 89
+ 4825 6466
= 17 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7072 7078
imp 7079 89
imp 7080 89
imp 7066 7081
imp 7082 89
imp 7083 89
imp 391 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
= 663 1628
imp 929 7093
= 904 375
imp 7095 89
all 7096
imp 7097 89
+ 943 642
= 7099 1606
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 936 7106
imp 7107 89
imp 7094 7108
imp 7109 89
* 534 6437
* 482 6437
+ 7111 7112
= 7113 6438
* 7111 7112
= 7115 0
= 7112 0
imp 2641 7117
imp 7118 89
imp 7116 7119
imp 7120 89
imp 7121 89
imp 7114 7122
imp 7123 89
* 396 6388
+ 7125 17
= 7126 6389
* 7125 17
= 7128 0
imp 2641 241
imp 7130 89
imp 7129 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
= 8 6340
imp 2641 191
imp 7138 89
imp 981 7139
imp 7140 89
imp 7141 89
imp 7137 7142
imp 7143 89
+ 7111 7125
+ 7145 1
+ 7112 17
+ 7147 5
= 7146 7148
imp 7149 89
imp 7144 7150
imp 7136 7151
imp 7124 7152
imp 7110 7153
imp 7092 7154
imp 7045 7155
imp 6998 7156
imp 6952 7157
imp 6948 7158
imp 6944 7159
all 7160
all 7161
* 1628 6949
= 7163 0
imp 7164 89
* 1792 787
* 1702 7166
= 7167 0
imp 7168 89
* 1748 6416
= 7170 0
imp 7171 89
* 4794 7046
* 5 7173
s 7174
+ 7175 1
= 7176 402
imp 7177 89
all 7178
imp 7179 89
+ 407 7174
= 127 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7180 7186
imp 7187 89
imp 326 7188
imp 5027 7189
all 7190
all 7191
s 6477
+ 7193 1
= 7194 5049
imp 7195 89
all 7196
imp 7197 89
+ 5054 6477
= 17 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7198 7204
imp 7205 89
imp 7206 89
imp 7192 7207
imp 7208 89
imp 7209 89
imp 391 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
* 1601 1628
* 4569 7219
* 5 7220
s 7221
+ 7222 1
= 7223 402
imp 7224 89
all 7225
imp 7226 89
+ 407 7221
= 127 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7227 7233
imp 7234 89
imp 326 7235
imp 5027 7236
all 7237
all 7238
s 6481
+ 7240 1
= 7241 5049
imp 7242 89
all 7243
imp 7244 89
+ 5054 6481
= 17 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7245 7251
imp 7252 89
imp 7253 89
imp 7239 7254
imp 7255 89
imp 7256 89
imp 391 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
* 1601 1606
* 4348 7266
* 5 7267
s 7268
+ 7269 1
= 7270 402
imp 7271 89
all 7272
imp 7273 89
+ 407 7268
= 127 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 326 7282
imp 5027 7283
all 7284
all 7285
s 6485
+ 7287 1
= 7288 5049
imp 7289 89
all 7290
imp 7291 89
+ 5054 6485
= 17 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7292 7298
imp 7299 89
imp 7300 89
imp 7286 7301
imp 7302 89
imp 7303 89
imp 391 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
= 642 1606
imp 929 7313
= 858 375
imp 7315 89
all 7316
imp 7317 89
+ 943 637
= 7319 1601
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7318 7324
imp 7325 89
imp 936 7326
imp 7327 89
imp 7314 7328
imp 7329 89
* 663 6339
* 534 6339
+ 7331 7332
= 7333 6508
* 7331 7332
= 7335 0
= 7332 0
imp 780 7337
imp 7338 89
imp 7336 7339
imp 7340 89
imp 7341 89
imp 7334 7342
imp 7343 89
= 969 6557
imp 780 241
imp 7346 89
imp 972 7347
imp 7348 89
imp 7349 89
imp 7345 7350
imp 7351 89
= 8 6606
imp 780 191
imp 7354 89
imp 981 7355
imp 7356 89
imp 7357 89
imp 7353 7358
imp 7359 89
+ 7331 112
+ 7361 1
+ 7332 17
+ 7363 5
= 7362 7364
imp 7365 89
imp 7360 7366
imp 7352 7367
imp 7344 7368
imp 7330 7369
imp 7312 7370
imp 7265 7371
imp 7218 7372
imp 7172 7373
imp 7169 7374
imp 7165 7375
all 7376
all 7377
all 7378
= 6417 0
imp 7380 89
= 6368 0
imp 7382 89
= 6319 0
imp 7384 89
* 5023 7266
* 5 7386
s 7387
+ 7388 1
= 7389 402
imp 7390 89
all 7391
imp 7392 89
+ 407 7387
= 127 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 7393 7399
imp 7400 89
imp 326 7401
imp 5257 7402
all 7403
all 7404
s 6712
+ 7406 1
= 7407 5279
imp 7408 89
all 7409
imp 7410 89
+ 5284 6712
= 17 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7411 7417
imp 7418 89
imp 7419 89
imp 7405 7420
imp 7421 89
imp 7422 89
imp 391 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
* 4348 1606
* 4794 7432
* 5 7433
s 7434
+ 7435 1
= 7436 402
imp 7437 89
all 7438
imp 7439 89
+ 407 7434
= 127 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7440 7446
imp 7447 89
imp 326 7448
imp 5257 7449
all 7450
all 7451
s 6716
+ 7453 1
= 7454 5279
imp 7455 89
all 7456
imp 7457 89
+ 5284 6716
= 17 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
imp 7466 89
imp 7452 7467
imp 7468 89
imp 7469 89
imp 391 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
* 4348 1601
* 4569 7479
* 5 7480
s 7481
+ 7482 1
= 7483 402
imp 7484 89
all 7485
imp 7486 89
+ 407 7481
= 127 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 326 7495
imp 5257 7496
all 7497
all 7498
s 6720
+ 7500 1
= 7501 5279
imp 7502 89
all 7503
imp 7504 89
+ 5284 6720
= 17 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7505 7511
imp 7512 89
imp 7513 89
imp 7499 7514
imp 7515 89
imp 7516 89
imp 391 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
= 637 1601
imp 929 7526
= 808 375
imp 7528 89
all 7529
imp 7530 89
+ 943 775
= 7532 4348
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7531 7537
imp 7538 89
imp 936 7539
imp 7540 89
imp 7527 7541
imp 7542 89
* 642 6605
+ 7544 127
= 7545 6743
* 7544 127
= 7547 0
imp 778 633
imp 7549 89
imp 7548 7550
imp 7551 89
imp 7552 89
imp 7546 7553
imp 7554 89
= 969 6792
imp 778 241
imp 7557 89
imp 972 7558
imp 7559 89
imp 7560 89
imp 7556 7561
imp 7562 89
= 8 6840
imp 778 191
imp 7565 89
imp 981 7566
imp 7567 89
imp 7568 89
imp 7564 7569
imp 7570 89
+ 7544 112
+ 7572 1
= 7573 991
imp 7574 89
imp 7571 7575
imp 7563 7576
imp 7555 7577
imp 7543 7578
imp 7525 7579
imp 7478 7580
imp 7431 7581
imp 7385 7582
imp 7383 7583
imp 7381 7584
all 7585
all 7586
all 7587
all 7588
= 6488 0
imp 7590 89
= 6536 0
imp 7592 89
= 6585 0
imp 7594 89
* 5253 7479
* 5 7596
s 7597
+ 7598 1
= 7599 402
imp 7600 89
all 7601
imp 7602 89
+ 407 7597
= 127 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 7603 7609
imp 7610 89
imp 326 7611
imp 5488 7612
all 7613
all 7614
s 6942
+ 7616 1
= 7617 5510
imp 7618 89
all 7619
imp 7620 89
+ 5515 6942
= 17 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7621 7627
imp 7628 89
imp 7629 89
imp 7615 7630
imp 7631 89
imp 7632 89
imp 391 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
* 4569 1601
* 5023 7642
* 5 7643
s 7644
+ 7645 1
= 7646 402
imp 7647 89
all 7648
imp 7649 89
+ 407 7644
= 127 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7650 7656
imp 7657 89
imp 326 7658
imp 5488 7659
all 7660
all 7661
s 6946
+ 7663 1
= 7664 5510
imp 7665 89
all 7666
imp 7667 89
+ 5515 6946
= 17 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7668 7674
imp 7675 89
imp 7676 89
imp 7662 7677
imp 7678 89
imp 7679 89
imp 391 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
* 4569 4348
* 4794 7689
* 5 7690
s 7691
+ 7692 1
= 7693 402
imp 7694 89
all 7695
imp 7696 89
+ 407 7691
= 127 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7697 7703
imp 7704 89
imp 326 7705
imp 5488 7706
all 7707
all 7708
s 6950
+ 7710 1
= 7711 5510
imp 7712 89
all 7713
imp 7714 89
+ 5515 6950
= 17 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7715 7721
imp 7722 89
imp 7723 89
imp 7709 7724
imp 7725 89
imp 7726 89
imp 391 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
= 775 4348
imp 929 7736
= 1723 375
imp 7738 89
all 7739
imp 7740 89
+ 943 930
= 7742 4569
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7741 7747
imp 7748 89
imp 936 7749
imp 7750 89
imp 7737 7751
imp 7752 89
= 957 6474
imp 776 633
imp 7755 89
imp 960 7756
imp 7757 89
imp 7758 89
imp 7754 7759
imp 7760 89
= 969 6470
imp 776 241
imp 7763 89
imp 972 7764
imp 7765 89
imp 7766 89
imp 7762 7767
imp 7768 89
= 8 6466
imp 776 191
imp 7771 89
imp 981 7772
imp 7773 89
imp 7774 89
imp 7770 7775
imp 7776 89
imp 7777 993
imp 7769 7778
imp 7761 7779
imp 7753 7780
imp 7735 7781
imp 7688 7782
imp 7641 7783
imp 7595 7784
imp 7593 7785
imp 7591 7786
all 7787
all 7788
all 7789
all 7790
all 7791
= 6723 0
imp 7793 89
= 6771 0
imp 7795 89
= 6820 0
imp 7797 89
* 5484 7689
* 5 7799
s 7800
+ 7801 1
= 7802 402
imp 7803 89
all 7804
imp 7805 89
+ 407 7800
= 127 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
imp 326 7814
imp 5718 7815
all 7816
all 7817
s 7163
+ 7819 1
= 7820 5724
imp 7821 89
all 7822
imp 7823 89
+ 5729 7163
= 17 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7824 7830
imp 7831 89
imp 7832 89
imp 7818 7833
imp 7834 89
imp 7835 89
imp 391 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
* 4794 4348
* 5253 7845
* 5 7846
s 7847
+ 7848 1
= 7849 402
imp 7850 89
all 7851
imp 7852 89
+ 407 7847
= 127 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
imp 326 7861
imp 5718 7862
all 7863
all 7864
s 7167
+ 7866 1
= 7867 5724
imp 7868 89
all 7869
imp 7870 89
+ 5729 7167
= 17 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7871 7877
imp 7878 89
imp 7879 89
imp 7865 7880
imp 7881 89
imp 7882 89
imp 391 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
* 4794 4569
* 5023 7892
* 5 7893
s 7894
+ 7895 1
= 7896 402
imp 7897 89
all 7898
imp 7899 89
+ 407 7894
= 127 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 7900 7906
imp 7907 89
imp 326 7908
imp 5718 7909
all 7910
all 7911
s 7170
+ 7913 1
= 7914 5724
imp 7915 89
all 7916
imp 7917 89
+ 5729 7170
= 17 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7918 7924
imp 7925 89
imp 7926 89
imp 7912 7927
imp 7928 89
imp 7929 89
imp 391 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
= 957 6477
imp 7939 966
imp 7940 89
= 969 6481
imp 7942 977
imp 7943 89
= 8 6485
imp 7945 986
imp 7946 89
imp 7947 993
imp 7944 7948
imp 7941 7949
imp 5897 7950
imp 7938 7951
imp 7891 7952
imp 7844 7953
imp 7798 7954
imp 7796 7955
imp 7794 7956
all 7957
all 7958
all 7959
all 7960
all 7961
all 7962
= 6953 0
imp 7964 89
= 7000 0
imp 7966 89
= 7047 0
imp 7968 89
v n32
= 169 7970
imp 7971 89
all 7972
imp 7973 89
* 5714 7892
* 5 7975
s 7976
+ 7977 1
= 7978 402
imp 7979 89
all 7980
imp 7981 89
+ 407 7976
= 127 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7982 7988
imp 7989 89
imp 326 7990
imp 7974 7991
all 7992
all 7993
s 6417
+ 7995 1
s 5484
* 7997 5
s 7998
= 7996 7999
imp 8000 89
all 8001
imp 8002 89
* 1 7999
+ 8004 6417
= 17 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8003 8010
imp 8011 89
imp 8012 89
imp 7994 8013
imp 8014 89
imp 8015 89
imp 391 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
* 5023 4569
* 5484 8025
* 5 8026
s 8027
+ 8028 1
= 8029 402
imp 8030 89
all 8031
imp 8032 89
+ 407 8027
= 127 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8033 8039
imp 8040 89
imp 326 8041
imp 7974 8042
all 8043
all 8044
s 6368
+ 8046 1
= 8047 7999
imp 8048 89
all 8049
imp 8050 89
+ 8004 6368
= 17 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 89
imp 8045 8060
imp 8061 89
imp 8062 89
imp 391 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
* 5023 4794
* 5253 8072
* 5 8073
s 8074
+ 8075 1
= 8076 402
imp 8077 89
all 8078
imp 8079 89
+ 407 8074
= 127 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8087 89
imp 326 8088
imp 7974 8089
all 8090
all 8091
= 904 7999
imp 8093 89
all 8094
imp 8095 89
+ 8004 642
= 17 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8096 8102
imp 8103 89
imp 8104 89
imp 8092 8105
imp 8106 89
imp 8107 89
imp 391 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
= 396 4794
imp 929 8117
= 944 5023
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 942 8123
imp 8124 89
imp 936 8125
imp 8126 89
imp 8118 8127
imp 8128 89
= 957 6712
imp 8130 966
imp 8131 89
= 969 6716
imp 8133 977
imp 8134 89
imp 8135 994
imp 8132 8136
imp 8129 8137
imp 8116 8138
imp 8071 8139
imp 8024 8140
imp 7969 8141
imp 7967 8142
imp 7965 8143
all 8144
all 8145
all 8146
all 8147
all 8148
all 8149
all 8150
= 7173 0
imp 8152 89
= 7220 0
imp 8154 89
= 7267 0
imp 8156 89
v n33
= 169 8158
imp 8159 89
all 8160
imp 8161 89
* 7970 8072
* 5 8163
s 8164
+ 8165 1
= 8166 402
imp 8167 89
all 8168
imp 8169 89
+ 407 8164
= 127 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8170 8176
imp 8177 89
imp 326 8178
imp 8162 8179
all 8180
all 8181
s 6488
+ 8183 1
s 5714
* 8185 5
s 8186
= 8184 8187
imp 8188 89
all 8189
imp 8190 89
* 1 8187
+ 8192 6488
= 17 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8191 8198
imp 8199 89
imp 8200 89
imp 8182 8201
imp 8202 89
imp 8203 89
imp 391 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
* 5253 4794
* 5714 8213
* 5 8214
s 8215
+ 8216 1
= 8217 402
imp 8218 89
all 8219
imp 8220 89
+ 407 8215
= 127 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8221 8227
imp 8228 89
imp 326 8229
imp 8162 8230
all 8231
all 8232
= 858 8187
imp 8234 89
all 8235
imp 8236 89
+ 8192 637
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8237 8243
imp 8244 89
imp 8245 89
imp 8233 8246
imp 8247 89
imp 8248 89
imp 391 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
* 5253 5023
* 5484 8258
* 5 8259
s 8260
+ 8261 1
= 8262 402
imp 8263 89
all 8264
imp 8265 89
+ 407 8260
= 127 8267
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 8266 8272
imp 8273 89
imp 326 8274
imp 8162 8275
all 8276
all 8277
= 904 8187
imp 8279 89
all 8280
imp 8281 89
+ 8192 642
= 17 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8282 8288
imp 8289 89
imp 8290 89
imp 8278 8291
imp 8292 89
imp 8293 89
imp 391 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
= 396 5023
imp 929 8303
= 944 5253
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 942 8309
imp 8310 89
imp 936 8311
imp 8312 89
imp 8304 8313
imp 8314 89
= 957 6942
imp 8316 966
imp 8317 89
imp 8318 995
imp 8315 8319
imp 8302 8320
imp 8257 8321
imp 8212 8322
imp 8157 8323
imp 8155 8324
imp 8153 8325
all 8326
all 8327
all 8328
all 8329
all 8330
all 8331
all 8332
all 8333
= 7386 0
imp 8335 89
= 7433 0
imp 8337 89
= 7480 0
imp 8339 89
v n34
= 169 8341
imp 8342 89
all 8343
imp 8344 89
* 8158 8258
* 5 8346
s 8347
+ 8348 1
= 8349 402
imp 8350 89
all 8351
imp 8352 89
+ 407 8347
= 127 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8353 8359
imp 8360 89
imp 326 8361
imp 8345 8362
all 8363
all 8364
s 7970
* 8366 5
s 8367
= 808 8368
imp 8369 89
all 8370
imp 8371 89
* 1 8368
+ 8373 775
= 17 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8372 8379
imp 8380 89
imp 8381 89
imp 8365 8382
imp 8383 89
imp 8384 89
imp 391 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
* 5484 5023
* 7970 8394
* 5 8395
s 8396
+ 8397 1
= 8398 402
imp 8399 89
all 8400
imp 8401 89
+ 407 8396
= 127 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8402 8408
imp 8409 89
imp 326 8410
imp 8345 8411
all 8412
all 8413
= 858 8368
imp 8415 89
all 8416
imp 8417 89
+ 8373 637
= 17 8419
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8418 8424
imp 8425 89
imp 8426 89
imp 8414 8427
imp 8428 89
imp 8429 89
imp 391 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
* 5484 5253
* 5714 8439
* 5 8440
s 8441
+ 8442 1
= 8443 402
imp 8444 89
all 8445
imp 8446 89
+ 407 8441
= 127 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8447 8453
imp 8454 89
imp 326 8455
imp 8345 8456
all 8457
all 8458
= 904 8368
imp 8460 89
all 8461
imp 8462 89
+ 8373 642
= 17 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8463 8469
imp 8470 89
imp 8471 89
imp 8459 8472
imp 8473 89
imp 8474 89
imp 391 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
= 396 5253
imp 929 8484
= 944 5484
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 942 8490
imp 8491 89
imp 936 8492
imp 8493 89
imp 8485 8494
imp 8495 89
imp 8496 996
imp 8483 8497
imp 8438 8498
imp 8393 8499
imp 8340 8500
imp 8338 8501
imp 8336 8502
all 8503
all 8504
all 8505
all 8506
all 8507
all 8508
all 8509
all 8510
all 8511
= 7596 0
imp 8513 89
= 7643 0
imp 8515 89
v n35
= 169 8517
imp 8518 89
all 8519
imp 8520 89
* 8341 8439
* 5 8522
s 8523
+ 8524 1
= 8525 402
imp 8526 89
all 8527
imp 8528 89
+ 407 8523
= 127 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8529 8535
imp 8536 89
imp 326 8537
imp 8521 8538
all 8539
all 8540
s 8158
* 8542 5
s 8543
= 808 8544
imp 8545 89
all 8546
imp 8547 89
* 1 8544
+ 8549 775
= 17 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8548 8555
imp 8556 89
imp 8557 89
imp 8541 8558
imp 8559 89
imp 8560 89
imp 391 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
* 5714 5253
* 8158 8570
* 5 8571
s 8572
+ 8573 1
= 8574 402
imp 8575 89
all 8576
imp 8577 89
+ 407 8572
= 127 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8578 8584
imp 8585 89
imp 326 8586
imp 8521 8587
all 8588
all 8589
= 858 8544
imp 8591 89
all 8592
imp 8593 89
+ 8549 637
= 17 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
imp 8602 89
imp 8590 8603
imp 8604 89
imp 8605 89
imp 391 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8521 899
all 8615
all 8616
= 904 8544
imp 8618 89
all 8619
imp 8620 89
+ 8549 642
= 17 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8621 8627
imp 8628 89
imp 8629 89
imp 8617 8630
imp 8631 89
imp 8632 89
imp 391 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
= 396 5484
imp 929 8642
= 944 5714
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 942 8648
imp 8649 89
imp 936 8650
imp 8651 89
imp 8643 8652
imp 8653 89
imp 8654 996
imp 8641 8655
imp 8614 8656
imp 8569 8657
imp 781 8658
imp 8516 8659
imp 8514 8660
all 8661
all 8662
all 8663
all 8664
all 8665
all 8666
all 8667
all 8668
all 8669
all 8670
= 7799 0
imp 8672 89
v n36
= 169 8674
imp 8675 89
all 8676
imp 8677 89
* 5714 5484
* 8517 8679
* 5 8680
s 8681
+ 8682 1
= 8683 402
imp 8684 89
all 8685
imp 8686 89
+ 407 8681
= 127 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8687 8693
imp 8694 89
imp 326 8695
imp 8678 8696
all 8697
all 8698
s 8341
* 8700 5
s 8701
= 808 8702
imp 8703 89
all 8704
imp 8705 89
* 1 8702
+ 8707 775
= 17 8708
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 8706 8713
imp 8714 89
imp 8715 89
imp 8699 8716
imp 8717 89
imp 8718 89
imp 391 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8678 853
all 8728
all 8729
= 858 8702
imp 8731 89
all 8732
imp 8733 89
+ 8707 637
= 17 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 8734 8740
imp 8741 89
imp 8742 89
imp 8730 8743
imp 8744 89
imp 8745 89
imp 391 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8678 899
all 8755
all 8756
= 904 8702
imp 8758 89
all 8759
imp 8760 89
+ 8707 642
= 17 8762
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8761 8767
imp 8768 89
imp 8769 89
imp 8757 8770
imp 8771 89
imp 8772 89
imp 391 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
= 396 5714
imp 929 8782
= 944 7970
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 942 8788
imp 8789 89
imp 936 8790
imp 8791 89
imp 8783 8792
imp 8793 89
imp 8794 996
imp 8781 8795
imp 8754 8796
imp 8727 8797
imp 781 8798
imp 779 8799
imp 8673 8800
all 8801
all 8802
all 8803
all 8804
all 8805
all 8806
all 8807
all 8808
all 8809
all 8810
all 8811
v n37
= 169 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 803
all 8818
all 8819
s 8517
* 8821 5
s 8822
= 808 8823
imp 8824 89
all 8825
imp 8826 89
* 1 8823
+ 8828 775
= 17 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8827 8834
imp 8835 89
imp 8836 89
imp 8820 8837
imp 8838 89
imp 8839 89
imp 391 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8817 853
all 8849
all 8850
= 858 8823
imp 8852 89
all 8853
imp 8854 89
+ 8828 637
= 17 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8855 8861
imp 8862 89
imp 8863 89
imp 8851 8864
imp 8865 89
imp 8866 89
imp 391 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8817 899
all 8876
all 8877
= 904 8823
imp 8879 89
all 8880
imp 8881 89
+ 8828 642
= 17 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
imp 8890 89
imp 8878 8891
imp 8892 89
imp 8893 89
imp 391 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
= 396 7970
imp 929 8903
= 944 8158
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 942 8909
imp 8910 89
imp 936 8911
imp 8912 89
imp 8904 8913
imp 8914 89
imp 8915 996
imp 8902 8916
imp 8875 8917
imp 8848 8918
imp 781 8919
imp 779 8920
imp 777 8921
all 8922
all 8923
all 8924
all 8925
all 8926
all 8927
all 8928
all 8929
all 8930
all 8931
all 8932
all 8933
spec 8934 6474 2007
spec 8812 6470 8935
spec 8671 6466 8936
spec 8512 6306 8937
spec 8334 6293 8938
spec 8151 6280 8939
spec 7963 396 8940
spec 7792 1902 8941
spec 7589 1908 8942
spec 7379 1904 8943
spec 7162 1909 8944
spec 6941 1512 8945
spec 6711 1906 8946
= 0 6474
= 216 6477
imp 8949 89
all 8950
imp 8951 89
spec 5958 6474 5959
= 216 6465
imp 8954 89
all 8955
imp 8956 89
= 216 1792
imp 8958 89
all 8959
imp 8960 89
= 216 1748
imp 8962 89
all 8963
imp 8964 89
* 1748 5
= 216 8966
imp 8967 89
all 8968
imp 8969 89
imp 224 8970
imp 8965 8971
spec 231 782 2007
spec 8972 6473 8973
= 0 782
imp 8975 89
= 2 1792
imp 8977 89
all 8978
imp 8979 89
imp 5957 224
imp 97 8981
spec 210 0 2007
spec 8982 782 8983
spec 97 782 2007
mp 8980 8984 8985
subst 191 0 782 2007 5992
mp 1589 2007 8987
intro 8988
mp 8976 8986 8989
mp 8961 8974 8990
= 216 945
imp 8992 89
all 8993
imp 8994 89
= 216 883
imp 8996 89
all 8997
imp 8998 89
= 216 809
imp 9000 89
all 9001
imp 9002 89
* 809 5
= 216 9004
imp 9005 89
all 9006
imp 9007 89
imp 224 9008
imp 9003 9009
spec 231 945 2007
spec 9010 930 9011
= 0 945
imp 9013 89
= 2 883
imp 9015 89
all 9016
imp 9017 89
spec 8982 945 8983
spec 97 945 2007
mp 9018 9019 9020
subst 191 0 945 2007 5992
mp 1597 2007 9022
intro 9023
mp 9014 9021 9024
mp 8999 9012 9025
= 0 930
imp 9027 89
= 2 945
imp 9029 89
all 9030
imp 9031 89
spec 8982 930 8983
spec 97 930 2007
mp 9032 9033 9034
subst 191 0 930 2007 5992
mp 1599 2007 9036
intro 9037
mp 9028 9035 9038
mp 8995 9026 9039
mp 8957 8991 9040
mp 8952 8953 9041
= 1 6477
refl 6474
law 9044
subst 9043 6474 0 2007 9045
mp 8948 9042 9046
intro 9047
mp 6476 8947 9048
= 0 6470
= 216 6481
imp 9051 89
all 9052
imp 9053 89
spec 5958 6470 5959
= 216 6480
imp 9056 89
all 9057
imp 9058 89
= 216 782
imp 9060 89
all 9061
imp 9062 89
* 1792 5
= 216 9064
imp 9065 89
all 9066
imp 9067 89
imp 224 9068
imp 8961 9069
spec 231 787 2007
spec 9070 6469 9071
= 0 787
imp 9073 89
= 2 782
imp 9075 89
all 9076
imp 9077 89
spec 8982 787 8983
spec 97 787 2007
mp 9078 9079 9080
subst 191 0 787 2007 5992
mp 1591 2007 9082
intro 9083
mp 9074 9081 9084
mp 9063 9072 9085
= 216 787
imp 9087 89
all 9088
imp 9089 89
* 787 5
= 216 9091
imp 9092 89
all 9093
imp 9094 89
imp 224 9095
imp 9090 9096
spec 231 883 2007
spec 9097 930 9098
= 0 883
imp 9100 89
= 2 809
imp 9102 89
all 9103
imp 9104 89
spec 8982 883 8983
spec 97 883 2007
mp 9105 9106 9107
subst 191 0 883 2007 5992
mp 1595 2007 9109
intro 9110
mp 9101 9108 9111
mp 9003 9099 9112
mp 8995 9113 9039
mp 9059 9086 9114
mp 9054 9055 9115
= 1 6481
refl 6470
law 9118
subst 9117 6470 0 2007 9119
mp 9050 9116 9120
intro 9121
mp 6472 9049 9122
= 0 6466
= 216 6485
imp 9125 89
all 9126
imp 9127 89
spec 5958 6466 5959
= 216 6484
imp 9130 89
all 9131
imp 9132 89
* 782 5
= 216 9134
imp 9135 89
all 9136
imp 9137 89
imp 224 9138
imp 9063 9139
spec 231 809 2007
spec 9140 6465 9141
= 0 809
imp 9143 89
= 2 787
imp 9145 89
all 9146
imp 9147 89
spec 8982 809 8983
spec 97 809 2007
mp 9148 9149 9150
subst 191 0 809 2007 5992
mp 1593 2007 9152
intro 9153
mp 9144 9151 9154
mp 9090 9142 9155
spec 9097 945 9098
mp 9003 9157 9112
mp 8999 9158 9025
mp 9133 9156 9159
mp 9128 9129 9160
= 1 6485
refl 6466
law 9163
subst 9162 6466 0 2007 9164
mp 9124 9161 9165
intro 9166
mp 6468 9123 9167
* 5 6416
s 9169
+ 9170 1
= 9171 402
imp 9172 89
all 9173
imp 9174 89
+ 407 9169
= 127 9176
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9175 9181
imp 9182 89
imp 326 9183
imp 1605 9184
all 9185
all 9186
s 6437
+ 9188 1
= 9189 1631
imp 9190 89
all 9191
imp 9192 89
+ 1636 6437
= 17 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 9201 89
imp 9187 9202
imp 9203 89
imp 9204 89
imp 391 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
= 3843 4374
imp 9214 89
all 9215
imp 9216 89
+ 4379 809
= 17 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9217 9223
imp 9224 89
imp 9225 89
imp 4371 9226
imp 9227 89
imp 9228 89
imp 391 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
* 5 6318
s 9238
+ 9239 1
= 9240 402
imp 9241 89
all 9242
imp 9243 89
+ 407 9238
= 127 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9244 9250
imp 9251 89
imp 326 9252
imp 4352 9253
all 9254
all 9255
= 420 4374
imp 9257 89
all 9258
imp 9259 89
+ 4379 112
= 17 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9260 9266
imp 9267 89
imp 9268 89
imp 9256 9269
imp 9270 89
imp 9271 89
imp 391 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
* 809 112
s 9281
+ 9282 1
= 9283 4374
imp 9284 89
all 9285
imp 9286 89
+ 4379 9281
= 17 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 9287 9293
imp 9294 89
imp 9295 89
imp 6507 9296
imp 9297 89
imp 9298 89
imp 391 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9280 9307
imp 9237 9308
= 258 4595
imp 9310 89
all 9311
imp 9312 89
+ 4600 127
= 17 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9313 9319
imp 9320 89
imp 9321 89
imp 4592 9322
imp 9323 89
imp 9324 89
imp 391 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
* 5 6584
s 9334
+ 9335 1
= 9336 402
imp 9337 89
all 9338
imp 9339 89
+ 407 9334
= 127 9341
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 9340 9346
imp 9347 89
imp 326 9348
imp 4573 9349
all 9350
all 9351
= 420 4595
imp 9353 89
all 9354
imp 9355 89
+ 4600 112
= 17 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9356 9362
imp 9363 89
imp 9364 89
imp 9352 9365
imp 9366 89
imp 9367 89
imp 391 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
= 1533 4595
imp 9377 89
all 9378
imp 9379 89
+ 4600 1531
= 17 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9380 9386
imp 9387 89
imp 9388 89
imp 6742 9389
imp 9390 89
imp 9391 89
imp 391 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9376 9400
imp 9333 9401
all 9402
imp 533 4814
all 9404
all 9405
imp 9406 1499
imp 9407 89
imp 9408 89
imp 391 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
* 5 6819
s 9418
+ 9419 1
= 9420 402
imp 9421 89
all 9422
imp 9423 89
+ 407 9418
= 127 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
imp 9424 9430
imp 9431 89
imp 326 9432
imp 533 9433
all 9434
all 9435
imp 9436 569
imp 9437 89
imp 9438 89
imp 391 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 533 6969
all 9448
all 9449
imp 9450 1546
imp 9451 89
imp 9452 89
imp 391 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9447 9461
imp 9417 9462
all 9463
all 9464
imp 533 5043
all 9466
all 9467
imp 9468 1499
imp 9469 89
imp 9470 89
imp 391 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
* 4794 534
* 5 9480
s 9481
+ 9482 1
= 9483 402
imp 9484 89
all 9485
imp 9486 89
+ 407 9481
= 127 9488
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 9487 9493
imp 9494 89
imp 326 9495
imp 533 9496
all 9497
all 9498
imp 9499 1546
imp 9500 89
imp 9501 89
imp 391 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 580 9510
imp 9479 9511
all 9512
all 9513
all 9514
spec 1563 782 2007
spec 9515 6473 9516
spec 9465 1792 9517
spec 9403 775 9518
spec 9309 1901 9519
mp 1656 9520 2007
imp 4352 1764
all 9522
all 9523
imp 9524 4469
imp 9525 89
imp 9526 89
imp 391 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 4352 1808
all 9536
all 9537
imp 9538 9269
imp 9539 89
imp 9540 89
imp 391 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
* 775 112
s 9550
+ 9551 1
= 9552 4374
imp 9553 89
all 9554
imp 9555 89
+ 4379 9550
= 17 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9556 9562
imp 9563 89
imp 9564 89
imp 9256 9565
imp 9566 89
imp 9567 89
imp 391 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9549 9576
imp 9535 9577
imp 4573 1718
all 9579
all 9580
imp 9581 9322
imp 9582 89
imp 9583 89
imp 391 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 4573 1764
all 9593
all 9594
imp 9595 9365
imp 9596 89
imp 9597 89
imp 391 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9352 9389
imp 9607 89
imp 9608 89
imp 391 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9606 9617
imp 9592 9618
all 9619
imp 533 1672
all 9621
all 9622
imp 9623 1499
imp 9624 89
imp 9625 89
imp 391 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 533 1718
all 9635
all 9636
imp 9637 569
imp 9638 89
imp 9639 89
imp 391 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9436 1546
imp 9649 89
imp 9650 89
imp 391 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9648 9659
imp 9634 9660
all 9661
all 9662
imp 533 1622
all 9664
all 9665
imp 9666 1499
imp 9667 89
imp 9668 89
imp 391 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
* 1606 534
* 5 9678
s 9679
+ 9680 1
= 9681 402
imp 9682 89
all 9683
imp 9684 89
+ 407 9679
= 127 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
imp 326 9693
imp 533 9694
all 9695
all 9696
imp 9697 1546
imp 9698 89
imp 9699 89
imp 391 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 580 9708
imp 9677 9709
all 9710
all 9711
all 9712
spec 1563 945 2007
spec 9713 930 9714
spec 9663 1792 9715
spec 9620 534 9716
spec 9578 482 9717
mp 1835 9718 2007
mp 1878 9719 2007
mp 9213 9521 9720
mp 6464 9168 9721
* 5 6367
s 9723
+ 9724 1
= 9725 402
imp 9726 89
all 9727
imp 9728 89
+ 407 9723
= 127 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 9729 9735
imp 9736 89
imp 326 9737
imp 1605 9738
all 9739
all 9740
s 6388
+ 9742 1
= 9743 1631
imp 9744 89
all 9745
imp 9746 89
+ 1636 6388
= 17 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 9747 9753
imp 9754 89
imp 9755 89
imp 9741 9756
imp 9757 89
imp 9758 89
imp 391 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 4402 4388
imp 9768 89
imp 9769 89
imp 391 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
* 5 6535
s 9779
+ 9780 1
= 9781 402
imp 9782 89
all 9783
imp 9784 89
+ 407 9779
= 127 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 326 9793
imp 4352 9794
all 9795
all 9796
imp 9797 9269
imp 9798 89
imp 9799 89
imp 391 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
* 883 112
s 9809
+ 9810 1
= 9811 4374
imp 9812 89
all 9813
imp 9814 89
+ 4379 9809
= 17 9816
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
imp 9815 9821
imp 9822 89
imp 9823 89
imp 6555 9824
imp 9825 89
imp 9826 89
imp 391 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9808 9835
imp 9778 9836
imp 4623 9322
imp 9838 89
imp 9839 89
imp 391 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
* 5 6770
s 9849
+ 9850 1
= 9851 402
imp 9852 89
all 9853
imp 9854 89
+ 407 9849
= 127 9856
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 9855 9861
imp 9862 89
imp 326 9863
imp 4573 9864
all 9865
all 9866
imp 9867 9365
imp 9868 89
imp 9869 89
imp 391 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 6790 9389
imp 9879 89
imp 9880 89
imp 391 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9878 9889
imp 9848 9890
all 9891
imp 533 4589
all 9893
all 9894
imp 9895 1499
imp 9896 89
imp 9897 89
imp 391 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
* 5 6999
s 9907
+ 9908 1
= 9909 402
imp 9910 89
all 9911
imp 9912 89
+ 407 9907
= 127 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 9913 9919
imp 9920 89
imp 326 9921
imp 533 9922
all 9923
all 9924
imp 9925 569
imp 9926 89
imp 9927 89
imp 391 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 533 7016
all 9937
all 9938
imp 9939 1546
imp 9940 89
imp 9941 89
imp 391 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9936 9950
imp 9906 9951
all 9952
all 9953
* 4569 534
* 5 9955
s 9956
+ 9957 1
= 9958 402
imp 9959 89
all 9960
imp 9961 89
+ 407 9956
= 127 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9962 9968
imp 9969 89
imp 326 9970
imp 533 9971
all 9972
all 9973
imp 9974 1546
imp 9975 89
imp 9976 89
imp 391 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 580 9985
imp 9417 9986
all 9987
all 9988
all 9989
spec 1563 787 2007
spec 9990 6469 9991
spec 9954 1792 9992
spec 9892 637 9993
spec 9837 1903 9994
mp 1701 9995 2007
imp 4352 1718
all 9997
all 9998
imp 9999 4442
imp 10000 89
imp 10001 89
imp 391 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
* 930 112
s 10011
+ 10012 1
= 10013 4374
imp 10014 89
all 10015
imp 10016 89
+ 4379 10011
= 17 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10017 10023
imp 10024 89
imp 10025 89
imp 9797 10026
imp 10027 89
imp 10028 89
imp 391 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 9549 10037
imp 10010 10038
imp 4573 1672
all 10040
all 10041
imp 10042 9322
imp 10043 89
imp 10044 89
imp 391 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 9867 9389
imp 10054 89
imp 10055 89
imp 391 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 9606 10064
imp 10053 10065
all 10066
imp 9925 1546
imp 10068 89
imp 10069 89
imp 391 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 9648 10078
imp 9677 10079
all 10080
all 10081
imp 533 4368
all 10083
all 10084
imp 10085 1499
imp 10086 89
imp 10087 89
imp 391 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
* 1601 534
* 5 10097
s 10098
+ 10099 1
= 10100 402
imp 10101 89
all 10102
imp 10103 89
+ 407 10098
= 127 10105
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 10104 10110
imp 10111 89
imp 326 10112
imp 533 10113
all 10114
all 10115
imp 10116 1546
imp 10117 89
imp 10118 89
imp 391 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 580 10127
imp 10096 10128
all 10129
all 10130
all 10131
spec 1563 883 2007
spec 10132 930 10133
spec 10082 1792 10134
spec 10067 663 10135
spec 10039 482 10136
mp 1791 10137 2007
mp 1878 10138 2007
mp 9767 9996 10139
mp 6415 9722 10140
imp 1605 9253
all 10142
all 10143
s 6339
+ 10145 1
= 10146 1631
imp 10147 89
all 10148
imp 10149 89
+ 1636 6339
= 17 10151
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 10150 10156
imp 10157 89
imp 10158 89
imp 10144 10159
imp 10160 89
imp 10161 89
imp 391 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 4429 4415
imp 10171 89
imp 10172 89
imp 391 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 4352 9349
all 10182
all 10183
imp 10184 9269
imp 10185 89
imp 10186 89
imp 391 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
* 945 112
s 10196
+ 10197 1
= 10198 4374
imp 10199 89
all 10200
imp 10201 89
+ 4379 10196
= 17 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 10202 10208
imp 10209 89
imp 10210 89
imp 6604 10211
imp 10212 89
imp 10213 89
imp 391 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10195 10222
imp 10181 10223
imp 4650 9322
imp 10225 89
imp 10226 89
imp 391 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 4573 9433
all 10236
all 10237
imp 10238 9365
imp 10239 89
imp 10240 89
imp 391 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 6839 9389
imp 10250 89
imp 10251 89
imp 391 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10249 10260
imp 10235 10261
all 10262
* 5 7046
s 10264
+ 10265 1
= 10266 402
imp 10267 89
all 10268
imp 10269 89
+ 407 10264
= 127 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 10270 10276
imp 10277 89
imp 326 10278
imp 533 10279
all 10280
all 10281
imp 10282 569
imp 10283 89
imp 10284 89
imp 391 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 533 7063
all 10294
all 10295
imp 10296 1546
imp 10297 89
imp 10298 89
imp 391 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10293 10307
imp 10096 10308
all 10309
all 10310
* 4348 534
* 5 10312
s 10313
+ 10314 1
= 10315 402
imp 10316 89
all 10317
imp 10318 89
+ 407 10313
= 127 10320
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
imp 10319 10325
imp 10326 89
imp 326 10327
imp 533 10328
all 10329
all 10330
imp 10331 1546
imp 10332 89
imp 10333 89
imp 391 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 580 10342
imp 9906 10343
all 10344
all 10345
all 10346
spec 1563 809 2007
spec 10347 6465 10348
spec 10311 1792 10349
spec 10263 642 10350
spec 10224 1511 10351
mp 1747 10352 2007
imp 9524 9269
imp 10354 89
imp 10355 89
imp 391 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10184 10026
imp 10365 89
imp 10366 89
imp 391 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 10364 10375
imp 10010 10376
imp 9581 9365
imp 10378 89
imp 10379 89
imp 391 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10238 9389
imp 10389 89
imp 10390 89
imp 391 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10388 10399
imp 10053 10400
all 10401
imp 9623 569
imp 10403 89
imp 10404 89
imp 391 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10282 1546
imp 10414 89
imp 10415 89
imp 391 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10413 10424
imp 9677 10425
all 10426
all 10427
spec 10132 945 10133
spec 10428 1792 10429
spec 10402 663 10430
spec 10377 534 10431
mp 1791 10432 2007
mp 1835 10433 2007
mp 10170 10353 10434
mp 6366 10141 10435
mp 1891 10436 2007
+ 396 259
= 10438 930
* 396 259
= 10440 0
imp 2244 631
imp 10442 89
imp 10441 10443
imp 10444 89
imp 10445 89
imp 10439 10446
imp 10447 89
* 396 1
* 259 1
+ 10449 10450
* 930 1
= 10451 10452
* 10449 10450
= 10454 0
= 10450 0
imp 2244 10456
imp 10457 89
imp 10455 10458
imp 10459 89
imp 10460 89
imp 10453 10461
imp 10462 89
imp 10448 10463
+ 482 5
= 10465 945
* 482 5
= 10467 0
imp 2443 236
imp 10469 89
imp 10468 10470
imp 10471 89
imp 10472 89
imp 10466 10473
imp 10474 89
* 482 1
+ 10476 59
* 945 1
= 10477 10478
* 10476 59
= 10480 0
imp 2443 981
imp 10482 89
imp 10481 10483
imp 10484 89
imp 10485 89
imp 10479 10486
imp 10487 89
imp 10475 10488
all 10489
= 18 883
imp 2641 236
imp 10492 89
imp 234 10493
imp 10494 89
imp 10495 89
imp 10491 10496
imp 10497 89
* 883 1
= 77 10499
imp 2641 981
imp 10501 89
imp 1575 10502
imp 10503 89
imp 10504 89
imp 10500 10505
imp 10506 89
imp 10498 10507
all 10508
all 10509
imp 780 236
imp 10511 89
imp 234 10512
imp 10513 89
imp 10514 89
imp 1565 10515
imp 10516 89
imp 780 981
imp 10518 89
imp 1575 10519
imp 10520 89
imp 10521 89
imp 1573 10522
imp 10523 89
imp 10517 10524
all 10525
all 10526
all 10527
spec 1587 396 2007
spec 10528 775 10529
spec 10510 259 10530
spec 10490 127 10531
spec 10464 1901 10532
mp 1894 10533 2007
mp 6317 10437 10534
= 6023 775
= 1531 0
imp 2244 635
imp 10538 89
imp 10537 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
+ 6117 1045
* 775 1
= 10545 10546
* 6117 1045
= 10548 0
= 1045 0
imp 2244 10550
imp 10551 89
imp 10549 10552
imp 10553 89
imp 10554 89
imp 10547 10555
imp 10556 89
imp 10544 10557
= 1271 930
* 259 5
= 10560 0
imp 10561 10470
imp 10562 89
imp 10563 89
imp 10559 10564
imp 10565 89
+ 10450 59
= 10567 10452
* 10450 59
= 10569 0
imp 10570 10483
imp 10571 89
imp 10572 89
imp 10568 10573
imp 10574 89
imp 10566 10575
all 10576
= 18 945
imp 10578 10496
imp 10579 89
= 77 10478
imp 10581 10505
imp 10582 89
imp 10580 10583
all 10584
all 10585
spec 10528 637 10529
spec 10586 112 10587
spec 10577 17 10588
spec 10558 1903 10589
mp 1897 10590 2007
mp 6304 10535 10591
= 18 637
imp 2244 236
imp 10594 89
imp 234 10595
imp 10596 89
imp 10597 89
imp 10593 10598
imp 10599 89
* 637 1
= 77 10601
imp 2244 981
imp 10603 89
imp 1575 10604
imp 10605 89
imp 10606 89
imp 10602 10607
imp 10608 89
imp 10600 10609
= 135 775
= 148 0
imp 10612 10470
imp 10613 89
imp 10614 89
imp 10611 10615
imp 10616 89
+ 1045 59
= 10618 10546
* 1045 59
= 10620 0
imp 10621 10483
imp 10622 89
imp 10623 89
imp 10619 10624
imp 10625 89
imp 10617 10626
all 10627
= 18 930
imp 10629 10496
imp 10630 89
= 77 10452
imp 10632 10505
imp 10633 89
imp 10631 10634
all 10635
all 10636
spec 10528 642 10529
spec 10637 5 10638
spec 10628 1 10639
spec 10610 1511 10640
mp 1900 10641 2007
mp 6291 10592 10642
mp 1912 10643 2007
intro 10644
intro 10645
intro 10646
intro 10647
intro 10648
intro 10649
intro 10650
intro 10651
intro 10652
intro 10653
intro 10654
intro 10655
intro 10656
intro 10657
intro 10658
intro 10659
intro 10660
gen 10661
gen 10662
gen 10663
gen 10664
gen 10665
gen 10666
gen 10667
gen 10668
gen 10669
gen 10670
gen 10671
gen 10672
gen 10673
gen 10674
gen 10675
gen 10676
gen 10677
gen 10678
gen 10679
intro 10680
gen 10681
mp 1950 6278 10682
intro 10683
+ 148 69
= 10685 1
* 127 5
= 64 10687
= 1 969
refl 18
law 10690
subst 10689 18 112 2007 10691
refl 1045
law 10693
subst 10688 112 18 10692 10694
* 1 17
+ 64 10696
* 969 5
= 1 10698
= 10698 1
+ 5 17
* 10701 1
* 6076 5
= 10703 1
+ 59 70
+ 69 148
= 10706 1
+ 64 70
* 5 17
+ 10709 148
+ 10709 1
= 10710 10711
= 1045 581
spec 66 17 2007
spec 10713 1 10714
refl 10708
law 10716
subst 10712 70 10696 10715 10717
+ 1 148
= 10706 10719
= 70 10696
spec 66 5 2007
spec 10721 1 10722
refl 10705
law 10724
subst 10720 59 64 10723 10725
subst 10707 10708 10697 10718 10726
* 6076 1
+ 70 1045
= 10728 10729
* 135 1
= 10731 10618
all 10732
spec 80 5 2007
spec 10733 17 10734
spec 10730 1 10735
subst 10704 10705 10697 10727 10736
= 10698 64
+ 1 112
= 113 10739
spec 15 17 2007
spec 10740 5 10741
refl 76
law 10743
subst 10738 18 10701 10742 10744
subst 10700 10702 10697 10737 10745
subst 10699 76 10697 10746 10744
+ 10696 64
* 5 112
+ 10749 1
+ 1 10749
= 10750 10751
spec 15 10696 2007
spec 10752 64 10753
+ 10696 59
+ 10749 69
= 10756 10750
refl 10755
law 10758
subst 10757 59 64 10723 10759
+ 1 69
= 10685 10761
refl 77
law 10763
subst 10762 70 10696 10715 10764
subst 10686 10755 10748 10760 10765
subst 10686 10748 10697 10754 10766
subst 10686 10697 76 10747 10767
subst 10686 76 1045 10695 10768
mp 1573 2007 10769
* 148 69
= 10771 1
* 1 1
* 69 10773
* 1 1160
= 10775 0
= 1 971
refl 69
law 10778
subst 10777 69 0 2007 10779
spec 49 10773 2007
subst 10776 0 69 10780 10781
* 1 10709
* 1 10783
* 971 1160
= 1 10785
= 10785 1
* 10709 10773
* 17 112
* 10789 1160
= 10790 1
* 1 10696
* 5 10792
* 5 10749
* 17 10794
= 10795 1
* 5 10696
* 1 10797
* 17 10749
* 5 10799
= 10800 59
= 10799 1
* 64 17
* 10709 1
* 5 70
= 10804 10805
spec 86 1 2007
spec 85 5 10807
spec 10806 17 10808
* 59 17
* 69 112
= 10811 581
refl 10810
law 10813
subst 10812 59 64 10723 10814
= 1 10811
* 148 1
* 112 59
= 10817 10818
all 10819
spec 86 5 2007
spec 10820 1 10821
spec 84 17 10822
subst 10816 10810 10797 10823 10814
subst 10802 10810 10803 10815 10824
subst 10802 10803 10783 10809 10825
refl 10798
law 10827
subst 10801 10797 10783 10826 10828
* 64 10696
spec 10806 10696 10808
* 59 10696
* 69 10749
* 1 10749
= 10833 10834
refl 10832
law 10836
subst 10835 59 64 10723 10837
= 1 10833
spec 84 10696 10822
subst 10839 10832 10793 10840 10837
subst 10796 10832 10830 10838 10841
subst 10796 10830 10798 10831 10842
subst 10796 10798 10784 10829 10843
* 17 10773
* 5 10845
* 112 1160
* 17 10847
= 10848 70
= 10847 1
* 1 70
* 5 148
= 10852 59
refl 10851
law 10854
subst 10853 70 10696 10715 10855
* 10696 1
* 10749 1
* 5 1045
= 10858 10859
spec 85 17 10807
spec 10860 1 10861
* 70 1
* 148 5
= 10864 64
refl 10863
law 10866
subst 10865 70 10696 10715 10867
= 1 10864
* 10687 1
* 127 59
= 10870 10871
all 10872
spec 86 17 2007
spec 10873 1 10874
spec 10819 1 10875
subst 10869 10863 10845 10876 10867
subst 10850 10863 10857 10868 10877
subst 10850 10857 10851 10862 10878
subst 10850 10851 10792 10856 10879
refl 10846
law 10881
subst 10849 10845 10792 10880 10882
* 10789 1
* 17 1045
= 10884 10885
spec 10820 17 10821
spec 10886 10773 10887
subst 10791 10846 10793 10883 10888
subst 10791 10793 10784 10844 10889
= 10785 10775
spec 10713 5 10714
refl 10774
law 10893
subst 10891 69 10709 10892 10894
subst 10787 10788 10784 10890 10895
subst 10786 10774 10784 10896 10894
* 10696 64
* 10749 10709
= 10899 1
* 17 64
* 1 10901
* 112 10709
* 5 10903
= 10904 59
= 10903 1
* 1 69
* 5 971
= 10908 59
refl 10907
law 10910
subst 10909 69 10709 10892 10911
* 10696 5
spec 10860 5 10861
* 70 5
* 148 17
= 10916 10696
refl 10915
law 10918
subst 10917 70 10696 10715 10919
= 1 10916
spec 10819 5 10875
subst 10921 10915 10901 10922 10919
subst 10906 10915 10913 10920 10923
subst 10906 10913 10907 10914 10924
subst 10906 10907 10783 10912 10925
refl 10902
law 10927
subst 10905 10901 10783 10926 10928
spec 10860 64 10861
subst 10900 10902 10784 10929 10930
* 10696 59
* 10749 69
= 10933 10858
refl 10932
law 10935
subst 10934 59 64 10723 10936
= 10771 10907
refl 1574
law 10939
subst 10938 70 10696 10715 10940
subst 10772 10932 10898 10937 10941
subst 10772 10898 10784 10931 10942
subst 10772 10784 10774 10897 10943
subst 10772 10774 0 10782 10944
mp 1575 2007 10945
= 64 0
mp 633 2007 2007
refl 5
law 10949
subst 1063 5 0 10948 10950
spec 49 1 2007
subst 10947 0 5 10951 10952
intro 10953
mp 1576 10946 10954
intro 10955
mp 1579 10770 10956
intro 10957
intro 10958
mp 1566 2007 2007
intro 10960
intro 10961
mp 1568 2007 10962
intro 10963
dne 10964
mp 1566 10959 10965
intro 10966
mp 234 2007 2007
intro 10968
intro 10969
mp 1568 2007 10970
intro 10971
dne 10972
mp 234 10967 10973
intro 10974
mp 1569 2007 2007
intro 10976
intro 10977
mp 1571 2007 10978
intro 10979
dne 10980
mp 1569 10975 10981
intro 10982
mp 1565 2007 2007
intro 10984
intro 10985
mp 1571 2007 10986
intro 10987
dne 10988
mp 1565 10983 10989
intro 10990
mp 1572 10991 2007
intro 10992
gen 10993
gen 10994
gen 10995
gen 10996
gen 10997
mp 1588 10684 10998
intro 10999
= 169 937
imp 11001 89
all 11002
imp 11003 89
imp 11004 707
all 11005
all 11006
s 260
* 11008 5
s 11009
= 258 11010
imp 11011 89
all 11012
imp 11013 89
* 1 11010
+ 11015 127
= 17 11016
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 11014 11021
imp 11022 89
imp 11023 89
imp 11007 11024
imp 11025 89
imp 11026 89
imp 391 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11004 550
all 11036
all 11037
= 420 11010
imp 11039 89
all 11040
imp 11041 89
+ 11015 112
= 17 11043
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 11042 11048
imp 11049 89
imp 11050 89
imp 11038 11051
imp 11052 89
imp 11053 89
imp 391 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11004 1527
all 11063
all 11064
= 1533 11010
imp 11066 89
all 11067
imp 11068 89
+ 11015 1531
= 17 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 11069 11075
imp 11076 89
imp 11077 89
imp 11065 11078
imp 11079 89
imp 11080 89
imp 391 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11062 11089
imp 11035 11090
all 11091
all 11092
imp 1561 11093
all 11094
imp 395 550
all 11096
all 11097
= 258 378
imp 11099 89
all 11100
imp 11101 89
+ 383 127
= 17 11103
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 11102 11108
imp 11109 89
imp 11110 89
imp 11098 11111
imp 11112 89
imp 11113 89
imp 391 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 395 498
all 11123
all 11124
imp 11125 433
imp 11126 89
imp 11127 89
imp 391 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
* 5 1901
s 11137
+ 11138 1
= 11139 402
imp 11140 89
all 11141
imp 11142 89
+ 407 11137
= 127 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 11143 11149
imp 11150 89
imp 326 11151
imp 395 11152
all 11153
all 11154
= 1533 378
imp 11156 89
all 11157
imp 11158 89
+ 383 1531
= 17 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 11159 11165
imp 11166 89
imp 11167 89
imp 11155 11168
imp 11169 89
imp 11170 89
imp 391 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11136 11179
imp 11122 11180
all 11181
all 11182
ind 1561
imp 395 1527
all 11185
all 11186
imp 11187 433
imp 11188 89
imp 11189 89
imp 391 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
= 1 69
= 64 51
imp 395 707
all 11201
all 11202
imp 11203 433
imp 11204 89
imp 11205 89
imp 391 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 445
spec 447 112 2007
spec 11215 5 11216
mp 11122 11217 2007
subst 1063 5 51 11218 10950
= 55 51
= 1 5
imp 11098 433
imp 11222 89
imp 11223 89
imp 391 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 445
spec 447 17 2007
spec 11233 1 11234
mp 11136 11235 2007
refl 1
law 11237
subst 11221 1 51 11236 11238
subst 11220 51 1 11239 6035
subst 11200 51 5 11219 11240
refl 59
law 11242
subst 11199 59 51 11241 11243
spec 1114 971 2007
subst 11198 51 59 11244 11245
intro 11246
intro 11247
gen 11248
gen 11249
mp 11183 11184 11250
= 169 534
imp 11252 89
all 11253
imp 11254 89
imp 11255 658
all 11256
all 11257
* 477 5
s 11259
= 420 11260
imp 11261 89
all 11262
imp 11263 89
* 1 11260
+ 11265 112
= 17 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 11264 11271
imp 11272 89
imp 11273 89
imp 11258 11274
imp 11275 89
imp 11276 89
imp 391 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
* 1 259
= 17 11286
imp 11287 89
imp 11285 11288
imp 11289 89
imp 11290 89
all 11291
= 169 2468
imp 11293 89
all 11294
imp 11295 89
imp 11296 658
all 11297
all 11298
s 477
* 11300 5
s 11301
= 420 11302
imp 11303 89
all 11304
imp 11305 89
* 1 11302
+ 11307 112
= 17 11308
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
imp 11306 11313
imp 11314 89
imp 11315 89
imp 11299 11316
imp 11317 89
imp 11318 89
imp 391 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
= 169 663
imp 11328 89
all 11329
imp 11330 89
imp 11331 2212
all 11332
all 11333
* 937 5
s 11335
= 420 11336
imp 11337 89
all 11338
imp 11339 89
* 1 11336
+ 11341 112
= 17 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11340 11347
imp 11348 89
imp 11349 89
imp 11334 11350
imp 11351 89
imp 11352 89
imp 391 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
* 1 396
= 5 11362
imp 11363 89
imp 11361 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11327 11369
imp 481 2212
all 11371
all 11372
imp 11373 518
imp 11374 89
imp 11375 89
imp 391 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 533 2265
all 11385
all 11386
imp 11387 569
imp 11388 89
imp 11389 89
imp 391 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
* 1 482
= 5 11399
imp 11400 89
imp 11398 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11384 11406
all 11407
spec 591 127 2007
spec 11408 17 11409
spec 11370 5 11410
mp 11035 11411 2007
* 5 6682
s 11413
+ 11414 1
= 11415 402
imp 11416 89
all 11417
imp 11418 89
+ 407 11413
= 127 11420
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 11419 11425
imp 11426 89
imp 326 11427
imp 11296 11428
all 11429
all 11430
s 959
+ 11432 1
= 11433 11302
imp 11434 89
all 11435
imp 11436 89
+ 11307 959
= 17 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11437 11443
imp 11444 89
imp 11445 89
imp 11431 11446
imp 11447 89
imp 11448 89
imp 391 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11331 658
all 11458
all 11459
imp 11460 11350
imp 11461 89
imp 11462 89
imp 391 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 11288
imp 11472 89
imp 11473 89
all 11474
imp 11296 707
all 11476
all 11477
= 258 11302
imp 11479 89
all 11480
imp 11481 89
+ 11307 127
= 17 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11482 11488
imp 11489 89
imp 11490 89
imp 11478 11491
imp 11492 89
imp 11493 89
imp 391 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
= 169 664
imp 11503 89
all 11504
imp 11505 89
imp 11506 658
all 11507
all 11508
s 937
* 11510 5
s 11511
= 420 11512
imp 11513 89
all 11514
imp 11515 89
* 1 11512
+ 11517 112
= 17 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11516 11523
imp 11524 89
imp 11525 89
imp 11509 11526
imp 11527 89
imp 11528 89
imp 391 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
= 169 642
imp 11538 89
all 11539
imp 11540 89
imp 11541 2212
all 11542
all 11543
* 2468 5
s 11545
= 420 11546
imp 11547 89
all 11548
imp 11549 89
* 1 11546
+ 11551 112
= 17 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11550 11557
imp 11558 89
imp 11559 89
imp 11544 11560
imp 11561 89
imp 11562 89
imp 391 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 11364
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11537 11576
spec 11408 112 11409
spec 11577 5 11578
mp 11502 11579 2007
* 5 6437
s 11581
+ 11582 1
= 11583 402
imp 11584 89
all 11585
imp 11586 89
+ 407 11581
= 127 11588
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 11587 11593
imp 11594 89
imp 326 11595
imp 11506 11596
all 11597
all 11598
s 10440
+ 11600 1
= 11601 11512
imp 11602 89
all 11603
imp 11604 89
+ 11517 10440
= 17 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11605 11611
imp 11612 89
imp 11613 89
imp 11599 11614
imp 11615 89
imp 11616 89
imp 391 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
= 169 903
imp 11626 89
all 11627
imp 11628 89
* 5 6339
s 11630
+ 11631 1
= 11632 402
imp 11633 89
all 11634
imp 11635 89
+ 407 11630
= 127 11637
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 11636 11642
imp 11643 89
imp 326 11644
imp 11629 11645
all 11646
all 11647
s 2468
* 11649 5
s 11650
= 420 11651
imp 11652 89
all 11653
imp 11654 89
* 1 11651
+ 11656 112
= 17 11657
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 11655 11662
imp 11663 89
imp 11664 89
imp 11648 11665
imp 11666 89
imp 11667 89
imp 391 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
* 59 10440
= 1 1531
* 482 396
* 69 11679
= 581 11680
= 1 127
refl 112
law 11683
subst 11682 112 397 2007 11684
* 17 482
* 11686 1
= 11687 11680
refl 17
law 11689
subst 1039 17 11286 2007 11690
* 11686 397
= 11692 1
* 259 396
* 5 11694
* 1 11695
= 1 11680
= 11680 1
* 64 11694
spec 10806 11694 10808
* 64 10440
* 10709 11679
= 11702 10804
= 10476 11399
spec 66 396 2007
spec 11704 259 11705
refl 11701
law 11707
subst 11703 10440 11694 11706 11708
* 1 11679
= 11680 11710
refl 11677
law 11712
subst 11711 59 64 10723 11713
subst 11698 11701 11699 11709 11714
subst 11698 11699 11696 11700 11715
subst 11697 11677 11696 11716 11713
* 1 11694
* 5 11718
* 396 482
* 5 11720
* 17 11721
= 11722 1
* 59 11694
* 69 11720
* 1 11720
= 11725 11726
refl 11724
law 11728
subst 11727 59 64 10723 11729
= 1 11725
spec 84 11694 10822
subst 11731 11724 11719 11732 11729
subst 11723 11724 11699 11730 11733
subst 11723 11699 11696 11700 11734
* 396 11286
* 5 11736
* 482 397
* 17 11738
= 11739 70
= 11738 1
* 1 10440
* 5 11679
= 11743 59
refl 11742
law 11745
subst 11744 10440 11694 11706 11746
* 11362 259
* 483 1
* 5 10476
= 11749 11750
spec 85 396 10807
spec 11751 259 11752
* 10449 259
* 10467 396
= 11755 11362
spec 11704 1 11705
refl 11754
law 11758
subst 11756 10449 11362 11757 11759
= 1 11755
* 10467 1
* 482 59
= 11762 11763
* 534 5
* 11765 1
* 534 59
= 11766 11767
all 11768
spec 86 396 2007
spec 11769 1 11770
spec 11764 259 11771
subst 11761 11754 11736 11772 11759
subst 11741 11754 11748 11760 11773
subst 11741 11748 11742 11753 11774
subst 11741 11742 11718 11747 11775
refl 11737
law 11777
subst 11740 11736 11718 11776 11778
* 17 10476
= 11687 11780
spec 10820 396 10821
spec 11781 11286 11782
subst 11693 11737 11719 11779 11783
subst 11693 11719 11696 11735 11784
subst 11693 11696 11677 11717 11785
subst 11688 11286 17 11691 11786
subst 11681 397 112 11685 11787
refl 971
law 11789
subst 11678 971 11677 11788 11790
imp 11331 11596
all 11792
all 11793
= 1533 11336
imp 11795 89
all 11796
imp 11797 89
+ 11341 1531
= 17 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 11798 11804
imp 11805 89
imp 11806 89
imp 11794 11807
imp 11808 89
imp 11809 89
imp 391 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11541 11645
all 11819
all 11820
imp 11821 11560
imp 11822 89
imp 11823 89
imp 391 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
* 112 6682
s 11833
+ 11834 1
= 11835 11651
imp 11836 89
all 11837
imp 11838 89
+ 11656 11833
= 17 11840
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 11839 11845
imp 11846 89
imp 11847 89
imp 11648 11848
imp 11849 89
imp 11850 89
imp 391 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11832 11859
* 5 6605
s 11861
+ 11862 1
= 11863 402
imp 11864 89
all 11865
imp 11866 89
+ 407 11861
= 127 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 11867 11873
imp 11874 89
imp 326 11875
imp 596 11876
all 11877
all 11878
imp 11879 614
imp 11880 89
imp 11881 89
imp 391 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 481 11876
all 11891
all 11892
* 112 6437
s 11894
+ 11895 1
= 11896 504
imp 11897 89
all 11898
imp 11899 89
+ 509 11894
= 17 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
imp 11900 11906
imp 11907 89
imp 11908 89
imp 11893 11909
imp 11910 89
imp 11911 89
imp 391 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11890 11920
all 11921
spec 1482 10440 2007
spec 11922 127 11923
spec 11860 59 11924
= 258 11336
imp 11926 89
all 11927
imp 11928 89
+ 11341 127
= 17 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 11929 11935
imp 11936 89
imp 11937 89
imp 11334 11938
imp 11939 89
imp 11940 89
imp 391 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11541 2265
all 11950
all 11951
= 662 11546
imp 11953 89
all 11954
imp 11955 89
+ 11551 259
= 17 11957
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 11956 11962
imp 11963 89
imp 11964 89
imp 11952 11965
imp 11966 89
imp 11967 89
imp 391 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
* 259 112
s 11977
+ 11978 1
= 11979 11546
imp 11980 89
all 11981
imp 11982 89
+ 11551 11977
= 17 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11983 11989
imp 11990 89
imp 11991 89
imp 11821 11992
imp 11993 89
imp 11994 89
imp 391 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 11571 12003
imp 11976 12004
imp 641 2464
all 12006
all 12007
imp 12008 723
imp 12009 89
imp 12010 89
imp 391 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 641 2265
all 12020
all 12021
imp 12022 750
imp 12023 89
imp 12024 89
imp 391 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 641 11876
all 12034
all 12035
= 1533 666
imp 12037 89
all 12038
imp 12039 89
+ 671 1531
= 17 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 12040 12046
imp 12047 89
imp 12048 89
imp 12036 12049
imp 12050 89
imp 12051 89
imp 391 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 12033 12060
imp 12019 12061
all 12062
spec 12063 5 2007
spec 12005 1 12064
mp 11949 12065 2007
mp 11471 12066 2007
mp 11818 11925 12067
subst 11676 11677 971 11791 12068
intro 12069
mp 11287 2007 2007
intro 12071
intro 12072
mp 11472 2007 12073
intro 12074
dne 12075
mp 11287 12070 12076
intro 12077
mp 11471 2007 2007
intro 12079
intro 12080
mp 11472 2007 12081
intro 12082
dne 12083
mp 11471 12078 12084
intro 12085
mp 11473 12086 2007
mp 11625 2007 12087
intro 12088
gen 12089
mp 11475 11580 12090
intro 12091
dne 12092
intro 12093
mp 11289 2007 12073
intro 12095
dne 12096
mp 11287 12094 12097
intro 12098
mp 11285 2007 2007
intro 12100
intro 12101
mp 11289 2007 12102
intro 12103
dne 12104
mp 11285 12099 12105
intro 12106
mp 11290 12107 2007
mp 11457 2007 12108
intro 12109
gen 12110
mp 11292 11412 12111
intro 12112
dne 12113
intro 12114
intro 12115
gen 12116
gen 12117
intro 12118
gen 12119
mp 11095 11251 12120
gen 12121
gen 12122
mp 1564 11000 12123
intro 12124
* 127 396
s 12126
+ 12127 1
= 12128 11010
imp 12129 89
all 12130
imp 12131 89
+ 11015 12126
= 17 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12132 12138
imp 12139 89
imp 12140 89
imp 11038 12141
imp 12142 89
imp 12143 89
imp 391 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
* 259 482
s 12153
+ 12154 1
= 12155 11302
imp 12156 89
all 12157
imp 12158 89
+ 11307 12153
= 17 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 12159 12165
imp 12166 89
imp 12167 89
imp 11478 12168
imp 12169 89
imp 12170 89
imp 391 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
= 7 1196
imp 12180 89
all 12181
imp 12182 89
* 1 1196
+ 12184 5
= 396 12185
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 12183 12190
imp 12191 89
imp 12192 326
imp 11296 12193
all 12194
all 12195
imp 12196 89
imp 12167 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 1318 326
imp 11506 12205
all 12206
all 12207
imp 12208 89
imp 11525 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
* 17 127
= 663 1388
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 1386 12223
imp 12224 89
imp 12225 326
imp 596 12226
all 12227
all 12228
imp 12229 89
imp 613 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
all 12238
all 12239
spec 1411 5 2007
spec 12240 1 12241
spec 1409 280 12242
spec 12217 12218 12243
* 396 534
s 12245
+ 12246 1
= 12247 11512
imp 12248 89
all 12249
imp 12250 89
+ 11517 12245
= 17 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12251 12257
imp 12258 89
imp 12259 89
imp 11509 12260
imp 12261 89
imp 12262 89
imp 391 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 11629 2212
all 12272
all 12273
* 482 663
s 12275
+ 12276 1
= 12277 11651
imp 12278 89
all 12279
imp 12280 89
+ 11656 12275
= 17 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12281 12287
imp 12288 89
imp 12289 89
imp 12274 12290
imp 12291 89
imp 12292 89
imp 391 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
= 112 384
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 382 12306
imp 12307 89
= 259 319
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 317 12313
imp 12314 89
= 259 650
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 649 12320
imp 12321 89
imp 12315 12322
imp 11506 12323
all 12324
all 12325
= 112 12252
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
imp 12251 12331
imp 12332 89
imp 12333 89
imp 12326 12334
imp 12335 89
imp 12336 89
imp 12308 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
spec 12299 5 2007
spec 12340 1 2007
* 51 112
s 12345
= 376 12346
imp 12347 89
all 12348
imp 12349 89
* 1 12346
+ 12351 51
= 127 12352
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
imp 12350 12357
imp 12358 89
= 216 477
imp 12360 89
all 12361
imp 12362 89
= 216 937
imp 12364 89
all 12365
imp 12366 89
* 51 127
s 12368
= 7 12369
imp 12370 89
all 12371
imp 12372 89
* 1 12369
+ 12374 5
= 259 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12373 12380
imp 12381 89
* 51 17
s 12383
= 7 12384
imp 12385 89
all 12386
imp 12387 89
* 1 12384
+ 12389 5
= 112 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12388 12395
imp 12396 89
imp 12382 12397
imp 12367 12398
spec 12195 0 2007
spec 12399 51 12400
spec 452 259 2007
mp 12363 12401 12402
mp 12359 12403 2007
mp 391 2007 12404
= 5 482
imp 12406 89
* 400 259
s 12408
= 694 12409
imp 12410 89
all 12411
imp 12412 89
* 1 12409
+ 12414 692
= 396 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 12413 12420
imp 12421 89
+ 400 1
= 12423 2468
imp 12424 89
all 12425
imp 12426 89
+ 6166 1
= 12428 664
imp 12429 89
all 12430
imp 12431 89
* 6166 396
s 12433
= 7 12434
imp 12435 89
all 12436
imp 12437 89
* 1 12434
+ 12439 5
= 482 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 12438 12445
imp 12446 89
* 6166 127
s 12448
= 7 12449
imp 12450 89
all 12451
imp 12452 89
* 1 12449
+ 12454 5
= 259 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12453 12460
imp 12461 89
imp 12447 12462
imp 12432 12463
* 1 534
imp 1395 12192
imp 11629 12466
all 12467
spec 12468 6 2007
spec 12464 12465 12469
= 420 5
imp 12471 89
all 12472
imp 12473 89
= 12428 6
imp 12475 89
all 12476
imp 12477 89
imp 12474 12478
spec 175 6 2007
spec 12479 482 12480
mp 11255 12481 2007
mp 12427 12470 12482
= 420 663
imp 12484 89
all 12485
imp 12486 89
* 280 396
s 12488
= 7 12489
imp 12490 89
all 12491
imp 12492 89
* 1 12489
+ 12494 5
= 482 12495
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 12493 12500
imp 12501 89
= 645 12434
imp 12503 89
all 12504
imp 12505 89
+ 12439 643
= 482 12507
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 12506 12512
imp 12513 89
imp 12502 12514
imp 12487 12515
* 400 482
s 12517
= 2199 12518
imp 12519 89
all 12520
imp 12521 89
* 1 12518
+ 12523 2197
= 534 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12522 12529
imp 12530 89
imp 1395 12531
imp 11541 12532
all 12533
spec 12534 5 2007
spec 12516 1 12535
mp 11255 12536 2007
all 12468
= 169 857
imp 12539 89
all 12540
imp 12541 89
imp 12542 1428
all 12543
all 12544
= 420 664
imp 12546 89
all 12547
imp 12548 89
imp 367 12502
imp 12549 12550
imp 12545 12551
= 169 807
imp 12553 89
all 12554
imp 12555 89
* 168 663
s 12557
= 7 12558
imp 12559 89
all 12560
imp 12561 89
* 1 12558
+ 12563 5
= 642 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12562 12569
imp 12570 89
imp 12571 1395
imp 12556 12572
all 12573
all 12574
imp 12192 1395
imp 11629 12576
imp 12575 12577
all 12578
* 168 642
s 12580
= 7 12581
imp 12582 89
all 12583
imp 12584 89
* 1 12581
+ 12586 5
= 637 12587
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 12585 12592
imp 12593 89
imp 12594 1427
imp 1303 12595
all 12596
all 12597
imp 1318 1427
imp 1435 12599
imp 12598 12600
all 12601
all 12602
* 168 637
s 12604
= 7 12605
imp 12606 89
all 12607
imp 12608 89
* 1 12605
+ 12610 5
= 775 12611
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 12609 12616
imp 12617 89
= 642 1311
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 1309 12623
imp 12624 89
imp 12618 12625
imp 1303 12626
all 12627
all 12628
= 534 1359
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
imp 1357 12634
imp 12635 89
imp 12636 12571
imp 1435 12637
imp 12629 12638
all 12639
all 12640
all 12641
* 168 775
s 12643
= 7 12644
imp 12645 89
all 12646
imp 12647 89
* 1 12644
+ 12649 5
= 930 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12648 12655
imp 12656 89
imp 12657 1318
imp 1303 12658
all 12659
all 12660
imp 1442 12594
imp 1435 12662
imp 12661 12663
all 12664
all 12665
all 12666
all 12667
= 945 1420
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
imp 1418 12673
imp 12674 89
imp 12675 1318
imp 1303 12676
all 12677
all 12678
= 775 1311
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 1309 12684
imp 12685 89
imp 1442 12686
imp 1435 12687
imp 12679 12688
all 12689
all 12690
all 12691
all 12692
all 12693
spec 1451 259 2007
spec 12694 127 12695
spec 12668 112 12696
spec 12642 17 12697
spec 12603 937 12698
spec 12579 5 12699
spec 12552 1 12700
mp 12538 12701 2007
mp 11296 12702 2007
mp 326 12703 2007
mp 12192 12537 12704
mp 12422 12483 12705
intro 12706
= 25 534
imp 12708 89
all 12709
imp 12710 89
imp 235 89
imp 12712 12474
imp 121 12713
spec 210 5 2007
spec 12714 482 12715
= 420 6
imp 12717 89
all 12718
imp 12719 89
imp 12720 121
spec 1129 5 2007
spec 12721 482 12722
mp 11296 12723 2007
mp 12711 12716 12724
mp 12407 12725 2007
mp 11255 12707 12726
mp 706 2007 12727
intro 12728
* 17 642
s 12730
+ 12731 1
s 6
* 12733 127
s 12734
= 12732 12735
imp 12736 89
all 12737
imp 12738 89
* 1 12735
+ 12740 12730
= 259 12741
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 12739 12746
imp 12747 89
subst 1063 5 482 2007 10950
s 664
* 12750 127
s 12751
= 645 12752
imp 12753 89
all 12754
imp 12755 89
* 1 12752
+ 12757 643
= 259 12758
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 12756 12763
imp 12764 89
* 2468 112
s 12766
= 7 12767
imp 12768 89
all 12769
imp 12770 89
* 1 12767
+ 12772 5
= 127 12773
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
imp 12771 12778
imp 12779 89
= 938 12767
imp 12781 89
all 12782
imp 12783 89
+ 12772 482
= 127 12785
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 12784 12790
imp 12791 89
* 664 127
s 12793
= 2469 12794
imp 12795 89
all 12796
imp 12797 89
* 1 12794
+ 12799 534
= 259 12800
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 12798 12805
imp 12806 89
= 7 12794
imp 12808 89
all 12809
imp 12810 89
+ 12799 5
= 259 12812
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 12811 12817
imp 12818 89
= 482 1
imp 12819 12820
imp 12807 12821
* 903 259
s 12823
= 169 12824
imp 12825 89
all 12826
imp 12827 89
* 1 12824
+ 12829 17
= 396 12830
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 12828 12835
imp 12836 89
= 7 12824
imp 12838 89
all 12839
imp 12840 89
+ 12829 5
= 396 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12841 12847
imp 12848 89
imp 12849 104
imp 12837 12850
all 12851
= 169 12489
imp 12853 89
all 12854
imp 12855 89
+ 12494 17
= 482 12857
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
imp 12856 12862
imp 12863 89
imp 12502 104
imp 12864 12865
all 12866
all 12867
= 534 348
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 346 12873
imp 12874 89
= 534 360
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 359 12880
imp 12881 89
imp 12882 104
imp 12875 12883
all 12884
all 12885
all 12886
spec 373 112 2007
spec 12887 17 12888
spec 12868 482 12889
spec 12852 396 12890
spec 12822 1 12891
* 2468 259
s 12893
= 938 12894
imp 12895 89
all 12896
imp 12897 89
* 1 12894
+ 12899 482
= 396 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 12898 12905
imp 12906 89
= 2469 2468
imp 12908 89
all 12909
imp 12910 89
= 2666 664
imp 12912 89
all 12913
imp 12914 89
* 664 396
s 12916
= 7 12917
imp 12918 89
all 12919
imp 12920 89
* 1 12917
+ 12922 5
= 482 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 12921 12928
imp 12929 89
imp 12930 12819
imp 12915 12931
spec 12468 482 2007
spec 12932 396 12933
spec 92 937 2007
mp 12911 12934 12935
mp 12907 12936 2007
mp 12792 12892 12937
= 169 1236
imp 12939 89
all 12940
imp 12941 89
* 1 1236
+ 12943 17
= 259 12944
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 12942 12949
imp 12950 89
subst 12951 5 482 2007 2007
mp 12780 12938 12952
subst 12765 396 1 12953 2007
subst 12748 482 5 12749 12954
mp 706 2007 12955
intro 12956
mp 12407 12729 12957
intro 12958
dne 12959
intro 12960
intro 12961
gen 12962
gen 12963
mp 11478 2007 12964
mp 12167 12965 2007
intro 12966
mp 12170 12405 12967
intro 12968
mp 12173 12344 12969
intro 12970
mp 12342 12343 12971
intro 12972
intro 12973
mp 12196 2007 2007
intro 12975
intro 12976
mp 12198 2007 12977
intro 12978
dne 12979
mp 12196 12974 12980
intro 12981
mp 12167 2007 2007
intro 12983
intro 12984
mp 12198 2007 12985
intro 12986
dne 12987
mp 12167 12982 12988
intro 12989
mp 12199 12990 2007
mp 12301 2007 12991
intro 12992
gen 12993
mp 12201 2007 12994
intro 12995
dne 12996
mp 12271 2007 12997
intro 12998
gen 12999
mp 12204 12244 13000
intro 13001
dne 13002
intro 13003
mp 613 2007 2007
intro 13005
intro 13006
mp 615 2007 13007
intro 13008
dne 13009
mp 613 13004 13010
intro 13011
mp 599 2007 2007
intro 13013
intro 13014
mp 615 2007 13015
intro 13016
dne 13017
mp 599 13012 13018
intro 13019
mp 616 2007 2007
intro 13021
intro 13022
mp 618 2007 13023
intro 13024
dne 13025
mp 616 13020 13026
intro 13027
mp 391 2007 2007
intro 13029
intro 13030
mp 618 2007 13031
intro 13032
dne 13033
mp 391 13028 13034
intro 13035
mp 619 13036 2007
mp 12179 2007 13037
intro 13038
gen 13039
mp 621 2007 13040
intro 13041
dne 13042
mp 12152 2007 13043
intro 13044
gen 13045
mp 624 2007 13046
intro 13047
dne 13048
intro 13049
gen 13050
gen 13051
gen 13052
mp 1483 12125 13053
intro 13054
* 280 482
s 13056
= 7 13057
imp 13058 89
all 13059
imp 13060 89
* 1 13057
+ 13062 5
= 534 13063
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 13061 13068
imp 13069 89
imp 13070 89
all 13071
imp 1427 89
all 13073
imp 13074 89
= 642 319
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 317 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
all 13085
spec 475 396 2007
spec 13086 259 13087
spec 13075 5 13088
= 169 13057
imp 13090 89
all 13091
imp 13092 89
+ 13062 17
= 534 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 13093 13099
imp 13100 89
* 257 534
s 13102
= 7 13103
imp 13104 89
all 13105
imp 13106 89
* 1 13103
+ 13108 5
= 663 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13107 13114
imp 13115 89
= 169 1199
imp 13117 89
all 13118
imp 13119 89
* 1 1199
+ 13121 17
= 396 13122
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 13120 13127
imp 13128 89
= 7 1199
imp 13130 89
all 13131
imp 13132 89
+ 13121 5
= 396 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 13133 13139
imp 13140 89
* 257 396
s 13142
= 169 13143
imp 13144 89
all 13145
imp 13146 89
* 1 13143
+ 13148 17
= 482 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13147 13154
imp 13155 89
= 7 13143
imp 13157 89
all 13158
imp 13159 89
+ 13148 5
= 482 13161
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 13160 13166
imp 13167 89
imp 13168 104
imp 13156 13169
* 260 482
s 13171
= 169 13172
imp 13173 89
all 13174
imp 13175 89
* 1 13172
+ 13177 17
= 534 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13176 13183
imp 13184 89
= 7 13172
imp 13186 89
all 13187
imp 13188 89
+ 13177 5
= 534 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13189 13195
imp 13196 89
imp 13197 104
imp 13185 13198
all 13199
* 280 534
s 13201
= 169 13202
imp 13203 89
all 13204
imp 13205 89
* 1 13202
+ 13207 17
= 663 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13206 13213
imp 13214 89
= 7 13202
imp 13216 89
all 13217
imp 13218 89
+ 13207 5
= 663 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13219 13225
imp 13226 89
imp 13227 104
imp 13215 13228
all 13229
all 13230
= 642 348
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
imp 346 13236
imp 13237 89
= 642 360
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 359 13243
imp 13244 89
imp 13245 104
imp 13238 13246
all 13247
all 13248
all 13249
spec 373 259 2007
spec 13250 127 13251
spec 13231 17 13252
spec 13200 1 13253
spec 13170 5 13254
= 420 127
imp 13256 89
all 13257
imp 13258 89
= 258 259
imp 13260 89
all 13261
imp 13262 89
imp 13116 13168
imp 13263 13264
imp 596 12572
all 13266
spec 13267 17 2007
spec 13265 1 13268
mp 13259 13269 2007
mp 13070 13270 2007
mp 13141 13255 13271
mp 13129 13272 2007
subst 13116 1 5 13273 2007
mp 13101 2007 13274
intro 13275
gen 13276
mp 13072 13089 13277
intro 13278
dne 13279
intro 13280
intro 13281
intro 13282
gen 13283
gen 13284
gen 13285
gen 13286
gen 13287
gen 13288
gen 13289
mp 1452 13055 13290
intro 13291
imp 1183 1145
imp 224 13293
all 13294
+ 2804 1
= 13296 5
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
imp 13295 13301
imp 13302 89
imp 13303 89
imp 224 13304
imp 13305 89
imp 13306 89
all 13307
+ 396 112
+ 13309 1
= 13310 5
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 1148 13315
imp 13316 89
imp 13317 89
imp 224 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
spec 1158 113 2007
spec 13323 5 13324
imp 1427 326
imp 533 13326
all 13327
all 13328
imp 13329 89
imp 1498 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 1395 1366
imp 596 13339
all 13340
all 13341
imp 13342 89
all 13343
+ 259 1
= 13345 5
imp 13346 89
all 13347
imp 13348 89
imp 2999 89
all 13350
imp 13351 89
imp 13352 1145
imp 224 13353
all 13354
+ 396 1
= 13356 5
imp 13357 89
all 13358
imp 13359 89
imp 1427 1366
imp 533 13361
all 13362
all 13363
imp 13364 89
all 13365
imp 13366 89
imp 13360 13367
imp 13355 13368
imp 224 13369
+ 482 1
= 13371 5
imp 13372 89
all 13373
imp 13374 89
imp 12571 1366
imp 1303 13376
all 13377
all 13378
imp 13379 89
all 13380
imp 13381 89
imp 13375 13382
imp 1148 13383
imp 224 13384
all 13385
+ 534 1
= 13387 5
imp 13388 89
all 13389
imp 13390 89
= 637 1311
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
imp 1309 13396
imp 13397 89
imp 13398 1366
imp 1303 13399
all 13400
all 13401
imp 13402 89
all 13403
imp 13404 89
imp 13391 13405
imp 1148 13406
imp 224 13407
all 13408
all 13409
spec 1379 127 2007
spec 13410 112 13411
spec 13386 17 13412
spec 13370 1 13413
mp 224 13414 2007
mp 13295 13415 2007
= 13345 2804
imp 13417 89
all 13418
imp 13419 89
= 13356 13309
imp 13421 89
all 13422
imp 13423 89
imp 13314 13360
imp 13424 13425
= 13371 17
imp 13427 89
all 13428
imp 13429 89
imp 108 13375
imp 13430 13431
all 13432
+ 127 5
spec 125 127 2007
spec 13433 13434 13435
spec 13426 1 13436
= 13434 13434
spec 13418 5 2007
refl 13434
law 13440
mp 13438 13439 13441
intro 13442
mp 13420 13437 13443
mp 13300 13444 2007
mp 13349 13416 13445
= 662 11260
imp 13447 89
all 13448
imp 13449 89
+ 11265 259
= 17 13451
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 13450 13456
imp 13457 89
imp 12571 326
imp 11255 13459
all 13460
all 13461
imp 13462 89
imp 13458 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
* 260 112
s 13472
= 258 13473
imp 13474 89
all 13475
imp 13476 89
* 1 13473
+ 13478 127
= 5 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13477 13484
imp 13485 89
= 127 12185
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 12183 13491
imp 13492 89
= 112 12185
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 12183 13498
imp 13499 89
imp 13493 13500
imp 533 13501
all 13502
all 13503
imp 13504 89
imp 13486 13505
imp 13506 89
imp 13507 89
all 13508
imp 13352 1231
imp 224 13510
all 13511
imp 3183 89
all 13513
imp 13514 89
imp 13515 1289
imp 224 13516
all 13517
* 477 127
s 13519
= 169 13520
imp 13521 89
all 13522
imp 13523 89
* 1 13520
+ 13525 17
= 5 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 13524 13531
imp 13532 89
= 259 1311
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 1309 13538
imp 13539 89
imp 13540 1325
imp 11255 13541
all 13542
all 13543
imp 13544 89
imp 13533 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 1141 13550
imp 13518 13551
imp 1044 13552
imp 1141 1187
imp 224 13554
all 13555
= 5 13122
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13120 13561
imp 13562 89
= 396 1388
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 1386 13568
imp 13569 89
= 112 1388
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 1386 13575
imp 13576 89
imp 13570 13577
imp 1303 13578
all 13579
all 13580
imp 13581 89
imp 13563 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 1183 13587
imp 13556 13588
imp 1179 13589
all 13590
spec 1341 1 2007
spec 1340 5 13592
spec 13591 112 13593
spec 13553 17 13594
mp 220 13595 2007
mp 13512 13596 2007
= 13310 17
imp 13598 89
all 13599
imp 13600 89
= 113 13309
imp 13602 89
all 13603
imp 13604 89
+ 482 127
= 128 13606
imp 13607 89
all 13608
imp 13609 89
+ 13606 1
= 13611 5
imp 13612 89
all 13613
imp 13614 89
imp 13615 1351
imp 13610 13616
= 13345 17
imp 13618 89
all 13619
imp 13620 89
imp 108 13349
imp 13621 13622
all 13623
spec 125 17 2007
spec 13624 2804 13625
spec 13617 5 13626
+ 17 259
= 13628 2804
spec 13603 259 2007
spec 10740 259 10741
mp 13629 13630 13631
intro 13632
mp 13605 13627 13633
mp 13601 13634 2007
mp 117 13597 13635
= 2216 11336
imp 13637 89
all 13638
imp 13639 89
+ 11341 396
= 17 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13640 13646
imp 13647 89
imp 12594 326
imp 11331 13649
all 13650
all 13651
imp 13652 89
imp 13648 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
spec 13659 1 2007
imp 1427 13500
imp 533 13663
all 13664
all 13665
imp 13666 89
imp 13486 13667
imp 13668 89
spec 13466 17 2007
mp 13486 2007 2007
= 420 534
imp 13672 89
all 13673
imp 13674 89
= 259 12495
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 12493 13680
imp 13681 89
= 127 12495
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 12493 13687
imp 13688 89
imp 13682 13689
imp 13675 13690
= 259 1388
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 1386 13696
imp 13697 89
imp 13570 13698
imp 11331 13699
all 13700
spec 13701 5 2007
spec 13691 1 13702
mp 533 13703 2007
* 280 663
s 13705
= 7 13706
imp 13707 89
all 13708
imp 13709 89
* 1 13706
+ 13711 5
= 642 13712
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13710 13717
imp 13718 89
imp 13719 13682
imp 13675 13720
imp 12594 13570
imp 11331 13722
all 13723
spec 13724 5 2007
spec 13721 1 13725
mp 533 13726 2007
mp 1427 13727 2007
mp 13493 13704 13728
intro 13729
intro 13730
gen 13731
gen 13732
mp 13666 13671 13733
intro 13734
mp 13669 13670 13735
intro 13736
mp 13468 13662 13737
intro 13738
intro 13739
mp 13504 2007 2007
intro 13741
intro 13742
mp 13506 2007 13743
intro 13744
dne 13745
mp 13504 13740 13746
intro 13747
intro 13671
intro 13749
mp 13506 2007 13750
intro 13751
dne 13752
mp 13486 13748 13753
intro 13754
mp 13507 13755 2007
mp 13661 2007 13756
intro 13757
gen 13758
mp 13509 13636 13759
intro 13760
dne 13761
mp 13471 2007 13762
intro 13763
gen 13764
mp 13344 13446 13765
intro 13766
dne 13767
intro 13768
mp 13300 2007 2007
intro 13770
intro 13771
mp 13302 2007 13772
intro 13773
dne 13774
mp 13300 13769 13775
intro 13776
mp 13295 2007 2007
intro 13778
intro 13779
mp 13302 2007 13780
intro 13781
dne 13782
mp 13295 13777 13783
intro 13784
mp 13303 2007 2007
intro 13786
intro 13787
mp 13305 2007 13788
intro 13789
dne 13790
mp 13303 13785 13791
intro 13792
mp 224 2007 2007
intro 13794
intro 13795
mp 13305 2007 13796
intro 13797
dne 13798
mp 224 13793 13799
intro 13800
mp 13306 13801 2007
mp 13338 2007 13802
intro 13803
gen 13804
mp 13308 13325 13805
intro 13806
dne 13807
gen 13808
gen 13809
gen 13810
gen 13811
mp 1412 13292 13812
intro 13813
= 169 127
imp 13815 89
all 13816
imp 13817 89
imp 1395 13500
imp 13818 13819
all 13820
all 13821
imp 13822 89
all 13823
imp 13824 89
imp 1141 13825
all 13826
imp 2411 89
all 13828
imp 13829 89
spec 13826 5 2007
spec 92 5 2007
mp 13830 13831 13832
intro 13833
= 169 257
imp 13835 89
all 13836
imp 13837 89
imp 13838 13819
all 13839
all 13840
imp 13841 89
all 13842
imp 13843 89
imp 1024 13844
imp 13826 13845
all 13846
= 2 17
imp 13848 89
all 13849
imp 13850 89
imp 395 1367
all 13852
all 13853
imp 13854 89
all 13855
imp 13856 89
imp 13851 13857
ind 13826
= 0 319
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 317 13864
imp 13865 89
imp 12192 13866
imp 395 13867
all 13868
all 13869
spec 13855 0 2007
= 169 17
imp 13872 89
all 13873
imp 13874 89
spec 181 5 2007
= 420 0
imp 13877 89
all 13878
imp 13879 89
imp 97 12474
imp 13880 13881
= 258 17
imp 13883 89
all 13884
imp 13885 89
= 258 5
imp 13887 89
all 13888
imp 13889 89
imp 108 13890
imp 13886 13891
all 13892
spec 125 6 2007
spec 13893 0 13894
spec 13882 5 13895
mp 395 13896 2007
spec 97 5 2007
mp 13851 13897 13898
mp 13875 13876 13899
intro 13900
dne 13901
intro 13902
intro 13903
gen 13904
gen 13905
mp 13870 13871 13906
intro 13907
intro 13908
mp 13858 13859 13909
mp 1141 2007 2007
imp 1427 1325
imp 6162 13912
all 13913
all 13914
imp 13915 89
all 13916
imp 13917 89
imp 12502 89
all 13919
imp 1395 89
all 13921
imp 13922 89
= 663 319
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 317 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
all 13933
spec 475 259 2007
spec 13934 127 13935
spec 13923 5 13936
imp 12571 13577
imp 481 13938
all 13939
all 13940
imp 13941 89
all 13942
imp 13943 89
* 257 259
s 13945
= 169 13946
imp 13947 89
all 13948
imp 13949 89
* 1 13946
+ 13951 17
= 5 13952
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 13950 13957
imp 13958 89
imp 13698 13577
imp 596 13960
all 13961
all 13962
imp 13963 89
imp 13959 13964
imp 13965 89
imp 13966 89
all 13967
= 216 259
imp 13969 89
all 13970
imp 13971 89
= 59 396
imp 13973 89
all 13974
imp 13975 89
imp 13352 13976
imp 224 13977
all 13978
* 260 396
s 13980
= 169 13981
imp 13982 89
all 13983
imp 13984 89
* 1 13981
+ 13986 17
= 5 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13985 13992
imp 13993 89
= 396 1420
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 1418 13999
imp 14000 89
= 112 1420
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 1418 14006
imp 14007 89
imp 14001 14008
imp 533 14009
all 14010
all 14011
imp 14012 89
imp 13994 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 13352 14018
imp 13979 14019
imp 13972 14020
= 216 396
imp 14022 89
all 14023
imp 14024 89
= 59 482
imp 14026 89
all 14027
imp 14028 89
imp 1141 14029
imp 224 14030
all 14031
= 5 13094
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 13093 14037
imp 14038 89
= 482 12564
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 12562 14044
imp 14045 89
= 112 12564
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 12562 14051
imp 14052 89
imp 14046 14053
imp 1303 14054
all 14055
all 14056
imp 14057 89
imp 14039 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 13515 14063
imp 14032 14064
imp 14025 14065
all 14066
= 534 1311
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
imp 1309 14072
imp 14073 89
imp 14074 1325
imp 1303 14075
all 14076
all 14077
imp 14078 89
imp 1299 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 1141 14084
imp 1292 14085
imp 1044 14086
all 14087
all 14088
spec 1341 5 2007
spec 14089 112 14090
spec 14067 17 14091
spec 14021 1 14092
mp 1179 14093 2007
imp 980 89
all 14095
imp 14096 89
imp 14097 13976
imp 224 14098
spec 14099 1 2007
mp 224 14100 2007
= 128 396
imp 14102 89
all 14103
imp 14104 89
= 25 259
imp 14106 89
all 14107
imp 14108 89
imp 13349 108
imp 14109 14110
spec 125 1 2007
spec 124 112 14112
spec 14111 259 14113
mp 1183 14114 2007
mp 14105 14115 2007
mp 13515 14101 14116
intro 14117
intro 14118
gen 14119
mp 1190 14094 14120
= 13371 127
imp 14122 89
all 14123
imp 14124 89
imp 13391 108
imp 12711 14126
spec 124 396 14112
spec 14127 112 14128
* 257 482
s 14130
= 7 14131
imp 14132 89
all 14133
imp 14134 89
* 1 14131
+ 14136 5
= 534 14137
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 14135 14142
imp 14143 89
imp 3405 89
all 14145
imp 14146 89
imp 14144 14147
imp 3589 89
all 14149
imp 14150 89
imp 1427 14151
all 14152
imp 1898 89
all 14154
imp 14155 89
imp 13082 14156
all 14157
all 14158
spec 1346 396 2007
spec 14159 259 14160
spec 14153 17 14161
spec 14148 1 14162
mp 12502 14163 2007
mp 14097 14129 14164
mp 14125 14165 2007
mp 1183 14121 14166
imp 12594 14008
imp 11004 14168
all 14169
all 14170
imp 14171 89
all 14172
imp 14173 89
spec 14172 1 2007
= 5 259
imp 14176 89
= 420 482
imp 14178 89
all 14179
imp 14180 89
= 396 13220
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 13219 14186
imp 14187 89
= 127 13220
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 13219 14193
imp 14194 89
imp 14188 14195
imp 14181 14196
= 259 12564
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 12562 14202
imp 14203 89
imp 14046 14204
imp 11255 14205
all 14206
spec 14207 5 2007
spec 14197 1 14208
mp 596 14209 2007
* 280 642
s 14211
= 7 14212
imp 14213 89
all 14214
imp 14215 89
* 1 14212
+ 14217 5
= 637 14218
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
imp 14216 14223
imp 14224 89
imp 14225 14188
imp 14181 14226
imp 12618 14046
imp 11255 14228
all 14229
spec 14230 5 2007
spec 14227 1 14231
mp 596 14232 2007
mp 12571 14233 2007
mp 13698 14210 14234
intro 14235
= 25 396
imp 14237 89
all 14238
imp 14239 89
spec 12714 259 12715
spec 12721 259 12722
mp 481 14242 2007
mp 14240 14241 14243
mp 14177 14244 2007
mp 596 14236 14245
mp 13577 2007 14246
intro 14247
* 6 534
s 14249
= 169 14250
imp 14251 89
all 14252
imp 14253 89
* 1 14250
+ 14255 17
= 127 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 14254 14261
imp 14262 89
subst 1063 5 259 2007 10950
* 477 663
s 14265
= 7 14266
imp 14267 89
all 14268
imp 14269 89
* 1 14266
+ 14271 5
= 642 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14270 14277
imp 14278 89
* 937 534
s 14280
= 7 14281
imp 14282 89
all 14283
imp 14284 89
* 1 14281
+ 14286 5
= 127 14287
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
imp 14285 14292
imp 14293 89
= 258 14266
imp 14295 89
all 14296
imp 14297 89
+ 14271 127
= 642 14299
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
imp 14298 14304
imp 14305 89
* 937 642
s 14307
= 662 14308
imp 14309 89
all 14310
imp 14311 89
* 1 14308
+ 14313 259
= 637 14314
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 14312 14319
imp 14320 89
= 7 14308
imp 14322 89
all 14323
imp 14324 89
+ 14313 5
= 637 14326
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 14325 14331
imp 14332 89
= 127 1
imp 14333 14334
imp 14321 14335
* 2468 637
s 14337
= 169 14338
imp 14339 89
all 14340
imp 14341 89
* 1 14338
+ 14343 17
= 775 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14342 14349
imp 14350 89
= 7 14338
imp 14352 89
all 14353
imp 14354 89
+ 14343 5
= 775 14356
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 14355 14361
imp 14362 89
imp 14363 104
imp 14351 14364
all 14365
* 280 775
s 14367
= 169 14368
imp 14369 89
all 14370
imp 14371 89
* 1 14368
+ 14373 17
= 930 14374
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 14372 14379
imp 14380 89
= 7 14368
imp 14382 89
all 14383
imp 14384 89
+ 14373 5
= 930 14386
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 14385 14391
imp 14392 89
imp 14393 104
imp 14381 14394
all 14395
all 14396
= 945 348
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 346 14402
imp 14403 89
= 945 360
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 359 14409
imp 14410 89
imp 14411 104
imp 14404 14412
all 14413
all 14414
all 14415
spec 373 663 2007
spec 14416 534 14417
spec 14397 259 14418
spec 14366 112 14419
spec 14336 1 14420
mp 14306 14421 2007
mp 14279 14422 2007
subst 14294 112 1 14423 2007
intro 14424
* 6 642
s 14426
= 169 14427
imp 14428 89
all 14429
imp 14430 89
* 1 14427
+ 14432 17
= 637 14433
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 14431 14438
imp 14439 89
= 1 396
refl 259
law 14442
subst 14441 259 5 14264 14443
subst 14440 5 259 14444 2007
mp 14279 14425 14445
subst 14263 259 5 14264 14446
mp 13577 2007 14447
intro 14448
mp 14177 14248 14449
intro 14450
dne 14451
intro 14452
intro 14453
gen 14454
gen 14455
mp 13941 14175 14456
intro 14457
intro 14458
mp 13963 2007 2007
intro 14460
intro 14461
mp 13965 2007 14462
intro 14463
dne 14464
mp 13963 14459 14465
intro 14466
mp 13959 2007 2007
intro 14468
intro 14469
mp 13965 2007 14470
intro 14471
dne 14472
mp 13959 14467 14473
intro 14474
mp 13966 14475 2007
mp 14174 2007 14476
intro 14477
gen 14478
mp 13968 14167 14479
intro 14480
dne 14481
mp 13944 2007 14482
intro 14483
gen 14484
mp 13920 13937 14485
intro 14486
dne 14487
mp 13918 2007 14488
intro 14489
gen 14490
mp 13824 13911 14491
intro 14492
dne 14493
intro 14494
= 25 168
imp 14496 89
all 14497
imp 14498 89
imp 186 108
imp 14499 14500
spec 124 193 14112
spec 14501 17 14502
spec 102 1 2007
mp 102 14503 14504
mp 1024 14505 2007
mp 1141 14495 14506
intro 14507
intro 14508
gen 14509
mp 13847 13910 14510
mp 13827 13834 14511
intro 14512
intro 14513
intro 14514
gen 14515
gen 14516
gen 14517
gen 14518
mp 1380 13814 14519
intro 14520
mp 323 2007 2007
intro 14522
intro 14523
mp 325 2007 14524
intro 14525
dne 14526
+ 5 318
= 14528 127
spec 14107 318 2007
* 5 342
+ 17 14531
= 14532 1
= 1 259
refl 127
law 14535
subst 14534 127 319 2007 14536
= 25 42
spec 15 5 2007
spec 14538 318 14539
subst 14533 319 127 14537 14540
mp 14529 14530 14541
intro 14542
mp 14109 2007 14543
intro 14544
gen 14545
mp 322 14527 14546
intro 14547
dne 14548
intro 14549
gen 14550
gen 14551
gen 14552
gen 14553
mp 1347 14521 14554
intro 14555
= 7 127
imp 14557 89
all 14558
imp 14559 89
* 6 259
s 14561
* 14562 1
* 13946 17
s 14564
= 14563 14565
imp 14566 89
all 14567
imp 14568 89
imp 14560 14569
all 14570
imp 14571 89
all 14572
imp 204 1187
imp 224 14574
all 14575
* 6 396
s 14577
* 14578 1
* 12489 17
s 14580
= 14579 14581
imp 14582 89
all 14583
imp 14584 89
imp 1024 14585
all 14586
imp 14587 89
all 14588
imp 14589 89
imp 14576 14590
imp 1179 14591
spec 1251 17 2007
spec 14592 5 14593
mp 1044 14594 2007
mp 1292 14595 2007
= 420 13946
imp 14597 89
all 14598
imp 14599 89
+ 13951 112
= 5 14601
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14600 14606
imp 14607 89
imp 1395 13577
imp 596 14609
all 14610
all 14611
imp 14612 89
imp 14608 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
* 342 5
s 14619
* 341 259
+ 14621 17
* 14620 14622
+ 259 14623
= 14624 348
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 346 14629
imp 14630 89
* 13981 112
s 14632
* 13980 482
+ 14634 127
* 14633 14635
+ 482 14636
= 14637 1311
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 1309 14642
imp 14643 89
imp 1318 14644
imp 1303 14645
all 14646
all 14647
imp 14648 89
imp 14631 14649
imp 14650 89
s 327
* 312 127
+ 14653 5
* 14652 14654
+ 127 14655
spec 14616 14656 2007
= 25 341
imp 14658 89
all 14659
imp 14660 89
imp 121 12720
spec 175 5 2007
spec 14662 312 14663
= 128 341
imp 14665 89
all 14666
imp 14667 89
= 25 127
imp 14669 89
all 14670
imp 14671 89
= 113 259
imp 14673 89
all 14674
imp 14675 89
imp 13349 121
imp 14676 14677
= 128 17
imp 14679 89
all 14680
imp 14681 89
imp 108 1351
imp 14682 14683
all 14684
spec 125 5 2007
spec 14685 112 14686
spec 14678 312 14687
mp 14672 14688 2007
+ 12368 1
= 14690 341
imp 14691 89
all 14692
imp 14693 89
= 128 12368
imp 14695 89
all 14696
imp 14697 89
* 51 259
= 13345 14699
imp 14700 89
all 14701
imp 14702 89
+ 14699 1
= 14704 5
imp 14705 89
all 14706
imp 14707 89
imp 14708 13349
imp 14703 14709
= 13356 17
imp 14711 89
all 14712
imp 14713 89
imp 108 13360
imp 14714 14715
all 14716
spec 125 112 2007
spec 14717 12345 14718
spec 14710 312 14719
= 112 12345
imp 14334 13349
spec 110 112 2007
spec 14722 12345 14723
= 1 12368
spec 56 112 2007
refl 12345
law 14727
subst 14725 12345 112 14726 14728
mp 14721 14724 14729
mp 14698 14720 14730
= 128 127
imp 14732 89
all 14733
imp 14734 89
= 216 280
imp 14736 89
all 14737
imp 14738 89
= 216 257
imp 14740 89
all 14741
imp 14742 89
= 14704 265
imp 14744 89
all 14745
imp 14746 89
imp 13349 14747
imp 14743 14748
= 216 260
imp 14750 89
all 14751
imp 14752 89
+ 12383 1
= 14754 554
imp 14755 89
all 14756
imp 14757 89
imp 108 14758
imp 14753 14759
all 14760
= 14754 148
imp 14762 89
all 14763
imp 14764 89
imp 108 14765
imp 1044 14766
all 14767
all 14768
spec 157 51 2007
spec 14769 168 14770
spec 14761 112 14771
spec 14749 112 14772
spec 452 17 2007
mp 14739 14773 14774
spec 92 112 2007
mp 14735 14775 14776
mp 14694 14731 14777
mp 14668 14689 14778
mp 14661 14664 14779
mp 346 2007 14780
* 1 14654
+ 14782 127
* 14783 313
+ 14784 5
= 14656 14785
spec 14626 14783 2007
s 1266
* 14788 14622
+ 259 14789
* 1 14622
+ 14791 259
* 14792 342
+ 14793 17
= 14790 14794
* 13946 1
s 14796
* 13945 396
+ 14798 5
* 14797 14799
+ 396 14800
* 1 14799
+ 14802 396
* 14803 13946
+ 14804 5
= 14801 14805
all 14806
* 13981 1
s 14808
* 13980 17
+ 14810 5
* 14809 14811
+ 17 14812
* 1 14811
+ 14814 17
* 14815 13981
+ 14816 5
= 14813 14817
all 14818
all 14819
spec 1264 312 2007
spec 14820 127 14821
spec 14807 5 14822
spec 14795 1 14823
mp 14786 14787 14824
intro 14825
mp 14628 14781 14826
intro 14827
mp 14631 2007 14828
* 1305 1
= 14830 14636
imp 14831 89
all 14832
imp 14833 89
* 13057 1
= 14835 5
imp 14836 89
all 14837
imp 14838 89
+ 534 5
= 14840 13094
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 13093 14845
imp 14846 89
imp 14839 14847
imp 13101 14848
+ 14798 112
* 14565 14850
= 169 13103
imp 14852 89
all 14853
imp 14854 89
+ 13108 17
= 663 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14855 14861
imp 14862 89
* 13103 1
= 14864 5
imp 14865 89
all 14866
imp 14867 89
+ 663 5
= 14869 14856
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
imp 14855 14874
imp 14875 89
imp 14868 14876
imp 14863 14877
all 14878
= 169 13706
imp 14880 89
all 14881
imp 14882 89
+ 13711 17
= 642 14884
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 14883 14889
imp 14890 89
* 13706 1
= 14892 5
imp 14893 89
all 14894
imp 14895 89
+ 642 5
= 14897 14884
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
imp 14883 14902
imp 14903 89
imp 14896 14904
imp 14891 14905
all 14906
all 14907
= 637 348
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
imp 346 14913
imp 14914 89
+ 637 5
= 14916 348
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 346 14921
imp 14922 89
imp 1270 14923
imp 14915 14924
all 14925
all 14926
all 14927
spec 1284 396 2007
spec 14928 259 14929
spec 14908 5 14930
spec 14879 1 14931
spec 14849 14851 14932
mp 1318 14933 2007
= 14830 14633
imp 14935 89
all 14936
imp 14937 89
* 477 482
s 14939
* 14940 127
s 14941
= 14835 14942
imp 14943 89
all 14944
imp 14945 89
* 14942 5
= 14835 14947
imp 14948 89
all 14949
imp 14950 89
imp 14946 14951
= 14864 17
imp 14953 89
all 14954
imp 14955 89
= 14864 69
imp 14957 89
all 14958
imp 14959 89
imp 14956 14960
all 14961
spec 1126 14562 2007
spec 14962 14565 14963
spec 14952 14850 14964
= 7 396
imp 14966 89
all 14967
imp 14968 89
* 6 482
s 14970
* 14971 1
= 14972 14942
imp 14973 89
all 14974
imp 14975 89
imp 14969 14976
spec 14977 5 2007
mp 1303 14978 2007
mp 14938 14965 14979
mp 14834 14934 14980
intro 14981
intro 14982
gen 14983
gen 14984
mp 14648 14829 14985
intro 14986
mp 14651 14657 14987
intro 14988
mp 14618 2007 14989
intro 14990
gen 14991
mp 14573 14596 14992
intro 14993
dne 14994
intro 14995
intro 14996
intro 14997
gen 14998
gen 14999
gen 15000
gen 15001
mp 1342 14556 15002
intro 15003
mp 346 2007 2007
intro 15005
intro 15006
mp 354 2007 15007
intro 15008
dne 15009
mp 346 2007 15010
mp 352 2007 2007
intro 15012
intro 15013
mp 354 2007 15014
intro 15015
dne 15016
+ 396 17
= 15018 14601
imp 15019 89
all 15020
imp 15021 89
= 14796 17
imp 15023 89
all 15024
+ 482 112
+ 13986 127
= 15026 15027
imp 15028 89
all 15029
imp 15030 89
* 8 13946
+ 15032 112
= 15018 15033
spec 15029 8 2007
* 18 13981
+ 15036 127
= 10739 15037
* 5 13946
+ 15039 112
refl 396
law 15041
subst 2031 396 15040 2007 15042
* 17 13981
+ 15044 127
+ 15045 1
= 15046 15037
* 13981 5
= 1 15048
refl 14796
law 15050
subst 15049 14796 17 2007 15051
subst 1039 17 14796 15052 11690
+ 15045 15048
= 15054 1
* 127 259
* 1 15056
* 5 15056
+ 1084 112
+ 15058 15059
+ 5 15060
+ 11286 15061
+ 15057 15062
+ 1 15063
= 1 15037
= 15037 1
+ 15058 1084
+ 5 15067
+ 11286 15068
+ 15057 15069
+ 1 15070
+ 15071 112
* 17 11694
* 17 396
+ 15073 15074
+ 17 15075
+ 397 15076
+ 11695 15077
+ 5 15078
+ 15079 127
= 15080 1
+ 15070 112
+ 1 15082
+ 15078 127
+ 5 15084
= 15085 8
= 15084 1
+ 15069 112
+ 15057 15088
+ 15077 127
+ 11695 15090
+ 11695 1
= 15091 15092
= 15090 1
+ 15068 112
+ 11286 15095
+ 15076 127
+ 397 15097
+ 397 1
= 15098 15099
= 15097 1
+ 15067 112
+ 5 15102
+ 15075 127
+ 17 15104
= 15105 25
+ 15075 1
+ 15074 1
+ 15073 15108
= 15107 15109
* 112 11720
+ 15111 5
+ 15112 1
+ 15111 8
= 15113 15114
all 15115
spec 23 15058 2007
spec 15116 1084 15117
spec 15110 112 15118
refl 15103
law 15120
subst 15106 15102 15060 15119 15121
+ 15076 1
+ 17 15107
= 15123 15124
+ 112 8
= 159 15126
all 15127
spec 23 5 2007
spec 15128 15067 15129
spec 15125 112 15130
subst 15101 15103 15061 15122 15131
refl 15096
law 15133
subst 15100 15095 15061 15132 15134
+ 15077 1
+ 397 15123
= 15136 15137
+ 11686 5
+ 15139 1
+ 11686 8
= 15140 15141
all 15142
spec 23 11286 2007
spec 15143 15068 15144
spec 15138 112 15145
subst 15094 15096 15062 15135 15146
refl 15089
law 15148
subst 15093 15088 15062 15147 15149
+ 15078 1
+ 11695 15136
= 15151 15152
* 17 11720
+ 15154 5
+ 15155 1
+ 15154 8
= 15156 15157
all 15158
spec 23 15057 2007
spec 15159 15069 15160
spec 15153 112 15161
subst 15087 15089 15063 15150 15162
refl 15083
law 15164
subst 15086 15082 15063 15163 15165
+ 15079 1
+ 5 15151
= 15167 15168
spec 23 1 2007
spec 22 15070 15170
spec 15169 112 15171
subst 15081 15083 15064 15166 15172
= 15037 6078
= 15036 1
+ 15056 259
+ 51 15176
* 13 15177
+ 11694 396
+ 51 15179
* 10701 15180
= 15181 1
+ 15057 11286
+ 1 15183
+ 15184 15068
+ 11695 397
+ 5 15186
+ 15187 15076
= 15188 1
+ 15183 15068
+ 1 15190
+ 15186 15076
+ 5 15192
= 15193 8
+ 15186 1
+ 11695 15099
= 15195 15196
spec 15159 11286 15160
spec 15197 15068 15198
refl 15191
law 15200
subst 15194 15190 15070 15199 15201
+ 15187 1
+ 5 15195
= 15203 15204
spec 22 15183 15170
spec 15205 15068 15206
subst 15189 15191 15071 15202 15207
* 1 15177
* 5 15177
+ 15209 15210
* 5 15180
* 17 15180
+ 15212 15213
= 15214 1
+ 15184 15210
+ 15187 15213
= 15217 15203
= 15213 1
* 5 15176
+ 1951 15220
* 17 15179
+ 6102 15222
= 15223 1
+ 5 15220
+ 17 15222
= 15226 25
+ 11694 1
* 17 15228
+ 15073 70
= 15229 15230
* 112 8
+ 148 1045
= 15232 15233
all 15234
spec 74 5 2007
spec 15235 15056 15236
spec 15231 259 15237
refl 15225
law 15239
subst 15227 15220 15067 15238 15240
+ 1 15222
= 15223 15242
refl 15221
law 15244
subst 15243 1951 5 6033 15245
subst 15224 15225 15068 15241 15246
* 17 216
+ 6102 70
= 15248 15249
spec 15235 51 15236
spec 15250 15176 15251
subst 15219 15221 15068 15247 15252
refl 15216
law 15254
subst 15218 15210 15068 15253 15255
+ 1 15213
= 15214 15257
= 15212 1
* 1 15176
+ 52 15260
* 5 15179
+ 1951 15262
= 15263 1
+ 1 15260
+ 5 15262
= 15266 8
* 5 15228
+ 11695 59
= 15268 15269
spec 74 1 2007
spec 73 15056 15271
spec 15270 259 15272
refl 15265
law 15274
subst 15267 15260 15183 15273 15275
+ 1 15262
= 15263 15277
spec 53 1 2007
refl 15261
law 15280
subst 15278 52 1 15279 15281
subst 15264 15265 15184 15276 15282
* 5 216
+ 1951 59
= 15284 15285
spec 73 51 15271
spec 15286 15176 15287
subst 15259 15261 15184 15283 15288
refl 15211
law 15290
subst 15258 15209 15184 15289 15291
subst 15215 15216 15185 15256 15292
= 10702 10705
spec 80 1 2007
spec 79 5 15295
spec 15294 15177 15296
subst 15182 15211 15185 15293 15297
subst 15182 15185 15071 15208 15298
* 13 13946
* 10701 13981
= 15301 10702
= 13981 1
+ 15176 51
+ 15179 51
= 15305 1
+ 51 259
+ 15056 15307
+ 11694 216
+ 51 15228
= 15309 15310
+ 11720 8
+ 11720 1
+ 5 15313
= 15312 15314
all 15315
spec 34 15056 2007
spec 15316 51 15317
spec 15311 259 15318
+ 259 51
+ 15056 15320
+ 396 51
+ 11694 15322
= 15323 15228
+ 1 396
= 13356 15325
spec 15 259 2007
spec 15326 51 15327
refl 15321
law 15329
subst 15324 15320 15307 15328 15330
+ 15179 1
+ 11694 13356
= 15332 15333
+ 11720 5
+ 15335 1
= 15336 15312
all 15337
spec 23 15056 2007
spec 15338 259 15339
spec 15334 51 15340
subst 15306 15321 15308 15331 15341
subst 15306 15308 15177 15319 15342
s 15176
= 1 15305
+ 15176 0
s 15346
+ 15179 0
s 15348
= 15349 193
add0 15176
law 15351
refl 15347
law 15353
subst 15350 15346 15176 15352 15354
addS 15176 0
law 15356
subst 15306 15347 15344 15355 15357
refl 15304
law 15359
subst 15345 15304 15344 15358 15360
= 13981 193
= 13980 1
+ 51 127
* 15364 259
* 15307 396
= 15366 1
+ 259 15056
spec 15326 15056 15327
+ 14699 15056
* 51 396
+ 15371 11694
+ 1 11694
= 15372 15373
spec 56 259 2007
refl 15370
law 15376
subst 15374 14699 259 15375 15377
* 15307 1
+ 55 10450
= 15379 15380
+ 51 5
* 15382 1
+ 55 59
= 15383 15384
all 15385
spec 80 51 2007
spec 15386 127 15387
spec 15381 259 15388
subst 15367 15370 15368 15378 15389
subst 15367 15368 15176 15369 15390
= 13980 11362
= 260 1
+ 127 51
+ 1 259
= 13345 15395
spec 15 127 2007
spec 15396 51 15397
= 1 15320
= 15320 1
s 2395
s 2596
= 15402 193
add0 127
law 15404
refl 15401
law 15406
subst 15403 2395 127 15405 15407
addS 127 0
law 15409
subst 15400 15401 257 15408 15410
refl 15394
law 15412
subst 15399 15394 257 15411 15413
subst 15393 15394 15364 15398 15414
refl 13945
law 15416
subst 15392 257 15364 15415 15417
subst 15363 15365 15176 15391 15418
refl 13946
law 15420
subst 15362 13945 15176 15419 15421
subst 15303 15344 15304 15361 15422
subst 15303 15304 15177 15343 15423
refl 15300
law 15425
subst 15302 13946 15177 15424 15426
= 15036 13986
spec 14538 1 14539
refl 15032
law 15430
subst 15428 8 13 15429 15431
subst 15175 15300 15178 15427 15432
subst 15175 15178 15071 15299 15433
refl 15033
law 15435
subst 15174 15032 15071 15434 15436
subst 15066 15072 15064 15173 15437
subst 15065 15033 15064 15438 15436
+ 15061 15184
+ 15074 127
+ 15073 15441
+ 17 15442
+ 15443 15187
= 15444 1
+ 11286 15060
+ 15057 15446
+ 1 15447
+ 5 15448
+ 397 15442
+ 11695 15450
+ 5 15451
+ 17 15452
= 15453 1
+ 5 15447
+ 1 15455
+ 17 15451
+ 5 15457
= 15458 8
= 15457 1
+ 5 15446
+ 15057 15461
+ 17 15450
+ 11695 15463
= 15464 15092
+ 17 15099
+ 397 25
= 15466 15467
+ 5 113
= 15126 15469
all 15470
spec 34 5 2007
spec 15471 11286 15472
spec 15468 15060 15473
refl 15462
law 15475
subst 15465 15461 15062 15474 15476
+ 17 15092
+ 11695 25
= 15478 15479
spec 15471 15057 15472
spec 15480 15446 15481
subst 15460 15462 15063 15477 15482
refl 15456
law 15484
subst 15459 15455 15063 15483 15485
spec 15471 1 15472
spec 32 15447 15487
subst 15454 15456 15064 15486 15488
+ 15060 15184
+ 5 15490
+ 15442 15187
+ 17 15492
= 15493 25
= 15492 1
+ 11286 15059
+ 15057 15496
+ 1 15497
+ 15058 15498
+ 397 15441
+ 11695 15500
+ 5 15501
+ 15073 15502
= 15503 1
+ 15058 15497
+ 1 15505
+ 15073 15501
+ 5 15507
= 15508 8
= 15507 1
+ 15058 15496
+ 15057 15511
+ 15073 15500
+ 11695 15513
= 15514 15092
+ 15073 15099
+ 15073 1
+ 397 15517
= 15516 15518
+ 15111 1
+ 5 15520
= 15114 15521
all 15522
spec 34 15058 2007
spec 15523 11286 15524
spec 15519 15059 15525
refl 15512
law 15527
subst 15515 15511 15446 15526 15528
+ 15073 15092
+ 11695 15517
= 15530 15531
spec 15523 15057 15524
spec 15532 15496 15533
subst 15510 15512 15447 15529 15534
refl 15506
law 15536
subst 15509 15505 15447 15535 15537
+ 15073 8
+ 5 15517
= 15539 15540
spec 15523 1 15524
spec 15541 15497 15542
subst 15504 15506 15448 15538 15543
+ 15059 15184
+ 15058 15545
+ 15441 15187
+ 15073 15547
= 15548 15517
= 15547 1
+ 11286 112
+ 15057 15551
+ 1 15552
+ 1084 15553
+ 397 127
+ 11695 15555
+ 5 15556
+ 15074 15557
= 15558 1
+ 1084 15552
+ 1 15560
+ 15074 15556
+ 5 15562
= 15563 8
= 15562 1
+ 1084 15551
+ 15057 15566
+ 15074 15555
+ 11695 15568
= 15569 15092
+ 15074 15099
+ 397 15108
= 15571 15572
* 112 482
+ 15574 8
+ 15574 1
+ 5 15576
= 15575 15577
all 15578
spec 34 1084 2007
spec 15579 11286 15580
spec 15573 112 15581
refl 15567
law 15583
subst 15570 15566 15496 15582 15584
+ 15074 15092
+ 11695 15108
= 15586 15587
spec 15579 15057 15580
spec 15588 15551 15589
subst 15565 15567 15497 15585 15590
refl 15561
law 15592
subst 15564 15560 15497 15591 15593
+ 15074 8
+ 5 15108
= 15595 15596
spec 15579 1 15580
spec 15597 15552 15598
subst 15559 15561 15498 15594 15599
+ 112 15184
+ 1084 15601
+ 127 15187
+ 15074 15603
= 15604 15108
= 15603 1
+ 112 15183
+ 1 15607
+ 127 15186
+ 5 15609
= 15610 8
= 15609 1
+ 112 11286
+ 15057 15613
+ 127 397
+ 11695 15615
= 15616 15092
spec 6079 11286 6080
refl 15614
law 15619
subst 15617 15613 15551 15618 15620
+ 127 15092
+ 11695 128
= 15622 15623
+ 259 8
+ 5 13345
= 15625 15626
all 15627
spec 34 112 2007
spec 15628 15057 15629
spec 15624 11286 15630
subst 15612 15614 15552 15621 15631
refl 15608
law 15633
subst 15611 15607 15552 15632 15634
+ 127 8
+ 5 128
= 15636 15637
spec 15628 1 15629
spec 15638 15183 15639
subst 15606 15608 15553 15635 15640
refl 15602
law 15642
subst 15605 15601 15553 15641 15643
+ 15441 1
+ 15074 128
= 15645 15646
+ 15574 5
+ 15648 1
= 15649 15575
all 15650
spec 23 1084 2007
spec 15651 112 15652
spec 15647 15184 15653
subst 15550 15602 15554 15644 15654
subst 15550 15554 15498 15600 15655
refl 15546
law 15657
subst 15549 15545 15498 15656 15658
+ 15442 1
+ 15073 15645
= 15660 15661
spec 15116 15059 15117
spec 15662 15184 15663
subst 15495 15546 15499 15659 15664
subst 15495 15499 15448 15544 15665
refl 15491
law 15667
subst 15494 15490 15448 15666 15668
+ 15443 1
+ 17 15660
= 15670 15671
spec 15128 15060 15129
spec 15672 15184 15673
subst 15445 15491 15449 15669 15674
subst 15445 15449 15064 15489 15675
+ 15061 14796
+ 15443 15048
= 15678 15670
= 15048 1
* 15177 1
* 15180 5
= 15682 1
* 15176 1
+ 55 15684
* 15179 5
+ 377 15686
= 15687 1
+ 1 15684
+ 5 15686
= 15690 8
= 15686 1
* 15056 1
+ 15693 10450
* 11694 5
* 396 5
+ 15695 15696
= 15697 1
+ 15057 10450
+ 11695 15696
= 15700 15092
= 10449 11362
spec 66 259 2007
spec 15702 1 15703
refl 15699
law 15705
subst 15701 10450 11286 15704 15706
+ 1 15696
= 15697 15708
= 15695 1
* 127 11286
* 259 397
= 15712 1
* 1 127
* 15714 259
* 1084 1
* 5 10450
= 15716 15717
spec 85 127 10807
spec 15718 259 15719
* 6117 259
* 10560 396
= 15722 11362
= 10450 11286
spec 66 127 2007
spec 15724 1 15725
refl 15721
law 15727
subst 15723 6117 15714 15726 15728
= 1 15722
* 10560 1
* 259 59
= 15731 15732
* 15696 1
* 396 59
= 15734 15735
all 15736
spec 86 127 2007
spec 15737 1 15738
spec 15733 259 15739
subst 15730 15721 15711 15740 15728
subst 15713 15721 15715 15729 15741
subst 15713 15715 15057 15720 15742
* 127 10450
* 259 15696
= 15745 10450
refl 15744
law 15747
subst 15746 10450 11286 15704 15748
* 11694 1
* 259 10449
= 15750 15751
spec 15737 259 15738
spec 15752 1 15753
subst 15710 15744 15711 15749 15754
subst 15710 15711 15057 15743 15755
refl 15694
law 15757
subst 15709 15693 15057 15756 15758
subst 15698 15699 15183 15707 15759
* 15179 1
+ 15750 10449
= 15761 15762
* 15335 1
* 11720 1
+ 15765 59
= 15764 15766
all 15767
spec 80 15056 2007
spec 15768 259 15769
spec 15763 1 15770
subst 15692 15694 15183 15760 15771
refl 15689
law 15773
subst 15691 15684 15183 15772 15774
+ 1 15686
= 15687 15776
spec 56 1 2007
refl 15685
law 15779
subst 15777 55 1 15778 15780
subst 15688 15689 15184 15775 15781
* 15180 1
+ 55 15761
= 15783 15784
spec 15386 15176 15387
spec 15785 1 15786
subst 15683 15685 15184 15782 15787
= 15048 64
subst 15789 13946 15177 15424 15051
subst 15680 15681 15184 15788 15790
refl 15677
law 15792
subst 15679 14796 15184 15791 15793
+ 1 15048
= 15054 15795
= 15045 1
= 15045 6078
= 15044 1
= 15044 70
refl 15039
law 15801
subst 15800 13946 15177 15424 15802
subst 15799 15210 15068 15253 15803
refl 15040
law 15805
subst 15798 15039 15068 15804 15806
subst 15797 15095 15061 15132 15807
+ 15040 14796
refl 15809
law 15810
subst 15796 15040 15061 15808 15811
subst 15055 15677 15440 15794 15812
subst 15055 15440 15064 15676 15813
subst 15055 15064 15033 15439 15814
subst 15047 14796 17 15053 15815
subst 15038 15040 396 15043 15816
mp 15034 15035 15817
intro 15818
mp 15031 2007 15819
intro 15820
gen 15821
mp 15025 2007 15822
intro 15823
dne 15824
mp 15022 2007 15825
intro 15826
gen 15827
mp 351 15017 15828
intro 15829
dne 15830
mp 1275 15011 15831
intro 15832
intro 15833
intro 15834
gen 15835
gen 15836
gen 15837
gen 15838
gen 15839
mp 1285 15004 15840
intro 15841
+ 1531 17
* 600 15843
+ 112 15844
= 15845 1
* 1 10789
* 112 112
* 17 15848
* 1 15849
+ 17 10789
+ 5 15851
+ 15850 15852
+ 15847 15853
+ 10834 15854
+ 64 15855
* 5 15843
+ 15857 112
* 15858 257
+ 15859 17
= 1 15860
= 15860 1
+ 15850 15851
+ 15847 15863
+ 10834 15864
+ 64 15865
+ 15866 5
* 5 12218
* 112 127
* 5 15869
* 127 127
* 112 15871
* 5 15872
+ 112 15869
+ 15873 15874
+ 15870 15875
+ 15868 15876
+ 10709 15877
+ 15878 17
= 15879 1
+ 15865 5
+ 64 15881
+ 15877 17
+ 10709 15883
= 15884 10711
= 15883 1
+ 15864 5
+ 10834 15887
+ 15876 17
+ 15868 15889
+ 15868 1
= 15890 15891
= 15889 1
+ 15863 5
+ 15847 15894
+ 15875 17
+ 15870 15896
+ 15870 1
= 15897 15898
= 15896 1
+ 15851 5
+ 15850 15901
+ 15874 17
+ 15873 15903
+ 15873 1
= 15904 15905
= 15903 1
+ 5 10789
+ 17 15908
+ 112 25
+ 17 113
= 15910 15911
all 15638
spec 34 17 2007
spec 15913 5 15914
spec 15912 10789 15915
+ 10789 5
+ 17 15917
+ 15869 17
+ 112 15919
= 15920 113
+ 15869 1
+ 1 15869
= 15922 15923
spec 15 10789 2007
spec 15924 5 15925
refl 15918
law 15927
subst 15921 15917 15908 15926 15928
+ 15874 1
+ 112 15922
= 15930 15931
+ 13434 1
= 15933 15636
all 15934
spec 23 17 2007
spec 15935 10789 15936
spec 15932 5 15937
subst 15907 15918 15909 15929 15938
subst 15907 15909 15852 15916 15939
refl 15902
law 15941
subst 15906 15901 15852 15940 15942
+ 15875 1
+ 15873 15930
= 15944 15945
* 259 259
* 127 15947
* 17 15948
+ 15949 5
+ 15950 1
+ 15949 8
= 15951 15952
all 15953
spec 23 15850 2007
spec 15954 15851 15955
spec 15946 5 15956
subst 15900 15902 15853 15943 15957
refl 15895
law 15959
subst 15899 15894 15853 15958 15960
+ 15876 1
+ 15870 15944
= 15962 15963
* 17 15056
+ 15965 5
+ 15966 1
+ 15965 8
= 15967 15968
all 15969
spec 23 15847 2007
spec 15970 15863 15971
spec 15964 5 15972
subst 15893 15895 15854 15961 15973
refl 15888
law 15975
subst 15892 15887 15854 15974 15976
+ 15877 1
+ 15868 15962
= 15978 15979
* 17 1453
+ 15981 5
+ 15982 1
+ 15981 8
= 15983 15984
all 15985
spec 23 10834 2007
spec 15986 15864 15987
spec 15980 5 15988
subst 15886 15888 15855 15977 15989
refl 15882
law 15991
subst 15885 15881 15855 15990 15992
+ 15878 1
+ 10709 15978
= 15994 15995
+ 15917 1
+ 10789 8
= 15997 15998
all 15999
spec 23 64 2007
spec 16000 15865 16001
spec 15996 5 16002
subst 15880 15882 15856 15993 16003
= 15860 42
= 15859 1
+ 15847 17
+ 64 16007
+ 51 112
* 16008 16009
+ 15870 112
+ 10709 16011
* 16012 15364
= 16013 1
+ 64 10834
+ 16015 15864
+ 10709 15868
+ 16017 1
+ 10709 15891
= 16018 16019
spec 16000 10834 16001
spec 16020 15864 16021
* 64 16009
* 16007 16009
+ 16023 16024
* 10709 15364
* 16011 15364
+ 16026 16027
= 16028 1
+ 16015 16024
+ 16017 16027
= 16031 16018
= 16027 1
+ 15847 15850
+ 16034 15851
+ 15870 15873
+ 16036 1
+ 15870 15905
= 16037 16038
spec 15970 15850 15971
spec 16039 15851 16040
* 15847 16009
* 17 16009
+ 16042 16043
* 15870 15364
* 112 15364
+ 16045 16046
= 16047 1
+ 16034 16043
+ 16036 16046
= 16050 16037
= 16046 1
+ 6102 10789
+ 6115 15869
= 16054 15923
refl 16053
law 16056
subst 16055 6102 17 6103 16057
* 112 216
+ 6115 1045
= 16059 16060
* 127 8
+ 10687 6117
= 16062 16063
all 16064
spec 74 17 2007
spec 16065 51 16066
spec 16061 112 16067
subst 16052 16053 15851 16058 16068
refl 16049
law 16070
subst 16051 16043 15851 16069 16071
+ 1 16046
= 16047 16073
= 16045 1
* 15847 51
* 15847 112
+ 16076 16077
* 15870 51
* 15870 127
+ 16079 16080
= 16081 1
+ 15847 16077
+ 15870 16080
= 16084 15898
= 16080 1
* 10789 112
* 1 16087
* 15869 127
* 5 16089
= 16090 59
* 15869 1
* 112 6117
= 16092 16093
spec 10873 112 10874
spec 16094 112 16095
refl 16088
law 16097
subst 16091 16087 15849 16096 16098
* 15870 1
* 5 16092
= 16100 16101
spec 85 10789 10807
spec 16102 112 16103
subst 16086 16088 15850 16099 16104
refl 16083
law 16106
subst 16085 16077 15850 16105 16107
+ 1 16080
= 16081 16109
spec 53 15847 2007
refl 16078
law 16112
subst 16110 16076 15847 16111 16113
subst 16082 16083 16034 16108 16114
* 15870 216
+ 16079 16100
= 16116 16117
* 15965 8
* 15965 5
* 15965 1
+ 16120 16121
= 16119 16122
all 16123
spec 74 15847 2007
spec 16124 51 16125
spec 16118 112 16126
subst 16075 16078 16034 16115 16127
refl 16044
law 16129
subst 16074 16042 16034 16128 16130
subst 16048 16049 16035 16072 16131
* 16011 1
+ 16100 1045
= 16133 16134
* 15966 1
+ 16121 59
= 16136 16137
all 16138
spec 80 15847 2007
spec 16139 17 16140
spec 16135 16009 16141
subst 16033 16044 16035 16132 16142
subst 16033 16035 15864 16041 16143
refl 16030
law 16145
subst 16032 16024 15864 16144 16146
+ 1 16027
= 16028 16148
= 16026 1
* 64 51
* 64 112
+ 16151 16152
* 10709 51
* 10709 127
+ 16154 16155
= 16156 1
+ 64 16152
+ 10709 16155
= 16159 10711
spec 10806 112 10808
refl 16158
law 16162
subst 16160 16152 10834 16161 16163
+ 1 16155
= 16156 16165
spec 53 64 2007
refl 16153
law 16168
subst 16166 16151 64 16167 16169
subst 16157 16158 16015 16164 16170
* 10709 216
+ 16154 10804
= 16172 16173
* 10789 8
* 10789 5
+ 16176 10884
= 16175 16177
all 16178
spec 74 64 2007
spec 16179 51 16180
spec 16174 112 16181
subst 16150 16153 16015 16171 16182
refl 16025
law 16184
subst 16149 16023 16015 16183 16185
subst 16029 16030 16016 16147 16186
* 16012 1
+ 10804 16133
= 16188 16189
* 15917 1
+ 10884 59
= 16191 16192
all 16193
spec 80 64 2007
spec 16194 16007 16195
spec 16190 16009 16196
subst 16014 16025 16016 16187 16197
subst 16014 16016 15866 16022 16198
* 16008 280
* 16012 257
= 16201 16188
= 257 1
+ 112 51
spec 6079 51 6080
= 1 15394
= 15394 1
s 2100
= 15401 193
refl 16208
law 16210
subst 16209 2100 112 5986 16211
addS 112 0
law 16213
subst 16207 16208 280 16212 16214
refl 16204
law 16216
subst 16206 16204 280 16215 16217
subst 16203 16204 16009 16205 16218
refl 16200
law 16220
subst 16202 280 16009 16219 16221
* 1 257
= 15859 16223
= 15858 1
+ 64 15847
+ 16226 17
+ 10709 15870
+ 16228 1
+ 10709 15898
= 16229 16230
spec 16000 15847 16001
spec 16231 17 16232
= 15858 10739
= 15857 1
* 1 15908
* 5 25
+ 10709 59
= 16237 16238
spec 73 5 15271
spec 16239 10789 16240
= 15857 59
= 15843 1
= 15843 42
= 6117 15714
spec 66 112 2007
spec 16245 17 16246
refl 1254
law 16248
subst 16244 971 10789 16247 16249
subst 16243 15917 15908 15926 16250
refl 1257
law 16252
subst 16242 1254 15908 16251 16253
subst 16235 16236 16226 16241 16254
refl 1258
law 16256
subst 16234 1257 16226 16255 16257
subst 16225 16227 16008 16233 16258
refl 1259
law 16260
subst 16224 1258 16008 16259 16261
subst 16006 16200 16010 16222 16262
subst 16006 16010 15866 16199 16263
refl 1260
law 16265
subst 16005 1259 15866 16264 16266
subst 15862 15867 15856 16004 16267
subst 15861 1260 15856 16268 16266
+ 15850 15908
+ 15847 16270
+ 10834 16271
+ 64 16272
+ 17 16273
+ 17 15869
+ 15873 16275
+ 15870 16276
+ 15868 16277
+ 10709 16278
+ 112 16279
= 16280 1
+ 17 16272
+ 64 16282
+ 112 16278
+ 10709 16284
= 16285 10711
= 16284 1
+ 17 16271
+ 10834 16288
+ 112 16277
+ 15868 16290
= 16291 15891
= 16290 1
+ 17 16270
+ 15847 16294
+ 112 16276
+ 15870 16296
= 16297 15898
= 16296 1
+ 15850 15909
+ 112 16275
+ 15873 16301
= 16302 15905
refl 16300
law 16304
subst 16303 15909 15852 15916 16305
+ 112 15905
+ 15873 113
= 16307 16308
spec 15913 15850 15914
spec 16309 15908 16310
subst 16299 16300 15853 16306 16311
refl 16295
law 16313
subst 16298 16294 15853 16312 16314
+ 112 15898
+ 15870 113
= 16316 16317
spec 15913 15847 15914
spec 16318 16270 16319
subst 16293 16295 15854 16315 16320
refl 16289
law 16322
subst 16292 16288 15854 16321 16323
+ 112 15891
+ 15868 113
= 16325 16326
spec 15913 10834 15914
spec 16327 16271 16328
subst 16287 16289 15855 16324 16329
refl 16283
law 16331
subst 16286 16282 15855 16330 16332
+ 112 10711
+ 10709 113
= 16334 16335
spec 15913 64 15914
spec 16336 16272 16337
subst 16281 16283 15856 16333 16338
= 15845 113
= 15844 1
+ 1 581
+ 51 16342
* 16343 15908
* 5 127
+ 5 16345
+ 51 16346
* 16347 16275
= 16348 1
+ 10834 16034
+ 64 16350
+ 15908 16351
+ 15868 16036
+ 10709 16353
+ 16275 16354
= 16355 1
+ 15850 10789
+ 15847 16357
+ 10834 16358
+ 64 16359
+ 5 16360
+ 15873 15869
+ 15870 16362
+ 15868 16363
+ 10709 16364
+ 17 16365
= 16366 1
+ 5 16359
+ 64 16368
+ 17 16364
+ 10709 16370
= 16371 10711
= 16370 1
+ 5 16358
+ 10834 16374
+ 17 16363
+ 15868 16376
= 16377 15891
= 16376 1
+ 5 16357
+ 15847 16380
+ 17 16362
+ 15870 16382
= 16383 15898
+ 17 15905
+ 15873 25
= 16385 16386
spec 15471 15850 15472
spec 16387 10789 16388
refl 16381
law 16390
subst 16384 16380 16270 16389 16391
+ 17 15898
+ 15870 25
= 16393 16394
spec 15471 15847 15472
spec 16395 16357 16396
subst 16379 16381 16271 16392 16397
refl 16375
law 16399
subst 16378 16374 16271 16398 16400
+ 17 15891
+ 15868 25
= 16402 16403
spec 15471 10834 15472
spec 16404 16358 16405
subst 16373 16375 16272 16401 16406
refl 16369
law 16408
subst 16372 16368 16272 16407 16409
+ 17 10711
+ 10709 25
= 16411 16412
spec 15471 64 15472
spec 16413 16359 16414
subst 16367 16369 16273 16410 16415
+ 10789 16351
+ 5 16417
+ 15869 16354
+ 17 16419
= 16420 25
= 16419 1
+ 10789 16350
+ 64 16423
+ 15869 16353
+ 10709 16425
= 16426 10711
= 16425 1
+ 10789 16034
+ 10834 16429
+ 15869 16036
+ 15868 16431
= 16432 15891
= 16431 1
+ 10789 15850
+ 15847 16435
+ 15869 15873
+ 15870 16437
= 16438 15898
spec 15924 15850 15925
refl 16436
law 16441
subst 16439 16435 16357 16440 16442
+ 15869 15898
+ 15870 15922
= 16444 16445
+ 15056 8
+ 15056 1
+ 5 16448
= 16447 16449
all 16450
spec 34 10789 2007
spec 16451 15847 16452
spec 16446 15850 16453
subst 16434 16436 16358 16443 16454
refl 16430
law 16456
subst 16433 16429 16358 16455 16457
+ 15869 15891
+ 15868 15922
= 16459 16460
spec 16451 10834 16452
spec 16461 16034 16462
subst 16428 16430 16359 16458 16463
refl 16424
law 16465
subst 16427 16423 16359 16464 16466
+ 15869 10711
+ 10709 15922
= 16468 16469
spec 16451 64 16452
spec 16470 16350 16471
subst 16422 16424 16360 16467 16472
refl 16418
law 16474
subst 16421 16417 16360 16473 16475
+ 16275 1
+ 17 15922
= 16477 16478
spec 15128 10789 15129
spec 16479 16351 16480
subst 16356 16418 16361 16476 16481
subst 16356 16361 16273 16416 16482
* 51 15908
* 16342 15908
+ 16484 16485
* 51 16275
* 16346 16275
+ 16487 16488
= 16489 1
+ 15908 16485
+ 16275 16488
= 16492 16477
= 16488 1
+ 10834 15850
+ 16226 16495
+ 15868 15873
+ 16228 16497
= 16498 1
+ 15847 16495
+ 64 16500
+ 15870 16497
+ 10709 16502
= 16503 10711
+ 15870 15891
+ 15868 15898
= 16505 16506
+ 15965 1
+ 5 16508
= 15968 16509
all 16510
spec 34 15847 2007
spec 16511 10834 16512
spec 16507 15850 16513
refl 16501
law 16515
subst 16504 16500 16350 16514 16516
spec 16231 16495 16232
subst 16499 16501 16351 16517 16518
* 581 15908
+ 16236 16520
* 5 16275
* 16345 16275
+ 16522 16523
= 16524 1
+ 16226 16520
+ 16228 16523
= 16527 16229
= 16523 1
* 581 5
* 581 10789
+ 16530 16531
* 16345 17
* 16345 15869
+ 16533 16534
= 16535 1
+ 10834 16531
+ 15868 16534
= 16538 15891
= 16534 1
* 112 10789
* 1 16541
* 127 15869
* 5 16543
= 16544 59
= 16543 1
* 971 112
* 1531 127
= 16548 15714
refl 16547
law 16550
subst 16549 971 10789 16247 16551
= 1 16548
* 1531 1
* 127 1045
= 16554 16555
all 15733
spec 86 112 2007
spec 16557 17 16558
spec 16556 112 16559
subst 16553 16547 16541 16560 16551
subst 16546 16547 16087 16552 16561
subst 16546 16087 15849 16096 16562
refl 16542
law 16564
subst 16545 16541 15849 16563 16565
* 16345 1
* 5 6117
= 16567 16568
spec 85 112 10807
spec 16569 10789 16570
subst 16540 16542 15850 16566 16571
refl 16537
law 16573
subst 16539 16531 15850 16572 16574
+ 1 16534
= 16535 16576
= 16533 1
* 1 148
* 5 146
= 16580 59
spec 16245 5 16246
refl 16579
law 16583
subst 16581 148 10749 16582 16584
spec 16569 5 16570
subst 16578 16579 10834 16585 16586
refl 16532
law 16588
subst 16577 16530 10834 16587 16589
subst 16536 16537 16495 16575 16590
* 16345 25
+ 16533 16567
= 16592 16593
* 17 259
* 16595 8
* 16595 5
* 16595 1
+ 16597 16598
= 16596 16599
all 16600
spec 74 581 2007
spec 16601 5 16602
spec 16594 10789 16603
subst 16529 16532 16495 16591 16604
refl 16526
law 16606
subst 16528 16520 16495 16605 16607
+ 1 16523
= 16524 16609
refl 16521
law 16611
subst 16610 16236 16226 16241 16612
subst 16525 16526 16496 16608 16613
* 16346 1
+ 59 16567
= 16615 16616
spec 79 581 15295
spec 16617 15908 16618
subst 16494 16521 16496 16614 16619
subst 16494 16496 16351 16519 16620
refl 16491
law 16622
subst 16493 16485 16351 16621 16623
+ 1 16488
= 16489 16625
= 16487 1
* 51 10789
+ 377 16628
* 51 15869
+ 12383 16630
= 16631 1
+ 5 16628
+ 17 16630
= 16634 25
spec 56 10789 2007
refl 16633
law 16637
subst 16635 16628 10789 16636 16638
+ 1 16630
= 16631 16640
spec 56 5 2007
refl 16629
law 16643
subst 16641 377 5 16642 16644
subst 16632 16633 15908 16639 16645
* 51 25
+ 12383 55
= 16647 16648
* 51 8
+ 377 55
= 16650 16651
all 16652
spec 74 51 2007
spec 16653 5 16654
spec 16649 10789 16655
subst 16627 16629 15908 16646 16656
refl 16486
law 16658
subst 16626 16484 15908 16657 16659
subst 16490 16491 16352 16624 16660
* 16347 1
+ 55 16615
= 16662 16663
spec 15386 16342 15387
spec 16664 15908 16665
subst 16349 16486 16352 16661 16666
subst 16349 16352 16273 16483 16667
* 16343 1254
* 16347 15843
= 16670 16662
refl 16669
law 16672
subst 16671 1254 15908 16251 16673
* 1 15843
= 15844 16675
= 600 1
+ 16342 51
+ 16346 51
= 16679 1
+ 51 581
+ 1 16681
+ 5 216
+ 51 8
= 16683 16684
spec 34 1 2007
spec 33 51 16686
spec 16685 581 16687
+ 581 51
+ 1 16689
+ 16345 51
+ 5 16691
= 16692 8
+ 16345 1
+ 1 16345
= 16694 16695
spec 15 581 2007
spec 16696 51 16697
refl 16690
law 16699
subst 16693 16689 16681 16698 16700
+ 16346 1
+ 5 16694
= 16702 16703
spec 22 581 15170
spec 16704 51 16705
subst 16680 16690 16682 16701 16706
subst 16680 16682 16343 16688 16707
s 16342
= 1 16679
+ 16342 0
s 16711
+ 16346 0
s 16713
= 16714 193
add0 16342
law 16716
refl 16712
law 16718
subst 16715 16711 16342 16717 16719
addS 16342 0
law 16721
subst 16680 16712 16709 16720 16722
refl 16678
law 16724
subst 16710 16678 16709 16723 16725
= 600 193
= 265 1
* 16009 1
* 15364 5
= 16730 1
+ 55 1045
+ 377 10687
= 16733 1
+ 1 1045
+ 5 10687
= 16736 8
spec 16245 1 16246
refl 16735
law 16739
subst 16737 1045 581 16738 16740
+ 1 10687
= 16733 16742
refl 16732
law 16744
subst 16743 55 1 15778 16745
subst 16734 16735 16342 16741 16746
* 15364 1
+ 55 6117
= 16748 16749
spec 15386 112 15387
spec 16750 1 16751
subst 16731 16732 16342 16747 16752
= 265 64
refl 285
law 16755
subst 16754 280 16009 16219 16756
subst 16728 16729 16342 16753 16757
refl 1253
law 16759
subst 16727 285 16342 16758 16760
subst 16677 16709 16678 16726 16761
subst 16677 16678 16343 16708 16762
refl 1255
law 16764
subst 16676 1253 16343 16763 16765
subst 16341 16669 16344 16674 16766
subst 16341 16344 16273 16668 16767
refl 1256
law 16769
subst 16340 1255 16273 16768 16770
subst 15846 16274 15856 16339 16771
subst 15846 15856 1260 16269 16772
gen 16773
gen 16774
gen 16775
gen 16776
mp 1265 15842 16777
intro 16778
imp 1024 14569
all 16780
imp 16781 89
all 16782
imp 16783 89
imp 204 16784
all 16785
spec 16785 1 2007
spec 92 1 2007
mp 92 16787 16788
intro 16789
imp 297 14569
all 16791
imp 16792 89
all 16793
imp 16794 89
imp 253 16795
imp 16785 16796
all 16797
= 7 0
imp 16799 89
all 16800
imp 16801 89
imp 16802 1243
all 16803
imp 16804 89
all 16805
imp 16806 89
imp 97 16807
ind 16785
* 6 112
s 16810
* 16811 1
* 313 0
s 16813
= 16812 16814
imp 16815 89
all 16816
imp 16817 89
imp 16802 16818
all 16819
spec 16805 0 2007
spec 181 1 2007
imp 97 186
imp 395 16823
= 420 17
imp 16825 89
all 16826
imp 16827 89
imp 108 12474
imp 16828 16829
all 16830
spec 125 193 2007
spec 16831 0 16832
spec 16824 1 16833
mp 16802 16834 2007
spec 97 1 2007
mp 97 16835 16836
mp 180 16822 16837
intro 16838
dne 16839
intro 16840
gen 16841
mp 16820 16821 16842
intro 16843
intro 16844
mp 16808 16809 16845
spec 14501 5 14502
mp 102 16847 14504
mp 253 16848 2007
mp 204 2007 16849
= 7 257
imp 16851 89
all 16852
imp 16853 89
* 13981 17
s 16855
= 14579 16856
imp 16857 89
all 16858
imp 16859 89
imp 16854 16860
all 16861
imp 16862 89
all 16863
imp 16864 89
* 1199 5
= 16866 14797
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
all 16871
= 113 112
imp 16873 89
all 16874
imp 16875 89
* 1305 5
= 16877 14809
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 14560 16884
imp 14735 16885
imp 13979 16886
imp 13972 16887
imp 13515 14029
imp 224 16889
all 16890
* 1382 5
s 14835
= 16892 16893
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 253 16900
imp 14109 16901
imp 16891 16902
imp 14025 16903
all 16904
= 216 482
imp 16906 89
all 16907
imp 16908 89
= 59 534
imp 16910 89
all 16911
imp 16912 89
imp 1183 16913
imp 224 16914
all 16915
* 1414 5
* 13202 1
s 16918
= 16917 16919
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
imp 253 16926
imp 1194 16927
imp 16916 16928
imp 16909 16929
all 16930
all 16931
spec 1215 112 2007
spec 16932 17 16933
spec 16905 17 16934
spec 16888 5 16935
mp 1179 16936 2007
mp 1190 16937 2007
spec 92 17 2007
mp 16876 16938 16939
mp 1435 16940 2007
= 7 260
imp 16942 89
all 16943
imp 16944 89
* 14940 17
s 16946
= 14972 16947
imp 16948 89
all 16949
imp 16950 89
imp 16945 16951
all 16952
imp 16953 89
all 16954
imp 16955 89
= 7 477
imp 16957 89
all 16958
imp 16959 89
* 14250 1
* 14281 17
s 16962
= 16961 16963
imp 16964 89
all 16965
imp 16966 89
imp 16960 16967
all 16968
imp 16969 89
all 16970
imp 16971 89
* 127 16947
+ 16973 17
* 14940 16974
s 16975
= 14972 16976
imp 16977 89
all 16978
imp 16979 89
imp 16945 16980
all 16981
* 17 14797
+ 16983 1
spec 16970 16984 2007
* 1414 1
= 16986 5
imp 16987 89
all 16988
imp 16989 89
s 15048
* 14633 16991
* 112 16991
+ 16993 5
* 13981 16994
s 16995
= 1 16976
* 14940 1
s 16998
* 127 16999
+ 17000 1
* 14940 17001
s 17002
* 14942 16999
= 17003 17004
* 14281 1
s 17006
* 5 17007
+ 17008 1
* 14281 17009
s 17010
* 14281 5
s 17012
* 17013 17007
= 17011 17014
all 17015
spec 1226 13981 2007
spec 17016 112 17017
spec 17005 5 17018
refl 16996
law 17020
subst 16997 16996 16992 17019 17021
imp 11682 89
* 14942 16947
= 14972 17024
imp 17025 89
all 17026
imp 17027 89
* 14281 259
s 17029
= 16986 17030
imp 17031 89
all 17032
imp 17033 89
* 17030 5
= 16986 17035
imp 17036 89
all 17037
imp 17038 89
imp 17034 17039
= 14892 17
imp 17041 89
all 17042
imp 17043 89
= 14892 69
imp 17045 89
all 17046
imp 17047 89
imp 17044 17048
all 17049
* 193 396
s 17051
spec 1126 17052 2007
spec 17050 14633 17053
spec 17040 16991 17054
= 7 259
imp 17056 89
all 17057
imp 17058 89
= 16961 17030
imp 17060 89
all 17061
imp 17062 89
imp 14969 17063
spec 17064 1 2007
spec 210 1 2007
spec 209 127 17066
spec 1129 1 2007
spec 1128 127 17068
mp 16945 17069 2007
mp 13352 17067 17070
mp 17023 17071 2007
mp 17059 17065 17072
mp 14976 17055 17073
mp 17028 2007 17074
intro 17075
* 14281 112
s 17077
* 17030 17078
= 16961 17079
imp 17080 89
all 17081
imp 17082 89
subst 11221 1 127 2007 11238
* 477 534
s 17085
* 17086 1
= 17087 5
imp 17088 89
all 17089
imp 17090 89
* 16991 14633
= 1 17024
* 14942 1
* 1 14942
= 17094 17095
spec 66 14633 2007
spec 17096 16991 17097
refl 16992
law 17099
subst 17093 16992 17092 17098 17100
* 13172 1
= 17102 16947
imp 17103 89
all 17104
imp 17105 89
= 17087 17078
imp 17107 89
all 17108
imp 17109 89
* 17078 5
= 17087 17111
imp 17112 89
all 17113
imp 17114 89
imp 17110 17115
* 937 663
s 17117
* 17118 1
= 17119 17
imp 17120 89
all 17121
imp 17122 89
= 17119 69
imp 17124 89
all 17125
imp 17126 89
imp 17123 17127
all 17128
spec 1126 13143 2007
spec 17129 16991 17130
spec 17116 14633 17131
* 13143 17
= 17133 16991
spec 17104 17 2007
mp 17134 17135 2007
intro 17136
mp 17106 17132 17137
subst 17091 17092 16992 17101 17138
subst 17083 127 1 17084 17139
mp 17028 2007 17140
intro 17141
mp 17023 17076 17142
intro 17143
dne 17144
subst 16990 16992 16996 17022 17145
intro 17146
gen 17147
mp 16982 16985 17148
intro 17149
mp 16972 2007 17150
intro 17151
gen 17152
mp 16869 2007 17153
intro 17154
dne 17155
mp 16956 2007 17156
intro 17157
gen 17158
mp 16872 16941 17159
intro 17160
dne 17161
mp 16865 2007 17162
intro 17163
gen 17164
mp 16783 16850 17165
intro 17166
dne 17167
intro 17168
intro 17169
gen 17170
mp 16798 16846 17171
mp 16786 16790 17172
intro 17173
intro 17174
gen 17175
gen 17176
mp 1252 16779 17177
intro 17178
s 148
* 17 17180
+ 17181 5
* 112 17182
s 17183
= 17184 1
* 17 17
* 5 17186
* 1 17187
+ 10696 10709
+ 17188 17189
+ 51 17190
s 971
* 17192 17180
= 1 17193
= 17193 1
+ 51 10709
+ 51 10696
* 17196 17197
+ 51 10789
+ 51 10749
* 17199 17200
= 17201 1
+ 17188 10709
+ 17197 17203
* 5 15849
+ 17205 10789
+ 17200 17206
= 17207 1
+ 10696 17203
+ 51 17209
+ 10749 17206
+ 51 17211
= 17212 216
+ 17205 1
+ 10749 17214
+ 17205 10750
= 17215 17216
+ 12218 8
+ 12218 1
+ 5 17219
= 17218 17220
all 17221
spec 34 10696 2007
spec 17222 17188 17223
spec 17217 10709 17224
refl 17210
law 17226
subst 17213 17209 17190 17225 17227
+ 17200 1
+ 51 10750
= 17229 17230
+ 15382 1
= 17232 16684
all 17233
spec 23 51 2007
spec 17234 10696 17235
spec 17231 17203 17236
subst 17208 17210 17191 17228 17237
* 51 17197
* 10709 17197
+ 17239 17240
* 51 17200
* 10789 17200
+ 17242 17243
= 17244 1
+ 17197 17240
+ 17200 17243
= 17247 17229
= 17243 1
+ 10709 17188
+ 10789 1
+ 1 10789
= 17251 17252
spec 15 10709 2007
spec 17253 17188 17254
* 10709 10696
+ 16154 17256
* 10789 51
* 10789 10749
+ 17258 17259
= 17260 1
+ 10709 17256
+ 10789 17259
= 17263 17251
= 17259 1
* 1 17186
* 5 17266
* 5 15848
* 17 17268
= 17269 1
* 64 17186
spec 10806 17186 10808
* 59 17186
* 69 15848
* 1 15848
= 17274 17275
refl 17273
law 17277
subst 17276 59 64 10723 17278
= 1 17274
spec 84 17186 10822
subst 17280 17273 17267 17281 17278
subst 17270 17273 17271 17279 17282
subst 17270 17271 17188 17272 17283
* 17 10696
* 5 17285
* 112 10749
* 17 17287
= 17288 70
= 17287 1
* 10696 17
spec 10860 17 10861
* 70 17
* 148 112
= 17294 581
refl 17293
law 17296
subst 17295 70 10696 10715 17297
= 1 17294
spec 10819 17 10875
subst 17299 17293 17285 17300 17297
subst 17290 17293 17291 17298 17301
subst 17290 17291 17266 17292 17302
refl 17286
law 17304
subst 17289 17285 17266 17303 17305
spec 10886 10696 10887
subst 17265 17286 17267 17306 17307
subst 17265 17267 17188 17284 17308
refl 17262
law 17310
subst 17264 17256 17188 17309 17311
+ 1 17259
= 17260 17313
spec 53 10709 2007
refl 17257
law 17316
subst 17314 16154 10709 17315 17317
subst 17261 17262 17250 17312 17318
* 10789 216
+ 17258 10884
= 17320 17321
* 15869 8
* 15869 5
+ 17324 16092
= 17323 17325
all 17326
spec 74 10709 2007
spec 17327 51 17328
spec 17322 10696 17329
subst 17249 17257 17250 17319 17330
subst 17249 17250 17203 17255 17331
refl 17246
law 17333
subst 17248 17240 17203 17332 17334
+ 1 17243
= 17244 17336
= 17242 1
* 51 10696
+ 2069 17339
* 51 10749
+ 2069 17341
= 17342 1
+ 51 17339
+ 51 17341
= 17345 216
spec 56 10696 2007
refl 17344
law 17348
subst 17346 17339 10696 17347 17349
+ 1 17341
= 17342 17351
refl 17340
law 17353
subst 17352 2069 51 6035 17354
subst 17343 17344 17197 17350 17355
* 51 216
+ 2069 55
= 17357 17358
spec 16653 51 16654
spec 17359 10696 17360
subst 17338 17340 17197 17356 17361
refl 17241
law 17363
subst 17337 17239 17197 17362 17364
subst 17245 17246 17204 17335 17365
* 17199 1
+ 55 10884
= 17367 17368
spec 15386 10709 15387
spec 17369 17197 17370
subst 17202 17241 17204 17366 17371
subst 17202 17204 17191 17238 17372
* 17196 1217
* 17199 17180
= 17375 17367
= 17180 1
+ 10696 51
spec 10752 51 10753
s 10696
+ 10749 51
= 1 17381
= 17381 1
+ 10696 0
s 17384
+ 10749 0
s 17386
= 17387 193
add0 10696
law 17389
refl 17385
law 17391
subst 17388 17384 10696 17390 17392
addS 10696 0
law 17394
subst 17383 17385 17380 17393 17395
refl 17378
law 17397
subst 17382 17378 17380 17396 17398
= 17180 193
refl 1217
law 17401
subst 17400 70 10696 10715 17402
subst 17377 17380 17378 17399 17403
subst 17377 17378 17197 17379 17404
refl 17374
law 17406
subst 17376 1217 17197 17405 17407
* 1 17180
= 17193 17409
= 17192 1
+ 10709 51
spec 17253 51 17254
s 10709
+ 10789 51
= 1 17415
= 17415 1
+ 10709 0
s 17418
+ 10789 0
s 17420
= 17421 193
add0 10709
law 17423
refl 17419
law 17425
subst 17422 17418 10709 17424 17426
addS 10709 0
law 17428
subst 17417 17419 17414 17427 17429
refl 17412
law 17431
subst 17416 17412 17414 17430 17432
= 17192 193
refl 1222
law 17435
subst 17434 69 10709 10892 17436
subst 17411 17414 17412 17433 17437
subst 17411 17412 17196 17413 17438
refl 1223
law 17440
subst 17410 1222 17196 17439 17441
subst 17195 17374 17198 17408 17442
subst 17195 17198 17191 17373 17443
subst 17194 1223 17191 17444 17441
+ 17190 51
+ 10749 10789
+ 17205 17447
+ 17448 51
= 17449 1
+ 51 17189
+ 17188 17451
+ 17205 216
+ 51 17214
= 17453 17454
* 17 15872
+ 17456 8
+ 17456 1
+ 5 17458
= 17457 17459
all 17460
spec 34 17188 2007
spec 17461 51 17462
spec 17455 17189 17463
+ 17189 51
+ 17188 17465
+ 17447 51
+ 17205 17467
= 17468 17214
= 17467 1
+ 10696 17196
+ 10749 216
= 17472 17230
spec 17222 51 17223
spec 17473 10709 17474
+ 10696 17412
+ 10749 17415
= 17477 10750
refl 17476
law 17479
subst 17478 17412 17196 17413 17480
+ 17447 1
+ 10749 17251
= 17482 17483
+ 12218 5
+ 17485 1
= 17486 17218
all 17487
spec 23 10696 2007
spec 17488 10709 17489
spec 17484 51 17490
subst 17470 17476 17471 17481 17491
subst 17470 17471 17451 17475 17492
refl 17466
law 17494
subst 17469 17465 17451 17493 17495
+ 17448 1
+ 17205 17482
= 17497 17498
+ 17456 5
+ 17500 1
= 17501 17457
all 17502
spec 23 17188 2007
spec 17503 17189 17504
spec 17499 51 17505
subst 17450 17466 17452 17496 17506
subst 17450 17452 17191 17464 17507
s 17190
= 1 17449
+ 17190 0
s 17511
+ 17448 0
s 17513
= 17514 193
add0 17190
law 17516
refl 17512
law 17518
subst 17515 17511 17190 17517 17519
addS 17190 0
law 17521
subst 17450 17512 17509 17520 17522
refl 17446
law 17524
subst 17510 17446 17509 17523 17525
= 17184 193
= 17183 1
+ 10783 5
+ 1 17529
* 17 17530
* 5 10789
+ 17532 17
+ 5 17533
* 112 17534
= 17535 1
* 17 17529
+ 70 17537
* 112 17533
+ 148 17539
= 17540 1
+ 10696 17537
+ 10749 17539
= 17543 10750
= 17539 1
* 17 10783
+ 17546 69
* 112 17532
+ 17548 971
= 17549 1
+ 17188 69
+ 17205 971
= 17552 17214
refl 17551
law 17554
subst 17553 69 10709 10892 17555
+ 1 971
= 17549 17557
= 17548 1
* 17 10709
* 1 17560
* 5 16541
= 17562 59
= 16541 1
* 10709 17
spec 10886 17 10887
* 69 17
= 16547 581
refl 17567
law 17569
subst 17568 69 10709 10892 17570
= 1 16547
* 971 1
* 112 70
= 17573 17574
spec 10873 5 10874
spec 17575 17 17576
subst 17572 17567 17560 17577 17570
subst 17564 17567 17565 17571 17578
subst 17564 17565 17187 17566 17579
refl 17561
law 17581
subst 17563 17560 17187 17580 17582
* 10696 10709
spec 10860 10709 10861
* 70 10709
* 148 10789
= 17587 15847
refl 17586
law 17589
subst 17588 70 10696 10715 17590
= 1 17587
spec 10819 10709 10875
subst 17592 17586 17546 17593 17590
subst 17559 17586 17584 17591 17594
subst 17559 17584 17561 17585 17595
subst 17559 17561 17188 17583 17596
refl 17547
law 17598
subst 17558 17546 17188 17597 17599
subst 17550 17551 17203 17556 17600
+ 17532 1
* 112 17602
+ 17548 1045
= 17603 17604
spec 16065 10783 16066
spec 17605 5 17606
subst 17545 17547 17203 17601 17607
refl 17542
law 17609
subst 17544 17537 17203 17608 17610
+ 1 17539
= 17540 17612
refl 17538
law 17614
subst 17613 70 10696 10715 17615
subst 17541 17542 17209 17611 17616
spec 16065 1 16066
spec 15234 17529 17618
subst 17536 17538 17209 17617 17619
subst 17536 17209 17190 17225 17620
= 17183 1045
= 17182 1
+ 17529 1
+ 17533 5
= 17625 1
+ 10783 13
+ 17532 8
+ 5 17602
= 17628 17629
* 17 15869
+ 17631 8
+ 17631 1
+ 5 17633
= 17632 17634
all 17635
spec 34 10783 2007
spec 17636 1 17637
spec 17630 5 17638
+ 10783 8
+ 17532 18
= 17641 17602
refl 17640
law 17643
subst 17642 8 13 15429 17644
+ 17533 1
+ 17532 25
= 17646 17647
+ 17631 5
+ 17649 1
= 17650 17632
all 17651
spec 23 10783 2007
spec 17652 5 17653
spec 17648 1 17654
subst 17626 17640 17627 17645 17655
subst 17626 17627 17530 17639 17656
= 17182 13
= 17181 1
* 5 17197
* 17 17200
= 17661 1
+ 5 10783
spec 14538 10783 14539
+ 1951 10797
+ 6102 10799
= 17666 1
+ 5 10797
+ 17 10799
= 17669 25
refl 17668
law 17671
subst 17670 10797 10783 10826 17672
+ 1 10799
= 17666 17674
refl 17665
law 17676
subst 17675 1951 5 6033 17677
subst 17667 17668 17663 17673 17678
spec 15250 10696 15251
subst 17662 17665 17663 17679 17680
subst 17662 17663 17529 17664 17681
= 17181 70
refl 1218
law 17684
subst 17683 1217 17197 17405 17685
subst 17659 17660 17529 17682 17686
refl 1219
law 17688
subst 17658 1218 17529 17687 17689
subst 17623 17624 17530 17657 17690
refl 1220
law 17692
subst 17622 1219 17530 17691 17693
subst 17528 17531 17190 17621 17694
refl 1221
law 17696
subst 17527 1220 17190 17695 17697
subst 17185 17509 17446 17526 17698
subst 17185 17446 17191 17508 17699
subst 17185 17191 1223 17445 17700
gen 17701
gen 17702
gen 17703
mp 1227 17179 17704
intro 17705
* 12489 5
* 13143 1
s 17708
= 17707 17709
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
= 58 259
imp 17717 89
all 17718
spec 13978 193 2007
spec 452 1 2007
mp 452 17720 17721
= 113 127
imp 17723 89
all 17724
imp 17725 89
imp 1351 186
imp 13818 17727
spec 16831 17 16832
spec 17728 112 17729
+ 193 5
= 17731 17
spec 1022 5 2007
+ 6 17
= 17734 1
+ 51 13
+ 168 5
= 1 17737
= 17737 1
+ 51 17
+ 17740 5
= 17741 1
+ 51 18
= 17743 216
refl 16684
law 17745
subst 17744 8 13 15429 17746
+ 17740 1
+ 51 25
= 17748 17749
spec 17234 5 17235
spec 17750 1 17751
subst 17742 16684 17736 17747 17752
= 17737 13
= 168 1
+ 5 51
spec 14538 51 14539
+ 17 51
= 1 17758
= 17758 1
s 2079
s 2091
= 17762 193
refl 17761
law 17764
subst 17763 2079 5 6011 17765
addS 5 0
law 17767
subst 17760 17761 6 17766 17768
refl 17756
law 17770
subst 17759 17756 6 17769 17771
subst 17755 17756 15382 17757 17772
refl 7
law 17774
subst 17754 6 15382 17773 17775
subst 17739 17232 17736 17753 17776
subst 17738 7 17736 17777 17775
+ 216 5
spec 17234 1 17235
spec 17233 5 17780
= 17734 42
= 6 1
+ 1 51
spec 15 1 2007
spec 14 51 17785
= 1 17756
= 17756 1
+ 1 0
s 17789
= 17761 193
add0 1
law 17792
refl 17790
law 17794
subst 17791 17789 1 17793 17795
addS 1 0
law 17797
subst 17788 17790 193 17796 17798
refl 17784
law 17800
subst 17787 17784 193 17799 17801
subst 17783 17784 216 17786 17802
refl 17731
law 17804
subst 17782 193 216 17803 17805
subst 17735 17779 17736 17781 17806
subst 17735 17736 7 17778 17807
subst 17735 7 17 2007 17808
mp 17732 17733 17809
intro 17810
mp 1024 17730 17811
mp 17726 17812 2007
mp 14560 17722 17813
* 14131 5
s 17102
= 17815 17816
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
* 12489 1
* 12488 12488
* 12488 17825
s 17826
= 17824 17827
imp 17828 89
all 17829
= 216 12488
imp 17831 89
all 17832
imp 17833 89
spec 1167 1195 2007
= 216 265
imp 17836 89
all 17837
imp 17838 89
imp 224 17839
imp 14743 17840
spec 231 168 2007
spec 17841 259 17842
mp 14739 17843 14774
mp 14025 17844 2007
mp 17834 17835 17845
* 260 534
s 17847
* 17848 5
s 17087
= 17849 17850
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
* 257 17
* 257 14130
* 17858 17859
+ 17860 5
* 14131 17861
= 17862 17816
imp 17863 89
all 17864
imp 17865 89
* 280 12488
* 1970 17867
+ 17868 1
spec 17855 17869 2007
* 12489 17869
* 13143 17868
s 17872
= 17871 17873
spec 17864 17868 2007
= 17862 1
* 12489 17868
+ 17877 17824
* 14131 17860
+ 17879 17815
= 17880 1
+ 17877 17827
* 14130 14130
* 14130 17883
s 17884
+ 17879 17885
= 17886 1
* 1304 17868
s 17888
+ 17877 17889
* 13056 17860
s 17891
+ 17879 17892
= 17893 1
+ 12489 1304
* 17895 17868
s 17896
+ 14131 13056
* 17898 17860
s 17899
* 1 17860
s 17901
= 17900 17902
= 1 13172
= 13172 1
+ 280 168
* 17906 396
s 17907
+ 257 280
* 17909 482
s 17910
= 17911 1
+ 12488 1304
s 17913
= 1 17898
+ 14131 1
+ 14130 1
s 17917
= 17916 17918
spec 11 12488 2007
spec 17919 1304 17920
refl 17895
law 17922
subst 17915 17895 17914 17921 17923
= 17911 193
* 17909 1
+ 268 285
= 17926 17927
+ 260 5
* 17929 1
* 260 1
+ 17931 59
= 17930 17932
all 17933
spec 80 280 2007
spec 17934 168 17935
spec 17928 396 17936
refl 17908
law 17938
subst 17925 17907 17913 17937 17939
subst 17912 17914 17895 17924 17940
s 11399
= 13172 17942
+ 280 17
s 17944
= 1 17909
addS 280 17
law 17947
refl 17906
law 17949
subst 17946 17906 17945 17948 17950
= 260 193
+ 257 112
= 1 17953
refl 17944
law 17955
subst 17954 17944 127 2007 17956
refl 257
law 17958
subst 17952 127 17944 17957 17959
subst 15393 17945 17906 17951 17960
refl 13143
law 17962
subst 17943 257 17906 17961 17963
subst 17905 17908 17895 17941 17964
subst 17904 13143 17895 17965 17963
refl 17897
law 17967
subst 17903 17895 13143 17966 17968
+ 17877 17888
s 17970
+ 17879 17891
s 17972
= 17973 193
= 1 17899
* 17898 1
* 14131 1
* 13056 1
+ 17977 17978
= 17976 17979
+ 17848 5
* 17981 1
* 17848 1
+ 17983 59
= 17982 17984
all 17985
spec 80 12489 2007
spec 17986 1304 17987
spec 17980 17868 17988
refl 17896
law 17990
subst 17975 17896 17970 17989 17991
refl 17971
law 17993
subst 17974 17970 17896 17992 17994
addS 17877 17888
law 17996
subst 17894 17971 17897 17995 17997
subst 17894 17897 17873 17969 17998
+ 17879 193
= 17886 18000
= 1 17891
= 17891 1
* 168 1970
* 396 17867
* 18004 18005
* 482 17859
* 1 18007
= 18008 17884
* 280 17858
= 1 18010
= 18010 1
* 168 5
* 280 18013
* 280 17
* 257 18015
= 18016 268
refl 18014
law 18018
subst 18017 18013 396 2007 18019
+ 17532 10749
+ 10709 18021
+ 5 18022
= 1 18016
= 18016 1
+ 5 10709
* 16009 18026
* 15364 15851
= 18028 1
+ 18026 18021
+ 15851 1
+ 17 17251
= 18031 18032
spec 15128 10709 15129
spec 18033 18021 18034
* 51 18026
* 112 18026
+ 18036 18037
* 51 15851
* 127 15851
+ 18039 18040
= 18041 1
+ 18026 18037
+ 15851 18040
= 18044 18031
= 18040 1
+ 10749 17532
+ 1 12218
= 17219 18048
spec 15 10749 2007
spec 18049 17532 18050
+ 148 10903
* 127 10789
+ 146 18053
= 18054 1
+ 10749 10903
+ 12218 18053
= 18057 17219
= 18053 1
* 17 1531
= 18060 70
refl 10908
law 18062
subst 18061 971 10789 16247 18063
* 10749 17
* 12218 1
* 17 6117
= 18066 18067
spec 10820 112 10821
spec 18068 17 18069
* 146 112
= 18071 581
refl 10916
law 18073
subst 18072 148 10749 16582 18074
= 1 18071
* 146 1
* 127 70
= 18077 18078
spec 16557 5 16558
spec 18079 17 18080
subst 18076 10916 10903 18081 18074
subst 18059 10916 18065 18075 18082
subst 18059 18065 10908 18070 18083
subst 18059 10908 17532 18064 18084
refl 18056
law 18086
subst 18058 10903 17532 18085 18087
+ 1 18053
= 18054 18089
refl 18052
law 18091
subst 18090 148 10749 16582 18092
subst 18055 18056 18047 18088 18093
* 127 25
+ 146 6117
= 18095 18096
* 259 8
+ 10560 10450
= 18098 18099
all 18100
spec 74 112 2007
spec 18101 5 18102
spec 18097 10709 18103
subst 18046 18052 18047 18094 18104
subst 18046 18047 18021 18051 18105
refl 18043
law 18107
subst 18045 18037 18021 18106 18108
+ 1 18040
= 18041 18110
= 18039 1
* 51 10709
+ 377 18113
+ 12383 16628
= 18115 1
+ 5 18113
+ 17 16628
= 18118 25
spec 56 10709 2007
refl 18117
law 18121
subst 18119 18113 10709 18120 18122
+ 1 16628
= 18115 18124
refl 18114
law 18126
subst 18125 377 5 16642 18127
subst 18116 18117 18026 18123 18128
spec 16649 10709 16655
subst 18112 18114 18026 18129 18130
refl 18038
law 18132
subst 18111 18036 18026 18131 18133
subst 18042 18043 18030 18109 18134
spec 16750 18026 16751
subst 18029 18038 18030 18135 18136
subst 18029 18030 18023 18035 18137
* 16009 18013
* 15364 18015
= 18140 16748
= 18015 1
* 17740 5
* 16009 17
= 18144 1
+ 377 69
+ 12383 971
= 18147 1
+ 5 69
+ 17 971
= 18150 25
refl 18149
law 18152
subst 18151 69 10709 10892 18153
= 18147 17557
refl 18146
law 18156
subst 18155 377 5 16642 18157
subst 18148 18149 18026 18154 18158
= 16729 16732
spec 15386 17 15387
spec 18160 5 18161
subst 18145 18146 18026 18159 18162
= 18015 10696
= 280 1
spec 10740 51 10741
= 1 16204
= 16204 1
= 16208 193
refl 17762
law 18170
subst 18169 2091 17 6000 18171
addS 17 0
law 18173
subst 18168 17762 168 18172 18174
refl 17758
law 18176
subst 18167 17758 168 18175 18177
subst 18165 17758 17740 18166 18178
refl 18013
law 18180
subst 18164 168 17740 18179 18181
subst 18142 18143 18026 18163 18182
refl 18139
law 18184
subst 18141 18013 18026 18183 18185
* 1 18015
= 18016 18187
subst 18188 280 16009 16219 18019
subst 18025 18139 18027 18186 18189
subst 18025 18027 18023 18138 18190
subst 18024 18014 18023 18191 18019
+ 5 10749
* 17740 18193
+ 17 12218
* 16009 18195
= 18196 1
+ 10709 17532
+ 18193 18198
+ 10789 17631
+ 18195 18200
= 18201 1
+ 10749 18198
+ 5 18203
+ 12218 18200
+ 17 18205
= 18206 25
= 18205 1
+ 10709 18047
+ 12218 17631
+ 10789 18210
= 18211 17251
refl 18209
law 18213
subst 18212 18047 18021 18051 18214
+ 12218 17251
+ 10789 17219
= 18216 18217
+ 1453 8
+ 1453 1
+ 5 18220
= 18219 18221
all 18222
spec 34 10749 2007
spec 18223 10709 18224
spec 18218 17532 18225
subst 18208 18209 18022 18215 18226
refl 18204
law 18228
subst 18207 18203 18022 18227 18229
+ 18195 1
+ 17 17219
= 18231 18232
spec 15128 10749 15129
spec 18233 18198 18234
subst 18202 18204 18023 18230 18235
* 51 18193
* 17 18193
+ 18237 18238
* 51 18195
* 112 18195
+ 18240 18241
= 18242 1
+ 18193 18238
+ 18195 18241
= 18245 18231
= 18241 1
+ 69 10799
* 112 12218
+ 971 18249
= 18250 1
+ 10709 10799
+ 10789 18249
= 18253 17251
= 18249 1
* 10709 112
spec 10886 112 10887
* 971 127
= 18258 15714
refl 10811
law 18260
subst 18259 69 10709 10892 18261
= 1 18258
spec 17575 112 17576
subst 18263 10811 10799 18264 18261
subst 18255 10811 18256 18262 18265
subst 18255 18256 17532 18257 18266
refl 18252
law 18268
subst 18254 10799 17532 18267 18269
+ 1 18249
= 18250 18271
refl 18248
law 18273
subst 18272 69 10709 10892 18274
subst 18251 18252 18198 18270 18275
* 112 25
+ 971 1045
= 18277 18278
spec 16065 5 16066
spec 18279 10749 18280
subst 18247 18248 18198 18276 18281
refl 18244
law 18283
subst 18246 18238 18198 18282 18284
+ 1 18241
= 18242 18286
= 18240 1
+ 377 17341
* 51 12218
+ 12383 18290
= 18291 1
+ 5 17341
+ 17 18290
= 18294 25
spec 56 10749 2007
refl 18293
law 18297
subst 18295 17341 10749 18296 18298
+ 1 18290
= 18291 18300
refl 18289
law 18302
subst 18301 377 5 16642 18303
subst 18292 18293 18193 18299 18304
spec 16649 10749 16655
subst 18288 18289 18193 18305 18306
refl 18239
law 18308
subst 18287 18237 18193 18307 18309
subst 18243 18244 18199 18285 18310
spec 18160 18193 18161
subst 18197 18239 18199 18311 18312
subst 18197 18199 18023 18236 18313
* 17740 1970
* 16009 17858
= 18316 16729
= 17858 1
* 16009 5
* 15364 17
= 18320 1
+ 377 148
+ 12383 146
= 18323 1
+ 5 148
+ 17 146
= 18326 25
refl 18325
law 18328
subst 18327 148 10749 16582 18329
+ 1 146
= 18323 18331
refl 18322
law 18333
subst 18332 377 5 16642 18334
subst 18324 18325 18193 18330 18335
spec 16750 5 16751
subst 18321 18322 18193 18336 18337
= 17858 10696
refl 1970
law 18340
subst 18339 280 16009 16219 18341
subst 18318 18319 18193 18338 18342
refl 18315
law 18344
subst 18317 1970 18193 18343 18345
* 1 17858
= 18010 18347
refl 18004
law 18349
subst 18348 168 17740 18179 18350
subst 18012 18315 18194 18346 18351
subst 18012 18194 18023 18314 18352
subst 18012 18023 18014 18192 18353
subst 18012 18014 12488 18020 18354
subst 18011 18004 12488 18355 18350
* 14130 1
= 18357 17884
= 1 18007
= 18007 1
* 396 280
* 18361 12488
* 482 257
* 18363 14130
* 1 14130
= 18364 18365
spec 11704 280 11705
refl 18362
law 18368
subst 18366 18361 12488 18367 18369
= 1 18364
* 18363 1
* 482 268
= 18372 18373
spec 11769 280 11770
spec 18374 12488 18375
subst 18371 18362 18005 18376 18369
subst 18360 18362 17825 18370 18377
refl 18005
law 18379
subst 18359 18005 17825 18378 18380
refl 17826
law 18382
subst 18358 17825 18005 18381 18383
subst 18009 12488 18004 18356 18384
* 17858 1
* 13056 18386
* 18010 10476
= 18387 18388
* 13102 59
* 534 1
* 265 18391
= 18390 18392
all 18393
* 260 17
* 18395 59
* 554 70
= 18396 18397
all 18398
all 18399
spec 1174 168 2007
spec 18400 396 18401
spec 18394 1970 18402
spec 18389 17867 18403
subst 18003 18006 17826 18385 18404
refl 17888
law 18406
subst 18002 17888 17826 18405 18407
refl 17882
law 18409
subst 18001 17826 17888 18408 18410
subst 17887 17890 17873 17999 18411
+ 17879 1
= 17880 18413
refl 17878
law 18415
subst 18414 17824 17827 2007 18416
subst 17881 17882 17873 18412 18417
+ 17860 1
* 14131 18419
+ 17879 17977
= 18420 18421
* 17848 8
+ 17849 17983
= 18423 18424
all 18425
spec 74 12489 2007
spec 18426 17868 18427
spec 18422 1 18428
subst 17876 17878 17873 18418 18429
mp 17874 17875 18430
intro 18431
mp 17866 17870 18432
intro 18433
mp 17857 2007 18434
intro 18435
gen 18436
mp 17830 17846 18437
intro 18438
dne 18439
mp 17823 2007 18440
intro 18441
gen 18442
mp 17719 17814 18443
intro 18444
dne 18445
mp 17716 2007 18446
intro 18447
gen 18448
mp 252 2007 18449
intro 18450
dne 18451
intro 18452
intro 18453
intro 18454
intro 18455
gen 18456
gen 18457
gen 18458
gen 18459
mp 1216 17706 18460
intro 18461
* 1531 69
= 18463 1
* 112 83
* 112 69
* 127 18466
= 18467 1
* 112 10805
* 146 148
= 1 18470
spec 18079 70 18080
refl 1170
law 18473
subst 18471 1170 18469 18472 18474
= 18467 6117
= 18466 1
* 17 148
= 1 18478
= 18478 1
= 18478 70
refl 10805
law 18482
subst 18481 70 10696 10715 18483
subst 18480 10797 10783 10826 18484
subst 18479 10805 10783 18485 18483
= 18466 1045
refl 83
law 18488
subst 18487 59 64 10723 18489
subst 18477 10901 10783 10926 18490
subst 18477 10783 10805 18486 18491
refl 18465
law 18493
subst 18476 83 10805 18492 18494
subst 18468 18469 1170 18475 18495
spec 16556 59 16559
subst 18464 18465 1170 18496 18497
gen 18498
gen 18499
gen 18500
gen 18501
mp 1175 18462 18502
intro 18503
spec 1019 1 2007
mp 224 18505 2007
* 168 1
* 17 17186
s 18508
= 18507 18509
imp 18510 89
all 18511
imp 18512 89
s 59
* 6 18514
= 18515 1162
spec 18511 18514 2007
s 64
* 193 18518
* 1 10773
s 18520
= 18519 18521
subst 1063 5 193 2007 10950
* 6 5
s 18524
* 12733 18525
= 18526 1
+ 10773 18520
+ 10773 18528
+ 10773 18529
+ 1 18530
+ 1 18531
+ 1 18532
+ 51 18533
+ 51 18534
* 193 193
* 193 18536
s 18537
* 6 6
* 6 18539
s 18540
= 1 18541
= 18541 1
+ 18534 51
+ 1160 1161
+ 1160 18545
+ 1160 18546
+ 5 18547
+ 5 18548
+ 5 18549
+ 51 18550
+ 18551 51
= 18552 1
+ 18533 51
+ 51 18554
+ 18550 51
+ 51 18556
= 18557 216
= 18556 1
+ 51 18532
+ 1 18560
spec 16685 18532 16687
+ 18532 51
+ 1 18563
+ 18549 51
+ 5 18565
= 18566 8
= 18565 1
+ 51 18531
+ 1 18569
spec 16685 18531 16687
+ 18531 51
+ 1 18572
+ 18548 51
+ 5 18574
= 18575 8
= 18574 1
+ 51 18530
+ 1 18578
spec 16685 18530 16687
+ 18530 51
+ 1 18581
+ 18547 51
+ 5 18583
= 18584 8
= 18583 1
+ 51 18529
+ 10773 18587
+ 1160 216
+ 1160 1
+ 51 18590
= 18589 18591
+ 17186 8
+ 17186 1
+ 5 18594
= 18593 18595
all 18596
spec 34 10773 2007
spec 18597 51 18598
spec 18592 18529 18599
+ 18529 51
+ 10773 18601
+ 18546 51
+ 1160 18603
= 18604 18590
= 18603 1
+ 51 18528
+ 10773 18607
spec 18592 18528 18599
+ 18528 51
+ 10773 18610
+ 18545 51
+ 1160 18612
= 18613 18590
= 18612 1
+ 51 18520
+ 10773 18616
spec 18592 18520 18599
+ 18520 51
+ 10773 18619
+ 1161 51
+ 1160 18621
= 18622 18590
+ 1161 1
+ 1 1161
= 18624 18625
spec 15 18520 2007
spec 18626 51 18627
refl 18620
law 18629
subst 18623 18619 18616 18628 18630
+ 18545 1
+ 1160 18624
= 18632 18633
+ 17186 5
+ 18635 1
= 18636 18593
all 18637
spec 23 10773 2007
spec 18638 18520 18639
spec 18634 51 18640
subst 18615 18620 18617 18631 18641
subst 18615 18617 18607 18618 18642
refl 18611
law 18644
subst 18614 18610 18607 18643 18645
+ 18546 1
+ 1160 18632
= 18647 18648
spec 18638 18528 18639
spec 18649 51 18650
subst 18606 18611 18608 18646 18651
subst 18606 18608 18587 18609 18652
refl 18602
law 18654
subst 18605 18601 18587 18653 18655
+ 18547 1
+ 1160 18647
= 18657 18658
spec 18638 18529 18639
spec 18659 51 18660
subst 18586 18602 18588 18656 18661
subst 18586 18588 18578 18600 18662
refl 18582
law 18664
subst 18585 18581 18578 18663 18665
+ 18548 1
+ 5 18657
= 18667 18668
spec 22 18530 15170
spec 18669 51 18670
subst 18577 18582 18579 18666 18671
subst 18577 18579 18569 18580 18672
refl 18573
law 18674
subst 18576 18572 18569 18673 18675
+ 18549 1
+ 5 18667
= 18677 18678
spec 22 18531 15170
spec 18679 51 18680
subst 18568 18573 18570 18676 18681
subst 18568 18570 18560 18571 18682
refl 18564
law 18684
subst 18567 18563 18560 18683 18685
+ 18550 1
+ 5 18677
= 18687 18688
spec 22 18532 15170
spec 18689 51 18690
subst 18559 18564 18561 18686 18691
subst 18559 18561 18534 18562 18692
refl 18555
law 18694
subst 18558 18554 18534 18693 18695
+ 18551 1
+ 51 18687
= 18697 18698
spec 17234 18533 17235
spec 18699 51 18700
subst 18553 18555 18535 18696 18701
s 18534
= 1 18552
+ 18534 0
s 18705
+ 18551 0
s 18707
= 18708 193
add0 18534
law 18710
refl 18706
law 18712
subst 18709 18705 18534 18711 18713
addS 18534 0
law 18715
subst 18553 18706 18703 18714 18716
refl 18544
law 18718
subst 18704 18544 18703 18717 18719
= 18541 193
= 18540 1
+ 1 10773
+ 1 18723
+ 51 18724
* 216 18725
+ 5 1160
+ 5 18727
+ 51 18728
* 15382 18729
= 18730 1
+ 1 18529
+ 18725 18732
+ 5 18546
+ 18729 18734
= 18735 1
+ 18724 18732
+ 51 18737
+ 18728 18734
+ 51 18739
= 18740 216
= 18739 1
+ 18723 18732
+ 1 18743
+ 18727 18734
+ 5 18745
= 18746 8
= 18745 1
+ 10773 18732
+ 1 18749
+ 1160 18734
+ 5 18751
= 18752 8
+ 1160 8
+ 5 18590
= 18754 18755
spec 18597 1 18598
spec 18756 18529 18757
refl 18750
law 18759
subst 18753 18749 18531 18758 18760
+ 18727 1
= 18762 18755
spec 22 10773 15170
spec 18763 18732 18764
subst 18748 18750 18532 18761 18765
refl 18744
law 18767
subst 18747 18743 18532 18766 18768
+ 18728 1
+ 5 18762
= 18770 18771
spec 22 18723 15170
spec 18772 18732 18773
subst 18742 18744 18533 18769 18774
refl 18738
law 18776
subst 18741 18737 18533 18775 18777
+ 18729 1
+ 51 18770
= 18779 18780
spec 17234 18724 17235
spec 18781 18732 18782
subst 18736 18738 18534 18778 18783
* 51 18725
* 1 18725
+ 18785 18786
* 51 18729
* 5 18729
+ 18788 18789
= 18790 1
+ 18725 18786
+ 18729 18789
= 18793 18779
= 18789 1
* 1 18724
+ 52 18796
* 5 18728
+ 1951 18798
= 18799 1
+ 1 18796
+ 5 18798
= 18802 8
= 18798 1
* 1 18723
+ 10773 18805
* 5 18727
+ 1160 18807
= 18808 18590
* 5 8
+ 1160 59
= 18810 18811
spec 73 1 15271
spec 18812 10773 18813
refl 18806
law 18815
subst 18809 18805 18528 18814 18816
spec 18812 18723 18813
subst 18804 18806 18529 18817 18818
refl 18801
law 18820
subst 18803 18796 18529 18819 18821
+ 1 18798
= 18799 18823
refl 18797
law 18825
subst 18824 52 1 15279 18826
subst 18800 18801 18732 18822 18827
spec 15286 18724 15287
subst 18795 18797 18732 18828 18829
refl 18792
law 18831
subst 18794 18786 18732 18830 18832
+ 1 18789
= 18790 18834
= 18788 1
* 51 18724
+ 2069 18837
* 51 18728
+ 2069 18839
= 18840 1
+ 51 18837
+ 51 18839
= 18843 216
= 18839 1
* 51 18723
+ 55 18846
* 51 18727
+ 377 18848
= 18849 1
+ 1 18846
+ 5 18848
= 18852 8
= 18848 1
* 51 10773
+ 55 18855
* 51 1160
+ 377 18857
= 18858 1
+ 1 18855
+ 5 18857
= 18861 8
spec 56 10773 2007
refl 18860
law 18864
subst 18862 18855 10773 18863 18865
+ 1 18857
= 18858 18867
refl 18856
law 18869
subst 18868 55 1 15778 18870
subst 18859 18860 18723 18866 18871
spec 16653 1 16654
spec 16652 10773 18873
subst 18854 18856 18723 18872 18874
refl 18851
law 18876
subst 18853 18846 18723 18875 18877
+ 1 18848
= 18849 18879
refl 18847
law 18881
subst 18880 55 1 15778 18882
subst 18850 18851 18724 18878 18883
spec 16652 18723 18873
subst 18845 18847 18724 18884 18885
refl 18842
law 18887
subst 18844 18837 18724 18886 18888
+ 1 18839
= 18840 18890
refl 18838
law 18892
subst 18891 2069 51 6035 18893
subst 18841 18842 18725 18889 18894
spec 17359 18724 17360
subst 18836 18838 18725 18895 18896
refl 18787
law 18898
subst 18835 18785 18725 18897 18899
subst 18791 18792 18733 18833 18900
spec 15386 1 15387
spec 15385 18725 18902
subst 18731 18787 18733 18901 18903
subst 18731 18733 18534 18784 18904
* 216 18536
* 15382 18539
= 18907 15383
= 18539 1
* 216 216
* 15382 15382
= 18911 1
+ 216 18723
spec 17233 18723 17780
* 1 216
+ 17357 18915
* 51 15382
* 5 15382
+ 18917 18918
= 18919 1
+ 216 18915
+ 15382 18918
= 18922 17232
= 18918 1
+ 52 10773
+ 1951 1160
+ 1 1160
= 18926 18927
refl 18925
law 18929
subst 18928 52 1 15279 18930
spec 15286 1 15287
subst 18924 18925 18723 18931 18932
refl 18921
law 18934
subst 18923 18915 18723 18933 18935
+ 1 18918
= 18919 18937
= 18917 1
+ 2069 377
= 18940 1
+ 51 55
+ 51 377
= 18943 216
refl 18942
law 18945
subst 18944 55 1 15778 18946
+ 1 377
= 18940 18948
refl 17358
law 18950
subst 18949 2069 51 6035 18951
subst 18941 18942 216 18947 18952
spec 17359 1 17360
subst 18939 17358 216 18953 18954
refl 18916
law 18956
subst 18938 17357 216 18955 18957
subst 18920 18921 18913 18936 18958
spec 15385 216 18902
subst 18912 18916 18913 18959 18960
subst 18912 18913 18725 18914 18961
* 216 193
* 15382 6
= 18964 15383
refl 18963
law 18966
subst 18965 193 216 17803 18967
* 1 6
= 18539 18969
refl 18536
law 18971
subst 18970 193 216 17803 18972
subst 18909 18963 18910 18968 18973
subst 18909 18910 18725 18962 18974
refl 18906
law 18976
subst 18908 18536 18725 18975 18977
* 1 18539
= 18540 18979
refl 18537
law 18981
subst 18980 193 216 17803 18982
subst 18722 18906 18726 18978 18983
subst 18722 18726 18534 18905 18984
refl 18538
law 18986
subst 18721 18537 18534 18985 18987
subst 18543 18703 18544 18720 18988
subst 18543 18544 18535 18702 18989
subst 18542 18538 18535 18990 18987
+ 51 216
+ 51 18723
* 18992 18993
+ 51 15382
+ 51 18727
* 18995 18996
= 18997 1
+ 1 18732
+ 51 18999
+ 18993 19000
+ 5 18734
+ 51 19002
+ 18996 19003
= 19004 1
+ 18723 19000
+ 51 19006
+ 18727 19003
+ 51 19008
= 19009 216
= 19008 1
+ 10773 19000
+ 1 19012
+ 1160 19003
+ 5 19014
= 19015 8
= 19014 1
+ 10773 18999
+ 51 19018
+ 1160 19002
+ 51 19020
= 19021 216
= 19020 1
spec 18756 18732 18757
subst 19023 18750 18532 18761 19024
refl 19019
law 19026
subst 19022 19018 18532 19025 19027
spec 18592 18999 18599
subst 19017 19019 18560 19028 19029
refl 19013
law 19031
subst 19016 19012 18560 19030 19032
spec 18763 19000 18764
subst 19011 19013 18561 19033 19034
subst 19011 18561 18534 18562 19035
refl 19007
law 19037
subst 19010 19006 18534 19036 19038
+ 18996 1
+ 51 18762
= 19040 19041
spec 17234 18723 17235
spec 19042 19000 19043
subst 19005 19007 18535 19039 19044
* 51 18993
* 216 18993
+ 19046 19047
* 51 18996
* 15382 18996
+ 19049 19050
= 19051 1
+ 18993 19047
+ 18996 19050
= 19054 19040
= 19050 1
+ 1 18528
+ 18993 19057
+ 5 18545
+ 18996 19059
= 19060 1
+ 18723 19057
+ 51 19062
+ 18727 19059
+ 51 19064
= 19065 216
= 19064 1
+ 10773 19057
+ 1 19068
+ 1160 19059
+ 5 19070
= 19071 8
spec 18756 18528 18757
refl 19069
law 19074
subst 19072 19068 18732 19073 19075
spec 18763 19057 18764
subst 19067 19069 18999 19076 19077
refl 19063
law 19079
subst 19066 19062 18999 19078 19080
spec 19042 19057 19043
subst 19061 19063 19000 19081 19082
* 1 18993
+ 19046 19084
* 5 18996
+ 19049 19086
= 19087 1
+ 18993 19084
+ 18996 19086
= 19090 19040
= 19086 1
+ 52 18805
+ 1951 18807
= 19094 1
+ 1 18805
+ 5 18807
= 19097 8
refl 19096
law 19099
subst 19098 18805 18528 18814 19100
+ 1 18807
= 19094 19102
refl 19093
law 19104
subst 19103 52 1 15279 19105
subst 19095 19096 19057 19101 19106
spec 15286 18723 15287
subst 19092 19093 19057 19107 19108
refl 19089
law 19110
subst 19091 19084 19057 19109 19111
+ 1 19086
= 19087 19113
= 19049 1
+ 2069 18846
+ 2069 18848
= 19117 1
+ 51 18846
+ 51 18848
= 19120 216
refl 19119
law 19122
subst 19121 18846 18723 18875 19123
= 19117 18879
refl 19116
law 19126
subst 19125 2069 51 6035 19127
subst 19118 19119 18993 19124 19128
spec 17359 18723 17360
subst 19115 19116 18993 19129 19130
refl 19085
law 19132
subst 19114 19046 18993 19131 19133
subst 19088 19089 19058 19112 19134
spec 15385 18993 18902
subst 19056 19085 19058 19135 19136
subst 19056 19058 19000 19083 19137
refl 19053
law 19139
subst 19055 19047 19000 19138 19140
+ 1 19050
= 19051 19142
refl 19048
law 19144
subst 19143 19046 18993 19131 19145
subst 19052 19053 19001 19141 19146
* 18995 1
+ 55 15383
= 19148 19149
spec 15386 216 15387
spec 19150 18993 19151
subst 18998 19048 19001 19147 19152
subst 18998 19001 18535 19045 19153
* 193 1
s 19155
* 18992 19156
* 18995 18525
= 19158 19148
= 18525 1
+ 18723 51
+ 18727 51
= 19162 1
+ 51 10773
+ 1 19164
spec 16685 10773 16687
+ 10773 51
+ 1 19167
+ 1160 51
+ 5 19169
= 19170 8
= 18590 18927
spec 15 10773 2007
spec 19172 51 19173
refl 19168
law 19175
subst 19171 19167 19164 19174 19176
spec 18763 51 18764
subst 19163 19168 19165 19177 19178
subst 19163 19165 18993 19166 19179
s 18723
= 1 19162
+ 18723 0
s 19183
+ 18727 0
s 19185
= 19186 193
add0 18723
law 19188
refl 19184
law 19190
subst 19187 19183 18723 19189 19191
addS 18723 0
law 19193
subst 19163 19184 19181 19192 19194
refl 19161
law 19196
subst 19182 19161 19181 19195 19197
= 18525 193
= 18524 1
* 216 1
* 15382 5
= 19202 1
+ 55 10773
+ 377 1160
= 19205 18927
refl 19204
law 19207
subst 19206 55 1 15778 19208
spec 15385 1 18902
subst 19203 19204 18723 19209 19210
= 18524 64
refl 19155
law 19213
subst 19212 193 216 17803 19214
subst 19200 19201 18723 19211 19215
refl 19156
law 19217
subst 19199 19155 18723 19216 19218
subst 19160 19181 19161 19198 19219
subst 19160 19161 18993 19180 19220
refl 19157
law 19222
subst 19159 19156 18993 19221 19223
* 1 18525
= 18526 19225
s 193
= 12733 1
+ 216 51
+ 15382 51
= 19230 1
+ 51 17784
+ 51 17756
= 19233 216
refl 19232
law 19235
subst 19234 17784 216 17786 19236
spec 17233 51 17780
subst 19231 19232 18992 19237 19238
s 216
= 1 19230
+ 216 0
s 19242
+ 15382 0
s 19244
= 19245 193
add0 216
law 19247
refl 19243
law 19249
subst 19246 19242 216 19248 19250
addS 216 0
law 19252
subst 19231 19243 19240 19251 19253
refl 19229
law 19255
subst 19241 19229 19240 19254 19256
= 12733 193
refl 19227
law 19259
subst 19258 193 216 17803 19260
subst 19228 19240 19229 19257 19261
subst 19228 19229 18992 19239 19262
* 19227 19156
refl 19264
law 19265
subst 19226 19227 18992 19263 19266
subst 18527 19157 18994 19224 19267
subst 18527 18994 18535 19154 19268
subst 18527 18535 18538 18991 19269
subst 18522 193 5 18523 19270
mp 18516 18517 19271
intro 19272
mp 18513 2007 19273
intro 19274
gen 19275
mp 196 18506 19276
intro 19277
dne 19278
intro 19279
gen 19280
mp 1168 18504 19281
intro 19282
= 8 280
imp 19284 89
all 19285
imp 19286 89
imp 19287 1145
imp 224 19288
all 19289
imp 19290 1149
imp 19291 89
imp 19292 89
imp 224 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 1157 19298
all 19299
= 8 0
imp 19301 89
all 19302
imp 19303 89
imp 19304 1145
imp 224 19305
all 19306
imp 19307 200
imp 19308 89
imp 19309 89
imp 224 19310
imp 19311 89
imp 19312 89
all 19313
imp 19314 89
ind 1157
= 59 168
imp 19317 89
all 19318
imp 19319 89
imp 19304 19320
imp 224 19321
all 19322
imp 102 89
imp 19323 19324
imp 19325 89
imp 19326 89
imp 452 19327
imp 19328 89
spec 19313 193 2007
mp 452 2007 17721
= 216 0
imp 19332 89
all 19333
imp 19334 89
spec 181 0 2007
imp 108 224
imp 220 19337
all 19338
spec 125 51 2007
spec 19339 1 19340
spec 19338 0 19341
mp 224 19342 2007
mp 19304 19343 2007
mp 19335 19336 19344
intro 19345
dne 19346
intro 19347
intro 19348
gen 19349
mp 19323 2007 19350
mp 102 19351 14504
intro 19352
mp 19326 19331 19353
intro 19354
mp 19329 19330 19355
intro 19356
mp 19315 19316 19357
= 8 257
imp 19359 89
all 19360
imp 19361 89
imp 19362 1145
imp 224 19363
all 19364
imp 1351 89
imp 19365 19366
imp 19367 89
imp 19368 89
imp 224 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
* 5 168
= 216 19375
imp 19376 89
all 19377
imp 19378 89
* 17 280
= 59 19380
imp 19381 89
all 19382
imp 19383 89
imp 19287 19384
imp 224 19385
all 19386
= 113 19375
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
imp 19387 19392
imp 19393 89
imp 19394 89
imp 19379 19395
imp 19396 89
spec 19372 18969 2007
= 216 168
imp 19399 89
all 19400
imp 19401 89
spec 231 1 2007
spec 230 6 19403
mp 224 19404 2007
spec 452 5 2007
mp 19402 19405 19406
mp 19379 2007 19407
= 1 168
imp 19409 89
= 70 112
imp 19411 89
all 19412
imp 19413 89
= 70 148
imp 19415 89
all 19416
imp 19417 89
imp 19414 19418
spec 1126 1 2007
spec 1125 5 19420
spec 19419 168 19421
imp 1183 1231
imp 224 19423
spec 19424 1 2007
mp 224 19425 2007
spec 1128 17 17068
spec 209 168 17066
mp 19287 19428 2007
mp 19410 19429 2007
mp 297 19427 19430
mp 1141 19426 19431
mp 1145 19422 19432
mp 19384 2007 19433
intro 19434
= 64 19375
spec 19382 5 2007
= 10696 19380
subst 11221 1 168 2007 11238
* 1 280
= 285 19440
spec 66 168 2007
spec 19441 5 19442
subst 19438 168 1 19439 19443
mp 19436 19437 19444
intro 19445
mp 19384 2007 19446
intro 19447
mp 19410 19435 19448
intro 19449
dne 19450
intro 19451
intro 19452
gen 19453
mp 19387 2007 19454
= 8 19375
imp 19456 89
all 19457
imp 19458 89
spec 13624 1 13625
spec 14684 18969 19460
mp 121 19461 2007
spec 1136 1 2007
spec 1135 6 19463
mp 19402 19464 19406
mp 19459 19462 19465
mp 19391 19455 19466
intro 19467
mp 19394 19408 19468
intro 19469
mp 19397 19398 19470
intro 19471
intro 19472
mp 121 2007 2007
intro 19474
intro 19475
mp 1150 2007 19476
intro 19477
dne 19478
mp 121 19473 19479
intro 19480
mp 1148 2007 2007
intro 19482
intro 19483
mp 1150 2007 19484
intro 19485
dne 19486
mp 1148 19481 19487
intro 19488
mp 1151 2007 2007
intro 19490
intro 19491
mp 1153 2007 19492
intro 19493
dne 19494
mp 1151 19489 19495
intro 19496
mp 1153 2007 13796
intro 19498
dne 19499
mp 224 19497 19500
intro 19501
mp 1154 19502 2007
mp 19374 2007 19503
intro 19504
gen 19505
mp 1156 2007 19506
intro 19507
dne 19508
intro 19509
gen 19510
mp 19300 19358 19511
gen 19512
mp 1159 19283 19513
intro 19514
+ 6102 1
= 19516 69
imp 19517 89
all 19518
imp 19519 89
= 25 6102
imp 19521 89
all 19522
imp 19523 89
= 113 6115
imp 19525 89
all 19526
imp 19527 89
+ 6115 1
= 19529 5
imp 19530 89
all 19531
imp 19532 89
imp 19533 121
imp 19528 19534
spec 14685 1951 14686
spec 19535 59 19536
= 5 1951
imp 235 121
spec 110 5 2007
spec 19539 1951 19540
= 1 6102
refl 1951
law 19543
subst 19542 1951 5 6033 19544
mp 19538 19541 19545
mp 19524 19537 19546
= 19529 148
imp 19548 89
all 19549
imp 19550 89
imp 224 19551
imp 16876 19552
= 147 10687
imp 19554 89
all 19555
imp 19556 89
imp 108 19557
imp 14735 19558
all 19559
= 13345 112
imp 19561 89
all 19562
imp 19563 89
+ 2806 1
= 19565 148
imp 19566 89
all 19567
imp 19568 89
imp 108 19569
imp 19564 19570
all 19571
all 19572
spec 157 5 2007
spec 19573 5 19574
spec 19560 51 19575
spec 19553 1 19576
mp 13830 19577 13832
mp 224 19578 2007
mp 19520 19547 19579
intro 19580
gen 19581
gen 19582
mp 1137 19515 19583
intro 19584
+ 17758 1
= 19586 17756
imp 19587 89
all 19588
imp 19589 89
= 15933 18
imp 19591 89
all 19592
imp 19593 89
imp 19594 14682
all 19595
spec 166 5 2007
spec 19596 1 19597
spec 164 51 19598
= 169 17756
imp 19600 89
all 19601
imp 19602 89
= 19586 168
imp 19604 89
all 19605
imp 19606 89
+ 16204 1
= 19608 280
imp 19609 89
all 19610
imp 19611 89
= 19608 5
imp 19613 89
all 19614
imp 19615 89
imp 12474 19616
imp 19612 19617
+ 15394 1
= 19619 17
imp 19620 89
all 19621
imp 19622 89
= 19619 5
imp 19624 89
all 19625
imp 19626 89
imp 108 19627
imp 19623 19628
all 19629
spec 125 17756 2007
spec 19630 6 19631
spec 19618 17784 19632
= 17756 6
imp 17760 19616
spec 110 17756 2007
spec 19635 6 19636
refl 6
law 19638
subst 19409 6 15382 17773 19639
subst 17760 15382 6 19640 17757
mp 19634 19637 19641
mp 19607 19633 19642
= 7 17756
imp 19644 89
all 19645
imp 19646 89
= 420 168
imp 19648 89
all 19649
imp 19650 89
imp 186 12474
imp 19651 19652
spec 13893 193 13894
spec 19653 17784 19654
mp 173 19655 2007
= 193 17784
imp 17783 186
spec 110 193 2007
spec 19658 17784 19659
subst 17787 17784 216 17786 17801
subst 17783 216 17784 19661 17803
mp 19657 19660 19662
mp 19647 19656 19663
mp 19603 19643 19664
mp 19590 19599 19665
intro 19666
gen 19667
gen 19668
mp 1130 19585 19669
intro 19670
= 6117 971
imp 19672 89
all 19673
imp 19674 89
* 112 64
= 19676 69
spec 19673 64 2007
* 127 10709
= 19679 1
* 1045 5
* 10687 17
= 19682 10696
refl 19681
law 19684
subst 19683 1045 17 2007 19685
= 1 19682
spec 16557 1 16558
spec 10872 5 19688
subst 19687 19681 19676 19689 19685
subst 19680 19681 69 19686 19690
mp 19677 19678 19691
intro 19692
mp 19675 2007 19693
intro 19694
gen 19695
mp 1118 2007 19696
intro 19697
dne 19698
intro 19699
gen 19700
gen 19701
gen 19702
mp 1127 19671 19703
intro 19704
= 51 384
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
imp 382 19710
imp 19711 89
= 51 319
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
imp 317 19717
imp 19718 89
s 16345
+ 19720 1
= 19721 402
imp 19722 89
all 19723
imp 19724 89
+ 407 16345
= 51 19726
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
imp 19725 19731
imp 19732 89
imp 19719 19733
imp 395 19734
all 19735
all 19736
imp 19712 89
imp 19737 19738
imp 19739 89
imp 19740 89
imp 19712 19741
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
spec 1112 51 2007
s 2069
= 376 19748
imp 19749 89
all 19750
imp 19751 89
* 1 19748
+ 19753 51
= 51 19754
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
imp 19752 19759
imp 19760 89
* 168 51
s 19762
= 7 19763
imp 19764 89
all 19765
imp 19766 89
* 1 19763
+ 19768 5
= 51 19769
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
imp 19767 19774
imp 19775 89
s 10749
+ 19777 1
* 400 51
s 19779
= 19778 19780
imp 19781 89
all 19782
imp 19783 89
* 1 19780
+ 19785 10749
= 51 19786
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
imp 19784 19791
imp 19792 89
imp 19776 19793
imp 395 19794
all 19795
all 19796
imp 19761 89
imp 19797 19798
imp 19799 89
imp 19800 89
imp 19761 19801
imp 19802 89
spec 19744 51 2007
+ 375 0
= 19805 19748
spec 19750 0 2007
= 19805 1
+ 51 51
= 1 19748
= 19748 1
= 1 19809
= 19809 1
s 5961
= 19814 193
refl 19814
law 19816
subst 19815 5961 51 5965 19817
addS 51 0
law 19819
subst 19813 19814 375 19818 19820
refl 19809
law 19822
subst 19812 19809 375 19821 19823
= 19748 193
refl 19748
law 19826
subst 19825 2069 51 6035 19827
subst 19811 375 19809 19824 19828
subst 19810 19748 19809 19829 19827
+ 19809 0
add0 19809
law 19832
= 19805 17789
refl 19805
law 19835
subst 19834 375 19809 19824 19836
subst 19808 19831 19809 19833 19837
subst 19808 19809 19748 19830 19838
mp 19806 19807 19839
intro 19840
mp 19752 2007 19841
* 0 19748
+ 19843 51
= 51 19844
spec 19756 0 2007
= 1 19844
= 19844 1
+ 0 51
spec 3 51 2007
= 19844 17784
= 19843 1
* 0 19809
spec 49 19809 2007
= 19843 48
refl 19843
law 19856
subst 19855 19748 19809 19829 19857
subst 19852 19853 0 19854 19858
refl 19844
law 19860
subst 19851 19843 0 19859 19861
subst 19848 19849 51 19850 19862
subst 19847 19844 51 19863 19861
mp 19845 19846 19864
intro 19865
mp 19758 19842 19866
intro 19867
mp 19761 2007 19868
mp 19797 2007 13906
mp 19761 19870 19868
intro 19871
mp 19800 19869 19872
intro 19873
mp 19803 19804 19874
intro 19875
mp 19746 19747 19876
intro 19877
gen 19878
mp 1115 19705 19879
intro 19880
+ 969 0
+ 6046 5
= 19882 19883
+ 6023 1
+ 6046 17
= 19885 19886
imp 19887 89
imp 2419 19888
imp 2410 19889
imp 2405 19890
imp 2394 19891
imp 2349 19892
imp 2322 19893
imp 2295 19894
imp 632 19895
imp 2243 19896
imp 2245 19897
+ 957 1
= 19899 19883
imp 19900 89
imp 2618 19901
imp 2611 19902
imp 2606 19903
imp 2595 19904
imp 2550 19905
imp 2523 19906
imp 2496 19907
imp 2243 19908
imp 2245 19909
imp 2444 19910
all 19911
+ 10438 1
+ 0 17
+ 19914 5
= 19913 19915
imp 19916 89
imp 2821 19917
imp 2814 19918
imp 2803 19919
imp 2792 19920
imp 2747 19921
imp 2720 19922
imp 2693 19923
imp 2245 19924
imp 2444 19925
imp 2642 19926
all 19927
all 19928
+ 15026 1
= 19930 19915
imp 19931 89
imp 3006 19932
imp 2998 19933
imp 2990 19934
imp 2979 19935
imp 2934 19936
imp 2907 19937
imp 2880 19938
imp 2444 19939
imp 2642 19940
imp 781 19941
all 19942
all 19943
all 19944
+ 534 112
+ 19946 1
= 19947 991
imp 19948 89
imp 3190 19949
imp 3182 19950
imp 3174 19951
imp 3163 19952
imp 3118 19953
imp 3091 19954
imp 3064 19955
imp 2642 19956
imp 781 19957
imp 779 19958
all 19959
all 19960
all 19961
all 19962
imp 3407 993
imp 3404 19964
imp 3401 19965
imp 3398 19966
imp 3358 19967
imp 3331 19968
imp 3304 19969
imp 779 19970
imp 777 19971
imp 1600 19972
all 19973
all 19974
all 19975
all 19976
all 19977
all 19978
imp 3494 3558
imp 19980 89
imp 19981 89
imp 391 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
imp 3588 994
imp 3585 19991
imp 3582 19992
imp 19990 19993
imp 3491 19994
imp 3464 19995
imp 777 19996
imp 1600 19997
imp 1598 19998
all 19999
all 20000
all 20001
all 20002
all 20003
all 20004
all 20005
imp 3663 3754
imp 20007 89
imp 20008 89
imp 391 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
imp 3690 3778
imp 20018 89
imp 20019 89
imp 391 20020
imp 20021 89
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
imp 1894 995
imp 3802 20029
imp 20028 20030
imp 20017 20031
imp 3660 20032
imp 1600 20033
imp 1598 20034
imp 1596 20035
all 20036
all 20037
all 20038
all 20039
all 20040
all 20041
all 20042
all 20043
imp 3842 3941
imp 20045 89
imp 20046 89
imp 391 20047
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 3874 3965
imp 20056 89
imp 20057 89
imp 391 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 3901 3989
imp 20067 89
imp 20068 89
imp 391 20069
imp 20070 89
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 4013 996
imp 20077 20078
imp 20066 20079
imp 20055 20080
imp 1598 20081
imp 1596 20082
imp 1594 20083
all 20084
all 20085
all 20086
all 20087
all 20088
all 20089
all 20090
all 20091
all 20092
imp 4054 4153
imp 20094 89
imp 20095 89
imp 391 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 4086 4177
imp 20105 89
imp 20106 89
imp 391 20107
imp 20108 89
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
all 20113
imp 20114 89
imp 4051 899
all 20116
all 20117
imp 20118 4201
imp 20119 89
imp 20120 89
imp 391 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
all 20127
imp 20128 89
imp 4225 996
imp 20129 20130
imp 20115 20131
imp 20104 20132
imp 781 20133
imp 1594 20134
imp 1592 20135
all 20136
all 20137
all 20138
all 20139
all 20140
all 20141
all 20142
all 20143
all 20144
all 20145
imp 1625 1780
imp 20147 89
imp 20148 89
imp 391 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 1605 853
all 20158
all 20159
imp 20160 1824
imp 20161 89
imp 20162 89
imp 391 20163
imp 20164 89
imp 20165 89
all 20166
imp 20167 89
imp 20168 89
all 20169
imp 20170 89
imp 1605 899
all 20172
all 20173
imp 20174 1867
imp 20175 89
imp 20176 89
imp 391 20177
imp 20178 89
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
all 20183
imp 20184 89
imp 1891 996
imp 20185 20186
imp 20171 20187
imp 20157 20188
imp 781 20189
imp 779 20190
imp 1590 20191
all 20192
all 20193
all 20194
all 20195
all 20196
all 20197
all 20198
all 20199
all 20200
all 20201
all 20202
imp 4352 803
all 20204
all 20205
imp 20206 4469
imp 20207 89
imp 20208 89
imp 391 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 4352 853
all 20218
all 20219
imp 20220 4493
imp 20221 89
imp 20222 89
imp 391 20223
imp 20224 89
imp 20225 89
all 20226
imp 20227 89
imp 20228 89
all 20229
imp 20230 89
imp 4352 899
all 20232
all 20233
imp 20234 4517
imp 20235 89
imp 20236 89
imp 391 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
imp 4541 996
imp 20245 20246
imp 20231 20247
imp 20217 20248
imp 781 20249
imp 779 20250
imp 777 20251
all 20252
all 20253
all 20254
all 20255
all 20256
all 20257
all 20258
all 20259
all 20260
all 20261
all 20262
all 20263
spec 20264 396 2007
spec 20203 259 20265
spec 20146 127 20266
spec 20093 112 20267
spec 20044 17 20268
spec 20006 5 20269
spec 19979 1 20270
spec 1008 112 20271
spec 19963 0 20272
spec 19945 17 20273
spec 19929 0 20274
spec 19912 5 20275
spec 19898 0 20276
mp 2243 20277 2007
mp 632 20278 2007
mp 634 20279 2007
mp 2240 20280 2007
mp 2196 20281 2007
mp 2169 20282 2007
mp 2048 20283 2007
mp 2108 20284 5997
mp 2099 20285 6008
mp 2090 20286 6019
+ 6023 0
= 20288 1
= 1 19886
= 19886 1
= 19886 42
refl 19883
law 20293
subst 20292 6046 0 6048 20294
subst 20291 6027 5 6028 20295
subst 20290 19883 5 20296 20294
subst 6024 5 19883 20297 2007
= 20288 17789
refl 19882
law 20300
subst 20299 969 6076 6081 20301
subst 20289 6085 6076 6087 20302
subst 20289 6076 969 6084 20303
subst 20289 969 19883 20298 20304
mp 19884 20287 20305
mp 89 2007 20306
intro 20307
gen 20308
mp 2050 2068 20309
intro 20310
dne 20311
intro 20312
intro 20313
intro 20314
intro 20315
intro 20316
intro 20317
intro 20318
gen 20319
gen 20320
gen 20321
gen 20322
gen 20323
gen 20324
intro 20325
gen 20326
mp 1083 19881 20327
intro 20328
= 1025 127
imp 20330 89
imp 1024 20331
imp 20332 89
imp 20333 89
all 20334
imp 20335 89
imp 20336 89
all 20337
imp 20338 89
imp 224 20339
spec 1037 5 2007
spec 20340 1 20341
spec 8982 1 8983
mp 97 20343 16836
subst 191 0 1 2007 5992
mp 191 2007 20345
intro 20346
mp 5957 20344 20347
mp 224 20342 20348
imp 1057 89
all 20350
imp 20351 89
imp 635 11682
+ 6117 5
= 20354 259
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 14560 20359
imp 20360 89
imp 1179 20361
imp 20362 89
imp 20353 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
spec 20366 1 2007
+ 971 1
= 20370 127
imp 20371 89
imp 14560 20372
imp 20373 89
imp 20374 20365
+ 10687 1
= 20376 259
imp 20377 89
imp 17059 20378
imp 20379 89
imp 633 14534
+ 10450 5
= 20382 396
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 17059 20387
imp 20388 89
imp 13972 20389
imp 20390 89
imp 20381 20391
imp 20392 89
imp 20380 20393
all 20394
= 1025 396
imp 20396 89
imp 1024 20397
imp 20398 89
imp 241 14441
= 1046 482
imp 20401 89
all 20402
imp 20403 89
imp 20404 89
imp 1024 20405
imp 20406 89
imp 1044 20407
imp 20408 89
imp 20400 20409
imp 20410 89
imp 20399 20411
all 20412
all 20413
spec 1061 112 2007
spec 20414 17 20415
spec 20395 5 20416
spec 20375 1 20417
mp 1029 20418 2007
mp 1057 20369 20419
intro 20420
mp 20368 2007 20421
intro 20422
gen 20423
mp 1031 2007 20424
intro 20425
dne 20426
mp 20352 2007 20427
intro 20428
gen 20429
mp 1034 20349 20430
intro 20431
dne 20432
mp 1079 2007 20433
intro 20434
= 5 5
imp 191 20436
+ 59 17
= 20438 17
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
imp 186 20443
imp 20444 89
imp 224 20445
imp 20446 89
imp 20437 20447
imp 20448 89
spec 1077 5 2007
intro 10950
mp 20437 2007 20451
spec 5958 1 5959
mp 224 20453 2007
subst 11221 1 0 2007 11238
mp 5956 20454 20455
intro 20456
dne 20457
intro 20458
mp 20446 20452 20459
intro 20460
mp 20449 20450 20461
intro 20462
mp 1079 2007 20463
intro 20464
mp 192 20435 20465
intro 20466
dne 20467
gen 20468
gen 20469
mp 1081 20329 20470
intro 20471
= 0 17
spec 5958 17 5959
imp 186 224
imp 19402 20475
spec 19339 193 19340
spec 20476 17 20477
imp 97 452
spec 175 0 2007
spec 20479 1 20480
mp 97 20481 16836
mp 452 20478 20482
mp 1024 2007 2007
intro 20484
intro 20485
mp 1028 2007 20486
intro 20487
dne 20488
mp 1024 20483 20489
mp 1044 20474 20490
subst 1039 17 0 2007 11690
mp 20473 20491 20492
intro 20493
dne 20494
intro 20495
mp 1040 2007 20496
mp 1024 2007 20489
spec 1048 5 2007
mp 1026 2007 2007
intro 20500
intro 20501
mp 1028 2007 20502
intro 20503
dne 20504
mp 1026 20499 20505
intro 20506
mp 1050 20498 20507
intro 20508
intro 20509
mp 1054 20497 20510
intro 20511
intro 20512
gen 20513
gen 20514
gen 20515
gen 20516
mp 1062 20472 20517
intro 20518
+ 148 1
= 20520 127
imp 20521 89
imp 14560 20522
imp 20523 89
imp 20524 89
all 20525
imp 20526 89
imp 20527 89
all 20528
imp 20529 89
= 1025 259
imp 20531 89
imp 1024 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20537 89
all 20538
imp 20539 89
= 7 168
imp 20541 89
all 20542
imp 20543 89
+ 18507 5
= 20545 127
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
imp 20544 20550
imp 20551 89
imp 20552 89
all 20553
spec 464 1 2007
spec 463 17 20555
+ 1970 1
= 20557 259
imp 20558 89
imp 16854 20559
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
all 20565
imp 20566 89
+ 265 1
= 20568 396
imp 20569 89
imp 16945 20570
imp 20571 89
imp 20572 89
all 20573
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
spec 20576 1 2007
imp 284 20547
imp 20580 89
spec 20562 5 2007
mp 284 2007 2007
mp 20546 20583 2007
intro 20584
mp 20581 20582 20585
intro 20586
mp 20564 20579 20587
intro 20588
mp 20578 2007 20589
intro 20590
gen 20591
mp 20548 2007 20592
intro 20593
dne 20594
intro 20595
mp 20549 2007 2007
intro 20597
intro 20598
mp 20551 2007 20599
intro 20600
dne 20601
mp 20549 20596 20602
intro 20603
mp 20544 2007 2007
intro 20605
intro 20606
mp 20551 2007 20607
intro 20608
dne 20609
mp 20544 20604 20610
intro 20611
mp 20552 20612 2007
mp 20567 2007 20613
intro 20614
gen 20615
mp 20554 20556 20616
intro 20617
dne 20618
subst 20540 193 5 18523 20619
mp 20530 2007 20620
intro 20621
gen 20622
mp 196 18506 20623
intro 20624
dne 20625
intro 20626
gen 20627
gen 20628
mp 1038 20519 20629
intro 20630
spec 198 1 2007
mp 192 20632 20457
intro 20633
gen 20634
mp 1020 20631 20635
intro 20636
= 259 663
imp 20638 634
imp 20639 89
imp 20640 89
= 127 663
imp 20642 89
imp 631 20643
imp 20644 89
imp 20641 20645
= 112 534
imp 241 89
imp 20647 20648
imp 20649 89
imp 20650 89
= 17 534
imp 20652 89
imp 635 20653
imp 20654 89
imp 20651 20655
imp 12406 192
imp 20657 89
imp 20658 89
imp 2031 89
imp 236 20660
imp 20661 89
imp 20659 20662
+ 663 534
= 20664 482
= 420 3279
imp 20666 89
all 20667
imp 20668 89
+ 3284 112
= 17 20670
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
imp 20669 20675
imp 20676 89
imp 20677 89
imp 3334 20678
imp 20679 89
imp 20680 89
imp 391 20681
imp 20682 89
imp 20683 89
all 20684
imp 20685 89
imp 20686 89
all 20687
imp 20688 89
+ 642 663
= 20690 1
imp 20691 89
imp 20689 20692
imp 3331 20693
imp 3304 20694
imp 779 20695
imp 777 20696
imp 1600 20697
= 258 3439
imp 20699 89
all 20700
imp 20701 89
+ 3444 127
= 17 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20702 20708
imp 20709 89
imp 20710 89
imp 3467 20711
imp 20712 89
imp 20713 89
imp 391 20714
imp 20715 89
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
all 20720
imp 20721 89
= 420 3439
imp 20723 89
all 20724
imp 20725 89
+ 3444 112
= 17 20727
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
imp 20726 20732
imp 20733 89
imp 20734 89
imp 3494 20735
imp 20736 89
imp 20737 89
imp 391 20738
imp 20739 89
imp 20740 89
all 20741
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
= 14916 1
imp 20747 89
imp 20746 20748
imp 20722 20749
imp 3464 20750
imp 777 20751
imp 1600 20752
imp 1598 20753
all 20754
= 662 3635
imp 20756 89
all 20757
imp 20758 89
+ 3640 259
= 17 20760
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
imp 20759 20765
imp 20766 89
imp 20767 89
imp 3632 20768
imp 20769 89
imp 20770 89
imp 391 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
= 258 3635
imp 20780 89
all 20781
imp 20782 89
+ 3640 127
= 17 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
imp 20783 20789
imp 20790 89
imp 20791 89
imp 3663 20792
imp 20793 89
imp 20794 89
imp 391 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
= 420 3635
imp 20804 89
all 20805
imp 20806 89
+ 3640 112
= 17 20808
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
imp 20807 20813
imp 20814 89
imp 20815 89
imp 3690 20816
imp 20817 89
imp 20818 89
imp 391 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 762
imp 20803 20828
imp 20779 20829
imp 1600 20830
imp 1598 20831
imp 1596 20832
all 20833
all 20834
= 662 3846
imp 20836 89
all 20837
imp 20838 89
+ 3851 259
= 17 20840
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
imp 20839 20845
imp 20846 89
imp 20847 89
imp 3842 20848
imp 20849 89
imp 20850 89
imp 391 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
= 258 3846
imp 20860 89
all 20861
imp 20862 89
+ 3851 127
= 17 20864
imp 20865 89
all 20866
imp 20867 89
imp 20868 89
imp 20863 20869
imp 20870 89
imp 20871 89
imp 3874 20872
imp 20873 89
imp 20874 89
imp 391 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
imp 3839 550
all 20884
all 20885
= 420 3846
imp 20887 89
all 20888
imp 20889 89
+ 3851 112
= 17 20891
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
imp 20890 20896
imp 20897 89
imp 20898 89
imp 20886 20899
imp 20900 89
imp 20901 89
imp 391 20902
imp 20903 89
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 20910 762
imp 20883 20911
imp 20859 20912
imp 636 20913
imp 1596 20914
imp 1594 20915
all 20916
all 20917
all 20918
= 662 4058
imp 20920 89
all 20921
imp 20922 89
+ 4063 259
= 17 20924
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
imp 20923 20929
imp 20930 89
imp 20931 89
imp 4054 20932
imp 20933 89
imp 20934 89
imp 391 20935
imp 20936 89
imp 20937 89
all 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 4051 707
all 20944
all 20945
= 258 4058
imp 20947 89
all 20948
imp 20949 89
+ 4063 127
= 17 20951
imp 20952 89
all 20953
imp 20954 89
imp 20955 89
imp 20950 20956
imp 20957 89
imp 20958 89
imp 20946 20959
imp 20960 89
imp 20961 89
imp 391 20962
imp 20963 89
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
imp 4051 550
all 20971
all 20972
= 420 4058
imp 20974 89
all 20975
imp 20976 89
+ 4063 112
= 17 20978
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
imp 20977 20983
imp 20984 89
imp 20985 89
imp 20973 20986
imp 20987 89
imp 20988 89
imp 391 20989
imp 20990 89
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
all 20995
imp 20996 89
imp 20997 762
imp 20970 20998
imp 20943 20999
imp 636 21000
imp 634 21001
imp 1592 21002
all 21003
all 21004
all 21005
all 21006
imp 1605 658
all 21008
all 21009
= 662 1631
imp 21011 89
all 21012
imp 21013 89
+ 1636 259
= 17 21015
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
imp 21014 21020
imp 21021 89
imp 21022 89
imp 21010 21023
imp 21024 89
imp 21025 89
imp 391 21026
imp 21027 89
imp 21028 89
all 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 1605 707
all 21035
all 21036
= 258 1631
imp 21038 89
all 21039
imp 21040 89
+ 1636 127
= 17 21042
imp 21043 89
all 21044
imp 21045 89
imp 21046 89
imp 21041 21047
imp 21048 89
imp 21049 89
imp 21037 21050
imp 21051 89
imp 21052 89
imp 391 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
all 21059
imp 21060 89
imp 1605 550
all 21062
all 21063
= 420 1631
imp 21065 89
all 21066
imp 21067 89
+ 1636 112
= 17 21069
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
imp 21068 21074
imp 21075 89
imp 21076 89
imp 21064 21077
imp 21078 89
imp 21079 89
imp 391 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
imp 21088 762
imp 21061 21089
imp 21034 21090
imp 636 21091
imp 634 21092
imp 632 21093
all 21094
all 21095
all 21096
all 21097
all 21098
spec 21099 775 2007
spec 21007 637 21100
spec 20919 642 21101
spec 20835 663 21102
spec 20755 534 21103
spec 20698 482 21104
mp 777 21105 2007
mp 779 21106 2007
mp 781 21107 2007
mp 837 21108 2007
mp 882 21109 2007
mp 928 21110 2007
= 534 1
+ 396 127
+ 21113 5
= 21114 1
+ 10739 17
= 21116 20690
subst 14534 127 663 2007 14536
+ 642 1
+ 21119 17
= 21120 20690
subst 1039 17 534 2007 11690
+ 20690 1
= 21123 20690
subst 1063 5 0 2007 10950
+ 20690 0
= 21126 1
+ 534 663
= 1 20690
+ 1 642
= 21119 21130
spec 15 663 2007
spec 21131 534 21132
refl 20664
law 21134
subst 21129 20664 21128 21133 21135
+ 21128 0
add0 21128
law 21138
= 21126 17789
+ 20664 0
refl 21141
law 21142
subst 21140 20664 21128 21133 21143
subst 21127 21137 21128 21139 21144
subst 21127 21128 20664 21136 21145
subst 21124 0 5 21125 21146
subst 21121 534 17 21122 21147
subst 21117 663 127 21118 21148
subst 21115 991 20664 21149 2007
= 1 21114
+ 6078 5
= 21152 534
subst 14441 259 0 2007 14443
+ 2 5
= 21155 534
subst 11682 112 0 2007 11684
+ 6046 1
= 21158 534
subst 11221 1 482 2007 11238
+ 6046 534
= 21161 1
+ 0 482
spec 3 482 2007
+ 1 534
= 21161 21165
+ 6046 482
refl 21167
law 21168
subst 21166 6046 0 6048 21169
subst 21162 21163 482 21164 21170
subst 21159 482 1 21160 21171
subst 21156 0 112 21157 21172
subst 21153 0 259 21154 21173
refl 990
law 21175
subst 21151 990 482 21174 21176
subst 21112 990 20664 21150 21177
refl 482
law 21179
subst 2051 482 20664 21178 21180
mp 20665 21111 21181
intro 21182
mp 2031 2007 2007
intro 21184
intro 21185
mp 20661 2007 21186
intro 21187
dne 21188
mp 2031 21183 21189
intro 21190
mp 236 2007 2007
intro 21192
intro 21193
mp 20661 2007 21194
intro 21195
dne 21196
mp 236 21191 21197
intro 21198
mp 20659 2007 2007
mp 20662 21199 21200
mp 89 2007 21201
intro 21202
= 21119 0
imp 21204 89
all 21205
imp 21206 89
= 216 642
imp 21208 89
all 21209
imp 21210 89
= 216 637
imp 21212 89
all 21213
imp 21214 89
+ 637 1
= 21216 5
imp 21217 89
all 21218
imp 21219 89
imp 21220 224
imp 21215 21221
spec 19339 663 19340
spec 21222 0 21223
imp 3276 20678
imp 21225 89
imp 21226 89
imp 391 21227
imp 21228 89
imp 21229 89
all 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
imp 21235 224
imp 596 1808
all 21237
all 21238
imp 21239 614
imp 21240 89
imp 21241 89
imp 391 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
all 21248
imp 21249 89
imp 21250 224
all 21251
= 216 930
imp 21253 89
all 21254
imp 21255 89
spec 629 775 2007
= 0 775
imp 21258 89
= 2 930
imp 21260 89
all 21261
imp 21262 89
spec 8982 775 8983
spec 97 775 2007
mp 21263 21264 21265
subst 191 0 775 2007 5992
mp 776 2007 21267
intro 21268
mp 21259 21266 21269
mp 21256 21257 21270
spec 21252 930 21271
spec 21236 663 21272
mp 837 21273 2007
mp 21211 21224 21274
+ 20690 534
+ 21276 1
= 21277 0
imp 21278 89
all 21279
imp 21280 89
= 21119 21276
imp 21282 89
all 21283
imp 21284 89
+ 637 642
+ 21286 663
= 21216 21287
imp 21288 89
all 21289
imp 21290 89
+ 21287 1
= 21292 5
imp 21293 89
all 21294
imp 21295 89
imp 21296 21220
imp 21291 21297
+ 775 1
= 21299 17
imp 21300 89
all 21301
imp 21302 89
= 21299 5
imp 21304 89
all 21305
imp 21306 89
imp 108 21307
imp 21303 21308
all 21309
+ 20664 482
spec 125 663 2007
spec 21310 21311 21312
spec 21298 0 21313
+ 534 482
+ 663 21315
= 21316 21311
spec 21283 21315 2007
+ 642 20664
= 21319 1
+ 482 21128
= 1 21276
= 21276 1
+ 21128 482
+ 663 642
+ 21325 534
= 21326 1
+ 482 663
+ 534 21328
+ 663 13387
+ 663 1
+ 534 21331
= 21330 21332
+ 642 8
+ 5 21119
= 21334 21335
all 21336
spec 34 534 2007
spec 21337 482 21338
spec 21333 663 21339
+ 663 482
+ 534 21341
+ 642 534
+ 663 21343
= 21344 21331
spec 21131 482 21132
refl 21342
law 21347
subst 21345 21341 21328 21346 21348
+ 21325 1
+ 663 21119
= 21350 21351
+ 14897 1
= 21353 21334
all 21354
spec 23 534 2007
spec 21355 663 21356
spec 21352 482 21357
subst 21327 21342 21329 21349 21358
subst 21327 21329 21321 21340 21359
= 21276 21165
refl 21311
law 21362
subst 21361 20664 21128 21133 21363
subst 21323 21324 21321 21360 21364
subst 21322 21311 21321 21365 21363
+ 482 534
+ 663 21367
+ 642 21128
= 21369 1
+ 482 20664
+ 534 20690
= 21372 13387
refl 21371
law 21374
subst 21373 20664 21128 21133 21375
+ 642 13387
+ 534 21119
= 21377 21378
+ 637 8
+ 5 21216
= 21380 21381
all 21382
spec 34 663 2007
spec 21383 482 21384
spec 21379 534 21385
subst 21370 21371 21321 21376 21386
= 21319 21119
+ 1 663
= 21331 21389
spec 15 534 2007
spec 21390 482 21391
refl 21316
law 21393
subst 21388 21315 21367 21392 21394
subst 21320 21368 21321 21387 21395
subst 21320 21321 21311 21366 21396
mp 21317 21318 21397
intro 21398
mp 21285 21314 21399
= 21311 0
imp 21323 21296
spec 110 21311 2007
spec 21402 0 21403
= 21116 21276
= 21120 21276
= 21123 21276
subst 21407 482 5 12749 21363
subst 21406 534 17 21122 21408
subst 21405 663 127 21118 21409
subst 21115 991 21311 21410 2007
= 21152 0
= 21155 0
= 21158 0
+ 6046 0
= 21415 1
= 21415 17789
refl 21415
law 21418
subst 21417 6046 0 6048 21419
subst 21416 6046 0 6048 21420
subst 21414 0 1 20455 21421
subst 21413 0 112 21157 21422
subst 21412 0 259 21154 21423
subst 21151 990 0 21424 21176
subst 5956 990 21311 21411 21425
subst 191 0 21311 21426 5992
mp 21401 21404 21427
mp 21281 21400 21428
mp 21207 21275 21429
mp 19335 19336 21430
intro 21431
mp 191 2007 2007
intro 21433
intro 21434
mp 20657 2007 21435
intro 21436
dne 21437
mp 191 21432 21438
intro 21439
mp 12406 2007 2007
intro 21441
intro 21442
mp 20657 2007 21443
intro 21444
dne 21445
mp 12406 21440 21446
intro 21447
mp 20658 21448 2007
mp 89 2007 21449
intro 21450
mp 20659 21203 21451
intro 21452
dne 21453
intro 21454
= 135 1
= 112 1
imp 21457 237
imp 21458 89
imp 21459 89
imp 635 187
imp 21461 89
imp 21460 21462
imp 10612 21463
imp 21456 21464
all 21465
spec 248 5 2007
spec 21466 1 21467
spec 246 482 21468
mp 980 21469 2007
mp 981 21470 2007
mp 20663 21455 21471
intro 21472
mp 20652 2007 2007
intro 21474
intro 21475
mp 20654 2007 21476
intro 21477
dne 21478
mp 20652 21473 21479
intro 21480
mp 635 2007 2007
intro 21482
intro 21483
mp 20654 2007 21484
intro 21485
dne 21486
mp 635 21481 21487
intro 21488
mp 20651 2007 2007
mp 20655 21489 21490
mp 89 2007 21491
intro 21492
= 21315 663
= 20664 1
imp 21495 89
imp 21235 21496
imp 3358 21497
imp 3331 21498
imp 1600 21499
imp 779 21500
imp 777 21501
imp 3494 20711
imp 21503 89
imp 21504 89
imp 391 21505
imp 21506 89
imp 21507 89
all 21508
imp 21509 89
imp 21510 89
all 21511
imp 21512 89
imp 3436 20735
imp 21514 89
imp 21515 89
imp 391 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
all 21522
imp 21523 89
= 14897 1
imp 21525 89
imp 21524 21526
imp 21513 21527
imp 3491 21528
imp 1598 21529
imp 777 21530
imp 1600 21531
all 21532
imp 3663 20768
imp 21534 89
imp 21535 89
imp 391 21536
imp 21537 89
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
imp 3690 20792
imp 21545 89
imp 21546 89
imp 391 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 3632 20816
imp 21556 89
imp 21557 89
imp 391 21558
imp 21559 89
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
imp 21566 762
imp 21555 21567
imp 21544 21568
imp 1596 21569
imp 1600 21570
imp 1598 21571
all 21572
all 21573
imp 3874 20848
imp 21575 89
imp 21576 89
imp 391 21577
imp 21578 89
imp 21579 89
all 21580
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 3901 20872
imp 21586 89
imp 21587 89
imp 391 21588
imp 21589 89
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
imp 21596 20911
imp 21585 21597
imp 636 21598
imp 1598 21599
imp 1596 21600
all 21601
all 21602
all 21603
imp 4086 20932
imp 21605 89
imp 21606 89
imp 391 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
imp 21615 20999
imp 636 21616
imp 634 21617
imp 1594 21618
all 21619
all 21620
all 21621
all 21622
spec 21099 637 2007
spec 21623 642 21624
spec 21604 775 21625
spec 21574 534 21626
spec 21533 482 21627
spec 21502 663 21628
mp 779 21629 2007
mp 781 21630 2007
mp 777 21631 2007
mp 882 21632 2007
mp 928 21633 2007
mp 837 21634 2007
= 21116 642
= 21120 642
+ 642 0
+ 21638 1
= 21639 642
+ 21638 0
= 21641 1
+ 663 0
add0 663
law 21644
= 21641 17789
+ 21643 0
refl 21647
law 21648
subst 21646 21643 663 21645 21649
subst 21642 21643 663 21645 21650
subst 21640 0 5 21125 21651
subst 21637 0 17 20492 21652
subst 21636 663 127 21118 21653
subst 21115 991 663 21654 2007
= 21152 20664
= 21155 20664
subst 11682 112 534 2007 11684
+ 0 663
+ 21659 1
= 21660 20664
+ 21659 534
= 21662 1
= 1 20664
refl 21315
law 21665
subst 21664 21315 21367 21392 21666
= 21662 21165
+ 0 534
spec 3 534 2007
+ 21669 482
refl 21671
law 21672
subst 21668 21669 534 21670 21673
subst 21663 21315 21367 21392 21674
subst 21663 21367 21315 21667 21675
subst 21661 482 1 21160 21676
subst 21657 534 112 21658 21677
subst 21656 0 259 21154 21678
subst 21151 990 21315 21679 21176
subst 21495 990 663 21655 21680
mp 21494 21635 21681
intro 21682
mp 2031 21683 21189
intro 21684
mp 236 21685 21197
intro 21686
mp 20662 21687 21200
mp 89 2007 21688
intro 21689
= 21341 534
imp 3307 20678
imp 21692 89
imp 21693 89
imp 391 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
= 21343 1
imp 21703 89
imp 21702 21704
imp 3358 21705
imp 3304 21706
imp 777 21707
imp 779 21708
imp 1600 21709
imp 3467 20735
imp 21711 89
imp 21712 89
imp 391 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 20748
imp 21513 21722
imp 3464 21723
imp 1600 21724
imp 777 21725
imp 1598 21726
all 21727
imp 3663 20816
imp 21729 89
imp 21730 89
imp 391 21731
imp 21732 89
imp 21733 89
all 21734
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
imp 21739 762
imp 21555 21740
imp 20779 21741
imp 1598 21742
imp 1600 21743
imp 1596 21744
all 21745
all 21746
imp 20859 21597
imp 636 21748
imp 1598 21749
imp 1594 21750
all 21751
all 21752
all 21753
spec 21007 642 21100
spec 21754 637 21755
spec 21747 663 21756
spec 21728 482 21757
spec 21710 534 21758
mp 777 21759 2007
mp 781 21760 2007
mp 779 21761 2007
mp 837 21762 2007
mp 928 21763 2007
mp 882 21764 2007
= 1 663
= 663 1
= 21116 21343
= 21120 21343
= 21639 21343
+ 21638 534
= 21771 1
= 1 21343
refl 21341
law 21774
subst 21773 21341 21328 21346 21775
= 21771 21165
+ 21643 482
refl 21778
law 21779
subst 21777 21643 663 21645 21780
subst 21772 21341 21328 21346 21781
subst 21772 21328 21341 21776 21782
subst 21770 482 5 12749 21783
subst 21769 0 17 20492 21784
subst 21768 663 127 21118 21785
subst 21115 991 21341 21786 2007
= 21152 663
= 21155 663
= 21660 663
+ 21659 0
= 21791 1
+ 534 0
add0 534
law 21794
= 21791 17789
+ 21669 0
refl 21797
law 21798
subst 21796 21669 534 21670 21799
subst 21792 21793 534 21795 21800
subst 21790 0 1 20455 21801
subst 21789 534 112 21658 21802
subst 21788 0 259 21154 21803
subst 21151 990 534 21804 21176
subst 21767 990 21341 21787 21805
refl 534
law 21807
subst 21766 534 21341 21806 21808
mp 21691 21765 21809
intro 21810
mp 191 21811 21438
intro 21812
mp 12406 21813 21446
intro 21814
mp 20658 21815 2007
mp 89 2007 21816
intro 21817
mp 20659 21690 21818
intro 21819
dne 21820
intro 21821
mp 20663 21822 21471
intro 21823
mp 241 2007 2007
intro 21825
intro 21826
mp 20649 2007 21827
intro 21828
dne 21829
mp 241 21824 21830
intro 21831
mp 20647 2007 2007
intro 21833
intro 21834
mp 20649 2007 21835
intro 21836
dne 21837
mp 20647 21832 21838
intro 21839
mp 20650 21840 2007
mp 89 2007 21841
intro 21842
mp 20651 21493 21843
intro 21844
dne 21845
intro 21846
imp 14334 636
imp 21848 89
imp 21849 89
imp 21457 89
imp 633 21851
imp 21852 89
imp 21850 21853
imp 10537 21854
imp 6024 21855
= 1271 1
= 259 1
imp 21858 237
imp 21859 89
imp 21860 89
imp 631 187
imp 21862 89
imp 21861 21863
imp 10561 21864
imp 21857 21865
all 21866
spec 248 112 2007
spec 21867 17 21868
spec 21856 534 21869
mp 970 21870 2007
mp 972 21871 2007
mp 20656 21847 21872
intro 21873
mp 20642 2007 2007
intro 21875
intro 21876
mp 20644 2007 21877
intro 21878
dne 21879
mp 20642 21874 21880
intro 21881
mp 631 2007 2007
intro 21883
intro 21884
mp 20644 2007 21885
intro 21886
dne 21887
mp 631 21882 21888
intro 21889
mp 20641 2007 2007
mp 20645 21890 21891
mp 89 2007 21892
intro 21893
= 21116 663
subst 14534 127 0 2007 14536
+ 2 17
= 21897 663
subst 21790 0 5 21125 21801
subst 21898 534 17 21122 21899
subst 21895 0 127 21896 21900
subst 21115 991 534 21901 2007
= 21152 21343
subst 14441 259 663 2007 14443
+ 21119 5
= 21905 21343
subst 21770 482 1 21160 21783
subst 21906 0 112 21157 21907
subst 21903 663 259 21904 21908
subst 21151 990 21341 21909 21176
subst 21703 990 534 21902 21910
mp 21691 21765 21911
intro 21912
mp 2031 21913 21189
intro 21914
mp 236 21915 21197
intro 21916
mp 20662 21917 21200
mp 89 2007 21918
intro 21919
= 1 642
= 642 1
= 21116 20664
= 21897 20664
subst 21661 482 5 12749 21676
subst 21924 534 17 21122 21925
subst 21923 0 127 21896 21926
subst 21115 991 21315 21927 2007
= 21152 642
= 21905 642
subst 21640 0 1 20455 21651
subst 21930 0 112 21157 21931
subst 21929 663 259 21904 21932
subst 21151 990 663 21933 21176
subst 21922 990 21315 21928 21934
refl 663
law 21936
subst 21921 663 21315 21935 21937
mp 21494 21635 21938
intro 21939
mp 191 21940 21438
intro 21941
mp 12406 21942 21446
intro 21943
mp 20658 21944 2007
mp 89 2007 21945
intro 21946
mp 20659 21920 21947
intro 21948
dne 21949
intro 21950
mp 20663 21951 21471
intro 21952
mp 20652 21953 21479
intro 21954
mp 635 21955 21487
intro 21956
mp 20655 21957 21490
mp 89 2007 21958
intro 21959
= 21116 0
= 21897 0
subst 21414 0 5 21125 21421
subst 21962 0 17 20492 21963
subst 21961 0 127 21896 21964
subst 21115 991 0 21965 2007
= 21152 21276
= 21905 21276
subst 21407 482 1 21160 21363
subst 21968 534 112 21658 21969
subst 21967 663 259 21904 21970
subst 21151 990 21311 21971 21176
subst 21323 990 0 21966 21972
mp 21401 21404 21973
mp 21281 21400 21974
mp 21207 21275 21975
mp 19335 19336 21976
intro 21977
mp 2031 21978 21189
intro 21979
mp 236 21980 21197
intro 21981
mp 20662 21982 21200
mp 89 2007 21983
intro 21984
= 21116 534
= 21897 534
subst 21159 482 5 12749 21171
subst 21987 0 17 20492 21988
subst 21986 0 127 21896 21989
subst 21115 991 482 21990 2007
= 21152 20690
= 21905 20690
subst 21124 0 1 20455 21146
subst 21993 534 112 21658 21994
subst 21992 663 259 21904 21995
subst 21151 990 20664 21996 21176
subst 20691 990 482 21991 21997
mp 20665 21111 21998
intro 21999
mp 191 22000 21438
intro 22001
mp 12406 22002 21446
intro 22003
mp 20658 22004 2007
mp 89 2007 22005
intro 22006
mp 20659 21985 22007
intro 22008
dne 22009
intro 22010
mp 20663 22011 21471
intro 22012
mp 241 22013 21830
intro 22014
mp 20647 22015 21838
intro 22016
mp 20650 22017 2007
mp 89 2007 22018
intro 22019
mp 20651 21960 22020
intro 22021
dne 22022
intro 22023
mp 20656 22024 21872
intro 22025
intro 10948
intro 22027
mp 20639 2007 22028
intro 22029
dne 22030
mp 633 22026 22031
intro 22032
mp 20638 2007 2007
intro 22034
intro 22035
mp 20639 2007 22036
intro 22037
dne 22038
mp 20638 22033 22039
intro 22040
mp 20640 22041 2007
mp 89 2007 22042
intro 22043
mp 20641 21894 22044
intro 22045
dne 22046
intro 22047
= 10438 1
= 396 1
imp 22050 632
imp 22051 89
imp 22052 89
imp 21858 89
imp 961 22054
imp 22055 89
imp 22053 22056
imp 10441 22057
imp 22049 22058
= 10465 1
imp 12820 237
imp 22061 89
imp 22062 89
imp 2244 187
imp 22064 89
imp 22063 22065
imp 10468 22066
imp 22060 22067
all 22068
spec 248 259 2007
spec 22069 127 22070
spec 22059 663 22071
mp 958 22072 2007
mp 960 22073 2007
mp 20646 22048 22074
intro 22075
mp 982 2007 2007
intro 22077
intro 22078
mp 984 2007 22079
intro 22080
dne 22081
mp 982 22076 22082
intro 22083
mp 981 2007 2007
intro 22085
intro 22086
mp 984 2007 22087
intro 22088
dne 22089
mp 981 22084 22090
intro 22091
mp 985 2007 2007
intro 22093
intro 22094
mp 987 2007 22095
intro 22096
dne 22097
mp 985 22092 22098
intro 22099
mp 980 2007 2007
intro 22101
intro 22102
mp 987 2007 22103
intro 22104
dne 22105
mp 980 22100 22106
intro 22107
mp 988 22108 2007
intro 22109
mp 973 2007 2007
intro 22111
intro 22112
mp 975 2007 22113
intro 22114
dne 22115
mp 973 22110 22116
intro 22117
mp 972 2007 2007
intro 22119
intro 22120
mp 975 2007 22121
intro 22122
dne 22123
mp 972 22118 22124
intro 22125
mp 976 2007 2007
intro 22127
intro 22128
mp 978 2007 22129
intro 22130
dne 22131
mp 976 22126 22132
intro 22133
mp 970 2007 2007
intro 22135
intro 22136
mp 978 2007 22137
intro 22138
dne 22139
mp 970 22134 22140
intro 22141
mp 979 22142 2007
intro 22143
mp 962 2007 2007
intro 22145
intro 22146
mp 964 2007 22147
intro 22148
dne 22149
mp 962 22144 22150
intro 22151
mp 960 2007 2007
intro 22153
intro 22154
mp 964 2007 22155
intro 22156
dne 22157
mp 960 22152 22158
intro 22159
mp 965 2007 2007
intro 22161
intro 22162
mp 967 2007 22163
intro 22164
dne 22165
mp 965 22160 22166
intro 22167
mp 958 2007 2007
intro 22169
intro 22170
mp 967 2007 22171
intro 22172
dne 22173
mp 958 22168 22174
intro 22175
mp 968 22176 2007
intro 22177
intro 22178
intro 22179
intro 22180
intro 22181
intro 22182
intro 22183
intro 22184
intro 22185
intro 22186
intro 22187
gen 22188
gen 22189
gen 22190
gen 22191
gen 22192
gen 22193
gen 22194
gen 22195
gen 22196
gen 22197
gen 22198
gen 22199
gen 22200
intro 22201
gen 22202
mp 1018 20637 22203
intro 22204
imp 529 224
all 22206
imp 627 22207
all 22208
imp 444 224
all 22210
ind 627
imp 11136 445
spec 447 5 2007
spec 22213 1 22214
mp 444 22215 2007
subst 11221 1 51 22216 11238
spec 92 51 2007
subst 224 51 1 22217 22218
intro 22219
gen 22220
mp 22211 22212 22221
imp 11255 707
all 22223
all 22224
imp 22225 11274
imp 22226 89
imp 22227 89
imp 391 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
= 5 15714
imp 22237 89
imp 22236 22238
imp 22239 89
imp 22240 89
all 22241
imp 22242 89
imp 11062 22243
imp 481 707
all 22245
all 22246
imp 22247 518
imp 22248 89
imp 22249 89
imp 391 22250
imp 22251 89
imp 22252 89
all 22253
imp 22254 89
imp 22255 89
all 22256
imp 22257 89
imp 533 658
all 22259
all 22260
imp 22261 569
imp 22262 89
imp 22263 89
imp 391 22264
imp 22265 89
imp 22266 89
all 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
= 5 11286
imp 22273 89
imp 22272 22274
imp 22275 89
imp 22276 89
all 22277
imp 22278 89
imp 22258 22279
all 22280
spec 591 17 2007
spec 22281 5 22282
spec 22244 1 22283
mp 529 22284 2007
mp 582 2007 2007
intro 22286
intro 22287
mp 584 2007 22288
intro 22289
dne 22290
subst 1063 5 581 22291 10950
spec 230 112 19403
imp 22236 224
spec 22294 1 2007
mp 580 2007 2007
intro 22296
intro 22297
mp 584 2007 22298
intro 22299
dne 22300
mp 580 22295 22301
mp 224 22293 22302
mp 1179 22303 2007
subst 224 581 5 22292 22304
mp 220 2007 22305
intro 22306
gen 22307
mp 587 22285 22308
intro 22309
dne 22310
intro 22311
gen 22312
intro 22313
gen 22314
mp 22209 22222 22315
intro 22316
gen 22317
mp 630 22205 22318
intro 22319
= 17 15714
imp 22321 89
imp 22236 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
= 112 11286
imp 22328 89
imp 11471 22329
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
s 18395
= 7 22335
imp 22336 89
all 22337
imp 22338 89
* 1 22335
+ 22340 5
= 112 22341
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
imp 22339 22346
imp 22347 89
imp 22348 89
all 22349
imp 12315 89
all 22351
imp 22352 89
all 22353
spec 475 5 2007
spec 22354 1 22355
spec 473 112 22356
= 127 11362
imp 22358 89
imp 11571 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
spec 22362 1 2007
= 127 384
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
imp 382 22370
imp 22371 89
= 396 319
imp 22373 89
all 22374
imp 22375 89
imp 22376 89
imp 317 22377
imp 22378 89
= 396 699
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
imp 698 22384
imp 22385 89
imp 22379 22386
imp 11255 22387
all 22388
all 22389
= 169 11260
imp 22391 89
all 22392
imp 22393 89
+ 11265 17
= 127 22395
imp 22396 89
all 22397
imp 22398 89
imp 22399 89
imp 22394 22400
imp 22401 89
imp 22402 89
imp 22390 22403
imp 22404 89
imp 22405 89
imp 22372 22406
imp 22407 89
imp 22408 89
all 22409
imp 22410 89
spec 11469 17 2007
= 376 12384
imp 22413 89
all 22414
imp 22415 89
+ 12389 51
= 112 22417
imp 22418 89
all 22419
imp 22420 89
imp 22421 89
imp 22416 22422
imp 22423 89
* 400 127
s 22425
= 537 22426
imp 22427 89
all 22428
imp 22429 89
* 1 22426
+ 22431 535
= 259 22432
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
imp 22430 22437
imp 22438 89
imp 1442 22439
imp 533 22440
all 22441
all 22442
imp 22443 22349
imp 22444 89
imp 22445 89
imp 22424 22446
imp 22447 89
spec 22409 5 2007
mp 22424 2007 2007
= 420 2468
imp 22451 89
all 22452
imp 22453 89
* 6166 259
s 22455
= 694 22456
imp 22457 89
all 22458
imp 22459 89
* 1 22456
+ 22461 692
= 396 22462
imp 22463 89
all 22464
imp 22465 89
imp 22466 89
imp 22460 22467
imp 22468 89
imp 13141 22469
imp 22454 22470
* 400 396
s 22472
= 645 22473
imp 22474 89
all 22475
imp 22476 89
* 1 22473
+ 22478 643
= 482 22479
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
imp 22477 22484
imp 22485 89
imp 1318 22486
imp 11506 22487
all 22488
spec 22489 5 2007
spec 22471 1 22490
= 13371 937
imp 22492 89
all 22493
imp 22494 89
imp 13391 12474
imp 13675 22496
spec 13893 396 13894
spec 22497 477 22498
mp 533 22499 2007
spec 102 396 2007
mp 22495 22500 22501
mp 11004 22491 22502
mp 1442 22503 2007
intro 22504
intro 22505
gen 22506
gen 22507
mp 22443 2007 22508
mp 22348 22509 2007
intro 22510
mp 22445 22450 22511
intro 22512
mp 22448 22449 22513
intro 22514
mp 22411 22412 22515
intro 22516
mp 11471 2007 22517
* 11008 17
s 22519
= 399 22520
imp 22521 89
all 22522
imp 22523 89
* 1 22520
+ 22525 397
= 112 22526
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
imp 22524 22531
imp 22532 89
= 258 22520
imp 22534 89
all 22535
imp 22536 89
+ 22525 127
= 112 22538
imp 22539 89
all 22540
imp 22541 89
imp 22542 89
imp 22537 22543
imp 22544 89
* 11300 112
s 22546
= 662 22547
imp 22548 89
all 22549
imp 22550 89
* 1 22547
+ 22552 259
= 127 22553
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
imp 22551 22558
imp 22559 89
= 7 22547
imp 22561 89
all 22562
imp 22563 89
+ 22552 5
= 127 22565
imp 22566 89
all 22567
imp 22568 89
imp 22569 89
imp 22564 22570
imp 22571 89
imp 22572 14334
imp 22560 22573
* 11510 127
s 22575
= 169 22576
imp 22577 89
all 22578
imp 22579 89
* 1 22576
+ 22581 17
= 259 22582
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
imp 22580 22587
imp 22588 89
= 7 22576
imp 22590 89
all 22591
imp 22592 89
+ 22581 5
= 259 22594
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
imp 22593 22599
imp 22600 89
imp 22601 104
imp 22589 22602
all 22603
imp 13141 104
imp 13129 22605
all 22606
all 22607
= 482 348
imp 22609 89
all 22610
imp 22611 89
imp 22612 89
imp 346 22613
imp 22614 89
= 482 360
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
imp 359 22620
imp 22621 89
imp 22622 104
imp 22615 22623
all 22624
all 22625
all 22626
spec 373 17 2007
spec 22627 5 22628
spec 22608 257 22629
spec 22604 112 22630
spec 22574 11286 22631
mp 22545 22632 2007
= 662 260
imp 22634 89
all 22635
imp 22636 89
= 2216 477
imp 22638 89
all 22639
imp 22640 89
* 477 112
s 22642
= 7 22643
imp 22644 89
all 22645
imp 22646 89
* 1 22643
+ 22648 5
= 127 22649
imp 22650 89
all 22651
imp 22652 89
imp 22653 89
imp 22647 22654
imp 22655 89
= 485 22547
imp 22657 89
all 22658
imp 22659 89
+ 22552 483
= 127 22661
imp 22662 89
all 22663
imp 22664 89
imp 22665 89
imp 22660 22666
imp 22667 89
imp 22656 22668
imp 22641 22669
imp 11004 22440
all 22671
spec 22672 127 2007
spec 22670 1 22673
spec 92 257 2007
mp 22637 22674 22675
mp 22348 22676 2007
mp 22533 22633 22677
mp 22328 22518 22678
intro 22679
mp 22331 22365 22680
intro 22681
mp 22364 2007 22682
intro 22683
gen 22684
mp 22350 22357 22685
intro 22686
dne 22687
intro 22688
mp 517 2007 2007
intro 22690
intro 22691
mp 519 2007 22692
intro 22693
dne 22694
mp 517 22689 22695
intro 22696
mp 501 2007 2007
intro 22698
intro 22699
mp 519 2007 22700
intro 22701
dne 22702
mp 501 22697 22703
intro 22704
mp 520 2007 2007
intro 22706
intro 22707
mp 522 2007 22708
intro 22709
dne 22710
mp 520 22705 22711
intro 22712
mp 522 2007 13031
intro 22714
dne 22715
mp 391 22713 22716
intro 22717
mp 523 22718 2007
mp 22334 2007 22719
intro 22720
gen 22721
mp 525 2007 22722
intro 22723
dne 22724
mp 22327 2007 22725
intro 22726
gen 22727
mp 528 2007 22728
intro 22729
dne 22730
intro 22731
gen 22732
gen 22733
gen 22734
mp 592 22320 22735
intro 22736
imp 335 89
all 22738
+ 1266 5
= 22740 17
imp 22741 89
all 22742
imp 22743 89
imp 22744 89
imp 359 22745
imp 22746 89
imp 22747 89
all 22748
imp 22749 89
* 193 5
spec 464 22751 2007
spec 22750 17 22752
imp 367 89
all 22754
imp 22755 89
spec 22754 1 2007
= 22740 259
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
imp 359 22762
imp 22763 89
imp 22764 367
* 1196 1
+ 22766 5
= 22767 396
imp 22768 89
all 22769
imp 22770 89
imp 22771 89
imp 12183 22772
imp 22773 89
imp 22774 12192
all 22775
= 328 482
imp 22777 89
all 22778
imp 22779 89
imp 22780 89
imp 317 22781
imp 22782 89
= 482 319
imp 22784 89
all 22785
imp 22786 89
imp 22787 89
imp 317 22788
imp 22789 89
imp 22783 22790
all 22791
all 22792
spec 469 112 2007
spec 22793 17 22794
spec 22776 5 22795
spec 22765 1 22796
mp 335 22797 2007
mp 326 22757 22798
intro 22799
mp 22756 2007 22800
intro 22801
gen 22802
mp 22739 22753 22803
intro 22804
dne 22805
gen 22806
gen 22807
gen 22808
mp 476 22737 22809
intro 22810
mp 317 2007 2007
intro 22812
intro 22813
mp 334 2007 22814
intro 22815
dne 22816
mp 317 2007 22817
mp 332 2007 2007
intro 22819
intro 22820
mp 334 2007 22821
intro 22822
dne 22823
spec 350 1 2007
+ 14619 17
= 22826 42
= 1266 347
spec 66 313 2007
spec 22828 1 22829
refl 328
law 22831
subst 22827 327 318 22830 22832
= 1 22826
subst 22834 328 127 2007 22832
subst 21858 328 319 22833 22835
mp 320 22825 22836
intro 22837
mp 352 2007 22838
intro 22839
gen 22840
mp 331 22824 22841
intro 22842
dne 22843
mp 323 22818 22844
intro 22845
intro 22846
gen 22847
gen 22848
gen 22849
gen 22850
mp 470 22811 22851
intro 22852
= 298 168
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 297 22858
imp 22859 89
imp 22860 89
all 22861
imp 22862 89
imp 463 22863
all 22864
= 20545 0
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
imp 20544 22870
imp 22871 89
imp 22872 89
all 22873
imp 22874 89
ind 463
+ 58 0
= 22877 0
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
imp 452 22882
imp 22883 89
spec 22873 0 2007
* 193 0
+ 22886 0
= 22887 0
spec 22879 0 2007
* 6 0
+ 22890 0
= 22891 1
mul0 193
law 22893
add0 22886
law 22895
subst 22892 22886 0 22894 22896
mp 22888 22889 22897
intro 22898
mp 22881 19331 22899
intro 22900
mp 22884 22885 22901
intro 22902
mp 22875 22876 22903
+ 268 5
= 22905 280
imp 22906 89
all 22907
imp 22908 89
imp 22909 89
imp 16854 22910
imp 22911 89
imp 22912 89
all 22913
imp 22914 89
mp 457 2007 2007
intro 22916
intro 22917
mp 459 2007 22918
intro 22919
dne 22920
+ 17931 5
= 22922 257
imp 22923 89
all 22924
imp 22925 89
imp 22926 89
imp 16945 22927
imp 22928 89
imp 22929 89
all 22930
imp 22931 89
= 6 280
imp 22933 89
= 12423 257
imp 22935 89
all 22936
imp 22937 89
+ 268 168
= 22939 280
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
imp 22938 22944
imp 22945 89
spec 22930 6 2007
imp 17755 89
= 12428 5
imp 22949 89
all 22950
imp 22951 89
imp 22948 22952
imp 12474 22953
spec 210 6 2007
spec 22954 280 22955
mp 13838 22956 2007
mp 22934 22957 2007
mp 22938 2007 22958
+ 285 6
= 22960 168
spec 22941 1 2007
+ 265 168
= 22963 1
s 298
+ 265 17
s 22966
= 22967 193
refl 22965
law 22969
subst 22968 298 17 2007 22970
addS 285 5
law 22972
subst 22964 22965 168 22971 22973
mp 22961 22962 22974
intro 22975
mp 22943 22959 22976
intro 22977
mp 22946 22947 22978
intro 22979
mp 22932 2007 22980
intro 22981
+ 268 0
= 22983 280
imp 22984 89
all 22985
imp 22986 89
imp 22987 89
imp 14743 22988
imp 22989 89
spec 22930 0 2007
spec 452 112 2007
mp 14743 2007 22992
* 280 193
+ 22994 0
= 22995 168
spec 22985 193 2007
* 257 6
+ 22998 0
= 22999 1
+ 285 280
+ 265 257
= 23002 1
+ 64 1
+ 64 168
= 23004 23005
= 1 257
subst 19409 6 280 2007 19639
refl 280
law 23009
subst 23007 280 6 23008 23010
+ 58 6
refl 23012
law 23013
subst 23006 6 280 23011 23014
subst 23003 22960 168 22974 23015
mulS 280 1
law 23017
add0 22994
law 23019
subst 23000 22994 23001 23018 23020
subst 23000 23001 168 23016 23021
mp 22996 22997 23022
intro 23023
mp 22987 22993 23024
intro 23025
mp 22990 22991 23026
intro 23027
mp 22932 2007 23028
intro 23029
mp 22934 22982 23030
intro 23031
dne 23032
mp 22932 2007 23033
intro 23034
gen 23035
mp 456 22921 23036
intro 23037
dne 23038
intro 23039
mp 297 2007 2007
intro 23041
intro 23042
mp 459 2007 23043
intro 23044
dne 23045
mp 297 23040 23046
mp 22915 2007 23047
intro 23048
gen 23049
mp 462 2007 23050
intro 23051
dne 23052
intro 23053
gen 23054
mp 22865 22904 23055
gen 23056
mp 465 22853 23057
intro 23058
gen 20482
mp 453 23059 23060
intro 23061
= 5 51
= 17 51
= 258 12384
imp 23065 89
all 23066
imp 23067 89
+ 12389 127
= 112 23069
imp 23070 89
all 23071
imp 23072 89
imp 23073 89
imp 23068 23074
imp 23075 89
imp 12397 21457
imp 23076 23077
= 169 12346
imp 23079 89
all 23080
imp 23081 89
+ 12351 17
= 127 23083
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
imp 23082 23088
imp 23089 89
= 7 12346
imp 23091 89
all 23092
imp 23093 89
+ 12351 5
= 127 23095
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
imp 23094 23100
imp 23101 89
imp 23102 104
imp 23090 23103
all 23104
= 396 348
imp 23106 89
all 23107
imp 23108 89
imp 23109 89
imp 346 23110
imp 23111 89
= 396 360
imp 23113 89
all 23114
imp 23115 89
imp 23116 89
imp 359 23117
imp 23118 89
imp 23119 104
imp 23112 23120
all 23121
all 23122
all 23123
spec 373 5 2007
spec 23124 1 23125
spec 371 0 23126
spec 23105 17 23127
spec 23078 51 23128
mp 432 23129 2007
mp 391 23130 2007
intro 23131
mp 432 2007 2007
intro 23133
intro 23134
mp 434 2007 23135
intro 23136
dne 23137
mp 432 23132 23138
intro 23139
mp 419 2007 2007
intro 23141
intro 23142
mp 434 2007 23143
intro 23144
dne 23145
mp 419 23140 23146
intro 23147
mp 435 2007 2007
intro 23149
intro 23150
mp 437 2007 23151
intro 23152
dne 23153
mp 435 23148 23154
intro 23155
mp 437 2007 13031
intro 23157
dne 23158
mp 391 23156 23159
intro 23160
mp 438 23161 2007
mp 23064 2007 23162
intro 23163
gen 23164
mp 440 2007 23165
intro 23166
dne 23167
mp 23063 2007 23168
intro 23169
gen 23170
mp 443 2007 23171
intro 23172
dne 23173
intro 23174
gen 23175
gen 23176
mp 448 23062 23177
intro 23178
+ 1266 17
= 23180 259
imp 23181 89
all 23182
imp 23183 89
imp 23184 89
imp 346 23185
imp 23186 89
+ 14796 112
= 23188 396
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
imp 14600 23193
imp 23194 89
= 7 13946
imp 23196 89
all 23197
imp 23198 89
+ 14796 5
= 23200 396
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
imp 23199 23205
imp 23206 89
imp 23207 235
imp 23195 23208
+ 14808 17
= 23210 482
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 13985 23215
imp 23216 89
= 7 13981
imp 23218 89
all 23219
imp 23220 89
+ 14808 5
= 23222 482
imp 23223 89
all 23224
imp 23225 89
imp 23226 89
imp 23221 23227
imp 23228 89
imp 23229 104
imp 23217 23230
all 23231
= 286 534
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
imp 284 23237
imp 23238 89
= 298 534
imp 23240 89
all 23241
imp 23242 89
imp 23243 89
imp 297 23244
imp 23245 89
imp 23246 104
imp 23239 23247
all 23248
all 23249
spec 310 127 2007
spec 23250 312 23251
spec 23232 5 23252
spec 23209 1 23253
+ 13951 5
= 396 23255
imp 23256 89
all 23257
imp 23258 89
imp 23259 89
imp 23199 23260
imp 23261 89
imp 23262 23207
+ 14830 5
= 23264 482
imp 23265 89
all 23266
imp 23267 89
imp 23268 89
imp 1309 23269
imp 23270 89
imp 1318 23271
all 23272
= 534 319
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
imp 317 23278
imp 23279 89
= 328 534
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
imp 317 23285
imp 23286 89
imp 23280 23287
all 23288
all 23289
spec 339 127 2007
spec 23290 112 23291
spec 23273 17 23292
spec 23263 5 23293
mp 355 23294 2007
mp 23187 23254 23295
spec 23263 1 23293
mp 367 23297 2007
mp 22764 23296 23298
intro 23299
intro 23300
gen 23301
gen 23302
gen 23303
gen 23304
gen 23305
mp 374 23179 23306
intro 23307
mp 325 2007 22814
intro 23309
dne 23310
mp 317 2007 23311
spec 23182 1 2007
= 22826 1
subst 23314 319 127 14537 22833
mp 329 23313 23315
intro 23316
mp 23184 2007 23317
intro 23318
gen 23319
mp 322 14527 23320
intro 23321
dne 23322
mp 332 23312 23323
intro 23324
intro 23325
gen 23326
gen 23327
gen 23328
gen 23329
mp 340 23308 23330
intro 23331
imp 270 89
all 23333
= 112 17
= 266 22966
= 6078 10739
= 127 112
imp 23337 23338
= 15395 13
= 259 5
imp 23340 23341
all 23342
spec 46 112 2007
spec 23343 17 23344
spec 23339 265 23345
+ 18395 127
= 23347 1
+ 17931 112
+ 18395 112
= 23349 23350
imp 1141 235
imp 121 23352
spec 214 5 2007
spec 23353 1 23354
= 420 260
imp 23356 89
all 23357
imp 23358 89
= 258 477
imp 23360 89
all 23361
imp 23362 89
+ 554 112
= 23364 396
+ 17931 127
= 23366 396
imp 23367 204
imp 23365 23368
imp 23363 23369
= 662 937
imp 23371 89
all 23372
imp 23373 89
+ 11259 127
= 23375 482
* 477 1
+ 23377 259
= 23378 482
imp 23379 204
imp 23376 23380
imp 23374 23381
all 23382
= 2216 2468
imp 23384 89
all 23385
imp 23386 89
+ 11335 259
= 23388 534
* 937 1
+ 23390 17
= 23391 534
imp 23392 204
imp 23389 23393
imp 23387 23394
all 23395
all 23396
= 258 664
imp 23398 89
all 23399
imp 23400 89
+ 11545 112
= 23402 663
* 2468 1
+ 23404 17
= 23405 663
imp 23406 204
imp 23403 23407
imp 23401 23408
all 23409
all 23410
all 23411
= 266 642
= 269 642
imp 23414 204
imp 23413 23415
imp 264 23416
all 23417
all 23418
all 23419
all 23420
spec 278 259 2007
spec 23421 127 23422
spec 23412 17 23423
spec 23397 112 23424
spec 23383 1 23425
spec 23370 5 23426
mp 23359 23427 2007
mp 270 23428 2007
mp 267 23429 2007
mp 108 23355 23430
= 662 477
imp 23432 89
all 23433
imp 23434 89
= 23347 396
= 23349 396
imp 23437 1141
imp 23436 23438
imp 23435 23439
= 2216 937
imp 23441 89
all 23442
imp 23443 89
+ 11259 259
= 23445 482
+ 23377 127
= 23447 482
imp 23448 204
imp 23446 23449
imp 23444 23450
all 23451
= 938 2468
imp 23453 89
all 23454
imp 23455 89
+ 11335 396
= 23457 534
imp 23458 23393
imp 23456 23459
all 23460
all 23461
spec 23412 112 23423
spec 23462 17 23463
spec 23452 5 23464
spec 23440 1 23465
mp 264 23466 2007
mp 267 23467 2007
mp 270 23468 2007
mp 204 23431 23469
subst 1063 5 1 23470 10950
subst 11221 1 5 23471 11238
refl 22966
law 23473
subst 23351 5 1 23472 23474
= 1 23364
refl 269
law 23477
subst 23476 269 259 2007 23478
subst 22050 269 22966 23475 23479
subst 23348 259 22966 23480 2007
mp 23336 23346 23481
mp 23335 2007 23482
intro 23483
gen 23484
mp 23334 2007 23485
intro 23486
dne 23487
mp 37 2007 23488
intro 23489
gen 23490
mp 289 2007 23491
intro 23492
dne 23493
intro 23494
mp 302 2007 2007
intro 23496
intro 23497
mp 304 2007 23498
intro 23499
dne 23500
mp 302 23495 23501
intro 23502
mp 304 2007 23043
intro 23504
dne 23505
mp 297 23503 23506
intro 23507
mp 305 23508 2007
intro 23509
mp 290 2007 2007
intro 23511
intro 23512
mp 292 2007 23513
intro 23514
dne 23515
mp 290 23510 23516
intro 23517
intro 20583
intro 23519
mp 292 2007 23520
intro 23521
dne 23522
mp 284 23518 23523
intro 23524
mp 293 23525 2007
intro 23526
intro 23527
gen 23528
gen 23529
gen 23530
gen 23531
mp 311 23332 23532
intro 23533
s 23347
+ 23535 1
= 23536 23347
imp 23537 89
all 23538
imp 23539 89
spec 181 266 2007
+ 23364 1
= 23542 23347
imp 23543 89
all 23544
imp 23545 89
= 23536 23364
imp 23547 89
all 23548
imp 23549 89
+ 22642 259
s 23551
+ 23552 1
* 477 17
+ 23554 127
= 23553 23555
imp 23556 89
all 23557
imp 23558 89
+ 23555 1
= 23560 5
imp 23561 89
all 23562
imp 23563 89
= 23553 5
imp 23565 89
all 23566
imp 23567 89
imp 23564 23568
imp 23559 23569
* 937 127
+ 23571 396
s 23572
+ 23573 1
= 23574 17
imp 23575 89
all 23576
imp 23577 89
= 23574 5
imp 23579 89
all 23580
imp 23581 89
imp 108 23582
imp 23578 23583
all 23584
s 266
spec 125 23586 2007
spec 23585 269 23587
spec 23570 266 23588
+ 18395 260
+ 23590 1
= 23591 23364
imp 23592 89
all 23593
imp 23594 89
= 23536 23590
imp 23596 89
all 23597
imp 23598 89
+ 22642 477
= 23553 23600
imp 23601 89
all 23602
imp 23603 89
+ 23600 1
= 23605 5
imp 23606 89
all 23607
imp 23608 89
imp 23609 23568
imp 23604 23610
spec 23585 23002 23587
spec 23611 269 23612
+ 18395 257
+ 23614 1
= 23615 23590
imp 23616 89
all 23617
imp 23618 89
= 23536 23614
imp 23620 89
all 23621
imp 23622 89
+ 22642 260
= 23553 23624
imp 23625 89
all 23626
imp 23627 89
+ 23624 1
= 23629 5
imp 23630 89
all 23631
imp 23632 89
imp 23633 23568
imp 23628 23634
+ 265 280
spec 23585 23636 23587
spec 23635 23002 23637
= 23586 23636
= 23535 1
imp 23640 23568
spec 110 23586 2007
spec 23641 23636 23642
= 1 23614
addS 265 112
law 23645
refl 23636
law 23647
subst 23644 23636 23586 23646 23648
mp 23639 23643 23649
mp 23623 23638 23650
+ 18395 1
= 23652 18395
imp 23653 89
all 23654
imp 23655 89
+ 22642 1
= 23657 22642
imp 23658 89
all 23659
imp 23660 89
= 662 5
imp 23662 89
all 23663
imp 23664 89
+ 22642 5
= 23629 23666
imp 23667 89
all 23668
imp 23669 89
imp 23665 23670
imp 23661 23671
+ 23571 1
= 23673 23571
imp 23674 89
all 23675
imp 23676 89
+ 23571 17
+ 23678 1
+ 23571 5
= 23679 23680
imp 23681 89
all 23682
imp 23683 89
imp 108 23684
imp 23677 23685
all 23686
+ 12893 1
= 23688 112
imp 23689 89
all 23690
imp 23691 89
+ 12893 17
+ 23693 1
= 23694 135
imp 23695 89
all 23696
imp 23697 89
imp 108 23698
imp 23692 23699
all 23700
all 23701
spec 144 265 2007
spec 23702 265 23703
spec 23687 280 23704
spec 23672 257 23705
spec 92 265 2007
mp 23656 23706 23707
mp 264 23708 2007
mp 23619 23651 23709
mp 23599 23613 23710
+ 554 1
= 23712 23364
imp 23713 89
all 23714
imp 23715 89
= 23591 554
imp 23717 89
all 23718
imp 23719 89
= 23605 23554
imp 23721 89
all 23722
imp 23723 89
+ 23554 1
= 23725 5
imp 23726 89
all 23727
imp 23728 89
imp 23729 23609
imp 23724 23730
+ 23571 937
+ 23732 1
= 23733 17
imp 23734 89
all 23735
imp 23736 89
= 23733 5
imp 23738 89
all 23739
imp 23740 89
imp 108 23741
imp 23737 23742
all 23743
spec 125 23002 2007
spec 23744 268 23745
spec 23731 269 23746
* 260 168
+ 23748 1
= 23749 554
imp 23750 89
all 23751
imp 23752 89
= 23591 23748
imp 23754 89
all 23755
imp 23756 89
* 477 280
= 23605 23758
imp 23759 89
all 23760
imp 23761 89
+ 23758 1
= 23763 5
imp 23764 89
all 23765
imp 23766 89
imp 23767 23609
imp 23762 23768
spec 23744 22998 23745
spec 23769 268 23770
= 23002 22998
= 23590 1
imp 23773 23609
spec 110 23002 2007
spec 23774 22998 23775
= 1 23748
mulS 257 5
law 23778
refl 22998
law 23780
subst 23777 22998 23002 23779 23781
mp 23772 23776 23782
mp 23757 23771 23783
= 23763 11259
imp 23785 89
all 23786
imp 23787 89
imp 12474 23788
imp 22641 23789
= 938 937
imp 23791 89
all 23792
imp 23793 89
* 937 17
+ 23795 1
= 23796 11335
imp 23797 89
all 23798
imp 23799 89
imp 108 23800
imp 23794 23801
all 23802
= 2469 112
imp 23804 89
all 23805
imp 23806 89
* 2468 17
+ 23808 1
= 23809 148
imp 23810 89
all 23811
imp 23812 89
imp 108 23813
imp 23807 23814
all 23815
all 23816
spec 157 257 2007
spec 23817 257 23818
spec 23803 6 23819
spec 23790 1 23820
mp 22637 23821 22675
mp 186 23822 2007
mp 23753 23784 23823
mp 23720 23747 23824
= 269 269
spec 23714 17 2007
mp 23826 23827 23478
intro 23828
mp 23716 23825 23829
mp 23595 23711 23830
mp 23550 23589 23831
= 269 266
= 23364 1
imp 23834 23564
spec 110 269 2007
spec 23835 266 23836
= 1 23347
refl 266
law 23839
subst 23838 266 259 2007 23840
subst 23834 259 266 23841 2007
mp 23833 23837 23842
mp 23546 23832 23843
mp 23540 23541 23844
intro 23845
imp 204 89
spec 255 1 2007
spec 254 5 23848
mp 23847 23849 2007
mp 186 23846 23850
intro 23851
dne 23852
intro 23853
intro 23854
intro 23855
gen 23856
gen 23857
gen 23858
gen 23859
gen 23860
gen 23861
mp 279 23534 23862
intro 23863
imp 11221 89
spec 209 5 17066
imp 1149 1141
spec 206 5 2007
spec 23867 1 23868
mp 200 23869 2007
mp 204 23866 23870
spec 19539 1 19540
subst 11221 1 5 2007 11238
mp 104 23872 23873
mp 108 2007 23874
intro 23875
mp 23865 23871 23876
intro 23877
gen 23878
gen 23879
mp 256 23864 23880
intro 23881
= 112 113
= 1 2100
refl 2091
law 23885
subst 23884 2091 17 6000 23886
subst 23883 0 5 21125 23887
subst 21457 18 1 2007 23888
mp 235 2007 23889
mp 236 23890 2007
intro 23891
mp 239 2007 23892
intro 23893
dne 23894
intro 23895
= 0 69
= 216 971
imp 23898 89
all 23899
imp 23900 89
spec 5958 69 5959
= 216 10687
imp 23903 89
all 23904
imp 23905 89
imp 224 23906
imp 1179 23907
spec 231 17 2007
spec 23908 5 23909
imp 20473 89
= 2 112
imp 23912 89
all 23913
imp 23914 89
spec 8982 17 8983
spec 97 17 2007
mp 23915 23916 23917
subst 191 0 17 2007 5992
mp 241 2007 23919
intro 23920
mp 23911 23918 23921
mp 1044 23910 23922
= 0 5
imp 23924 89
spec 8982 5 8983
mp 13851 23926 13898
subst 191 0 5 2007 5992
mp 236 2007 23928
intro 23929
mp 23925 23927 23930
mp 220 23923 23931
mp 23901 23902 23932
mp 23897 23933 10780
intro 23934
dne 23935
mp 236 23896 23936
mp 243 2007 23937
intro 23938
= 17 42
= 1 19914
refl 6027
law 23942
subst 23941 6027 5 6028 23943
subst 23940 0 17 20492 23944
subst 235 18 1 2007 23945
mp 104 21825 23946
intro 23947
mp 243 2007 23948
intro 23949
mp 20648 23939 23950
intro 23951
dne 23952
intro 23953
intro 23954
intro 23955
gen 23956
gen 23957
gen 23958
mp 249 23882 23959
intro 23960
+ 2069 1
= 23962 69
imp 23963 89
all 23964
imp 23965 89
= 216 2069
imp 23967 89
all 23968
imp 23969 89
= 23962 5
imp 23971 89
all 23972
imp 23973 89
imp 23974 224
imp 23970 23975
spec 19339 2069 19340
spec 23976 59 23977
= 51 2069
= 51 1
imp 23980 224
spec 110 51 2007
spec 23981 2069 23982
= 1 2069
refl 2069
law 23985
subst 23984 2069 51 6035 23986
mp 23979 23983 23987
mp 23970 23978 23988
= 23962 148
imp 23990 89
all 23991
imp 23992 89
imp 224 23993
imp 1044 23994
= 14754 10687
imp 23996 89
all 23997
imp 23998 89
imp 108 23999
imp 1179 24000
all 24001
spec 14769 5 14770
spec 24002 51 24003
spec 23995 1 24004
mp 220 24005 2007
mp 224 24006 2007
mp 23966 23989 24007
intro 24008
intro 24009
gen 24010
gen 24011
mp 232 23961 24012
intro 24013
spec 13893 1 13894
spec 16830 5 24015
spec 12714 1 12715
mp 108 24017 2007
mp 187 24018 2007
mp 186 24016 24019
mp 204 24020 2007
mp 13875 13876 24021
intro 24022
dne 24023
intro 24024
intro 24025
gen 24026
gen 24027
mp 215 24014 24028
intro 24029
mp 192 20632 2007
= 258 112
imp 24032 89
all 24033
imp 24034 89
spec 24033 1 2007
+ 257 5
= 24037 1
= 1 133
refl 135
law 24040
subst 24039 135 17 2007 24041
subst 1039 17 135 24042 11690
= 24037 128
+ 51 10739
+ 112 193
+ 127 6
= 1 24047
= 24047 1
+ 112 216
+ 127 15382
= 24051 1
+ 51 113
+ 51 13434
= 24054 216
spec 6079 1 6080
refl 24053
law 24057
subst 24055 113 10739 24056 24058
+ 127 216
+ 51 128
= 24060 24061
spec 15628 51 15629
spec 24062 1 24063
subst 24052 24053 24045 24059 24064
= 24047 128
refl 24046
law 24067
subst 24066 193 216 17803 24068
subst 24049 24050 24045 24065 24069
subst 24048 24046 24045 24070 24068
+ 16009 1
+ 15364 5
= 24073 1
+ 15364 1
= 24075 24061
spec 17234 112 17235
spec 24076 1 24077
subst 24074 24053 24045 24059 24078
= 24037 13
refl 420
law 24081
subst 24080 280 16009 16219 24082
subst 24038 24072 24045 24079 24083
subst 24038 24045 24046 24071 24084
subst 24044 193 5 18523 24085
subst 24038 135 17 24043 24086
mp 16825 24036 24087
intro 24088
mp 24035 2007 24089
intro 24090
gen 24091
mp 196 24031 24092
intro 24093
dne 24094
mp 16828 2007 24095
intro 24096
subst 23883 0 1 20455 23887
subst 21457 25 5 2007 24098
mp 37 2007 24099
intro 24100
dne 24101
mp 16828 2007 24102
intro 24103
mp 192 24097 24104
intro 24105
dne 24106
mp 16828 2007 24107
intro 24108
gen 24109
mp 107 2007 24110
intro 24111
dne 24112
intro 24113
intro 24114
gen 24115
gen 24116
mp 211 24030 24117
intro 24118
imp 186 89
= 8 168
imp 24121 89
all 24122
imp 24123 89
imp 24120 24124
all 24125
imp 206 24126
all 24127
imp 97 89
imp 24129 19304
all 24130
ind 206
mp 97 2007 16836
intro 24133
dne 24134
intro 24135
gen 24136
mp 24131 24132 24137
= 25 280
imp 24139 89
all 24140
imp 24141 89
spec 175 1 2007
spec 174 17 24143
imp 19366 1183
spec 24145 1 2007
= 258 6
imp 24147 89
all 24148
imp 24149 89
imp 1351 24150
spec 175 17 2007
spec 24151 1 24152
mp 121 24153 2007
subst 13890 193 5 18523 24154
mp 16828 2007 24155
intro 24156
mp 1149 24146 24157
mp 1141 24144 24158
subst 19362 193 5 18523 24159
mp 24142 2007 24160
intro 24161
gen 24162
mp 196 24031 24163
intro 24164
dne 24165
mp 24124 2007 24166
intro 24167
spec 97 6 2007
subst 19287 0 1 20455 24169
mp 24124 2007 24170
intro 24171
mp 192 24168 24172
intro 24173
dne 24174
intro 24175
gen 24176
intro 24177
gen 24178
mp 24128 24138 24179
mp 207 24119 24180
intro 24181
= 193 0
imp 24183 89
= 6 193
imp 24185 89
all 24186
imp 24187 89
imp 24184 24188
imp 198 24189
all 24190
imp 2083 89
= 0 193
imp 24193 89
all 24194
imp 24195 89
imp 24192 24196
ind 198
mp 2083 2007 5992
intro 24199
dne 24200
intro 24201
mp 24197 24198 24202
= 193 193
spec 24186 1 2007
refl 193
law 24206
mp 24204 24205 24207
intro 24208
intro 24209
intro 24210
gen 24211
mp 24191 24203 24212
mp 199 24182 24213
intro 24214
mp 186 24016 2007
spec 110 1 2007
spec 109 5 24217
subst 1063 5 1 2007 10950
mp 11221 24218 24219
mp 204 24216 24220
mp 13875 13876 24221
intro 24222
intro 24223
gen 24224
gen 24225
mp 190 24215 24226
intro 24227
nz 1
law 24229
+ 5 193
= 24231 2079
+ 1 6
= 24233 17789
= 6 0
imp 24234 24235
+ 1 168
= 24237 13
= 168 5
imp 24238 24239
all 24240
spec 46 193 2007
spec 24241 0 24242
spec 24236 5 24243
+ 17 6
= 24245 1
= 1 2091
refl 2079
law 24248
subst 24247 2079 5 6011 24249
subst 17739 5 2079 24250 2007
+ 17 15382
= 24252 1
+ 17 216
= 24254 17749
spec 15471 51 15472
spec 24255 1 24256
subst 24253 16684 17736 17747 24257
= 24245 25
refl 24231
law 24260
subst 24259 193 216 17803 24261
subst 24246 16683 17736 24258 24262
subst 24246 17736 7 17778 24263
subst 24246 7 2079 24251 24264
mp 24232 24244 24265
mp 24183 24230 24266
mp 89 2007 24267
intro 24268
gen 24269
mp 179 2007 24270
intro 24271
dne 24272
intro 24273
gen 24274
mp 182 24228 24275
intro 24276
spec 19649 1 2007
+ 280 5
= 24279 193
= 1 135
refl 25
law 24282
subst 24281 25 5 2007 24283
subst 1063 5 25 24284 10950
= 24279 1
+ 51 42
s 25
s 135
= 1 24289
= 24289 1
+ 42 51
+ 5 112
+ 24293 51
= 24294 1
+ 1 17740
spec 16685 17 16687
+ 1 17758
+ 5 16204
= 24299 8
refl 24298
law 24301
subst 24300 17758 17740 18166 24302
+ 24293 1
= 24304 15469
spec 22 17 15170
spec 24305 51 24306
subst 24295 24298 24296 24303 24307
subst 24295 24296 24287 24297 24308
s 42
= 1 24294
+ 42 0
s 24312
+ 24293 0
s 24314
= 24315 193
add0 42
law 24317
refl 24313
law 24319
subst 24316 24312 42 24318 24320
addS 42 0
law 24322
subst 24295 24313 24310 24321 24323
refl 24292
law 24325
subst 24311 24292 24310 24324 24326
= 24289 193
spec 10740 1 10741
refl 24288
law 24330
subst 24328 25 42 24329 24331
subst 24291 24310 24292 24327 24332
subst 24291 24292 24287 24309 24333
subst 24290 24288 24287 24334 24331
+ 16009 5
= 24336 1
+ 51 135
= 24338 216
refl 17749
law 24340
subst 24339 25 42 24329 24341
= 24072 24053
spec 17234 17 17235
spec 24343 1 24344
subst 24337 17749 24287 24342 24345
= 24279 13
refl 169
law 24348
subst 24347 168 17740 18179 24349
subst 24286 17748 24287 24346 24350
subst 24286 24287 24288 24335 24351
subst 24280 25 5 24285 24352
mp 170 24278 24353
intro 24354
mp 19651 2007 24355
intro 24356
gen 24357
mp 107 2007 24358
intro 24359
dne 24360
intro 24361
gen 24362
gen 24363
mp 176 24277 24364
intro 24365
spec 130 1 2007
+ 113 5
= 24368 18
= 15933 113
= 13434 112
imp 24370 24371
= 13296 8
= 2804 5
imp 24373 24374
all 24375
spec 40 113 2007
spec 24376 17 24377
spec 24372 5 24378
+ 13434 17
= 24380 1
+ 1 24293
= 1 991
= 991 1
+ 17 127
+ 24385 5
= 24386 1
+ 5 10739
spec 32 112 15487
+ 17 13434
= 24390 25
refl 15469
law 24392
subst 24391 113 10739 24056 24393
+ 24385 1
+ 17 128
= 24395 24396
spec 15128 112 15129
spec 24397 1 24398
subst 24387 15469 24388 24394 24399
subst 24387 24388 24382 24389 24400
= 991 13
spec 6079 5 6080
refl 159
law 24404
subst 24402 135 24293 24403 24405
subst 24384 24304 24382 24401 24406
subst 24383 159 24382 24407 24405
+ 10739 5
+ 5 127
+ 24410 17
= 24411 1
+ 1 135
+ 5 133
= 24414 8
refl 24413
law 24416
subst 24415 135 24293 24403 24417
+ 24410 1
= 24419 15637
spec 22 112 15170
spec 24420 5 24421
subst 24412 24413 24382 24418 24422
= 24380 42
refl 24368
law 24425
subst 24424 113 10739 24056 24426
subst 24381 24409 24382 24423 24427
subst 24381 24382 159 24408 24428
subst 24381 159 18 2007 24429
mp 24369 24379 24430
mp 114 24367 24431
intro 24432
mp 132 2007 24433
intro 24434
gen 24435
mp 162 2007 24436
intro 24437
dne 24438
intro 24439
gen 24440
gen 24441
gen 24442
mp 167 24366 24443
intro 24444
+ 11977 1
= 24446 146
imp 24447 89
all 24448
imp 24449 89
* 396 127
+ 24451 1
= 24452 11977
imp 24453 89
all 24454
imp 24455 89
+ 10749 6117
+ 11977 24457
= 24458 146
spec 24454 24457 2007
+ 12218 64
+ 24451 24461
= 24462 581
= 1 15018
refl 1271
law 24465
subst 24464 1271 127 2007 24466
subst 14534 127 1271 24467 14536
* 15018 5
+ 12218 24469
+ 24451 24470
* 15018 1
= 24471 24472
= 1 13434
refl 113
law 24475
subst 24474 113 17 2007 24476
subst 1039 17 113 24477 11690
= 24471 1
+ 10749 1453
+ 11286 24480
+ 64 24481
* 1271 113
* 15018 13434
= 1 24484
= 24484 1
+ 5 259
* 24487 10739
+ 17 396
* 24489 24410
= 24490 1
+ 64 10749
+ 11286 1453
+ 24492 24493
+ 10709 12218
+ 397 12126
+ 24495 24496
= 24497 1
+ 10749 24493
+ 64 24499
+ 12218 24496
+ 10709 24501
= 24502 10711
+ 12218 15099
+ 397 17219
= 24504 24505
spec 18223 11286 18224
spec 24506 1453 24507
refl 24500
law 24509
subst 24503 24499 24481 24508 24510
+ 24495 1
+ 10709 17219
= 24512 24513
spec 16000 10749 16001
spec 24514 24493 24515
subst 24498 24500 24482 24511 24516
* 5 10739
* 259 10739
+ 24518 24519
* 17 24410
* 396 24410
+ 24521 24522
= 24523 1
+ 24492 24519
+ 24495 24522
= 24526 24512
= 24522 1
+ 10450 11977
+ 15696 24451
= 24530 1
+ 11286 11977
+ 397 24451
= 24533 15099
spec 15702 112 15703
refl 24532
law 24536
subst 24534 11977 1453 24535 24537
+ 1 24451
= 24530 24539
refl 24529
law 24541
subst 24540 10450 11286 15704 24542
subst 24531 24532 24493 24538 24543
* 396 8
+ 15696 10449
= 24545 24546
* 482 8
+ 10467 10476
= 24548 24549
all 24550
spec 74 259 2007
spec 24551 1 24552
spec 24547 112 24553
subst 24528 24529 24493 24544 24554
refl 24525
law 24556
subst 24527 24519 24493 24555 24557
+ 1 24522
= 24523 24559
= 24521 1
+ 59 10749
+ 69 12218
= 24563 18048
refl 24562
law 24565
subst 24564 59 64 10723 24566
spec 15235 1 15236
spec 72 112 24568
subst 24561 24562 24492 24567 24569
refl 24520
law 24571
subst 24560 24518 24492 24570 24572
subst 24524 24525 24494 24558 24573
* 24489 1
+ 70 10449
= 24575 24576
spec 10733 259 10734
spec 24577 10739 24578
subst 24491 24520 24494 24574 24579
subst 24491 24494 24482 24517 24580
* 24487 113
* 24489 13434
= 24583 24575
refl 24582
law 24585
subst 24584 113 10739 24056 24586
* 1 13434
= 24484 24588
spec 15326 5 15327
refl 24483
law 24591
subst 24589 1271 24487 24590 24592
subst 24486 24582 24488 24587 24593
subst 24486 24488 24482 24581 24594
subst 24485 24483 24482 24595 24592
+ 11286 10749
+ 64 24597
+ 1453 24598
+ 397 12218
+ 10709 24600
+ 12126 24601
= 24602 1
+ 1453 24597
+ 64 24604
+ 12126 24600
+ 10709 24606
= 24607 10711
= 24606 1
+ 1453 10749
+ 11286 24610
+ 12126 12218
+ 397 24612
= 24613 15099
+ 12126 1
+ 1 12126
= 24615 24616
spec 15 1453 2007
spec 24617 10749 24618
refl 24611
law 24620
subst 24614 24610 24480 24619 24621
+ 12126 15099
+ 397 24615
= 24623 24624
+ 12153 8
+ 12153 1
+ 5 24627
= 24626 24628
all 24629
spec 34 1453 2007
spec 24630 11286 24631
spec 24625 10749 24632
subst 24609 24611 24481 24622 24633
refl 24605
law 24635
subst 24608 24604 24481 24634 24636
+ 12126 10711
+ 10709 24615
= 24638 24639
spec 24630 64 24631
spec 24640 24597 24641
subst 24603 24605 24482 24637 24642
* 1271 1
+ 10749 24644
+ 1453 24645
+ 12126 24470
= 24647 24615
= 24470 1
+ 64 11286
+ 10749 24650
+ 10709 397
+ 12218 24652
= 24653 1
+ 10749 11286
+ 64 24655
+ 12218 397
+ 10709 24657
= 24658 10711
spec 18049 11286 18050
refl 24656
law 24661
subst 24659 24655 24597 24660 24662
+ 12218 10711
= 24664 24513
spec 18223 64 18224
spec 24665 11286 24666
subst 24654 24656 24598 24663 24667
= 24470 17219
= 24469 1
* 24487 1
* 24489 5
= 24672 1
+ 59 10450
+ 69 15696
= 24675 1
+ 64 10450
+ 10709 15696
= 24678 10711
refl 24677
law 24680
subst 24679 10450 11286 15704 24681
= 24675 15708
refl 24674
law 24684
subst 24683 59 64 10723 24685
subst 24676 24677 24650 24682 24686
spec 24577 1 24578
subst 24673 24674 24650 24687 24688
= 24469 64
refl 24644
law 24691
subst 24690 1271 24487 24590 24692
subst 24670 24671 24650 24689 24693
refl 24645
law 24695
subst 24669 24644 24650 24694 24696
subst 24649 24651 24598 24668 24697
refl 24646
law 24699
subst 24648 24645 24598 24698 24700
+ 1 24470
= 24471 24702
+ 11977 24645
refl 24704
law 24705
subst 24703 11977 1453 24535 24706
subst 24479 24646 24599 24701 24707
subst 24479 24599 24482 24643 24708
subst 24479 24482 24483 24596 24709
subst 24473 113 17 24478 24710
subst 24463 1271 127 24468 24711
mp 24459 24460 24712
intro 24713
mp 24456 2007 24714
intro 24715
gen 24716
mp 116 2007 24717
intro 24718
dne 24719
mp 24450 2007 24720
intro 24721
gen 24722
mp 131 2007 24723
intro 24724
dne 24725
intro 24726
intro 24727
gen 24728
gen 24729
gen 24730
gen 24731
mp 158 24445 24732
intro 24733
= 990 133
imp 24735 89
all 24736
imp 24737 89
+ 21113 1
= 24739 989
imp 24740 89
all 24741
imp 24742 89
+ 989 8
= 24744 133
spec 24741 8 2007
+ 21113 18
= 24747 10739
+ 15018 1
= 24747 24749
= 24747 1
+ 112 259
+ 5 24752
+ 1 24753
+ 1271 113
+ 15018 13434
= 1 24756
= 24756 1
+ 24487 10739
+ 24489 24410
= 24760 1
+ 1 24752
+ 5 24762
spec 32 24752 15487
+ 259 10739
+ 5 24765
+ 396 24410
+ 17 24767
= 24768 25
= 24767 1
+ 1 989
+ 5 21113
= 24772 8
spec 15326 112 15327
refl 24771
law 24775
subst 24773 989 24752 24774 24776
+ 396 8
+ 5 13356
= 24778 24779
+ 482 8
+ 5 13371
= 24781 24782
all 24783
spec 34 259 2007
spec 24784 1 24785
spec 24780 112 24786
subst 24770 24771 24762 24777 24787
refl 24766
law 24789
subst 24769 24765 24762 24788 24790
+ 24489 1
+ 17 13356
= 24792 24793
spec 15128 259 15129
spec 24794 10739 24795
subst 24761 24766 24763 24791 24796
subst 24761 24763 24754 24764 24797
+ 24487 113
+ 24489 13434
= 24800 24792
refl 24799
law 24802
subst 24801 113 10739 24056 24803
+ 1 13434
= 24756 24805
refl 24755
law 24807
subst 24806 1271 24487 24590 24808
subst 24758 24799 24759 24804 24809
subst 24758 24759 24754 24798 24810
subst 24757 24755 24754 24811 24808
+ 24752 13
+ 127 396
+ 24814 10701
= 24815 1
+ 1 24487
+ 112 24817
+ 5 24489
+ 127 24819
= 24820 1
+ 112 24487
+ 1 24822
+ 127 24489
+ 5 24824
= 24825 8
+ 127 25
= 24827 24396
spec 15628 5 15629
spec 24828 259 24829
refl 24823
law 24831
subst 24826 24822 24753 24830 24832
spec 15638 24487 15639
subst 24821 24823 24754 24833 24834
+ 259 13
+ 112 24836
+ 396 10701
+ 127 24838
= 24839 128
= 24838 1
+ 1 1271
+ 5 15018
= 24843 8
refl 24842
law 24845
subst 24844 1271 24487 24590 24846
spec 24780 5 24786
subst 24841 24842 24817 24847 24848
refl 24837
law 24850
subst 24840 24836 24817 24849 24851
+ 24814 1
+ 127 13356
= 24853 24854
+ 1271 1
= 24856 15625
all 24857
spec 23 112 2007
spec 24858 259 24859
spec 24855 13 24860
subst 24816 24837 24818 24852 24861
subst 24816 24818 24754 24835 24862
+ 24752 8
+ 24814 18
= 24865 24853
refl 24864
law 24867
subst 24866 8 13 15429 24868
+ 1 18
= 24747 24870
refl 24744
law 24872
subst 24871 989 24752 24774 24873
subst 24751 24864 24813 24869 24874
subst 24751 24813 24754 24863 24875
subst 24751 24754 24755 24812 24876
subst 24750 113 17 24478 24877
subst 24748 1271 127 24468 24878
mp 24745 24746 24879
intro 24880
mp 24743 2007 24881
intro 24882
gen 24883
mp 116 2007 24884
intro 24885
dne 24886
mp 24738 2007 24887
intro 24888
gen 24889
mp 131 2007 24890
intro 24891
dne 24892
intro 24893
intro 24894
gen 24895
gen 24896
gen 24897
gen 24898
mp 145 24734 24899
intro 24900
= 15636 17
spec 19562 8 2007
+ 259 18
= 24904 1
= 24904 13
= 1 2804
subst 24907 13434 112 2007 13441
subst 11682 112 13434 24908 11684
+ 1 24410
+ 2804 5
= 1 24911
= 24911 1
+ 13628 5
= 24914 1
+ 5 6078
spec 32 127 15487
+ 17 1271
= 24918 25
spec 15396 1 15397
refl 15637
law 24921
subst 24919 128 6078 24920 24922
+ 13628 1
+ 17 13345
= 24924 24925
spec 15128 127 15129
spec 24926 1 24927
subst 24915 15637 24916 24923 24928
subst 24915 24916 24910 24917 24929
= 24911 13
spec 15396 5 15397
refl 15933
law 24933
subst 24931 13434 24410 24932 24934
subst 24913 24419 24910 24930 24935
subst 24912 15933 24910 24936 24934
+ 127 13
+ 259 10701
= 24939 1
+ 5 2804
= 24941 8
refl 24805
law 24943
subst 24942 13434 24410 24932 24944
all 24780
spec 34 127 2007
spec 24946 1 24947
spec 15627 5 24948
subst 24940 24805 24910 24945 24949
= 24904 13345
refl 15636
law 24952
subst 24951 8 13 15429 24953
subst 24905 24938 24910 24950 24954
subst 24905 24910 15933 24937 24955
subst 24906 13434 112 24909 24956
subst 24905 113 17 24478 24957
mp 24902 24903 24958
intro 24959
mp 19564 2007 24960
intro 24961
gen 24962
mp 116 2007 24963
intro 24964
dne 24965
mp 14682 2007 24966
intro 24967
gen 24968
mp 116 2007 24969
intro 24970
dne 24971
intro 24972
intro 24973
gen 24974
gen 24975
gen 24976
mp 126 24901 24977
intro 24978
= 2079 1
spec 106 0 2007
= 2091 1
subst 24982 5 1 2007 6011
mp 24980 24981 24983
intro 24984
intro 24985
gen 24986
gen 24987
mp 111 24979 24988
intro 24989
= 17784 193
spec 100 51 2007
= 1 6
subst 24993 193 216 17803 24207
subst 17788 216 193 24994 17786
mp 24991 24992 24995
intro 24996
gen 24997
mp 103 24990 24998
intro 24999
spec 95 1 2007
spec 3 1 2007
mp 3 25001 25002
intro 25003
gen 25004
mp 98 25000 25005
intro 25006
= 17789 1
spec 90 0 2007
mp 25008 25009 17793
intro 25010
gen 25011
mp 93 25007 25012
intro 25013
* 69 193
* 5 193
* 17 25016
= 25015 25017
imp 84 25018
all 25019
* 59 0
* 1 0
* 5 25022
= 25021 25023
ind 84
* 69 0
= 25026 1
= 2093 70
= 1 2081
mul0 1
law 25030
refl 25022
law 25032
subst 25029 25022 0 25031 25033
refl 2081
law 25035
subst 25028 0 25022 25034 25036
= 1 2093
subst 25038 2081 0 6014 25036
subst 5956 2081 25023 25037 25039
mul0 59
law 25041
subst 25027 0 25023 25040 25042
mp 25024 25025 25043
* 971 6
= 25045 1
+ 82 69
* 971 5
+ 25048 971
= 25049 1
+ 83 69
+ 18466 971
= 25052 1
+ 59 5
* 17 25054
+ 69 17
* 112 25056
= 25057 1045
* 17 6
= 1 25059
mulS 5 1
law 25061
refl 25016
law 25063
subst 25060 25016 25054 25062 25064
refl 25055
law 25066
subst 25058 25054 25016 25065 25067
= 1 25057
* 112 1025
+ 18466 1045
= 25070 25071
spec 16065 59 16066
spec 25072 5 25073
subst 25069 25055 25051 25074 25067
subst 25053 25055 25017 25068 25075
= 25049 17557
refl 25047
law 25078
subst 25077 82 83 2007 25079
subst 25050 25051 25017 25076 25080
mulS 69 1
law 25082
subst 25046 25047 25017 25081 25083
intro 25084
gen 25085
mp 25020 25044 25086
gen 25087
gen 25088
mp 87 25014 25089
intro 25090
* 1 18
* 5 969
= 25093 1
+ 10749 10709
= 25095 1
+ 70 64
+ 148 10709
= 25098 20520
spec 66 1 2007
spec 65 5 25100
refl 25097
law 25102
subst 25099 64 59 25101 25103
+ 1 10709
= 25095 25105
spec 65 17 25100
refl 10748
law 25108
subst 25106 10696 70 25107 25109
subst 25096 25097 77 25104 25110
* 5 113
+ 10749 59
= 25112 25113
spec 73 17 15271
spec 25114 5 25115
subst 25094 10748 77 25111 25116
* 969 1
* 1 969
= 25118 25119
spec 66 18 2007
spec 25120 1 25121
subst 10700 25092 77 25117 25122
gen 25123
gen 25124
gen 25125
mp 81 25091 25126
intro 25127
* 17 24231
* 17 193
+ 69 25130
= 25129 25131
imp 72 25132
all 25133
* 5 17789
+ 59 2081
= 25135 25136
ind 72
* 17 2079
= 25139 1
= 69 1
+ 59 0
+ 69 0
= 25143 1025
refl 25142
law 25145
subst 25144 0 2081 25039 25146
= 1 25143
add0 59
law 25149
subst 25148 25142 59 25150 25146
subst 25141 25142 25136 25147 25151
= 25139 70
refl 25135
law 25154
subst 25153 17789 1 17793 25155
subst 25140 59 25136 25152 25156
mp 25137 25138 25157
* 112 24245
= 25159 1
* 17 9
s 18
* 112 25162
= 25163 1
+ 68 17
* 112 18
+ 25166 112
= 25167 1
+ 71 17
+ 971 148
+ 25170 112
= 25171 1
+ 70 17
+ 69 25173
+ 148 112
+ 971 25175
= 25176 20370
* 112 6
= 1 25178
mulS 17 1
law 25180
refl 25130
law 25182
subst 25179 25130 25173 25181 25183
refl 25174
law 25185
subst 25177 25173 25130 25184 25186
+ 25170 1
+ 971 20520
= 25188 25189
+ 1531 5
+ 25191 1
+ 1531 8
= 25192 25193
all 25194
spec 23 69 2007
spec 25195 70 25196
spec 25190 17 25197
subst 25172 25174 25131 25187 25198
= 25167 10739
refl 25165
law 25201
subst 25200 68 71 2007 25202
subst 25168 25169 25131 25199 25203
mulS 17 8
law 25205
subst 25164 25165 25131 25204 25206
= 25159 1045
addS 5 1
law 25209
refl 25129
law 25211
subst 25208 24231 9 25210 25212
subst 25160 25161 25131 25207 25213
intro 25214
gen 25215
mp 25134 25158 25216
gen 25217
gen 25218
mp 75 25128 25219
intro 25220
= 25016 22751
imp 65 25222
all 25223
= 25022 48
ind 65
= 2081 1
* 0 5
= 1 25228
refl 48
law 25230
subst 25229 48 0 10952 25231
subst 25227 0 48 25232 25031
mp 25225 25226 25233
= 25059 1
= 25056 1
+ 64 5
* 6 17
= 1 25238
spec 62 1 2007
spec 61 5 25240
refl 22751
law 25242
subst 25239 22751 25237 25241 25243
= 25056 42
refl 25054
law 25246
subst 25245 59 64 2007 25247
subst 25236 25237 22751 25244 25248
subst 25235 25054 22751 25249 25062
intro 25250
gen 25251
mp 25224 25234 25252
gen 25253
mp 67 25221 25254
intro 25255
* 6 193
+ 25016 193
= 25257 25258
imp 61 25259
all 25260
+ 25022 0
= 22886 25262
ind 61
= 22890 1
+ 2081 0
= 1 25266
add0 25022
law 25268
refl 25262
law 25270
subst 25267 25262 25022 25269 25271
subst 5956 25022 25262 25272 25034
subst 25265 0 25262 25273 22894
mp 25263 25264 25274
* 168 6
= 25276 1
+ 18013 168
= 25278 1
+ 60 6
+ 69 5
+ 25281 168
= 25282 1
+ 60 5
s 25284
+ 25281 17
s 25286
= 25287 1
+ 25054 1
s 25289
+ 25056 5
s 25291
= 25292 1
+ 25054 193
+ 25056 6
= 25295 24233
refl 25294
law 25297
subst 25296 25054 25016 25065 25298
= 1 25295
addS 25054 1
law 25301
subst 25300 25294 25290 25302 25298
subst 25293 25294 25258 25299 25303
= 25287 193
+ 25281 1
+ 1025 5
= 25306 25307
+ 1254 1
+ 20370 5
= 25309 25310
all 25311
spec 29 59 2007
spec 25312 1 25313
spec 25308 5 25314
refl 25285
law 25316
subst 25305 25284 25289 25315 25317
subst 25288 25290 25258 25304 25318
addS 60 5
law 25320
subst 25283 25285 25258 25319 25321
= 25278 24237
subst 25323 58 60 2007 23014
subst 25279 25280 25258 25322 25324
mulS 6 1
law 25326
subst 25277 23012 25258 25325 25327
intro 25328
gen 25329
mp 25261 25275 25330
gen 25331
mp 63 25256 25332
intro 25333
* 51 193
= 25335 193
imp 56 25336
all 25337
* 51 0
= 25339 0
ind 56
mul0 51
law 25342
mp 25340 25341 25343
* 51 6
= 25345 1
+ 55 51
+ 377 51
= 25348 1
+ 55 0
s 25350
+ 377 0
s 25352
= 25353 1
s 55
= 378 193
refl 25355
law 25357
subst 25356 55 1 2007 25358
= 25353 193
add0 55
law 25361
refl 25351
law 25363
subst 25360 25350 55 25362 25364
subst 25354 25355 193 25359 25365
addS 55 0
law 25367
subst 25349 25351 193 25366 25368
mulS 51 1
law 25370
subst 25346 25347 193 25369 25371
intro 25372
gen 25373
mp 25338 25344 25374
mp 57 25334 25375
intro 25376
= 1951 1
+ 25022 1
+ 2081 5
= 25380 1
= 25380 13
refl 25379
law 25383
subst 25382 25022 0 25031 25384
subst 25381 2 1 25002 25385
mulS 1 0
law 25387
subst 25378 25379 1 25386 25388
gen 25389
mp 54 25377 25390
intro 25391
* 0 193
= 25393 0
imp 49 25394
all 25395
* 0 0
= 25397 0
ind 49
mul0 0
law 25400
mp 25398 25399 25401
* 0 6
= 25403 1
+ 48 0
+ 25228 0
= 25406 1
add0 48
law 25408
subst 25407 48 0 2007 25409
mulS 0 1
law 25411
subst 25404 25405 0 25410 25412
intro 25413
gen 25414
mp 25396 25402 25415
mp 50 25392 25416
intro 25417
= 113 25
imp 25419 23335
= 128 8
= 127 5
imp 25421 25422
all 25423
spec 40 17 2007
spec 25424 5 25425
spec 25420 1 25426
= 24293 1
spec 14 5 17785
subst 25428 13 8 25429 2007
subst 21456 42 8 25430 24329
mp 36 25427 25431
intro 25432
gen 25433
gen 25434
gen 25435
mp 47 25418 25436
intro 25437
+ 17 193
= 25439 24231
imp 25440 37
imp 38 25441
all 25442
= 2079 17789
imp 25444 104
ind 38
subst 24982 17789 1 17793 2007
subst 235 2079 1 25447 24250
intro 25448
mp 25445 25446 25449
= 24288 9
inj 25 8
law 25452
+ 112 6
= 25454 1
subst 25455 24231 9 25210 2007
= 1 25454
addS 17 1
law 25458
refl 25439
law 25460
subst 25457 25439 24288 25459 25461
subst 24291 25439 9 25456 25462
mp 25451 25453 25463
mp 36 2007 25464
intro 25465
intro 25466
gen 25467
mp 25443 25450 25468
gen 25469
gen 25470
mp 41 25438 25471
intro 25472
+ 112 18
= 25474 1
+ 969 5
= 25476 1
+ 10701 1
+ 6076 1
= 25479 15911
spec 15128 17 15129
spec 25480 1 25481
= 25476 13
refl 19
law 25484
subst 25483 18 10701 10742 25485
subst 25477 25478 31 25482 25486
= 1 25476
+ 969 1
= 25489 15910
spec 15935 5 15936
spec 25490 1 25491
subst 25488 19 20 25492 25485
subst 25475 19 31 25487 25493
gen 25494
gen 25495
gen 25496
mp 35 25473 25497
intro 25498
+ 17 13
+ 135 17
= 1 25501
spec 15935 1 15936
spec 15127 5 25503
refl 26
law 25505
subst 25502 26 25500 25504 25506
= 25474 113
refl 20
law 25509
subst 25508 8 13 15429 25510
subst 25475 25500 26 25507 25511
subst 25477 20 26 25512 25492
gen 25513
gen 25514
gen 25515
mp 30 25499 25516
intro 25517
+ 18 193
+ 17 24231
= 25519 25520
imp 21 25521
all 25522
+ 8 0
+ 5 17789
= 25524 25525
ind 21
+ 18 0
= 25528 1
= 18 25
= 1 2079
refl 17789
law 25532
subst 25531 17789 1 17793 25533
refl 8
law 25535
subst 25530 1 17789 25534 25536
add0 8
law 25538
subst 25529 8 25525 25537 25539
mp 25526 25527 25540
+ 969 6
= 25542 1
s 19
s 25476
= 25545 1
s 20
s 25474
= 25548 1
+ 17 9
+ 112 25162
= 25551 113
= 1 24245
subst 25553 24231 9 25210 24261
refl 25550
law 25555
subst 25552 9 24231 25554 25556
= 1 25551
addS 17 8
law 25559
subst 25558 25550 25547 25560 25556
subst 25549 25550 25520 25557 25561
= 25545 193
refl 25544
law 25564
subst 25563 19 20 2007 25565
subst 25546 25547 25520 25562 25566
addS 18 1
law 25568
subst 25543 25544 25520 25567 25569
intro 25570
gen 25571
mp 25523 25541 25572
gen 25573
gen 25574
mp 24 25518 25575
intro 25576
= 24231 17731
imp 14 25578
all 25579
= 17789 2
ind 14
= 1 6027
refl 2
law 25584
subst 25583 2 1 25002 25585
subst 24980 1 2 25586 17793
mp 25581 25582 25587
= 25162 1
s 13
= 1 17734
spec 11 1 2007
spec 10 5 25592
subst 25591 17731 25590 25593 17805
= 25162 193
refl 9
law 25596
subst 25595 8 13 2007 25597
subst 25589 25590 17731 25594 25598
subst 24246 9 17731 25599 25210
intro 25600
gen 25601
mp 25580 25588 25602
gen 25603
mp 16 25577 25604
intro 25605
+ 6 193
s 24231
= 25607 25608
imp 10 25609
all 25610
+ 193 0
= 25612 17790
ind 10
+ 6 0
= 25615 1
subst 24185 1 17789 25534 24207
add0 193
law 25618
subst 25616 193 17790 25617 25619
mp 25613 25614 25620
+ 168 6
= 25622 1
s 7
s 17737
= 25625 1
s 9
s 25162
= 25628 193
refl 25627
law 25630
subst 25629 9 24231 25554 25631
= 25625 193
refl 25624
law 25634
subst 25633 7 9 2007 25635
subst 25626 25627 25608 25632 25636
addS 6 1
law 25638
subst 25623 25624 25608 25637 25639
intro 25640
gen 25641
mp 25611 25621 25642
gen 25643
mp 12 25606 25644
intro 25645
+ 0 193
= 25647 193
imp 3 25648
all 25649
= 6046 0
ind 3
mp 25651 25652 6048
+ 0 6
= 25654 1
s 2
s 6027
= 25657 193
refl 25656
law 25659
subst 25658 2 1 2007 25660
addS 0 1
law 25662
subst 25655 25656 193 25661 25663
intro 25664
gen 25665
mp 25650 25653 25666
mp 4 25646 25667"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FermatTFAEReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 + n9) = n4) → (((((n8 * n9) = 0) → (((n7 = 0) → (n9 = 0)) → False)) → False) → False)) → False) → (((((n10 + n11) = n5) → (((((n10 * n11) = 0) → (((n7 = 0) → (n11 = 0)) → False)) → False) → False)) → False) → (((((n12 + n13) = n6) → (((((n12 * n13) = 0) → (((n7 = 0) → (n13 = 0)) → False)) → False) → False)) → False) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → False))))))))))))))))))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 + n9) = n4) → (((((n8 * n9) = 0) → (((n7 = 0) → (n9 = 0)) → False)) → False) → False)) → False) → (((((n10 + n11) = n5) → (((((n10 * n11) = 0) → (((n7 = 0) → (n11 = 0)) → False)) → False) → False)) → False) → (((((n12 + n13) = n6) → (((((n12 * n13) = 0) → (((n7 = 0) → (n13 = 0)) → False)) → False) → False)) → False) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → False)))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False)))))))))))))) → False)) → False) → (((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((n5 = 0) → False) → (((n6 = 0) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n1)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n7) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n2)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n8) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n9) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n4)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n10) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n5)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n11) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n6)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n0)) → ((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ n13) + n20) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n20 : Nat, (((((Nat.succ (Nat.succ 0)) * n20) + n13) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n14 + n15) = n7) → (((((n14 * n15) = 0) → (((n13 = 0) → (n15 = 0)) → False)) → False) → False)) → False) → (((((n16 + n17) = n8) → (((((n16 * n17) = 0) → (((n13 = 0) → (n17 = 0)) → False)) → False) → False)) → False) → (((((n18 + n19) = n9) → (((((n18 * n19) = 0) → (((n13 = 0) → (n19 = 0)) → False)) → False) → False)) → False) → (((((n14 * (n11 * n12)) + (n16 * (n10 * n12))) + (n19 * (n10 * n11))) = (((n15 * (n11 * n12)) + (n17 * (n10 * n12))) + (n18 * (n10 * n11)))) → False))))))))))))))))))))))))))))))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((n5 = 0) → False) → (((n6 = 0) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n1)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n7) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n2)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n8) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n9) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n4)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n10) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n5)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n11) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n6)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n0)) → ((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ n13) + n20) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n20 : Nat, (((((Nat.succ (Nat.succ 0)) * n20) + n13) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n14 + n15) = n7) → (((((n14 * n15) = 0) → (((n13 = 0) → (n15 = 0)) → False)) → False) → False)) → False) → (((((n16 + n17) = n8) → (((((n16 * n17) = 0) → (((n13 = 0) → (n17 = 0)) → False)) → False) → False)) → False) → (((((n18 + n19) = n9) → (((((n18 * n19) = 0) → (((n13 = 0) → (n19 = 0)) → False)) → False) → False)) → False) → (((((n14 * (n11 * n12)) + (n16 * (n10 * n12))) + (n19 * (n10 * n11))) = (((n15 * (n11 * n12)) + (n17 * (n10 * n12))) + (n18 * (n10 * n11)))) → False)))))))))))))))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False)))))))))))))) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0))))) → ((((n8 + n9) = n4) ∧ (((n8 * n9) = 0) ∧ ((n7 = 0) → (n9 = 0)))) → ((((n10 + n11) = n5) ∧ (((n10 * n11) = 0) ∧ ((n7 = 0) → (n11 = 0)))) → ((((n12 + n13) = n6) ∧ (((n12 * n13) = 0) ∧ ((n7 = 0) → (n13 = 0)))) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → False))))))))))))))))))))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n1)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n1))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n4)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n2)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n2))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n5) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n5)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n6) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n6)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n7) = n0))))) → ((((n8 + n9) = n4) ∧ (((n8 * n9) = 0) ∧ ((n7 = 0) → (n9 = 0)))) → ((((n10 + n11) = n5) ∧ (((n10 * n11) = 0) ∧ ((n7 = 0) → (n11 = 0)))) → ((((n12 + n13) = n6) ∧ (((n12 * n13) = 0) ∧ ((n7 = 0) → (n13 = 0)))) → ((((n8 + n10) + n13) = ((n9 + n11) + n12)) → False)))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))))) ∧ (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((n5 = 0) → False) → (((n6 = 0) → False) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n1)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n1))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n7) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n7)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n2)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n2))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n8) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n8)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n9) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n9)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n4)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n4))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n10) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n10)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n5)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n5))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n11) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n11)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n6)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n6))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n12)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n0)) ∧ ((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ (Nat.succ 0)))) → ((∃ n20 : Nat, (((Nat.succ n13) + n20) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n20 : Nat, ((((Nat.succ (Nat.succ 0)) * n20) + n13) = n0))))) → ((((n14 + n15) = n7) ∧ (((n14 * n15) = 0) ∧ ((n13 = 0) → (n15 = 0)))) → ((((n16 + n17) = n8) ∧ (((n16 * n17) = 0) ∧ ((n13 = 0) → (n17 = 0)))) → ((((n18 + n19) = n9) ∧ (((n18 * n19) = 0) ∧ ((n13 = 0) → (n19 = 0)))) → (((((n14 * (n11 * n12)) + (n16 * (n10 * n12))) + (n19 * (n10 * n11))) = (((n15 * (n11 * n12)) + (n17 * (n10 * n12))) + (n18 * (n10 * n11)))) → False))))))))))))))))))))))))))))))))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((n5 = 0) → False) → (((n6 = 0) → False) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n1)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n1))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n7) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n7)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n2)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n2))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n8) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n8)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n9) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n9)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n4)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n4))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n10) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n10)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n5)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n5))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n11) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n11)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n6)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n6))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n12)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n0)) ∧ ((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ (Nat.succ 0)))) → ((∃ n20 : Nat, (((Nat.succ n13) + n20) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n20 : Nat, ((((Nat.succ (Nat.succ 0)) * n20) + n13) = n0))))) → ((((n14 + n15) = n7) ∧ (((n14 * n15) = 0) ∧ ((n13 = 0) → (n15 = 0)))) → ((((n16 + n17) = n8) ∧ (((n16 * n17) = 0) ∧ ((n13 = 0) → (n17 = 0)))) → ((((n18 + n19) = n9) ∧ (((n18 * n19) = 0) ∧ ((n13 = 0) → (n19 = 0)))) → (((((n14 * (n11 * n12)) + (n16 * (n10 * n12))) + (n19 * (n10 * n11))) = (((n15 * (n11 * n12)) + (n17 * (n10 * n12))) + (n18 * (n10 * n11)))) → False)))))))))))))))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))))))) :=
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
end FermatTFAEReplay
