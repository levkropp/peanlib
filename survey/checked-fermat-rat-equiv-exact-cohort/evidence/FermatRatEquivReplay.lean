-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FermatRatEquivReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FermatRatEquivPA.Peanis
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

end FermatRatEquivPA.Peanis



namespace FermatRatEquivPA.Peanis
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

end FermatRatEquivPA.Peanis



namespace FermatRatEquivPA.Peanis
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

end FermatRatEquivPA.Peanis



namespace FermatRatEquivPA.Peanis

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

end FermatRatEquivPA.Peanis



namespace FermatRatEquivPA.Peanis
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

end FermatRatEquivPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FermatRatEquivPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FermatRatEquivPA.Peanis.Term.var
  | "z" => some ``FermatRatEquivPA.Peanis.Term.zero
  | "s" => some ``FermatRatEquivPA.Peanis.Term.succ
  | "+" => some ``FermatRatEquivPA.Peanis.Term.add
  | "*" => some ``FermatRatEquivPA.Peanis.Term.mul
  | "bot" => some ``FermatRatEquivPA.Peanis.Form.bot
  | "=" => some ``FermatRatEquivPA.Peanis.Form.eq
  | "in" => some ``FermatRatEquivPA.Peanis.Form.mem
  | "imp" => some ``FermatRatEquivPA.Peanis.Form.imp
  | "all" => some ``FermatRatEquivPA.Peanis.Form.allN
  | "allS" => some ``FermatRatEquivPA.Peanis.Form.allS
  | "refl" => some ``FermatRatEquivPA.Peanis.Law.refl
  | "inj" => some ``FermatRatEquivPA.Peanis.Law.injective
  | "nz" => some ``FermatRatEquivPA.Peanis.Law.nonzero
  | "add0" => some ``FermatRatEquivPA.Peanis.Law.addZero
  | "addS" => some ``FermatRatEquivPA.Peanis.Law.addSucc
  | "mul0" => some ``FermatRatEquivPA.Peanis.Law.mulZero
  | "mulS" => some ``FermatRatEquivPA.Peanis.Law.mulSucc
  | "?" => some ``FermatRatEquivPA.Peanis.Proof.hole
  | "hyp" => some ``FermatRatEquivPA.Peanis.Proof.hyp
  | "law" => some ``FermatRatEquivPA.Peanis.Proof.law
  | "intro" => some ``FermatRatEquivPA.Peanis.Proof.intro
  | "mp" => some ``FermatRatEquivPA.Peanis.Proof.app
  | "dne" => some ``FermatRatEquivPA.Peanis.Proof.dne
  | "gen" => some ``FermatRatEquivPA.Peanis.Proof.genN
  | "genS" => some ``FermatRatEquivPA.Peanis.Proof.genS
  | "spec" => some ``FermatRatEquivPA.Peanis.Proof.specN
  | "specS" => some ``FermatRatEquivPA.Peanis.Proof.specS
  | "subst" => some ``FermatRatEquivPA.Peanis.Proof.subst
  | "ind" => some ``FermatRatEquivPA.Peanis.Proof.ind
  | "comp" => some ``FermatRatEquivPA.Peanis.Proof.comp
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

elab "fermat_rat_equiv_pa_table% " table:str : term => readTable constructorName table.getString

end FermatRatEquivPA.Peanis.Export



namespace FermatRatEquivPA.PeanisMeta.Direct
open FermatRatEquivPA.Peanis Lean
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
  | term (t : FermatRatEquivPA.Peanis.Term)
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

def termM : FermatRatEquivPA.Peanis.Term → M Expr
  | .var n => do aM ``FermatRatEquivPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``FermatRatEquivPA.Peanis.Term.zero
  | .succ x => do aM ``FermatRatEquivPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``FermatRatEquivPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FermatRatEquivPA.Peanis.Term.mul #[← termM x,← termM y]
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

end FermatRatEquivPA.PeanisMeta.Direct

open FermatRatEquivPA.Peanis Lean
namespace FermatRatEquivPA.PeanisMeta.Checked
open FermatRatEquivPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FermatRatEquivPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FermatRatEquivPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FermatRatEquivPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FermatRatEquivPA.PeanisMeta.Checked

namespace FermatRatEquivPA.PeanisMeta.Checked
open FermatRatEquivPA.Peanis Lean Direct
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
end FermatRatEquivPA.PeanisMeta.Checked



namespace FermatRatEquivReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FermatRatEquivPA.Peanis.Form :=
  fermat_rat_equiv_pa_table% "v n5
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
v n18
= 217 1
imp 218 3
v n17
= 220 1
imp 221 3
v n16
= 223 1
imp 224 3
v n15
= 226 1
imp 227 3
v n14
= 229 1
imp 230 3
v n13
= 232 1
imp 233 3
v n24
= 33 235
imp 236 3
all 237
imp 238 3
v n23
* 15 240
s 241
+ 242 13
= 243 62
imp 244 3
all 245
imp 246 3
+ 67 241
= 5 248
imp 249 3
all 250
imp 251 3
imp 252 3
imp 247 253
imp 254 3
imp 55 255
imp 239 256
all 257
all 258
s 226
+ 260 13
v n22
s 262
* 263 15
s 264
= 261 265
imp 266 3
all 267
imp 268 3
* 13 265
+ 270 226
= 22 271
imp 272 3
all 273
imp 274 3
imp 275 3
imp 269 276
imp 277 3
imp 278 3
imp 259 279
imp 280 3
imp 281 3
imp 31 282
imp 283 3
imp 284 3
all 285
imp 286 3
imp 287 3
all 288
imp 289 3
* 15 262
s 291
+ 292 13
= 293 62
imp 294 3
all 295
imp 296 3
+ 67 291
= 5 298
imp 299 3
all 300
imp 301 3
imp 302 3
imp 297 303
imp 304 3
imp 55 305
imp 239 306
all 307
all 308
s 229
+ 310 13
= 311 265
imp 312 3
all 313
imp 314 3
+ 270 229
= 22 316
imp 317 3
all 318
imp 319 3
imp 320 3
imp 315 321
imp 322 3
imp 323 3
imp 309 324
imp 325 3
imp 326 3
imp 31 327
imp 328 3
imp 329 3
all 330
imp 331 3
imp 332 3
all 333
imp 334 3
v n21
* 15 336
s 337
+ 338 13
= 339 62
imp 340 3
all 341
imp 342 3
+ 67 337
= 5 344
imp 345 3
all 346
imp 347 3
imp 348 3
imp 343 349
imp 350 3
imp 55 351
imp 239 352
all 353
all 354
s 232
+ 356 13
= 357 265
imp 358 3
all 359
imp 360 3
+ 270 232
= 22 362
imp 363 3
all 364
imp 365 3
imp 366 3
imp 361 367
imp 368 3
imp 369 3
imp 355 370
imp 371 3
imp 372 3
imp 31 373
imp 374 3
imp 375 3
all 376
imp 377 3
imp 378 3
all 379
imp 380 3
v n20
* 15 382
s 383
+ 384 13
= 385 62
imp 386 3
all 387
imp 388 3
+ 67 383
= 5 390
imp 391 3
all 392
imp 393 3
imp 394 3
imp 389 395
imp 396 3
imp 55 397
imp 239 398
all 399
all 400
v n12
s 402
+ 403 13
= 404 265
imp 405 3
all 406
imp 407 3
+ 270 402
= 22 409
imp 410 3
all 411
imp 412 3
imp 413 3
imp 408 414
imp 415 3
imp 416 3
imp 401 417
imp 418 3
imp 419 3
imp 31 420
imp 421 3
imp 422 3
all 423
imp 424 3
imp 425 3
all 426
imp 427 3
v n19
* 15 429
s 430
+ 431 13
= 432 62
imp 433 3
all 434
imp 435 3
+ 67 430
= 5 437
imp 438 3
all 439
imp 440 3
imp 441 3
imp 436 442
imp 443 3
imp 55 444
imp 239 445
all 446
all 447
s 34
+ 449 13
= 450 265
imp 451 3
all 452
imp 453 3
+ 270 34
= 22 455
imp 456 3
all 457
imp 458 3
imp 459 3
imp 454 460
imp 461 3
imp 462 3
imp 448 463
imp 464 3
imp 465 3
imp 31 466
imp 467 3
imp 468 3
all 469
imp 470 3
imp 471 3
all 472
imp 473 3
* 15 217
s 475
+ 476 13
= 477 62
imp 478 3
all 479
imp 480 3
+ 67 475
= 5 482
imp 483 3
all 484
imp 485 3
imp 486 3
imp 481 487
imp 488 3
imp 55 489
imp 239 490
all 491
all 492
s 56
+ 494 13
= 495 265
imp 496 3
all 497
imp 498 3
+ 270 56
= 22 500
imp 501 3
all 502
imp 503 3
imp 504 3
imp 499 505
imp 506 3
imp 507 3
imp 493 508
imp 509 3
imp 510 3
imp 31 511
imp 512 3
imp 513 3
all 514
imp 515 3
imp 516 3
all 517
imp 518 3
= 12 1
v n6
= 521 429
imp 520 522
+ 11 13
= 524 12
imp 525 3
all 526
imp 527 3
v n7
s 529
+ 530 13
= 531 12
imp 532 3
all 533
imp 534 3
* 12 13
+ 536 529
= 537 382
imp 538 3
all 539
imp 540 3
imp 541 3
imp 535 542
imp 543 3
imp 528 544
imp 545 3
imp 523 546
imp 547 3
+ 0 5
= 549 402
* 0 5
= 551 1
= 521 1
imp 553 6
imp 554 3
imp 552 555
imp 556 3
imp 557 3
imp 550 558
imp 559 3
+ 8 22
= 561 34
* 8 22
= 563 1
= 22 1
imp 553 565
imp 566 3
imp 564 567
imp 568 3
imp 569 3
imp 562 570
imp 571 3
+ 15 13
= 573 56
* 15 13
= 575 1
= 13 1
imp 553 577
imp 578 3
imp 576 579
imp 580 3
imp 581 3
imp 574 582
imp 583 3
* 156 529
* 0 585
* 82 529
* 8 587
+ 586 588
* 82 156
* 13 590
+ 589 591
* 5 585
* 22 587
+ 593 594
* 15 590
+ 595 596
= 592 597
imp 598 3
imp 584 599
imp 572 600
imp 560 601
imp 548 602
imp 519 603
imp 474 604
imp 428 605
imp 381 606
imp 335 607
imp 290 608
imp 234 609
imp 231 610
imp 228 611
imp 225 612
imp 222 613
imp 219 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
all 624
all 625
all 626
all 627
all 628
all 629
all 630
all 631
all 632
all 633
imp 216 634
imp 634 216
imp 636 3
imp 635 637
imp 638 3
all 639"
noncomputable def certificate : FermatRatEquivPA.Peanis.Proof :=
  fermat_rat_equiv_pa_table% "z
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
= 7 17
imp 233 89
all 234
imp 235 89
imp 200 236
all 237
all 238
s 127
+ 240 1
v n5
s 242
= 241 243
imp 244 89
all 245
imp 246 89
* 240 5
+ 248 112
= 249 242
* 240 1
+ 251 17
= 252 242
imp 253 204
imp 250 254
imp 247 255
all 256
all 257
all 258
all 259
all 260
all 261
s 112
= 169 263
imp 264 89
all 265
imp 266 89
* 263 1
+ 268 17
= 269 127
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
= 7 263
imp 277 89
all 278
imp 279 89
+ 268 5
= 281 127
imp 282 89
all 283
imp 284 89
imp 285 89
imp 280 286
imp 287 89
imp 288 104
imp 276 289
all 290
all 291
all 292
all 293
* 168 112
s 295
= 7 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 5
= 127 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
* 296 1
+ 310 5
= 311 127
imp 312 89
all 313
imp 314 89
imp 315 89
imp 300 316
imp 317 89
imp 309 318
all 319
all 320
all 321
all 322
* 263 127
s 324
= 169 325
imp 326 89
all 327
imp 328 89
* 1 325
+ 330 17
= 242 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 329 336
imp 337 89
= 7 325
imp 339 89
all 340
imp 341 89
+ 330 5
= 242 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 342 348
imp 349 89
imp 350 104
imp 338 351
all 352
all 353
all 354
all 355
all 356
s 51
+ 358 1
* 51 5
s 360
= 359 361
imp 362 89
all 363
imp 364 89
* 1 361
+ 366 51
= 17 367
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
= 169 0
imp 375 89
all 376
imp 377 89
v n6
* 5 379
s 380
+ 381 1
s 168
* 383 112
s 384
= 382 385
imp 386 89
all 387
imp 388 89
* 1 385
+ 390 380
= 127 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 389 396
imp 397 89
imp 309 398
imp 378 399
all 400
all 401
+ 263 1
= 403 361
imp 404 89
all 405
imp 406 89
+ 366 112
= 17 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 415 89
imp 402 416
imp 417 89
imp 418 89
imp 374 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 424 89
all 425
imp 426 89
= 1 51
imp 427 428
all 429
all 430
* 5 242
s 432
+ 433 1
= 434 385
imp 435 89
all 436
imp 437 89
+ 390 432
= 127 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 438 444
imp 445 89
imp 309 446
imp 378 447
all 448
all 449
imp 374 89
imp 450 451
imp 452 89
imp 453 89
imp 374 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
all 462
= 216 6
imp 464 89
all 465
imp 466 89
all 467
= 281 17
imp 469 89
all 470
imp 471 89
imp 472 89
imp 280 473
imp 474 89
imp 475 89
all 476
imp 477 89
all 478
all 479
imp 318 309
all 481
all 482
all 483
all 484
imp 309 89
all 486
imp 487 89
all 488
all 489
all 490
s 379
= 169 492
imp 493 89
all 494
imp 495 89
v n7
* 5 497
s 498
+ 499 1
= 500 385
imp 501 89
all 502
imp 503 89
+ 390 498
= 127 505
imp 506 89
all 507
imp 508 89
imp 509 89
imp 504 510
imp 511 89
imp 309 512
imp 496 513
all 514
all 515
s 240
* 517 5
s 518
= 403 519
imp 520 89
all 521
imp 522 89
* 1 519
+ 524 112
= 17 525
imp 526 89
all 527
imp 528 89
imp 529 89
imp 523 530
imp 531 89
imp 532 89
imp 516 533
imp 534 89
imp 535 89
imp 374 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 541 89
all 542
imp 543 89
= 169 497
imp 545 89
all 546
imp 547 89
v n8
* 5 549
s 550
+ 551 1
= 552 385
imp 553 89
all 554
imp 555 89
+ 390 550
= 127 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 556 562
imp 563 89
imp 309 564
imp 548 565
all 566
all 567
* 243 5
s 569
= 403 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 112
= 17 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
imp 583 89
imp 568 584
imp 585 89
imp 586 89
imp 374 587
imp 588 89
imp 589 89
all 590
imp 591 89
imp 592 89
all 593
imp 594 89
* 1 112
= 5 596
imp 597 89
imp 595 598
imp 599 89
imp 600 89
all 601
imp 602 89
imp 544 603
all 604
all 605
all 606
* 112 1
= 608 17
imp 609 89
all 610
imp 611 89
= 608 69
imp 613 89
all 614
imp 615 89
imp 612 616
all 617
all 618
all 619
imp 173 108
all 621
all 622
= 25 69
imp 624 89
all 625
imp 626 89
imp 224 627
all 628
all 629
= 8 112
imp 631 89
all 632
imp 633 89
= 59 17
imp 635 89
all 636
imp 637 89
imp 634 638
imp 224 639
all 640
imp 121 89
imp 641 642
imp 643 89
imp 644 89
imp 224 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
all 651
imp 224 197
all 653
* 5 5
* 5 655
s 656
= 58 657
imp 658 89
all 659
imp 660 89
imp 224 661
all 662
* 112 17
* 664 59
* 148 70
= 665 666
all 667
all 668
all 669
all 670
= 216 127
imp 672 89
all 673
imp 674 89
= 8 127
imp 676 89
all 677
imp 678 89
= 59 242
imp 680 89
all 681
imp 682 89
imp 679 683
imp 224 684
all 685
= 25 112
imp 687 89
all 688
imp 689 89
* 168 242
s 691
* 692 5
* 263 242
s 694
* 695 1
s 696
= 693 697
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 236 704
imp 690 705
imp 686 706
imp 675 707
all 708
all 709
all 710
all 711
s 70
* 5 713
+ 714 1
* 17 715
s 716
s 69
* 718 713
= 717 719
all 720
all 721
all 722
= 59 112
imp 724 89
all 725
imp 726 89
imp 204 727
imp 224 728
all 729
= 7 112
imp 731 89
all 732
imp 733 89
* 6 127
s 735
* 736 1
* 325 17
s 738
= 737 739
imp 740 89
all 741
imp 742 89
imp 734 743
all 744
imp 745 89
all 746
imp 747 89
imp 730 748
imp 220 749
all 750
all 751
s 268
+ 664 5
* 753 754
+ 17 755
* 1 754
+ 757 17
* 758 263
+ 759 5
= 756 760
all 761
all 762
all 763
all 764
* 325 1
= 766 5
imp 767 89
all 768
imp 769 89
+ 242 5
= 771 331
imp 772 89
all 773
imp 774 89
imp 775 89
imp 329 776
imp 777 89
imp 770 778
imp 338 779
all 780
all 781
all 782
all 783
all 784
= 216 112
imp 786 89
all 787
imp 788 89
= 59 127
imp 790 89
all 791
imp 792 89
imp 634 793
imp 224 794
all 795
= 5 331
imp 797 89
all 798
imp 799 89
imp 800 89
imp 329 801
imp 802 89
= 169 242
imp 804 89
all 805
imp 806 89
* 168 379
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 497 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
= 112 815
imp 823 89
all 824
imp 825 89
imp 826 89
imp 813 827
imp 828 89
imp 822 829
imp 807 830
all 831
all 832
imp 833 89
imp 803 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 634 839
imp 796 840
imp 789 841
all 842
all 843
all 844
all 845
imp 309 679
all 847
all 848
all 849
all 850
= 128 5
imp 852 89
all 853
imp 854 89
* 168 127
s 856
= 7 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 5
= 112 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 822 870
imp 807 871
all 872
all 873
imp 874 89
all 875
imp 876 89
imp 855 877
imp 641 878
imp 224 879
all 880
all 881
all 882
all 883
s 248
= 403 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 112
= 17 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
= 169 379
imp 899 89
all 900
imp 901 89
* 168 497
s 903
= 7 904
imp 905 89
all 906
imp 907 89
* 1 904
+ 909 5
= 549 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
imp 917 309
imp 902 918
all 919
all 920
imp 921 89
imp 898 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
all 930
all 931
all 932
all 933
* 168 549
s 935
= 7 936
imp 937 89
all 938
imp 939 89
v n9
* 1 936
+ 942 5
= 941 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 940 948
imp 949 89
imp 950 822
imp 807 951
all 952
all 953
= 169 112
imp 955 89
all 956
imp 957 89
= 242 863
imp 959 89
all 960
imp 961 89
imp 962 89
imp 861 963
imp 964 89
imp 965 822
imp 958 966
imp 954 967
all 968
all 969
all 970
all 971
all 972
all 973
all 974
imp 902 513
all 976
all 977
imp 898 89
imp 978 979
imp 980 89
imp 981 89
imp 374 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
* 112 242
s 991
+ 992 1
= 993 519
imp 994 89
all 995
imp 996 89
+ 524 991
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 516 1006
imp 1007 89
imp 1008 89
imp 374 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 990 1017
all 1018
all 1019
all 1020
* 5 941
s 1022
+ 1023 1
= 1024 385
imp 1025 89
all 1026
imp 1027 89
+ 390 1022
= 127 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 309 1036
imp 548 1037
all 1038
all 1039
= 241 570
imp 1041 89
all 1042
imp 1043 89
+ 575 127
= 17 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 1052 89
imp 1040 1053
imp 1054 89
imp 1055 89
imp 374 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
* 941 549
* 5 1065
s 1066
+ 1067 1
= 1068 385
imp 1069 89
all 1070
imp 1071 89
+ 390 1066
= 127 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 309 1080
imp 548 1081
all 1082
all 1083
* 127 112
s 1085
+ 1086 1
= 1087 570
imp 1088 89
all 1089
imp 1090 89
+ 575 1085
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1084 1100
imp 1101 89
imp 1102 89
imp 374 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 595 1111
imp 1064 1112
all 1113
all 1114
all 1115
all 1116
all 1117
= 18 112
= 69 0
= 127 0
= 5 0
imp 1121 1122
imp 1123 89
imp 1120 1124
imp 1125 89
imp 1126 89
imp 1119 1127
imp 1128 89
= 77 608
* 70 59
= 1131 0
= 59 0
imp 1121 1133
imp 1134 89
imp 1132 1135
imp 1136 89
imp 1137 89
imp 1130 1138
imp 1139 89
imp 1129 1140
all 1141
all 1142
all 1143
all 1144
all 1145
v n12
= 1147 0
imp 1148 89
v n11
= 1150 0
imp 1151 89
v n10
= 1153 0
imp 1154 89
v n18
= 169 1156
imp 1157 89
all 1158
imp 1159 89
v n17
* 5 1161
s 1162
+ 1163 1
= 1164 385
imp 1165 89
all 1166
imp 1167 89
+ 390 1162
= 127 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1168 1174
imp 1175 89
imp 309 1176
imp 1160 1177
all 1178
all 1179
s 1147
+ 1181 1
v n16
s 1183
* 1184 5
s 1185
= 1182 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 1147
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1180 1200
imp 1201 89
imp 1202 89
imp 374 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
* 5 1183
s 1212
+ 1213 1
= 1214 385
imp 1215 89
all 1216
imp 1217 89
+ 390 1212
= 127 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 309 1226
imp 1160 1227
all 1228
all 1229
s 1150
+ 1231 1
= 1232 1186
imp 1233 89
all 1234
imp 1235 89
+ 1191 1150
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 1244 89
imp 1230 1245
imp 1246 89
imp 1247 89
imp 374 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
v n15
* 5 1257
s 1258
+ 1259 1
= 1260 385
imp 1261 89
all 1262
imp 1263 89
+ 390 1258
= 127 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
imp 309 1272
imp 1160 1273
all 1274
all 1275
s 1153
+ 1277 1
= 1278 1186
imp 1279 89
all 1280
imp 1281 89
+ 1191 1153
= 17 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1276 1291
imp 1292 89
imp 1293 89
imp 374 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 358 0
v n13
= 379 1304
imp 1303 1305
= 216 358
imp 1307 89
all 1308
imp 1309 89
s 497
+ 1311 1
= 1312 358
imp 1313 89
all 1314
imp 1315 89
* 358 1
+ 1317 497
v n14
= 1318 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1316 1324
imp 1325 89
imp 1310 1326
imp 1327 89
imp 1306 1328
imp 1329 89
+ 242 127
= 1331 941
* 242 127
= 1333 0
= 379 0
imp 1335 1121
imp 1336 89
imp 1334 1337
imp 1338 89
imp 1339 89
imp 1332 1340
imp 1341 89
+ 112 17
= 1343 549
= 664 0
= 17 0
imp 1335 1346
imp 1347 89
imp 1345 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
= 8 497
imp 1335 191
imp 1355 89
imp 1133 1356
imp 1357 89
imp 1358 89
imp 1354 1359
imp 1360 89
+ 242 112
+ 1362 1
+ 133 5
= 1363 1364
imp 1365 89
imp 1361 1366
imp 1353 1367
imp 1342 1368
imp 1330 1369
imp 1302 1370
imp 1256 1371
imp 1211 1372
imp 1155 1373
imp 1152 1374
imp 1149 1375
all 1376
all 1377
all 1378
all 1379
all 1380
all 1381
all 1382
all 1383
all 1384
all 1385
all 1386
all 1387
all 1388
= 1156 0
imp 1390 89
= 1161 0
imp 1392 89
= 1183 0
imp 1394 89
= 1257 0
imp 1396 89
= 1319 0
imp 1398 89
= 1304 0
imp 1400 89
v n24
= 169 1402
imp 1403 89
all 1404
imp 1405 89
v n23
* 5 1407
s 1408
+ 1409 1
= 1410 385
imp 1411 89
all 1412
imp 1413 89
+ 390 1408
= 127 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1414 1420
imp 1421 89
imp 309 1422
imp 1406 1423
all 1424
all 1425
s 1257
+ 1427 1
v n22
s 1429
* 1430 5
s 1431
= 1428 1432
imp 1433 89
all 1434
imp 1435 89
* 1 1432
+ 1437 1257
= 17 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1436 1443
imp 1444 89
imp 1445 89
imp 1426 1446
imp 1447 89
imp 1448 89
imp 374 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
* 5 1429
s 1458
+ 1459 1
= 1460 385
imp 1461 89
all 1462
imp 1463 89
+ 390 1458
= 127 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1464 1470
imp 1471 89
imp 309 1472
imp 1406 1473
all 1474
all 1475
s 1319
+ 1477 1
= 1478 1432
imp 1479 89
all 1480
imp 1481 89
+ 1437 1319
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1482 1488
imp 1489 89
imp 1490 89
imp 1476 1491
imp 1492 89
imp 1493 89
imp 374 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
v n21
* 5 1503
s 1504
+ 1505 1
= 1506 385
imp 1507 89
all 1508
imp 1509 89
+ 390 1504
= 127 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1510 1516
imp 1517 89
imp 309 1518
imp 1406 1519
all 1520
all 1521
s 1304
+ 1523 1
= 1524 1432
imp 1525 89
all 1526
imp 1527 89
+ 1437 1304
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1528 1534
imp 1535 89
imp 1536 89
imp 1522 1537
imp 1538 89
imp 1539 89
imp 374 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
v n20
* 5 1549
s 1550
+ 1551 1
= 1552 385
imp 1553 89
all 1554
imp 1555 89
+ 390 1550
= 127 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 309 1564
imp 1406 1565
all 1566
all 1567
= 1182 1432
imp 1569 89
all 1570
imp 1571 89
+ 1437 1147
= 17 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1572 1578
imp 1579 89
imp 1580 89
imp 1568 1581
imp 1582 89
imp 1583 89
imp 374 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
v n19
* 5 1593
s 1594
+ 1595 1
= 1596 385
imp 1597 89
all 1598
imp 1599 89
+ 390 1594
= 127 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
imp 309 1608
imp 1406 1609
all 1610
all 1611
= 1232 1432
imp 1613 89
all 1614
imp 1615 89
+ 1437 1150
= 17 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1616 1622
imp 1623 89
imp 1624 89
imp 1612 1625
imp 1626 89
imp 1627 89
imp 374 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
* 5 1156
s 1637
+ 1638 1
= 1639 385
imp 1640 89
all 1641
imp 1642 89
+ 390 1637
= 127 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1643 1649
imp 1650 89
imp 309 1651
imp 1406 1652
all 1653
all 1654
= 1278 1432
imp 1656 89
all 1657
imp 1658 89
+ 1437 1153
= 17 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
imp 1667 89
imp 1655 1668
imp 1669 89
imp 1670 89
imp 374 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
= 379 1593
imp 1303 1680
= 1318 1549
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1316 1686
imp 1687 89
imp 1310 1688
imp 1689 89
imp 1681 1690
imp 1691 89
= 1331 1147
imp 1693 1340
imp 1694 89
= 1343 1150
imp 1696 1351
imp 1697 89
= 8 1153
imp 1699 1359
imp 1700 89
* 549 497
* 242 1702
* 941 497
* 112 1704
+ 1703 1705
* 1 1065
+ 1706 1707
* 127 1702
* 17 1704
+ 1709 1710
+ 1711 1066
= 1708 1712
imp 1713 89
imp 1701 1714
imp 1698 1715
imp 1695 1716
imp 1692 1717
imp 1679 1718
imp 1636 1719
imp 1592 1720
imp 1548 1721
imp 1502 1722
imp 1457 1723
imp 1401 1724
imp 1399 1725
imp 1397 1726
imp 1395 1727
imp 1393 1728
imp 1391 1729
all 1730
all 1731
all 1732
all 1733
all 1734
all 1735
all 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1743
all 1744
all 1745
all 1746
all 1747
all 1748
imp 1389 1749
all 1750
= 18 1
= 17 1
imp 1122 89
imp 1753 1754
imp 1755 89
imp 1756 89
imp 1346 187
imp 1758 89
imp 1757 1759
imp 1120 1760
imp 1752 1761
all 1762
all 1763
all 1764
imp 990 224
all 1766
all 1767
imp 224 1768
all 1769
= 242 0
imp 1771 89
imp 1121 89
= 112 0
imp 1774 89
= 169 1150
imp 1776 89
all 1777
imp 1778 89
* 5 1153
s 1780
+ 1781 1
= 1782 385
imp 1783 89
all 1784
imp 1785 89
+ 390 1780
= 127 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 309 1794
imp 1779 1795
all 1796
all 1797
+ 243 1
s 941
* 1800 5
s 1801
= 1799 1802
imp 1803 89
all 1804
imp 1805 89
* 1 1802
+ 1807 242
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1806 1813
imp 1814 89
imp 1815 89
imp 1798 1816
imp 1817 89
imp 1818 89
imp 374 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1779 1037
all 1828
all 1829
= 241 1802
imp 1831 89
all 1832
imp 1833 89
+ 1807 127
= 17 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
imp 1842 89
imp 1830 1843
imp 1844 89
imp 1845 89
imp 374 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1779 565
all 1855
all 1856
= 403 1802
imp 1858 89
all 1859
imp 1860 89
+ 1807 112
= 17 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1861 1867
imp 1868 89
imp 1869 89
imp 1857 1870
imp 1871 89
imp 1872 89
imp 374 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1752 89
imp 1881 1882
imp 1854 1883
imp 1827 1884
imp 1775 1885
imp 1773 1886
imp 1772 1887
all 1888
all 1889
all 1890
all 1891
all 1892
all 1893
imp 1894 1389
all 1895
+ 69 1
= 1897 112
imp 1898 89
imp 734 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 224 1907
all 1908
all 1909
= 1 112
imp 1346 1911
+ 608 5
= 1913 127
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 734 1918
imp 1919 89
imp 789 1920
imp 1921 89
imp 1912 1922
imp 1923 89
imp 1901 1924
all 1925
all 1926
all 1927
all 1928
= 1 17
imp 1122 1930
+ 70 5
= 1932 112
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 236 1937
imp 1938 89
imp 220 1939
imp 1940 89
imp 1931 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
all 1946
all 1947
* 5 51
s 1949
+ 1950 1
= 1951 385
imp 1952 89
all 1953
imp 1954 89
+ 390 1949
= 127 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1955 1961
imp 1962 89
imp 309 1963
imp 807 1964
all 1965
all 1966
* 263 5
s 1968
= 359 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 51
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
imp 1982 89
imp 1967 1983
imp 1984 89
imp 1985 89
imp 374 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
all 1994
imp 1749 1894
all 1996
imp 1894 1749
hyp
spec 1750 1 1999
spec 1895 1 1999
mp 1894 2001 1999
mp 1389 2000 2002
intro 2003
mp 1998 1999 2004
spec 1996 1 1999
mp 1749 2006 1999
intro 2007
mp 1996 2005 2008
intro 2009
gen 2010
intro 2011
= 1 497
imp 1303 2013
= 7 358
imp 2015 89
all 2016
imp 2017 89
+ 1317 5
= 2019 549
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2018 2024
imp 2025 89
imp 1310 2026
imp 2027 89
imp 2014 2028
imp 2029 89
imp 2030 89
all 2031
= 1 549
imp 1122 2033
= 1932 941
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 236 2039
imp 2040 89
imp 220 2041
imp 2042 89
imp 2034 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
spec 1947 379 1999
spec 2048 358 2049
* 51 51
* 112 2051
* 17 2051
+ 2052 2053
* 0 2051
+ 2054 2055
+ 2055 2055
* 5 2051
+ 2057 2058
= 2056 2059
+ 5 0
= 2061 5
* 5 0
= 2063 0
= 0 0
imp 191 2065
imp 2066 89
imp 2064 2067
imp 2068 89
imp 2069 89
imp 2062 2070
imp 2071 89
+ 17 0
= 2073 17
* 17 0
= 2075 0
imp 2076 2067
imp 2077 89
imp 2078 89
imp 2074 2079
imp 2080 89
+ 112 0
= 2082 112
* 112 0
= 2084 0
imp 2085 2067
imp 2086 89
imp 2087 89
imp 2083 2088
imp 2089 89
= 169 1147
imp 2091 89
all 2092
imp 2093 89
imp 2094 1964
all 2095
all 2096
* 1277 5
s 2098
= 359 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 51
= 17 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 89
imp 2097 2113
imp 2114 89
imp 2115 89
imp 374 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2094 1037
all 2125
all 2126
= 241 2099
imp 2128 89
all 2129
imp 2130 89
+ 2104 127
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 2139 89
imp 2127 2140
imp 2141 89
imp 2142 89
imp 374 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2094 1795
all 2152
all 2153
= 1799 2099
imp 2155 89
all 2156
imp 2157 89
+ 2104 242
= 17 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 2166 89
imp 2154 2167
imp 2168 89
imp 2169 89
imp 374 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
* 5 1150
s 2179
+ 2180 1
= 2181 385
imp 2182 89
all 2183
imp 2184 89
+ 390 2179
= 127 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
imp 309 2193
imp 2094 2194
all 2195
all 2196
+ 492 1
= 2198 2099
imp 2199 89
all 2200
imp 2201 89
+ 2104 379
= 17 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2202 2208
imp 2209 89
imp 2210 89
imp 2197 2211
imp 2212 89
imp 2213 89
imp 374 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
= 51 0
imp 2223 89
imp 1335 89
= 497 0
imp 2226 89
= 169 1304
imp 2228 89
all 2229
imp 2230 89
* 5 1147
s 2232
+ 2233 1
= 2234 385
imp 2235 89
all 2236
imp 2237 89
+ 390 2232
= 127 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2238 2244
imp 2245 89
imp 309 2246
imp 2231 2247
all 2248
all 2249
* 1231 5
s 2251
= 1312 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 497
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 89
imp 2250 2266
imp 2267 89
imp 2268 89
imp 374 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2231 2194
all 2278
all 2279
= 2198 2252
imp 2281 89
all 2282
imp 2283 89
+ 2257 379
= 17 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2284 2290
imp 2291 89
imp 2292 89
imp 2280 2293
imp 2294 89
imp 2295 89
imp 374 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2231 1795
all 2305
all 2306
= 1799 2252
imp 2308 89
all 2309
imp 2310 89
+ 2257 242
= 17 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
imp 2319 89
imp 2307 2320
imp 2321 89
imp 2322 89
imp 374 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2231 1964
all 2332
all 2333
= 359 2252
imp 2335 89
all 2336
imp 2337 89
+ 2257 51
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2338 2344
imp 2345 89
imp 2346 89
imp 2334 2347
imp 2348 89
imp 2349 89
imp 374 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
= 5 549
imp 1303 2359
= 169 358
imp 2361 89
all 2362
imp 2363 89
+ 1317 17
= 2365 941
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2364 2370
imp 2371 89
imp 1310 2372
imp 2373 89
imp 2360 2374
imp 2375 89
+ 127 0
= 2377 127
* 127 0
= 2379 0
imp 1122 2065
imp 2381 89
imp 2380 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
imp 2085 2382
imp 2388 89
imp 2389 89
imp 2083 2390
imp 2391 89
= 25 17
= 70 0
imp 1122 191
imp 2395 89
imp 2394 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
* 127 2051
+ 2402 2052
* 1 2051
+ 2403 2404
+ 2057 2053
= 2405 2406
imp 2407 89
imp 2401 2408
imp 2392 2409
imp 2387 2410
imp 2376 2411
imp 2358 2412
imp 2358 2413
imp 2358 2414
imp 2331 2415
imp 2304 2416
imp 2277 2417
imp 2224 2418
imp 2224 2419
imp 2224 2420
imp 1772 2421
imp 2225 2422
imp 2227 2423
= 549 0
imp 2425 89
= 169 1319
imp 2427 89
all 2428
imp 2429 89
* 5 1304
s 2431
+ 2432 1
= 2433 385
imp 2434 89
all 2435
imp 2436 89
+ 390 2431
= 127 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
imp 309 2445
imp 2430 2446
all 2447
all 2448
s 549
+ 2450 1
* 1181 5
s 2452
= 2451 2453
imp 2454 89
all 2455
imp 2456 89
* 1 2453
+ 2458 549
= 17 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
imp 2466 89
imp 2449 2467
imp 2468 89
imp 2469 89
imp 374 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2430 2247
all 2479
all 2480
= 1312 2453
imp 2482 89
all 2483
imp 2484 89
+ 2458 497
= 17 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 2493 89
imp 2481 2494
imp 2495 89
imp 2496 89
imp 374 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2430 2194
all 2506
all 2507
= 2198 2453
imp 2509 89
all 2510
imp 2511 89
+ 2458 379
= 17 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2512 2518
imp 2519 89
imp 2520 89
imp 2508 2521
imp 2522 89
imp 2523 89
imp 374 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2430 1964
all 2533
all 2534
= 359 2453
imp 2536 89
all 2537
imp 2538 89
+ 2458 51
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2539 2545
imp 2546 89
imp 2547 89
imp 2535 2548
imp 2549 89
imp 2550 89
imp 374 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
= 17 941
imp 1303 2560
= 403 358
imp 2562 89
all 2563
imp 2564 89
+ 1317 112
= 2566 1153
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 1310 2573
imp 2574 89
imp 2561 2575
imp 2576 89
+ 242 0
= 2578 242
* 242 0
= 2580 0
imp 1346 2065
imp 2582 89
imp 2581 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
imp 2380 2583
imp 2589 89
imp 2590 89
imp 2378 2591
imp 2592 89
imp 1346 191
imp 2594 89
imp 1133 2595
imp 2596 89
imp 2597 89
imp 631 2598
imp 2599 89
* 242 2051
+ 2601 2402
+ 2602 2404
= 2603 2059
imp 2604 89
imp 2600 2605
imp 2593 2606
imp 2588 2607
imp 2577 2608
imp 2559 2609
imp 2559 2610
imp 2559 2611
imp 2532 2612
imp 2505 2613
imp 2478 2614
imp 2224 2615
imp 2224 2616
imp 2224 2617
imp 2225 2618
imp 2227 2619
imp 2426 2620
all 2621
= 941 0
imp 2623 89
= 169 1257
imp 2625 89
all 2626
imp 2627 89
* 5 1319
s 2629
+ 2630 1
= 2631 385
imp 2632 89
all 2633
imp 2634 89
+ 390 2629
= 127 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2635 2641
imp 2642 89
imp 309 2643
imp 2628 2644
all 2645
all 2646
+ 1800 1
* 1523 5
s 2649
= 2648 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 941
= 17 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
imp 2663 89
imp 2647 2664
imp 2665 89
imp 2666 89
imp 374 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2628 2446
all 2676
all 2677
= 2451 2650
imp 2679 89
all 2680
imp 2681 89
+ 2655 549
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2682 2688
imp 2689 89
imp 2690 89
imp 2678 2691
imp 2692 89
imp 2693 89
imp 374 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2628 2247
all 2703
all 2704
= 1312 2650
imp 2706 89
all 2707
imp 2708 89
+ 2655 497
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2709 2715
imp 2716 89
imp 2717 89
imp 2705 2718
imp 2719 89
imp 2720 89
imp 374 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2628 1964
all 2730
all 2731
= 359 2650
imp 2733 89
all 2734
imp 2735 89
+ 2655 51
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2736 2742
imp 2743 89
imp 2744 89
imp 2732 2745
imp 2746 89
imp 2747 89
imp 374 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
= 112 1153
imp 1303 2757
= 241 358
imp 2759 89
all 2760
imp 2761 89
+ 1317 127
= 2763 1150
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
imp 1310 2770
imp 2771 89
imp 2758 2772
imp 2773 89
+ 379 0
= 2775 379
* 379 0
= 2777 0
imp 1774 2065
imp 2779 89
imp 2778 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
+ 242 17
= 2786 242
* 242 17
= 2788 0
imp 1774 1346
imp 2790 89
imp 2789 2791
imp 2792 89
imp 2793 89
imp 2787 2794
imp 2795 89
imp 1774 191
imp 2797 89
imp 1133 2798
imp 2799 89
imp 2800 89
imp 676 2801
imp 2802 89
* 379 2051
+ 2804 2601
+ 2805 2404
+ 2055 2053
+ 2807 2058
= 2806 2808
imp 2809 89
imp 2803 2810
imp 2796 2811
imp 2785 2812
imp 2774 2813
imp 2756 2814
imp 2756 2815
imp 2756 2816
imp 2729 2817
imp 2702 2818
imp 2675 2819
imp 2224 2820
imp 2224 2821
imp 2224 2822
imp 2227 2823
imp 2426 2824
imp 2624 2825
all 2826
all 2827
= 169 1183
imp 2829 89
all 2830
imp 2831 89
imp 2832 1273
all 2833
all 2834
* 1477 5
s 2836
= 1278 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 1153
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2850 89
imp 2835 2851
imp 2852 89
imp 2853 89
imp 374 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2832 2644
all 2863
all 2864
= 2648 2837
imp 2866 89
all 2867
imp 2868 89
+ 2842 941
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2869 2875
imp 2876 89
imp 2877 89
imp 2865 2878
imp 2879 89
imp 2880 89
imp 374 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2832 2446
all 2890
all 2891
= 2451 2837
imp 2893 89
all 2894
imp 2895 89
+ 2842 549
= 17 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2896 2902
imp 2903 89
imp 2904 89
imp 2892 2905
imp 2906 89
imp 2907 89
imp 374 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2832 1964
all 2917
all 2918
= 359 2837
imp 2920 89
all 2921
imp 2922 89
+ 2842 51
= 17 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
imp 2931 89
imp 2919 2932
imp 2933 89
imp 2934 89
imp 374 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
= 127 1150
imp 1303 2944
= 1799 358
imp 2946 89
all 2947
imp 2948 89
+ 1317 242
= 2950 1147
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 1310 2957
imp 2958 89
imp 2945 2959
imp 2960 89
+ 497 0
= 2962 497
* 497 0
= 2964 0
imp 1121 2065
imp 2966 89
imp 2965 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
= 1343 379
imp 1121 1346
imp 2974 89
imp 1345 2975
imp 2976 89
imp 2977 89
imp 2973 2978
imp 2979 89
= 8 242
imp 1121 191
imp 2982 89
imp 1133 2983
imp 2984 89
imp 2985 89
imp 2981 2986
imp 2987 89
* 497 2051
+ 2989 2052
+ 2990 2404
= 2991 2808
imp 2992 89
imp 2988 2993
imp 2980 2994
imp 2972 2995
imp 2961 2996
imp 2943 2997
imp 2943 2998
imp 2943 2999
imp 2916 3000
imp 2889 3001
imp 2862 3002
imp 2224 3003
imp 2224 3004
imp 2224 3005
imp 2426 3006
imp 2624 3007
imp 1155 3008
all 3009
all 3010
all 3011
= 169 1161
imp 3013 89
all 3014
imp 3015 89
imp 3016 1227
all 3017
all 3018
* 1427 5
s 3020
= 1232 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 1150
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
imp 3019 3035
imp 3036 89
imp 3037 89
imp 374 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3016 1273
all 3047
all 3048
= 1278 3021
imp 3050 89
all 3051
imp 3052 89
+ 3026 1153
= 17 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3053 3059
imp 3060 89
imp 3061 89
imp 3049 3062
imp 3063 89
imp 3064 89
imp 374 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3016 2644
all 3074
all 3075
= 2648 3021
imp 3077 89
all 3078
imp 3079 89
+ 3026 941
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
imp 3088 89
imp 3076 3089
imp 3090 89
imp 3091 89
imp 374 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3016 1964
all 3101
all 3102
= 359 3021
imp 3104 89
all 3105
imp 3106 89
+ 3026 51
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 3115 89
imp 3103 3116
imp 3117 89
imp 3118 89
imp 374 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
= 242 1147
imp 1303 3128
= 2198 358
imp 3130 89
all 3131
imp 3132 89
+ 1317 379
= 3134 1304
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3133 3139
imp 3140 89
imp 1310 3141
imp 3142 89
imp 3129 3143
imp 3144 89
+ 549 127
= 3146 549
* 549 127
= 3148 0
imp 1771 1121
imp 3150 89
imp 3149 3151
imp 3152 89
imp 3153 89
imp 3147 3154
imp 3155 89
= 1343 497
imp 1771 1346
imp 3158 89
imp 1345 3159
imp 3160 89
imp 3161 89
imp 3157 3162
imp 3163 89
= 8 379
imp 1771 191
imp 3166 89
imp 1133 3167
imp 3168 89
imp 3169 89
imp 3165 3170
imp 3171 89
* 549 2051
+ 3173 2052
+ 3174 2404
+ 2402 2053
+ 3176 2058
= 3175 3177
imp 3178 89
imp 3172 3179
imp 3164 3180
imp 3156 3181
imp 3145 3182
imp 3127 3183
imp 3127 3184
imp 3127 3185
imp 3100 3186
imp 3073 3187
imp 3046 3188
imp 2224 3189
imp 2224 3190
imp 2224 3191
imp 2624 3192
imp 1155 3193
imp 1152 3194
all 3195
all 3196
all 3197
all 3198
imp 1160 1964
all 3200
all 3201
= 359 1186
imp 3203 89
all 3204
imp 3205 89
+ 1191 51
= 17 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
imp 3214 89
imp 3202 3215
imp 3216 89
imp 3217 89
imp 374 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
+ 2601 2052
+ 3227 2404
= 3228 3177
imp 3229 89
imp 1361 3230
imp 1353 3231
imp 1342 3232
imp 1330 3233
imp 3226 3234
imp 3226 3235
imp 3226 3236
imp 1302 3237
imp 1256 3238
imp 1211 3239
imp 2224 3240
imp 2224 3241
imp 2224 3242
imp 1155 3243
imp 1152 3244
imp 1149 3245
all 3246
all 3247
all 3248
all 3249
all 3250
= 169 1593
imp 3252 89
all 3253
imp 3254 89
imp 3255 1652
all 3256
all 3257
s 1161
* 3259 5
s 3260
= 1524 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 1304
= 17 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 89
imp 3258 3275
imp 3276 89
imp 3277 89
imp 374 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3255 1177
all 3287
all 3288
= 1182 3261
imp 3290 89
all 3291
imp 3292 89
+ 3266 1147
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 89
imp 3289 3302
imp 3303 89
imp 3304 89
imp 374 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3255 1227
all 3314
all 3315
= 1232 3261
imp 3317 89
all 3318
imp 3319 89
+ 3266 1150
= 17 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3320 3326
imp 3327 89
imp 3328 89
imp 3316 3329
imp 3330 89
imp 3331 89
imp 374 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3255 1964
all 3341
all 3342
= 359 3261
imp 3344 89
all 3345
imp 3346 89
+ 3266 51
= 17 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3347 3353
imp 3354 89
imp 3355 89
imp 3343 3356
imp 3357 89
imp 3358 89
imp 374 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
= 379 1319
imp 1303 3368
= 1318 1257
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 1316 3374
imp 3375 89
imp 1310 3376
imp 3377 89
imp 3369 3378
imp 3379 89
= 1331 1153
imp 3381 1340
imp 3382 89
= 1343 941
imp 3384 1351
imp 3385 89
= 8 549
imp 3387 1359
imp 3388 89
imp 3389 3230
imp 3386 3390
imp 3383 3391
imp 3380 3392
imp 3367 3393
imp 3367 3394
imp 3367 3395
imp 3340 3396
imp 3313 3397
imp 3286 3398
imp 2224 3399
imp 2224 3400
imp 2224 3401
imp 1152 3402
imp 1149 3403
imp 1401 3404
all 3405
all 3406
all 3407
all 3408
all 3409
all 3410
= 169 1549
imp 3412 89
all 3413
imp 3414 89
imp 3415 1609
all 3416
all 3417
s 1156
* 3419 5
s 3420
= 1478 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 1319
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
imp 3434 89
imp 3418 3435
imp 3436 89
imp 3437 89
imp 374 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3415 1652
all 3447
all 3448
= 1524 3421
imp 3450 89
all 3451
imp 3452 89
+ 3426 1304
= 17 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3453 3459
imp 3460 89
imp 3461 89
imp 3449 3462
imp 3463 89
imp 3464 89
imp 374 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3415 1177
all 3474
all 3475
= 1182 3421
imp 3477 89
all 3478
imp 3479 89
+ 3426 1147
= 17 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
imp 3488 89
imp 3476 3489
imp 3490 89
imp 3491 89
imp 374 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3415 1964
all 3501
all 3502
= 359 3421
imp 3504 89
all 3505
imp 3506 89
+ 3426 51
= 17 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3507 3513
imp 3514 89
imp 3515 89
imp 3503 3516
imp 3517 89
imp 3518 89
imp 374 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
= 1278 3421
imp 3528 89
all 3529
imp 3530 89
+ 3426 1153
= 17 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3531 3537
imp 3538 89
imp 3539 89
imp 3503 3540
imp 3541 89
imp 3542 89
imp 374 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
= 379 1257
imp 1303 3552
= 1318 1183
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 1316 3558
imp 3559 89
imp 1310 3560
imp 3561 89
imp 3553 3562
imp 3563 89
= 1331 1150
imp 3565 1340
imp 3566 89
= 1343 1153
imp 3568 1351
imp 3569 89
= 8 941
imp 3571 1359
imp 3572 89
* 51 497
* 242 3574
* 112 3574
+ 3575 3576
+ 3577 2404
* 127 3574
* 17 3574
+ 3579 3580
+ 3581 2058
= 3578 3582
imp 3583 89
imp 3573 3584
imp 3570 3585
imp 3567 3586
imp 3564 3587
imp 3551 3588
imp 3527 3589
imp 3527 3590
imp 3500 3591
imp 3473 3592
imp 3446 3593
imp 2224 3594
imp 2224 3595
imp 2224 3596
imp 1149 3597
imp 1401 3598
imp 1399 3599
all 3600
all 3601
all 3602
all 3603
all 3604
all 3605
all 3606
= 169 1503
imp 3608 89
all 3609
imp 3610 89
imp 3611 1565
all 3612
all 3613
s 1593
* 3615 5
s 3616
= 1428 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 1257
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
imp 3630 89
imp 3614 3631
imp 3632 89
imp 3633 89
imp 374 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3611 1609
all 3643
all 3644
= 1478 3617
imp 3646 89
all 3647
imp 3648 89
+ 3622 1319
= 17 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 89
imp 3645 3658
imp 3659 89
imp 3660 89
imp 374 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3611 1652
all 3670
all 3671
= 1524 3617
imp 3673 89
all 3674
imp 3675 89
+ 3622 1304
= 17 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3676 3682
imp 3683 89
imp 3684 89
imp 3672 3685
imp 3686 89
imp 3687 89
imp 374 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3611 1964
all 3697
all 3698
= 359 3617
imp 3700 89
all 3701
imp 3702 89
+ 3622 51
= 17 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3703 3709
imp 3710 89
imp 3711 89
imp 3699 3712
imp 3713 89
imp 3714 89
imp 374 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
= 1232 3617
imp 3724 89
all 3725
imp 3726 89
+ 3622 1150
= 17 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
imp 3735 89
imp 3699 3736
imp 3737 89
imp 3738 89
imp 374 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
= 1278 3617
imp 3748 89
all 3749
imp 3750 89
+ 3622 1153
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 3699 3760
imp 3761 89
imp 3762 89
imp 374 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
= 379 1183
imp 1303 3772
= 1318 1161
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 1316 3778
imp 3779 89
imp 1310 3780
imp 3781 89
imp 3773 3782
imp 3783 89
+ 1703 3576
* 51 549
* 1 3786
+ 3785 3787
+ 1709 3580
* 5 3786
+ 3789 3790
= 3788 3791
imp 3792 89
imp 1701 3793
imp 1698 3794
imp 1695 3795
imp 3784 3796
imp 3771 3797
imp 3747 3798
imp 3723 3799
imp 3696 3800
imp 3669 3801
imp 3642 3802
imp 2224 3803
imp 2224 3804
imp 2224 3805
imp 1401 3806
imp 1399 3807
imp 1397 3808
all 3809
all 3810
all 3811
all 3812
all 3813
all 3814
all 3815
all 3816
= 169 1429
imp 3818 89
all 3819
imp 3820 89
imp 3821 1519
all 3822
all 3823
+ 1184 1
s 1549
* 3826 5
s 3827
= 3825 3828
imp 3829 89
all 3830
imp 3831 89
* 1 3828
+ 3833 1183
= 17 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3832 3839
imp 3840 89
imp 3841 89
imp 3824 3842
imp 3843 89
imp 3844 89
imp 374 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3821 1565
all 3854
all 3855
= 1428 3828
imp 3857 89
all 3858
imp 3859 89
+ 3833 1257
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
imp 3868 89
imp 3856 3869
imp 3870 89
imp 3871 89
imp 374 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3821 1609
all 3881
all 3882
= 1478 3828
imp 3884 89
all 3885
imp 3886 89
+ 3833 1319
= 17 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3887 3893
imp 3894 89
imp 3895 89
imp 3883 3896
imp 3897 89
imp 3898 89
imp 374 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3821 1964
all 3908
all 3909
= 1182 3828
imp 3911 89
all 3912
imp 3913 89
+ 3833 1147
= 17 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3914 3920
imp 3921 89
imp 3922 89
imp 3910 3923
imp 3924 89
imp 3925 89
imp 374 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
= 1232 3828
imp 3935 89
all 3936
imp 3937 89
+ 3833 1150
= 17 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 3946 89
imp 3910 3947
imp 3948 89
imp 3949 89
imp 374 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
= 1278 3828
imp 3959 89
all 3960
imp 3961 89
+ 3833 1153
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
imp 3970 89
imp 3910 3971
imp 3972 89
imp 3973 89
imp 374 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
= 379 1161
imp 1303 3983
= 1318 1156
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 1316 3989
imp 3990 89
imp 1310 3991
imp 3992 89
imp 3984 3993
imp 3994 89
= 1331 1304
imp 3996 1340
imp 3997 89
= 1343 1147
imp 3999 1351
imp 4000 89
= 8 1150
imp 4002 1359
imp 4003 89
imp 4004 1714
imp 4001 4005
imp 3998 4006
imp 3995 4007
imp 3982 4008
imp 3958 4009
imp 3934 4010
imp 3907 4011
imp 3880 4012
imp 3853 4013
imp 2224 4014
imp 2224 4015
imp 2224 4016
imp 1399 4017
imp 1397 4018
imp 1395 4019
all 4020
all 4021
all 4022
all 4023
all 4024
all 4025
all 4026
all 4027
all 4028
= 169 1407
imp 4030 89
all 4031
imp 4032 89
imp 4033 1473
all 4034
all 4035
+ 3259 1
s 1503
* 4038 5
s 4039
= 4037 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 1161
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 89
imp 4036 4054
imp 4055 89
imp 4056 89
imp 374 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4033 1519
all 4066
all 4067
= 3825 4040
imp 4069 89
all 4070
imp 4071 89
+ 4045 1183
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4080 89
imp 4068 4081
imp 4082 89
imp 4083 89
imp 374 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4033 1565
all 4093
all 4094
= 1524 4040
imp 4096 89
all 4097
imp 4098 89
+ 4045 1304
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4099 4105
imp 4106 89
imp 4107 89
imp 4095 4108
imp 4109 89
imp 4110 89
imp 374 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4033 1964
all 4120
all 4121
= 1182 4040
imp 4123 89
all 4124
imp 4125 89
+ 4045 1147
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4126 4132
imp 4133 89
imp 4134 89
imp 4122 4135
imp 4136 89
imp 4137 89
imp 374 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
= 1232 4040
imp 4147 89
all 4148
imp 4149 89
+ 4045 1150
= 17 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4150 4156
imp 4157 89
imp 4158 89
imp 4122 4159
imp 4160 89
imp 4161 89
imp 374 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
= 1278 4040
imp 4171 89
all 4172
imp 4173 89
+ 4045 1153
= 17 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
imp 4182 89
imp 4122 4183
imp 4184 89
imp 4185 89
imp 374 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
= 379 1156
imp 1303 4195
= 1318 1593
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 1316 4201
imp 4202 89
imp 1310 4203
imp 4204 89
imp 4196 4205
imp 4206 89
= 1331 1319
imp 4208 1340
imp 4209 89
= 1343 1304
imp 4211 1351
imp 4212 89
imp 4213 1715
imp 4210 4214
imp 4207 4215
imp 4194 4216
imp 4170 4217
imp 4146 4218
imp 4119 4219
imp 4092 4220
imp 4065 4221
imp 2224 4222
imp 2224 4223
imp 2224 4224
imp 1397 4225
imp 1395 4226
imp 1393 4227
all 4228
all 4229
all 4230
all 4231
all 4232
all 4233
all 4234
all 4235
all 4236
all 4237
+ 3419 1
= 4239 1432
imp 4240 89
all 4241
imp 4242 89
+ 1437 1156
= 17 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 1426 4252
imp 4253 89
imp 4254 89
imp 374 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 1406 1964
all 4264
all 4265
imp 4266 1581
imp 4267 89
imp 4268 89
imp 374 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4266 1625
imp 4278 89
imp 4279 89
imp 374 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4266 1668
imp 4289 89
imp 4290 89
imp 374 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
= 1331 1257
imp 4300 1340
imp 4301 89
imp 4302 1716
imp 1692 4303
imp 4299 4304
imp 4288 4305
imp 4277 4306
imp 1548 4307
imp 1502 4308
imp 4263 4309
imp 2224 4310
imp 2224 4311
imp 2224 4312
imp 1395 4313
imp 1393 4314
imp 1391 4315
all 4316
all 4317
all 4318
all 4319
all 4320
all 4321
all 4322
all 4323
all 4324
all 4325
all 4326
= 1593 0
imp 4328 89
v n25
= 169 4330
imp 4331 89
all 4332
imp 4333 89
* 5 1402
s 4335
+ 4336 1
= 4337 385
imp 4338 89
all 4339
imp 4340 89
+ 390 4335
= 127 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4341 4347
imp 4348 89
imp 309 4349
imp 4334 4350
all 4351
all 4352
s 1407
* 4354 5
s 4355
= 1428 4356
imp 4357 89
all 4358
imp 4359 89
* 1 4356
+ 4361 1257
= 17 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4360 4367
imp 4368 89
imp 4369 89
imp 4353 4370
imp 4371 89
imp 4372 89
imp 374 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4334 1423
all 4382
all 4383
= 1478 4356
imp 4385 89
all 4386
imp 4387 89
+ 4361 1319
= 17 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4388 4394
imp 4395 89
imp 4396 89
imp 4384 4397
imp 4398 89
imp 4399 89
imp 374 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4334 1473
all 4409
all 4410
= 1524 4356
imp 4412 89
all 4413
imp 4414 89
+ 4361 1304
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4415 4421
imp 4422 89
imp 4423 89
imp 4411 4424
imp 4425 89
imp 4426 89
imp 374 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4334 1964
all 4436
all 4437
= 1182 4356
imp 4439 89
all 4440
imp 4441 89
+ 4361 1147
= 17 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4442 4448
imp 4449 89
imp 4450 89
imp 4438 4451
imp 4452 89
imp 4453 89
imp 374 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
= 1232 4356
imp 4463 89
all 4464
imp 4465 89
+ 4361 1150
= 17 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4466 4472
imp 4473 89
imp 4474 89
imp 4438 4475
imp 4476 89
imp 4477 89
imp 374 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
= 1278 4356
imp 4487 89
all 4488
imp 4489 89
+ 4361 1153
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4490 4496
imp 4497 89
imp 4498 89
imp 4438 4499
imp 4500 89
imp 4501 89
imp 374 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
= 379 1549
imp 1303 4511
= 1318 1503
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 1316 4517
imp 4518 89
imp 1310 4519
imp 4520 89
imp 4512 4521
imp 4522 89
imp 4523 1717
imp 4510 4524
imp 4486 4525
imp 4462 4526
imp 4435 4527
imp 4408 4528
imp 4381 4529
imp 2224 4530
imp 2224 4531
imp 2224 4532
imp 1393 4533
imp 1391 4534
imp 4329 4535
all 4536
all 4537
all 4538
all 4539
all 4540
all 4541
all 4542
all 4543
all 4544
all 4545
all 4546
all 4547
= 1549 0
imp 4549 89
v n26
= 169 4551
imp 4552 89
all 4553
imp 4554 89
* 5 4330
s 4556
+ 4557 1
= 4558 385
imp 4559 89
all 4560
imp 4561 89
+ 390 4556
= 127 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4562 4568
imp 4569 89
imp 309 4570
imp 4555 4571
all 4572
all 4573
s 1402
* 4575 5
s 4576
= 1428 4577
imp 4578 89
all 4579
imp 4580 89
* 1 4577
+ 4582 1257
= 17 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4581 4588
imp 4589 89
imp 4590 89
imp 4574 4591
imp 4592 89
imp 4593 89
imp 374 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4555 4350
all 4603
all 4604
= 1478 4577
imp 4606 89
all 4607
imp 4608 89
+ 4582 1319
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 89
imp 4605 4618
imp 4619 89
imp 4620 89
imp 374 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4555 1423
all 4630
all 4631
= 1524 4577
imp 4633 89
all 4634
imp 4635 89
+ 4582 1304
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
imp 4644 89
imp 4632 4645
imp 4646 89
imp 4647 89
imp 374 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4555 1964
all 4657
all 4658
= 1182 4577
imp 4660 89
all 4661
imp 4662 89
+ 4582 1147
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4663 4669
imp 4670 89
imp 4671 89
imp 4659 4672
imp 4673 89
imp 4674 89
imp 374 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
= 1232 4577
imp 4684 89
all 4685
imp 4686 89
+ 4582 1150
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
imp 4695 89
imp 4659 4696
imp 4697 89
imp 4698 89
imp 374 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4555 1652
all 4708
all 4709
= 1278 4577
imp 4711 89
all 4712
imp 4713 89
+ 4582 1153
= 17 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 4722 89
imp 4710 4723
imp 4724 89
imp 4725 89
imp 374 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
= 379 1503
imp 1303 4735
= 1318 1429
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 1316 4741
imp 4742 89
imp 1310 4743
imp 4744 89
imp 4736 4745
imp 4746 89
imp 4747 1717
imp 4734 4748
imp 4707 4749
imp 4683 4750
imp 4656 4751
imp 4629 4752
imp 4602 4753
imp 1401 4754
imp 2224 4755
imp 2224 4756
imp 1391 4757
imp 4329 4758
imp 4550 4759
all 4760
all 4761
all 4762
all 4763
all 4764
all 4765
all 4766
all 4767
all 4768
all 4769
all 4770
all 4771
all 4772
= 1503 0
imp 4774 89
v n27
= 169 4776
imp 4777 89
all 4778
imp 4779 89
* 5 4551
s 4781
+ 4782 1
= 4783 385
imp 4784 89
all 4785
imp 4786 89
+ 390 4781
= 127 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4787 4793
imp 4794 89
imp 309 4795
imp 4780 4796
all 4797
all 4798
s 4330
* 4800 5
s 4801
= 1428 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 1257
= 17 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
imp 4815 89
imp 4799 4816
imp 4817 89
imp 4818 89
imp 374 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4780 4571
all 4828
all 4829
= 1478 4802
imp 4831 89
all 4832
imp 4833 89
+ 4807 1319
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4834 4840
imp 4841 89
imp 4842 89
imp 4830 4843
imp 4844 89
imp 4845 89
imp 374 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4780 4350
all 4855
all 4856
= 1524 4802
imp 4858 89
all 4859
imp 4860 89
+ 4807 1304
= 17 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4861 4867
imp 4868 89
imp 4869 89
imp 4857 4870
imp 4871 89
imp 4872 89
imp 374 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4780 1964
all 4882
all 4883
= 1182 4802
imp 4885 89
all 4886
imp 4887 89
+ 4807 1147
= 17 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4888 4894
imp 4895 89
imp 4896 89
imp 4884 4897
imp 4898 89
imp 4899 89
imp 374 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4780 1609
all 4909
all 4910
= 1232 4802
imp 4912 89
all 4913
imp 4914 89
+ 4807 1150
= 17 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4915 4921
imp 4922 89
imp 4923 89
imp 4911 4924
imp 4925 89
imp 4926 89
imp 374 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4780 1652
all 4936
all 4937
= 1278 4802
imp 4939 89
all 4940
imp 4941 89
+ 4807 1153
= 17 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4942 4948
imp 4949 89
imp 4950 89
imp 4938 4951
imp 4952 89
imp 4953 89
imp 374 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
= 379 1429
imp 1303 4963
= 1318 1407
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 1316 4969
imp 4970 89
imp 1310 4971
imp 4972 89
imp 4964 4973
imp 4974 89
imp 4975 1717
imp 4962 4976
imp 4935 4977
imp 4908 4978
imp 4881 4979
imp 4854 4980
imp 4827 4981
imp 1401 4982
imp 1399 4983
imp 2224 4984
imp 4329 4985
imp 4550 4986
imp 4775 4987
all 4988
all 4989
all 4990
all 4991
all 4992
all 4993
all 4994
all 4995
all 4996
all 4997
all 4998
all 4999
all 5000
all 5001
= 1429 0
imp 5003 89
v n28
= 169 5005
imp 5006 89
all 5007
imp 5008 89
* 5 4776
s 5010
+ 5011 1
= 5012 385
imp 5013 89
all 5014
imp 5015 89
+ 390 5010
= 127 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5016 5022
imp 5023 89
imp 309 5024
imp 5009 5025
all 5026
all 5027
s 4551
* 5029 5
s 5030
= 1428 5031
imp 5032 89
all 5033
imp 5034 89
* 1 5031
+ 5036 1257
= 17 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5035 5042
imp 5043 89
imp 5044 89
imp 5028 5045
imp 5046 89
imp 5047 89
imp 374 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5009 4796
all 5057
all 5058
= 1478 5031
imp 5060 89
all 5061
imp 5062 89
+ 5036 1319
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 5071 89
imp 5059 5072
imp 5073 89
imp 5074 89
imp 374 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5009 4571
all 5084
all 5085
= 1524 5031
imp 5087 89
all 5088
imp 5089 89
+ 5036 1304
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5090 5096
imp 5097 89
imp 5098 89
imp 5086 5099
imp 5100 89
imp 5101 89
imp 374 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5009 1565
all 5111
all 5112
= 1182 5031
imp 5114 89
all 5115
imp 5116 89
+ 5036 1147
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
imp 5125 89
imp 5113 5126
imp 5127 89
imp 5128 89
imp 374 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5009 1609
all 5138
all 5139
= 1232 5031
imp 5141 89
all 5142
imp 5143 89
+ 5036 1150
= 17 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5144 5150
imp 5151 89
imp 5152 89
imp 5140 5153
imp 5154 89
imp 5155 89
imp 374 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5009 1652
all 5165
all 5166
= 1278 5031
imp 5168 89
all 5169
imp 5170 89
+ 5036 1153
= 17 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5171 5177
imp 5178 89
imp 5179 89
imp 5167 5180
imp 5181 89
imp 5182 89
imp 374 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
= 379 1407
imp 1303 5192
= 1318 1402
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 1316 5198
imp 5199 89
imp 1310 5200
imp 5201 89
imp 5193 5202
imp 5203 89
imp 5204 1717
imp 5191 5205
imp 5164 5206
imp 5137 5207
imp 5110 5208
imp 5083 5209
imp 5056 5210
imp 1401 5211
imp 1399 5212
imp 1397 5213
imp 4550 5214
imp 4775 5215
imp 5004 5216
all 5217
all 5218
all 5219
all 5220
all 5221
all 5222
all 5223
all 5224
all 5225
all 5226
all 5227
all 5228
all 5229
all 5230
all 5231
= 1407 0
imp 5233 89
v n29
= 169 5235
imp 5236 89
all 5237
imp 5238 89
* 5 5005
s 5240
+ 5241 1
= 5242 385
imp 5243 89
all 5244
imp 5245 89
+ 390 5240
= 127 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5246 5252
imp 5253 89
imp 309 5254
imp 5239 5255
all 5256
all 5257
s 4776
* 5259 5
s 5260
= 1428 5261
imp 5262 89
all 5263
imp 5264 89
* 1 5261
+ 5266 1257
= 17 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5265 5272
imp 5273 89
imp 5274 89
imp 5258 5275
imp 5276 89
imp 5277 89
imp 374 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5239 5025
all 5287
all 5288
= 1478 5261
imp 5290 89
all 5291
imp 5292 89
+ 5266 1319
= 17 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5293 5299
imp 5300 89
imp 5301 89
imp 5289 5302
imp 5303 89
imp 5304 89
imp 374 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5239 1519
all 5314
all 5315
= 1524 5261
imp 5317 89
all 5318
imp 5319 89
+ 5266 1304
= 17 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5320 5326
imp 5327 89
imp 5328 89
imp 5316 5329
imp 5330 89
imp 5331 89
imp 374 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5239 1565
all 5341
all 5342
= 1182 5261
imp 5344 89
all 5345
imp 5346 89
+ 5266 1147
= 17 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5347 5353
imp 5354 89
imp 5355 89
imp 5343 5356
imp 5357 89
imp 5358 89
imp 374 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5239 1609
all 5368
all 5369
= 1232 5261
imp 5371 89
all 5372
imp 5373 89
+ 5266 1150
= 17 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5374 5380
imp 5381 89
imp 5382 89
imp 5370 5383
imp 5384 89
imp 5385 89
imp 374 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5239 1652
all 5395
all 5396
= 1278 5261
imp 5398 89
all 5399
imp 5400 89
+ 5266 1153
= 17 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 5409 89
imp 5397 5410
imp 5411 89
imp 5412 89
imp 374 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
= 379 1402
imp 1303 5422
= 1318 4330
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 1316 5428
imp 5429 89
imp 1310 5430
imp 5431 89
imp 5423 5432
imp 5433 89
imp 5434 1717
imp 5421 5435
imp 5394 5436
imp 5367 5437
imp 5340 5438
imp 5313 5439
imp 5286 5440
imp 1401 5441
imp 1399 5442
imp 1397 5443
imp 1395 5444
imp 5004 5445
imp 5234 5446
all 5447
all 5448
all 5449
all 5450
all 5451
all 5452
all 5453
all 5454
all 5455
all 5456
all 5457
all 5458
all 5459
all 5460
all 5461
all 5462
= 1402 0
imp 5464 89
v n30
= 169 5466
imp 5467 89
all 5468
imp 5469 89
* 5 5235
s 5471
+ 5472 1
= 5473 385
imp 5474 89
all 5475
imp 5476 89
+ 390 5471
= 127 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5477 5483
imp 5484 89
imp 309 5485
imp 5470 5486
all 5487
all 5488
s 5005
* 5490 5
s 5491
= 1428 5492
imp 5493 89
all 5494
imp 5495 89
* 1 5492
+ 5497 1257
= 17 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5496 5503
imp 5504 89
imp 5505 89
imp 5489 5506
imp 5507 89
imp 5508 89
imp 374 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5470 1473
all 5518
all 5519
= 1478 5492
imp 5521 89
all 5522
imp 5523 89
+ 5497 1319
= 17 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5524 5530
imp 5531 89
imp 5532 89
imp 5520 5533
imp 5534 89
imp 5535 89
imp 374 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5470 1519
all 5545
all 5546
= 1524 5492
imp 5548 89
all 5549
imp 5550 89
+ 5497 1304
= 17 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5551 5557
imp 5558 89
imp 5559 89
imp 5547 5560
imp 5561 89
imp 5562 89
imp 374 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5470 1565
all 5572
all 5573
= 1182 5492
imp 5575 89
all 5576
imp 5577 89
+ 5497 1147
= 17 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5578 5584
imp 5585 89
imp 5586 89
imp 5574 5587
imp 5588 89
imp 5589 89
imp 374 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5470 1609
all 5599
all 5600
= 1232 5492
imp 5602 89
all 5603
imp 5604 89
+ 5497 1150
= 17 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5605 5611
imp 5612 89
imp 5613 89
imp 5601 5614
imp 5615 89
imp 5616 89
imp 374 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5470 1652
all 5626
all 5627
= 1278 5492
imp 5629 89
all 5630
imp 5631 89
+ 5497 1153
= 17 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
imp 5640 89
imp 5628 5641
imp 5642 89
imp 5643 89
imp 374 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
= 379 4330
imp 1303 5653
= 1318 4551
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 1316 5659
imp 5660 89
imp 1310 5661
imp 5662 89
imp 5654 5663
imp 5664 89
imp 5665 1717
imp 5652 5666
imp 5625 5667
imp 5598 5668
imp 5571 5669
imp 5544 5670
imp 5517 5671
imp 1401 5672
imp 1399 5673
imp 1397 5674
imp 1395 5675
imp 1393 5676
imp 5465 5677
all 5678
all 5679
all 5680
all 5681
all 5682
all 5683
all 5684
all 5685
all 5686
all 5687
all 5688
all 5689
all 5690
all 5691
all 5692
all 5693
all 5694
v n31
= 169 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 1423
all 5701
all 5702
s 5235
* 5704 5
s 5705
= 1428 5706
imp 5707 89
all 5708
imp 5709 89
* 1 5706
+ 5711 1257
= 17 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5710 5717
imp 5718 89
imp 5719 89
imp 5703 5720
imp 5721 89
imp 5722 89
imp 374 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5700 1473
all 5732
all 5733
= 1478 5706
imp 5735 89
all 5736
imp 5737 89
+ 5711 1319
= 17 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5738 5744
imp 5745 89
imp 5746 89
imp 5734 5747
imp 5748 89
imp 5749 89
imp 374 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5700 1519
all 5759
all 5760
= 1524 5706
imp 5762 89
all 5763
imp 5764 89
+ 5711 1304
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 5761 5774
imp 5775 89
imp 5776 89
imp 374 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5700 1565
all 5786
all 5787
= 1182 5706
imp 5789 89
all 5790
imp 5791 89
+ 5711 1147
= 17 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5792 5798
imp 5799 89
imp 5800 89
imp 5788 5801
imp 5802 89
imp 5803 89
imp 374 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5700 1609
all 5813
all 5814
= 1232 5706
imp 5816 89
all 5817
imp 5818 89
+ 5711 1150
= 17 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5819 5825
imp 5826 89
imp 5827 89
imp 5815 5828
imp 5829 89
imp 5830 89
imp 374 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5700 1652
all 5840
all 5841
= 1278 5706
imp 5843 89
all 5844
imp 5845 89
+ 5711 1153
= 17 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5846 5852
imp 5853 89
imp 5854 89
imp 5842 5855
imp 5856 89
imp 5857 89
imp 374 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
= 379 4551
imp 1303 5867
= 1318 4776
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 1316 5873
imp 5874 89
imp 1310 5875
imp 5876 89
imp 5868 5877
imp 5878 89
imp 5879 1717
imp 5866 5880
imp 5839 5881
imp 5812 5882
imp 5785 5883
imp 5758 5884
imp 5731 5885
imp 1401 5886
imp 1399 5887
imp 1397 5888
imp 1395 5889
imp 1393 5890
imp 1391 5891
all 5892
all 5893
all 5894
all 5895
all 5896
all 5897
all 5898
all 5899
all 5900
all 5901
all 5902
all 5903
all 5904
all 5905
all 5906
all 5907
all 5908
all 5909
spec 5910 379 1999
spec 5695 242 5911
spec 5463 127 5912
spec 5232 51 5913
spec 5002 51 5914
spec 4773 51 5915
spec 4548 112 5916
spec 4327 17 5917
spec 4238 5 5918
spec 4029 51 5919
spec 3817 51 5920
spec 3607 51 5921
spec 3411 1 5922
spec 3251 112 5923
spec 3199 0 5924
spec 3012 17 5925
spec 2828 0 5926
spec 2622 5 5927
spec 2424 0 5928
mp 2225 5929 1999
mp 1772 5930 1999
mp 1773 5931 1999
= 0 51
= 216 51
imp 5934 89
all 5935
imp 5936 89
= 0 1
imp 5938 89
imp 224 5939
spec 189 0 1999
spec 5940 51 5941
+ 51 0
= 5943 51
spec 5935 0 1999
add0 51
law 5946
mp 5944 5945 5947
intro 5948
mp 5937 5942 5949
refl 51
law 5951
subst 428 51 0 1999 5952
mp 5933 5950 5953
intro 5954
mp 2224 5932 5955
mp 2224 5956 5955
mp 2224 5957 5955
mp 2222 5958 1999
mp 2178 5959 1999
mp 2151 5960 1999
spec 1994 497 1999
mp 2124 5961 5962
mp 2124 5963 5962
mp 2124 5964 5962
mp 2030 5965 1999
add0 112
law 5967
mp 2083 1999 5968
mul0 112
law 5970
mp 2085 1999 5971
refl 0
law 5973
intro 5974
mp 2066 5972 5975
intro 5976
mp 2087 5969 5977
intro 5978
mp 2090 5966 5979
add0 17
law 5981
mp 2074 1999 5982
mul0 17
law 5984
mp 2076 1999 5985
mp 2066 5986 5975
intro 5987
mp 2078 5983 5988
intro 5989
mp 2081 5980 5990
add0 5
law 5992
mp 2062 1999 5993
mul0 5
law 5995
mp 2064 1999 5996
mp 2066 5997 5975
intro 5998
mp 2069 5994 5999
intro 6000
mp 2072 5991 6001
+ 2403 2055
= 6003 1
+ 127 112
= 6005 1
= 1 2406
= 2406 1
+ 0 5
spec 3 5 1999
+ 0 2058
+ 0 2053
= 6012 2
= 2053 1
spec 53 5 1999
= 2053 70
spec 56 51 1999
refl 2058
law 6018
subst 6016 2051 51 6017 6019
subst 6014 1949 5 6015 6020
refl 6011
law 6022
subst 6013 2058 5 6021 6023
+ 1 2053
= 2406 6025
= 2057 1
+ 0 0
add0 0
law 6029
+ 0 2055
= 6031 2
= 2055 1
* 0 51
spec 49 51 1999
= 2055 48
refl 2055
law 6037
subst 6036 2051 51 6017 6038
subst 6033 6034 0 6035 6039
refl 6031
law 6041
subst 6032 2055 0 6040 6042
+ 1 2055
= 2057 6044
refl 2057
law 6046
subst 6045 2055 0 6040 6047
subst 6027 6031 6028 6043 6048
subst 6027 6028 0 6030 6049
refl 2059
law 6051
subst 6026 2057 0 6050 6052
subst 6008 6011 6009 6024 6053
subst 6008 6009 5 6010 6054
subst 6007 2059 5 6055 6052
subst 6006 5 2059 6056 1999
+ 17 112
= 1 6005
+ 1 127
= 128 6060
spec 15 112 1999
spec 6061 17 6062
refl 1343
law 6064
subst 6059 1343 6058 6063 6065
+ 6058 0
add0 6058
law 6068
+ 6058 2055
+ 112 127
+ 6071 2055
+ 6071 1
= 6072 6073
refl 6070
law 6075
subst 6074 2055 0 6040 6076
= 6003 6044
= 2403 1
+ 112 2053
+ 127 2052
= 6081 128
= 2052 1
* 17 51
spec 53 17 1999
= 2052 608
refl 2053
law 6087
subst 6086 2051 51 6017 6088
subst 6083 6084 17 6085 6089
refl 6080
law 6091
subst 6082 2053 17 6090 6092
+ 1 2052
= 2403 6094
= 2402 1
* 112 51
spec 53 112 1999
* 127 1
= 2402 6099
refl 2052
law 6101
subst 6100 2051 51 6017 6102
subst 6096 6097 112 6098 6103
refl 2054
law 6105
subst 6095 2052 112 6104 6106
subst 6079 6080 1343 6093 6107
subst 6079 1343 6058 6063 6108
refl 2056
law 6110
subst 6078 2054 6058 6109 6111
subst 6004 6070 6067 6077 6112
subst 6004 6067 6058 6069 6113
subst 6004 6058 1343 6066 6114
subst 6004 1343 2059 6057 6115
mp 2060 6002 6116
mp 89 1999 6117
intro 6118
gen 6119
mp 2032 2050 6120
intro 6121
dne 6122
intro 6123
intro 6124
intro 6125
intro 6126
intro 6127
intro 6128
intro 6129
gen 6130
gen 6131
gen 6132
gen 6133
gen 6134
gen 6135
intro 6136
gen 6137
mp 1997 2012 6138
intro 6139
= 169 243
imp 6141 89
all 6142
imp 6143 89
imp 6144 1964
all 6145
all 6146
s 263
* 6148 5
s 6149
= 359 6150
imp 6151 89
all 6152
imp 6153 89
* 1 6150
+ 6155 51
= 17 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
imp 6163 89
imp 6147 6164
imp 6165 89
imp 6166 89
imp 374 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 1994 6175
all 6176
imp 378 1964
all 6178
all 6179
imp 6180 451
imp 6181 89
imp 6182 89
imp 374 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
ind 1994
spec 462 51 1999
mp 6191 6192 6193
imp 496 1964
all 6195
all 6196
imp 6197 533
imp 6198 89
imp 6199 89
imp 374 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 902 1964
all 6209
all 6210
imp 6211 979
imp 6212 89
imp 6213 89
imp 374 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
s 6097
+ 6223 1
= 6224 519
imp 6225 89
all 6226
imp 6227 89
+ 524 6097
= 17 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 6228 6234
imp 6235 89
imp 6236 89
imp 6197 6237
imp 6238 89
imp 6239 89
imp 374 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6222 6248
all 6249
spec 1020 51 1999
spec 6250 1 6251
spec 6249 51 6252
mp 1994 6253 1999
subst 6208 2051 51 6017 6254
intro 6255
gen 6256
mp 6177 6194 6257
mp 1995 6140 6258
intro 6259
= 1897 127
imp 6261 89
imp 734 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 224 6270
spec 1909 5 1999
spec 6271 1 6272
imp 5939 224
imp 97 6274
spec 210 0 1999
spec 6275 1 6276
spec 97 1 1999
mp 97 6277 6278
subst 191 0 1 1999 5974
mp 191 1999 6280
intro 6281
mp 5939 6279 6282
mp 224 6273 6283
imp 1924 89
all 6285
imp 6286 89
= 1 127
imp 1774 6288
= 7 127
imp 6290 89
all 6291
imp 6292 89
+ 6099 5
= 6294 242
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6293 6299
imp 6300 89
imp 675 6301
imp 6302 89
imp 6289 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
spec 6306 1 1999
+ 664 1
= 6310 127
imp 6311 89
imp 6293 6312
imp 6313 89
imp 6314 6305
= 7 242
imp 6316 89
all 6317
imp 6318 89
* 127 5
+ 6320 1
= 6321 242
imp 6322 89
imp 6319 6323
imp 6324 89
= 1 242
imp 1121 6326
= 216 242
imp 6328 89
all 6329
imp 6330 89
* 242 1
+ 6332 5
= 6333 379
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6319 6338
imp 6339 89
imp 6331 6340
imp 6341 89
imp 6327 6342
imp 6343 89
imp 6325 6344
all 6345
= 1897 379
imp 6347 89
imp 734 6348
imp 6349 89
= 1 379
imp 1346 6351
= 1913 497
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 734 6357
imp 6358 89
imp 789 6359
imp 6360 89
imp 6352 6361
imp 6362 89
imp 6350 6363
all 6364
all 6365
spec 1928 112 1999
spec 6366 17 6367
spec 6346 5 6368
spec 6315 1 6369
mp 1901 6370 1999
mp 1924 6309 6371
intro 6372
mp 6308 1999 6373
intro 6374
gen 6375
mp 1903 1999 6376
intro 6377
dne 6378
mp 6287 1999 6379
intro 6380
gen 6381
mp 1906 6284 6382
intro 6383
dne 6384
mp 1946 1999 6385
intro 6386
= 5 5
imp 191 6388
+ 59 17
= 6390 17
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 186 6395
imp 6396 89
imp 224 6397
imp 6398 89
imp 6389 6399
imp 6400 89
spec 1944 5 1999
refl 5
law 6403
intro 6404
mp 6389 1999 6405
spec 5940 1 5941
mp 224 6407 1999
= 1 5
refl 1
law 6410
subst 6409 1 0 1999 6411
mp 5938 6408 6412
intro 6413
dne 6414
intro 6415
mp 6398 6406 6416
intro 6417
mp 6401 6402 6418
intro 6419
mp 1946 1999 6420
intro 6421
mp 192 6387 6422
intro 6423
dne 6424
gen 6425
gen 6426
mp 1948 6260 6427
intro 6428
= 0 17
spec 5940 17 5941
= 216 168
imp 6432 89
all 6433
imp 6434 89
imp 186 224
imp 6435 6436
imp 108 224
imp 220 6438
all 6439
spec 125 51 1999
spec 6440 193 6441
spec 6437 17 6442
imp 97 467
spec 175 0 1999
spec 6444 1 6445
mp 97 6446 6278
mp 467 6443 6447
mp 734 1999 1999
intro 6449
intro 6450
mp 1900 1999 6451
intro 6452
dne 6453
mp 734 6448 6454
mp 789 6431 6455
refl 17
law 6457
subst 1911 17 0 1999 6458
mp 6430 6456 6459
intro 6460
dne 6461
intro 6462
mp 1912 1999 6463
mp 734 1999 6454
spec 1915 5 1999
mp 1898 1999 1999
intro 6467
intro 6468
mp 1900 1999 6469
intro 6470
dne 6471
mp 1898 6466 6472
intro 6473
mp 1917 6465 6474
intro 6475
intro 6476
mp 1921 6464 6477
intro 6478
intro 6479
gen 6480
gen 6481
gen 6482
gen 6483
mp 1929 6429 6484
intro 6485
spec 653 1 1999
mp 224 6487 1999
+ 148 1
= 6489 127
imp 6490 89
imp 6293 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
= 1897 242
imp 6500 89
imp 734 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
subst 1930 5 193 1999 6404
= 7 168
imp 6511 89
all 6512
imp 6513 89
* 168 1
+ 6515 5
= 6516 127
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6514 6521
imp 6522 89
imp 6523 89
all 6524
spec 479 1 1999
spec 478 17 6526
= 7 240
imp 6528 89
all 6529
imp 6530 89
+ 1968 1
= 6532 242
imp 6533 89
imp 6531 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
= 7 243
imp 6543 89
all 6544
imp 6545 89
+ 248 1
= 6547 379
imp 6548 89
imp 6546 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
spec 6555 1 1999
imp 267 6518
imp 6559 89
spec 6537 5 1999
mp 267 1999 1999
mp 6517 6562 1999
intro 6563
mp 6560 6561 6564
intro 6565
mp 6539 6558 6566
intro 6567
mp 6557 1999 6568
intro 6569
gen 6570
mp 6519 1999 6571
intro 6572
dne 6573
intro 6574
mp 6520 1999 1999
intro 6576
intro 6577
mp 6522 1999 6578
intro 6579
dne 6580
mp 6520 6575 6581
intro 6582
mp 6514 1999 1999
intro 6584
intro 6585
mp 6522 1999 6586
intro 6587
dne 6588
mp 6514 6583 6589
intro 6590
mp 6523 6591 1999
mp 6542 1999 6592
intro 6593
gen 6594
mp 6525 6527 6595
intro 6596
dne 6597
subst 6509 193 5 6510 6598
mp 6499 1999 6599
intro 6600
gen 6601
mp 196 6488 6602
intro 6603
dne 6604
intro 6605
gen 6606
gen 6607
mp 1910 6486 6608
intro 6609
= 242 941
imp 6611 1773
imp 6612 89
imp 6613 89
= 127 941
imp 6615 89
imp 1771 6616
imp 6617 89
imp 6614 6618
= 112 549
imp 1346 89
imp 6620 6621
imp 6622 89
imp 6623 89
= 17 549
imp 6625 89
imp 1774 6626
imp 6627 89
imp 6624 6628
= 5 497
imp 6630 192
imp 6631 89
imp 6632 89
imp 2013 89
imp 1122 6634
imp 6635 89
imp 6633 6636
+ 941 549
= 6638 497
= 403 3261
imp 6640 89
all 6641
imp 6642 89
+ 3266 112
= 17 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6643 6649
imp 6650 89
imp 6651 89
imp 3316 6652
imp 6653 89
imp 6654 89
imp 374 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
+ 1153 941
= 6664 1
imp 6665 89
imp 6663 6666
imp 3313 6667
imp 3286 6668
imp 1152 6669
imp 1149 6670
imp 1401 6671
= 241 3421
imp 6673 89
all 6674
imp 6675 89
+ 3426 127
= 17 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6676 6682
imp 6683 89
imp 6684 89
imp 3449 6685
imp 6686 89
imp 6687 89
imp 374 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
= 403 3421
imp 6697 89
all 6698
imp 6699 89
+ 3426 112
= 17 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6700 6706
imp 6707 89
imp 6708 89
imp 3476 6709
imp 6710 89
imp 6711 89
imp 374 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
+ 1150 5
= 6721 1
imp 6722 89
imp 6720 6723
imp 6696 6724
imp 3446 6725
imp 1149 6726
imp 1401 6727
imp 1399 6728
all 6729
= 1799 3617
imp 6731 89
all 6732
imp 6733 89
+ 3622 242
= 17 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6734 6740
imp 6741 89
imp 6742 89
imp 3614 6743
imp 6744 89
imp 6745 89
imp 374 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
= 241 3617
imp 6755 89
all 6756
imp 6757 89
+ 3622 127
= 17 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6758 6764
imp 6765 89
imp 6766 89
imp 3645 6767
imp 6768 89
imp 6769 89
imp 374 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
= 403 3617
imp 6779 89
all 6780
imp 6781 89
+ 3622 112
= 17 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
imp 6790 89
imp 3672 6791
imp 6792 89
imp 6793 89
imp 374 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 1882
imp 6778 6803
imp 6754 6804
imp 1401 6805
imp 1399 6806
imp 1397 6807
all 6808
all 6809
= 1799 3828
imp 6811 89
all 6812
imp 6813 89
+ 3833 242
= 17 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6814 6820
imp 6821 89
imp 6822 89
imp 3824 6823
imp 6824 89
imp 6825 89
imp 374 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
= 241 3828
imp 6835 89
all 6836
imp 6837 89
+ 3833 127
= 17 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6838 6844
imp 6845 89
imp 6846 89
imp 3856 6847
imp 6848 89
imp 6849 89
imp 374 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 3821 565
all 6859
all 6860
= 403 3828
imp 6862 89
all 6863
imp 6864 89
+ 3833 112
= 17 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6873 89
imp 6861 6874
imp 6875 89
imp 6876 89
imp 374 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 1882
imp 6858 6886
imp 6834 6887
imp 1775 6888
imp 1397 6889
imp 1395 6890
all 6891
all 6892
all 6893
= 1799 4040
imp 6895 89
all 6896
imp 6897 89
+ 4045 242
= 17 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
imp 6906 89
imp 4036 6907
imp 6908 89
imp 6909 89
imp 374 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 4033 1037
all 6919
all 6920
= 241 4040
imp 6922 89
all 6923
imp 6924 89
+ 4045 127
= 17 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
imp 6933 89
imp 6921 6934
imp 6935 89
imp 6936 89
imp 374 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 4033 565
all 6946
all 6947
= 403 4040
imp 6949 89
all 6950
imp 6951 89
+ 4045 112
= 17 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6952 6958
imp 6959 89
imp 6960 89
imp 6948 6961
imp 6962 89
imp 6963 89
imp 374 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 1882
imp 6945 6973
imp 6918 6974
imp 1775 6975
imp 1773 6976
imp 1393 6977
all 6978
all 6979
all 6980
all 6981
imp 1406 1795
all 6983
all 6984
= 1799 1432
imp 6986 89
all 6987
imp 6988 89
+ 1437 242
= 17 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6989 6995
imp 6996 89
imp 6997 89
imp 6985 6998
imp 6999 89
imp 7000 89
imp 374 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 1406 1037
all 7010
all 7011
= 241 1432
imp 7013 89
all 7014
imp 7015 89
+ 1437 127
= 17 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7016 7022
imp 7023 89
imp 7024 89
imp 7012 7025
imp 7026 89
imp 7027 89
imp 374 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 1406 565
all 7037
all 7038
= 403 1432
imp 7040 89
all 7041
imp 7042 89
+ 1437 112
= 17 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7043 7049
imp 7050 89
imp 7051 89
imp 7039 7052
imp 7053 89
imp 7054 89
imp 374 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 1882
imp 7036 7064
imp 7009 7065
imp 1775 7066
imp 1773 7067
imp 1772 7068
all 7069
all 7070
all 7071
all 7072
all 7073
spec 7074 1147 1999
spec 6982 1150 7075
spec 6894 1153 7076
spec 6810 941 7077
spec 6730 549 7078
spec 6672 497 7079
mp 1149 7080 1999
mp 1152 7081 1999
mp 1155 7082 1999
mp 1211 7083 1999
mp 1256 7084 1999
mp 1302 7085 1999
= 549 1
+ 379 127
+ 7088 5
= 7089 1
+ 1 112
+ 7091 17
= 7092 6664
refl 127
law 7094
subst 6326 127 941 1999 7095
+ 1153 1
+ 7097 17
= 7098 6664
subst 1911 17 549 1999 6458
+ 6664 1
= 7101 6664
subst 1930 5 0 1999 6404
+ 6664 0
= 7104 1
+ 549 941
= 1 6664
+ 1 1153
= 7097 7108
spec 15 941 1999
spec 7109 549 7110
refl 6638
law 7112
subst 7107 6638 7106 7111 7113
+ 7106 0
add0 7106
law 7116
+ 1 0
= 7104 7118
+ 6638 0
refl 7120
law 7121
subst 7119 6638 7106 7111 7122
subst 7105 7115 7106 7117 7123
subst 7105 7106 6638 7114 7124
subst 7102 0 5 7103 7125
subst 7099 549 17 7100 7126
subst 7093 941 127 7096 7127
subst 7090 1364 6638 7128 1999
= 1 7089
+ 6060 5
= 7131 549
refl 242
law 7133
subst 6351 242 0 1999 7134
+ 2 5
= 7136 549
refl 112
law 7138
subst 6288 112 0 1999 7139
+ 6028 1
= 7141 549
subst 6409 1 497 1999 6411
+ 6028 549
= 7144 1
+ 0 497
spec 3 497 1999
+ 1 549
= 7144 7148
+ 6028 497
refl 7150
law 7151
subst 7149 6028 0 6030 7152
subst 7145 7146 497 7147 7153
subst 7142 497 1 7143 7154
subst 7137 0 112 7140 7155
subst 7132 0 242 7135 7156
refl 1363
law 7158
subst 7130 1363 497 7157 7159
subst 7087 1363 6638 7129 7160
refl 497
law 7162
subst 2033 497 6638 7161 7163
mp 6639 7086 7164
intro 7165
mp 2013 1999 1999
intro 7167
intro 7168
mp 6635 1999 7169
intro 7170
dne 7171
mp 2013 7166 7172
intro 7173
mp 1122 1999 1999
intro 7175
intro 7176
mp 6635 1999 7177
intro 7178
dne 7179
mp 1122 7174 7180
intro 7181
mp 6633 1999 1999
mp 6636 7182 7183
mp 89 1999 7184
intro 7185
= 216 0
imp 7187 89
all 7188
imp 7189 89
spec 181 0 1999
= 7097 0
imp 7192 89
all 7193
imp 7194 89
= 216 1153
imp 7196 89
all 7197
imp 7198 89
= 216 1150
imp 7200 89
all 7201
imp 7202 89
+ 1150 1
= 7204 5
imp 7205 89
all 7206
imp 7207 89
imp 7208 224
imp 7203 7209
spec 6440 941 6441
spec 7210 0 7211
imp 3258 6652
imp 7213 89
imp 7214 89
imp 374 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 224
imp 902 1609
all 7225
all 7226
imp 7227 979
imp 7228 89
imp 7229 89
imp 374 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 224
all 7239
= 216 1304
imp 7241 89
all 7242
imp 7243 89
spec 1769 1147 1999
= 0 1147
imp 7246 89
= 2 1304
imp 7248 89
all 7249
imp 7250 89
spec 6275 1147 6276
spec 97 1147 1999
mp 7251 7252 7253
subst 191 0 1147 1999 5974
mp 1148 1999 7255
intro 7256
mp 7247 7254 7257
mp 7244 7245 7258
spec 7240 1304 7259
spec 7224 941 7260
mp 1211 7261 1999
mp 7199 7212 7262
+ 6664 549
+ 7264 1
= 7265 0
imp 7266 89
all 7267
imp 7268 89
= 7097 7264
imp 7270 89
all 7271
imp 7272 89
+ 1150 1153
+ 7274 941
= 7204 7275
imp 7276 89
all 7277
imp 7278 89
+ 7275 1
= 7280 5
imp 7281 89
all 7282
imp 7283 89
imp 7284 7208
imp 7279 7285
+ 1147 1
= 7287 17
imp 7288 89
all 7289
imp 7290 89
= 7287 5
imp 7292 89
all 7293
imp 7294 89
imp 108 7295
imp 7291 7296
all 7297
+ 6638 497
spec 125 941 1999
spec 7298 7299 7300
spec 7286 0 7301
+ 549 497
+ 941 7303
= 7304 7299
spec 7271 7303 1999
+ 1153 6638
= 7307 1
+ 497 7106
= 1 7264
= 7264 1
+ 7106 497
+ 941 1153
+ 7313 549
= 7314 1
+ 497 941
+ 549 7316
+ 549 1
+ 941 7318
+ 941 1
+ 549 7320
= 7319 7321
+ 1153 8
+ 5 7097
= 7323 7324
all 7325
spec 34 549 1999
spec 7326 497 7327
spec 7322 941 7328
+ 941 497
+ 549 7330
+ 1153 549
+ 941 7332
= 7333 7320
spec 7109 497 7110
refl 7331
law 7336
subst 7334 7330 7316 7335 7337
+ 7313 1
+ 941 7097
= 7339 7340
+ 1153 5
+ 7342 1
= 7343 7323
all 7344
spec 23 549 1999
spec 7345 941 7346
spec 7341 497 7347
subst 7315 7331 7317 7338 7348
subst 7315 7317 7309 7329 7349
= 7264 7148
refl 7299
law 7352
subst 7351 6638 7106 7111 7353
subst 7311 7312 7309 7350 7354
subst 7310 7299 7309 7355 7353
+ 497 549
+ 941 7357
+ 1153 7106
= 7359 1
+ 497 6638
+ 549 6664
= 7362 7318
refl 7361
law 7364
subst 7363 6638 7106 7111 7365
+ 1153 7318
+ 549 7097
= 7367 7368
+ 1150 8
+ 5 7204
= 7370 7371
all 7372
spec 34 941 1999
spec 7373 497 7374
spec 7369 549 7375
subst 7360 7361 7309 7366 7376
= 7307 7097
+ 1 941
= 7320 7379
spec 15 549 1999
spec 7380 497 7381
refl 7304
law 7383
subst 7378 7303 7357 7382 7384
subst 7308 7358 7309 7377 7385
subst 7308 7309 7299 7356 7386
mp 7305 7306 7387
intro 7388
mp 7273 7302 7389
= 7299 0
imp 7311 7284
spec 110 7299 1999
spec 7392 0 7393
= 7092 7264
= 7098 7264
= 7101 7264
subst 1930 5 497 1999 6404
subst 7397 497 5 7398 7353
subst 7396 549 17 7100 7399
subst 7395 941 127 7096 7400
subst 7090 1364 7299 7401 1999
= 7131 0
= 7136 0
= 7141 0
+ 6028 0
= 7406 1
= 7406 7118
refl 7406
law 7409
subst 7408 6028 0 6030 7410
subst 7407 6028 0 6030 7411
subst 7405 0 1 6412 7412
subst 7404 0 112 7140 7413
subst 7403 0 242 7135 7414
subst 7130 1363 0 7415 7159
subst 5938 1363 7299 7402 7416
subst 191 0 7299 7417 5974
mp 7391 7394 7418
mp 7269 7390 7419
mp 7195 7263 7420
mp 7190 7191 7421
intro 7422
mp 191 1999 1999
intro 7424
intro 7425
mp 6631 1999 7426
intro 7427
dne 7428
mp 191 7423 7429
intro 7430
mp 6630 1999 1999
intro 7432
intro 7433
mp 6631 1999 7434
intro 7435
dne 7436
mp 6630 7431 7437
intro 7438
mp 6632 7439 1999
mp 89 1999 7440
intro 7441
mp 6633 7186 7442
intro 7443
dne 7444
intro 7445
= 135 1
= 148 0
= 112 1
imp 7449 1754
imp 7450 89
imp 7451 89
imp 1774 187
imp 7453 89
imp 7452 7454
imp 7448 7455
imp 7447 7456
all 7457
spec 1764 5 1999
spec 7458 1 7459
spec 1762 497 7460
mp 1354 7461 1999
mp 1133 7462 1999
mp 6637 7446 7463
intro 7464
mp 6625 1999 1999
intro 7466
intro 7467
mp 6627 1999 7468
intro 7469
dne 7470
mp 6625 7465 7471
intro 7472
mp 1774 1999 1999
intro 7474
intro 7475
mp 6627 1999 7476
intro 7477
dne 7478
mp 1774 7473 7479
intro 7480
mp 6624 1999 1999
mp 6628 7481 7482
mp 89 1999 7483
intro 7484
= 7303 941
= 6638 1
imp 7487 89
imp 7223 7488
imp 3340 7489
imp 3313 7490
imp 1401 7491
imp 1152 7492
imp 1149 7493
imp 3476 6685
imp 7495 89
imp 7496 89
imp 374 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 3418 6709
imp 7506 89
imp 7507 89
imp 374 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
= 7342 1
imp 7517 89
imp 7516 7518
imp 7505 7519
imp 3473 7520
imp 1399 7521
imp 1149 7522
imp 1401 7523
all 7524
imp 3645 6743
imp 7526 89
imp 7527 89
imp 374 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 3672 6767
imp 7537 89
imp 7538 89
imp 374 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 3614 6791
imp 7548 89
imp 7549 89
imp 374 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 1882
imp 7547 7559
imp 7536 7560
imp 1397 7561
imp 1401 7562
imp 1399 7563
all 7564
all 7565
imp 3856 6823
imp 7567 89
imp 7568 89
imp 374 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 3883 6847
imp 7578 89
imp 7579 89
imp 374 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 6886
imp 7577 7589
imp 1775 7590
imp 1399 7591
imp 1397 7592
all 7593
all 7594
all 7595
imp 4068 6907
imp 7597 89
imp 7598 89
imp 374 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 6974
imp 1775 7608
imp 1773 7609
imp 1395 7610
all 7611
all 7612
all 7613
all 7614
spec 7074 1150 1999
spec 7615 1153 7616
spec 7596 1147 7617
spec 7566 549 7618
spec 7525 497 7619
spec 7494 941 7620
mp 1152 7621 1999
mp 1155 7622 1999
mp 1149 7623 1999
mp 1256 7624 1999
mp 1302 7625 1999
mp 1211 7626 1999
= 7092 1153
= 7098 1153
+ 1153 0
+ 7630 1
= 7631 1153
+ 7630 0
= 7633 1
+ 941 0
add0 941
law 7636
= 7633 7118
+ 7635 0
refl 7639
law 7640
subst 7638 7635 941 7637 7641
subst 7634 7635 941 7637 7642
subst 7632 0 5 7103 7643
subst 7629 0 17 6459 7644
subst 7628 941 127 7096 7645
subst 7090 1364 941 7646 1999
= 7131 6638
= 7136 6638
subst 6288 112 549 1999 7139
+ 0 941
+ 7651 1
= 7652 6638
+ 7651 549
= 7654 1
= 1 6638
refl 7303
law 7657
subst 7656 7303 7357 7382 7658
= 7654 7148
+ 0 549
spec 3 549 1999
+ 7661 497
refl 7663
law 7664
subst 7660 7661 549 7662 7665
subst 7655 7303 7357 7382 7666
subst 7655 7357 7303 7659 7667
subst 7653 497 1 7143 7668
subst 7649 549 112 7650 7669
subst 7648 0 242 7135 7670
subst 7130 1363 7303 7671 7159
subst 7487 1363 941 7647 7672
mp 7486 7627 7673
intro 7674
mp 2013 7675 7172
intro 7676
mp 1122 7677 7180
intro 7678
mp 6636 7679 7183
mp 89 1999 7680
intro 7681
= 7330 549
imp 3289 6652
imp 7684 89
imp 7685 89
imp 374 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
= 7332 1
imp 7695 89
imp 7694 7696
imp 3340 7697
imp 3286 7698
imp 1149 7699
imp 1152 7700
imp 1401 7701
imp 3449 6709
imp 7703 89
imp 7704 89
imp 374 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 6723
imp 7505 7714
imp 3446 7715
imp 1401 7716
imp 1149 7717
imp 1399 7718
all 7719
imp 3645 6791
imp 7721 89
imp 7722 89
imp 374 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 1882
imp 7547 7732
imp 6754 7733
imp 1399 7734
imp 1401 7735
imp 1397 7736
all 7737
all 7738
imp 6834 7589
imp 1775 7740
imp 1399 7741
imp 1395 7742
all 7743
all 7744
all 7745
spec 6982 1153 7075
spec 7746 1150 7747
spec 7739 941 7748
spec 7720 497 7749
spec 7702 549 7750
mp 1149 7751 1999
mp 1155 7752 1999
mp 1152 7753 1999
mp 1211 7754 1999
mp 1302 7755 1999
mp 1256 7756 1999
= 1 941
= 941 1
= 7092 7332
= 7098 7332
= 7631 7332
+ 7630 549
= 7763 1
= 1 7332
refl 7330
law 7766
subst 7765 7330 7316 7335 7767
= 7763 7148
+ 7635 497
refl 7770
law 7771
subst 7769 7635 941 7637 7772
subst 7764 7330 7316 7335 7773
subst 7764 7316 7330 7768 7774
subst 7762 497 5 7398 7775
subst 7761 0 17 6459 7776
subst 7760 941 127 7096 7777
subst 7090 1364 7330 7778 1999
= 7131 941
= 7136 941
= 7652 941
+ 7651 0
= 7783 1
+ 549 0
add0 549
law 7786
= 7783 7118
+ 7661 0
refl 7789
law 7790
subst 7788 7661 549 7662 7791
subst 7784 7785 549 7787 7792
subst 7782 0 1 6412 7793
subst 7781 549 112 7650 7794
subst 7780 0 242 7135 7795
subst 7130 1363 549 7796 7159
subst 7759 1363 7330 7779 7797
refl 549
law 7799
subst 7758 549 7330 7798 7800
mp 7683 7757 7801
intro 7802
mp 191 7803 7429
intro 7804
mp 6630 7805 7437
intro 7806
mp 6632 7807 1999
mp 89 1999 7808
intro 7809
mp 6633 7682 7810
intro 7811
dne 7812
intro 7813
mp 6637 7814 7463
intro 7815
mp 1346 1999 1999
intro 7817
intro 7818
mp 6622 1999 7819
intro 7820
dne 7821
mp 1346 7816 7822
intro 7823
mp 6620 1999 1999
intro 7825
intro 7826
mp 6622 1999 7827
intro 7828
dne 7829
mp 6620 7824 7830
intro 7831
mp 6623 7832 1999
mp 89 1999 7833
intro 7834
mp 6624 7485 7835
intro 7836
dne 7837
intro 7838
= 1085 0
= 127 1
imp 7841 1775
imp 7842 89
imp 7843 89
imp 7449 89
imp 1121 7845
imp 7846 89
imp 7844 7847
imp 7840 7848
imp 6006 7849
= 771 1
* 242 5
= 7852 0
= 242 1
imp 7854 1754
imp 7855 89
imp 7856 89
imp 1771 187
imp 7858 89
imp 7857 7859
imp 7853 7860
imp 7851 7861
all 7862
spec 1764 112 1999
spec 7863 17 7864
spec 7850 549 7865
mp 1344 7866 1999
mp 1345 7867 1999
mp 6629 7839 7868
intro 7869
mp 6615 1999 1999
intro 7871
intro 7872
mp 6617 1999 7873
intro 7874
dne 7875
mp 6615 7870 7876
intro 7877
mp 1771 1999 1999
intro 7879
intro 7880
mp 6617 1999 7881
intro 7882
dne 7883
mp 1771 7878 7884
intro 7885
mp 6614 1999 1999
mp 6618 7886 7887
mp 89 1999 7888
intro 7889
= 7092 941
subst 6326 127 0 1999 7095
+ 2 17
= 7893 941
subst 7782 0 5 7103 7793
subst 7894 549 17 7100 7895
subst 7891 0 127 7892 7896
subst 7090 1364 549 7897 1999
= 7131 7332
subst 6351 242 941 1999 7134
+ 7097 5
= 7901 7332
subst 7762 497 1 7143 7775
subst 7902 0 112 7140 7903
subst 7899 941 242 7900 7904
subst 7130 1363 7330 7905 7159
subst 7695 1363 549 7898 7906
mp 7683 7757 7907
intro 7908
mp 2013 7909 7172
intro 7910
mp 1122 7911 7180
intro 7912
mp 6636 7913 7183
mp 89 1999 7914
intro 7915
= 1 1153
= 1153 1
= 7092 6638
= 7893 6638
subst 7653 497 5 7398 7668
subst 7920 549 17 7100 7921
subst 7919 0 127 7892 7922
subst 7090 1364 7303 7923 1999
= 7131 1153
= 7901 1153
subst 7632 0 1 6412 7643
subst 7926 0 112 7140 7927
subst 7925 941 242 7900 7928
subst 7130 1363 941 7929 7159
subst 7918 1363 7303 7924 7930
refl 941
law 7932
subst 7917 941 7303 7931 7933
mp 7486 7627 7934
intro 7935
mp 191 7936 7429
intro 7937
mp 6630 7938 7437
intro 7939
mp 6632 7940 1999
mp 89 1999 7941
intro 7942
mp 6633 7916 7943
intro 7944
dne 7945
intro 7946
mp 6637 7947 7463
intro 7948
mp 6625 7949 7471
intro 7950
mp 1774 7951 7479
intro 7952
mp 6628 7953 7482
mp 89 1999 7954
intro 7955
= 7092 0
= 7893 0
subst 7405 0 5 7103 7412
subst 7958 0 17 6459 7959
subst 7957 0 127 7892 7960
subst 7090 1364 0 7961 1999
= 7131 7264
= 7901 7264
subst 7397 497 1 7143 7353
subst 7964 549 112 7650 7965
subst 7963 941 242 7900 7966
subst 7130 1363 7299 7967 7159
subst 7311 1363 0 7962 7968
mp 7391 7394 7969
mp 7269 7390 7970
mp 7195 7263 7971
mp 7190 7191 7972
intro 7973
mp 2013 7974 7172
intro 7975
mp 1122 7976 7180
intro 7977
mp 6636 7978 7183
mp 89 1999 7979
intro 7980
= 7092 549
= 7893 549
subst 7142 497 5 7398 7154
subst 7983 0 17 6459 7984
subst 7982 0 127 7892 7985
subst 7090 1364 497 7986 1999
= 7131 6664
= 7901 6664
subst 7102 0 1 6412 7125
subst 7989 549 112 7650 7990
subst 7988 941 242 7900 7991
subst 7130 1363 6638 7992 7159
subst 6665 1363 497 7987 7993
mp 6639 7086 7994
intro 7995
mp 191 7996 7429
intro 7997
mp 6630 7998 7437
intro 7999
mp 6632 8000 1999
mp 89 1999 8001
intro 8002
mp 6633 7981 8003
intro 8004
dne 8005
intro 8006
mp 6637 8007 7463
intro 8008
mp 1346 8009 7822
intro 8010
mp 6620 8011 7830
intro 8012
mp 6623 8013 1999
mp 89 1999 8014
intro 8015
mp 6624 7956 8016
intro 8017
dne 8018
intro 8019
mp 6629 8020 7868
intro 8021
mp 1121 1999 1999
intro 8023
intro 8024
mp 6612 1999 8025
intro 8026
dne 8027
mp 1121 8022 8028
intro 8029
mp 6611 1999 1999
intro 8031
intro 8032
mp 6612 1999 8033
intro 8034
dne 8035
mp 6611 8030 8036
intro 8037
mp 6613 8038 1999
mp 89 1999 8039
intro 8040
mp 6614 7890 8041
intro 8042
dne 8043
intro 8044
+ 379 242
= 8046 1
* 379 242
= 8048 0
= 379 1
imp 8050 1772
imp 8051 89
imp 8052 89
imp 7854 89
imp 1335 8054
imp 8055 89
imp 8053 8056
imp 8049 8057
imp 8047 8058
+ 497 5
= 8060 1
* 497 5
= 8062 0
= 497 1
imp 8064 1754
imp 8065 89
imp 8066 89
imp 2226 187
imp 8068 89
imp 8067 8069
imp 8063 8070
imp 8061 8071
all 8072
spec 1764 242 1999
spec 8073 127 8074
spec 8059 941 8075
mp 1332 8076 1999
mp 1334 8077 1999
mp 6619 8045 8078
intro 8079
mp 1355 1999 1999
intro 8081
intro 8082
mp 1357 1999 8083
intro 8084
dne 8085
mp 1355 8080 8086
intro 8087
mp 1133 1999 1999
intro 8089
intro 8090
mp 1357 1999 8091
intro 8092
dne 8093
mp 1133 8088 8094
intro 8095
mp 1358 1999 1999
intro 8097
intro 8098
mp 1360 1999 8099
intro 8100
dne 8101
mp 1358 8096 8102
intro 8103
mp 1354 1999 1999
intro 8105
intro 8106
mp 1360 1999 8107
intro 8108
dne 8109
mp 1354 8104 8110
intro 8111
mp 1361 8112 1999
intro 8113
mp 1347 1999 1999
intro 8115
intro 8116
mp 1349 1999 8117
intro 8118
dne 8119
mp 1347 8114 8120
intro 8121
mp 1345 1999 1999
intro 8123
intro 8124
mp 1349 1999 8125
intro 8126
dne 8127
mp 1345 8122 8128
intro 8129
mp 1350 1999 1999
intro 8131
intro 8132
mp 1352 1999 8133
intro 8134
dne 8135
mp 1350 8130 8136
intro 8137
mp 1344 1999 1999
intro 8139
intro 8140
mp 1352 1999 8141
intro 8142
dne 8143
mp 1344 8138 8144
intro 8145
mp 1353 8146 1999
intro 8147
mp 1336 1999 1999
intro 8149
intro 8150
mp 1338 1999 8151
intro 8152
dne 8153
mp 1336 8148 8154
intro 8155
mp 1334 1999 1999
intro 8157
intro 8158
mp 1338 1999 8159
intro 8160
dne 8161
mp 1334 8156 8162
intro 8163
mp 1339 1999 1999
intro 8165
intro 8166
mp 1341 1999 8167
intro 8168
dne 8169
mp 1339 8164 8170
intro 8171
mp 1332 1999 1999
intro 8173
intro 8174
mp 1341 1999 8175
intro 8176
dne 8177
mp 1332 8172 8178
intro 8179
mp 1342 8180 1999
intro 8181
intro 8182
intro 8183
intro 8184
intro 8185
intro 8186
intro 8187
intro 8188
intro 8189
intro 8190
intro 8191
gen 8192
gen 8193
gen 8194
gen 8195
gen 8196
gen 8197
gen 8198
gen 8199
gen 8200
gen 8201
gen 8202
gen 8203
gen 8204
intro 8205
gen 8206
mp 1896 6610 8207
intro 8208
imp 544 224
all 8210
imp 1767 8211
all 8212
imp 427 224
all 8214
ind 1767
imp 378 513
all 8217
all 8218
imp 8219 416
imp 8220 89
imp 8221 89
imp 374 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 428
spec 430 5 1999
spec 8231 1 8232
mp 427 8233 1999
subst 6409 1 51 8234 6411
spec 92 51 1999
subst 224 51 1 8235 8236
intro 8237
gen 8238
mp 8215 8216 8239
= 169 1311
imp 8241 89
all 8242
imp 8243 89
imp 8244 565
all 8245
all 8246
s 243
* 8248 5
s 8249
= 403 8250
imp 8251 89
all 8252
imp 8253 89
* 1 8250
+ 8255 112
= 17 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8254 8261
imp 8262 89
imp 8263 89
imp 8247 8264
imp 8265 89
imp 8266 89
imp 374 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
= 169 549
imp 8276 89
all 8277
imp 8278 89
imp 8279 1037
all 8280
all 8281
* 492 5
s 8283
= 403 8284
imp 8285 89
all 8286
imp 8287 89
* 1 8284
+ 8289 112
= 17 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8288 8295
imp 8296 89
imp 8297 89
imp 8282 8298
imp 8299 89
imp 8300 89
imp 374 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
* 1 127
= 5 8310
imp 8311 89
imp 8309 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8275 8317
imp 496 1037
all 8319
all 8320
imp 8321 533
imp 8322 89
imp 8323 89
imp 374 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 548 1795
all 8333
all 8334
imp 8335 584
imp 8336 89
imp 8337 89
imp 374 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
* 1 242
= 5 8347
imp 8348 89
imp 8346 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8332 8354
all 8355
spec 606 17 1999
spec 8356 5 8357
spec 8318 1 8358
mp 544 8359 1999
mp 597 1999 1999
intro 8361
intro 8362
mp 599 1999 8363
intro 8364
dne 8365
subst 1930 5 596 8366 6404
spec 231 1 1999
spec 230 112 8368
imp 8309 224
spec 8370 1 1999
mp 595 1999 1999
intro 8372
intro 8373
mp 599 1999 8374
intro 8375
dne 8376
mp 595 8371 8377
mp 224 8369 8378
mp 675 8379 1999
subst 224 596 5 8367 8380
mp 220 1999 8381
intro 8382
gen 8383
mp 602 8360 8384
intro 8385
dne 8386
intro 8387
gen 8388
intro 8389
gen 8390
mp 8213 8240 8391
intro 8392
gen 8393
mp 1770 8209 8394
intro 8395
= 112 113
= 1 2082
refl 2073
law 8399
subst 8398 2073 17 5982 8400
subst 8397 0 5 7103 8401
subst 7449 18 1 1999 8402
mp 1753 1999 8403
mp 1122 8404 1999
intro 8405
mp 1756 1999 8406
intro 8407
dne 8408
intro 8409
= 0 69
= 216 664
imp 8412 89
all 8413
imp 8414 89
spec 5940 69 5941
= 216 6320
imp 8417 89
all 8418
imp 8419 89
imp 224 8420
imp 675 8421
spec 231 17 1999
spec 8422 5 8423
imp 6430 89
= 2 112
imp 8426 89
all 8427
imp 8428 89
spec 6275 17 6276
spec 97 17 1999
mp 8429 8430 8431
subst 191 0 17 1999 5974
mp 1346 1999 8433
intro 8434
mp 8425 8432 8435
mp 789 8424 8436
= 0 5
imp 8438 89
= 2 17
imp 8440 89
all 8441
imp 8442 89
spec 6275 5 6276
spec 97 5 1999
mp 8443 8444 8445
subst 191 0 5 1999 5974
mp 1122 1999 8447
intro 8448
mp 8439 8446 8449
mp 220 8437 8450
mp 8415 8416 8451
= 1 664
refl 69
law 8454
subst 8453 69 0 1999 8455
mp 8411 8452 8456
intro 8457
dne 8458
mp 1122 8410 8459
mp 1759 1999 8460
intro 8461
= 17 42
+ 0 17
= 1 8464
refl 6009
law 8466
subst 8465 6009 5 6010 8467
subst 8463 0 17 6459 8468
subst 1753 18 1 1999 8469
mp 104 7817 8470
intro 8471
mp 1759 1999 8472
intro 8473
mp 6621 8462 8474
intro 8475
dne 8476
intro 8477
intro 8478
intro 8479
gen 8480
gen 8481
gen 8482
mp 1765 8396 8483
intro 8484
+ 1066 1707
* 1153 1065
= 8486 8487
* 1066 1707
= 8489 0
= 1707 0
imp 1335 8491
imp 8492 89
imp 8490 8493
imp 8494 89
imp 8495 89
imp 8488 8496
imp 8497 89
+ 1705 1710
* 1150 1704
= 8499 8500
* 1705 1710
= 8502 0
= 1710 0
imp 1335 8504
imp 8505 89
imp 8503 8506
imp 8507 89
imp 8508 89
imp 8501 8509
imp 8510 89
+ 1703 1709
* 1147 1702
= 8512 8513
* 1703 1709
= 8515 0
= 1709 0
imp 1335 8517
imp 8518 89
imp 8516 8519
imp 8520 89
imp 8521 89
imp 8514 8522
imp 8523 89
* 1549 1593
* 1503 8525
* 5 8526
s 8527
+ 8528 1
= 8529 385
imp 8530 89
all 8531
imp 8532 89
+ 390 8527
= 127 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8533 8539
imp 8540 89
imp 309 8541
imp 1406 8542
all 8543
all 8544
* 1147 1150
* 1304 8546
s 8547
+ 8548 1
= 8549 1432
imp 8550 89
all 8551
imp 8552 89
+ 1437 8547
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 8561 89
imp 8545 8562
imp 8563 89
imp 8564 89
imp 374 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
* 1549 1156
* 1429 8574
* 5 8575
s 8576
+ 8577 1
= 8578 385
imp 8579 89
all 8580
imp 8581 89
+ 390 8576
= 127 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8582 8588
imp 8589 89
imp 309 8590
imp 1406 8591
all 8592
all 8593
* 1147 1153
* 1319 8595
s 8596
+ 8597 1
= 8598 1432
imp 8599 89
all 8600
imp 8601 89
+ 1437 8596
= 17 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8602 8608
imp 8609 89
imp 8610 89
imp 8594 8611
imp 8612 89
imp 8613 89
imp 374 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
* 1593 1156
* 1407 8623
* 5 8624
s 8625
+ 8626 1
= 8627 385
imp 8628 89
all 8629
imp 8630 89
+ 390 8625
= 127 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8631 8637
imp 8638 89
imp 309 8639
imp 1406 8640
all 8641
all 8642
* 1150 1153
* 1257 8644
s 8645
+ 8646 1
= 8647 1432
imp 8648 89
all 8649
imp 8650 89
+ 1437 8645
= 17 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8651 8657
imp 8658 89
imp 8659 89
imp 8643 8660
imp 8661 89
imp 8662 89
imp 374 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
* 1257 1319
* 1183 8672
= 8673 0
imp 8674 89
* 1257 1304
* 1161 8676
= 8677 0
imp 8678 89
* 1319 1304
* 1156 8680
= 8681 0
imp 8682 89
* 1593 8672
= 8684 0
imp 8685 89
* 1183 1319
* 1156 8687
= 8688 0
imp 8689 89
* 1183 1257
* 1161 8691
= 8692 0
imp 8693 89
* 1402 8525
* 5 8695
s 8696
+ 8697 1
= 8698 385
imp 8699 89
all 8700
imp 8701 89
+ 390 8696
= 127 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8702 8708
imp 8709 89
imp 309 8710
imp 4334 8711
all 8712
all 8713
* 1183 8546
s 8715
+ 8716 1
= 8717 4356
imp 8718 89
all 8719
imp 8720 89
+ 4361 8715
= 17 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8721 8727
imp 8728 89
imp 8729 89
imp 8714 8730
imp 8731 89
imp 8732 89
imp 374 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
* 1503 1593
* 1407 8742
* 5 8743
s 8744
+ 8745 1
= 8746 385
imp 8747 89
all 8748
imp 8749 89
+ 390 8744
= 127 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8750 8756
imp 8757 89
imp 309 8758
imp 4334 8759
all 8760
all 8761
* 1304 1150
* 1257 8763
s 8764
+ 8765 1
= 8766 4356
imp 8767 89
all 8768
imp 8769 89
+ 4361 8764
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8770 8776
imp 8777 89
imp 8778 89
imp 8762 8779
imp 8780 89
imp 8781 89
imp 374 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
* 1503 1549
* 1429 8791
* 5 8792
s 8793
+ 8794 1
= 8795 385
imp 8796 89
all 8797
imp 8798 89
+ 390 8793
= 127 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8799 8805
imp 8806 89
imp 309 8807
imp 4334 8808
all 8809
all 8810
* 1304 1147
* 1319 8812
s 8813
+ 8814 1
= 8815 4356
imp 8816 89
all 8817
imp 8818 89
+ 4361 8813
= 17 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8819 8825
imp 8826 89
imp 8827 89
imp 8811 8828
imp 8829 89
imp 8830 89
imp 374 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
= 497 1549
imp 1303 8840
= 2451 358
imp 8842 89
all 8843
imp 8844 89
+ 1317 549
= 8846 1503
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8845 8851
imp 8852 89
imp 1310 8853
imp 8854 89
imp 8841 8855
imp 8856 89
* 379 1065
* 242 1065
+ 8858 8859
* 1304 1065
= 8860 8861
* 8858 8859
= 8863 0
= 8859 0
imp 2226 8865
imp 8866 89
imp 8864 8867
imp 8868 89
imp 8869 89
imp 8862 8870
imp 8871 89
* 1153 549
* 127 8873
* 112 8873
+ 8874 8875
* 1147 8873
= 8876 8877
* 8874 8875
= 8879 0
= 8875 0
imp 2226 8881
imp 8882 89
imp 8880 8883
imp 8884 89
imp 8885 89
imp 8878 8886
imp 8887 89
* 1153 941
* 17 8889
+ 8890 1
* 1150 8889
= 8891 8892
* 8890 1
= 8894 0
imp 2226 191
imp 8896 89
imp 8895 8897
imp 8898 89
imp 8899 89
imp 8893 8900
imp 8901 89
+ 8858 8874
+ 8903 1
+ 8859 8875
+ 8905 8890
= 8904 8906
imp 8907 89
imp 8902 8908
imp 8888 8909
imp 8872 8910
imp 8857 8911
imp 8839 8912
imp 8790 8913
imp 8741 8914
imp 8694 8915
imp 8690 8916
imp 8686 8917
* 1549 8691
= 8919 0
imp 8920 89
* 1161 1257
* 1593 8922
= 8923 0
imp 8924 89
* 1161 1183
* 1156 8926
= 8927 0
imp 8928 89
* 4330 8791
* 5 8930
s 8931
+ 8932 1
= 8933 385
imp 8934 89
all 8935
imp 8936 89
+ 390 8931
= 127 8938
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
imp 8937 8943
imp 8944 89
imp 309 8945
imp 4555 8946
all 8947
all 8948
* 1161 8812
s 8950
+ 8951 1
= 8952 4577
imp 8953 89
all 8954
imp 8955 89
+ 4582 8950
= 17 8957
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8956 8962
imp 8963 89
imp 8964 89
imp 8949 8965
imp 8966 89
imp 8967 89
imp 374 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
* 1429 1549
* 1402 8977
* 5 8978
s 8979
+ 8980 1
= 8981 385
imp 8982 89
all 8983
imp 8984 89
+ 390 8979
= 127 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8985 8991
imp 8992 89
imp 309 8993
imp 4555 8994
all 8995
all 8996
* 1319 1147
* 1183 8998
s 8999
+ 9000 1
= 9001 4577
imp 9002 89
all 9003
imp 9004 89
+ 4582 8999
= 17 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9005 9011
imp 9012 89
imp 9013 89
imp 8997 9014
imp 9015 89
imp 9016 89
imp 374 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
* 1429 1503
* 1407 9026
* 5 9027
s 9028
+ 9029 1
= 9030 385
imp 9031 89
all 9032
imp 9033 89
+ 390 9028
= 127 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
imp 309 9042
imp 4555 9043
all 9044
all 9045
* 1257 8680
s 9047
+ 9048 1
= 9049 4577
imp 9050 89
all 9051
imp 9052 89
+ 4582 9047
= 17 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9053 9059
imp 9060 89
imp 9061 89
imp 9046 9062
imp 9063 89
imp 9064 89
imp 374 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
= 549 1503
imp 1303 9074
= 2648 358
imp 9076 89
all 9077
imp 9078 89
+ 1317 941
= 9080 1429
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9079 9085
imp 9086 89
imp 1310 9087
imp 9088 89
imp 9075 9089
imp 9090 89
* 497 8889
* 379 8889
+ 9092 9093
* 1319 8889
= 9094 9095
* 9092 9093
= 9097 0
= 9093 0
imp 2425 9099
imp 9100 89
imp 9098 9101
imp 9102 89
imp 9103 89
imp 9096 9104
imp 9105 89
* 1150 941
* 242 9107
* 127 9107
+ 9108 9109
* 1304 9107
= 9110 9111
* 9108 9109
= 9113 0
= 9109 0
imp 2425 9115
imp 9116 89
imp 9114 9117
imp 9118 89
imp 9119 89
imp 9112 9120
imp 9121 89
* 1147 8644
= 8 9123
imp 2425 191
imp 9125 89
imp 1133 9126
imp 9127 89
imp 9128 89
imp 9124 9129
imp 9130 89
+ 9092 9108
+ 9132 1
+ 9093 9109
+ 9134 5
= 9133 9135
imp 9136 89
imp 9131 9137
imp 9122 9138
imp 9106 9139
imp 9091 9140
imp 9073 9141
imp 9025 9142
imp 8976 9143
imp 8929 9144
imp 8925 9145
imp 8921 9146
all 9147
* 1503 8926
= 9149 0
imp 9150 89
* 1156 1183
* 1549 9152
= 9153 0
imp 9154 89
* 1156 1161
* 1593 9156
= 9157 0
imp 9158 89
* 4551 9026
* 5 9160
s 9161
+ 9162 1
= 9163 385
imp 9164 89
all 9165
imp 9166 89
+ 390 9161
= 127 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9167 9173
imp 9174 89
imp 309 9175
imp 4780 9176
all 9177
all 9178
s 8681
+ 9180 1
= 9181 4802
imp 9182 89
all 9183
imp 9184 89
+ 4807 8681
= 17 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
imp 9193 89
imp 9179 9194
imp 9195 89
imp 9196 89
imp 374 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
* 1407 1503
* 4330 9206
* 5 9207
s 9208
+ 9209 1
= 9210 385
imp 9211 89
all 9212
imp 9213 89
+ 390 9208
= 127 9215
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9214 9220
imp 9221 89
imp 309 9222
imp 4780 9223
all 9224
all 9225
s 8677
+ 9227 1
= 9228 4802
imp 9229 89
all 9230
imp 9231 89
+ 4807 8677
= 17 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 9232 9238
imp 9239 89
imp 9240 89
imp 9226 9241
imp 9242 89
imp 9243 89
imp 374 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
* 1407 1429
* 1402 9253
* 5 9254
s 9255
+ 9256 1
= 9257 385
imp 9258 89
all 9259
imp 9260 89
+ 390 9255
= 127 9262
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 9261 9267
imp 9268 89
imp 309 9269
imp 4780 9270
all 9271
all 9272
s 8673
+ 9274 1
= 9275 4802
imp 9276 89
all 9277
imp 9278 89
+ 4807 8673
= 17 9280
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 9279 9285
imp 9286 89
imp 9287 89
imp 9273 9288
imp 9289 89
imp 9290 89
imp 374 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
= 941 1429
imp 1303 9300
= 1278 358
imp 9302 89
all 9303
imp 9304 89
+ 1317 1153
= 9306 1407
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 1310 9313
imp 9314 89
imp 9301 9315
imp 9316 89
* 549 8644
* 497 8644
+ 9318 9319
= 9320 8645
* 9318 9319
= 9322 0
= 9319 0
imp 2623 9324
imp 9325 89
imp 9323 9326
imp 9327 89
imp 9328 89
imp 9321 9329
imp 9330 89
* 379 8595
+ 9332 17
= 9333 8596
* 9332 17
= 9335 0
imp 2623 1346
imp 9337 89
imp 9336 9338
imp 9339 89
imp 9340 89
imp 9334 9341
imp 9342 89
= 8 8547
imp 2623 191
imp 9345 89
imp 1133 9346
imp 9347 89
imp 9348 89
imp 9344 9349
imp 9350 89
+ 9318 9332
+ 9352 1
+ 9319 17
+ 9354 5
= 9353 9355
imp 9356 89
imp 9351 9357
imp 9343 9358
imp 9331 9359
imp 9317 9360
imp 9299 9361
imp 9252 9362
imp 9205 9363
imp 9159 9364
imp 9155 9365
imp 9151 9366
all 9367
all 9368
* 1429 9156
= 9370 0
imp 9371 89
* 1593 1161
* 1503 9373
= 9374 0
imp 9375 89
* 1549 8623
= 9377 0
imp 9378 89
* 4776 9253
* 5 9380
s 9381
+ 9382 1
= 9383 385
imp 9384 89
all 9385
imp 9386 89
+ 390 9381
= 127 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9387 9393
imp 9394 89
imp 309 9395
imp 5009 9396
all 9397
all 9398
s 8684
+ 9400 1
= 9401 5031
imp 9402 89
all 9403
imp 9404 89
+ 5036 8684
= 17 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9405 9411
imp 9412 89
imp 9413 89
imp 9399 9414
imp 9415 89
imp 9416 89
imp 374 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
* 1402 1429
* 4551 9426
* 5 9427
s 9428
+ 9429 1
= 9430 385
imp 9431 89
all 9432
imp 9433 89
+ 390 9428
= 127 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9434 9440
imp 9441 89
imp 309 9442
imp 5009 9443
all 9444
all 9445
s 8688
+ 9447 1
= 9448 5031
imp 9449 89
all 9450
imp 9451 89
+ 5036 8688
= 17 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9452 9458
imp 9459 89
imp 9460 89
imp 9446 9461
imp 9462 89
imp 9463 89
imp 374 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
* 1402 1407
* 4330 9473
* 5 9474
s 9475
+ 9476 1
= 9477 385
imp 9478 89
all 9479
imp 9480 89
+ 390 9475
= 127 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9481 9487
imp 9488 89
imp 309 9489
imp 5009 9490
all 9491
all 9492
s 8692
+ 9494 1
= 9495 5031
imp 9496 89
all 9497
imp 9498 89
+ 5036 8692
= 17 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9499 9505
imp 9506 89
imp 9507 89
imp 9493 9508
imp 9509 89
imp 9510 89
imp 374 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
= 1153 1407
imp 1303 9520
= 1232 358
imp 9522 89
all 9523
imp 9524 89
+ 1317 1150
= 9526 1402
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 9525 9531
imp 9532 89
imp 1310 9533
imp 9534 89
imp 9521 9535
imp 9536 89
* 941 8546
* 549 8546
+ 9538 9539
= 9540 8715
* 9538 9539
= 9542 0
= 9539 0
imp 1154 9544
imp 9545 89
imp 9543 9546
imp 9547 89
imp 9548 89
imp 9541 9549
imp 9550 89
= 1343 8764
imp 1154 1346
imp 9553 89
imp 1345 9554
imp 9555 89
imp 9556 89
imp 9552 9557
imp 9558 89
= 8 8813
imp 1154 191
imp 9561 89
imp 1133 9562
imp 9563 89
imp 9564 89
imp 9560 9565
imp 9566 89
+ 9538 112
+ 9568 1
+ 9539 17
+ 9570 5
= 9569 9571
imp 9572 89
imp 9567 9573
imp 9559 9574
imp 9551 9575
imp 9537 9576
imp 9519 9577
imp 9472 9578
imp 9425 9579
imp 9379 9580
imp 9376 9581
imp 9372 9582
all 9583
all 9584
all 9585
= 8624 0
imp 9587 89
= 8575 0
imp 9589 89
= 8526 0
imp 9591 89
* 5005 9473
* 5 9593
s 9594
+ 9595 1
= 9596 385
imp 9597 89
all 9598
imp 9599 89
+ 390 9594
= 127 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
imp 309 9608
imp 5239 9609
all 9610
all 9611
s 8919
+ 9613 1
= 9614 5261
imp 9615 89
all 9616
imp 9617 89
+ 5266 8919
= 17 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9618 9624
imp 9625 89
imp 9626 89
imp 9612 9627
imp 9628 89
imp 9629 89
imp 374 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
* 4330 1407
* 4776 9639
* 5 9640
s 9641
+ 9642 1
= 9643 385
imp 9644 89
all 9645
imp 9646 89
+ 390 9641
= 127 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9647 9653
imp 9654 89
imp 309 9655
imp 5239 9656
all 9657
all 9658
s 8923
+ 9660 1
= 9661 5261
imp 9662 89
all 9663
imp 9664 89
+ 5266 8923
= 17 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9665 9671
imp 9672 89
imp 9673 89
imp 9659 9674
imp 9675 89
imp 9676 89
imp 374 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
* 4330 1402
* 4551 9686
* 5 9687
s 9688
+ 9689 1
= 9690 385
imp 9691 89
all 9692
imp 9693 89
+ 390 9688
= 127 9695
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
imp 9694 9700
imp 9701 89
imp 309 9702
imp 5239 9703
all 9704
all 9705
s 8927
+ 9707 1
= 9708 5261
imp 9709 89
all 9710
imp 9711 89
+ 5266 8927
= 17 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9712 9718
imp 9719 89
imp 9720 89
imp 9706 9721
imp 9722 89
imp 9723 89
imp 374 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
= 1150 1402
imp 1303 9733
= 1182 358
imp 9735 89
all 9736
imp 9737 89
+ 1317 1147
= 9739 4330
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9738 9744
imp 9745 89
imp 1310 9746
imp 9747 89
imp 9734 9748
imp 9749 89
* 1153 8812
+ 9751 127
= 9752 8950
* 9751 127
= 9754 0
imp 1151 1121
imp 9756 89
imp 9755 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
= 1343 8999
imp 1151 1346
imp 9764 89
imp 1345 9765
imp 9766 89
imp 9767 89
imp 9763 9768
imp 9769 89
= 8 9047
imp 1151 191
imp 9772 89
imp 1133 9773
imp 9774 89
imp 9775 89
imp 9771 9776
imp 9777 89
+ 9751 112
+ 9779 1
= 9780 1364
imp 9781 89
imp 9778 9782
imp 9770 9783
imp 9762 9784
imp 9750 9785
imp 9732 9786
imp 9685 9787
imp 9638 9788
imp 9592 9789
imp 9590 9790
imp 9588 9791
all 9792
all 9793
all 9794
all 9795
= 8695 0
imp 9797 89
= 8743 0
imp 9799 89
= 8792 0
imp 9801 89
* 5235 9686
* 5 9803
s 9804
+ 9805 1
= 9806 385
imp 9807 89
all 9808
imp 9809 89
+ 390 9804
= 127 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9810 9816
imp 9817 89
imp 309 9818
imp 5470 9819
all 9820
all 9821
s 9149
+ 9823 1
= 9824 5492
imp 9825 89
all 9826
imp 9827 89
+ 5497 9149
= 17 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9828 9834
imp 9835 89
imp 9836 89
imp 9822 9837
imp 9838 89
imp 9839 89
imp 374 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
* 4551 1402
* 5005 9849
* 5 9850
s 9851
+ 9852 1
= 9853 385
imp 9854 89
all 9855
imp 9856 89
+ 390 9851
= 127 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9857 9863
imp 9864 89
imp 309 9865
imp 5470 9866
all 9867
all 9868
s 9153
+ 9870 1
= 9871 5492
imp 9872 89
all 9873
imp 9874 89
+ 5497 9153
= 17 9876
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
imp 9875 9881
imp 9882 89
imp 9883 89
imp 9869 9884
imp 9885 89
imp 9886 89
imp 374 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
* 4551 4330
* 4776 9896
* 5 9897
s 9898
+ 9899 1
= 9900 385
imp 9901 89
all 9902
imp 9903 89
+ 390 9898
= 127 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9904 9910
imp 9911 89
imp 309 9912
imp 5470 9913
all 9914
all 9915
s 9157
+ 9917 1
= 9918 5492
imp 9919 89
all 9920
imp 9921 89
+ 5497 9157
= 17 9923
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
imp 9930 89
imp 9916 9931
imp 9932 89
imp 9933 89
imp 374 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
= 1147 4330
imp 1303 9943
= 1524 358
imp 9945 89
all 9946
imp 9947 89
+ 1317 1304
= 9949 4551
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 9948 9954
imp 9955 89
imp 1310 9956
imp 9957 89
imp 9944 9958
imp 9959 89
= 1331 8681
imp 1148 1121
imp 9962 89
imp 1334 9963
imp 9964 89
imp 9965 89
imp 9961 9966
imp 9967 89
= 1343 8677
imp 1148 1346
imp 9970 89
imp 1345 9971
imp 9972 89
imp 9973 89
imp 9969 9974
imp 9975 89
= 8 8673
imp 1148 191
imp 9978 89
imp 1133 9979
imp 9980 89
imp 9981 89
imp 9977 9982
imp 9983 89
imp 9984 1366
imp 9976 9985
imp 9968 9986
imp 9960 9987
imp 9942 9988
imp 9895 9989
imp 9848 9990
imp 9802 9991
imp 9800 9992
imp 9798 9993
all 9994
all 9995
all 9996
all 9997
all 9998
= 8930 0
imp 10000 89
= 8978 0
imp 10002 89
= 9027 0
imp 10004 89
* 5466 9896
* 5 10006
s 10007
+ 10008 1
= 10009 385
imp 10010 89
all 10011
imp 10012 89
+ 390 10007
= 127 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10013 10019
imp 10020 89
imp 309 10021
imp 5700 10022
all 10023
all 10024
s 9370
+ 10026 1
= 10027 5706
imp 10028 89
all 10029
imp 10030 89
+ 5711 9370
= 17 10032
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
imp 10031 10037
imp 10038 89
imp 10039 89
imp 10025 10040
imp 10041 89
imp 10042 89
imp 374 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
* 4776 4330
* 5235 10052
* 5 10053
s 10054
+ 10055 1
= 10056 385
imp 10057 89
all 10058
imp 10059 89
+ 390 10054
= 127 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10060 10066
imp 10067 89
imp 309 10068
imp 5700 10069
all 10070
all 10071
s 9374
+ 10073 1
= 10074 5706
imp 10075 89
all 10076
imp 10077 89
+ 5711 9374
= 17 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10078 10084
imp 10085 89
imp 10086 89
imp 10072 10087
imp 10088 89
imp 10089 89
imp 374 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
* 4776 4551
* 5005 10099
* 5 10100
s 10101
+ 10102 1
= 10103 385
imp 10104 89
all 10105
imp 10106 89
+ 390 10101
= 127 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10107 10113
imp 10114 89
imp 309 10115
imp 5700 10116
all 10117
all 10118
s 9377
+ 10120 1
= 10121 5706
imp 10122 89
all 10123
imp 10124 89
+ 5711 9377
= 17 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10125 10131
imp 10132 89
imp 10133 89
imp 10119 10134
imp 10135 89
imp 10136 89
imp 374 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
= 1331 8684
imp 10146 1340
imp 10147 89
= 1343 8688
imp 10149 1351
imp 10150 89
= 8 8692
imp 10152 1359
imp 10153 89
imp 10154 1366
imp 10151 10155
imp 10148 10156
imp 5879 10157
imp 10145 10158
imp 10098 10159
imp 10051 10160
imp 10005 10161
imp 10003 10162
imp 10001 10163
all 10164
all 10165
all 10166
all 10167
all 10168
all 10169
= 9160 0
imp 10171 89
= 9207 0
imp 10173 89
= 9254 0
imp 10175 89
v n32
= 169 10177
imp 10178 89
all 10179
imp 10180 89
* 5696 10099
* 5 10182
s 10183
+ 10184 1
= 10185 385
imp 10186 89
all 10187
imp 10188 89
+ 390 10183
= 127 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10189 10195
imp 10196 89
imp 309 10197
imp 10181 10198
all 10199
all 10200
s 8624
+ 10202 1
s 5466
* 10204 5
s 10205
= 10203 10206
imp 10207 89
all 10208
imp 10209 89
* 1 10206
+ 10211 8624
= 17 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 10210 10217
imp 10218 89
imp 10219 89
imp 10201 10220
imp 10221 89
imp 10222 89
imp 374 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
* 5005 4551
* 5466 10232
* 5 10233
s 10234
+ 10235 1
= 10236 385
imp 10237 89
all 10238
imp 10239 89
+ 390 10234
= 127 10241
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 10240 10246
imp 10247 89
imp 309 10248
imp 10181 10249
all 10250
all 10251
s 8575
+ 10253 1
= 10254 10206
imp 10255 89
all 10256
imp 10257 89
+ 10211 8575
= 17 10259
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
imp 10258 10264
imp 10265 89
imp 10266 89
imp 10252 10267
imp 10268 89
imp 10269 89
imp 374 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
* 5005 4776
* 5235 10279
* 5 10280
s 10281
+ 10282 1
= 10283 385
imp 10284 89
all 10285
imp 10286 89
+ 390 10281
= 127 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10287 10293
imp 10294 89
imp 309 10295
imp 10181 10296
all 10297
all 10298
= 1278 10206
imp 10300 89
all 10301
imp 10302 89
+ 10211 1153
= 17 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10303 10309
imp 10310 89
imp 10311 89
imp 10299 10312
imp 10313 89
imp 10314 89
imp 374 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
= 379 4776
imp 1303 10324
= 1318 5005
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 1316 10330
imp 10331 89
imp 1310 10332
imp 10333 89
imp 10325 10334
imp 10335 89
= 1331 8919
imp 10337 1340
imp 10338 89
= 1343 8923
imp 10340 1351
imp 10341 89
imp 10342 1367
imp 10339 10343
imp 10336 10344
imp 10323 10345
imp 10278 10346
imp 10231 10347
imp 10176 10348
imp 10174 10349
imp 10172 10350
all 10351
all 10352
all 10353
all 10354
all 10355
all 10356
all 10357
= 9380 0
imp 10359 89
= 9427 0
imp 10361 89
= 9474 0
imp 10363 89
v n33
= 169 10365
imp 10366 89
all 10367
imp 10368 89
* 10177 10279
* 5 10370
s 10371
+ 10372 1
= 10373 385
imp 10374 89
all 10375
imp 10376 89
+ 390 10371
= 127 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10377 10383
imp 10384 89
imp 309 10385
imp 10369 10386
all 10387
all 10388
s 8695
+ 10390 1
s 5696
* 10392 5
s 10393
= 10391 10394
imp 10395 89
all 10396
imp 10397 89
* 1 10394
+ 10399 8695
= 17 10400
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 10398 10405
imp 10406 89
imp 10407 89
imp 10389 10408
imp 10409 89
imp 10410 89
imp 374 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
* 5235 4776
* 5696 10420
* 5 10421
s 10422
+ 10423 1
= 10424 385
imp 10425 89
all 10426
imp 10427 89
+ 390 10422
= 127 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10428 10434
imp 10435 89
imp 309 10436
imp 10369 10437
all 10438
all 10439
= 1232 10394
imp 10441 89
all 10442
imp 10443 89
+ 10399 1150
= 17 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10444 10450
imp 10451 89
imp 10452 89
imp 10440 10453
imp 10454 89
imp 10455 89
imp 374 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
* 5235 5005
* 5466 10465
* 5 10466
s 10467
+ 10468 1
= 10469 385
imp 10470 89
all 10471
imp 10472 89
+ 390 10467
= 127 10474
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 10473 10479
imp 10480 89
imp 309 10481
imp 10369 10482
all 10483
all 10484
= 1278 10394
imp 10486 89
all 10487
imp 10488 89
+ 10399 1153
= 17 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10489 10495
imp 10496 89
imp 10497 89
imp 10485 10498
imp 10499 89
imp 10500 89
imp 374 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
= 379 5005
imp 1303 10510
= 1318 5235
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 1316 10516
imp 10517 89
imp 1310 10518
imp 10519 89
imp 10511 10520
imp 10521 89
= 1331 9149
imp 10523 1340
imp 10524 89
imp 10525 1368
imp 10522 10526
imp 10509 10527
imp 10464 10528
imp 10419 10529
imp 10364 10530
imp 10362 10531
imp 10360 10532
all 10533
all 10534
all 10535
all 10536
all 10537
all 10538
all 10539
all 10540
= 9593 0
imp 10542 89
= 9640 0
imp 10544 89
= 9687 0
imp 10546 89
v n34
= 169 10548
imp 10549 89
all 10550
imp 10551 89
* 10365 10465
* 5 10553
s 10554
+ 10555 1
= 10556 385
imp 10557 89
all 10558
imp 10559 89
+ 390 10554
= 127 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10560 10566
imp 10567 89
imp 309 10568
imp 10552 10569
all 10570
all 10571
s 10177
* 10573 5
s 10574
= 1182 10575
imp 10576 89
all 10577
imp 10578 89
* 1 10575
+ 10580 1147
= 17 10581
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 10579 10586
imp 10587 89
imp 10588 89
imp 10572 10589
imp 10590 89
imp 10591 89
imp 374 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
* 5466 5005
* 10177 10601
* 5 10602
s 10603
+ 10604 1
= 10605 385
imp 10606 89
all 10607
imp 10608 89
+ 390 10603
= 127 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10609 10615
imp 10616 89
imp 309 10617
imp 10552 10618
all 10619
all 10620
= 1232 10575
imp 10622 89
all 10623
imp 10624 89
+ 10580 1150
= 17 10626
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10625 10631
imp 10632 89
imp 10633 89
imp 10621 10634
imp 10635 89
imp 10636 89
imp 374 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
* 5466 5235
* 5696 10646
* 5 10647
s 10648
+ 10649 1
= 10650 385
imp 10651 89
all 10652
imp 10653 89
+ 390 10648
= 127 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
imp 10654 10660
imp 10661 89
imp 309 10662
imp 10552 10663
all 10664
all 10665
= 1278 10575
imp 10667 89
all 10668
imp 10669 89
+ 10580 1153
= 17 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10670 10676
imp 10677 89
imp 10678 89
imp 10666 10679
imp 10680 89
imp 10681 89
imp 374 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
= 379 5235
imp 1303 10691
= 1318 5466
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 1316 10697
imp 10698 89
imp 1310 10699
imp 10700 89
imp 10692 10701
imp 10702 89
imp 10703 1369
imp 10690 10704
imp 10645 10705
imp 10600 10706
imp 10547 10707
imp 10545 10708
imp 10543 10709
all 10710
all 10711
all 10712
all 10713
all 10714
all 10715
all 10716
all 10717
all 10718
= 9803 0
imp 10720 89
= 9850 0
imp 10722 89
v n35
= 169 10724
imp 10725 89
all 10726
imp 10727 89
* 10548 10646
* 5 10729
s 10730
+ 10731 1
= 10732 385
imp 10733 89
all 10734
imp 10735 89
+ 390 10730
= 127 10737
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 10736 10742
imp 10743 89
imp 309 10744
imp 10728 10745
all 10746
all 10747
s 10365
* 10749 5
s 10750
= 1182 10751
imp 10752 89
all 10753
imp 10754 89
* 1 10751
+ 10756 1147
= 17 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10755 10762
imp 10763 89
imp 10764 89
imp 10748 10765
imp 10766 89
imp 10767 89
imp 374 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
* 5696 5235
* 10365 10777
* 5 10778
s 10779
+ 10780 1
= 10781 385
imp 10782 89
all 10783
imp 10784 89
+ 390 10779
= 127 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10785 10791
imp 10792 89
imp 309 10793
imp 10728 10794
all 10795
all 10796
= 1232 10751
imp 10798 89
all 10799
imp 10800 89
+ 10756 1150
= 17 10802
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 10801 10807
imp 10808 89
imp 10809 89
imp 10797 10810
imp 10811 89
imp 10812 89
imp 374 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 10728 1273
all 10822
all 10823
= 1278 10751
imp 10825 89
all 10826
imp 10827 89
+ 10756 1153
= 17 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 10828 10834
imp 10835 89
imp 10836 89
imp 10824 10837
imp 10838 89
imp 10839 89
imp 374 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
= 379 5466
imp 1303 10849
= 1318 5696
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 1316 10855
imp 10856 89
imp 1310 10857
imp 10858 89
imp 10850 10859
imp 10860 89
imp 10861 1369
imp 10848 10862
imp 10821 10863
imp 10776 10864
imp 1155 10865
imp 10723 10866
imp 10721 10867
all 10868
all 10869
all 10870
all 10871
all 10872
all 10873
all 10874
all 10875
all 10876
all 10877
= 10006 0
imp 10879 89
v n36
= 169 10881
imp 10882 89
all 10883
imp 10884 89
* 5696 5466
* 10724 10886
* 5 10887
s 10888
+ 10889 1
= 10890 385
imp 10891 89
all 10892
imp 10893 89
+ 390 10888
= 127 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10894 10900
imp 10901 89
imp 309 10902
imp 10885 10903
all 10904
all 10905
s 10548
* 10907 5
s 10908
= 1182 10909
imp 10910 89
all 10911
imp 10912 89
* 1 10909
+ 10914 1147
= 17 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10913 10920
imp 10921 89
imp 10922 89
imp 10906 10923
imp 10924 89
imp 10925 89
imp 374 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10885 1227
all 10935
all 10936
= 1232 10909
imp 10938 89
all 10939
imp 10940 89
+ 10914 1150
= 17 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
imp 10949 89
imp 10937 10950
imp 10951 89
imp 10952 89
imp 374 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10885 1273
all 10962
all 10963
= 1278 10909
imp 10965 89
all 10966
imp 10967 89
+ 10914 1153
= 17 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 89
imp 10964 10977
imp 10978 89
imp 10979 89
imp 374 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
= 379 5696
imp 1303 10989
= 1318 10177
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
imp 1316 10995
imp 10996 89
imp 1310 10997
imp 10998 89
imp 10990 10999
imp 11000 89
imp 11001 1369
imp 10988 11002
imp 10961 11003
imp 10934 11004
imp 1155 11005
imp 1152 11006
imp 10880 11007
all 11008
all 11009
all 11010
all 11011
all 11012
all 11013
all 11014
all 11015
all 11016
all 11017
all 11018
v n37
= 169 11020
imp 11021 89
all 11022
imp 11023 89
imp 11024 1177
all 11025
all 11026
s 10724
* 11028 5
s 11029
= 1182 11030
imp 11031 89
all 11032
imp 11033 89
* 1 11030
+ 11035 1147
= 17 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11034 11041
imp 11042 89
imp 11043 89
imp 11027 11044
imp 11045 89
imp 11046 89
imp 374 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11024 1227
all 11056
all 11057
= 1232 11030
imp 11059 89
all 11060
imp 11061 89
+ 11035 1150
= 17 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11062 11068
imp 11069 89
imp 11070 89
imp 11058 11071
imp 11072 89
imp 11073 89
imp 374 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11024 1273
all 11083
all 11084
= 1278 11030
imp 11086 89
all 11087
imp 11088 89
+ 11035 1153
= 17 11090
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 11089 11095
imp 11096 89
imp 11097 89
imp 11085 11098
imp 11099 89
imp 11100 89
imp 374 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
= 379 10177
imp 1303 11110
= 1318 10365
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 1316 11116
imp 11117 89
imp 1310 11118
imp 11119 89
imp 11111 11120
imp 11121 89
imp 11122 1369
imp 11109 11123
imp 11082 11124
imp 11055 11125
imp 1155 11126
imp 1152 11127
imp 1149 11128
all 11129
all 11130
all 11131
all 11132
all 11133
all 11134
all 11135
all 11136
all 11137
all 11138
all 11139
all 11140
spec 11141 8681 1999
spec 11019 8677 11142
spec 10878 8673 11143
spec 10719 8513 11144
spec 10541 8500 11145
spec 10358 8487 11146
spec 10170 379 11147
spec 9999 1703 11148
spec 9796 1709 11149
spec 9586 1705 11150
spec 9369 1710 11151
spec 9148 1066 11152
spec 8918 1707 11153
= 0 8681
= 216 8684
imp 11156 89
all 11157
imp 11158 89
spec 5940 8681 5941
= 216 8672
imp 11161 89
all 11162
imp 11163 89
= 216 1593
imp 11165 89
all 11166
imp 11167 89
= 216 1549
imp 11169 89
all 11170
imp 11171 89
* 1549 5
= 216 11173
imp 11174 89
all 11175
imp 11176 89
imp 224 11177
imp 11172 11178
spec 231 1156 1999
spec 11179 8680 11180
= 0 1156
imp 11182 89
= 2 1593
imp 11184 89
all 11185
imp 11186 89
spec 6275 1156 6276
spec 97 1156 1999
mp 11187 11188 11189
subst 191 0 1156 1999 5974
mp 1390 1999 11191
intro 11192
mp 11183 11190 11193
mp 11168 11181 11194
= 216 1319
imp 11196 89
all 11197
imp 11198 89
= 216 1257
imp 11200 89
all 11201
imp 11202 89
= 216 1183
imp 11204 89
all 11205
imp 11206 89
* 1183 5
= 216 11208
imp 11209 89
all 11210
imp 11211 89
imp 224 11212
imp 11207 11213
spec 231 1319 1999
spec 11214 1304 11215
= 0 1319
imp 11217 89
= 2 1257
imp 11219 89
all 11220
imp 11221 89
spec 6275 1319 6276
spec 97 1319 1999
mp 11222 11223 11224
subst 191 0 1319 1999 5974
mp 1398 1999 11226
intro 11227
mp 11218 11225 11228
mp 11203 11216 11229
= 0 1304
imp 11231 89
= 2 1319
imp 11233 89
all 11234
imp 11235 89
spec 6275 1304 6276
spec 97 1304 1999
mp 11236 11237 11238
subst 191 0 1304 1999 5974
mp 1400 1999 11240
intro 11241
mp 11232 11239 11242
mp 11199 11230 11243
mp 11164 11195 11244
mp 11159 11160 11245
= 1 8684
refl 8681
law 11248
subst 11247 8681 0 1999 11249
mp 11155 11246 11250
intro 11251
mp 8683 11154 11252
= 0 8677
= 216 8688
imp 11255 89
all 11256
imp 11257 89
spec 5940 8677 5941
= 216 8687
imp 11260 89
all 11261
imp 11262 89
= 216 1156
imp 11264 89
all 11265
imp 11266 89
* 1593 5
= 216 11268
imp 11269 89
all 11270
imp 11271 89
imp 224 11272
imp 11168 11273
spec 231 1161 1999
spec 11274 8676 11275
= 0 1161
imp 11277 89
= 2 1156
imp 11279 89
all 11280
imp 11281 89
spec 6275 1161 6276
spec 97 1161 1999
mp 11282 11283 11284
subst 191 0 1161 1999 5974
mp 1392 1999 11286
intro 11287
mp 11278 11285 11288
mp 11267 11276 11289
= 216 1161
imp 11291 89
all 11292
imp 11293 89
* 1161 5
= 216 11295
imp 11296 89
all 11297
imp 11298 89
imp 224 11299
imp 11294 11300
spec 231 1257 1999
spec 11301 1304 11302
= 0 1257
imp 11304 89
= 2 1183
imp 11306 89
all 11307
imp 11308 89
spec 6275 1257 6276
spec 97 1257 1999
mp 11309 11310 11311
subst 191 0 1257 1999 5974
mp 1396 1999 11313
intro 11314
mp 11305 11312 11315
mp 11207 11303 11316
mp 11199 11317 11243
mp 11263 11290 11318
mp 11258 11259 11319
= 1 8688
refl 8677
law 11322
subst 11321 8677 0 1999 11323
mp 11254 11320 11324
intro 11325
mp 8679 11253 11326
= 0 8673
= 216 8692
imp 11329 89
all 11330
imp 11331 89
spec 5940 8673 5941
= 216 8691
imp 11334 89
all 11335
imp 11336 89
* 1156 5
= 216 11338
imp 11339 89
all 11340
imp 11341 89
imp 224 11342
imp 11267 11343
spec 231 1183 1999
spec 11344 8672 11345
= 0 1183
imp 11347 89
= 2 1161
imp 11349 89
all 11350
imp 11351 89
spec 6275 1183 6276
spec 97 1183 1999
mp 11352 11353 11354
subst 191 0 1183 1999 5974
mp 1394 1999 11356
intro 11357
mp 11348 11355 11358
mp 11294 11346 11359
spec 11301 1319 11302
mp 11207 11361 11316
mp 11203 11362 11229
mp 11337 11360 11363
mp 11332 11333 11364
= 1 8692
refl 8673
law 11367
subst 11366 8673 0 1999 11368
mp 11328 11365 11369
intro 11370
mp 8675 11327 11371
* 5 8623
s 11373
+ 11374 1
= 11375 385
imp 11376 89
all 11377
imp 11378 89
+ 390 11373
= 127 11380
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 11379 11385
imp 11386 89
imp 309 11387
imp 1406 11388
all 11389
all 11390
s 8644
+ 11392 1
= 11393 1432
imp 11394 89
all 11395
imp 11396 89
+ 1437 8644
= 17 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11397 11403
imp 11404 89
imp 11405 89
imp 11391 11406
imp 11407 89
imp 11408 89
imp 374 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
= 3825 4356
imp 11418 89
all 11419
imp 11420 89
+ 4361 1183
= 17 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11421 11427
imp 11428 89
imp 11429 89
imp 4353 11430
imp 11431 89
imp 11432 89
imp 374 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
* 5 8525
s 11442
+ 11443 1
= 11444 385
imp 11445 89
all 11446
imp 11447 89
+ 390 11442
= 127 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11448 11454
imp 11455 89
imp 309 11456
imp 4334 11457
all 11458
all 11459
= 403 4356
imp 11461 89
all 11462
imp 11463 89
+ 4361 112
= 17 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11464 11470
imp 11471 89
imp 11472 89
imp 11460 11473
imp 11474 89
imp 11475 89
imp 374 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
* 1183 112
s 11485
+ 11486 1
= 11487 4356
imp 11488 89
all 11489
imp 11490 89
+ 4361 11485
= 17 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11491 11497
imp 11498 89
imp 11499 89
imp 8714 11500
imp 11501 89
imp 11502 89
imp 374 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11484 11511
imp 11441 11512
= 241 4577
imp 11514 89
all 11515
imp 11516 89
+ 4582 127
= 17 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11517 11523
imp 11524 89
imp 11525 89
imp 4574 11526
imp 11527 89
imp 11528 89
imp 374 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
* 5 8791
s 11538
+ 11539 1
= 11540 385
imp 11541 89
all 11542
imp 11543 89
+ 390 11538
= 127 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11544 11550
imp 11551 89
imp 309 11552
imp 4555 11553
all 11554
all 11555
= 403 4577
imp 11557 89
all 11558
imp 11559 89
+ 4582 112
= 17 11561
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 11560 11566
imp 11567 89
imp 11568 89
imp 11556 11569
imp 11570 89
imp 11571 89
imp 374 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
= 1087 4577
imp 11581 89
all 11582
imp 11583 89
+ 4582 1085
= 17 11585
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 11584 11590
imp 11591 89
imp 11592 89
imp 8949 11593
imp 11594 89
imp 11595 89
imp 374 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11580 11604
imp 11537 11605
all 11606
imp 548 4796
all 11608
all 11609
imp 11610 1053
imp 11611 89
imp 11612 89
imp 374 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
* 5 9026
s 11622
+ 11623 1
= 11624 385
imp 11625 89
all 11626
imp 11627 89
+ 390 11622
= 127 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11628 11634
imp 11635 89
imp 309 11636
imp 548 11637
all 11638
all 11639
imp 11640 584
imp 11641 89
imp 11642 89
imp 374 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 548 9176
all 11652
all 11653
imp 11654 1100
imp 11655 89
imp 11656 89
imp 374 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11651 11665
imp 11621 11666
all 11667
all 11668
imp 548 5025
all 11670
all 11671
imp 11672 1053
imp 11673 89
imp 11674 89
imp 374 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
* 4776 549
* 5 11684
s 11685
+ 11686 1
= 11687 385
imp 11688 89
all 11689
imp 11690 89
+ 390 11685
= 127 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 11691 11697
imp 11698 89
imp 309 11699
imp 548 11700
all 11701
all 11702
imp 11703 1100
imp 11704 89
imp 11705 89
imp 374 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 595 11714
imp 11683 11715
all 11716
all 11717
all 11718
spec 1117 1156 1999
spec 11719 8680 11720
spec 11669 1593 11721
spec 11607 1147 11722
spec 11513 1702 11723
mp 1457 11724 1999
imp 4334 1565
all 11726
all 11727
imp 11728 4451
imp 11729 89
imp 11730 89
imp 374 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 4334 1609
all 11740
all 11741
imp 11742 11473
imp 11743 89
imp 11744 89
imp 374 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
* 1147 112
s 11754
+ 11755 1
= 11756 4356
imp 11757 89
all 11758
imp 11759 89
+ 4361 11754
= 17 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 11760 11766
imp 11767 89
imp 11768 89
imp 11460 11769
imp 11770 89
imp 11771 89
imp 374 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11753 11780
imp 11739 11781
imp 4555 1519
all 11783
all 11784
imp 11785 11526
imp 11786 89
imp 11787 89
imp 374 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 4555 1565
all 11797
all 11798
imp 11799 11569
imp 11800 89
imp 11801 89
imp 374 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11556 11593
imp 11811 89
imp 11812 89
imp 374 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11810 11821
imp 11796 11822
all 11823
imp 548 1473
all 11825
all 11826
imp 11827 1053
imp 11828 89
imp 11829 89
imp 374 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 548 1519
all 11839
all 11840
imp 11841 584
imp 11842 89
imp 11843 89
imp 374 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11640 1100
imp 11853 89
imp 11854 89
imp 374 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11852 11863
imp 11838 11864
all 11865
all 11866
imp 548 1423
all 11868
all 11869
imp 11870 1053
imp 11871 89
imp 11872 89
imp 374 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
* 1407 549
* 5 11882
s 11883
+ 11884 1
= 11885 385
imp 11886 89
all 11887
imp 11888 89
+ 390 11883
= 127 11890
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 11889 11895
imp 11896 89
imp 309 11897
imp 548 11898
all 11899
all 11900
imp 11901 1100
imp 11902 89
imp 11903 89
imp 374 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 595 11912
imp 11881 11913
all 11914
all 11915
all 11916
spec 1117 1319 1999
spec 11917 1304 11918
spec 11867 1593 11919
spec 11824 549 11920
spec 11782 497 11921
mp 1636 11922 1999
mp 1679 11923 1999
mp 11417 11725 11924
mp 8671 11372 11925
* 5 8574
s 11927
+ 11928 1
= 11929 385
imp 11930 89
all 11931
imp 11932 89
+ 390 11927
= 127 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
imp 11933 11939
imp 11940 89
imp 309 11941
imp 1406 11942
all 11943
all 11944
s 8595
+ 11946 1
= 11947 1432
imp 11948 89
all 11949
imp 11950 89
+ 1437 8595
= 17 11952
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11951 11957
imp 11958 89
imp 11959 89
imp 11945 11960
imp 11961 89
imp 11962 89
imp 374 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 4384 4370
imp 11972 89
imp 11973 89
imp 374 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
* 5 8742
s 11983
+ 11984 1
= 11985 385
imp 11986 89
all 11987
imp 11988 89
+ 390 11983
= 127 11990
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 11989 11995
imp 11996 89
imp 309 11997
imp 4334 11998
all 11999
all 12000
imp 12001 11473
imp 12002 89
imp 12003 89
imp 374 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
* 1257 112
s 12013
+ 12014 1
= 12015 4356
imp 12016 89
all 12017
imp 12018 89
+ 4361 12013
= 17 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12019 12025
imp 12026 89
imp 12027 89
imp 8762 12028
imp 12029 89
imp 12030 89
imp 374 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12012 12039
imp 11982 12040
imp 4605 11526
imp 12042 89
imp 12043 89
imp 374 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
* 5 8977
s 12053
+ 12054 1
= 12055 385
imp 12056 89
all 12057
imp 12058 89
+ 390 12053
= 127 12060
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 12059 12065
imp 12066 89
imp 309 12067
imp 4555 12068
all 12069
all 12070
imp 12071 11569
imp 12072 89
imp 12073 89
imp 374 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 8997 11593
imp 12083 89
imp 12084 89
imp 374 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12082 12093
imp 12052 12094
all 12095
imp 548 4571
all 12097
all 12098
imp 12099 1053
imp 12100 89
imp 12101 89
imp 374 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
* 5 9206
s 12111
+ 12112 1
= 12113 385
imp 12114 89
all 12115
imp 12116 89
+ 390 12111
= 127 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 12117 12123
imp 12124 89
imp 309 12125
imp 548 12126
all 12127
all 12128
imp 12129 584
imp 12130 89
imp 12131 89
imp 374 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 548 9223
all 12141
all 12142
imp 12143 1100
imp 12144 89
imp 12145 89
imp 374 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12140 12154
imp 12110 12155
all 12156
all 12157
* 4551 549
* 5 12159
s 12160
+ 12161 1
= 12162 385
imp 12163 89
all 12164
imp 12165 89
+ 390 12160
= 127 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 12166 12172
imp 12173 89
imp 309 12174
imp 548 12175
all 12176
all 12177
imp 12178 1100
imp 12179 89
imp 12180 89
imp 374 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 595 12189
imp 11621 12190
all 12191
all 12192
all 12193
spec 1117 1161 1999
spec 12194 8676 12195
spec 12158 1593 12196
spec 12096 1150 12197
spec 12041 1704 12198
mp 1502 12199 1999
imp 4334 1519
all 12201
all 12202
imp 12203 4424
imp 12204 89
imp 12205 89
imp 374 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
* 1304 112
s 12215
+ 12216 1
= 12217 4356
imp 12218 89
all 12219
imp 12220 89
+ 4361 12215
= 17 12222
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
imp 12221 12227
imp 12228 89
imp 12229 89
imp 12001 12230
imp 12231 89
imp 12232 89
imp 374 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 11753 12241
imp 12214 12242
imp 4555 1473
all 12244
all 12245
imp 12246 11526
imp 12247 89
imp 12248 89
imp 374 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12071 11593
imp 12258 89
imp 12259 89
imp 374 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 11810 12268
imp 12257 12269
all 12270
imp 12129 1100
imp 12272 89
imp 12273 89
imp 374 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 11852 12282
imp 11881 12283
all 12284
all 12285
imp 548 4350
all 12287
all 12288
imp 12289 1053
imp 12290 89
imp 12291 89
imp 374 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
* 1402 549
* 5 12301
s 12302
+ 12303 1
= 12304 385
imp 12305 89
all 12306
imp 12307 89
+ 390 12302
= 127 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
imp 309 12316
imp 548 12317
all 12318
all 12319
imp 12320 1100
imp 12321 89
imp 12322 89
imp 374 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 595 12331
imp 12300 12332
all 12333
all 12334
all 12335
spec 1117 1257 1999
spec 12336 1304 12337
spec 12286 1593 12338
spec 12271 941 12339
spec 12243 497 12340
mp 1592 12341 1999
mp 1679 12342 1999
mp 11971 12200 12343
mp 8622 11926 12344
imp 1406 11457
all 12346
all 12347
s 8546
+ 12349 1
= 12350 1432
imp 12351 89
all 12352
imp 12353 89
+ 1437 8546
= 17 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 12354 12360
imp 12361 89
imp 12362 89
imp 12348 12363
imp 12364 89
imp 12365 89
imp 374 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 4411 4397
imp 12375 89
imp 12376 89
imp 374 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 4334 11553
all 12386
all 12387
imp 12388 11473
imp 12389 89
imp 12390 89
imp 374 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
* 1319 112
s 12400
+ 12401 1
= 12402 4356
imp 12403 89
all 12404
imp 12405 89
+ 4361 12400
= 17 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12406 12412
imp 12413 89
imp 12414 89
imp 8811 12415
imp 12416 89
imp 12417 89
imp 374 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12399 12426
imp 12385 12427
imp 4632 11526
imp 12429 89
imp 12430 89
imp 374 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 4555 11637
all 12440
all 12441
imp 12442 11569
imp 12443 89
imp 12444 89
imp 374 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 9046 11593
imp 12454 89
imp 12455 89
imp 374 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 12453 12464
imp 12439 12465
all 12466
* 5 9253
s 12468
+ 12469 1
= 12470 385
imp 12471 89
all 12472
imp 12473 89
+ 390 12468
= 127 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12474 12480
imp 12481 89
imp 309 12482
imp 548 12483
all 12484
all 12485
imp 12486 584
imp 12487 89
imp 12488 89
imp 374 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 548 9270
all 12498
all 12499
imp 12500 1100
imp 12501 89
imp 12502 89
imp 374 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12497 12511
imp 12300 12512
all 12513
all 12514
* 4330 549
* 5 12516
s 12517
+ 12518 1
= 12519 385
imp 12520 89
all 12521
imp 12522 89
+ 390 12517
= 127 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12523 12529
imp 12530 89
imp 309 12531
imp 548 12532
all 12533
all 12534
imp 12535 1100
imp 12536 89
imp 12537 89
imp 374 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 595 12546
imp 12110 12547
all 12548
all 12549
all 12550
spec 1117 1183 1999
spec 12551 8672 12552
spec 12515 1593 12553
spec 12467 1153 12554
spec 12428 1065 12555
mp 1548 12556 1999
imp 11728 11473
imp 12558 89
imp 12559 89
imp 374 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12388 12230
imp 12569 89
imp 12570 89
imp 374 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12568 12579
imp 12214 12580
imp 11785 11569
imp 12582 89
imp 12583 89
imp 374 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12442 11593
imp 12593 89
imp 12594 89
imp 374 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 12592 12603
imp 12257 12604
all 12605
imp 11827 584
imp 12607 89
imp 12608 89
imp 374 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12486 1100
imp 12618 89
imp 12619 89
imp 374 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12617 12628
imp 11881 12629
all 12630
all 12631
spec 12336 1319 12337
spec 12632 1593 12633
spec 12606 941 12634
spec 12581 549 12635
mp 1592 12636 1999
mp 1636 12637 1999
mp 12374 12557 12638
mp 8573 12345 12639
mp 1692 12640 1999
= 8046 1304
imp 2226 1771
imp 12643 89
imp 8049 12644
imp 12645 89
imp 12646 89
imp 12642 12647
imp 12648 89
* 379 1
+ 12650 6332
* 1304 1
= 12651 12652
* 12650 6332
= 12654 0
= 6332 0
imp 2226 12656
imp 12657 89
imp 12655 12658
imp 12659 89
imp 12660 89
imp 12653 12661
imp 12662 89
imp 12649 12663
= 8060 1319
imp 2425 1122
imp 12666 89
imp 8063 12667
imp 12668 89
imp 12669 89
imp 12665 12670
imp 12671 89
* 497 1
+ 12673 59
* 1319 1
= 12674 12675
* 12673 59
= 12677 0
imp 2425 1133
imp 12679 89
imp 12678 12680
imp 12681 89
imp 12682 89
imp 12676 12683
imp 12684 89
imp 12672 12685
all 12686
= 18 1257
imp 2623 1122
imp 12689 89
imp 1120 12690
imp 12691 89
imp 12692 89
imp 12688 12693
imp 12694 89
* 1257 1
= 77 12696
imp 2623 1133
imp 12698 89
imp 1132 12699
imp 12700 89
imp 12701 89
imp 12697 12702
imp 12703 89
imp 12695 12704
all 12705
all 12706
imp 1154 1122
imp 12708 89
imp 1120 12709
imp 12710 89
imp 12711 89
imp 1119 12712
imp 12713 89
imp 1154 1133
imp 12715 89
imp 1132 12716
imp 12717 89
imp 12718 89
imp 1130 12719
imp 12720 89
imp 12714 12721
all 12722
all 12723
all 12724
spec 1145 379 1999
spec 12725 1147 12726
spec 12707 242 12727
spec 12687 127 12728
spec 12664 1702 12729
mp 1695 12730 1999
mp 8524 12641 12731
= 6005 1147
imp 2226 1774
imp 12734 89
imp 7840 12735
imp 12736 89
imp 12737 89
imp 12733 12738
imp 12739 89
+ 6099 608
* 1147 1
= 12741 12742
* 6099 608
= 12744 0
= 608 0
imp 2226 12746
imp 12747 89
imp 12745 12748
imp 12749 89
imp 12750 89
imp 12743 12751
imp 12752 89
imp 12740 12753
= 771 1304
imp 7853 12667
imp 12756 89
imp 12757 89
imp 12755 12758
imp 12759 89
+ 6332 59
= 12761 12652
* 6332 59
= 12763 0
imp 12764 12680
imp 12765 89
imp 12766 89
imp 12762 12767
imp 12768 89
imp 12760 12769
all 12770
= 18 1319
imp 12772 12693
imp 12773 89
= 77 12675
imp 12775 12702
imp 12776 89
imp 12774 12777
all 12778
all 12779
spec 12725 1150 12726
spec 12780 112 12781
spec 12771 17 12782
spec 12754 1704 12783
mp 1698 12784 1999
mp 8511 12732 12785
= 18 1150
imp 2226 1122
imp 12788 89
imp 1120 12789
imp 12790 89
imp 12791 89
imp 12787 12792
imp 12793 89
* 1150 1
= 77 12795
imp 2226 1133
imp 12797 89
imp 1132 12798
imp 12799 89
imp 12800 89
imp 12796 12801
imp 12802 89
imp 12794 12803
= 135 1147
imp 7448 12667
imp 12806 89
imp 12807 89
imp 12805 12808
imp 12809 89
+ 608 59
= 12811 12742
* 608 59
= 12813 0
imp 12814 12680
imp 12815 89
imp 12816 89
imp 12812 12817
imp 12818 89
imp 12810 12819
all 12820
= 18 1304
imp 12822 12693
imp 12823 89
= 77 12652
imp 12825 12702
imp 12826 89
imp 12824 12827
all 12828
all 12829
spec 12725 1153 12726
spec 12830 5 12831
spec 12821 1 12832
spec 12804 1065 12833
mp 1701 12834 1999
mp 8498 12786 12835
mp 1713 12836 1999
intro 12837
intro 12838
intro 12839
intro 12840
intro 12841
intro 12842
intro 12843
intro 12844
intro 12845
intro 12846
intro 12847
intro 12848
intro 12849
intro 12850
intro 12851
intro 12852
intro 12853
gen 12854
gen 12855
gen 12856
gen 12857
gen 12858
gen 12859
gen 12860
gen 12861
gen 12862
gen 12863
gen 12864
gen 12865
gen 12866
gen 12867
gen 12868
gen 12869
gen 12870
gen 12871
gen 12872
intro 12873
gen 12874
mp 1751 8485 12875
intro 12876
+ 148 69
= 12878 1
= 64 6320
= 1 1343
refl 18
law 12882
subst 12881 18 112 1999 12883
refl 608
law 12885
subst 12880 112 18 12884 12886
* 1 17
+ 64 12888
* 1343 5
= 1 12890
= 12890 1
+ 5 17
* 12893 1
* 6058 5
= 12895 1
+ 59 70
+ 69 148
= 12898 1
+ 64 70
* 5 17
+ 12901 148
+ 12901 1
= 12902 12903
= 608 596
spec 66 17 1999
spec 12905 1 12906
refl 12900
law 12908
subst 12904 70 12888 12907 12909
+ 1 148
= 12898 12911
= 70 12888
spec 66 5 1999
spec 12913 1 12914
refl 12897
law 12916
subst 12912 59 64 12915 12917
subst 12899 12900 12889 12910 12918
* 6058 1
+ 70 608
= 12920 12921
* 135 1
= 12923 12811
all 12924
spec 80 5 1999
spec 12925 17 12926
spec 12922 1 12927
subst 12896 12897 12889 12919 12928
= 12890 64
= 113 7091
spec 15 17 1999
spec 12931 5 12932
refl 76
law 12934
subst 12930 18 12893 12933 12935
subst 12892 12894 12889 12929 12936
subst 12891 76 12889 12937 12935
+ 12888 64
* 5 112
+ 12940 1
+ 1 12940
= 12941 12942
spec 15 12888 1999
spec 12943 64 12944
+ 12888 59
+ 12940 69
= 12947 12941
refl 12946
law 12949
subst 12948 59 64 12915 12950
+ 1 69
= 12878 12952
refl 77
law 12954
subst 12953 70 12888 12907 12955
subst 12879 12946 12939 12951 12956
subst 12879 12939 12889 12945 12957
subst 12879 12889 76 12938 12958
subst 12879 76 608 12887 12959
mp 1130 1999 12960
* 148 69
= 12962 1
* 1 1
* 69 12964
* 1 655
= 12966 0
spec 49 12964 1999
subst 12967 0 69 8456 12968
* 1 12901
* 1 12970
* 664 655
= 1 12972
= 12972 1
* 12901 12964
* 17 112
* 12976 655
= 12977 1
* 1 12888
* 5 12979
* 5 12940
* 17 12981
= 12982 1
* 5 12888
* 1 12984
* 17 12940
* 5 12986
= 12987 59
= 12986 1
* 64 17
* 12901 1
* 5 70
= 12991 12992
spec 86 1 1999
spec 85 5 12994
spec 12993 17 12995
* 59 17
* 69 112
= 12998 596
refl 12997
law 13000
subst 12999 59 64 12915 13001
= 1 12998
* 148 1
* 112 59
= 13004 13005
all 13006
spec 86 5 1999
spec 13007 1 13008
spec 84 17 13009
subst 13003 12997 12984 13010 13001
subst 12989 12997 12990 13002 13011
subst 12989 12990 12970 12996 13012
refl 12985
law 13014
subst 12988 12984 12970 13013 13015
* 64 12888
spec 12993 12888 12995
* 59 12888
* 69 12940
* 1 12940
= 13020 13021
refl 13019
law 13023
subst 13022 59 64 12915 13024
= 1 13020
spec 84 12888 13009
subst 13026 13019 12980 13027 13024
subst 12983 13019 13017 13025 13028
subst 12983 13017 12985 13018 13029
subst 12983 12985 12971 13016 13030
* 17 12964
* 5 13032
* 112 655
* 17 13034
= 13035 70
= 13034 1
* 1 70
* 5 148
= 13039 59
refl 13038
law 13041
subst 13040 70 12888 12907 13042
* 12888 1
* 12940 1
* 5 608
= 13045 13046
spec 85 17 12994
spec 13047 1 13048
* 70 1
* 148 5
= 13051 64
refl 13050
law 13053
subst 13052 70 12888 12907 13054
= 1 13051
* 6320 1
* 127 59
= 13057 13058
all 13059
spec 86 17 1999
spec 13060 1 13061
spec 13006 1 13062
subst 13056 13050 13032 13063 13054
subst 13037 13050 13044 13055 13064
subst 13037 13044 13038 13049 13065
subst 13037 13038 12979 13043 13066
refl 13033
law 13068
subst 13036 13032 12979 13067 13069
* 12976 1
* 17 608
= 13071 13072
spec 13007 17 13008
spec 13073 12964 13074
subst 12978 13033 12980 13070 13075
subst 12978 12980 12971 13031 13076
= 12972 12966
spec 12905 5 12906
refl 12965
law 13080
subst 13078 69 12901 13079 13081
subst 12974 12975 12971 13077 13082
subst 12973 12965 12971 13083 13081
* 12888 64
* 12940 12901
= 13086 1
* 17 64
* 1 13088
* 112 12901
* 5 13090
= 13091 59
= 13090 1
* 1 69
* 5 664
= 13095 59
refl 13094
law 13097
subst 13096 69 12901 13079 13098
* 12888 5
spec 13047 5 13048
* 70 5
* 148 17
= 13103 12888
refl 13102
law 13105
subst 13104 70 12888 12907 13106
= 1 13103
spec 13006 5 13062
subst 13108 13102 13088 13109 13106
subst 13093 13102 13100 13107 13110
subst 13093 13100 13094 13101 13111
subst 13093 13094 12970 13099 13112
refl 13089
law 13114
subst 13092 13088 12970 13113 13115
spec 13047 64 13048
subst 13087 13089 12971 13116 13117
* 12888 59
* 12940 69
= 13120 13045
refl 13119
law 13122
subst 13121 59 64 12915 13123
= 12962 13094
refl 1131
law 13126
subst 13125 70 12888 12907 13127
subst 12963 13119 13085 13124 13128
subst 12963 13085 12971 13118 13129
subst 12963 12971 12965 13084 13130
subst 12963 12965 0 12969 13131
mp 1132 1999 13132
= 64 0
subst 1930 5 0 8023 6404
spec 49 1 1999
subst 13134 0 5 13135 13136
intro 13137
mp 1134 13133 13138
intro 13139
mp 1137 12961 13140
intro 13141
intro 13142
mp 1123 1999 1999
intro 13144
intro 13145
mp 1125 1999 13146
intro 13147
dne 13148
mp 1123 13143 13149
intro 13150
mp 1120 1999 1999
intro 13152
intro 13153
mp 1125 1999 13154
intro 13155
dne 13156
mp 1120 13151 13157
intro 13158
mp 1126 1999 1999
intro 13160
intro 13161
mp 1128 1999 13162
intro 13163
dne 13164
mp 1126 13159 13165
intro 13166
mp 1119 1999 1999
intro 13168
intro 13169
mp 1128 1999 13170
intro 13171
dne 13172
mp 1119 13167 13173
intro 13174
mp 1129 13175 1999
intro 13176
gen 13177
gen 13178
gen 13179
gen 13180
gen 13181
mp 1146 12877 13182
intro 13183
imp 8244 1037
all 13185
all 13186
= 241 8250
imp 13188 89
all 13189
imp 13190 89
+ 8255 127
= 17 13192
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 13191 13197
imp 13198 89
imp 13199 89
imp 13187 13200
imp 13201 89
imp 13202 89
imp 374 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 8244 1081
all 13212
all 13213
= 1087 8250
imp 13215 89
all 13216
imp 13217 89
+ 8255 1085
= 17 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13218 13224
imp 13225 89
imp 13226 89
imp 13214 13227
imp 13228 89
imp 13229 89
imp 374 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 8275 13238
imp 13211 13239
all 13240
all 13241
imp 1115 13242
all 13243
imp 378 565
all 13245
all 13246
= 241 361
imp 13248 89
all 13249
imp 13250 89
+ 366 127
= 17 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 13251 13257
imp 13258 89
imp 13259 89
imp 13247 13260
imp 13261 89
imp 13262 89
imp 374 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
* 5 1702
s 13272
+ 13273 1
= 13274 385
imp 13275 89
all 13276
imp 13277 89
+ 390 13272
= 127 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13278 13284
imp 13285 89
imp 309 13286
imp 378 13287
all 13288
all 13289
= 1087 361
imp 13291 89
all 13292
imp 13293 89
+ 366 1085
= 17 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13294 13300
imp 13301 89
imp 13302 89
imp 13290 13303
imp 13304 89
imp 13305 89
imp 374 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 8230 13314
imp 13271 13315
all 13316
all 13317
ind 1115
imp 378 1081
all 13320
all 13321
imp 13322 416
imp 13323 89
imp 13324 89
imp 374 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
= 1 69
= 64 51
imp 378 1037
all 13336
all 13337
imp 13338 416
imp 13339 89
imp 13340 89
imp 374 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13349 428
spec 430 112 1999
spec 13350 5 13351
mp 13271 13352 1999
subst 1930 5 51 13353 6404
= 55 51
imp 13247 416
imp 13356 89
imp 13357 89
imp 374 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 428
spec 430 17 1999
spec 13367 1 13368
mp 8230 13369 1999
subst 6409 1 51 13370 6411
subst 13355 51 1 13371 6017
subst 13335 51 5 13354 13372
refl 59
law 13374
subst 13334 59 51 13373 13375
spec 462 664 1999
subst 13333 51 59 13376 13377
intro 13378
intro 13379
gen 13380
gen 13381
mp 13318 13319 13382
imp 8279 1795
all 13384
all 13385
imp 13386 8298
imp 13387 89
imp 13388 89
imp 374 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
= 17 8347
imp 13398 89
imp 13397 13399
imp 13400 89
imp 13401 89
all 13402
= 169 2450
imp 13404 89
all 13405
imp 13406 89
imp 13407 1795
all 13408
all 13409
s 492
* 13411 5
s 13412
= 403 13413
imp 13414 89
all 13415
imp 13416 89
* 1 13413
+ 13418 112
= 17 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13417 13424
imp 13425 89
imp 13426 89
imp 13410 13427
imp 13428 89
imp 13429 89
imp 374 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
= 169 941
imp 13439 89
all 13440
imp 13441 89
imp 13442 2194
all 13443
all 13444
* 1311 5
s 13446
= 403 13447
imp 13448 89
all 13449
imp 13450 89
* 1 13447
+ 13452 112
= 17 13453
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 13451 13458
imp 13459 89
imp 13460 89
imp 13445 13461
imp 13462 89
imp 13463 89
imp 374 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
* 1 379
= 5 13473
imp 13474 89
imp 13472 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13438 13480
imp 496 2194
all 13482
all 13483
imp 13484 533
imp 13485 89
imp 13486 89
imp 374 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 548 2247
all 13496
all 13497
imp 13498 584
imp 13499 89
imp 13500 89
imp 374 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
* 1 497
= 5 13510
imp 13511 89
imp 13509 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 13495 13517
all 13518
spec 606 127 1999
spec 13519 17 13520
spec 13481 5 13521
mp 13211 13522 1999
* 5 8889
s 13524
+ 13525 1
= 13526 385
imp 13527 89
all 13528
imp 13529 89
+ 390 13524
= 127 13531
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 13530 13536
imp 13537 89
imp 309 13538
imp 13407 13539
all 13540
all 13541
s 1333
+ 13543 1
= 13544 13413
imp 13545 89
all 13546
imp 13547 89
+ 13418 1333
= 17 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13548 13554
imp 13555 89
imp 13556 89
imp 13542 13557
imp 13558 89
imp 13559 89
imp 374 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13442 1795
all 13569
all 13570
imp 13571 13461
imp 13572 89
imp 13573 89
imp 374 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 13399
imp 13583 89
imp 13584 89
all 13585
imp 13407 1037
all 13587
all 13588
= 241 13413
imp 13590 89
all 13591
imp 13592 89
+ 13418 127
= 17 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 13593 13599
imp 13600 89
imp 13601 89
imp 13589 13602
imp 13603 89
imp 13604 89
imp 374 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
= 169 1800
imp 13614 89
all 13615
imp 13616 89
imp 13617 1795
all 13618
all 13619
s 1311
* 13621 5
s 13622
= 403 13623
imp 13624 89
all 13625
imp 13626 89
* 1 13623
+ 13628 112
= 17 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 13627 13634
imp 13635 89
imp 13636 89
imp 13620 13637
imp 13638 89
imp 13639 89
imp 374 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
= 169 1153
imp 13649 89
all 13650
imp 13651 89
imp 13652 2194
all 13653
all 13654
* 2450 5
s 13656
= 403 13657
imp 13658 89
all 13659
imp 13660 89
* 1 13657
+ 13662 112
= 17 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13661 13668
imp 13669 89
imp 13670 89
imp 13655 13671
imp 13672 89
imp 13673 89
imp 374 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 13475
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13648 13687
spec 13519 112 13520
spec 13688 5 13689
mp 13613 13690 1999
* 5 8644
s 13692
+ 13693 1
= 13694 385
imp 13695 89
all 13696
imp 13697 89
+ 390 13692
= 127 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13698 13704
imp 13705 89
imp 309 13706
imp 13617 13707
all 13708
all 13709
s 8048
+ 13711 1
= 13712 13623
imp 13713 89
all 13714
imp 13715 89
+ 13628 8048
= 17 13717
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13716 13722
imp 13723 89
imp 13724 89
imp 13710 13725
imp 13726 89
imp 13727 89
imp 374 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
= 169 1277
imp 13737 89
all 13738
imp 13739 89
* 5 8546
s 13741
+ 13742 1
= 13743 385
imp 13744 89
all 13745
imp 13746 89
+ 390 13741
= 127 13748
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 13747 13753
imp 13754 89
imp 309 13755
imp 13740 13756
all 13757
all 13758
s 2450
* 13760 5
s 13761
= 403 13762
imp 13763 89
all 13764
imp 13765 89
* 1 13762
+ 13767 112
= 17 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 13766 13773
imp 13774 89
imp 13775 89
imp 13759 13776
imp 13777 89
imp 13778 89
imp 374 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
* 59 8048
= 1 1085
* 497 379
* 69 13790
= 596 13791
subst 6288 112 380 1999 7139
* 17 497
* 13794 1
= 13795 13791
subst 1911 17 8347 1999 6458
* 13794 380
= 13798 1
* 242 379
* 5 13800
* 1 13801
= 1 13791
= 13791 1
* 64 13800
spec 12993 13800 12995
* 64 8048
* 12901 13790
= 13808 12991
= 12673 13510
spec 66 379 1999
spec 13810 242 13811
refl 13807
law 13813
subst 13809 8048 13800 13812 13814
* 1 13790
= 13791 13816
refl 13788
law 13818
subst 13817 59 64 12915 13819
subst 13804 13807 13805 13815 13820
subst 13804 13805 13802 13806 13821
subst 13803 13788 13802 13822 13819
* 1 13800
* 5 13824
* 379 497
* 5 13826
* 17 13827
= 13828 1
* 59 13800
* 69 13826
* 1 13826
= 13831 13832
refl 13830
law 13834
subst 13833 59 64 12915 13835
= 1 13831
spec 84 13800 13009
subst 13837 13830 13825 13838 13835
subst 13829 13830 13805 13836 13839
subst 13829 13805 13802 13806 13840
* 379 8347
* 5 13842
* 497 380
* 17 13844
= 13845 70
= 13844 1
* 1 8048
* 5 13790
= 13849 59
refl 13848
law 13851
subst 13850 8048 13800 13812 13852
* 13473 242
* 498 1
* 5 12673
= 13855 13856
spec 85 379 12994
spec 13857 242 13858
* 12650 242
* 8062 379
= 13861 13473
spec 13810 1 13811
refl 13860
law 13864
subst 13862 12650 13473 13863 13865
= 1 13861
* 8062 1
* 497 59
= 13868 13869
* 549 5
* 13871 1
* 549 59
= 13872 13873
all 13874
spec 86 379 1999
spec 13875 1 13876
spec 13870 242 13877
subst 13867 13860 13842 13878 13865
subst 13847 13860 13854 13866 13879
subst 13847 13854 13848 13859 13880
subst 13847 13848 13824 13853 13881
refl 13843
law 13883
subst 13846 13842 13824 13882 13884
* 17 12673
= 13795 13886
spec 13007 379 13008
spec 13887 8347 13888
subst 13799 13843 13825 13885 13889
subst 13799 13825 13802 13841 13890
subst 13799 13802 13788 13823 13891
subst 13796 8347 17 13797 13892
subst 13792 380 112 13793 13893
refl 664
law 13895
subst 13789 664 13788 13894 13896
imp 13442 13707
all 13898
all 13899
= 1087 13447
imp 13901 89
all 13902
imp 13903 89
+ 13452 1085
= 17 13905
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
imp 13904 13910
imp 13911 89
imp 13912 89
imp 13900 13913
imp 13914 89
imp 13915 89
imp 374 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13652 13756
all 13925
all 13926
imp 13927 13671
imp 13928 89
imp 13929 89
imp 374 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
* 112 8889
s 13939
+ 13940 1
= 13941 13762
imp 13942 89
all 13943
imp 13944 89
+ 13767 13939
= 17 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13945 13951
imp 13952 89
imp 13953 89
imp 13759 13954
imp 13955 89
imp 13956 89
imp 374 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13938 13965
* 5 8812
s 13967
+ 13968 1
= 13969 385
imp 13970 89
all 13971
imp 13972 89
+ 390 13967
= 127 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 13973 13979
imp 13980 89
imp 309 13981
imp 902 13982
all 13983
all 13984
imp 13985 979
imp 13986 89
imp 13987 89
imp 374 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 496 13982
all 13997
all 13998
* 112 8644
s 14000
+ 14001 1
= 14002 519
imp 14003 89
all 14004
imp 14005 89
+ 524 14000
= 17 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14006 14012
imp 14013 89
imp 14014 89
imp 13999 14015
imp 14016 89
imp 14017 89
imp 374 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 13996 14026
all 14027
spec 1020 8048 1999
spec 14028 127 14029
spec 13966 59 14030
= 241 13447
imp 14032 89
all 14033
imp 14034 89
+ 13452 127
= 17 14036
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 14035 14041
imp 14042 89
imp 14043 89
imp 13445 14044
imp 14045 89
imp 14046 89
imp 374 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 13652 2247
all 14056
all 14057
= 1799 13657
imp 14059 89
all 14060
imp 14061 89
+ 13662 242
= 17 14063
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 14062 14068
imp 14069 89
imp 14070 89
imp 14058 14071
imp 14072 89
imp 14073 89
imp 374 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
* 242 112
s 14083
+ 14084 1
= 14085 13657
imp 14086 89
all 14087
imp 14088 89
+ 13662 14083
= 17 14090
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 14089 14095
imp 14096 89
imp 14097 89
imp 13927 14098
imp 14099 89
imp 14100 89
imp 374 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 13682 14109
imp 14082 14110
imp 1779 2446
all 14112
all 14113
imp 14114 1843
imp 14115 89
imp 14116 89
imp 374 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 1779 2247
all 14126
all 14127
imp 14128 1870
imp 14129 89
imp 14130 89
imp 374 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 1779 13982
all 14140
all 14141
= 1087 1802
imp 14143 89
all 14144
imp 14145 89
+ 1807 1085
= 17 14147
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 14146 14152
imp 14153 89
imp 14154 89
imp 14142 14155
imp 14156 89
imp 14157 89
imp 374 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14139 14166
imp 14125 14167
all 14168
spec 14169 5 1999
spec 14111 1 14170
mp 14055 14171 1999
mp 13582 14172 1999
mp 13924 14031 14173
subst 13787 13788 664 13897 14174
intro 14175
mp 13398 1999 1999
intro 14177
intro 14178
mp 13583 1999 14179
intro 14180
dne 14181
mp 13398 14176 14182
intro 14183
mp 13582 1999 1999
intro 14185
intro 14186
mp 13583 1999 14187
intro 14188
dne 14189
mp 13582 14184 14190
intro 14191
mp 13584 14192 1999
mp 13736 1999 14193
intro 14194
gen 14195
mp 13586 13691 14196
intro 14197
dne 14198
intro 14199
mp 13400 1999 14179
intro 14201
dne 14202
mp 13398 14200 14203
intro 14204
mp 13397 1999 1999
intro 14206
intro 14207
mp 13400 1999 14208
intro 14209
dne 14210
mp 13397 14205 14211
intro 14212
mp 13401 14213 1999
mp 13568 1999 14214
intro 14215
gen 14216
mp 13403 13523 14217
intro 14218
dne 14219
intro 14220
intro 14221
gen 14222
gen 14223
intro 14224
gen 14225
mp 13244 13383 14226
gen 14227
gen 14228
mp 1118 13184 14229
intro 14230
* 127 379
s 14232
+ 14233 1
= 14234 8250
imp 14235 89
all 14236
imp 14237 89
+ 8255 14232
= 17 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14238 14244
imp 14245 89
imp 14246 89
imp 8247 14247
imp 14248 89
imp 14249 89
imp 374 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
* 242 497
s 14259
+ 14260 1
= 14261 13413
imp 14262 89
all 14263
imp 14264 89
+ 13418 14259
= 17 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14265 14271
imp 14272 89
imp 14273 89
imp 13589 14274
imp 14275 89
imp 14276 89
imp 374 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
= 7 692
imp 14286 89
all 14287
imp 14288 89
* 1 692
+ 14290 5
= 379 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14289 14296
imp 14297 89
imp 14298 309
imp 13407 14299
all 14300
all 14301
imp 14302 89
imp 14273 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 822 309
imp 13617 14311
all 14312
all 14313
imp 14314 89
imp 13636 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
* 17 127
= 941 910
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
imp 908 14329
imp 14330 89
imp 14331 309
imp 902 14332
all 14333
all 14334
imp 14335 89
imp 898 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
all 14344
all 14345
spec 933 5 1999
spec 14346 1 14347
spec 931 263 14348
spec 14323 14324 14349
* 379 549
s 14351
+ 14352 1
= 14353 13623
imp 14354 89
all 14355
imp 14356 89
+ 13628 14351
= 17 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 14357 14363
imp 14364 89
imp 14365 89
imp 13620 14366
imp 14367 89
imp 14368 89
imp 374 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 13740 2194
all 14378
all 14379
* 497 941
s 14381
+ 14382 1
= 14383 13762
imp 14384 89
all 14385
imp 14386 89
+ 13767 14381
= 17 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 14387 14393
imp 14394 89
imp 14395 89
imp 14380 14396
imp 14397 89
imp 14398 89
imp 374 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
= 112 367
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
imp 365 14412
imp 14413 89
= 242 302
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 300 14419
imp 14420 89
= 242 1787
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
imp 1786 14426
imp 14427 89
imp 14421 14428
imp 13617 14429
all 14430
all 14431
= 112 14358
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 14357 14437
imp 14438 89
imp 14439 89
imp 14432 14440
imp 14441 89
imp 14442 89
imp 14414 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
spec 14405 5 1999
spec 14446 1 1999
* 51 112
s 14451
= 359 14452
imp 14453 89
all 14454
imp 14455 89
* 1 14452
+ 14457 51
= 127 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14456 14463
imp 14464 89
= 216 492
imp 14466 89
all 14467
imp 14468 89
= 216 1311
imp 14470 89
all 14471
imp 14472 89
* 51 127
s 14474
= 7 14475
imp 14476 89
all 14477
imp 14478 89
* 1 14475
+ 14480 5
= 242 14481
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 14479 14486
imp 14487 89
* 51 17
s 14489
= 7 14490
imp 14491 89
all 14492
imp 14493 89
* 1 14490
+ 14495 5
= 112 14496
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 14494 14501
imp 14502 89
imp 14488 14503
imp 14473 14504
spec 14301 0 1999
spec 14505 51 14506
spec 467 242 1999
mp 14469 14507 14508
mp 14465 14509 1999
mp 374 1999 14510
imp 6630 89
* 383 242
s 14513
= 1024 14514
imp 14515 89
all 14516
imp 14517 89
* 1 14514
+ 14519 1022
= 379 14520
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14518 14525
imp 14526 89
+ 383 1
= 14528 2450
imp 14529 89
all 14530
imp 14531 89
+ 6148 1
= 14533 1800
imp 14534 89
all 14535
imp 14536 89
* 6148 379
s 14538
= 7 14539
imp 14540 89
all 14541
imp 14542 89
* 1 14539
+ 14544 5
= 497 14545
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
imp 14543 14550
imp 14551 89
* 6148 127
s 14553
= 7 14554
imp 14555 89
all 14556
imp 14557 89
* 1 14554
+ 14559 5
= 242 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 14558 14565
imp 14566 89
imp 14552 14567
imp 14537 14568
* 1 549
imp 917 14298
imp 13740 14571
all 14572
spec 14573 6 1999
spec 14569 14570 14574
= 403 5
imp 14576 89
all 14577
imp 14578 89
= 14533 6
imp 14580 89
all 14581
imp 14582 89
imp 14579 14583
spec 175 6 1999
spec 14584 497 14585
mp 8279 14586 1999
mp 14532 14575 14587
= 403 941
imp 14589 89
all 14590
imp 14591 89
* 263 379
s 14593
= 7 14594
imp 14595 89
all 14596
imp 14597 89
* 1 14594
+ 14599 5
= 497 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14598 14605
imp 14606 89
= 1782 14539
imp 14608 89
all 14609
imp 14610 89
+ 14544 1780
= 497 14612
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 14611 14617
imp 14618 89
imp 14607 14619
imp 14592 14620
* 383 497
s 14622
= 2181 14623
imp 14624 89
all 14625
imp 14626 89
* 1 14623
+ 14628 2179
= 549 14629
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 14627 14634
imp 14635 89
imp 917 14636
imp 13652 14637
all 14638
spec 14639 5 1999
spec 14621 1 14640
mp 8279 14641 1999
all 14573
= 169 1231
imp 14644 89
all 14645
imp 14646 89
imp 14647 951
all 14648
all 14649
= 403 1800
imp 14651 89
all 14652
imp 14653 89
imp 350 14607
imp 14654 14655
imp 14650 14656
= 169 1181
imp 14658 89
all 14659
imp 14660 89
* 168 941
s 14662
= 7 14663
imp 14664 89
all 14665
imp 14666 89
* 1 14663
+ 14668 5
= 1153 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14667 14674
imp 14675 89
imp 14676 917
imp 14661 14677
all 14678
all 14679
imp 14298 917
imp 13740 14681
imp 14680 14682
all 14683
* 168 1153
s 14685
= 7 14686
imp 14687 89
all 14688
imp 14689 89
* 1 14686
+ 14691 5
= 1150 14692
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 14690 14697
imp 14698 89
imp 14699 950
imp 807 14700
all 14701
all 14702
imp 822 950
imp 958 14704
imp 14703 14705
all 14706
all 14707
* 168 1150
s 14709
= 7 14710
imp 14711 89
all 14712
imp 14713 89
* 1 14710
+ 14715 5
= 1147 14716
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
imp 14714 14721
imp 14722 89
= 1153 815
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 813 14728
imp 14729 89
imp 14723 14730
imp 807 14731
all 14732
all 14733
= 549 863
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
imp 861 14739
imp 14740 89
imp 14741 14676
imp 958 14742
imp 14734 14743
all 14744
all 14745
all 14746
* 168 1147
s 14748
= 7 14749
imp 14750 89
all 14751
imp 14752 89
* 1 14749
+ 14754 5
= 1304 14755
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 14753 14760
imp 14761 89
imp 14762 822
imp 807 14763
all 14764
all 14765
imp 965 14699
imp 958 14767
imp 14766 14768
all 14769
all 14770
all 14771
all 14772
= 1319 943
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 940 14778
imp 14779 89
imp 14780 822
imp 807 14781
all 14782
all 14783
= 1147 815
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 813 14789
imp 14790 89
imp 965 14791
imp 958 14792
imp 14784 14793
all 14794
all 14795
all 14796
all 14797
all 14798
spec 974 242 1999
spec 14799 127 14800
spec 14773 112 14801
spec 14747 17 14802
spec 14708 1311 14803
spec 14684 5 14804
spec 14657 1 14805
mp 14643 14806 1999
mp 13407 14807 1999
mp 309 14808 1999
mp 14298 14642 14809
mp 14527 14588 14810
intro 14811
= 25 549
imp 14813 89
all 14814
imp 14815 89
imp 1753 89
imp 14817 14579
imp 121 14818
spec 210 5 1999
spec 14819 497 14820
= 403 6
imp 14822 89
all 14823
imp 14824 89
imp 14825 121
spec 622 5 1999
spec 14826 497 14827
mp 13407 14828 1999
mp 14816 14821 14829
mp 14512 14830 1999
mp 8279 14812 14831
mp 1036 1999 14832
intro 14833
* 17 1153
s 14835
+ 14836 1
s 6
* 14838 127
s 14839
= 14837 14840
imp 14841 89
all 14842
imp 14843 89
* 1 14840
+ 14845 14835
= 242 14846
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
imp 14844 14851
imp 14852 89
s 1800
* 14854 127
s 14855
= 1782 14856
imp 14857 89
all 14858
imp 14859 89
* 1 14856
+ 14861 1780
= 242 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14860 14867
imp 14868 89
* 2450 112
s 14870
= 7 14871
imp 14872 89
all 14873
imp 14874 89
* 1 14871
+ 14876 5
= 127 14877
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 14875 14882
imp 14883 89
= 1312 14871
imp 14885 89
all 14886
imp 14887 89
+ 14876 497
= 127 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 14888 14894
imp 14895 89
* 1800 127
s 14897
= 2451 14898
imp 14899 89
all 14900
imp 14901 89
* 1 14898
+ 14903 549
= 242 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 14902 14909
imp 14910 89
= 7 14898
imp 14912 89
all 14913
imp 14914 89
+ 14903 5
= 242 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14915 14921
imp 14922 89
imp 14923 8064
imp 14911 14924
* 1277 242
s 14926
= 169 14927
imp 14928 89
all 14929
imp 14930 89
* 1 14927
+ 14932 17
= 379 14933
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 14931 14938
imp 14939 89
= 7 14927
imp 14941 89
all 14942
imp 14943 89
+ 14932 5
= 379 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 14944 14950
imp 14951 89
imp 14952 104
imp 14940 14953
all 14954
= 169 14594
imp 14956 89
all 14957
imp 14958 89
+ 14599 17
= 497 14960
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 14959 14965
imp 14966 89
imp 14607 104
imp 14967 14968
all 14969
all 14970
= 549 331
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 329 14976
imp 14977 89
= 549 343
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 342 14983
imp 14984 89
imp 14985 104
imp 14978 14986
all 14987
all 14988
all 14989
spec 356 112 1999
spec 14990 17 14991
spec 14971 497 14992
spec 14955 379 14993
spec 14925 1 14994
* 2450 242
s 14996
= 1312 14997
imp 14998 89
all 14999
imp 15000 89
* 1 14997
+ 15002 497
= 379 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 15001 15008
imp 15009 89
= 2451 2450
imp 15011 89
all 15012
imp 15013 89
= 2648 1800
imp 15015 89
all 15016
imp 15017 89
* 1800 379
s 15019
= 7 15020
imp 15021 89
all 15022
imp 15023 89
* 1 15020
+ 15025 5
= 497 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15024 15031
imp 15032 89
imp 15033 14923
imp 15018 15034
spec 14573 497 1999
spec 15035 379 15036
spec 92 1311 1999
mp 15014 15037 15038
mp 15010 15039 1999
mp 14896 14995 15040
= 169 736
imp 15042 89
all 15043
imp 15044 89
* 1 736
+ 15046 17
= 242 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 15045 15052
imp 15053 89
subst 15054 5 497 1999 1999
mp 14884 15041 15055
subst 14869 379 1 15056 1999
subst 14853 497 5 7398 15057
mp 1036 1999 15058
intro 15059
mp 14512 14834 15060
intro 15061
dne 15062
intro 15063
intro 15064
gen 15065
gen 15066
mp 13589 1999 15067
mp 14273 15068 1999
intro 15069
mp 14276 14511 15070
intro 15071
mp 14279 14450 15072
intro 15073
mp 14448 14449 15074
intro 15075
intro 15076
mp 14302 1999 1999
intro 15078
intro 15079
mp 14304 1999 15080
intro 15081
dne 15082
mp 14302 15077 15083
intro 15084
mp 14273 1999 1999
intro 15086
intro 15087
mp 14304 1999 15088
intro 15089
dne 15090
mp 14273 15085 15091
intro 15092
mp 14305 15093 1999
mp 14407 1999 15094
intro 15095
gen 15096
mp 14307 1999 15097
intro 15098
dne 15099
mp 14377 1999 15100
intro 15101
gen 15102
mp 14310 14350 15103
intro 15104
dne 15105
intro 15106
mp 898 1999 1999
intro 15108
intro 15109
mp 980 1999 15110
intro 15111
dne 15112
mp 898 15107 15113
intro 15114
mp 978 1999 1999
intro 15116
intro 15117
mp 980 1999 15118
intro 15119
dne 15120
mp 978 15115 15121
intro 15122
mp 981 1999 1999
intro 15124
intro 15125
mp 983 1999 15126
intro 15127
dne 15128
mp 981 15123 15129
intro 15130
mp 374 1999 1999
intro 15132
intro 15133
mp 983 1999 15134
intro 15135
dne 15136
mp 374 15131 15137
intro 15138
mp 984 15139 1999
mp 14285 1999 15140
intro 15141
gen 15142
mp 986 1999 15143
intro 15144
dne 15145
mp 14258 1999 15146
intro 15147
gen 15148
mp 989 1999 15149
intro 15150
dne 15151
intro 15152
gen 15153
gen 15154
gen 15155
mp 1021 14231 15156
intro 15157
* 263 497
s 15159
= 7 15160
imp 15161 89
all 15162
imp 15163 89
* 1 15160
+ 15165 5
= 549 15166
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 15164 15171
imp 15172 89
imp 15173 89
all 15174
imp 950 89
all 15176
imp 15177 89
= 1153 302
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
imp 300 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
all 15188
spec 490 379 1999
spec 15189 242 15190
spec 15178 5 15191
= 169 15160
imp 15193 89
all 15194
imp 15195 89
+ 15165 17
= 549 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15196 15202
imp 15203 89
* 240 549
s 15205
= 7 15206
imp 15207 89
all 15208
imp 15209 89
* 1 15206
+ 15211 5
= 941 15212
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
imp 15210 15217
imp 15218 89
= 169 695
imp 15220 89
all 15221
imp 15222 89
* 1 695
+ 15224 17
= 379 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 15223 15230
imp 15231 89
= 7 695
imp 15233 89
all 15234
imp 15235 89
+ 15224 5
= 379 15237
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 15236 15242
imp 15243 89
* 240 379
s 15245
= 169 15246
imp 15247 89
all 15248
imp 15249 89
* 1 15246
+ 15251 17
= 497 15252
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 15250 15257
imp 15258 89
= 7 15246
imp 15260 89
all 15261
imp 15262 89
+ 15251 5
= 497 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 15263 15269
imp 15270 89
imp 15271 104
imp 15259 15272
* 243 497
s 15274
= 169 15275
imp 15276 89
all 15277
imp 15278 89
* 1 15275
+ 15280 17
= 549 15281
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 15279 15286
imp 15287 89
= 7 15275
imp 15289 89
all 15290
imp 15291 89
+ 15280 5
= 549 15293
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 15292 15298
imp 15299 89
imp 15300 104
imp 15288 15301
all 15302
* 263 549
s 15304
= 169 15305
imp 15306 89
all 15307
imp 15308 89
* 1 15305
+ 15310 17
= 941 15311
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
imp 15309 15316
imp 15317 89
= 7 15305
imp 15319 89
all 15320
imp 15321 89
+ 15310 5
= 941 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 15322 15328
imp 15329 89
imp 15330 104
imp 15318 15331
all 15332
all 15333
= 1153 331
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 329 15339
imp 15340 89
= 1153 343
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 342 15346
imp 15347 89
imp 15348 104
imp 15341 15349
all 15350
all 15351
all 15352
spec 356 242 1999
spec 15353 127 15354
spec 15334 17 15355
spec 15303 1 15356
spec 15273 5 15357
= 403 127
imp 15359 89
all 15360
imp 15361 89
= 241 242
imp 15363 89
all 15364
imp 15365 89
imp 15219 15271
imp 15366 15367
imp 902 14677
all 15369
spec 15370 17 1999
spec 15368 1 15371
mp 15362 15372 1999
mp 15173 15373 1999
mp 15244 15358 15374
mp 15232 15375 1999
subst 15219 1 5 15376 1999
mp 15204 1999 15377
intro 15378
gen 15379
mp 15175 15192 15380
intro 15381
dne 15382
intro 15383
intro 15384
intro 15385
gen 15386
gen 15387
gen 15388
gen 15389
gen 15390
gen 15391
gen 15392
mp 975 15158 15393
intro 15394
imp 679 638
imp 224 15396
all 15397
+ 2786 1
= 15399 5
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 15398 15404
imp 15405 89
imp 15406 89
imp 224 15407
imp 15408 89
imp 15409 89
all 15410
+ 379 112
+ 15412 1
= 15413 5
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 641 15418
imp 15419 89
imp 15420 89
imp 224 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
spec 651 113 1999
spec 15426 5 15427
imp 950 309
imp 548 15429
all 15430
all 15431
imp 15432 89
imp 1052 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 917 870
imp 902 15442
all 15443
all 15444
imp 15445 89
all 15446
+ 242 1
= 15448 5
imp 15449 89
all 15450
imp 15451 89
imp 2981 89
all 15453
imp 15454 89
imp 15455 638
imp 224 15456
all 15457
+ 379 1
= 15459 5
imp 15460 89
all 15461
imp 15462 89
imp 950 870
imp 548 15464
all 15465
all 15466
imp 15467 89
all 15468
imp 15469 89
imp 15463 15470
imp 15458 15471
imp 224 15472
+ 497 1
= 15474 5
imp 15475 89
all 15476
imp 15477 89
imp 14676 870
imp 807 15479
all 15480
all 15481
imp 15482 89
all 15483
imp 15484 89
imp 15478 15485
imp 641 15486
imp 224 15487
all 15488
= 7318 5
imp 15490 89
all 15491
imp 15492 89
= 1150 815
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 813 15498
imp 15499 89
imp 15500 870
imp 807 15501
all 15502
all 15503
imp 15504 89
all 15505
imp 15506 89
imp 15493 15507
imp 641 15508
imp 224 15509
all 15510
all 15511
spec 883 127 1999
spec 15512 112 15513
spec 15489 17 15514
spec 15473 1 15515
mp 224 15516 1999
mp 15398 15517 1999
= 15448 2786
imp 15519 89
all 15520
imp 15521 89
= 15459 15412
imp 15523 89
all 15524
imp 15525 89
imp 15417 15463
imp 15526 15527
= 15474 17
imp 15529 89
all 15530
imp 15531 89
imp 108 15478
imp 15532 15533
all 15534
+ 127 5
spec 125 127 1999
spec 15535 15536 15537
spec 15528 1 15538
= 15536 15536
spec 15520 5 1999
refl 15536
law 15542
mp 15540 15541 15543
intro 15544
mp 15522 15539 15545
mp 15403 15546 1999
mp 15452 15518 15547
= 1799 8284
imp 15549 89
all 15550
imp 15551 89
+ 8289 242
= 17 15553
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
imp 15552 15558
imp 15559 89
imp 14676 309
imp 8279 15561
all 15562
all 15563
imp 15564 89
imp 15560 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
* 243 112
s 15574
= 241 15575
imp 15576 89
all 15577
imp 15578 89
* 1 15575
+ 15580 127
= 5 15581
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
imp 15579 15586
imp 15587 89
= 127 14291
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
imp 14289 15593
imp 15594 89
= 112 14291
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 14289 15600
imp 15601 89
imp 15595 15602
imp 548 15603
all 15604
all 15605
imp 15606 89
imp 15588 15607
imp 15608 89
imp 15609 89
all 15610
imp 15455 727
imp 224 15612
all 15613
imp 3165 89
all 15615
imp 15616 89
imp 15617 793
imp 224 15618
all 15619
* 492 127
s 15621
= 169 15622
imp 15623 89
all 15624
imp 15625 89
* 1 15622
+ 15627 17
= 5 15628
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 15626 15633
imp 15634 89
= 242 815
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
imp 813 15640
imp 15641 89
imp 15642 829
imp 8279 15643
all 15644
all 15645
imp 15646 89
imp 15635 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 634 15652
imp 15620 15653
imp 789 15654
imp 634 683
imp 224 15656
all 15657
= 5 15225
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 15223 15663
imp 15664 89
= 379 910
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 908 15670
imp 15671 89
= 112 910
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 908 15677
imp 15678 89
imp 15672 15679
imp 807 15680
all 15681
all 15682
imp 15683 89
imp 15665 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 679 15689
imp 15658 15690
imp 675 15691
all 15692
spec 845 1 1999
spec 844 5 15694
spec 15693 112 15695
spec 15655 17 15696
mp 220 15697 1999
mp 15614 15698 1999
= 15413 17
imp 15700 89
all 15701
imp 15702 89
= 113 15412
imp 15704 89
all 15705
imp 15706 89
+ 497 127
= 128 15708
imp 15709 89
all 15710
imp 15711 89
+ 15708 1
= 15713 5
imp 15714 89
all 15715
imp 15716 89
imp 15717 855
imp 15712 15718
= 15448 17
imp 15720 89
all 15721
imp 15722 89
imp 108 15452
imp 15723 15724
all 15725
spec 125 17 1999
spec 15726 2786 15727
spec 15719 5 15728
+ 17 242
= 15730 2786
spec 15705 242 1999
spec 12931 242 12932
mp 15731 15732 15733
intro 15734
mp 15707 15729 15735
mp 15703 15736 1999
mp 117 15699 15737
= 2198 13447
imp 15739 89
all 15740
imp 15741 89
+ 13452 379
= 17 15743
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 15742 15748
imp 15749 89
imp 14699 309
imp 13442 15751
all 15752
all 15753
imp 15754 89
imp 15750 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
spec 15761 1 1999
imp 950 15602
imp 548 15765
all 15766
all 15767
imp 15768 89
imp 15588 15769
imp 15770 89
spec 15568 17 1999
mp 15588 1999 1999
= 403 549
imp 15774 89
all 15775
imp 15776 89
= 242 14600
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 14598 15782
imp 15783 89
= 127 14600
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 14598 15789
imp 15790 89
imp 15784 15791
imp 15777 15792
= 242 910
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
imp 908 15798
imp 15799 89
imp 15672 15800
imp 13442 15801
all 15802
spec 15803 5 1999
spec 15793 1 15804
mp 548 15805 1999
* 263 941
s 15807
= 7 15808
imp 15809 89
all 15810
imp 15811 89
* 1 15808
+ 15813 5
= 1153 15814
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 15812 15819
imp 15820 89
imp 15821 15784
imp 15777 15822
imp 14699 15672
imp 13442 15824
all 15825
spec 15826 5 1999
spec 15823 1 15827
mp 548 15828 1999
mp 950 15829 1999
mp 15595 15806 15830
intro 15831
intro 15832
gen 15833
gen 15834
mp 15768 15773 15835
intro 15836
mp 15771 15772 15837
intro 15838
mp 15570 15764 15839
intro 15840
intro 15841
mp 15606 1999 1999
intro 15843
intro 15844
mp 15608 1999 15845
intro 15846
dne 15847
mp 15606 15842 15848
intro 15849
intro 15773
intro 15851
mp 15608 1999 15852
intro 15853
dne 15854
mp 15588 15850 15855
intro 15856
mp 15609 15857 1999
mp 15763 1999 15858
intro 15859
gen 15860
mp 15611 15738 15861
intro 15862
dne 15863
mp 15573 1999 15864
intro 15865
gen 15866
mp 15447 15548 15867
intro 15868
dne 15869
intro 15870
mp 15403 1999 1999
intro 15872
intro 15873
mp 15405 1999 15874
intro 15875
dne 15876
mp 15403 15871 15877
intro 15878
mp 15398 1999 1999
intro 15880
intro 15881
mp 15405 1999 15882
intro 15883
dne 15884
mp 15398 15879 15885
intro 15886
mp 15406 1999 1999
intro 15888
intro 15889
mp 15408 1999 15890
intro 15891
dne 15892
mp 15406 15887 15893
intro 15894
mp 224 1999 1999
intro 15896
intro 15897
mp 15408 1999 15898
intro 15899
dne 15900
mp 224 15895 15901
intro 15902
mp 15409 15903 1999
mp 15441 1999 15904
intro 15905
gen 15906
mp 15411 15428 15907
intro 15908
dne 15909
gen 15910
gen 15911
gen 15912
gen 15913
mp 934 15395 15914
intro 15915
= 169 127
imp 15917 89
all 15918
imp 15919 89
imp 917 15602
imp 15920 15921
all 15922
all 15923
imp 15924 89
all 15925
imp 15926 89
imp 634 15927
all 15928
imp 2393 89
all 15930
imp 15931 89
spec 15928 5 1999
spec 92 5 1999
mp 15932 15933 15934
intro 15935
= 169 240
imp 15937 89
all 15938
imp 15939 89
imp 15940 15921
all 15941
all 15942
imp 15943 89
all 15944
imp 15945 89
imp 734 15946
imp 15928 15947
all 15948
imp 378 871
all 15950
all 15951
imp 15952 89
all 15953
imp 15954 89
imp 8443 15955
ind 15928
= 0 302
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 300 15962
imp 15963 89
imp 14298 15964
imp 378 15965
all 15966
all 15967
spec 15953 0 1999
= 169 17
imp 15970 89
all 15971
imp 15972 89
spec 181 5 1999
= 403 0
imp 15975 89
all 15976
imp 15977 89
imp 97 14579
imp 15978 15979
= 241 17
imp 15981 89
all 15982
imp 15983 89
= 241 5
imp 15985 89
all 15986
imp 15987 89
imp 108 15988
imp 15984 15989
all 15990
spec 125 6 1999
spec 15991 0 15992
spec 15980 5 15993
mp 378 15994 1999
mp 8443 15995 8445
mp 15973 15974 15996
intro 15997
dne 15998
intro 15999
intro 16000
gen 16001
gen 16002
mp 15968 15969 16003
intro 16004
intro 16005
mp 15956 15957 16006
mp 634 1999 1999
imp 950 829
imp 6144 16009
all 16010
all 16011
imp 16012 89
all 16013
imp 16014 89
imp 14607 89
all 16016
imp 917 89
all 16018
imp 16019 89
= 941 302
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 300 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
all 16030
spec 490 242 1999
spec 16031 127 16032
spec 16020 5 16033
imp 14676 15679
imp 496 16035
all 16036
all 16037
imp 16038 89
all 16039
imp 16040 89
* 240 242
s 16042
= 169 16043
imp 16044 89
all 16045
imp 16046 89
* 1 16043
+ 16048 17
= 5 16049
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
imp 16047 16054
imp 16055 89
imp 15800 15679
imp 902 16057
all 16058
all 16059
imp 16060 89
imp 16056 16061
imp 16062 89
imp 16063 89
all 16064
= 59 379
imp 16066 89
all 16067
imp 16068 89
imp 15455 16069
imp 224 16070
all 16071
* 243 379
s 16073
= 169 16074
imp 16075 89
all 16076
imp 16077 89
* 1 16074
+ 16079 17
= 5 16080
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16078 16085
imp 16086 89
= 379 943
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 940 16092
imp 16093 89
= 112 943
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 940 16099
imp 16100 89
imp 16094 16101
imp 548 16102
all 16103
all 16104
imp 16105 89
imp 16087 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 15455 16111
imp 16072 16112
imp 6331 16113
= 216 379
imp 16115 89
all 16116
imp 16117 89
= 59 497
imp 16119 89
all 16120
imp 16121 89
imp 634 16122
imp 224 16123
all 16124
= 5 15197
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 15196 16130
imp 16131 89
= 497 14669
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
imp 14667 16137
imp 16138 89
= 112 14669
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
imp 14667 16144
imp 16145 89
imp 16139 16146
imp 807 16147
all 16148
all 16149
imp 16150 89
imp 16132 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 15617 16156
imp 16125 16157
imp 16118 16158
all 16159
= 549 815
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 813 16165
imp 16166 89
imp 16167 829
imp 807 16168
all 16169
all 16170
imp 16171 89
imp 803 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
imp 634 16177
imp 796 16178
imp 789 16179
all 16180
all 16181
spec 845 5 1999
spec 16182 112 16183
spec 16160 17 16184
spec 16114 1 16185
mp 675 16186 1999
imp 1354 89
all 16188
imp 16189 89
imp 16190 16069
imp 224 16191
spec 16192 1 1999
mp 224 16193 1999
= 128 379
imp 16195 89
all 16196
imp 16197 89
= 25 242
imp 16199 89
all 16200
imp 16201 89
imp 15452 108
imp 16202 16203
spec 125 1 1999
spec 124 112 16205
spec 16204 242 16206
mp 679 16207 1999
mp 16198 16208 1999
mp 15617 16194 16209
intro 16210
intro 16211
gen 16212
mp 686 16187 16213
= 15474 127
imp 16215 89
all 16216
imp 16217 89
imp 15493 108
imp 14816 16219
spec 124 379 16205
spec 16220 112 16221
* 240 497
s 16223
= 7 16224
imp 16225 89
all 16226
imp 16227 89
* 1 16224
+ 16229 5
= 549 16230
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
imp 16228 16235
imp 16236 89
imp 3387 89
all 16238
imp 16239 89
imp 16237 16240
imp 3571 89
all 16242
imp 16243 89
imp 950 16244
all 16245
imp 1699 89
all 16247
imp 16248 89
imp 15185 16249
all 16250
all 16251
spec 850 379 1999
spec 16252 242 16253
spec 16246 17 16254
spec 16241 1 16255
mp 14607 16256 1999
mp 16190 16222 16257
mp 16218 16258 1999
mp 679 16214 16259
imp 14699 16101
imp 8244 16261
all 16262
all 16263
imp 16264 89
all 16265
imp 16266 89
spec 16265 1 1999
= 5 242
imp 16269 89
= 403 497
imp 16271 89
all 16272
imp 16273 89
= 379 15323
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
imp 15322 16279
imp 16280 89
= 127 15323
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
imp 15322 16286
imp 16287 89
imp 16281 16288
imp 16274 16289
= 242 14669
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 14667 16295
imp 16296 89
imp 16139 16297
imp 8279 16298
all 16299
spec 16300 5 1999
spec 16290 1 16301
mp 902 16302 1999
* 263 1153
s 16304
= 7 16305
imp 16306 89
all 16307
imp 16308 89
* 1 16305
+ 16310 5
= 1150 16311
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
imp 16309 16316
imp 16317 89
imp 16318 16281
imp 16274 16319
imp 14723 16139
imp 8279 16321
all 16322
spec 16323 5 1999
spec 16320 1 16324
mp 902 16325 1999
mp 14676 16326 1999
mp 15800 16303 16327
intro 16328
= 25 379
imp 16330 89
all 16331
imp 16332 89
spec 14819 242 14820
spec 14826 242 14827
mp 496 16335 1999
mp 16333 16334 16336
mp 16270 16337 1999
mp 902 16329 16338
mp 15679 1999 16339
intro 16340
* 6 549
s 16342
= 169 16343
imp 16344 89
all 16345
imp 16346 89
* 1 16343
+ 16348 17
= 127 16349
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
imp 16347 16354
imp 16355 89
subst 1930 5 242 1999 6404
* 492 941
s 16358
= 7 16359
imp 16360 89
all 16361
imp 16362 89
* 1 16359
+ 16364 5
= 1153 16365
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 16363 16370
imp 16371 89
* 1311 549
s 16373
= 7 16374
imp 16375 89
all 16376
imp 16377 89
* 1 16374
+ 16379 5
= 127 16380
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
imp 16378 16385
imp 16386 89
= 241 16359
imp 16388 89
all 16389
imp 16390 89
+ 16364 127
= 1153 16392
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 16391 16397
imp 16398 89
* 1311 1153
s 16400
= 1799 16401
imp 16402 89
all 16403
imp 16404 89
* 1 16401
+ 16406 242
= 1150 16407
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
imp 16405 16412
imp 16413 89
= 7 16401
imp 16415 89
all 16416
imp 16417 89
+ 16406 5
= 1150 16419
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 16418 16424
imp 16425 89
imp 16426 7841
imp 16414 16427
* 2450 1150
s 16429
= 169 16430
imp 16431 89
all 16432
imp 16433 89
* 1 16430
+ 16435 17
= 1147 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 16434 16441
imp 16442 89
= 7 16430
imp 16444 89
all 16445
imp 16446 89
+ 16435 5
= 1147 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 16447 16453
imp 16454 89
imp 16455 104
imp 16443 16456
all 16457
* 263 1147
s 16459
= 169 16460
imp 16461 89
all 16462
imp 16463 89
* 1 16460
+ 16465 17
= 1304 16466
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
imp 16464 16471
imp 16472 89
= 7 16460
imp 16474 89
all 16475
imp 16476 89
+ 16465 5
= 1304 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 16477 16483
imp 16484 89
imp 16485 104
imp 16473 16486
all 16487
all 16488
= 1319 331
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 329 16494
imp 16495 89
= 1319 343
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 342 16501
imp 16502 89
imp 16503 104
imp 16496 16504
all 16505
all 16506
all 16507
spec 356 941 1999
spec 16508 549 16509
spec 16489 242 16510
spec 16458 112 16511
spec 16428 1 16512
mp 16399 16513 1999
mp 16372 16514 1999
subst 16387 112 1 16515 1999
intro 16516
* 6 1153
s 16518
= 169 16519
imp 16520 89
all 16521
imp 16522 89
* 1 16519
+ 16524 17
= 1150 16525
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 16523 16530
imp 16531 89
subst 6351 242 5 16357 7134
subst 16532 5 242 16533 1999
mp 16372 16517 16534
subst 16356 242 5 16357 16535
mp 15679 1999 16536
intro 16537
mp 16270 16341 16538
intro 16539
dne 16540
intro 16541
intro 16542
gen 16543
gen 16544
mp 16038 16268 16545
intro 16546
intro 16547
mp 16060 1999 1999
intro 16549
intro 16550
mp 16062 1999 16551
intro 16552
dne 16553
mp 16060 16548 16554
intro 16555
mp 16056 1999 1999
intro 16557
intro 16558
mp 16062 1999 16559
intro 16560
dne 16561
mp 16056 16556 16562
intro 16563
mp 16063 16564 1999
mp 16267 1999 16565
intro 16566
gen 16567
mp 16065 16260 16568
intro 16569
dne 16570
mp 16041 1999 16571
intro 16572
gen 16573
mp 16017 16034 16574
intro 16575
dne 16576
mp 16015 1999 16577
intro 16578
gen 16579
mp 15926 16008 16580
intro 16581
dne 16582
intro 16583
= 25 168
imp 16585 89
all 16586
imp 16587 89
imp 186 108
imp 16588 16589
spec 124 193 16205
spec 16590 17 16591
spec 102 1 1999
mp 102 16592 16593
mp 734 16594 1999
mp 634 16584 16595
intro 16596
intro 16597
gen 16598
mp 15949 16007 16599
mp 15929 15936 16600
intro 16601
intro 16602
intro 16603
gen 16604
gen 16605
gen 16606
gen 16607
mp 884 15916 16608
intro 16609
mp 306 1999 1999
intro 16611
intro 16612
mp 308 1999 16613
intro 16614
dne 16615
+ 5 301
= 16617 127
spec 16200 301 1999
* 5 325
+ 17 16620
= 16621 1
subst 6326 127 302 1999 7095
= 25 42
spec 15 5 1999
spec 16624 301 16625
subst 16622 302 127 16623 16626
mp 16618 16619 16627
intro 16628
mp 16202 1999 16629
intro 16630
gen 16631
mp 305 16616 16632
intro 16633
dne 16634
intro 16635
gen 16636
gen 16637
gen 16638
gen 16639
mp 851 16610 16640
intro 16641
* 6 242
s 16643
* 16644 1
* 16043 17
s 16646
= 16645 16647
imp 16648 89
all 16649
imp 16650 89
imp 6293 16651
all 16652
imp 16653 89
all 16654
imp 204 683
imp 224 16656
all 16657
* 6 379
s 16659
* 16660 1
* 14594 17
s 16662
= 16661 16663
imp 16664 89
all 16665
imp 16666 89
imp 734 16667
all 16668
imp 16669 89
all 16670
imp 16671 89
imp 16658 16672
imp 675 16673
spec 751 17 1999
spec 16674 5 16675
mp 789 16676 1999
mp 796 16677 1999
= 403 16043
imp 16679 89
all 16680
imp 16681 89
+ 16048 112
= 5 16683
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 16682 16688
imp 16689 89
imp 917 15679
imp 902 16691
all 16692
all 16693
imp 16694 89
imp 16690 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
* 325 5
s 16701
* 324 242
+ 16703 17
* 16702 16704
+ 242 16705
= 16706 331
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
imp 329 16711
imp 16712 89
* 16074 112
s 16714
* 16073 497
+ 16716 127
* 16715 16717
+ 497 16718
= 16719 815
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
imp 813 16724
imp 16725 89
imp 822 16726
imp 807 16727
all 16728
all 16729
imp 16730 89
imp 16713 16731
imp 16732 89
s 310
* 295 127
+ 16735 5
* 16734 16736
+ 127 16737
spec 16698 16738 1999
= 25 324
imp 16740 89
all 16741
imp 16742 89
imp 121 14825
spec 175 5 1999
spec 16744 295 16745
= 128 324
imp 16747 89
all 16748
imp 16749 89
= 25 127
imp 16751 89
all 16752
imp 16753 89
= 113 242
imp 16755 89
all 16756
imp 16757 89
imp 15452 121
imp 16758 16759
= 128 17
imp 16761 89
all 16762
imp 16763 89
imp 108 855
imp 16764 16765
all 16766
spec 125 5 1999
spec 16767 112 16768
spec 16760 295 16769
mp 16754 16770 1999
+ 14474 1
= 16772 324
imp 16773 89
all 16774
imp 16775 89
= 128 14474
imp 16777 89
all 16778
imp 16779 89
* 51 242
= 15448 16781
imp 16782 89
all 16783
imp 16784 89
+ 16781 1
= 16786 5
imp 16787 89
all 16788
imp 16789 89
imp 16790 15452
imp 16785 16791
= 15459 17
imp 16793 89
all 16794
imp 16795 89
imp 108 15463
imp 16796 16797
all 16798
spec 125 112 1999
spec 16799 14451 16800
spec 16792 295 16801
= 112 14451
imp 7841 15452
spec 110 112 1999
spec 16804 14451 16805
= 1 14474
spec 56 112 1999
refl 14451
law 16809
subst 16807 14451 112 16808 16810
mp 16803 16806 16811
mp 16780 16802 16812
= 128 127
imp 16814 89
all 16815
imp 16816 89
= 216 263
imp 16818 89
all 16819
imp 16820 89
= 216 240
imp 16822 89
all 16823
imp 16824 89
= 16786 248
imp 16826 89
all 16827
imp 16828 89
imp 15452 16829
imp 16825 16830
= 216 243
imp 16832 89
all 16833
imp 16834 89
+ 14489 1
= 16836 569
imp 16837 89
all 16838
imp 16839 89
imp 108 16840
imp 16835 16841
all 16842
= 16836 148
imp 16844 89
all 16845
imp 16846 89
imp 108 16847
imp 789 16848
all 16849
all 16850
spec 157 51 1999
spec 16851 168 16852
spec 16843 112 16853
spec 16831 112 16854
spec 467 17 1999
mp 16821 16855 16856
spec 92 112 1999
mp 16817 16857 16858
mp 16776 16813 16859
mp 16750 16771 16860
mp 16743 16746 16861
mp 329 1999 16862
* 1 16736
+ 16864 127
* 16865 296
+ 16866 5
= 16738 16867
spec 16708 16865 1999
s 766
* 16870 16704
+ 242 16871
* 1 16704
+ 16873 242
* 16874 325
+ 16875 17
= 16872 16876
* 16043 1
s 16878
* 16042 379
+ 16880 5
* 16879 16881
+ 379 16882
* 1 16881
+ 16884 379
* 16885 16043
+ 16886 5
= 16883 16887
all 16888
* 16074 1
s 16890
* 16073 17
+ 16892 5
* 16891 16893
+ 17 16894
* 1 16893
+ 16896 17
* 16897 16074
+ 16898 5
= 16895 16899
all 16900
all 16901
spec 764 295 1999
spec 16902 127 16903
spec 16889 5 16904
spec 16877 1 16905
mp 16868 16869 16906
intro 16907
mp 16710 16863 16908
intro 16909
mp 16713 1999 16910
* 809 1
= 16912 16718
imp 16913 89
all 16914
imp 16915 89
* 15160 1
= 16917 5
imp 16918 89
all 16919
imp 16920 89
+ 549 5
= 16922 15197
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
imp 15196 16927
imp 16928 89
imp 16921 16929
imp 15204 16930
+ 16880 112
* 16647 16932
= 169 15206
imp 16934 89
all 16935
imp 16936 89
+ 15211 17
= 941 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
imp 16937 16943
imp 16944 89
* 15206 1
= 16946 5
imp 16947 89
all 16948
imp 16949 89
+ 941 5
= 16951 16938
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
imp 16937 16956
imp 16957 89
imp 16950 16958
imp 16945 16959
all 16960
= 169 15808
imp 16962 89
all 16963
imp 16964 89
+ 15813 17
= 1153 16966
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
imp 16965 16971
imp 16972 89
* 15808 1
= 16974 5
imp 16975 89
all 16976
imp 16977 89
= 7342 16966
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
imp 16965 16983
imp 16984 89
imp 16978 16985
imp 16973 16986
all 16987
all 16988
= 1150 331
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 329 16994
imp 16995 89
= 6721 331
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 329 17001
imp 17002 89
imp 770 17003
imp 16996 17004
all 17005
all 17006
all 17007
spec 784 379 1999
spec 17008 242 17009
spec 16989 5 17010
spec 16961 1 17011
spec 16931 16933 17012
mp 822 17013 1999
= 16912 16715
imp 17015 89
all 17016
imp 17017 89
* 492 497
s 17019
* 17020 127
s 17021
= 16917 17022
imp 17023 89
all 17024
imp 17025 89
* 17022 5
= 16917 17027
imp 17028 89
all 17029
imp 17030 89
imp 17026 17031
= 16946 17
imp 17033 89
all 17034
imp 17035 89
= 16946 69
imp 17037 89
all 17038
imp 17039 89
imp 17036 17040
all 17041
spec 619 16644 1999
spec 17042 16647 17043
spec 17032 16932 17044
= 7 379
imp 17046 89
all 17047
imp 17048 89
* 6 497
s 17050
* 17051 1
= 17052 17022
imp 17053 89
all 17054
imp 17055 89
imp 17049 17056
spec 17057 5 1999
mp 807 17058 1999
mp 17018 17045 17059
mp 16916 17014 17060
intro 17061
intro 17062
gen 17063
gen 17064
mp 16730 16911 17065
intro 17066
mp 16733 16739 17067
intro 17068
mp 16700 1999 17069
intro 17070
gen 17071
mp 16655 16678 17072
intro 17073
dne 17074
intro 17075
intro 17076
intro 17077
gen 17078
gen 17079
gen 17080
gen 17081
mp 846 16642 17082
intro 17083
mp 329 1999 1999
intro 17085
intro 17086
mp 337 1999 17087
intro 17088
dne 17089
mp 329 1999 17090
mp 335 1999 1999
intro 17092
intro 17093
mp 337 1999 17094
intro 17095
dne 17096
+ 379 17
= 17098 16683
imp 17099 89
all 17100
imp 17101 89
= 16878 17
imp 17103 89
all 17104
+ 497 112
+ 16079 127
= 17106 17107
imp 17108 89
all 17109
imp 17110 89
* 8 16043
+ 17112 112
= 17098 17113
spec 17109 8 1999
* 18 16074
+ 17116 127
= 7091 17117
* 5 16043
+ 17119 112
refl 379
law 17121
subst 2013 379 17120 1999 17122
* 17 16074
+ 17124 127
+ 17125 1
= 17126 17117
* 16074 5
= 1 17128
refl 16878
law 17130
subst 17129 16878 17 1999 17131
subst 1911 17 16878 17132 6458
+ 17125 17128
= 17134 1
* 127 242
* 1 17136
* 5 17136
+ 432 112
+ 17138 17139
+ 5 17140
+ 8347 17141
+ 17137 17142
+ 1 17143
= 1 17117
= 17117 1
+ 17138 432
+ 5 17147
+ 8347 17148
+ 17137 17149
+ 1 17150
+ 17151 112
* 17 13800
* 17 379
+ 17153 17154
+ 17 17155
+ 380 17156
+ 13801 17157
+ 5 17158
+ 17159 127
= 17160 1
+ 17150 112
+ 1 17162
+ 17158 127
+ 5 17164
= 17165 8
= 17164 1
+ 17149 112
+ 17137 17168
+ 17157 127
+ 13801 17170
+ 13801 1
= 17171 17172
= 17170 1
+ 17148 112
+ 8347 17175
+ 17156 127
+ 380 17177
+ 380 1
= 17178 17179
= 17177 1
+ 17147 112
+ 5 17182
+ 17155 127
+ 17 17184
= 17185 25
+ 17155 1
+ 17154 1
+ 17153 17188
= 17187 17189
* 112 13826
+ 17191 5
+ 17192 1
+ 17191 8
= 17193 17194
all 17195
spec 23 17138 1999
spec 17196 432 17197
spec 17190 112 17198
refl 17183
law 17200
subst 17186 17182 17140 17199 17201
+ 17156 1
+ 17 17187
= 17203 17204
+ 112 8
= 159 17206
all 17207
spec 23 5 1999
spec 17208 17147 17209
spec 17205 112 17210
subst 17181 17183 17141 17202 17211
refl 17176
law 17213
subst 17180 17175 17141 17212 17214
+ 17157 1
+ 380 17203
= 17216 17217
+ 13794 5
+ 17219 1
+ 13794 8
= 17220 17221
all 17222
spec 23 8347 1999
spec 17223 17148 17224
spec 17218 112 17225
subst 17174 17176 17142 17215 17226
refl 17169
law 17228
subst 17173 17168 17142 17227 17229
+ 17158 1
+ 13801 17216
= 17231 17232
* 17 13826
+ 17234 5
+ 17235 1
+ 17234 8
= 17236 17237
all 17238
spec 23 17137 1999
spec 17239 17149 17240
spec 17233 112 17241
subst 17167 17169 17143 17230 17242
refl 17163
law 17244
subst 17166 17162 17143 17243 17245
+ 17159 1
+ 5 17231
= 17247 17248
spec 23 1 1999
spec 22 17150 17250
spec 17249 112 17251
subst 17161 17163 17144 17246 17252
= 17117 6060
= 17116 1
+ 17136 242
+ 51 17256
* 13 17257
+ 13800 379
+ 51 17259
* 12893 17260
= 17261 1
+ 17137 8347
+ 1 17263
+ 17264 17148
+ 13801 380
+ 5 17266
+ 17267 17156
= 17268 1
+ 17263 17148
+ 1 17270
+ 17266 17156
+ 5 17272
= 17273 8
+ 17266 1
+ 13801 17179
= 17275 17276
spec 17239 8347 17240
spec 17277 17148 17278
refl 17271
law 17280
subst 17274 17270 17150 17279 17281
+ 17267 1
+ 5 17275
= 17283 17284
spec 22 17263 17250
spec 17285 17148 17286
subst 17269 17271 17151 17282 17287
* 1 17257
* 5 17257
+ 17289 17290
* 5 17260
* 17 17260
+ 17292 17293
= 17294 1
+ 17264 17290
+ 17267 17293
= 17297 17283
= 17293 1
* 5 17256
+ 1949 17300
* 17 17259
+ 6084 17302
= 17303 1
+ 5 17300
+ 17 17302
= 17306 25
+ 13800 1
* 17 17308
+ 17153 70
= 17309 17310
* 112 8
+ 148 608
= 17312 17313
all 17314
spec 74 5 1999
spec 17315 17136 17316
spec 17311 242 17317
refl 17305
law 17319
subst 17307 17300 17147 17318 17320
+ 1 17302
= 17303 17322
refl 17301
law 17324
subst 17323 1949 5 6015 17325
subst 17304 17305 17148 17321 17326
* 17 216
+ 6084 70
= 17328 17329
spec 17315 51 17316
spec 17330 17256 17331
subst 17299 17301 17148 17327 17332
refl 17296
law 17334
subst 17298 17290 17148 17333 17335
+ 1 17293
= 17294 17337
= 17292 1
* 1 17256
+ 52 17340
* 5 17259
+ 1949 17342
= 17343 1
+ 1 17340
+ 5 17342
= 17346 8
* 5 17308
+ 13801 59
= 17348 17349
spec 74 1 1999
spec 73 17136 17351
spec 17350 242 17352
refl 17345
law 17354
subst 17347 17340 17263 17353 17355
+ 1 17342
= 17343 17357
spec 53 1 1999
refl 17341
law 17360
subst 17358 52 1 17359 17361
subst 17344 17345 17264 17356 17362
* 5 216
+ 1949 59
= 17364 17365
spec 73 51 17351
spec 17366 17256 17367
subst 17339 17341 17264 17363 17368
refl 17291
law 17370
subst 17338 17289 17264 17369 17371
subst 17295 17296 17265 17336 17372
= 12894 12897
spec 80 1 1999
spec 79 5 17375
spec 17374 17257 17376
subst 17262 17291 17265 17373 17377
subst 17262 17265 17151 17288 17378
* 13 16043
* 12893 16074
= 17381 12894
= 16074 1
+ 17256 51
+ 17259 51
= 17385 1
+ 51 242
+ 17136 17387
+ 13800 216
+ 51 17308
= 17389 17390
+ 13826 8
+ 13826 1
+ 5 17393
= 17392 17394
all 17395
spec 34 17136 1999
spec 17396 51 17397
spec 17391 242 17398
+ 242 51
+ 17136 17400
+ 379 51
+ 13800 17402
= 17403 17308
+ 1 379
= 15459 17405
spec 15 242 1999
spec 17406 51 17407
refl 17401
law 17409
subst 17404 17400 17387 17408 17410
+ 17259 1
+ 13800 15459
= 17412 17413
+ 13826 5
+ 17415 1
= 17416 17392
all 17417
spec 23 17136 1999
spec 17418 242 17419
spec 17414 51 17420
subst 17386 17401 17388 17411 17421
subst 17386 17388 17257 17399 17422
s 17256
= 1 17385
+ 17256 0
s 17426
+ 17259 0
s 17428
= 17429 193
add0 17256
law 17431
refl 17427
law 17433
subst 17430 17426 17256 17432 17434
addS 17256 0
law 17436
subst 17386 17427 17424 17435 17437
refl 17384
law 17439
subst 17425 17384 17424 17438 17440
= 16074 193
= 16073 1
+ 51 127
* 17444 242
* 17387 379
= 17446 1
+ 242 17136
spec 17406 17136 17407
+ 16781 17136
* 51 379
+ 17451 13800
+ 1 13800
= 17452 17453
spec 56 242 1999
refl 17450
law 17456
subst 17454 16781 242 17455 17457
* 17387 1
+ 55 6332
= 17459 17460
+ 51 5
* 17462 1
+ 55 59
= 17463 17464
all 17465
spec 80 51 1999
spec 17466 127 17467
spec 17461 242 17468
subst 17447 17450 17448 17458 17469
subst 17447 17448 17256 17449 17470
= 16073 13473
= 243 1
+ 127 51
+ 1 242
= 15448 17475
spec 15 127 1999
spec 17476 51 17477
= 1 17400
= 17400 1
s 2377
s 2578
= 17482 193
add0 127
law 17484
refl 17481
law 17486
subst 17483 2377 127 17485 17487
addS 127 0
law 17489
subst 17480 17481 240 17488 17490
refl 17474
law 17492
subst 17479 17474 240 17491 17493
subst 17473 17474 17444 17478 17494
refl 16042
law 17496
subst 17472 240 17444 17495 17497
subst 17443 17445 17256 17471 17498
refl 16043
law 17500
subst 17442 16042 17256 17499 17501
subst 17383 17424 17384 17441 17502
subst 17383 17384 17257 17423 17503
refl 17380
law 17505
subst 17382 16043 17257 17504 17506
= 17116 16079
spec 16624 1 16625
refl 17112
law 17510
subst 17508 8 13 17509 17511
subst 17255 17380 17258 17507 17512
subst 17255 17258 17151 17379 17513
refl 17113
law 17515
subst 17254 17112 17151 17514 17516
subst 17146 17152 17144 17253 17517
subst 17145 17113 17144 17518 17516
+ 17141 17264
+ 17154 127
+ 17153 17521
+ 17 17522
+ 17523 17267
= 17524 1
+ 8347 17140
+ 17137 17526
+ 1 17527
+ 5 17528
+ 380 17522
+ 13801 17530
+ 5 17531
+ 17 17532
= 17533 1
+ 5 17527
+ 1 17535
+ 17 17531
+ 5 17537
= 17538 8
= 17537 1
+ 5 17526
+ 17137 17541
+ 17 17530
+ 13801 17543
= 17544 17172
+ 17 17179
+ 380 25
= 17546 17547
+ 5 113
= 17206 17549
all 17550
spec 34 5 1999
spec 17551 8347 17552
spec 17548 17140 17553
refl 17542
law 17555
subst 17545 17541 17142 17554 17556
+ 17 17172
+ 13801 25
= 17558 17559
spec 17551 17137 17552
spec 17560 17526 17561
subst 17540 17542 17143 17557 17562
refl 17536
law 17564
subst 17539 17535 17143 17563 17565
spec 17551 1 17552
spec 32 17527 17567
subst 17534 17536 17144 17566 17568
+ 17140 17264
+ 5 17570
+ 17522 17267
+ 17 17572
= 17573 25
= 17572 1
+ 8347 17139
+ 17137 17576
+ 1 17577
+ 17138 17578
+ 380 17521
+ 13801 17580
+ 5 17581
+ 17153 17582
= 17583 1
+ 17138 17577
+ 1 17585
+ 17153 17581
+ 5 17587
= 17588 8
= 17587 1
+ 17138 17576
+ 17137 17591
+ 17153 17580
+ 13801 17593
= 17594 17172
+ 17153 17179
+ 17153 1
+ 380 17597
= 17596 17598
+ 17191 1
+ 5 17600
= 17194 17601
all 17602
spec 34 17138 1999
spec 17603 8347 17604
spec 17599 17139 17605
refl 17592
law 17607
subst 17595 17591 17526 17606 17608
+ 17153 17172
+ 13801 17597
= 17610 17611
spec 17603 17137 17604
spec 17612 17576 17613
subst 17590 17592 17527 17609 17614
refl 17586
law 17616
subst 17589 17585 17527 17615 17617
+ 17153 8
+ 5 17597
= 17619 17620
spec 17603 1 17604
spec 17621 17577 17622
subst 17584 17586 17528 17618 17623
+ 17139 17264
+ 17138 17625
+ 17521 17267
+ 17153 17627
= 17628 17597
= 17627 1
+ 8347 112
+ 17137 17631
+ 1 17632
+ 432 17633
+ 380 127
+ 13801 17635
+ 5 17636
+ 17154 17637
= 17638 1
+ 432 17632
+ 1 17640
+ 17154 17636
+ 5 17642
= 17643 8
= 17642 1
+ 432 17631
+ 17137 17646
+ 17154 17635
+ 13801 17648
= 17649 17172
+ 17154 17179
+ 380 17188
= 17651 17652
* 112 497
+ 17654 8
+ 17654 1
+ 5 17656
= 17655 17657
all 17658
spec 34 432 1999
spec 17659 8347 17660
spec 17653 112 17661
refl 17647
law 17663
subst 17650 17646 17576 17662 17664
+ 17154 17172
+ 13801 17188
= 17666 17667
spec 17659 17137 17660
spec 17668 17631 17669
subst 17645 17647 17577 17665 17670
refl 17641
law 17672
subst 17644 17640 17577 17671 17673
+ 17154 8
+ 5 17188
= 17675 17676
spec 17659 1 17660
spec 17677 17632 17678
subst 17639 17641 17578 17674 17679
+ 112 17264
+ 432 17681
+ 127 17267
+ 17154 17683
= 17684 17188
= 17683 1
+ 112 17263
+ 1 17687
+ 127 17266
+ 5 17689
= 17690 8
= 17689 1
+ 112 8347
+ 17137 17693
+ 127 380
+ 13801 17695
= 17696 17172
spec 6061 8347 6062
refl 17694
law 17699
subst 17697 17693 17631 17698 17700
+ 127 17172
+ 13801 128
= 17702 17703
+ 242 8
+ 5 15448
= 17705 17706
all 17707
spec 34 112 1999
spec 17708 17137 17709
spec 17704 8347 17710
subst 17692 17694 17632 17701 17711
refl 17688
law 17713
subst 17691 17687 17632 17712 17714
+ 127 8
+ 5 128
= 17716 17717
spec 17708 1 17709
spec 17718 17263 17719
subst 17686 17688 17633 17715 17720
refl 17682
law 17722
subst 17685 17681 17633 17721 17723
+ 17521 1
+ 17154 128
= 17725 17726
+ 17654 5
+ 17728 1
= 17729 17655
all 17730
spec 23 432 1999
spec 17731 112 17732
spec 17727 17264 17733
subst 17630 17682 17634 17724 17734
subst 17630 17634 17578 17680 17735
refl 17626
law 17737
subst 17629 17625 17578 17736 17738
+ 17522 1
+ 17153 17725
= 17740 17741
spec 17196 17139 17197
spec 17742 17264 17743
subst 17575 17626 17579 17739 17744
subst 17575 17579 17528 17624 17745
refl 17571
law 17747
subst 17574 17570 17528 17746 17748
+ 17523 1
+ 17 17740
= 17750 17751
spec 17208 17140 17209
spec 17752 17264 17753
subst 17525 17571 17529 17749 17754
subst 17525 17529 17144 17569 17755
+ 17141 16878
+ 17523 17128
= 17758 17750
= 17128 1
* 17257 1
* 17260 5
= 17762 1
* 17256 1
+ 55 17764
* 17259 5
+ 360 17766
= 17767 1
+ 1 17764
+ 5 17766
= 17770 8
= 17766 1
* 17136 1
+ 17773 6332
* 13800 5
* 379 5
+ 17775 17776
= 17777 1
+ 17137 6332
+ 13801 17776
= 17780 17172
= 12650 13473
spec 66 242 1999
spec 17782 1 17783
refl 17779
law 17785
subst 17781 6332 8347 17784 17786
+ 1 17776
= 17777 17788
= 17775 1
* 127 8347
* 242 380
= 17792 1
* 8310 242
* 432 1
* 5 6332
= 17795 17796
spec 85 127 12994
spec 17797 242 17798
* 6099 242
* 7852 379
= 17801 13473
= 6332 8347
spec 66 127 1999
spec 17803 1 17804
refl 17800
law 17806
subst 17802 6099 8310 17805 17807
= 1 17801
* 7852 1
* 242 59
= 17810 17811
* 17776 1
* 379 59
= 17813 17814
all 17815
spec 86 127 1999
spec 17816 1 17817
spec 17812 242 17818
subst 17809 17800 17791 17819 17807
subst 17793 17800 17794 17808 17820
subst 17793 17794 17137 17799 17821
* 127 6332
* 242 17776
= 17824 6332
refl 17823
law 17826
subst 17825 6332 8347 17784 17827
* 13800 1
* 242 12650
= 17829 17830
spec 17816 242 17817
spec 17831 1 17832
subst 17790 17823 17791 17828 17833
subst 17790 17791 17137 17822 17834
refl 17774
law 17836
subst 17789 17773 17137 17835 17837
subst 17778 17779 17263 17787 17838
* 17259 1
+ 17829 12650
= 17840 17841
* 17415 1
* 13826 1
+ 17844 59
= 17843 17845
all 17846
spec 80 17136 1999
spec 17847 242 17848
spec 17842 1 17849
subst 17772 17774 17263 17839 17850
refl 17769
law 17852
subst 17771 17764 17263 17851 17853
+ 1 17766
= 17767 17855
spec 56 1 1999
refl 17765
law 17858
subst 17856 55 1 17857 17859
subst 17768 17769 17264 17854 17860
* 17260 1
+ 55 17840
= 17862 17863
spec 17466 17256 17467
spec 17864 1 17865
subst 17763 17765 17264 17861 17866
= 17128 64
subst 17868 16043 17257 17504 17131
subst 17760 17761 17264 17867 17869
refl 17757
law 17871
subst 17759 16878 17264 17870 17872
+ 1 17128
= 17134 17874
= 17125 1
= 17125 6060
= 17124 1
= 17124 70
refl 17119
law 17880
subst 17879 16043 17257 17504 17881
subst 17878 17290 17148 17333 17882
refl 17120
law 17884
subst 17877 17119 17148 17883 17885
subst 17876 17175 17141 17212 17886
+ 17120 16878
refl 17888
law 17889
subst 17875 17120 17141 17887 17890
subst 17135 17757 17520 17873 17891
subst 17135 17520 17144 17756 17892
subst 17135 17144 17113 17519 17893
subst 17127 16878 17 17133 17894
subst 17118 17120 379 17123 17895
mp 17114 17115 17896
intro 17897
mp 17111 1999 17898
intro 17899
gen 17900
mp 17105 1999 17901
intro 17902
dne 17903
mp 17102 1999 17904
intro 17905
gen 17906
mp 334 17097 17907
intro 17908
dne 17909
mp 775 17091 17910
intro 17911
intro 17912
intro 17913
gen 17914
gen 17915
gen 17916
gen 17917
gen 17918
mp 785 17084 17919
intro 17920
+ 1085 17
* 885 17922
+ 112 17923
= 17924 1
* 1 12976
* 112 112
* 17 17927
* 1 17928
+ 17 12976
+ 5 17930
+ 17929 17931
+ 17926 17932
+ 13021 17933
+ 64 17934
* 5 17922
+ 17936 112
* 17937 240
+ 17938 17
= 1 17939
= 17939 1
+ 17929 17930
+ 17926 17942
+ 13021 17943
+ 64 17944
+ 17945 5
* 5 14324
* 112 127
* 5 17948
* 127 127
* 112 17950
* 5 17951
+ 112 17948
+ 17952 17953
+ 17949 17954
+ 17947 17955
+ 12901 17956
+ 17957 17
= 17958 1
+ 17944 5
+ 64 17960
+ 17956 17
+ 12901 17962
= 17963 12903
= 17962 1
+ 17943 5
+ 13021 17966
+ 17955 17
+ 17947 17968
+ 17947 1
= 17969 17970
= 17968 1
+ 17942 5
+ 17926 17973
+ 17954 17
+ 17949 17975
+ 17949 1
= 17976 17977
= 17975 1
+ 17930 5
+ 17929 17980
+ 17953 17
+ 17952 17982
+ 17952 1
= 17983 17984
= 17982 1
+ 5 12976
+ 17 17987
+ 112 25
+ 17 113
= 17989 17990
all 17718
spec 34 17 1999
spec 17992 5 17993
spec 17991 12976 17994
+ 12976 5
+ 17 17996
+ 17948 17
+ 112 17998
= 17999 113
+ 17948 1
+ 1 17948
= 18001 18002
spec 15 12976 1999
spec 18003 5 18004
refl 17997
law 18006
subst 18000 17996 17987 18005 18007
+ 17953 1
+ 112 18001
= 18009 18010
+ 15536 1
= 18012 17716
all 18013
spec 23 17 1999
spec 18014 12976 18015
spec 18011 5 18016
subst 17986 17997 17988 18008 18017
subst 17986 17988 17931 17995 18018
refl 17981
law 18020
subst 17985 17980 17931 18019 18021
+ 17954 1
+ 17952 18009
= 18023 18024
* 242 242
* 127 18026
* 17 18027
+ 18028 5
+ 18029 1
+ 18028 8
= 18030 18031
all 18032
spec 23 17929 1999
spec 18033 17930 18034
spec 18025 5 18035
subst 17979 17981 17932 18022 18036
refl 17974
law 18038
subst 17978 17973 17932 18037 18039
+ 17955 1
+ 17949 18023
= 18041 18042
* 17 17136
+ 18044 5
+ 18045 1
+ 18044 8
= 18046 18047
all 18048
spec 23 17926 1999
spec 18049 17942 18050
spec 18043 5 18051
subst 17972 17974 17933 18040 18052
refl 17967
law 18054
subst 17971 17966 17933 18053 18055
+ 17956 1
+ 17947 18041
= 18057 18058
* 17 991
+ 18060 5
+ 18061 1
+ 18060 8
= 18062 18063
all 18064
spec 23 13021 1999
spec 18065 17943 18066
spec 18059 5 18067
subst 17965 17967 17934 18056 18068
refl 17961
law 18070
subst 17964 17960 17934 18069 18071
+ 17957 1
+ 12901 18057
= 18073 18074
+ 17996 1
+ 12976 8
= 18076 18077
all 18078
spec 23 64 1999
spec 18079 17944 18080
spec 18075 5 18081
subst 17959 17961 17935 18072 18082
= 17939 42
= 17938 1
+ 17926 17
+ 64 18086
+ 51 112
* 18087 18088
+ 17949 112
+ 12901 18090
* 18091 17444
= 18092 1
+ 64 13021
+ 18094 17943
+ 12901 17947
+ 18096 1
+ 12901 17970
= 18097 18098
spec 18079 13021 18080
spec 18099 17943 18100
* 64 18088
* 18086 18088
+ 18102 18103
* 12901 17444
* 18090 17444
+ 18105 18106
= 18107 1
+ 18094 18103
+ 18096 18106
= 18110 18097
= 18106 1
+ 17926 17929
+ 18113 17930
+ 17949 17952
+ 18115 1
+ 17949 17984
= 18116 18117
spec 18049 17929 18050
spec 18118 17930 18119
* 17926 18088
* 17 18088
+ 18121 18122
* 17949 17444
* 112 17444
+ 18124 18125
= 18126 1
+ 18113 18122
+ 18115 18125
= 18129 18116
= 18125 1
+ 6084 12976
+ 6097 17948
= 18133 18002
refl 18132
law 18135
subst 18134 6084 17 6085 18136
* 112 216
+ 6097 608
= 18138 18139
* 127 8
+ 6320 6099
= 18141 18142
all 18143
spec 74 17 1999
spec 18144 51 18145
spec 18140 112 18146
subst 18131 18132 17930 18137 18147
refl 18128
law 18149
subst 18130 18122 17930 18148 18150
+ 1 18125
= 18126 18152
= 18124 1
* 17926 51
* 17926 112
+ 18155 18156
* 17949 51
* 17949 127
+ 18158 18159
= 18160 1
+ 17926 18156
+ 17949 18159
= 18163 17977
= 18159 1
* 12976 112
* 1 18166
* 17948 127
* 5 18168
= 18169 59
* 17948 1
* 112 6099
= 18171 18172
spec 13060 112 13061
spec 18173 112 18174
refl 18167
law 18176
subst 18170 18166 17928 18175 18177
* 17949 1
* 5 18171
= 18179 18180
spec 85 12976 12994
spec 18181 112 18182
subst 18165 18167 17929 18178 18183
refl 18162
law 18185
subst 18164 18156 17929 18184 18186
+ 1 18159
= 18160 18188
spec 53 17926 1999
refl 18157
law 18191
subst 18189 18155 17926 18190 18192
subst 18161 18162 18113 18187 18193
* 17949 216
+ 18158 18179
= 18195 18196
* 18044 8
* 18044 5
* 18044 1
+ 18199 18200
= 18198 18201
all 18202
spec 74 17926 1999
spec 18203 51 18204
spec 18197 112 18205
subst 18154 18157 18113 18194 18206
refl 18123
law 18208
subst 18153 18121 18113 18207 18209
subst 18127 18128 18114 18151 18210
* 18090 1
+ 18179 608
= 18212 18213
* 18045 1
+ 18200 59
= 18215 18216
all 18217
spec 80 17926 1999
spec 18218 17 18219
spec 18214 18088 18220
subst 18112 18123 18114 18211 18221
subst 18112 18114 17943 18120 18222
refl 18109
law 18224
subst 18111 18103 17943 18223 18225
+ 1 18106
= 18107 18227
= 18105 1
* 64 51
* 64 112
+ 18230 18231
* 12901 51
* 12901 127
+ 18233 18234
= 18235 1
+ 64 18231
+ 12901 18234
= 18238 12903
spec 12993 112 12995
refl 18237
law 18241
subst 18239 18231 13021 18240 18242
+ 1 18234
= 18235 18244
spec 53 64 1999
refl 18232
law 18247
subst 18245 18230 64 18246 18248
subst 18236 18237 18094 18243 18249
* 12901 216
+ 18233 12991
= 18251 18252
* 12976 8
* 12976 5
+ 18255 13071
= 18254 18256
all 18257
spec 74 64 1999
spec 18258 51 18259
spec 18253 112 18260
subst 18229 18232 18094 18250 18261
refl 18104
law 18263
subst 18228 18102 18094 18262 18264
subst 18108 18109 18095 18226 18265
* 18091 1
+ 12991 18212
= 18267 18268
* 17996 1
+ 13071 59
= 18270 18271
all 18272
spec 80 64 1999
spec 18273 18086 18274
spec 18269 18088 18275
subst 18093 18104 18095 18266 18276
subst 18093 18095 17945 18101 18277
* 18087 263
* 18091 240
= 18280 18267
= 240 1
+ 112 51
spec 6061 51 6062
= 1 17474
= 17474 1
s 2082
= 17481 193
refl 18287
law 18289
subst 18288 2082 112 5968 18290
addS 112 0
law 18292
subst 18286 18287 263 18291 18293
refl 18283
law 18295
subst 18285 18283 263 18294 18296
subst 18282 18283 18088 18284 18297
refl 18279
law 18299
subst 18281 263 18088 18298 18300
* 1 240
= 17938 18302
= 17937 1
+ 64 17926
+ 18305 17
+ 12901 17949
+ 18307 1
+ 12901 17977
= 18308 18309
spec 18079 17926 18080
spec 18310 17 18311
= 17937 7091
= 17936 1
* 1 17987
* 5 25
+ 12901 59
= 18316 18317
spec 73 5 17351
spec 18318 12976 18319
= 17936 59
= 17922 1
= 17922 42
= 6099 8310
spec 66 112 1999
spec 18324 17 18325
refl 754
law 18327
subst 18323 664 12976 18326 18328
subst 18322 17996 17987 18005 18329
refl 757
law 18331
subst 18321 754 17987 18330 18332
subst 18314 18315 18305 18320 18333
refl 758
law 18335
subst 18313 757 18305 18334 18336
subst 18304 18306 18087 18312 18337
refl 759
law 18339
subst 18303 758 18087 18338 18340
subst 18085 18279 18089 18301 18341
subst 18085 18089 17945 18278 18342
refl 760
law 18344
subst 18084 759 17945 18343 18345
subst 17941 17946 17935 18083 18346
subst 17940 760 17935 18347 18345
+ 17929 17987
+ 17926 18349
+ 13021 18350
+ 64 18351
+ 17 18352
+ 17 17948
+ 17952 18354
+ 17949 18355
+ 17947 18356
+ 12901 18357
+ 112 18358
= 18359 1
+ 17 18351
+ 64 18361
+ 112 18357
+ 12901 18363
= 18364 12903
= 18363 1
+ 17 18350
+ 13021 18367
+ 112 18356
+ 17947 18369
= 18370 17970
= 18369 1
+ 17 18349
+ 17926 18373
+ 112 18355
+ 17949 18375
= 18376 17977
= 18375 1
+ 17929 17988
+ 112 18354
+ 17952 18380
= 18381 17984
refl 18379
law 18383
subst 18382 17988 17931 17995 18384
+ 112 17984
+ 17952 113
= 18386 18387
spec 17992 17929 17993
spec 18388 17987 18389
subst 18378 18379 17932 18385 18390
refl 18374
law 18392
subst 18377 18373 17932 18391 18393
+ 112 17977
+ 17949 113
= 18395 18396
spec 17992 17926 17993
spec 18397 18349 18398
subst 18372 18374 17933 18394 18399
refl 18368
law 18401
subst 18371 18367 17933 18400 18402
+ 112 17970
+ 17947 113
= 18404 18405
spec 17992 13021 17993
spec 18406 18350 18407
subst 18366 18368 17934 18403 18408
refl 18362
law 18410
subst 18365 18361 17934 18409 18411
+ 112 12903
+ 12901 113
= 18413 18414
spec 17992 64 17993
spec 18415 18351 18416
subst 18360 18362 17935 18412 18417
= 17924 113
= 17923 1
+ 1 596
+ 51 18421
* 18422 17987
* 5 127
+ 5 18424
+ 51 18425
* 18426 18354
= 18427 1
+ 13021 18113
+ 64 18429
+ 17987 18430
+ 17947 18115
+ 12901 18432
+ 18354 18433
= 18434 1
+ 17929 12976
+ 17926 18436
+ 13021 18437
+ 64 18438
+ 5 18439
+ 17952 17948
+ 17949 18441
+ 17947 18442
+ 12901 18443
+ 17 18444
= 18445 1
+ 5 18438
+ 64 18447
+ 17 18443
+ 12901 18449
= 18450 12903
= 18449 1
+ 5 18437
+ 13021 18453
+ 17 18442
+ 17947 18455
= 18456 17970
= 18455 1
+ 5 18436
+ 17926 18459
+ 17 18441
+ 17949 18461
= 18462 17977
+ 17 17984
+ 17952 25
= 18464 18465
spec 17551 17929 17552
spec 18466 12976 18467
refl 18460
law 18469
subst 18463 18459 18349 18468 18470
+ 17 17977
+ 17949 25
= 18472 18473
spec 17551 17926 17552
spec 18474 18436 18475
subst 18458 18460 18350 18471 18476
refl 18454
law 18478
subst 18457 18453 18350 18477 18479
+ 17 17970
+ 17947 25
= 18481 18482
spec 17551 13021 17552
spec 18483 18437 18484
subst 18452 18454 18351 18480 18485
refl 18448
law 18487
subst 18451 18447 18351 18486 18488
+ 17 12903
+ 12901 25
= 18490 18491
spec 17551 64 17552
spec 18492 18438 18493
subst 18446 18448 18352 18489 18494
+ 12976 18430
+ 5 18496
+ 17948 18433
+ 17 18498
= 18499 25
= 18498 1
+ 12976 18429
+ 64 18502
+ 17948 18432
+ 12901 18504
= 18505 12903
= 18504 1
+ 12976 18113
+ 13021 18508
+ 17948 18115
+ 17947 18510
= 18511 17970
= 18510 1
+ 12976 17929
+ 17926 18514
+ 17948 17952
+ 17949 18516
= 18517 17977
spec 18003 17929 18004
refl 18515
law 18520
subst 18518 18514 18436 18519 18521
+ 17948 17977
+ 17949 18001
= 18523 18524
+ 17136 8
+ 17136 1
+ 5 18527
= 18526 18528
all 18529
spec 34 12976 1999
spec 18530 17926 18531
spec 18525 17929 18532
subst 18513 18515 18437 18522 18533
refl 18509
law 18535
subst 18512 18508 18437 18534 18536
+ 17948 17970
+ 17947 18001
= 18538 18539
spec 18530 13021 18531
spec 18540 18113 18541
subst 18507 18509 18438 18537 18542
refl 18503
law 18544
subst 18506 18502 18438 18543 18545
+ 17948 12903
+ 12901 18001
= 18547 18548
spec 18530 64 18531
spec 18549 18429 18550
subst 18501 18503 18439 18546 18551
refl 18497
law 18553
subst 18500 18496 18439 18552 18554
+ 18354 1
+ 17 18001
= 18556 18557
spec 17208 12976 17209
spec 18558 18430 18559
subst 18435 18497 18440 18555 18560
subst 18435 18440 18352 18495 18561
* 51 17987
* 18421 17987
+ 18563 18564
* 51 18354
* 18425 18354
+ 18566 18567
= 18568 1
+ 17987 18564
+ 18354 18567
= 18571 18556
= 18567 1
+ 13021 17929
+ 18305 18574
+ 17947 17952
+ 18307 18576
= 18577 1
+ 17926 18574
+ 64 18579
+ 17949 18576
+ 12901 18581
= 18582 12903
+ 17949 17970
+ 17947 17977
= 18584 18585
+ 18044 1
+ 5 18587
= 18047 18588
all 18589
spec 34 17926 1999
spec 18590 13021 18591
spec 18586 17929 18592
refl 18580
law 18594
subst 18583 18579 18429 18593 18595
spec 18310 18574 18311
subst 18578 18580 18430 18596 18597
* 596 17987
+ 18315 18599
* 5 18354
* 18424 18354
+ 18601 18602
= 18603 1
+ 18305 18599
+ 18307 18602
= 18606 18308
= 18602 1
* 596 5
* 596 12976
+ 18609 18610
* 18424 17
* 18424 17948
+ 18612 18613
= 18614 1
+ 13021 18610
+ 17947 18613
= 18617 17970
= 18613 1
* 112 12976
* 1 18620
* 127 17948
* 5 18622
= 18623 59
= 18622 1
* 664 112
* 1085 127
= 18627 8310
refl 18626
law 18629
subst 18628 664 12976 18326 18630
= 1 18627
* 1085 1
* 127 608
= 18633 18634
all 17812
spec 86 112 1999
spec 18636 17 18637
spec 18635 112 18638
subst 18632 18626 18620 18639 18630
subst 18625 18626 18166 18631 18640
subst 18625 18166 17928 18175 18641
refl 18621
law 18643
subst 18624 18620 17928 18642 18644
* 18424 1
* 5 6099
= 18646 18647
spec 85 112 12994
spec 18648 12976 18649
subst 18619 18621 17929 18645 18650
refl 18616
law 18652
subst 18618 18610 17929 18651 18653
+ 1 18613
= 18614 18655
= 18612 1
* 1 148
* 5 146
= 18659 59
spec 18324 5 18325
refl 18658
law 18662
subst 18660 148 12940 18661 18663
spec 18648 5 18649
subst 18657 18658 13021 18664 18665
refl 18611
law 18667
subst 18656 18609 13021 18666 18668
subst 18615 18616 18574 18654 18669
* 18424 25
+ 18612 18646
= 18671 18672
* 17 242
* 18674 8
* 18674 5
* 18674 1
+ 18676 18677
= 18675 18678
all 18679
spec 74 596 1999
spec 18680 5 18681
spec 18673 12976 18682
subst 18608 18611 18574 18670 18683
refl 18605
law 18685
subst 18607 18599 18574 18684 18686
+ 1 18602
= 18603 18688
refl 18600
law 18690
subst 18689 18315 18305 18320 18691
subst 18604 18605 18575 18687 18692
* 18425 1
+ 59 18646
= 18694 18695
spec 79 596 17375
spec 18696 17987 18697
subst 18573 18600 18575 18693 18698
subst 18573 18575 18430 18598 18699
refl 18570
law 18701
subst 18572 18564 18430 18700 18702
+ 1 18567
= 18568 18704
= 18566 1
* 51 12976
+ 360 18707
* 51 17948
+ 14489 18709
= 18710 1
+ 5 18707
+ 17 18709
= 18713 25
spec 56 12976 1999
refl 18712
law 18716
subst 18714 18707 12976 18715 18717
+ 1 18709
= 18710 18719
spec 56 5 1999
refl 18708
law 18722
subst 18720 360 5 18721 18723
subst 18711 18712 17987 18718 18724
* 51 25
+ 14489 55
= 18726 18727
* 51 8
+ 360 55
= 18729 18730
all 18731
spec 74 51 1999
spec 18732 5 18733
spec 18728 12976 18734
subst 18706 18708 17987 18725 18735
refl 18565
law 18737
subst 18705 18563 17987 18736 18738
subst 18569 18570 18431 18703 18739
* 18426 1
+ 55 18694
= 18741 18742
spec 17466 18421 17467
spec 18743 17987 18744
subst 18428 18565 18431 18740 18745
subst 18428 18431 18352 18562 18746
* 18422 754
* 18426 17922
= 18749 18741
refl 18748
law 18751
subst 18750 754 17987 18330 18752
* 1 17922
= 17923 18754
= 885 1
+ 18421 51
+ 18425 51
= 18758 1
+ 51 596
+ 1 18760
+ 5 216
+ 51 8
= 18762 18763
spec 34 1 1999
spec 33 51 18765
spec 18764 596 18766
+ 596 51
+ 1 18768
+ 18424 51
+ 5 18770
= 18771 8
+ 18424 1
+ 1 18424
= 18773 18774
spec 15 596 1999
spec 18775 51 18776
refl 18769
law 18778
subst 18772 18768 18760 18777 18779
+ 18425 1
+ 5 18773
= 18781 18782
spec 22 596 17250
spec 18783 51 18784
subst 18759 18769 18761 18780 18785
subst 18759 18761 18422 18767 18786
s 18421
= 1 18758
+ 18421 0
s 18790
+ 18425 0
s 18792
= 18793 193
add0 18421
law 18795
refl 18791
law 18797
subst 18794 18790 18421 18796 18798
addS 18421 0
law 18800
subst 18759 18791 18788 18799 18801
refl 18757
law 18803
subst 18789 18757 18788 18802 18804
= 885 193
= 248 1
* 18088 1
* 17444 5
= 18809 1
+ 55 608
+ 360 6320
= 18812 1
+ 1 608
+ 5 6320
= 18815 8
spec 18324 1 18325
refl 18814
law 18818
subst 18816 608 596 18817 18819
+ 1 6320
= 18812 18821
refl 18811
law 18823
subst 18822 55 1 17857 18824
subst 18813 18814 18421 18820 18825
* 17444 1
+ 55 6099
= 18827 18828
spec 17466 112 17467
spec 18829 1 18830
subst 18810 18811 18421 18826 18831
= 248 64
refl 268
law 18834
subst 18833 263 18088 18298 18835
subst 18807 18808 18421 18832 18836
refl 753
law 18838
subst 18806 268 18421 18837 18839
subst 18756 18788 18757 18805 18840
subst 18756 18757 18422 18787 18841
refl 755
law 18843
subst 18755 753 18422 18842 18844
subst 18420 18748 18423 18753 18845
subst 18420 18423 18352 18747 18846
refl 756
law 18848
subst 18419 755 18352 18847 18849
subst 17925 18353 17935 18418 18850
subst 17925 17935 760 18348 18851
gen 18852
gen 18853
gen 18854
gen 18855
mp 765 17921 18856
intro 18857
imp 734 16651
all 18859
imp 18860 89
all 18861
imp 18862 89
imp 204 18863
all 18864
spec 18864 1 1999
spec 92 1 1999
mp 92 18866 18867
intro 18868
imp 280 16651
all 18870
imp 18871 89
all 18872
imp 18873 89
imp 236 18874
imp 18864 18875
all 18876
= 7 0
imp 18878 89
all 18879
imp 18880 89
imp 18881 743
all 18882
imp 18883 89
all 18884
imp 18885 89
imp 97 18886
ind 18864
* 6 112
s 18889
* 18890 1
* 296 0
s 18892
= 18891 18893
imp 18894 89
all 18895
imp 18896 89
imp 18881 18897
all 18898
spec 18884 0 1999
spec 181 1 1999
imp 97 186
imp 378 18902
= 403 17
imp 18904 89
all 18905
imp 18906 89
imp 108 14579
imp 18907 18908
all 18909
spec 125 193 1999
spec 18910 0 18911
spec 18903 1 18912
mp 18881 18913 1999
mp 97 18914 6278
mp 180 18901 18915
intro 18916
dne 18917
intro 18918
gen 18919
mp 18899 18900 18920
intro 18921
intro 18922
mp 18887 18888 18923
spec 16590 5 16591
mp 102 18925 16593
mp 236 18926 1999
mp 204 1999 18927
* 16074 17
s 18929
= 16661 18930
imp 18931 89
all 18932
imp 18933 89
imp 6531 18934
all 18935
imp 18936 89
all 18937
imp 18938 89
* 695 5
= 18940 16879
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
all 18945
= 113 112
imp 18947 89
all 18948
imp 18949 89
* 809 5
= 18951 16891
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 6293 18958
imp 16817 18959
imp 16072 18960
imp 6331 18961
imp 15617 16122
imp 224 18963
all 18964
* 904 5
s 16917
= 18966 18967
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
all 18972
imp 18973 89
imp 236 18974
imp 16202 18975
imp 18965 18976
imp 16118 18977
all 18978
= 216 497
imp 18980 89
all 18981
imp 18982 89
= 59 549
imp 18984 89
all 18985
imp 18986 89
imp 679 18987
imp 224 18988
all 18989
* 936 5
* 15305 1
s 18992
= 18991 18993
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 236 19000
imp 690 19001
imp 18990 19002
imp 18983 19003
all 19004
all 19005
spec 711 112 1999
spec 19006 17 19007
spec 18979 17 19008
spec 18962 5 19009
mp 675 19010 1999
mp 686 19011 1999
spec 92 17 1999
mp 18950 19012 19013
mp 958 19014 1999
* 17020 17
s 19016
= 17052 19017
imp 19018 89
all 19019
imp 19020 89
imp 6546 19021
all 19022
imp 19023 89
all 19024
imp 19025 89
= 7 492
imp 19027 89
all 19028
imp 19029 89
* 16343 1
* 16374 17
s 19032
= 19031 19033
imp 19034 89
all 19035
imp 19036 89
imp 19030 19037
all 19038
imp 19039 89
all 19040
imp 19041 89
* 127 19017
+ 19043 17
* 17020 19044
s 19045
= 17052 19046
imp 19047 89
all 19048
imp 19049 89
imp 6546 19050
all 19051
* 17 16879
+ 19053 1
spec 19040 19054 1999
* 936 1
= 19056 5
imp 19057 89
all 19058
imp 19059 89
s 17128
* 16715 19061
* 112 19061
+ 19063 5
* 16074 19064
s 19065
= 1 19046
* 17020 1
s 19068
* 127 19069
+ 19070 1
* 17020 19071
s 19072
* 17022 19069
= 19073 19074
* 16374 1
s 19076
* 5 19077
+ 19078 1
* 16374 19079
s 19080
* 16374 5
s 19082
* 19083 19077
= 19081 19084
all 19085
spec 722 16074 1999
spec 19086 112 19087
spec 19075 5 19088
refl 19066
law 19090
subst 19067 19066 19062 19089 19091
imp 6288 89
* 17022 19017
= 17052 19094
imp 19095 89
all 19096
imp 19097 89
* 16374 242
s 19099
= 19056 19100
imp 19101 89
all 19102
imp 19103 89
* 19100 5
= 19056 19105
imp 19106 89
all 19107
imp 19108 89
imp 19104 19109
= 16974 17
imp 19111 89
all 19112
imp 19113 89
= 16974 69
imp 19115 89
all 19116
imp 19117 89
imp 19114 19118
all 19119
* 193 379
s 19121
spec 619 19122 1999
spec 19120 16715 19123
spec 19110 19061 19124
= 19031 19100
imp 19126 89
all 19127
imp 19128 89
imp 17049 19129
spec 19130 1 1999
spec 210 1 1999
spec 209 127 19132
spec 622 1 1999
spec 621 127 19134
mp 6546 19135 1999
mp 15455 19133 19136
mp 19093 19137 1999
mp 6319 19131 19138
mp 17056 19125 19139
mp 19098 1999 19140
intro 19141
* 16374 112
s 19143
* 19100 19144
= 19031 19145
imp 19146 89
all 19147
imp 19148 89
subst 6409 1 127 1999 6411
* 492 549
s 19151
* 19152 1
= 19153 5
imp 19154 89
all 19155
imp 19156 89
* 19061 16715
= 1 19094
* 17022 1
* 1 17022
= 19160 19161
spec 66 16715 1999
spec 19162 19061 19163
refl 19062
law 19165
subst 19159 19062 19158 19164 19166
* 15275 1
= 19168 19017
imp 19169 89
all 19170
imp 19171 89
= 19153 19144
imp 19173 89
all 19174
imp 19175 89
* 19144 5
= 19153 19177
imp 19178 89
all 19179
imp 19180 89
imp 19176 19181
* 1311 941
s 19183
* 19184 1
= 19185 17
imp 19186 89
all 19187
imp 19188 89
= 19185 69
imp 19190 89
all 19191
imp 19192 89
imp 19189 19193
all 19194
spec 619 15246 1999
spec 19195 19061 19196
spec 19182 16715 19197
* 15246 17
= 19199 19061
spec 19170 17 1999
mp 19200 19201 1999
intro 19202
mp 19172 19198 19203
subst 19157 19158 19062 19167 19204
subst 19149 127 1 19150 19205
mp 19098 1999 19206
intro 19207
mp 19093 19142 19208
intro 19209
dne 19210
subst 19060 19062 19066 19092 19211
intro 19212
gen 19213
mp 19052 19055 19214
intro 19215
mp 19042 1999 19216
intro 19217
gen 19218
mp 18943 1999 19219
intro 19220
dne 19221
mp 19026 1999 19222
intro 19223
gen 19224
mp 18946 19015 19225
intro 19226
dne 19227
mp 18939 1999 19228
intro 19229
gen 19230
mp 18862 18928 19231
intro 19232
dne 19233
intro 19234
intro 19235
gen 19236
mp 18877 18924 19237
mp 18865 18869 19238
intro 19239
intro 19240
gen 19241
gen 19242
mp 752 18858 19243
intro 19244
s 148
* 17 19246
+ 19247 5
* 112 19248
s 19249
= 19250 1
* 17 17
* 5 19252
* 1 19253
+ 12888 12901
+ 19254 19255
+ 51 19256
s 664
* 19258 19246
= 1 19259
= 19259 1
+ 51 12901
+ 51 12888
* 19262 19263
+ 51 12976
+ 51 12940
* 19265 19266
= 19267 1
+ 19254 12901
+ 19263 19269
* 5 17928
+ 19271 12976
+ 19266 19272
= 19273 1
+ 12888 19269
+ 51 19275
+ 12940 19272
+ 51 19277
= 19278 216
+ 19271 1
+ 12940 19280
+ 19271 12941
= 19281 19282
+ 14324 8
+ 14324 1
+ 5 19285
= 19284 19286
all 19287
spec 34 12888 1999
spec 19288 19254 19289
spec 19283 12901 19290
refl 19276
law 19292
subst 19279 19275 19256 19291 19293
+ 19266 1
+ 51 12941
= 19295 19296
+ 17462 1
= 19298 18763
all 19299
spec 23 51 1999
spec 19300 12888 19301
spec 19297 19269 19302
subst 19274 19276 19257 19294 19303
* 51 19263
* 12901 19263
+ 19305 19306
* 51 19266
* 12976 19266
+ 19308 19309
= 19310 1
+ 19263 19306
+ 19266 19309
= 19313 19295
= 19309 1
+ 12901 19254
+ 12976 1
+ 1 12976
= 19317 19318
spec 15 12901 1999
spec 19319 19254 19320
* 12901 12888
+ 18233 19322
* 12976 51
* 12976 12940
+ 19324 19325
= 19326 1
+ 12901 19322
+ 12976 19325
= 19329 19317
= 19325 1
* 1 19252
* 5 19332
* 5 17927
* 17 19334
= 19335 1
* 64 19252
spec 12993 19252 12995
* 59 19252
* 69 17927
* 1 17927
= 19340 19341
refl 19339
law 19343
subst 19342 59 64 12915 19344
= 1 19340
spec 84 19252 13009
subst 19346 19339 19333 19347 19344
subst 19336 19339 19337 19345 19348
subst 19336 19337 19254 19338 19349
* 17 12888
* 5 19351
* 112 12940
* 17 19353
= 19354 70
= 19353 1
* 12888 17
spec 13047 17 13048
* 70 17
* 148 112
= 19360 596
refl 19359
law 19362
subst 19361 70 12888 12907 19363
= 1 19360
spec 13006 17 13062
subst 19365 19359 19351 19366 19363
subst 19356 19359 19357 19364 19367
subst 19356 19357 19332 19358 19368
refl 19352
law 19370
subst 19355 19351 19332 19369 19371
spec 13073 12888 13074
subst 19331 19352 19333 19372 19373
subst 19331 19333 19254 19350 19374
refl 19328
law 19376
subst 19330 19322 19254 19375 19377
+ 1 19325
= 19326 19379
spec 53 12901 1999
refl 19323
law 19382
subst 19380 18233 12901 19381 19383
subst 19327 19328 19316 19378 19384
* 12976 216
+ 19324 13071
= 19386 19387
* 17948 8
* 17948 5
+ 19390 18171
= 19389 19391
all 19392
spec 74 12901 1999
spec 19393 51 19394
spec 19388 12888 19395
subst 19315 19323 19316 19385 19396
subst 19315 19316 19269 19321 19397
refl 19312
law 19399
subst 19314 19306 19269 19398 19400
+ 1 19309
= 19310 19402
= 19308 1
* 51 12888
+ 2051 19405
* 51 12940
+ 2051 19407
= 19408 1
+ 51 19405
+ 51 19407
= 19411 216
spec 56 12888 1999
refl 19410
law 19414
subst 19412 19405 12888 19413 19415
+ 1 19407
= 19408 19417
refl 19406
law 19419
subst 19418 2051 51 6017 19420
subst 19409 19410 19263 19416 19421
* 51 216
+ 2051 55
= 19423 19424
spec 18732 51 18733
spec 19425 12888 19426
subst 19404 19406 19263 19422 19427
refl 19307
law 19429
subst 19403 19305 19263 19428 19430
subst 19311 19312 19270 19401 19431
* 19265 1
+ 55 13071
= 19433 19434
spec 17466 12901 17467
spec 19435 19263 19436
subst 19268 19307 19270 19432 19437
subst 19268 19270 19257 19304 19438
* 19262 713
* 19265 19246
= 19441 19433
= 19246 1
+ 12888 51
spec 12943 51 12944
s 12888
+ 12940 51
= 1 19447
= 19447 1
+ 12888 0
s 19450
+ 12940 0
s 19452
= 19453 193
add0 12888
law 19455
refl 19451
law 19457
subst 19454 19450 12888 19456 19458
addS 12888 0
law 19460
subst 19449 19451 19446 19459 19461
refl 19444
law 19463
subst 19448 19444 19446 19462 19464
= 19246 193
refl 713
law 19467
subst 19466 70 12888 12907 19468
subst 19443 19446 19444 19465 19469
subst 19443 19444 19263 19445 19470
refl 19440
law 19472
subst 19442 713 19263 19471 19473
* 1 19246
= 19259 19475
= 19258 1
+ 12901 51
spec 19319 51 19320
s 12901
+ 12976 51
= 1 19481
= 19481 1
+ 12901 0
s 19484
+ 12976 0
s 19486
= 19487 193
add0 12901
law 19489
refl 19485
law 19491
subst 19488 19484 12901 19490 19492
addS 12901 0
law 19494
subst 19483 19485 19480 19493 19495
refl 19478
law 19497
subst 19482 19478 19480 19496 19498
= 19258 193
refl 718
law 19501
subst 19500 69 12901 13079 19502
subst 19477 19480 19478 19499 19503
subst 19477 19478 19262 19479 19504
refl 719
law 19506
subst 19476 718 19262 19505 19507
subst 19261 19440 19264 19474 19508
subst 19261 19264 19257 19439 19509
subst 19260 719 19257 19510 19507
+ 19256 51
+ 12940 12976
+ 19271 19513
+ 19514 51
= 19515 1
+ 51 19255
+ 19254 19517
+ 19271 216
+ 51 19280
= 19519 19520
* 17 17951
+ 19522 8
+ 19522 1
+ 5 19524
= 19523 19525
all 19526
spec 34 19254 1999
spec 19527 51 19528
spec 19521 19255 19529
+ 19255 51
+ 19254 19531
+ 19513 51
+ 19271 19533
= 19534 19280
= 19533 1
+ 12888 19262
+ 12940 216
= 19538 19296
spec 19288 51 19289
spec 19539 12901 19540
+ 12888 19478
+ 12940 19481
= 19543 12941
refl 19542
law 19545
subst 19544 19478 19262 19479 19546
+ 19513 1
+ 12940 19317
= 19548 19549
+ 14324 5
+ 19551 1
= 19552 19284
all 19553
spec 23 12888 1999
spec 19554 12901 19555
spec 19550 51 19556
subst 19536 19542 19537 19547 19557
subst 19536 19537 19517 19541 19558
refl 19532
law 19560
subst 19535 19531 19517 19559 19561
+ 19514 1
+ 19271 19548
= 19563 19564
+ 19522 5
+ 19566 1
= 19567 19523
all 19568
spec 23 19254 1999
spec 19569 19255 19570
spec 19565 51 19571
subst 19516 19532 19518 19562 19572
subst 19516 19518 19257 19530 19573
s 19256
= 1 19515
+ 19256 0
s 19577
+ 19514 0
s 19579
= 19580 193
add0 19256
law 19582
refl 19578
law 19584
subst 19581 19577 19256 19583 19585
addS 19256 0
law 19587
subst 19516 19578 19575 19586 19588
refl 19512
law 19590
subst 19576 19512 19575 19589 19591
= 19250 193
= 19249 1
+ 12970 5
+ 1 19595
* 17 19596
* 5 12976
+ 19598 17
+ 5 19599
* 112 19600
= 19601 1
* 17 19595
+ 70 19603
* 112 19599
+ 148 19605
= 19606 1
+ 12888 19603
+ 12940 19605
= 19609 12941
= 19605 1
* 17 12970
+ 19612 69
* 112 19598
+ 19614 664
= 19615 1
+ 19254 69
+ 19271 664
= 19618 19280
refl 19617
law 19620
subst 19619 69 12901 13079 19621
+ 1 664
= 19615 19623
= 19614 1
* 17 12901
* 1 19626
* 5 18620
= 19628 59
= 18620 1
* 12901 17
spec 13073 17 13074
* 69 17
= 18626 596
refl 19633
law 19635
subst 19634 69 12901 13079 19636
= 1 18626
* 664 1
* 112 70
= 19639 19640
spec 13060 5 13061
spec 19641 17 19642
subst 19638 19633 19626 19643 19636
subst 19630 19633 19631 19637 19644
subst 19630 19631 19253 19632 19645
refl 19627
law 19647
subst 19629 19626 19253 19646 19648
* 12888 12901
spec 13047 12901 13048
* 70 12901
* 148 12976
= 19653 17926
refl 19652
law 19655
subst 19654 70 12888 12907 19656
= 1 19653
spec 13006 12901 13062
subst 19658 19652 19612 19659 19656
subst 19625 19652 19650 19657 19660
subst 19625 19650 19627 19651 19661
subst 19625 19627 19254 19649 19662
refl 19613
law 19664
subst 19624 19612 19254 19663 19665
subst 19616 19617 19269 19622 19666
+ 19598 1
* 112 19668
+ 19614 608
= 19669 19670
spec 18144 12970 18145
spec 19671 5 19672
subst 19611 19613 19269 19667 19673
refl 19608
law 19675
subst 19610 19603 19269 19674 19676
+ 1 19605
= 19606 19678
refl 19604
law 19680
subst 19679 70 12888 12907 19681
subst 19607 19608 19275 19677 19682
spec 18144 1 18145
spec 17314 19595 19684
subst 19602 19604 19275 19683 19685
subst 19602 19275 19256 19291 19686
= 19249 608
= 19248 1
+ 19595 1
+ 19599 5
= 19691 1
+ 12970 13
+ 19598 8
+ 5 19668
= 19694 19695
* 17 17948
+ 19697 8
+ 19697 1
+ 5 19699
= 19698 19700
all 19701
spec 34 12970 1999
spec 19702 1 19703
spec 19696 5 19704
+ 12970 8
+ 19598 18
= 19707 19668
refl 19706
law 19709
subst 19708 8 13 17509 19710
+ 19599 1
+ 19598 25
= 19712 19713
+ 19697 5
+ 19715 1
= 19716 19698
all 19717
spec 23 12970 1999
spec 19718 5 19719
spec 19714 1 19720
subst 19692 19706 19693 19711 19721
subst 19692 19693 19596 19705 19722
= 19248 13
= 19247 1
* 5 19263
* 17 19266
= 19727 1
+ 5 12970
spec 16624 12970 16625
+ 1949 12984
+ 6084 12986
= 19732 1
+ 5 12984
+ 17 12986
= 19735 25
refl 19734
law 19737
subst 19736 12984 12970 13013 19738
+ 1 12986
= 19732 19740
refl 19731
law 19742
subst 19741 1949 5 6015 19743
subst 19733 19734 19729 19739 19744
spec 17330 12888 17331
subst 19728 19731 19729 19745 19746
subst 19728 19729 19595 19730 19747
= 19247 70
refl 714
law 19750
subst 19749 713 19263 19471 19751
subst 19725 19726 19595 19748 19752
refl 715
law 19754
subst 19724 714 19595 19753 19755
subst 19689 19690 19596 19723 19756
refl 716
law 19758
subst 19688 715 19596 19757 19759
subst 19594 19597 19256 19687 19760
refl 717
law 19762
subst 19593 716 19256 19761 19763
subst 19251 19575 19512 19592 19764
subst 19251 19512 19257 19574 19765
subst 19251 19257 719 19511 19766
gen 19767
gen 19768
gen 19769
mp 723 19245 19770
intro 19771
* 14594 5
* 15246 1
s 19774
= 19773 19775
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
= 58 242
imp 19783 89
all 19784
spec 16071 193 1999
spec 467 1 1999
mp 467 19786 19787
= 113 127
imp 19789 89
all 19790
imp 19791 89
imp 855 186
imp 15920 19793
spec 18910 17 18911
spec 19794 112 19795
+ 193 5
= 19797 17
spec 732 5 1999
+ 6 17
= 19800 1
+ 51 13
+ 168 5
= 1 19803
= 19803 1
+ 51 17
+ 19806 5
= 19807 1
+ 51 18
= 19809 216
refl 18763
law 19811
subst 19810 8 13 17509 19812
+ 19806 1
+ 51 25
= 19814 19815
spec 19300 5 19301
spec 19816 1 19817
subst 19808 18763 19802 19813 19818
= 19803 13
= 168 1
+ 5 51
spec 16624 51 16625
+ 17 51
= 1 19824
= 19824 1
s 2061
s 2073
= 19828 193
refl 19827
law 19830
subst 19829 2061 5 5993 19831
addS 5 0
law 19833
subst 19826 19827 6 19832 19834
refl 19822
law 19836
subst 19825 19822 6 19835 19837
subst 19821 19822 17462 19823 19838
refl 7
law 19840
subst 19820 6 17462 19839 19841
subst 19805 19298 19802 19819 19842
subst 19804 7 19802 19843 19841
+ 216 5
spec 19300 1 19301
spec 19299 5 19846
= 19800 42
= 6 1
+ 1 51
spec 15 1 1999
spec 14 51 19851
= 1 19822
= 19822 1
s 7118
= 19827 193
add0 1
law 19857
refl 19855
law 19859
subst 19856 7118 1 19858 19860
addS 1 0
law 19862
subst 19854 19855 193 19861 19863
refl 19850
law 19865
subst 19853 19850 193 19864 19866
subst 19849 19850 216 19852 19867
refl 19797
law 19869
subst 19848 193 216 19868 19870
subst 19801 19845 19802 19847 19871
subst 19801 19802 7 19844 19872
subst 19801 7 17 1999 19873
mp 19798 19799 19874
intro 19875
mp 734 19796 19876
mp 19792 19877 1999
mp 6293 19788 19878
* 16224 5
s 19168
= 19880 19881
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
* 14594 1
* 14593 14593
* 14593 19890
s 19891
= 19889 19892
imp 19893 89
all 19894
= 216 14593
imp 19896 89
all 19897
imp 19898 89
spec 662 691 1999
= 216 248
imp 19901 89
all 19902
imp 19903 89
imp 224 19904
imp 16825 19905
spec 231 168 1999
spec 19906 242 19907
mp 16821 19908 16856
mp 16118 19909 1999
mp 19899 19900 19910
* 243 549
s 19912
* 19913 5
s 19153
= 19914 19915
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
* 240 17
* 240 16223
* 19923 19924
+ 19925 5
* 16224 19926
= 19927 19881
imp 19928 89
all 19929
imp 19930 89
* 263 14593
* 1968 19932
+ 19933 1
spec 19920 19934 1999
* 14594 19934
* 15246 19933
s 19937
= 19936 19938
spec 19929 19933 1999
= 19927 1
* 14594 19933
+ 19942 19889
* 16224 19925
+ 19944 19880
= 19945 1
+ 19942 19892
* 16223 16223
* 16223 19948
s 19949
+ 19944 19950
= 19951 1
* 808 19933
s 19953
+ 19942 19954
* 15159 19925
s 19956
+ 19944 19957
= 19958 1
+ 14594 808
* 19960 19933
s 19961
+ 16224 15159
* 19963 19925
s 19964
* 1 19925
s 19966
= 19965 19967
= 1 15275
= 15275 1
+ 263 168
* 19971 379
s 19972
+ 240 263
* 19974 497
s 19975
= 19976 1
+ 14593 808
s 19978
= 1 19963
+ 16224 1
+ 16223 1
s 19982
= 19981 19983
spec 11 14593 1999
spec 19984 808 19985
refl 19960
law 19987
subst 19980 19960 19979 19986 19988
= 19976 193
* 19974 1
+ 251 268
= 19991 19992
+ 243 5
* 19994 1
* 243 1
+ 19996 59
= 19995 19997
all 19998
spec 80 263 1999
spec 19999 168 20000
spec 19993 379 20001
refl 19973
law 20003
subst 19990 19972 19978 20002 20004
subst 19977 19979 19960 19989 20005
s 13510
= 15275 20007
+ 263 17
s 20009
= 1 19974
addS 263 17
law 20012
refl 19971
law 20014
subst 20011 19971 20010 20013 20015
= 243 193
+ 240 112
= 1 20018
refl 20009
law 20020
subst 20019 20009 127 1999 20021
refl 240
law 20023
subst 20017 127 20009 20022 20024
subst 17473 20010 19971 20016 20025
refl 15246
law 20027
subst 20008 240 19971 20026 20028
subst 19970 19973 19960 20006 20029
subst 19969 15246 19960 20030 20028
refl 19962
law 20032
subst 19968 19960 15246 20031 20033
+ 19942 19953
s 20035
+ 19944 19956
s 20037
= 20038 193
= 1 19964
* 19963 1
* 16224 1
* 15159 1
+ 20042 20043
= 20041 20044
+ 19913 5
* 20046 1
* 19913 1
+ 20048 59
= 20047 20049
all 20050
spec 80 14594 1999
spec 20051 808 20052
spec 20045 19933 20053
refl 19961
law 20055
subst 20040 19961 20035 20054 20056
refl 20036
law 20058
subst 20039 20035 19961 20057 20059
addS 19942 19953
law 20061
subst 19959 20036 19962 20060 20062
subst 19959 19962 19938 20034 20063
+ 19944 193
= 19951 20065
= 1 19956
= 19956 1
* 168 1968
* 379 19932
* 20069 20070
* 497 19924
* 1 20072
= 20073 19949
* 263 19923
= 1 20075
= 20075 1
* 168 5
* 263 20078
* 263 17
* 240 20080
= 20081 251
refl 20079
law 20083
subst 20082 20078 379 1999 20084
+ 19598 12940
+ 12901 20086
+ 5 20087
= 1 20081
= 20081 1
+ 5 12901
* 18088 20091
* 17444 17930
= 20093 1
+ 20091 20086
+ 17930 1
+ 17 19317
= 20096 20097
spec 17208 12901 17209
spec 20098 20086 20099
* 51 20091
* 112 20091
+ 20101 20102
* 51 17930
* 127 17930
+ 20104 20105
= 20106 1
+ 20091 20102
+ 17930 20105
= 20109 20096
= 20105 1
+ 12940 19598
+ 1 14324
= 19285 20113
spec 15 12940 1999
spec 20114 19598 20115
+ 148 13090
* 127 12976
+ 146 20118
= 20119 1
+ 12940 13090
+ 14324 20118
= 20122 19285
= 20118 1
* 17 1085
= 20125 70
refl 13095
law 20127
subst 20126 664 12976 18326 20128
* 12940 17
* 14324 1
* 17 6099
= 20131 20132
spec 13007 112 13008
spec 20133 17 20134
* 146 112
= 20136 596
refl 13103
law 20138
subst 20137 148 12940 18661 20139
= 1 20136
* 146 1
* 127 70
= 20142 20143
spec 18636 5 18637
spec 20144 17 20145
subst 20141 13103 13090 20146 20139
subst 20124 13103 20130 20140 20147
subst 20124 20130 13095 20135 20148
subst 20124 13095 19598 20129 20149
refl 20121
law 20151
subst 20123 13090 19598 20150 20152
+ 1 20118
= 20119 20154
refl 20117
law 20156
subst 20155 148 12940 18661 20157
subst 20120 20121 20112 20153 20158
* 127 25
+ 146 6099
= 20160 20161
* 242 8
+ 7852 6332
= 20163 20164
all 20165
spec 74 112 1999
spec 20166 5 20167
spec 20162 12901 20168
subst 20111 20117 20112 20159 20169
subst 20111 20112 20086 20116 20170
refl 20108
law 20172
subst 20110 20102 20086 20171 20173
+ 1 20105
= 20106 20175
= 20104 1
* 51 12901
+ 360 20178
+ 14489 18707
= 20180 1
+ 5 20178
+ 17 18707
= 20183 25
spec 56 12901 1999
refl 20182
law 20186
subst 20184 20178 12901 20185 20187
+ 1 18707
= 20180 20189
refl 20179
law 20191
subst 20190 360 5 18721 20192
subst 20181 20182 20091 20188 20193
spec 18728 12901 18734
subst 20177 20179 20091 20194 20195
refl 20103
law 20197
subst 20176 20101 20091 20196 20198
subst 20107 20108 20095 20174 20199
spec 18829 20091 18830
subst 20094 20103 20095 20200 20201
subst 20094 20095 20088 20100 20202
* 18088 20078
* 17444 20080
= 20205 18827
= 20080 1
* 19806 5
* 18088 17
= 20209 1
+ 360 69
+ 14489 664
= 20212 1
+ 5 69
+ 17 664
= 20215 25
refl 20214
law 20217
subst 20216 69 12901 13079 20218
= 20212 19623
refl 20211
law 20221
subst 20220 360 5 18721 20222
subst 20213 20214 20091 20219 20223
= 18808 18811
spec 17466 17 17467
spec 20225 5 20226
subst 20210 20211 20091 20224 20227
= 20080 12888
= 263 1
spec 12931 51 12932
= 1 18283
= 18283 1
= 18287 193
refl 19828
law 20235
subst 20234 2073 17 5982 20236
addS 17 0
law 20238
subst 20233 19828 168 20237 20239
refl 19824
law 20241
subst 20232 19824 168 20240 20242
subst 20230 19824 19806 20231 20243
refl 20078
law 20245
subst 20229 168 19806 20244 20246
subst 20207 20208 20091 20228 20247
refl 20204
law 20249
subst 20206 20078 20091 20248 20250
* 1 20080
= 20081 20252
subst 20253 263 18088 18298 20084
subst 20090 20204 20092 20251 20254
subst 20090 20092 20088 20203 20255
subst 20089 20079 20088 20256 20084
+ 5 12940
* 19806 20258
+ 17 14324
* 18088 20260
= 20261 1
+ 12901 19598
+ 20258 20263
+ 12976 19697
+ 20260 20265
= 20266 1
+ 12940 20263
+ 5 20268
+ 14324 20265
+ 17 20270
= 20271 25
= 20270 1
+ 12901 20112
+ 14324 19697
+ 12976 20275
= 20276 19317
refl 20274
law 20278
subst 20277 20112 20086 20116 20279
+ 14324 19317
+ 12976 19285
= 20281 20282
+ 991 8
+ 991 1
+ 5 20285
= 20284 20286
all 20287
spec 34 12940 1999
spec 20288 12901 20289
spec 20283 19598 20290
subst 20273 20274 20087 20280 20291
refl 20269
law 20293
subst 20272 20268 20087 20292 20294
+ 20260 1
+ 17 19285
= 20296 20297
spec 17208 12940 17209
spec 20298 20263 20299
subst 20267 20269 20088 20295 20300
* 51 20258
* 17 20258
+ 20302 20303
* 51 20260
* 112 20260
+ 20305 20306
= 20307 1
+ 20258 20303
+ 20260 20306
= 20310 20296
= 20306 1
+ 69 12986
* 112 14324
+ 664 20314
= 20315 1
+ 12901 12986
+ 12976 20314
= 20318 19317
= 20314 1
* 12901 112
spec 13073 112 13074
* 664 127
= 20323 8310
refl 12998
law 20325
subst 20324 69 12901 13079 20326
= 1 20323
spec 19641 112 19642
subst 20328 12998 12986 20329 20326
subst 20320 12998 20321 20327 20330
subst 20320 20321 19598 20322 20331
refl 20317
law 20333
subst 20319 12986 19598 20332 20334
+ 1 20314
= 20315 20336
refl 20313
law 20338
subst 20337 69 12901 13079 20339
subst 20316 20317 20263 20335 20340
* 112 25
+ 664 608
= 20342 20343
spec 18144 5 18145
spec 20344 12940 20345
subst 20312 20313 20263 20341 20346
refl 20309
law 20348
subst 20311 20303 20263 20347 20349
+ 1 20306
= 20307 20351
= 20305 1
+ 360 19407
* 51 14324
+ 14489 20355
= 20356 1
+ 5 19407
+ 17 20355
= 20359 25
spec 56 12940 1999
refl 20358
law 20362
subst 20360 19407 12940 20361 20363
+ 1 20355
= 20356 20365
refl 20354
law 20367
subst 20366 360 5 18721 20368
subst 20357 20358 20258 20364 20369
spec 18728 12940 18734
subst 20353 20354 20258 20370 20371
refl 20304
law 20373
subst 20352 20302 20258 20372 20374
subst 20308 20309 20264 20350 20375
spec 20225 20258 20226
subst 20262 20304 20264 20376 20377
subst 20262 20264 20088 20301 20378
* 19806 1968
* 18088 19923
= 20381 18808
= 19923 1
* 18088 5
* 17444 17
= 20385 1
+ 360 148
+ 14489 146
= 20388 1
+ 5 148
+ 17 146
= 20391 25
refl 20390
law 20393
subst 20392 148 12940 18661 20394
+ 1 146
= 20388 20396
refl 20387
law 20398
subst 20397 360 5 18721 20399
subst 20389 20390 20258 20395 20400
spec 18829 5 18830
subst 20386 20387 20258 20401 20402
= 19923 12888
refl 1968
law 20405
subst 20404 263 18088 18298 20406
subst 20383 20384 20258 20403 20407
refl 20380
law 20409
subst 20382 1968 20258 20408 20410
* 1 19923
= 20075 20412
refl 20069
law 20414
subst 20413 168 19806 20244 20415
subst 20077 20380 20259 20411 20416
subst 20077 20259 20088 20379 20417
subst 20077 20088 20079 20257 20418
subst 20077 20079 14593 20085 20419
subst 20076 20069 14593 20420 20415
* 16223 1
= 20422 19949
= 1 20072
= 20072 1
* 379 263
* 20426 14593
* 497 240
* 20428 16223
* 1 16223
= 20429 20430
spec 13810 263 13811
refl 20427
law 20433
subst 20431 20426 14593 20432 20434
= 1 20429
* 20428 1
* 497 251
= 20437 20438
spec 13875 263 13876
spec 20439 14593 20440
subst 20436 20427 20070 20441 20434
subst 20425 20427 19890 20435 20442
refl 20070
law 20444
subst 20424 20070 19890 20443 20445
refl 19891
law 20447
subst 20423 19890 20070 20446 20448
subst 20074 14593 20069 20421 20449
* 19923 1
* 15159 20451
* 20075 12673
= 20452 20453
* 15205 59
* 549 1
* 248 20456
= 20455 20457
all 20458
* 243 17
* 20460 59
* 569 70
= 20461 20462
all 20463
all 20464
spec 670 168 1999
spec 20465 379 20466
spec 20459 1968 20467
spec 20454 19932 20468
subst 20068 20071 19891 20450 20469
refl 19953
law 20471
subst 20067 19953 19891 20470 20472
refl 19947
law 20474
subst 20066 19891 19953 20473 20475
subst 19952 19955 19938 20064 20476
+ 19944 1
= 19945 20478
refl 19943
law 20480
subst 20479 19889 19892 1999 20481
subst 19946 19947 19938 20477 20482
+ 19925 1
* 16224 20484
+ 19944 20042
= 20485 20486
* 19913 8
+ 19914 20048
= 20488 20489
all 20490
spec 74 14594 1999
spec 20491 19933 20492
spec 20487 1 20493
subst 19941 19943 19938 20483 20494
mp 19939 19940 20495
intro 20496
mp 19931 19935 20497
intro 20498
mp 19922 1999 20499
intro 20500
gen 20501
mp 19895 19911 20502
intro 20503
dne 20504
mp 19888 1999 20505
intro 20506
gen 20507
mp 19785 19879 20508
intro 20509
dne 20510
mp 19782 1999 20511
intro 20512
gen 20513
mp 235 1999 20514
intro 20515
dne 20516
intro 20517
intro 20518
intro 20519
intro 20520
gen 20521
gen 20522
gen 20523
gen 20524
mp 712 19772 20525
intro 20526
* 1085 69
= 20528 1
* 112 83
* 112 69
* 127 20531
= 20532 1
* 112 12992
* 146 148
= 1 20535
spec 20144 70 20145
refl 666
law 20538
subst 20536 666 20534 20537 20539
= 20532 6099
= 20531 1
* 17 148
= 1 20543
= 20543 1
= 20543 70
refl 12992
law 20547
subst 20546 70 12888 12907 20548
subst 20545 12984 12970 13013 20549
subst 20544 12992 12970 20550 20548
= 20531 608
refl 83
law 20553
subst 20552 59 64 12915 20554
subst 20542 13088 12970 13113 20555
subst 20542 12970 12992 20551 20556
refl 20530
law 20558
subst 20541 83 12992 20557 20559
subst 20533 20534 666 20540 20560
spec 18635 59 18638
subst 20529 20530 666 20561 20562
gen 20563
gen 20564
gen 20565
gen 20566
mp 671 20527 20567
intro 20568
* 17 19252
s 20570
= 6515 20571
imp 20572 89
all 20573
imp 20574 89
s 59
* 6 20576
= 20577 657
spec 20573 20576 1999
s 64
* 193 20580
* 1 12964
s 20582
= 20581 20583
* 6 5
s 20585
* 14838 20586
= 20587 1
+ 12964 20582
+ 12964 20589
+ 12964 20590
+ 1 20591
+ 1 20592
+ 1 20593
+ 51 20594
+ 51 20595
* 193 193
* 193 20597
s 20598
* 6 6
* 6 20600
s 20601
= 1 20602
= 20602 1
+ 20595 51
+ 655 656
+ 655 20606
+ 655 20607
+ 5 20608
+ 5 20609
+ 5 20610
+ 51 20611
+ 20612 51
= 20613 1
+ 20594 51
+ 51 20615
+ 20611 51
+ 51 20617
= 20618 216
= 20617 1
+ 51 20593
+ 1 20621
spec 18764 20593 18766
+ 20593 51
+ 1 20624
+ 20610 51
+ 5 20626
= 20627 8
= 20626 1
+ 51 20592
+ 1 20630
spec 18764 20592 18766
+ 20592 51
+ 1 20633
+ 20609 51
+ 5 20635
= 20636 8
= 20635 1
+ 51 20591
+ 1 20639
spec 18764 20591 18766
+ 20591 51
+ 1 20642
+ 20608 51
+ 5 20644
= 20645 8
= 20644 1
+ 51 20590
+ 12964 20648
+ 655 216
+ 655 1
+ 51 20651
= 20650 20652
+ 19252 8
+ 19252 1
+ 5 20655
= 20654 20656
all 20657
spec 34 12964 1999
spec 20658 51 20659
spec 20653 20590 20660
+ 20590 51
+ 12964 20662
+ 20607 51
+ 655 20664
= 20665 20651
= 20664 1
+ 51 20589
+ 12964 20668
spec 20653 20589 20660
+ 20589 51
+ 12964 20671
+ 20606 51
+ 655 20673
= 20674 20651
= 20673 1
+ 51 20582
+ 12964 20677
spec 20653 20582 20660
+ 20582 51
+ 12964 20680
+ 656 51
+ 655 20682
= 20683 20651
+ 656 1
+ 1 656
= 20685 20686
spec 15 20582 1999
spec 20687 51 20688
refl 20681
law 20690
subst 20684 20680 20677 20689 20691
+ 20606 1
+ 655 20685
= 20693 20694
+ 19252 5
+ 20696 1
= 20697 20654
all 20698
spec 23 12964 1999
spec 20699 20582 20700
spec 20695 51 20701
subst 20676 20681 20678 20692 20702
subst 20676 20678 20668 20679 20703
refl 20672
law 20705
subst 20675 20671 20668 20704 20706
+ 20607 1
+ 655 20693
= 20708 20709
spec 20699 20589 20700
spec 20710 51 20711
subst 20667 20672 20669 20707 20712
subst 20667 20669 20648 20670 20713
refl 20663
law 20715
subst 20666 20662 20648 20714 20716
+ 20608 1
+ 655 20708
= 20718 20719
spec 20699 20590 20700
spec 20720 51 20721
subst 20647 20663 20649 20717 20722
subst 20647 20649 20639 20661 20723
refl 20643
law 20725
subst 20646 20642 20639 20724 20726
+ 20609 1
+ 5 20718
= 20728 20729
spec 22 20591 17250
spec 20730 51 20731
subst 20638 20643 20640 20727 20732
subst 20638 20640 20630 20641 20733
refl 20634
law 20735
subst 20637 20633 20630 20734 20736
+ 20610 1
+ 5 20728
= 20738 20739
spec 22 20592 17250
spec 20740 51 20741
subst 20629 20634 20631 20737 20742
subst 20629 20631 20621 20632 20743
refl 20625
law 20745
subst 20628 20624 20621 20744 20746
+ 20611 1
+ 5 20738
= 20748 20749
spec 22 20593 17250
spec 20750 51 20751
subst 20620 20625 20622 20747 20752
subst 20620 20622 20595 20623 20753
refl 20616
law 20755
subst 20619 20615 20595 20754 20756
+ 20612 1
+ 51 20748
= 20758 20759
spec 19300 20594 19301
spec 20760 51 20761
subst 20614 20616 20596 20757 20762
s 20595
= 1 20613
+ 20595 0
s 20766
+ 20612 0
s 20768
= 20769 193
add0 20595
law 20771
refl 20767
law 20773
subst 20770 20766 20595 20772 20774
addS 20595 0
law 20776
subst 20614 20767 20764 20775 20777
refl 20605
law 20779
subst 20765 20605 20764 20778 20780
= 20602 193
= 20601 1
+ 1 12964
+ 1 20784
+ 51 20785
* 216 20786
+ 5 655
+ 5 20788
+ 51 20789
* 17462 20790
= 20791 1
+ 1 20590
+ 20786 20793
+ 5 20607
+ 20790 20795
= 20796 1
+ 20785 20793
+ 51 20798
+ 20789 20795
+ 51 20800
= 20801 216
= 20800 1
+ 20784 20793
+ 1 20804
+ 20788 20795
+ 5 20806
= 20807 8
= 20806 1
+ 12964 20793
+ 1 20810
+ 655 20795
+ 5 20812
= 20813 8
+ 655 8
+ 5 20651
= 20815 20816
spec 20658 1 20659
spec 20817 20590 20818
refl 20811
law 20820
subst 20814 20810 20592 20819 20821
+ 20788 1
= 20823 20816
spec 22 12964 17250
spec 20824 20793 20825
subst 20809 20811 20593 20822 20826
refl 20805
law 20828
subst 20808 20804 20593 20827 20829
+ 20789 1
+ 5 20823
= 20831 20832
spec 22 20784 17250
spec 20833 20793 20834
subst 20803 20805 20594 20830 20835
refl 20799
law 20837
subst 20802 20798 20594 20836 20838
+ 20790 1
+ 51 20831
= 20840 20841
spec 19300 20785 19301
spec 20842 20793 20843
subst 20797 20799 20595 20839 20844
* 51 20786
* 1 20786
+ 20846 20847
* 51 20790
* 5 20790
+ 20849 20850
= 20851 1
+ 20786 20847
+ 20790 20850
= 20854 20840
= 20850 1
* 1 20785
+ 52 20857
* 5 20789
+ 1949 20859
= 20860 1
+ 1 20857
+ 5 20859
= 20863 8
= 20859 1
* 1 20784
+ 12964 20866
* 5 20788
+ 655 20868
= 20869 20651
* 5 8
+ 655 59
= 20871 20872
spec 73 1 17351
spec 20873 12964 20874
refl 20867
law 20876
subst 20870 20866 20589 20875 20877
spec 20873 20784 20874
subst 20865 20867 20590 20878 20879
refl 20862
law 20881
subst 20864 20857 20590 20880 20882
+ 1 20859
= 20860 20884
refl 20858
law 20886
subst 20885 52 1 17359 20887
subst 20861 20862 20793 20883 20888
spec 17366 20785 17367
subst 20856 20858 20793 20889 20890
refl 20853
law 20892
subst 20855 20847 20793 20891 20893
+ 1 20850
= 20851 20895
= 20849 1
* 51 20785
+ 2051 20898
* 51 20789
+ 2051 20900
= 20901 1
+ 51 20898
+ 51 20900
= 20904 216
= 20900 1
* 51 20784
+ 55 20907
* 51 20788
+ 360 20909
= 20910 1
+ 1 20907
+ 5 20909
= 20913 8
= 20909 1
* 51 12964
+ 55 20916
* 51 655
+ 360 20918
= 20919 1
+ 1 20916
+ 5 20918
= 20922 8
spec 56 12964 1999
refl 20921
law 20925
subst 20923 20916 12964 20924 20926
+ 1 20918
= 20919 20928
refl 20917
law 20930
subst 20929 55 1 17857 20931
subst 20920 20921 20784 20927 20932
spec 18732 1 18733
spec 18731 12964 20934
subst 20915 20917 20784 20933 20935
refl 20912
law 20937
subst 20914 20907 20784 20936 20938
+ 1 20909
= 20910 20940
refl 20908
law 20942
subst 20941 55 1 17857 20943
subst 20911 20912 20785 20939 20944
spec 18731 20784 20934
subst 20906 20908 20785 20945 20946
refl 20903
law 20948
subst 20905 20898 20785 20947 20949
+ 1 20900
= 20901 20951
refl 20899
law 20953
subst 20952 2051 51 6017 20954
subst 20902 20903 20786 20950 20955
spec 19425 20785 19426
subst 20897 20899 20786 20956 20957
refl 20848
law 20959
subst 20896 20846 20786 20958 20960
subst 20852 20853 20794 20894 20961
spec 17466 1 17467
spec 17465 20786 20963
subst 20792 20848 20794 20962 20964
subst 20792 20794 20595 20845 20965
* 216 20597
* 17462 20600
= 20968 17463
= 20600 1
* 216 216
* 17462 17462
= 20972 1
+ 216 20784
spec 19299 20784 19846
* 1 216
+ 19423 20976
* 51 17462
* 5 17462
+ 20978 20979
= 20980 1
+ 216 20976
+ 17462 20979
= 20983 19298
= 20979 1
+ 52 12964
+ 1949 655
+ 1 655
= 20987 20988
refl 20986
law 20990
subst 20989 52 1 17359 20991
spec 17366 1 17367
subst 20985 20986 20784 20992 20993
refl 20982
law 20995
subst 20984 20976 20784 20994 20996
+ 1 20979
= 20980 20998
= 20978 1
+ 2051 360
= 21001 1
+ 51 55
+ 51 360
= 21004 216
refl 21003
law 21006
subst 21005 55 1 17857 21007
+ 1 360
= 21001 21009
refl 19424
law 21011
subst 21010 2051 51 6017 21012
subst 21002 21003 216 21008 21013
spec 19425 1 19426
subst 21000 19424 216 21014 21015
refl 20977
law 21017
subst 20999 19423 216 21016 21018
subst 20981 20982 20974 20997 21019
spec 17465 216 20963
subst 20973 20977 20974 21020 21021
subst 20973 20974 20786 20975 21022
* 216 193
* 17462 6
= 21025 17463
refl 21024
law 21027
subst 21026 193 216 19868 21028
* 1 6
= 20600 21030
refl 20597
law 21032
subst 21031 193 216 19868 21033
subst 20970 21024 20971 21029 21034
subst 20970 20971 20786 21023 21035
refl 20967
law 21037
subst 20969 20597 20786 21036 21038
* 1 20600
= 20601 21040
refl 20598
law 21042
subst 21041 193 216 19868 21043
subst 20783 20967 20787 21039 21044
subst 20783 20787 20595 20966 21045
refl 20599
law 21047
subst 20782 20598 20595 21046 21048
subst 20604 20764 20605 20781 21049
subst 20604 20605 20596 20763 21050
subst 20603 20599 20596 21051 21048
+ 51 216
+ 51 20784
* 21053 21054
+ 51 17462
+ 51 20788
* 21056 21057
= 21058 1
+ 1 20793
+ 51 21060
+ 21054 21061
+ 5 20795
+ 51 21063
+ 21057 21064
= 21065 1
+ 20784 21061
+ 51 21067
+ 20788 21064
+ 51 21069
= 21070 216
= 21069 1
+ 12964 21061
+ 1 21073
+ 655 21064
+ 5 21075
= 21076 8
= 21075 1
+ 12964 21060
+ 51 21079
+ 655 21063
+ 51 21081
= 21082 216
= 21081 1
spec 20817 20793 20818
subst 21084 20811 20593 20822 21085
refl 21080
law 21087
subst 21083 21079 20593 21086 21088
spec 20653 21060 20660
subst 21078 21080 20621 21089 21090
refl 21074
law 21092
subst 21077 21073 20621 21091 21093
spec 20824 21061 20825
subst 21072 21074 20622 21094 21095
subst 21072 20622 20595 20623 21096
refl 21068
law 21098
subst 21071 21067 20595 21097 21099
+ 21057 1
+ 51 20823
= 21101 21102
spec 19300 20784 19301
spec 21103 21061 21104
subst 21066 21068 20596 21100 21105
* 51 21054
* 216 21054
+ 21107 21108
* 51 21057
* 17462 21057
+ 21110 21111
= 21112 1
+ 21054 21108
+ 21057 21111
= 21115 21101
= 21111 1
+ 1 20589
+ 21054 21118
+ 5 20606
+ 21057 21120
= 21121 1
+ 20784 21118
+ 51 21123
+ 20788 21120
+ 51 21125
= 21126 216
= 21125 1
+ 12964 21118
+ 1 21129
+ 655 21120
+ 5 21131
= 21132 8
spec 20817 20589 20818
refl 21130
law 21135
subst 21133 21129 20793 21134 21136
spec 20824 21118 20825
subst 21128 21130 21060 21137 21138
refl 21124
law 21140
subst 21127 21123 21060 21139 21141
spec 21103 21118 21104
subst 21122 21124 21061 21142 21143
* 1 21054
+ 21107 21145
* 5 21057
+ 21110 21147
= 21148 1
+ 21054 21145
+ 21057 21147
= 21151 21101
= 21147 1
+ 52 20866
+ 1949 20868
= 21155 1
+ 1 20866
+ 5 20868
= 21158 8
refl 21157
law 21160
subst 21159 20866 20589 20875 21161
+ 1 20868
= 21155 21163
refl 21154
law 21165
subst 21164 52 1 17359 21166
subst 21156 21157 21118 21162 21167
spec 17366 20784 17367
subst 21153 21154 21118 21168 21169
refl 21150
law 21171
subst 21152 21145 21118 21170 21172
+ 1 21147
= 21148 21174
= 21110 1
+ 2051 20907
+ 2051 20909
= 21178 1
+ 51 20907
+ 51 20909
= 21181 216
refl 21180
law 21183
subst 21182 20907 20784 20936 21184
= 21178 20940
refl 21177
law 21187
subst 21186 2051 51 6017 21188
subst 21179 21180 21054 21185 21189
spec 19425 20784 19426
subst 21176 21177 21054 21190 21191
refl 21146
law 21193
subst 21175 21107 21054 21192 21194
subst 21149 21150 21119 21173 21195
spec 17465 21054 20963
subst 21117 21146 21119 21196 21197
subst 21117 21119 21061 21144 21198
refl 21114
law 21200
subst 21116 21108 21061 21199 21201
+ 1 21111
= 21112 21203
refl 21109
law 21205
subst 21204 21107 21054 21192 21206
subst 21113 21114 21062 21202 21207
* 21056 1
+ 55 17463
= 21209 21210
spec 17466 216 17467
spec 21211 21054 21212
subst 21059 21109 21062 21208 21213
subst 21059 21062 20596 21106 21214
* 193 1
s 21216
* 21053 21217
* 21056 20586
= 21219 21209
= 20586 1
+ 20784 51
+ 20788 51
= 21223 1
+ 51 12964
+ 1 21225
spec 18764 12964 18766
+ 12964 51
+ 1 21228
+ 655 51
+ 5 21230
= 21231 8
= 20651 20988
spec 15 12964 1999
spec 21233 51 21234
refl 21229
law 21236
subst 21232 21228 21225 21235 21237
spec 20824 51 20825
subst 21224 21229 21226 21238 21239
subst 21224 21226 21054 21227 21240
s 20784
= 1 21223
+ 20784 0
s 21244
+ 20788 0
s 21246
= 21247 193
add0 20784
law 21249
refl 21245
law 21251
subst 21248 21244 20784 21250 21252
addS 20784 0
law 21254
subst 21224 21245 21242 21253 21255
refl 21222
law 21257
subst 21243 21222 21242 21256 21258
= 20586 193
= 20585 1
* 216 1
* 17462 5
= 21263 1
+ 55 12964
+ 360 655
= 21266 20988
refl 21265
law 21268
subst 21267 55 1 17857 21269
spec 17465 1 20963
subst 21264 21265 20784 21270 21271
= 20585 64
refl 21216
law 21274
subst 21273 193 216 19868 21275
subst 21261 21262 20784 21272 21276
refl 21217
law 21278
subst 21260 21216 20784 21277 21279
subst 21221 21242 21222 21259 21280
subst 21221 21222 21054 21241 21281
refl 21218
law 21283
subst 21220 21217 21054 21282 21284
* 1 20586
= 20587 21286
s 193
= 14838 1
+ 216 51
+ 17462 51
= 21291 1
+ 51 19850
+ 51 19822
= 21294 216
refl 21293
law 21296
subst 21295 19850 216 19852 21297
spec 19299 51 19846
subst 21292 21293 21053 21298 21299
s 216
= 1 21291
+ 216 0
s 21303
+ 17462 0
s 21305
= 21306 193
add0 216
law 21308
refl 21304
law 21310
subst 21307 21303 216 21309 21311
addS 216 0
law 21313
subst 21292 21304 21301 21312 21314
refl 21290
law 21316
subst 21302 21290 21301 21315 21317
= 14838 193
refl 21288
law 21320
subst 21319 193 216 19868 21321
subst 21289 21301 21290 21318 21322
subst 21289 21290 21053 21300 21323
* 21288 21217
refl 21325
law 21326
subst 21287 21288 21053 21324 21327
subst 20588 21218 21055 21285 21328
subst 20588 21055 20596 21215 21329
subst 20588 20596 20599 21052 21330
subst 20584 193 5 6510 21331
mp 20578 20579 21332
intro 21333
mp 20575 1999 21334
intro 21335
gen 21336
mp 196 6488 21337
intro 21338
dne 21339
intro 21340
gen 21341
mp 663 20569 21342
intro 21343
spec 198 1 1999
mp 192 21345 6414
intro 21346
gen 21347
mp 654 21344 21348
intro 21349
= 8 263
imp 21351 89
all 21352
imp 21353 89
imp 21354 638
imp 224 21355
all 21356
imp 21357 642
imp 21358 89
imp 21359 89
imp 224 21360
imp 21361 89
imp 21362 89
all 21363
imp 21364 89
imp 650 21365
all 21366
= 8 0
imp 21368 89
all 21369
imp 21370 89
imp 21371 638
imp 224 21372
all 21373
imp 21374 200
imp 21375 89
imp 21376 89
imp 224 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
ind 650
= 59 168
imp 21384 89
all 21385
imp 21386 89
imp 21371 21387
imp 224 21388
all 21389
imp 102 89
imp 21390 21391
imp 21392 89
imp 21393 89
imp 467 21394
imp 21395 89
spec 21380 193 1999
mp 467 1999 19787
spec 6440 1 6441
spec 6439 0 21399
mp 224 21400 1999
mp 21371 21401 1999
mp 7190 7191 21402
intro 21403
dne 21404
intro 21405
intro 21406
gen 21407
mp 21390 1999 21408
mp 102 21409 16593
intro 21410
mp 21393 21398 21411
intro 21412
mp 21396 21397 21413
intro 21414
mp 21382 21383 21415
= 8 240
imp 21417 89
all 21418
imp 21419 89
imp 21420 638
imp 224 21421
all 21422
imp 855 89
imp 21423 21424
imp 21425 89
imp 21426 89
imp 224 21427
imp 21428 89
imp 21429 89
all 21430
imp 21431 89
* 5 168
= 216 21433
imp 21434 89
all 21435
imp 21436 89
* 17 263
= 59 21438
imp 21439 89
all 21440
imp 21441 89
imp 21354 21442
imp 224 21443
all 21444
= 113 21433
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
imp 21445 21450
imp 21451 89
imp 21452 89
imp 21437 21453
imp 21454 89
spec 21430 21030 1999
spec 230 6 8368
mp 224 21457 1999
spec 467 5 1999
mp 6435 21458 21459
mp 21437 1999 21460
= 1 168
imp 21462 89
= 70 112
imp 21464 89
all 21465
imp 21466 89
= 70 148
imp 21468 89
all 21469
imp 21470 89
imp 21467 21471
spec 619 1 1999
spec 618 5 21473
spec 21472 168 21474
imp 679 727
imp 224 21476
spec 21477 1 1999
mp 224 21478 1999
spec 621 17 19134
spec 209 168 19132
mp 21354 21481 1999
mp 21463 21482 1999
mp 280 21480 21483
mp 634 21479 21484
mp 638 21475 21485
mp 21442 1999 21486
intro 21487
= 64 21433
spec 21440 5 1999
= 12888 21438
subst 6409 1 168 1999 6411
* 1 263
= 268 21493
spec 66 168 1999
spec 21494 5 21495
subst 21491 168 1 21492 21496
mp 21489 21490 21497
intro 21498
mp 21442 1999 21499
intro 21500
mp 21463 21488 21501
intro 21502
dne 21503
intro 21504
intro 21505
gen 21506
mp 21445 1999 21507
= 8 21433
imp 21509 89
all 21510
imp 21511 89
spec 15726 1 15727
spec 16766 21030 21513
mp 121 21514 1999
spec 629 1 1999
spec 628 6 21516
mp 6435 21517 21459
mp 21512 21515 21518
mp 21449 21508 21519
intro 21520
mp 21452 21461 21521
intro 21522
mp 21455 21456 21523
intro 21524
intro 21525
mp 121 1999 1999
intro 21527
intro 21528
mp 643 1999 21529
intro 21530
dne 21531
mp 121 21526 21532
intro 21533
mp 641 1999 1999
intro 21535
intro 21536
mp 643 1999 21537
intro 21538
dne 21539
mp 641 21534 21540
intro 21541
mp 644 1999 1999
intro 21543
intro 21544
mp 646 1999 21545
intro 21546
dne 21547
mp 644 21542 21548
intro 21549
mp 646 1999 15898
intro 21551
dne 21552
mp 224 21550 21553
intro 21554
mp 647 21555 1999
mp 21432 1999 21556
intro 21557
gen 21558
mp 649 1999 21559
intro 21560
dne 21561
intro 21562
gen 21563
mp 21367 21416 21564
gen 21565
mp 652 21350 21566
intro 21567
+ 6084 1
= 21569 69
imp 21570 89
all 21571
imp 21572 89
= 25 6084
imp 21574 89
all 21575
imp 21576 89
= 113 6097
imp 21578 89
all 21579
imp 21580 89
+ 6097 1
= 21582 5
imp 21583 89
all 21584
imp 21585 89
imp 21586 121
imp 21581 21587
spec 16767 1949 16768
spec 21588 59 21589
= 5 1949
imp 1753 121
spec 110 5 1999
spec 21592 1949 21593
= 1 6084
refl 1949
law 21596
subst 21595 1949 5 6015 21597
mp 21591 21594 21598
mp 21577 21590 21599
= 21582 148
imp 21601 89
all 21602
imp 21603 89
imp 224 21604
imp 18950 21605
= 147 6320
imp 21607 89
all 21608
imp 21609 89
imp 108 21610
imp 16817 21611
all 21612
= 15448 112
imp 21614 89
all 21615
imp 21616 89
+ 2788 1
= 21618 148
imp 21619 89
all 21620
imp 21621 89
imp 108 21622
imp 21617 21623
all 21624
all 21625
spec 157 5 1999
spec 21626 5 21627
spec 21613 51 21628
spec 21606 1 21629
mp 15932 21630 15934
mp 224 21631 1999
mp 21573 21600 21632
intro 21633
gen 21634
gen 21635
mp 630 21568 21636
intro 21637
+ 19824 1
= 21639 19822
imp 21640 89
all 21641
imp 21642 89
= 18012 18
imp 21644 89
all 21645
imp 21646 89
imp 21647 16764
all 21648
spec 166 5 1999
spec 21649 1 21650
spec 164 51 21651
= 169 19822
imp 21653 89
all 21654
imp 21655 89
= 21639 168
imp 21657 89
all 21658
imp 21659 89
+ 18283 1
= 21661 263
imp 21662 89
all 21663
imp 21664 89
= 21661 5
imp 21666 89
all 21667
imp 21668 89
imp 14579 21669
imp 21665 21670
+ 17474 1
= 21672 17
imp 21673 89
all 21674
imp 21675 89
= 21672 5
imp 21677 89
all 21678
imp 21679 89
imp 108 21680
imp 21676 21681
all 21682
spec 125 19822 1999
spec 21683 6 21684
spec 21671 19850 21685
= 19822 6
imp 19826 21669
spec 110 19822 1999
spec 21688 6 21689
refl 6
law 21691
subst 21462 6 17462 19839 21692
subst 19826 17462 6 21693 19823
mp 21687 21690 21694
mp 21660 21686 21695
= 7 19822
imp 21697 89
all 21698
imp 21699 89
= 403 168
imp 21701 89
all 21702
imp 21703 89
imp 186 14579
imp 21704 21705
spec 15991 193 15992
spec 21706 19850 21707
mp 173 21708 1999
= 193 19850
imp 19849 186
spec 110 193 1999
spec 21711 19850 21712
subst 19853 19850 216 19852 19866
subst 19849 216 19850 21714 19868
mp 21710 21713 21715
mp 21700 21709 21716
mp 21656 21696 21717
mp 21643 21652 21718
intro 21719
gen 21720
gen 21721
mp 623 21638 21722
intro 21723
= 6099 664
imp 21725 89
all 21726
imp 21727 89
* 112 64
= 21729 69
spec 21726 64 1999
* 127 12901
= 21732 1
* 608 5
* 6320 17
= 21735 12888
refl 21734
law 21737
subst 21736 608 17 1999 21738
= 1 21735
spec 18636 1 18637
spec 13059 5 21741
subst 21740 21734 21729 21742 21738
subst 21733 21734 69 21739 21743
mp 21730 21731 21744
intro 21745
mp 21728 1999 21746
intro 21747
gen 21748
mp 611 1999 21749
intro 21750
dne 21751
intro 21752
gen 21753
gen 21754
gen 21755
mp 620 21724 21756
intro 21757
= 17 8310
imp 21759 89
imp 8309 21760
imp 21761 89
imp 21762 89
all 21763
imp 21764 89
= 112 8347
imp 21766 89
imp 13582 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
s 20460
= 7 21773
imp 21774 89
all 21775
imp 21776 89
* 1 21773
+ 21778 5
= 112 21779
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
imp 21777 21784
imp 21785 89
imp 21786 89
all 21787
imp 14421 89
all 21789
imp 21790 89
all 21791
spec 490 5 1999
spec 21792 1 21793
spec 488 112 21794
= 127 13473
imp 21796 89
imp 13682 21797
imp 21798 89
imp 21799 89
all 21800
imp 21801 89
spec 21800 1 1999
= 127 367
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
imp 365 21808
imp 21809 89
= 379 302
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
imp 300 21815
imp 21816 89
= 379 1029
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
imp 1028 21822
imp 21823 89
imp 21817 21824
imp 8279 21825
all 21826
all 21827
= 169 8284
imp 21829 89
all 21830
imp 21831 89
+ 8289 17
= 127 21833
imp 21834 89
all 21835
imp 21836 89
imp 21837 89
imp 21832 21838
imp 21839 89
imp 21840 89
imp 21828 21841
imp 21842 89
imp 21843 89
imp 21810 21844
imp 21845 89
imp 21846 89
all 21847
imp 21848 89
spec 13580 17 1999
= 359 14490
imp 21851 89
all 21852
imp 21853 89
+ 14495 51
= 112 21855
imp 21856 89
all 21857
imp 21858 89
imp 21859 89
imp 21854 21860
imp 21861 89
* 383 127
s 21863
= 552 21864
imp 21865 89
all 21866
imp 21867 89
* 1 21864
+ 21869 550
= 242 21870
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
imp 21868 21875
imp 21876 89
imp 965 21877
imp 548 21878
all 21879
all 21880
imp 21881 21787
imp 21882 89
imp 21883 89
imp 21862 21884
imp 21885 89
spec 21847 5 1999
mp 21862 1999 1999
= 403 2450
imp 21889 89
all 21890
imp 21891 89
* 6148 242
s 21893
= 1024 21894
imp 21895 89
all 21896
imp 21897 89
* 1 21894
+ 21899 1022
= 379 21900
imp 21901 89
all 21902
imp 21903 89
imp 21904 89
imp 21898 21905
imp 21906 89
imp 15244 21907
imp 21892 21908
* 383 379
s 21910
= 1782 21911
imp 21912 89
all 21913
imp 21914 89
* 1 21911
+ 21916 1780
= 497 21917
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
imp 21915 21922
imp 21923 89
imp 822 21924
imp 13617 21925
all 21926
spec 21927 5 1999
spec 21909 1 21928
= 15474 1311
imp 21930 89
all 21931
imp 21932 89
imp 15493 14579
imp 15777 21934
spec 15991 379 15992
spec 21935 492 21936
mp 548 21937 1999
spec 102 379 1999
mp 21933 21938 21939
mp 8244 21929 21940
mp 965 21941 1999
intro 21942
intro 21943
gen 21944
gen 21945
mp 21881 1999 21946
mp 21786 21947 1999
intro 21948
mp 21883 21888 21949
intro 21950
mp 21886 21887 21951
intro 21952
mp 21849 21850 21953
intro 21954
mp 13582 1999 21955
* 8248 17
s 21957
= 382 21958
imp 21959 89
all 21960
imp 21961 89
* 1 21958
+ 21963 380
= 112 21964
imp 21965 89
all 21966
imp 21967 89
imp 21968 89
imp 21962 21969
imp 21970 89
= 241 21958
imp 21972 89
all 21973
imp 21974 89
+ 21963 127
= 112 21976
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
imp 21975 21981
imp 21982 89
* 13411 112
s 21984
= 1799 21985
imp 21986 89
all 21987
imp 21988 89
* 1 21985
+ 21990 242
= 127 21991
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
imp 21989 21996
imp 21997 89
= 7 21985
imp 21999 89
all 22000
imp 22001 89
+ 21990 5
= 127 22003
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
imp 22002 22008
imp 22009 89
imp 22010 7841
imp 21998 22011
* 13621 127
s 22013
= 169 22014
imp 22015 89
all 22016
imp 22017 89
* 1 22014
+ 22019 17
= 242 22020
imp 22021 89
all 22022
imp 22023 89
imp 22024 89
imp 22018 22025
imp 22026 89
= 7 22014
imp 22028 89
all 22029
imp 22030 89
+ 22019 5
= 242 22032
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
imp 22031 22037
imp 22038 89
imp 22039 104
imp 22027 22040
all 22041
imp 15244 104
imp 15232 22043
all 22044
all 22045
= 497 331
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
imp 329 22051
imp 22052 89
= 497 343
imp 22054 89
all 22055
imp 22056 89
imp 22057 89
imp 342 22058
imp 22059 89
imp 22060 104
imp 22053 22061
all 22062
all 22063
all 22064
spec 356 17 1999
spec 22065 5 22066
spec 22046 240 22067
spec 22042 112 22068
spec 22012 8347 22069
mp 21983 22070 1999
= 1799 243
imp 22072 89
all 22073
imp 22074 89
= 2198 492
imp 22076 89
all 22077
imp 22078 89
* 492 112
s 22080
= 7 22081
imp 22082 89
all 22083
imp 22084 89
* 1 22081
+ 22086 5
= 127 22087
imp 22088 89
all 22089
imp 22090 89
imp 22091 89
imp 22085 22092
imp 22093 89
= 500 21985
imp 22095 89
all 22096
imp 22097 89
+ 21990 498
= 127 22099
imp 22100 89
all 22101
imp 22102 89
imp 22103 89
imp 22098 22104
imp 22105 89
imp 22094 22106
imp 22079 22107
imp 8244 21878
all 22109
spec 22110 127 1999
spec 22108 1 22111
spec 92 240 1999
mp 22075 22112 22113
mp 21786 22114 1999
mp 21971 22071 22115
mp 21766 21956 22116
intro 22117
mp 21769 21803 22118
intro 22119
mp 21802 1999 22120
intro 22121
gen 22122
mp 21788 21795 22123
intro 22124
dne 22125
intro 22126
mp 532 1999 1999
intro 22128
intro 22129
mp 534 1999 22130
intro 22131
dne 22132
mp 532 22127 22133
intro 22134
mp 516 1999 1999
intro 22136
intro 22137
mp 534 1999 22138
intro 22139
dne 22140
mp 516 22135 22141
intro 22142
mp 535 1999 1999
intro 22144
intro 22145
mp 537 1999 22146
intro 22147
dne 22148
mp 535 22143 22149
intro 22150
mp 537 1999 15134
intro 22152
dne 22153
mp 374 22151 22154
intro 22155
mp 538 22156 1999
mp 21772 1999 22157
intro 22158
gen 22159
mp 540 1999 22160
intro 22161
dne 22162
mp 21765 1999 22163
intro 22164
gen 22165
mp 543 1999 22166
intro 22167
dne 22168
intro 22169
gen 22170
gen 22171
gen 22172
mp 607 21758 22173
intro 22174
imp 318 89
all 22176
+ 766 5
= 22178 17
imp 22179 89
all 22180
imp 22181 89
imp 22182 89
imp 342 22183
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
* 193 5
spec 479 22189 1999
spec 22188 17 22190
imp 350 89
all 22192
imp 22193 89
spec 22192 1 1999
= 22178 242
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
imp 342 22200
imp 22201 89
imp 22202 350
* 692 1
+ 22204 5
= 22205 379
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
imp 14289 22210
imp 22211 89
imp 22212 14298
all 22213
= 311 497
imp 22215 89
all 22216
imp 22217 89
imp 22218 89
imp 300 22219
imp 22220 89
= 497 302
imp 22222 89
all 22223
imp 22224 89
imp 22225 89
imp 300 22226
imp 22227 89
imp 22221 22228
all 22229
all 22230
spec 484 112 1999
spec 22231 17 22232
spec 22214 5 22233
spec 22203 1 22234
mp 318 22235 1999
mp 309 22195 22236
intro 22237
mp 22194 1999 22238
intro 22239
gen 22240
mp 22177 22191 22241
intro 22242
dne 22243
gen 22244
gen 22245
gen 22246
mp 491 22175 22247
intro 22248
mp 300 1999 1999
intro 22250
intro 22251
mp 317 1999 22252
intro 22253
dne 22254
mp 300 1999 22255
mp 315 1999 1999
intro 22257
intro 22258
mp 317 1999 22259
intro 22260
dne 22261
spec 333 1 1999
+ 16701 17
= 22264 42
= 766 330
spec 66 296 1999
spec 22266 1 22267
refl 311
law 22269
subst 22265 310 301 22268 22270
= 1 22264
subst 22272 311 127 1999 22270
subst 7854 311 302 22271 22273
mp 303 22263 22274
intro 22275
mp 335 1999 22276
intro 22277
gen 22278
mp 314 22262 22279
intro 22280
dne 22281
mp 306 22256 22282
intro 22283
intro 22284
gen 22285
gen 22286
gen 22287
gen 22288
mp 485 22249 22289
intro 22290
= 281 168
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
imp 280 22296
imp 22297 89
imp 22298 89
all 22299
imp 22300 89
imp 478 22301
all 22302
= 6516 0
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
imp 6514 22308
imp 22309 89
imp 22310 89
all 22311
imp 22312 89
ind 478
+ 58 0
= 22315 0
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
imp 467 22320
imp 22321 89
spec 22311 0 1999
* 193 0
+ 22324 0
= 22325 0
spec 22317 0 1999
* 6 0
+ 22328 0
= 22329 1
mul0 193
law 22331
add0 22324
law 22333
subst 22330 22324 0 22332 22334
mp 22326 22327 22335
intro 22336
mp 22319 21398 22337
intro 22338
mp 22322 22323 22339
intro 22340
mp 22313 22314 22341
+ 251 5
= 22343 263
imp 22344 89
all 22345
imp 22346 89
imp 22347 89
imp 6531 22348
imp 22349 89
imp 22350 89
all 22351
imp 22352 89
mp 472 1999 1999
intro 22354
intro 22355
mp 474 1999 22356
intro 22357
dne 22358
+ 19996 5
= 22360 240
imp 22361 89
all 22362
imp 22363 89
imp 22364 89
imp 6546 22365
imp 22366 89
imp 22367 89
all 22368
imp 22369 89
= 6 263
imp 22371 89
= 14528 240
imp 22373 89
all 22374
imp 22375 89
+ 251 168
= 22377 263
imp 22378 89
all 22379
imp 22380 89
imp 22381 89
imp 22376 22382
imp 22383 89
spec 22368 6 1999
imp 19821 89
= 14533 5
imp 22387 89
all 22388
imp 22389 89
imp 22386 22390
imp 14579 22391
spec 210 6 1999
spec 22392 263 22393
mp 15940 22394 1999
mp 22372 22395 1999
mp 22376 1999 22396
+ 268 6
= 22398 168
spec 22379 1 1999
+ 248 168
= 22401 1
s 281
+ 248 17
s 22404
= 22405 193
refl 22403
law 22407
subst 22406 281 17 1999 22408
addS 268 5
law 22410
subst 22402 22403 168 22409 22411
mp 22399 22400 22412
intro 22413
mp 22381 22397 22414
intro 22415
mp 22384 22385 22416
intro 22417
mp 22370 1999 22418
intro 22419
+ 251 0
= 22421 263
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
imp 16825 22426
imp 22427 89
spec 22368 0 1999
spec 467 112 1999
mp 16825 1999 22430
* 263 193
+ 22432 0
= 22433 168
spec 22423 193 1999
* 240 6
+ 22436 0
= 22437 1
+ 268 263
+ 248 240
= 22440 1
+ 64 1
+ 64 168
= 22442 22443
= 1 240
subst 21462 6 263 1999 21692
refl 263
law 22447
subst 22445 263 6 22446 22448
+ 58 6
refl 22450
law 22451
subst 22444 6 263 22449 22452
subst 22441 22398 168 22412 22453
mulS 263 1
law 22455
add0 22432
law 22457
subst 22438 22432 22439 22456 22458
subst 22438 22439 168 22454 22459
mp 22434 22435 22460
intro 22461
mp 22425 22431 22462
intro 22463
mp 22428 22429 22464
intro 22465
mp 22370 1999 22466
intro 22467
mp 22372 22420 22468
intro 22469
dne 22470
mp 22370 1999 22471
intro 22472
gen 22473
mp 471 22359 22474
intro 22475
dne 22476
intro 22477
mp 280 1999 1999
intro 22479
intro 22480
mp 474 1999 22481
intro 22482
dne 22483
mp 280 22478 22484
mp 22353 1999 22485
intro 22486
gen 22487
mp 477 1999 22488
intro 22489
dne 22490
intro 22491
gen 22492
mp 22303 22342 22493
gen 22494
mp 480 22291 22495
intro 22496
gen 6447
mp 468 22497 22498
intro 22499
= 51 367
imp 22501 89
all 22502
imp 22503 89
imp 22504 89
imp 365 22505
imp 22506 89
= 51 302
imp 22508 89
all 22509
imp 22510 89
imp 22511 89
imp 300 22512
imp 22513 89
s 18424
+ 22515 1
= 22516 385
imp 22517 89
all 22518
imp 22519 89
+ 390 18424
= 51 22521
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 22520 22526
imp 22527 89
imp 22514 22528
imp 378 22529
all 22530
all 22531
imp 22507 89
imp 22532 22533
imp 22534 89
imp 22535 89
imp 22507 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
spec 460 51 1999
s 2051
= 359 22543
imp 22544 89
all 22545
imp 22546 89
* 1 22543
+ 22548 51
= 51 22549
imp 22550 89
all 22551
imp 22552 89
imp 22553 89
imp 22547 22554
imp 22555 89
* 168 51
s 22557
= 7 22558
imp 22559 89
all 22560
imp 22561 89
* 1 22558
+ 22563 5
= 51 22564
imp 22565 89
all 22566
imp 22567 89
imp 22568 89
imp 22562 22569
imp 22570 89
s 12940
+ 22572 1
* 383 51
s 22574
= 22573 22575
imp 22576 89
all 22577
imp 22578 89
* 1 22575
+ 22580 12940
= 51 22581
imp 22582 89
all 22583
imp 22584 89
imp 22585 89
imp 22579 22586
imp 22587 89
imp 22571 22588
imp 378 22589
all 22590
all 22591
imp 22556 89
imp 22592 22593
imp 22594 89
imp 22595 89
imp 22556 22596
imp 22597 89
spec 22539 51 1999
+ 358 0
= 22600 22543
spec 22545 0 1999
= 22600 1
+ 51 51
= 1 22543
= 22543 1
= 1 22604
= 22604 1
s 5943
= 22609 193
refl 22609
law 22611
subst 22610 5943 51 5947 22612
addS 51 0
law 22614
subst 22608 22609 358 22613 22615
refl 22604
law 22617
subst 22607 22604 358 22616 22618
= 22543 193
refl 22543
law 22621
subst 22620 2051 51 6017 22622
subst 22606 358 22604 22619 22623
subst 22605 22543 22604 22624 22622
+ 22604 0
add0 22604
law 22627
= 22600 7118
refl 22600
law 22630
subst 22629 358 22604 22619 22631
subst 22603 22626 22604 22628 22632
subst 22603 22604 22543 22625 22633
mp 22601 22602 22634
intro 22635
mp 22547 1999 22636
* 0 22543
+ 22638 51
= 51 22639
spec 22551 0 1999
= 1 22639
= 22639 1
+ 0 51
spec 3 51 1999
= 22639 19850
= 22638 1
* 0 22604
spec 49 22604 1999
= 22638 48
refl 22638
law 22651
subst 22650 22543 22604 22624 22652
subst 22647 22648 0 22649 22653
refl 22639
law 22655
subst 22646 22638 0 22654 22656
subst 22643 22644 51 22645 22657
subst 22642 22639 51 22658 22656
mp 22640 22641 22659
intro 22660
mp 22553 22637 22661
intro 22662
mp 22556 1999 22663
mp 22592 1999 16003
mp 22556 22665 22663
intro 22666
mp 22595 22664 22667
intro 22668
mp 22598 22599 22669
intro 22670
mp 22541 22542 22671
intro 22672
gen 22673
mp 463 22500 22674
intro 22675
= 5 51
= 17 51
= 241 14490
imp 22679 89
all 22680
imp 22681 89
+ 14495 127
= 112 22683
imp 22684 89
all 22685
imp 22686 89
imp 22687 89
imp 22682 22688
imp 22689 89
imp 14503 7449
imp 22690 22691
= 169 14452
imp 22693 89
all 22694
imp 22695 89
+ 14457 17
= 127 22697
imp 22698 89
all 22699
imp 22700 89
imp 22701 89
imp 22696 22702
imp 22703 89
= 7 14452
imp 22705 89
all 22706
imp 22707 89
+ 14457 5
= 127 22709
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
imp 22708 22714
imp 22715 89
imp 22716 104
imp 22704 22717
all 22718
= 379 331
imp 22720 89
all 22721
imp 22722 89
imp 22723 89
imp 329 22724
imp 22725 89
= 379 343
imp 22727 89
all 22728
imp 22729 89
imp 22730 89
imp 342 22731
imp 22732 89
imp 22733 104
imp 22726 22734
all 22735
all 22736
all 22737
spec 356 5 1999
spec 22738 1 22739
spec 354 0 22740
spec 22719 17 22741
spec 22692 51 22742
mp 415 22743 1999
mp 374 22744 1999
intro 22745
mp 415 1999 1999
intro 22747
intro 22748
mp 417 1999 22749
intro 22750
dne 22751
mp 415 22746 22752
intro 22753
mp 402 1999 1999
intro 22755
intro 22756
mp 417 1999 22757
intro 22758
dne 22759
mp 402 22754 22760
intro 22761
mp 418 1999 1999
intro 22763
intro 22764
mp 420 1999 22765
intro 22766
dne 22767
mp 418 22762 22768
intro 22769
mp 420 1999 15134
intro 22771
dne 22772
mp 374 22770 22773
intro 22774
mp 421 22775 1999
mp 22678 1999 22776
intro 22777
gen 22778
mp 423 1999 22779
intro 22780
dne 22781
mp 22677 1999 22782
intro 22783
gen 22784
mp 426 1999 22785
intro 22786
dne 22787
intro 22788
gen 22789
gen 22790
mp 431 22676 22791
intro 22792
+ 766 17
= 22794 242
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
imp 329 22799
imp 22800 89
+ 16878 112
= 22802 379
imp 22803 89
all 22804
imp 22805 89
imp 22806 89
imp 16682 22807
imp 22808 89
= 7 16043
imp 22810 89
all 22811
imp 22812 89
+ 16878 5
= 22814 379
imp 22815 89
all 22816
imp 22817 89
imp 22818 89
imp 22813 22819
imp 22820 89
imp 22821 1753
imp 22809 22822
+ 16890 17
= 22824 497
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
imp 16078 22829
imp 22830 89
= 7 16074
imp 22832 89
all 22833
imp 22834 89
+ 16890 5
= 22836 497
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
imp 22835 22841
imp 22842 89
imp 22843 104
imp 22831 22844
all 22845
= 269 549
imp 22847 89
all 22848
imp 22849 89
imp 22850 89
imp 267 22851
imp 22852 89
= 281 549
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 280 22858
imp 22859 89
imp 22860 104
imp 22853 22861
all 22862
all 22863
spec 293 127 1999
spec 22864 295 22865
spec 22846 5 22866
spec 22823 1 22867
+ 16048 5
= 379 22869
imp 22870 89
all 22871
imp 22872 89
imp 22873 89
imp 22813 22874
imp 22875 89
imp 22876 22821
+ 16912 5
= 22878 497
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
imp 813 22883
imp 22884 89
imp 822 22885
all 22886
= 549 302
imp 22888 89
all 22889
imp 22890 89
imp 22891 89
imp 300 22892
imp 22893 89
= 311 549
imp 22895 89
all 22896
imp 22897 89
imp 22898 89
imp 300 22899
imp 22900 89
imp 22894 22901
all 22902
all 22903
spec 322 127 1999
spec 22904 112 22905
spec 22887 17 22906
spec 22877 5 22907
mp 338 22908 1999
mp 22801 22868 22909
spec 22877 1 22907
mp 350 22911 1999
mp 22202 22910 22912
intro 22913
intro 22914
gen 22915
gen 22916
gen 22917
gen 22918
gen 22919
mp 357 22793 22920
intro 22921
mp 308 1999 22252
intro 22923
dne 22924
mp 300 1999 22925
spec 22796 1 1999
= 22264 1
subst 22928 302 127 16623 22271
mp 312 22927 22929
intro 22930
mp 22798 1999 22931
intro 22932
gen 22933
mp 305 16616 22934
intro 22935
dne 22936
mp 315 22926 22937
intro 22938
intro 22939
gen 22940
gen 22941
gen 22942
gen 22943
mp 323 22922 22944
intro 22945
imp 253 89
all 22947
= 112 17
= 249 22404
= 6060 7091
= 127 112
imp 22951 22952
= 17475 13
= 242 5
imp 22954 22955
all 22956
spec 46 112 1999
spec 22957 17 22958
spec 22953 248 22959
+ 20460 127
= 22961 1
+ 19996 112
+ 20460 112
= 22963 22964
imp 634 1753
imp 121 22966
spec 214 5 1999
spec 22967 1 22968
= 403 243
imp 22970 89
all 22971
imp 22972 89
= 241 492
imp 22974 89
all 22975
imp 22976 89
+ 569 112
= 22978 379
+ 19996 127
= 22980 379
imp 22981 204
imp 22979 22982
imp 22977 22983
= 1799 1311
imp 22985 89
all 22986
imp 22987 89
+ 8283 127
= 22989 497
* 492 1
+ 22991 242
= 22992 497
imp 22993 204
imp 22990 22994
imp 22988 22995
all 22996
= 2198 2450
imp 22998 89
all 22999
imp 23000 89
+ 13446 242
= 23002 549
* 1311 1
+ 23004 17
= 23005 549
imp 23006 204
imp 23003 23007
imp 23001 23008
all 23009
all 23010
= 241 1800
imp 23012 89
all 23013
imp 23014 89
+ 13656 112
= 23016 941
* 2450 1
+ 23018 17
= 23019 941
imp 23020 204
imp 23017 23021
imp 23015 23022
all 23023
all 23024
all 23025
= 249 1153
= 252 1153
imp 23028 204
imp 23027 23029
imp 247 23030
all 23031
all 23032
all 23033
all 23034
spec 261 242 1999
spec 23035 127 23036
spec 23026 17 23037
spec 23011 112 23038
spec 22997 1 23039
spec 22984 5 23040
mp 22973 23041 1999
mp 253 23042 1999
mp 250 23043 1999
mp 108 22969 23044
= 1799 492
imp 23046 89
all 23047
imp 23048 89
= 22961 379
= 22963 379
imp 23051 634
imp 23050 23052
imp 23049 23053
= 2198 1311
imp 23055 89
all 23056
imp 23057 89
+ 8283 242
= 23059 497
+ 22991 127
= 23061 497
imp 23062 204
imp 23060 23063
imp 23058 23064
all 23065
= 1312 2450
imp 23067 89
all 23068
imp 23069 89
+ 13446 379
= 23071 549
imp 23072 23007
imp 23070 23073
all 23074
all 23075
spec 23026 112 23037
spec 23076 17 23077
spec 23066 5 23078
spec 23054 1 23079
mp 247 23080 1999
mp 250 23081 1999
mp 253 23082 1999
mp 204 23045 23083
subst 1930 5 1 23084 6404
subst 6409 1 5 23085 6411
refl 22404
law 23087
subst 22965 5 1 23086 23088
= 1 22978
refl 252
law 23091
subst 23090 252 242 1999 23092
subst 8050 252 22404 23089 23093
subst 22962 242 22404 23094 1999
mp 22950 22960 23095
mp 22949 1999 23096
intro 23097
gen 23098
mp 22948 1999 23099
intro 23100
dne 23101
mp 37 1999 23102
intro 23103
gen 23104
mp 272 1999 23105
intro 23106
dne 23107
intro 23108
mp 285 1999 1999
intro 23110
intro 23111
mp 287 1999 23112
intro 23113
dne 23114
mp 285 23109 23115
intro 23116
mp 287 1999 22481
intro 23118
dne 23119
mp 280 23117 23120
intro 23121
mp 288 23122 1999
intro 23123
mp 273 1999 1999
intro 23125
intro 23126
mp 275 1999 23127
intro 23128
dne 23129
mp 273 23124 23130
intro 23131
intro 6562
intro 23133
mp 275 1999 23134
intro 23135
dne 23136
mp 267 23132 23137
intro 23138
mp 276 23139 1999
intro 23140
intro 23141
gen 23142
gen 23143
gen 23144
gen 23145
mp 294 22946 23146
intro 23147
s 22961
+ 23149 1
= 23150 22961
imp 23151 89
all 23152
imp 23153 89
spec 181 249 1999
+ 22978 1
= 23156 22961
imp 23157 89
all 23158
imp 23159 89
= 23150 22978
imp 23161 89
all 23162
imp 23163 89
+ 22080 242
s 23165
+ 23166 1
* 492 17
+ 23168 127
= 23167 23169
imp 23170 89
all 23171
imp 23172 89
+ 23169 1
= 23174 5
imp 23175 89
all 23176
imp 23177 89
= 23167 5
imp 23179 89
all 23180
imp 23181 89
imp 23178 23182
imp 23173 23183
* 1311 127
+ 23185 379
s 23186
+ 23187 1
= 23188 17
imp 23189 89
all 23190
imp 23191 89
= 23188 5
imp 23193 89
all 23194
imp 23195 89
imp 108 23196
imp 23192 23197
all 23198
s 249
spec 125 23200 1999
spec 23199 252 23201
spec 23184 249 23202
+ 20460 243
+ 23204 1
= 23205 22978
imp 23206 89
all 23207
imp 23208 89
= 23150 23204
imp 23210 89
all 23211
imp 23212 89
+ 22080 492
= 23167 23214
imp 23215 89
all 23216
imp 23217 89
+ 23214 1
= 23219 5
imp 23220 89
all 23221
imp 23222 89
imp 23223 23182
imp 23218 23224
spec 23199 22440 23201
spec 23225 252 23226
+ 20460 240
+ 23228 1
= 23229 23204
imp 23230 89
all 23231
imp 23232 89
= 23150 23228
imp 23234 89
all 23235
imp 23236 89
+ 22080 243
= 23167 23238
imp 23239 89
all 23240
imp 23241 89
+ 23238 1
= 23243 5
imp 23244 89
all 23245
imp 23246 89
imp 23247 23182
imp 23242 23248
+ 248 263
spec 23199 23250 23201
spec 23249 22440 23251
= 23200 23250
= 23149 1
imp 23254 23182
spec 110 23200 1999
spec 23255 23250 23256
= 1 23228
addS 248 112
law 23259
refl 23250
law 23261
subst 23258 23250 23200 23260 23262
mp 23253 23257 23263
mp 23237 23252 23264
+ 20460 1
= 23266 20460
imp 23267 89
all 23268
imp 23269 89
+ 22080 1
= 23271 22080
imp 23272 89
all 23273
imp 23274 89
= 1799 5
imp 23276 89
all 23277
imp 23278 89
+ 22080 5
= 23243 23280
imp 23281 89
all 23282
imp 23283 89
imp 23279 23284
imp 23275 23285
+ 23185 1
= 23287 23185
imp 23288 89
all 23289
imp 23290 89
+ 23185 17
+ 23292 1
+ 23185 5
= 23293 23294
imp 23295 89
all 23296
imp 23297 89
imp 108 23298
imp 23291 23299
all 23300
+ 14996 1
= 23302 112
imp 23303 89
all 23304
imp 23305 89
+ 14996 17
+ 23307 1
= 23308 135
imp 23309 89
all 23310
imp 23311 89
imp 108 23312
imp 23306 23313
all 23314
all 23315
spec 144 248 1999
spec 23316 248 23317
spec 23301 263 23318
spec 23286 240 23319
spec 92 248 1999
mp 23270 23320 23321
mp 247 23322 1999
mp 23233 23265 23323
mp 23213 23227 23324
+ 569 1
= 23326 22978
imp 23327 89
all 23328
imp 23329 89
= 23205 569
imp 23331 89
all 23332
imp 23333 89
= 23219 23168
imp 23335 89
all 23336
imp 23337 89
+ 23168 1
= 23339 5
imp 23340 89
all 23341
imp 23342 89
imp 23343 23223
imp 23338 23344
+ 23185 1311
+ 23346 1
= 23347 17
imp 23348 89
all 23349
imp 23350 89
= 23347 5
imp 23352 89
all 23353
imp 23354 89
imp 108 23355
imp 23351 23356
all 23357
spec 125 22440 1999
spec 23358 251 23359
spec 23345 252 23360
* 243 168
+ 23362 1
= 23363 569
imp 23364 89
all 23365
imp 23366 89
= 23205 23362
imp 23368 89
all 23369
imp 23370 89
* 492 263
= 23219 23372
imp 23373 89
all 23374
imp 23375 89
+ 23372 1
= 23377 5
imp 23378 89
all 23379
imp 23380 89
imp 23381 23223
imp 23376 23382
spec 23358 22436 23359
spec 23383 251 23384
= 22440 22436
= 23204 1
imp 23387 23223
spec 110 22440 1999
spec 23388 22436 23389
= 1 23362
mulS 240 5
law 23392
refl 22436
law 23394
subst 23391 22436 22440 23393 23395
mp 23386 23390 23396
mp 23371 23385 23397
= 23377 8283
imp 23399 89
all 23400
imp 23401 89
imp 14579 23402
imp 22079 23403
= 1312 1311
imp 23405 89
all 23406
imp 23407 89
* 1311 17
+ 23409 1
= 23410 13446
imp 23411 89
all 23412
imp 23413 89
imp 108 23414
imp 23408 23415
all 23416
= 2451 112
imp 23418 89
all 23419
imp 23420 89
* 2450 17
+ 23422 1
= 23423 148
imp 23424 89
all 23425
imp 23426 89
imp 108 23427
imp 23421 23428
all 23429
all 23430
spec 157 240 1999
spec 23431 240 23432
spec 23417 6 23433
spec 23404 1 23434
mp 22075 23435 22113
mp 186 23436 1999
mp 23367 23398 23437
mp 23334 23361 23438
= 252 252
spec 23328 17 1999
mp 23440 23441 23092
intro 23442
mp 23330 23439 23443
mp 23209 23325 23444
mp 23164 23203 23445
= 252 249
= 22978 1
imp 23448 23178
spec 110 252 1999
spec 23449 249 23450
= 1 22961
refl 249
law 23453
subst 23452 249 242 1999 23454
subst 23448 242 249 23455 1999
mp 23447 23451 23456
mp 23160 23446 23457
mp 23154 23155 23458
intro 23459
imp 204 89
spec 238 1 1999
spec 237 5 23462
mp 23461 23463 1999
mp 186 23460 23464
intro 23465
dne 23466
intro 23467
intro 23468
intro 23469
gen 23470
gen 23471
gen 23472
gen 23473
gen 23474
gen 23475
mp 262 23148 23476
intro 23477
imp 6409 89
spec 209 5 19132
imp 642 634
spec 206 5 1999
spec 23481 1 23482
mp 200 23483 1999
mp 204 23480 23484
spec 21592 1 21593
subst 6409 1 5 1999 6411
mp 104 23486 23487
mp 108 1999 23488
intro 23489
mp 23479 23485 23490
intro 23491
gen 23492
gen 23493
mp 239 23478 23494
intro 23495
+ 2051 1
= 23497 69
imp 23498 89
all 23499
imp 23500 89
= 216 2051
imp 23502 89
all 23503
imp 23504 89
= 23497 5
imp 23506 89
all 23507
imp 23508 89
imp 23509 224
imp 23505 23510
spec 6440 2051 6441
spec 23511 59 23512
= 51 2051
= 51 1
imp 23515 224
spec 110 51 1999
spec 23516 2051 23517
= 1 2051
refl 2051
law 23520
subst 23519 2051 51 6017 23521
mp 23514 23518 23522
mp 23505 23513 23523
= 23497 148
imp 23525 89
all 23526
imp 23527 89
imp 224 23528
imp 789 23529
= 16836 6320
imp 23531 89
all 23532
imp 23533 89
imp 108 23534
imp 675 23535
all 23536
spec 16851 5 16852
spec 23537 51 23538
spec 23530 1 23539
mp 220 23540 1999
mp 224 23541 1999
mp 23501 23524 23542
intro 23543
intro 23544
gen 23545
gen 23546
mp 232 23496 23547
intro 23548
spec 15991 1 15992
spec 18909 5 23550
spec 14819 1 14820
mp 108 23552 1999
mp 187 23553 1999
mp 186 23551 23554
mp 204 23555 1999
mp 15973 15974 23556
intro 23557
dne 23558
intro 23559
intro 23560
gen 23561
gen 23562
mp 215 23549 23563
intro 23564
mp 192 21345 1999
= 241 112
imp 23567 89
all 23568
imp 23569 89
spec 23568 1 1999
+ 240 5
= 23572 1
= 1 133
refl 135
law 23575
subst 23574 135 17 1999 23576
subst 1911 17 135 23577 6458
= 23572 128
+ 51 7091
+ 112 193
+ 127 6
= 1 23582
= 23582 1
+ 112 216
+ 127 17462
= 23586 1
+ 51 113
+ 51 15536
= 23589 216
spec 6061 1 6062
refl 23588
law 23592
subst 23590 113 7091 23591 23593
+ 127 216
+ 51 128
= 23595 23596
spec 17708 51 17709
spec 23597 1 23598
subst 23587 23588 23580 23594 23599
= 23582 128
refl 23581
law 23602
subst 23601 193 216 19868 23603
subst 23584 23585 23580 23600 23604
subst 23583 23581 23580 23605 23603
+ 18088 1
+ 17444 5
= 23608 1
+ 17444 1
= 23610 23596
spec 19300 112 19301
spec 23611 1 23612
subst 23609 23588 23580 23594 23613
= 23572 13
refl 403
law 23616
subst 23615 263 18088 18298 23617
subst 23573 23607 23580 23614 23618
subst 23573 23580 23581 23606 23619
subst 23579 193 5 6510 23620
subst 23573 135 17 23578 23621
mp 18904 23571 23622
intro 23623
mp 23570 1999 23624
intro 23625
gen 23626
mp 196 23566 23627
intro 23628
dne 23629
mp 18907 1999 23630
intro 23631
subst 8397 0 1 6412 8401
subst 7449 25 5 1999 23633
mp 37 1999 23634
intro 23635
dne 23636
mp 18907 1999 23637
intro 23638
mp 192 23632 23639
intro 23640
dne 23641
mp 18907 1999 23642
intro 23643
gen 23644
mp 107 1999 23645
intro 23646
dne 23647
intro 23648
intro 23649
gen 23650
gen 23651
mp 211 23565 23652
intro 23653
imp 186 89
= 8 168
imp 23656 89
all 23657
imp 23658 89
imp 23655 23659
all 23660
imp 206 23661
all 23662
imp 97 89
imp 23664 21371
all 23665
ind 206
mp 97 1999 6278
intro 23668
dne 23669
intro 23670
gen 23671
mp 23666 23667 23672
= 25 263
imp 23674 89
all 23675
imp 23676 89
spec 175 1 1999
spec 174 17 23678
imp 21424 679
spec 23680 1 1999
= 241 6
imp 23682 89
all 23683
imp 23684 89
imp 855 23685
spec 175 17 1999
spec 23686 1 23687
mp 121 23688 1999
subst 15988 193 5 6510 23689
mp 18907 1999 23690
intro 23691
mp 642 23681 23692
mp 634 23679 23693
subst 21420 193 5 6510 23694
mp 23677 1999 23695
intro 23696
gen 23697
mp 196 23566 23698
intro 23699
dne 23700
mp 23659 1999 23701
intro 23702
spec 97 6 1999
subst 21354 0 1 6412 23704
mp 23659 1999 23705
intro 23706
mp 192 23703 23707
intro 23708
dne 23709
intro 23710
gen 23711
intro 23712
gen 23713
mp 23663 23673 23714
mp 207 23654 23715
intro 23716
= 193 0
imp 23718 89
= 6 193
imp 23720 89
all 23721
imp 23722 89
imp 23719 23723
imp 198 23724
all 23725
imp 2065 89
= 0 193
imp 23728 89
all 23729
imp 23730 89
imp 23727 23731
ind 198
mp 2065 1999 5974
intro 23734
dne 23735
intro 23736
mp 23732 23733 23737
= 193 193
spec 23721 1 1999
refl 193
law 23741
mp 23739 23740 23742
intro 23743
intro 23744
intro 23745
gen 23746
mp 23726 23738 23747
mp 199 23717 23748
intro 23749
mp 186 23551 1999
spec 110 1 1999
spec 109 5 23752
subst 1930 5 1 1999 6404
mp 6409 23753 23754
mp 204 23751 23755
mp 15973 15974 23756
intro 23757
intro 23758
gen 23759
gen 23760
mp 190 23750 23761
intro 23762
nz 1
law 23764
+ 5 193
= 23766 2061
+ 1 6
= 23768 7118
= 6 0
imp 23769 23770
+ 1 168
= 23772 13
= 168 5
imp 23773 23774
all 23775
spec 46 193 1999
spec 23776 0 23777
spec 23771 5 23778
+ 17 6
= 23780 1
= 1 2073
refl 2061
law 23783
subst 23782 2061 5 5993 23784
subst 19805 5 2061 23785 1999
+ 17 17462
= 23787 1
+ 17 216
= 23789 19815
spec 17551 51 17552
spec 23790 1 23791
subst 23788 18763 19802 19813 23792
= 23780 25
refl 23766
law 23795
subst 23794 193 216 19868 23796
subst 23781 18762 19802 23793 23797
subst 23781 19802 7 19844 23798
subst 23781 7 2061 23786 23799
mp 23767 23779 23800
mp 23718 23765 23801
mp 89 1999 23802
intro 23803
gen 23804
mp 179 1999 23805
intro 23806
dne 23807
intro 23808
gen 23809
mp 182 23763 23810
intro 23811
spec 21702 1 1999
+ 263 5
= 23814 193
= 1 135
refl 25
law 23817
subst 23816 25 5 1999 23818
subst 1930 5 25 23819 6404
= 23814 1
+ 51 42
s 25
s 135
= 1 23824
= 23824 1
+ 42 51
+ 5 112
+ 23828 51
= 23829 1
+ 1 19806
spec 18764 17 18766
+ 1 19824
+ 5 18283
= 23834 8
refl 23833
law 23836
subst 23835 19824 19806 20231 23837
+ 23828 1
= 23839 17549
spec 22 17 17250
spec 23840 51 23841
subst 23830 23833 23831 23838 23842
subst 23830 23831 23822 23832 23843
s 42
= 1 23829
+ 42 0
s 23847
+ 23828 0
s 23849
= 23850 193
add0 42
law 23852
refl 23848
law 23854
subst 23851 23847 42 23853 23855
addS 42 0
law 23857
subst 23830 23848 23845 23856 23858
refl 23827
law 23860
subst 23846 23827 23845 23859 23861
= 23824 193
spec 12931 1 12932
refl 23823
law 23865
subst 23863 25 42 23864 23866
subst 23826 23845 23827 23862 23867
subst 23826 23827 23822 23844 23868
subst 23825 23823 23822 23869 23866
+ 18088 5
= 23871 1
+ 51 135
= 23873 216
refl 19815
law 23875
subst 23874 25 42 23864 23876
= 23607 23588
spec 19300 17 19301
spec 23878 1 23879
subst 23872 19815 23822 23877 23880
= 23814 13
refl 169
law 23883
subst 23882 168 19806 20244 23884
subst 23821 19814 23822 23881 23885
subst 23821 23822 23823 23870 23886
subst 23815 25 5 23820 23887
mp 170 23813 23888
intro 23889
mp 21704 1999 23890
intro 23891
gen 23892
mp 107 1999 23893
intro 23894
dne 23895
intro 23896
gen 23897
gen 23898
mp 176 23812 23899
intro 23900
spec 130 1 1999
+ 113 5
= 23903 18
= 18012 113
= 15536 112
imp 23905 23906
= 15399 8
= 2786 5
imp 23908 23909
all 23910
spec 40 113 1999
spec 23911 17 23912
spec 23907 5 23913
+ 15536 17
= 23915 1
+ 1 23828
= 1 1364
= 1364 1
+ 17 127
+ 23920 5
= 23921 1
+ 5 7091
spec 32 112 17567
+ 17 15536
= 23925 25
refl 17549
law 23927
subst 23926 113 7091 23591 23928
+ 23920 1
+ 17 128
= 23930 23931
spec 17208 112 17209
spec 23932 1 23933
subst 23922 17549 23923 23929 23934
subst 23922 23923 23917 23924 23935
= 1364 13
spec 6061 5 6062
refl 159
law 23939
subst 23937 135 23828 23938 23940
subst 23919 23839 23917 23936 23941
subst 23918 159 23917 23942 23940
+ 7091 5
+ 5 127
+ 23945 17
= 23946 1
+ 1 135
+ 5 133
= 23949 8
refl 23948
law 23951
subst 23950 135 23828 23938 23952
+ 23945 1
= 23954 17717
spec 22 112 17250
spec 23955 5 23956
subst 23947 23948 23917 23953 23957
= 23915 42
refl 23903
law 23960
subst 23959 113 7091 23591 23961
subst 23916 23944 23917 23958 23962
subst 23916 23917 159 23943 23963
subst 23916 159 18 1999 23964
mp 23904 23914 23965
mp 114 23902 23966
intro 23967
mp 132 1999 23968
intro 23969
gen 23970
mp 162 1999 23971
intro 23972
dne 23973
intro 23974
gen 23975
gen 23976
gen 23977
mp 167 23901 23978
intro 23979
+ 14083 1
= 23981 146
imp 23982 89
all 23983
imp 23984 89
* 379 127
+ 23986 1
= 23987 14083
imp 23988 89
all 23989
imp 23990 89
+ 12940 6099
+ 14083 23992
= 23993 146
spec 23989 23992 1999
+ 14324 64
+ 23986 23996
= 23997 596
= 1 17098
refl 771
law 24000
subst 23999 771 127 1999 24001
subst 6326 127 771 24002 7095
* 17098 5
+ 14324 24004
+ 23986 24005
* 17098 1
= 24006 24007
= 1 15536
refl 113
law 24010
subst 24009 113 17 1999 24011
subst 1911 17 113 24012 6458
= 24006 1
+ 12940 991
+ 8347 24015
+ 64 24016
* 771 113
* 17098 15536
= 1 24019
= 24019 1
+ 5 242
* 24022 7091
+ 17 379
* 24024 23945
= 24025 1
+ 64 12940
+ 8347 991
+ 24027 24028
+ 12901 14324
+ 380 14232
+ 24030 24031
= 24032 1
+ 12940 24028
+ 64 24034
+ 14324 24031
+ 12901 24036
= 24037 12903
+ 14324 17179
+ 380 19285
= 24039 24040
spec 20288 8347 20289
spec 24041 991 24042
refl 24035
law 24044
subst 24038 24034 24016 24043 24045
+ 24030 1
+ 12901 19285
= 24047 24048
spec 18079 12940 18080
spec 24049 24028 24050
subst 24033 24035 24017 24046 24051
* 5 7091
* 242 7091
+ 24053 24054
* 17 23945
* 379 23945
+ 24056 24057
= 24058 1
+ 24027 24054
+ 24030 24057
= 24061 24047
= 24057 1
+ 6332 14083
+ 17776 23986
= 24065 1
+ 8347 14083
+ 380 23986
= 24068 17179
spec 17782 112 17783
refl 24067
law 24071
subst 24069 14083 991 24070 24072
+ 1 23986
= 24065 24074
refl 24064
law 24076
subst 24075 6332 8347 17784 24077
subst 24066 24067 24028 24073 24078
* 379 8
+ 17776 12650
= 24080 24081
* 497 8
+ 8062 12673
= 24083 24084
all 24085
spec 74 242 1999
spec 24086 1 24087
spec 24082 112 24088
subst 24063 24064 24028 24079 24089
refl 24060
law 24091
subst 24062 24054 24028 24090 24092
+ 1 24057
= 24058 24094
= 24056 1
+ 59 12940
+ 69 14324
= 24098 20113
refl 24097
law 24100
subst 24099 59 64 12915 24101
spec 17315 1 17316
spec 72 112 24103
subst 24096 24097 24027 24102 24104
refl 24055
law 24106
subst 24095 24053 24027 24105 24107
subst 24059 24060 24029 24093 24108
* 24024 1
+ 70 12650
= 24110 24111
spec 12925 242 12926
spec 24112 7091 24113
subst 24026 24055 24029 24109 24114
subst 24026 24029 24017 24052 24115
* 24022 113
* 24024 15536
= 24118 24110
refl 24117
law 24120
subst 24119 113 7091 23591 24121
* 1 15536
= 24019 24123
spec 17406 5 17407
refl 24018
law 24126
subst 24124 771 24022 24125 24127
subst 24021 24117 24023 24122 24128
subst 24021 24023 24017 24116 24129
subst 24020 24018 24017 24130 24127
+ 8347 12940
+ 64 24132
+ 991 24133
+ 380 14324
+ 12901 24135
+ 14232 24136
= 24137 1
+ 991 24132
+ 64 24139
+ 14232 24135
+ 12901 24141
= 24142 12903
= 24141 1
+ 991 12940
+ 8347 24145
+ 14232 14324
+ 380 24147
= 24148 17179
+ 14232 1
+ 1 14232
= 24150 24151
spec 15 991 1999
spec 24152 12940 24153
refl 24146
law 24155
subst 24149 24145 24015 24154 24156
+ 14232 17179
+ 380 24150
= 24158 24159
+ 14259 8
+ 14259 1
+ 5 24162
= 24161 24163
all 24164
spec 34 991 1999
spec 24165 8347 24166
spec 24160 12940 24167
subst 24144 24146 24016 24157 24168
refl 24140
law 24170
subst 24143 24139 24016 24169 24171
+ 14232 12903
+ 12901 24150
= 24173 24174
spec 24165 64 24166
spec 24175 24132 24176
subst 24138 24140 24017 24172 24177
* 771 1
+ 12940 24179
+ 991 24180
+ 14232 24005
= 24182 24150
= 24005 1
+ 64 8347
+ 12940 24185
+ 12901 380
+ 14324 24187
= 24188 1
+ 12940 8347
+ 64 24190
+ 14324 380
+ 12901 24192
= 24193 12903
spec 20114 8347 20115
refl 24191
law 24196
subst 24194 24190 24132 24195 24197
+ 14324 12903
= 24199 24048
spec 20288 64 20289
spec 24200 8347 24201
subst 24189 24191 24133 24198 24202
= 24005 19285
= 24004 1
* 24022 1
* 24024 5
= 24207 1
+ 59 6332
+ 69 17776
= 24210 1
+ 64 6332
+ 12901 17776
= 24213 12903
refl 24212
law 24215
subst 24214 6332 8347 17784 24216
= 24210 17788
refl 24209
law 24219
subst 24218 59 64 12915 24220
subst 24211 24212 24185 24217 24221
spec 24112 1 24113
subst 24208 24209 24185 24222 24223
= 24004 64
refl 24179
law 24226
subst 24225 771 24022 24125 24227
subst 24205 24206 24185 24224 24228
refl 24180
law 24230
subst 24204 24179 24185 24229 24231
subst 24184 24186 24133 24203 24232
refl 24181
law 24234
subst 24183 24180 24133 24233 24235
+ 1 24005
= 24006 24237
+ 14083 24180
refl 24239
law 24240
subst 24238 14083 991 24070 24241
subst 24014 24181 24134 24236 24242
subst 24014 24134 24017 24178 24243
subst 24014 24017 24018 24131 24244
subst 24008 113 17 24013 24245
subst 23998 771 127 24003 24246
mp 23994 23995 24247
intro 24248
mp 23991 1999 24249
intro 24250
gen 24251
mp 116 1999 24252
intro 24253
dne 24254
mp 23985 1999 24255
intro 24256
gen 24257
mp 131 1999 24258
intro 24259
dne 24260
intro 24261
intro 24262
gen 24263
gen 24264
gen 24265
gen 24266
mp 158 23980 24267
intro 24268
= 1363 133
imp 24270 89
all 24271
imp 24272 89
+ 7088 1
= 24274 1362
imp 24275 89
all 24276
imp 24277 89
+ 1362 8
= 24279 133
spec 24276 8 1999
+ 7088 18
= 24282 7091
+ 17098 1
= 24282 24284
= 24282 1
+ 112 242
+ 5 24287
+ 1 24288
+ 771 113
+ 17098 15536
= 1 24291
= 24291 1
+ 24022 7091
+ 24024 23945
= 24295 1
+ 1 24287
+ 5 24297
spec 32 24287 17567
+ 242 7091
+ 5 24300
+ 379 23945
+ 17 24302
= 24303 25
= 24302 1
+ 1 1362
+ 5 7088
= 24307 8
spec 17406 112 17407
refl 24306
law 24310
subst 24308 1362 24287 24309 24311
+ 379 8
+ 5 15459
= 24313 24314
+ 497 8
+ 5 15474
= 24316 24317
all 24318
spec 34 242 1999
spec 24319 1 24320
spec 24315 112 24321
subst 24305 24306 24297 24312 24322
refl 24301
law 24324
subst 24304 24300 24297 24323 24325
+ 24024 1
+ 17 15459
= 24327 24328
spec 17208 242 17209
spec 24329 7091 24330
subst 24296 24301 24298 24326 24331
subst 24296 24298 24289 24299 24332
+ 24022 113
+ 24024 15536
= 24335 24327
refl 24334
law 24337
subst 24336 113 7091 23591 24338
+ 1 15536
= 24291 24340
refl 24290
law 24342
subst 24341 771 24022 24125 24343
subst 24293 24334 24294 24339 24344
subst 24293 24294 24289 24333 24345
subst 24292 24290 24289 24346 24343
+ 24287 13
+ 127 379
+ 24349 12893
= 24350 1
+ 1 24022
+ 112 24352
+ 5 24024
+ 127 24354
= 24355 1
+ 112 24022
+ 1 24357
+ 127 24024
+ 5 24359
= 24360 8
+ 127 25
= 24362 23931
spec 17708 5 17709
spec 24363 242 24364
refl 24358
law 24366
subst 24361 24357 24288 24365 24367
spec 17718 24022 17719
subst 24356 24358 24289 24368 24369
+ 242 13
+ 112 24371
+ 379 12893
+ 127 24373
= 24374 128
= 24373 1
+ 1 771
+ 5 17098
= 24378 8
refl 24377
law 24380
subst 24379 771 24022 24125 24381
spec 24315 5 24321
subst 24376 24377 24352 24382 24383
refl 24372
law 24385
subst 24375 24371 24352 24384 24386
+ 24349 1
+ 127 15459
= 24388 24389
+ 771 1
= 24391 17705
all 24392
spec 23 112 1999
spec 24393 242 24394
spec 24390 13 24395
subst 24351 24372 24353 24387 24396
subst 24351 24353 24289 24370 24397
+ 24287 8
+ 24349 18
= 24400 24388
refl 24399
law 24402
subst 24401 8 13 17509 24403
+ 1 18
= 24282 24405
refl 24279
law 24407
subst 24406 1362 24287 24309 24408
subst 24286 24399 24348 24404 24409
subst 24286 24348 24289 24398 24410
subst 24286 24289 24290 24347 24411
subst 24285 113 17 24013 24412
subst 24283 771 127 24003 24413
mp 24280 24281 24414
intro 24415
mp 24278 1999 24416
intro 24417
gen 24418
mp 116 1999 24419
intro 24420
dne 24421
mp 24273 1999 24422
intro 24423
gen 24424
mp 131 1999 24425
intro 24426
dne 24427
intro 24428
intro 24429
gen 24430
gen 24431
gen 24432
gen 24433
mp 145 24269 24434
intro 24435
= 17716 17
spec 21615 8 1999
+ 242 18
= 24439 1
= 24439 13
= 1 2786
subst 24442 15536 112 1999 15543
subst 6288 112 15536 24443 7139
+ 1 23945
+ 2786 5
= 1 24446
= 24446 1
+ 15730 5
= 24449 1
+ 5 6060
spec 32 127 17567
+ 17 771
= 24453 25
spec 17476 1 17477
refl 17717
law 24456
subst 24454 128 6060 24455 24457
+ 15730 1
+ 17 15448
= 24459 24460
spec 17208 127 17209
spec 24461 1 24462
subst 24450 17717 24451 24458 24463
subst 24450 24451 24445 24452 24464
= 24446 13
spec 17476 5 17477
refl 18012
law 24468
subst 24466 15536 23945 24467 24469
subst 24448 23954 24445 24465 24470
subst 24447 18012 24445 24471 24469
+ 127 13
+ 242 12893
= 24474 1
+ 5 2786
= 24476 8
refl 24340
law 24478
subst 24477 15536 23945 24467 24479
all 24315
spec 34 127 1999
spec 24481 1 24482
spec 17707 5 24483
subst 24475 24340 24445 24480 24484
= 24439 15448
refl 17716
law 24487
subst 24486 8 13 17509 24488
subst 24440 24473 24445 24485 24489
subst 24440 24445 18012 24472 24490
subst 24441 15536 112 24444 24491
subst 24440 113 17 24013 24492
mp 24437 24438 24493
intro 24494
mp 21617 1999 24495
intro 24496
gen 24497
mp 116 1999 24498
intro 24499
dne 24500
mp 16764 1999 24501
intro 24502
gen 24503
mp 116 1999 24504
intro 24505
dne 24506
intro 24507
intro 24508
gen 24509
gen 24510
gen 24511
mp 126 24436 24512
intro 24513
= 2061 1
spec 106 0 1999
= 2073 1
subst 24517 5 1 1999 5993
mp 24515 24516 24518
intro 24519
intro 24520
gen 24521
gen 24522
mp 111 24514 24523
intro 24524
= 19850 193
spec 100 51 1999
= 1 6
subst 24528 193 216 19868 23742
subst 19854 216 193 24529 19852
mp 24526 24527 24530
intro 24531
gen 24532
mp 103 24525 24533
intro 24534
spec 95 1 1999
spec 3 1 1999
mp 3 24536 24537
intro 24538
gen 24539
mp 98 24535 24540
intro 24541
= 7118 1
spec 90 0 1999
mp 24543 24544 19858
intro 24545
gen 24546
mp 93 24542 24547
intro 24548
* 69 193
* 5 193
* 17 24551
= 24550 24552
imp 84 24553
all 24554
* 59 0
* 1 0
* 5 24557
= 24556 24558
ind 84
* 69 0
= 24561 1
= 2075 70
= 1 2063
mul0 1
law 24565
refl 24557
law 24567
subst 24564 24557 0 24566 24568
refl 2063
law 24570
subst 24563 0 24557 24569 24571
= 1 2075
subst 24573 2063 0 5996 24571
subst 5938 2063 24558 24572 24574
mul0 59
law 24576
subst 24562 0 24558 24575 24577
mp 24559 24560 24578
* 664 6
= 24580 1
+ 82 69
* 664 5
+ 24583 664
= 24584 1
+ 83 69
+ 20531 664
= 24587 1
+ 59 5
* 17 24589
+ 69 17
* 112 24591
= 24592 608
* 17 6
= 1 24594
mulS 5 1
law 24596
refl 24551
law 24598
subst 24595 24551 24589 24597 24599
refl 24590
law 24601
subst 24593 24589 24551 24600 24602
= 1 24592
* 112 1897
+ 20531 608
= 24605 24606
spec 18144 59 18145
spec 24607 5 24608
subst 24604 24590 24586 24609 24602
subst 24588 24590 24552 24603 24610
= 24584 19623
refl 24582
law 24613
subst 24612 82 83 1999 24614
subst 24585 24586 24552 24611 24615
mulS 69 1
law 24617
subst 24581 24582 24552 24616 24618
intro 24619
gen 24620
mp 24555 24579 24621
gen 24622
gen 24623
mp 87 24549 24624
intro 24625
* 1 18
* 5 1343
= 24628 1
+ 12940 12901
= 24630 1
+ 70 64
+ 148 12901
= 24633 6489
spec 66 1 1999
spec 65 5 24635
refl 24632
law 24637
subst 24634 64 59 24636 24638
+ 1 12901
= 24630 24640
spec 65 17 24635
refl 12939
law 24643
subst 24641 12888 70 24642 24644
subst 24631 24632 77 24639 24645
* 5 113
+ 12940 59
= 24647 24648
spec 73 17 17351
spec 24649 5 24650
subst 24629 12939 77 24646 24651
* 1343 1
* 1 1343
= 24653 24654
spec 66 18 1999
spec 24655 1 24656
subst 12892 24627 77 24652 24657
gen 24658
gen 24659
gen 24660
mp 81 24626 24661
intro 24662
* 17 23766
* 17 193
+ 69 24665
= 24664 24666
imp 72 24667
all 24668
* 5 7118
+ 59 2063
= 24670 24671
ind 72
* 17 2061
= 24674 1
= 69 1
+ 59 0
+ 69 0
= 24678 1897
refl 24677
law 24680
subst 24679 0 2063 24574 24681
= 1 24678
add0 59
law 24684
subst 24683 24677 59 24685 24681
subst 24676 24677 24671 24682 24686
= 24674 70
refl 24670
law 24689
subst 24688 7118 1 19858 24690
subst 24675 59 24671 24687 24691
mp 24672 24673 24692
* 112 23780
= 24694 1
* 17 9
s 18
* 112 24697
= 24698 1
+ 68 17
* 112 18
+ 24701 112
= 24702 1
+ 71 17
+ 664 148
+ 24705 112
= 24706 1
+ 70 17
+ 69 24708
+ 148 112
+ 664 24710
= 24711 6310
* 112 6
= 1 24713
mulS 17 1
law 24715
refl 24665
law 24717
subst 24714 24665 24708 24716 24718
refl 24709
law 24720
subst 24712 24708 24665 24719 24721
+ 24705 1
+ 664 6489
= 24723 24724
+ 1085 5
+ 24726 1
+ 1085 8
= 24727 24728
all 24729
spec 23 69 1999
spec 24730 70 24731
spec 24725 17 24732
subst 24707 24709 24666 24722 24733
= 24702 7091
refl 24700
law 24736
subst 24735 68 71 1999 24737
subst 24703 24704 24666 24734 24738
mulS 17 8
law 24740
subst 24699 24700 24666 24739 24741
= 24694 608
addS 5 1
law 24744
refl 24664
law 24746
subst 24743 23766 9 24745 24747
subst 24695 24696 24666 24742 24748
intro 24749
gen 24750
mp 24669 24693 24751
gen 24752
gen 24753
mp 75 24663 24754
intro 24755
= 24551 22189
imp 65 24757
all 24758
= 24557 48
ind 65
= 2063 1
* 0 5
= 1 24763
refl 48
law 24765
subst 24764 48 0 13136 24766
subst 24762 0 48 24767 24566
mp 24760 24761 24768
= 24594 1
= 24591 1
+ 64 5
* 6 17
= 1 24773
spec 62 1 1999
spec 61 5 24775
refl 22189
law 24777
subst 24774 22189 24772 24776 24778
= 24591 42
refl 24589
law 24781
subst 24780 59 64 1999 24782
subst 24771 24772 22189 24779 24783
subst 24770 24589 22189 24784 24597
intro 24785
gen 24786
mp 24759 24769 24787
gen 24788
mp 67 24756 24789
intro 24790
* 6 193
+ 24551 193
= 24792 24793
imp 61 24794
all 24795
+ 24557 0
= 22324 24797
ind 61
= 22328 1
+ 2063 0
= 1 24801
add0 24557
law 24803
refl 24797
law 24805
subst 24802 24797 24557 24804 24806
subst 5938 24557 24797 24807 24569
subst 24800 0 24797 24808 22332
mp 24798 24799 24809
* 168 6
= 24811 1
+ 20078 168
= 24813 1
+ 60 6
+ 69 5
+ 24816 168
= 24817 1
+ 60 5
s 24819
+ 24816 17
s 24821
= 24822 1
+ 24589 1
s 24824
+ 24591 5
s 24826
= 24827 1
+ 24589 193
+ 24591 6
= 24830 23768
refl 24829
law 24832
subst 24831 24589 24551 24600 24833
= 1 24830
addS 24589 1
law 24836
subst 24835 24829 24825 24837 24833
subst 24828 24829 24793 24834 24838
= 24822 193
+ 24816 1
+ 1897 5
= 24841 24842
+ 754 1
+ 6310 5
= 24844 24845
all 24846
spec 29 59 1999
spec 24847 1 24848
spec 24843 5 24849
refl 24820
law 24851
subst 24840 24819 24824 24850 24852
subst 24823 24825 24793 24839 24853
addS 60 5
law 24855
subst 24818 24820 24793 24854 24856
= 24813 23772
subst 24858 58 60 1999 22452
subst 24814 24815 24793 24857 24859
mulS 6 1
law 24861
subst 24812 22450 24793 24860 24862
intro 24863
gen 24864
mp 24796 24810 24865
gen 24866
mp 63 24791 24867
intro 24868
* 51 193
= 24870 193
imp 56 24871
all 24872
* 51 0
= 24874 0
ind 56
mul0 51
law 24877
mp 24875 24876 24878
* 51 6
= 24880 1
+ 55 51
+ 360 51
= 24883 1
+ 55 0
s 24885
+ 360 0
s 24887
= 24888 1
s 55
= 361 193
refl 24890
law 24892
subst 24891 55 1 1999 24893
= 24888 193
add0 55
law 24896
refl 24886
law 24898
subst 24895 24885 55 24897 24899
subst 24889 24890 193 24894 24900
addS 55 0
law 24902
subst 24884 24886 193 24901 24903
mulS 51 1
law 24905
subst 24881 24882 193 24904 24906
intro 24907
gen 24908
mp 24873 24879 24909
mp 57 24869 24910
intro 24911
= 1949 1
+ 24557 1
+ 2063 5
= 24915 1
= 24915 13
refl 24914
law 24918
subst 24917 24557 0 24566 24919
subst 24916 2 1 24537 24920
mulS 1 0
law 24922
subst 24913 24914 1 24921 24923
gen 24924
mp 54 24912 24925
intro 24926
* 0 193
= 24928 0
imp 49 24929
all 24930
* 0 0
= 24932 0
ind 49
mul0 0
law 24935
mp 24933 24934 24936
* 0 6
= 24938 1
+ 48 0
+ 24763 0
= 24941 1
add0 48
law 24943
subst 24942 48 0 1999 24944
mulS 0 1
law 24946
subst 24939 24940 0 24945 24947
intro 24948
gen 24949
mp 24931 24937 24950
mp 50 24927 24951
intro 24952
= 113 25
imp 24954 22949
= 128 8
= 127 5
imp 24956 24957
all 24958
spec 40 17 1999
spec 24959 5 24960
spec 24955 1 24961
= 23828 1
spec 14 5 19851
subst 24963 13 8 24964 1999
subst 7447 42 8 24965 23864
mp 36 24962 24966
intro 24967
gen 24968
gen 24969
gen 24970
mp 47 24953 24971
intro 24972
+ 17 193
= 24974 23766
imp 24975 37
imp 38 24976
all 24977
= 2061 7118
imp 24979 104
ind 38
subst 24517 7118 1 19858 1999
subst 1753 2061 1 24982 23785
intro 24983
mp 24980 24981 24984
= 23823 9
inj 25 8
law 24987
+ 112 6
= 24989 1
subst 24990 23766 9 24745 1999
= 1 24989
addS 17 1
law 24993
refl 24974
law 24995
subst 24992 24974 23823 24994 24996
subst 23826 24974 9 24991 24997
mp 24986 24988 24998
mp 36 1999 24999
intro 25000
intro 25001
gen 25002
mp 24978 24985 25003
gen 25004
gen 25005
mp 41 24973 25006
intro 25007
+ 112 18
= 25009 1
+ 1343 5
= 25011 1
+ 12893 1
+ 6058 1
= 25014 17990
spec 17208 17 17209
spec 25015 1 25016
= 25011 13
refl 19
law 25019
subst 25018 18 12893 12933 25020
subst 25012 25013 31 25017 25021
= 1 25011
+ 1343 1
= 25024 17989
spec 18014 5 18015
spec 25025 1 25026
subst 25023 19 20 25027 25020
subst 25010 19 31 25022 25028
gen 25029
gen 25030
gen 25031
mp 35 25008 25032
intro 25033
+ 17 13
+ 135 17
= 1 25036
spec 18014 1 18015
spec 17207 5 25038
refl 26
law 25040
subst 25037 26 25035 25039 25041
= 25009 113
refl 20
law 25044
subst 25043 8 13 17509 25045
subst 25010 25035 26 25042 25046
subst 25012 20 26 25047 25027
gen 25048
gen 25049
gen 25050
mp 30 25034 25051
intro 25052
+ 18 193
+ 17 23766
= 25054 25055
imp 21 25056
all 25057
+ 8 0
+ 5 7118
= 25059 25060
ind 21
+ 18 0
= 25063 1
= 18 25
= 1 2061
refl 7118
law 25067
subst 25066 7118 1 19858 25068
refl 8
law 25070
subst 25065 1 7118 25069 25071
add0 8
law 25073
subst 25064 8 25060 25072 25074
mp 25061 25062 25075
+ 1343 6
= 25077 1
s 19
s 25011
= 25080 1
s 20
s 25009
= 25083 1
+ 17 9
+ 112 24697
= 25086 113
= 1 23780
subst 25088 23766 9 24745 23796
refl 25085
law 25090
subst 25087 9 23766 25089 25091
= 1 25086
addS 17 8
law 25094
subst 25093 25085 25082 25095 25091
subst 25084 25085 25055 25092 25096
= 25080 193
refl 25079
law 25099
subst 25098 19 20 1999 25100
subst 25081 25082 25055 25097 25101
addS 18 1
law 25103
subst 25078 25079 25055 25102 25104
intro 25105
gen 25106
mp 25058 25076 25107
gen 25108
gen 25109
mp 24 25053 25110
intro 25111
= 23766 19797
imp 14 25113
all 25114
= 7118 2
ind 14
= 1 6009
refl 2
law 25119
subst 25118 2 1 24537 25120
subst 24515 1 2 25121 19858
mp 25116 25117 25122
= 24697 1
s 13
= 1 19800
spec 11 1 1999
spec 10 5 25127
subst 25126 19797 25125 25128 19870
= 24697 193
refl 9
law 25131
subst 25130 8 13 1999 25132
subst 25124 25125 19797 25129 25133
subst 23781 9 19797 25134 24745
intro 25135
gen 25136
mp 25115 25123 25137
gen 25138
mp 16 25112 25139
intro 25140
+ 6 193
s 23766
= 25142 25143
imp 10 25144
all 25145
+ 193 0
= 25147 19855
ind 10
+ 6 0
= 25150 1
subst 23720 1 7118 25069 23742
add0 193
law 25153
subst 25151 193 19855 25152 25154
mp 25148 25149 25155
+ 168 6
= 25157 1
s 7
s 19803
= 25160 1
s 9
s 24697
= 25163 193
refl 25162
law 25165
subst 25164 9 23766 25089 25166
= 25160 193
refl 25159
law 25169
subst 25168 7 9 1999 25170
subst 25161 25162 25143 25167 25171
addS 6 1
law 25173
subst 25158 25159 25143 25172 25174
intro 25175
gen 25176
mp 25146 25156 25177
gen 25178
mp 12 25141 25179
intro 25180
+ 0 193
= 25182 193
imp 3 25183
all 25184
= 6028 0
ind 3
mp 25186 25187 6030
+ 0 6
= 25189 1
s 2
s 6009
= 25192 193
refl 25191
law 25194
subst 25193 2 1 1999 25195
addS 0 1
law 25197
subst 25190 25191 193 25196 25198
intro 25199
gen 25200
mp 25185 25188 25201
mp 4 25181 25202"
run_cmd FermatRatEquivPA.PeanisMeta.Checked.install ``target ``certificate `FermatRatEquivReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FermatRatEquivPA.Peanis.Derives .pa [] target :=
  (FermatRatEquivPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FermatRatEquivPA.Peanis.Env) : FermatRatEquivPA.Peanis.Holds ρ target :=
  FermatRatEquivPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ FermatRatEquivPA.Peanis.Derives .pa [] .bot := FermatRatEquivPA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((n5 = 0) → False) → (((n6 = 0) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n1)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n7) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n2)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n8) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n9) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n4)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n10) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n5)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n11) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n6)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n0)) → ((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ n13) + n20) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n20 : Nat, (((((Nat.succ (Nat.succ 0)) * n20) + n13) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n14 + n15) = n7) → (((((n14 * n15) = 0) → (((n13 = 0) → (n15 = 0)) → False)) → False) → False)) → False) → (((((n16 + n17) = n8) → (((((n16 * n17) = 0) → (((n13 = 0) → (n17 = 0)) → False)) → False) → False)) → False) → (((((n18 + n19) = n9) → (((((n18 * n19) = 0) → (((n13 = 0) → (n19 = 0)) → False)) → False) → False)) → False) → (((((n14 * (n11 * n12)) + (n16 * (n10 * n12))) + (n19 * (n10 * n11))) = (((n15 * (n11 * n12)) + (n17 * (n10 * n12))) + (n18 * (n10 * n11)))) → False))))))))))))))))))))))))))))))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((n5 = 0) → False) → (((n6 = 0) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n1)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n7) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n2)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n8) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n9) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n4)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n10) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n5)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n11) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n0) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n6)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n0)) → ((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ n13) + n20) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n20 : Nat, (((((Nat.succ (Nat.succ 0)) * n20) + n13) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n14 + n15) = n7) → (((((n14 * n15) = 0) → (((n13 = 0) → (n15 = 0)) → False)) → False) → False)) → False) → (((((n16 + n17) = n8) → (((((n16 * n17) = 0) → (((n13 = 0) → (n17 = 0)) → False)) → False) → False)) → False) → (((((n18 + n19) = n9) → (((((n18 * n19) = 0) → (((n13 = 0) → (n19 = 0)) → False)) → False) → False)) → False) → (((((n14 * (n11 * n12)) + (n16 * (n10 * n12))) + (n19 * (n10 * n11))) = (((n15 * (n11 * n12)) + (n17 * (n10 * n12))) + (n18 * (n10 * n11)))) → False)))))))))))))))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = n6) → False)))))))))))))) → False)) → False)) :=
  FermatRatEquivPA.Peanis.export_negative verified FermatRatEquivPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((n5 = 0) → False) → (((n6 = 0) → False) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n1)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n1))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n7) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n7)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n2)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n2))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n8) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n8)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n9) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n9)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n4)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n4))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n10) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n10)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n5)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n5))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n11) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n11)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n6)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n6))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n12)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n0)) ∧ ((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ (Nat.succ 0)))) → ((∃ n20 : Nat, (((Nat.succ n13) + n20) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n20 : Nat, ((((Nat.succ (Nat.succ 0)) * n20) + n13) = n0))))) → ((((n14 + n15) = n7) ∧ (((n14 * n15) = 0) ∧ ((n13 = 0) → (n15 = 0)))) → ((((n16 + n17) = n8) ∧ (((n16 * n17) = 0) ∧ ((n13 = 0) → (n17 = 0)))) → ((((n18 + n19) = n9) ∧ (((n18 * n19) = 0) ∧ ((n13 = 0) → (n19 = 0)))) → (((((n14 * (n11 * n12)) + (n16 * (n10 * n12))) + (n19 * (n10 * n11))) = (((n15 * (n11 * n12)) + (n17 * (n10 * n12))) + (n18 * (n10 * n11)))) → False))))))))))))))))))))))))))))))))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → (((n4 = 0) → False) → (((n5 = 0) → False) → (((n6 = 0) → False) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n1)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n1))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n7) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n7)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n2)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n2))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n8) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n8)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n9) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n9)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n4)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n4))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n10) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n10)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n5)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n5))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n11) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n11)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n0)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n6)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n6))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n0) * n21))) + n12)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n0)) ∧ ((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ (Nat.succ 0)))) → ((∃ n20 : Nat, (((Nat.succ n13) + n20) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n20 : Nat, ((((Nat.succ (Nat.succ 0)) * n20) + n13) = n0))))) → ((((n14 + n15) = n7) ∧ (((n14 * n15) = 0) ∧ ((n13 = 0) → (n15 = 0)))) → ((((n16 + n17) = n8) ∧ (((n16 * n17) = 0) ∧ ((n13 = 0) → (n17 = 0)))) → ((((n18 + n19) = n9) ∧ (((n18 * n19) = 0) ∧ ((n13 = 0) → (n19 = 0)))) → (((((n14 * (n11 * n12)) + (n16 * (n10 * n12))) + (n19 * (n10 * n11))) = (((n15 * (n11 * n12)) + (n17 * (n10 * n12))) + (n18 * (n10 * n11)))) → False)))))))))))))))))))))))))))))))))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n4 + n5) = n6) → False)))))))))))))))) :=
  FermatRatEquivPA.Peanis.export_correct verified FermatRatEquivPA.Peanis.emptyEnv em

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
end FermatRatEquivReplay
