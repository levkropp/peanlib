-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Fermat42AuxReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Fermat42AuxPA.Peanis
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

end Fermat42AuxPA.Peanis



namespace Fermat42AuxPA.Peanis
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

end Fermat42AuxPA.Peanis



namespace Fermat42AuxPA.Peanis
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

end Fermat42AuxPA.Peanis



namespace Fermat42AuxPA.Peanis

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

end Fermat42AuxPA.Peanis



namespace Fermat42AuxPA.Peanis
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

end Fermat42AuxPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Fermat42AuxPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Fermat42AuxPA.Peanis.Term.var
  | "z" => some ``Fermat42AuxPA.Peanis.Term.zero
  | "s" => some ``Fermat42AuxPA.Peanis.Term.succ
  | "+" => some ``Fermat42AuxPA.Peanis.Term.add
  | "*" => some ``Fermat42AuxPA.Peanis.Term.mul
  | "bot" => some ``Fermat42AuxPA.Peanis.Form.bot
  | "=" => some ``Fermat42AuxPA.Peanis.Form.eq
  | "in" => some ``Fermat42AuxPA.Peanis.Form.mem
  | "imp" => some ``Fermat42AuxPA.Peanis.Form.imp
  | "all" => some ``Fermat42AuxPA.Peanis.Form.allN
  | "allS" => some ``Fermat42AuxPA.Peanis.Form.allS
  | "refl" => some ``Fermat42AuxPA.Peanis.Law.refl
  | "inj" => some ``Fermat42AuxPA.Peanis.Law.injective
  | "nz" => some ``Fermat42AuxPA.Peanis.Law.nonzero
  | "add0" => some ``Fermat42AuxPA.Peanis.Law.addZero
  | "addS" => some ``Fermat42AuxPA.Peanis.Law.addSucc
  | "mul0" => some ``Fermat42AuxPA.Peanis.Law.mulZero
  | "mulS" => some ``Fermat42AuxPA.Peanis.Law.mulSucc
  | "?" => some ``Fermat42AuxPA.Peanis.Proof.hole
  | "hyp" => some ``Fermat42AuxPA.Peanis.Proof.hyp
  | "law" => some ``Fermat42AuxPA.Peanis.Proof.law
  | "intro" => some ``Fermat42AuxPA.Peanis.Proof.intro
  | "mp" => some ``Fermat42AuxPA.Peanis.Proof.app
  | "dne" => some ``Fermat42AuxPA.Peanis.Proof.dne
  | "gen" => some ``Fermat42AuxPA.Peanis.Proof.genN
  | "genS" => some ``Fermat42AuxPA.Peanis.Proof.genS
  | "spec" => some ``Fermat42AuxPA.Peanis.Proof.specN
  | "specS" => some ``Fermat42AuxPA.Peanis.Proof.specS
  | "subst" => some ``Fermat42AuxPA.Peanis.Proof.subst
  | "ind" => some ``Fermat42AuxPA.Peanis.Proof.ind
  | "comp" => some ``Fermat42AuxPA.Peanis.Proof.comp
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

elab "fermat42_aux_pa_table% " table:str : term => readTable constructorName table.getString

end Fermat42AuxPA.Peanis.Export



namespace Fermat42AuxPA.PeanisMeta.Direct
open Fermat42AuxPA.Peanis Lean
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
  | term (t : Fermat42AuxPA.Peanis.Term)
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

def termM : Fermat42AuxPA.Peanis.Term → M Expr
  | .var n => do aM ``Fermat42AuxPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``Fermat42AuxPA.Peanis.Term.zero
  | .succ x => do aM ``Fermat42AuxPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``Fermat42AuxPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``Fermat42AuxPA.Peanis.Term.mul #[← termM x,← termM y]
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

end Fermat42AuxPA.PeanisMeta.Direct

open Fermat42AuxPA.Peanis Lean
namespace Fermat42AuxPA.PeanisMeta.Checked
open Fermat42AuxPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (Fermat42AuxPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : Fermat42AuxPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : Fermat42AuxPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end Fermat42AuxPA.PeanisMeta.Checked

namespace Fermat42AuxPA.PeanisMeta.Checked
open Fermat42AuxPA.Peanis Lean Direct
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
end Fermat42AuxPA.PeanisMeta.Checked



namespace Fermat42AuxReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Fermat42AuxPA.Peanis.Form :=
  fermat42_aux_pa_table% "v n2
z
= 0 1
bot
imp 2 3
v n1
= 5 1
imp 6 3
* 0 0
* 8 8
* 5 5
* 10 10
+ 9 11
v n0
* 13 13
= 12 14
imp 15 3
imp 7 16
imp 17 3
imp 18 3
imp 4 19
imp 20 3
+ 11 9
= 22 14
imp 23 3
imp 4 24
imp 25 3
imp 26 3
imp 7 27
imp 28 3
imp 21 29
imp 29 21
imp 31 3
imp 30 32
imp 33 3
all 34
all 35
all 36
= 13 1
imp 38 3
v n3
= 40 1
imp 41 3
* 40 40
* 43 43
+ 44 9
= 45 10
imp 46 3
imp 4 47
imp 48 3
imp 49 3
imp 42 50
imp 51 3
* 13 40
= 53 1
imp 54 3
* 13 0
= 56 1
imp 57 3
* 53 53
* 59 59
* 56 56
* 61 61
+ 60 62
* 14 5
* 64 64
= 63 65
imp 66 3
imp 58 67
imp 68 3
imp 69 3
imp 55 70
imp 71 3
imp 52 72
imp 72 52
imp 74 3
imp 73 75
imp 76 3
imp 39 77
all 78
all 79
all 80
all 81
imp 21 39
all 83
all 84
all 85
v n4
+ 87 13
= 88 5
imp 89 3
all 90
imp 91 3
imp 21 92
all 93
all 94
all 95
imp 96 3
imp 21 97
imp 98 3
imp 99 3
all 100
imp 101 3
imp 102 3
all 103
imp 104 3
imp 105 3
all 106
imp 107 3
imp 21 108
all 109
all 110
all 111
* 5 13
= 113 87
imp 114 3
all 115
imp 116 3
= 113 40
imp 118 3
all 119
imp 120 3
s 1
= 13 122
imp 121 123
imp 117 124
all 125
imp 99 126
all 127
all 128
all 129
imp 29 97
imp 131 3
imp 99 132
all 133
all 134
all 135
s 122
* 137 13
+ 138 122
= 40 139
imp 140 3
all 141
imp 142 3
imp 143 3
imp 99 144
imp 145 3
imp 146 3
all 147
imp 148 3
imp 149 3
all 150
imp 151 3
imp 152 3
all 153
imp 154 3
imp 21 155
all 156
all 157
all 158
+ 122 13
= 160 5
imp 161 3
all 162
imp 163 3
imp 164 3
imp 143 165
imp 166 3
imp 167 3
imp 99 168
imp 169 3
imp 170 3
all 171
imp 172 3
imp 173 3
all 174
imp 175 3
imp 176 3
all 177
imp 178 3
imp 21 179
all 180
all 181
all 182
imp 99 166
all 184
all 185
all 186
imp 4 17
all 188
all 189
all 190
imp 191 3
imp 187 192
imp 193 3
imp 194 3
imp 183 195
imp 196 3
imp 197 3
imp 159 198
imp 199 3
imp 200 3
imp 136 201
imp 202 3
imp 203 3
imp 130 204
imp 205 3
imp 206 3
imp 112 207
imp 208 3
imp 209 3
imp 86 210
imp 211 3
imp 212 3
imp 82 213
imp 214 3
imp 215 3
imp 37 216
imp 217 3"
noncomputable def certificate : Fermat42AuxPA.Peanis.Proof :=
  fermat42_aux_pa_table% "z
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
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
* 17 17
* 5 5
+ 246 247
* 1 1
= 248 249
+ 247 246
= 251 249
imp 250 252
all 253
all 254
all 255
= 17 0
imp 257 89
= 5 0
imp 259 89
* 246 246
* 247 247
+ 261 262
= 263 249
imp 264 89
imp 260 265
imp 266 89
imp 267 89
imp 258 268
imp 269 89
+ 262 261
= 271 249
imp 272 89
imp 258 273
imp 274 89
imp 275 89
imp 260 276
imp 277 89
imp 270 278
imp 278 270
imp 280 89
imp 279 281
imp 282 89
all 283
all 284
all 285
imp 188 123
all 287
all 288
+ 51 1
= 290 17
imp 291 89
all 292
imp 293 89
= 290 5
imp 295 89
all 296
imp 297 89
= 290 69
imp 299 89
all 300
imp 301 89
imp 298 302
imp 294 303
all 304
all 305
= 249 0
imp 307 89
imp 207 308
all 309
imp 307 206
all 311
+ 247 249
* 0 0
= 313 314
imp 259 207
imp 316 89
imp 315 317
all 318
all 319
imp 264 207
imp 258 321
all 322
all 323
all 324
s 51
+ 326 1
= 327 5
imp 328 89
all 329
imp 330 89
= 59 17
imp 332 89
all 333
imp 334 89
= 1 51
imp 336 89
= 1 5
imp 337 338
imp 335 339
all 340
imp 341 89
imp 331 342
imp 343 89
imp 344 89
imp 338 89
imp 346 89
imp 337 347
imp 348 89
imp 349 89
imp 335 350
imp 351 89
imp 352 89
all 353
imp 354 89
imp 345 355
imp 331 356
all 357
= 48 5
imp 359 89
all 360
imp 361 89
imp 362 206
all 363
= 70 5
imp 365 89
all 366
imp 367 89
imp 207 260
imp 368 369
all 370
all 371
= 25 69
imp 373 89
all 374
imp 375 89
imp 298 376
all 377
all 378
imp 207 123
imp 368 380
all 381
all 382
= 7 17
imp 384 89
all 385
imp 386 89
imp 387 89
imp 331 388
imp 389 89
imp 390 89
imp 335 391
imp 392 89
imp 393 89
all 394
imp 395 89
imp 345 396
imp 331 397
all 398
* 127 1
= 400 17
imp 401 89
all 402
imp 403 89
= 400 5
imp 405 89
all 406
imp 407 89
imp 368 408
imp 404 409
all 410
all 411
all 412
+ 314 1
= 414 0
imp 415 89
all 416
imp 417 89
* 51 51
= 290 419
imp 420 89
all 421
imp 422 89
imp 423 89
imp 418 424
imp 425 89
imp 215 387
all 427
all 428
imp 201 89
imp 430 219
all 431
all 432
s 247
+ 434 1
* 6 6
= 435 436
imp 437 89
all 438
imp 439 89
all 440
+ 247 1
= 442 247
imp 443 89
all 444
imp 445 89
imp 440 89
imp 446 447
imp 448 89
all 449
= 442 17
imp 451 89
all 452
imp 453 89
= 184 436
imp 455 89
all 456
imp 457 89
imp 458 89
imp 454 459
imp 460 89
s 127
= 442 462
imp 463 89
all 464
imp 465 89
s 462
+ 467 1
= 468 436
imp 469 89
all 470
imp 471 89
imp 472 89
imp 466 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 461 478
all 479
all 480
imp 461 89
all 482
imp 483 89
all 484
= 5 51
imp 486 89
imp 202 345
imp 487 488
imp 368 489
all 490
all 491
= 327 17
imp 493 89
all 494
imp 495 89
imp 201 345
imp 496 497
imp 368 498
all 499
all 500
s 142
+ 502 1
= 503 127
imp 504 89
all 505
imp 506 89
s 161
+ 508 1
= 509 163
imp 510 89
all 511
imp 512 89
imp 123 513
imp 294 514
imp 507 515
all 516
all 517
all 518
all 519
= 7 247
imp 521 89
all 522
imp 523 89
imp 331 524
all 525
imp 461 387
imp 496 527
all 528
all 529
all 527
imp 331 531
all 532
+ 246 1
= 534 127
imp 535 89
all 536
imp 537 89
= 442 127
imp 539 89
all 540
imp 541 89
+ 462 1
= 543 436
imp 544 89
all 545
imp 546 89
imp 547 89
imp 542 548
imp 549 89
imp 550 123
imp 538 551
all 552
all 553
all 554
all 551
imp 335 89
imp 556 557
imp 331 558
all 559
imp 560 89
imp 331 561
imp 562 89
imp 344 563
imp 563 344
imp 565 89
imp 564 566
imp 567 89
all 568
= 59 127
imp 570 89
all 571
imp 572 89
imp 573 89
imp 219 574
imp 331 575
all 576
= 1 17
imp 337 578
imp 573 579
all 580
imp 581 89
imp 496 582
imp 583 89
imp 577 584
imp 458 585
imp 496 586
all 587
all 588
= 327 326
imp 590 89
all 591
imp 592 89
= 59 326
imp 594 89
all 595
imp 596 89
= 1 326
imp 337 598
imp 597 599
all 600
imp 601 89
imp 593 602
imp 603 89
imp 344 557
imp 605 89
imp 606 89
all 607
imp 608 89
imp 337 609
all 610
imp 573 557
imp 344 612
all 613
imp 335 336
imp 573 615
all 616
imp 614 617
all 618
all 619
imp 617 89
imp 612 89
imp 622 89
imp 344 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 621 628
imp 628 621
imp 630 89
imp 629 631
imp 632 89
all 633
all 634
= 400 69
imp 636 89
all 637
imp 638 89
imp 404 639
all 640
all 641
all 642
imp 231 89
all 644
imp 645 89
imp 646 206
all 647
imp 335 335
imp 102 649
all 650
imp 651 89
imp 92 652
imp 653 89
imp 654 89
imp 102 655
imp 656 89
all 657
imp 298 212
all 659
= 290 6
imp 661 89
all 662
imp 663 89
all 664
= 7 462
imp 666 89
all 667
imp 668 89
* 462 1
+ 670 5
= 671 17
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
all 679
imp 680 89
all 681
all 682
= 7 127
imp 684 89
all 685
imp 686 89
+ 69 1
= 688 127
imp 689 89
imp 687 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
imp 298 698
all 699
all 700
= 1 127
imp 257 702
= 290 127
imp 704 89
all 705
imp 706 89
+ 400 5
= 708 142
imp 709 89
all 710
imp 711 89
imp 712 89
imp 687 713
imp 714 89
imp 707 715
imp 716 89
imp 703 717
imp 718 89
imp 692 719
all 720
all 721
all 722
all 723
imp 259 578
+ 70 5
= 726 127
imp 727 89
all 728
imp 729 89
imp 730 89
imp 387 731
imp 732 89
imp 294 733
imp 734 89
imp 725 735
imp 736 89
imp 737 89
all 738
imp 739 89
all 740
all 741
= 59 142
imp 743 89
all 744
imp 745 89
imp 573 335
imp 746 747
all 748
imp 749 89
imp 335 750
imp 751 89
imp 752 89
imp 573 753
imp 754 89
imp 746 335
imp 573 756
all 757
imp 758 89
imp 573 759
imp 760 89
imp 761 89
imp 335 762
imp 763 89
imp 755 764
all 765
all 766
all 767
= 400 18
imp 769 89
all 770
imp 771 89
imp 772 408
imp 404 773
all 774
all 775
all 776
imp 772 404
imp 408 778
all 779
all 780
all 781
+ 17 163
+ 0 400
= 783 784
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 368
all 792
all 793
v n5
* 795 5
+ 142 796
* 795 1
+ 127 798
= 797 799
imp 800 89
all 801
imp 802 89
imp 803 89
all 804
imp 805 89
+ 127 796
+ 17 798
= 807 808
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
= 797 808
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 815 822
imp 806 823
all 824
all 825
all 826
all 827
* 142 5
+ 127 829
* 142 1
+ 17 831
= 830 832
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
+ 17 829
+ 127 831
= 840 841
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 839 848
all 849
all 850
all 851
= 831 127
imp 853 89
all 854
imp 855 89
imp 839 815
imp 856 857
all 858
all 859
all 860
all 861
imp 368 791
all 863
all 864
= 59 795
imp 866 89
all 867
imp 868 89
imp 869 335
imp 746 870
all 871
imp 872 89
imp 746 873
imp 874 89
imp 875 89
imp 573 876
imp 877 89
imp 573 870
all 879
imp 880 89
imp 746 881
imp 882 89
imp 883 89
imp 335 884
imp 885 89
imp 878 886
imp 806 887
all 888
all 889
all 890
all 891
imp 257 259
= 7 142
imp 894 89
all 895
imp 896 89
* 127 17
+ 898 1
= 899 142
imp 900 89
imp 897 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 707 906
imp 907 89
imp 893 908
imp 909 89
imp 692 910
all 911
all 912
all 913
all 914
imp 259 206
imp 294 695
imp 917 89
imp 916 918
imp 919 89
imp 920 89
all 921
imp 922 89
all 923
all 924
s 795
= 503 926
imp 927 89
all 928
imp 929 89
* 502 5
+ 931 127
= 932 795
* 502 1
+ 934 17
= 935 795
imp 936 219
imp 933 937
imp 930 938
all 939
all 940
all 941
all 942
all 943
all 944
= 543 795
imp 946 89
all 947
imp 948 89
* 142 127
+ 950 17
= 951 795
imp 952 89
imp 949 953
imp 954 89
= 7 795
imp 956 89
all 957
imp 958 89
+ 829 1
= 960 795
imp 961 89
imp 959 962
imp 963 89
= 127 5
= 17 1
imp 966 89
imp 965 967
imp 968 89
imp 964 969
imp 955 970
all 971
all 972
all 973
all 974
all 975
all 976
imp 719 692
imp 910 978
imp 707 979
all 980
all 981
all 982
all 983
imp 719 689
imp 910 985
all 986
all 987
all 988
all 989
+ 142 400
= 783 991
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 737 998
all 999
all 1000
all 1001
= 127 0
= 5 17
imp 1003 1004
= 290 142
imp 1006 89
all 1007
imp 1008 89
= 184 142
imp 1010 89
all 1011
imp 1012 89
+ 831 17
= 1014 127
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1013 1019
imp 1020 89
imp 1009 1021
imp 1022 89
imp 1005 1023
imp 1024 89
imp 869 756
all 1026
imp 1027 89
imp 573 1028
imp 1029 89
imp 1030 89
imp 746 1031
imp 1032 89
imp 886 1033
imp 1025 1034
all 1035
all 1036
all 1037
all 1038
= 25 127
imp 1040 89
all 1041
imp 1042 89
imp 755 89
all 1044
imp 1045 89
imp 1043 1046
all 1047
all 1048
all 1049
all 1046
all 1051
* 898 1
= 1053 163
imp 1054 89
all 1055
imp 1056 89
imp 368 1057
all 1058
all 1059
all 1060
imp 1057 368
imp 258 1062
all 1063
all 1064
all 1065
= 400 795
imp 1067 89
all 1068
imp 1069 89
= 400 142
imp 1071 89
all 1072
imp 1073 89
v n6
= 59 1075
imp 1076 89
all 1077
imp 1078 89
imp 869 746
imp 1079 1080
all 1081
imp 1082 89
imp 1074 1083
imp 1084 89
imp 1085 89
imp 1070 1086
imp 1087 89
* 17 795
= 59 1089
imp 1090 89
all 1091
imp 1092 89
* 17 142
= 59 1094
imp 1095 89
all 1096
imp 1097 89
* 17 127
= 59 1099
imp 1100 89
all 1101
imp 1102 89
imp 1098 1103
imp 1093 1104
imp 1088 1105
all 1106
all 1107
all 1108
all 1109
all 1110
imp 119 368
all 1112
all 1113
= 55 17
imp 1115 89
all 1116
imp 1117 89
= 59 51
imp 1119 89
all 1120
imp 1121 89
imp 335 1122
imp 573 1123
all 1124
imp 1125 89
imp 97 1126
imp 1127 89
imp 1128 89
imp 1118 1129
imp 1130 89
imp 617 1131
all 1132
all 1133
imp 573 336
imp 335 1135
all 1136
= 59 898
imp 1138 89
all 1139
imp 1140 89
imp 1141 573
imp 573 1141
imp 1143 89
imp 1142 1144
imp 1145 89
imp 1137 1146
all 1147
all 1148
all 1149
imp 746 336
imp 335 1151
all 1152
imp 1141 335
imp 335 1141
imp 1155 89
imp 1154 1156
imp 1157 89
imp 1153 1158
all 1159
all 1160
all 1161
* 246 1
= 1163 247
imp 1164 89
all 1165
imp 1166 89
imp 1167 368
all 1168
all 1169
imp 408 772
imp 404 1171
all 1172
all 1173
all 1174
imp 368 1167
all 1176
all 1177
imp 344 207
all 1179
imp 344 331
all 1181
imp 746 1135
all 1183
imp 1184 89
imp 897 89
imp 264 1186
imp 1187 89
imp 1188 89
imp 260 1189
imp 1190 89
imp 1191 89
imp 258 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1185 1203
imp 264 1204
imp 260 1205
imp 258 1206
all 1207
all 1208
all 1209
= 7 326
imp 1211 89
all 1212
imp 1213 89
imp 207 336
imp 1214 1215
all 1216
+ 17 142
+ 1218 796
+ 17 127
+ 1220 798
= 1219 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 806
all 1229
all 1230
all 1231
all 1232
imp 806 1228
all 1234
all 1235
all 1236
all 1237
+ 127 17
+ 1239 831
= 830 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 408
imp 408 1247
imp 1249 89
imp 1248 1250
imp 1251 89
all 1252
all 1253
all 1254
+ 1220 1
= 1256 5
imp 1257 89
all 1258
imp 1259 89
imp 201 1260
imp 839 1261
all 1262
all 1263
all 1264
+ 5 127
= 184 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 123
imp 839 1271
all 1272
all 1273
all 1274
= 184 127
imp 1276 89
all 1277
imp 1278 89
imp 687 119
imp 1279 1280
imp 839 1281
all 1282
all 1283
all 1284
= 326 0
= 51 1
imp 1286 1287
= 290 326
imp 1289 89
all 1290
imp 1291 89
* 326 1
+ 1293 51
= 1294 5
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 593 1299
imp 1300 89
imp 1292 1301
imp 1302 89
imp 1288 1303
imp 1304 89
s 326
s 1306
* 1307 5
+ 246 1308
* 1307 1
+ 51 1310
= 1309 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1305 1318
all 1319
= 0 1
imp 1286 1321
+ 1293 0
= 1323 5
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1292 1328
imp 1329 89
imp 1292 1330
imp 1331 89
imp 1322 1332
imp 1333 89
+ 0 1310
= 1309 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1334 1342
all 1343
+ 326 1310
= 1309 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
+ 148 796
+ 1239 798
= 1355 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 806 1363
all 1364
all 1365
all 1366
all 1367
* 1075 5
+ 795 1369
* 1075 1
+ 142 1371
= 1370 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
+ 127 1369
+ 17 1371
= 1380 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
+ 795 127
+ 1389 1369
+ 148 1371
= 1390 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1388 1398
imp 1379 1399
all 1400
all 1401
all 1402
all 1403
all 1404
* 142 142
* 127 127
+ 1406 1407
= 1408 246
imp 869 336
imp 1079 1410
all 1411
= 5 142
imp 1286 1413
= 184 326
imp 1415 89
all 1416
imp 1417 89
+ 1293 17
= 1419 795
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1418 1424
imp 1425 89
imp 1292 1426
imp 1427 89
imp 1414 1428
imp 1429 89
imp 1286 702
+ 1293 5
= 1432 142
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1214 1437
imp 1438 89
imp 1292 1439
imp 1440 89
imp 1431 1441
imp 1442 89
imp 259 337
imp 1444 89
imp 1445 89
imp 486 207
imp 1447 89
imp 1446 1448
imp 1443 1449
imp 1430 1450
imp 1412 1451
imp 1409 1452
all 1453
all 1454
all 1455
all 1456
all 1457
= 59 1407
imp 1459 89
all 1460
imp 1461 89
= 59 246
imp 1463 89
all 1464
imp 1465 89
imp 1466 336
imp 1462 1467
all 1468
imp 617 1469
all 1470
all 1471
+ 161 796
+ 898 798
= 1473 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 806 1481
all 1482
all 1483
all 1484
all 1485
+ 1094 796
+ 1099 798
= 1487 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 806 1495
all 1496
all 1497
all 1498
all 1499
* 795 127
+ 1501 1369
+ 161 1371
= 1502 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1388 1510
imp 1379 1511
all 1512
all 1513
all 1514
all 1515
all 1516
imp 1286 338
= 1432 17
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1214 1523
imp 1524 89
imp 1292 1525
imp 1526 89
imp 1518 1527
imp 1528 89
* 326 5
+ 1407 1530
+ 17 1293
= 1531 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1529 1539
all 1540
all 1541
= 1 247
imp 1286 1543
= 1432 246
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1214 1549
imp 1550 89
imp 1292 1551
imp 1552 89
imp 1544 1553
imp 1554 89
imp 1529 1555
all 1556
all 1557
+ 1407 246
= 1559 247
= 0 127
imp 1286 1561
= 1323 142
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1292 1567
imp 1568 89
imp 1292 1569
imp 1570 89
imp 1562 1571
imp 1572 89
= 51 17
imp 1286 1574
= 1294 127
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 593 1580
imp 1581 89
imp 1292 1582
imp 1583 89
imp 1575 1584
imp 1585 89
imp 1529 336
imp 1586 1587
imp 1573 1588
imp 1560 1589
all 1590
all 1591
all 1592
all 1593
imp 1184 617
imp 250 1595
all 1596
all 1597
all 1598
s 148
+ 1600 1
= 1601 150
imp 1602 89
all 1603
imp 1604 89
imp 123 1605
imp 507 1606
all 1607
all 1608
all 1609
all 1610
imp 746 615
all 1612
imp 617 1613
imp 404 1614
all 1615
all 1616
all 1617
= 69 249
= 142 247
= 127 249
imp 1621 89
imp 1620 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1619 1630
imp 1184 1631
all 1632
all 1633
all 1634
* 183 183
= 543 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 538 1641
imp 1642 89
imp 550 119
imp 1643 1644
all 1645
all 1646
all 1647
= 0 17
imp 1286 1649
= 1323 127
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1292 1655
imp 1656 89
imp 1292 1657
imp 1658 89
imp 1650 1659
imp 1660 89
= 51 5
imp 1286 1662
= 1294 17
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 593 1668
imp 1669 89
imp 1292 1670
imp 1671 89
imp 1663 1672
imp 1673 89
* 326 59
= 142 1675
+ 127 249
= 1677 247
= 17 313
imp 1679 621
imp 1680 89
imp 1681 89
imp 1678 1682
imp 1683 89
imp 1684 89
imp 1676 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1674 1693
imp 1661 1694
imp 1184 1695
imp 250 1696
all 1697
all 1698
all 1699
imp 1137 1184
imp 250 1701
all 1702
all 1703
all 1704
imp 1141 336
imp 746 1706
all 1707
imp 617 1708
imp 1679 1709
all 1710
all 1711
all 1712
= 0 5
imp 1286 1714
= 1323 17
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1292 1720
imp 1721 89
imp 1292 1722
imp 1723 89
imp 1715 1724
imp 1725 89
imp 1726 1203
imp 1586 1727
imp 1184 1728
imp 264 1729
imp 260 1730
imp 258 1731
all 1732
all 1733
all 1734
imp 1184 1203
imp 264 1736
imp 260 1737
imp 258 1738
all 1739
all 1740
all 1741
imp 264 1203
imp 260 1743
imp 258 1744
all 1745
all 1746
all 1747
* 249 249
+ 262 1749
= 1750 246
imp 1751 89
imp 207 1752
imp 260 1753
all 1754
all 1755
all 1756
imp 258 266
all 1758
all 1759
all 1760
imp 1003 89
* 1407 1407
+ 1763 261
= 1764 247
imp 1765 89
imp 258 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
* 1 127
= 1772 0
imp 1773 89
* 1 17
= 1775 0
imp 1776 89
* 1772 1772
* 1778 1778
* 1775 1775
* 1780 1780
+ 1779 1781
* 249 5
* 1783 1783
= 1782 1784
imp 1785 89
imp 1777 1786
imp 1787 89
imp 1788 89
imp 1774 1789
imp 1790 89
imp 1771 1791
imp 1791 1771
imp 1793 89
imp 1792 1794
imp 1795 89
imp 207 1796
all 1797
all 1798
all 1799
all 1800
imp 270 207
all 1802
all 1803
all 1804
= 143 5
imp 1806 89
all 1807
imp 1808 89
imp 270 1809
all 1810
all 1811
all 1812
imp 1813 89
imp 270 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 270 1825
all 1826
all 1827
all 1828
imp 1816 1184
all 1830
all 1831
all 1832
imp 278 1814
imp 1834 89
imp 1816 1835
all 1836
all 1837
all 1838
= 127 1294
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1816 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 270 1855
all 1856
all 1857
all 1858
imp 298 89
imp 1843 1860
imp 1861 89
imp 1862 89
imp 1816 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 270 1874
all 1875
all 1876
all 1877
imp 1816 1861
all 1879
all 1880
all 1881
imp 1761 89
imp 1882 1883
imp 1884 89
imp 1885 89
imp 1878 1886
imp 1887 89
imp 1888 89
imp 1859 1889
imp 1890 89
imp 1891 89
imp 1839 1892
imp 1893 89
imp 1894 89
imp 1833 1895
imp 1896 89
imp 1897 89
imp 1829 1898
imp 1899 89
imp 1900 89
imp 1805 1901
imp 1902 89
imp 1903 89
imp 1801 1904
imp 1905 89
hyp
mp 286 1907 1907
mp 1801 1907 1907
mp 1805 1907 1907
mp 1829 1907 1907
mp 1833 1907 1907
mp 1839 1907 1907
mp 1859 1907 1907
mp 1878 1907 1907
mp 1882 1907 1907
mp 1761 1916 1907
intro 1917
mp 1885 1915 1918
intro 1919
mp 1888 1914 1920
intro 1921
mp 1891 1913 1922
intro 1923
mp 1894 1912 1924
intro 1925
mp 1897 1911 1926
intro 1927
mp 1900 1910 1928
intro 1929
mp 1903 1909 1930
intro 1931
mp 1906 1908 1932
intro 1933
intro 1934
= 1764 249
imp 1936 89
imp 258 1937
imp 1762 1938
= 142 0
imp 1940 89
* 1406 1406
+ 1942 262
= 1943 249
imp 1944 89
imp 260 1945
imp 1941 1946
all 1947
spec 1760 17 1907
spec 1948 5 1949
spec 1939 1 1950
mp 258 1951 1907
mp 260 1952 1907
mp 264 1953 1907
intro 1954
mp 264 1907 1907
intro 1956
intro 1957
mp 266 1907 1958
intro 1959
dne 1960
mp 264 1955 1961
intro 1962
mp 260 1907 1907
intro 1964
intro 1965
mp 266 1907 1966
intro 1967
dne 1968
mp 260 1963 1969
intro 1970
mp 267 1907 1907
intro 1972
intro 1973
mp 269 1907 1974
intro 1975
dne 1976
mp 267 1971 1977
intro 1978
mp 258 1907 1907
intro 1980
intro 1981
mp 269 1907 1982
intro 1983
dne 1984
mp 258 1979 1985
intro 1986
mp 270 1907 1907
intro 1988
intro 1989
mp 1815 1907 1990
intro 1991
dne 1992
mp 270 1987 1993
intro 1994
intro 1995
intro 1996
gen 1997
gen 1998
gen 1999
mp 1882 1935 2000
intro 2001
mp 270 1987 1907
intro 2003
dne 2004
intro 2005
gen 2006
gen 2007
gen 2008
mp 1878 2002 2009
intro 2010
mp 1859 2011 2009
intro 2012
dne 1995
intro 2014
gen 2015
gen 2016
gen 2017
mp 1839 2013 2018
intro 2019
mp 1833 2020 2018
intro 2021
mp 1829 2022 2009
intro 2023
imp 1936 207
imp 1762 2025
imp 1944 207
imp 1941 2027
all 2028
spec 324 17 1907
spec 2029 5 2030
spec 2026 1 2031
mp 258 2032 1907
mp 264 2033 1907
intro 2034
mp 264 2035 1961
intro 2036
mp 260 2037 1969
intro 2038
mp 267 2039 1977
intro 2040
mp 258 2041 1985
intro 2042
mp 270 2043 1907
intro 2044
gen 2045
gen 2046
gen 2047
mp 1805 2024 2048
intro 2049
+ 1942 1763
= 2051 249
imp 2052 89
imp 1762 2053
imp 1941 2054
= 795 0
imp 2056 89
* 795 795
* 2058 2058
+ 2059 262
= 2060 249
imp 2061 89
imp 260 2062
imp 2057 2063
all 2064
spec 1760 127 1907
spec 2065 17 2066
spec 2055 5 2067
mp 1762 2068 1907
mp 258 2069 1907
mp 1765 2070 1907
intro 2071
mp 1765 1907 1907
intro 2073
intro 2074
mp 1767 1907 2075
intro 2076
dne 2077
mp 1765 2072 2078
intro 2079
mp 1767 1907 1982
intro 2081
dne 2082
mp 258 2080 2083
intro 2084
mp 1768 1907 1907
intro 2086
intro 2087
mp 1770 1907 2088
intro 2089
dne 2090
mp 1768 2085 2091
intro 2092
mp 1762 1907 1907
intro 2094
intro 2095
mp 1770 1907 2096
intro 2097
dne 2098
mp 1762 2093 2099
intro 2100
mp 1771 2101 1907
intro 2102
dne 2103
intro 2104
mp 1792 1907 2105
* 5 142
= 2107 0
imp 2108 89
* 5 127
= 2110 0
imp 2111 89
* 2107 2107
* 2113 2113
* 2110 2110
* 2115 2115
+ 2114 2116
= 2117 249
imp 2118 89
imp 2112 2119
imp 2109 2120
= 1089 0
imp 2122 89
* 1089 1089
* 2124 2124
+ 2125 262
= 2126 249
imp 2127 89
imp 260 2128
imp 2123 2129
all 2130
spec 1760 1772 1907
spec 2131 1775 2132
spec 2121 1783 2133
mp 1774 2134 1907
mp 1777 2135 1907
mp 1785 2136 1907
intro 2137
mp 1785 1907 1907
intro 2139
intro 2140
mp 1787 1907 2141
intro 2142
dne 2143
mp 1785 2138 2144
intro 2145
mp 1777 1907 1907
intro 2147
intro 2148
mp 1787 1907 2149
intro 2150
dne 2151
mp 1777 2146 2152
intro 2153
mp 1788 1907 1907
intro 2155
intro 2156
mp 1790 1907 2157
intro 2158
dne 2159
mp 1788 2154 2160
intro 2161
mp 1774 1907 1907
intro 2163
intro 2164
mp 1790 1907 2165
intro 2166
dne 2167
mp 1774 2162 2168
intro 2169
mp 1791 2170 1907
intro 2171
dne 2172
intro 2173
mp 1793 2106 2174
intro 2175
intro 2176
gen 2177
gen 2178
gen 2179
gen 2180
mp 1801 2050 2181
intro 2182
+ 1763 1749
= 2184 247
imp 2185 89
imp 207 2186
imp 1762 2187
spec 1756 1 1907
spec 1755 17 2189
spec 2188 5 2190
mp 258 2191 1907
mp 260 2192 1907
mp 264 2193 1907
intro 2194
intro 2195
intro 2196
gen 2197
gen 2198
gen 2199
mp 1761 2183 2200
intro 2201
imp 387 1756
all 2203
all 2204
= 7 6
imp 2206 89
all 2207
imp 2208 89
= 7 183
imp 2210 89
all 2211
imp 2212 89
imp 2213 1756
spec 2204 208 1907
spec 2214 1 2215
spec 107 208 1907
mp 2209 2216 2217
gen 2218
intro 2219
all 2214
imp 2204 2221
all 2222
= 7 0
imp 2224 89
all 2225
imp 2226 89
imp 2227 1756
all 2228
ind 2204
spec 196 1 1907
= 184 0
imp 2232 89
all 2233
imp 2234 89
imp 112 201
imp 2235 2236
= 543 17
imp 2238 89
all 2239
imp 2240 89
= 543 5
imp 2242 89
all 2243
imp 2244 89
imp 123 2245
imp 2241 2246
all 2247
spec 140 208 1907
spec 2248 0 2249
spec 2237 1 2250
mp 2227 2251 1907
spec 112 1 1907
mp 112 2252 2253
mp 195 2231 2254
intro 2255
dne 2256
intro 2257
gen 2258
mp 2229 2230 2259
= 7 1075
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 264 2265
imp 2266 89
imp 2267 89
imp 260 2268
imp 2269 89
imp 2270 89
imp 258 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
+ 1763 262
= 2282 249
imp 2283 1203
imp 260 2284
imp 1762 2285
all 2286
spec 1747 5 1907
spec 2287 1 2288
spec 1745 17 2289
mp 260 2290 1907
mp 207 2291 1907
mp 1751 2292 1907
v n7
= 7 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 1756
spec 2299 1 1907
mp 2264 2300 1907
spec 1755 17 2301
spec 2188 5 2302
mp 258 2303 1907
mp 260 2304 1907
mp 264 2305 1907
intro 2306
mp 2264 1907 1907
intro 2308
intro 2309
mp 2266 1907 2310
intro 2311
dne 2312
mp 2264 2307 2313
intro 2314
mp 2266 1907 1958
intro 2316
dne 2317
mp 264 2315 2318
intro 2319
mp 2267 1907 1907
intro 2321
intro 2322
mp 2269 1907 2323
intro 2324
dne 2325
mp 2267 2320 2326
intro 2327
mp 2269 1907 1966
intro 2329
dne 2330
mp 260 2328 2331
intro 2332
mp 2270 1907 1907
intro 2334
intro 2335
mp 2272 1907 2336
intro 2337
dne 2338
mp 2270 2333 2339
intro 2340
mp 2272 1907 1982
intro 2342
dne 2343
mp 258 2341 2344
intro 2345
mp 2273 2346 1907
mp 89 1907 2347
intro 2348
gen 2349
mp 2275 1907 2350
intro 2351
dne 2352
mp 89 1907 2353
intro 2354
gen 2355
mp 2278 1907 2356
intro 2357
dne 2358
mp 89 1907 2359
intro 2360
gen 2361
mp 2281 2293 2362
intro 2363
dne 2364
intro 2365
intro 2366
intro 2367
gen 2368
gen 2369
intro 2370
imp 897 1756
spec 2372 1 1907
imp 136 201
imp 1279 2374
spec 2248 5 2249
spec 2375 17 2376
mp 387 2377 1907
= 184 462
imp 2379 89
all 2380
imp 2381 89
= 543 6
imp 2383 89
all 2384
imp 2385 89
imp 2386 136
spec 288 5 1907
spec 2387 17 2388
mp 2382 2389 1907
mp 1043 2378 2390
mp 687 2373 2391
intro 2392
gen 2393
mp 2204 2371 2394
intro 2395
gen 2396
intro 2397
gen 2398
mp 2223 2260 2399
mp 2205 2220 2400
mp 1757 2202 2401
intro 2402
imp 869 1151
all 2404
imp 2405 89
imp 2406 1203
imp 1936 2407
imp 258 2408
imp 1762 2409
imp 1079 1135
all 2411
imp 2412 89
imp 2413 1203
imp 1944 2414
imp 260 2415
imp 1941 2416
all 2417
spec 1209 17 1907
spec 2418 5 2419
spec 2410 1 2420
mp 258 2421 1907
mp 260 2422 1907
mp 264 2423 1907
mp 1185 2424 1907
mp 1203 1907 2425
intro 2426
imp 2405 1203
imp 1936 2428
imp 258 2429
imp 1762 2430
imp 2412 1203
imp 1944 2432
imp 260 2433
imp 1941 2434
all 2435
spec 1741 17 1907
spec 2436 5 2437
spec 2431 1 2438
mp 258 2439 1907
mp 260 2440 1907
mp 264 2441 1907
mp 1184 2442 1907
mp 1203 1907 2443
intro 2444
mp 1185 2427 2445
intro 2446
dne 2447
intro 2448
intro 2449
intro 2450
gen 2451
gen 2452
gen 2453
mp 1748 2403 2454
intro 2455
imp 1443 89
all 2457
= 1 142
imp 259 2459
= 726 795
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 387 2465
imp 2466 89
imp 294 2467
imp 2468 89
imp 2460 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
spec 741 17 1907
spec 2474 326 2475
imp 959 89
imp 264 2477
imp 2478 89
imp 2479 89
imp 260 2480
imp 2481 89
imp 2482 89
imp 258 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2281 89
= 51 142
imp 1286 2496
= 1294 795
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 593 2502
imp 2503 89
imp 1292 2504
imp 2505 89
imp 2497 2506
imp 2507 89
= 2051 246
+ 2059 1942
= 2510 249
= 59 2294
imp 2512 89
all 2513
imp 2514 89
imp 1079 336
imp 2515 2516
all 2517
= 51 795
imp 1286 2519
= 1294 1075
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 593 2525
imp 2526 89
imp 1292 2527
imp 2528 89
imp 2520 2529
imp 2530 89
= 0 142
imp 1286 2532
= 1323 795
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 1292 2538
imp 2539 89
imp 1292 2540
imp 2541 89
imp 2533 2542
imp 2543 89
imp 2544 1203
imp 2531 2545
imp 2518 2546
imp 2511 2547
imp 1941 2548
imp 2057 2549
= 1075 0
imp 2551 89
* 1075 1075
* 2553 2553
+ 2554 262
= 2555 249
v n8
= 59 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 1135
all 2562
= 51 1075
imp 1286 2564
= 1294 2294
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 593 2570
imp 2571 89
imp 1292 2572
imp 2573 89
imp 2565 2574
imp 2575 89
imp 2576 1727
imp 2563 2577
imp 2556 2578
imp 260 2579
imp 2552 2580
all 2581
spec 1734 142 1907
spec 2582 127 2583
spec 2550 17 2584
mp 1941 2585 1907
mp 1762 2586 1907
mp 2509 2587 1907
mp 1412 2588 1907
mp 2508 2589 1907
mp 1573 2590 1907
intro 2591
imp 1286 2459
= 1432 795
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 1214 2598
imp 2599 89
imp 1292 2600
imp 2601 89
imp 2593 2602
imp 2603 89
subst 2604 1 0 1907 1907
mp 1573 2592 2605
intro 2606
= 1 795
imp 1286 2608
= 1432 1075
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 1214 2614
imp 2615 89
imp 1292 2616
imp 2617 89
imp 2609 2618
imp 2619 89
subst 2620 5 51 1907 1907
mp 2508 2607 2621
intro 2622
mp 206 1907 1907
intro 2624
intro 2625
mp 1447 1907 2626
intro 2627
dne 2628
mp 206 2623 2629
intro 2630
mp 486 1907 1907
intro 2632
intro 2633
mp 1447 1907 2634
intro 2635
dne 2636
mp 486 2631 2637
intro 2638
mp 1448 2639 1907
intro 2640
mp 1446 1907 1907
mp 1448 2641 2642
mp 2495 1907 2643
intro 2644
= 51 127
imp 1286 2646
= 1294 142
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 593 2652
imp 2653 89
imp 1292 2654
imp 2655 89
imp 2647 2656
imp 2657 89
imp 869 2516
all 2659
+ 1763 1942
= 2661 246
+ 1942 2059
= 2663 249
imp 2515 336
imp 1079 2665
all 2666
= 0 795
imp 1286 2668
= 1323 1075
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 1292 2674
imp 2675 89
imp 1292 2676
imp 2677 89
imp 2669 2678
imp 2679 89
imp 2680 1203
imp 2508 2681
imp 2667 2682
imp 2664 2683
imp 2057 2684
imp 1941 2685
imp 2515 1135
all 2687
imp 2531 1727
imp 2688 2689
imp 2061 2690
imp 260 2691
imp 2057 2692
all 2693
spec 1734 127 1907
spec 2694 142 2695
spec 2686 17 2696
mp 1762 2697 1907
mp 1941 2698 1907
imp 2511 2664
+ 2554 247
= 2701 249
+ 247 2554
= 2703 249
imp 2702 2704
all 2705
spec 255 1406 1907
spec 2706 1407 2707
spec 2700 17 2708
mp 2509 2709 1907
mp 2662 2699 2710
spec 2517 1 1907
mp 1079 2712 1907
mp 869 2713 1907
intro 2714
intro 2715
gen 2716
mp 2660 2711 2717
mp 2658 2718 1907
mp 2544 2719 1907
intro 2720
subst 2604 1 51 1907 1907
mp 2658 2721 2722
intro 2723
subst 2620 5 0 1907 1907
mp 2544 2724 2725
intro 2726
mp 336 1907 1907
intro 2728
intro 2729
mp 1444 1907 2730
intro 2731
dne 2732
mp 336 2727 2733
intro 2734
mp 259 1907 1907
intro 2736
intro 2737
mp 1444 1907 2738
intro 2739
dne 2740
mp 259 2735 2741
intro 2742
mp 1445 2743 1907
mp 2495 1907 2744
intro 2745
mp 1446 2645 2746
intro 2747
dne 2748
intro 2749
= 1 1407
imp 1286 2751
= 1432 1406
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 1214 2757
imp 2758 89
imp 1292 2759
imp 2760 89
imp 2752 2761
imp 2762 89
= 5 1406
imp 1286 2764
= 1419 2058
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 1418 2770
imp 2771 89
imp 1292 2772
imp 2773 89
imp 2765 2774
imp 2775 89
= 59 2553
imp 2777 89
all 2778
imp 2779 89
= 59 2058
imp 2781 89
all 2782
imp 2783 89
imp 2784 336
imp 2780 2785
all 2786
= 2510 1407
* 2294 2294
= 59 2789
imp 2790 89
all 2791
imp 2792 89
imp 2780 336
imp 2793 2794
all 2795
= 17 2058
imp 1286 2797
= 543 326
imp 2799 89
all 2800
imp 2801 89
+ 1293 127
= 2803 2553
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2802 2808
imp 2809 89
imp 1292 2810
imp 2811 89
imp 2798 2812
imp 2813 89
= 1 1406
imp 1286 2815
= 1432 2058
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 1214 2821
imp 2822 89
imp 1292 2823
imp 2824 89
imp 2816 2825
imp 2826 89
imp 257 337
imp 2828 89
imp 2829 89
= 17 51
imp 2831 207
imp 2832 89
imp 2830 2833
imp 2827 2834
imp 2814 2835
imp 2796 2836
imp 2788 2837
+ 2554 2059
= 2839 1406
* 2557 2557
= 59 2841
imp 2842 89
all 2843
imp 2844 89
imp 2793 336
imp 2845 2846
all 2847
= 5 2553
imp 1286 2849
= 1419 2789
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 1418 2855
imp 2856 89
imp 1292 2857
imp 2858 89
imp 2850 2859
imp 2860 89
= 1 2058
imp 1286 2862
= 1432 2553
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 1214 2868
imp 2869 89
imp 1292 2870
imp 2871 89
imp 2863 2872
imp 2873 89
imp 2874 1449
imp 2861 2875
imp 2848 2876
imp 2840 2877
all 2878
* 2789 2789
+ 2880 2554
= 2881 246
v n9
* 2883 2883
= 59 2884
imp 2885 89
all 2886
imp 2887 89
imp 2845 336
imp 2888 2889
all 2890
= 5 2789
imp 1286 2892
= 1419 2841
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 1418 2898
imp 2899 89
imp 1292 2900
imp 2901 89
imp 2893 2902
imp 2903 89
= 1 2553
imp 1286 2905
= 1432 2789
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 1214 2911
imp 2912 89
imp 1292 2913
imp 2914 89
imp 2906 2915
imp 2916 89
imp 2917 1449
imp 2904 2918
imp 2891 2919
imp 2882 2920
all 2921
all 2922
* 2841 2841
+ 2924 1407
= 2925 246
v n10
* 2927 2927
= 59 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 1410
all 2933
= 5 2841
imp 1286 2935
= 1419 2884
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 1418 2941
imp 2942 89
imp 1292 2943
imp 2944 89
imp 2936 2945
imp 2946 89
imp 2947 1450
imp 2934 2948
imp 2926 2949
all 2950
all 2951
all 2952
spec 1457 1406 1907
spec 2953 1407 2954
spec 2923 17 2955
spec 2879 5 2956
spec 2838 1 2957
mp 2509 2958 1907
imp 2515 615
all 2960
imp 2793 1467
all 2962
imp 2961 2963
spec 1471 142 1907
spec 2964 127 2965
mp 1412 2966 1907
mp 2787 2959 2967
imp 2620 2874
spec 1557 142 1907
spec 2969 5 2970
mp 1430 2971 1907
mp 2776 2968 2972
imp 2604 2827
spec 1557 127 1907
spec 2974 1 2975
mp 1443 2976 1907
mp 2763 2973 2977
mp 1449 2750 2978
mp 2495 1907 2979
intro 2980
gen 2981
mp 2458 2476 2982
intro 2983
dne 2984
mp 2494 1907 2985
intro 2986
gen 2987
mp 2458 2476 2988
intro 2989
dne 2990
intro 2991
intro 2992
intro 2993
intro 2994
gen 2995
gen 2996
gen 2997
mp 1742 2456 2998
intro 2999
= 59 1406
imp 3001 89
all 3002
imp 3003 89
imp 1462 336
imp 3004 3005
all 3006
imp 1292 1717
imp 3008 89
= 17 1293
= 1406 1675
+ 2058 249
= 3012 247
= 127 313
imp 3014 621
imp 3015 89
imp 3016 89
imp 3013 3017
imp 3018 89
imp 3019 89
imp 3011 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
= 51 1407
imp 1286 3028
= 1294 1406
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 593 3034
imp 3035 89
imp 1292 3036
imp 3037 89
imp 3029 3038
imp 3039 89
= 0 246
imp 1286 3041
= 1323 1407
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 1292 3047
imp 3048 89
imp 1292 3049
imp 3050 89
imp 3042 3051
imp 3052 89
imp 3004 2785
all 3054
+ 261 1763
= 3056 247
= 2661 249
imp 2784 2794
all 3059
= 0 1407
imp 1286 3061
= 1323 1406
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 1292 3067
imp 3068 89
imp 1292 3069
imp 3070 89
imp 3062 3071
imp 3072 89
= 51 1406
imp 1286 3074
= 1294 2058
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 593 3080
imp 3081 89
imp 1292 3082
imp 3083 89
imp 3075 3084
imp 3085 89
= 2058 1675
+ 2553 249
= 3088 247
imp 3089 1682
imp 3090 89
imp 3091 89
imp 3087 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3086 3100
imp 3073 3101
imp 3060 3102
imp 3058 3103
+ 1942 247
= 3105 249
imp 2780 1135
all 3107
= 0 1406
imp 1286 3109
= 1323 2058
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 1292 3115
imp 3116 89
imp 1292 3117
imp 3118 89
imp 3110 3119
imp 3120 89
= 2553 1675
imp 3122 1685
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 1674 3130
imp 3121 3131
imp 3108 3132
imp 3106 3133
all 3134
spec 1699 246 1907
spec 3135 1407 3136
spec 3104 5 3137
imp 2052 3058
+ 2059 247
= 3140 249
+ 247 2059
= 3142 249
imp 3141 3143
all 3144
spec 255 1407 1907
spec 3145 246 3146
spec 3139 5 3147
mp 1765 3148 1907
mp 3057 3138 3149
spec 2786 1 1907
mp 2784 3151 1907
mp 3004 3152 1907
intro 3153
intro 3154
gen 3155
mp 3055 3150 3156
imp 1443 2763
spec 1557 17 1907
spec 3158 0 3159
mp 1661 3160 1907
mp 3053 3157 3161
spec 2974 51 2975
mp 2658 3163 1907
mp 3040 3162 3164
imp 2298 89
imp 264 3166
imp 3167 89
imp 3168 89
imp 260 3169
imp 3170 89
imp 3171 89
imp 258 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 1529 89
all 3184
spec 741 1 1907
spec 740 326 3186
= 7 2557
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 264 3192
imp 3193 89
imp 3194 89
imp 260 3195
imp 3196 89
imp 3197 89
imp 258 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
= 51 51
imp 3210 89
imp 206 3211
imp 3212 89
imp 3213 89
= 51 0
imp 3215 89
imp 336 3216
imp 3217 89
imp 3214 3218
= 127 1675
+ 2557 249
= 3221 247
= 142 313
imp 3223 621
imp 3224 89
imp 3225 89
imp 3222 3226
imp 3227 89
imp 3228 89
imp 3220 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 2561 336
imp 573 3237
all 3238
+ 247 2553
= 3240 246
+ 246 2789
= 3242 249
= 59 2883
imp 3244 89
all 3245
imp 3246 89
imp 3247 336
imp 746 3248
all 3249
= 51 2294
imp 1286 3251
= 1294 2557
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 593 3257
imp 3258 89
imp 1292 3259
imp 3260 89
imp 3252 3261
imp 3262 89
+ 2883 249
= 3264 247
imp 3265 1682
imp 3266 89
imp 3267 89
imp 1676 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3263 3276
imp 1661 3277
imp 3250 3278
imp 3243 3279
+ 1407 247
= 3281 249
imp 869 1135
all 3283
= 795 1675
imp 3285 1685
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 1674 3293
imp 1573 3294
imp 3284 3295
imp 3282 3296
all 3297
spec 1699 5 1907
spec 3298 1075 3299
spec 3280 17 3300
+ 2553 247
= 3302 246
+ 2789 246
= 3304 249
imp 3305 3243
+ 2841 247
= 3307 249
+ 247 2841
= 3309 249
imp 3308 3310
all 3311
spec 255 1075 1907
spec 3312 5 3313
spec 3306 17 3314
mp 3303 3315 1907
mp 3241 3301 3316
imp 3247 1151
spec 3318 1 1907
mp 2561 3319 1907
mp 573 3320 1907
intro 3321
intro 3322
gen 3323
mp 3239 3317 3324
mp 1726 3325 1907
mp 2576 3326 1907
= 7 2883
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 264 3332
imp 3333 89
imp 3334 89
imp 260 3335
imp 3336 89
imp 3337 89
imp 258 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
= 7 2927
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 264 3354
imp 3355 89
imp 3356 89
imp 260 3357
imp 3358 89
imp 3359 89
imp 258 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 1079 1706
all 3372
= 1075 247
= 898 249
imp 3375 89
imp 3374 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
* 142 59
= 3384 2058
= 59 950
imp 3386 89
all 3387
imp 3388 89
imp 3389 336
imp 2515 3390
all 3391
* 795 69
= 3393 249
= 2294 247
= 950 249
imp 3396 89
imp 3395 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3394 3405
imp 3392 3406
= 1369 249
= 2557 247
imp 3409 1622
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3408 3417
imp 2563 3418
all 3419
spec 1634 142 1907
spec 3420 59 3421
spec 3407 795 3422
mp 3373 3423 1907
= 1307 208
imp 3425 89
all 3426
= 1307 0
imp 3428 89
spec 213 1307 1907
= 0 1307
= 290 1307
imp 3432 89
all 3433
imp 3434 89
imp 1321 89
imp 298 3436
spec 204 0 1907
spec 3437 1307 3438
+ 51 1306
= 3440 1307
spec 3433 1306 1907
= 3440 1
+ 51 51
+ 51 3444
+ 51 3445
= 1 1307
= 1307 1
+ 3445 51
= 3449 1
+ 3444 51
+ 51 3451
= 3452 290
+ 3444 1
+ 51 290
= 3454 3455
+ 51 5
+ 3457 1
+ 51 8
= 3458 3459
all 3460
spec 23 51 1907
spec 3461 51 3462
spec 3456 51 3463
refl 3452
law 3465
subst 3453 3451 3445 3464 3466
+ 3445 1
+ 51 3454
= 3468 3469
spec 3461 3444 3462
spec 3470 51 3471
subst 3450 3452 3446 3467 3472
s 3445
= 1 3449
+ 3445 0
s 3476
= 3477 208
add0 3445
law 3479
refl 3477
law 3481
subst 3478 3476 3445 3480 3482
addS 3445 0
law 3484
subst 3450 3477 3474 3483 3485
refl 3449
law 3487
subst 3475 3449 3474 3486 3488
= 1306 1
s 3444
= 1 3451
= 3451 1
+ 3444 0
s 3494
= 3495 208
add0 3444
law 3497
refl 3495
law 3499
subst 3496 3494 3444 3498 3500
addS 3444 0
law 3502
subst 3493 3495 3491 3501 3503
refl 3451
law 3505
subst 3492 3451 3491 3504 3506
= 1306 208
= 1 3444
= 3444 1
+ 51 0
s 3511
= 3512 208
add0 51
law 3514
refl 3512
law 3516
subst 3513 3511 51 3515 3517
addS 51 0
law 3519
subst 3510 3512 326 3518 3520
refl 3444
law 3522
subst 3509 3444 326 3521 3523
refl 1306
law 3525
subst 3508 326 3444 3524 3526
subst 3490 3491 3451 3507 3527
subst 3490 3451 3445 3464 3528
refl 1307
law 3530
subst 3425 1306 3445 3529 3531
subst 3448 3474 3449 3489 3532
subst 3448 3449 3446 3473 3533
subst 3447 1307 3446 3534 3531
= 3440 290
refl 3440
law 3537
subst 3536 1306 3445 3529 3538
subst 3443 3446 1307 3535 3539
mp 3441 3442 3540
intro 3541
mp 3435 3439 3542
subst 3447 1307 0 1907 3531
mp 3431 3543 3544
intro 3545
mp 3429 3430 3546
= 2553 3393
* 2553 208
* 3393 208
= 3549 3550
* 2789 208
* 1075 898
* 3553 208
= 3552 3554
= 2789 3553
imp 3555 3556
* 2841 208
= 3558 236
= 2841 5
imp 3559 3560
all 3561
spec 244 2553 1907
spec 3562 3393 3563
spec 3557 1 3564
* 2789 1
* 3553 1
= 3566 3567
* 2789 1307
= 3569 1
* 326 1075
* 3571 3571
* 3393 1307
* 326 2294
* 3574 3574
= 3575 1
= 2884 1
* 795 142
* 326 3578
* 1075 795
* 326 3580
= 3581 1
* 326 69
* 795 3583
* 326 3584
* 326 898
* 1075 3586
* 326 3587
= 3588 1
* 5 1089
+ 3590 3590
+ 3590 3591
+ 3590 3592
* 3553 1307
= 1 3594
= 3594 1
* 3590 3446
* 127 1075
* 17 3598
* 3599 3446
= 3600 1
* 3590 51
* 3590 3445
+ 3602 3603
* 3599 51
* 3599 3445
+ 3605 3606
= 3607 1
+ 3590 3603
+ 3599 3606
+ 3599 1
= 3610 3611
= 3606 1
* 3590 3444
+ 3602 3614
* 3599 3444
+ 3605 3616
= 3617 1
+ 3590 3614
+ 3599 3616
= 3620 3611
= 3616 1
+ 3602 3602
+ 3605 3605
= 3624 1
+ 3590 3602
+ 3599 3605
= 3627 3611
spec 53 3590 1907
refl 3626
law 3630
subst 3628 3602 3590 3629 3631
+ 1 3605
= 3624 3633
refl 3623
law 3635
subst 3634 3602 3590 3629 3636
subst 3625 3626 3591 3632 3637
* 3599 290
* 3599 1
+ 3605 3640
= 3639 3641
* 142 2294
* 127 3643
* 3644 8
* 3644 5
* 3644 1
+ 3646 3647
= 3645 3648
all 3649
spec 74 3590 1907
spec 3650 51 3651
spec 3642 51 3652
subst 3622 3623 3591 3638 3653
refl 3619
law 3655
subst 3621 3614 3591 3654 3656
+ 1 3616
= 3617 3658
refl 3615
law 3660
subst 3659 3602 3590 3629 3661
subst 3618 3619 3592 3657 3662
spec 3642 3444 3652
subst 3613 3615 3592 3663 3664
refl 3609
law 3666
subst 3612 3603 3592 3665 3667
+ 1 3606
= 3607 3669
refl 3604
law 3671
subst 3670 3602 3590 3629 3672
subst 3608 3609 3593 3668 3673
spec 3642 3445 3652
subst 3601 3604 3593 3674 3675
* 3590 1307
* 3599 1307
= 3678 3640
refl 3677
law 3680
subst 3679 1307 3446 3534 3681
* 1 1307
= 3594 3683
= 3553 1
* 5 17
* 795 3686
* 1075 1099
= 3688 1
* 795 17
* 5 3690
* 1075 127
* 17 3692
= 3693 70
* 1 1075
= 1371 3695
spec 66 795 1907
spec 3696 17 3697
refl 3691
law 3699
subst 3694 3690 1089 3698 3700
* 5 795
* 3702 17
* 17 1075
* 3704 1
* 17 1371
= 3705 3706
* 163 1
* 127 59
= 3708 3709
all 3710
spec 86 5 1907
spec 3711 795 3712
spec 3707 17 3713
* 796 17
* 1075 17
* 3716 127
= 3717 1772
spec 3696 5 3697
refl 3715
law 3720
subst 3718 796 3702 3719 3721
= 1 3717
* 3716 1
* 1075 70
= 3724 3725
* 2294 5
* 3727 1
* 2294 59
= 3728 3729
all 3730
spec 86 795 1907
spec 3731 5 3732
spec 3726 17 3733
subst 3723 3715 3687 3734 3721
subst 3689 3715 3703 3722 3735
subst 3689 3703 3691 3714 3736
subst 3689 3691 3590 3701 3737
= 3553 1371
= 400 1772
spec 66 17 1907
spec 3740 5 3741
refl 3393
law 3743
subst 3739 69 3686 3742 3744
subst 3685 3687 3590 3738 3745
refl 3573
law 3747
subst 3684 3393 3590 3746 3748
subst 3596 3677 3597 3682 3749
subst 3596 3597 3593 3676 3750
subst 3595 3573 3593 3751 3748
* 3444 3591
+ 3599 3599
* 3444 3754
= 3755 1
+ 3591 3591
+ 3754 1
+ 3599 3611
= 3758 3759
+ 3644 5
+ 3761 1
+ 3644 8
= 3762 3763
all 3764
spec 23 3590 1907
spec 3765 3590 3766
spec 3760 3591 3767
* 51 3591
+ 3769 3769
* 51 3754
+ 3771 3771
= 3772 1
+ 3591 3769
+ 3754 3771
= 3775 3758
= 3771 1
* 51 3590
+ 3778 3778
* 51 3599
+ 3780 3780
= 3781 1
+ 3590 3778
+ 3599 3780
= 3784 3611
spec 56 3590 1907
refl 3783
law 3787
subst 3785 3778 3590 3786 3788
+ 1 3780
= 3781 3790
refl 3779
law 3792
subst 3791 3778 3590 3786 3793
subst 3782 3783 3591 3789 3794
* 51 3611
+ 3780 55
= 3796 3797
* 51 8
* 51 5
+ 3800 55
= 3799 3801
all 3802
spec 74 51 1907
spec 3803 3590 3804
spec 3798 3590 3805
subst 3777 3779 3591 3795 3806
refl 3774
law 3808
subst 3776 3769 3591 3807 3809
+ 1 3771
= 3772 3811
refl 3770
law 3813
subst 3812 3769 3591 3807 3814
subst 3773 3774 3757 3810 3815
* 3444 1
+ 55 55
= 3817 3818
* 3457 1
+ 55 59
= 3820 3821
all 3822
spec 80 51 1907
spec 3823 51 3824
spec 3819 3591 3825
subst 3756 3770 3757 3816 3826
subst 3756 3757 3593 3768 3827
* 3444 3584
* 3444 3587
= 3830 3817
= 3587 1
+ 3686 3686
* 795 3833
+ 1099 1099
* 1075 3835
= 3836 1
+ 3687 3687
+ 3688 3688
= 3839 1
+ 3590 3687
+ 3599 3688
= 3842 3611
refl 3841
law 3844
subst 3843 3687 3590 3738 3845
+ 1 3688
= 3839 3847
refl 3838
law 3849
subst 3848 3687 3590 3738 3850
subst 3840 3841 3591 3846 3851
+ 1099 1
* 1075 3853
+ 3688 1371
= 3854 3855
* 2294 8
* 2294 1
+ 3727 3858
= 3857 3859
all 3860
spec 74 795 1907
spec 3861 3686 3862
spec 3856 3686 3863
subst 3837 3838 3591 3852 3864
= 3587 1371
= 3586 1
* 3444 3686
* 3444 1099
= 3869 1
* 51 3686
+ 3871 3871
* 51 1099
+ 3873 3873
= 3874 1
+ 3686 3871
+ 1099 3873
= 3877 3853
spec 56 3686 1907
refl 3876
law 3880
subst 3878 3871 3686 3879 3881
+ 1 3873
= 3874 3883
refl 3872
law 3885
subst 3884 3871 3686 3879 3886
subst 3875 3876 3833 3882 3887
spec 3819 3686 3825
subst 3870 3872 3833 3888 3889
* 3444 69
* 3444 898
= 3892 3817
refl 3891
law 3894
subst 3893 69 3686 3742 3895
* 1 898
= 3586 3897
refl 3583
law 3899
subst 3898 326 3444 3524 3900
subst 3867 3891 3868 3896 3901
subst 3867 3868 3833 3890 3902
refl 3584
law 3904
subst 3866 3583 3833 3903 3905
subst 3832 3834 3591 3865 3906
refl 3829
law 3908
subst 3831 3584 3591 3907 3909
* 1 3587
= 3588 3911
refl 3585
law 3913
subst 3912 326 3444 3524 3914
subst 3589 3829 3753 3910 3915
subst 3589 3753 3593 3828 3916
subst 3589 3593 3573 3752 3917
* 326 1371
= 3919 3588
refl 142
law 3921
subst 2608 142 3583 1907 3922
subst 3920 3583 142 3923 3914
subst 3582 3585 3573 3918 3924
subst 3577 3579 3573 3925 1907
= 249 2884
= 1 3574
= 1 2883
refl 2557
law 3930
subst 3929 2557 3571 1907 3931
refl 3571
law 3933
subst 3928 3571 2557 3932 3934
refl 2841
law 3936
subst 3927 2557 3571 3935 3937
subst 3576 2841 3573 3926 3938
+ 2553 2553
+ 2553 3940
+ 2553 3941
= 1 3575
+ 1075 1075
* 3944 3944
+ 2294 2294
* 3946 3946
= 3947 1
+ 3940 3940
+ 2789 2789
+ 3950 1
+ 2789 1
+ 2789 3952
= 3951 3953
+ 2841 5
+ 3955 1
+ 2841 8
= 3956 3957
all 3958
spec 23 2553 1907
spec 3959 2553 3960
spec 3954 3940 3961
* 1075 3944
+ 3963 3963
* 2294 3946
+ 3965 3965
= 3966 1
+ 3940 3963
+ 3950 3965
= 3969 3951
+ 2294 1
* 2294 3971
+ 2789 3858
= 3972 3973
* 2557 8
* 2557 5
* 2557 1
+ 3976 3977
= 3975 3978
all 3979
spec 74 1075 1907
spec 3980 1075 3981
spec 3974 1075 3982
refl 3968
law 3984
subst 3970 3963 3940 3983 3985
+ 1 3965
= 3966 3987
refl 3964
law 3989
subst 3988 3963 3940 3983 3990
subst 3967 3968 3949 3986 3991
* 3946 1
+ 3858 3858
= 3993 3994
+ 2557 5
* 3996 1
+ 3977 59
= 3997 3998
all 3999
spec 80 1075 1907
spec 4000 1075 4001
spec 3995 3944 4002
subst 3948 3964 3949 3992 4003
subst 3948 3949 3942 3962 4004
* 3944 3571
* 3946 3574
= 4007 3993
= 3574 1
* 3444 1075
* 3444 2294
= 4011 1
* 51 1075
+ 4013 4013
* 51 2294
+ 4015 4015
= 4016 1
+ 1075 4013
+ 2294 4015
= 4019 3971
spec 56 1075 1907
refl 4018
law 4022
subst 4020 4013 1075 4021 4023
+ 1 4015
= 4016 4025
refl 4014
law 4027
subst 4026 4013 1075 4021 4028
subst 4017 4018 3944 4024 4029
spec 3819 1075 3825
subst 4012 4014 3944 4030 4031
* 1 2294
= 3574 4033
subst 4034 326 3444 3524 3934
subst 4009 4010 3944 4032 4035
refl 4006
law 4037
subst 4008 3571 3944 4036 4038
* 1 3574
= 3575 4040
refl 3572
law 4042
subst 4041 3571 3944 4036 4043
subst 3576 4006 3945 4039 4044
subst 3576 3945 3942 4005 4045
subst 3943 3572 3942 4046 4043
* 2553 3446
* 2789 3446
= 4049 1
* 2553 51
* 2553 3445
+ 4051 4052
* 2789 51
* 2789 3445
+ 4054 4055
= 4056 1
+ 2553 4052
+ 2789 4055
= 4059 3952
= 4055 1
* 2553 3444
+ 4051 4062
* 2789 3444
+ 4054 4064
= 4065 1
+ 2553 4062
+ 2789 4064
= 4068 3952
= 4064 1
+ 4051 4051
+ 4054 4054
= 4072 1
+ 2553 4051
+ 2789 4054
= 4075 3952
spec 53 2553 1907
refl 4074
law 4078
subst 4076 4051 2553 4077 4079
+ 1 4054
= 4072 4081
refl 4071
law 4083
subst 4082 4051 2553 4077 4084
subst 4073 4074 3940 4080 4085
* 2789 290
+ 4054 3566
= 4087 4088
* 2841 8
* 2841 5
* 2841 1
+ 4091 4092
= 4090 4093
all 4094
spec 74 2553 1907
spec 4095 51 4096
spec 4089 51 4097
subst 4070 4071 3940 4086 4098
refl 4067
law 4100
subst 4069 4062 3940 4099 4101
+ 1 4064
= 4065 4103
refl 4063
law 4105
subst 4104 4051 2553 4077 4106
subst 4066 4067 3941 4102 4107
spec 4089 3444 4097
subst 4061 4063 3941 4108 4109
refl 4058
law 4111
subst 4060 4052 3941 4110 4112
+ 1 4055
= 4056 4114
refl 4053
law 4116
subst 4115 4051 2553 4077 4117
subst 4057 4058 3942 4113 4118
spec 4089 3445 4097
subst 4050 4053 3942 4119 4120
= 3569 3566
* 2553 1307
refl 4123
law 4124
subst 4122 1307 3446 3534 4125
subst 3570 4048 3942 4121 4126
subst 3570 3942 3572 4047 4127
subst 3570 3572 3573 3939 4128
subst 3568 1307 208 1907 4129
mp 3551 3565 4130
mp 3548 1907 4131
intro 4132
gen 4133
mp 3427 3547 4134
intro 4135
dne 4136
refl 2058
law 4138
subst 2905 2058 3384 4137 4139
mp 3385 3424 4140
v n11
= 7 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 264 4147
imp 4148 89
imp 4149 89
imp 260 4150
imp 4151 89
imp 4152 89
imp 258 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
v n12
= 7 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 264 4170
imp 4171 89
imp 4172 89
imp 260 4173
imp 4174 89
imp 4175 89
imp 258 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
= 795 247
= 142 249
imp 4189 89
imp 4188 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
= 795 249
imp 4198 89
imp 3374 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 3396 4207
imp 1412 4208
= 796 249
imp 3395 1622
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4210 4218
imp 2688 4219
all 4220
spec 1634 127 1907
spec 4221 17 4222
spec 4209 1 4223
mp 2405 4224 1907
mp 3375 4225 1907
v n13
= 7 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 264 4232
imp 4233 89
imp 4234 89
imp 260 4235
imp 4236 89
imp 4237 89
imp 258 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
v n14
= 7 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 264 4255
imp 4256 89
imp 4257 89
imp 260 4258
imp 4259 89
imp 4260 89
imp 258 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 2283 4232
imp 4273 89
imp 4274 89
imp 260 4275
imp 4276 89
imp 4277 89
imp 1762 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
spec 4270 5 1907
spec 4284 1 1907
= 1750 1407
= 503 4142
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4289 4294
imp 4295 89
imp 4296 89
imp 207 4297
imp 4298 89
imp 4299 89
imp 260 4300
imp 4301 89
spec 4179 127 1907
mp 207 1907 1907
= 263 1
+ 2058 1406
+ 2553 2058
= 4307 1
subst 3929 2557 4306 1907 3931
subst 4308 2557 1407 1907 4309
+ 249 262
= 4311 4307
= 1 246
= 1 1075
refl 795
law 4315
subst 4314 795 247 1907 4316
refl 247
law 4318
subst 4313 247 795 4317 4319
= 3088 4307
subst 2608 142 249 1907 3922
refl 249
law 4323
subst 1543 249 142 4322 4324
refl 4306
law 4326
subst 4321 142 249 4325 4327
subst 4312 795 247 4320 4328
subst 4305 4306 1407 4310 4329
mp 4289 1907 4330
s 2883
+ 4332 1
= 4333 4142
imp 4334 89
all 4335
imp 4336 89
= 503 4332
imp 4338 89
all 4339
imp 4340 89
+ 926 1
s 2927
= 4342 4343
imp 4344 89
all 4345
imp 4346 89
+ 4343 1
= 4348 5
imp 4349 89
all 4350
imp 4351 89
= 4342 5
imp 4353 89
all 4354
imp 4355 89
imp 4352 4356
imp 4347 4357
s 1075
+ 4359 1
= 4360 17
imp 4361 89
all 4362
imp 4363 89
= 4360 5
imp 4365 89
all 4366
imp 4367 89
imp 123 4368
imp 4364 4369
all 4370
s 2557
spec 140 462 1907
spec 4371 4372 4373
spec 4358 2927 4374
= 143 2883
imp 4376 89
all 4377
imp 4378 89
+ 795 1
= 4380 5
imp 4381 89
all 4382
imp 4383 89
= 4342 6
imp 4385 89
all 4386
imp 4387 89
imp 4384 4388
spec 190 127 1907
spec 4389 2557 4390
subst 3929 2557 1407 1907 3931
= 8 2058
imp 4393 89
all 4394
imp 4395 89
* 51 127
spec 56 127 1907
= 143 142
imp 4399 89
all 4400
imp 4401 89
= 290 795
imp 4403 89
all 4404
imp 4405 89
* 51 795
+ 4407 1
= 4408 796
imp 4409 89
all 4410
imp 4411 89
imp 4384 4412
imp 4406 4413
= 290 1075
imp 4415 89
all 4416
imp 4417 89
* 51 17
+ 4419 1
= 4420 1369
imp 4421 89
all 4422
imp 4423 89
imp 123 4424
imp 4418 4425
all 4426
= 4420 163
imp 4428 89
all 4429
imp 4430 89
imp 123 4431
imp 707 4432
all 4433
all 4434
spec 172 51 1907
spec 4435 127 4436
spec 4427 127 4437
spec 4414 127 4438
imp 1561 89
= 2 142
imp 4441 89
all 4442
imp 4443 89
imp 3436 298
imp 112 4445
spec 225 0 1907
spec 4446 127 4447
spec 112 127 1907
mp 4444 4448 4449
refl 0
law 4451
subst 206 0 127 1907 4452
mp 1003 1907 4453
intro 4454
mp 4440 4450 4455
mp 1009 4439 4456
spec 107 127 1907
mp 4402 4457 4458
subst 4396 4397 127 4398 4459
subst 4384 1407 2557 4392 4460
mp 4379 4391 4461
mp 4341 4375 4462
+ 2841 2789
= 1 4142
refl 2927
law 4466
subst 4465 2927 4464 1907 4467
s 2884
+ 4469 1
+ 2884 2841
= 4470 4471
imp 4472 89
all 4473
imp 4474 89
= 4333 4469
imp 4476 89
all 4477
imp 4478 89
s 2928
= 4348 4480
imp 4481 89
all 4482
imp 4483 89
+ 4480 1
= 4485 5
imp 4486 89
all 4487
imp 4488 89
imp 4489 4352
imp 4484 4490
s 4142
+ 4492 1
= 4493 17
imp 4494 89
all 4495
imp 4496 89
= 4493 5
imp 4498 89
all 4499
imp 4500 89
imp 123 4501
imp 4497 4502
all 4503
s 2841
spec 140 4372 1907
spec 4504 4505 4506
spec 4491 4464 4507
+ 2883 1
= 4509 2884
imp 4510 89
all 4511
imp 4512 89
+ 2927 1
= 4514 5
imp 4515 89
all 4516
imp 4517 89
= 4348 6
imp 4519 89
all 4520
imp 4521 89
imp 4518 4522
spec 190 2557 1907
spec 4523 2841 4524
= 8 2928
imp 4526 89
all 4527
imp 4528 89
* 51 2557
spec 56 2557 1907
= 4509 2883
imp 4532 89
all 4533
imp 4534 89
= 290 2883
imp 4536 89
all 4537
imp 4538 89
= 290 2927
imp 4540 89
all 4541
imp 4542 89
* 51 2927
+ 4544 1
* 2927 5
= 4545 4546
imp 4547 89
all 4548
imp 4549 89
imp 4518 4550
imp 4543 4551
= 290 4142
imp 4553 89
all 4554
imp 4555 89
* 4142 5
= 4420 4557
imp 4558 89
all 4559
imp 4560 89
imp 123 4561
imp 4556 4562
all 4563
spec 4435 2557 4436
spec 4564 2557 4565
spec 4552 2557 4566
= 0 2557
imp 4568 89
= 2 2883
imp 4570 89
all 4571
imp 4572 89
spec 4446 2557 4447
spec 112 2557 1907
mp 4573 4574 4575
= 2557 0
subst 206 0 2557 1907 4452
mp 4577 1907 4578
intro 4579
mp 4569 4576 4580
mp 4539 4567 4581
spec 107 2557 1907
mp 4535 4582 4583
subst 4529 4530 2557 4531 4584
mp 4513 4525 4585
mp 4479 4508 4586
+ 2789 2841
= 1 4471
+ 2884 1
+ 1 2884
= 4590 4591
spec 15 2841 1907
spec 4592 2789 4593
refl 4464
law 4595
subst 4589 4464 4588 4594 4596
+ 2884 2928
= 7 4598
imp 4599 89
all 4600
imp 4601 89
+ 0 2841
spec 3 2841 1907
= 4590 2884
imp 4605 89
all 4606
imp 4607 89
= 290 2841
imp 4609 89
all 4610
imp 4611 89
= 290 2884
imp 4613 89
all 4614
imp 4615 89
+ 2928 1
= 4617 5
imp 4618 89
all 4619
imp 4620 89
+ 0 2928
s 4622
+ 4623 1
+ 2884 5
= 4624 4625
imp 4626 89
all 4627
imp 4628 89
imp 4621 4629
imp 4616 4630
= 290 2928
imp 4632 89
all 4633
imp 4634 89
+ 0 17
s 4636
+ 4637 1
+ 2928 5
= 4638 4639
imp 4640 89
all 4641
imp 4642 89
imp 123 4643
imp 4635 4644
all 4645
= 4638 150
imp 4647 89
all 4648
imp 4649 89
imp 123 4650
imp 707 4651
all 4652
all 4653
spec 1610 0 1907
spec 4654 2789 4655
spec 4646 2841 4656
spec 4631 2841 4657
= 290 2557
imp 4659 89
all 4660
imp 4661 89
* 2883 5
= 290 4663
imp 4664 89
all 4665
imp 4666 89
imp 298 4667
imp 4539 4668
spec 305 2294 1907
spec 4669 2294 4670
= 0 2294
imp 4672 89
= 2 2557
imp 4674 89
all 4675
imp 4676 89
spec 4446 2294 4447
spec 112 2294 1907
mp 4677 4678 4679
= 2294 0
subst 206 0 2294 1907 4452
mp 4681 1907 4682
intro 4683
mp 4673 4680 4684
mp 4662 4671 4685
mp 4662 4686 4685
mp 4612 4658 4687
spec 107 2841 1907
mp 4608 4688 4689
subst 4602 4603 2841 4604 4690
subst 4489 4588 4464 4597 4691
mp 4475 4587 4692
subst 4352 4464 2927 4468 4693
mp 4337 4463 4694
mp 4293 4331 4695
intro 4696
mp 4296 4304 4697
intro 4698
mp 4299 1964 4699
intro 4700
mp 4302 4303 4701
intro 4702
mp 4181 4288 4703
intro 4704
mp 4286 4287 4705
intro 4706
intro 4707
= 795 1
= 247 1
mul0 0
law 4711
= 249 314
refl 1
law 4714
subst 338 1 0 1907 4715
refl 314
law 4717
subst 4713 0 1 4716 4718
subst 4710 314 0 4712 4719
subst 4709 249 0 4720 1907
mp 1940 1907 4721
intro 4722
mp 1941 4723 1907
intro 4724
mp 207 4708 4725
intro 4726
= 1075 1
= 246 1
refl 5
law 4730
subst 578 5 0 1907 4731
subst 4713 0 5 4732 4718
subst 4729 314 0 4712 4733
subst 4728 247 0 4734 1907
mp 2056 1907 4735
intro 4736
mp 2057 4737 1907
intro 4738
mp 260 4727 4739
intro 4740
mp 4189 1907 1907
intro 4742
intro 4743
mp 4191 1907 4744
intro 4745
dne 4746
mp 4189 4741 4747
intro 4748
mp 4188 1907 1907
intro 4750
intro 4751
mp 4191 1907 4752
intro 4753
dne 4754
mp 4188 4749 4755
intro 4756
mp 4192 4757 1907
mp 4272 1907 4758
intro 4759
gen 4760
mp 4194 1907 4761
intro 4762
dne 4763
mp 4249 1907 4764
intro 4765
gen 4766
mp 4197 4226 4767
intro 4768
dne 4769
intro 4770
= 2294 1
subst 4772 247 0 4734 1907
mp 2551 1907 4773
intro 4774
mp 2552 4775 1907
intro 4776
mp 260 4771 4777
intro 4778
mp 3375 1907 1907
intro 4780
intro 4781
mp 3377 1907 4782
intro 4783
dne 4784
mp 3375 4779 4785
intro 4786
mp 3374 1907 1907
intro 4788
intro 4789
mp 3377 1907 4790
intro 4791
dne 4792
mp 3374 4787 4793
intro 4794
mp 3378 4795 1907
mp 4187 1907 4796
intro 4797
gen 4798
mp 3380 1907 4799
intro 4800
dne 4801
mp 4164 1907 4802
intro 4803
gen 4804
mp 3383 4141 4805
intro 4806
dne 4807
intro 4808
+ 246 249
= 795 4810
= 59 161
imp 4812 89
all 4813
imp 4814 89
imp 4815 336
imp 2515 4816
all 4817
imp 1613 4818
imp 4811 4819
= 1075 313
imp 2561 1706
all 4822
imp 617 4823
imp 4821 4824
all 4825
spec 1712 142 1907
spec 4826 5 4827
spec 4820 1 4828
mp 3223 4829 1907
mp 617 4830 1907
mp 3373 4809 4831
intro 4832
= 142 1
= 3583 1
* 5 0
* 326 4836
* 17 0
* 326 4838
= 4839 1
* 3444 0
mul0 3444
law 4842
* 3444 4836
* 3444 4838
= 4845 3817
mul0 5
law 4847
refl 4844
law 4849
subst 4846 4836 0 4848 4850
* 1 4838
= 4839 4852
refl 4837
law 4854
subst 4853 326 3444 3524 4855
subst 4840 4844 4841 4851 4856
subst 4840 4841 0 4843 4857
* 326 70
= 4859 4839
subst 4860 0 1 4716 4855
subst 4835 4837 0 4858 4861
subst 4834 1675 0 4862 1907
mp 1003 1907 4863
intro 4864
mp 1762 4865 1907
intro 4866
mp 207 4833 4867
intro 4868
* 326 48
* 0 5
* 326 4871
= 4872 1
* 3444 48
* 3444 4871
= 4875 3817
spec 49 1 1907
refl 4874
law 4878
subst 4876 48 0 4877 4879
* 1 4871
= 4872 4881
refl 4870
law 4883
subst 4882 326 3444 3524 4884
subst 4873 4874 4841 4880 4885
subst 4873 4841 0 4843 4886
* 326 64
= 4888 4872
subst 4889 0 5 4732 4884
subst 4835 4870 0 4887 4890
subst 4834 1675 0 4891 1907
mp 1003 1907 4892
intro 4893
mp 1762 4894 1907
intro 4895
mp 260 4869 4896
intro 4897
mp 617 1907 1907
intro 4899
intro 4900
mp 3224 1907 4901
intro 4902
dne 4903
mp 617 4898 4904
intro 4905
mp 3223 1907 1907
intro 4907
intro 4908
mp 3224 1907 4909
intro 4910
dne 4911
mp 3223 4906 4912
intro 4913
mp 3225 1907 1907
intro 4915
intro 4916
mp 3227 1907 4917
intro 4918
dne 4919
mp 3225 4914 4920
intro 4921
mp 3222 1907 1907
intro 4923
intro 4924
mp 3227 1907 4925
intro 4926
dne 4927
mp 3222 4922 4928
intro 4929
mp 3228 1907 1907
intro 4931
intro 4932
mp 3230 1907 4933
intro 4934
dne 4935
mp 3228 4930 4936
intro 4937
mp 3220 1907 1907
intro 4939
intro 4940
mp 3230 1907 4941
intro 4942
dne 4943
mp 3220 4938 4944
intro 4945
mp 3231 4946 1907
mp 3371 1907 4947
intro 4948
gen 4949
mp 3233 1907 4950
intro 4951
dne 4952
mp 3349 1907 4953
intro 4954
gen 4955
mp 3236 3327 4956
intro 4957
dne 4958
intro 4959
imp 1286 578
= 1432 127
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 1214 4966
imp 4967 89
imp 1292 4968
imp 4969 89
imp 4961 4970
imp 4971 89
subst 4972 1 0 1907 1907
mp 1726 4960 4973
intro 4974
= 0 51
= 290 51
imp 4977 89
all 4978
imp 4979 89
spec 3437 51 3438
= 3511 51
spec 4978 0 1907
mp 4982 4983 3515
intro 4984
mp 4980 4981 4985
refl 51
law 4987
subst 336 51 0 1907 4988
mp 4976 4986 4989
intro 4990
mp 3212 1907 2626
intro 4992
dne 4993
mp 206 1907 4994
intro 4995
mp 3214 1907 4996
mp 3215 1907 1907
intro 4998
intro 4999
mp 3217 4997 5000
intro 5001
dne 5002
mp 3215 4991 5003
intro 5004
dne 5005
mp 206 1907 5006
intro 5007
mp 207 5008 2625
intro 5009
dne 5010
mp 206 4975 5011
intro 5012
= 3242 1407
imp 1286 1004
= 1419 127
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 1418 5020
imp 5021 89
imp 1292 5022
imp 5023 89
imp 5015 5024
imp 5025 89
= 1 2294
imp 1286 5027
= 1432 2557
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 1214 5033
imp 5034 89
imp 1292 5035
imp 5036 89
imp 5028 5037
imp 5038 89
imp 5039 1449
imp 5026 5040
imp 3250 5041
imp 5014 5042
+ 1407 2841
= 5044 1406
= 59 2927
imp 5046 89
all 5047
imp 5048 89
imp 5049 336
imp 869 5050
all 5051
= 5 127
imp 1286 5053
= 1419 142
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 1418 5059
imp 5060 89
imp 1292 5061
imp 5062 89
imp 5054 5063
imp 5064 89
= 1 2557
imp 1286 5066
= 1432 2883
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 1214 5072
imp 5073 89
imp 1292 5074
imp 5075 89
imp 5067 5076
imp 5077 89
imp 5078 1449
imp 5065 5079
imp 5052 5080
imp 5045 5081
all 5082
+ 1406 2884
= 5084 246
= 59 4142
imp 5086 89
all 5087
imp 5088 89
imp 5089 336
imp 1079 5090
all 5091
imp 1286 3929
= 1432 2927
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 1214 5098
imp 5099 89
imp 1292 5100
imp 5101 89
imp 5093 5102
imp 5103 89
imp 5104 1449
imp 1430 5105
imp 5092 5106
imp 5085 5107
all 5108
all 5109
+ 2058 1407
= 5111 246
imp 2515 1410
all 5113
= 5 795
imp 1286 5115
= 1419 1075
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 1418 5121
imp 5122 89
imp 1292 5123
imp 5124 89
imp 5116 5125
imp 5126 89
imp 5127 1450
imp 5114 5128
imp 5112 5129
all 5130
all 5131
all 5132
spec 1457 5 1907
spec 5133 1075 5134
spec 5110 17 5135
spec 5083 1 5136
spec 5043 51 5137
mp 3241 5138 3316
mp 3239 5139 3324
mp 1529 5140 1907
mp 2576 5141 1907
mp 3219 5013 5142
mp 3209 1907 5143
intro 5144
gen 5145
mp 3185 3187 5146
intro 5147
dne 5148
intro 5149
= 3302 249
imp 1137 2563
imp 5151 5152
+ 2789 247
= 5154 249
imp 3247 1135
all 5156
imp 1137 5157
imp 5155 5158
all 5159
spec 1704 795 1907
spec 5160 1 5161
spec 5153 5 5162
mp 3013 5163 1907
mp 617 5164 1907
mp 2961 5150 5165
intro 5166
mp 3013 5167 1907
intro 5168
= 1406 0
spec 311 142 1907
= 2058 1
subst 5172 1675 0 4862 1907
mp 5170 5171 5173
mp 1940 1907 5174
intro 5175
mp 1941 5176 1907
intro 5177
mp 207 5169 5178
intro 5179
subst 5172 1675 0 4891 1907
mp 5170 5171 5181
mp 1940 1907 5182
intro 5183
mp 1941 5184 1907
intro 5185
mp 260 5180 5186
intro 5187
mp 3015 1907 4901
intro 5189
dne 5190
mp 617 5188 5191
intro 5192
mp 3014 1907 1907
intro 5194
intro 5195
mp 3015 1907 5196
intro 5197
dne 5198
mp 3014 5193 5199
intro 5200
mp 3016 1907 1907
intro 5202
intro 5203
mp 3018 1907 5204
intro 5205
dne 5206
mp 3016 5201 5207
intro 5208
mp 3013 1907 1907
intro 5210
intro 5211
mp 3018 1907 5212
intro 5213
dne 5214
mp 3013 5209 5215
intro 5216
mp 3019 1907 1907
intro 5218
intro 5219
mp 3021 1907 5220
intro 5221
dne 5222
mp 3019 5217 5223
intro 5224
mp 3011 1907 1907
intro 5226
intro 5227
mp 3021 1907 5228
intro 5229
dne 5230
mp 3011 5225 5231
intro 5232
mp 3022 5233 1907
mp 3183 1907 5234
intro 5235
gen 5236
mp 3024 1907 5237
intro 5238
dne 5239
mp 2495 1907 5240
intro 5241
gen 5242
mp 3027 3165 5243
intro 5244
dne 5245
intro 5246
= 127 1
+ 1530 0
= 5249 1
+ 1 1
= 1 1530
= 1530 1
* 3444 5
= 5254 1
+ 3800 3800
= 5256 1
+ 1 55
+ 5 3800
= 5259 8
spec 56 1 1907
refl 5258
law 5262
subst 5260 55 1 5261 5263
+ 1 3800
= 5256 5265
refl 3818
law 5267
subst 5266 55 1 5261 5268
subst 5257 5258 5251 5264 5269
spec 3819 1 3825
subst 5255 3818 5251 5270 5271
= 1530 64
refl 1293
law 5274
subst 5273 326 3444 3524 5275
subst 5253 3817 5251 5272 5276
subst 5252 1293 5251 5277 5275
+ 5251 0
add0 5251
law 5280
+ 1 0
= 5249 5282
refl 1323
law 5284
subst 5283 1293 5251 5277 5285
subst 5250 5279 5251 5281 5286
subst 5250 5251 1293 5278 5287
= 1 5249
subst 5289 1323 17 1907 5285
subst 5248 1323 1293 5288 5290
mp 3010 5247 5291
intro 5292
mp 1292 1907 1907
mp 1716 5294 1907
intro 5295
mp 3009 5293 5296
mp 2494 1907 5297
intro 5298
gen 5299
mp 1718 1907 5300
intro 5301
dne 5302
intro 5303
mp 1719 1907 1907
intro 5305
intro 5306
mp 1721 1907 5307
intro 5308
dne 5309
mp 1719 5304 5310
intro 5311
intro 5294
intro 5313
mp 1721 1907 5314
intro 5315
dne 5316
mp 1292 5312 5317
intro 5318
mp 1723 1907 1907
intro 5320
intro 5321
mp 1725 1907 5322
intro 5323
dne 5324
= 3444 326
spec 1290 51 1907
refl 326
law 5328
subst 598 326 3444 3524 5329
mp 5326 5327 5330
intro 5331
mp 1292 5325 5332
mp 1722 5319 5333
intro 5334
imp 869 615
all 5336
imp 2784 1467
all 5338
imp 5337 5339
spec 1471 17 1907
spec 5340 5 5341
mp 1184 5342 1907
mp 3007 5335 5343
intro 5344
intro 5345
intro 5346
intro 5347
intro 5348
intro 5349
gen 5350
gen 5351
gen 5352
mp 1735 3000 5353
intro 5354
imp 1141 89
imp 746 5356
imp 344 5357
all 5358
imp 869 557
imp 344 5360
all 5361
imp 5362 5337
spec 619 17 1907
spec 5363 59 5364
imp 1287 89
imp 331 5366
spec 204 51 1907
spec 5367 1 5368
mp 331 1907 1907
intro 5370
intro 5371
mp 343 1907 5372
intro 5373
dne 5374
mp 331 5369 5375
subst 338 1 51 1907 4715
mp 1287 5376 5377
intro 5378
spec 1183 1 1907
mp 573 5380 1907
mp 335 5381 1907
mp 336 5379 5382
intro 5383
imp 1462 573
imp 573 1462
imp 5386 89
imp 5385 5387
imp 335 1410
all 5389
imp 3004 746
imp 746 3004
imp 5392 89
imp 5391 5393
imp 5394 89
imp 5390 5395
imp 335 2516
all 5397
= 59 3690
imp 5399 89
all 5400
imp 5401 89
imp 5402 335
imp 335 5402
imp 5404 89
imp 5403 5405
imp 5406 89
imp 5398 5407
all 5408
spec 1161 17 1907
spec 5409 17 5410
spec 5396 1 5411
= 70 142
imp 5413 89
all 5414
imp 5415 89
mp 581 1907 1907
intro 5417
intro 5418
mp 583 1907 5419
intro 5420
dne 5421
spec 580 1 5422
mp 335 5423 1907
mp 337 5424 1907
subst 869 1 5 5425 1907
mp 5416 1907 5426
intro 5427
dne 5428
intro 5429
intro 5430
gen 5431
mp 1153 5412 5432
mp 5385 1907 1907
intro 5434
intro 5435
mp 5388 5433 5436
intro 5437
dne 5438
+ 246 1407
= 59 5440
imp 5441 89
all 5442
imp 5443 89
= 70 1407
imp 5445 89
all 5446
imp 5447 89
+ 1407 5
= 70 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 368
imp 5448 5454
spec 776 1 1907
spec 775 247 5456
spec 5455 246 5457
= 70 127
imp 5459 89
all 5460
imp 5461 89
= 70 163
imp 5463 89
all 5464
imp 5465 89
imp 5462 5466
spec 642 1 1907
spec 641 5 5468
spec 5467 5 5469
mp 335 5470 1907
mp 1466 5458 5471
+ 1407 1
+ 1 1407
= 5473 5474
spec 15 246 1907
spec 5475 247 5476
subst 4834 248 251 5477 1907
subst 368 127 251 5478 1907
mp 5444 5472 5479
mp 1462 5439 5480
mp 573 1907 5481
intro 5482
mp 573 1907 1907
intro 5484
mp 574 5483 5485
intro 5486
dne 5487
mp 573 5384 5488
intro 5489
imp 3389 573
imp 573 3389
imp 5492 89
imp 5491 5493
imp 5494 89
imp 5390 5495
spec 5409 5 5410
spec 5496 1 5497
mp 1153 5498 5432
mp 1154 1907 1907
intro 5500
intro 5501
mp 1157 5499 5502
intro 5503
dne 5504
mp 1141 5505 1907
mp 335 5490 5506
mp 89 1907 5507
intro 5508
imp 1466 335
imp 335 1466
imp 5511 89
imp 5510 5512
imp 5388 89
imp 1153 5514
imp 4815 335
imp 335 4815
imp 5517 89
imp 5516 5518
imp 5519 89
imp 5390 5520
all 5521
spec 1161 5 1907
spec 5522 5 5523
spec 5515 1 5524
subst 746 1 5 5425 1907
mp 5462 1907 5526
intro 5527
dne 5528
intro 5529
intro 5530
gen 5531
mp 1137 5525 5532
mp 5510 1907 1907
intro 5534
intro 5535
mp 5513 5533 5536
intro 5537
dne 5538
= 59 1559
imp 5540 89
all 5541
imp 5542 89
= 70 1406
imp 5544 89
all 5545
imp 5546 89
+ 1406 5
= 70 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 368
imp 5547 5553
spec 775 246 5456
spec 5554 247 5555
= 70 829
imp 5557 89
all 5558
imp 5559 89
imp 5416 5560
spec 641 17 5468
spec 5561 17 5562
mp 573 5563 1907
mp 1462 5556 5564
refl 248
law 5566
subst 4834 248 248 5567 1907
subst 368 127 248 5568 1907
mp 5543 5565 5569
mp 1466 5539 5570
mp 335 1907 5571
intro 5572
mp 335 1907 1907
intro 5574
mp 557 5573 5575
intro 5576
dne 5577
mp 335 5384 5578
mp 89 1907 5579
intro 5580
mp 574 5509 5581
intro 5582
dne 5583
intro 5584
intro 5585
intro 5586
gen 5587
mp 5359 5365 5588
intro 5589
intro 5590
gen 5591
gen 5592
gen 5593
mp 1713 5355 5594
intro 5595
imp 746 574
imp 344 5597
all 5598
spec 5363 5 5364
imp 573 1151
spec 5601 1 1907
mp 335 5602 1907
mp 573 5603 1907
mp 336 5379 5604
intro 5605
= 70 2058
imp 5607 89
all 5608
imp 5609 89
+ 2058 5
= 70 5611
imp 5612 89
all 5613
imp 5614 89
imp 368 5615
imp 5610 5616
spec 1174 1 1907
spec 1173 1407 5618
spec 5617 246 5619
= 70 795
imp 5621 89
all 5622
imp 5623 89
= 70 796
imp 5625 89
all 5626
imp 5627 89
imp 5624 5628
spec 641 127 5468
spec 5629 127 5630
mp 746 5631 1907
mp 3004 5620 5632
mp 1462 5633 5564
subst 368 1559 247 1907 5634
mp 1466 5539 5635
mp 335 1907 5636
intro 5637
mp 557 5638 5575
intro 5639
dne 5640
mp 335 5606 5641
intro 5642
intro 5643
intro 5644
gen 5645
mp 5599 5600 5646
intro 5647
intro 5648
gen 5649
gen 5650
gen 5651
mp 1705 5596 5652
intro 5653
+ 142 249
= 5655 247
imp 5656 3017
imp 5657 89
imp 5658 89
imp 3285 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 1292 1652
imp 5668 89
= 1075 1675
+ 795 249
= 5671 247
imp 5672 3226
imp 5673 89
imp 5674 89
imp 5670 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 593 1577
imp 5684 89
= 2294 1675
+ 1075 249
= 5687 247
= 795 313
imp 5689 621
imp 5690 89
imp 5691 89
imp 5688 5692
imp 5693 89
imp 5694 89
imp 5686 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
= 503 142
imp 5704 89
all 5705
imp 5706 89
spec 196 127 1907
= 4380 142
imp 5709 89
all 5710
imp 5711 89
= 503 795
imp 5713 89
all 5714
imp 5715 89
= 4342 1075
imp 5717 89
all 5718
imp 5719 89
+ 1075 1
= 5721 5
imp 5722 89
all 5723
imp 5724 89
imp 5725 4356
imp 5720 5726
spec 4371 142 4373
spec 5727 127 5728
* 326 17
+ 5730 51
s 5731
+ 5732 1
= 5733 5
imp 5734 89
all 5735
imp 5736 89
+ 1530 51
s 1530
+ 5739 1
= 5740 5730
imp 5741 89
all 5742
imp 5743 89
s 5730
+ 5745 1
* 326 127
= 5746 5747
imp 5748 89
all 5749
imp 5750 89
+ 5747 5
= 5733 5752
imp 5753 89
all 5754
imp 5755 89
imp 298 5756
imp 5751 5757
s 5747
+ 5759 1
* 326 142
= 5760 5761
imp 5762 89
all 5763
imp 5764 89
+ 5747 17
s 5766
+ 5767 1
+ 5761 5
= 5768 5769
imp 5770 89
all 5771
imp 5772 89
imp 123 5773
imp 5765 5774
all 5775
s 5761
+ 5777 1
= 5778 127
imp 5779 89
all 5780
imp 5781 89
+ 5761 17
s 5783
+ 5784 1
= 5785 150
imp 5786 89
all 5787
imp 5788 89
imp 123 5789
imp 5782 5790
all 5791
all 5792
spec 1610 1293 1907
spec 5793 1530 5794
spec 5776 51 5795
spec 5758 51 5796
= 7 5747
imp 5798 89
all 5799
imp 5800 89
* 1 326
* 5 326
= 5803 1
* 1 3444
* 5 3444
= 5806 1
+ 52 52
* 5 51
+ 5809 5809
= 5810 1
+ 1 52
+ 5 5809
= 5813 8
spec 53 1 1907
refl 5812
law 5816
subst 5814 52 1 5815 5817
+ 1 5809
= 5810 5819
refl 5808
law 5821
subst 5820 52 1 5815 5822
subst 5811 5812 5251 5818 5823
* 5 290
+ 5809 59
= 5825 5826
spec 74 1 1907
spec 73 51 5828
spec 5827 51 5829
subst 5807 5808 5251 5824 5830
= 5803 59
refl 5802
law 5833
subst 5832 326 3444 3524 5834
subst 5804 5805 5251 5831 5835
subst 5804 5251 1293 5278 5836
* 17 326
s 5838
+ 5839 1
= 5840 5
imp 5841 89
all 5842
imp 5843 89
= 5838 1
+ 5 5
= 1 5730
= 5730 1
* 3444 17
= 5849 1
+ 4419 4419
= 5851 1
+ 17 4419
= 5853 25
spec 56 5 1907
refl 5259
law 5856
subst 5854 3800 5 5855 5857
+ 1 4419
= 5851 5859
refl 5256
law 5861
subst 5860 3800 5 5855 5862
subst 5852 5259 5846 5858 5863
spec 3819 5 3825
subst 5850 5256 5846 5864 5865
= 5730 1775
refl 1530
law 5868
subst 5867 326 3444 3524 5869
subst 5848 5254 5846 5866 5870
subst 5847 1530 5846 5871 5869
* 17 3444
= 5873 1
* 17 51
+ 5875 5875
= 5876 1
+ 17 5875
= 5878 25
spec 53 5 1907
refl 5813
law 5881
subst 5879 5809 5 5880 5882
+ 1 5875
= 5876 5884
refl 5810
law 5886
subst 5885 5809 5 5880 5887
subst 5877 5813 5846 5883 5888
* 17 290
+ 5875 70
= 5890 5891
* 127 8
+ 163 400
= 5893 5894
all 5895
spec 74 5 1907
spec 5896 51 5897
spec 5892 51 5898
subst 5874 5810 5846 5889 5899
= 5838 70
refl 5803
law 5902
subst 5901 326 3444 3524 5903
subst 5845 5806 5846 5900 5904
subst 5845 5846 1530 5872 5905
= 5840 163
imp 5907 89
all 5908
imp 5909 89
imp 331 5910
imp 1292 5911
imp 1279 5912
= 543 142
imp 5914 89
all 5915
imp 5916 89
s 898
+ 5918 1
= 5919 829
imp 5920 89
all 5921
imp 5922 89
imp 123 5923
imp 294 5924
imp 5917 5925
all 5926
spec 519 1 1907
spec 518 5 5928
spec 5927 326 5929
spec 5913 326 5930
imp 136 89
imp 5932 687
spec 428 5 1907
spec 5933 1 5934
mp 215 5935 1907
mp 387 5931 5936
mp 1292 5937 5332
spec 107 326 1907
mp 593 5938 5939
subst 5844 5803 1530 5906 5940
subst 5801 5802 1293 5837 5941
mp 5744 5797 5942
spec 107 51 1907
mp 4980 5943 5944
subst 5737 5738 142 1907 5945
subst 2264 1294 127 1907 5946
mp 5716 5729 5947
+ 1406 1
= 5949 1406
imp 5950 89
all 5951
imp 5952 89
s 1406
+ 5954 1
* 502 502
= 5955 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5953 5961
imp 5962 89
+ 2058 1
= 5964 1406
imp 5965 89
all 5966
imp 5967 89
+ 2553 1
= 5969 2058
imp 5970 89
all 5971
imp 5972 89
= 442 2058
imp 5974 89
all 5975
imp 5976 89
s 2058
+ 5978 1
= 5979 436
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5977 5984
imp 5985 89
imp 5986 5725
imp 5973 5987
= 534 2553
imp 5989 89
all 5990
imp 5991 89
= 442 2553
imp 5993 89
all 5994
imp 5995 89
s 2553
+ 5997 1
= 5998 436
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
imp 6005 123
imp 5992 6006
all 6007
spec 554 1407 1907
spec 6008 142 6009
spec 5988 127 6010
+ 4307 1
= 6012 1406
imp 6013 89
all 6014
imp 6015 89
= 5964 4307
imp 6017 89
all 6018
imp 6019 89
+ 2789 2553
= 5969 6021
imp 6022 89
all 6023
imp 6024 89
+ 6021 1
= 6026 5
imp 6027 89
all 6028
imp 6029 89
= 5969 5
imp 6031 89
all 6032
imp 6033 89
imp 6030 6034
imp 6025 6035
= 3952 17
imp 6037 89
all 6038
imp 6039 89
= 3952 5
imp 6041 89
all 6042
imp 6043 89
imp 123 6044
imp 6040 6045
all 6046
spec 140 1406 1907
spec 6047 4306 6048
spec 6036 1407 6049
+ 1406 2058
= 6051 4306
spec 6018 2058 1907
= 1 4307
+ 1 2553
= 5969 6055
spec 15 2058 1907
spec 6056 1406 6057
subst 6054 4306 6051 6058 4327
mp 6052 6053 6059
intro 6060
mp 6020 6050 6061
= 4306 1407
imp 4308 6030
spec 125 4306 1907
spec 6064 1407 6065
mp 6063 6066 1907
mp 6016 6062 6067
mp 5968 6011 6068
spec 449 127 1907
mp 5963 6069 6070
mp 5712 5948 6071
mp 5707 5708 6072
intro 6073
dne 6074
= 2557 1675
+ 2294 249
= 6077 247
imp 4821 621
imp 6079 89
imp 6080 89
imp 6078 6081
imp 6082 89
imp 6083 89
imp 6076 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
+ 142 127
+ 6093 51
= 59 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 615
all 6099
= 6094 247
= 17 249
imp 6102 89
imp 6101 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
+ 18 51
* 6111 1
= 6112 1407
+ 795 142
+ 6114 51
= 59 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 1135
all 6120
+ 1239 51
* 6122 5
= 6123 249
= 6115 247
imp 6125 1622
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6124 6133
imp 6121 6134
+ 1075 795
+ 6136 51
= 59 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 1135
all 6142
* 6094 5
= 6144 249
= 6137 247
imp 6146 1622
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6145 6154
imp 6143 6155
all 6156
spec 1634 6111 1907
spec 6157 1 6158
spec 6135 127 6159
mp 6100 6160 1907
= 1406 6123
* 1406 208
* 6123 208
= 6163 6164
* 2058 208
* 6094 17
* 6167 208
= 6166 6168
= 2058 6167
imp 6169 6170
= 3549 236
= 2553 5
imp 6172 6173
all 6174
spec 244 1406 1907
spec 6175 6123 6176
spec 6171 1 6177
* 2058 1
* 6167 1
= 6179 6180
* 2058 1307
= 6182 1
* 1307 1406
* 6123 1307
* 1307 2058
= 6186 1
* 1307 6123
* 1307 6167
= 6189 1
+ 2110 2110
+ 2110 6191
+ 2110 6192
+ 3686 6193
+ 3686 6194
+ 3686 6195
+ 3686 6196
+ 5 6197
+ 5 6198
+ 5 6199
+ 5 6200
* 6167 1307
= 1 6202
= 6202 1
+ 3686 2110
+ 5 6205
* 6206 3446
+ 1099 1094
+ 17 6208
* 6209 3446
= 6210 1
+ 5 5846
+ 5 6212
+ 6213 6197
+ 17 17
+ 17 6215
+ 17 6216
+ 1094 1094
+ 1094 6218
+ 1094 6219
+ 1099 6220
+ 1099 6221
+ 1099 6222
+ 1099 6223
+ 6217 6224
= 6225 1
+ 6212 6197
+ 5 6227
+ 6216 6224
+ 17 6229
= 6230 25
= 6229 1
+ 5846 6197
+ 5 6233
+ 6215 6224
+ 17 6235
= 6236 25
+ 6215 1
+ 17 25
= 6238 6239
+ 127 8
= 174 6241
all 6242
spec 23 5 1907
spec 6243 5 6244
spec 6240 6197 6245
refl 6234
law 6247
subst 6237 6233 6199 6246 6248
+ 6216 1
+ 17 6238
= 6250 6251
spec 6243 5846 6244
spec 6252 6197 6253
subst 6232 6234 6200 6249 6254
refl 6228
law 6256
subst 6231 6227 6200 6255 6257
+ 6217 1
+ 17 6250
= 6259 6260
spec 6243 6212 6244
spec 6261 6197 6262
subst 6226 6228 6201 6258 6263
* 5 3446
* 6205 3446
+ 6265 6266
* 17 3446
* 6208 3446
+ 6268 6269
= 6270 1
+ 6213 6266
+ 6217 6269
= 6273 6259
= 6269 1
+ 3686 3833
+ 3686 6276
+ 6277 6193
+ 1099 3835
+ 1099 6279
+ 6280 6220
= 6281 1
+ 6276 6193
+ 3686 6283
+ 6279 6220
+ 1099 6285
= 6286 3853
= 6285 1
+ 3833 6193
+ 3686 6289
+ 3835 6220
+ 1099 6291
= 6292 3853
+ 3835 1
+ 1099 3853
= 6294 6295
* 127 142
+ 6297 5
+ 6298 1
+ 6297 8
= 6299 6300
all 6301
spec 23 3686 1907
spec 6302 3686 6303
spec 6296 6193 6304
refl 6290
law 6306
subst 6293 6289 6195 6305 6307
+ 6279 1
+ 1099 6294
= 6309 6310
spec 6302 3833 6303
spec 6311 6193 6312
subst 6288 6290 6196 6308 6313
refl 6284
law 6315
subst 6287 6283 6196 6314 6316
+ 6280 1
+ 1099 6309
= 6318 6319
spec 6302 6276 6303
spec 6320 6193 6321
subst 6282 6284 6197 6317 6322
* 3686 3446
* 2110 3446
+ 6324 6325
* 1099 3446
* 1094 3446
+ 6327 6328
= 6329 1
+ 6277 6325
+ 6280 6328
= 6332 6318
= 6328 1
* 2110 51
* 2110 3445
+ 6335 6336
* 1094 51
* 1094 3445
+ 6338 6339
= 6340 1
+ 2110 6336
+ 1094 6339
+ 1094 1
= 6343 6344
= 6339 1
* 2110 3444
+ 6335 6347
* 1094 3444
+ 6338 6349
= 6350 1
+ 2110 6347
+ 1094 6349
= 6353 6344
= 6349 1
+ 6335 6335
+ 6338 6338
= 6357 1
+ 2110 6335
+ 1094 6338
= 6360 6344
spec 53 2110 1907
refl 6359
law 6363
subst 6361 6335 2110 6362 6364
+ 1 6338
= 6357 6366
refl 6356
law 6368
subst 6367 6335 2110 6362 6369
subst 6358 6359 6191 6365 6370
* 1094 290
* 1094 1
+ 6338 6373
= 6372 6374
* 127 795
* 6376 8
* 6376 5
* 6376 1
+ 6378 6379
= 6377 6380
all 6381
spec 74 2110 1907
spec 6382 51 6383
spec 6375 51 6384
subst 6355 6356 6191 6371 6385
refl 6352
law 6387
subst 6354 6347 6191 6386 6388
+ 1 6349
= 6350 6390
refl 6348
law 6392
subst 6391 6335 2110 6362 6393
subst 6351 6352 6192 6389 6394
spec 6375 3444 6384
subst 6346 6348 6192 6395 6396
refl 6342
law 6398
subst 6345 6336 6192 6397 6399
+ 1 6339
= 6340 6401
refl 6337
law 6403
subst 6402 6335 2110 6362 6404
subst 6341 6342 6193 6400 6405
spec 6375 3445 6384
subst 6334 6337 6193 6406 6407
refl 6331
law 6409
subst 6333 6325 6193 6408 6410
+ 1 6328
= 6329 6412
= 6327 1
* 3686 51
* 3686 3445
+ 6415 6416
* 1099 51
* 1099 3445
+ 6418 6419
= 6420 1
+ 3686 6416
+ 1099 6419
= 6423 3853
= 6419 1
* 3686 3444
+ 6415 6426
* 1099 3444
+ 6418 6428
= 6429 1
+ 3686 6426
+ 1099 6428
= 6432 3853
= 6428 1
+ 6415 6415
+ 6418 6418
= 6436 1
+ 3686 6415
+ 1099 6418
= 6439 3853
spec 53 3686 1907
refl 6438
law 6442
subst 6440 6415 3686 6441 6443
+ 1 6418
= 6436 6445
refl 6435
law 6447
subst 6446 6415 3686 6441 6448
subst 6437 6438 3833 6444 6449
* 1099 290
* 1099 1
+ 6418 6452
= 6451 6453
* 6297 8
* 6297 5
* 6297 1
+ 6456 6457
= 6455 6458
all 6459
spec 74 3686 1907
spec 6460 51 6461
spec 6454 51 6462
subst 6434 6435 3833 6450 6463
refl 6431
law 6465
subst 6433 6426 3833 6464 6466
+ 1 6428
= 6429 6468
refl 6427
law 6470
subst 6469 6415 3686 6441 6471
subst 6430 6431 6276 6467 6472
spec 6454 3444 6462
subst 6425 6427 6276 6473 6474
refl 6422
law 6476
subst 6424 6416 6276 6475 6477
+ 1 6419
= 6420 6479
refl 6417
law 6481
subst 6480 6415 3686 6441 6482
subst 6421 6422 6277 6478 6483
spec 6454 3445 6462
subst 6414 6417 6277 6484 6485
refl 6326
law 6487
subst 6413 6324 6277 6486 6488
subst 6330 6331 6278 6411 6489
* 6208 1
+ 6452 6373
= 6491 6492
* 6298 1
+ 6457 59
= 6494 6495
all 6496
spec 80 3686 1907
spec 6497 2110 6498
spec 6493 3446 6499
subst 6275 6326 6278 6490 6500
subst 6275 6278 6197 6323 6501
refl 6272
law 6503
subst 6274 6266 6197 6502 6504
+ 1 6269
= 6270 6506
= 6268 1
* 5 3445
+ 5809 6509
* 17 3445
+ 5875 6511
= 6512 1
+ 5 6509
+ 17 6511
= 6515 25
= 6511 1
+ 5809 5806
+ 5875 5873
= 6519 1
+ 5 5806
+ 17 5873
= 6522 25
refl 6521
law 6524
subst 6523 5806 5846 5900 6525
+ 1 5873
= 6519 6527
refl 6518
law 6529
subst 6528 5809 5 5880 6530
subst 6520 6521 6212 6526 6531
spec 5892 3444 5898
subst 6517 6518 6212 6532 6533
refl 6514
law 6535
subst 6516 6509 6212 6534 6536
+ 1 6511
= 6512 6538
refl 6510
law 6540
subst 6539 5809 5 5880 6541
subst 6513 6514 6213 6537 6542
spec 5892 3445 5898
subst 6508 6510 6213 6543 6544
refl 6267
law 6546
subst 6507 6265 6213 6545 6547
subst 6271 6272 6214 6505 6548
* 6209 1
+ 70 6491
= 6550 6551
* 150 1
+ 400 59
= 6553 6554
all 6555
spec 80 5 1907
spec 6556 6205 6557
spec 6552 3446 6558
subst 6211 6267 6214 6549 6559
subst 6211 6214 6201 6264 6560
* 6206 1307
* 6209 1307
= 6563 6550
refl 6562
law 6565
subst 6564 1307 3446 3534 6566
= 6202 3683
= 6167 1
+ 51 1220
* 6570 5
+ 127 142
+ 51 6572
* 6573 17
= 6574 1
* 1220 5
+ 3800 6576
* 6572 17
+ 4419 6578
= 6579 1
+ 5 6576
+ 17 6578
= 6582 25
= 6578 1
+ 69 163
+ 898 161
= 6586 1
+ 3686 163
+ 1099 161
= 6589 3853
* 1 142
= 831 6591
spec 66 127 1907
spec 6592 5 6593
refl 6588
law 6595
subst 6590 163 2110 6594 6596
+ 1 161
= 6586 6598
refl 6585
law 6600
subst 6599 69 3686 3742 6601
subst 6587 6588 6205 6597 6602
* 6572 1
+ 400 831
= 6604 6605
+ 142 5
* 6607 1
+ 831 59
= 6608 6609
all 6610
spec 80 17 1907
spec 6611 127 6612
spec 6606 5 6613
subst 6584 6585 6205 6603 6614
refl 6581
law 6616
subst 6583 6576 6205 6615 6617
+ 1 6578
= 6579 6619
refl 6577
law 6621
subst 6620 3800 5 5855 6622
subst 6580 6581 6206 6618 6623
* 6573 1
+ 55 6604
= 6625 6626
spec 3823 1220 3824
spec 6627 5 6628
subst 6575 6577 6206 6624 6629
= 6167 1775
= 6094 1
+ 1220 51
+ 6572 51
= 6634 1
+ 51 127
+ 17 6636
+ 127 290
+ 51 128
= 6638 6639
+ 142 8
+ 5 143
= 6641 6642
all 6643
spec 34 17 1907
spec 6644 51 6645
spec 6640 127 6646
+ 127 51
+ 17 6648
+ 142 51
+ 127 6650
= 6651 128
+ 1 142
= 143 6653
spec 15 127 1907
spec 6654 51 6655
refl 6649
law 6657
subst 6652 6648 6636 6656 6658
+ 6572 1
+ 127 143
= 6660 6661
+ 6607 1
= 6663 6641
all 6664
spec 23 17 1907
spec 6665 127 6666
spec 6662 51 6667
subst 6635 6649 6637 6659 6668
subst 6635 6637 6570 6647 6669
+ 1 51
= 6094 6671
spec 6654 17 6655
refl 6122
law 6674
subst 6672 1239 1220 6673 6675
subst 6632 6633 6570 6670 6676
refl 6123
law 6678
subst 6631 6122 6570 6677 6679
subst 6569 6571 6206 6630 6680
refl 6185
law 6682
subst 6568 6123 6206 6681 6683
subst 6204 6562 6207 6567 6684
subst 6204 6207 6201 6561 6685
subst 6203 6185 6201 6686 6683
* 3446 6206
* 3446 6209
= 6689 1
+ 3686 6192
+ 3686 6691
+ 3686 6692
+ 5 6693
+ 5 6694
+ 5 6695
+ 6206 6696
+ 1099 6219
+ 1099 6698
+ 1099 6699
+ 17 6700
+ 17 6701
+ 17 6702
+ 6209 6703
= 6704 1
+ 6205 6696
+ 5 6706
+ 6208 6703
+ 17 6708
= 6709 25
= 6708 1
+ 5 6196
+ 5 6712
+ 5 6713
+ 3686 6714
+ 17 6223
+ 17 6716
+ 17 6717
+ 1099 6718
= 6719 1
+ 3686 6713
+ 5 6721
+ 1099 6717
+ 17 6723
= 6724 25
= 6723 1
+ 3686 6712
+ 5 6727
+ 1099 6716
+ 17 6729
= 6730 25
+ 1099 25
+ 17 3853
= 6732 6733
+ 6297 1
+ 5 6735
= 6300 6736
all 6737
spec 34 3686 1907
spec 6738 5 6739
spec 6734 6196 6740
refl 6728
law 6742
subst 6731 6727 6198 6741 6743
spec 6734 6712 6740
subst 6726 6728 6199 6744 6745
refl 6722
law 6747
subst 6725 6721 6199 6746 6748
spec 6734 6713 6740
subst 6720 6722 6200 6749 6750
+ 2110 6696
+ 3686 6752
+ 1094 6703
+ 1099 6754
= 6755 3853
= 6754 1
+ 2110 6695
+ 5 6758
+ 1094 6702
+ 17 6760
= 6761 25
= 6760 1
+ 2110 6694
+ 5 6764
+ 1094 6701
+ 17 6766
= 6767 25
= 6766 1
+ 2110 6693
+ 5 6770
+ 1094 6700
+ 17 6772
= 6773 25
= 6772 1
+ 2110 6692
+ 3686 6776
+ 1094 6699
+ 1099 6778
= 6779 3853
= 6778 1
+ 2110 6691
+ 3686 6782
+ 1094 6698
+ 1099 6784
= 6785 3853
+ 1094 3853
+ 1099 6344
= 6787 6788
+ 6376 8
+ 6376 1
+ 5 6791
= 6790 6792
all 6793
spec 34 2110 1907
spec 6794 3686 6795
spec 6789 6192 6796
refl 6783
law 6798
subst 6786 6782 6194 6797 6799
spec 6789 6691 6796
subst 6781 6783 6195 6800 6801
refl 6777
law 6803
subst 6780 6776 6195 6802 6804
spec 6789 6692 6796
subst 6775 6777 6196 6805 6806
refl 6771
law 6808
subst 6774 6770 6196 6807 6809
+ 1094 25
+ 17 6344
= 6811 6812
spec 6794 5 6795
spec 6813 6693 6814
subst 6769 6771 6712 6810 6815
refl 6765
law 6817
subst 6768 6764 6712 6816 6818
spec 6813 6694 6814
subst 6763 6765 6713 6819 6820
refl 6759
law 6822
subst 6762 6758 6713 6821 6823
spec 6813 6695 6814
subst 6757 6759 6714 6824 6825
refl 6753
law 6827
subst 6756 6752 6714 6826 6828
+ 6208 1
= 6830 6788
spec 6302 2110 6303
spec 6831 6696 6832
subst 6711 6753 6715 6829 6833
subst 6711 6715 6200 6751 6834
refl 6707
law 6836
subst 6710 6706 6200 6835 6837
+ 6209 1
+ 17 6830
= 6839 6840
spec 6243 6205 6244
spec 6841 6696 6842
subst 6705 6707 6201 6838 6843
* 51 6206
* 3445 6206
+ 6845 6846
* 51 6209
* 3445 6209
+ 6848 6849
= 6850 1
+ 6206 6846
+ 6209 6849
= 6853 6839
= 6849 1
+ 3686 6191
+ 3686 6856
+ 5 6857
+ 5 6858
+ 6206 6859
+ 1099 6218
+ 1099 6861
+ 17 6862
+ 17 6863
+ 6209 6864
= 6865 1
+ 6205 6859
+ 5 6867
+ 6208 6864
+ 17 6869
= 6870 25
= 6869 1
+ 5 6692
+ 5 6873
+ 3686 6874
+ 17 6699
+ 17 6876
+ 1099 6877
= 6878 1
+ 3686 6873
+ 5 6880
+ 1099 6876
+ 17 6882
= 6883 25
spec 6734 6692 6740
refl 6881
law 6886
subst 6884 6880 6694 6885 6887
spec 6734 6873 6740
subst 6879 6881 6695 6888 6889
+ 2110 6859
+ 3686 6891
+ 1094 6864
+ 1099 6893
= 6894 3853
= 6893 1
+ 2110 6858
+ 5 6897
+ 1094 6863
+ 17 6899
= 6900 25
= 6899 1
+ 2110 6857
+ 5 6903
+ 1094 6862
+ 17 6905
= 6906 25
= 6905 1
+ 2110 6856
+ 3686 6909
+ 1094 6861
+ 1099 6911
= 6912 3853
spec 6789 6191 6796
refl 6910
law 6915
subst 6913 6909 6691 6914 6916
spec 6789 6856 6796
subst 6908 6910 6692 6917 6918
refl 6904
law 6920
subst 6907 6903 6692 6919 6921
spec 6813 6857 6814
subst 6902 6904 6873 6922 6923
refl 6898
law 6925
subst 6901 6897 6873 6924 6926
spec 6813 6858 6814
subst 6896 6898 6874 6927 6928
refl 6892
law 6930
subst 6895 6891 6874 6929 6931
spec 6831 6859 6832
subst 6872 6892 6875 6932 6933
subst 6872 6875 6695 6890 6934
refl 6868
law 6936
subst 6871 6867 6695 6935 6937
spec 6841 6859 6842
subst 6866 6868 6696 6938 6939
* 3444 6206
+ 6845 6941
* 3444 6209
+ 6848 6943
= 6944 1
+ 6206 6941
+ 6209 6943
= 6947 6839
= 6943 1
+ 6206 6206
+ 6209 6209
= 6951 1
+ 6205 6206
+ 5 6953
+ 6208 6209
+ 17 6955
= 6956 25
= 6955 1
+ 5 6856
+ 3686 6959
spec 6734 6856 6740
+ 2110 6206
+ 3686 6962
+ 1094 6209
+ 1099 6964
= 6965 3853
= 6964 1
+ 2110 6205
+ 5 6968
+ 1094 6208
+ 17 6970
= 6971 25
spec 6789 2110 6796
refl 6969
law 6974
subst 6972 6968 6856 6973 6975
spec 6813 6205 6814
subst 6967 6969 6959 6976 6977
refl 6963
law 6979
subst 6966 6962 6959 6978 6980
spec 6831 6206 6832
subst 6958 6963 6960 6981 6982
subst 6958 6960 6858 6961 6983
refl 6954
law 6985
subst 6957 6953 6858 6984 6986
spec 6841 6206 6842
subst 6952 6954 6859 6987 6988
+ 6845 6845
+ 6848 6848
= 6991 1
+ 6206 6845
+ 6209 6848
= 6994 6839
= 6848 1
* 51 6205
+ 3800 6997
* 51 6208
+ 4419 6999
= 7000 1
+ 5 6997
+ 17 6999
= 7003 25
= 6999 1
* 51 2110
+ 3871 7006
* 51 1094
+ 3873 7008
= 7009 1
+ 3686 7006
+ 1099 7008
= 7012 3853
spec 56 2110 1907
refl 7011
law 7015
subst 7013 7006 2110 7014 7016
+ 1 7008
= 7009 7018
refl 7007
law 7020
subst 7019 3871 3686 3879 7021
subst 7010 7011 6205 7017 7022
* 51 3853
+ 3873 55
= 7024 7025
spec 3803 3686 3804
spec 7026 2110 7027
subst 7005 7007 6205 7023 7028
refl 7002
law 7030
subst 7004 6997 6205 7029 7031
+ 1 6999
= 7000 7033
refl 6998
law 7035
subst 7034 3800 5 5855 7036
subst 7001 7002 6206 7032 7037
* 51 25
+ 4419 55
= 7039 7040
spec 3803 5 3804
spec 7041 6205 7042
subst 6996 6998 6206 7038 7043
refl 6993
law 7045
subst 6995 6845 6206 7044 7046
+ 1 6848
= 6991 7048
refl 6990
law 7050
subst 7049 6845 6206 7044 7051
subst 6992 6993 6950 7047 7052
spec 3819 6206 3825
subst 6949 6990 6950 7053 7054
subst 6949 6950 6859 6989 7055
refl 6946
law 7057
subst 6948 6941 6859 7056 7058
+ 1 6943
= 6944 7060
refl 6942
law 7062
subst 7061 6845 6206 7044 7063
subst 6945 6946 6860 7059 7064
* 3445 1
+ 55 3817
= 7066 7067
spec 3823 3444 3824
spec 7068 6206 7069
subst 6855 6942 6860 7065 7070
subst 6855 6860 6696 6940 7071
refl 6852
law 7073
subst 6854 6846 6696 7072 7074
+ 1 6849
= 6850 7076
refl 6847
law 7078
subst 7077 6845 6206 7044 7079
subst 6851 6852 6697 7075 7080
* 3446 1
+ 55 7066
= 7082 7083
spec 3823 3445 3824
spec 7084 6206 7085
subst 6690 6847 6697 7081 7086
subst 6690 6697 6201 6844 7087
* 3446 6123
* 3446 6167
= 7090 7082
refl 7089
law 7092
subst 7091 6123 6206 6681 7093
* 1 6167
= 6189 7095
refl 6188
law 7097
subst 7096 1307 3446 3534 7098
subst 6190 7089 6688 7094 7099
subst 6190 6688 6201 7088 7100
subst 6190 6201 6185 6687 7101
+ 2553 6184
+ 2553 6188
= 7103 7104
+ 1 6186
+ 1 6189
= 7106 7107
= 6186 6189
imp 7108 7109
* 1307 2553
+ 1 7111
= 7112 13
= 7111 5
imp 7113 7114
all 7115
spec 46 6184 1907
spec 7116 6188 7117
spec 7110 2553 7118
+ 2789 6186
= 7120 1
+ 2553 2789
= 4588 1
= 4464 1
= 2553 1
* 5731 5731
+ 5747 51
* 7127 7127
= 7128 1
* 326 150
+ 7130 51
* 7131 7131
* 326 148
+ 7133 51
* 7134 7134
= 7135 1
+ 127 150
+ 7137 51
* 7138 5
* 1307 7139
+ 7128 7140
+ 142 148
+ 7142 51
* 7143 17
* 1307 7144
+ 249 7145
+ 2789 6189
= 7146 7147
+ 5761 51
= 1 7149
refl 7127
law 7151
subst 7150 7127 1075 1907 7152
+ 143 51
* 7154 17
* 1307 7155
+ 2789 7156
= 7157 7147
= 1 148
refl 150
law 7160
subst 7159 150 17 1907 7161
refl 7104
law 7163
subst 7158 17 150 7162 7164
subst 7148 1075 7127 7153 7165
+ 1407 1407
+ 1407 7167
+ 1407 7168
+ 127 7169
+ 127 7170
+ 127 7171
+ 127 7172
+ 2110 7173
+ 2110 7174
+ 2110 7175
+ 2110 7176
+ 2110 7177
+ 2110 7178
+ 2110 7179
+ 2110 7180
+ 247 7181
+ 247 7182
+ 247 7183
+ 247 7184
+ 5 7185
+ 5 7186
+ 5 7187
+ 5 7188
+ 51 7189
* 7149 7149
+ 7191 7145
= 1 7192
= 7192 1
+ 51 7173
+ 2110 6193
+ 2110 7196
+ 2110 7197
+ 2110 7198
+ 247 7199
+ 247 7200
+ 247 7201
+ 247 7202
+ 5 7203
+ 5 7204
+ 5 7205
+ 5 7206
+ 7195 7207
+ 1406 1406
+ 1406 7209
+ 1406 7210
+ 142 7211
+ 142 7212
+ 142 7213
+ 142 7214
+ 51 7215
+ 1094 6220
+ 1094 7217
+ 1094 7218
+ 1094 7219
+ 246 7220
+ 246 7221
+ 246 7222
+ 246 7223
+ 17 7224
+ 17 7225
+ 17 7226
+ 17 7227
+ 7216 7228
= 7229 1
+ 7173 7207
+ 51 7231
+ 7215 7228
+ 51 7233
= 7234 290
= 7233 1
+ 2110 7172
+ 2110 7237
+ 2110 7238
+ 2110 7239
+ 2110 7240
+ 2110 7241
+ 2110 7242
+ 2110 7243
+ 247 7244
+ 247 7245
+ 247 7246
+ 247 7247
+ 5 7248
+ 5 7249
+ 5 7250
+ 5 7251
+ 127 7252
+ 1094 7214
+ 1094 7254
+ 1094 7255
+ 1094 7256
+ 1094 7257
+ 1094 7258
+ 1094 7259
+ 1094 7260
+ 246 7261
+ 246 7262
+ 246 7263
+ 246 7264
+ 17 7265
+ 17 7266
+ 17 7267
+ 17 7268
+ 142 7269
= 7270 1
+ 127 7251
+ 5 7272
+ 142 7268
+ 17 7274
= 7275 25
= 7274 1
+ 127 7250
+ 5 7278
+ 142 7267
+ 17 7280
= 7281 25
= 7280 1
+ 127 7249
+ 5 7284
+ 142 7266
+ 17 7286
= 7287 25
= 7286 1
+ 127 7248
+ 5 7290
+ 142 7265
+ 17 7292
= 7293 25
= 7292 1
+ 127 7247
+ 247 7296
+ 142 7264
+ 246 7298
= 7299 534
= 7298 1
+ 127 7246
+ 247 7302
+ 142 7263
+ 246 7304
= 7305 534
= 7304 1
+ 127 7245
+ 247 7308
+ 142 7262
+ 246 7310
= 7311 534
= 7310 1
+ 127 7244
+ 247 7314
+ 142 7261
+ 246 7316
= 7317 534
= 7316 1
+ 127 7243
+ 2110 7320
+ 142 7260
+ 1094 7322
= 7323 6344
= 7322 1
+ 127 7242
+ 2110 7326
+ 142 7259
+ 1094 7328
= 7329 6344
= 7328 1
+ 127 7241
+ 2110 7332
+ 142 7258
+ 1094 7334
= 7335 6344
= 7334 1
+ 127 7240
+ 2110 7338
+ 142 7257
+ 1094 7340
= 7341 6344
= 7340 1
+ 127 7239
+ 2110 7344
+ 142 7256
+ 1094 7346
= 7347 6344
= 7346 1
+ 127 7238
+ 2110 7350
+ 142 7255
+ 1094 7352
= 7353 6344
= 7352 1
+ 127 7237
+ 2110 7356
+ 142 7254
+ 1094 7358
= 7359 6344
+ 142 6344
+ 1094 143
= 7361 7362
+ 795 8
+ 5 4380
= 7364 7365
all 7366
spec 34 127 1907
spec 7367 2110 7368
spec 7363 7172 7369
refl 7357
law 7371
subst 7360 7356 7174 7370 7372
spec 7363 7237 7369
subst 7355 7357 7175 7373 7374
refl 7351
law 7376
subst 7354 7350 7175 7375 7377
spec 7363 7238 7369
subst 7349 7351 7176 7378 7379
refl 7345
law 7381
subst 7348 7344 7176 7380 7382
spec 7363 7239 7369
subst 7343 7345 7177 7383 7384
refl 7339
law 7386
subst 7342 7338 7177 7385 7387
spec 7363 7240 7369
subst 7337 7339 7178 7388 7389
refl 7333
law 7391
subst 7336 7332 7178 7390 7392
spec 7363 7241 7369
subst 7331 7333 7179 7393 7394
refl 7327
law 7396
subst 7330 7326 7179 7395 7397
spec 7363 7242 7369
subst 7325 7327 7180 7398 7399
refl 7321
law 7401
subst 7324 7320 7180 7400 7402
spec 7363 7243 7369
subst 7319 7321 7181 7403 7404
refl 7315
law 7406
subst 7318 7314 7181 7405 7407
+ 142 534
+ 246 143
= 7409 7410
spec 7367 247 7368
spec 7411 7244 7412
subst 7313 7315 7182 7408 7413
refl 7309
law 7415
subst 7312 7308 7182 7414 7416
spec 7411 7245 7412
subst 7307 7309 7183 7417 7418
refl 7303
law 7420
subst 7306 7302 7183 7419 7421
spec 7411 7246 7412
subst 7301 7303 7184 7422 7423
refl 7297
law 7425
subst 7300 7296 7184 7424 7426
spec 7411 7247 7412
subst 7295 7297 7185 7427 7428
refl 7291
law 7430
subst 7294 7290 7185 7429 7431
+ 142 25
+ 17 143
= 7433 7434
spec 7367 5 7368
spec 7435 7248 7436
subst 7289 7291 7186 7432 7437
refl 7285
law 7439
subst 7288 7284 7186 7438 7440
spec 7435 7249 7436
subst 7283 7285 7187 7441 7442
refl 7279
law 7444
subst 7282 7278 7187 7443 7445
spec 7435 7250 7436
subst 7277 7279 7188 7446 7447
refl 7273
law 7449
subst 7276 7272 7188 7448 7450
spec 7435 7251 7436
subst 7271 7273 7189 7451 7452
+ 7172 7207
+ 127 7454
+ 7214 7228
+ 142 7456
= 7457 143
= 7456 1
+ 2110 7171
+ 2110 7460
+ 2110 7461
+ 2110 7462
+ 2110 7463
+ 2110 7464
+ 2110 7465
+ 2110 7466
+ 247 7467
+ 247 7468
+ 247 7469
+ 247 7470
+ 5 7471
+ 5 7472
+ 5 7473
+ 5 7474
+ 127 7475
+ 1094 7213
+ 1094 7477
+ 1094 7478
+ 1094 7479
+ 1094 7480
+ 1094 7481
+ 1094 7482
+ 1094 7483
+ 246 7484
+ 246 7485
+ 246 7486
+ 246 7487
+ 17 7488
+ 17 7489
+ 17 7490
+ 17 7491
+ 142 7492
= 7493 1
+ 127 7474
+ 5 7495
+ 142 7491
+ 17 7497
= 7498 25
= 7497 1
+ 127 7473
+ 5 7501
+ 142 7490
+ 17 7503
= 7504 25
= 7503 1
+ 127 7472
+ 5 7507
+ 142 7489
+ 17 7509
= 7510 25
= 7509 1
+ 127 7471
+ 5 7513
+ 142 7488
+ 17 7515
= 7516 25
= 7515 1
+ 127 7470
+ 247 7519
+ 142 7487
+ 246 7521
= 7522 534
= 7521 1
+ 127 7469
+ 247 7525
+ 142 7486
+ 246 7527
= 7528 534
= 7527 1
+ 127 7468
+ 247 7531
+ 142 7485
+ 246 7533
= 7534 534
= 7533 1
+ 127 7467
+ 247 7537
+ 142 7484
+ 246 7539
= 7540 534
= 7539 1
+ 127 7466
+ 2110 7543
+ 142 7483
+ 1094 7545
= 7546 6344
= 7545 1
+ 127 7465
+ 2110 7549
+ 142 7482
+ 1094 7551
= 7552 6344
= 7551 1
+ 127 7464
+ 2110 7555
+ 142 7481
+ 1094 7557
= 7558 6344
= 7557 1
+ 127 7463
+ 2110 7561
+ 142 7480
+ 1094 7563
= 7564 6344
= 7563 1
+ 127 7462
+ 2110 7567
+ 142 7479
+ 1094 7569
= 7570 6344
= 7569 1
+ 127 7461
+ 2110 7573
+ 142 7478
+ 1094 7575
= 7576 6344
= 7575 1
+ 127 7460
+ 2110 7579
+ 142 7477
+ 1094 7581
= 7582 6344
spec 7363 7171 7369
refl 7580
law 7585
subst 7583 7579 7237 7584 7586
spec 7363 7460 7369
subst 7578 7580 7238 7587 7588
refl 7574
law 7590
subst 7577 7573 7238 7589 7591
spec 7363 7461 7369
subst 7572 7574 7239 7592 7593
refl 7568
law 7595
subst 7571 7567 7239 7594 7596
spec 7363 7462 7369
subst 7566 7568 7240 7597 7598
refl 7562
law 7600
subst 7565 7561 7240 7599 7601
spec 7363 7463 7369
subst 7560 7562 7241 7602 7603
refl 7556
law 7605
subst 7559 7555 7241 7604 7606
spec 7363 7464 7369
subst 7554 7556 7242 7607 7608
refl 7550
law 7610
subst 7553 7549 7242 7609 7611
spec 7363 7465 7369
subst 7548 7550 7243 7612 7613
refl 7544
law 7615
subst 7547 7543 7243 7614 7616
spec 7363 7466 7369
subst 7542 7544 7244 7617 7618
refl 7538
law 7620
subst 7541 7537 7244 7619 7621
spec 7411 7467 7412
subst 7536 7538 7245 7622 7623
refl 7532
law 7625
subst 7535 7531 7245 7624 7626
spec 7411 7468 7412
subst 7530 7532 7246 7627 7628
refl 7526
law 7630
subst 7529 7525 7246 7629 7631
spec 7411 7469 7412
subst 7524 7526 7247 7632 7633
refl 7520
law 7635
subst 7523 7519 7247 7634 7636
spec 7411 7470 7412
subst 7518 7520 7248 7637 7638
refl 7514
law 7640
subst 7517 7513 7248 7639 7641
spec 7435 7471 7436
subst 7512 7514 7249 7642 7643
refl 7508
law 7645
subst 7511 7507 7249 7644 7646
spec 7435 7472 7436
subst 7506 7508 7250 7647 7648
refl 7502
law 7650
subst 7505 7501 7250 7649 7651
spec 7435 7473 7436
subst 7500 7502 7251 7652 7653
refl 7496
law 7655
subst 7499 7495 7251 7654 7656
spec 7435 7474 7436
subst 7494 7496 7252 7657 7658
+ 7171 7207
+ 127 7660
+ 7213 7228
+ 142 7662
= 7663 143
= 7662 1
+ 2110 7170
+ 2110 7666
+ 2110 7667
+ 2110 7668
+ 2110 7669
+ 2110 7670
+ 2110 7671
+ 2110 7672
+ 247 7673
+ 247 7674
+ 247 7675
+ 247 7676
+ 5 7677
+ 5 7678
+ 5 7679
+ 5 7680
+ 127 7681
+ 1094 7212
+ 1094 7683
+ 1094 7684
+ 1094 7685
+ 1094 7686
+ 1094 7687
+ 1094 7688
+ 1094 7689
+ 246 7690
+ 246 7691
+ 246 7692
+ 246 7693
+ 17 7694
+ 17 7695
+ 17 7696
+ 17 7697
+ 142 7698
= 7699 1
+ 127 7680
+ 5 7701
+ 142 7697
+ 17 7703
= 7704 25
= 7703 1
+ 127 7679
+ 5 7707
+ 142 7696
+ 17 7709
= 7710 25
= 7709 1
+ 127 7678
+ 5 7713
+ 142 7695
+ 17 7715
= 7716 25
= 7715 1
+ 127 7677
+ 5 7719
+ 142 7694
+ 17 7721
= 7722 25
= 7721 1
+ 127 7676
+ 247 7725
+ 142 7693
+ 246 7727
= 7728 534
= 7727 1
+ 127 7675
+ 247 7731
+ 142 7692
+ 246 7733
= 7734 534
= 7733 1
+ 127 7674
+ 247 7737
+ 142 7691
+ 246 7739
= 7740 534
= 7739 1
+ 127 7673
+ 247 7743
+ 142 7690
+ 246 7745
= 7746 534
= 7745 1
+ 127 7672
+ 2110 7749
+ 142 7689
+ 1094 7751
= 7752 6344
= 7751 1
+ 127 7671
+ 2110 7755
+ 142 7688
+ 1094 7757
= 7758 6344
= 7757 1
+ 127 7670
+ 2110 7761
+ 142 7687
+ 1094 7763
= 7764 6344
= 7763 1
+ 127 7669
+ 2110 7767
+ 142 7686
+ 1094 7769
= 7770 6344
= 7769 1
+ 127 7668
+ 2110 7773
+ 142 7685
+ 1094 7775
= 7776 6344
= 7775 1
+ 127 7667
+ 2110 7779
+ 142 7684
+ 1094 7781
= 7782 6344
= 7781 1
+ 127 7666
+ 2110 7785
+ 142 7683
+ 1094 7787
= 7788 6344
spec 7363 7170 7369
refl 7786
law 7791
subst 7789 7785 7460 7790 7792
spec 7363 7666 7369
subst 7784 7786 7461 7793 7794
refl 7780
law 7796
subst 7783 7779 7461 7795 7797
spec 7363 7667 7369
subst 7778 7780 7462 7798 7799
refl 7774
law 7801
subst 7777 7773 7462 7800 7802
spec 7363 7668 7369
subst 7772 7774 7463 7803 7804
refl 7768
law 7806
subst 7771 7767 7463 7805 7807
spec 7363 7669 7369
subst 7766 7768 7464 7808 7809
refl 7762
law 7811
subst 7765 7761 7464 7810 7812
spec 7363 7670 7369
subst 7760 7762 7465 7813 7814
refl 7756
law 7816
subst 7759 7755 7465 7815 7817
spec 7363 7671 7369
subst 7754 7756 7466 7818 7819
refl 7750
law 7821
subst 7753 7749 7466 7820 7822
spec 7363 7672 7369
subst 7748 7750 7467 7823 7824
refl 7744
law 7826
subst 7747 7743 7467 7825 7827
spec 7411 7673 7412
subst 7742 7744 7468 7828 7829
refl 7738
law 7831
subst 7741 7737 7468 7830 7832
spec 7411 7674 7412
subst 7736 7738 7469 7833 7834
refl 7732
law 7836
subst 7735 7731 7469 7835 7837
spec 7411 7675 7412
subst 7730 7732 7470 7838 7839
refl 7726
law 7841
subst 7729 7725 7470 7840 7842
spec 7411 7676 7412
subst 7724 7726 7471 7843 7844
refl 7720
law 7846
subst 7723 7719 7471 7845 7847
spec 7435 7677 7436
subst 7718 7720 7472 7848 7849
refl 7714
law 7851
subst 7717 7713 7472 7850 7852
spec 7435 7678 7436
subst 7712 7714 7473 7853 7854
refl 7708
law 7856
subst 7711 7707 7473 7855 7857
spec 7435 7679 7436
subst 7706 7708 7474 7858 7859
refl 7702
law 7861
subst 7705 7701 7474 7860 7862
spec 7435 7680 7436
subst 7700 7702 7475 7863 7864
+ 7170 7207
+ 127 7866
+ 7212 7228
+ 142 7868
= 7869 143
= 7868 1
+ 2110 7169
+ 2110 7872
+ 2110 7873
+ 2110 7874
+ 2110 7875
+ 2110 7876
+ 2110 7877
+ 2110 7878
+ 247 7879
+ 247 7880
+ 247 7881
+ 247 7882
+ 5 7883
+ 5 7884
+ 5 7885
+ 5 7886
+ 127 7887
+ 1094 7211
+ 1094 7889
+ 1094 7890
+ 1094 7891
+ 1094 7892
+ 1094 7893
+ 1094 7894
+ 1094 7895
+ 246 7896
+ 246 7897
+ 246 7898
+ 246 7899
+ 17 7900
+ 17 7901
+ 17 7902
+ 17 7903
+ 142 7904
= 7905 1
+ 127 7886
+ 5 7907
+ 142 7903
+ 17 7909
= 7910 25
= 7909 1
+ 127 7885
+ 5 7913
+ 142 7902
+ 17 7915
= 7916 25
= 7915 1
+ 127 7884
+ 5 7919
+ 142 7901
+ 17 7921
= 7922 25
= 7921 1
+ 127 7883
+ 5 7925
+ 142 7900
+ 17 7927
= 7928 25
= 7927 1
+ 127 7882
+ 247 7931
+ 142 7899
+ 246 7933
= 7934 534
= 7933 1
+ 127 7881
+ 247 7937
+ 142 7898
+ 246 7939
= 7940 534
= 7939 1
+ 127 7880
+ 247 7943
+ 142 7897
+ 246 7945
= 7946 534
= 7945 1
+ 127 7879
+ 247 7949
+ 142 7896
+ 246 7951
= 7952 534
= 7951 1
+ 127 7878
+ 2110 7955
+ 142 7895
+ 1094 7957
= 7958 6344
= 7957 1
+ 127 7877
+ 2110 7961
+ 142 7894
+ 1094 7963
= 7964 6344
= 7963 1
+ 127 7876
+ 2110 7967
+ 142 7893
+ 1094 7969
= 7970 6344
= 7969 1
+ 127 7875
+ 2110 7973
+ 142 7892
+ 1094 7975
= 7976 6344
= 7975 1
+ 127 7874
+ 2110 7979
+ 142 7891
+ 1094 7981
= 7982 6344
= 7981 1
+ 127 7873
+ 2110 7985
+ 142 7890
+ 1094 7987
= 7988 6344
= 7987 1
+ 127 7872
+ 2110 7991
+ 142 7889
+ 1094 7993
= 7994 6344
spec 7363 7169 7369
refl 7992
law 7997
subst 7995 7991 7666 7996 7998
spec 7363 7872 7369
subst 7990 7992 7667 7999 8000
refl 7986
law 8002
subst 7989 7985 7667 8001 8003
spec 7363 7873 7369
subst 7984 7986 7668 8004 8005
refl 7980
law 8007
subst 7983 7979 7668 8006 8008
spec 7363 7874 7369
subst 7978 7980 7669 8009 8010
refl 7974
law 8012
subst 7977 7973 7669 8011 8013
spec 7363 7875 7369
subst 7972 7974 7670 8014 8015
refl 7968
law 8017
subst 7971 7967 7670 8016 8018
spec 7363 7876 7369
subst 7966 7968 7671 8019 8020
refl 7962
law 8022
subst 7965 7961 7671 8021 8023
spec 7363 7877 7369
subst 7960 7962 7672 8024 8025
refl 7956
law 8027
subst 7959 7955 7672 8026 8028
spec 7363 7878 7369
subst 7954 7956 7673 8029 8030
refl 7950
law 8032
subst 7953 7949 7673 8031 8033
spec 7411 7879 7412
subst 7948 7950 7674 8034 8035
refl 7944
law 8037
subst 7947 7943 7674 8036 8038
spec 7411 7880 7412
subst 7942 7944 7675 8039 8040
refl 7938
law 8042
subst 7941 7937 7675 8041 8043
spec 7411 7881 7412
subst 7936 7938 7676 8044 8045
refl 7932
law 8047
subst 7935 7931 7676 8046 8048
spec 7411 7882 7412
subst 7930 7932 7677 8049 8050
refl 7926
law 8052
subst 7929 7925 7677 8051 8053
spec 7435 7883 7436
subst 7924 7926 7678 8054 8055
refl 7920
law 8057
subst 7923 7919 7678 8056 8058
spec 7435 7884 7436
subst 7918 7920 7679 8059 8060
refl 7914
law 8062
subst 7917 7913 7679 8061 8063
spec 7435 7885 7436
subst 7912 7914 7680 8064 8065
refl 7908
law 8067
subst 7911 7907 7680 8066 8068
spec 7435 7886 7436
subst 7906 7908 7681 8069 8070
+ 7169 7207
+ 127 8072
+ 7211 7228
+ 142 8074
= 8075 143
= 8074 1
+ 2110 7168
+ 2110 8078
+ 2110 8079
+ 2110 8080
+ 2110 8081
+ 2110 8082
+ 2110 8083
+ 2110 8084
+ 247 8085
+ 247 8086
+ 247 8087
+ 247 8088
+ 5 8089
+ 5 8090
+ 5 8091
+ 5 8092
+ 1407 8093
+ 1094 7210
+ 1094 8095
+ 1094 8096
+ 1094 8097
+ 1094 8098
+ 1094 8099
+ 1094 8100
+ 1094 8101
+ 246 8102
+ 246 8103
+ 246 8104
+ 246 8105
+ 17 8106
+ 17 8107
+ 17 8108
+ 17 8109
+ 1406 8110
= 8111 1
+ 1407 8092
+ 5 8113
+ 1406 8109
+ 17 8115
= 8116 25
= 8115 1
+ 1407 8091
+ 5 8119
+ 1406 8108
+ 17 8121
= 8122 25
= 8121 1
+ 1407 8090
+ 5 8125
+ 1406 8107
+ 17 8127
= 8128 25
= 8127 1
+ 1407 8089
+ 5 8131
+ 1406 8106
+ 17 8133
= 8134 25
= 8133 1
+ 1407 8088
+ 247 8137
+ 1406 8105
+ 246 8139
= 8140 534
= 8139 1
+ 1407 8087
+ 247 8143
+ 1406 8104
+ 246 8145
= 8146 534
= 8145 1
+ 1407 8086
+ 247 8149
+ 1406 8103
+ 246 8151
= 8152 534
= 8151 1
+ 1407 8085
+ 247 8155
+ 1406 8102
+ 246 8157
= 8158 534
= 8157 1
+ 1407 8084
+ 2110 8161
+ 1406 8101
+ 1094 8163
= 8164 6344
= 8163 1
+ 1407 8083
+ 2110 8167
+ 1406 8100
+ 1094 8169
= 8170 6344
= 8169 1
+ 1407 8082
+ 2110 8173
+ 1406 8099
+ 1094 8175
= 8176 6344
= 8175 1
+ 1407 8081
+ 2110 8179
+ 1406 8098
+ 1094 8181
= 8182 6344
= 8181 1
+ 1407 8080
+ 2110 8185
+ 1406 8097
+ 1094 8187
= 8188 6344
= 8187 1
+ 1407 8079
+ 2110 8191
+ 1406 8096
+ 1094 8193
= 8194 6344
= 8193 1
+ 1407 8078
+ 2110 8197
+ 1406 8095
+ 1094 8199
= 8200 6344
+ 1406 6344
+ 1094 5949
= 8202 8203
+ 2058 8
+ 5 5964
= 8205 8206
all 8207
spec 34 1407 1907
spec 8208 2110 8209
spec 8204 7168 8210
refl 8198
law 8212
subst 8201 8197 7872 8211 8213
spec 8204 8078 8210
subst 8196 8198 7873 8214 8215
refl 8192
law 8217
subst 8195 8191 7873 8216 8218
spec 8204 8079 8210
subst 8190 8192 7874 8219 8220
refl 8186
law 8222
subst 8189 8185 7874 8221 8223
spec 8204 8080 8210
subst 8184 8186 7875 8224 8225
refl 8180
law 8227
subst 8183 8179 7875 8226 8228
spec 8204 8081 8210
subst 8178 8180 7876 8229 8230
refl 8174
law 8232
subst 8177 8173 7876 8231 8233
spec 8204 8082 8210
subst 8172 8174 7877 8234 8235
refl 8168
law 8237
subst 8171 8167 7877 8236 8238
spec 8204 8083 8210
subst 8166 8168 7878 8239 8240
refl 8162
law 8242
subst 8165 8161 7878 8241 8243
spec 8204 8084 8210
subst 8160 8162 7879 8244 8245
refl 8156
law 8247
subst 8159 8155 7879 8246 8248
+ 1406 534
+ 246 5949
= 8250 8251
spec 8208 247 8209
spec 8252 8085 8253
subst 8154 8156 7880 8249 8254
refl 8150
law 8256
subst 8153 8149 7880 8255 8257
spec 8252 8086 8253
subst 8148 8150 7881 8258 8259
refl 8144
law 8261
subst 8147 8143 7881 8260 8262
spec 8252 8087 8253
subst 8142 8144 7882 8263 8264
refl 8138
law 8266
subst 8141 8137 7882 8265 8267
spec 8252 8088 8253
subst 8136 8138 7883 8268 8269
refl 8132
law 8271
subst 8135 8131 7883 8270 8272
+ 1406 25
+ 17 5949
= 8274 8275
spec 8208 5 8209
spec 8276 8089 8277
subst 8130 8132 7884 8273 8278
refl 8126
law 8280
subst 8129 8125 7884 8279 8281
spec 8276 8090 8277
subst 8124 8126 7885 8282 8283
refl 8120
law 8285
subst 8123 8119 7885 8284 8286
spec 8276 8091 8277
subst 8118 8120 7886 8287 8288
refl 8114
law 8290
subst 8117 8113 7886 8289 8291
spec 8276 8092 8277
subst 8112 8114 7887 8292 8293
+ 7168 7207
+ 1407 8295
+ 7210 7228
+ 1406 8297
= 8298 5949
= 8297 1
+ 2110 7167
+ 2110 8301
+ 2110 8302
+ 2110 8303
+ 2110 8304
+ 2110 8305
+ 2110 8306
+ 2110 8307
+ 247 8308
+ 247 8309
+ 247 8310
+ 247 8311
+ 5 8312
+ 5 8313
+ 5 8314
+ 5 8315
+ 1407 8316
+ 1094 7209
+ 1094 8318
+ 1094 8319
+ 1094 8320
+ 1094 8321
+ 1094 8322
+ 1094 8323
+ 1094 8324
+ 246 8325
+ 246 8326
+ 246 8327
+ 246 8328
+ 17 8329
+ 17 8330
+ 17 8331
+ 17 8332
+ 1406 8333
= 8334 1
+ 1407 8315
+ 5 8336
+ 1406 8332
+ 17 8338
= 8339 25
= 8338 1
+ 1407 8314
+ 5 8342
+ 1406 8331
+ 17 8344
= 8345 25
= 8344 1
+ 1407 8313
+ 5 8348
+ 1406 8330
+ 17 8350
= 8351 25
= 8350 1
+ 1407 8312
+ 5 8354
+ 1406 8329
+ 17 8356
= 8357 25
= 8356 1
+ 1407 8311
+ 247 8360
+ 1406 8328
+ 246 8362
= 8363 534
= 8362 1
+ 1407 8310
+ 247 8366
+ 1406 8327
+ 246 8368
= 8369 534
= 8368 1
+ 1407 8309
+ 247 8372
+ 1406 8326
+ 246 8374
= 8375 534
= 8374 1
+ 1407 8308
+ 247 8378
+ 1406 8325
+ 246 8380
= 8381 534
= 8380 1
+ 1407 8307
+ 2110 8384
+ 1406 8324
+ 1094 8386
= 8387 6344
= 8386 1
+ 1407 8306
+ 2110 8390
+ 1406 8323
+ 1094 8392
= 8393 6344
= 8392 1
+ 1407 8305
+ 2110 8396
+ 1406 8322
+ 1094 8398
= 8399 6344
= 8398 1
+ 1407 8304
+ 2110 8402
+ 1406 8321
+ 1094 8404
= 8405 6344
= 8404 1
+ 1407 8303
+ 2110 8408
+ 1406 8320
+ 1094 8410
= 8411 6344
= 8410 1
+ 1407 8302
+ 2110 8414
+ 1406 8319
+ 1094 8416
= 8417 6344
= 8416 1
+ 1407 8301
+ 2110 8420
+ 1406 8318
+ 1094 8422
= 8423 6344
spec 8204 7167 8210
refl 8421
law 8426
subst 8424 8420 8078 8425 8427
spec 8204 8301 8210
subst 8419 8421 8079 8428 8429
refl 8415
law 8431
subst 8418 8414 8079 8430 8432
spec 8204 8302 8210
subst 8413 8415 8080 8433 8434
refl 8409
law 8436
subst 8412 8408 8080 8435 8437
spec 8204 8303 8210
subst 8407 8409 8081 8438 8439
refl 8403
law 8441
subst 8406 8402 8081 8440 8442
spec 8204 8304 8210
subst 8401 8403 8082 8443 8444
refl 8397
law 8446
subst 8400 8396 8082 8445 8447
spec 8204 8305 8210
subst 8395 8397 8083 8448 8449
refl 8391
law 8451
subst 8394 8390 8083 8450 8452
spec 8204 8306 8210
subst 8389 8391 8084 8453 8454
refl 8385
law 8456
subst 8388 8384 8084 8455 8457
spec 8204 8307 8210
subst 8383 8385 8085 8458 8459
refl 8379
law 8461
subst 8382 8378 8085 8460 8462
spec 8252 8308 8253
subst 8377 8379 8086 8463 8464
refl 8373
law 8466
subst 8376 8372 8086 8465 8467
spec 8252 8309 8253
subst 8371 8373 8087 8468 8469
refl 8367
law 8471
subst 8370 8366 8087 8470 8472
spec 8252 8310 8253
subst 8365 8367 8088 8473 8474
refl 8361
law 8476
subst 8364 8360 8088 8475 8477
spec 8252 8311 8253
subst 8359 8361 8089 8478 8479
refl 8355
law 8481
subst 8358 8354 8089 8480 8482
spec 8276 8312 8277
subst 8353 8355 8090 8483 8484
refl 8349
law 8486
subst 8352 8348 8090 8485 8487
spec 8276 8313 8277
subst 8347 8349 8091 8488 8489
refl 8343
law 8491
subst 8346 8342 8091 8490 8492
spec 8276 8314 8277
subst 8341 8343 8092 8493 8494
refl 8337
law 8496
subst 8340 8336 8092 8495 8497
spec 8276 8315 8277
subst 8335 8337 8093 8498 8499
+ 7167 7207
+ 1407 8501
+ 7209 7228
+ 1406 8503
= 8504 5949
= 8503 1
+ 2110 1407
+ 2110 8507
+ 2110 8508
+ 2110 8509
+ 2110 8510
+ 2110 8511
+ 2110 8512
+ 2110 8513
+ 247 8514
+ 247 8515
+ 247 8516
+ 247 8517
+ 5 8518
+ 5 8519
+ 5 8520
+ 5 8521
+ 1407 8522
+ 1094 1406
+ 1094 8524
+ 1094 8525
+ 1094 8526
+ 1094 8527
+ 1094 8528
+ 1094 8529
+ 1094 8530
+ 246 8531
+ 246 8532
+ 246 8533
+ 246 8534
+ 17 8535
+ 17 8536
+ 17 8537
+ 17 8538
+ 1406 8539
= 8540 1
+ 1407 8521
+ 5 8542
+ 1406 8538
+ 17 8544
= 8545 25
= 8544 1
+ 1407 8520
+ 5 8548
+ 1406 8537
+ 17 8550
= 8551 25
= 8550 1
+ 1407 8519
+ 5 8554
+ 1406 8536
+ 17 8556
= 8557 25
= 8556 1
+ 1407 8518
+ 5 8560
+ 1406 8535
+ 17 8562
= 8563 25
= 8562 1
+ 1407 8517
+ 247 8566
+ 1406 8534
+ 246 8568
= 8569 534
= 8568 1
+ 1407 8516
+ 247 8572
+ 1406 8533
+ 246 8574
= 8575 534
= 8574 1
+ 1407 8515
+ 247 8578
+ 1406 8532
+ 246 8580
= 8581 534
= 8580 1
+ 1407 8514
+ 247 8584
+ 1406 8531
+ 246 8586
= 8587 534
= 8586 1
+ 1407 8513
+ 2110 8590
+ 1406 8530
+ 1094 8592
= 8593 6344
= 8592 1
+ 1407 8512
+ 2110 8596
+ 1406 8529
+ 1094 8598
= 8599 6344
= 8598 1
+ 1407 8511
+ 2110 8602
+ 1406 8528
+ 1094 8604
= 8605 6344
= 8604 1
+ 1407 8510
+ 2110 8608
+ 1406 8527
+ 1094 8610
= 8611 6344
= 8610 1
+ 1407 8509
+ 2110 8614
+ 1406 8526
+ 1094 8616
= 8617 6344
= 8616 1
+ 1407 8508
+ 2110 8620
+ 1406 8525
+ 1094 8622
= 8623 6344
= 8622 1
+ 1407 8507
+ 2110 8626
+ 1406 8524
+ 1094 8628
= 8629 6344
spec 8204 1407 8210
refl 8627
law 8632
subst 8630 8626 8301 8631 8633
spec 8204 8507 8210
subst 8625 8627 8302 8634 8635
refl 8621
law 8637
subst 8624 8620 8302 8636 8638
spec 8204 8508 8210
subst 8619 8621 8303 8639 8640
refl 8615
law 8642
subst 8618 8614 8303 8641 8643
spec 8204 8509 8210
subst 8613 8615 8304 8644 8645
refl 8609
law 8647
subst 8612 8608 8304 8646 8648
spec 8204 8510 8210
subst 8607 8609 8305 8649 8650
refl 8603
law 8652
subst 8606 8602 8305 8651 8653
spec 8204 8511 8210
subst 8601 8603 8306 8654 8655
refl 8597
law 8657
subst 8600 8596 8306 8656 8658
spec 8204 8512 8210
subst 8595 8597 8307 8659 8660
refl 8591
law 8662
subst 8594 8590 8307 8661 8663
spec 8204 8513 8210
subst 8589 8591 8308 8664 8665
refl 8585
law 8667
subst 8588 8584 8308 8666 8668
spec 8252 8514 8253
subst 8583 8585 8309 8669 8670
refl 8579
law 8672
subst 8582 8578 8309 8671 8673
spec 8252 8515 8253
subst 8577 8579 8310 8674 8675
refl 8573
law 8677
subst 8576 8572 8310 8676 8678
spec 8252 8516 8253
subst 8571 8573 8311 8679 8680
refl 8567
law 8682
subst 8570 8566 8311 8681 8683
spec 8252 8517 8253
subst 8565 8567 8312 8684 8685
refl 8561
law 8687
subst 8564 8560 8312 8686 8688
spec 8276 8518 8277
subst 8559 8561 8313 8689 8690
refl 8555
law 8692
subst 8558 8554 8313 8691 8693
spec 8276 8519 8277
subst 8553 8555 8314 8694 8695
refl 8549
law 8697
subst 8552 8548 8314 8696 8698
spec 8276 8520 8277
subst 8547 8549 8315 8699 8700
refl 8543
law 8702
subst 8546 8542 8315 8701 8703
spec 8276 8521 8277
subst 8541 8543 8316 8704 8705
+ 1407 7207
+ 1407 8707
+ 1406 7228
+ 1406 8709
= 8710 5949
= 8709 1
+ 1407 7206
+ 5 8713
+ 1406 7227
+ 17 8715
= 8716 25
= 8715 1
+ 1407 7205
+ 5 8719
+ 1406 7226
+ 17 8721
= 8722 25
= 8721 1
+ 1407 7204
+ 5 8725
+ 1406 7225
+ 17 8727
= 8728 25
= 8727 1
+ 1407 7203
+ 5 8731
+ 1406 7224
+ 17 8733
= 8734 25
= 8733 1
+ 1407 7202
+ 247 8737
+ 1406 7223
+ 246 8739
= 8740 534
= 8739 1
+ 1407 7201
+ 247 8743
+ 1406 7222
+ 246 8745
= 8746 534
= 8745 1
+ 1407 7200
+ 247 8749
+ 1406 7221
+ 246 8751
= 8752 534
= 8751 1
+ 1407 7199
+ 247 8755
+ 1406 7220
+ 246 8757
= 8758 534
= 8757 1
+ 1407 7198
+ 2110 8761
+ 1406 7219
+ 1094 8763
= 8764 6344
= 8763 1
+ 1407 7197
+ 2110 8767
+ 1406 7218
+ 1094 8769
= 8770 6344
= 8769 1
+ 1407 7196
+ 2110 8773
+ 1406 7217
+ 1094 8775
= 8776 6344
= 8775 1
+ 1407 6193
+ 2110 8779
+ 1406 6220
+ 1094 8781
= 8782 6344
= 8781 1
+ 1407 6192
+ 2110 8785
+ 1406 6219
+ 1094 8787
= 8788 6344
= 8787 1
+ 1407 6191
+ 2110 8791
+ 1406 6218
+ 1094 8793
= 8794 6344
= 8793 1
+ 1407 2110
+ 2110 8797
+ 1406 1094
+ 1094 8799
= 8800 6344
+ 1 1406
= 5949 8802
spec 15 1407 1907
spec 8803 2110 8804
refl 8798
law 8806
subst 8801 8797 8507 8805 8807
spec 8204 2110 8210
subst 8796 8798 8508 8808 8809
refl 8792
law 8811
subst 8795 8791 8508 8810 8812
spec 8204 6191 8210
subst 8790 8792 8509 8813 8814
refl 8786
law 8816
subst 8789 8785 8509 8815 8817
spec 8204 6192 8210
subst 8784 8786 8510 8818 8819
refl 8780
law 8821
subst 8783 8779 8510 8820 8822
spec 8204 6193 8210
subst 8778 8780 8511 8823 8824
refl 8774
law 8826
subst 8777 8773 8511 8825 8827
spec 8204 7196 8210
subst 8772 8774 8512 8828 8829
refl 8768
law 8831
subst 8771 8767 8512 8830 8832
spec 8204 7197 8210
subst 8766 8768 8513 8833 8834
refl 8762
law 8836
subst 8765 8761 8513 8835 8837
spec 8204 7198 8210
subst 8760 8762 8514 8838 8839
refl 8756
law 8841
subst 8759 8755 8514 8840 8842
spec 8252 7199 8253
subst 8754 8756 8515 8843 8844
refl 8750
law 8846
subst 8753 8749 8515 8845 8847
spec 8252 7200 8253
subst 8748 8750 8516 8848 8849
refl 8744
law 8851
subst 8747 8743 8516 8850 8852
spec 8252 7201 8253
subst 8742 8744 8517 8853 8854
refl 8738
law 8856
subst 8741 8737 8517 8855 8857
spec 8252 7202 8253
subst 8736 8738 8518 8858 8859
refl 8732
law 8861
subst 8735 8731 8518 8860 8862
spec 8276 7203 8277
subst 8730 8732 8519 8863 8864
refl 8726
law 8866
subst 8729 8725 8519 8865 8867
spec 8276 7204 8277
subst 8724 8726 8520 8868 8869
refl 8720
law 8871
subst 8723 8719 8520 8870 8872
spec 8276 7205 8277
subst 8718 8720 8521 8873 8874
refl 8714
law 8876
subst 8717 8713 8521 8875 8877
spec 8276 7206 8277
subst 8712 8714 8522 8878 8879
refl 8708
law 8881
subst 8711 8707 8522 8880 8882
+ 7209 1
+ 1406 5949
= 8884 8885
+ 5611 1
= 8887 8205
all 8888
spec 23 1407 1907
spec 8889 1407 8890
spec 8886 7207 8891
subst 8506 8708 8523 8883 8892
subst 8506 8523 8316 8706 8893
refl 8502
law 8895
subst 8505 8501 8316 8894 8896
+ 7210 1
+ 1406 8884
= 8898 8899
spec 8889 7167 8890
spec 8900 7207 8901
subst 8300 8502 8317 8897 8902
subst 8300 8317 8093 8500 8903
refl 8296
law 8905
subst 8299 8295 8093 8904 8906
+ 7211 1
+ 1406 8898
= 8908 8909
spec 8889 7168 8890
spec 8910 7207 8911
subst 8077 8296 8094 8907 8912
subst 8077 8094 7887 8294 8913
refl 8073
law 8915
subst 8076 8072 7887 8914 8916
+ 7212 1
+ 142 8908
= 8918 8919
+ 795 5
+ 8921 1
= 8922 7364
all 8923
spec 23 127 1907
spec 8924 7169 8925
spec 8920 7207 8926
subst 7871 8073 7888 8917 8927
subst 7871 7888 7681 8071 8928
refl 7867
law 8930
subst 7870 7866 7681 8929 8931
+ 7213 1
+ 142 8918
= 8933 8934
spec 8924 7170 8925
spec 8935 7207 8936
subst 7665 7867 7682 8932 8937
subst 7665 7682 7475 7865 8938
refl 7661
law 8940
subst 7664 7660 7475 8939 8941
+ 7214 1
+ 142 8933
= 8943 8944
spec 8924 7171 8925
spec 8945 7207 8946
subst 7459 7661 7476 8942 8947
subst 7459 7476 7252 7659 8948
refl 7455
law 8950
subst 7458 7454 7252 8949 8951
+ 7215 1
+ 142 8943
= 8953 8954
spec 8924 7172 8925
spec 8955 7207 8956
subst 7236 7455 7253 8952 8957
subst 7236 7253 7189 7453 8958
refl 7232
law 8960
subst 7235 7231 7189 8959 8961
+ 7216 1
+ 51 8953
= 8963 8964
spec 3461 7173 3462
spec 8965 7207 8966
subst 7230 7232 7190 8962 8967
+ 7195 7140
+ 7216 7145
= 8970 8963
= 7145 1
+ 247 6191
+ 5 8973
* 3446 8974
+ 246 6218
+ 17 8976
* 3446 8977
= 8978 1
+ 247 7197
+ 247 8980
+ 247 8981
+ 5 8982
+ 5 8983
+ 5 8984
+ 8974 8985
+ 246 7218
+ 246 8987
+ 246 8988
+ 17 8989
+ 17 8990
+ 17 8991
+ 8977 8992
= 8993 1
+ 8973 8985
+ 5 8995
+ 8976 8992
+ 17 8997
= 8998 25
= 8997 1
+ 5 7202
+ 5 9001
+ 5 9002
+ 247 9003
+ 17 7223
+ 17 9005
+ 17 9006
+ 246 9007
= 9008 1
+ 247 9002
+ 5 9010
+ 246 9006
+ 17 9012
= 9013 25
= 9012 1
+ 247 9001
+ 5 9016
+ 246 9005
+ 17 9018
= 9019 25
+ 246 25
+ 17 534
= 9021 9022
+ 1407 8
+ 5 5473
= 9024 9025
all 9026
spec 34 247 1907
spec 9027 5 9028
spec 9023 7202 9029
refl 9017
law 9031
subst 9020 9016 7204 9030 9032
spec 9023 9001 9029
subst 9015 9017 7205 9033 9034
refl 9011
law 9036
subst 9014 9010 7205 9035 9037
spec 9023 9002 9029
subst 9009 9011 7206 9038 9039
+ 6191 8985
+ 247 9041
+ 6218 8992
+ 246 9043
= 9044 534
= 9043 1
+ 247 7198
+ 247 9047
+ 247 9048
+ 5 9049
+ 5 9050
+ 5 9051
+ 2110 9052
+ 246 7219
+ 246 9054
+ 246 9055
+ 17 9056
+ 17 9057
+ 17 9058
+ 1094 9059
= 9060 1
+ 2110 9051
+ 5 9062
+ 1094 9058
+ 17 9064
= 9065 25
= 9064 1
+ 2110 9050
+ 5 9068
+ 1094 9057
+ 17 9070
= 9071 25
= 9070 1
+ 2110 9049
+ 5 9074
+ 1094 9056
+ 17 9076
= 9077 25
= 9076 1
+ 2110 9048
+ 247 9080
+ 1094 9055
+ 246 9082
= 9083 534
= 9082 1
+ 2110 9047
+ 247 9086
+ 1094 9054
+ 246 9088
= 9089 534
+ 1094 534
+ 246 6344
= 9091 9092
spec 6794 247 6795
spec 9093 7198 9094
refl 9087
law 9096
subst 9090 9086 7200 9095 9097
spec 9093 9047 9094
subst 9085 9087 7201 9098 9099
refl 9081
law 9101
subst 9084 9080 7201 9100 9102
spec 9093 9048 9094
subst 9079 9081 7202 9103 9104
refl 9075
law 9106
subst 9078 9074 7202 9105 9107
spec 6813 9049 6814
subst 9073 9075 9001 9108 9109
refl 9069
law 9111
subst 9072 9068 9001 9110 9112
spec 6813 9050 6814
subst 9067 9069 9002 9113 9114
refl 9063
law 9116
subst 9066 9062 9002 9115 9117
spec 6813 9051 6814
subst 9061 9063 9003 9118 9119
+ 2110 8985
+ 2110 9121
+ 1094 8992
+ 1094 9123
= 9124 6344
= 9123 1
+ 2110 8984
+ 5 9127
+ 1094 8991
+ 17 9129
= 9130 25
= 9129 1
+ 2110 8983
+ 5 9133
+ 1094 8990
+ 17 9135
= 9136 25
= 9135 1
+ 2110 8982
+ 5 9139
+ 1094 8989
+ 17 9141
= 9142 25
= 9141 1
+ 2110 8981
+ 247 9145
+ 1094 8988
+ 246 9147
= 9148 534
= 9147 1
+ 2110 8980
+ 247 9151
+ 1094 8987
+ 246 9153
= 9154 534
spec 9093 7197 9094
refl 9152
law 9157
subst 9155 9151 9047 9156 9158
spec 9093 8980 9094
subst 9150 9152 9048 9159 9160
refl 9146
law 9162
subst 9149 9145 9048 9161 9163
spec 9093 8981 9094
subst 9144 9146 9049 9164 9165
refl 9140
law 9167
subst 9143 9139 9049 9166 9168
spec 6813 8982 6814
subst 9138 9140 9050 9169 9170
refl 9134
law 9172
subst 9137 9133 9050 9171 9173
spec 6813 8983 6814
subst 9132 9134 9051 9174 9175
refl 9128
law 9177
subst 9131 9127 9051 9176 9178
spec 6813 8984 6814
subst 9126 9128 9052 9179 9180
refl 9122
law 9182
subst 9125 9121 9052 9181 9183
+ 6218 1
+ 1094 6344
= 9185 9186
+ 6376 5
+ 9188 1
= 9189 6790
all 9190
spec 23 2110 1907
spec 9191 2110 9192
spec 9187 8985 9193
subst 9046 9122 9053 9184 9194
subst 9046 9053 9003 9120 9195
refl 9042
law 9197
subst 9045 9041 9003 9196 9198
+ 8976 1
+ 246 9185
= 9200 9201
+ 5449 1
= 9203 9024
all 9204
spec 23 247 1907
spec 9205 6191 9206
spec 9202 8985 9207
subst 9000 9042 9004 9199 9208
subst 9000 9004 7206 9040 9209
refl 8996
law 9211
subst 8999 8995 7206 9210 9212
+ 8977 1
+ 17 9200
= 9214 9215
spec 6243 8973 6244
spec 9216 8985 9217
subst 8994 8996 7207 9213 9218
* 51 8974
* 3445 8974
+ 9220 9221
* 51 8977
* 3445 8977
+ 9223 9224
= 9225 1
+ 8974 9221
+ 8977 9224
= 9228 9214
= 9224 1
+ 247 6193
+ 247 9231
+ 5 9232
+ 5 9233
+ 8974 9234
+ 246 6220
+ 246 9236
+ 17 9237
+ 17 9238
+ 8977 9239
= 9240 1
+ 8973 9234
+ 5 9242
+ 8976 9239
+ 17 9244
= 9245 25
= 9244 1
+ 5 8981
+ 5 9248
+ 247 9249
+ 17 8988
+ 17 9251
+ 246 9252
= 9253 1
+ 247 9248
+ 5 9255
+ 246 9251
+ 17 9257
= 9258 25
spec 9023 8981 9029
refl 9256
law 9261
subst 9259 9255 8983 9260 9262
spec 9023 9248 9029
subst 9254 9256 8984 9263 9264
+ 6191 9234
+ 247 9266
+ 6218 9239
+ 246 9268
= 9269 534
= 9268 1
+ 247 7196
+ 247 9272
+ 5 9273
+ 5 9274
+ 2110 9275
+ 246 7217
+ 246 9277
+ 17 9278
+ 17 9279
+ 1094 9280
= 9281 1
+ 2110 9274
+ 5 9283
+ 1094 9279
+ 17 9285
= 9286 25
= 9285 1
+ 2110 9273
+ 5 9289
+ 1094 9278
+ 17 9291
= 9292 25
= 9291 1
+ 2110 9272
+ 247 9295
+ 1094 9277
+ 246 9297
= 9298 534
spec 9093 7196 9094
refl 9296
law 9301
subst 9299 9295 8980 9300 9302
spec 9093 9272 9094
subst 9294 9296 8981 9303 9304
refl 9290
law 9306
subst 9293 9289 8981 9305 9307
spec 6813 9273 6814
subst 9288 9290 9248 9308 9309
refl 9284
law 9311
subst 9287 9283 9248 9310 9312
spec 6813 9274 6814
subst 9282 9284 9249 9313 9314
+ 2110 9234
+ 2110 9316
+ 1094 9239
+ 1094 9318
= 9319 6344
= 9318 1
+ 2110 9233
+ 5 9322
+ 1094 9238
+ 17 9324
= 9325 25
= 9324 1
+ 2110 9232
+ 5 9328
+ 1094 9237
+ 17 9330
= 9331 25
= 9330 1
+ 2110 9231
+ 247 9334
+ 1094 9236
+ 246 9336
= 9337 534
spec 9093 6193 9094
refl 9335
law 9340
subst 9338 9334 9272 9339 9341
spec 9093 9231 9094
subst 9333 9335 9273 9342 9343
refl 9329
law 9345
subst 9332 9328 9273 9344 9346
spec 6813 9232 6814
subst 9327 9329 9274 9347 9348
refl 9323
law 9350
subst 9326 9322 9274 9349 9351
spec 6813 9233 6814
subst 9321 9323 9275 9352 9353
refl 9317
law 9355
subst 9320 9316 9275 9354 9356
spec 9187 9234 9193
subst 9271 9317 9276 9357 9358
subst 9271 9276 9249 9315 9359
refl 9267
law 9361
subst 9270 9266 9249 9360 9362
spec 9202 9234 9207
subst 9247 9267 9250 9363 9364
subst 9247 9250 8984 9265 9365
refl 9243
law 9367
subst 9246 9242 8984 9366 9368
spec 9216 9234 9217
subst 9241 9243 8985 9369 9370
* 3444 8974
+ 9220 9372
* 3444 8977
+ 9223 9374
= 9375 1
+ 8974 9372
+ 8977 9374
= 9378 9214
= 9374 1
+ 8974 8974
+ 8977 8977
= 9382 1
+ 8973 8974
+ 5 9384
+ 8976 8977
+ 17 9386
= 9387 25
= 9386 1
+ 5 9231
+ 247 9390
spec 9023 9231 9029
+ 6191 8974
+ 247 9393
+ 6218 8977
+ 246 9395
= 9396 534
= 9395 1
+ 247 6192
+ 5 9399
+ 2110 9400
+ 246 6219
+ 17 9402
+ 1094 9403
= 9404 1
+ 2110 9399
+ 5 9406
+ 1094 9402
+ 17 9408
= 9409 25
spec 9093 6192 9094
refl 9407
law 9412
subst 9410 9406 9231 9411 9413
spec 6813 9399 6814
subst 9405 9407 9390 9414 9415
+ 2110 8974
+ 2110 9417
+ 1094 8977
+ 1094 9419
= 9420 6344
= 9419 1
+ 2110 8973
+ 5 9423
+ 1094 8976
+ 17 9425
= 9426 25
spec 9093 6191 9094
refl 9424
law 9429
subst 9427 9423 9399 9428 9430
spec 6813 8973 6814
subst 9422 9424 9400 9431 9432
refl 9418
law 9434
subst 9421 9417 9400 9433 9435
spec 9187 8974 9193
subst 9398 9418 9401 9436 9437
subst 9398 9401 9390 9416 9438
refl 9394
law 9440
subst 9397 9393 9390 9439 9441
spec 9202 8974 9207
subst 9389 9394 9391 9442 9443
subst 9389 9391 9233 9392 9444
refl 9385
law 9446
subst 9388 9384 9233 9445 9447
spec 9216 8974 9217
subst 9383 9385 9234 9448 9449
+ 9220 9220
+ 9223 9223
= 9452 1
+ 8974 9220
+ 8977 9223
= 9455 9214
= 9223 1
* 51 8973
+ 3800 9458
* 51 8976
+ 4419 9460
= 9461 1
+ 5 9458
+ 17 9460
= 9464 25
= 9460 1
* 51 247
* 51 6191
+ 9467 9468
* 51 246
* 51 6218
+ 9470 9471
= 9472 1
+ 247 9468
+ 246 9471
= 9475 534
= 9471 1
+ 7006 7006
+ 7008 7008
= 9479 1
+ 2110 7006
+ 1094 7008
= 9482 6344
refl 9481
law 9484
subst 9483 7006 2110 7014 9485
= 9479 7018
refl 9478
law 9488
subst 9487 7006 2110 7014 9489
subst 9480 9481 6191 9486 9490
* 51 6344
+ 7008 55
= 9492 9493
spec 3803 2110 3804
spec 9494 2110 9495
subst 9477 9478 6191 9491 9496
refl 9474
law 9498
subst 9476 9468 6191 9497 9499
+ 1 9471
= 9472 9501
spec 56 247 1907
refl 9469
law 9504
subst 9502 9467 247 9503 9505
subst 9473 9474 8973 9500 9506
* 51 534
+ 9470 55
= 9508 9509
spec 3803 247 3804
spec 9510 6191 9511
subst 9466 9469 8973 9507 9512
refl 9463
law 9514
subst 9465 9458 8973 9513 9515
+ 1 9460
= 9461 9517
refl 9459
law 9519
subst 9518 3800 5 5855 9520
subst 9462 9463 8974 9516 9521
spec 7041 8973 7042
subst 9457 9459 8974 9522 9523
refl 9454
law 9525
subst 9456 9220 8974 9524 9526
+ 1 9223
= 9452 9528
refl 9451
law 9530
subst 9529 9220 8974 9524 9531
subst 9453 9454 9381 9527 9532
spec 3819 8974 3825
subst 9380 9451 9381 9533 9534
subst 9380 9381 9234 9450 9535
refl 9377
law 9537
subst 9379 9372 9234 9536 9538
+ 1 9374
= 9375 9540
refl 9373
law 9542
subst 9541 9220 8974 9524 9543
subst 9376 9377 9235 9539 9544
spec 7068 8974 7069
subst 9230 9373 9235 9545 9546
subst 9230 9235 8985 9371 9547
refl 9227
law 9549
subst 9229 9221 8985 9548 9550
+ 1 9224
= 9225 9552
refl 9222
law 9554
subst 9553 9220 8974 9524 9555
subst 9226 9227 8986 9551 9556
spec 7084 8974 7085
subst 8979 9222 8986 9557 9558
subst 8979 8986 7207 9219 9559
* 3446 7139
* 3446 7144
= 9562 7082
= 7144 1
+ 127 127
+ 5 9565
+ 51 9566
* 9567 5
+ 142 142
+ 17 9569
+ 51 9570
* 9571 17
= 9572 1
* 9566 5
+ 3800 9574
* 9570 17
+ 4419 9576
= 9577 1
+ 5 9574
+ 17 9576
= 9580 25
= 9576 1
* 9565 5
+ 247 9583
* 9569 17
+ 246 9585
= 9586 534
= 9585 1
+ 163 163
+ 161 161
= 9590 1
+ 2110 163
+ 1094 161
= 9593 6344
refl 9592
law 9595
subst 9594 163 2110 6594 9596
= 9590 6598
refl 9589
law 9599
subst 9598 163 2110 6594 9600
subst 9591 9592 6191 9597 9601
* 9569 1
+ 831 831
= 9603 9604
* 8921 1
+ 798 59
= 9606 9607
all 9608
spec 80 127 1907
spec 9609 127 9610
spec 9605 5 9611
subst 9588 9589 6191 9602 9612
refl 9584
law 9614
subst 9587 9583 6191 9613 9615
* 9570 1
+ 70 9603
= 9617 9618
spec 6556 9565 6557
spec 9619 5 9620
subst 9582 9584 8973 9616 9621
refl 9579
law 9623
subst 9581 9574 8973 9622 9624
+ 1 9576
= 9577 9626
refl 9575
law 9628
subst 9627 3800 5 5855 9629
subst 9578 9579 8974 9625 9630
* 9571 1
+ 55 9617
= 9632 9633
spec 3823 9566 3824
spec 9634 5 9635
subst 9573 9575 8974 9631 9636
= 7144 1775
= 7143 1
+ 9566 51
+ 9570 51
= 9641 1
+ 51 9565
+ 5 9643
+ 17 290
+ 51 25
= 9645 9646
+ 5 128
= 6241 9648
all 9649
spec 34 5 1907
spec 9650 51 9651
spec 9647 9565 9652
+ 9565 51
+ 5 9654
+ 9569 51
+ 17 9656
= 9657 25
= 9656 1
+ 127 6636
+ 142 290
+ 51 143
= 9661 9662
spec 7367 51 7368
spec 9663 127 9664
+ 127 6648
+ 142 6650
= 9667 143
refl 9666
law 9669
subst 9668 6648 6636 6656 9670
+ 9569 1
+ 142 143
= 9672 9673
spec 8924 127 8925
spec 9674 51 9675
subst 9659 9666 9660 9671 9676
subst 9659 9660 9643 9665 9677
refl 9655
law 9679
subst 9658 9654 9643 9678 9680
+ 9570 1
+ 17 9672
= 9682 9683
spec 6243 9565 6244
spec 9684 51 9685
subst 9642 9655 9644 9681 9686
subst 9642 9644 9567 9653 9687
= 7143 6671
= 7142 1
+ 127 1266
spec 7435 127 7436
= 7142 143
spec 6654 5 6655
refl 7137
law 9695
subst 9693 150 1266 9694 9696
subst 9690 9691 9566 9692 9697
refl 7138
law 9699
subst 9689 7137 9566 9698 9700
subst 9639 9640 9567 9688 9701
refl 7139
law 9703
subst 9638 7138 9567 9702 9704
subst 9564 9568 8974 9637 9705
refl 9561
law 9707
subst 9563 7139 8974 9706 9708
* 1 7144
= 7145 9710
refl 7140
law 9712
subst 9711 1307 3446 3534 9713
subst 8972 9561 8975 9709 9714
subst 8972 8975 7207 9560 9715
refl 8969
law 9717
subst 8971 7140 7207 9716 9718
+ 1 7145
= 7192 9720
= 7191 1
* 9643 9643
+ 51 9569
* 9724 9724
= 9725 1
+ 9643 7171
+ 9724 7213
= 9728 1
+ 9565 7171
+ 51 9730
+ 9569 7213
+ 51 9732
= 9733 290
spec 9674 7171 9675
refl 9731
law 9736
subst 9734 9730 7173 9735 9737
+ 9724 1
+ 51 9672
= 9739 9740
spec 3461 9565 3462
spec 9741 7171 9742
subst 9729 9731 7195 9738 9743
* 51 9643
* 9565 9643
+ 9745 9746
* 51 9724
* 9569 9724
+ 9748 9749
= 9750 1
+ 9643 9746
+ 9724 9749
= 9753 9739
= 9749 1
+ 127 7167
+ 9756 9756
+ 142 7209
+ 9758 9758
= 9759 1
+ 7167 9756
+ 127 9761
+ 7209 9758
+ 142 9763
= 9764 143
= 9763 1
+ 127 7168
+ 1407 9767
+ 1406 143
+ 142 5949
= 9769 9770
spec 8208 127 8209
spec 9771 7168 9772
+ 1407 9756
+ 1407 9774
+ 1406 9758
+ 1406 9776
= 9777 5949
spec 9771 7167 9772
refl 9775
law 9780
subst 9778 9774 9767 9779 9781
spec 8886 9756 8891
subst 9766 9775 9768 9782 9783
subst 9766 9768 7170 9773 9784
refl 9762
law 9786
subst 9765 9761 7170 9785 9787
+ 9758 1
+ 142 8884
= 9789 9790
spec 8924 7167 8925
spec 9791 9756 9792
subst 9760 9762 7171 9788 9793
* 127 9643
+ 9795 9795
* 142 9724
+ 9797 9797
= 9798 1
+ 9756 9795
+ 9758 9797
= 9801 9789
= 9797 1
* 127 51
* 127 9565
+ 9804 9805
* 142 51
* 142 9569
+ 9807 9808
= 9809 1
+ 127 9805
+ 142 9808
= 9812 143
* 142 143
+ 1406 831
= 9814 9815
* 795 8
+ 796 798
= 9817 9818
all 9819
spec 74 127 1907
spec 9820 127 9821
spec 9816 127 9822
refl 9811
law 9824
subst 9813 9805 7167 9823 9825
+ 1 9808
= 9809 9827
spec 53 127 1907
refl 9806
law 9830
subst 9828 9804 127 9829 9831
subst 9810 9811 9756 9826 9832
* 142 290
+ 9807 831
= 9834 9835
spec 9820 51 9821
spec 9836 9565 9837
subst 9803 9806 9756 9833 9838
refl 9800
law 9840
subst 9802 9795 9756 9839 9841
+ 1 9797
= 9798 9843
refl 9796
law 9845
subst 9844 9795 9756 9839 9846
subst 9799 9800 9757 9842 9847
spec 9605 9643 9611
subst 9755 9796 9757 9848 9849
subst 9755 9757 7171 9794 9850
refl 9752
law 9852
subst 9754 9746 7171 9851 9853
+ 1 9749
= 9750 9855
= 9748 1
* 51 9565
+ 419 9858
* 51 9569
+ 419 9860
= 9861 1
+ 51 9858
+ 51 9860
= 9864 290
= 9860 1
+ 4397 4397
* 51 142
+ 9868 9868
= 9869 1
+ 127 4397
+ 142 9868
= 9872 143
refl 9871
law 9874
subst 9873 4397 127 4398 9875
+ 1 9868
= 9869 9877
refl 9867
law 9879
subst 9878 4397 127 4398 9880
subst 9870 9871 9565 9876 9881
* 51 143
+ 9868 55
= 9883 9884
spec 3803 127 3804
spec 9885 127 9886
subst 9866 9867 9565 9882 9887
refl 9863
law 9889
subst 9865 9858 9565 9888 9890
+ 1 9860
= 9861 9892
spec 56 51 1907
refl 9859
law 9895
subst 9893 419 51 9894 9896
subst 9862 9863 9643 9891 9897
* 51 290
+ 419 55
= 9899 9900
spec 3803 51 3804
spec 9901 9565 9902
subst 9857 9859 9643 9898 9903
refl 9747
law 9905
subst 9856 9745 9643 9904 9906
subst 9751 9752 9727 9854 9907
* 9724 1
+ 55 9603
= 9909 9910
spec 3823 9565 3824
spec 9911 9643 9912
subst 9726 9747 9727 9908 9913
subst 9726 9727 7195 9744 9914
* 9643 7127
* 9724 7149
= 9917 9909
= 7149 1
= 7149 6671
= 5761 1
* 3444 127
* 3444 142
= 9923 1
spec 3819 127 3825
subst 9924 9867 9565 9882 9925
= 5761 6591
refl 5747
law 9928
subst 9927 326 3444 3524 9929
subst 9921 9922 9565 9926 9930
subst 9920 5747 9565 9931 7152
subst 9919 9654 9643 9678 9932
refl 9916
law 9934
subst 9918 7127 9643 9933 9935
* 1 7149
= 7191 9937
refl 7128
law 9939
subst 9938 7127 9643 9933 9940
subst 9722 9916 9723 9936 9941
subst 9722 9723 7195 9915 9942
refl 7141
law 9944
subst 9721 7128 7195 9943 9945
subst 7194 8969 7208 9719 9946
subst 7194 7208 7190 8968 9947
subst 7193 7141 7190 9948 9945
+ 5 9566
+ 51 9950
* 9951 9951
+ 17 9570
+ 51 9953
* 9954 9954
= 9955 1
+ 9951 7473
+ 9954 7490
= 9958 1
+ 9950 7473
+ 51 9960
+ 9953 7490
+ 51 9962
= 9963 290
= 9962 1
+ 9566 7473
+ 5 9966
+ 9570 7490
+ 17 9968
= 9969 25
= 9968 1
+ 9565 7473
+ 5 9972
+ 9569 7490
+ 17 9974
= 9975 25
= 9974 1
+ 127 7501
+ 142 7503
= 9979 143
refl 9978
law 9981
subst 9980 7501 7250 7649 9982
spec 9674 7473 9675
subst 9977 9978 7278 9983 9984
subst 9977 7278 7187 7443 9985
refl 9973
law 9987
subst 9976 9972 7187 9986 9988
spec 9684 7473 9685
subst 9971 9973 7188 9989 9990
refl 9967
law 9992
subst 9970 9966 7188 9991 9993
+ 9953 1
+ 17 9682
= 9995 9996
spec 6243 9566 6244
spec 9997 7473 9998
subst 9965 9967 7189 9994 9999
refl 9961
law 10001
subst 9964 9960 7189 10000 10002
+ 9954 1
+ 51 9995
= 10004 10005
spec 3461 9950 3462
spec 10006 7473 10007
subst 9959 9961 7190 10003 10008
* 51 9951
* 9950 9951
+ 10010 10011
* 51 9954
* 9953 9954
+ 10013 10014
= 10015 1
+ 9951 10011
+ 9954 10014
= 10018 10004
= 10014 1
+ 247 8973
+ 5 10021
+ 247 7465
+ 247 10023
+ 5 10024
+ 10022 10025
+ 246 8976
+ 17 10027
+ 246 7482
+ 246 10029
+ 17 10030
+ 10028 10031
= 10032 1
+ 10021 10025
+ 5 10034
+ 10027 10031
+ 17 10036
= 10037 25
= 10036 1
+ 5 7470
+ 247 10040
spec 9023 7470 9029
+ 8973 10025
+ 247 10043
+ 8976 10031
+ 246 10045
= 10046 534
= 10045 1
+ 5 7469
+ 247 10049
spec 9023 7469 9029
+ 6191 10025
+ 247 10052
+ 6218 10031
+ 246 10054
= 10055 534
= 10054 1
+ 247 7466
+ 247 10058
+ 5 10059
+ 2110 10060
+ 246 7483
+ 246 10062
+ 17 10063
+ 1094 10064
= 10065 1
+ 2110 10059
+ 5 10067
+ 1094 10063
+ 17 10069
= 10070 25
= 10069 1
+ 2110 10058
+ 247 10073
+ 1094 10062
+ 246 10075
= 10076 534
spec 9093 7466 9094
refl 10074
law 10079
subst 10077 10073 7468 10078 10080
spec 9093 10058 9094
subst 10072 10074 7469 10081 10082
refl 10068
law 10084
subst 10071 10067 7469 10083 10085
spec 6813 10059 6814
subst 10066 10068 10049 10086 10087
+ 2110 10025
+ 2110 10089
+ 1094 10031
+ 1094 10091
= 10092 6344
= 10091 1
+ 2110 10024
+ 5 10095
+ 1094 10030
+ 17 10097
= 10098 25
= 10097 1
+ 2110 10023
+ 247 10101
+ 1094 10029
+ 246 10103
= 10104 534
spec 9093 7465 9094
refl 10102
law 10107
subst 10105 10101 10058 10106 10108
spec 9093 10023 9094
subst 10100 10102 10059 10109 10110
refl 10096
law 10112
subst 10099 10095 10059 10111 10113
spec 6813 10024 6814
subst 10094 10096 10060 10114 10115
refl 10090
law 10117
subst 10093 10089 10060 10116 10118
spec 9187 10025 9193
subst 10057 10090 10061 10119 10120
subst 10057 10061 10049 10088 10121
refl 10053
law 10123
subst 10056 10052 10049 10122 10124
spec 9202 10025 9207
subst 10048 10053 10050 10125 10126
subst 10048 10050 10040 10051 10127
refl 10044
law 10129
subst 10047 10043 10040 10128 10130
+ 10027 1
+ 246 9200
= 10132 10133
spec 9205 8973 9206
spec 10134 10025 10135
subst 10039 10044 10041 10131 10136
subst 10039 10041 7472 10042 10137
refl 10035
law 10139
subst 10038 10034 7472 10138 10140
+ 10028 1
+ 17 10132
= 10142 10143
spec 6243 10021 6244
spec 10144 10025 10145
subst 10033 10035 7473 10141 10146
* 5 9951
* 9566 9951
+ 10148 10149
* 17 9954
* 9570 9954
+ 10151 10152
= 10153 1
+ 10022 10149
+ 10028 10152
= 10156 10142
= 10152 1
+ 10022 7463
+ 10028 7480
= 10160 1
+ 10021 7463
+ 5 10162
+ 10027 7480
+ 17 10164
= 10165 25
= 10164 1
+ 8973 7463
+ 247 10168
+ 8976 7480
+ 246 10170
= 10171 534
= 10170 1
+ 6191 7463
+ 247 10174
+ 6218 7480
+ 246 10176
= 10177 534
spec 9187 7463 9193
refl 10175
law 10180
subst 10178 10174 7465 10179 10181
spec 9202 7463 9207
subst 10173 10175 10023 10182 10183
refl 10169
law 10185
subst 10172 10168 10023 10184 10186
spec 10134 7463 10135
subst 10167 10169 10024 10187 10188
refl 10163
law 10190
subst 10166 10162 10024 10189 10191
spec 10144 7463 10145
subst 10161 10163 10025 10192 10193
* 9565 9951
+ 10148 10195
* 9569 9954
+ 10151 10197
= 10198 1
+ 10022 10195
+ 10028 10197
= 10201 10142
= 10197 1
+ 2110 9756
+ 2110 10204
+ 10205 10205
+ 1094 9758
+ 1094 10207
+ 10208 10208
= 10209 1
+ 10204 10205
+ 2110 10211
+ 10207 10208
+ 1094 10213
= 10214 6344
= 10213 1
+ 9756 10205
+ 2110 10217
+ 9758 10208
+ 1094 10219
= 10220 6344
= 10219 1
+ 7167 10205
+ 127 10223
+ 7209 10208
+ 142 10225
= 10226 143
= 10225 1
+ 2110 9767
+ 2110 10229
+ 1407 10230
+ 142 7210
+ 1094 10232
+ 1094 10233
+ 1406 10234
= 10235 1
+ 1407 10229
+ 2110 10237
+ 1406 10233
+ 1094 10239
= 10240 6344
= 10239 1
+ 2110 9768
+ 1406 10232
+ 1094 10244
= 10245 6344
refl 10243
law 10247
subst 10246 9768 7170 9773 10248
spec 8204 9767 8210
subst 10242 10243 7666 10249 10250
refl 10238
law 10252
subst 10241 10237 7666 10251 10253
spec 8204 10229 8210
subst 10236 10238 7667 10254 10255
+ 1407 10205
+ 1407 10257
+ 1406 10208
+ 1406 10259
= 10260 5949
= 10259 1
+ 1407 10204
+ 2110 10263
+ 1406 10207
+ 1094 10265
= 10266 6344
= 10265 1
+ 2110 9774
+ 1094 9776
= 10270 6344
refl 10269
law 10272
subst 10271 9774 9767 9779 10273
spec 8204 9756 8210
subst 10268 10269 10229 10274 10275
refl 10264
law 10277
subst 10267 10263 10229 10276 10278
spec 8204 10204 8210
subst 10262 10264 10230 10279 10280
refl 10258
law 10282
subst 10261 10257 10230 10281 10283
spec 8886 10205 8891
subst 10228 10258 10231 10284 10285
subst 10228 10231 7667 10256 10286
refl 10224
law 10288
subst 10227 10223 7667 10287 10289
spec 9791 10205 9792
subst 10222 10224 7779 10290 10291
subst 10222 7779 7461 7795 10292
refl 10218
law 10294
subst 10221 10217 7461 10293 10295
+ 10207 1
+ 1094 9789
= 10297 10298
spec 9191 9756 9192
spec 10299 10205 10300
subst 10216 10218 7462 10296 10301
refl 10212
law 10303
subst 10215 10211 7462 10302 10304
+ 10208 1
+ 1094 10297
= 10306 10307
spec 9191 10204 9192
spec 10308 10205 10309
subst 10210 10212 7463 10305 10310
* 127 9951
+ 10312 10312
* 142 9954
+ 10314 10314
= 10315 1
+ 10205 10312
+ 10208 10314
= 10318 10306
= 10314 1
+ 127 8302
+ 142 8319
= 10322 1
+ 127 8301
+ 2110 10324
+ 142 8318
+ 1094 10326
= 10327 6344
spec 7363 7167 7369
refl 10325
law 10330
subst 10328 10324 10204 10329 10331
spec 7363 8301 7369
subst 10323 10325 10205 10332 10333
* 127 9950
+ 9804 10335
* 142 9953
+ 9807 10337
= 10338 1
+ 127 10335
+ 142 10337
= 10341 143
= 10337 1
* 127 9566
+ 163 10344
* 142 9570
+ 161 10346
= 10347 1
+ 2110 10344
+ 1094 10346
= 10350 6344
= 10346 1
+ 163 9805
+ 161 9808
= 10354 1
+ 2110 9805
+ 1094 9808
= 10357 6344
refl 10356
law 10359
subst 10358 9805 7167 9823 10360
= 10354 9827
refl 10353
law 10363
subst 10362 163 2110 6594 10364
subst 10355 10356 8301 10361 10365
* 142 25
+ 161 831
= 10367 10368
spec 9820 5 9821
spec 10369 9565 10370
subst 10352 10353 8301 10366 10371
refl 10349
law 10373
subst 10351 10344 8301 10372 10374
+ 1 10346
= 10347 10376
refl 10345
law 10378
subst 10377 163 2110 6594 10379
subst 10348 10349 8302 10375 10380
spec 10369 9566 10370
subst 10343 10345 8302 10381 10382
refl 10340
law 10384
subst 10342 10335 8302 10383 10385
+ 1 10337
= 10338 10387
refl 10336
law 10389
subst 10388 9804 127 9829 10390
subst 10339 10340 10321 10386 10391
spec 9836 9950 9837
subst 10320 10336 10321 10392 10393
subst 10320 10321 10205 10334 10394
refl 10317
law 10396
subst 10319 10312 10205 10395 10397
+ 1 10314
= 10315 10399
refl 10313
law 10401
subst 10400 10312 10205 10395 10402
subst 10316 10317 10206 10398 10403
spec 9605 9951 9611
subst 10203 10313 10206 10404 10405
subst 10203 10206 7463 10311 10406
refl 10200
law 10408
subst 10202 10195 7463 10407 10409
+ 1 10197
= 10198 10411
= 10151 1
* 5 9950
+ 5809 10414
* 17 9953
+ 5875 10416
= 10417 1
+ 5 10414
+ 17 10416
= 10420 25
= 10416 1
* 5 9566
+ 247 10423
* 17 9570
+ 246 10425
= 10426 534
= 10425 1
* 5 9565
+ 247 10429
* 17 9569
+ 246 10431
= 10432 534
* 17 143
+ 1094 70
= 10434 10435
spec 5896 127 5897
spec 10436 127 10437
refl 10430
law 10439
subst 10433 10429 6191 10438 10440
* 17 25
+ 246 70
= 10442 10443
spec 5896 5 5897
spec 10444 9565 10445
subst 10428 10430 8973 10441 10446
refl 10424
law 10448
subst 10427 10423 8973 10447 10449
spec 10444 9566 10445
subst 10422 10424 10021 10450 10451
refl 10419
law 10453
subst 10421 10414 10021 10452 10454
+ 1 10416
= 10417 10456
refl 10415
law 10458
subst 10457 5809 5 5880 10459
subst 10418 10419 10022 10455 10460
spec 5892 9950 5898
subst 10413 10415 10022 10461 10462
refl 10196
law 10464
subst 10412 10148 10022 10463 10465
subst 10199 10200 10159 10410 10466
spec 9619 9951 9620
subst 10158 10196 10159 10467 10468
subst 10158 10159 10025 10194 10469
refl 10155
law 10471
subst 10157 10149 10025 10470 10472
+ 1 10152
= 10153 10474
refl 10150
law 10476
subst 10475 10148 10022 10463 10477
subst 10154 10155 10026 10473 10478
* 9953 1
+ 70 9617
= 10480 10481
spec 6556 9566 6557
spec 10482 9951 10483
subst 10020 10150 10026 10479 10484
subst 10020 10026 7473 10147 10485
refl 10017
law 10487
subst 10019 10011 7473 10486 10488
+ 1 10014
= 10015 10490
= 10013 1
* 51 9950
+ 419 10493
* 51 9953
+ 419 10495
= 10496 1
+ 51 10493
+ 51 10495
= 10499 290
= 10495 1
* 51 9566
+ 3800 10502
* 51 9570
+ 4419 10504
= 10505 1
+ 5 10502
+ 17 10504
= 10508 25
= 10504 1
+ 3800 9858
+ 4419 9860
= 10512 1
+ 5 9858
+ 17 9860
= 10515 25
refl 10514
law 10517
subst 10516 9858 9565 9888 10518
= 10512 9892
refl 10511
law 10521
subst 10520 3800 5 5855 10522
subst 10513 10514 9566 10519 10523
spec 7041 9565 7042
subst 10510 10511 9566 10524 10525
refl 10507
law 10527
subst 10509 10502 9566 10526 10528
+ 1 10504
= 10505 10530
refl 10503
law 10532
subst 10531 3800 5 5855 10533
subst 10506 10507 9950 10529 10534
spec 7041 9566 7042
subst 10501 10503 9950 10535 10536
refl 10498
law 10538
subst 10500 10493 9950 10537 10539
+ 1 10495
= 10496 10541
refl 10494
law 10543
subst 10542 419 51 9894 10544
subst 10497 10498 9951 10540 10545
spec 9901 9950 9902
subst 10492 10494 9951 10546 10547
refl 10012
law 10549
subst 10491 10010 9951 10548 10550
subst 10016 10017 9957 10489 10551
* 9954 1
+ 55 10480
= 10553 10554
spec 3823 9950 3824
spec 10555 9951 10556
subst 9956 10012 9957 10552 10557
subst 9956 9957 7190 10009 10558
* 9951 7131
* 9954 7134
= 10561 10553
= 7134 1
+ 9950 51
+ 9953 51
= 10565 1
+ 5 9567
spec 9647 9566 9652
+ 5 9640
+ 17 9641
= 10570 25
refl 10569
law 10572
subst 10571 9640 9567 9688 10573
spec 9997 51 9998
subst 10566 10569 10567 10574 10575
subst 10566 10567 9951 10568 10576
= 7134 6671
= 7133 1
* 3444 1266
* 3444 1218
= 10581 1
+ 1266 1266
+ 1218 1218
= 10584 1
+ 5 9691
+ 142 1218
+ 17 10587
= 10588 25
refl 10586
law 10590
subst 10589 9691 9566 9692 10591
+ 1218 1
= 10593 7434
spec 6243 127 6244
spec 10594 1266 10595
subst 10585 10586 9950 10592 10596
* 51 1266
+ 10598 10598
* 51 1218
+ 10600 10600
= 10601 1
+ 1266 10598
+ 1218 10600
= 10604 10593
= 10600 1
+ 3800 4397
+ 4419 9868
= 10608 1
+ 5 4397
+ 17 9868
= 10611 25
refl 10610
law 10613
subst 10612 4397 127 4398 10614
= 10608 9877
refl 10607
law 10617
subst 10616 3800 5 5855 10618
subst 10609 10610 1266 10615 10619
spec 7041 127 7042
subst 10606 10607 1266 10620 10621
refl 10603
law 10623
subst 10605 10598 1266 10622 10624
+ 1 10600
= 10601 10626
refl 10599
law 10628
subst 10627 10598 1266 10622 10629
subst 10602 10603 10583 10625 10630
spec 3819 1266 3825
subst 10582 10599 10583 10631 10632
subst 10582 10583 9950 10597 10633
* 3444 150
* 3444 148
= 10636 3817
refl 10635
law 10638
subst 10637 150 1266 9694 10639
* 1 148
= 7133 10641
refl 7130
law 10643
subst 10642 326 3444 3524 10644
subst 10579 10635 10580 10640 10645
subst 10579 10580 9950 10634 10646
refl 7131
law 10648
subst 10578 7130 9950 10647 10649
subst 10563 10564 9951 10577 10650
refl 10560
law 10652
subst 10562 7131 9951 10651 10653
* 1 7134
= 7135 10655
refl 7132
law 10657
subst 10656 7131 9951 10651 10658
subst 7136 10560 9952 10654 10659
subst 7136 9952 7190 10559 10660
subst 7136 7190 7141 9949 10661
subst 7136 7141 7104 7166 10662
* 1294 1294
= 10664 7135
refl 17
law 10666
subst 702 17 150 7162 10667
subst 10665 150 17 10668 10658
subst 7129 7132 7104 10663 10669
= 249 7128
= 1 7127
refl 5731
law 10673
subst 10672 5731 795 1907 10674
subst 4314 795 5731 10675 4316
refl 7126
law 10677
subst 10671 5731 795 10676 10678
subst 7125 7126 7104 10670 10679
subst 7124 2058 7104 10680 1907
= 1 4464
+ 2841 1
+ 1 2841
= 10683 10684
spec 15 2789 1907
spec 10685 2553 10686
refl 6021
law 10688
subst 10682 6021 7122 10687 10689
subst 7123 6021 7104 10681 10690
= 3952 4588
= 1 6186
= 1 2841
= 2841 1
+ 5761 0
* 10696 10696
* 326 795
+ 10698 0
* 10699 10699
= 10700 1
* 3446 1406
* 3446 2058
= 10703 1
* 51 1406
* 3445 1406
+ 10705 10706
* 51 2058
* 3445 2058
+ 10708 10709
= 10710 1
+ 1406 10706
+ 2058 10709
= 10713 5964
= 10709 1
* 3444 1406
+ 10705 10716
* 3444 2058
+ 10708 10718
= 10719 1
+ 1406 10716
+ 2058 10718
= 10722 5964
= 10718 1
+ 10705 10705
+ 10708 10708
= 10726 1
+ 1406 10705
+ 2058 10708
= 10729 5964
spec 56 1406 1907
refl 10728
law 10732
subst 10730 10705 1406 10731 10733
+ 1 10708
= 10726 10735
refl 10725
law 10737
subst 10736 10705 1406 10731 10738
subst 10727 10728 7209 10734 10739
spec 3819 1406 3825
subst 10724 10725 7209 10740 10741
refl 10721
law 10743
subst 10723 10716 7209 10742 10744
+ 1 10718
= 10719 10746
refl 10717
law 10748
subst 10747 10705 1406 10731 10749
subst 10720 10721 7210 10745 10750
spec 7068 1406 7069
subst 10715 10717 7210 10751 10752
refl 10712
law 10754
subst 10714 10706 7210 10753 10755
+ 1 10709
= 10710 10757
refl 10707
law 10759
subst 10758 10705 1406 10731 10760
subst 10711 10712 7211 10756 10761
spec 7084 1406 7085
subst 10704 10707 7211 10762 10763
* 1 2058
= 6186 10765
refl 6184
law 10767
subst 10766 1307 3446 3534 10768
subst 6187 10702 7211 10764 10769
subst 10693 6184 7211 10770 10768
* 9569 9569
+ 795 795
* 10773 10773
= 10774 1
+ 7209 7209
+ 2058 2058
+ 10777 1
+ 2058 5964
= 10778 10779
+ 2553 5
+ 10781 1
+ 2553 8
= 10782 10783
all 10784
spec 23 1406 1907
spec 10785 1406 10786
spec 10780 7209 10787
+ 9808 9808
* 795 10773
+ 10790 10790
= 10791 1
+ 7209 9808
+ 10777 10790
= 10794 10778
* 795 4380
+ 2058 798
= 10796 10797
* 1075 8
+ 1369 1371
= 10799 10800
all 10801
spec 74 142 1907
spec 10802 142 10803
spec 10798 142 10804
refl 10793
law 10806
subst 10795 9808 7209 10805 10807
+ 1 10790
= 10791 10809
refl 10789
law 10811
subst 10810 9808 7209 10805 10812
subst 10792 10793 10776 10808 10813
* 10773 1
+ 798 798
= 10815 10816
+ 1075 5
* 10818 1
+ 1371 59
= 10819 10820
all 10821
spec 80 142 1907
spec 10822 142 10823
spec 10817 9569 10824
subst 10775 10789 10776 10814 10825
subst 10775 10776 7211 10788 10826
* 9569 10696
* 10773 10699
= 10829 10815
= 10699 1
+ 9569 0
add0 9569
law 10833
= 10699 5282
= 10698 1
* 3444 795
= 10837 1
+ 4407 4407
= 10839 1
+ 795 4407
= 10841 4380
spec 56 142 1907
refl 9872
law 10844
subst 10842 9868 142 10843 10845
+ 1 4407
= 10839 10847
refl 9869
law 10849
subst 10848 9868 142 10843 10850
subst 10840 9872 9569 10846 10851
spec 3819 142 3825
subst 10838 9869 9569 10852 10853
* 1 795
= 10698 10855
refl 5761
law 10857
subst 10856 326 3444 3524 10858
subst 10836 9923 9569 10854 10859
refl 10696
law 10861
subst 10835 5761 9569 10860 10862
subst 10831 10832 9569 10834 10863
refl 10828
law 10865
subst 10830 10696 9569 10864 10866
* 1 10699
= 10700 10868
refl 10697
law 10870
subst 10869 10696 9569 10864 10871
subst 10701 10828 10772 10867 10872
subst 10701 10772 7211 10827 10873
subst 10701 7211 6184 10771 10874
= 249 10700
= 1 10699
subst 10877 10696 2294 1907 10862
refl 2294
law 10879
subst 5066 2294 10696 10878 10880
subst 10876 10696 2294 10881 10871
subst 10695 10697 6184 10875 10882
refl 2789
law 10884
subst 10694 2789 6184 10883 10885
subst 10693 6184 2789 10886 10768
refl 7122
law 10888
subst 10692 2789 6184 10887 10889
subst 7121 7122 7104 10691 10890
mp 7105 7119 10891
subst 6187 6188 6185 7102 10892
* 1406 3446
* 2058 3446
= 10895 1
* 1406 51
* 1406 3445
+ 10897 10898
* 2058 51
* 2058 3445
+ 10900 10901
= 10902 1
+ 1406 10898
+ 2058 10901
= 10905 5964
= 10901 1
* 1406 3444
+ 10897 10908
* 2058 3444
+ 10900 10910
= 10911 1
+ 1406 10908
+ 2058 10910
= 10914 5964
= 10910 1
+ 10897 10897
+ 10900 10900
= 10918 1
+ 1406 10897
+ 2058 10900
= 10921 5964
spec 53 1406 1907
refl 10920
law 10924
subst 10922 10897 1406 10923 10925
+ 1 10900
= 10918 10927
refl 10917
law 10929
subst 10928 10897 1406 10923 10930
subst 10919 10920 7209 10926 10931
* 2058 290
+ 10900 6179
= 10933 10934
* 2553 8
* 2553 5
* 2553 1
+ 10937 10938
= 10936 10939
all 10940
spec 74 1406 1907
spec 10941 51 10942
spec 10935 51 10943
subst 10916 10917 7209 10932 10944
refl 10913
law 10946
subst 10915 10908 7209 10945 10947
+ 1 10910
= 10911 10949
refl 10909
law 10951
subst 10950 10897 1406 10923 10952
subst 10912 10913 7210 10948 10953
spec 10935 3444 10943
subst 10907 10909 7210 10954 10955
refl 10904
law 10957
subst 10906 10898 7210 10956 10958
+ 1 10901
= 10902 10960
refl 10899
law 10962
subst 10961 10897 1406 10923 10963
subst 10903 10904 7211 10959 10964
spec 10935 3445 10943
subst 10896 10899 7211 10965 10966
= 6182 6179
* 1406 1307
refl 10969
law 10970
subst 10968 1307 3446 3534 10971
subst 6183 10894 7211 10967 10972
subst 6183 7211 6184 10771 10973
subst 6183 6184 6185 10893 10974
subst 6181 1307 208 1907 10975
mp 6165 6178 10976
mp 6162 1907 10977
intro 10978
gen 10979
mp 3427 3547 10980
intro 10981
dne 10982
refl 1407
law 10984
subst 2815 1407 6112 10983 10985
mp 6113 6161 10986
= 2883 1675
= 2294 313
imp 10989 621
imp 10990 89
imp 10991 89
imp 3222 10992
imp 10993 89
imp 10994 89
imp 10988 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
= 2927 1675
= 2557 313
imp 11005 621
imp 11006 89
imp 11007 89
imp 3265 11008
imp 11009 89
imp 11010 89
imp 11004 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
= 2883 4859
= 3221 246
= 2294 4810
imp 1613 89
imp 11022 11023
imp 11024 89
imp 11025 89
imp 11021 11026
imp 11027 89
imp 11028 89
imp 11020 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
spec 11017 5 1907
spec 11032 1 1907
= 2883 1
+ 3571 0
= 11038 1
= 1293 3583
= 1 69
= 5969 2553
imp 11042 89
all 11043
imp 11044 89
* 4359 4359
= 5998 11046
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 11045 11051
imp 11052 89
* 69 69
+ 11054 1
= 11055 2553
imp 11056 89
all 11057
imp 11058 89
s 69
* 11060 11060
= 5998 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11059 11066
imp 11067 89
* 898 898
+ 11069 1
= 11070 2789
imp 11071 89
all 11072
imp 11073 89
s 2789
+ 11075 1
* 5918 5918
= 11076 11077
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
imp 11074 11082
imp 11083 89
= 442 2789
imp 11085 89
all 11086
imp 11087 89
= 11076 436
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 11088 11093
imp 11094 89
= 69 1
imp 11095 11096
imp 11084 11097
= 534 2841
imp 11099 89
all 11100
imp 11101 89
+ 4505 1
= 11103 1636
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 11102 11108
imp 11109 89
= 442 2841
imp 11111 89
all 11112
imp 11113 89
= 11103 436
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11114 11119
imp 11120 89
imp 11121 119
imp 11110 11122
all 11123
spec 1647 2058 1907
spec 11124 59 11125
spec 11098 795 11126
= 11070 5
imp 11128 89
all 11129
imp 11130 89
= 7 11077
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11131 11136
imp 11137 89
* 59 59
= 11054 1
* 247 249
* 246 247
= 11142 1
* 6094 249
* 6115 247
= 11145 1
* 6115 127
= 2553 11147
* 11147 208
= 3549 11149
* 6137 142
* 11151 208
= 3552 11152
= 2789 11151
imp 11153 11154
spec 3562 11147 3563
spec 11155 1 11156
* 11151 1
= 3566 11158
* 11147 1307
* 1307 2789
= 11161 1
* 1307 11147
* 1307 11151
= 11164 1
+ 6376 6376
+ 6376 11166
+ 6376 11167
+ 6297 11168
+ 6297 11169
+ 6297 11170
+ 6297 11171
+ 127 11172
+ 127 11173
+ 127 11174
+ 127 11175
* 11151 1307
= 1 11177
= 11177 1
+ 6297 6376
+ 127 11180
* 11181 3446
* 142 795
* 142 1075
+ 11183 11184
+ 142 11185
* 11186 3446
= 11187 1
+ 127 9565
+ 127 11189
+ 11190 11172
+ 142 9569
+ 142 11192
+ 11184 11184
+ 11184 11194
+ 11184 11195
+ 11183 11196
+ 11183 11197
+ 11183 11198
+ 11183 11199
+ 11193 11200
= 11201 1
+ 11189 11172
+ 127 11203
+ 11192 11200
+ 142 11205
= 11206 143
= 11205 1
+ 9565 11172
+ 127 11209
+ 9569 11200
+ 142 11211
= 11212 143
spec 9674 11172 9675
refl 11210
law 11215
subst 11213 11209 11174 11214 11216
+ 11192 1
+ 142 9672
= 11218 11219
spec 8924 9565 8925
spec 11220 11172 11221
subst 11208 11210 11175 11217 11222
refl 11204
law 11224
subst 11207 11203 11175 11223 11225
+ 11193 1
+ 142 11218
= 11227 11228
spec 8924 11189 8925
spec 11229 11172 11230
subst 11202 11204 11176 11226 11231
* 127 3446
* 11180 3446
+ 11233 11234
* 142 3446
* 11185 3446
+ 11236 11237
= 11238 1
+ 11190 11234
+ 11193 11237
= 11241 11227
= 11237 1
+ 6297 6297
+ 6297 11244
+ 6297 11245
+ 11246 11168
+ 11183 11183
+ 11183 11248
+ 11183 11249
+ 11250 11196
= 11251 1
+ 11245 11168
+ 6297 11253
+ 11249 11196
+ 11183 11255
+ 11183 1
= 11256 11257
= 11255 1
+ 11244 11168
+ 6297 11260
+ 11248 11196
+ 11183 11262
= 11263 11257
+ 11248 1
+ 11183 11257
= 11265 11266
* 795 1075
+ 11268 5
+ 11269 1
+ 11268 8
= 11270 11271
all 11272
spec 23 6297 1907
spec 11273 6297 11274
spec 11267 11168 11275
refl 11261
law 11277
subst 11264 11260 11170 11276 11278
+ 11249 1
+ 11183 11265
= 11280 11281
spec 11273 11244 11274
spec 11282 11168 11283
subst 11259 11261 11171 11279 11284
refl 11254
law 11286
subst 11258 11253 11171 11285 11287
+ 11250 1
+ 11183 11280
= 11289 11290
spec 11273 11245 11274
spec 11291 11168 11292
subst 11252 11254 11172 11288 11293
* 6297 3446
* 6376 3446
+ 11295 11296
* 11183 3446
* 11184 3446
+ 11298 11299
= 11300 1
+ 11246 11296
+ 11250 11299
= 11303 11289
= 11299 1
* 6376 51
* 6376 3445
+ 11306 11307
* 11184 51
* 11184 3445
+ 11309 11310
= 11311 1
+ 6376 11307
+ 11184 11310
+ 11184 1
= 11314 11315
= 11310 1
* 6376 3444
+ 11306 11318
* 11184 3444
+ 11309 11320
= 11321 1
+ 6376 11318
+ 11184 11320
= 11324 11315
= 11320 1
+ 11306 11306
+ 11309 11309
= 11328 1
+ 6376 11306
+ 11184 11309
= 11331 11315
spec 53 6376 1907
refl 11330
law 11334
subst 11332 11306 6376 11333 11335
+ 1 11309
= 11328 11337
refl 11327
law 11339
subst 11338 11306 6376 11333 11340
subst 11329 11330 11166 11336 11341
* 11184 290
* 11184 1
+ 11309 11344
= 11343 11345
* 795 2294
* 11347 8
* 11347 5
* 11347 1
+ 11349 11350
= 11348 11351
all 11352
spec 74 6376 1907
spec 11353 51 11354
spec 11346 51 11355
subst 11326 11327 11166 11342 11356
refl 11323
law 11358
subst 11325 11318 11166 11357 11359
+ 1 11320
= 11321 11361
refl 11319
law 11363
subst 11362 11306 6376 11333 11364
subst 11322 11323 11167 11360 11365
spec 11346 3444 11355
subst 11317 11319 11167 11366 11367
refl 11313
law 11369
subst 11316 11307 11167 11368 11370
+ 1 11310
= 11311 11372
refl 11308
law 11374
subst 11373 11306 6376 11333 11375
subst 11312 11313 11168 11371 11376
spec 11346 3445 11355
subst 11305 11308 11168 11377 11378
refl 11302
law 11380
subst 11304 11296 11168 11379 11381
+ 1 11299
= 11300 11383
= 11298 1
* 6297 51
* 6297 3445
+ 11386 11387
* 11183 51
* 11183 3445
+ 11389 11390
= 11391 1
+ 6297 11387
+ 11183 11390
= 11394 11257
= 11390 1
* 6297 3444
+ 11386 11397
* 11183 3444
+ 11389 11399
= 11400 1
+ 6297 11397
+ 11183 11399
= 11403 11257
= 11399 1
+ 11386 11386
+ 11389 11389
= 11407 1
+ 6297 11386
+ 11183 11389
= 11410 11257
spec 53 6297 1907
refl 11409
law 11413
subst 11411 11386 6297 11412 11414
+ 1 11389
= 11407 11416
refl 11406
law 11418
subst 11417 11386 6297 11412 11419
subst 11408 11409 11244 11415 11420
* 11183 290
* 11183 1
+ 11389 11423
= 11422 11424
* 11268 8
* 11268 5
* 11268 1
+ 11427 11428
= 11426 11429
all 11430
spec 74 6297 1907
spec 11431 51 11432
spec 11425 51 11433
subst 11405 11406 11244 11421 11434
refl 11402
law 11436
subst 11404 11397 11244 11435 11437
+ 1 11399
= 11400 11439
refl 11398
law 11441
subst 11440 11386 6297 11412 11442
subst 11401 11402 11245 11438 11443
spec 11425 3444 11433
subst 11396 11398 11245 11444 11445
refl 11393
law 11447
subst 11395 11387 11245 11446 11448
+ 1 11390
= 11391 11450
refl 11388
law 11452
subst 11451 11386 6297 11412 11453
subst 11392 11393 11246 11449 11454
spec 11425 3445 11433
subst 11385 11388 11246 11455 11456
refl 11297
law 11458
subst 11384 11295 11246 11457 11459
subst 11301 11302 11247 11382 11460
* 11185 1
+ 11423 11344
= 11462 11463
* 11269 1
+ 11428 59
= 11465 11466
all 11467
spec 80 6297 1907
spec 11468 6376 11469
spec 11464 3446 11470
subst 11243 11297 11247 11461 11471
subst 11243 11247 11172 11294 11472
refl 11240
law 11474
subst 11242 11234 11172 11473 11475
+ 1 11237
= 11238 11477
= 11236 1
* 127 3445
+ 9804 11480
* 142 3445
+ 9807 11482
= 11483 1
+ 127 11480
+ 142 11482
= 11486 143
= 11482 1
* 127 3444
+ 9804 11489
* 142 3444
+ 9807 11491
= 11492 1
+ 127 11489
+ 142 11491
= 11495 143
= 11491 1
+ 9804 9804
+ 9807 9807
= 11499 1
+ 127 9804
+ 142 9807
= 11502 143
refl 11501
law 11504
subst 11503 9804 127 9829 11505
+ 1 9807
= 11499 11507
refl 11498
law 11509
subst 11508 9804 127 9829 11510
subst 11500 11501 9565 11506 11511
spec 9836 51 9837
subst 11497 11498 9565 11512 11513
refl 11494
law 11515
subst 11496 11489 9565 11514 11516
+ 1 11491
= 11492 11518
refl 11490
law 11520
subst 11519 9804 127 9829 11521
subst 11493 11494 11189 11517 11522
spec 9836 3444 9837
subst 11488 11490 11189 11523 11524
refl 11485
law 11526
subst 11487 11480 11189 11525 11527
+ 1 11482
= 11483 11529
refl 11481
law 11531
subst 11530 9804 127 9829 11532
subst 11484 11485 11190 11528 11533
spec 9836 3445 9837
subst 11479 11481 11190 11534 11535
refl 11235
law 11537
subst 11478 11233 11190 11536 11538
subst 11239 11240 11191 11476 11539
* 11186 1
+ 831 11462
= 11541 11542
spec 9609 11180 9610
spec 11543 3446 11544
subst 11188 11235 11191 11540 11545
subst 11188 11191 11176 11232 11546
* 11181 1307
* 11186 1307
= 11549 11541
refl 11548
law 11551
subst 11550 1307 3446 3534 11552
= 11177 3683
= 11151 1
+ 142 795
+ 51 11556
* 11557 127
+ 795 1075
+ 51 11559
* 11560 142
= 11561 1
* 11556 127
+ 4397 11563
* 11559 142
+ 9868 11565
= 11566 1
+ 127 11563
+ 142 11565
= 11569 143
= 11565 1
+ 950 1501
* 1075 142
+ 3578 11573
= 11574 1
+ 6297 1501
+ 11183 11573
= 11577 11257
spec 3696 127 3697
refl 11576
law 11580
subst 11578 1501 6376 11579 11581
+ 1 11573
= 11574 11583
= 798 10855
spec 66 142 1907
spec 11585 127 11586
refl 11572
law 11588
subst 11584 950 6297 11587 11589
subst 11575 11576 11180 11582 11590
* 11559 1
+ 798 1371
= 11592 11593
spec 10822 795 10823
spec 11594 127 11595
subst 11571 11572 11180 11591 11596
refl 11568
law 11598
subst 11570 11563 11180 11597 11599
+ 1 11565
= 11566 11601
refl 11564
law 11603
subst 11602 4397 127 4398 11604
subst 11567 11568 11181 11600 11605
* 11560 1
+ 55 11592
= 11607 11608
spec 3823 11556 3824
spec 11609 127 11610
subst 11562 11564 11181 11606 11611
= 11151 6591
= 6137 1
+ 11556 51
+ 11559 51
= 11616 1
+ 51 795
+ 142 11618
+ 795 290
+ 51 4380
= 11620 11621
+ 1075 8
+ 5 5721
= 11623 11624
all 11625
spec 34 142 1907
spec 11626 51 11627
spec 11622 795 11628
+ 795 51
+ 142 11630
+ 1075 51
+ 795 11632
= 11633 4380
+ 1 1075
= 5721 11635
spec 15 795 1907
spec 11636 51 11637
refl 11631
law 11639
subst 11634 11630 11618 11638 11640
+ 11559 1
+ 795 5721
= 11642 11643
+ 10818 1
= 11645 11623
all 11646
spec 23 142 1907
spec 11647 795 11648
spec 11644 51 11649
subst 11617 11631 11619 11641 11650
subst 11617 11619 11557 11629 11651
= 6137 6671
spec 11636 142 11637
refl 6115
law 11655
subst 11653 6114 11556 11654 11656
subst 11614 11615 11557 11652 11657
refl 11147
law 11659
subst 11613 6115 11557 11658 11660
subst 11555 11558 11181 11612 11661
refl 11160
law 11663
subst 11554 11147 11181 11662 11664
subst 11179 11548 11182 11553 11665
subst 11179 11182 11176 11547 11666
subst 11178 11160 11176 11667 11664
* 3446 11181
* 3446 11186
= 11670 1
+ 6297 11167
+ 6297 11672
+ 6297 11673
+ 127 11674
+ 127 11675
+ 127 11676
+ 11181 11677
+ 11183 11195
+ 11183 11679
+ 11183 11680
+ 142 11681
+ 142 11682
+ 142 11683
+ 11186 11684
= 11685 1
+ 11180 11677
+ 127 11687
+ 11185 11684
+ 142 11689
= 11690 143
= 11689 1
+ 127 11171
+ 127 11693
+ 127 11694
+ 6297 11695
+ 142 11199
+ 142 11697
+ 142 11698
+ 11183 11699
= 11700 1
+ 6297 11694
+ 127 11702
+ 11183 11698
+ 142 11704
= 11705 143
= 11704 1
+ 6297 11693
+ 127 11708
+ 11183 11697
+ 142 11710
= 11711 143
+ 11183 143
+ 142 11257
= 11713 11714
+ 11268 1
+ 5 11716
= 11271 11717
all 11718
spec 34 6297 1907
spec 11719 127 11720
spec 11715 11171 11721
refl 11709
law 11723
subst 11712 11708 11173 11722 11724
spec 11715 11693 11721
subst 11707 11709 11174 11725 11726
refl 11703
law 11728
subst 11706 11702 11174 11727 11729
spec 11715 11694 11721
subst 11701 11703 11175 11730 11731
+ 6376 11677
+ 6297 11733
+ 11184 11684
+ 11183 11735
= 11736 11257
= 11735 1
+ 6376 11676
+ 127 11739
+ 11184 11683
+ 142 11741
= 11742 143
= 11741 1
+ 6376 11675
+ 127 11745
+ 11184 11682
+ 142 11747
= 11748 143
= 11747 1
+ 6376 11674
+ 127 11751
+ 11184 11681
+ 142 11753
= 11754 143
= 11753 1
+ 6376 11673
+ 6297 11757
+ 11184 11680
+ 11183 11759
= 11760 11257
= 11759 1
+ 6376 11672
+ 6297 11763
+ 11184 11679
+ 11183 11765
= 11766 11257
+ 11184 11257
+ 11183 11315
= 11768 11769
+ 11347 8
+ 11347 1
+ 5 11772
= 11771 11773
all 11774
spec 34 6376 1907
spec 11775 6297 11776
spec 11770 11167 11777
refl 11764
law 11779
subst 11767 11763 11169 11778 11780
spec 11770 11672 11777
subst 11762 11764 11170 11781 11782
refl 11758
law 11784
subst 11761 11757 11170 11783 11785
spec 11770 11673 11777
subst 11756 11758 11171 11786 11787
refl 11752
law 11789
subst 11755 11751 11171 11788 11790
+ 11184 143
+ 142 11315
= 11792 11793
spec 11775 127 11776
spec 11794 11674 11795
subst 11750 11752 11693 11791 11796
refl 11746
law 11798
subst 11749 11745 11693 11797 11799
spec 11794 11675 11795
subst 11744 11746 11694 11800 11801
refl 11740
law 11803
subst 11743 11739 11694 11802 11804
spec 11794 11676 11795
subst 11738 11740 11695 11805 11806
refl 11734
law 11808
subst 11737 11733 11695 11807 11809
+ 11185 1
= 11811 11769
spec 11273 6376 11274
spec 11812 11677 11813
subst 11692 11734 11696 11810 11814
subst 11692 11696 11175 11732 11815
refl 11688
law 11817
subst 11691 11687 11175 11816 11818
+ 11186 1
+ 142 11811
= 11820 11821
spec 8924 11180 8925
spec 11822 11677 11823
subst 11686 11688 11176 11819 11824
* 51 11181
* 3445 11181
+ 11826 11827
* 51 11186
* 3445 11186
+ 11829 11830
= 11831 1
+ 11181 11827
+ 11186 11830
= 11834 11820
= 11830 1
+ 6297 11166
+ 6297 11837
+ 127 11838
+ 127 11839
+ 11181 11840
+ 11183 11194
+ 11183 11842
+ 142 11843
+ 142 11844
+ 11186 11845
= 11846 1
+ 11180 11840
+ 127 11848
+ 11185 11845
+ 142 11850
= 11851 143
= 11850 1
+ 127 11673
+ 127 11854
+ 6297 11855
+ 142 11680
+ 142 11857
+ 11183 11858
= 11859 1
+ 6297 11854
+ 127 11861
+ 11183 11857
+ 142 11863
= 11864 143
spec 11715 11673 11721
refl 11862
law 11867
subst 11865 11861 11675 11866 11868
spec 11715 11854 11721
subst 11860 11862 11676 11869 11870
+ 6376 11840
+ 6297 11872
+ 11184 11845
+ 11183 11874
= 11875 11257
= 11874 1
+ 6376 11839
+ 127 11878
+ 11184 11844
+ 142 11880
= 11881 143
= 11880 1
+ 6376 11838
+ 127 11884
+ 11184 11843
+ 142 11886
= 11887 143
= 11886 1
+ 6376 11837
+ 6297 11890
+ 11184 11842
+ 11183 11892
= 11893 11257
spec 11770 11166 11777
refl 11891
law 11896
subst 11894 11890 11672 11895 11897
spec 11770 11837 11777
subst 11889 11891 11673 11898 11899
refl 11885
law 11901
subst 11888 11884 11673 11900 11902
spec 11794 11838 11795
subst 11883 11885 11854 11903 11904
refl 11879
law 11906
subst 11882 11878 11854 11905 11907
spec 11794 11839 11795
subst 11877 11879 11855 11908 11909
refl 11873
law 11911
subst 11876 11872 11855 11910 11912
spec 11812 11840 11813
subst 11853 11873 11856 11913 11914
subst 11853 11856 11676 11871 11915
refl 11849
law 11917
subst 11852 11848 11676 11916 11918
spec 11822 11840 11823
subst 11847 11849 11677 11919 11920
* 3444 11181
+ 11826 11922
* 3444 11186
+ 11829 11924
= 11925 1
+ 11181 11922
+ 11186 11924
= 11928 11820
= 11924 1
+ 11181 11181
+ 11186 11186
= 11932 1
+ 11180 11181
+ 127 11934
+ 11185 11186
+ 142 11936
= 11937 143
= 11936 1
+ 127 11837
+ 6297 11940
spec 11715 11837 11721
+ 6376 11181
+ 6297 11943
+ 11184 11186
+ 11183 11945
= 11946 11257
= 11945 1
+ 6376 11180
+ 127 11949
+ 11184 11185
+ 142 11951
= 11952 143
spec 11770 6376 11777
refl 11950
law 11955
subst 11953 11949 11837 11954 11956
spec 11794 11180 11795
subst 11948 11950 11940 11957 11958
refl 11944
law 11960
subst 11947 11943 11940 11959 11961
spec 11812 11181 11813
subst 11939 11944 11941 11962 11963
subst 11939 11941 11839 11942 11964
refl 11935
law 11966
subst 11938 11934 11839 11965 11967
spec 11822 11181 11823
subst 11933 11935 11840 11968 11969
+ 11826 11826
+ 11829 11829
= 11972 1
+ 11181 11826
+ 11186 11829
= 11975 11820
= 11829 1
* 51 11180
+ 4397 11978
* 51 11185
+ 9868 11980
= 11981 1
+ 127 11978
+ 142 11980
= 11984 143
= 11980 1
* 51 6297
* 51 6376
+ 11987 11988
* 51 11183
* 51 11184
+ 11990 11991
= 11992 1
+ 6297 11988
+ 11183 11991
= 11995 11257
spec 56 6376 1907
refl 11994
law 11998
subst 11996 11988 6376 11997 11999
+ 1 11991
= 11992 12001
spec 56 6297 1907
refl 11989
law 12004
subst 12002 11987 6297 12003 12005
subst 11993 11994 11180 12000 12006
* 51 11257
+ 11990 55
= 12008 12009
spec 3803 6297 3804
spec 12010 6376 12011
subst 11986 11989 11180 12007 12012
refl 11983
law 12014
subst 11985 11978 11180 12013 12015
+ 1 11980
= 11981 12017
refl 11979
law 12019
subst 12018 4397 127 4398 12020
subst 11982 11983 11181 12016 12021
spec 9885 11180 9886
subst 11977 11979 11181 12022 12023
refl 11974
law 12025
subst 11976 11826 11181 12024 12026
+ 1 11829
= 11972 12028
refl 11971
law 12030
subst 12029 11826 11181 12024 12031
subst 11973 11974 11931 12027 12032
spec 3819 11181 3825
subst 11930 11971 11931 12033 12034
subst 11930 11931 11840 11970 12035
refl 11927
law 12037
subst 11929 11922 11840 12036 12038
+ 1 11924
= 11925 12040
refl 11923
law 12042
subst 12041 11826 11181 12024 12043
subst 11926 11927 11841 12039 12044
spec 7068 11181 7069
subst 11836 11923 11841 12045 12046
subst 11836 11841 11677 11921 12047
refl 11833
law 12049
subst 11835 11827 11677 12048 12050
+ 1 11830
= 11831 12052
refl 11828
law 12054
subst 12053 11826 11181 12024 12055
subst 11832 11833 11678 12051 12056
spec 7084 11181 7085
subst 11671 11828 11678 12057 12058
subst 11671 11678 11176 11825 12059
* 3446 11147
* 3446 11151
= 12062 7082
refl 12061
law 12064
subst 12063 11147 11181 11662 12065
* 1 11151
= 11164 12067
refl 11163
law 12069
subst 12068 1307 3446 3534 12070
subst 11165 12061 11669 12066 12071
subst 11165 11669 11176 12060 12072
subst 11165 11176 11160 11668 12073
+ 2841 7111
+ 2841 11163
= 12075 12076
+ 1 11161
+ 1 11164
= 12078 12079
= 11161 11164
imp 12080 12081
* 1307 2841
+ 1 12083
= 12084 13
= 12083 5
imp 12085 12086
all 12087
spec 46 7111 1907
spec 12088 11163 12089
spec 12082 2841 12090
+ 2884 11161
= 12092 1
+ 2841 2884
= 4598 1
+ 2928 2884
= 12096 1
+ 10698 51
* 12098 12098
= 12099 1
* 326 1389
+ 12101 51
* 12102 12102
+ 1075 142
* 326 12104
+ 12105 51
* 12106 12106
= 12107 1
+ 795 1389
+ 12109 51
* 12110 127
* 1307 12111
+ 12099 12112
+ 1075 12104
+ 12114 51
* 12115 142
* 1307 12116
+ 249 12117
+ 2884 11164
= 12118 12119
+ 3571 51
= 1 12121
refl 12098
law 12123
subst 12122 12098 2557 1907 12124
+ 5721 51
* 12126 142
* 1307 12127
+ 2884 12128
= 12129 12119
= 1 12104
refl 1389
law 12132
subst 12131 1389 142 1907 12133
refl 12076
law 12135
subst 12130 142 1389 12134 12136
subst 12120 2557 12098 12125 12137
+ 2058 10777
+ 2058 12139
+ 795 12140
+ 795 12141
+ 795 12142
+ 795 12143
+ 6376 12144
+ 6376 12145
+ 6376 12146
+ 6376 12147
+ 6376 12148
+ 6376 12149
+ 6376 12150
+ 6376 12151
+ 1407 12152
+ 1407 12153
+ 1407 12154
+ 1407 12155
+ 127 12156
+ 127 12157
+ 127 12158
+ 127 12159
+ 51 12160
* 12121 12121
+ 12162 12117
= 1 12163
= 12163 1
+ 51 12144
+ 6376 11168
+ 6376 12167
+ 6376 12168
+ 6376 12169
+ 1407 12170
+ 1407 12171
+ 1407 12172
+ 1407 12173
+ 127 12174
+ 127 12175
+ 127 12176
+ 127 12177
+ 12166 12178
+ 1075 3942
+ 1075 12180
+ 1075 12181
+ 1075 12182
+ 51 12183
+ 11184 11196
+ 11184 12185
+ 11184 12186
+ 11184 12187
+ 1406 12188
+ 1406 12189
+ 1406 12190
+ 1406 12191
+ 142 12192
+ 142 12193
+ 142 12194
+ 142 12195
+ 12184 12196
= 12197 1
+ 12144 12178
+ 51 12199
+ 12183 12196
+ 51 12201
= 12202 290
= 12201 1
+ 6376 12143
+ 6376 12205
+ 6376 12206
+ 6376 12207
+ 6376 12208
+ 6376 12209
+ 6376 12210
+ 6376 12211
+ 1407 12212
+ 1407 12213
+ 1407 12214
+ 1407 12215
+ 127 12216
+ 127 12217
+ 127 12218
+ 127 12219
+ 795 12220
+ 11184 12182
+ 11184 12222
+ 11184 12223
+ 11184 12224
+ 11184 12225
+ 11184 12226
+ 11184 12227
+ 11184 12228
+ 1406 12229
+ 1406 12230
+ 1406 12231
+ 1406 12232
+ 142 12233
+ 142 12234
+ 142 12235
+ 142 12236
+ 1075 12237
= 12238 1
+ 795 12219
+ 127 12240
+ 1075 12236
+ 142 12242
= 12243 143
= 12242 1
+ 795 12218
+ 127 12246
+ 1075 12235
+ 142 12248
= 12249 143
= 12248 1
+ 795 12217
+ 127 12252
+ 1075 12234
+ 142 12254
= 12255 143
= 12254 1
+ 795 12216
+ 127 12258
+ 1075 12233
+ 142 12260
= 12261 143
= 12260 1
+ 795 12215
+ 1407 12264
+ 1075 12232
+ 1406 12266
= 12267 5949
= 12266 1
+ 795 12214
+ 1407 12270
+ 1075 12231
+ 1406 12272
= 12273 5949
= 12272 1
+ 795 12213
+ 1407 12276
+ 1075 12230
+ 1406 12278
= 12279 5949
= 12278 1
+ 795 12212
+ 1407 12282
+ 1075 12229
+ 1406 12284
= 12285 5949
= 12284 1
+ 795 12211
+ 6376 12288
+ 1075 12228
+ 11184 12290
= 12291 11315
= 12290 1
+ 795 12210
+ 6376 12294
+ 1075 12227
+ 11184 12296
= 12297 11315
= 12296 1
+ 795 12209
+ 6376 12300
+ 1075 12226
+ 11184 12302
= 12303 11315
= 12302 1
+ 795 12208
+ 6376 12306
+ 1075 12225
+ 11184 12308
= 12309 11315
= 12308 1
+ 795 12207
+ 6376 12312
+ 1075 12224
+ 11184 12314
= 12315 11315
= 12314 1
+ 795 12206
+ 6376 12318
+ 1075 12223
+ 11184 12320
= 12321 11315
= 12320 1
+ 795 12205
+ 6376 12324
+ 1075 12222
+ 11184 12326
= 12327 11315
+ 1075 11315
+ 11184 5721
= 12329 12330
+ 2294 8
+ 5 3971
= 12332 12333
all 12334
spec 34 795 1907
spec 12335 6376 12336
spec 12331 12143 12337
refl 12325
law 12339
subst 12328 12324 12145 12338 12340
spec 12331 12205 12337
subst 12323 12325 12146 12341 12342
refl 12319
law 12344
subst 12322 12318 12146 12343 12345
spec 12331 12206 12337
subst 12317 12319 12147 12346 12347
refl 12313
law 12349
subst 12316 12312 12147 12348 12350
spec 12331 12207 12337
subst 12311 12313 12148 12351 12352
refl 12307
law 12354
subst 12310 12306 12148 12353 12355
spec 12331 12208 12337
subst 12305 12307 12149 12356 12357
refl 12301
law 12359
subst 12304 12300 12149 12358 12360
spec 12331 12209 12337
subst 12299 12301 12150 12361 12362
refl 12295
law 12364
subst 12298 12294 12150 12363 12365
spec 12331 12210 12337
subst 12293 12295 12151 12366 12367
refl 12289
law 12369
subst 12292 12288 12151 12368 12370
spec 12331 12211 12337
subst 12287 12289 12152 12371 12372
refl 12283
law 12374
subst 12286 12282 12152 12373 12375
+ 1075 5949
+ 1406 5721
= 12377 12378
spec 12335 1407 12336
spec 12379 12212 12380
subst 12281 12283 12153 12376 12381
refl 12277
law 12383
subst 12280 12276 12153 12382 12384
spec 12379 12213 12380
subst 12275 12277 12154 12385 12386
refl 12271
law 12388
subst 12274 12270 12154 12387 12389
spec 12379 12214 12380
subst 12269 12271 12155 12390 12391
refl 12265
law 12393
subst 12268 12264 12155 12392 12394
spec 12379 12215 12380
subst 12263 12265 12156 12395 12396
refl 12259
law 12398
subst 12262 12258 12156 12397 12399
+ 1075 143
+ 142 5721
= 12401 12402
spec 12335 127 12336
spec 12403 12216 12404
subst 12257 12259 12157 12400 12405
refl 12253
law 12407
subst 12256 12252 12157 12406 12408
spec 12403 12217 12404
subst 12251 12253 12158 12409 12410
refl 12247
law 12412
subst 12250 12246 12158 12411 12413
spec 12403 12218 12404
subst 12245 12247 12159 12414 12415
refl 12241
law 12417
subst 12244 12240 12159 12416 12418
spec 12403 12219 12404
subst 12239 12241 12160 12419 12420
+ 12143 12178
+ 795 12422
+ 12182 12196
+ 1075 12424
= 12425 5721
= 12424 1
+ 6376 12142
+ 6376 12428
+ 6376 12429
+ 6376 12430
+ 6376 12431
+ 6376 12432
+ 6376 12433
+ 6376 12434
+ 1407 12435
+ 1407 12436
+ 1407 12437
+ 1407 12438
+ 127 12439
+ 127 12440
+ 127 12441
+ 127 12442
+ 795 12443
+ 11184 12181
+ 11184 12445
+ 11184 12446
+ 11184 12447
+ 11184 12448
+ 11184 12449
+ 11184 12450
+ 11184 12451
+ 1406 12452
+ 1406 12453
+ 1406 12454
+ 1406 12455
+ 142 12456
+ 142 12457
+ 142 12458
+ 142 12459
+ 1075 12460
= 12461 1
+ 795 12442
+ 127 12463
+ 1075 12459
+ 142 12465
= 12466 143
= 12465 1
+ 795 12441
+ 127 12469
+ 1075 12458
+ 142 12471
= 12472 143
= 12471 1
+ 795 12440
+ 127 12475
+ 1075 12457
+ 142 12477
= 12478 143
= 12477 1
+ 795 12439
+ 127 12481
+ 1075 12456
+ 142 12483
= 12484 143
= 12483 1
+ 795 12438
+ 1407 12487
+ 1075 12455
+ 1406 12489
= 12490 5949
= 12489 1
+ 795 12437
+ 1407 12493
+ 1075 12454
+ 1406 12495
= 12496 5949
= 12495 1
+ 795 12436
+ 1407 12499
+ 1075 12453
+ 1406 12501
= 12502 5949
= 12501 1
+ 795 12435
+ 1407 12505
+ 1075 12452
+ 1406 12507
= 12508 5949
= 12507 1
+ 795 12434
+ 6376 12511
+ 1075 12451
+ 11184 12513
= 12514 11315
= 12513 1
+ 795 12433
+ 6376 12517
+ 1075 12450
+ 11184 12519
= 12520 11315
= 12519 1
+ 795 12432
+ 6376 12523
+ 1075 12449
+ 11184 12525
= 12526 11315
= 12525 1
+ 795 12431
+ 6376 12529
+ 1075 12448
+ 11184 12531
= 12532 11315
= 12531 1
+ 795 12430
+ 6376 12535
+ 1075 12447
+ 11184 12537
= 12538 11315
= 12537 1
+ 795 12429
+ 6376 12541
+ 1075 12446
+ 11184 12543
= 12544 11315
= 12543 1
+ 795 12428
+ 6376 12547
+ 1075 12445
+ 11184 12549
= 12550 11315
spec 12331 12142 12337
refl 12548
law 12553
subst 12551 12547 12205 12552 12554
spec 12331 12428 12337
subst 12546 12548 12206 12555 12556
refl 12542
law 12558
subst 12545 12541 12206 12557 12559
spec 12331 12429 12337
subst 12540 12542 12207 12560 12561
refl 12536
law 12563
subst 12539 12535 12207 12562 12564
spec 12331 12430 12337
subst 12534 12536 12208 12565 12566
refl 12530
law 12568
subst 12533 12529 12208 12567 12569
spec 12331 12431 12337
subst 12528 12530 12209 12570 12571
refl 12524
law 12573
subst 12527 12523 12209 12572 12574
spec 12331 12432 12337
subst 12522 12524 12210 12575 12576
refl 12518
law 12578
subst 12521 12517 12210 12577 12579
spec 12331 12433 12337
subst 12516 12518 12211 12580 12581
refl 12512
law 12583
subst 12515 12511 12211 12582 12584
spec 12331 12434 12337
subst 12510 12512 12212 12585 12586
refl 12506
law 12588
subst 12509 12505 12212 12587 12589
spec 12379 12435 12380
subst 12504 12506 12213 12590 12591
refl 12500
law 12593
subst 12503 12499 12213 12592 12594
spec 12379 12436 12380
subst 12498 12500 12214 12595 12596
refl 12494
law 12598
subst 12497 12493 12214 12597 12599
spec 12379 12437 12380
subst 12492 12494 12215 12600 12601
refl 12488
law 12603
subst 12491 12487 12215 12602 12604
spec 12379 12438 12380
subst 12486 12488 12216 12605 12606
refl 12482
law 12608
subst 12485 12481 12216 12607 12609
spec 12403 12439 12404
subst 12480 12482 12217 12610 12611
refl 12476
law 12613
subst 12479 12475 12217 12612 12614
spec 12403 12440 12404
subst 12474 12476 12218 12615 12616
refl 12470
law 12618
subst 12473 12469 12218 12617 12619
spec 12403 12441 12404
subst 12468 12470 12219 12620 12621
refl 12464
law 12623
subst 12467 12463 12219 12622 12624
spec 12403 12442 12404
subst 12462 12464 12220 12625 12626
+ 12142 12178
+ 795 12628
+ 12181 12196
+ 1075 12630
= 12631 5721
= 12630 1
+ 6376 12141
+ 6376 12634
+ 6376 12635
+ 6376 12636
+ 6376 12637
+ 6376 12638
+ 6376 12639
+ 6376 12640
+ 1407 12641
+ 1407 12642
+ 1407 12643
+ 1407 12644
+ 127 12645
+ 127 12646
+ 127 12647
+ 127 12648
+ 795 12649
+ 11184 12180
+ 11184 12651
+ 11184 12652
+ 11184 12653
+ 11184 12654
+ 11184 12655
+ 11184 12656
+ 11184 12657
+ 1406 12658
+ 1406 12659
+ 1406 12660
+ 1406 12661
+ 142 12662
+ 142 12663
+ 142 12664
+ 142 12665
+ 1075 12666
= 12667 1
+ 795 12648
+ 127 12669
+ 1075 12665
+ 142 12671
= 12672 143
= 12671 1
+ 795 12647
+ 127 12675
+ 1075 12664
+ 142 12677
= 12678 143
= 12677 1
+ 795 12646
+ 127 12681
+ 1075 12663
+ 142 12683
= 12684 143
= 12683 1
+ 795 12645
+ 127 12687
+ 1075 12662
+ 142 12689
= 12690 143
= 12689 1
+ 795 12644
+ 1407 12693
+ 1075 12661
+ 1406 12695
= 12696 5949
= 12695 1
+ 795 12643
+ 1407 12699
+ 1075 12660
+ 1406 12701
= 12702 5949
= 12701 1
+ 795 12642
+ 1407 12705
+ 1075 12659
+ 1406 12707
= 12708 5949
= 12707 1
+ 795 12641
+ 1407 12711
+ 1075 12658
+ 1406 12713
= 12714 5949
= 12713 1
+ 795 12640
+ 6376 12717
+ 1075 12657
+ 11184 12719
= 12720 11315
= 12719 1
+ 795 12639
+ 6376 12723
+ 1075 12656
+ 11184 12725
= 12726 11315
= 12725 1
+ 795 12638
+ 6376 12729
+ 1075 12655
+ 11184 12731
= 12732 11315
= 12731 1
+ 795 12637
+ 6376 12735
+ 1075 12654
+ 11184 12737
= 12738 11315
= 12737 1
+ 795 12636
+ 6376 12741
+ 1075 12653
+ 11184 12743
= 12744 11315
= 12743 1
+ 795 12635
+ 6376 12747
+ 1075 12652
+ 11184 12749
= 12750 11315
= 12749 1
+ 795 12634
+ 6376 12753
+ 1075 12651
+ 11184 12755
= 12756 11315
spec 12331 12141 12337
refl 12754
law 12759
subst 12757 12753 12428 12758 12760
spec 12331 12634 12337
subst 12752 12754 12429 12761 12762
refl 12748
law 12764
subst 12751 12747 12429 12763 12765
spec 12331 12635 12337
subst 12746 12748 12430 12766 12767
refl 12742
law 12769
subst 12745 12741 12430 12768 12770
spec 12331 12636 12337
subst 12740 12742 12431 12771 12772
refl 12736
law 12774
subst 12739 12735 12431 12773 12775
spec 12331 12637 12337
subst 12734 12736 12432 12776 12777
refl 12730
law 12779
subst 12733 12729 12432 12778 12780
spec 12331 12638 12337
subst 12728 12730 12433 12781 12782
refl 12724
law 12784
subst 12727 12723 12433 12783 12785
spec 12331 12639 12337
subst 12722 12724 12434 12786 12787
refl 12718
law 12789
subst 12721 12717 12434 12788 12790
spec 12331 12640 12337
subst 12716 12718 12435 12791 12792
refl 12712
law 12794
subst 12715 12711 12435 12793 12795
spec 12379 12641 12380
subst 12710 12712 12436 12796 12797
refl 12706
law 12799
subst 12709 12705 12436 12798 12800
spec 12379 12642 12380
subst 12704 12706 12437 12801 12802
refl 12700
law 12804
subst 12703 12699 12437 12803 12805
spec 12379 12643 12380
subst 12698 12700 12438 12806 12807
refl 12694
law 12809
subst 12697 12693 12438 12808 12810
spec 12379 12644 12380
subst 12692 12694 12439 12811 12812
refl 12688
law 12814
subst 12691 12687 12439 12813 12815
spec 12403 12645 12404
subst 12686 12688 12440 12816 12817
refl 12682
law 12819
subst 12685 12681 12440 12818 12820
spec 12403 12646 12404
subst 12680 12682 12441 12821 12822
refl 12676
law 12824
subst 12679 12675 12441 12823 12825
spec 12403 12647 12404
subst 12674 12676 12442 12826 12827
refl 12670
law 12829
subst 12673 12669 12442 12828 12830
spec 12403 12648 12404
subst 12668 12670 12443 12831 12832
+ 12141 12178
+ 795 12834
+ 12180 12196
+ 1075 12836
= 12837 5721
= 12836 1
+ 6376 12140
+ 6376 12840
+ 6376 12841
+ 6376 12842
+ 6376 12843
+ 6376 12844
+ 6376 12845
+ 6376 12846
+ 1407 12847
+ 1407 12848
+ 1407 12849
+ 1407 12850
+ 127 12851
+ 127 12852
+ 127 12853
+ 127 12854
+ 795 12855
+ 11184 3942
+ 11184 12857
+ 11184 12858
+ 11184 12859
+ 11184 12860
+ 11184 12861
+ 11184 12862
+ 11184 12863
+ 1406 12864
+ 1406 12865
+ 1406 12866
+ 1406 12867
+ 142 12868
+ 142 12869
+ 142 12870
+ 142 12871
+ 1075 12872
= 12873 1
+ 795 12854
+ 127 12875
+ 1075 12871
+ 142 12877
= 12878 143
= 12877 1
+ 795 12853
+ 127 12881
+ 1075 12870
+ 142 12883
= 12884 143
= 12883 1
+ 795 12852
+ 127 12887
+ 1075 12869
+ 142 12889
= 12890 143
= 12889 1
+ 795 12851
+ 127 12893
+ 1075 12868
+ 142 12895
= 12896 143
= 12895 1
+ 795 12850
+ 1407 12899
+ 1075 12867
+ 1406 12901
= 12902 5949
= 12901 1
+ 795 12849
+ 1407 12905
+ 1075 12866
+ 1406 12907
= 12908 5949
= 12907 1
+ 795 12848
+ 1407 12911
+ 1075 12865
+ 1406 12913
= 12914 5949
= 12913 1
+ 795 12847
+ 1407 12917
+ 1075 12864
+ 1406 12919
= 12920 5949
= 12919 1
+ 795 12846
+ 6376 12923
+ 1075 12863
+ 11184 12925
= 12926 11315
= 12925 1
+ 795 12845
+ 6376 12929
+ 1075 12862
+ 11184 12931
= 12932 11315
= 12931 1
+ 795 12844
+ 6376 12935
+ 1075 12861
+ 11184 12937
= 12938 11315
= 12937 1
+ 795 12843
+ 6376 12941
+ 1075 12860
+ 11184 12943
= 12944 11315
= 12943 1
+ 795 12842
+ 6376 12947
+ 1075 12859
+ 11184 12949
= 12950 11315
= 12949 1
+ 795 12841
+ 6376 12953
+ 1075 12858
+ 11184 12955
= 12956 11315
= 12955 1
+ 795 12840
+ 6376 12959
+ 1075 12857
+ 11184 12961
= 12962 11315
spec 12331 12140 12337
refl 12960
law 12965
subst 12963 12959 12634 12964 12966
spec 12331 12840 12337
subst 12958 12960 12635 12967 12968
refl 12954
law 12970
subst 12957 12953 12635 12969 12971
spec 12331 12841 12337
subst 12952 12954 12636 12972 12973
refl 12948
law 12975
subst 12951 12947 12636 12974 12976
spec 12331 12842 12337
subst 12946 12948 12637 12977 12978
refl 12942
law 12980
subst 12945 12941 12637 12979 12981
spec 12331 12843 12337
subst 12940 12942 12638 12982 12983
refl 12936
law 12985
subst 12939 12935 12638 12984 12986
spec 12331 12844 12337
subst 12934 12936 12639 12987 12988
refl 12930
law 12990
subst 12933 12929 12639 12989 12991
spec 12331 12845 12337
subst 12928 12930 12640 12992 12993
refl 12924
law 12995
subst 12927 12923 12640 12994 12996
spec 12331 12846 12337
subst 12922 12924 12641 12997 12998
refl 12918
law 13000
subst 12921 12917 12641 12999 13001
spec 12379 12847 12380
subst 12916 12918 12642 13002 13003
refl 12912
law 13005
subst 12915 12911 12642 13004 13006
spec 12379 12848 12380
subst 12910 12912 12643 13007 13008
refl 12906
law 13010
subst 12909 12905 12643 13009 13011
spec 12379 12849 12380
subst 12904 12906 12644 13012 13013
refl 12900
law 13015
subst 12903 12899 12644 13014 13016
spec 12379 12850 12380
subst 12898 12900 12645 13017 13018
refl 12894
law 13020
subst 12897 12893 12645 13019 13021
spec 12403 12851 12404
subst 12892 12894 12646 13022 13023
refl 12888
law 13025
subst 12891 12887 12646 13024 13026
spec 12403 12852 12404
subst 12886 12888 12647 13027 13028
refl 12882
law 13030
subst 12885 12881 12647 13029 13031
spec 12403 12853 12404
subst 12880 12882 12648 13032 13033
refl 12876
law 13035
subst 12879 12875 12648 13034 13036
spec 12403 12854 12404
subst 12874 12876 12649 13037 13038
+ 12140 12178
+ 795 13040
+ 3942 12196
+ 1075 13042
= 13043 5721
= 13042 1
+ 6376 12139
+ 6376 13046
+ 6376 13047
+ 6376 13048
+ 6376 13049
+ 6376 13050
+ 6376 13051
+ 6376 13052
+ 1407 13053
+ 1407 13054
+ 1407 13055
+ 1407 13056
+ 127 13057
+ 127 13058
+ 127 13059
+ 127 13060
+ 2058 13061
+ 11184 3941
+ 11184 13063
+ 11184 13064
+ 11184 13065
+ 11184 13066
+ 11184 13067
+ 11184 13068
+ 11184 13069
+ 1406 13070
+ 1406 13071
+ 1406 13072
+ 1406 13073
+ 142 13074
+ 142 13075
+ 142 13076
+ 142 13077
+ 2553 13078
= 13079 1
+ 2058 13060
+ 127 13081
+ 2553 13077
+ 142 13083
= 13084 143
= 13083 1
+ 2058 13059
+ 127 13087
+ 2553 13076
+ 142 13089
= 13090 143
= 13089 1
+ 2058 13058
+ 127 13093
+ 2553 13075
+ 142 13095
= 13096 143
= 13095 1
+ 2058 13057
+ 127 13099
+ 2553 13074
+ 142 13101
= 13102 143
= 13101 1
+ 2058 13056
+ 1407 13105
+ 2553 13073
+ 1406 13107
= 13108 5949
= 13107 1
+ 2058 13055
+ 1407 13111
+ 2553 13072
+ 1406 13113
= 13114 5949
= 13113 1
+ 2058 13054
+ 1407 13117
+ 2553 13071
+ 1406 13119
= 13120 5949
= 13119 1
+ 2058 13053
+ 1407 13123
+ 2553 13070
+ 1406 13125
= 13126 5949
= 13125 1
+ 2058 13052
+ 6376 13129
+ 2553 13069
+ 11184 13131
= 13132 11315
= 13131 1
+ 2058 13051
+ 6376 13135
+ 2553 13068
+ 11184 13137
= 13138 11315
= 13137 1
+ 2058 13050
+ 6376 13141
+ 2553 13067
+ 11184 13143
= 13144 11315
= 13143 1
+ 2058 13049
+ 6376 13147
+ 2553 13066
+ 11184 13149
= 13150 11315
= 13149 1
+ 2058 13048
+ 6376 13153
+ 2553 13065
+ 11184 13155
= 13156 11315
= 13155 1
+ 2058 13047
+ 6376 13159
+ 2553 13064
+ 11184 13161
= 13162 11315
= 13161 1
+ 2058 13046
+ 6376 13165
+ 2553 13063
+ 11184 13167
= 13168 11315
+ 2553 11315
+ 11184 5969
= 13170 13171
+ 2789 8
+ 5 3952
= 13173 13174
all 13175
spec 34 2058 1907
spec 13176 6376 13177
spec 13172 12139 13178
refl 13166
law 13180
subst 13169 13165 12840 13179 13181
spec 13172 13046 13178
subst 13164 13166 12841 13182 13183
refl 13160
law 13185
subst 13163 13159 12841 13184 13186
spec 13172 13047 13178
subst 13158 13160 12842 13187 13188
refl 13154
law 13190
subst 13157 13153 12842 13189 13191
spec 13172 13048 13178
subst 13152 13154 12843 13192 13193
refl 13148
law 13195
subst 13151 13147 12843 13194 13196
spec 13172 13049 13178
subst 13146 13148 12844 13197 13198
refl 13142
law 13200
subst 13145 13141 12844 13199 13201
spec 13172 13050 13178
subst 13140 13142 12845 13202 13203
refl 13136
law 13205
subst 13139 13135 12845 13204 13206
spec 13172 13051 13178
subst 13134 13136 12846 13207 13208
refl 13130
law 13210
subst 13133 13129 12846 13209 13211
spec 13172 13052 13178
subst 13128 13130 12847 13212 13213
refl 13124
law 13215
subst 13127 13123 12847 13214 13216
+ 2553 5949
+ 1406 5969
= 13218 13219
spec 13176 1407 13177
spec 13220 13053 13221
subst 13122 13124 12848 13217 13222
refl 13118
law 13224
subst 13121 13117 12848 13223 13225
spec 13220 13054 13221
subst 13116 13118 12849 13226 13227
refl 13112
law 13229
subst 13115 13111 12849 13228 13230
spec 13220 13055 13221
subst 13110 13112 12850 13231 13232
refl 13106
law 13234
subst 13109 13105 12850 13233 13235
spec 13220 13056 13221
subst 13104 13106 12851 13236 13237
refl 13100
law 13239
subst 13103 13099 12851 13238 13240
+ 2553 143
+ 142 5969
= 13242 13243
spec 13176 127 13177
spec 13244 13057 13245
subst 13098 13100 12852 13241 13246
refl 13094
law 13248
subst 13097 13093 12852 13247 13249
spec 13244 13058 13245
subst 13092 13094 12853 13250 13251
refl 13088
law 13253
subst 13091 13087 12853 13252 13254
spec 13244 13059 13245
subst 13086 13088 12854 13255 13256
refl 13082
law 13258
subst 13085 13081 12854 13257 13259
spec 13244 13060 13245
subst 13080 13082 12855 13260 13261
+ 12139 12178
+ 2058 13263
+ 3941 12196
+ 2553 13265
= 13266 5969
= 13265 1
+ 6376 10777
+ 6376 13269
+ 6376 13270
+ 6376 13271
+ 6376 13272
+ 6376 13273
+ 6376 13274
+ 6376 13275
+ 1407 13276
+ 1407 13277
+ 1407 13278
+ 1407 13279
+ 127 13280
+ 127 13281
+ 127 13282
+ 127 13283
+ 2058 13284
+ 11184 3940
+ 11184 13286
+ 11184 13287
+ 11184 13288
+ 11184 13289
+ 11184 13290
+ 11184 13291
+ 11184 13292
+ 1406 13293
+ 1406 13294
+ 1406 13295
+ 1406 13296
+ 142 13297
+ 142 13298
+ 142 13299
+ 142 13300
+ 2553 13301
= 13302 1
+ 2058 13283
+ 127 13304
+ 2553 13300
+ 142 13306
= 13307 143
= 13306 1
+ 2058 13282
+ 127 13310
+ 2553 13299
+ 142 13312
= 13313 143
= 13312 1
+ 2058 13281
+ 127 13316
+ 2553 13298
+ 142 13318
= 13319 143
= 13318 1
+ 2058 13280
+ 127 13322
+ 2553 13297
+ 142 13324
= 13325 143
= 13324 1
+ 2058 13279
+ 1407 13328
+ 2553 13296
+ 1406 13330
= 13331 5949
= 13330 1
+ 2058 13278
+ 1407 13334
+ 2553 13295
+ 1406 13336
= 13337 5949
= 13336 1
+ 2058 13277
+ 1407 13340
+ 2553 13294
+ 1406 13342
= 13343 5949
= 13342 1
+ 2058 13276
+ 1407 13346
+ 2553 13293
+ 1406 13348
= 13349 5949
= 13348 1
+ 2058 13275
+ 6376 13352
+ 2553 13292
+ 11184 13354
= 13355 11315
= 13354 1
+ 2058 13274
+ 6376 13358
+ 2553 13291
+ 11184 13360
= 13361 11315
= 13360 1
+ 2058 13273
+ 6376 13364
+ 2553 13290
+ 11184 13366
= 13367 11315
= 13366 1
+ 2058 13272
+ 6376 13370
+ 2553 13289
+ 11184 13372
= 13373 11315
= 13372 1
+ 2058 13271
+ 6376 13376
+ 2553 13288
+ 11184 13378
= 13379 11315
= 13378 1
+ 2058 13270
+ 6376 13382
+ 2553 13287
+ 11184 13384
= 13385 11315
= 13384 1
+ 2058 13269
+ 6376 13388
+ 2553 13286
+ 11184 13390
= 13391 11315
spec 13172 10777 13178
refl 13389
law 13394
subst 13392 13388 13046 13393 13395
spec 13172 13269 13178
subst 13387 13389 13047 13396 13397
refl 13383
law 13399
subst 13386 13382 13047 13398 13400
spec 13172 13270 13178
subst 13381 13383 13048 13401 13402
refl 13377
law 13404
subst 13380 13376 13048 13403 13405
spec 13172 13271 13178
subst 13375 13377 13049 13406 13407
refl 13371
law 13409
subst 13374 13370 13049 13408 13410
spec 13172 13272 13178
subst 13369 13371 13050 13411 13412
refl 13365
law 13414
subst 13368 13364 13050 13413 13415
spec 13172 13273 13178
subst 13363 13365 13051 13416 13417
refl 13359
law 13419
subst 13362 13358 13051 13418 13420
spec 13172 13274 13178
subst 13357 13359 13052 13421 13422
refl 13353
law 13424
subst 13356 13352 13052 13423 13425
spec 13172 13275 13178
subst 13351 13353 13053 13426 13427
refl 13347
law 13429
subst 13350 13346 13053 13428 13430
spec 13220 13276 13221
subst 13345 13347 13054 13431 13432
refl 13341
law 13434
subst 13344 13340 13054 13433 13435
spec 13220 13277 13221
subst 13339 13341 13055 13436 13437
refl 13335
law 13439
subst 13338 13334 13055 13438 13440
spec 13220 13278 13221
subst 13333 13335 13056 13441 13442
refl 13329
law 13444
subst 13332 13328 13056 13443 13445
spec 13220 13279 13221
subst 13327 13329 13057 13446 13447
refl 13323
law 13449
subst 13326 13322 13057 13448 13450
spec 13244 13280 13245
subst 13321 13323 13058 13451 13452
refl 13317
law 13454
subst 13320 13316 13058 13453 13455
spec 13244 13281 13245
subst 13315 13317 13059 13456 13457
refl 13311
law 13459
subst 13314 13310 13059 13458 13460
spec 13244 13282 13245
subst 13309 13311 13060 13461 13462
refl 13305
law 13464
subst 13308 13304 13060 13463 13465
spec 13244 13283 13245
subst 13303 13305 13061 13466 13467
+ 10777 12178
+ 2058 13469
+ 3940 12196
+ 2553 13471
= 13472 5969
= 13471 1
+ 6376 2058
+ 6376 13475
+ 6376 13476
+ 6376 13477
+ 6376 13478
+ 6376 13479
+ 6376 13480
+ 6376 13481
+ 1407 13482
+ 1407 13483
+ 1407 13484
+ 1407 13485
+ 127 13486
+ 127 13487
+ 127 13488
+ 127 13489
+ 2058 13490
+ 11184 2553
+ 11184 13492
+ 11184 13493
+ 11184 13494
+ 11184 13495
+ 11184 13496
+ 11184 13497
+ 11184 13498
+ 1406 13499
+ 1406 13500
+ 1406 13501
+ 1406 13502
+ 142 13503
+ 142 13504
+ 142 13505
+ 142 13506
+ 2553 13507
= 13508 1
+ 2058 13489
+ 127 13510
+ 2553 13506
+ 142 13512
= 13513 143
= 13512 1
+ 2058 13488
+ 127 13516
+ 2553 13505
+ 142 13518
= 13519 143
= 13518 1
+ 2058 13487
+ 127 13522
+ 2553 13504
+ 142 13524
= 13525 143
= 13524 1
+ 2058 13486
+ 127 13528
+ 2553 13503
+ 142 13530
= 13531 143
= 13530 1
+ 2058 13485
+ 1407 13534
+ 2553 13502
+ 1406 13536
= 13537 5949
= 13536 1
+ 2058 13484
+ 1407 13540
+ 2553 13501
+ 1406 13542
= 13543 5949
= 13542 1
+ 2058 13483
+ 1407 13546
+ 2553 13500
+ 1406 13548
= 13549 5949
= 13548 1
+ 2058 13482
+ 1407 13552
+ 2553 13499
+ 1406 13554
= 13555 5949
= 13554 1
+ 2058 13481
+ 6376 13558
+ 2553 13498
+ 11184 13560
= 13561 11315
= 13560 1
+ 2058 13480
+ 6376 13564
+ 2553 13497
+ 11184 13566
= 13567 11315
= 13566 1
+ 2058 13479
+ 6376 13570
+ 2553 13496
+ 11184 13572
= 13573 11315
= 13572 1
+ 2058 13478
+ 6376 13576
+ 2553 13495
+ 11184 13578
= 13579 11315
= 13578 1
+ 2058 13477
+ 6376 13582
+ 2553 13494
+ 11184 13584
= 13585 11315
= 13584 1
+ 2058 13476
+ 6376 13588
+ 2553 13493
+ 11184 13590
= 13591 11315
= 13590 1
+ 2058 13475
+ 6376 13594
+ 2553 13492
+ 11184 13596
= 13597 11315
spec 13172 2058 13178
refl 13595
law 13600
subst 13598 13594 13269 13599 13601
spec 13172 13475 13178
subst 13593 13595 13270 13602 13603
refl 13589
law 13605
subst 13592 13588 13270 13604 13606
spec 13172 13476 13178
subst 13587 13589 13271 13607 13608
refl 13583
law 13610
subst 13586 13582 13271 13609 13611
spec 13172 13477 13178
subst 13581 13583 13272 13612 13613
refl 13577
law 13615
subst 13580 13576 13272 13614 13616
spec 13172 13478 13178
subst 13575 13577 13273 13617 13618
refl 13571
law 13620
subst 13574 13570 13273 13619 13621
spec 13172 13479 13178
subst 13569 13571 13274 13622 13623
refl 13565
law 13625
subst 13568 13564 13274 13624 13626
spec 13172 13480 13178
subst 13563 13565 13275 13627 13628
refl 13559
law 13630
subst 13562 13558 13275 13629 13631
spec 13172 13481 13178
subst 13557 13559 13276 13632 13633
refl 13553
law 13635
subst 13556 13552 13276 13634 13636
spec 13220 13482 13221
subst 13551 13553 13277 13637 13638
refl 13547
law 13640
subst 13550 13546 13277 13639 13641
spec 13220 13483 13221
subst 13545 13547 13278 13642 13643
refl 13541
law 13645
subst 13544 13540 13278 13644 13646
spec 13220 13484 13221
subst 13539 13541 13279 13647 13648
refl 13535
law 13650
subst 13538 13534 13279 13649 13651
spec 13220 13485 13221
subst 13533 13535 13280 13652 13653
refl 13529
law 13655
subst 13532 13528 13280 13654 13656
spec 13244 13486 13245
subst 13527 13529 13281 13657 13658
refl 13523
law 13660
subst 13526 13522 13281 13659 13661
spec 13244 13487 13245
subst 13521 13523 13282 13662 13663
refl 13517
law 13665
subst 13520 13516 13282 13664 13666
spec 13244 13488 13245
subst 13515 13517 13283 13667 13668
refl 13511
law 13670
subst 13514 13510 13283 13669 13671
spec 13244 13489 13245
subst 13509 13511 13284 13672 13673
+ 2058 12178
+ 2058 13675
+ 2553 12196
+ 2553 13677
= 13678 5969
= 13677 1
+ 2058 12177
+ 127 13681
+ 2553 12195
+ 142 13683
= 13684 143
= 13683 1
+ 2058 12176
+ 127 13687
+ 2553 12194
+ 142 13689
= 13690 143
= 13689 1
+ 2058 12175
+ 127 13693
+ 2553 12193
+ 142 13695
= 13696 143
= 13695 1
+ 2058 12174
+ 127 13699
+ 2553 12192
+ 142 13701
= 13702 143
= 13701 1
+ 2058 12173
+ 1407 13705
+ 2553 12191
+ 1406 13707
= 13708 5949
= 13707 1
+ 2058 12172
+ 1407 13711
+ 2553 12190
+ 1406 13713
= 13714 5949
= 13713 1
+ 2058 12171
+ 1407 13717
+ 2553 12189
+ 1406 13719
= 13720 5949
= 13719 1
+ 2058 12170
+ 1407 13723
+ 2553 12188
+ 1406 13725
= 13726 5949
= 13725 1
+ 2058 12169
+ 6376 13729
+ 2553 12187
+ 11184 13731
= 13732 11315
= 13731 1
+ 2058 12168
+ 6376 13735
+ 2553 12186
+ 11184 13737
= 13738 11315
= 13737 1
+ 2058 12167
+ 6376 13741
+ 2553 12185
+ 11184 13743
= 13744 11315
= 13743 1
+ 2058 11168
+ 6376 13747
+ 2553 11196
+ 11184 13749
= 13750 11315
= 13749 1
+ 2058 11167
+ 6376 13753
+ 2553 11195
+ 11184 13755
= 13756 11315
= 13755 1
+ 2058 11166
+ 6376 13759
+ 2553 11194
+ 11184 13761
= 13762 11315
= 13761 1
+ 2058 6376
+ 6376 13765
+ 2553 11184
+ 11184 13767
= 13768 11315
spec 6056 6376 6057
refl 13766
law 13771
subst 13769 13765 13475 13770 13772
spec 13172 6376 13178
subst 13764 13766 13476 13773 13774
refl 13760
law 13776
subst 13763 13759 13476 13775 13777
spec 13172 11166 13178
subst 13758 13760 13477 13778 13779
refl 13754
law 13781
subst 13757 13753 13477 13780 13782
spec 13172 11167 13178
subst 13752 13754 13478 13783 13784
refl 13748
law 13786
subst 13751 13747 13478 13785 13787
spec 13172 11168 13178
subst 13746 13748 13479 13788 13789
refl 13742
law 13791
subst 13745 13741 13479 13790 13792
spec 13172 12167 13178
subst 13740 13742 13480 13793 13794
refl 13736
law 13796
subst 13739 13735 13480 13795 13797
spec 13172 12168 13178
subst 13734 13736 13481 13798 13799
refl 13730
law 13801
subst 13733 13729 13481 13800 13802
spec 13172 12169 13178
subst 13728 13730 13482 13803 13804
refl 13724
law 13806
subst 13727 13723 13482 13805 13807
spec 13220 12170 13221
subst 13722 13724 13483 13808 13809
refl 13718
law 13811
subst 13721 13717 13483 13810 13812
spec 13220 12171 13221
subst 13716 13718 13484 13813 13814
refl 13712
law 13816
subst 13715 13711 13484 13815 13817
spec 13220 12172 13221
subst 13710 13712 13485 13818 13819
refl 13706
law 13821
subst 13709 13705 13485 13820 13822
spec 13220 12173 13221
subst 13704 13706 13486 13823 13824
refl 13700
law 13826
subst 13703 13699 13486 13825 13827
spec 13244 12174 13245
subst 13698 13700 13487 13828 13829
refl 13694
law 13831
subst 13697 13693 13487 13830 13832
spec 13244 12175 13245
subst 13692 13694 13488 13833 13834
refl 13688
law 13836
subst 13691 13687 13488 13835 13837
spec 13244 12176 13245
subst 13686 13688 13489 13838 13839
refl 13682
law 13841
subst 13685 13681 13489 13840 13842
spec 13244 12177 13245
subst 13680 13682 13490 13843 13844
refl 13676
law 13846
subst 13679 13675 13490 13845 13847
+ 3940 1
+ 2553 5969
= 13849 13850
+ 2789 5
+ 13852 1
= 13853 13173
all 13854
spec 23 2058 1907
spec 13855 2058 13856
spec 13851 12178 13857
subst 13474 13676 13491 13848 13858
subst 13474 13491 13284 13674 13859
refl 13470
law 13861
subst 13473 13469 13284 13860 13862
+ 3941 1
+ 2553 13849
= 13864 13865
spec 13855 10777 13856
spec 13866 12178 13867
subst 13268 13470 13285 13863 13868
subst 13268 13285 13061 13468 13869
refl 13264
law 13871
subst 13267 13263 13061 13870 13872
+ 3942 1
+ 2553 13864
= 13874 13875
spec 13855 12139 13856
spec 13876 12178 13877
subst 13045 13264 13062 13873 13878
subst 13045 13062 12855 13262 13879
refl 13041
law 13881
subst 13044 13040 12855 13880 13882
+ 12180 1
+ 1075 13874
= 13884 13885
+ 2294 5
+ 13887 1
= 13888 12332
all 13889
spec 23 795 1907
spec 13890 12140 13891
spec 13886 12178 13892
subst 12839 13041 12856 13883 13893
subst 12839 12856 12649 13039 13894
refl 12835
law 13896
subst 12838 12834 12649 13895 13897
+ 12181 1
+ 1075 13884
= 13899 13900
spec 13890 12141 13891
spec 13901 12178 13902
subst 12633 12835 12650 13898 13903
subst 12633 12650 12443 12833 13904
refl 12629
law 13906
subst 12632 12628 12443 13905 13907
+ 12182 1
+ 1075 13899
= 13909 13910
spec 13890 12142 13891
spec 13911 12178 13912
subst 12427 12629 12444 13908 13913
subst 12427 12444 12220 12627 13914
refl 12423
law 13916
subst 12426 12422 12220 13915 13917
+ 12183 1
+ 1075 13909
= 13919 13920
spec 13890 12143 13891
spec 13921 12178 13922
subst 12204 12423 12221 13918 13923
subst 12204 12221 12160 12421 13924
refl 12200
law 13926
subst 12203 12199 12160 13925 13927
+ 12184 1
+ 51 13919
= 13929 13930
spec 3461 12144 3462
spec 13931 12178 13932
subst 12198 12200 12161 13928 13933
+ 12166 12112
+ 12184 12117
= 13936 13929
= 12117 1
+ 1407 11166
+ 127 13939
* 3446 13940
+ 1406 11194
+ 142 13942
* 3446 13943
= 13944 1
+ 1407 12168
+ 1407 13946
+ 1407 13947
+ 127 13948
+ 127 13949
+ 127 13950
+ 13940 13951
+ 1406 12186
+ 1406 13953
+ 1406 13954
+ 142 13955
+ 142 13956
+ 142 13957
+ 13943 13958
= 13959 1
+ 13939 13951
+ 127 13961
+ 13942 13958
+ 142 13963
= 13964 143
= 13963 1
+ 127 12173
+ 127 13967
+ 127 13968
+ 1407 13969
+ 142 12191
+ 142 13971
+ 142 13972
+ 1406 13973
= 13974 1
+ 1407 13968
+ 127 13976
+ 1406 13972
+ 142 13978
= 13979 143
= 13978 1
+ 1407 13967
+ 127 13982
+ 1406 13971
+ 142 13984
= 13985 143
spec 9771 12173 9772
refl 13983
law 13988
subst 13986 13982 12175 13987 13989
spec 9771 13967 9772
subst 13981 13983 12176 13990 13991
refl 13977
law 13993
subst 13980 13976 12176 13992 13994
spec 9771 13968 9772
subst 13975 13977 12177 13995 13996
+ 11166 13951
+ 1407 13998
+ 11194 13958
+ 1406 14000
= 14001 5949
= 14000 1
+ 1407 12169
+ 1407 14004
+ 1407 14005
+ 127 14006
+ 127 14007
+ 127 14008
+ 6376 14009
+ 1406 12187
+ 1406 14011
+ 1406 14012
+ 142 14013
+ 142 14014
+ 142 14015
+ 11184 14016
= 14017 1
+ 6376 14008
+ 127 14019
+ 11184 14015
+ 142 14021
= 14022 143
= 14021 1
+ 6376 14007
+ 127 14025
+ 11184 14014
+ 142 14027
= 14028 143
= 14027 1
+ 6376 14006
+ 127 14031
+ 11184 14013
+ 142 14033
= 14034 143
= 14033 1
+ 6376 14005
+ 1407 14037
+ 11184 14012
+ 1406 14039
= 14040 5949
= 14039 1
+ 6376 14004
+ 1407 14043
+ 11184 14011
+ 1406 14045
= 14046 5949
+ 11184 5949
+ 1406 11315
= 14048 14049
spec 11775 1407 11776
spec 14050 12169 14051
refl 14044
law 14053
subst 14047 14043 12171 14052 14054
spec 14050 14004 14051
subst 14042 14044 12172 14055 14056
refl 14038
law 14058
subst 14041 14037 12172 14057 14059
spec 14050 14005 14051
subst 14036 14038 12173 14060 14061
refl 14032
law 14063
subst 14035 14031 12173 14062 14064
spec 11794 14006 11795
subst 14030 14032 13967 14065 14066
refl 14026
law 14068
subst 14029 14025 13967 14067 14069
spec 11794 14007 11795
subst 14024 14026 13968 14070 14071
refl 14020
law 14073
subst 14023 14019 13968 14072 14074
spec 11794 14008 11795
subst 14018 14020 13969 14075 14076
+ 6376 13951
+ 6376 14078
+ 11184 13958
+ 11184 14080
= 14081 11315
= 14080 1
+ 6376 13950
+ 127 14084
+ 11184 13957
+ 142 14086
= 14087 143
= 14086 1
+ 6376 13949
+ 127 14090
+ 11184 13956
+ 142 14092
= 14093 143
= 14092 1
+ 6376 13948
+ 127 14096
+ 11184 13955
+ 142 14098
= 14099 143
= 14098 1
+ 6376 13947
+ 1407 14102
+ 11184 13954
+ 1406 14104
= 14105 5949
= 14104 1
+ 6376 13946
+ 1407 14108
+ 11184 13953
+ 1406 14110
= 14111 5949
spec 14050 12168 14051
refl 14109
law 14114
subst 14112 14108 14004 14113 14115
spec 14050 13946 14051
subst 14107 14109 14005 14116 14117
refl 14103
law 14119
subst 14106 14102 14005 14118 14120
spec 14050 13947 14051
subst 14101 14103 14006 14121 14122
refl 14097
law 14124
subst 14100 14096 14006 14123 14125
spec 11794 13948 11795
subst 14095 14097 14007 14126 14127
refl 14091
law 14129
subst 14094 14090 14007 14128 14130
spec 11794 13949 11795
subst 14089 14091 14008 14131 14132
refl 14085
law 14134
subst 14088 14084 14008 14133 14135
spec 11794 13950 11795
subst 14083 14085 14009 14136 14137
refl 14079
law 14139
subst 14082 14078 14009 14138 14140
+ 11194 1
+ 11184 11315
= 14142 14143
+ 11347 5
+ 14145 1
= 14146 11771
all 14147
spec 23 6376 1907
spec 14148 6376 14149
spec 14144 13951 14150
subst 14003 14079 14010 14141 14151
subst 14003 14010 13969 14077 14152
refl 13999
law 14154
subst 14002 13998 13969 14153 14155
+ 13942 1
+ 1406 14142
= 14157 14158
spec 8889 11166 8890
spec 14159 13951 14160
subst 13966 13999 13970 14156 14161
subst 13966 13970 12177 13997 14162
refl 13962
law 14164
subst 13965 13961 12177 14163 14165
+ 13943 1
+ 142 14157
= 14167 14168
spec 8924 13939 8925
spec 14169 13951 14170
subst 13960 13962 12178 14166 14171
* 51 13940
* 3445 13940
+ 14173 14174
* 51 13943
* 3445 13943
+ 14176 14177
= 14178 1
+ 13940 14174
+ 13943 14177
= 14181 14167
= 14177 1
+ 1407 11168
+ 1407 14184
+ 127 14185
+ 127 14186
+ 13940 14187
+ 1406 11196
+ 1406 14189
+ 142 14190
+ 142 14191
+ 13943 14192
= 14193 1
+ 13939 14187
+ 127 14195
+ 13942 14192
+ 142 14197
= 14198 143
= 14197 1
+ 127 13947
+ 127 14201
+ 1407 14202
+ 142 13954
+ 142 14204
+ 1406 14205
= 14206 1
+ 1407 14201
+ 127 14208
+ 1406 14204
+ 142 14210
= 14211 143
spec 9771 13947 9772
refl 14209
law 14214
subst 14212 14208 13949 14213 14215
spec 9771 14201 9772
subst 14207 14209 13950 14216 14217
+ 11166 14187
+ 1407 14219
+ 11194 14192
+ 1406 14221
= 14222 5949
= 14221 1
+ 1407 12167
+ 1407 14225
+ 127 14226
+ 127 14227
+ 6376 14228
+ 1406 12185
+ 1406 14230
+ 142 14231
+ 142 14232
+ 11184 14233
= 14234 1
+ 6376 14227
+ 127 14236
+ 11184 14232
+ 142 14238
= 14239 143
= 14238 1
+ 6376 14226
+ 127 14242
+ 11184 14231
+ 142 14244
= 14245 143
= 14244 1
+ 6376 14225
+ 1407 14248
+ 11184 14230
+ 1406 14250
= 14251 5949
spec 14050 12167 14051
refl 14249
law 14254
subst 14252 14248 13946 14253 14255
spec 14050 14225 14051
subst 14247 14249 13947 14256 14257
refl 14243
law 14259
subst 14246 14242 13947 14258 14260
spec 11794 14226 11795
subst 14241 14243 14201 14261 14262
refl 14237
law 14264
subst 14240 14236 14201 14263 14265
spec 11794 14227 11795
subst 14235 14237 14202 14266 14267
+ 6376 14187
+ 6376 14269
+ 11184 14192
+ 11184 14271
= 14272 11315
= 14271 1
+ 6376 14186
+ 127 14275
+ 11184 14191
+ 142 14277
= 14278 143
= 14277 1
+ 6376 14185
+ 127 14281
+ 11184 14190
+ 142 14283
= 14284 143
= 14283 1
+ 6376 14184
+ 1407 14287
+ 11184 14189
+ 1406 14289
= 14290 5949
spec 14050 11168 14051
refl 14288
law 14293
subst 14291 14287 14225 14292 14294
spec 14050 14184 14051
subst 14286 14288 14226 14295 14296
refl 14282
law 14298
subst 14285 14281 14226 14297 14299
spec 11794 14185 11795
subst 14280 14282 14227 14300 14301
refl 14276
law 14303
subst 14279 14275 14227 14302 14304
spec 11794 14186 11795
subst 14274 14276 14228 14305 14306
refl 14270
law 14308
subst 14273 14269 14228 14307 14309
spec 14144 14187 14150
subst 14224 14270 14229 14310 14311
subst 14224 14229 14202 14268 14312
refl 14220
law 14314
subst 14223 14219 14202 14313 14315
spec 14159 14187 14160
subst 14200 14220 14203 14316 14317
subst 14200 14203 13950 14218 14318
refl 14196
law 14320
subst 14199 14195 13950 14319 14321
spec 14169 14187 14170
subst 14194 14196 13951 14322 14323
* 3444 13940
+ 14173 14325
* 3444 13943
+ 14176 14327
= 14328 1
+ 13940 14325
+ 13943 14327
= 14331 14167
= 14327 1
+ 13940 13940
+ 13943 13943
= 14335 1
+ 13939 13940
+ 127 14337
+ 13942 13943
+ 142 14339
= 14340 143
= 14339 1
+ 127 14184
+ 1407 14343
spec 9771 14184 9772
+ 11166 13940
+ 1407 14346
+ 11194 13943
+ 1406 14348
= 14349 5949
= 14348 1
+ 1407 11167
+ 127 14352
+ 6376 14353
+ 1406 11195
+ 142 14355
+ 11184 14356
= 14357 1
+ 6376 14352
+ 127 14359
+ 11184 14355
+ 142 14361
= 14362 143
spec 14050 11167 14051
refl 14360
law 14365
subst 14363 14359 14184 14364 14366
spec 11794 14352 11795
subst 14358 14360 14343 14367 14368
+ 6376 13940
+ 6376 14370
+ 11184 13943
+ 11184 14372
= 14373 11315
= 14372 1
+ 6376 13939
+ 127 14376
+ 11184 13942
+ 142 14378
= 14379 143
spec 14050 11166 14051
refl 14377
law 14382
subst 14380 14376 14352 14381 14383
spec 11794 13939 11795
subst 14375 14377 14353 14384 14385
refl 14371
law 14387
subst 14374 14370 14353 14386 14388
spec 14144 13940 14150
subst 14351 14371 14354 14389 14390
subst 14351 14354 14343 14369 14391
refl 14347
law 14393
subst 14350 14346 14343 14392 14394
spec 14159 13940 14160
subst 14342 14347 14344 14395 14396
subst 14342 14344 14186 14345 14397
refl 14338
law 14399
subst 14341 14337 14186 14398 14400
spec 14169 13940 14170
subst 14336 14338 14187 14401 14402
+ 14173 14173
+ 14176 14176
= 14405 1
+ 13940 14173
+ 13943 14176
= 14408 14167
= 14176 1
* 51 13939
+ 4397 14411
* 51 13942
+ 9868 14413
= 14414 1
+ 127 14411
+ 142 14413
= 14417 143
= 14413 1
* 51 1407
* 51 11166
+ 14420 14421
* 51 11194
+ 10705 14423
= 14424 1
+ 1407 14421
+ 1406 14423
= 14427 5949
= 14423 1
+ 11988 11988
+ 11991 11991
= 14431 1
+ 6376 11988
+ 11184 11991
= 14434 11315
refl 14433
law 14436
subst 14435 11988 6376 11997 14437
= 14431 12001
refl 14430
law 14440
subst 14439 11988 6376 11997 14441
subst 14432 14433 11166 14438 14442
* 51 11315
+ 11991 55
= 14444 14445
spec 3803 6376 3804
spec 14446 6376 14447
subst 14429 14430 11166 14443 14448
refl 14426
law 14450
subst 14428 14421 11166 14449 14451
+ 1 14423
= 14424 14453
spec 56 1407 1907
refl 14422
law 14456
subst 14454 14420 1407 14455 14457
subst 14425 14426 13939 14452 14458
* 51 5949
+ 10705 55
= 14460 14461
spec 3803 1407 3804
spec 14462 11166 14463
subst 14419 14422 13939 14459 14464
refl 14416
law 14466
subst 14418 14411 13939 14465 14467
+ 1 14413
= 14414 14469
refl 14412
law 14471
subst 14470 4397 127 4398 14472
subst 14415 14416 13940 14468 14473
spec 9885 13939 9886
subst 14410 14412 13940 14474 14475
refl 14407
law 14477
subst 14409 14173 13940 14476 14478
+ 1 14176
= 14405 14480
refl 14404
law 14482
subst 14481 14173 13940 14476 14483
subst 14406 14407 14334 14479 14484
spec 3819 13940 3825
subst 14333 14404 14334 14485 14486
subst 14333 14334 14187 14403 14487
refl 14330
law 14489
subst 14332 14325 14187 14488 14490
+ 1 14327
= 14328 14492
refl 14326
law 14494
subst 14493 14173 13940 14476 14495
subst 14329 14330 14188 14491 14496
spec 7068 13940 7069
subst 14183 14326 14188 14497 14498
subst 14183 14188 13951 14324 14499
refl 14180
law 14501
subst 14182 14174 13951 14500 14502
+ 1 14177
= 14178 14504
refl 14175
law 14506
subst 14505 14173 13940 14476 14507
subst 14179 14180 13952 14503 14508
spec 7084 13940 7085
subst 13945 14175 13952 14509 14510
subst 13945 13952 12178 14172 14511
* 3446 12111
* 3446 12116
= 14514 7082
= 12116 1
+ 127 10773
+ 51 14517
* 14518 127
+ 142 3944
+ 51 14520
* 14521 142
= 14522 1
* 14517 127
+ 4397 14524
* 14520 142
+ 9868 14526
= 14527 1
+ 127 14524
+ 142 14526
= 14530 143
= 14526 1
* 10773 127
+ 1407 14533
* 3944 142
+ 1406 14535
= 14536 5949
= 14535 1
+ 1501 1501
+ 11573 11573
= 14540 1
+ 6376 1501
+ 11184 11573
= 14543 11315
refl 14542
law 14545
subst 14544 1501 6376 11579 14546
= 14540 11583
refl 14539
law 14549
subst 14548 1501 6376 11579 14550
subst 14541 14542 11166 14547 14551
* 3944 1
+ 1371 1371
= 14553 14554
* 13887 1
+ 3858 59
= 14556 14557
all 14558
spec 80 795 1907
spec 14559 795 14560
spec 14555 127 14561
subst 14538 14539 11166 14552 14562
refl 14534
law 14564
subst 14537 14533 11166 14563 14565
* 14520 1
+ 831 14553
= 14567 14568
spec 9609 10773 9610
spec 14569 127 14570
subst 14532 14534 13939 14566 14571
refl 14529
law 14573
subst 14531 14524 13939 14572 14574
+ 1 14526
= 14527 14576
refl 14525
law 14578
subst 14577 4397 127 4398 14579
subst 14528 14529 13940 14575 14580
* 14521 1
+ 55 14567
= 14582 14583
spec 3823 14517 3824
spec 14584 127 14585
subst 14523 14525 13940 14581 14586
= 12116 6591
= 12115 1
+ 14517 51
+ 14520 51
= 14591 1
+ 51 10773
+ 127 14593
spec 9663 10773 9664
+ 10773 51
+ 127 14596
+ 3944 51
+ 142 14598
= 14599 143
= 14598 1
+ 795 11618
+ 1075 290
+ 51 5721
= 14603 14604
spec 12335 51 12336
spec 14605 795 14606
+ 795 11630
+ 1075 11632
= 14609 5721
refl 14608
law 14611
subst 14610 11630 11618 11638 14612
+ 3944 1
+ 1075 5721
= 14614 14615
spec 13890 795 13891
spec 14616 51 14617
subst 14601 14608 14602 14613 14618
subst 14601 14602 14593 14607 14619
refl 14597
law 14621
subst 14600 14596 14593 14620 14622
+ 14520 1
+ 142 14614
= 14624 14625
spec 8924 10773 8925
spec 14626 51 14627
subst 14592 14597 14594 14623 14628
subst 14592 14594 14518 14595 14629
= 12115 6671
= 12114 1
+ 127 795
+ 795 14633
spec 12403 795 12404
= 12114 5721
spec 11636 127 11637
refl 12109
law 14638
subst 14636 1389 14633 14637 14639
subst 14632 14634 14517 14635 14640
refl 12110
law 14642
subst 14631 12109 14517 14641 14643
subst 14589 14590 14518 14630 14644
refl 12111
law 14646
subst 14588 12110 14518 14645 14647
subst 14516 14519 13940 14587 14648
refl 14513
law 14650
subst 14515 12111 13940 14649 14651
* 1 12116
= 12117 14653
refl 12112
law 14655
subst 14654 1307 3446 3534 14656
subst 13938 14513 13941 14652 14657
subst 13938 13941 12178 14512 14658
refl 13935
law 14660
subst 13937 12112 12178 14659 14661
+ 1 12117
= 12163 14663
= 12162 1
* 14593 14593
+ 51 3944
* 14667 14667
= 14668 1
+ 14593 12142
+ 14667 12181
= 14671 1
+ 10773 12142
+ 51 14673
+ 3944 12181
+ 51 14675
= 14676 290
spec 14616 12142 14617
refl 14674
law 14679
subst 14677 14673 12144 14678 14680
+ 14667 1
+ 51 14614
= 14682 14683
spec 3461 10773 3462
spec 14684 12142 14685
subst 14672 14674 12166 14681 14686
* 51 14593
* 10773 14593
+ 14688 14689
* 51 14667
* 3944 14667
+ 14691 14692
= 14693 1
+ 14593 14689
+ 14667 14692
= 14696 14682
= 14692 1
+ 795 10777
+ 14699 14699
+ 1075 3940
+ 14701 14701
= 14702 1
+ 10777 14699
+ 795 14704
+ 3940 14701
+ 1075 14706
= 14707 5721
= 14706 1
+ 795 12139
+ 2058 14710
+ 2553 5721
+ 1075 5969
= 14712 14713
spec 13176 795 13177
spec 14714 12139 14715
+ 2058 14699
+ 2058 14717
+ 2553 14701
+ 2553 14719
= 14720 5969
spec 14714 10777 14715
refl 14718
law 14723
subst 14721 14717 14710 14722 14724
spec 13851 14699 13857
subst 14709 14718 14711 14725 14726
subst 14709 14711 12141 14716 14727
refl 14705
law 14729
subst 14708 14704 12141 14728 14730
+ 14701 1
+ 1075 13849
= 14732 14733
spec 13890 10777 13891
spec 14734 14699 14735
subst 14703 14705 12142 14731 14736
* 795 14593
+ 14738 14738
* 1075 14667
+ 14740 14740
= 14741 1
+ 14699 14738
+ 14701 14740
= 14744 14732
= 14740 1
* 795 51
+ 14747 10790
* 1075 51
+ 14749 3963
= 14750 1
+ 795 10790
+ 1075 3963
= 14753 5721
* 1075 5721
+ 2553 1371
= 14755 14756
spec 3861 795 3862
spec 14757 795 14758
refl 14752
law 14760
subst 14754 10790 10777 14759 14761
+ 1 3963
= 14750 14763
spec 53 795 1907
refl 14748
law 14766
subst 14764 14747 795 14765 14767
subst 14751 14752 14699 14762 14768
* 1075 290
+ 14749 1371
= 14770 14771
spec 3861 51 3862
spec 14772 10773 14773
subst 14746 14748 14699 14769 14774
refl 14743
law 14776
subst 14745 14738 14699 14775 14777
+ 1 14740
= 14741 14779
refl 14739
law 14781
subst 14780 14738 14699 14775 14782
subst 14742 14743 14700 14778 14783
spec 14555 14593 14561
subst 14698 14739 14700 14784 14785
subst 14698 14700 12142 14737 14786
refl 14695
law 14788
subst 14697 14689 12142 14787 14789
+ 1 14692
= 14693 14791
= 14691 1
* 51 10773
+ 419 14794
* 51 3944
+ 419 14796
= 14797 1
+ 51 14794
+ 51 14796
= 14800 290
= 14796 1
= 4014 1
= 4018 5721
spec 56 795 1907
refl 10841
law 14806
subst 14804 4407 795 14805 14807
+ 1 4013
= 4014 14809
refl 10839
law 14811
subst 14810 4407 795 14805 14812
subst 14803 10841 10773 14808 14813
* 51 5721
+ 4013 55
= 14815 14816
spec 3803 795 3804
spec 14817 795 14818
subst 14802 10839 10773 14814 14819
refl 14799
law 14821
subst 14801 14794 10773 14820 14822
+ 1 14796
= 14797 14824
refl 14795
law 14826
subst 14825 419 51 9894 14827
subst 14798 14799 14593 14823 14828
spec 9901 10773 9902
subst 14793 14795 14593 14829 14830
refl 14690
law 14832
subst 14792 14688 14593 14831 14833
subst 14694 14695 14670 14790 14834
* 14667 1
+ 55 14553
= 14836 14837
spec 3823 10773 3824
spec 14838 14593 14839
subst 14669 14690 14670 14835 14840
subst 14669 14670 12166 14687 14841
* 14593 12098
* 14667 12121
= 14844 14836
= 12121 1
= 12121 6671
= 3571 1
= 4010 1
spec 3819 795 3825
subst 14849 10839 10773 14814 14850
= 3571 3695
refl 10698
law 14853
subst 14852 326 3444 3524 14854
subst 14848 10837 10773 14851 14855
subst 14847 10698 10773 14856 12124
subst 14846 14596 14593 14620 14857
refl 14843
law 14859
subst 14845 12098 14593 14858 14860
* 1 12121
= 12162 14862
refl 12099
law 14864
subst 14863 12098 14593 14858 14865
subst 14665 14843 14666 14861 14866
subst 14665 14666 12166 14842 14867
refl 12113
law 14869
subst 14664 12099 12166 14868 14870
subst 12165 13935 12179 14662 14871
subst 12165 12179 12161 13934 14872
subst 12164 12113 12161 14873 14870
+ 127 14517
+ 51 14875
* 14876 14876
+ 142 14520
+ 51 14878
* 14879 14879
= 14880 1
+ 14876 12441
+ 14879 12458
= 14883 1
+ 14875 12441
+ 51 14885
+ 14878 12458
+ 51 14887
= 14888 290
= 14887 1
+ 14517 12441
+ 127 14891
+ 14520 12458
+ 142 14893
= 14894 143
= 14893 1
+ 10773 12441
+ 127 14897
+ 3944 12458
+ 142 14899
= 14900 143
= 14899 1
+ 795 12469
+ 1075 12471
= 14904 5721
refl 14903
law 14906
subst 14905 12469 12218 12617 14907
spec 14616 12441 14617
subst 14902 14903 12246 14908 14909
subst 14902 12246 12158 12411 14910
refl 14898
law 14912
subst 14901 14897 12158 14911 14913
spec 14626 12441 14627
subst 14896 14898 12159 14914 14915
refl 14892
law 14917
subst 14895 14891 12159 14916 14918
+ 14878 1
+ 142 14624
= 14920 14921
spec 8924 14517 8925
spec 14922 12441 14923
subst 14890 14892 12160 14919 14924
refl 14886
law 14926
subst 14889 14885 12160 14925 14927
+ 14879 1
+ 51 14920
= 14929 14930
spec 3461 14875 3462
spec 14931 12441 14932
subst 14884 14886 12161 14928 14933
* 51 14876
* 14875 14876
+ 14935 14936
* 51 14879
* 14878 14879
+ 14938 14939
= 14940 1
+ 14876 14936
+ 14879 14939
= 14943 14929
= 14939 1
+ 1407 13939
+ 127 14946
+ 1407 12433
+ 1407 14948
+ 127 14949
+ 14947 14950
+ 1406 13942
+ 142 14952
+ 1406 12450
+ 1406 14954
+ 142 14955
+ 14953 14956
= 14957 1
+ 14946 14950
+ 127 14959
+ 14952 14956
+ 142 14961
= 14962 143
= 14961 1
+ 127 12438
+ 1407 14965
spec 9771 12438 9772
+ 13939 14950
+ 1407 14968
+ 13942 14956
+ 1406 14970
= 14971 5949
= 14970 1
+ 127 12437
+ 1407 14974
spec 9771 12437 9772
+ 11166 14950
+ 1407 14977
+ 11194 14956
+ 1406 14979
= 14980 5949
= 14979 1
+ 1407 12434
+ 1407 14983
+ 127 14984
+ 6376 14985
+ 1406 12451
+ 1406 14987
+ 142 14988
+ 11184 14989
= 14990 1
+ 6376 14984
+ 127 14992
+ 11184 14988
+ 142 14994
= 14995 143
= 14994 1
+ 6376 14983
+ 1407 14998
+ 11184 14987
+ 1406 15000
= 15001 5949
spec 14050 12434 14051
refl 14999
law 15004
subst 15002 14998 12436 15003 15005
spec 14050 14983 14051
subst 14997 14999 12437 15006 15007
refl 14993
law 15009
subst 14996 14992 12437 15008 15010
spec 11794 14984 11795
subst 14991 14993 14974 15011 15012
+ 6376 14950
+ 6376 15014
+ 11184 14956
+ 11184 15016
= 15017 11315
= 15016 1
+ 6376 14949
+ 127 15020
+ 11184 14955
+ 142 15022
= 15023 143
= 15022 1
+ 6376 14948
+ 1407 15026
+ 11184 14954
+ 1406 15028
= 15029 5949
spec 14050 12433 14051
refl 15027
law 15032
subst 15030 15026 14983 15031 15033
spec 14050 14948 14051
subst 15025 15027 14984 15034 15035
refl 15021
law 15037
subst 15024 15020 14984 15036 15038
spec 11794 14949 11795
subst 15019 15021 14985 15039 15040
refl 15015
law 15042
subst 15018 15014 14985 15041 15043
spec 14144 14950 14150
subst 14982 15015 14986 15044 15045
subst 14982 14986 14974 15013 15046
refl 14978
law 15048
subst 14981 14977 14974 15047 15049
spec 14159 14950 14160
subst 14973 14978 14975 15050 15051
subst 14973 14975 14965 14976 15052
refl 14969
law 15054
subst 14972 14968 14965 15053 15055
+ 14952 1
+ 1406 14157
= 15057 15058
spec 8889 13939 8890
spec 15059 14950 15060
subst 14964 14969 14966 15056 15061
subst 14964 14966 12440 14967 15062
refl 14960
law 15064
subst 14963 14959 12440 15063 15065
+ 14953 1
+ 142 15057
= 15067 15068
spec 8924 14946 8925
spec 15069 14950 15070
subst 14958 14960 12441 15066 15071
* 127 14876
* 14517 14876
+ 15073 15074
* 142 14879
* 14520 14879
+ 15076 15077
= 15078 1
+ 14947 15074
+ 14953 15077
= 15081 15067
= 15077 1
+ 14947 12431
+ 14953 12448
= 15085 1
+ 14946 12431
+ 127 15087
+ 14952 12448
+ 142 15089
= 15090 143
= 15089 1
+ 13939 12431
+ 1407 15093
+ 13942 12448
+ 1406 15095
= 15096 5949
= 15095 1
+ 11166 12431
+ 1407 15099
+ 11194 12448
+ 1406 15101
= 15102 5949
spec 14144 12431 14150
refl 15100
law 15105
subst 15103 15099 12433 15104 15106
spec 14159 12431 14160
subst 15098 15100 14948 15107 15108
refl 15094
law 15110
subst 15097 15093 14948 15109 15111
spec 15059 12431 15060
subst 15092 15094 14949 15112 15113
refl 15088
law 15115
subst 15091 15087 14949 15114 15116
spec 15069 12431 15070
subst 15086 15088 14950 15117 15118
* 10773 14876
+ 15073 15120
* 3944 14879
+ 15076 15122
= 15123 1
+ 14947 15120
+ 14953 15122
= 15126 15067
= 15122 1
+ 6376 14699
+ 6376 15129
+ 15130 15130
+ 11184 14701
+ 11184 15132
+ 15133 15133
= 15134 1
+ 15129 15130
+ 6376 15136
+ 15132 15133
+ 11184 15138
= 15139 11315
= 15138 1
+ 14699 15130
+ 6376 15142
+ 14701 15133
+ 11184 15144
= 15145 11315
= 15144 1
+ 10777 15130
+ 795 15148
+ 3940 15133
+ 1075 15150
= 15151 5721
= 15150 1
+ 6376 14710
+ 6376 15154
+ 2058 15155
+ 1075 3941
+ 11184 15157
+ 11184 15158
+ 2553 15159
= 15160 1
+ 2058 15154
+ 6376 15162
+ 2553 15158
+ 11184 15164
= 15165 11315
= 15164 1
+ 6376 14711
+ 2553 15157
+ 11184 15169
= 15170 11315
refl 15168
law 15172
subst 15171 14711 12141 14716 15173
spec 13172 14710 13178
subst 15167 15168 12634 15174 15175
refl 15163
law 15177
subst 15166 15162 12634 15176 15178
spec 13172 15154 13178
subst 15161 15163 12635 15179 15180
+ 2058 15130
+ 2058 15182
+ 2553 15133
+ 2553 15184
= 15185 5969
= 15184 1
+ 2058 15129
+ 6376 15188
+ 2553 15132
+ 11184 15190
= 15191 11315
= 15190 1
+ 6376 14717
+ 11184 14719
= 15195 11315
refl 15194
law 15197
subst 15196 14717 14710 14722 15198
spec 13172 14699 13178
subst 15193 15194 15154 15199 15200
refl 15189
law 15202
subst 15192 15188 15154 15201 15203
spec 13172 15129 13178
subst 15187 15189 15155 15204 15205
refl 15183
law 15207
subst 15186 15182 15155 15206 15208
spec 13851 15130 13857
subst 15153 15183 15156 15209 15210
subst 15153 15156 12635 15181 15211
refl 15149
law 15213
subst 15152 15148 12635 15212 15214
spec 14734 15130 14735
subst 15147 15149 12747 15215 15216
subst 15147 12747 12429 12763 15217
refl 15143
law 15219
subst 15146 15142 12429 15218 15220
+ 15132 1
+ 11184 14732
= 15222 15223
spec 14148 14699 14149
spec 15224 15130 15225
subst 15141 15143 12430 15221 15226
refl 15137
law 15228
subst 15140 15136 12430 15227 15229
+ 15133 1
+ 11184 15222
= 15231 15232
spec 14148 15129 14149
spec 15233 15130 15234
subst 15135 15137 12431 15230 15235
* 795 14876
+ 15237 15237
* 1075 14879
+ 15239 15239
= 15240 1
+ 15130 15237
+ 15133 15239
= 15243 15231
= 15239 1
+ 795 13270
+ 1075 13287
= 15247 1
+ 795 13269
+ 6376 15249
+ 1075 13286
+ 11184 15251
= 15252 11315
spec 12331 10777 12337
refl 15250
law 15255
subst 15253 15249 15129 15254 15256
spec 12331 13269 12337
subst 15248 15250 15130 15257 15258
* 795 14875
+ 14747 15260
* 1075 14878
+ 14749 15262
= 15263 1
+ 795 15260
+ 1075 15262
= 15266 5721
= 15262 1
* 795 14517
+ 1501 15269
* 1075 14520
+ 11573 15271
= 15272 1
+ 6376 15269
+ 11184 15271
= 15275 11315
= 15271 1
+ 1501 10790
+ 11573 3963
= 15279 1
+ 6376 10790
+ 11184 3963
= 15282 11315
refl 15281
law 15284
subst 15283 10790 10777 14759 15285
= 15279 14763
refl 15278
law 15288
subst 15287 1501 6376 11579 15289
subst 15280 15281 13269 15286 15290
* 1075 143
+ 11573 1371
= 15292 15293
spec 3861 127 3862
spec 15294 10773 15295
subst 15277 15278 13269 15291 15296
refl 15274
law 15298
subst 15276 15269 13269 15297 15299
+ 1 15271
= 15272 15301
refl 15270
law 15303
subst 15302 1501 6376 11579 15304
subst 15273 15274 13270 15300 15305
spec 15294 14517 15295
subst 15268 15270 13270 15306 15307
refl 15265
law 15309
subst 15267 15260 13270 15308 15310
+ 1 15262
= 15263 15312
refl 15261
law 15314
subst 15313 14747 795 14765 15315
subst 15264 15265 15246 15311 15316
spec 14772 14875 14773
subst 15245 15261 15246 15317 15318
subst 15245 15246 15130 15259 15319
refl 15242
law 15321
subst 15244 15237 15130 15320 15322
+ 1 15239
= 15240 15324
refl 15238
law 15326
subst 15325 15237 15130 15320 15327
subst 15241 15242 15131 15323 15328
spec 14555 14876 14561
subst 15128 15238 15131 15329 15330
subst 15128 15131 12431 15236 15331
refl 15125
law 15333
subst 15127 15120 12431 15332 15334
+ 1 15122
= 15123 15336
= 15076 1
* 127 14875
+ 9804 15339
* 142 14878
+ 9807 15341
= 15342 1
+ 127 15339
+ 142 15341
= 15345 143
= 15341 1
* 127 14517
+ 1407 15348
* 142 14520
+ 1406 15350
= 15351 5949
= 15350 1
* 127 10773
+ 1407 15354
* 142 3944
+ 1406 15356
= 15357 5949
* 142 5721
+ 11184 831
= 15359 15360
spec 9820 795 9821
spec 15361 795 15362
refl 15355
law 15364
subst 15358 15354 11166 15363 15365
spec 9816 10773 9822
subst 15353 15355 13939 15366 15367
refl 15349
law 15369
subst 15352 15348 13939 15368 15370
spec 9816 14517 9822
subst 15347 15349 14946 15371 15372
refl 15344
law 15374
subst 15346 15339 14946 15373 15375
+ 1 15341
= 15342 15377
refl 15340
law 15379
subst 15378 9804 127 9829 15380
subst 15343 15344 14947 15376 15381
spec 9836 14875 9837
subst 15338 15340 14947 15382 15383
refl 15121
law 15385
subst 15337 15073 14947 15384 15386
subst 15124 15125 15084 15335 15387
spec 14569 14876 14570
subst 15083 15121 15084 15388 15389
subst 15083 15084 14950 15119 15390
refl 15080
law 15392
subst 15082 15074 14950 15391 15393
+ 1 15077
= 15078 15395
refl 15075
law 15397
subst 15396 15073 14947 15384 15398
subst 15079 15080 14951 15394 15399
* 14878 1
+ 831 14567
= 15401 15402
spec 9609 14517 9610
spec 15403 14876 15404
subst 14945 15075 14951 15400 15405
subst 14945 14951 12441 15072 15406
refl 14942
law 15408
subst 14944 14936 12441 15407 15409
+ 1 14939
= 14940 15411
= 14938 1
* 51 14875
+ 419 15414
* 51 14878
+ 419 15416
= 15417 1
+ 51 15414
+ 51 15416
= 15420 290
= 15416 1
* 51 14517
+ 4397 15423
* 51 14520
+ 9868 15425
= 15426 1
+ 127 15423
+ 142 15425
= 15429 143
= 15425 1
+ 4397 14794
+ 9868 14796
= 15433 1
+ 127 14794
+ 142 14796
= 15436 143
refl 15435
law 15438
subst 15437 14794 10773 14820 15439
= 15433 14824
refl 15432
law 15442
subst 15441 4397 127 4398 15443
subst 15434 15435 14517 15440 15444
spec 9885 10773 9886
subst 15431 15432 14517 15445 15446
refl 15428
law 15448
subst 15430 15423 14517 15447 15449
+ 1 15425
= 15426 15451
refl 15424
law 15453
subst 15452 4397 127 4398 15454
subst 15427 15428 14875 15450 15455
spec 9885 14517 9886
subst 15422 15424 14875 15456 15457
refl 15419
law 15459
subst 15421 15414 14875 15458 15460
+ 1 15416
= 15417 15462
refl 15415
law 15464
subst 15463 419 51 9894 15465
subst 15418 15419 14876 15461 15466
spec 9901 14875 9902
subst 15413 15415 14876 15467 15468
refl 14937
law 15470
subst 15412 14935 14876 15469 15471
subst 14941 14942 14882 15410 15472
* 14879 1
+ 55 15401
= 15474 15475
spec 3823 14875 3824
spec 15476 14876 15477
subst 14881 14937 14882 15473 15478
subst 14881 14882 12161 14934 15479
* 14876 12102
* 14879 12106
= 15482 15474
= 12106 1
+ 14875 51
+ 14878 51
= 15486 1
+ 127 14518
spec 9663 14517 9664
+ 127 14590
+ 142 14591
= 15491 143
refl 15490
law 15493
subst 15492 14590 14518 14630 15494
spec 14922 51 14923
subst 15487 15490 15488 15495 15496
subst 15487 15488 14876 15489 15497
= 12106 6671
= 12105 1
* 3444 14633
+ 142 1075
* 3444 15502
= 15503 1
+ 14633 14633
+ 15502 15502
= 15506 1
+ 127 14634
+ 1075 15502
+ 142 15509
= 15510 143
refl 15508
law 15512
subst 15511 14634 14517 14635 15513
+ 15502 1
= 15515 12402
spec 8924 795 8925
spec 15516 14633 15517
subst 15507 15508 14875 15514 15518
* 51 14633
+ 15520 15520
* 51 15502
+ 15522 15522
= 15523 1
+ 14633 15520
+ 15502 15522
= 15526 15515
= 15522 1
+ 4397 4407
+ 9868 4013
= 15530 1
+ 127 4407
+ 142 4013
= 15533 143
refl 15532
law 15535
subst 15534 4407 795 14805 15536
= 15530 14809
refl 15529
law 15539
subst 15538 4397 127 4398 15540
subst 15531 15532 14633 15537 15541
spec 9885 795 9886
subst 15528 15529 14633 15542 15543
refl 15525
law 15545
subst 15527 15520 14633 15544 15546
+ 1 15522
= 15523 15548
refl 15521
law 15550
subst 15549 15520 14633 15544 15551
subst 15524 15525 15505 15547 15552
spec 3819 14633 3825
subst 15504 15521 15505 15553 15554
subst 15504 15505 14875 15519 15555
* 3444 1389
* 3444 12104
= 15558 3817
refl 15557
law 15560
subst 15559 1389 14633 14637 15561
* 1 12104
= 12105 15563
refl 12101
law 15565
subst 15564 326 3444 3524 15566
subst 15500 15557 15501 15562 15567
subst 15500 15501 14875 15556 15568
refl 12102
law 15570
subst 15499 12101 14875 15569 15571
subst 15484 15485 14876 15498 15572
refl 15481
law 15574
subst 15483 12102 14876 15573 15575
* 1 12106
= 12107 15577
refl 12103
law 15579
subst 15578 12102 14876 15573 15580
subst 12108 15481 14877 15576 15581
subst 12108 14877 12161 15480 15582
subst 12108 12161 12113 14874 15583
subst 12108 12113 12076 12138 15584
= 10664 12107
subst 2608 142 1389 12134 3922
subst 15586 1389 142 15587 15580
subst 12100 12103 12076 15585 15588
= 249 12099
= 1 12098
refl 7149
law 15592
subst 15591 7149 2294 1907 15593
subst 5066 2294 7149 15594 10880
refl 7191
law 15596
subst 15590 7149 2294 15595 15597
subst 10695 7191 12076 15589 15598
subst 12097 2789 12076 15599 1907
= 1 12096
+ 1 2928
= 4617 15602
spec 15 2884 1907
spec 15603 2841 15604
refl 4471
law 15606
subst 15601 4471 12094 15605 15607
subst 12095 4471 12076 15600 15608
= 4590 4598
= 1 11161
= 1 2928
= 2928 1
* 11038 11038
+ 3574 0
* 15615 15615
= 15616 1
* 3446 2553
* 3446 2789
= 15619 1
* 51 2553
* 3445 2553
+ 15621 15622
* 51 2789
* 3445 2789
+ 15624 15625
= 15626 1
+ 2553 15622
+ 2789 15625
= 15629 3952
= 15625 1
* 3444 2553
+ 15621 15632
* 3444 2789
+ 15624 15634
= 15635 1
+ 2553 15632
+ 2789 15634
= 15638 3952
= 15634 1
+ 15621 15621
+ 15624 15624
= 15642 1
+ 2553 15621
+ 2789 15624
= 15645 3952
spec 56 2553 1907
refl 15644
law 15648
subst 15646 15621 2553 15647 15649
+ 1 15624
= 15642 15651
refl 15641
law 15653
subst 15652 15621 2553 15647 15654
subst 15643 15644 3940 15650 15655
spec 3819 2553 3825
subst 15640 15641 3940 15656 15657
refl 15637
law 15659
subst 15639 15632 3940 15658 15660
+ 1 15634
= 15635 15662
refl 15633
law 15664
subst 15663 15621 2553 15647 15665
subst 15636 15637 3941 15661 15666
spec 7068 2553 7069
subst 15631 15633 3941 15667 15668
refl 15628
law 15670
subst 15630 15622 3941 15669 15671
+ 1 15625
= 15626 15673
refl 15623
law 15675
subst 15674 15621 2553 15647 15676
subst 15627 15628 3942 15672 15677
spec 7084 2553 7085
subst 15620 15623 3942 15678 15679
* 1 2789
= 11161 15681
refl 7111
law 15683
subst 15682 1307 3446 3534 15684
subst 11162 15618 3942 15680 15685
subst 15611 7111 3942 15686 15684
* 3944 11038
* 3946 15615
= 15689 3993
= 15615 1
+ 3944 0
add0 3944
law 15693
= 15615 5282
refl 11038
law 15696
subst 15695 3571 3944 4036 15697
subst 15691 15692 3944 15694 15698
refl 15688
law 15700
subst 15690 11038 3944 15699 15701
* 1 15615
= 15616 15703
refl 15614
law 15705
subst 15704 11038 3944 15699 15706
subst 15617 15688 3945 15702 15707
subst 15617 3945 3942 4005 15708
subst 15617 3942 7111 15687 15709
= 249 15616
= 1 2927
= 1 15615
subst 15713 11038 2883 1907 15697
refl 2883
law 15715
subst 15712 2883 11038 15714 15716
subst 15711 11038 2883 15717 15706
subst 15613 15614 7111 15710 15718
refl 2884
law 15720
subst 15612 2884 7111 15719 15721
subst 15611 7111 2884 15722 15684
refl 12094
law 15724
subst 15610 2884 7111 15723 15725
subst 12093 12094 12076 15609 15726
mp 12077 12091 15727
subst 11162 11163 11160 12074 15728
subst 3570 3942 7111 15687 4127
subst 3570 7111 11160 15729 15730
subst 11159 1307 208 1907 15731
mp 11150 11157 15732
mp 11148 1907 15733
intro 15734
gen 15735
mp 3427 3547 15736
intro 15737
dne 15738
subst 2905 2058 6167 15739 4139
* 6115 1
= 15741 11147
subst 702 17 249 1907 10667
subst 1543 249 17 15743 4324
refl 6167
law 15745
subst 15742 17 249 15744 15746
subst 11146 6167 2058 15740 15747
* 1 247
= 15749 11145
= 1 6115
refl 6094
law 15752
subst 15751 6094 247 1907 15753
subst 4313 247 6094 15754 4319
refl 11144
law 15756
subst 15750 6094 247 15755 15757
subst 11143 11144 2058 15748 15758
* 1 15749
= 1 11142
* 1 64
* 5 15762
* 5 3686
* 17 15764
= 15765 1
* 5 64
* 1 15767
* 17 3686
* 5 15769
= 15770 59
= 15769 1
* 64 5
* 3686 1
* 5 70
= 15774 15775
spec 86 1 1907
spec 85 5 15777
spec 15776 5 15778
* 59 5
* 69 17
= 15781 1775
= 70 1775
spec 66 5 1907
spec 15783 1 15784
refl 15780
law 15786
subst 15782 59 64 15785 15787
= 1 15781
spec 3711 1 3712
spec 84 5 15790
subst 15789 15780 15767 15791 15787
subst 15772 15780 15773 15788 15792
subst 15772 15773 15749 15779 15793
refl 15768
law 15795
subst 15771 15767 15749 15794 15796
* 64 64
spec 15776 64 15778
* 59 64
* 69 3686
* 1 3686
= 15801 15802
refl 15800
law 15804
subst 15803 59 64 15785 15805
= 1 15801
spec 84 64 15790
subst 15807 15800 15763 15808 15805
subst 15766 15800 15798 15806 15809
subst 15766 15798 15768 15799 15810
subst 15766 15768 15760 15797 15811
* 5 249
* 5 15813
* 17 247
* 17 15815
= 15816 70
= 15815 1
* 1 59
* 5 69
= 15820 59
refl 15819
law 15822
subst 15821 59 64 15785 15823
* 64 1
spec 15776 1 15778
* 59 1
* 69 5
= 15828 64
refl 15827
law 15830
subst 15829 59 64 15785 15831
= 1 15828
spec 84 1 15790
subst 15833 15827 15813 15834 15831
subst 15818 15827 15825 15832 15835
subst 15818 15825 15819 15826 15836
subst 15818 15819 15762 15824 15837
refl 15814
law 15839
subst 15817 15813 15762 15838 15840
* 17 70
= 1163 15842
spec 3711 5 3712
spec 15843 249 15844
subst 11143 15814 15763 15841 15845
subst 11143 15763 15760 15812 15846
refl 11141
law 15848
subst 15761 11141 15760 15847 15849
* 3686 3686
= 15851 1
subst 15852 15768 15760 15797 15799
* 64 59
* 3686 69
= 15855 15774
refl 15854
law 15857
subst 15856 59 64 15785 15858
* 1 69
= 11054 15860
refl 11139
law 15862
subst 15861 59 64 15785 15863
subst 11140 15854 15798 15859 15864
subst 11140 15798 15760 15853 15865
subst 11140 15760 11141 15850 15866
subst 11140 11141 2058 15759 15867
spec 449 59 1907
subst 11138 11139 2058 15868 15869
mp 11068 11127 15870
spec 449 795 1907
mp 11053 15871 15872
refl 59
law 15874
subst 11041 59 795 15873 15875
subst 4314 795 59 15876 4316
refl 1675
law 15878
subst 11040 59 795 15877 15879
= 1 3571
subst 15881 10698 10773 14856 14854
+ 10773 0
add0 10773
law 15884
= 11038 5282
refl 10699
law 15887
subst 15886 10698 10773 14856 15888
subst 11039 15883 10773 15885 15889
subst 11039 10773 10698 15882 15890
subst 11039 10698 1675 15880 15891
= 1 11038
subst 15893 10699 2557 1907 15888
subst 11037 10699 1675 15892 15894
mp 6076 1907 15895
+ 2557 247
= 15897 1
+ 2294 17
+ 2557 127
= 15900 1
+ 17 2294
+ 127 2557
= 15903 1
+ 17 7149
+ 127 12098
= 15906 1
+ 4380 51
= 15908 6115
= 1 1389
refl 148
law 15911
subst 15910 148 127 1907 15912
subst 15909 127 148 15913 15753
= 1 12110
= 12110 1
= 14590 1
+ 17 9724
spec 6640 9569 6646
= 14597 128
= 14596 1
+ 51 142
+ 142 15922
spec 11622 142 11628
= 14608 4380
+ 1 795
= 4380 15926
spec 15 142 1907
spec 15927 51 15928
refl 9667
law 15930
subst 15925 6650 15922 15929 15931
+ 10773 1
+ 795 4380
= 15933 15934
spec 11647 142 11648
spec 15935 51 15936
subst 15921 9667 15923 15932 15937
subst 15921 15923 9724 15924 15938
refl 9657
law 15940
subst 15920 9656 9724 15939 15941
+ 14517 1
+ 127 15933
= 15943 15944
spec 6665 9569 6666
spec 15945 51 15946
subst 15917 9657 15918 15942 15947
subst 15917 15918 9571 15919 15948
= 12110 6671
= 12109 1
+ 795 128
+ 127 4380
= 15952 15953
spec 11626 17 11627
spec 15954 142 15955
= 12109 4380
spec 15927 17 15928
refl 7142
law 15959
subst 15957 148 1218 15958 15960
subst 15951 10587 9570 15956 15961
refl 7143
law 15963
subst 15950 7142 9570 15962 15964
subst 15916 9641 9571 15949 15965
subst 15915 7143 9571 15966 15964
= 15906 128
= 12098 1
= 12098 6671
subst 15970 5761 9569 10860 15593
subst 15969 9656 9724 15939 15971
refl 15905
law 15973
subst 15968 7149 9724 15972 15974
subst 15907 15918 9571 15919 15975
subst 15907 9571 7143 15967 15976
subst 15907 7143 6094 15914 15977
= 128 15906
subst 15979 7149 2294 15595 15974
subst 15904 15905 6094 15978 15980
subst 15904 6094 247 1907 15981
+ 2557 1
+ 1 2557
= 15983 15984
spec 15 2294 1907
spec 15985 17 15986
subst 15901 15902 247 15982 15987
= 15983 15900
refl 15899
law 15990
subst 15989 17 249 15744 15991
subst 15898 15899 247 15988 15992
mp 6078 1907 15993
+ 6094 17
+ 1 127
= 15996 248
= 534 248
refl 313
law 15999
subst 15998 249 17 15743 16000
subst 15997 247 6094 15754 16001
+ 6115 127
= 1 16003
= 16003 1
+ 7143 17
+ 12110 127
= 16007 1
= 12102 1
= 1294 7149
subst 16010 127 148 15913 7152
subst 16009 7127 1075 1907 16011
= 1 12102
= 15485 1
+ 17 9571
spec 6640 9570 6646
= 15490 128
refl 10570
law 16018
subst 16017 9641 9571 15949 16019
+ 14875 1
+ 127 15943
= 16021 16022
spec 6665 9570 6666
spec 16023 51 16024
subst 16014 10570 16015 16020 16025
subst 16014 16015 9954 16016 16026
= 12102 6671
= 12101 1
= 15501 1
= 15505 1
= 15508 128
refl 10588
law 16033
subst 16032 10587 9570 15956 16034
+ 14633 1
= 16036 15953
spec 6665 142 6666
spec 16037 1218 16038
subst 16031 10588 9953 16035 16039
= 15521 1
= 15525 16036
= 15520 1
= 15529 1
= 15532 128
refl 10611
law 16046
subst 16045 9868 142 10843 16047
= 15529 10847
spec 56 17 1907
refl 10608
law 16051
subst 16049 4419 17 16050 16052
subst 16044 10611 1218 16048 16053
* 51 128
+ 4397 55
= 16055 16056
spec 3803 17 3804
spec 16057 142 16058
subst 16043 10608 1218 16054 16059
refl 10604
law 16061
subst 16042 10600 1218 16060 16062
+ 1 15520
= 15521 16064
refl 10601
law 16066
subst 16065 10600 1218 16060 16067
subst 16041 10604 10584 16063 16068
spec 3819 1218 3825
subst 16030 10601 10584 16069 16070
subst 16030 10584 9953 16040 16071
= 15557 3817
refl 10636
law 16074
subst 16073 148 1218 15958 16075
* 1 1389
= 12101 16077
refl 7133
law 16079
subst 16078 326 3444 3524 16080
subst 16029 10636 10581 16076 16081
subst 16029 10581 9953 16072 16082
refl 7134
law 16084
subst 16028 7133 9953 16083 16085
subst 16009 10565 9954 16027 16086
subst 16013 7134 9954 16087 16085
+ 9571 17
+ 14518 127
= 16090 1
+ 9570 17
+ 51 16092
+ 14517 127
+ 51 16094
= 16095 290
= 16094 1
+ 9569 17
+ 17 16098
+ 10773 127
+ 127 16100
= 16101 128
= 16100 1
spec 15935 17 15936
subst 16103 7142 10587 15961 16104
subst 16103 10587 9570 15956 16105
refl 16099
law 16107
subst 16102 16098 9570 16106 16108
spec 15945 17 15946
subst 16097 16099 9953 16109 16110
refl 16093
law 16112
subst 16096 16092 9953 16111 16113
+ 14518 1
+ 51 15943
= 16115 16116
spec 3461 9570 3462
spec 16117 17 16118
subst 16091 16093 9954 16114 16119
= 16007 15996
refl 16006
law 16122
subst 16121 7143 9571 15966 16123
subst 16008 16089 9954 16120 16124
subst 16008 9954 7134 16088 16125
subst 16008 7134 1075 16012 16126
+ 15908 127
= 16128 16007
refl 127
law 16130
subst 2459 127 148 15913 16131
subst 16129 148 127 16132 16123
subst 16005 16006 1075 16127 16133
refl 15995
law 16135
subst 16004 15995 1075 16134 16136
subst 4772 15995 313 16002 16137
mp 4821 1907 16138
+ 2294 1075
+ 16140 51
= 59 16141
imp 16142 89
all 16143
imp 16144 89
imp 16145 1410
spec 16146 1 1907
= 1 6137
subst 16148 6115 246 1907 11656
subst 368 246 6115 16149 5564
mp 6141 16147 16150
subst 2459 127 247 1907 16131
subst 368 247 127 16152 5471
mp 746 16151 16153
intro 16154
intro 16155
gen 16156
mp 617 16139 16157
intro 16158
mp 6080 15994 16159
intro 16160
mp 6083 15896 16161
intro 16162
mp 6086 11036 16163
intro 16164
mp 11034 11035 16165
intro 16166
intro 16167
mp 6102 1907 1907
intro 16169
intro 16170
mp 6104 1907 16171
intro 16172
dne 16173
mp 6102 16168 16174
intro 16175
mp 6101 1907 1907
intro 16177
intro 16178
mp 6104 1907 16179
intro 16180
dne 16181
mp 6101 16176 16182
intro 16183
mp 6105 16184 1907
mp 11019 1907 16185
intro 16186
gen 16187
mp 6107 1907 16188
intro 16189
dne 16190
mp 11003 1907 16191
intro 16192
gen 16193
mp 6110 10987 16194
intro 16195
dne 16196
intro 16197
imp 2561 2665
spec 16199 1 1907
= 59 15902
imp 16201 89
all 16202
imp 16203 89
= 70 150
imp 16205 89
all 16206
imp 16207 89
imp 16208 368
imp 5462 16209
spec 775 5 5456
spec 16210 1075 16211
mp 335 16212 1907
+ 5 1075
= 1 15902
= 15902 1
+ 5 7127
= 15905 1
= 7154 6094
subst 16219 17 150 7162 6675
= 1 7143
subst 16221 7138 9567 9702 9700
= 15905 25
refl 16217
law 16224
subst 16223 7127 9643 9933 16225
subst 16218 9644 9567 9653 16226
subst 16218 9567 7138 16222 16227
subst 16218 7138 6122 16220 16228
= 25 15905
refl 1075
law 16231
subst 5027 1075 7127 7153 16232
subst 16230 7127 1075 16233 16225
subst 16216 16217 6122 16229 16234
refl 16214
law 16236
subst 16215 16214 6122 16235 16237
subst 368 6122 16214 16238 1907
mp 16204 16213 16239
mp 2515 16200 16240
+ 6122 5
= 15995 1
+ 7138 5
= 16006 1
= 1294 7127
subst 16246 17 150 7162 10674
subst 10563 5731 795 1907 16247
= 1 7134
subst 16249 7131 9951 10651 10649
+ 9567 5
= 16089 1
+ 9566 5
+ 51 16253
= 16093 290
= 16092 1
+ 9565 5
+ 5 16257
= 16099 25
= 16098 1
spec 9674 5 9675
subst 16260 7137 9691 9697 16261
subst 16260 9691 9566 9692 16262
refl 16258
law 16264
subst 16259 16257 9566 16263 16265
spec 9684 5 9685
subst 16256 16258 9950 16266 16267
refl 16254
law 16269
subst 16255 16253 9950 16268 16270
+ 9571 1
+ 51 9682
= 16272 16273
spec 3461 9566 3462
spec 16274 5 16275
subst 16252 16254 9951 16271 16276
= 16006 42
refl 16244
law 16279
subst 16278 7138 9567 9702 16280
subst 16245 16251 9951 16277 16281
subst 16245 9951 7131 16250 16282
subst 16245 7131 795 16248 16283
+ 7154 17
= 16285 16006
subst 16286 150 17 10668 16280
subst 16243 16244 795 16284 16287
= 70 6115
imp 16289 89
all 16290
imp 16291 89
+ 6115 5
= 70 16293
imp 16294 89
all 16295
imp 16296 89
imp 368 16297
imp 16292 16298
spec 1173 6122 5618
spec 16299 5 16300
mp 6098 16301 1907
mp 335 16302 1907
subst 368 16242 795 16288 16303
mp 1079 16241 16304
intro 16305
intro 16306
gen 16307
mp 6100 16198 16308
mp 6092 1907 16309
intro 16310
gen 16311
mp 122 6075 16312
intro 16313
dne 16314
intro 16315
= 4307 249
all 16199
imp 16318 2961
imp 16317 16319
imp 5157 617
imp 5155 16321
all 16322
spec 1598 795 1907
spec 16323 142 16324
spec 16320 127 16325
mp 6063 16326 1907
mp 2518 16327 1907
mp 1412 16316 16328
intro 16329
mp 593 1907 1907
mp 1576 16331 1907
intro 16332
mp 5685 16330 16333
mp 5703 1907 16334
intro 16335
gen 16336
mp 1578 1907 16337
intro 16338
dne 16339
intro 16340
mp 1579 1907 1907
intro 16342
intro 16343
mp 1581 1907 16344
intro 16345
dne 16346
mp 1579 16341 16347
intro 16348
intro 16331
intro 16350
mp 1581 1907 16351
intro 16352
dne 16353
mp 593 16349 16354
intro 16355
mp 1583 1907 1907
intro 16357
intro 16358
mp 1585 1907 16359
intro 16360
dne 16361
mp 1292 16362 5332
mp 1582 16356 16363
intro 16364
mp 5685 16365 16333
mp 5683 1907 16366
intro 16367
gen 16368
mp 1578 1907 16369
intro 16370
dne 16371
intro 16372
mp 1579 16373 16347
intro 16374
mp 593 16375 16354
intro 16376
mp 1582 16377 16363
intro 16378
mp 1651 5294 1907
intro 16380
mp 5669 16379 16381
mp 5667 1907 16382
intro 16383
gen 16384
mp 1653 1907 16385
intro 16386
dne 16387
intro 16388
mp 1654 1907 1907
intro 16390
intro 16391
mp 1656 1907 16392
intro 16393
dne 16394
mp 1654 16389 16395
intro 16396
mp 1656 1907 5314
intro 16398
dne 16399
mp 1292 16397 16400
intro 16401
mp 1658 1907 1907
intro 16403
intro 16404
mp 1660 1907 16405
intro 16406
dne 16407
mp 1292 16408 5332
mp 1657 16402 16409
intro 16410
imp 4972 336
imp 2658 16412
imp 2544 16413
imp 1409 16414
= 4306 247
imp 2508 1587
imp 2680 16417
imp 16416 16418
all 16419
+ 2553 246
= 16421 247
= 0 1075
imp 1286 16423
= 1323 2294
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
imp 1292 16429
imp 16430 89
imp 1292 16431
imp 16432 89
imp 16424 16433
imp 16434 89
imp 16435 1588
imp 16422 16436
all 16437
all 16438
spec 1593 127 1907
spec 16439 17 16440
spec 16420 5 16441
spec 16415 1 16442
mp 1560 16443 1907
mp 1573 16444 1907
mp 1586 16445 1907
mp 1529 16446 1907
subst 4972 1 51 16447 1907
mp 1674 1907 16448
intro 16449
gen 16450
mp 3185 3187 16451
intro 16452
dne 16453
mp 1305 16411 16454
intro 16455
intro 16456
intro 16457
intro 16458
gen 16459
gen 16460
gen 16461
mp 1700 5654 16462
intro 16463
= 8 127
imp 16465 89
all 16466
imp 16467 89
imp 16468 966
imp 136 16469
spec 229 5 1907
spec 16470 1 16471
= 5473 142
imp 16473 89
all 16474
imp 16475 89
= 442 142
imp 16477 89
all 16478
imp 16479 89
= 503 436
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
imp 16480 16485
imp 16486 89
imp 16487 136
imp 16476 16488
= 534 795
imp 16490 89
all 16491
imp 16492 89
= 442 795
imp 16494 89
all 16495
imp 16496 89
= 4342 436
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 16497 16502
imp 16503 89
imp 16504 123
imp 16493 16505
all 16506
spec 554 17 1907
spec 16507 5 16508
spec 16489 1 16509
mp 538 1907 1907
intro 16511
intro 16512
mp 1642 1907 16513
intro 16514
dne 16515
mp 538 16510 16516
mp 550 16517 1907
mp 123 16472 16518
= 534 142
imp 16520 89
all 16521
imp 16522 89
imp 16487 123
imp 16523 16524
spec 16507 1 16508
spec 16525 5 16526
mp 542 1907 1907
intro 16528
intro 16529
mp 549 1907 16530
intro 16531
dne 16532
mp 542 16527 16533
mp 1643 16534 1907
mp 219 16519 16535
intro 16536
intro 16537
gen 16538
gen 16539
gen 16540
mp 1648 16464 16541
intro 16542
imp 387 1634
all 16544
all 16545
imp 2213 1634
spec 16545 208 1907
spec 16547 1 16548
mp 2209 16549 2217
gen 16550
intro 16551
all 16547
imp 16545 16553
all 16554
imp 2227 1634
all 16556
ind 16545
mp 16557 16558 2259
imp 2831 89
imp 746 89
imp 344 16561
imp 16562 89
imp 16563 89
all 16564
spec 610 17 1907
mp 16560 16566 1907
imp 4197 89
= 1075 249
imp 16569 89
imp 3395 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
= 2294 249
imp 16579 89
imp 3409 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
= 17 247
imp 16589 16580
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
all 16595
= 10855 247
imp 335 2665
all 16598
* 5 1075
= 16600 249
= 127 247
= 2557 249
imp 16603 89
imp 16602 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16601 16612
imp 3239 16613
imp 3191 1634
spec 16615 1 1907
= 128 2294
imp 16617 89
all 16618
imp 16619 89
imp 1809 201
imp 1013 16621
spec 2248 17 2249
spec 16622 1075 16623
= 7 3690
imp 16625 89
all 16626
imp 16627 89
= 327 142
imp 16629 89
all 16630
imp 16631 89
= 327 795
imp 16633 89
all 16634
imp 16635 89
s 4419
+ 16637 1
= 16638 796
imp 16639 89
all 16640
imp 16641 89
imp 123 16642
imp 294 16643
imp 16636 16644
= 327 1075
imp 16646 89
all 16647
imp 16648 89
= 16638 1369
imp 16650 89
all 16651
imp 16652 89
imp 123 16653
imp 294 16654
imp 16649 16655
all 16656
= 327 127
imp 16658 89
all 16659
imp 16660 89
= 16638 163
imp 16662 89
all 16663
imp 16664 89
imp 123 16665
imp 294 16666
imp 16661 16667
all 16668
all 16669
spec 519 51 1907
spec 16670 127 16671
spec 16657 1 16672
spec 16645 1 16673
imp 337 2459
imp 869 16675
all 16676
imp 16677 89
imp 16632 16678
mp 16632 1907 1907
intro 16680
intro 16681
mp 16679 1907 16682
intro 16683
dne 16684
mp 16632 16674 16685
spec 4446 1 4447
mp 112 16687 2253
= 950 1
* 127 400
* 142 829
= 16691 1
* 127 0
* 127 16693
* 142 0
* 142 16695
= 16696 1
mul0 127
law 16698
= 16696 831
refl 16694
law 16701
subst 16700 16693 0 16699 16702
subst 16697 16693 0 16699 16703
* 142 831
= 16705 16696
subst 16706 0 1 4716 16702
subst 16692 16694 0 16704 16707
= 831 16691
= 1 829
refl 400
law 16711
subst 16710 400 17 1907 16712
subst 702 17 400 16713 10667
refl 16690
law 16715
subst 16709 400 17 16714 16716
subst 16689 16690 0 16708 16717
= 1 950
refl 898
law 16720
subst 16719 898 1075 1907 16721
subst 4772 898 0 16718 16722
mp 2551 1907 16723
intro 16724
subst 206 0 1 1907 4452
mp 206 16725 16726
intro 16727
mp 3436 16688 16728
mp 298 16686 16729
spec 107 1 1907
mp 107 16730 16731
subst 16628 55 1 5261 16732
subst 201 400 17 1907 16733
mp 687 16624 16734
+ 4397 1
= 16736 950
imp 16737 89
all 16738
imp 16739 89
= 128 4397
imp 16741 89
all 16742
imp 16743 89
= 143 9868
imp 16745 89
all 16746
imp 16747 89
+ 9868 1
= 16749 5
imp 16750 89
all 16751
imp 16752 89
imp 16753 1809
imp 16748 16754
= 4380 17
imp 16756 89
all 16757
imp 16758 89
imp 123 4384
imp 16759 16760
all 16761
spec 140 17 1907
spec 16762 4419 16763
spec 16755 898 16764
= 17 4419
imp 5248 1809
spec 125 17 1907
spec 16767 4419 16768
= 1 4397
refl 4419
law 16771
subst 16770 4419 17 16050 16772
mp 16766 16769 16773
mp 16744 16765 16774
+ 950 1
= 16776 950
imp 16777 89
all 16778
imp 16779 89
= 16749 3578
imp 16781 89
all 16782
imp 16783 89
+ 3578 1
= 16785 5
imp 16786 89
all 16787
imp 16788 89
imp 16789 16753
imp 16784 16790
= 4408 17
imp 16792 89
all 16793
imp 16794 89
= 4408 5
imp 16796 89
all 16797
imp 16798 89
imp 123 16799
imp 16795 16800
all 16801
spec 140 4419 1907
spec 16802 898 16803
spec 16791 898 16804
= 128 127
imp 16806 89
all 16807
imp 16808 89
= 16749 796
imp 16810 89
all 16811
imp 16812 89
imp 1809 16813
imp 4406 16814
spec 4427 17 4437
spec 16815 17 16816
imp 331 298
imp 1292 16818
imp 123 298
imp 294 16820
all 16821
spec 140 51 1907
spec 16822 326 16823
spec 16819 127 16824
spec 117 51 1907
mp 1292 16825 16826
mp 16632 16827 16685
mp 1009 16817 16828
spec 107 17 1907
mp 16809 16829 16830
mp 16740 16805 16831
= 898 898
imp 16689 16789
spec 125 898 1907
spec 16834 898 16835
mp 16833 16836 16721
mp 16780 16832 16837
mp 16740 16775 16838
subst 1809 898 1075 1907 16839
mp 16620 16735 16840
mp 2298 16616 16841
spec 1633 795 16842
spec 16614 5 16843
= 70 2557
imp 16845 89
all 16846
imp 16847 89
imp 3247 615
all 16849
imp 16850 617
imp 16848 16851
spec 1617 1 1907
spec 1616 1075 16853
spec 16852 795 16854
* 1 1407
= 16856 1075
spec 2513 1407 1907
* 5 1406
= 16859 1
= 831 950
subst 16861 17 400 16713 16721
subst 16692 898 1075 1907 16862
= 1 16691
* 127 1772
* 142 2107
= 16866 1
* 1772 127
* 2107 1
* 5 831
= 16869 16870
spec 85 127 15777
spec 16871 127 16872
* 400 127
* 829 142
= 16875 6591
spec 6592 1 6593
refl 16874
law 16878
subst 16876 400 1772 16877 16879
= 1 16875
* 829 1
= 16882 3384
* 796 1
* 795 59
= 16884 16885
all 16886
spec 86 127 1907
spec 16887 1 16888
spec 16883 127 16889
subst 16881 16874 16865 16890 16879
subst 16867 16874 16868 16880 16891
subst 16867 16868 16856 16873 16892
= 16691 831
subst 16894 400 1772 16877 16716
subst 16692 16865 16856 16893 16895
subst 16864 16690 16856 16896 16716
subst 16860 16690 1075 16863 16897
mp 16857 16858 16898
intro 16899
mp 2515 16855 16900
mp 16318 16901 1907
mp 16599 16844 16902
= 142 208
imp 16904 89
all 16905
spec 213 127 1907
spec 3437 127 3438
imp 298 298
imp 4980 16909
spec 16822 51 16823
spec 16910 127 16911
mp 4980 16912 4985
mp 1009 16913 16828
mp 1009 16908 16914
subst 2459 127 0 1907 16131
mp 1561 16915 16916
intro 16917
mp 1762 16907 16918
= 16600 246
* 16600 208
* 246 208
= 16921 16922
* 17 2294
* 16924 208
* 1407 208
= 16925 16926
= 16924 1407
imp 16927 16928
* 127 2557
* 16930 208
= 16931 236
= 16930 5
imp 16932 16933
all 16934
spec 244 16600 1907
spec 16935 246 16936
spec 16929 1 16937
* 16924 1
* 1407 1
= 16939 16940
* 16924 795
= 16942 1
* 829 1075
* 246 142
* 3690 2294
= 16946 1
= 3643 1
* 142 246
* 795 1407
= 16950 1
* 17 1094
* 1407 795
= 1 16953
= 16940 16690
all 16883
spec 86 17 1907
spec 16956 17 16957
spec 16955 142 16958
refl 16945
law 16960
subst 16954 16945 16952 16959 16961
* 17 161
* 127 1501
= 16964 400
spec 11585 17 11586
refl 16963
law 16967
subst 16965 161 1094 16966 16968
* 1094 17
* 127 798
= 6379 16971
spec 16956 142 16957
spec 16972 17 16973
* 161 17
* 1501 127
= 16976 1772
refl 16975
law 16978
subst 16977 161 1094 16966 16979
= 1 16976
* 1501 1
* 795 400
= 16982 16983
* 1369 1
* 1075 59
= 16985 16986
all 16987
spec 86 142 1907
spec 16988 17 16989
spec 16984 17 16990
subst 16981 16975 16949 16991 16979
subst 16951 16975 16970 16980 16992
subst 16951 16970 16963 16974 16993
subst 16951 16963 16952 16969 16994
subst 16951 16952 16945 16962 16995
= 795 208
imp 16997 89
all 16998
spec 213 142 1907
spec 3437 142 3438
spec 16910 142 16911
mp 4980 17002 4985
spec 16819 142 16824
mp 1292 17004 16826
imp 337 2608
imp 1079 17006
all 17007
imp 17008 89
imp 16636 17009
mp 16636 1907 1907
intro 17011
intro 17012
mp 17010 1907 17013
intro 17014
dne 17015
mp 16636 17005 17016
mp 4406 17003 17017
mp 4406 17001 17018
subst 2608 142 0 1907 3922
mp 2532 17019 17020
intro 17021
mp 1941 17000 17022
= 3643 16950
* 3643 208
* 16950 208
= 17025 17026
* 795 2557
* 17028 208
* 1075 1406
* 17030 208
= 17029 17031
= 17028 17030
imp 17032 17033
* 1075 2883
* 17035 208
= 17036 236
= 17035 5
imp 17037 17038
all 17039
spec 244 3643 1907
spec 17040 16950 17041
spec 17034 1 17042
* 17028 1
* 17030 1
= 17044 17045
* 17028 1075
= 17047 1
* 3578 2294
* 16950 795
* 3580 2557
= 17051 1
* 2557 2294
* 2883 2557
= 17054 1
= 2789 1
* 1501 1501
* 11573 11573
= 17058 1
* 127 2058
* 127 17060
* 17030 1075
= 1 17062
= 17062 1
* 127 6376
* 17065 795
* 142 11184
* 17067 1075
= 17068 1
* 6376 795
* 127 17070
* 11184 1075
* 142 17072
= 17073 831
* 142 1371
= 11344 17075
spec 16887 795 16888
spec 17076 795 17077
refl 17071
law 17079
subst 17074 17070 17060 17078 17080
* 17067 1
* 142 11344
= 17082 17083
spec 16887 6376 16888
spec 17084 795 17085
subst 17069 17071 17061 17081 17086
= 17062 3695
= 17030 1
* 142 11573
= 17090 831
refl 16964
law 17092
subst 17091 1501 6376 11579 17093
* 6376 127
spec 17076 127 17077
* 11573 142
= 17097 6591
refl 16976
law 17099
subst 17098 1501 6376 11579 17100
= 1 17097
* 11573 1
* 1075 831
= 17103 17104
spec 3731 127 3732
spec 17105 127 17106
subst 17102 16976 16950 17107 17100
subst 17089 16976 17095 17101 17108
subst 17089 17095 16964 17096 17109
subst 17089 16964 17065 17094 17110
refl 17050
law 17112
subst 17088 16950 17065 17111 17113
subst 17064 17066 17061 17087 17114
subst 17063 17050 17061 17115 17113
* 6376 6376
* 11184 11184
= 17118 1
* 795 6376
* 127 17120
* 1075 11184
* 142 17122
= 17123 831
= 17122 1
* 1501 795
* 11573 1075
= 17127 3695
refl 17126
law 17129
subst 17128 1501 6376 11579 17130
= 1 17127
spec 17105 795 17106
subst 17132 17126 17120 17133 17130
subst 17125 17126 17070 17131 17134
subst 17125 17070 17060 17078 17135
refl 17121
law 17137
subst 17124 17120 17060 17136 17138
spec 17076 6376 17077
subst 17119 17121 17061 17139 17140
* 6376 1501
* 11184 11573
= 17143 11344
refl 17142
law 17145
subst 17144 1501 6376 11579 17146
* 1 11573
= 17058 17148
refl 17057
law 17150
subst 17149 1501 6376 11579 17151
subst 17059 17142 17117 17147 17152
subst 17059 17117 17061 17141 17153
subst 17059 17061 17050 17116 17154
= 249 17058
= 1 11573
refl 1501
law 17158
subst 17157 1501 1075 1907 17159
subst 5027 1075 1501 17160 16232
subst 17156 1501 1075 17161 17151
subst 17056 17057 17050 17155 17162
subst 17055 2553 17050 17163 1907
* 1 2557
= 17165 17054
= 1 3580
refl 3578
law 17168
subst 17167 3578 2557 1907 17169
refl 17053
law 17171
subst 17166 2557 3578 17170 17172
subst 17052 17053 17050 17164 17173
* 142 11347
= 1 17051
* 11183 2294
* 795 1371
= 11428 17178
spec 16988 795 16989
spec 17179 2294 17180
= 17051 17165
spec 3696 142 3697
refl 17049
law 17184
subst 17182 3578 11183 17183 17185
subst 17052 17177 17175 17181 17186
subst 17176 17049 17175 17187 17185
* 2294 795
* 142 17189
* 2557 1075
* 795 17191
= 17192 798
= 3977 17165
spec 66 2294 1907
spec 17194 795 17195
refl 17190
law 17197
subst 17193 17189 11347 17196 17198
* 795 3977
= 17044 17200
spec 16988 2294 16989
spec 17201 795 17202
subst 17048 17190 17175 17199 17203
subst 17048 17175 17049 17188 17204
subst 17048 17049 17050 17174 17205
subst 17046 795 208 1907 17206
mp 17027 17043 17207
mp 17024 1907 17208
intro 17209
gen 17210
mp 16999 17023 17211
intro 17212
dne 17213
subst 16948 16949 16945 16996 17214
= 4033 3643
= 1 3690
refl 829
law 17218
subst 17217 829 127 1907 17219
refl 3598
law 17221
subst 17216 127 829 17220 17222
subst 16947 3598 16945 17215 17223
* 5 11184
= 1 16946
* 2107 1075
* 1089 1
* 17 798
= 17228 17229
spec 3711 142 3712
spec 17230 1075 17231
= 16946 4033
spec 11585 5 11586
refl 16944
law 17235
subst 17233 829 2107 17234 17236
subst 16947 17227 17225 17232 17237
subst 17226 16944 17225 17238 17236
* 5 11573
* 17 17189
= 17241 70
= 3858 4033
spec 66 1075 1907
spec 17243 142 17244
refl 17240
law 17246
subst 17242 11573 11184 17245 17247
* 17 3858
= 16939 17249
spec 3711 1075 3712
spec 17250 142 17251
subst 16943 17240 17225 17248 17252
subst 16943 17225 16944 17239 17253
subst 16943 16944 16945 17224 17254
subst 16941 142 208 1907 17255
mp 16923 16938 17256
mp 16920 1907 17257
intro 17258
gen 17259
mp 16906 16919 17260
intro 17261
dne 17262
mp 16597 16903 17263
= 2883 247
imp 17265 16604
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
= 2927 247
= 2883 249
imp 17275 89
imp 17274 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
* 3716 3716
= 2883 17285
imp 17286 16604
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
spec 17282 796 1907
* 796 796
= 2557 17293
imp 17294 16580
imp 17295 89
spec 17289 1 1907
= 3580 1
* 795 3690
* 1075 3692
= 17300 1
* 795 247
* 795 17302
* 1075 246
* 1075 17304
= 17305 1
* 5 2058
* 5 17307
= 1 17285
= 17285 1
* 3702 3702
* 3704 3704
= 17312 1
* 795 3702
* 5 17314
* 1075 3704
* 17 17316
= 17317 70
= 17316 1
* 3702 795
spec 3707 795 3713
* 796 795
* 3716 1075
= 17323 3695
refl 17322
law 17325
subst 17324 796 3702 3719 17326
= 1 17323
spec 3726 795 3733
subst 17328 17322 17314 17329 17326
subst 17319 17322 17320 17327 17330
subst 17319 17320 17307 17321 17331
refl 17315
law 17333
subst 17318 17314 17307 17332 17334
spec 3707 3702 3713
subst 17313 17315 17308 17335 17336
* 3702 796
* 3704 3716
= 17339 3705
refl 17338
law 17341
subst 17340 796 3702 3719 17342
* 1 3716
= 17285 17344
refl 17293
law 17346
subst 17345 796 3702 3719 17347
subst 17310 17338 17311 17343 17348
subst 17310 17311 17308 17337 17349
subst 17309 17293 17308 17350 17347
* 5 3702
* 795 17352
* 17 3704
* 1075 17354
= 17355 1
* 796 3702
* 3716 3704
* 1 3704
= 17358 17359
refl 17357
law 17361
subst 17360 796 3702 3719 17362
= 1 17358
spec 3726 3702 3733
subst 17364 17357 17353 17365 17362
subst 17356 17357 17311 17363 17366
subst 17356 17311 17315 17336 17367
subst 17356 17315 17308 17335 17368
= 17305 1371
= 17304 1
* 5 796
* 17 3716
= 17373 70
refl 17372
law 17375
subst 17374 796 3702 3719 17376
* 3702 5
spec 3707 5 3713
* 796 5
* 3716 17
= 17381 1775
refl 17380
law 17383
subst 17382 796 3702 3719 17384
= 1 17381
spec 3726 5 3733
subst 17386 17380 17302 17387 17384
subst 17371 17380 17378 17385 17388
subst 17371 17378 17372 17379 17389
subst 17371 17372 17352 17377 17390
refl 17303
law 17392
subst 17370 17302 17352 17391 17393
subst 17306 17353 17308 17369 17394
subst 17306 17308 17293 17351 17395
* 1075 1371
= 17397 17305
subst 702 17 247 1907 10667
subst 17398 247 17 17399 17393
subst 17301 17303 17293 17396 17400
= 1371 17300
= 1 3692
refl 3690
law 17404
subst 17403 3690 142 1907 17405
subst 2608 142 3690 17406 3922
refl 17299
law 17408
subst 17402 3690 142 17407 17409
subst 17298 17299 17293 17401 17410
subst 11037 3578 17293 17411 17170
mp 17294 1907 17412
mp 16579 17413 1907
intro 17414
mp 17296 17297 17415
intro 17416
mp 17291 17292 17417
intro 17418
intro 17419
mp 16579 1907 1907
intro 17421
intro 17422
mp 16590 1907 17423
intro 17424
dne 17425
mp 16579 17420 17426
intro 17427
mp 16589 1907 1907
intro 17429
intro 17430
mp 16590 1907 17431
intro 17432
dne 17433
mp 16589 17428 17434
intro 17435
mp 16591 17436 1907
mp 17284 1907 17437
intro 17438
gen 17439
mp 16593 1907 17440
intro 17441
dne 17442
mp 17273 1907 17443
intro 17444
gen 17445
mp 16596 17264 17446
intro 17447
dne 17448
mp 16588 1907 17449
intro 17450
gen 17451
mp 403 1907 17452
intro 17453
dne 17454
intro 17455
= 400 1089
imp 17457 89
all 17458
imp 17459 89
imp 404 89
spec 5367 17 5368
imp 337 702
imp 746 17463
all 17464
imp 17465 89
imp 16661 17466
mp 16661 1907 1907
intro 17468
intro 17469
mp 17467 1907 17470
intro 17471
dne 17472
mp 16661 17462 17473
subst 702 17 51 1907 10667
mp 1574 17474 17475
intro 17476
= 400 1075
imp 17478 89
all 17479
imp 17480 89
spec 2517 17 1907
mp 17481 17482 1907
mp 1070 17483 1907
mp 2831 17477 17484
intro 17485
imp 17460 1070
imp 1070 17460
imp 17488 89
imp 17487 17489
= 59 3598
imp 17491 89
all 17492
imp 17493 89
imp 17494 1079
imp 1079 17494
imp 17496 89
imp 17495 17497
imp 17498 89
imp 1153 17499
spec 5522 142 5523
spec 17500 17 17501
mp 16677 1907 1907
intro 17503
intro 17504
mp 16679 1907 17505
intro 17506
dne 17507
spec 16676 1 17508
mp 746 17509 1907
mp 337 17510 1907
subst 746 1 127 17511 1907
mp 856 1907 17512
intro 17513
dne 17514
intro 17515
intro 17516
gen 17517
mp 1184 17502 17518
mp 17487 1907 1907
intro 17520
intro 17521
mp 17490 17519 17522
intro 17523
dne 17524
mp 17460 17525 1907
mp 1070 17486 17526
intro 17527
dne 17528
mp 404 1907 17529
intro 17530
mp 404 1907 1907
intro 17532
mp 17461 17531 17533
intro 17534
dne 17535
intro 17536
* 17 249
= 17538 2107
spec 17458 249 1907
= 1 1089
= 127 208
imp 17542 89
all 17543
spec 213 17 1907
spec 3437 17 3438
spec 16910 17 16911
mp 4980 17547 4985
spec 16819 17 16824
mp 1292 17549 16826
mp 16661 17550 17473
mp 707 17548 17551
mp 707 17546 17552
subst 702 17 0 1907 10667
mp 1649 17553 17554
intro 17555
mp 258 17545 17556
* 127 247
= 1089 17558
* 1089 208
* 17558 208
= 17560 17561
* 3598 208
* 16949 208
= 17563 17564
= 3598 16949
imp 17565 17566
= 17025 236
= 3643 5
imp 17568 17569
all 17570
spec 244 1089 1907
spec 17571 17558 17572
spec 17567 1 17573
* 3598 1
* 16949 1
= 17575 17576
* 3598 142
= 17578 1
* 898 795
* 17558 127
* 950 1075
= 17582 1
* 2294 1075
= 17584 1
* 163 163
* 161 161
= 17587 1
* 5 1407
* 5 17589
* 16949 142
= 1 17591
= 17591 1
* 5 2110
* 17594 127
* 16952 142
= 17596 1
* 2110 127
* 5 17598
* 1094 142
* 17 17600
= 17601 70
* 17 831
= 6373 17603
spec 3711 127 3712
spec 17604 127 17605
refl 17599
law 17607
subst 17602 17598 17589 17606 17608
* 16952 1
* 17 6373
= 17610 17611
spec 3711 2110 3712
spec 17612 127 17613
subst 17597 17599 17590 17609 17614
= 17591 6591
= 16949 1
* 5 163
= 16963 70
refl 17618
law 17620
subst 17619 163 2110 6594 17621
* 2110 5
spec 17604 5 17605
* 163 5
= 16975 1775
refl 17625
law 17627
subst 17626 163 2110 6594 17628
= 1 16975
* 161 1
* 142 70
= 17631 17632
spec 16887 5 16888
spec 17633 5 17634
subst 17630 17625 17558 17635 17628
subst 17617 17625 17623 17629 17636
subst 17617 17623 17618 17624 17637
subst 17617 17618 17594 17622 17638
refl 17581
law 17640
subst 17616 17558 17594 17639 17641
subst 17593 17595 17590 17615 17642
subst 17592 17581 17590 17643 17641
* 1094 1094
= 17645 1
* 127 2110
* 5 17647
* 142 1094
* 17 17649
= 17650 70
= 17649 1
* 163 127
* 161 142
= 17654 6591
refl 17653
law 17656
subst 17655 163 2110 6594 17657
= 1 17654
spec 17633 127 17634
subst 17659 17653 17647 17660 17657
subst 17652 17653 17598 17658 17661
subst 17652 17598 17589 17606 17662
refl 17648
law 17664
subst 17651 17647 17589 17663 17665
spec 17604 2110 17605
subst 17646 17648 17590 17666 17667
* 2110 163
* 1094 161
= 17670 6373
refl 17669
law 17672
subst 17671 163 2110 6594 17673
* 1 161
= 17587 17675
refl 17586
law 17677
subst 17676 163 2110 6594 17678
subst 17588 17669 2115 17674 17679
subst 17588 2115 17590 17668 17680
subst 17588 17590 17581 17644 17681
= 249 17587
= 1 161
refl 163
law 17685
subst 17684 163 142 1907 17686
subst 2608 142 163 17687 3922
subst 17683 163 142 17688 17678
subst 5172 17586 17581 17682 17689
subst 17585 1406 17581 17690 1907
= 3695 17584
refl 3580
law 17693
subst 17692 1075 898 16722 17694
subst 17583 3580 17581 17691 17695
* 17 6376
= 1 17582
* 1099 795
* 127 831
= 6457 17700
spec 16956 127 16957
spec 17701 795 17702
= 17582 3695
spec 6592 17 6593
refl 17580
law 17706
subst 17704 898 1099 17705 17707
subst 17583 17699 17697 17703 17708
subst 17698 17580 17697 17709 17707
* 17 1501
* 127 11573
= 17712 400
refl 17711
law 17714
subst 17713 1501 6376 11579 17715
* 127 1371
= 17575 17717
spec 16956 795 16957
spec 17718 127 17719
subst 17579 17711 17697 17716 17720
subst 17579 17697 17580 17710 17721
subst 17579 17580 17581 17696 17722
subst 17577 127 208 1907 17723
mp 17562 17574 17724
mp 17559 1907 17725
intro 17726
gen 17727
mp 17544 17557 17728
intro 17729
dne 17730
refl 2107
law 17732
subst 17541 2107 17538 17731 17733
mp 17539 17540 17734
intro 17735
mp 17460 17537 17736
mp 404 17456 17737
mp 16578 1907 17738
intro 17739
gen 17740
mp 5461 1907 17741
intro 17742
dne 17743
intro 17744
imp 5462 89
imp 5448 5462
imp 5462 5448
imp 17748 89
imp 17747 17749
all 5601
spec 5396 5 5411
mp 17465 1907 1907
intro 17753
intro 17754
mp 17467 1907 17755
intro 17756
dne 17757
spec 17464 1 17758
mp 573 17759 1907
mp 337 17760 1907
subst 869 1 17 17761 1907
mp 1074 1907 17762
intro 17763
dne 17764
intro 17765
intro 17766
gen 17767
mp 17751 17752 17768
mp 17747 1907 1907
intro 17770
intro 17771
mp 17750 17769 17772
intro 17773
dne 17774
mp 5448 17775 1907
mp 5462 1907 17776
intro 17777
mp 5462 1907 1907
intro 17779
mp 17746 17778 17780
intro 17781
dne 17782
intro 17783
= 400 1369
imp 17785 89
all 17786
imp 17787 89
imp 17481 17788
= 831 17
imp 17790 89
all 17791
imp 17792 89
= 831 69
imp 17794 89
all 17795
imp 17796 89
imp 17793 17797
all 17798
spec 642 5 1907
spec 17799 142 17800
spec 17789 127 17801
mp 5624 17802 1907
subst 408 950 246 1907 17803
mp 5448 17784 17804
mp 5462 17745 17805
mp 4207 1907 17806
intro 17807
gen 17808
mp 745 1907 17809
intro 17810
dne 17811
intro 17812
mp 746 1907 1907
intro 17814
intro 17815
mp 16562 1907 17816
intro 17817
dne 17818
mp 746 17813 17819
intro 17820
mp 344 1907 1907
intro 17822
intro 17823
mp 16562 1907 17824
intro 17825
dne 17826
mp 344 17821 17827
intro 17828
mp 16563 17829 1907
mp 16568 1907 17830
intro 17831
gen 17832
mp 16565 16567 17833
intro 17834
dne 17835
mp 1630 1907 17836
intro 17837
= 127 419
imp 17839 6103
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
spec 1628 51 1907
= 17 419
= 5 249
imp 17847 89
imp 17846 17848
imp 17849 89
spec 17842 1 1907
= 1 419
refl 419
law 17853
subst 17852 419 51 9894 17854
subst 5248 51 419 17855 1907
mp 17846 1907 17856
= 17 1775
= 1 4419
refl 3800
law 17860
subst 17859 3800 5 5855 17861
subst 17858 51 17 17475 17862
subst 966 69 249 1907 17863
mp 17847 17857 17864
intro 17865
mp 17850 17851 17866
intro 17867
mp 17844 17845 17868
intro 17869
mp 1630 1907 17870
intro 17871
mp 16560 17838 17872
intro 17873
dne 17874
mp 1630 1907 17875
intro 17876
= 127 314
imp 17878 6103
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
spec 1628 0 1907
= 17 314
= 5 419
imp 17886 89
imp 17885 17887
imp 17888 89
spec 17881 51 1907
= 1 314
subst 17891 314 0 4712 4718
subst 5248 0 314 17892 1907
mp 17885 1907 17893
= 70 17
imp 17895 89
all 17896
imp 17897 89
spec 1183 5 1907
spec 102 5 1907
subst 408 0 17 17554 17900
mp 5462 17899 17901
spec 92 5 1907
mp 17898 17902 17903
subst 966 51 419 17855 17904
mp 17886 17894 17905
intro 17906
mp 17889 17890 17907
intro 17908
mp 17883 17884 17909
intro 17910
mp 1630 1907 17911
intro 17912
mp 258 17877 17913
intro 17914
dne 17915
intro 17916
intro 17917
gen 17918
gen 17919
intro 17920
imp 897 1634
spec 17922 1 1907
mp 687 17923 2391
intro 17924
gen 17925
mp 16545 17921 17926
intro 17927
gen 17928
intro 17929
gen 17930
mp 16555 16559 17931
mp 16546 16552 17932
mp 1635 16543 17933
intro 17934
= 798 5
imp 17936 89
all 17937
imp 17938 89
imp 17939 368
imp 5624 17940
spec 412 1 1907
spec 411 127 17942
spec 17941 17 17943
mp 746 17944 1907
mp 856 17945 1907
mp 573 5380 17946
mp 335 17947 1907
intro 17948
intro 17949
gen 17950
intro 17951
intro 17952
gen 17953
gen 17954
gen 17955
mp 1618 17935 17956
intro 17957
+ 502 17
+ 17959 1
= 17960 150
imp 17961 89
all 17962
imp 17963 89
= 1601 17959
imp 17965 89
all 17966
imp 17967 89
s 1389
+ 17969 1
+ 926 127
= 17970 17971
imp 17972 89
all 17973
imp 17974 89
+ 17971 1
= 17976 5
imp 17977 89
all 17978
imp 17979 89
= 17970 5
imp 17981 89
all 17982
imp 17983 89
imp 17980 17984
imp 17975 17985
s 12104
+ 17987 1
= 17988 17
imp 17989 89
all 17990
imp 17991 89
= 17988 5
imp 17993 89
all 17994
imp 17995 89
imp 123 17996
imp 17992 17997
all 17998
+ 462 5
s 150
spec 140 18001 1907
spec 17999 18000 18002
spec 17986 25 18003
= 18001 18000
= 1600 1
imp 18006 17984
spec 125 18001 1907
spec 18007 18000 18008
= 1 17959
s 143
= 503 18011
spec 11 127 1907
spec 18012 5 18013
refl 18000
law 18015
subst 18010 18000 18001 18014 18016
mp 18005 18009 18017
mp 17968 18004 18018
= 4342 142
imp 18020 89
all 18021
imp 18022 89
= 17976 6607
imp 18024 89
all 18025
imp 18026 89
imp 136 18027
imp 18023 18028
= 4360 795
imp 18030 89
all 18031
imp 18032 89
+ 4359 17
+ 18034 1
= 18035 8921
imp 18036 89
all 18037
imp 18038 89
imp 123 18039
imp 18033 18040
all 18041
s 2294
+ 18043 1
= 18044 127
imp 18045 89
all 18046
imp 18047 89
+ 18043 17
+ 18049 1
= 18050 150
imp 18051 89
all 18052
imp 18053 89
imp 123 18054
imp 18048 18055
all 18056
all 18057
spec 159 462 1907
spec 18058 17 18059
spec 18042 5 18060
spec 18029 1 18061
mp 507 18062 1907
mp 123 18063 1907
mp 17964 18019 18064
intro 18065
intro 18066
gen 18067
gen 18068
gen 18069
gen 18070
mp 1611 17958 18071
intro 18072
spec 2404 1 1907
* 247 1
= 18075 1406
imp 18076 89
all 18077
imp 18078 89
spec 1169 1 1907
spec 1168 127 18080
= 18075 1408
imp 18082 89
all 18083
imp 18084 89
= 18075 1407
imp 18086 89
all 18087
imp 18088 89
= 1163 5
imp 18090 89
all 18091
imp 18092 89
= 1163 5611
imp 18094 89
all 18095
imp 18096 89
= 1163 2058
imp 18098 89
all 18099
imp 18100 89
imp 18097 18101
imp 18093 18102
= 16940 5
imp 18104 89
all 18105
imp 18106 89
= 16940 18
imp 18108 89
all 18109
imp 18110 89
= 16940 17
imp 18112 89
all 18113
imp 18114 89
imp 18111 18115
imp 18107 18116
all 18117
spec 781 249 1907
spec 18118 1407 18119
spec 18103 246 18120
spec 1177 1 1907
spec 1176 17 18122
mp 573 18123 1907
mp 18089 18121 18124
= 1 1408
refl 1559
law 18127
subst 18126 1559 247 1907 18128
spec 1176 5 18122
mp 335 18130 1907
subst 18093 247 1559 18129 18131
mp 18085 18125 18132
mp 18079 18081 18133
mp 746 18074 18134
mp 573 18135 1907
intro 18136
intro 18137
gen 18138
intro 18139
intro 18140
gen 18141
gen 18142
gen 18143
mp 1599 18073 18144
intro 18145
+ 17 1530
+ 51 1293
= 18147 18148
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
+ 127 1530
= 18156 1532
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
imp 1214 119
imp 1418 18164
imp 18163 18165
all 18166
spec 1284 326 1907
spec 18167 1 18168
spec 18166 51 18169
= 1531 18148
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
+ 1407 1293
= 18147 18178
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
+ 1406 1293
= 18156 18186
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
+ 1406 1530
= 18194 1532
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
all 18199
imp 18200 89
imp 18201 18163
imp 18193 18202
+ 142 1530
+ 127 1293
= 18204 18205
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
= 18204 1532
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18163 18219
imp 18212 18220
all 18221
all 18222
spec 827 326 1907
spec 18223 1 18224
spec 18222 247 18225
spec 18203 51 18226
= 18147 18186
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 18201 18234
= 18147 18205
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18163 18242
all 18243
spec 851 326 1907
spec 18244 247 18245
spec 18235 1 18246
imp 4972 18201
spec 1541 5 1907
spec 18248 1 18249
mp 1529 18250 1907
mp 1539 18247 18251
mp 18185 18227 18252
+ 4307 1530
= 18254 1532
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
+ 0 51
spec 3 51 1907
= 18194 18148
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
+ 2058 1530
+ 0 1293
= 18271 18272
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
all 18277
imp 18278 89
+ 2553 1530
= 18280 18272
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
= 18271 1532
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
+ 4636 1293
= 18254 18295
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
imp 18294 18302
imp 18287 18303
+ 2789 1530
= 18305 18272
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
+ 2789 127
+ 18313 1530
= 18314 18295
imp 18315 89
all 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
imp 18163 18321
imp 18312 18322
all 18323
+ 2841 1530
+ 142 1293
= 18325 18326
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
+ 2841 127
+ 18334 1530
+ 148 1293
= 18335 18336
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
all 18341
imp 18342 89
imp 18163 18343
imp 18333 18344
all 18345
all 18346
+ 795 1530
= 18348 18326
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
all 18353
imp 18354 89
+ 1389 1530
= 18356 18336
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 18163 18363
imp 18355 18364
all 18365
all 18366
all 18367
spec 1404 326 1907
spec 18368 1407 18369
spec 18347 0 18370
spec 18324 246 18371
spec 18304 51 18372
= 18280 1532
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 2604 18380
spec 1541 127 1907
spec 18381 0 18382
mp 1573 18383 1907
mp 18279 18373 18384
imp 1443 18294
spec 1541 17 1907
spec 18386 51 18387
mp 1586 18388 1907
mp 18270 18385 18389
subst 18261 18262 51 18263 18390
subst 18155 1559 247 1907 18391
mp 18177 18253 18392
mp 18155 18170 18393
mp 1526 1907 1907
intro 18395
intro 18396
mp 1528 1907 18397
intro 18398
dne 18399
mp 1292 18400 5332
mp 1214 1907 1907
intro 18402
intro 18403
mp 1524 18401 18404
intro 18405
dne 18406
mp 1214 18394 18407
+ 326 0
= 18409 326
spec 591 0 1907
= 18409 1
= 18409 5282
refl 18409
law 18414
subst 18413 326 3444 3524 18415
subst 18412 3494 3444 3498 18416
subst 18412 3444 326 5330 18417
mp 18410 18411 18418
intro 18419
mp 593 18408 18420
intro 18421
intro 18422
intro 18423
intro 18424
gen 18425
gen 18426
gen 18427
gen 18428
mp 1594 18146 18429
intro 18430
imp 1286 4313
= 1432 1407
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 1214 18437
imp 18438 89
imp 1292 18439
imp 18440 89
imp 18432 18441
imp 18442 89
imp 18443 89
all 18444
imp 259 2751
= 726 1406
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 387 18451
imp 18452 89
imp 294 18453
imp 18454 89
imp 18446 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
spec 741 247 1907
spec 18460 326 18461
= 5 246
imp 1286 18463
= 1419 1407
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 1418 18469
imp 18470 89
imp 1292 18471
imp 18472 89
imp 18464 18473
imp 18474 89
spec 18166 5 18169
= 18194 18205
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
all 18481
imp 18482 89
+ 2058 1293
= 18156 18484
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 18294 18163
imp 18491 18492
spec 18222 246 18225
spec 18493 5 18494
= 18147 18484
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 2763 18502
imp 259 2815
= 726 2058
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
imp 387 18509
imp 18510 89
imp 294 18511
imp 18512 89
imp 18504 18513
imp 18514 89
+ 2553 400
= 783 18516
imp 18517 89
all 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18515 18523
all 18524
spec 1001 246 1907
spec 18525 326 18526
spec 18503 1 18527
mp 18443 18528 1907
mp 18234 18495 18529
spec 18386 5 18387
mp 5026 18531 1907
mp 18483 18530 18532
mp 18242 18476 18533
mp 18440 1907 1907
intro 18535
intro 18536
mp 18442 1907 18537
intro 18538
dne 18539
mp 1292 18540 5332
mp 18438 18541 18404
intro 18542
dne 18543
mp 1214 18534 18544
mp 5023 1907 1907
intro 18546
intro 18547
mp 5025 1907 18548
intro 18549
dne 18550
mp 1292 18551 5332
mp 1418 1907 1907
intro 18553
intro 18554
mp 5021 18552 18555
intro 18556
dne 18557
mp 1418 18545 18558
subst 2763 1 5 18559 1907
mp 18475 1907 18560
intro 18561
gen 18562
mp 18445 18462 18563
intro 18564
dne 18565
intro 18566
gen 18567
gen 18568
mp 1558 18431 18569
intro 18570
= 419 1
subst 18572 51 1 5377 9894
+ 246 1293
= 18194 18574
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
+ 898 1293
= 18194 18582
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18219 18589
imp 18212 18590
+ 1501 1530
+ 161 1293
= 18592 18593
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 18163 18600
imp 18355 18601
all 18602
+ 1075 1530
= 18604 18326
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
+ 3692 1530
= 18612 18593
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18163 18619
imp 18611 18620
all 18621
all 18622
all 18603
all 18624
spec 1516 326 1907
spec 18625 5 18626
spec 18623 1 18627
spec 18603 5 18628
spec 18591 1 18629
spec 18244 1 18245
spec 18243 5 18631
= 18147 18326
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 4972 18639
imp 259 702
= 726 142
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
imp 387 18646
imp 18647 89
imp 294 18648
imp 18649 89
imp 18641 18650
imp 18651 89
+ 795 400
= 783 18653
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 18652 18660
all 18661
spec 1001 5 1907
spec 18662 326 18663
spec 18640 1 18664
mp 1529 18665 1907
mp 18242 18632 18666
mp 18163 18630 18667
mp 18163 18668 18667
subst 18581 1 51 1907 18669
subst 18201 419 1 18573 18670
intro 18671
spec 1216 1 1907
mp 1214 18673 18407
mp 207 18674 1907
mp 336 18672 18675
mp 1539 1907 18676
intro 18677
= 314 1
subst 18679 0 1 4716 4712
subst 18581 1 0 1907 18669
subst 18201 314 1 18680 18681
mp 1539 1907 18682
intro 18683
mp 207 18678 18684
intro 18685
dne 18686
intro 18687
gen 18688
gen 18689
mp 1542 18571 18690
intro 18691
+ 950 1369
= 18693 1503
imp 18694 89
all 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
+ 950 1371
= 1502 18701
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
+ 11573 3727
+ 3578 3858
= 18709 18710
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
all 18715
imp 18716 89
+ 3578 3727
+ 17 3858
= 18718 18719
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
= 18709 18719
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18726 18733
imp 18717 18734
+ 17189 3976
+ 127 3977
= 18736 18737
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
+ 127 3976
+ 17 3977
= 18745 18746
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
= 18736 18746
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 18753 18760
imp 18744 18761
all 18762
+ 142 4663
* 2883 1
+ 127 18765
= 18764 18766
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
all 18771
imp 18772 89
+ 127 4663
+ 17 18765
= 18774 18775
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
= 18764 18775
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18782 18789
imp 18773 18790
all 18791
all 18792
spec 827 142 1907
spec 18793 163 18794
spec 18763 69 18795
spec 18735 70 18796
+ 1075 3727
+ 795 3858
= 18798 18799
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
+ 3716 3727
+ 3690 3858
= 18807 18808
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18806 18815
+ 2294 3976
= 18817 18737
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
* 2294 17
+ 18825 3976
+ 898 3977
= 18826 18827
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18824 18834
all 18835
+ 161 4663
+ 898 18765
= 18837 18838
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18773 18845
all 18846
all 18847
spec 1485 142 1907
spec 18848 127 18849
spec 18836 17 18850
spec 18816 5 18851
mp 1379 18852 1907
mp 18708 18797 18853
+ 142 3727
+ 127 3858
= 18855 18856
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
+ 1094 3727
+ 1099 3858
= 18864 18865
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18863 18872
+ 795 3976
= 18874 18737
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
+ 1089 3976
+ 1099 3977
= 18882 18883
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18881 18890
all 18891
+ 1094 4663
+ 1099 18765
= 18893 18894
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
imp 18773 18901
all 18902
all 18903
spec 1499 142 1907
spec 18904 5 18905
spec 18892 1 18906
spec 18873 17 18907
mp 1388 18908 1907
mp 18700 18854 18909
intro 18910
intro 18911
gen 18912
gen 18913
gen 18914
gen 18915
gen 18916
mp 1517 18692 18917
intro 18918
+ 6376 1369
+ 6297 1371
= 18920 18921
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
+ 11184 3727
+ 11183 3858
= 18929 18930
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
+ 6376 3553
= 18938 18921
imp 18939 89
all 18940
imp 18941 89
spec 18935 69 1907
+ 1094 3393
* 795 70
+ 1099 18945
= 18944 18946
spec 18940 70 1907
= 18938 1
* 17 797
+ 795 3716
* 127 18951
= 18952 1
* 17 799
+ 142 1369
* 127 18955
= 18956 1
* 1 1089
+ 18958 1099
* 1075 163
+ 6297 18960
= 1 18961
= 18961 1
+ 1099 18958
+ 1 6297
= 6735 18965
spec 15 1099 1907
spec 18966 18958 18967
= 18961 6735
= 18960 1
* 795 1775
* 1075 2110
= 18972 1
* 1 3690
* 5 3692
= 18975 59
refl 18974
law 18977
subst 18976 3690 1089 3698 18978
* 10855 17
* 16600 1
* 5 1371
= 18981 18982
spec 85 795 15777
spec 18983 17 18984
* 798 17
* 1369 127
= 18987 1772
spec 3696 1 3697
refl 18986
law 18990
subst 18988 798 10855 18989 18991
= 1 18987
spec 3731 1 3732
spec 16987 17 18994
subst 18993 18986 18971 18995 18991
subst 18973 18986 18980 18992 18996
subst 18973 18980 18974 18985 18997
subst 18973 18974 18958 18979 18998
= 18960 1371
spec 3740 1 3741
refl 18945
law 19002
subst 19000 70 1775 19001 19003
subst 18970 18971 18958 18999 19004
refl 18946
law 19006
subst 18969 18945 18958 19005 19007
subst 18963 18964 18959 18968 19008
subst 18962 18946 18959 19009 19007
+ 10855 127
* 17 19011
+ 16600 142
* 127 19013
= 19014 1
* 17 10855
+ 19016 1099
* 127 16600
+ 19018 6297
= 19019 18965
= 19018 1
* 1775 795
* 2110 1
* 5 400
= 19023 19024
spec 85 17 15777
spec 19025 795 19026
* 70 795
* 163 1075
= 19029 3695
refl 19028
law 19031
subst 19030 70 1775 19001 19032
= 1 19029
spec 16956 1 16957
spec 3710 795 19035
subst 19034 19028 19016 19036 19032
subst 19021 19028 19022 19033 19037
subst 19021 19022 18958 19027 19038
refl 19017
law 19040
subst 19020 19016 18958 19039 19041
+ 16600 1
* 127 19043
+ 19018 400
= 19044 19045
* 142 8
+ 829 831
= 19047 19048
all 19049
spec 74 17 1907
spec 19050 10855 19051
spec 19046 127 19052
subst 19015 19017 18959 19042 19053
= 18956 400
= 18955 1
+ 127 10855
spec 6654 10855 6655
= 18955 143
refl 799
law 19060
subst 19059 798 10855 18989 19061
subst 19056 19057 19011 19058 19062
refl 18954
law 19064
subst 19055 799 19011 19063 19065
subst 18957 19012 18959 19054 19066
subst 18957 18959 18946 19010 19067
= 18952 400
refl 18950
law 19070
subst 19069 797 799 1907 19071
subst 18953 18954 18946 19068 19072
+ 3590 1094
= 1 18952
+ 3702 142
* 17 19076
+ 3704 795
* 127 19078
= 19079 1
* 17 3702
+ 19081 1094
* 127 3704
+ 19083 6376
+ 1 6376
= 19084 19085
= 19083 1
* 3686 795
* 17 400
= 6452 19089
spec 3711 17 3712
spec 19090 795 19091
* 69 795
* 898 1075
= 19094 3695
refl 19093
law 19096
subst 19095 69 3686 3742 19097
= 1 19094
* 127 70
= 1053 19100
spec 16956 5 16957
spec 19101 795 19102
subst 19099 19093 19081 19103 19097
subst 19087 19093 19088 19098 19104
subst 19087 19088 3590 19092 19105
refl 19082
law 19107
subst 19086 19081 3590 19106 19108
+ 3704 1
* 127 19110
+ 19083 400
= 19111 19112
spec 19050 3702 19051
spec 19113 142 19114
subst 19080 19082 19074 19109 19115
= 18951 1
+ 142 3702
spec 15927 3702 15928
= 18951 4380
refl 797
law 19121
subst 19120 796 3702 3719 19122
subst 19117 19118 19076 19119 19123
subst 19069 797 19076 19124 19071
subst 18953 19077 19074 19116 19125
subst 19075 18950 19074 19126 19071
+ 1094 3590
= 6791 19085
spec 15 1094 1907
spec 19129 3590 19130
= 18938 6791
refl 18944
law 19133
subst 19132 3393 3590 3746 19134
subst 18949 19128 19074 19131 19135
subst 18949 19074 18950 19127 19136
subst 18949 18950 18946 19073 19137
mp 18947 18948 19138
intro 19139
mp 18942 18943 19140
intro 19141
mp 18937 1907 19142
intro 19143
gen 19144
mp 802 1907 19145
intro 19146
dne 19147
mp 18928 1907 19148
intro 19149
gen 19150
mp 805 1907 19151
intro 19152
dne 19153
intro 19154
gen 19155
gen 19156
gen 19157
gen 19158
mp 1500 18919 19159
intro 19160
+ 1501 3553
= 19162 18701
imp 19163 89
all 19164
imp 19165 89
spec 18715 69 1907
+ 161 3393
+ 898 18945
= 19168 19169
spec 19164 70 1907
= 19162 1
* 797 17
* 18951 127
= 19174 1
* 799 17
* 18955 127
= 19177 1
+ 950 18960
= 1 19179
= 19179 1
+ 1 18960
= 19179 19182
refl 19169
law 19184
subst 19183 898 1099 17705 19185
subst 19181 18946 18964 19008 19186
subst 19181 18964 18959 18968 19187
subst 19180 19169 18959 19188 19185
* 19011 17
* 19013 127
= 19191 1
+ 18980 898
* 16600 127
+ 19194 950
= 19195 1
+ 18958 898
* 5 3598
+ 19198 950
+ 19198 1
= 19199 19200
refl 19197
law 19202
subst 19201 898 1099 17705 19203
+ 1 950
= 19195 19205
= 19194 1
subst 19207 18974 18958 18979 18985
refl 19193
law 19209
subst 19206 18980 18958 19208 19210
subst 19196 19197 18959 19204 19211
* 19013 1
+ 18981 831
= 19213 19214
+ 16924 5
* 19216 1
+ 16939 59
= 19217 19218
all 19219
spec 80 10855 1907
spec 19220 127 19221
spec 19215 17 19222
subst 19192 19193 18959 19212 19223
= 19177 1772
refl 19176
law 19226
subst 19225 799 19011 19063 19227
subst 19178 19190 18959 19224 19228
subst 19178 18959 19169 19189 19229
= 19174 1772
refl 19173
law 19232
subst 19231 797 799 1907 19233
subst 19175 19176 19169 19230 19234
= 1 19174
* 19076 17
* 19078 127
= 19238 1
+ 3703 161
* 3704 127
+ 19241 1501
= 19242 1
+ 3590 161
+ 3599 1501
= 19245 3611
refl 19244
law 19247
subst 19246 161 1094 16966 19248
+ 1 1501
= 19242 19250
= 19241 1
subst 19252 3691 3590 3701 3714
refl 19240
law 19254
subst 19251 3703 3590 19253 19255
subst 19243 19244 19074 19249 19256
* 19078 1
+ 3705 798
= 19258 19259
* 127 2294
+ 19261 5
* 19262 1
* 19261 1
+ 19264 59
= 19263 19265
all 19266
spec 80 3702 1907
spec 19267 142 19268
spec 19260 17 19269
subst 19239 19240 19074 19257 19270
subst 19231 797 19076 19124 19233
subst 19175 19237 19074 19271 19272
subst 19236 19173 19074 19273 19233
+ 1 3553
= 19162 19275
refl 19168
law 19277
subst 19276 161 1094 16966 19278
subst 19172 18944 19128 19135 19279
subst 19172 19128 19074 19131 19280
subst 19172 19074 19173 19274 19281
subst 19172 19173 19169 19235 19282
mp 19170 19171 19283
intro 19284
mp 19166 19167 19285
intro 19286
mp 18717 1907 19287
intro 19288
gen 19289
mp 802 1907 19290
intro 19291
dne 19292
mp 18708 1907 19293
intro 19294
gen 19295
mp 805 1907 19296
intro 19297
dne 19298
intro 19299
gen 19300
gen 19301
gen 19302
gen 19303
mp 1486 19161 19304
intro 19305
imp 1466 89
imp 1462 19307
imp 344 19308
all 19309
imp 3004 557
imp 344 19311
all 19312
imp 3004 615
all 19314
imp 19313 19315
spec 619 247 1907
spec 19316 249 19317
mp 1466 5539 1907
mp 335 1907 19319
intro 19320
mp 557 19321 5575
intro 19322
dne 19323
mp 335 5384 19324
intro 19325
mp 1462 5439 1907
mp 573 1907 19327
intro 19328
mp 574 19329 5485
intro 19330
dne 19331
mp 573 19326 19332
intro 19333
intro 19334
intro 19335
gen 19336
mp 19310 19318 19337
intro 19338
gen 19339
gen 19340
mp 1472 19306 19341
intro 19342
imp 260 486
+ 1406 1308
= 19345 1345
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
all 19350
imp 19351 89
spec 1353 17 1907
+ 17 1308
= 19354 1345
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
all 19359
imp 19360 89
+ 6021 1308
+ 17 1310
= 19362 19363
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
+ 2058 1308
= 19371 1311
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
+ 2553 1308
= 19379 1311
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
+ 2789 1308
= 19387 1311
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
= 19379 19363
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
+ 51 17
+ 19402 1310
= 19362 19403
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
imp 19401 19410
imp 19394 19411
+ 2841 1308
= 19413 1311
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
+ 127 1308
= 19421 19363
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
+ 18334 1308
= 19429 19403
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 19428 19436
imp 19420 19437
all 19438
+ 2884 1308
+ 142 1310
= 19440 19441
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
+ 2884 127
+ 19449 1308
+ 148 1310
= 19450 19451
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19428 19458
imp 19448 19459
all 19460
all 19461
+ 795 1308
= 19463 19441
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
+ 1389 1308
= 19471 19451
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 19428 19478
imp 19470 19479
all 19480
all 19481
all 19482
spec 1404 1307 1907
spec 19483 1406 19484
spec 19462 51 19485
spec 19439 1407 19486
spec 19412 51 19487
spec 1319 142 1907
mp 2508 19489 1907
mp 19386 19488 19490
spec 1319 127 1907
mp 2658 19492 1907
mp 19378 19491 19493
subst 19370 3444 326 5330 19494
subst 19361 1408 246 1907 19495
mp 19352 19353 19496
intro 19497
mp 2658 19498 2722
intro 19499
mp 2508 19500 2621
intro 19501
dne 19502
intro 19503
mp 336 19504 4304
mp 1449 1907 19505
intro 19506
mp 206 2632 1907
intro 19508
intro 19509
mp 1449 1907 19510
intro 19511
mp 207 19507 19512
intro 19513
dne 19514
intro 19515
mp 486 19516 1964
mp 1449 1907 19517
intro 19518
mp 336 2736 4304
intro 19520
mp 1445 1907 19521
intro 19522
dne 19523
intro 19524
mp 1449 1907 19525
intro 19526
= 51 326
spec 5367 326 5368
mp 593 19529 18420
= 1293 142
imp 19531 89
all 19532
imp 19533 89
= 1293 795
imp 19535 89
all 19536
imp 19537 89
spec 1411 326 1907
= 1293 1075
imp 19540 89
all 19541
imp 19542 89
imp 1292 2535
imp 19544 89
spec 19541 1 1907
subst 5289 1323 5251 5287 5285
subst 5253 5251 1323 19547 5277
subst 5253 1323 795 1907 19548
mp 19535 19546 19549
intro 19550
intro 19551
mp 2534 5294 1907
intro 19553
mp 19545 19552 19554
mp 19543 1907 19555
intro 19556
gen 19557
mp 2536 1907 19558
intro 19559
dne 19560
intro 19561
mp 2537 1907 1907
intro 19563
intro 19564
mp 2539 1907 19565
intro 19566
dne 19567
mp 2537 19562 19568
intro 19569
mp 2539 1907 5314
intro 19571
dne 19572
mp 1292 19570 19573
intro 19574
mp 2541 1907 1907
intro 19576
intro 19577
mp 2543 1907 19578
intro 19579
dne 19580
mp 1292 19581 5332
mp 2540 19575 19582
mp 19538 19539 19583
imp 1292 1564
imp 19585 89
spec 19536 1 1907
subst 5253 1323 142 1907 19548
mp 19531 19587 19588
intro 19589
intro 19590
mp 1563 5294 1907
intro 19592
mp 19586 19591 19593
mp 19538 1907 19594
intro 19595
gen 19596
mp 1565 1907 19597
intro 19598
dne 19599
intro 19600
mp 1566 1907 1907
intro 19602
intro 19603
mp 1568 1907 19604
intro 19605
dne 19606
mp 1566 19601 19607
intro 19608
mp 1568 1907 5314
intro 19610
dne 19611
mp 1292 19609 19612
intro 19613
mp 1570 1907 1907
intro 19615
intro 19616
mp 1572 1907 19617
intro 19618
dne 19619
mp 1292 19620 5332
mp 1569 19614 19621
mp 19534 19584 19622
subst 598 326 51 19623 5329
mp 19528 19530 19624
intro 19625
mp 1573 19626 2605
intro 19627
mp 2544 19628 2725
intro 19629
dne 19630
mp 1449 1907 19631
intro 19632
mp 207 19527 19633
intro 19634
dne 19635
mp 1449 1907 19636
intro 19637
mp 260 19519 19638
intro 19639
dne 19640
intro 19641
imp 1418 1434
imp 19643 89
spec 1216 5 1907
mp 1418 19645 1907
intro 19646
mp 1433 18553 1907
intro 19648
mp 19644 19647 19649
mp 19344 1907 19650
intro 19651
gen 19652
mp 1435 1907 19653
intro 19654
dne 19655
intro 19656
mp 1436 1907 1907
intro 19658
intro 19659
mp 1438 1907 19660
intro 19661
dne 19662
mp 1436 19657 19663
intro 19664
mp 1438 1907 18404
intro 19666
dne 19667
mp 1214 19665 19668
intro 19669
mp 1440 1907 1907
intro 19671
intro 19672
mp 1442 1907 19673
intro 19674
dne 19675
mp 1292 19676 5332
mp 1439 19670 19677
mp 1215 19642 19678
intro 19679
imp 258 2831
imp 2802 1421
imp 19682 89
spec 1216 17 1907
mp 2802 19684 1907
intro 19685
mp 2802 1907 1907
mp 1420 19687 1907
intro 19688
mp 19683 19686 19689
mp 19681 1907 19690
intro 19691
gen 19692
mp 1422 1907 19693
intro 19694
dne 19695
intro 19696
mp 1423 1907 1907
intro 19698
intro 19699
mp 1425 1907 19700
intro 19701
dne 19702
mp 1423 19697 19703
intro 19704
mp 1425 1907 18555
intro 19706
dne 19707
mp 1418 19705 19708
intro 19709
mp 1427 1907 1907
intro 19711
intro 19712
mp 1429 1907 19713
intro 19714
dne 19715
mp 1292 19716 5332
mp 1426 19710 19717
mp 19344 19680 19718
intro 19719
intro 19720
intro 19721
intro 19722
gen 19723
gen 19724
gen 19725
gen 19726
gen 19727
mp 1458 19343 19728
intro 19729
+ 6093 1369
= 19731 1391
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
all 19736
imp 19737 89
+ 6093 1371
= 1390 19739
imp 19740 89
all 19741
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
+ 12104 3727
+ 6114 3858
= 19747 19748
imp 19749 89
all 19750
imp 19751 89
imp 19752 89
all 19753
imp 19754 89
+ 6114 3727
= 19756 18719
imp 19757 89
all 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
= 19747 18719
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
imp 19763 19770
imp 19755 19771
+ 2294 795
+ 19773 3976
= 19774 18737
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
all 19779
imp 19780 89
= 19774 18746
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 18753 19788
imp 19781 19789
all 19790
spec 18793 150 18794
spec 19791 18 19792
spec 19772 25 19793
+ 1075 17
+ 19795 3727
+ 795 17
+ 19797 3858
= 19796 19798
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 18806 19805
+ 15899 3976
+ 1239 3977
= 19807 19808
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 18824 19815
all 19816
+ 148 4663
+ 1239 18765
= 19818 19819
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 18773 19826
all 19827
all 19828
spec 1367 142 1907
spec 19829 127 19830
spec 19817 17 19831
spec 19806 5 19832
mp 1379 19833 1907
mp 19746 19794 19834
+ 1218 3727
+ 1220 3858
= 19836 19837
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 18863 19844
+ 17 795
+ 19846 3976
+ 1220 3977
= 19847 19848
imp 19849 89
all 19850
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
imp 18881 19855
all 19856
+ 1218 4663
+ 1220 18765
= 19858 19859
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 18773 19866
all 19867
all 19868
spec 1237 142 1907
spec 19869 5 19870
spec 19857 1 19871
spec 19845 17 19872
mp 1388 19873 1907
mp 19738 19835 19874
intro 19875
intro 19876
gen 19877
gen 19878
gen 19879
gen 19880
gen 19881
mp 1405 19730 19882
intro 19883
+ 1389 3716
= 19885 19739
imp 19886 89
all 19887
imp 19888 89
spec 19753 5 1907
spec 19887 1 1907
= 19885 1
+ 797 17
+ 18951 127
= 19894 1
+ 799 17
+ 18955 127
= 19897 1
+ 10855 1220
= 1 19731
= 19731 1
+ 1220 10855
+ 6572 16600
= 19903 1
+ 17 19011
+ 127 19043
+ 16600 128
= 19906 19907
spec 6644 10855 6645
spec 19908 127 19909
+ 17 19057
+ 142 16600
+ 127 19912
= 19913 128
refl 19911
law 19915
subst 19914 19057 19011 19058 19916
spec 6662 10855 6667
subst 19904 19911 19905 19917 19918
subst 19904 19905 19899 19910 19919
+ 6572 1369
= 19921 6660
refl 1221
law 19923
subst 19922 798 10855 18989 19924
+ 1 1369
= 19731 19926
refl 1356
law 19928
subst 19927 1239 1220 6673 19929
subst 19901 1221 19902 19925 19930
subst 19901 19902 19899 19920 19931
subst 19900 1356 19899 19932 19929
+ 19011 17
+ 19013 127
= 19935 1
+ 10855 1239
+ 16600 6093
= 19938 19043
refl 19937
law 19940
subst 19939 1239 1220 6673 19941
+ 19013 1
+ 16600 143
= 19943 19944
+ 19216 1
+ 16924 8
= 19946 19947
all 19948
spec 23 10855 1907
spec 19949 127 19950
spec 19945 17 19951
subst 19936 19937 19899 19942 19952
= 19897 15996
refl 19896
law 19955
subst 19954 799 19011 19063 19956
subst 19898 19934 19899 19953 19957
subst 19898 19899 1356 19933 19958
= 19894 15996
refl 19893
law 19961
subst 19960 797 799 1907 19962
subst 19895 19896 1356 19959 19963
+ 3702 1218
= 1 19894
+ 19076 17
+ 19078 127
= 19968 1
+ 3702 148
+ 3704 1389
= 19971 19110
refl 19970
law 19973
subst 19972 148 1218 15958 19974
+ 19078 1
+ 3704 4380
= 19976 19977
+ 19262 1
+ 19261 8
= 19979 19980
all 19981
spec 23 3702 1907
spec 19982 142 19983
spec 19978 17 19984
subst 19969 19970 19965 19975 19985
subst 19960 797 19076 19124 19962
subst 19895 19967 19965 19986 19987
subst 19966 19893 19965 19988 19962
+ 1218 3702
+ 14633 3704
= 19991 1
+ 17 19076
+ 127 19110
+ 3704 128
= 19994 19995
spec 6644 3702 6645
spec 19996 142 19997
+ 17 19118
+ 795 3704
+ 127 20000
= 20001 128
refl 19999
law 20003
subst 20002 19118 19076 19119 20004
spec 16037 3702 16038
subst 19992 19999 19993 20005 20006
subst 19992 19993 19965 19998 20007
+ 14633 3716
= 20009 16036
refl 1219
law 20011
subst 20010 796 3702 3719 20012
+ 1 3716
= 19885 20014
refl 1355
law 20016
subst 20015 148 1218 15958 20017
subst 19892 1219 19990 20013 20018
subst 19892 19990 19965 20008 20019
subst 19892 19965 19893 19989 20020
subst 19892 19893 1356 19964 20021
mp 1357 19891 20022
intro 20023
mp 19889 19890 20024
intro 20025
mp 19755 1907 20026
intro 20027
gen 20028
mp 802 1907 20029
intro 20030
dne 20031
mp 19746 1907 20032
intro 20033
gen 20034
mp 805 1907 20035
intro 20036
dne 20037
intro 20038
gen 20039
gen 20040
gen 20041
gen 20042
mp 1368 19884 20043
intro 20044
+ 1530 1
= 20046 17
imp 20047 89
imp 1214 20048
imp 20049 89
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
all 20054
spec 700 1 1907
spec 699 326 20056
mp 1292 20057 5332
+ 1306 1
= 20059 1307
imp 20060 89
all 20061
imp 20062 89
= 327 1307
imp 20064 89
all 20065
imp 20066 89
+ 51 1308
= 20068 1345
imp 20069 89
all 20070
imp 20071 89
imp 20072 89
all 20073
imp 20074 89
= 20068 19363
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
= 7 1307
imp 20083 89
all 20084
imp 20085 89
imp 20086 1287
imp 20067 20087
imp 20082 20088
= 184 1307
imp 20090 89
all 20091
imp 20092 89
imp 20086 119
imp 20093 20094
imp 19428 20095
all 20096
spec 1284 1307 1907
spec 20097 51 20098
spec 20089 326 20099
+ 1406 1310
= 20068 20101
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
+ 2058 1310
= 20068 20109
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
= 19371 19363
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 20123 20082
imp 20116 20124
+ 127 1310
= 20068 20126
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 19428 20082
imp 20133 20134
all 20135
+ 142 1308
= 20137 20126
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
= 20137 19363
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
imp 19428 20151
imp 20144 20152
all 20153
all 20154
spec 827 1307 1907
spec 20155 51 20156
spec 20136 246 20157
spec 20125 326 20158
= 19345 1311
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
= 19354 20109
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
all 20171
imp 20172 89
imp 20123 20173
= 19354 20126
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 19428 20181
all 20182
spec 851 1307 1907
spec 20183 246 20184
spec 20174 51 20185
spec 1319 17 1907
mp 1586 20187 1907
mp 20166 20186 20188
mp 20108 20159 20189
mp 19352 20190 1907
mp 20075 20100 20191
+ 326 326
= 20193 1307
spec 20065 326 1907
= 20193 1
+ 3444 3444
spec 3456 3444 3463
+ 3444 326
= 20199 3454
refl 20199
law 20201
subst 20200 326 3444 3524 20202
+ 1 326
= 20193 20204
refl 20193
law 20206
subst 20205 326 3444 3524 20207
subst 20196 20199 20197 20203 20208
subst 20196 20197 3446 20198 20209
subst 20196 3446 1307 3535 20210
mp 20194 20195 20211
intro 20212
mp 20067 20192 20213
+ 1306 51
= 20215 1307
spec 20061 51 1907
= 20215 1
= 20215 6671
refl 20215
law 20220
subst 20219 1306 3445 3529 20221
subst 20218 3449 3446 3473 20222
subst 20218 3446 1307 3535 20223
mp 20216 20217 20224
intro 20225
mp 20063 20214 20226
mp 19528 19530 20227
intro 20228
+ 5730 1
= 20230 127
imp 20231 89
imp 1214 20232
imp 20233 89
imp 20234 1443
= 20046 142
imp 20236 89
imp 1214 20237
imp 20238 89
imp 20239 2604
all 20240
= 688 795
imp 20242 89
imp 687 20243
imp 20244 89
imp 257 2608
= 708 1075
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
imp 687 20251
imp 20252 89
imp 707 20253
imp 20254 89
imp 20246 20255
imp 20256 89
imp 20245 20257
all 20258
all 20259
spec 723 17 1907
spec 20260 326 20261
spec 20241 5 20262
spec 20235 1 20263
mp 20050 20264 1907
subst 1443 1 51 1907 20265
mp 1586 20229 20266
intro 20267
mp 1214 18673 1907
mp 207 20269 1907
mp 336 20268 20270
mp 89 1907 20271
intro 20272
= 0 326
spec 3437 326 3438
mp 1292 20275 5332
+ 0 1308
= 20277 1345
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
all 20282
imp 20283 89
= 20277 19363
imp 20285 89
all 20286
imp 20287 89
imp 20288 89
all 20289
imp 20290 89
imp 20086 1321
imp 3435 20292
imp 20291 20293
spec 20097 0 20098
spec 20294 326 20295
= 20277 20101
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
= 20277 20109
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
imp 20123 20291
imp 20310 20311
= 20277 20126
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 19428 20291
imp 20319 20320
all 20321
spec 20155 0 20156
spec 20322 246 20323
spec 20312 326 20324
= 19345 1335
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
spec 20174 0 20185
spec 1343 17 1907
mp 1661 20334 1907
mp 20332 20333 20335
mp 20303 20325 20336
mp 19352 20337 1907
mp 20284 20296 20338
mp 3435 20339 3542
mp 20063 20340 20226
mp 20274 20276 20341
intro 20342
subst 1443 1 0 1907 20265
mp 1661 20343 20344
mp 89 1907 20345
intro 20346
mp 207 20273 20347
intro 20348
dne 20349
intro 20350
mp 20047 1907 1907
intro 20352
intro 20353
mp 20049 1907 20354
intro 20355
dne 20356
mp 20047 20351 20357
intro 20358
mp 20049 1907 18404
intro 20360
dne 20361
mp 1214 20359 20362
intro 20363
mp 20050 20364 1907
mp 89 1907 20365
intro 20366
gen 20367
mp 20052 1907 20368
intro 20369
dne 20370
mp 89 1907 20371
intro 20372
gen 20373
mp 20055 20058 20374
intro 20375
dne 20376
intro 20377
gen 20378
mp 1354 20045 20379
intro 20380
+ 1407 1308
= 20382 1335
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
all 20387
imp 20388 89
imp 1292 1325
imp 20390 89
* 1307 0
+ 246 20392
= 20393 1335
imp 20394 89
all 20395
imp 20396 89
spec 20387 0 1907
+ 247 20392
* 1307 249
+ 0 20400
= 20399 20401
spec 20395 249 1907
= 20393 1
* 1323 1323
* 5249 5249
= 20406 1
+ 249 249
+ 249 20408
+ 249 20409
* 1307 247
+ 0 20411
= 1 20412
= 20412 1
+ 0 20410
spec 3 20410 1907
= 20412 2
= 20411 1
* 3446 249
* 3446 247
= 20420 1
* 51 249
* 3445 249
+ 20422 20423
* 3445 247
+ 9467 20425
= 20426 1
+ 249 20423
+ 247 20425
= 20429 442
= 20425 1
* 3444 249
+ 20422 20432
* 3444 247
+ 9467 20434
= 20435 1
+ 249 20432
+ 247 20434
= 20438 442
= 20434 1
+ 20422 20422
+ 9467 9467
= 20442 1
+ 249 20422
+ 247 9467
= 20445 442
spec 56 249 1907
refl 20444
law 20448
subst 20446 20422 249 20447 20449
+ 1 9467
= 20442 20451
refl 20441
law 20453
subst 20452 20422 249 20447 20454
subst 20443 20444 20408 20450 20455
spec 3819 249 3825
subst 20440 20441 20408 20456 20457
refl 20437
law 20459
subst 20439 20432 20408 20458 20460
+ 1 20434
= 20435 20462
refl 20433
law 20464
subst 20463 20422 249 20447 20465
subst 20436 20437 20409 20461 20466
spec 7068 249 7069
subst 20431 20433 20409 20467 20468
refl 20428
law 20470
subst 20430 20423 20409 20469 20471
+ 1 20425
= 20426 20473
refl 20424
law 20475
subst 20474 20422 249 20447 20476
subst 20427 20428 20410 20472 20477
spec 7084 249 7085
subst 20421 20424 20410 20478 20479
= 20411 15749
refl 20400
law 20482
subst 20481 1307 3446 3534 20483
subst 20418 20419 20410 20480 20484
refl 20401
law 20486
subst 20417 20400 20410 20485 20487
subst 20414 20415 20410 20416 20488
subst 20413 20401 20410 20489 20487
* 5251 5251
* 5846 5846
= 20492 1
+ 20408 20408
+ 247 247
+ 20495 1
+ 247 442
= 20496 20497
+ 246 5
+ 20499 1
+ 246 8
= 20500 20501
all 20502
spec 23 249 1907
spec 20503 249 20504
spec 20498 20408 20505
* 1 5251
+ 20507 20507
* 5 5846
+ 20509 20509
= 20510 1
+ 20408 20507
+ 20495 20509
= 20513 20496
* 5 8
+ 247 59
= 20515 20516
spec 73 1 5828
spec 20517 1 20518
refl 20512
law 20520
subst 20514 20507 20408 20519 20521
+ 1 20509
= 20510 20523
refl 20508
law 20525
subst 20524 20507 20408 20519 20526
subst 20511 20512 20494 20522 20527
* 5846 1
+ 59 59
= 20529 20530
spec 80 1 1907
spec 79 1 20532
spec 20531 5251 20533
subst 20493 20508 20494 20528 20534
subst 20493 20494 20410 20506 20535
* 5251 1323
* 5846 5249
= 20538 20529
refl 20537
law 20540
subst 20539 1323 5251 5287 20541
* 1 5249
= 20406 20543
refl 20405
law 20545
subst 20544 1323 5251 5287 20546
subst 20407 20537 20491 20542 20547
subst 20407 20491 20410 20536 20548
subst 20407 20410 20401 20490 20549
+ 249 20392
= 20551 20406
subst 5289 1323 5 1907 5285
subst 578 5 1323 20553 4731
+ 20406 20392
= 20555 1
= 1 20406
subst 20557 20405 20410 20549 20546
+ 20410 0
add0 20410
law 20560
+ 20410 20392
+ 247 20495
+ 247 20563
+ 20564 20392
+ 20564 1
= 20565 20566
= 20392 1
* 3446 0
mul0 3446
law 20570
* 1 0
= 20392 20572
refl 20392
law 20574
subst 20573 1307 3446 3534 20575
subst 20568 20569 0 20571 20576
refl 20562
law 20578
subst 20567 20392 0 20577 20579
+ 1 20392
= 20555 20581
+ 20405 20392
refl 20583
law 20584
subst 20582 20405 20410 20549 20585
subst 20556 20562 20559 20580 20586
subst 20556 20559 20410 20561 20587
subst 20556 20410 20405 20558 20588
subst 20552 1323 5 20554 20589
subst 20404 20405 20401 20550 20590
mp 20402 20403 20591
intro 20592
mp 20397 20398 20593
intro 20594
intro 20595
mp 1324 5294 1907
intro 20597
mp 20391 20596 20598
mp 20389 1907 20599
intro 20600
gen 20601
mp 1326 1907 20602
intro 20603
dne 20604
intro 20605
mp 1327 1907 1907
intro 20607
intro 20608
mp 1329 1907 20609
intro 20610
dne 20611
mp 1327 20606 20612
intro 20613
mp 1329 1907 5314
intro 20615
dne 20616
mp 1292 20614 20617
intro 20618
mp 1331 1907 1907
intro 20620
intro 20621
mp 1333 1907 20622
intro 20623
dne 20624
mp 1292 20625 5332
mp 1330 20619 20626
intro 20627
gen 20628
mp 1344 20381 20629
intro 20630
= 20382 1311
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
imp 593 1296
imp 20639 89
= 20393 1311
imp 20641 89
all 20642
imp 20643 89
spec 20636 0 1907
+ 249 1
* 1307 20646
+ 51 20647
= 20399 20648
spec 20642 20646 1907
* 5738 5738
= 20651 1
+ 1 20410
+ 1 20653
+ 1 20654
+ 1 20655
+ 51 20656
+ 247 5
* 1307 20658
+ 51 20659
= 1 20660
= 20660 290
= 20659 1
+ 1 249
* 3446 20664
+ 5 247
* 3446 20666
= 20667 1
+ 1 20409
+ 1 20669
+ 1 20670
+ 20664 20671
+ 5 20563
+ 5 20673
+ 5 20674
+ 20666 20675
= 20676 1
+ 249 20671
+ 1 20678
+ 247 20675
+ 5 20680
= 20681 8
= 20680 1
+ 249 20670
+ 1 20684
+ 247 20674
+ 5 20686
= 20687 8
= 20686 1
+ 249 20669
+ 1 20690
+ 247 20673
+ 5 20692
= 20693 8
+ 247 8
+ 5 442
= 20695 20696
+ 5 534
= 20501 20698
all 20699
spec 34 249 1907
spec 20700 1 20701
spec 20697 20409 20702
refl 20691
law 20704
subst 20694 20690 20653 20703 20705
spec 20697 20669 20702
subst 20689 20691 20654 20706 20707
refl 20685
law 20709
subst 20688 20684 20654 20708 20710
spec 20697 20670 20702
subst 20683 20685 20655 20711 20712
refl 20679
law 20714
subst 20682 20678 20655 20713 20715
+ 20666 1
= 20717 20696
spec 23 1 1907
spec 22 249 20719
spec 20718 20671 20720
subst 20677 20679 20656 20716 20721
* 51 20664
* 3445 20664
+ 20723 20724
* 51 20666
* 3445 20666
+ 20726 20727
= 20728 1
+ 20664 20724
+ 20666 20727
= 20731 20717
= 20727 1
+ 1 20408
+ 1 20734
+ 20664 20735
+ 5 20495
+ 5 20737
+ 20666 20738
= 20739 1
+ 249 20735
+ 1 20741
+ 247 20738
+ 5 20743
= 20744 8
= 20743 1
+ 249 20734
+ 1 20747
+ 247 20737
+ 5 20749
= 20750 8
spec 20697 20408 20702
refl 20748
law 20753
subst 20751 20747 20669 20752 20754
spec 20697 20734 20702
subst 20746 20748 20670 20755 20756
refl 20742
law 20758
subst 20745 20741 20670 20757 20759
spec 20718 20735 20720
subst 20740 20742 20671 20760 20761
* 3444 20664
+ 20723 20763
* 3444 20666
+ 20726 20765
= 20766 1
+ 20664 20763
+ 20666 20765
= 20769 20717
= 20765 1
+ 20664 20664
+ 20666 20666
= 20773 1
+ 249 20664
+ 1 20775
+ 247 20666
+ 5 20777
= 20778 8
spec 20697 249 20702
refl 20776
law 20781
subst 20779 20775 20734 20780 20782
spec 20718 20664 20720
subst 20774 20776 20735 20783 20784
+ 20723 20723
+ 20726 20726
= 20787 1
+ 20664 20723
+ 20666 20726
= 20790 20717
= 20726 1
+ 55 20422
+ 3800 9467
= 20794 1
+ 1 20422
+ 5 9467
= 20797 8
refl 20796
law 20799
subst 20798 20422 249 20447 20800
= 20794 20451
refl 20793
law 20803
subst 20802 55 1 5261 20804
subst 20795 20796 20664 20801 20805
spec 3803 1 3804
spec 3802 249 20807
subst 20792 20793 20664 20806 20808
refl 20789
law 20810
subst 20791 20723 20664 20809 20811
+ 1 20726
= 20787 20813
refl 20786
law 20815
subst 20814 20723 20664 20809 20816
subst 20788 20789 20772 20812 20817
spec 3819 20664 3825
subst 20771 20786 20772 20818 20819
subst 20771 20772 20735 20785 20820
refl 20768
law 20822
subst 20770 20763 20735 20821 20823
+ 1 20765
= 20766 20825
refl 20764
law 20827
subst 20826 20723 20664 20809 20828
subst 20767 20768 20736 20824 20829
spec 7068 20664 7069
subst 20733 20764 20736 20830 20831
subst 20733 20736 20671 20762 20832
refl 20730
law 20834
subst 20732 20724 20671 20833 20835
+ 1 20727
= 20728 20837
refl 20725
law 20839
subst 20838 20723 20664 20809 20840
subst 20729 20730 20672 20836 20841
spec 7084 20664 7085
subst 20668 20725 20672 20842 20843
subst 20668 20672 20656 20722 20844
* 3446 20646
* 3446 20658
= 20847 7082
+ 1 247
= 442 20849
spec 15 249 1907
spec 20850 1 20851
refl 20846
law 20853
subst 20848 20646 20664 20852 20854
* 1 20658
= 20659 20856
refl 20647
law 20858
subst 20857 1307 3446 3534 20859
subst 20663 20846 20665 20855 20860
subst 20663 20665 20656 20845 20861
refl 20648
law 20863
subst 20662 20647 20656 20862 20864
subst 20661 20648 20657 20865 20864
+ 51 5251
* 20867 20867
+ 51 5846
* 20869 20869
= 20870 1
+ 20867 20654
+ 5 20564
+ 5 20873
+ 20869 20874
= 20875 1
+ 5251 20654
+ 51 20877
+ 5846 20874
+ 51 20879
= 20880 290
+ 5846 1
+ 5 8
= 20882 20883
spec 22 1 20719
spec 20884 20654 20885
refl 20878
law 20887
subst 20881 20877 20656 20886 20888
+ 20869 1
+ 51 20882
= 20890 20891
spec 3461 5251 3462
spec 20892 20654 20893
subst 20876 20878 20657 20889 20894
* 51 20867
* 5251 20867
+ 20896 20897
* 51 20869
* 5846 20869
+ 20899 20900
= 20901 1
+ 20867 20897
+ 20869 20900
= 20904 20890
= 20900 1
+ 20734 20734
+ 20737 20737
= 20908 1
+ 20408 20734
+ 1 20910
+ 20495 20737
+ 5 20912
= 20913 8
= 20912 1
+ 249 20747
+ 247 20749
= 20917 442
refl 20916
law 20919
subst 20918 20747 20669 20752 20920
spec 20498 20734 20505
subst 20915 20916 20690 20921 20922
subst 20915 20690 20653 20703 20923
refl 20911
law 20925
subst 20914 20910 20653 20924 20926
+ 20737 1
+ 5 20496
= 20928 20929
spec 22 20408 20719
spec 20930 20734 20931
subst 20909 20911 20654 20927 20932
* 1 20867
+ 20934 20934
* 5 20869
+ 20936 20936
= 20937 1
+ 20734 20934
+ 20737 20936
= 20940 20928
= 20936 1
+ 52 20507
+ 5809 20509
= 20944 1
+ 1 20507
+ 5 20509
= 20947 8
refl 20946
law 20949
subst 20948 20507 20408 20519 20950
= 20944 20523
refl 20943
law 20953
subst 20952 52 1 5815 20954
subst 20945 20946 20734 20951 20955
spec 5827 5251 5829
subst 20942 20943 20734 20956 20957
refl 20939
law 20959
subst 20941 20934 20734 20958 20960
+ 1 20936
= 20937 20962
refl 20935
law 20964
subst 20963 20934 20734 20958 20965
subst 20938 20939 20907 20961 20966
spec 20531 20867 20533
subst 20906 20935 20907 20967 20968
subst 20906 20907 20654 20933 20969
refl 20903
law 20971
subst 20905 20897 20654 20970 20972
+ 1 20900
= 20901 20974
= 20899 1
* 51 5251
+ 419 20977
* 51 5846
+ 419 20979
= 20980 1
+ 51 20977
+ 51 20979
= 20983 290
= 20979 1
spec 3802 1 20807
subst 20985 3818 5251 5270 20986
refl 20982
law 20988
subst 20984 20977 5251 20987 20989
+ 1 20979
= 20980 20991
refl 20978
law 20993
subst 20992 419 51 9894 20994
subst 20981 20982 20867 20990 20995
spec 9901 5251 9902
subst 20976 20978 20867 20996 20997
refl 20898
law 20999
subst 20975 20896 20867 20998 21000
subst 20902 20903 20872 20973 21001
* 20869 1
+ 55 20529
= 21003 21004
spec 3823 5251 3824
spec 21005 20867 21006
subst 20871 20898 20872 21002 21007
subst 20871 20872 20657 20895 21008
* 20867 1294
* 20869 5738
= 21011 21003
= 5738 1
+ 5251 51
+ 5846 51
= 21015 1
+ 1 290
+ 5 290
= 21018 3459
spec 34 1 1907
spec 33 51 21020
spec 21019 1 21021
+ 1 6671
+ 5 51
+ 5 21024
= 21025 8
spec 15 1 1907
spec 14 51 21027
refl 21023
law 21029
subst 21026 6671 290 21028 21030
spec 20884 51 20885
subst 21016 21023 21017 21031 21032
subst 21016 21017 20867 21022 21033
= 5738 6671
refl 1294
law 21036
subst 21035 1293 5251 5277 21037
subst 21013 21014 20867 21034 21038
refl 21010
law 21040
subst 21012 1294 20867 21039 21041
* 1 5738
= 20651 21043
refl 10664
law 21045
subst 21044 1294 20867 21039 21046
subst 20652 21010 20868 21042 21047
subst 20652 20868 20657 21009 21048
subst 20652 20657 20648 20866 21049
= 20551 20651
= 1 5738
subst 21052 1294 5 1907 21037
subst 578 5 1294 21053 4731
+ 20651 20392
= 21055 1
= 1 20651
subst 21057 10664 20657 21049 21046
+ 20657 0
add0 20657
law 21060
+ 20657 20392
+ 5 20874
+ 5 21063
+ 51 21064
+ 21065 20392
+ 21065 1
= 21066 21067
refl 21062
law 21069
subst 21068 20392 0 20577 21070
= 21055 20581
+ 10664 20392
refl 21073
law 21074
subst 21072 10664 20657 21049 21075
subst 21056 21062 21059 21071 21076
subst 21056 21059 20657 21061 21077
subst 21056 20657 10664 21058 21078
subst 21051 1294 5 21054 21079
subst 20404 10664 20648 21050 21080
mp 20649 20650 21081
intro 21082
mp 20644 20645 21083
intro 21084
intro 21085
mp 1295 16331 1907
intro 21087
mp 20640 21086 21088
mp 20638 1907 21089
intro 21090
gen 21091
mp 1297 1907 21092
intro 21093
dne 21094
intro 21095
mp 1298 1907 1907
intro 21097
intro 21098
mp 1300 1907 21099
intro 21100
dne 21101
mp 1298 21096 21102
intro 21103
mp 1300 1907 16351
intro 21105
dne 21106
mp 593 21104 21107
intro 21108
mp 1302 1907 1907
intro 21110
intro 21111
mp 1304 1907 21112
intro 21113
dne 21114
mp 1292 21115 5332
mp 1301 21109 21116
intro 21117
gen 21118
mp 1320 20631 21119
intro 21120
+ 5 142
= 543 21122
imp 21123 89
all 21124
imp 21125 89
imp 21126 136
imp 822 21127
+ 5 795
= 184 21129
imp 21130 89
all 21131
imp 21132 89
imp 21133 123
imp 1388 21134
all 21135
spec 1274 17 1907
spec 21136 5 21137
spec 21128 1 21138
mp 839 21139 1907
= 128 1266
imp 21141 89
all 21142
imp 21143 89
imp 1809 2245
imp 5917 21145
= 503 17
imp 21147 89
all 21148
imp 21149 89
= 503 5
imp 21151 89
all 21152
imp 21153 89
imp 123 21154
imp 21150 21155
all 21156
spec 140 6 1907
spec 21157 17 21158
spec 21146 42 21159
mp 1279 21160 1907
= 25 42
spec 21142 1 1907
= 128 15996
spec 15 17 1907
spec 21164 1 21165
mp 21162 21163 21166
intro 21167
mp 21144 21161 21168
mp 1270 21140 21169
mp 123 16472 21170
= 7 1220
imp 21172 89
all 21173
imp 21174 89
= 184 21122
imp 21176 89
all 21177
imp 21178 89
imp 21179 123
imp 815 21180
spec 21136 1 21137
spec 21181 5 21182
+ 17 796
+ 142 798
= 21184 21185
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
all 21190
imp 21191 89
imp 822 21192
+ 17 1369
+ 127 1371
= 21194 21195
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
all 21200
imp 21201 89
imp 1388 21202
all 21203
spec 851 17 1907
spec 21204 5 21205
spec 21193 1 21206
mp 839 21207 1907
mp 848 21183 21208
= 128 1220
imp 21210 89
all 21211
imp 21212 89
+ 5 17
spec 16622 21214 16623
mp 687 21215 1907
= 18 21214
spec 21211 5 1907
spec 21164 5 21165
mp 21217 21218 21219
intro 21220
mp 21213 21216 21221
mp 21175 21209 21222
mp 219 21171 21223
intro 21224
intro 21225
intro 21226
gen 21227
gen 21228
gen 21229
mp 1285 21121 21230
intro 21231
= 184 17
imp 21233 89
all 21234
imp 21235 89
spec 196 5 1907
+ 1266 1
= 21238 17
imp 21239 89
all 21240
imp 21241 89
= 543 1218
imp 21243 89
all 21244
imp 21245 89
= 10593 5
imp 21247 89
all 21248
imp 21249 89
imp 21250 2245
imp 21246 21251
spec 21157 42 21158
spec 21252 5 21253
mp 1270 21254 1907
imp 201 21250
imp 815 21256
+ 19846 1
= 21258 5
imp 21259 89
all 21260
imp 21261 89
imp 201 21262
imp 1388 21263
all 21264
spec 1264 17 1907
spec 21265 1 21266
spec 21257 5 21267
mp 848 21268 21208
mp 387 21269 5936
mp 21242 21255 21270
mp 21236 21237 21271
intro 21272
dne 21273
intro 21274
intro 21275
gen 21276
gen 21277
gen 21278
mp 1275 21232 21279
intro 21280
= 25 183
imp 21282 89
all 21283
imp 21284 89
= 128 462
imp 21286 89
all 21287
imp 21288 89
imp 2245 136
imp 21289 21290
= 143 17
imp 21292 89
all 21293
imp 21294 89
imp 123 1809
imp 21295 21296
all 21297
spec 140 5 1907
spec 21298 6 21299
spec 21291 1 21300
spec 117 5 1907
mp 21285 21301 21302
mp 201 21303 1907
= 6660 17
imp 21305 89
all 21306
imp 21307 89
= 174 17
imp 21309 89
all 21310
imp 21311 89
= 6660 150
imp 21313 89
all 21314
imp 21315 89
+ 11556 1
= 21317 148
imp 21318 89
all 21319
imp 21320 89
= 149 5
imp 21322 89
all 21323
imp 21324 89
= 21317 5
imp 21326 89
all 21327
imp 21328 89
imp 21325 21329
imp 21321 21330
= 11642 17
imp 21332 89
all 21333
imp 21334 89
= 11642 5
imp 21336 89
all 21337
imp 21338 89
imp 123 21339
imp 21335 21340
all 21341
spec 140 1220 1907
spec 21342 25 21343
spec 21331 5 21344
= 21317 6607
imp 21346 89
all 21347
imp 21348 89
imp 4384 21349
imp 4402 21350
= 4380 795
imp 21352 89
all 21353
imp 21354 89
+ 19797 1
= 21356 8921
imp 21357 89
all 21358
imp 21359 89
imp 123 21360
imp 21355 21361
all 21362
= 5721 127
imp 21364 89
all 21365
imp 21366 89
+ 19795 1
= 21368 150
imp 21369 89
all 21370
imp 21371 89
imp 123 21372
imp 21367 21373
all 21374
all 21375
spec 159 17 1907
spec 21376 17 21377
spec 21363 127 21378
spec 21351 1 21379
mp 16809 21380 16830
= 831 5
imp 21382 89
all 21383
imp 21384 89
imp 207 4384
imp 17939 21386
spec 382 127 1907
spec 21387 1 21388
+ 148 798
= 797 21390
imp 21391 89
all 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 21397 21385
imp 21385 21397
imp 21399 89
imp 21398 21400
+ 19797 1371
= 1370 21402
imp 21403 89
all 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
imp 21409 17939
imp 17939 21409
imp 21411 89
imp 21410 21412
imp 21413 89
+ 127 3727
+ 1239 3858
= 21415 21416
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
= 1371 5
imp 21424 89
all 21425
imp 21426 89
imp 21423 21427
imp 21427 21423
imp 21429 89
imp 21428 21430
imp 21431 89
all 21432
spec 1254 127 1907
spec 21433 17 21434
spec 21414 1 21435
mp 21398 1907 1907
intro 21437
intro 21438
mp 21401 21436 21439
intro 21440
dne 21441
= 1370 1381
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
= 1 150
refl 25
law 21451
subst 21450 25 5 1907 21452
subst 21449 5 25 21453 1907
mp 21397 21442 21454
mp 21385 21389 21455
mp 207 21456 1907
mp 1809 21381 21457
mp 21316 21345 21458
= 150 1
imp 21460 21325
spec 125 25 1907
spec 21461 5 21462
mp 120 21463 1907
mp 21312 21459 21464
intro 21465
imp 5248 89
imp 21154 21467
spec 204 17 1907
spec 21468 5 21469
mp 2241 21470 1907
+ 17 0
+ 127 0
= 21473 1
= 21473 128
refl 21472
law 21476
subst 21475 0 1 4716 21477
subst 21474 25 5 1907 21478
= 1 21473
add0 17
law 21481
subst 21480 21472 17 21482 21477
subst 5248 21472 5 21479 21483
mp 37 21471 21484
intro 21485
mp 207 21466 21486
mp 21308 1907 21487
intro 21488
gen 21489
mp 122 21304 21490
intro 21491
dne 21492
intro 21493
intro 21494
gen 21495
gen 21496
gen 21497
mp 1265 21281 21498
intro 21499
+ 0 831
= 840 21501
imp 21502 89
all 21503
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
+ 0 798
= 21184 21509
imp 21510 89
all 21511
imp 21512 89
imp 21513 89
all 21514
imp 21515 89
imp 21516 21385
spec 793 17 1907
spec 21517 1 21518
+ 1239 829
+ 21473 831
= 21520 21521
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
+ 1220 796
+ 21472 798
= 21529 21530
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
all 21535
imp 21536 89
= 807 21509
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
imp 21537 21544
+ 1218 1369
+ 1220 1371
= 21546 21547
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
= 18955 21195
imp 21555 89
all 21556
imp 21557 89
imp 21558 89
all 21559
imp 21560 89
imp 21554 21561
all 21562
imp 19844 18863
all 21564
all 21565
spec 1232 17 1907
spec 21566 1 21567
spec 21563 0 21568
spec 21545 5 21569
+ 6093 796
= 21571 808
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
+ 5 0
= 1 21472
add0 5
law 21581
refl 21579
law 21583
subst 21580 21579 5 21582 21584
refl 8
law 21586
spec 21193 8 21206
mp 1247 21588 1907
subst 21192 8 8 21587 21589
subst 21578 5 21579 21585 21590
mp 21528 21570 21591
mp 21508 21519 21592
intro 21593
mp 1248 1907 21594
= 21520 841
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
+ 6093 798
= 21184 21603
imp 21604 89
all 21605
imp 21606 89
imp 21607 89
all 21608
imp 21609 89
imp 21578 21610
spec 21204 8 21205
spec 21611 5 21612
+ 142 0
+ 21614 798
= 21184 21615
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
imp 21544 21537
imp 21561 21554
all 21624
all 19845
all 21626
spec 1237 17 1907
spec 21627 1 21628
spec 21625 0 21629
spec 21623 5 21630
imp 21385 21516
spec 864 17 1907
spec 21632 1 21633
mp 408 21634 1907
mp 21508 21631 21635
subst 21622 8 8 21587 21636
subst 21578 21579 5 21582 21637
mp 21602 21613 21638
intro 21639
mp 1249 21595 21640
intro 21641
gen 21642
gen 21643
gen 21644
mp 1255 21500 21645
intro 21646
+ 14633 1369
+ 6572 1371
= 21648 21649
imp 21650 89
all 21651
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
+ 15502 3727
+ 11556 3858
= 21657 21658
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
= 20009 21649
imp 21666 89
all 21667
imp 21668 89
spec 21663 5 1907
spec 21667 1 1907
= 20009 1
+ 17 797
+ 127 18951
= 21674 1
+ 17 799
+ 127 18955
= 21677 1
= 1 19921
= 19921 1
subst 21680 19902 19899 19920 19925
subst 21679 1221 19899 21681 19924
= 21677 128
refl 21676
law 21684
subst 21683 799 19011 19063 21685
subst 21678 19905 19899 19910 21686
subst 21678 19899 1221 21682 21687
= 21674 128
refl 21673
law 21690
subst 21689 797 799 1907 21691
subst 21675 21676 1221 21688 21692
= 1 21674
subst 21689 797 19076 19124 21691
subst 21675 19993 19965 19998 21695
subst 21694 21673 19965 21696 21691
subst 21672 19990 19965 20008 20013
subst 21672 19965 21673 21697 21698
subst 21672 21673 1221 21693 21699
mp 1222 21671 21700
intro 21701
mp 21669 21670 21702
intro 21703
mp 21665 1907 21704
intro 21705
gen 21706
mp 802 1907 21707
intro 21708
dne 21709
mp 21656 1907 21710
intro 21711
gen 21712
mp 805 1907 21713
intro 21714
dne 21715
intro 21716
gen 21717
gen 21718
gen 21719
gen 21720
mp 1238 21647 21721
intro 21722
= 18951 1372
imp 21724 89
all 21725
imp 21726 89
spec 18804 5 1907
spec 21725 1 1907
= 21673 21676
+ 1 18951
+ 1 18955
= 21731 21732
= 18951 18955
imp 21733 21734
* 2294 127
+ 1075 21736
+ 1 21737
= 21738 13
= 21737 5
imp 21739 21740
all 21741
spec 46 797 1907
spec 21742 799 21743
spec 21735 17 21744
= 1 21677
subst 21746 21676 19899 21687 21685
subst 21680 19899 21676 21747 21681
subst 21672 1221 21676 21748 1907
= 1 20009
subst 21750 1219 19965 21698 20012
subst 21675 19965 1219 21751 21696
subst 21675 1219 21676 21749 21752
mp 21730 21745 21753
mp 800 21729 21754
intro 21755
mp 21727 21728 21756
intro 21757
mp 18806 1907 21758
intro 21759
gen 21760
mp 1224 1907 21761
intro 21762
dne 21763
mp 1379 1907 21764
intro 21765
gen 21766
mp 1227 1907 21767
intro 21768
dne 21769
intro 21770
gen 21771
gen 21772
gen 21773
gen 21774
mp 1233 21723 21775
intro 21776
imp 331 201
imp 1418 21778
spec 2248 326 2249
spec 21779 1 21780
mp 1214 21781 1907
imp 5366 331
imp 298 21783
spec 225 51 1907
spec 21784 1 21785
mp 206 1907 16726
intro 21787
mp 3436 16688 21788
mp 298 21786 21789
subst 336 51 1 1907 4988
mp 336 1907 21791
intro 21792
mp 5366 21790 21793
mp 331 21782 21794
mp 195 2231 21795
intro 21796
dne 21797
mp 336 1907 21798
intro 21799
mp 337 21800 2729
intro 21801
dne 21802
intro 21803
intro 21804
gen 21805
mp 1217 21777 21806
intro 21807
imp 5597 89
imp 21809 89
imp 344 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
imp 1185 21815
imp 21815 1185
imp 21817 89
imp 21816 21818
imp 5337 89
imp 5360 89
imp 21821 89
imp 344 21822
imp 21823 89
imp 21824 89
all 21825
imp 21826 89
imp 21820 21827
imp 21827 21820
imp 21829 89
imp 21828 21830
imp 21831 89
spec 634 17 1907
spec 21832 5 21833
mp 21816 1907 1907
intro 21835
intro 21836
mp 21819 21834 21837
intro 21838
dne 21839
mp 1185 21840 1907
= 16940 142
imp 21842 89
all 21843
* 1763 1
= 21845 1406
imp 21846 89
all 21847
imp 21848 89
* 1942 1
= 21850 247
imp 21851 89
all 21852
imp 21853 89
* 1406 1
= 21855 5
imp 21856 89
all 21857
imp 21858 89
imp 21854 21859
spec 1169 246 1907
spec 21860 127 21861
= 21850 5
imp 21863 89
all 21864
imp 21865 89
= 21845 2059
imp 21867 89
all 21868
imp 21869 89
= 21845 2554
imp 21871 89
all 21872
imp 21873 89
= 21850 2880
imp 21875 89
all 21876
imp 21877 89
+ 2880 5
= 21850 21879
imp 21880 89
all 21881
imp 21882 89
imp 21866 21883
imp 21878 21884
* 2059 1
= 21886 17
imp 21887 89
all 21888
imp 21889 89
= 21886 5
imp 21891 89
all 21892
imp 21893 89
= 21886 18
imp 21895 89
all 21896
imp 21897 89
imp 21894 21898
imp 21890 21899
all 21900
spec 1174 261 1907
spec 21901 2059 21902
spec 21885 1942 21903
= 16940 2553
imp 21905 89
all 21906
imp 21907 89
imp 21859 21854
spec 1177 246 1907
spec 21909 2058 21910
= 21855 247
imp 21912 89
all 21913
imp 21914 89
imp 21385 21915
spec 1177 17 1907
spec 21916 795 21917
mp 17481 21918 1907
mp 21908 21911 21919
mp 21874 21904 21920
= 16940 2058
imp 21922 89
all 21923
imp 21924 89
spec 21909 1406 21910
spec 21916 142 21917
mp 1070 21927 1907
mp 21925 21926 21928
mp 21870 21921 21929
subst 21866 2510 1407 1907 21930
mp 21849 21862 21931
imp 1944 3166
imp 21933 89
imp 21934 89
imp 260 21935
imp 21936 89
imp 21937 89
imp 1941 21938
imp 21939 89
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
spec 3207 17 1907
imp 1936 2265
imp 21948 89
imp 21949 89
imp 258 21950
imp 21951 89
imp 21952 89
imp 1762 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
spec 21944 5 1907
spec 21956 1 1907
= 1942 208
imp 21961 89
all 21962
= 1763 0
imp 21964 89
spec 213 1763 1907
= 1407 0
imp 21967 89
spec 309 1407 1907
spec 309 127 1907
imp 16679 89
spec 1179 127 1907
mp 21971 21972 1907
mp 1762 21970 21973
mp 21968 21969 21974
mp 21965 21966 21975
* 1764 208
* 247 208
= 21977 21978
* 2051 208
= 21980 16922
imp 21981 2509
* 2510 208
= 21983 236
= 2510 5
imp 21984 21985
all 21986
spec 244 1764 1907
spec 21987 247 21988
spec 21982 1 21989
* 2051 1
= 21991 1163
* 2051 2059
= 21993 1
* 950 950
* 21995 21995
* 17587 17587
+ 21996 21997
* 247 1942
* 3578 3578
* 22000 22000
* 17057 17057
+ 22001 22002
= 22003 1
+ 2924 2880
= 22005 1
* 1406 5
* 22007 22007
* 2058 17
* 22009 22009
= 22010 1
* 142 1406
* 142 22012
* 5 22013
* 5 22014
* 246 2059
= 1 22016
= 22016 1
* 247 22013
spec 15843 22013 15844
= 22016 1163
* 795 798
= 6179 22022
spec 16988 142 16989
spec 22023 1406 22024
refl 21999
law 22026
subst 22021 1942 22013 22025 22027
subst 22018 22019 22015 22020 22028
subst 22017 21999 22015 22029 22027
* 16859 16859
* 17 2058
* 22032 22032
= 22033 1
* 1406 16859
* 5 22035
* 2058 22032
* 17 22037
= 22038 70
= 22037 1
* 5 22012
* 142 22041
* 795 2058
* 17 22043
* 795 22044
= 22045 1
* 2107 22012
spec 17230 22012 17231
* 829 22012
* 3690 22043
* 1 22043
= 22050 22051
refl 22049
law 22053
subst 22052 829 2107 17234 22054
= 1 22050
* 3690 1
= 22057 18945
spec 16988 5 16989
spec 22058 22012 22059
subst 22056 22049 22042 22060 22054
subst 22046 22049 22047 22055 22061
subst 22046 22047 22014 22048 22062
* 142 16859
* 142 22064
* 795 22032
* 795 22066
= 22067 798
= 22066 1
* 2107 1406
spec 17230 1406 17231
* 829 1406
* 3690 2058
= 22073 10765
refl 22072
law 22075
subst 22074 829 2107 17234 22076
= 1 22073
spec 22058 1406 22059
subst 22078 22072 22064 22079 22076
subst 22069 22072 22070 22077 22080
subst 22069 22070 22041 22071 22081
refl 22065
law 22083
subst 22068 22064 22041 22082 22084
spec 22023 16859 22024
subst 22040 22065 22042 22085 22086
subst 22040 22042 22014 22063 22087
refl 22036
law 22089
subst 22039 22035 22014 22088 22090
* 22032 1
* 17 6179
= 22092 22093
spec 3711 1406 3712
spec 22094 16859 22095
subst 22034 22036 22015 22091 22096
* 16859 22007
* 22032 22009
= 22099 22092
= 22009 1
* 795 1089
= 22102 1
* 2107 142
spec 17230 142 17231
* 3690 795
= 22106 10855
refl 16875
law 22108
subst 22107 829 2107 17234 22109
= 1 22106
spec 22058 142 22059
subst 22111 16875 16866 22112 22109
subst 22103 16875 22104 22110 22113
subst 22103 22104 16859 22105 22114
= 17299 798
refl 16691
law 22117
subst 22116 829 2107 17234 22118
spec 22023 5 22024
subst 22101 16691 16866 22119 22120
subst 22101 16866 16859 22115 22121
refl 22098
law 22123
subst 22100 22007 16859 22122 22124
* 1 22009
= 22010 22126
refl 22008
law 22128
subst 22127 22007 16859 22122 22129
subst 22011 22098 22031 22125 22130
subst 22011 22031 22015 22097 22131
subst 22011 22015 21999 22030 22132
= 249 22010
= 1 22009
refl 22007
law 22136
subst 22135 22007 795 1907 22137
subst 4314 795 22007 22138 4316
subst 22134 22007 795 22139 22129
subst 7125 22008 21999 22133 22140
subst 22006 2058 21999 22141 1907
+ 1749 22002
= 22143 22005
= 1 3578
refl 950
law 22146
subst 22145 950 2294 1907 22147
+ 2924 1749
= 22149 22005
= 1 1501
refl 161
law 22152
subst 22151 161 1075 1907 22153
refl 2881
law 22155
subst 22150 1075 161 22154 22156
subst 22144 2294 950 22148 22157
subst 22004 2881 21999 22142 22158
* 17 22013
* 17 22160
* 17 22161
* 17 22162
* 127 22013
* 127 22164
* 127 22165
* 127 22166
+ 22163 22167
= 1 22003
+ 22167 22163
* 795 22043
* 142 22171
* 142 22172
* 142 22173
* 142 22174
+ 22175 1
+ 1 22175
= 22176 22177
spec 15 22167 1907
spec 22178 22163 22179
+ 22167 21997
+ 22175 22002
= 22182 22176
= 22002 1
* 17 1406
* 17 22185
* 22186 22186
* 17061 17061
= 22188 1
* 22185 22186
* 17 22190
* 17060 17061
* 127 22192
= 22193 400
= 22192 1
* 1406 22186
* 17 22196
* 2058 17061
* 127 22198
= 22199 400
= 22198 1
* 17 22012
* 17 22202
* 142 22203
* 127 22043
* 127 22205
* 795 22206
= 22207 1
* 142 22202
* 17 22209
* 795 22205
* 127 22211
= 22212 400
= 22211 1
* 1094 22012
spec 16972 22012 16973
* 161 22012
* 1501 22043
= 22218 22051
refl 22217
law 22220
subst 22219 161 1094 16966 22221
= 1 22218
spec 16984 22012 16990
subst 22223 22217 22209 22224 22221
subst 22214 22217 22215 22222 22225
subst 22214 22215 22160 22216 22226
refl 22210
law 22228
subst 22213 22209 22160 22227 22229
* 1094 22202
spec 16972 22202 16973
* 161 22202
* 1501 22205
* 1 22205
= 22234 22235
refl 22233
law 22237
subst 22236 161 1094 16966 22238
= 1 22234
spec 16984 22202 16990
subst 22240 22233 22204 22241 22238
subst 22208 22233 22231 22239 22242
subst 22208 22231 22210 22232 22243
subst 22208 22210 22161 22230 22244
* 142 22186
* 142 22246
* 795 17061
* 795 22248
= 22249 798
= 22248 1
* 142 22185
* 17 22252
* 795 17060
* 127 22254
= 22255 400
= 22254 1
* 1094 1406
spec 16972 1406 16973
* 161 1406
* 1501 2058
= 22261 10765
refl 22260
law 22263
subst 22262 161 1094 16966 22264
= 1 22261
spec 16984 1406 16990
subst 22266 22260 22252 22267 22264
subst 22257 22260 22258 22265 22268
subst 22257 22258 22202 22259 22269
refl 22253
law 22271
subst 22256 22252 22202 22270 22272
* 1094 22185
spec 16972 22185 16973
* 161 22185
* 1501 17060
* 1 17060
= 22277 22278
refl 22276
law 22280
subst 22279 161 1094 16966 22281
= 1 22277
spec 16984 22185 16990
subst 22283 22276 22246 22284 22281
subst 22251 22276 22274 22282 22285
subst 22251 22274 22253 22275 22286
subst 22251 22253 22203 22273 22287
refl 22247
law 22289
subst 22250 22246 22203 22288 22290
spec 22023 22186 22024
subst 22201 22247 22204 22291 22292
subst 22201 22204 22161 22245 22293
refl 22197
law 22295
subst 22200 22196 22161 22294 22296
* 17060 1
* 127 6179
= 22298 22299
spec 16956 1406 16957
spec 22300 22186 22301
subst 22195 22197 22162 22297 22302
refl 22191
law 22304
subst 22194 22190 22162 22303 22305
* 17061 1
* 127 22298
= 22307 22308
spec 16956 22185 16957
spec 22309 22186 22310
subst 22189 22191 22163 22306 22311
* 22186 17587
* 17061 17057
= 22314 22307
= 17057 1
= 17117 1
= 17121 400
= 17120 1
spec 16972 142 16973
= 17126 10855
refl 17654
law 22322
subst 22321 161 1094 16966 22323
= 1 17126
spec 16984 142 16990
subst 22325 17654 17649 22326 22323
subst 22319 17654 17600 22324 22327
subst 22319 17600 22185 22320 22328
refl 17650
law 22330
subst 22318 17649 22185 22329 22331
spec 16972 1094 16973
subst 22317 17650 22186 22332 22333
= 17142 6379
refl 17670
law 22336
subst 22335 161 1094 16966 22337
* 1 1501
= 17057 22339
refl 17587
law 22341
subst 22340 161 1094 16966 22342
subst 22316 17670 17645 22338 22343
subst 22316 17645 22186 22334 22344
refl 22313
law 22346
subst 22315 17587 22186 22345 22347
* 1 17057
= 22002 22349
refl 21997
law 22351
subst 22350 17587 22186 22345 22352
subst 22184 22313 22187 22348 22353
subst 22184 22187 22163 22312 22354
refl 22181
law 22356
subst 22183 21997 22163 22355 22357
+ 1 22002
= 22003 22359
= 22001 1
* 127 1406
* 127 22362
* 22363 22363
* 142 2058
* 142 22365
* 22366 22366
= 22367 1
* 22362 22363
* 127 22369
* 22365 22366
* 142 22371
= 22372 831
= 22371 1
* 1406 22363
* 127 22375
* 2058 22366
* 142 22377
= 22378 831
= 22377 1
* 127 22012
* 127 22381
* 142 22382
* 142 22043
* 142 22384
* 795 22385
= 22386 1
* 142 22381
* 127 22388
* 795 22384
* 142 22390
= 22391 831
= 22390 1
* 6297 22012
* 142 798
= 11423 22395
spec 16887 142 16888
spec 22396 22012 22397
* 950 22012
* 3578 22043
= 22400 22051
refl 22399
law 22402
subst 22401 950 6297 11587 22403
= 1 22400
* 3578 1
* 795 831
= 22406 22407
spec 16988 127 16989
spec 22408 22012 22409
subst 22405 22399 22388 22410 22403
subst 22393 22399 22394 22404 22411
subst 22393 22394 22164 22398 22412
refl 22389
law 22414
subst 22392 22388 22164 22413 22415
* 6297 22381
spec 22396 22381 22397
* 950 22381
* 3578 22384
* 1 22384
= 22420 22421
refl 22419
law 22423
subst 22422 950 6297 11587 22424
= 1 22420
spec 22408 22381 22409
subst 22426 22419 22383 22427 22424
subst 22387 22419 22417 22425 22428
subst 22387 22417 22389 22418 22429
subst 22387 22389 22165 22416 22430
* 142 22363
* 142 22432
* 795 22366
* 795 22434
= 22435 798
= 22434 1
* 142 22362
* 127 22438
* 795 22365
* 142 22440
= 22441 831
= 22440 1
* 6297 1406
spec 22396 1406 22397
* 950 1406
* 3578 2058
= 22447 10765
refl 22446
law 22449
subst 22448 950 6297 11587 22450
= 1 22447
spec 22408 1406 22409
subst 22452 22446 22438 22453 22450
subst 22443 22446 22444 22451 22454
subst 22443 22444 22381 22445 22455
refl 22439
law 22457
subst 22442 22438 22381 22456 22458
* 6297 22362
spec 22396 22362 22397
* 950 22362
* 3578 22365
* 1 22365
= 22463 22464
refl 22462
law 22466
subst 22465 950 6297 11587 22467
= 1 22463
spec 22408 22362 22409
subst 22469 22462 22432 22470 22467
subst 22437 22462 22460 22468 22471
subst 22437 22460 22439 22461 22472
subst 22437 22439 22382 22459 22473
refl 22433
law 22475
subst 22436 22432 22382 22474 22476
spec 22023 22363 22024
subst 22380 22433 22383 22477 22478
subst 22380 22383 22165 22431 22479
refl 22376
law 22481
subst 22379 22375 22165 22480 22482
* 22365 1
* 142 6179
= 22484 22485
spec 16887 1406 16888
spec 22486 22363 22487
subst 22374 22376 22166 22483 22488
refl 22370
law 22490
subst 22373 22369 22166 22489 22491
* 22366 1
* 142 22484
= 22493 22494
spec 16887 22362 16888
spec 22495 22363 22496
subst 22368 22370 22167 22492 22497
* 22363 21995
* 22366 22000
= 22500 22493
= 22000 1
* 6297 6297
* 11183 11183
= 22504 1
* 142 6297
* 127 22506
* 795 11183
* 142 22508
= 22509 831
= 22508 1
* 6297 142
spec 22396 142 22397
* 950 142
* 3578 795
= 22515 10855
refl 22514
law 22517
subst 22516 950 6297 11587 22518
= 1 22515
spec 22408 142 22409
subst 22520 22514 22506 22521 22518
subst 22511 22514 22512 22519 22522
subst 22511 22512 22362 22513 22523
refl 22507
law 22525
subst 22510 22506 22362 22524 22526
spec 22396 6297 22397
subst 22505 22507 22363 22527 22528
* 6297 950
* 11183 3578
= 22531 11423
refl 22530
law 22533
subst 22532 950 6297 11587 22534
* 1 3578
= 22000 22536
refl 21995
law 22538
subst 22537 950 6297 11587 22539
subst 22502 22530 22503 22535 22540
subst 22502 22503 22363 22529 22541
refl 22499
law 22543
subst 22501 21995 22363 22542 22544
* 1 22000
= 22001 22546
refl 21996
law 22548
subst 22547 21995 22363 22542 22549
subst 22361 22499 22364 22545 22550
subst 22361 22364 22167 22498 22551
refl 21998
law 22553
subst 22360 21996 22167 22552 22554
subst 22004 22181 22170 22358 22555
subst 22004 22170 22168 22180 22556
subst 22169 21998 22168 22557 22554
* 17 246
* 17 22559
* 127 1407
* 127 22561
+ 22560 22562
* 22563 22013
+ 22562 22013
* 22565 22171
= 22566 1
* 22560 22013
* 22562 22013
+ 22568 22569
* 22562 22171
* 22013 22171
+ 22571 22572
= 22573 1
+ 22163 22569
* 127 22171
* 127 22576
* 127 22577
* 127 22578
+ 22579 22572
+ 22579 1
= 22580 22581
= 22572 1
* 22561 22013
* 127 22584
* 22012 22171
* 142 22586
= 22587 831
= 22586 1
* 1407 22013
* 127 22590
* 1406 22171
* 142 22592
= 22593 831
= 21855 16705
spec 16887 127 16888
spec 22595 22013 22596
refl 22591
law 22598
subst 22594 22590 22165 22597 22599
* 22012 1
* 142 21855
= 22601 22602
spec 16887 1407 16888
spec 22603 22013 22604
subst 22589 22591 22166 22600 22605
refl 22585
law 22607
subst 22588 22584 22166 22606 22608
* 22013 1
* 142 22601
= 22610 22611
spec 16887 22561 16888
spec 22612 22013 22613
subst 22583 22585 22167 22609 22614
refl 22575
law 22616
subst 22582 22569 22167 22615 22617
+ 1 22572
= 22573 22619
= 22571 1
* 22559 22013
* 17 22622
* 22561 22171
* 127 22624
= 22625 400
= 22624 1
* 246 22013
* 17 22628
* 1407 22171
* 127 22630
= 22631 400
spec 16955 22013 16958
refl 22629
law 22634
subst 22632 22628 22161 22633 22635
* 22561 1
* 127 16940
= 22637 22638
spec 16956 246 16957
spec 22639 22013 22640
subst 22627 22629 22162 22636 22641
refl 22623
law 22643
subst 22626 22622 22162 22642 22644
* 22562 1
* 127 22637
= 22646 22647
spec 16956 22559 16957
spec 22648 22013 22649
subst 22621 22623 22163 22645 22650
refl 22570
law 22652
subst 22620 22568 22163 22651 22653
subst 22574 22575 22168 22618 22654
* 22565 1
+ 22646 22610
= 22656 22657
+ 22013 5
* 22659 1
+ 22610 59
= 22660 22661
all 22662
spec 80 22560 1907
spec 22663 22562 22664
spec 22658 22013 22665
subst 22567 22570 22168 22655 22666
* 22563 1942
* 22565 2059
= 22669 22656
refl 22668
law 22671
subst 22670 1942 22013 22025 22672
* 1 2059
= 21993 22674
= 2051 1
+ 22562 22560
+ 22013 1
+ 1 22013
= 22678 22679
spec 15 22562 1907
spec 22680 22560 22681
+ 22562 261
+ 22013 1763
= 22684 22678
spec 16955 246 16958
refl 22683
law 22687
subst 22685 261 22560 22686 22688
+ 1 1763
= 2051 22690
spec 22595 1407 22596
refl 1764
law 22693
subst 22691 1763 22562 22692 22694
subst 22676 22683 22677 22689 22695
subst 22676 22677 22563 22682 22696
* 1764 1942
refl 22698
law 22699
subst 22675 1764 22563 22697 22700
subst 21994 22668 22564 22673 22701
subst 21994 22564 22168 22667 22702
subst 21994 22168 21998 22558 22703
subst 21994 21998 21999 22159 22704
subst 21992 1942 208 1907 22705
mp 21979 21990 22706
mp 1765 1907 22707
intro 22708
gen 22709
mp 21963 21976 22710
intro 22711
dne 22712
mp 264 1907 22713
= 7 22009
imp 22715 89
all 22716
imp 22717 89
= 327 1406
imp 22719 89
all 22720
imp 22721 89
= 327 2058
imp 22723 89
all 22724
imp 22725 89
* 2058 5
= 16638 22727
imp 22728 89
all 22729
imp 22730 89
imp 123 22731
imp 294 22732
imp 22726 22733
= 327 2553
imp 22735 89
all 22736
imp 22737 89
= 16638 10937
imp 22739 89
all 22740
imp 22741 89
imp 123 22742
imp 294 22743
imp 22738 22744
all 22745
spec 16670 1407 16671
spec 22746 1 22747
spec 22734 1 22748
= 143 1406
imp 22750 89
all 22751
imp 22752 89
imp 4384 331
imp 16636 22754
imp 123 331
imp 496 22756
all 22757
spec 140 326 1907
spec 22758 127 22759
spec 22755 1407 22760
spec 1181 127 1907
mp 21971 22762 1907
mp 16632 22761 22763
mp 1003 21973 4453
intro 22765
mp 4440 4450 22766
mp 1009 4439 22767
mp 4402 22768 4458
subst 4396 4397 127 4398 22769
mp 22753 22764 22770
mp 22722 22749 22771
mp 298 22772 21789
mp 107 22773 16731
subst 22718 55 1 5261 22774
subst 201 16940 142 1907 22775
mp 959 22714 22776
intro 22777
mp 2479 1964 22778
intro 22779
mp 2482 1980 22780
intro 22781
mp 2485 21960 22782
intro 22783
mp 21958 21959 22784
intro 22785
mp 21946 21947 22786
intro 22787
intro 22788
= 22007 1
* 1407 0
mul0 1407
law 22792
* 1406 0
= 21855 22794
refl 22791
law 22796
subst 22795 0 1 4716 22797
subst 22790 22791 0 22793 22798
= 1 22007
refl 16940
law 22801
subst 22800 16940 142 1907 22802
subst 4709 16940 0 22799 22803
mp 1940 1907 22804
intro 22805
mp 1941 22806 1907
intro 22807
mp 207 22789 22808
intro 22809
= 161 1
= 831 16695
refl 16693
law 22813
subst 22812 0 5 4732 22814
subst 22811 16693 0 16699 22815
subst 17684 163 795 1907 17686
subst 4728 163 0 22816 22817
mp 2056 1907 22818
intro 22819
mp 2057 22820 1907
intro 22821
mp 260 22810 22822
intro 22823
subst 22812 0 17 17554 22814
subst 16689 16693 0 16699 22825
subst 4772 898 0 22826 16722
mp 2551 1907 22827
intro 22828
mp 2552 22829 1907
intro 22830
mp 258 22824 22831
mp 3209 1907 22832
intro 22833
gen 22834
mp 21844 21932 22835
intro 22836
dne 22837
mp 3183 1907 22838
intro 22839
gen 22840
mp 5415 1907 22841
intro 22842
dne 22843
mp 2495 1907 22844
intro 22845
gen 22846
mp 745 1907 22847
intro 22848
dne 22849
intro 22850
intro 5485
mp 5597 1907 22852
intro 22853
dne 22854
mp 573 22851 22855
intro 22856
mp 5597 1907 17816
intro 22858
dne 22859
mp 746 22857 22860
intro 22861
mp 21809 1907 1907
intro 22863
intro 22864
mp 21811 1907 22865
intro 22866
dne 22867
mp 21809 22862 22868
intro 22869
mp 21811 1907 17824
intro 22871
dne 22872
mp 344 22870 22873
intro 22874
mp 21812 22875 1907
mp 2494 1907 22876
intro 22877
gen 22878
mp 21814 21841 22879
intro 22880
dne 22881
intro 22882
mp 207 22883 2034
intro 22884
intro 22885
intro 22886
intro 22887
gen 22888
gen 22889
gen 22890
mp 1210 21808 22891
intro 22892
intro 5375
gen 22894
mp 1182 22893 22895
intro 22896
spec 3437 1 3438
spec 16819 1 16824
mp 1292 22899 16826
mp 331 22900 5375
mp 298 22898 22901
mp 1321 22902 4716
intro 22903
intro 22904
gen 22905
mp 1180 22897 22906
intro 22907
= 16940 246
imp 22909 89
all 22910
imp 22911 89
* 246 249
= 22913 247
spec 22910 249 1907
* 1407 247
= 22916 1
* 70 70
= 249 246
= 1 163
refl 70
law 22921
subst 22920 70 5 1907 22922
subst 22919 5 70 22923 4319
* 1 246
* 1 22925
= 1 17586
= 17586 1
= 2115 1
* 17 1775
* 1 22930
= 17648 59
= 17647 1
* 1775 17
spec 19025 17 19026
* 70 17
= 17653 1772
refl 22936
law 22938
subst 22937 70 1775 19001 22939
= 1 17653
spec 3710 17 19035
subst 22941 22936 22930 22942 22939
subst 22933 22936 22934 22940 22943
subst 22933 22934 22925 22935 22944
refl 22931
law 22946
subst 22932 22930 22925 22945 22947
spec 19025 1775 19026
subst 22929 22931 22926 22948 22949
* 1775 70
= 17669 19023
refl 22951
law 22953
subst 22952 70 1775 19001 22954
* 1 163
= 17586 22956
refl 22918
law 22958
subst 22957 70 1775 19001 22959
subst 22928 22951 1780 22955 22960
subst 22928 1780 22926 22950 22961
subst 22927 22918 22926 22962 22959
* 1 1775
* 17 22964
* 127 17594
= 22966 1
* 70 1775
* 163 2110
* 1 2110
= 22969 22970
refl 22968
law 22972
subst 22971 70 1775 19001 22973
= 1 22969
spec 3710 1775 19035
subst 22975 22968 22965 22976 22973
subst 22967 22968 1780 22974 22977
subst 22967 1780 22931 22949 22978
subst 22967 22931 22926 22948 22979
* 17 17538
* 127 17558
= 22982 400
= 17558 1
* 1 70
= 17618 59
refl 22985
law 22987
subst 22986 70 1775 19001 22988
* 1775 1
spec 19025 1 19026
* 70 1
= 17625 64
refl 22992
law 22994
subst 22993 70 1775 19001 22995
= 1 17625
spec 3710 1 19035
subst 22997 22992 17538 22998 22995
subst 22984 22992 22990 22996 22999
subst 22984 22990 22985 22991 23000
subst 22984 22985 22964 22989 23001
refl 22981
law 23003
subst 22983 17538 22964 23002 23004
spec 16955 249 16958
subst 22917 22981 22965 23005 23006
subst 22917 22965 22926 22980 23007
subst 22917 22926 22918 22963 23008
subst 22917 22918 247 22924 23009
mp 22914 22915 23010
intro 23011
mp 22912 1907 23012
intro 23013
gen 23014
mp 367 1907 23015
intro 23016
dne 23017
intro 23018
gen 23019
gen 23020
mp 1178 22908 23021
intro 23022
= 831 1239
imp 23024 89
all 23025
imp 23026 89
= 798 6093
imp 23028 89
all 23029
imp 23030 89
= 19047 1239
spec 23029 8 1907
* 795 18
= 23034 1
+ 3690 796
= 23036 1
= 797 143
refl 841
law 23039
subst 23038 831 17 1907 23040
+ 1 796
= 23036 23042
refl 19048
law 23044
subst 23043 829 127 1907 23045
subst 23037 841 1239 23041 23046
* 795 25
+ 3690 798
= 23048 23049
spec 10802 5 10803
spec 23050 1 23051
subst 23035 19048 1239 23047 23052
mp 23032 23033 23053
intro 23054
mp 23031 1907 23055
intro 23056
gen 23057
mp 17792 1907 23058
intro 23059
dne 23060
mp 23027 1907 23061
intro 23062
gen 23063
mp 403 1907 23064
intro 23065
dne 23066
intro 23067
intro 23068
gen 23069
gen 23070
gen 23071
mp 1175 23023 23072
intro 23073
imp 387 1169
all 23075
all 23076
imp 2213 1169
spec 23076 208 1907
spec 23078 1 23079
mp 2209 23080 2217
gen 23081
intro 23082
all 23078
imp 23076 23084
all 23085
imp 2227 1169
all 23087
ind 23076
mp 23088 23089 2259
imp 344 574
imp 23091 89
imp 23092 89
all 23093
spec 610 5 1907
mp 487 23095 1907
= 798 142
imp 23097 89
all 23098
imp 23099 89
* 950 1
= 23101 829
imp 23102 89
all 23103
imp 23104 89
imp 408 23105
= 22057 796
imp 23107 89
all 23108
imp 23109 89
imp 368 23110
all 23111
spec 1060 17 1907
spec 23112 5 23113
spec 23106 1 23114
= 16940 247
imp 23116 89
all 23117
imp 23118 89
imp 23119 408
= 184 795
imp 23121 89
all 23122
imp 23123 89
imp 2264 1169
spec 23125 5 1907
= 7 950
imp 23127 89
all 23128
imp 23129 89
= 25 17
imp 23131 89
all 23132
imp 23133 89
s 4397
+ 23135 1
= 23136 829
imp 23137 89
all 23138
imp 23139 89
imp 136 23140
imp 707 23141
imp 16632 23142
all 16645
spec 16670 17 16671
spec 23144 5 23145
spec 23143 5 23146
mp 16661 23147 17473
imp 1714 89
= 2 17
imp 23150 89
all 23151
imp 23152 89
spec 4446 5 4447
spec 112 5 1907
mp 23153 23154 23155
= 898 1
mul0 17
law 23158
= 400 16693
refl 4838
law 23161
subst 23160 0 5 4732 23162
subst 23157 4838 0 23159 23163
= 1 898
refl 69
law 23166
subst 23165 69 142 1907 23167
subst 4709 69 0 23164 23168
mp 1940 1907 23169
intro 23170
subst 206 0 5 1907 4452
mp 259 23171 23172
intro 23173
mp 23149 23156 23174
mp 294 23148 23175
spec 107 5 1907
mp 23134 23176 23177
subst 23130 3800 5 5855 23178
subst 2245 69 142 1907 23179
mp 23124 23126 23180
spec 23120 1 23181
* 1407 246
* 23183 1
= 23184 22916
imp 23185 89
all 23186
imp 23187 89
= 246 0
imp 23189 89
* 1406 1407
* 23191 1
= 23192 22007
imp 23193 89
all 23194
imp 23195 89
imp 23196 18107
imp 21968 23197
imp 5170 89
* 22009 1
= 23200 22727
imp 23201 89
all 23202
imp 23203 89
imp 23204 368
imp 23199 23205
all 23206
spec 1065 246 1907
spec 23207 247 23208
spec 23198 249 23209
spec 309 17 1907
mp 258 23211 17556
mp 23190 23210 23212
= 23192 5
imp 23214 89
all 23215
imp 23216 89
= 1406 1
= 1 22916
refl 22913
law 23220
subst 23219 22913 22926 23008 23221
subst 22928 22926 22913 23222 22962
= 249 17586
subst 22920 70 127 1907 22922
subst 2459 127 70 23225 16131
subst 23224 70 127 23226 22959
subst 23218 22918 22913 23223 23227
= 11069 1
* 5 246
* 5 23230
= 1 23183
= 23183 1
* 17 1099
* 127 23234
= 23235 1
* 127 1099
* 17 23237
= 23238 70
= 23237 1
* 3686 17
spec 19090 17 19091
* 898 127
= 23243 1772
refl 15781
law 23245
subst 23244 69 3686 3742 23246
= 1 23243
spec 19101 17 19102
subst 23248 15781 15769 23249 23246
subst 23240 15781 23241 23247 23250
subst 23240 23241 23230 23242 23251
refl 15770
law 23253
subst 23239 15769 23230 23252 23254
spec 19090 3686 19091
* 898 1099
* 1 1099
= 23257 23258
refl 15801
law 23260
subst 23259 69 3686 3742 23261
= 1 23257
spec 19101 3686 19102
subst 23263 15801 15765 23264 23261
subst 23236 15801 15851 23262 23265
subst 23236 15851 15770 23256 23266
subst 23236 15770 23231 23255 23267
* 127 246
* 127 23269
= 23270 400
= 23269 1
* 17 898
= 23273 70
refl 15820
law 23275
subst 23274 69 3686 3742 23276
* 3686 5
spec 19090 5 19091
* 898 17
= 23280 1775
refl 15828
law 23282
subst 23281 69 3686 3742 23283
= 1 23280
spec 19101 5 19102
subst 23285 15828 15815 23286 23283
subst 23272 15828 23278 23284 23287
subst 23272 23278 15820 23279 23288
subst 23272 15820 15764 23277 23289
refl 15816
law 23291
subst 23271 15815 15764 23290 23292
spec 16955 247 16958
subst 23233 15816 15765 23293 23294
subst 23233 15765 23231 23268 23295
refl 11142
law 23297
subst 23232 11142 23231 23296 23298
* 1099 1099
= 23300 1
subst 23301 15770 23231 23255 23256
* 1099 898
= 23303 6452
refl 15855
law 23305
subst 23304 69 3686 3742 23306
= 11069 3897
refl 11054
law 23309
subst 23308 69 3686 3742 23310
subst 23229 15855 15851 23307 23311
subst 23229 15851 23231 23302 23312
subst 23229 23231 11142 23299 23313
= 249 11069
subst 2608 142 69 23168 3922
subst 23315 69 142 23316 23310
subst 5172 11054 11142 23314 23317
subst 2784 1406 11142 23318 1907
subst 23217 1407 22913 23228 23319
mp 23188 23213 23320
mp 1167 23182 23321
mp 368 23115 23322
subst 4815 69 142 1907 23323
subst 21427 70 127 1907 23324
mp 23100 1907 23325
intro 23326
gen 23327
mp 5461 1907 23328
intro 23329
dne 23330
intro 23331
= 21855 1407
imp 23333 89
all 23334
imp 23335 89
= 400 2058
imp 23337 89
all 23338
imp 23339 89
= 6179 5
imp 23341 89
all 23342
imp 23343 89
imp 23344 408
imp 23340 23345
imp 368 21385
imp 17793 23347
all 23348
spec 412 5 1907
spec 23349 1407 23350
spec 23346 246 23351
= 400 796
imp 23353 89
all 23354
imp 23355 89
imp 1070 23356
spec 17799 127 17800
spec 23357 127 23358
mp 5416 23359 1907
mp 5547 23352 23360
mp 23336 23361 1907
mp 5448 17784 23362
mp 5462 23332 23363
mp 856 1907 23364
intro 23365
gen 23366
mp 572 1907 23367
intro 23368
dne 23369
intro 23370
mp 23091 1907 22852
intro 23372
dne 23373
mp 573 23371 23374
intro 23375
mp 23091 1907 17824
intro 23377
dne 23378
mp 344 23376 23379
intro 23380
mp 23092 23381 1907
mp 404 1907 23382
intro 23383
gen 23384
mp 23094 23096 23385
intro 23386
dne 23387
mp 368 1907 23388
intro 23389
subst 578 5 51 1907 4731
spec 97 1 1907
subst 335 51 5 23391 23392
mp 368 1907 23393
intro 23394
mp 487 23390 23395
intro 23396
dne 23397
mp 368 1907 23398
intro 23399
= 48 247
imp 23401 89
all 23402
imp 23403 89
= 4836 1
spec 366 0 1907
= 4838 1
spec 311 1 1907
mp 307 23408 1907
subst 338 1 0 23409 4715
subst 23407 0 1 23410 4848
mp 23405 23406 23411
intro 23412
intro 23413
spec 363 249 1907
mp 23404 23415 1907
mp 307 23414 23416
intro 23417
subst 1466 247 0 4734 1907
mp 23404 23418 23419
mp 368 1907 23420
intro 23421
mp 260 23400 23422
intro 23423
dne 23424
intro 23425
gen 23426
intro 23427
imp 897 1169
spec 23429 1 1907
mp 687 23430 2391
intro 23431
gen 23432
mp 23076 23428 23433
intro 23434
gen 23435
intro 23436
gen 23437
mp 23086 23090 23438
mp 23077 23083 23439
mp 1170 23074 23440
intro 23441
imp 1103 335
imp 335 1103
imp 23444 89
imp 23443 23445
= 59 6297
imp 23447 89
all 23448
imp 23449 89
imp 23450 573
imp 573 23450
imp 23452 89
imp 23451 23453
imp 23454 89
imp 5390 23455
imp 4815 746
imp 746 4815
imp 23458 89
imp 23457 23459
imp 23460 89
imp 1137 23461
all 23462
spec 1149 5 1907
spec 23463 17 23464
spec 23456 1 23465
mp 1153 23466 1907
mp 23443 1907 1907
intro 23468
intro 23469
mp 23446 23467 23470
intro 23471
dne 23472
subst 368 69 3686 3742 1907
mp 1103 23473 23474
intro 23475
mp 1154 1907 23476
subst 23165 69 3686 3742 23167
spec 5467 17 5469
mp 335 23479 1907
subst 368 3686 69 23478 23480
intro 23481
mp 1155 23477 23482
intro 23483
intro 23484
gen 23485
gen 23486
gen 23487
mp 1162 23442 23488
intro 23489
spec 53 17 1907
= 59 163
imp 23492 89
all 23493
imp 23494 89
imp 573 1122
imp 335 23496
all 23497
imp 23498 89
imp 1118 23499
imp 23500 89
imp 23501 89
imp 97 23502
imp 23503 89
= 55 127
imp 23505 89
all 23506
imp 23507 89
imp 746 1122
imp 573 23509
all 23510
imp 23511 89
imp 23508 23512
imp 23513 89
imp 23514 89
imp 1118 23515
imp 23516 89
= 59 9807
imp 23518 89
all 23519
imp 23520 89
imp 3389 23521
imp 4815 23522
imp 23517 23523
= 55 142
imp 23525 89
all 23526
imp 23527 89
imp 869 1122
imp 746 23529
all 23530
imp 23531 89
imp 23528 23532
imp 23533 89
imp 23534 89
imp 23508 23535
imp 23536 89
= 59 5875
imp 23538 89
all 23539
imp 23540 89
imp 1098 23541
imp 1103 23542
imp 23537 23543
all 23544
imp 1079 746
imp 869 23546
all 23547
imp 23548 89
imp 1070 23549
imp 23550 89
imp 23551 89
imp 1074 23552
imp 23553 89
imp 1093 1103
imp 1098 23555
imp 23554 23556
all 23557
all 23558
spec 1110 1 1907
spec 1109 5 23560
spec 23559 51 23561
spec 23545 17 23562
spec 23524 1 23563
spec 1133 1 1907
spec 1132 5 23565
mp 1137 23566 1907
mp 23504 23564 23567
= 1775 70
spec 23493 17 1907
subst 22920 70 1775 19001 22922
mp 23569 23570 23571
intro 23572
mp 23495 23568 23573
mp 1141 23574 1907
subst 368 5875 17 23491 23575
intro 23576
mp 1142 1907 23577
spec 5561 5 5562
mp 573 23579 1907
intro 23580
mp 1143 23578 23581
intro 23582
intro 23583
gen 23584
gen 23585
gen 23586
mp 1150 23490 23587
intro 23588
spec 97 5 1907
mp 1118 1907 23590
mp 97 1907 23392
spec 1113 1 1907
spec 1112 51 23593
mp 336 23594 5382
intro 23595
intro 23596
gen 23597
mp 1125 23592 23598
intro 23599
mp 1128 23591 23600
intro 23601
intro 23602
gen 23603
gen 23604
mp 1134 23589 23605
intro 23606
subst 408 5 1 1907 17903
intro 23608
gen 23609
gen 23610
mp 1114 23607 23611
intro 23612
= 59 6376
imp 23614 89
all 23615
imp 23616 89
= 59 3643
imp 23618 89
all 23619
imp 23620 89
= 59 11184
imp 23622 89
all 23623
imp 23624 89
imp 23625 335
imp 23621 23626
all 23627
imp 23628 89
imp 23617 23629
imp 23630 89
imp 23631 89
imp 17494 23632
imp 23633 89
imp 23634 89
all 23635
= 59 17028
imp 23637 89
all 23638
imp 23639 89
imp 23640 747
all 23641
imp 23642 89
imp 335 23643
imp 23644 89
imp 23645 89
imp 23621 23646
imp 23647 89
imp 23648 89
all 23649
imp 23650 89
spec 1051 2107 1907
spec 23651 2110 23652
= 70 6297
imp 23654 89
all 23655
imp 23656 89
= 400 6376
imp 23658 89
all 23659
imp 23660 89
= 400 3598
imp 23662 89
all 23663
imp 23664 89
mp 23631 1907 1907
intro 23666
intro 23667
mp 23633 1907 23668
intro 23669
dne 23670
mp 23628 1907 1907
intro 23672
intro 23673
mp 23630 23671 23674
intro 23675
dne 23676
spec 23627 17 23677
= 1089 1089
spec 23663 795 1907
refl 1089
law 23681
mp 23679 23680 23682
intro 23683
mp 23665 23678 23684
= 1094 1094
spec 23659 142 1907
refl 1094
law 23688
mp 23686 23687 23689
intro 23690
mp 23661 23685 23691
= 400 11183
imp 23693 89
all 23694
imp 23695 89
= 70 11183
imp 23697 89
all 23698
imp 23699 89
imp 408 21385
imp 856 23701
= 798 17
imp 23703 89
all 23704
imp 23705 89
imp 368 17939
imp 23706 23707
all 23708
spec 412 17 1907
spec 23709 5 23710
spec 23702 6297 23711
= 400 11184
imp 23713 89
all 23714
imp 23715 89
= 400 3643
imp 23717 89
all 23718
imp 23719 89
= 59 11347
imp 23721 89
all 23722
imp 23723 89
imp 23724 573
imp 23640 23725
= 70 11184
imp 23727 89
all 23728
imp 23729 89
all 23726
imp 23731 89
imp 23730 23732
= 70 3643
imp 23734 89
all 23735
imp 23736 89
imp 23733 89
imp 23738 89
imp 23737 23739
mp 23738 1907 1907
intro 23741
intro 23742
mp 23740 1907 23743
intro 23744
dne 23745
mp 23731 1907 1907
intro 23747
intro 23748
mp 23733 23746 23749
intro 23750
dne 23751
spec 23726 17 23752
mp 23720 23753 1907
mp 23716 23754 1907
mp 404 23712 23755
= 59 11268
imp 23757 89
all 23758
imp 23759 89
= 3724 1369
imp 23761 89
all 23762
imp 23763 89
imp 368 23764
all 23765
spec 1060 127 1907
spec 23766 1 23767
spec 23111 142 23768
imp 2515 1079
imp 2561 23770
= 798 1075
imp 23772 89
all 23773
imp 23774 89
all 23771
imp 23776 89
imp 23775 23777
= 798 2294
imp 23779 89
all 23780
imp 23781 89
imp 23778 89
imp 23783 89
imp 23782 23784
mp 23783 1907 1907
intro 23786
intro 23787
mp 23785 1907 23788
intro 23789
dne 23790
mp 23776 1907 1907
intro 23792
intro 23793
mp 23778 23791 23794
intro 23795
dne 23796
spec 23771 1 23797
= 16882 3643
imp 23799 89
all 23800
imp 23801 89
imp 23110 368
imp 1941 23803
imp 23764 368
imp 2057 23805
all 23806
spec 1065 127 1907
spec 23807 1 23808
spec 23804 1075 23809
mp 1762 23810 1907
subst 16710 400 5 1907 16712
mp 23737 1907 1907
intro 23813
intro 23814
mp 23740 1907 23815
intro 23816
dne 23817
subst 23640 5 400 23812 23818
mp 23802 23811 23819
mp 2515 23798 23820
= 16882 11184
imp 23822 89
all 23823
imp 23824 89
spec 23804 795 23809
mp 1762 23826 1907
mp 23730 1907 1907
intro 23828
intro 23829
mp 23733 23746 23830
intro 23831
dne 23832
subst 23724 5 400 23812 23833
mp 23825 23827 23834
mp 1079 23821 23835
mp 869 23769 23836
subst 23760 400 5 1907 23837
mp 23700 23756 23838
mp 23696 1907 23839
intro 23840
gen 23841
mp 407 23692 23842
intro 23843
dne 23844
mp 23657 1907 23845
intro 23846
gen 23847
mp 23636 23653 23848
intro 23849
dne 23850
mp 1103 1907 23851
intro 23852
= 1 1099
spec 49 17 1907
subst 1773 0 5 4732 23855
refl 3686
law 23857
subst 23854 3686 0 23856 23858
spec 102 1 1907
subst 368 0 3686 23859 23860
mp 1103 1907 23861
intro 23862
mp 260 23853 23863
intro 23864
dne 23865
intro 23866
intro 23867
intro 23868
gen 23869
gen 23870
gen 23871
gen 23872
gen 23873
mp 1111 23613 23874
intro 23875
spec 402 1 1907
mp 1762 16907 1907
= 163 17
* 163 208
= 23880 235
* 161 208
* 127 208
= 23882 23883
= 161 127
imp 23884 23885
* 1501 208
= 23887 236
= 1501 5
imp 23888 23889
all 23890
spec 244 163 1907
spec 23891 17 23892
spec 23886 1 23893
= 17631 400
* 161 795
= 23896 1
* 950 5
* 3578 17
= 23899 1
subst 23900 161 1094 16966 1907
* 5 6297
= 1 23899
* 11183 17
= 23904 1
* 127 2107
* 142 1089
= 23907 1
* 2110 142
spec 17604 142 17605
* 163 142
= 23896 10855
refl 23911
law 23913
subst 23912 163 2110 6594 23914
= 1 23896
spec 17633 142 17634
subst 23916 23911 23906 23917 23914
subst 23908 23911 23909 23915 23918
subst 23908 23909 23902 23910 23919
* 127 829
* 142 3690
= 23922 831
refl 23921
law 23924
subst 23923 829 2107 17234 23925
spec 22396 5 22397
subst 23905 23921 23906 23926 23927
subst 23905 23906 23902 23920 23928
= 23899 1775
refl 23898
law 23931
subst 23930 950 6297 11587 23932
subst 23900 6456 23902 23929 23933
subst 23903 23898 23902 23934 23932
subst 23897 23909 23902 23910 23915
subst 23897 23902 23898 23935 23936
subst 23897 23898 1094 23901 23937
subst 23895 142 208 1907 23938
mp 23881 23894 23939
mp 23879 1907 23940
intro 23941
gen 23942
mp 16906 23878 23943
intro 23944
dne 23945
mp 365 23877 23946
intro 23947
mp 404 1907 23948
intro 23949
gen 23950
mp 1056 1907 23951
intro 23952
dne 23953
intro 23954
intro 23955
gen 23956
gen 23957
gen 23958
mp 1066 23876 23959
intro 23960
= 23101 161
imp 23962 89
all 23963
imp 23964 89
spec 23963 1 1907
= 23898 1
* 142 163
= 23968 831
refl 19100
law 23970
subst 23969 70 5 1907 23971
= 1 23968
= 23968 1
* 127 1775
* 142 2110
= 23976 1
* 5 950
= 23978 59
refl 3897
law 23980
subst 23979 898 1099 17705 23981
* 1772 17
spec 16871 17 16872
* 400 17
* 829 127
= 23986 1772
refl 23985
law 23988
subst 23987 400 1772 16877 23989
= 1 23986
spec 16883 17 16889
subst 23991 23985 23975 23992 23989
subst 23977 23985 23983 23990 23993
subst 23977 23983 3897 23984 23994
subst 23977 3897 23258 23982 23995
subst 23969 70 1775 19001 23971
subst 23974 23975 23258 23996 23997
subst 23973 19100 23258 23998 23971
= 6456 1
* 17 1772
= 23906 1
* 1775 127
spec 19025 127 19026
* 70 127
= 23911 6591
refl 24005
law 24007
subst 24006 70 1775 19001 24008
= 1 23911
spec 3710 127 19035
subst 24010 24005 24001 24011 24008
subst 24002 24005 24003 24009 24012
subst 24002 24003 23258 24004 24013
= 23921 400
refl 19089
law 24016
subst 24015 400 1772 16877 24017
spec 17701 1 17702
subst 24000 19089 24001 24018 24019
subst 24000 24001 23258 24014 24020
= 23898 64
refl 1053
law 24023
subst 24022 898 1099 17705 24024
subst 23967 6452 23258 24021 24025
subst 23967 23258 19100 23999 24026
subst 23967 19100 163 23972 24027
mp 1054 23966 24028
intro 24029
mp 23965 1907 24030
intro 24031
gen 24032
mp 367 1907 24033
intro 24034
dne 24035
intro 24036
gen 24037
gen 24038
gen 24039
mp 1061 23961 24040
intro 24041
imp 869 747
all 24043
imp 24044 89
imp 335 24045
imp 24046 89
imp 24047 89
imp 746 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
imp 16809 24053
= 25 142
imp 24055 89
all 24056
imp 24057 89
imp 24058 1046
all 24059
spec 1049 5 1907
spec 24060 5 24061
spec 24054 1 24062
mp 23134 24063 23177
gen 24064
gen 24065
mp 1052 24042 24066
intro 24067
= 25 462
imp 24069 89
all 24070
imp 24071 89
imp 24072 1046
all 24073
all 24074
imp 1049 24075
all 24076
= 25 0
imp 24078 89
all 24079
imp 24080 89
imp 24081 1046
all 24082
all 24083
ind 1049
imp 573 649
all 24086
imp 24087 89
imp 92 24088
imp 24089 89
imp 24090 89
imp 335 24091
imp 24092 89
spec 1044 1 1907
imp 573 573
imp 335 24095
all 24096
imp 24097 89
imp 17898 24098
imp 24099 89
imp 24100 89
imp 368 24101
imp 24102 89
spec 647 5 1907
mp 24081 24104 1907
subst 578 5 0 24105 4731
spec 657 1 1907
subst 24103 0 5 24106 24107
mp 24093 24094 24108
intro 24109
intro 24110
gen 24111
gen 24112
mp 24084 24085 24113
imp 257 338
= 708 17
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
imp 687 24120
imp 24121 89
imp 707 24122
imp 24123 89
imp 24115 24124
imp 24125 89
imp 24126 89
all 24127
spec 740 5 3186
imp 1033 89
all 24130
imp 24131 89
imp 886 89
all 24133
= 8 142
imp 24135 89
all 24136
imp 24137 89
= 25 795
imp 24139 89
all 24140
imp 24141 89
imp 24142 1046
= 25 1075
imp 24144 89
all 24145
imp 24146 89
imp 24147 1046
all 24148
spec 24149 1 1907
spec 24143 17 24150
= 7 502
imp 24152 89
all 24153
imp 24154 89
spec 288 1 1907
spec 287 127 24156
= 128 502
imp 24158 89
all 24159
imp 24160 89
spec 16622 462 16623
mp 24123 1907 1907
intro 24163
intro 24164
mp 24125 1907 24165
intro 24166
dne 24167
imp 1649 89
= 2 127
imp 24170 89
all 24171
imp 24172 89
spec 4446 17 4447
spec 112 17 1907
mp 24173 24174 24175
subst 206 0 17 1907 4452
mp 257 1907 24177
intro 24178
mp 24169 24176 24179
mp 707 24168 24180
mp 687 1907 1907
intro 24182
intro 24183
mp 24121 24181 24184
intro 24185
dne 24186
mp 687 24162 24187
mp 24161 24188 1907
mp 24155 24157 24189
mp 24138 24151 24190
imp 1079 870
all 24192
imp 24193 89
imp 746 24194
imp 24195 89
imp 24196 89
imp 869 24197
imp 24198 89
imp 24199 89
all 24200
imp 24201 89
spec 24200 1 1907
= 17 127
imp 1940 24204
+ 798 127
= 24206 142
imp 24207 89
all 24208
imp 24209 89
imp 24210 89
imp 949 24211
imp 24212 89
imp 4406 24213
imp 24214 89
imp 24205 24215
imp 24216 89
imp 1079 335
imp 746 24218
all 24219
imp 24220 89
imp 869 24221
imp 24222 89
imp 24223 89
imp 573 24224
imp 24225 89
imp 24226 24199
imp 24217 24227
imp 2056 1413
= 184 1075
imp 24230 89
all 24231
imp 24232 89
+ 1371 17
= 24234 795
imp 24235 89
all 24236
imp 24237 89
imp 24238 89
imp 24233 24239
imp 24240 89
imp 4418 24241
imp 24242 89
imp 24229 24243
imp 24244 89
imp 2515 335
imp 573 24246
all 24247
imp 24248 89
imp 1079 24249
imp 24250 89
imp 24251 89
imp 335 24252
imp 24253 89
imp 2515 24218
all 24255
imp 24256 89
imp 869 24257
imp 24258 89
imp 24259 89
imp 1079 24260
imp 24261 89
imp 24254 24262
imp 24245 24263
all 24264
imp 2551 1004
= 290 2294
imp 24267 89
all 24268
imp 24269 89
= 184 2294
imp 24271 89
all 24272
imp 24273 89
+ 3858 17
= 24275 127
imp 24276 89
all 24277
imp 24278 89
imp 24279 89
imp 24274 24280
imp 24281 89
imp 24270 24282
imp 24283 89
imp 24266 24284
imp 24285 89
imp 2561 335
imp 573 24287
all 24288
imp 24289 89
imp 2515 24290
imp 24291 89
imp 24292 89
imp 335 24293
imp 24294 89
imp 2561 756
all 24296
imp 24297 89
imp 573 24298
imp 24299 89
imp 24300 89
imp 2515 24301
imp 24302 89
imp 24295 24303
imp 24286 24304
all 24305
all 24306
spec 1038 127 1907
spec 24307 17 24308
spec 24265 5 24309
spec 24228 1 24310
mp 1025 24311 1907
mp 886 24312 1907
mp 1033 24203 24313
intro 24314
mp 24202 1907 24315
intro 24316
gen 24317
mp 24134 24191 24318
intro 24319
dne 24320
mp 24132 1907 24321
intro 24322
gen 24323
mp 24128 24129 24324
intro 24325
dne 24326
mp 1046 1907 24327
intro 24328
subst 24103 0 5 4732 24107
mp 24093 24094 24330
intro 24331
mp 1046 1907 24332
intro 24333
mp 260 24329 24334
intro 24335
dne 24336
intro 24337
gen 24338
gen 24339
intro 24340
gen 24341
mp 24077 24114 24342
mp 1050 24068 24343
intro 24344
imp 869 24218
all 24346
imp 24347 89
imp 869 24348
imp 24349 89
imp 24350 89
imp 746 24351
imp 24352 89
imp 24353 24199
imp 1079 747
all 24355
imp 24356 89
imp 335 24357
imp 24358 89
imp 24359 89
imp 869 24360
imp 24361 89
imp 573 24218
all 24363
imp 24364 89
imp 869 24365
imp 24366 89
imp 24367 89
imp 335 24368
imp 24369 89
imp 24362 24370
all 24371
spec 767 17 1907
spec 24372 127 24373
spec 24354 1 24374
= 807 21185
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
all 24380
imp 24381 89
+ 795 1371
= 18955 24383
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
imp 24226 24353
imp 24390 24391
+ 795 3727
= 24393 18856
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
all 24398
imp 24399 89
imp 869 24246
all 24401
imp 24402 89
imp 1079 24403
imp 24404 89
imp 24405 89
imp 746 24406
imp 24407 89
imp 24408 24254
imp 24400 24409
all 24410
+ 142 3976
= 24412 18737
imp 24413 89
all 24414
imp 24415 89
imp 24416 89
all 24417
imp 24418 89
imp 746 24287
all 24420
imp 24421 89
imp 2515 24422
imp 24423 89
imp 24424 89
imp 573 24425
imp 24426 89
imp 24427 24295
imp 24419 24428
all 24429
all 24430
spec 891 127 1907
spec 24431 5 24432
spec 24411 17 24433
spec 24392 1 24434
imp 1940 702
+ 798 5
= 24437 142
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
imp 959 24442
imp 24443 89
imp 4406 24444
imp 24445 89
imp 24436 24446
imp 24447 89
= 21194 24383
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
all 24453
imp 24454 89
imp 24448 24455
+ 1075 400
= 783 24457
imp 24458 89
all 24459
imp 24460 89
imp 24461 89
all 24462
imp 24463 89
imp 2471 24464
all 24465
spec 1001 17 1907
spec 24466 127 24467
spec 24456 5 24468
mp 1025 24469 1907
mp 24382 24435 24470
mp 886 24471 1907
mp 878 24375 24472
intro 24473
intro 24474
gen 24475
gen 24476
gen 24477
gen 24478
mp 1039 24345 24479
intro 24480
imp 257 206
+ 163 1
= 24483 142
imp 24484 89
imp 897 24485
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 707 24490
imp 24491 89
imp 24482 24492
imp 24493 89
imp 24494 89
all 24495
imp 20245 89
all 24497
imp 24498 89
imp 294 24499
imp 24500 89
imp 916 24501
imp 24502 89
imp 24503 89
all 24504
imp 24505 89
spec 924 17 1907
spec 24506 5 24507
+ 795 831
= 830 24509
imp 24510 89
all 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
spec 24514 1 1907
+ 5 70
+ 127 4838
= 24518 24519
spec 993 0 1907
= 783 1
+ 163 17
= 24523 1
+ 142 16693
= 1 24525
= 24525 1
add0 127
law 24528
= 24525 143
refl 24519
law 24531
subst 24530 4838 0 23159 24532
subst 24527 21473 127 24529 24533
subst 24526 24519 127 24534 24532
imp 257 5053
+ 400 17
= 24537 142
imp 24538 89
all 24539
imp 24540 89
imp 24541 89
imp 1279 24542
imp 24543 89
imp 707 24544
imp 24545 89
imp 24536 24546
imp 24547 89
imp 1003 259
= 162 795
imp 24550 89
imp 959 24551
imp 24552 89
imp 24553 89
all 24554
imp 24555 89
imp 1009 24556
imp 24557 89
imp 24549 24558
imp 24559 89
imp 1003 2459
+ 831 5
= 24562 795
imp 24563 89
all 24564
imp 24565 89
imp 24566 89
imp 897 24567
imp 24568 89
imp 1009 24569
imp 24570 89
imp 24561 24571
imp 24572 89
imp 24573 24484
imp 24560 24574
imp 1940 259
+ 3690 1
= 24577 1075
imp 24578 89
imp 2264 24579
imp 24580 89
imp 24581 89
all 24582
imp 24583 89
imp 4406 24584
imp 24585 89
imp 24576 24586
imp 24587 89
imp 1940 2608
= 24437 1075
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
imp 959 24594
imp 24595 89
imp 4406 24596
imp 24597 89
imp 24589 24598
imp 24599 89
imp 24600 961
imp 24588 24601
all 24602
= 899 2294
imp 24604 89
imp 897 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 707 24610
imp 24611 89
imp 893 24612
imp 24613 89
imp 257 4314
= 708 2294
imp 24616 89
all 24617
imp 24618 89
imp 24619 89
imp 687 24620
imp 24621 89
imp 707 24622
imp 24623 89
imp 24615 24624
imp 24625 89
= 688 1075
imp 24626 24627
imp 24614 24628
all 24629
all 24630
spec 989 127 1907
spec 24631 17 24632
spec 24603 1 24633
spec 24575 5 24634
mp 24494 24635 1907
mp 24548 24636 1907
subst 24524 127 24519 24535 24637
+ 1775 5
= 1 24523
= 24523 42
refl 726
law 24642
subst 24641 70 1775 19001 24643
subst 24640 726 24639 24644 24643
+ 5 1775
spec 15 5 1907
spec 21162 1775 24647
= 783 25
refl 24518
law 24650
subst 24649 70 1775 19001 24651
subst 24522 24646 24639 24648 24652
subst 24522 24639 726 24645 24653
subst 24522 726 24519 24638 24654
mp 24520 24521 24655
intro 24656
mp 995 24517 24657
intro 24658
mp 24516 1907 24659
intro 24660
gen 24661
mp 24496 24508 24662
intro 24663
dne 24664
intro 24665
gen 24666
gen 24667
gen 24668
mp 1002 24481 24669
intro 24670
imp 1003 257
= 16776 795
imp 24673 89
imp 959 24674
imp 24675 89
imp 24676 89
all 24677
imp 24678 89
imp 1009 24679
imp 24680 89
imp 24672 24681
imp 24682 89
imp 24573 903
imp 24683 24684
imp 1009 24685
imp 24600 964
imp 24588 24687
imp 4406 24688
all 24689
imp 24627 89
imp 687 24691
imp 24692 89
imp 24626 24693
imp 24614 24694
imp 707 24695
all 24696
all 24697
spec 983 127 1907
spec 24698 17 24699
spec 24690 5 24700
spec 24686 1 24701
mp 707 24702 24180
mp 910 24703 1907
mp 719 24704 1907
mp 689 1907 1907
intro 24706
intro 24707
mp 691 24705 24708
intro 24709
dne 24710
mp 689 1907 24711
intro 24712
+ 898 5
= 24714 1
mp 703 1907 1907
intro 24716
intro 24717
mp 718 1907 24718
intro 24719
dne 24720
mp 257 24721 1907
spec 3 1 1907
= 24714 13
spec 49 5 1907
= 898 1775
subst 24726 17 0 1907 23167
subst 23157 4871 0 24725 24727
refl 688
law 24729
subst 24724 69 0 24728 24730
subst 24715 2 1 24723 24731
subst 24715 1 127 24722 24732
mp 689 1907 24733
intro 24734
mp 258 24713 24735
intro 24736
dne 24737
intro 24738
intro 24739
gen 24740
gen 24741
gen 24742
gen 24743
mp 990 24671 24744
intro 24745
mp 907 1907 1907
intro 24747
intro 24748
mp 909 1907 24749
intro 24750
dne 24751
mp 707 24752 1907
= 24714 142
imp 24754 89
imp 1013 24755
imp 24756 89
= 1014 795
imp 24758 89
all 24759
imp 24760 89
imp 24761 89
imp 1013 24762
imp 24763 89
imp 949 24759
imp 24765 89
= 16785 1075
imp 24767 89
imp 2264 24768
imp 24769 89
imp 1004 89
imp 5248 24771
+ 950 5
= 24773 795
imp 24774 89
imp 23124 24775
imp 24776 89
= 543 1075
imp 24778 89
all 24779
imp 24780 89
+ 3578 17
= 24782 1075
imp 24783 89
imp 24781 24784
imp 24785 89
+ 796 1
= 24787 1075
imp 24788 89
imp 2264 24789
imp 24790 89
= 142 5
imp 24792 967
imp 24793 89
imp 24791 24794
imp 24786 24795
= 503 2294
imp 24797 89
all 24798
imp 24799 89
+ 3580 127
= 24801 2294
imp 24802 89
imp 24800 24803
imp 24804 89
+ 1369 1
= 24806 2294
imp 24807 89
imp 2298 24808
imp 24809 89
= 795 5
imp 24811 21467
imp 24812 89
imp 24810 24813
imp 24805 24814
all 24815
= 543 2557
imp 24817 89
all 24818
imp 24819 89
+ 17584 17
= 24821 2557
imp 24822 89
imp 24820 24823
imp 24824 89
+ 3727 1
= 24826 2557
imp 24827 89
imp 3191 24828
imp 24829 89
= 1075 5
imp 24831 967
imp 24832 89
imp 24830 24833
imp 24825 24834
all 24835
all 24836
= 543 2883
imp 24838 89
all 24839
imp 24840 89
* 2557 127
+ 24842 17
= 24843 2883
imp 24844 89
imp 24841 24845
imp 24846 89
+ 3976 1
= 24848 2883
imp 24849 89
imp 3331 24850
imp 24851 89
imp 24852 969
imp 24847 24853
all 24854
all 24855
all 24856
= 951 2927
imp 24858 89
imp 949 24859
imp 24860 89
= 960 2927
imp 24862 89
imp 959 24863
imp 24864 89
imp 24865 969
imp 24861 24866
all 24867
all 24868
all 24869
all 24870
spec 976 795 1907
spec 24871 142 24872
spec 24857 127 24873
spec 24837 5 24874
spec 24816 1 24875
spec 24796 17 24876
mp 24777 24877 1907
mp 24766 24878 1907
mp 1004 1907 1907
intro 24880
intro 24881
mp 24772 24879 24882
intro 24883
dne 24884
subst 24770 5 17 24885 1907
intro 24886
mp 949 1907 1907
mp 24758 24888 1907
intro 24889
mp 24766 24887 24890
mp 955 1907 24891
intro 24892
gen 24893
mp 24760 1907 24894
intro 24895
dne 24896
intro 24897
mp 24761 1907 1907
intro 24899
intro 24900
mp 24763 1907 24901
intro 24902
dne 24903
mp 24761 24898 24904
intro 24905
mp 1013 1907 1907
intro 24907
intro 24908
mp 24763 1907 24909
intro 24910
dne 24911
mp 1013 24906 24912
intro 24913
imp 1003 1413
imp 1009 24764
imp 24916 89
imp 24915 24917
mp 24916 1907 1907
intro 24919
intro 24920
mp 24918 1907 24921
intro 24922
dne 24923
mp 1009 24924 1907
mp 24764 24914 24925
intro 24926
mp 900 1907 1907
intro 24928
intro 24929
mp 902 1907 24930
intro 24931
dne 24932
mp 900 24927 24933
intro 24934
mp 897 1907 1907
intro 24936
intro 24937
mp 902 1907 24938
intro 24939
dne 24940
mp 897 24935 24941
intro 24942
mp 903 24943 1907
mp 24757 1907 24944
intro 24945
gen 24946
mp 905 24753 24947
intro 24948
dne 24949
intro 24950
intro 24951
intro 24952
gen 24953
gen 24954
gen 24955
gen 24956
mp 984 24746 24957
intro 24958
spec 659 142 1907
= 290 462
imp 24961 89
all 24962
imp 24963 89
= 290 502
imp 24965 89
all 24966
imp 24967 89
imp 21154 298
imp 24968 24969
spec 16822 183 16823
spec 24970 142 24971
imp 112 664
spec 190 0 1907
spec 24973 17 24974
mp 24173 24975 24175
mp 24964 24972 24976
intro 24888
intro 24978
mp 954 1907 24979
intro 24980
dne 24981
mp 949 24977 24982
mp 4406 24960 24983
= 142 17
imp 965 89
imp 24985 24986
imp 24987 89
= 503 6
imp 24989 89
all 24990
imp 24991 89
* 208 142
+ 24993 127
= 24994 1075
imp 24995 89
imp 24992 24996
imp 24997 89
* 208 17
+ 24999 5
= 25000 1075
imp 25001 89
imp 188 25002
imp 25003 89
= 128 795
imp 25005 89
all 25006
imp 25007 89
= 4380 127
imp 25009 89
all 25010
imp 25011 89
= 8 1075
imp 25013 89
all 25014
imp 25015 89
imp 25016 4709
imp 5725 25017
spec 229 142 1907
spec 25018 17 25019
= 543 183
imp 25021 89
all 25022
imp 25023 89
* 6 127
+ 25025 17
= 25026 2294
+ 58 142
= 25028 2294
imp 25029 24138
imp 25027 25030
imp 25024 25031
= 503 462
imp 25033 89
all 25034
imp 25035 89
* 183 5
+ 25037 127
= 25038 2557
* 183 1
+ 25040 795
= 25041 2557
imp 25042 219
imp 25039 25043
imp 25036 25044
all 25045
= 4342 502
imp 25047 89
all 25048
imp 25049 89
* 462 5
+ 25051 142
= 25052 2883
+ 670 17
= 25054 2883
imp 25055 219
imp 25053 25056
imp 25050 25057
all 25058
all 25059
= 932 2927
= 935 2927
imp 25062 219
imp 25061 25063
imp 930 25064
all 25065
all 25066
all 25067
= 932 4142
= 935 4142
imp 25070 219
imp 25069 25071
imp 930 25072
all 25073
all 25074
all 25075
all 25076
spec 944 1075 1907
spec 25077 1 25078
spec 25068 5 25079
spec 25060 127 25080
spec 25046 17 25081
spec 25032 142 25082
mp 188 25083 1907
mp 25001 25084 1907
mp 24995 25085 1907
mp 25012 25020 25086
= 4342 183
imp 25088 89
all 25089
imp 25090 89
* 6 795
+ 25092 142
= 25093 2294
+ 58 17
= 25095 2294
imp 25096 25016
imp 25094 25097
imp 25091 25098
= 4360 462
imp 25100 89
all 25101
imp 25102 89
+ 25037 795
= 25104 2557
+ 25040 127
= 25106 2557
imp 25107 219
imp 25105 25108
imp 25103 25109
all 25110
= 18044 502
imp 25112 89
all 25113
imp 25114 89
+ 25051 1075
= 25116 2883
imp 25117 25056
imp 25115 25118
all 25119
all 25120
spec 25068 127 25079
spec 25121 5 25122
spec 25111 142 25123
spec 25099 17 25124
mp 24992 25125 1907
mp 24995 25126 1907
mp 25001 25127 1907
mp 25008 25087 25128
mp 24985 1907 25129
+ 24993 5
= 24994 25131
= 6653 42
imp 25133 24985
= 15926 13
imp 25135 24811
all 25136
spec 46 127 1907
spec 25137 5 25138
spec 25134 24993 25139
= 25093 1
= 25026 25095
subst 2608 142 17 25129 3922
refl 25000
law 25144
subst 25142 17 142 25143 25145
= 1 25026
subst 25147 25000 1075 1907 25145
subst 4772 25000 25131 25146 25148
subst 25141 1075 25131 25149 1907
mp 25132 25140 25150
mp 965 25130 25151
intro 25152
intro 25153
mp 25001 1907 1907
intro 25155
intro 25156
mp 25003 1907 25157
intro 25158
dne 25159
mp 25001 25154 25160
intro 25161
mp 188 1907 1907
intro 25163
intro 25164
mp 25003 1907 25165
intro 25166
dne 25167
mp 188 25162 25168
intro 25169
+ 1772 17
= 25171 2294
imp 25172 89
imp 2245 25173
imp 25174 89
subst 25175 795 208 1907 1907
mp 25004 25170 25176
intro 25177
mp 24995 1907 1907
intro 25179
intro 25180
mp 24997 1907 25181
intro 25182
dne 25183
mp 24995 25178 25184
intro 25185
mp 24992 1907 1907
intro 25187
intro 25188
mp 24997 1907 25189
intro 25190
dne 25191
mp 24992 25186 25192
intro 25193
+ 10855 142
= 25195 2294
imp 25196 89
imp 4356 25197
imp 25198 89
subst 25199 795 208 1907 1907
mp 24998 25194 25200
mp 24988 1907 25201
intro 25202
gen 25203
mp 16999 24984 25204
intro 25205
dne 25206
intro 25207
intro 25208
gen 25209
gen 25210
gen 25211
gen 25212
gen 25213
gen 25214
mp 977 24959 25215
intro 25216
* 926 17
+ 25218 142
s 25219
+ 25220 1
= 25221 25219
imp 25222 89
all 25223
imp 25224 89
spec 196 932 1907
* 926 5
+ 25227 127
+ 25228 1
= 25229 25219
imp 25230 89
all 25231
imp 25232 89
= 25221 25228
imp 25234 89
all 25235
imp 25236 89
* 4359 127
+ 25238 795
s 25239
+ 25240 1
* 4359 17
+ 25242 142
= 25241 25243
imp 25244 89
all 25245
imp 25246 89
+ 25243 1
= 25248 5
imp 25249 89
all 25250
imp 25251 89
= 25241 5
imp 25253 89
all 25254
imp 25255 89
imp 25252 25256
imp 25247 25257
* 18043 142
+ 25259 1075
s 25260
+ 25261 1
= 25262 17
imp 25263 89
all 25264
imp 25265 89
= 25262 5
imp 25267 89
all 25268
imp 25269 89
imp 123 25270
imp 25266 25271
all 25272
s 932
spec 140 25274 1907
spec 25273 935 25275
spec 25258 932 25276
+ 25218 926
+ 25278 1
= 25279 25228
imp 25280 89
all 25281
imp 25282 89
= 25221 25278
imp 25284 89
all 25285
imp 25286 89
+ 25238 4359
= 25241 25288
imp 25289 89
all 25290
imp 25291 89
+ 25288 1
= 25293 5
imp 25294 89
all 25295
imp 25296 89
imp 25297 25256
imp 25292 25298
+ 931 502
spec 25273 25300 25275
spec 25299 935 25301
+ 25218 502
+ 25303 1
= 25304 25278
imp 25305 89
all 25306
imp 25307 89
= 25221 25303
imp 25309 89
all 25310
imp 25311 89
+ 25238 926
= 25241 25313
imp 25314 89
all 25315
imp 25316 89
+ 25313 1
= 25318 5
imp 25319 89
all 25320
imp 25321 89
imp 25322 25256
imp 25317 25323
+ 931 462
spec 25273 25325 25275
spec 25324 25300 25326
= 25274 25325
= 25220 1
imp 25329 25256
spec 125 25274 1907
spec 25330 25325 25331
= 1 25303
addS 931 127
law 25334
refl 25325
law 25336
subst 25333 25325 25274 25335 25337
mp 25328 25332 25338
mp 25312 25327 25339
+ 25218 1
= 25341 25218
imp 25342 89
all 25343
imp 25344 89
+ 25238 1
= 25346 25238
imp 25347 89
all 25348
imp 25349 89
+ 25238 5
= 25318 25351
imp 25352 89
all 25353
imp 25354 89
imp 4356 25355
imp 25350 25356
+ 25259 1
= 25358 25259
imp 25359 89
all 25360
imp 25361 89
+ 25259 17
+ 25363 1
+ 25259 5
= 25364 25365
imp 25366 89
all 25367
imp 25368 89
imp 123 25369
imp 25362 25370
all 25371
* 4372 795
+ 25373 1
= 25374 127
imp 25375 89
all 25376
imp 25377 89
+ 25373 17
+ 25379 1
= 25380 150
imp 25381 89
all 25382
imp 25383 89
imp 123 25384
imp 25378 25385
all 25386
all 25387
spec 159 931 1907
spec 25388 931 25389
spec 25372 462 25390
spec 25357 502 25391
spec 107 931 1907
mp 25345 25392 25393
mp 930 25394 1907
mp 25308 25340 25395
mp 25287 25302 25396
+ 25227 1
= 25398 25228
imp 25399 89
all 25400
imp 25401 89
= 25279 25227
imp 25403 89
all 25404
imp 25405 89
= 25293 25242
imp 25407 89
all 25408
imp 25409 89
+ 25242 1
= 25411 5
imp 25412 89
all 25413
imp 25414 89
imp 25415 25297
imp 25410 25416
+ 25259 18043
+ 25418 1
= 25419 17
imp 25420 89
all 25421
imp 25422 89
= 25419 5
imp 25424 89
all 25425
imp 25426 89
imp 123 25427
imp 25423 25428
all 25429
spec 140 25300 1907
spec 25430 934 25431
spec 25417 935 25432
* 926 183
+ 25434 1
= 25435 25227
imp 25436 89
all 25437
imp 25438 89
= 25279 25434
imp 25440 89
all 25441
imp 25442 89
* 4359 462
= 25293 25444
imp 25445 89
all 25446
imp 25447 89
+ 25444 1
= 25449 5
imp 25450 89
all 25451
imp 25452 89
imp 25453 25297
imp 25448 25454
* 502 6
spec 25430 25456 25431
spec 25455 934 25457
= 25300 25456
= 25278 1
imp 25460 25297
spec 125 25300 1907
spec 25461 25456 25462
= 1 25434
mulS 502 5
law 25465
refl 25456
law 25467
subst 25464 25456 25300 25466 25468
mp 25459 25463 25469
mp 25443 25458 25470
= 4342 926
imp 25472 89
all 25473
imp 25474 89
= 4360 4359
imp 25476 89
all 25477
imp 25478 89
* 4359 5
= 25449 25480
imp 25481 89
all 25482
imp 25483 89
imp 2245 25484
imp 25479 25485
= 18044 18043
imp 25487 89
all 25488
imp 25489 89
* 18043 17
+ 25491 1
* 18043 5
= 25492 25493
imp 25494 89
all 25495
imp 25496 89
imp 123 25497
imp 25490 25498
all 25499
+ 4372 1
= 25501 127
imp 25502 89
all 25503
imp 25504 89
* 4372 17
+ 25506 1
= 25507 163
imp 25508 89
all 25509
imp 25510 89
imp 123 25511
imp 25505 25512
all 25513
all 25514
spec 172 502 1907
spec 25515 502 25516
spec 25500 6 25517
spec 25486 1 25518
spec 107 502 1907
mp 25475 25519 25520
mp 201 25521 1907
mp 25439 25471 25522
mp 25406 25433 25523
= 935 935
spec 25400 17 1907
refl 935
law 25527
mp 25525 25526 25528
intro 25529
mp 25402 25524 25530
mp 25283 25397 25531
mp 25237 25277 25532
= 935 932
= 25228 1
imp 25535 25252
spec 125 935 1907
spec 25536 932 25537
= 1 25219
refl 932
law 25540
subst 25539 932 795 1907 25541
subst 25535 795 932 25542 1907
mp 25534 25538 25543
mp 25233 25533 25544
mp 25225 25226 25545
intro 25546
imp 219 89
spec 428 1 1907
spec 427 5 25549
mp 25548 25550 1907
mp 201 25547 25551
intro 25552
dne 25553
intro 25554
intro 25555
intro 25556
gen 25557
gen 25558
gen 25559
gen 25560
gen 25561
gen 25562
mp 945 25217 25563
intro 25564
= 688 142
imp 25566 89
imp 687 25567
imp 25568 89
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
imp 298 25575
spec 700 5 1907
spec 25576 1 25577
mp 298 25578 21789
imp 24496 89
imp 1003 206
imp 964 89
all 25582
imp 25583 89
imp 1009 25584
imp 25585 89
imp 25581 25586
imp 25587 89
imp 25588 89
all 25589
imp 25590 89
spec 25589 5 1907
imp 903 24683
imp 964 24588
all 25594
imp 24693 24614
all 25596
all 25597
spec 914 127 1907
spec 25598 17 25599
spec 25595 5 25600
spec 25593 1 25601
mp 692 25602 1907
mp 910 25592 25603
intro 25604
mp 25591 1907 25605
intro 25606
gen 25607
mp 694 1907 25608
intro 25609
dne 25610
mp 25580 1907 25611
intro 25612
gen 25613
mp 697 25579 25614
intro 25615
dne 25616
mp 923 1907 25617
intro 25618
= 0 0
imp 206 25620
+ 4836 1
= 25622 17
imp 25623 89
imp 387 25624
imp 25625 89
imp 25626 89
all 25627
imp 25628 89
imp 298 25629
imp 25630 89
imp 25621 25631
imp 25632 89
spec 921 0 1907
intro 4452
mp 25621 1907 25635
mp 298 22898 1907
mp 1321 25637 4716
intro 25638
dne 25639
intro 25640
mp 25630 25636 25641
intro 25642
mp 25633 25634 25643
intro 25644
mp 923 1907 25645
intro 25646
mp 207 25619 25647
intro 25648
dne 25649
gen 25650
gen 25651
mp 925 25565 25652
intro 25653
= 290 183
imp 25655 89
all 25656
imp 25657 89
imp 201 298
imp 25658 25659
spec 16822 208 16823
spec 25660 17 25661
spec 24973 1 24974
mp 112 25663 2253
mp 664 25662 25664
mp 691 1907 24184
intro 25666
dne 25667
mp 687 25665 25668
mp 707 17546 25669
mp 1649 25670 17554
intro 25671
dne 25672
intro 25673
mp 893 1907 25674
spec 904 1 1907
mp 692 25676 1907
intro 25677
intro 25678
mp 907 25675 25679
intro 25680
intro 25681
gen 25682
gen 25683
gen 25684
gen 25685
mp 915 25654 25686
intro 25687
+ 127 69
+ 0 70
= 25689 25690
imp 25691 89
all 25692
imp 25693 89
imp 25694 89
all 25695
imp 25696 89
spec 793 1 1907
spec 792 5 25698
+ 142 69
= 25700 25690
imp 25701 89
all 25702
imp 25703 89
imp 25704 89
all 25705
imp 25706 89
+ 142 70
= 25689 25708
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
all 25713
imp 25714 89
+ 142 163
= 25716 18653
imp 25717 89
all 25718
imp 25719 89
imp 25720 89
all 25721
imp 25722 89
+ 795 163
+ 17 400
= 25724 25725
imp 25726 89
all 25727
imp 25728 89
imp 25729 89
all 25730
imp 25731 89
= 25716 25725
imp 25733 89
all 25734
imp 25735 89
imp 25736 89
all 25737
imp 25738 89
imp 25732 25739
imp 25723 25740
+ 795 829
= 25742 841
imp 25743 89
all 25744
imp 25745 89
imp 25746 89
all 25747
imp 25748 89
= 25742 832
imp 25750 89
all 25751
imp 25752 89
imp 25753 89
all 25754
imp 25755 89
imp 839 25756
imp 25749 25757
all 25758
spec 827 1 1907
spec 826 5 25760
spec 25759 17 25761
spec 25741 0 25762
+ 127 70
= 25700 25764
imp 25765 89
all 25766
imp 25767 89
imp 25768 89
all 25769
imp 25770 89
imp 25732 18660
spec 851 1 1907
spec 850 17 25773
spec 25772 5 25774
imp 21449 25732
imp 5624 25776
= 21415 18719
imp 25778 89
all 25779
imp 25780 89
imp 25781 89
all 25782
imp 25783 89
imp 25784 839
imp 17481 25785
all 25786
spec 861 1 1907
spec 860 127 25788
spec 25787 17 25789
spec 25777 5 25790
mp 875 1907 1907
intro 25792
intro 25793
mp 877 1907 25794
intro 25795
dne 25796
mp 874 25797 17816
intro 25798
dne 25799
mp 746 25791 25800
mp 806 25801 1907
mp 25771 25775 25802
mp 25715 25763 25803
spec 864 1 1907
spec 863 17 25805
mp 877 1907 22852
intro 25807
dne 25808
mp 573 25806 25809
mp 25707 25804 25810
mp 25697 25699 25811
mp 335 1907 25812
mp 746 1907 25800
imp 1079 573
imp 869 25815
all 25816
imp 25817 89
imp 5624 25818
imp 25819 89
imp 25820 89
imp 5416 25821
mp 25820 1907 1907
intro 25823
intro 25824
mp 25822 1907 25825
intro 25826
dne 25827
mp 25817 1907 1907
intro 25829
intro 25830
mp 25819 25828 25831
intro 25832
dne 25833
spec 25816 1 25834
+ 795 69
= 25836 25690
imp 25837 89
all 25838
imp 25839 89
imp 25840 89
all 25841
imp 25842 89
spec 792 127 25698
= 25836 25708
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
all 25849
imp 25850 89
+ 1075 163
= 25852 18653
imp 25853 89
all 25854
imp 25855 89
imp 25856 89
all 25857
imp 25858 89
= 25852 25725
imp 25860 89
all 25861
imp 25862 89
imp 25863 89
all 25864
imp 25865 89
imp 25732 25866
imp 25859 25867
+ 2294 829
= 25869 841
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
all 25874
imp 25875 89
= 25869 832
imp 25877 89
all 25878
imp 25879 89
imp 25880 89
all 25881
imp 25882 89
imp 839 25883
imp 25876 25884
all 25885
spec 826 127 25760
spec 25886 17 25887
spec 25868 0 25888
+ 795 70
= 25700 25890
imp 25891 89
all 25892
imp 25893 89
imp 25894 89
all 25895
imp 25896 89
spec 25772 127 25774
= 70 1075
imp 25899 89
all 25900
imp 25901 89
= 24393 18719
imp 25903 89
all 25904
imp 25905 89
imp 25906 89
all 25907
imp 25908 89
imp 25909 25732
imp 25902 25910
= 400 2294
imp 25912 89
all 25913
imp 25914 89
imp 18753 839
imp 25915 25916
all 25917
spec 860 142 25788
spec 25918 17 25919
spec 25911 127 25920
mp 869 25921 1907
= 18798 18719
imp 25923 89
all 25924
imp 25925 89
imp 25926 89
all 25927
imp 25928 89
+ 17 3727
+ 1075 3858
= 25930 25931
imp 25932 89
all 25933
imp 25934 89
imp 25935 89
all 25936
imp 25937 89
imp 25929 25938
+ 17 3976
= 25940 18737
imp 25941 89
all 25942
imp 25943 89
imp 25944 89
all 25945
imp 25946 89
imp 18753 25947
all 25948
spec 851 142 1907
spec 25949 127 25950
spec 25939 17 25951
mp 1379 25952 1907
mp 24390 25922 25953
mp 25897 25898 25954
mp 25851 25889 25955
mp 573 25806 1907
mp 25707 25956 25957
mp 25843 25844 25958
mp 746 25835 25959
mp 869 25960 1907
intro 25961
intro 25962
gen 25963
mp 880 25814 25964
intro 25965
mp 883 25813 25966
intro 25967
intro 25968
intro 25969
gen 25970
gen 25971
gen 25972
gen 25973
mp 892 25688 25974
intro 25975
= 830 21501
imp 25977 89
all 25978
imp 25979 89
imp 25980 89
all 25981
imp 25982 89
+ 17 16693
= 25984 784
imp 25985 89
all 25986
imp 25987 89
spec 25981 0 1907
+ 5 4838
= 25990 25690
spec 25986 1 1907
= 25984 1
= 163 1
+ 0 163
= 1 25995
= 25995 1
+ 0 1775
spec 3 1775 1907
= 25995 2
refl 25690
law 26001
subst 26000 70 1775 19001 26002
subst 25997 25998 1775 25999 26003
subst 25996 25690 1775 26004 26002
subst 25994 1775 25690 26005 19001
subst 966 70 25690 26006 22923
= 25984 25
refl 25990
law 26009
subst 26008 4838 0 23159 26010
subst 25993 21579 5 21582 26011
subst 25993 5 25690 26007 26012
mp 25991 25992 26013
intro 26014
mp 25988 25989 26015
intro 26016
mp 25983 1907 26017
intro 26018
gen 26019
mp 367 1907 26020
intro 26021
dne 26022
intro 26023
gen 26024
gen 26025
mp 865 25976 26026
intro 26027
+ 142 3858
= 24393 26029
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
all 26034
imp 26035 89
+ 1075 3976
+ 795 3977
= 26037 26038
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
* 2294 898
+ 795 26046
= 26047 26029
imp 26048 89
all 26049
imp 26050 89
spec 26043 69 1907
* 1075 69
+ 142 26053
+ 127 3725
= 26054 26055
spec 26049 70 1907
= 26047 1
* 3716 5
+ 142 26059
* 21736 17
+ 795 26061
= 26062 1
+ 127 3724
* 21736 5
+ 142 26065
= 26066 1
+ 17359 127
* 2294 163
+ 142 26069
= 1 26070
= 26070 1
+ 127 17359
spec 6654 17359 6655
= 26070 143
= 26069 1
* 1075 1775
* 2294 2110
= 26078 1
* 5 21736
= 26080 59
spec 17243 17 17244
refl 17344
law 26083
subst 26081 3716 3704 26082 26084
* 3695 17
* 5 2294
* 26087 1
* 5 3858
= 26088 26089
spec 85 1075 15777
spec 26090 17 26091
* 1371 17
* 3727 127
= 26094 1772
spec 17243 1 17244
refl 26093
law 26097
subst 26095 1371 3695 26096 26098
= 1 26094
* 3976 1
* 2557 59
= 26101 26102
all 26103
spec 86 1075 1907
spec 26104 1 26105
spec 3730 17 26106
subst 26100 26093 26077 26107 26098
subst 26079 26093 26086 26099 26108
subst 26079 26086 17344 26092 26109
subst 26079 17344 17359 26085 26110
= 26069 3858
refl 3725
law 26113
subst 26112 70 1775 19001 26114
subst 26076 26077 17359 26111 26115
refl 26055
law 26117
subst 26075 3725 17359 26116 26118
subst 26072 26073 26068 26074 26119
subst 26071 26055 26068 26120 26118
= 26066 143
= 26065 1
* 19261 5
= 26124 1
* 17 3695
* 127 26087
= 26127 1
* 1775 1075
spec 19025 1075 19026
* 70 1075
* 163 2294
= 26132 4033
refl 26131
law 26134
subst 26133 70 1775 19001 26135
= 1 26132
spec 3710 1075 19035
subst 26137 26131 26126 26138 26135
subst 26128 26131 26129 26136 26139
subst 26128 26129 17359 26130 26140
* 127 3727
= 26142 400
refl 3706
law 26144
subst 26143 1371 3695 26096 26145
* 127 3858
= 19264 26147
spec 16956 1075 16957
spec 26148 1 26149
subst 26125 3706 26126 26146 26150
subst 26125 26126 17359 26141 26151
= 26065 64
refl 3724
law 26154
subst 26153 3716 3704 26082 26155
subst 26123 3705 17359 26152 26156
refl 26064
law 26158
subst 26122 3724 17359 26157 26159
subst 26067 26073 26068 26074 26160
subst 26067 26068 26055 26121 26161
+ 142 64
= 18955 26163
= 1 21736
refl 3716
law 26166
subst 26165 3716 795 1907 26167
subst 26164 795 3716 26168 19061
subst 19056 26064 26055 26162 26169
subst 19117 799 26055 26170 1907
+ 795 1775
= 26062 26172
refl 26060
law 26174
subst 26173 3716 795 1907 26175
subst 26063 797 26055 26171 26176
* 5 3704
+ 26178 142
= 1 26062
+ 142 26178
spec 15927 26178 15928
= 26062 4380
= 26061 1
* 3704 5
* 19261 17
= 26186 1
* 17 16600
* 127 16924
= 26189 1
* 3686 1075
spec 19090 1075 19091
* 69 1075
* 898 2294
= 26194 4033
refl 26193
law 26196
subst 26195 69 3686 3742 26197
= 1 26194
spec 19101 1075 19102
subst 26199 26193 26188 26200 26197
subst 26190 26193 26191 26198 26201
subst 26190 26191 26178 26192 26202
* 17 1369
* 127 18825
= 26205 400
spec 17243 5 17244
refl 26204
law 26208
subst 26206 1369 16600 26207 26209
spec 26148 5 26149
subst 26187 26204 26188 26210 26211
subst 26187 26188 26178 26203 26212
= 26061 1775
refl 26059
law 26215
subst 26214 3716 3704 26082 26216
subst 26184 26185 26178 26213 26217
subst 26183 26059 26178 26218 26175
subst 26063 26181 26179 26182 26219
subst 26180 26060 26179 26220 26175
= 26047 4380
= 26046 1
* 1075 3686
* 2294 1099
= 26225 1
* 5 3716
* 17 21736
= 26228 70
refl 26227
law 26230
subst 26229 3716 3704 26082 26231
* 16600 17
spec 17250 17 17251
* 1369 17
* 18825 127
= 26236 1772
refl 26235
law 26238
subst 26237 1369 16600 26207 26239
= 1 26236
* 18825 1
* 2294 70
= 26242 26243
spec 26104 5 26105
spec 26244 17 26245
subst 26241 26235 26224 26246 26239
subst 26226 26235 26233 26240 26247
subst 26226 26233 26227 26234 26248
subst 26226 26227 26178 26232 26249
= 26046 3858
refl 26053
law 26252
subst 26251 69 3686 3742 26253
subst 26223 26224 26178 26250 26254
refl 26054
law 26256
subst 26222 26053 26178 26255 26257
subst 26058 26181 26179 26182 26258
subst 26058 26179 26060 26221 26259
subst 26058 26060 26055 26177 26260
mp 26056 26057 26261
intro 26262
mp 26051 26052 26263
intro 26264
mp 26045 1907 26265
intro 26266
gen 26267
mp 802 1907 26268
intro 26269
dne 26270
mp 26036 1907 26271
intro 26272
gen 26273
mp 805 1907 26274
intro 26275
dne 26276
mp 21561 1907 26277
intro 26278
gen 26279
mp 855 1907 26280
intro 26281
dne 26282
intro 26283
intro 26284
gen 26285
gen 26286
gen 26287
gen 26288
mp 862 26028 26289
intro 26290
spec 24388 1 1907
= 832 830
spec 24377 5 1907
+ 142 3690
= 1 26295
refl 830
law 26297
subst 26296 830 832 1907 26298
mp 26293 26294 26299
intro 26300
mp 24379 26292 26301
intro 26302
mp 24390 1907 26303
intro 26304
gen 26305
mp 835 1907 26306
intro 26307
dne 26308
mp 24382 1907 26309
intro 26310
gen 26311
mp 838 1907 26312
intro 26313
dne 26314
intro 26315
gen 26316
gen 26317
gen 26318
mp 852 26291 26319
intro 26320
= 1370 21195
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
all 26326
imp 26327 89
= 18798 26029
imp 26329 89
all 26330
imp 26331 89
imp 26332 89
all 26333
imp 26334 89
= 18817 26038
imp 26336 89
all 26337
imp 26338 89
imp 26339 89
all 26340
imp 26341 89
+ 2557 4663
+ 1075 18765
= 26343 26344
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
all 26349
imp 26350 89
* 2557 148
+ 2294 26352
= 26353 26038
imp 26354 89
all 26355
imp 26356 89
spec 26349 150 1907
* 2294 150
+ 1075 26359
* 2294 25
+ 142 26361
= 26360 26362
spec 26355 25 1907
= 26353 1
+ 21737 3727
* 2557 142
+ 2294 26367
* 2557 17
+ 26368 26369
= 26370 1
+ 795 18825
+ 26372 3727
+ 1075 24842
+ 26374 26369
= 26375 1
+ 24393 18825
+ 1075 26369
+ 26378 24842
= 26379 1
+ 26029 18825
+ 18874 24842
= 26382 1
+ 16924 142
+ 4033 26384
* 2557 150
+ 795 26386
= 1 26387
= 26387 1
+ 4033 16924
+ 142 26390
* 5 2557
+ 26392 16930
+ 795 26393
= 26394 1
+ 142 16924
+ 4033 26396
+ 795 16930
+ 26392 26398
+ 26392 1
= 26399 26400
spec 15927 16924 15928
refl 26397
law 26403
subst 26401 26396 26384 26402 26404
+ 795 26400
+ 26392 4380
= 26406 26407
spec 11626 4033 11627
spec 26408 16924 26409
subst 26395 26397 26385 26405 26410
= 26387 4380
= 26386 1
* 2294 42
* 2557 1266
= 26415 1
+ 3858 18825
+ 3976 24842
= 26418 1
+ 4033 18825
+ 26392 24842
= 26421 26400
spec 17194 17 17195
refl 26420
law 26424
subst 26422 18825 16924 26423 26425
+ 1 24842
= 26418 26427
spec 17194 1 17195
refl 26417
law 26430
subst 26428 3858 4033 26429 26431
subst 26419 26420 26390 26426 26432
* 2883 8
+ 4663 18765
= 26434 26435
all 26436
spec 74 2294 1907
spec 26437 1 26438
spec 3979 17 26439
subst 26416 26417 26390 26433 26440
= 26386 3977
refl 26361
law 26443
subst 26442 25 42 21166 26444
subst 26413 26414 26390 26441 26445
refl 26362
law 26447
subst 26412 26361 26390 26446 26448
subst 26389 26391 26385 26411 26449
subst 26388 26362 26385 26450 26448
+ 4033 142
+ 26452 16924
+ 26392 795
+ 26454 16930
= 26455 1
+ 26454 1
= 26457 26407
* 17 2883
+ 26459 5
+ 26460 1
+ 26459 8
= 26461 26462
all 26463
spec 23 4033 1907
spec 26464 142 26465
spec 26458 16924 26466
subst 26456 26397 26385 26405 26467
+ 26452 18825
+ 26454 24842
= 26470 26457
refl 26469
law 26472
subst 26471 18825 16924 26423 26473
= 26382 26427
= 18874 1
+ 142 4033
spec 15927 4033 15928
= 18874 4380
refl 26029
law 26480
subst 26479 3858 4033 26429 26481
subst 26476 26477 26452 26478 26482
refl 26381
law 26484
subst 26475 26029 26452 26483 26485
subst 26383 26469 26453 26474 26486
subst 26383 26453 26385 26468 26487
subst 26383 26385 26362 26451 26488
= 26379 26427
refl 26377
law 26491
subst 26490 24393 26029 1907 26492
subst 26380 26381 26362 26489 26493
+ 16924 795
+ 26087 26495
= 1 26379
+ 26087 795
+ 26498 16924
* 17 2557
+ 26500 1075
+ 26501 16930
= 26502 1
+ 795 16924
+ 26087 26504
+ 1075 16930
+ 26500 26506
+ 26500 1
= 26507 26508
spec 11636 16924 11637
refl 26505
law 26511
subst 26509 26504 26495 26510 26512
+ 26501 1
+ 26500 5721
= 26514 26515
* 127 2883
+ 26517 5
+ 26518 1
+ 26517 8
= 26519 26520
all 26521
spec 23 26087 1907
spec 26522 795 26523
spec 26516 16924 26524
subst 26503 26505 26496 26513 26525
+ 26498 18825
+ 26501 24842
= 26528 26514
refl 26527
law 26530
subst 26529 18825 16924 26423 26531
= 26378 1
+ 795 26087
spec 11636 26087 11637
= 26378 5721
spec 17194 5 17195
refl 24393
law 26538
subst 26536 3727 26087 26537 26539
subst 26533 26534 26498 26535 26540
subst 26490 24393 26498 26541 26492
subst 26380 26527 26499 26532 26542
subst 26380 26499 26496 26526 26543
subst 26497 26377 26496 26544 26492
+ 26495 26087
+ 16930 1075
+ 26547 26500
= 26548 1
+ 16924 26498
+ 16930 26508
+ 16930 1
+ 26500 26552
= 26551 26553
* 142 2883
+ 26555 8
+ 26555 1
+ 5 26557
= 26556 26558
all 26559
spec 34 16924 1907
spec 26560 26087 26561
spec 26554 795 26562
+ 16924 26534
+ 1075 26500
+ 16930 26565
= 26566 26552
refl 26564
law 26568
subst 26567 26534 26498 26535 26569
+ 26547 1
+ 16930 5721
= 26571 26572
+ 26555 5
+ 26574 1
= 26575 26556
all 26576
spec 23 16924 1907
spec 26577 795 26578
spec 26573 26087 26579
subst 26549 26564 26550 26570 26580
subst 26549 26550 26496 26563 26581
+ 26495 3727
+ 26547 26369
= 26584 26571
refl 26583
law 26586
subst 26585 3727 26087 26537 26587
+ 1 26369
= 26375 26589
= 26374 1
= 26374 5721
refl 26372
law 26593
subst 26592 18825 16924 26423 26594
subst 26591 26504 26495 26510 26595
refl 26373
law 26597
subst 26590 26372 26495 26596 26598
subst 26376 26583 26546 26588 26599
subst 26376 26546 26496 26582 26600
subst 26376 26496 26377 26545 26601
subst 26376 26377 26362 26494 26602
= 26370 26589
refl 26366
law 26605
subst 26604 21737 26372 1907 26606
subst 26371 26373 26362 26603 26607
+ 19261 1075
+ 26087 26609
= 1 26370
+ 26609 26087
* 142 2557
+ 26613 2294
+ 26614 26500
= 26615 1
+ 26087 1075
+ 19261 26617
+ 26613 26508
+ 26613 1
+ 26500 26620
= 26619 26621
* 795 2883
+ 26623 8
+ 26623 1
+ 5 26625
= 26624 26626
all 26627
spec 34 19261 1907
spec 26628 26087 26629
spec 26622 1075 26630
+ 1075 26087
+ 19261 26632
+ 2294 26500
+ 26613 26634
= 26635 26620
+ 1 2294
= 3971 26637
spec 15 1075 1907
spec 26638 26087 26639
refl 26633
law 26641
subst 26636 26632 26617 26640 26642
+ 26614 1
+ 26613 3971
= 26644 26645
+ 26623 5
+ 26647 1
= 26648 26624
all 26649
spec 23 19261 1907
spec 26650 1075 26651
spec 26646 26087 26652
subst 26616 26633 26618 26643 26653
subst 26616 26618 26610 26631 26654
+ 26609 3727
+ 26614 26369
= 26657 26644
refl 26656
law 26659
subst 26658 3727 26087 26537 26660
= 26368 1
+ 1075 19261
spec 26638 19261 26639
= 26368 3971
spec 17194 127 17195
refl 21737
law 26667
subst 26665 21736 19261 26666 26668
subst 26662 26663 26609 26664 26669
subst 26604 21737 26609 26670 26606
subst 26371 26656 26612 26661 26671
subst 26371 26612 26610 26655 26672
subst 26611 26366 26610 26673 26606
+ 26087 19261
+ 1075 26675
+ 26500 26613
+ 2294 26677
= 26678 1
+ 26087 26663
+ 2294 26613
+ 26500 26681
= 26682 26508
refl 26680
law 26684
subst 26683 26663 26609 26664 26685
+ 2294 26508
+ 26500 3971
= 26687 26688
+ 2557 8
+ 5 15983
= 26690 26691
all 26692
spec 34 1075 1907
spec 26693 26087 26694
spec 26689 19261 26695
subst 26679 26680 26610 26686 26696
= 26353 3971
= 26352 1
* 2294 1266
* 2557 1218
= 26701 1
+ 3727 21736
+ 26369 26367
= 26704 1
+ 26087 21736
+ 26500 26367
= 26707 26508
refl 26706
law 26709
subst 26708 21736 19261 26666 26710
+ 1 26367
= 26704 26712
refl 26703
law 26714
subst 26713 3727 26087 26537 26715
subst 26705 26706 26675 26711 26716
* 2557 25
+ 26369 3977
= 26718 26719
spec 26437 5 26438
spec 26720 127 26721
subst 26702 26703 26675 26717 26722
= 26352 3977
refl 26359
law 26725
subst 26724 150 1266 9694 26726
subst 26699 26700 26675 26723 26727
refl 26360
law 26729
subst 26698 26359 26675 26728 26730
subst 26365 26676 26610 26697 26731
subst 26365 26610 26366 26674 26732
subst 26365 26366 26362 26608 26733
mp 26363 26364 26734
intro 26735
mp 26357 26358 26736
intro 26737
mp 26351 1907 26738
intro 26739
gen 26740
mp 26032 1907 26741
intro 26742
dne 26743
mp 26342 1907 26744
intro 26745
gen 26746
mp 26035 1907 26747
intro 26748
dne 26749
mp 26335 1907 26750
intro 26751
gen 26752
mp 802 1907 26753
intro 26754
dne 26755
mp 26328 1907 26756
intro 26757
gen 26758
mp 805 1907 26759
intro 26760
dne 26761
intro 26762
intro 26763
gen 26764
gen 26765
gen 26766
gen 26767
mp 828 26321 26768
intro 26769
+ 127 161
= 831 26771
imp 26772 89
all 26773
imp 26774 89
= 831 161
imp 26776 89
all 26777
imp 26778 89
= 798 6607
imp 26780 89
all 26781
imp 26782 89
imp 26783 23100
imp 17939 26784
= 1371 18
imp 26786 89
all 26787
imp 26788 89
= 1371 17
imp 26790 89
all 26791
imp 26792 89
imp 26789 26793
imp 21427 26794
all 26795
spec 781 127 1907
spec 26796 17 26797
spec 26785 163 26798
= 163 163
spec 26777 5 1907
mp 26800 26801 17686
intro 26802
mp 26779 26799 26803
= 400 783
spec 26773 1 1907
= 829 1
= 1 26771
refl 783
law 26809
subst 26808 783 784 1907 26810
+ 0 829
= 1 26812
= 26812 1
+ 0 1772
spec 3 1772 1907
= 26812 2
refl 784
law 26818
subst 26817 400 1772 16877 26819
subst 26814 26815 1772 26816 26820
subst 26813 784 1772 26821 26819
subst 26807 1772 784 26822 16877
subst 26807 784 783 26811 26823
mp 26805 26806 26824
intro 26825
mp 26775 26804 26826
mp 856 1907 26827
intro 26828
gen 26829
mp 787 1907 26830
intro 26831
dne 26832
mp 404 1907 26833
intro 26834
gen 26835
mp 790 1907 26836
intro 26837
dne 26838
intro 26839
gen 26840
gen 26841
mp 794 26770 26842
intro 26843
= 400 21214
imp 26845 89
all 26846
imp 26847 89
= 831 18
imp 26849 89
all 26850
imp 26851 89
imp 26852 21385
imp 17793 26853
= 798 18
imp 26855 89
all 26856
imp 26857 89
imp 26858 17939
imp 23706 26859
all 26860
spec 776 17 1907
spec 26861 1 26862
spec 26854 5 26863
mp 408 26864 1907
spec 21162 1 24647
subst 21385 8 13 26866 1907
mp 26848 26865 26867
intro 26868
intro 26869
gen 26870
gen 26871
gen 26872
mp 782 26844 26873
intro 26874
= 798 127
imp 26876 89
all 26877
imp 26878 89
+ 6093 1
= 26880 142
imp 26881 89
all 26882
imp 26883 89
spec 102 142 1907
subst 21427 0 17 17554 26885
intro 26886
= 128 0
imp 26888 89
all 26889
imp 26890 89
spec 647 17 1907
+ 0 142
= 6660 26893
imp 26894 89
all 26895
imp 26896 89
+ 0 5
= 6663 26898
imp 26899 89
all 26900
imp 26901 89
= 143 0
imp 26903 89
all 26904
imp 26905 89
imp 26902 26906
= 8922 18
imp 26908 89
all 26909
imp 26910 89
imp 26911 16759
all 26912
spec 181 17 1907
spec 26913 0 26914
spec 26907 127 26915
= 26880 26893
imp 26917 89
all 26918
imp 26919 89
= 6660 6093
imp 26921 89
all 26922
imp 26923 89
= 21317 6114
imp 26925 89
all 26926
imp 26927 89
+ 6114 1
= 26929 5
imp 26930 89
all 26931
imp 26932 89
imp 26933 21329
imp 26928 26934
+ 0 127
spec 21342 1239 21343
spec 26935 26936 26937
= 1220 1239
= 6572 1
imp 26940 21329
spec 125 1220 1907
spec 26941 1239 26942
= 1 6093
refl 1239
law 26945
subst 26944 1239 1220 6673 26946
mp 26939 26943 26947
mp 26924 26938 26948
= 143 26893
imp 26950 89
all 26951
imp 26952 89
= 26929 795
imp 26954 89
all 26955
imp 26956 89
imp 4384 26933
imp 26957 26958
+ 6136 1
= 26960 17
imp 26961 89
all 26962
imp 26963 89
= 26960 5
imp 26965 89
all 26966
imp 26967 89
imp 123 26968
imp 26964 26969
all 26970
spec 140 1239 1907
spec 26971 127 26972
spec 26959 26936 26973
mp 26884 26974 1907
= 127 26936
imp 4834 4384
spec 125 127 1907
spec 26977 26936 26978
= 1 26893
spec 3 127 1907
refl 26936
law 26982
subst 26980 26936 127 26981 26983
mp 26976 26979 26984
mp 26953 26975 26985
mp 26920 26949 26986
mp 26897 26916 26987
mp 26891 26892 26988
mp 257 26887 26989
intro 26990
= 24787 142
imp 26992 89
all 26993
imp 26994 89
= 26880 796
imp 26996 89
all 26997
imp 26998 89
= 26929 3716
imp 27000 89
all 27001
imp 27002 89
+ 3716 1
= 27004 5
imp 27005 89
all 27006
imp 27007 89
imp 27008 26933
imp 27003 27009
spec 26971 831 26972
spec 27010 127 27011
= 1239 831
= 6093 1
imp 27014 26933
spec 125 1239 1907
spec 27015 831 27016
= 1 796
refl 831
law 27019
subst 27018 831 1239 1907 27020
mp 27013 27017 27021
mp 26999 27012 27022
= 24577 142
imp 27024 89
all 27025
imp 27026 89
= 24787 3690
imp 27028 89
all 27029
imp 27030 89
= 27004 3692
imp 27032 89
all 27033
imp 27034 89
+ 3692 1
= 27036 5
imp 27037 89
all 27038
imp 27039 89
imp 27040 27008
imp 27035 27041
+ 21736 1
= 27043 17
imp 27044 89
all 27045
imp 27046 89
= 27043 5
imp 27048 89
all 27049
imp 27050 89
imp 123 27051
imp 27047 27052
all 27053
spec 140 831 1907
spec 27054 829 27055
spec 27042 127 27056
= 5721 1075
imp 27058 89
all 27059
imp 27060 89
= 27004 1369
imp 27062 89
all 27063
imp 27064 89
imp 123 27065
imp 27061 27066
= 3971 2294
imp 27068 89
all 27069
imp 27070 89
+ 18825 1
= 27072 3727
imp 27073 89
all 27074
imp 27075 89
imp 123 27076
imp 27071 27077
all 27078
= 15983 127
imp 27080 89
all 27081
imp 27082 89
+ 26369 1
= 27084 163
imp 27085 89
all 27086
imp 27087 89
imp 123 27088
imp 27083 27089
all 27090
all 27091
spec 172 142 1907
spec 27092 142 27093
spec 27079 1 27094
spec 27067 5 27095
spec 107 142 1907
mp 21355 27096 27097
imp 5932 16468
spec 221 5 1907
spec 27099 1 27100
mp 215 27101 1907
mp 219 27098 27102
mp 27031 27057 27103
= 829 127
= 3690 1
imp 27106 27040
spec 125 829 1907
spec 27107 127 27108
mp 27105 27109 1907
mp 27027 27104 27110
mp 26995 27023 27111
mp 26884 26991 27112
mp 26879 1907 27113
intro 27114
= 1371 142
imp 27116 89
all 27117
imp 27118 89
spec 27117 1 1907
= 21185 6093
= 19926 6653
= 1369 142
imp 27122 27123
+ 1 18825
= 27125 13
= 18825 5
imp 27126 27127
all 27128
spec 46 798 1907
spec 27129 127 27130
spec 27124 142 27131
= 1370 1
+ 3692 1369
= 27134 1
* 1075 150
= 27136 1
= 27136 1371
refl 23048
law 27139
subst 27138 25 5 1907 27140
subst 27137 796 6093 1907 27141
= 1 27136
* 1075 128
+ 3692 1371
= 27144 27145
spec 3861 17 3862
spec 27146 1 27147
subst 27143 23048 23049 27148 27140
subst 27135 23048 6093 27142 27149
= 1370 19926
refl 21185
law 27152
subst 27151 142 3690 17406 27153
subst 27133 23049 6093 27150 27154
mp 27121 27132 27155
mp 26876 27120 27156
intro 27157
mp 27119 1907 27158
intro 27159
gen 27160
mp 122 1907 27161
intro 27162
dne 27163
mp 26879 1907 27164
intro 27165
mp 215 27115 27166
intro 27167
dne 27168
mp 26879 1907 27169
intro 27170
gen 27171
mp 23026 1907 27172
intro 27173
dne 27174
mp 17793 1907 27175
intro 27176
gen 27177
mp 403 1907 27178
intro 27179
dne 27180
intro 27181
intro 27182
gen 27183
gen 27184
gen 27185
mp 777 26875 27186
intro 27187
mp 752 1907 1907
intro 27189
intro 27190
mp 754 1907 27191
intro 27192
dne 27193
intro 5575
mp 751 27194 27195
intro 27196
dne 27197
mp 335 1907 27198
mp 754 1907 22852
intro 27200
dne 27201
mp 573 1907 27202
imp 746 573
imp 869 27204
all 27205
imp 27206 89
imp 5462 27207
imp 27208 89
imp 27209 89
imp 5416 27210
mp 27209 1907 1907
intro 27212
intro 27213
mp 27211 1907 27214
intro 27215
dne 27216
mp 27206 1907 1907
intro 27218
intro 27219
mp 27208 27217 27220
intro 27221
dne 27222
spec 27205 1 27223
mp 746 27224 1907
mp 573 27225 1907
intro 27226
intro 27227
gen 27228
mp 758 27203 27229
intro 27230
mp 761 27199 27231
intro 27232
intro 27233
gen 27234
gen 27235
gen 27236
mp 768 27188 27237
intro 27238
imp 719 89
all 27240
imp 27241 89
imp 24573 89
all 27243
imp 27244 89
spec 27243 1 1907
imp 903 24573
imp 964 24600
all 27248
imp 24693 24626
all 27250
all 27251
spec 723 127 1907
spec 27252 17 27253
spec 27249 5 27254
spec 27247 1 27255
mp 692 27256 1907
mp 719 27246 27257
intro 27258
mp 27245 1907 27259
intro 27260
gen 27261
mp 694 1907 27262
intro 27263
dne 27264
mp 27242 1907 27265
intro 27266
gen 27267
mp 697 25579 27268
intro 27269
dne 27270
mp 740 1907 27271
intro 27272
= 5 5
imp 206 27274
+ 59 17
= 27276 17
imp 27277 89
all 27278
imp 27279 89
imp 27280 89
imp 201 27281
imp 27282 89
imp 298 27283
imp 27284 89
imp 27275 27285
imp 27286 89
spec 738 5 1907
intro 4731
mp 27275 1907 27289
mp 27284 27290 25641
intro 27291
mp 27287 27288 27292
intro 27293
mp 740 1907 27294
intro 27295
mp 207 27273 27296
intro 27297
dne 27298
gen 27299
gen 27300
mp 742 27239 27301
intro 27302
mp 703 1907 25674
mp 687 1907 25668
spec 710 5 1907
mp 691 1907 24708
intro 27307
dne 27308
mp 689 27306 27309
intro 27310
mp 712 27305 27311
intro 27312
intro 27313
mp 716 27304 27314
intro 27315
intro 27316
gen 27317
gen 27318
gen 27319
gen 27320
mp 724 27303 27321
intro 27322
spec 659 1 1907
mp 298 27324 1907
imp 24490 89
all 27326
imp 27327 89
imp 24499 89
all 27329
imp 27330 89
subst 578 5 208 1907 4731
+ 25040 5
= 27333 142
imp 27334 89
all 27335
imp 27336 89
imp 27337 89
imp 2213 27338
imp 27339 89
imp 27340 89
all 27341
spec 682 1 1907
spec 681 17 27343
+ 25051 1
= 27345 795
imp 27346 89
imp 24155 27347
imp 27348 89
imp 27349 89
all 27350
imp 27351 89
imp 27352 89
all 27353
imp 27354 89
= 7 926
imp 27356 89
all 27357
imp 27358 89
+ 931 1
= 27360 1075
imp 27361 89
imp 27359 27362
imp 27363 89
imp 27364 89
all 27365
imp 27366 89
imp 27367 89
all 27368
imp 27369 89
spec 27368 1 1907
imp 2382 27335
imp 27372 89
spec 27350 5 1907
mp 2382 1907 1907
mp 27334 27375 1907
intro 27376
mp 27373 27374 27377
intro 27378
mp 27352 27371 27379
intro 27380
mp 27370 1907 27381
intro 27382
gen 27383
mp 27336 1907 27384
intro 27385
dne 27386
intro 27387
mp 27337 1907 1907
intro 27389
intro 27390
mp 27339 1907 27391
intro 27392
dne 27393
mp 27337 27388 27394
intro 27395
mp 2213 1907 1907
intro 27397
intro 27398
mp 27339 1907 27399
intro 27400
dne 27401
mp 2213 27396 27402
intro 27403
mp 27340 27404 1907
mp 27355 1907 27405
intro 27406
gen 27407
mp 27342 27344 27408
intro 27409
dne 27410
subst 27331 208 5 27332 27411
mp 27328 1907 27412
intro 27413
gen 27414
mp 211 27325 27415
intro 27416
dne 27417
intro 27418
gen 27419
gen 27420
mp 701 27323 27421
intro 27422
= 671 183
imp 27424 89
all 27425
imp 27426 89
imp 27427 89
imp 669 27428
imp 27429 89
imp 27430 89
all 27431
imp 27432 89
imp 681 27433
all 27434
= 27333 0
imp 27436 89
all 27437
imp 27438 89
imp 27439 89
imp 2213 27440
imp 27441 89
imp 27442 89
all 27443
imp 27444 89
ind 681
+ 58 0
= 27447 0
imp 27448 89
all 27449
imp 27450 89
imp 27451 89
imp 664 27452
imp 27453 89
spec 27443 0 1907
spec 664 1 1907
mp 664 1907 27456
* 208 0
+ 27458 0
= 27459 0
spec 27449 0 1907
* 6 0
+ 27462 0
= 27463 1
mul0 208
law 27465
add0 27458
law 27467
subst 27464 27458 0 27466 27468
mp 27460 27461 27469
intro 27470
mp 27451 27457 27471
intro 27472
mp 27454 27455 27473
intro 27474
mp 27445 27446 27475
+ 934 5
= 27477 462
imp 27478 89
all 27479
imp 27480 89
imp 27481 89
imp 24155 27482
imp 27483 89
imp 27484 89
all 27485
imp 27486 89
mp 675 1907 1907
intro 27488
intro 27489
mp 677 1907 27490
intro 27491
dne 27492
* 926 1
+ 27494 5
= 27495 502
imp 27496 89
all 27497
imp 27498 89
imp 27499 89
imp 27359 27500
imp 27501 89
imp 27502 89
all 27503
imp 27504 89
= 6 462
imp 27506 89
s 183
+ 27508 1
= 27509 502
imp 27510 89
all 27511
imp 27512 89
+ 934 183
= 27514 462
imp 27515 89
all 27516
imp 27517 89
imp 27518 89
imp 27513 27519
imp 27520 89
spec 27503 6 1907
= 184 502
imp 27523 89
all 27524
imp 27525 89
= 183 1
imp 27527 89
= 468 5
imp 27529 89
all 27530
imp 27531 89
imp 27528 27532
imp 2245 27533
spec 225 6 1907
spec 27534 462 27535
mp 27526 27536 1907
mp 27507 27537 1907
mp 27513 1907 27538
+ 670 6
= 27540 183
spec 27516 1 1907
+ 931 183
= 27543 1
s 671
+ 931 17
s 27546
= 27547 208
refl 27545
law 27549
subst 27548 671 17 1907 27550
addS 670 5
law 27552
subst 27544 27545 183 27551 27553
mp 27541 27542 27554
intro 27555
mp 27518 27539 27556
intro 27557
mp 27521 27522 27558
intro 27559
mp 27505 1907 27560
intro 27561
+ 934 0
= 27563 462
imp 27564 89
all 27565
imp 27566 89
imp 27567 89
imp 24968 27568
imp 27569 89
spec 27503 0 1907
spec 664 127 1907
mp 24968 1907 27572
* 462 208
+ 27574 0
= 27575 183
spec 27565 208 1907
+ 25456 0
= 27578 1
+ 670 462
= 25300 1
+ 64 1
+ 64 183
= 27582 27583
= 1 502
= 1 183
refl 6
law 27587
subst 27586 6 462 1907 27588
refl 462
law 27590
subst 27585 462 6 27589 27591
+ 58 6
refl 27593
law 27594
subst 27584 6 462 27592 27595
subst 27581 27540 183 27554 27596
mulS 462 1
law 27598
add0 27574
law 27600
subst 27579 27574 27580 27599 27601
subst 27579 27580 183 27597 27602
mp 27576 27577 27603
intro 27604
mp 27567 27573 27605
intro 27606
mp 27570 27571 27607
intro 27608
mp 27505 1907 27609
intro 27610
mp 27507 27562 27611
intro 27612
dne 27613
mp 27505 1907 27614
intro 27615
gen 27616
mp 674 27493 27617
intro 27618
dne 27619
intro 27620
mp 669 1907 1907
intro 27622
intro 27623
mp 677 1907 27624
intro 27625
dne 27626
mp 669 27621 27627
mp 27487 1907 27628
intro 27629
gen 27630
mp 680 1907 27631
intro 27632
dne 27633
intro 27634
gen 27635
mp 27435 27476 27636
gen 27637
mp 683 27423 27638
intro 27639
gen 25664
mp 665 27640 27641
intro 27642
spec 213 1 1907
mp 207 27644 25639
intro 27645
gen 27646
mp 660 27643 27647
intro 27648
mp 102 1907 23860
spec 92 1 1907
mp 92 1907 27651
intro 1907
intro 27653
gen 27654
mp 651 27652 27655
intro 27656
mp 654 27650 27657
intro 27658
gen 27659
mp 658 27649 27660
intro 27661
spec 229 1 1907
spec 228 0 27663
mp 646 27664 1907
mp 112 27665 2253
intro 27666
gen 27667
mp 648 27662 27668
intro 27669
= 831 898
imp 27671 89
all 27672
imp 27673 89
* 127 64
= 27675 69
spec 27672 64 1907
* 142 3686
= 27678 1
* 400 5
* 829 17
= 27681 1775
refl 27680
law 27683
subst 27682 400 17 1907 27684
= 1 27681
spec 16883 5 16889
subst 27686 27680 27675 27687 27684
subst 27679 27680 69 27685 27688
mp 27676 27677 27689
intro 27690
mp 27674 1907 27691
intro 27692
gen 27693
mp 403 1907 27694
intro 27695
dne 27696
intro 27697
gen 27698
gen 27699
gen 27700
mp 643 27670 27701
intro 27702
imp 746 557
imp 344 27704
all 27705
imp 27706 1613
spec 619 5 1907
spec 27707 1 27708
spec 21813 1 1907
mp 335 5484 1907
intro 27711
mp 622 17822 27712
intro 27713
mp 625 27710 27714
intro 27715
mp 21815 1907 27716
intro 27717
intro 27718
intro 27719
gen 27720
mp 614 27709 27721
mp 617 1907 27722
intro 27723
dne 27724
intro 27725
mp 629 1907 27726
intro 5384
mp 612 1907 27195
intro 27729
dne 27730
mp 335 27728 27731
intro 27732
mp 612 1907 22852
intro 27734
dne 27735
mp 573 27733 27736
intro 27737
mp 622 1907 1907
intro 27739
intro 27740
mp 624 1907 27741
intro 27742
dne 27743
mp 622 27738 27744
intro 27745
mp 624 1907 17824
intro 27747
dne 27748
mp 344 27746 27749
intro 27750
mp 625 27751 1907
mp 1185 1907 27752
intro 27753
gen 27754
mp 627 1907 27755
intro 27756
dne 27757
intro 27758
mp 630 27727 27759
intro 27760
gen 27761
gen 27762
mp 635 27703 27763
intro 27764
spec 610 1 1907
mp 337 27766 1907
imp 869 16561
imp 344 27768
spec 27769 1 1907
mp 344 27770 1907
imp 408 368
imp 5462 27772
spec 411 5 17942
spec 27773 127 27774
mp 335 27775 1907
mp 5416 27776 1907
mp 746 27771 27777
spec 27773 17 27774
mp 335 27779 1907
mp 5462 27780 1907
mp 573 27778 27781
intro 27782
mp 605 1907 27195
intro 27784
dne 27785
mp 335 27783 27786
intro 27787
mp 605 1907 17824
intro 27789
dne 27790
mp 344 27788 27791
intro 27792
mp 606 27793 1907
mp 89 1907 27794
intro 27795
gen 27796
mp 608 27767 27797
intro 27798
dne 27799
intro 27800
dne 27801
intro 27802
intro 27803
gen 27804
intro 27805
gen 27806
gen 27807
mp 620 27765 27808
intro 27809
imp 387 610
all 27811
all 27812
imp 2213 610
spec 27812 208 1907
spec 27814 1 27815
mp 2209 27816 2217
gen 27817
intro 27818
all 27814
imp 27812 27820
all 27821
imp 2227 610
all 27823
ind 27812
mp 27824 27825 2259
spec 398 1 1907
mp 331 27827 21794
mp 345 27828 1907
imp 23094 89
imp 687 610
spec 27831 1 1907
mp 387 27832 1907
mp 331 5369 1907
mp 1287 27834 5377
intro 27835
mp 337 27833 27836
imp 16565 89
spec 16564 1 1907
mp 573 17822 27781
intro 27840
mp 23092 27839 27841
intro 27842
intro 27843
mp 335 27844 27786
intro 27845
mp 344 27846 27791
intro 27847
mp 606 27848 1907
mp 27838 1907 27849
intro 27850
gen 27851
mp 608 27837 27852
intro 27853
dne 27854
intro 27855
mp 387 1907 1907
intro 27857
intro 27858
mp 389 1907 27859
intro 27860
dne 27861
mp 387 27856 27862
intro 27863
mp 389 1907 5372
intro 27865
dne 27866
mp 331 27864 27867
intro 27868
mp 390 1907 1907
intro 27870
intro 27871
mp 392 1907 27872
intro 27873
dne 27874
mp 390 27869 27875
intro 27876
mp 392 1907 27195
intro 27878
dne 27879
mp 335 27877 27880
intro 27881
mp 393 27882 1907
mp 27830 1907 27883
intro 27884
gen 27885
mp 395 27829 27886
intro 27887
dne 27888
mp 609 1907 27889
intro 27890
imp 92 89
imp 344 27892
imp 27893 89
spec 607 1 1907
mp 92 17822 27651
intro 27896
mp 27894 27895 27897
intro 27898
mp 609 1907 27899
intro 27900
mp 345 27891 27901
intro 27902
dne 27903
mp 609 1907 27904
intro 27905
= 1293 5
imp 27907 89
all 27908
imp 27909 89
imp 27910 89
imp 604 27911
imp 27912 89
spec 607 326 1907
mp 604 1907 1907
spec 102 326 1907
subst 27910 0 1 4716 27916
mp 27910 27915 27917
intro 27918
mp 27913 27914 27919
intro 27920
mp 609 1907 27921
intro 27922
mp 207 27906 27923
intro 27924
dne 27925
intro 27926
intro 27927
imp 897 610
spec 27929 1 1907
mp 687 27930 2391
intro 27931
gen 27932
mp 27812 27928 27933
intro 27934
gen 27935
intro 27936
gen 27937
mp 27822 27826 27938
mp 27813 27819 27939
mp 611 27810 27940
intro 27941
= 8 51
imp 27943 89
all 27944
imp 27945 89
imp 597 89
imp 27946 27947
imp 331 27948
all 27949
* 326 326
= 20059 27951
imp 27952 89
all 27953
imp 27954 89
= 20059 436
imp 27956 89
all 27957
imp 27958 89
imp 219 27947
imp 331 27960
all 27961
imp 27962 604
imp 27959 27963
imp 593 27964
spec 588 326 1907
spec 27965 51 27966
mp 593 27967 18420
= 20215 27951
spec 27953 51 1907
= 1 27951
= 27951 1
* 3444 3444
= 27973 1
* 51 3444
+ 27975 27975
= 27976 1
+ 3444 27975
= 27978 3454
= 27975 1
+ 419 419
= 27981 1
+ 51 419
= 27983 290
refl 27983
law 27985
subst 27984 419 51 9894 27986
+ 1 419
= 27981 27988
refl 27981
law 27990
subst 27989 419 51 9894 27991
subst 27982 27983 3444 27987 27992
spec 9901 51 9902
subst 27980 27981 3444 27993 27994
refl 27978
law 27996
subst 27979 27975 3444 27995 27997
+ 1 27975
= 27976 27999
refl 27976
law 28001
subst 28000 27975 3444 27995 28002
subst 27977 27978 20197 27998 28003
spec 3819 3444 3825
subst 27974 27976 20197 28004 28005
subst 27974 20197 3446 20198 28006
* 3444 326
= 28008 3817
refl 28008
law 28010
subst 28009 326 3444 3524 28011
= 27951 5802
refl 27951
law 28014
subst 28013 326 3444 3524 28015
subst 27972 28008 27973 28012 28016
subst 27972 27973 3446 28007 28017
subst 27971 27951 3446 28018 28015
subst 20218 3446 27951 28019 20223
mp 27969 27970 28020
intro 28021
mp 27955 27968 28022
= 327 51
imp 28024 89
all 28025
imp 28026 89
spec 196 51 1907
spec 22758 1 22759
spec 22757 51 28029
mp 331 28030 1907
mp 27946 28031 1907
mp 28027 28028 28032
intro 28033
intro 28034
intro 28035
gen 28036
mp 27950 28023 28037
mp 604 27942 28038
intro 28039
all 16524
imp 28041 574
imp 331 28042
all 28043
imp 28044 89
imp 496 28045
imp 28046 89
imp 584 28047
imp 28047 584
imp 28049 89
imp 28048 28050
spec 568 5 1907
mp 28049 1907 1907
intro 28053
intro 28054
mp 28051 28052 28055
intro 28056
dne 28057
mp 496 1907 1907
imp 16468 16561
imp 331 28060
spec 28061 1 1907
mp 331 28062 1907
imp 2245 89
imp 28064 16468
spec 432 5 1907
spec 28065 1 28066
imp 16487 89
all 28068
spec 484 17 1907
* 462 462
+ 28071 1
= 28072 142
imp 28073 89
all 28074
imp 28075 89
= 503 28071
imp 28077 89
all 28078
imp 28079 89
= 4342 5956
imp 28081 89
all 28082
imp 28083 89
+ 5956 1
= 28085 5
imp 28086 89
all 28087
imp 28088 89
imp 28089 4356
imp 28084 28090
spec 4371 1636 4373
spec 28091 127 28092
mp 28080 28093 1907
= 28072 247
imp 28095 89
all 28096
imp 28097 89
= 28085 246
imp 28099 89
all 28100
imp 28101 89
= 534 5
imp 28103 89
all 28104
imp 28105 89
imp 28106 28089
imp 28102 28107
* 926 926
+ 28109 1
= 28110 17
imp 28111 89
all 28112
imp 28113 89
= 28110 5
imp 28115 89
all 28116
imp 28117 89
imp 123 28118
imp 28114 28119
all 28120
spec 140 1636 1907
spec 28121 249 28122
spec 28108 127 28123
= 28085 69
imp 28125 89
all 28126
imp 28127 89
imp 21154 28128
imp 21150 28129
= 4342 127
imp 28131 89
all 28132
imp 28133 89
= 25341 163
imp 28135 89
all 28136
imp 28137 89
imp 123 28138
imp 28134 28139
all 28140
= 4360 127
imp 28142 89
all 28143
imp 28144 89
= 25411 163
imp 28146 89
all 28147
imp 28148 89
imp 123 28149
imp 28145 28150
all 28151
all 28152
spec 172 183 1907
spec 28153 1 28154
spec 28141 183 28155
spec 28130 1 28156
imp 136 21154
imp 507 28158
= 4342 17
imp 28160 89
all 28161
imp 28162 89
imp 123 4356
imp 28163 28164
all 28165
spec 140 183 1907
spec 28166 5 28167
spec 28159 1 28168
mp 2241 28169 1907
imp 16504 136
spec 28171 1 1907
mp 16487 28172 1907
mp 123 28170 28173
mp 2245 28157 28174
mp 2245 28175 28174
mp 28098 28124 28176
mp 16480 1907 1907
intro 28178
intro 28179
mp 16486 1907 28180
intro 28181
dne 28182
mp 16480 28177 28183
mp 28076 28094 28184
mp 5707 5708 28185
mp 89 1907 28186
intro 28187
gen 28188
mp 28069 28070 28189
intro 28190
dne 28191
intro 28192
mp 430 28067 28193
mp 219 28063 28194
mp 573 28195 1907
intro 28196
intro 28197
intro 28198
gen 28199
mp 28044 28059 28200
intro 28201
mp 28047 28058 28202
intro 28203
intro 28204
intro 28205
gen 28206
gen 28207
mp 589 28040 28208
intro 28209
mp 331 1907 5375
imp 550 89
all 28212
spec 484 5 1907
imp 17467 89
imp 2245 345
imp 16661 28216
imp 408 28217
spec 500 5 1907
spec 28218 17 28219
mp 5462 28220 1907
mp 496 28221 1907
imp 201 2245
imp 25024 28223
spec 21157 208 21158
spec 28224 17 28225
imp 136 2386
spec 190 5 1907
spec 28227 1 28228
spec 16488 1 1907
mp 550 28230 1907
mp 123 28229 28231
mp 188 28226 28232
imp 16487 897
spec 532 17 1907
mp 16661 28235 17473
spec 28234 1 28236
mp 550 28237 1907
mp 687 28233 28238
mp 1279 28222 28239
mp 28215 28240 1907
mp 89 1907 28241
intro 28242
gen 28243
mp 28213 28214 28244
intro 28245
dne 28246
intro 28247
intro 28248
intro 28249
gen 28250
mp 560 28211 28251
intro 28252
intro 28253
mp 564 1907 28254
mp 331 27827 1907
mp 345 28256 1907
all 16505
imp 28258 16561
imp 331 28259
spec 28260 1 1907
spec 371 1 1907
spec 370 17 28262
= 64 17
spec 571 5 1907
= 3686 1
subst 11041 59 64 15785 15875
subst 28266 59 17 1907 28267
mp 28264 28265 28268
intro 28269
mp 573 28263 28270
mp 16661 17550 1907
mp 707 17546 28272
mp 1649 28273 17554
intro 28274
mp 258 28271 28275
mp 206 28276 16726
intro 28277
mp 3436 16688 28278
mp 298 21786 28279
imp 2245 967
spec 204 5 1907
spec 28281 17 28282
mp 1279 28283 1907
subst 17895 51 1 5377 5880
subst 11041 59 5 28285 15875
subst 966 59 17 1907 28286
mp 1004 28284 28287
intro 28288
mp 336 28289 21791
intro 28290
mp 5366 28280 28291
mp 331 28261 28292
= 5473 795
imp 28294 89
all 28295
imp 28296 89
imp 28297 28171
= 534 1075
imp 28299 89
all 28300
imp 28301 89
= 442 1075
imp 28303 89
all 28304
imp 28305 89
= 4360 436
imp 28307 89
all 28308
imp 28309 89
imp 28310 89
imp 28306 28311
imp 28312 89
imp 28313 123
imp 28302 28314
all 28315
spec 554 127 1907
spec 28316 5 28317
spec 28298 1 28318
all 901
imp 28320 89
= 534 898
imp 28322 89
all 28323
imp 28324 89
= 5473 950
imp 28326 89
all 28327
imp 28328 89
= 16776 5
imp 28330 89
all 28331
imp 28332 89
= 5473 5
imp 28334 89
all 28335
imp 28336 89
imp 28333 28337
imp 28329 28338
= 5949 17
imp 28340 89
all 28341
imp 28342 89
= 5949 5
imp 28344 89
all 28345
imp 28346 89
imp 123 28347
imp 28343 28348
all 28349
spec 140 247 1907
spec 28350 69 28351
spec 28339 127 28352
= 128 142
imp 28354 89
all 28355
imp 28356 89
= 5473 829
imp 28358 89
all 28359
imp 28360 89
imp 136 28361
imp 28357 28362
= 143 795
imp 28364 89
all 28365
imp 28366 89
= 162 796
imp 28368 89
all 28369
imp 28370 89
imp 123 28371
imp 28367 28372
all 28373
= 24577 163
imp 28375 89
all 28376
imp 28377 89
imp 123 28378
imp 25012 28379
all 28380
all 28381
spec 172 5 1907
spec 28382 17 28383
spec 28374 5 28384
spec 28363 5 28385
imp 132 89
imp 1809 89
imp 28388 24138
spec 221 17 1907
spec 28389 5 28390
mp 28387 28391 1907
mp 1043 28386 28392
mp 23134 28393 23177
mp 28325 28353 28394
= 69 127
imp 23157 28333
spec 125 69 1907
spec 28397 127 28398
mp 28396 28399 1907
mp 28321 28395 28400
mp 16523 28319 28401
mp 16487 28402 1907
intro 28403
gen 28404
mp 28041 28293 28405
mp 573 28406 28270
mp 89 1907 28407
intro 28408
all 16488
spec 28260 5 1907
mp 496 28411 1907
= 5949 795
imp 28413 89
all 28414
imp 28415 89
imp 16504 1809
imp 28416 28417
spec 28316 17 28317
spec 28418 1 28419
= 5473 898
imp 28421 89
all 28422
imp 28423 89
= 5949 950
imp 28425 89
all 28426
imp 28427 89
imp 28333 28347
imp 28428 28429
= 5964 17
imp 28431 89
all 28432
imp 28433 89
= 5964 5
imp 28435 89
all 28436
imp 28437 89
imp 123 28438
imp 28434 28439
all 28440
spec 140 246 1907
spec 28441 69 28442
spec 28430 127 28443
= 5949 829
imp 28445 89
all 28446
imp 28447 89
imp 1809 28448
imp 4402 28449
= 24577 796
imp 28451 89
all 28452
imp 28453 89
imp 123 28454
imp 21355 28455
all 28456
= 27004 163
imp 28458 89
all 28459
imp 28460 89
imp 123 28461
imp 21367 28462
all 28463
all 28464
spec 172 17 1907
spec 28465 17 28466
spec 28457 17 28467
spec 28450 5 28468
mp 16809 28469 16830
mp 132 28470 1907
mp 28424 28444 28471
mp 28321 28472 28400
mp 16476 28420 28473
mp 16487 28474 1907
intro 28475
gen 28476
mp 28410 28412 28477
mp 5462 28478 1907
mp 89 1907 28479
intro 28480
mp 215 28409 28481
intro 28482
dne 28483
mp 89 1907 28484
intro 28485
gen 28486
mp 334 1907 28487
intro 28488
dne 28489
intro 28490
mp 387 28491 27862
intro 28492
mp 331 28493 27867
intro 28494
mp 390 28495 27875
intro 28496
mp 335 28497 27880
intro 28498
mp 393 28499 1907
mp 89 1907 28500
intro 28501
gen 28502
mp 395 28257 28503
intro 28504
dne 28505
intro 28506
dne 28507
intro 28508
mp 560 1907 1907
intro 28510
intro 28511
mp 562 1907 28512
intro 28513
dne 28514
mp 560 28509 28515
intro 28516
mp 562 1907 5372
intro 28518
dne 28519
mp 331 28517 28520
intro 28521
mp 563 28522 1907
intro 28523
mp 565 28255 28524
intro 28525
gen 28526
mp 569 28210 28527
intro 28528
spec 432 1 1907
spec 431 5 28530
= 543 127
imp 28532 89
all 28533
imp 28534 89
spec 196 17 1907
+ 436 1
= 28537 127
imp 28538 89
all 28539
imp 28540 89
= 503 1636
imp 28542 89
all 28543
imp 28544 89
+ 1636 1
= 28546 5
imp 28547 89
all 28548
imp 28549 89
imp 28550 21154
imp 28545 28551
* 208 208
spec 28166 28553 28167
spec 28552 17 28554
mp 547 1907 1907
intro 28556
intro 28557
mp 549 1907 28558
intro 28559
dne 28560
mp 547 28555 28561
= 28537 246
imp 28563 89
all 28564
imp 28565 89
= 28546 1407
imp 28567 89
all 28568
imp 28569 89
imp 28337 28550
imp 28570 28571
= 28072 17
imp 28573 89
all 28574
imp 28575 89
= 28072 5
imp 28577 89
all 28578
imp 28579 89
imp 123 28580
imp 28576 28581
all 28582
spec 140 28553 1907
spec 28583 247 28584
spec 28572 17 28585
= 28546 163
imp 28587 89
all 28588
imp 28589 89
imp 201 28590
imp 1279 28591
* 462 17
+ 28593 1
= 28594 829
imp 28595 89
all 28596
imp 28597 89
imp 123 28598
imp 5917 28599
all 28600
* 502 17
+ 28602 1
= 28603 163
imp 28604 89
all 28605
imp 28606 89
imp 123 28607
imp 507 28608
all 28609
all 28610
spec 172 208 1907
spec 28611 5 28612
spec 28601 208 28613
spec 28592 5 28614
mp 387 28615 1907
mp 387 28616 1907
mp 28566 28586 28617
mp 538 28618 1907
mp 28541 28562 28619
mp 28535 28536 28620
intro 28621
mp 388 28531 28622
intro 28623
intro 28624
gen 28625
gen 28626
gen 28627
mp 555 28529 28628
intro 28629
imp 550 687
imp 16661 28631
spec 529 5 1907
spec 28632 1 28633
mp 496 28634 1907
mp 461 28635 1907
intro 28636
gen 28637
intro 28638
gen 28639
mp 533 28630 28640
intro 28641
= 534 17
imp 28643 89
all 28644
imp 28645 89
= 184 246
imp 28647 89
all 28648
imp 28649 89
= 543 1407
imp 28651 89
all 28652
imp 28653 89
imp 28337 2245
imp 28654 28655
spec 21157 247 21158
spec 28656 5 28657
spec 525 5 1907
mp 496 28659 1907
mp 28650 28658 28660
= 534 247
imp 28662 89
all 28663
imp 28664 89
= 5473 246
imp 28666 89
all 28667
imp 28668 89
imp 28106 28337
imp 28669 28670
spec 28350 249 28351
spec 28671 5 28672
= 5473 69
imp 28674 89
all 28675
imp 28676 89
imp 136 28677
imp 132 28678
spec 28382 1 28383
spec 170 5 28680
spec 28679 1 28681
mp 123 28682 1907
mp 123 28683 1907
mp 28665 28673 28684
mp 454 1907 1907
intro 28686
intro 28687
mp 460 1907 28688
intro 28689
dne 28690
mp 454 28685 28691
mp 28646 28661 28692
mp 21236 21237 28693
intro 28694
mp 215 5935 28695
intro 28696
intro 28697
gen 28698
gen 28699
mp 530 28642 28700
intro 28701
s 3800
+ 28703 1
= 28704 247
imp 28705 89
all 28706
imp 28707 89
= 7 28703
imp 28709 89
all 28710
imp 28711 89
= 184 16637
imp 28713 89
all 28714
imp 28715 89
= 16638 5
imp 28717 89
all 28718
imp 28719 89
imp 28720 201
imp 28716 28721
s 55
spec 2248 28723 2249
spec 28722 249 28724
= 208 28723
= 6 1
imp 28727 201
spec 125 208 1907
spec 28728 28723 28729
= 1 28703
= 28703 1
= 1 21024
= 21024 1
s 5282
s 21579
= 28736 208
add0 1
law 28738
refl 28735
law 28740
subst 28737 5282 1 28739 28741
addS 1 0
law 28743
subst 28734 28735 208 28742 28744
refl 6671
law 28746
subst 28733 6671 208 28745 28747
= 28703 208
refl 28723
law 28750
subst 28749 55 1 5261 28751
subst 28732 208 6671 28748 28752
subst 28732 6671 290 21028 28753
subst 28731 28723 290 28754 28751
subst 28727 6671 290 21028 28748
subst 28727 290 28723 28755 28756
mp 28726 28730 28757
mp 28712 28725 28758
= 16638 246
imp 28760 89
all 28761
imp 28762 89
imp 28106 28720
imp 28763 28764
= 23136 17
imp 28766 89
all 28767
imp 28768 89
= 23136 5
imp 28770 89
all 28771
imp 28772 89
imp 123 28773
imp 28769 28774
all 28775
spec 140 28723 1907
spec 28776 249 28777
spec 28765 249 28778
= 16638 69
imp 28780 89
all 28781
imp 28782 89
imp 123 28783
imp 294 28784
imp 496 28785
spec 16670 1 16671
spec 16669 1 28787
spec 28786 1 28788
mp 331 28789 1907
mp 331 22900 1907
mp 298 28790 28791
mp 107 28792 16731
mp 28708 28779 28793
= 249 249
imp 4710 28106
spec 125 249 1907
spec 28796 249 28797
mp 28795 28798 4324
mp 446 28794 28799
mp 28708 28759 28800
intro 28801
gen 28802
mp 526 28702 28803
intro 28804
= 509 28602
imp 28806 89
all 28807
imp 28808 89
s 1501
+ 28810 1
* 926 127
= 28811 28812
imp 28813 89
all 28814
imp 28815 89
+ 28812 1
= 28817 5
imp 28818 89
all 28819
imp 28820 89
= 28811 5
imp 28822 89
all 28823
imp 28824 89
imp 28821 28825
imp 28816 28826
s 11573
+ 28828 1
= 28829 17
imp 28830 89
all 28831
imp 28832 89
= 28829 5
imp 28834 89
all 28835
imp 28836 89
imp 123 28837
imp 28833 28838
all 28839
s 163
spec 140 28841 1907
spec 28840 25051 28842
spec 28827 70 28843
+ 161 51
+ 28845 1
= 28846 28602
imp 28847 89
all 28848
imp 28849 89
= 509 28845
imp 28851 89
all 28852
imp 28853 89
+ 1501 51
= 28811 28855
imp 28856 89
all 28857
imp 28858 89
+ 28855 1
= 28860 5
imp 28861 89
all 28862
imp 28863 89
imp 28864 28825
imp 28859 28865
+ 163 51
spec 28840 28867 28842
spec 28866 25051 28868
= 28841 28867
= 508 1
imp 28871 28825
spec 125 28841 1907
spec 28872 28867 28873
+ 51 2110
= 1 28845
= 28845 1
+ 2110 51
+ 1 1094
= 6344 28879
spec 15 2110 1907
spec 28880 51 28881
= 28845 6671
refl 28867
law 28884
subst 28883 163 2110 6594 28885
subst 28877 28878 28875 28882 28886
subst 28876 28867 28875 28887 28885
s 2110
+ 1094 51
= 1 28890
= 28890 1
+ 2110 0
s 28893
+ 1094 0
s 28895
= 28896 208
add0 2110
law 28898
refl 28894
law 28900
subst 28897 28893 2110 28899 28901
addS 2110 0
law 28903
subst 28892 28894 28889 28902 28904
refl 28878
law 28906
subst 28891 28878 28889 28905 28907
= 508 208
refl 28841
law 28910
subst 28909 163 2110 6594 28911
subst 28871 28889 28878 28908 28912
subst 28871 28878 28875 28882 28913
subst 28871 28875 28867 28888 28914
mp 28870 28874 28915
mp 28854 28869 28916
+ 161 17
+ 28918 1
= 28919 28602
imp 28920 89
all 28921
imp 28922 89
= 28846 28918
imp 28924 89
all 28925
imp 28926 89
+ 1501 127
= 28860 28928
imp 28929 89
all 28930
imp 28931 89
+ 28928 1
= 28933 5
imp 28934 89
all 28935
imp 28936 89
imp 28937 28864
imp 28932 28938
+ 11573 51
+ 28940 1
= 28941 17
imp 28942 89
all 28943
imp 28944 89
= 28941 5
imp 28946 89
all 28947
imp 28948 89
imp 123 28949
imp 28945 28950
all 28951
+ 163 5
spec 140 28867 1907
spec 28952 28953 28954
spec 28939 25051 28955
= 162 161
imp 28957 89
all 28958
imp 28959 89
+ 1501 1
= 28961 1501
imp 28962 89
all 28963
imp 28964 89
+ 1501 5
= 28860 28966
imp 28967 89
all 28968
imp 28969 89
imp 298 28970
imp 28965 28971
+ 11573 1
= 28973 11573
imp 28974 89
all 28975
imp 28976 89
+ 11573 17
+ 28978 1
+ 11573 5
= 28979 28980
imp 28981 89
all 28982
imp 28983 89
imp 123 28984
imp 28977 28985
all 28986
+ 17189 1
= 28988 127
imp 28989 89
all 28990
imp 28991 89
+ 17189 17
+ 28993 1
= 28994 150
imp 28995 89
all 28996
imp 28997 89
imp 123 28998
imp 28992 28999
all 29000
all 29001
spec 159 163 1907
spec 29002 163 29003
spec 28987 51 29004
spec 28972 5 29005
spec 107 163 1907
mp 28960 29006 29007
mp 294 29008 1907
mp 28927 28956 29009
= 28953 25051
= 28918 1
imp 29012 28937
spec 125 28953 1907
spec 29013 25051 29014
+ 5 2110
= 1 28602
= 28602 1
* 6636 5
* 15922 17
= 29020 1
+ 3800 163
+ 4419 161
= 29023 1
+ 5 163
+ 17 161
= 29026 25
refl 29025
law 29028
subst 29027 163 2110 6594 29029
= 29023 6598
refl 29022
law 29032
subst 29031 3800 5 5855 29033
subst 29024 29025 29016 29030 29034
* 15922 1
+ 55 831
= 29036 29037
spec 3823 127 3824
spec 29038 5 29039
subst 29021 29022 29016 29035 29040
= 28602 1775
= 502 1
= 1 6650
= 6650 1
s 21473
s 21614
= 29047 208
refl 29046
law 29049
subst 29048 21473 127 24529 29050
addS 127 0
law 29052
subst 29045 29046 462 29051 29053
refl 6648
law 29055
subst 29044 6648 462 29054 29056
subst 29043 6648 6636 6656 29057
refl 25051
law 29059
subst 29042 462 6636 29058 29060
subst 29018 29019 29016 29041 29061
subst 29017 25051 29016 29062 29060
+ 2110 5
spec 28880 5 28881
= 28918 42
refl 28953
law 29067
subst 29066 163 2110 6594 29068
subst 29012 29064 29016 29065 29069
subst 29012 29016 25051 29063 29070
mp 29011 29015 29071
mp 28923 29010 29072
mp 28850 28917 29073
mp 28809 28844 29074
= 28817 829
imp 29076 89
all 29077
imp 29078 89
imp 136 29079
imp 18023 29080
= 25411 796
imp 29082 89
all 29083
imp 29084 89
imp 123 29085
imp 18033 29086
all 29087
= 25492 163
imp 29089 89
all 29090
imp 29091 89
imp 123 29092
imp 18048 29093
all 29094
all 29095
spec 172 462 1907
spec 29096 17 29097
spec 29088 5 29098
spec 29081 1 29099
mp 507 29100 1907
mp 123 29101 1907
mp 28607 29075 29102
intro 29103
intro 29104
intro 29105
gen 29106
gen 29107
gen 29108
gen 29109
mp 520 28805 29110
intro 29111
imp 967 345
imp 16560 29113
imp 408 29114
spec 491 5 1907
spec 29115 1 29116
mp 368 29117 1907
spec 5367 5 5368
mp 496 29119 1907
mp 1662 29120 23391
intro 29121
mp 487 29118 29122
spec 28281 1 28282
mp 201 29124 1907
mp 202 29123 29125
intro 29126
intro 29127
intro 29128
gen 29129
gen 29130
mp 501 29112 29131
intro 29132
mp 341 1907 1907
intro 29134
intro 29135
mp 343 1907 29136
intro 29137
dne 29138
spec 340 5 29139
mp 368 29140 1907
mp 487 29141 1907
mp 119 1907 29142
intro 29143
intro 29144
intro 29145
intro 29146
gen 29147
gen 29148
mp 492 29133 29149
intro 29150
= 442 183
imp 29152 89
all 29153
imp 29154 89
= 27509 436
imp 29156 89
all 29157
imp 29158 89
imp 29159 89
imp 29155 29160
imp 29161 89
imp 29162 89
all 29163
imp 29164 89
imp 484 29165
all 29166
= 442 0
imp 29168 89
all 29169
imp 29170 89
= 290 436
imp 29172 89
all 29173
imp 29174 89
imp 29175 89
imp 29171 29176
imp 29177 89
imp 29178 89
all 29179
imp 29180 89
ind 484
spec 29179 0 1907
mp 426 29183 1907
intro 29184
mp 29181 29182 29185
= 442 502
imp 29187 89
all 29188
imp 29189 89
s 502
+ 29191 1
= 29192 436
imp 29193 89
all 29194
imp 29195 89
imp 29196 89
imp 29190 29197
imp 29198 89
imp 29199 89
all 29200
imp 29201 89
imp 550 29202
spec 480 5 1907
spec 29203 1 29204
mp 461 29205 1907
mp 478 1907 29206
intro 29207
gen 29208
mp 483 1907 29209
intro 29210
dne 29211
intro 29212
gen 29213
mp 29167 29186 29214
mp 485 29151 29215
intro 29216
= 28537 183
imp 29218 89
all 29219
imp 29220 89
s 6
* 29222 29222
= 27509 29223
imp 29224 89
all 29225
imp 29226 89
imp 29227 89
imp 29221 29228
imp 29229 89
spec 476 208 1907
* 27508 27508
= 7 29232
imp 29233 89
all 29234
imp 29235 89
imp 29236 89
imp 28550 29237
imp 29238 89
= 8 1636
imp 29240 89
all 29241
imp 29242 89
= 436 1
imp 29243 29244
imp 28550 29245
spec 229 28553 1907
spec 29246 6 29247
imp 27532 89
= 8 462
imp 29250 89
all 29251
imp 29252 89
imp 29249 29253
spec 432 6 1907
spec 29254 28553 29255
mp 29160 29256 1907
mp 29221 29248 29257
mp 458 1907 1907
intro 29259
intro 29260
mp 460 1907 29261
intro 29262
dne 29263
mp 458 29258 29264
spec 449 208 1907
subst 29239 28553 6 29265 29266
mp 29230 29231 29267
intro 29268
mp 478 1907 29269
intro 29270
spec 476 1 1907
imp 136 28106
imp 538 29273
= 5473 17
imp 29275 89
all 29276
imp 29277 89
imp 123 28337
imp 29278 29279
all 29280
spec 140 249 1907
spec 29281 5 29282
spec 29274 6 29283
mp 454 29284 28691
mp 21285 29285 21302
mp 29155 1907 29286
mp 29159 29287 1907
intro 29288
mp 29162 29272 29289
intro 29290
mp 478 1907 29291
intro 29292
mp 29160 29271 29293
intro 29294
dne 29295
intro 29296
gen 29297
gen 29298
mp 481 29217 29299
intro 29300
spec 107 249 1907
mp 446 1907 29302
spec 440 1 1907
mp 440 29303 29304
intro 29305
gen 29306
mp 450 29301 29307
intro 29308
s 249
+ 29310 5251
= 29311 28553
spec 438 5251 1907
+ 434 5846
= 29314 1
+ 1 20664
+ 51 29316
= 1 436
* 290 290
* 3457 3457
= 29320 1
+ 290 20664
spec 3461 1 3462
spec 3460 20664 29323
* 1 290
+ 9899 29325
* 51 3457
* 5 3457
+ 29327 29328
= 29329 1
+ 290 29325
+ 3457 29328
= 29332 3458
= 29328 1
+ 52 249
+ 5809 247
= 29336 20849
refl 29335
law 29338
subst 29337 52 1 5815 29339
spec 5827 1 5829
subst 29334 29335 20664 29340 29341
refl 29331
law 29343
subst 29333 29325 20664 29342 29344
+ 1 29328
= 29329 29346
= 29327 1
+ 419 3800
= 29349 1
+ 51 55
+ 51 3800
= 29352 290
refl 29351
law 29354
subst 29353 55 1 5261 29355
= 29349 5265
refl 9900
law 29358
subst 29357 419 51 9894 29359
subst 29350 29351 290 29356 29360
spec 9901 1 9902
subst 29348 9900 290 29361 29362
refl 29326
law 29364
subst 29347 9899 290 29363 29365
subst 29330 29331 29322 29345 29366
spec 3823 1 3824
spec 3822 290 29368
subst 29321 29326 29322 29367 29369
subst 29321 29322 29317 29324 29370
* 290 208
* 3457 6
= 29373 3820
refl 29372
law 29375
subst 29374 208 290 28756 29376
* 1 6
= 436 29378
refl 28553
law 29380
subst 29379 208 290 28756 29381
subst 29244 29372 29319 29377 29382
subst 29244 29319 29317 29371 29383
subst 29318 28553 29317 29384 29381
+ 51 249
+ 29386 5251
+ 51 247
+ 29388 5846
= 29389 1
+ 249 5251
+ 51 29391
+ 247 5846
+ 51 29393
= 29394 290
= 29393 1
+ 1 20646
+ 5 20658
= 29398 8
refl 29397
law 29400
subst 29399 20646 20664 20852 29401
spec 20697 1 20702
subst 29396 29397 29316 29402 29403
refl 29392
law 29405
subst 29395 29391 29316 29404 29406
+ 29388 1
+ 51 442
= 29408 29409
spec 3461 249 3462
spec 29410 5251 29411
subst 29390 29392 29317 29407 29412
+ 1 5846
= 29314 29414
= 434 1
+ 249 51
spec 20850 51 20851
+ 247 51
= 1 29419
= 29419 1
+ 249 0
s 29422
+ 247 0
s 29424
= 29425 208
add0 249
law 29427
refl 29423
law 29429
subst 29426 29422 249 29428 29430
addS 249 0
law 29432
subst 29421 29423 29310 29431 29433
refl 29417
law 29435
subst 29420 29417 29310 29434 29436
subst 29416 29417 29386 29418 29437
refl 29311
law 29439
subst 29415 29310 29386 29438 29440
subst 29315 29387 29317 29413 29441
subst 29315 29317 28553 29385 29442
mp 29312 29313 29443
intro 29444
gen 29445
mp 441 29309 29446
intro 29447
mp 201 1907 25551
intro 29449
dne 29450
intro 29451
gen 29452
gen 29453
mp 433 29448 29454
intro 29455
spec 225 1 1907
spec 224 5 29457
mp 219 29458 27102
imp 966 136
spec 125 5 1907
spec 29460 1 29461
subst 338 1 5 1907 4715
mp 119 29462 29463
mp 123 1907 29464
intro 29465
mp 346 29459 29466
intro 29467
gen 29468
gen 29469
mp 429 29456 29470
intro 29471
+ 314 0
= 29473 0
spec 416 0 1907
= 29473 1
+ 0 0
add0 0
law 29478
= 29473 5282
refl 29473
law 29481
subst 29480 314 0 4712 29482
subst 29476 29477 0 29479 29483
mp 29474 29475 29484
intro 29485
mp 418 1907 29486
= 3511 419
spec 421 0 1907
= 3511 1
subst 29490 51 419 17855 3515
mp 29488 29489 29491
intro 29492
mp 423 29487 29493
intro 29494
mp 426 29472 29495
intro 29496
= 3384 17
spec 26877 59 1907
= 3393 1
* 3690 5
= 29501 1
= 29501 64
refl 16882
law 29504
subst 29503 829 127 1907 29505
subst 29502 400 17 1907 29506
= 1 29501
spec 22058 1 22059
subst 29508 16882 3384 29509 29505
subst 29500 16882 17 29507 29510
mp 29498 29499 29511
intro 29512
mp 26879 1907 29513
intro 29514
gen 29515
mp 403 1907 29516
intro 29517
dne 29518
mp 17793 1907 29519
intro 29520
gen 29521
mp 403 1907 29522
intro 29523
dne 29524
intro 29525
intro 29526
gen 29527
gen 29528
gen 29529
mp 413 29497 29530
intro 29531
spec 357 1 1907
mp 331 29533 1907
mp 345 29534 1907
imp 687 89
imp 331 29536
imp 29537 89
imp 29538 89
imp 573 29539
imp 29540 89
imp 29541 89
all 29542
imp 29543 89
spec 29542 1 1907
spec 370 5 28262
mp 335 29546 1907
spec 3437 5 3438
spec 16819 5 16824
mp 1292 29549 16826
mp 496 29550 1907
mp 294 29548 29551
mp 1714 29552 4732
intro 29553
mp 260 29547 29554
mp 206 29555 16726
intro 29556
mp 3436 16688 29557
mp 298 21786 29558
mp 5366 29559 21793
mp 331 1907 29560
spec 382 1 1907
spec 381 5 29562
mp 335 29563 1907
mp 260 29564 29554
mp 219 29458 29565
mp 346 29566 1907
mp 387 29561 29567
intro 29568
mp 390 5574 29569
intro 29570
mp 393 29545 29571
intro 29572
intro 29573
mp 346 1907 1907
intro 29575
intro 29576
mp 348 1907 29577
intro 29578
dne 29579
mp 346 29574 29580
intro 29581
mp 337 1907 1907
intro 29583
intro 29584
mp 348 1907 29585
intro 29586
dne 29587
mp 337 29582 29588
intro 29589
mp 349 1907 1907
intro 29591
intro 29592
mp 351 1907 29593
intro 29594
dne 29595
mp 349 29590 29596
intro 29597
mp 351 1907 27195
intro 29599
dne 29600
mp 335 29598 29601
intro 29602
mp 352 29603 1907
mp 29544 1907 29604
intro 29605
gen 29606
mp 354 29535 29607
intro 29608
dne 29609
intro 29610
intro 29611
gen 29612
mp 399 29532 29613
intro 29614
= 24483 17
imp 29616 89
all 29617
imp 29618 89
= 128 163
imp 29620 89
all 29621
imp 29622 89
= 143 161
imp 29624 89
all 29625
imp 29626 89
= 162 5
imp 29628 89
all 29629
imp 29630 89
imp 29631 1809
imp 29627 29632
spec 16762 70 16763
spec 29633 5 29634
= 143 829
imp 29636 89
all 29637
imp 29638 89
imp 298 29639
spec 378 17 1907
spec 29640 1 29641
mp 298 29642 21789
mp 29623 29635 29643
imp 25994 29631
spec 125 70 1907
spec 29645 5 29646
mp 365 29647 1907
mp 29619 29644 29648
intro 29649
= 163 400
subst 29651 1 0 1907 22922
subst 25994 4838 0 23159 29652
subst 966 70 0 29653 22923
mp 259 1907 29654
intro 29655
mp 207 29650 29656
mp 132 1907 29657
intro 29658
gen 29659
mp 367 1907 29660
intro 29661
dne 29662
intro 29663
intro 29664
gen 29665
gen 29666
mp 383 29615 29667
intro 29668
+ 5875 1
= 29670 69
imp 29671 89
all 29672
imp 29673 89
= 25 5875
imp 29675 89
all 29676
imp 29677 89
= 128 9804
imp 29679 89
all 29680
imp 29681 89
+ 9804 1
= 29683 5
imp 29684 89
all 29685
imp 29686 89
imp 29687 136
imp 29682 29688
spec 21298 5809 21299
spec 29689 59 29690
= 5 5809
spec 29460 5809 29461
= 1 5875
refl 5809
law 29695
subst 29694 5809 5 5880 29696
mp 29692 29693 29697
mp 29678 29691 29698
= 29683 163
imp 29700 89
all 29701
imp 29702 89
imp 298 29703
imp 16809 29704
= 162 829
imp 29706 89
all 29707
imp 29708 89
imp 123 29709
imp 4402 29710
all 29711
spec 28382 5 28383
spec 29712 51 29713
spec 29705 1 29714
mp 23134 29715 23177
mp 298 29716 1907
mp 29674 29699 29717
intro 29718
gen 29719
gen 29720
mp 379 29669 29721
intro 29722
spec 363 1 1907
subst 335 5 0 1907 1907
mp 362 29724 29725
mp 206 1907 29726
intro 29727
intro 29728
intro 29729
gen 29730
gen 29731
mp 372 29723 29732
intro 29733
= 1 4871
refl 48
law 29736
subst 29735 48 5 1907 29737
subst 966 48 0 4877 29738
mp 259 1907 29739
intro 29740
gen 29741
mp 361 1907 29742
intro 29743
dne 29744
intro 29745
gen 29746
mp 364 29734 29747
intro 29748
imp 578 89
imp 29750 89
imp 337 29751
imp 29752 89
imp 29753 89
imp 573 29754
imp 29755 89
imp 29756 89
all 29757
imp 29758 89
spec 29757 1 1907
mp 346 29583 1907
intro 29761
mp 349 5574 29762
intro 29763
mp 352 29760 29764
intro 29765
mp 29759 1907 29766
intro 29767
dne 29768
intro 29769
intro 29770
gen 29771
mp 341 5370 29772
intro 29773
mp 344 1907 29774
intro 29775
dne 29776
intro 29777
intro 29778
gen 29779
mp 358 29749 29780
intro 29781
spec 311 17 1907
= 247 0
imp 29784 89
imp 23189 29785
= 263 314
+ 1763 249
= 29788 314
imp 21967 207
imp 29790 89
imp 29789 29791
spec 319 246 1907
spec 29792 247 29793
subst 1936 1 0 1907 1907
mp 29787 29794 29795
mp 23189 1907 1907
intro 29797
intro 29798
mp 29786 29796 29799
intro 29800
dne 29801
mp 23189 29783 29802
mp 257 1907 29803
intro 29804
intro 29805
intro 29806
gen 29807
gen 29808
gen 29809
mp 325 29782 29810
intro 29811
spec 311 5 1907
= 2 246
imp 29814 89
all 29815
imp 29816 89
= 534 0
imp 29818 89
all 29819
imp 29820 89
= 8 1407
imp 29822 89
all 29823
imp 29824 89
imp 29825 4729
imp 28337 29826
spec 229 247 1907
spec 29827 0 29828
+ 248 1
= 29830 0
imp 29831 89
all 29832
imp 29833 89
imp 15998 89
all 29835
imp 29836 89
= 5473 1559
imp 29838 89
all 29839
imp 29840 89
+ 1559 1
= 29842 5
imp 29843 89
all 29844
imp 29845 89
imp 29846 28337
imp 29841 29847
spec 28350 313 28351
spec 29848 0 29849
= 313 313
spec 29835 249 1907
mp 29851 29852 16000
intro 29853
mp 29837 29850 29854
= 313 0
= 248 1
imp 29857 29846
spec 125 313 1907
spec 29858 0 29859
subst 29857 314 0 4712 1907
mp 29856 29860 29861
mp 29834 29855 29862
mp 29821 29829 29863
spec 112 247 1907
mp 29817 29864 29865
mp 29784 29813 29866
mp 259 1907 29867
= 2 247
imp 29869 89
all 29870
imp 29871 89
= 8 246
imp 29873 89
all 29874
imp 29875 89
imp 29876 4710
imp 28106 29877
spec 229 249 1907
spec 29878 0 29879
= 442 248
imp 29881 89
all 29882
imp 29883 89
= 534 1559
imp 29885 89
all 29886
imp 29887 89
imp 29846 28106
imp 29888 29889
spec 29281 313 29282
spec 29890 0 29891
+ 249 247
= 29893 313
spec 29882 247 1907
= 1 248
+ 1 246
= 534 29897
spec 15 247 1907
spec 29898 249 29899
subst 29896 313 29893 29900 16000
mp 29894 29895 29901
intro 29902
mp 29884 29892 29903
mp 29834 29904 29862
mp 29171 29880 29905
spec 112 249 1907
mp 29872 29906 29907
mp 307 23408 29908
mp 206 29868 29909
intro 29910
intro 29911
gen 29912
gen 29913
mp 320 29812 29914
intro 29915
spec 309 1 1907
mp 207 29917 1907
mp 307 29918 1907
intro 29919
dne 29920
mp 206 1907 29921
intro 29922
mp 207 29923 2625
intro 29924
dne 29925
intro 29926
gen 29927
mp 312 29916 29928
intro 29929
= 0 249
= 290 247
imp 29932 89
all 29933
imp 29934 89
spec 3437 249 3438
spec 305 1 1907
spec 304 1 29937
mp 298 29938 21789
mp 298 29939 21789
mp 29935 29936 29940
subst 1543 249 0 1907 4324
mp 29931 29941 29942
intro 29943
intro 29944
gen 29945
mp 310 29930 29946
intro 29947
+ 419 1
= 29949 69
imp 29950 89
all 29951
imp 29952 89
= 29949 5
imp 29954 89
all 29955
imp 29956 89
imp 29957 298
imp 423 29958
spec 16822 419 16823
spec 29959 59 29960
= 51 419
imp 1287 298
spec 125 51 1907
spec 29963 419 29964
mp 29962 29965 17855
mp 423 29961 29966
= 29949 163
imp 29968 89
all 29969
imp 29970 89
imp 298 29971
imp 707 29972
= 4420 829
imp 29974 89
all 29975
imp 29976 89
imp 123 29977
imp 1009 29978
all 29979
spec 4435 5 4436
spec 29980 51 29981
spec 29973 1 29982
mp 294 29983 1907
mp 298 29984 1907
mp 29953 29967 29985
intro 29986
intro 29987
gen 29988
gen 29989
mp 306 29948 29990
intro 29991
+ 17 51
+ 29993 1
= 29994 21024
imp 29995 89
all 29996
imp 29997 89
= 6663 18
imp 29999 89
all 30000
imp 30001 89
imp 30002 21295
all 30003
spec 181 5 1907
spec 30004 1 30005
spec 179 51 30006
= 184 21024
imp 30008 89
all 30009
imp 30010 89
= 29994 183
imp 30012 89
all 30013
imp 30014 89
+ 6648 1
= 30016 462
imp 30017 89
all 30018
imp 30019 89
= 30016 5
imp 30021 89
all 30022
imp 30023 89
imp 2245 30024
imp 30020 30025
+ 6650 1
= 30027 17
imp 30028 89
all 30029
imp 30030 89
= 30027 5
imp 30032 89
all 30033
imp 30034 89
imp 123 30035
imp 30031 30036
all 30037
spec 140 21024 1907
spec 30038 6 30039
spec 30026 6671 30040
= 21024 6
= 29993 1
imp 30043 30024
spec 125 21024 1907
spec 30044 6 30045
spec 21162 51 24647
= 1 29993
s 21472
= 30049 208
refl 28736
law 30051
subst 30050 21579 5 21582 30052
addS 5 0
law 30054
subst 30043 28736 6 30053 30055
refl 21024
law 30057
subst 30048 21024 6 30056 30058
subst 27527 21024 3457 30047 30059
subst 27586 6 3457 30060 27588
subst 30043 3457 6 30061 30047
mp 30042 30046 30062
mp 30015 30041 30063
= 7 21024
imp 30065 89
all 30066
imp 30067 89
spec 28224 6671 28225
mp 188 30069 1907
= 208 6671
spec 28728 6671 28729
subst 28733 6671 290 21028 28747
subst 28727 290 6671 30073 28756
mp 30071 30072 30074
mp 30068 30070 30075
mp 30011 30064 30076
mp 29998 30007 30077
intro 30078
gen 30079
gen 30080
mp 289 29992 30081
intro 30082
= 3056 249
imp 1936 30084
+ 247 1942
= 30086 249
imp 3106 30087
all 30088
spec 255 246 1907
spec 30089 247 30090
spec 30085 1 30091
mp 264 30092 1907
mp 272 1980 30093
intro 30094
mp 275 1964 30095
intro 30096
intro 30097
mp 264 30098 1961
intro 30099
mp 260 30100 1969
intro 30101
mp 267 30102 1977
intro 30103
mp 258 30104 1985
intro 30105
mp 270 30106 1907
intro 30107
mp 279 1907 30108
imp 30084 1936
+ 1763 247
= 30111 249
+ 247 1763
= 30113 249
imp 30112 30114
all 30115
spec 255 247 1907
spec 30116 246 30117
spec 30110 1 30118
mp 272 30119 1907
mp 264 1964 30120
intro 30121
mp 267 1980 30122
intro 30123
intro 30124
mp 272 1907 1907
intro 30126
intro 30127
mp 274 1907 30128
intro 30129
dne 30130
mp 272 30125 30131
intro 30132
mp 274 1907 1982
intro 30134
dne 30135
mp 258 30133 30136
intro 30137
mp 275 1907 1907
intro 30139
intro 30140
mp 277 1907 30141
intro 30142
dne 30143
mp 275 30138 30144
intro 30145
mp 277 1907 1966
intro 30147
dne 30148
mp 260 30146 30149
intro 30150
mp 278 30151 1907
intro 30152
mp 280 30109 30153
intro 30154
gen 30155
gen 30156
gen 30157
mp 286 30083 30158
intro 30159
= 5440 1
= 1 1559
subst 30162 248 251 5477 5567
subst 30161 248 249 1907 30163
intro 30164
gen 30165
gen 30166
gen 30167
mp 256 30160 30168
intro 30169
= 236 235
= 235 23883
imp 30172 24204
imp 28357 30173
= 23883 236
imp 30175 965
imp 21295 30176
all 30177
spec 241 5 1907
spec 30178 17 30179
spec 30174 1 30180
mp 1043 30181 28392
* 127 6
= 1 30183
refl 235
law 30185
subst 30184 235 236 1907 30186
mp 30171 30182 30187
subst 578 5 17 30188 4731
mp 37 1907 30189
intro 30190
= 23883 235
= 127 17
imp 30192 30193
imp 147 30194
* 142 208
= 30196 236
imp 30197 24792
imp 16759 30198
all 30199
spec 241 17 1907
spec 30200 5 30201
spec 30195 1 30202
mp 132 30203 1907
mp 237 30204 1907
mp 37 1907 30205
intro 30206
mp 28387 30191 30207
intro 30208
dne 30209
intro 30210
gen 30211
gen 30212
gen 30213
mp 245 30170 30214
intro 30215
= 29378 0
= 142 143
= 1 21614
refl 21473
law 30220
subst 30219 21473 127 24529 30221
subst 30218 0 1 4716 30222
subst 4834 128 17 1907 30223
intro 30224
= 27582 0
+ 3686 1
= 30227 0
imp 30228 206
spec 233 64 1907
spec 30229 1 30230
+ 3686 5
= 30232 1
* 5 183
= 1 30234
mulS 1 5
law 30236
refl 29378
law 30238
subst 30235 29378 27582 30237 30239
subst 30233 29378 0 1907 30240
mp 30226 30231 30241
mp 206 30225 30242
intro 30243
+ 30183 29378
+ 30183 0
= 30245 30246
+ 1 30234
= 30248 5282
= 30234 0
imp 30249 30250
* 17 462
+ 1 30252
= 30253 13
= 30252 5
imp 30254 30255
all 30256
spec 46 29378 1907
spec 30257 0 30258
spec 30251 30183 30259
* 142 183
+ 30261 30234
= 30262 1
* 128 6
* 6607 183
= 30265 1
* 17 6
* 127 183
= 30268 1
+ 30261 0
= 1 30270
add0 30183
law 30272
refl 30246
law 30274
subst 30271 30246 30183 30273 30275
= 1 30261
refl 30183
law 30278
subst 30277 30183 30267 1907 30279
subst 30269 30183 30246 30276 30280
* 1 183
= 30265 30282
refl 30264
law 30284
subst 30283 128 17 1907 30285
subst 30266 30267 30246 30281 30286
+ 2110 127
+ 64 30288
+ 1 30289
= 1 30265
* 15996 3457
* 21122 19402
= 30293 1
+ 1 64
+ 30295 30288
+ 5 3686
+ 30297 1
+ 5 30227
= 30298 30299
spec 22 64 20719
spec 30300 30288 30301
* 1 3457
* 127 3457
+ 30303 30304
* 5 19402
* 142 19402
+ 30306 30307
= 30308 1
+ 30295 30304
+ 30297 30307
= 30311 30298
= 30307 1
+ 127 2110
spec 6654 2110 6655
+ 9804 163
+ 9807 161
= 30317 1
+ 127 163
+ 142 161
= 30320 143
refl 30319
law 30322
subst 30321 163 2110 6594 30323
= 30317 6598
refl 30316
law 30326
subst 30325 9804 127 9829 30327
subst 30318 30319 30314 30324 30328
spec 9836 5 9837
subst 30313 30316 30314 30329 30330
subst 30313 30314 30288 30315 30331
refl 30310
law 30333
subst 30312 30304 30288 30332 30334
+ 1 30307
= 30308 30336
= 30306 1
+ 52 64
+ 5809 3686
+ 1 3686
= 30340 30341
refl 30339
law 30343
subst 30342 52 1 5815 30344
spec 5827 5 5829
subst 30338 30339 30295 30345 30346
refl 30305
law 30348
subst 30337 30303 30295 30347 30349
subst 30309 30310 30296 30335 30350
* 21122 1
+ 59 831
= 30352 30353
spec 79 127 20532
spec 30354 3457 30355
subst 30294 30305 30296 30351 30356
subst 30294 30296 30290 30302 30357
* 15996 6
* 21122 183
= 30360 30352
refl 30359
law 30362
subst 30361 6 3457 30060 30363
spec 6654 1 6655
subst 30283 128 15996 30365 30285
subst 30266 30359 30292 30364 30366
subst 30266 30292 30290 30358 30367
subst 30291 30264 30290 30368 30285
+ 30288 30295
+ 1094 142
+ 30371 30297
= 30372 1
+ 64 127
+ 1 30374
+ 2110 30375
+ 3686 142
+ 5 30377
+ 1094 30378
= 30379 1
+ 2110 30374
+ 1 30381
+ 1094 30377
+ 5 30383
= 30384 8
+ 1094 30227
+ 3686 6344
= 30386 30387
spec 6794 64 6795
spec 30388 127 30389
refl 30382
law 30391
subst 30385 30381 30289 30390 30392
+ 1094 8
+ 5 6344
= 30394 30395
spec 6794 1 6795
spec 30396 30374 30397
subst 30380 30382 30290 30393 30398
+ 127 30295
+ 2110 30400
+ 142 30297
+ 1094 30402
= 30403 6344
= 30402 1
+ 127 64
+ 1 30406
+ 142 3686
+ 5 30408
= 30409 8
spec 6654 64 6655
refl 30407
law 30412
subst 30410 30406 30374 30411 30413
spec 7367 1 7368
spec 6643 64 30415
subst 30405 30407 30375 30414 30416
refl 30401
law 30418
subst 30404 30400 30375 30417 30419
+ 30371 1
= 30421 7362
spec 9191 127 9192
spec 30422 30295 30423
subst 30373 30401 30376 30420 30424
subst 30373 30376 30290 30399 30425
+ 30288 29378
+ 30371 30234
= 30428 30421
= 30234 1
= 30234 59
subst 30431 6 3457 30060 30239
subst 30430 30303 30295 30347 30432
refl 30427
law 30434
subst 30429 29378 30295 30433 30435
= 30262 30248
= 30261 1
= 30261 831
subst 30439 6 3457 30060 30279
subst 30438 30304 30288 30332 30440
refl 30245
law 30442
subst 30437 30183 30288 30441 30443
subst 30263 30427 30370 30436 30444
subst 30263 30370 30290 30426 30445
subst 30263 30290 30264 30369 30446
subst 30263 30264 30246 30287 30447
mp 30247 30260 30448
mp 30217 30244 30449
mp 30193 1907 30450
intro 30451
gen 30452
mp 131 1907 30453
intro 30454
dne 30455
intro 30456
intro 30457
gen 30458
gen 30459
gen 30460
mp 242 30216 30461
intro 30462
+ 5 208
= 30464 0
= 208 0
imp 30465 30466
imp 232 30467
all 30468
= 5282 0
imp 30470 25620
ind 232
mp 30471 30472 25635
= 9 0
nz 8
law 30475
s 18
= 30477 1
+ 17 6
= 1 30479
addS 5 1
law 30481
refl 30464
law 30483
subst 30480 30464 9 30482 30484
subst 30478 30464 0 1907 30485
mp 30474 30476 30486
intro 30487
dne 30488
intro 30489
intro 30490
gen 30491
mp 30469 30473 30492
gen 30493
mp 234 30463 30494
intro 30495
spec 21157 1 21158
spec 2247 5 30497
imp 967 2245
imp 136 30499
spec 225 5 1907
spec 30500 1 30501
mp 123 30502 1907
mp 202 30503 1907
mp 201 30498 30504
mp 219 30505 1907
mp 21236 21237 30506
intro 30507
dne 30508
intro 30509
intro 30510
gen 30511
gen 30512
mp 230 30496 30513
intro 30514
mp 207 27644 1907
spec 505 1 1907
+ 502 5
= 30518 1
= 30518 143
+ 51 15996
+ 127 208
+ 142 6
= 1 30523
= 30523 1
+ 142 3457
= 30526 1
+ 51 6607
= 30528 290
refl 6639
law 30530
subst 30529 128 15996 30365 30531
spec 9663 1 9664
subst 30527 6639 30521 30532 30533
= 30523 143
refl 30522
law 30536
subst 30535 208 290 28756 30537
subst 30525 6638 30521 30534 30538
subst 30524 30522 30521 30539 30537
+ 6636 1
+ 15922 5
= 30542 1
+ 15922 1
= 30544 9662
spec 3461 127 3462
spec 30545 1 30546
subst 30543 6639 30521 30532 30547
= 30518 13
refl 543
law 30550
subst 30549 462 6636 29058 30551
subst 30519 30541 30521 30548 30552
subst 30519 30521 30522 30540 30553
subst 30520 208 5 27332 30554
subst 30519 150 17 10668 30555
mp 2238 30517 30556
intro 30557
mp 507 1907 30558
intro 30559
gen 30560
mp 211 30516 30561
intro 30562
dne 30563
mp 2241 1907 30564
intro 30565
= 127 128
subst 30567 0 1 4716 21483
subst 5248 25 5 1907 30568
mp 37 1907 30569
intro 30570
dne 30571
mp 2241 1907 30572
intro 30573
mp 207 30566 30574
intro 30575
dne 30576
mp 2241 1907 30577
intro 30578
gen 30579
mp 122 1907 30580
intro 30581
dne 30582
intro 30583
intro 30584
gen 30585
gen 30586
mp 226 30515 30587
intro 30588
= 8 183
imp 30590 89
all 30591
imp 30592 89
imp 430 30593
all 30594
imp 221 30595
all 30596
imp 112 89
imp 30598 646
all 30599
ind 221
mp 112 1907 2253
intro 30602
dne 30603
intro 30604
gen 30605
mp 30600 30601 30606
= 8 502
imp 30608 89
all 30609
imp 30610 89
spec 190 1 1907
spec 189 17 30612
spec 28389 1 1907
imp 1809 24992
spec 190 17 1907
spec 30615 1 30616
mp 136 30617 1907
subst 21154 208 5 27332 30618
mp 2241 1907 30619
intro 30620
mp 5932 30614 30621
mp 16468 30613 30622
subst 30611 208 5 27332 30623
mp 24072 1907 30624
intro 30625
gen 30626
mp 211 30516 30627
intro 30628
dne 30629
mp 30593 1907 30630
intro 30631
spec 112 6 1907
subst 29253 0 1 4716 30633
mp 30593 1907 30634
intro 30635
mp 207 30632 30636
intro 30637
dne 30638
intro 30639
gen 30640
intro 30641
gen 30642
mp 30597 30607 30643
mp 222 30589 30644
intro 30645
imp 30466 89
= 6 208
imp 30648 89
all 30649
imp 30650 89
imp 30647 30651
imp 213 30652
all 30653
imp 25620 89
= 0 208
imp 30656 89
all 30657
imp 30658 89
imp 30655 30659
ind 213
mp 25620 1907 4452
intro 30662
dne 30663
intro 30664
mp 30660 30661 30665
= 208 208
spec 30649 1 1907
refl 208
law 30669
mp 30667 30668 30670
intro 30671
intro 30672
intro 30673
gen 30674
mp 30654 30666 30675
mp 214 30646 30676
intro 30677
mp 201 30498 1907
spec 125 1 1907
spec 124 5 30680
subst 578 5 1 1907 4731
mp 338 30681 30682
mp 219 30679 30683
mp 21236 21237 30684
intro 30685
intro 30686
gen 30687
gen 30688
mp 205 30678 30689
intro 30690
nz 1
law 30692
= 30464 21579
+ 1 6
= 30695 5282
= 6 0
imp 30696 30697
+ 1 183
= 30699 13
= 183 5
imp 30700 30701
all 30702
spec 46 208 1907
spec 30703 0 30704
spec 30698 5 30705
= 30479 1
+ 183 5
= 30708 1
subst 30709 5 21579 21585 1907
+ 51 13
= 1 30708
+ 19402 5
= 30713 1
+ 51 18
= 30715 290
refl 3459
law 30717
subst 30716 8 13 26866 30718
+ 19402 1
= 30720 9646
spec 3461 5 3462
spec 30721 1 30722
subst 30714 3459 30711 30719 30723
= 30708 13
refl 7
law 30726
subst 30725 6 3457 30060 30727
subst 30709 3458 30711 30724 30728
subst 30712 7 30711 30729 30727
+ 17 3457
= 30731 1
spec 9647 1 9652
subst 30732 3459 30711 30719 30733
= 30479 25
subst 30735 208 290 28756 30484
subst 30707 21018 30711 30734 30736
subst 30707 30711 7 30730 30737
subst 30707 7 21579 30710 30738
mp 30694 30706 30739
mp 30466 30693 30740
mp 89 1907 30741
intro 30742
gen 30743
mp 194 1907 30744
intro 30745
dne 30746
intro 30747
gen 30748
mp 197 30691 30749
intro 30750
spec 25022 1 1907
= 18000 208
subst 578 5 25 21453 4731
= 18000 1
+ 51 42
s 25
= 1 18001
= 18001 1
+ 42 51
+ 1266 51
= 30761 1
+ 1 19402
spec 21019 17 21021
+ 1 29993
+ 5 6648
= 30766 8
spec 21164 51 21165
refl 30765
law 30769
subst 30767 29993 19402 30768 30770
= 21238 9648
spec 22 17 20719
spec 30772 51 30773
subst 30762 30765 30763 30771 30774
subst 30762 30763 30756 30764 30775
s 42
= 1 30761
+ 42 0
s 30779
+ 1266 0
s 30781
= 30782 208
add0 42
law 30784
refl 30780
law 30786
subst 30783 30779 42 30785 30787
addS 42 0
law 30789
subst 30762 30780 30777 30788 30790
refl 30760
law 30792
subst 30778 30760 30777 30791 30793
= 18001 208
refl 30757
law 30796
subst 30795 25 42 21166 30797
subst 30759 30777 30760 30794 30798
subst 30759 30760 30756 30776 30799
subst 30758 30757 30756 30800 30797
+ 6636 5
= 30802 1
+ 51 150
= 30804 290
refl 9646
law 30806
subst 30805 25 42 21166 30807
= 30541 6639
spec 3461 17 3462
spec 30809 1 30810
subst 30803 9646 30756 30808 30811
= 18000 13
= 462 1
= 1 6648
= 6648 1
= 29046 208
refl 30049
law 30818
subst 30817 21472 17 21482 30819
addS 17 0
law 30821
subst 30816 30049 183 30820 30822
refl 29993
law 30824
subst 30815 29993 183 30823 30825
subst 30814 29993 19402 30768 30826
refl 184
law 30828
subst 30813 183 19402 30827 30829
subst 30755 30720 30756 30812 30830
subst 30755 30756 30757 30801 30831
subst 30753 25 5 30754 30832
mp 185 30752 30833
intro 30834
mp 25024 1907 30835
intro 30836
gen 30837
mp 122 1907 30838
intro 30839
dne 30840
intro 30841
gen 30842
gen 30843
mp 191 30751 30844
intro 30845
spec 145 1 1907
+ 128 5
= 30848 18
= 6663 128
= 6607 127
imp 30850 30851
= 21356 8
= 19797 5
imp 30853 30854
all 30855
spec 40 128 1907
spec 30856 17 30857
spec 30852 5 30858
+ 6607 17
= 30860 1
+ 1 1266
+ 148 5
= 1 30863
= 30863 1
+ 1218 5
= 30866 1
+ 5 15996
spec 9650 1 9651
spec 32 127 30869
+ 17 6607
= 30871 25
refl 9648
law 30873
subst 30872 128 15996 30365 30874
spec 10594 1 10595
subst 30867 9648 30868 30875 30876
subst 30867 30868 30862 30870 30877
= 30863 13
refl 174
law 30880
subst 30879 150 1266 9694 30881
subst 30865 21238 30862 30878 30882
subst 30864 174 30862 30883 30881
+ 15996 5
+ 21122 17
= 30886 1
+ 1 150
+ 5 148
= 30889 8
refl 30888
law 30891
subst 30890 150 1266 9694 30892
+ 21122 1
= 30894 6642
spec 22 127 20719
spec 30895 5 30896
subst 30887 30888 30862 30893 30897
= 30860 42
refl 30848
law 30900
subst 30899 128 15996 30365 30901
subst 30861 30885 30862 30898 30902
subst 30861 30862 174 30884 30903
subst 30861 174 18 1907 30904
mp 30849 30859 30905
mp 129 30847 30906
intro 30907
mp 147 1907 30908
intro 30909
gen 30910
mp 177 1907 30911
intro 30912
dne 30913
intro 30914
gen 30915
gen 30916
gen 30917
mp 182 30846 30918
intro 30919
= 28961 161
imp 30921 89
all 30922
imp 30923 89
= 28973 1501
imp 30925 89
all 30926
imp 30927 89
+ 2110 831
+ 1501 30929
= 30930 161
spec 30926 30929 1907
+ 1094 64
+ 11573 30933
= 30934 1772
= 1 19795
refl 8921
law 30937
subst 30936 8921 142 1907 30938
subst 2608 142 8921 30939 3922
* 19795 5
+ 1094 30941
+ 11573 30942
* 19795 1
= 30943 30944
= 1 6607
refl 128
law 30947
subst 30946 128 17 1907 30948
subst 702 17 128 30949 10667
= 30943 1
+ 2110 6376
+ 10855 30952
+ 64 30953
* 8921 128
* 19795 6607
= 1 30956
= 30956 1
* 21129 15996
+ 17 1075
* 30960 21122
= 30961 1
+ 64 2110
+ 10855 6376
+ 30963 30964
+ 3686 1094
+ 16600 11184
+ 30966 30967
= 30968 1
+ 2110 30964
+ 64 30970
+ 1094 30967
+ 3686 30972
= 30973 30227
+ 1094 19043
+ 16600 6344
= 30975 30976
spec 6794 10855 6795
spec 30977 6376 30978
refl 30971
law 30980
subst 30974 30970 30953 30979 30981
+ 30966 1
= 30983 30387
+ 1099 5
+ 30985 1
+ 1099 8
= 30986 30987
all 30988
spec 23 64 1907
spec 30989 2110 30990
spec 30984 30964 30991
subst 30969 30971 30954 30982 30992
* 5 15996
* 795 15996
+ 30994 30995
* 17 21122
* 1075 21122
+ 30997 30998
= 30999 1
+ 30963 30995
+ 30966 30998
= 31002 30983
= 30998 1
+ 798 1501
+ 1369 11573
= 31006 1
+ 10855 1501
+ 16600 11573
= 31009 19043
refl 31008
law 31011
subst 31010 1501 6376 11579 31012
= 31006 11583
refl 31005
law 31015
subst 31014 798 10855 18989 31016
subst 31007 31008 30964 31013 31017
spec 3861 1 3862
spec 10801 127 31019
subst 31004 31005 30964 31018 31020
refl 31001
law 31022
subst 31003 30995 30964 31021 31023
+ 1 30998
= 30999 31025
= 30997 1
+ 59 2110
+ 69 1094
= 31029 28879
refl 31028
law 31031
subst 31030 59 64 15785 31032
spec 5896 1 5897
spec 72 127 31034
subst 31027 31028 30963 31033 31035
refl 30996
law 31037
subst 31026 30994 30963 31036 31038
subst 31000 31001 30965 31024 31039
* 30960 1
+ 70 1371
= 31041 31042
spec 6556 795 6557
spec 31043 15996 31044
subst 30962 30996 30965 31040 31045
subst 30962 30965 30954 30993 31046
* 21129 128
* 30960 6607
= 31049 31041
refl 31048
law 31051
subst 31050 128 15996 30365 31052
* 1 6607
= 30956 31054
spec 11636 5 11637
refl 30955
law 31057
subst 31055 8921 21129 31056 31058
subst 30958 31048 30959 31053 31059
subst 30958 30959 30954 31047 31060
subst 30957 30955 30954 31061 31058
+ 10855 2110
+ 64 31063
+ 6376 31064
+ 16600 1094
+ 3686 31066
+ 11184 31067
= 31068 1
+ 6376 31063
+ 64 31070
+ 11184 31066
+ 3686 31072
= 31073 30227
= 31072 1
+ 6376 2110
+ 10855 31076
+ 11184 1094
+ 16600 31078
= 31079 19043
+ 1 11184
= 11315 31081
spec 15 6376 1907
spec 31082 2110 31083
refl 31077
law 31085
subst 31080 31076 30952 31084 31086
+ 11184 19043
+ 16600 11315
= 31088 31089
spec 11775 10855 11776
spec 31090 2110 31091
subst 31075 31077 30953 31087 31092
refl 31071
law 31094
subst 31074 31070 30953 31093 31095
+ 11184 30227
+ 3686 11315
= 31097 31098
spec 11775 64 11776
spec 31099 31063 31100
subst 31069 31071 30954 31096 31101
+ 2110 9606
+ 6376 31103
+ 11184 30942
= 31105 11315
= 30942 1
+ 64 10855
+ 2110 31108
+ 3686 16600
+ 1094 31110
= 31111 1
+ 2110 10855
+ 64 31113
+ 1094 16600
+ 3686 31115
= 31116 30227
spec 28880 10855 28881
refl 31114
law 31119
subst 31117 31113 31063 31118 31120
spec 30388 10855 30389
subst 31112 31114 31064 31121 31122
= 30942 6344
= 30941 1
* 21129 1
* 30960 5
= 31127 1
+ 59 798
+ 69 1369
= 31130 1
+ 64 798
+ 3686 1369
= 31133 30227
refl 31132
law 31135
subst 31134 798 10855 18989 31136
= 31130 19926
refl 31129
law 31139
subst 31138 59 64 15785 31140
subst 31131 31132 31108 31137 31141
spec 31043 1 31044
subst 31128 31129 31108 31142 31143
= 30941 64
refl 9606
law 31146
subst 31145 8921 21129 31056 31147
subst 31125 31126 31108 31144 31148
refl 31103
law 31150
subst 31124 9606 31108 31149 31151
subst 31107 31109 31064 31123 31152
refl 31104
law 31154
subst 31106 31103 31064 31153 31155
+ 1 30942
= 30943 31157
+ 1501 31103
refl 31159
law 31160
subst 31158 1501 6376 11579 31161
subst 30951 31104 31065 31156 31162
subst 30951 31065 30954 31102 31163
subst 30951 30954 30955 31062 31164
subst 30945 128 17 30950 31165
subst 30935 8921 142 30940 31166
mp 30931 30932 31167
intro 31168
mp 30928 1907 31169
intro 31170
gen 31171
mp 131 1907 31172
intro 31173
dne 31174
mp 30924 1907 31175
intro 31176
gen 31177
mp 146 1907 31178
intro 31179
dne 31180
intro 31181
intro 31182
gen 31183
gen 31184
gen 31185
gen 31186
mp 173 30920 31187
intro 31188
+ 1389 1
= 31190 148
imp 31191 89
all 31192
imp 31193 89
+ 12104 1
= 31195 1389
imp 31196 89
all 31197
imp 31198 89
+ 1389 8
= 31200 148
spec 31197 8 1907
+ 12104 18
= 31203 15996
= 31203 21368
= 31203 1
+ 5 14633
+ 1 31207
+ 8921 128
+ 19795 6607
= 1 31210
= 31210 1
+ 21129 15996
+ 30960 21122
= 31214 1
+ 1 14633
+ 5 31216
spec 32 14633 30869
+ 795 15996
+ 5 31219
+ 1075 21122
+ 17 31221
= 31222 25
= 31221 1
+ 1 1389
+ 5 12104
= 31226 8
refl 31225
law 31228
subst 31227 1389 14633 14637 31229
spec 12335 1 12336
spec 11625 127 31231
subst 31224 31225 31216 31230 31232
refl 31220
law 31234
subst 31223 31219 31216 31233 31235
+ 30960 1
+ 17 5721
= 31237 31238
spec 6243 795 6244
spec 31239 15996 31240
subst 31215 31220 31217 31236 31241
subst 31215 31217 31208 31218 31242
+ 21129 128
+ 30960 6607
= 31245 31237
refl 31244
law 31247
subst 31246 128 15996 30365 31248
+ 1 6607
= 31210 31250
refl 31209
law 31252
subst 31251 8921 21129 31056 31253
subst 31212 31244 31213 31249 31254
subst 31212 31213 31208 31243 31255
subst 31211 31209 31208 31256 31253
+ 14633 13
+ 15502 21214
= 31259 1
+ 1 21129
+ 127 31261
+ 5 30960
+ 142 31263
= 31264 1
+ 127 21129
+ 1 31266
+ 142 30960
+ 5 31268
= 31269 8
spec 7435 795 7436
refl 31267
law 31272
subst 31270 31266 31207 31271 31273
spec 6643 21129 30415
subst 31265 31267 31208 31274 31275
+ 795 13
+ 127 31277
+ 1075 21214
+ 142 31279
= 31280 143
= 31279 1
+ 1 8921
+ 5 19795
= 31284 8
refl 31283
law 31286
subst 31285 8921 21129 31056 31287
spec 11625 5 31231
subst 31282 31283 31261 31288 31289
refl 31278
law 31291
subst 31281 31277 31261 31290 31292
spec 15516 13 15517
subst 31260 31278 31262 31293 31294
subst 31260 31262 31208 31276 31295
+ 14633 8
+ 15502 18
= 31298 15515
refl 31297
law 31300
subst 31299 8 13 26866 31301
+ 1 18
= 31203 31303
refl 31200
law 31305
subst 31304 1389 14633 14637 31306
subst 31206 31297 31258 31302 31307
subst 31206 31258 31208 31296 31308
subst 31206 31208 31209 31257 31309
subst 31205 128 17 30950 31310
subst 31204 8921 142 30940 31311
mp 31201 31202 31312
intro 31313
mp 31199 1907 31314
intro 31315
gen 31316
mp 131 1907 31317
intro 31318
dne 31319
mp 31194 1907 31320
intro 31321
gen 31322
mp 146 1907 31323
intro 31324
dne 31325
intro 31326
intro 31327
gen 31328
gen 31329
gen 31330
gen 31331
mp 160 31189 31332
intro 31333
= 6641 17
spec 25010 8 1907
+ 795 18
= 31337 1
= 31337 13
= 1 19797
refl 6607
law 31341
subst 31340 6607 127 1907 31342
subst 2459 127 6607 31343 16131
+ 1 21122
+ 19797 5
= 1 31346
= 31346 1
+ 19846 5
= 31349 1
+ 5 6653
spec 32 142 30869
+ 17 8921
= 31353 25
spec 15927 1 15928
refl 6642
law 31356
subst 31354 143 6653 31355 31357
+ 17 4380
= 21258 31359
spec 6243 142 6244
spec 31360 1 31361
subst 31350 6642 31351 31358 31362
subst 31350 31351 31345 31352 31363
= 31346 13
spec 15927 5 15928
refl 6663
law 31367
subst 31365 6607 21122 31366 31368
subst 31348 30894 31345 31364 31369
subst 31347 6663 31345 31370 31368
+ 142 13
+ 795 21214
= 31373 1
+ 5 19797
= 31375 8
refl 31250
law 31377
subst 31376 6607 21122 31366 31378
spec 11626 1 11627
spec 7366 5 31380
subst 31374 31250 31345 31379 31381
= 31337 4380
refl 6641
law 31384
subst 31383 8 13 26866 31385
subst 31338 31372 31345 31382 31386
subst 31338 31345 6663 31371 31387
subst 31339 6607 127 31344 31388
subst 31338 128 17 30950 31389
mp 31335 31336 31390
intro 31391
mp 25012 1907 31392
intro 31393
gen 31394
mp 131 1907 31395
intro 31396
dne 31397
mp 21295 1907 31398
intro 31399
gen 31400
mp 131 1907 31401
intro 31402
dne 31403
intro 31404
intro 31405
gen 31406
gen 31407
gen 31408
mp 141 31334 31409
intro 31410
= 21579 1
spec 121 0 1907
= 21472 1
subst 31414 5 1 1907 21582
mp 31412 31413 31415
intro 31416
intro 31417
gen 31418
gen 31419
mp 126 31411 31420
intro 31421
= 6671 208
spec 115 51 1907
= 1 6
subst 31425 208 290 28756 30670
subst 28734 290 208 31426 21028
mp 31423 31424 31427
intro 31428
gen 31429
mp 118 31422 31430
intro 31431
spec 110 1 1907
mp 3 31433 24723
intro 31434
gen 31435
mp 113 31432 31436
intro 31437
= 5282 1
spec 105 0 1907
mp 31439 31440 28739
intro 31441
gen 31442
mp 108 31438 31443
intro 31444
= 20572 0
spec 100 0 1907
mul0 1
law 31448
mp 31446 31447 31449
intro 31450
gen 31451
mp 103 31445 31452
intro 31453
spec 95 1 1907
mp 56 31455 5261
intro 31456
gen 31457
mp 98 31454 31458
intro 31459
spec 90 51 1907
mp 53 31461 5815
intro 31462
gen 31463
mp 93 31460 31464
intro 31465
* 69 208
* 17 236
= 31467 31468
imp 84 31469
all 31470
* 59 0
* 5 20572
= 31472 31473
ind 84
* 69 0
= 31476 1
= 4838 70
= 1 4836
refl 20572
law 31480
subst 31479 20572 0 31449 31481
refl 4836
law 31483
subst 31478 0 20572 31482 31484
= 1 4838
subst 31486 4836 0 4848 31484
subst 1321 4836 31473 31485 31487
mul0 59
law 31489
subst 31477 0 31473 31488 31490
mp 31474 31475 31491
* 898 6
= 31493 1
+ 82 69
* 898 5
+ 31496 898
= 31497 1
+ 83 69
* 127 69
+ 31500 898
= 31501 1
+ 59 5
* 17 31503
+ 69 17
* 127 31505
= 31506 400
= 1 30267
mulS 5 1
law 31509
refl 236
law 31511
subst 31508 236 31503 31510 31512
refl 31504
law 31514
subst 31507 31503 236 31513 31515
= 1 31506
* 127 688
+ 31500 400
= 31518 31519
spec 19050 59 19051
spec 31520 5 31521
subst 31517 31504 31499 31522 31515
subst 31502 31504 31468 31516 31523
+ 1 898
= 31497 31525
refl 31495
law 31527
subst 31526 82 83 1907 31528
subst 31498 31499 31468 31524 31529
mulS 69 1
law 31531
subst 31494 31495 31468 31530 31532
intro 31533
gen 31534
mp 31471 31492 31535
gen 31536
gen 31537
mp 87 31466 31538
intro 31539
* 1239 5
= 31541 1
* 1 18
* 5 1239
= 31544 1
+ 1775 64
+ 2110 3686
= 31547 1
+ 70 64
+ 163 3686
= 31550 24483
spec 66 1 1907
spec 65 5 31552
refl 31549
law 31554
subst 31551 64 59 31553 31555
= 31547 30341
spec 65 17 31552
refl 31546
law 31559
subst 31557 1775 70 31558 31560
subst 31548 31549 77 31556 31561
* 5 128
+ 2110 59
= 31563 31564
spec 73 17 5828
spec 31565 5 31566
subst 31545 31546 77 31562 31567
* 1239 1
* 1 1239
= 31569 31570
spec 66 18 1907
spec 31571 1 31572
subst 31542 31543 77 31568 31573
gen 31574
gen 31575
gen 31576
mp 81 31540 31577
intro 31578
* 17 30464
+ 69 235
= 31580 31581
imp 72 31582
all 31583
* 5 5282
+ 59 4836
= 31585 31586
ind 72
* 17 21579
= 31589 1
+ 59 0
+ 69 0
= 31592 688
refl 31591
law 31594
subst 31593 0 4836 31487 31595
= 1 31592
add0 59
law 31598
subst 31597 31591 59 31599 31595
subst 11096 31591 31586 31596 31600
= 31589 70
refl 31585
law 31603
subst 31602 5282 1 28739 31604
subst 31590 59 31586 31601 31605
mp 31587 31588 31606
* 127 30479
= 31608 1
* 17 9
* 127 30477
= 31611 1
+ 68 17
* 127 18
+ 31614 127
= 31615 1
+ 71 17
+ 898 163
+ 31618 127
= 31619 1
+ 70 17
+ 69 31621
+ 163 127
+ 898 31623
= 31624 899
mulS 17 1
law 31626
subst 30184 235 31621 31627 30186
refl 31622
law 31629
subst 31625 31621 235 31628 31630
+ 31618 1
+ 898 24483
= 31632 31633
+ 24773 1
+ 950 8
= 31635 31636
all 31637
spec 23 69 1907
spec 31638 70 31639
spec 31634 17 31640
subst 31620 31622 31581 31631 31641
= 31615 15996
refl 31613
law 31644
subst 31643 68 71 1907 31645
subst 31616 31617 31581 31642 31646
mulS 17 8
law 31648
subst 31612 31613 31581 31647 31649
= 31608 400
refl 31580
law 31652
subst 31651 30464 9 30482 31653
subst 31609 31610 31581 31650 31654
intro 31655
gen 31656
mp 31584 31607 31657
gen 31658
gen 31659
mp 75 31579 31660
intro 31661
* 208 5
= 236 31663
imp 65 31664
all 31665
= 20572 48
ind 65
subst 29735 48 0 4877 29737
subst 23405 0 48 31669 31449
mp 31667 31668 31670
= 30267 1
= 31505 1
+ 64 5
* 6 17
= 1 31675
spec 62 1 1907
spec 61 5 31677
refl 31663
law 31679
subst 31676 31663 31674 31678 31680
= 31505 42
refl 31503
law 31683
subst 31682 59 64 1907 31684
subst 31673 31674 31663 31681 31685
subst 31672 31503 31663 31686 31510
intro 31687
gen 31688
mp 31666 31671 31689
gen 31690
mp 67 31662 31691
intro 31692
* 6 208
+ 236 208
= 31694 31695
imp 61 31696
all 31697
+ 20572 0
= 27458 31699
ind 61
= 27462 1
+ 4836 0
= 1 31703
add0 20572
law 31705
refl 31699
law 31707
subst 31704 31699 20572 31706 31708
subst 1321 20572 31699 31709 31482
subst 31702 0 31699 31710 27466
mp 31700 31701 31711
* 183 6
= 31713 1
+ 25037 183
= 31715 1
+ 60 6
+ 69 5
+ 31718 183
= 31719 1
+ 60 5
s 31721
+ 31718 17
s 31723
= 31724 1
+ 31503 1
s 31726
+ 31505 5
s 31728
= 31729 1
+ 31503 208
+ 31505 6
= 31732 30695
refl 31731
law 31734
subst 31733 31503 236 31513 31735
= 1 31732
addS 31503 1
law 31738
subst 31737 31731 31727 31739 31735
subst 31730 31731 31695 31736 31740
= 31724 208
+ 31718 1
+ 688 5
= 31743 31744
+ 24714 1
+ 899 5
= 31746 31747
all 31748
spec 29 59 1907
spec 31749 1 31750
spec 31745 5 31751
refl 31722
law 31753
subst 31742 31721 31726 31752 31754
subst 31725 31727 31695 31741 31755
addS 60 5
law 31757
subst 31720 31722 31695 31756 31758
= 31715 30699
subst 31760 58 60 1907 27595
subst 31716 31717 31695 31759 31761
mulS 6 1
law 31763
subst 31714 27593 31695 31762 31764
intro 31765
gen 31766
mp 31698 31712 31767
gen 31768
mp 63 31693 31769
intro 31770
* 51 208
= 31772 208
imp 56 31773
all 31774
* 51 0
= 31776 0
ind 56
mul0 51
law 31779
mp 31777 31778 31780
* 51 6
= 31782 1
+ 55 51
+ 3800 51
= 31785 1
+ 55 0
s 31787
+ 3800 0
s 31789
= 31790 1
subst 28749 55 1 1907 28751
= 31790 208
add0 55
law 31794
refl 31788
law 31796
subst 31793 31787 55 31795 31797
subst 31791 28723 208 31792 31798
addS 55 0
law 31800
subst 31786 31788 208 31799 31801
mulS 51 1
law 31803
subst 31783 31784 208 31802 31804
intro 31805
gen 31806
mp 31775 31781 31807
mp 57 31771 31808
intro 31809
= 5809 1
+ 20572 1
+ 4836 5
= 31813 1
= 31813 13
refl 31812
law 31816
subst 31815 20572 0 31449 31817
subst 31814 2 1 24723 31818
mulS 1 0
law 31820
subst 31811 31812 1 31819 31821
gen 31822
mp 54 31810 31823
intro 31824
* 0 208
= 31826 0
imp 49 31827
all 31828
= 314 0
ind 49
mp 31830 31831 4712
* 0 6
= 31833 1
+ 48 0
+ 4871 0
= 31836 1
add0 48
law 31838
subst 31837 48 0 1907 31839
mulS 0 1
law 31841
subst 31834 31835 0 31840 31842
intro 31843
gen 31844
mp 31829 31832 31845
mp 50 31825 31846
intro 31847
= 128 25
imp 31849 30193
= 143 8
imp 31851 24792
all 31852
spec 40 17 1907
spec 31853 5 31854
spec 31850 1 31855
= 1266 1
spec 14 5 21027
subst 31857 13 8 31858 1907
subst 21460 42 8 31859 21166
mp 36 31856 31860
intro 31861
gen 31862
gen 31863
gen 31864
mp 47 31848 31865
intro 31866
+ 17 208
= 31868 30464
imp 31869 37
imp 38 31870
all 31871
= 21579 5282
imp 31873 119
ind 38
subst 31414 5282 1 28739 1907
subst 966 21579 1 31876 21585
intro 31877
mp 31874 31875 31878
= 30757 9
inj 25 8
law 31881
+ 127 6
= 31883 1
subst 31884 30464 9 30482 1907
= 1 31883
addS 17 1
law 31887
refl 31868
law 31889
subst 31886 31868 30757 31888 31890
subst 30759 31868 9 31885 31891
mp 31880 31882 31892
mp 36 1907 31893
intro 31894
intro 31895
gen 31896
mp 31872 31879 31897
gen 31898
gen 31899
mp 41 31867 31900
intro 31901
+ 127 18
= 31903 1
+ 1239 5
= 31905 1
+ 21214 1
+ 17 128
= 1256 31908
spec 6243 17 6244
spec 31909 1 31910
= 31905 13
refl 19
law 31913
subst 31912 18 21214 21219 31914
subst 31906 31907 31 31911 31915
= 1 31905
+ 1239 1
+ 127 25
= 31918 31919
spec 6665 5 6666
spec 31920 1 31921
subst 31917 19 20 31922 31914
subst 31904 19 31 31916 31923
gen 31924
gen 31925
gen 31926
mp 35 31902 31927
intro 31928
+ 17 13
+ 150 17
= 1 31931
spec 6665 1 6666
spec 6242 5 31933
refl 26
law 31935
subst 31932 26 31930 31934 31936
= 31903 128
refl 20
law 31939
subst 31938 8 13 26866 31940
subst 31904 31930 26 31937 31941
subst 31906 20 26 31942 31922
gen 31943
gen 31944
gen 31945
mp 30 31929 31946
intro 31947
+ 18 208
+ 17 30464
= 31949 31950
imp 21 31951
all 31952
+ 8 0
+ 5 5282
= 31954 31955
ind 21
+ 18 0
= 31958 1
= 18 25
= 1 21579
refl 5282
law 31962
subst 31961 5282 1 28739 31963
subst 31960 1 5282 31964 21587
add0 8
law 31966
subst 31959 8 31955 31965 31967
mp 31956 31957 31968
+ 1239 6
= 31970 1
s 19
s 31905
= 31973 1
s 20
s 31903
= 31976 1
+ 17 9
+ 127 30477
= 31979 128
refl 31978
law 31981
subst 31980 9 30464 30485 31982
= 1 31979
addS 17 8
law 31985
subst 31984 31978 31975 31986 31982
subst 31977 31978 31950 31983 31987
= 31973 208
refl 31972
law 31990
subst 31989 19 20 1907 31991
subst 31974 31975 31950 31988 31992
addS 18 1
law 31994
subst 31971 31972 31950 31993 31995
intro 31996
gen 31997
mp 31953 31969 31998
gen 31999
gen 32000
mp 24 31948 32001
intro 32002
+ 208 5
= 30464 32004
imp 14 32005
all 32006
= 5282 2
ind 14
= 1 26898
refl 2
law 32011
subst 32010 2 1 24723 32012
subst 31412 1 2 32013 28739
mp 32008 32009 32014
s 13
+ 6 17
= 1 32017
spec 11 1 1907
spec 10 5 32019
refl 32004
law 32021
subst 32018 32004 32016 32020 32022
= 30477 208
refl 9
law 32025
subst 32024 8 13 1907 32026
subst 30478 32016 32004 32023 32027
subst 30707 9 32004 32028 30482
intro 32029
gen 32030
mp 32007 32015 32031
gen 32032
mp 16 32003 32033
intro 32034
+ 6 208
s 30464
= 32036 32037
imp 10 32038
all 32039
+ 208 0
= 32041 28735
ind 10
+ 6 0
= 32044 1
subst 30648 1 5282 31964 30670
add0 208
law 32047
subst 32045 208 28735 32046 32048
mp 32042 32043 32049
+ 183 6
= 32051 1
s 7
s 30708
= 32054 1
s 9
s 30477
= 32057 208
refl 32056
law 32059
subst 32058 9 30464 30485 32060
= 32054 208
refl 32053
law 32063
subst 32062 7 9 1907 32064
subst 32055 32056 32037 32061 32065
addS 6 1
law 32067
subst 32052 32053 32037 32066 32068
intro 32069
gen 32070
mp 32040 32050 32071
gen 32072
mp 12 32035 32073
intro 32074
+ 0 208
= 32076 208
imp 3 32077
all 32078
= 29477 0
ind 3
mp 32080 32081 29479
+ 0 6
= 32083 1
s 2
s 26898
= 32086 208
refl 32085
law 32088
subst 32087 2 1 1907 32089
addS 0 1
law 32091
subst 32084 32085 208 32090 32092
intro 32093
gen 32094
mp 32079 32082 32095
mp 4 32075 32096"
run_cmd Fermat42AuxPA.PeanisMeta.Checked.install ``target ``certificate `Fermat42AuxReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Fermat42AuxPA.Peanis.Derives .pa [] target :=
  (Fermat42AuxPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Fermat42AuxPA.Peanis.Env) : Fermat42AuxPA.Peanis.Holds ρ target :=
  Fermat42AuxPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Fermat42AuxPA.Peanis.Derives .pa [] .bot := Fermat42AuxPA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False) → ((((n1 = 0) → False) → (((((n0 = 0) → False) → (((((n1 * n1) * (n1 * n1)) + ((n0 * n0) * (n0 * n0))) = (n2 * n2)) → False)) → False) → False)) → False)) → ((((((n1 = 0) → False) → (((((n0 = 0) → False) → (((((n1 * n1) * (n1 * n1)) + ((n0 * n0) * (n0 * n0))) = (n2 * n2)) → False)) → False) → False)) → False) → ((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False) → (((((n3 * n0) = 0) → False) → ((((((n3 * n1) = 0) → False) → ((((((n3 * n0) * (n3 * n0)) * ((n3 * n0) * (n3 * n0))) + (((n3 * n1) * (n3 * n1)) * ((n3 * n1) * (n3 * n1)))) = (((n3 * n3) * n2) * ((n3 * n3) * n2))) → False)) → False) → False)) → False)) → (((((((n3 * n0) = 0) → False) → ((((((n3 * n1) = 0) → False) → ((((((n3 * n0) * (n3 * n0)) * ((n3 * n0) * (n3 * n0))) + (((n3 * n1) * (n3 * n1)) * ((n3 * n1) * (n3 * n1)))) = (((n3 * n3) * n2) * ((n3 * n3) * n2))) → False)) → False) → False)) → False) → ((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False) → ((n2 = 0) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((n3 = 0) → False) → (((((n4 = 0) → False) → (((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n6 = 0) → False) → (((((n7 = 0) → False) → (((((n6 * n6) * (n6 * n6)) + ((n7 * n7) * (n7 * n7))) = (n8 * n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((n5 + n9) = n8) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n3 = 0) → False) → (((((n4 = 0) → False) → (((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False))))) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n3 = 0) → False) → (((((n4 = 0) → False) → (((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False))))) → False)) → False) → ((((((n1 = 0) → False) → (((((n0 = 0) → False) → (((((n1 * n1) * (n1 * n1)) + ((n0 * n0) * (n0 * n0))) = (n2 * n2)) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n3 = 0) → False) → (((((n4 = 0) → False) → (((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False))))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((((n3 = 0) → False) → (((((n4 = 0) → False) → (((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n6 = 0) → False) → (((((n7 = 0) → False) → (((((n6 * n6) * (n6 * n6)) + ((n7 * n7) * (n7 * n7))) = (n8 * n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((n5 + n9) = n8) → False)) → False))))) → False)) → False) → (((∀ n6 : Nat, ((n3 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((((n3 = 0) → False) → (((((n4 = 0) → False) → (((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n6 = 0) → False) → (((((n7 = 0) → False) → (((((n6 * n6) * (n6 * n6)) + ((n7 * n7) * (n7 * n7))) = (n8 * n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((n5 + n9) = n8) → False)) → False))))) → False)) → False) → (((((∀ n6 : Nat, ((n3 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((n0 = 0) → False) → (((((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n3 = 0) → False) → (((((n4 = 0) → False) → (((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False))))) → False)) → False) → (((∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Fermat42AuxPA.Peanis.export_negative verified Fermat42AuxPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)))) → (((n1 = 0) → False) ∧ (((n0 = 0) → False) ∧ ((((n1 * n1) * (n1 * n1)) + ((n0 * n0) * (n0 * n0))) = (n2 * n2))))) ∧ ((((n1 = 0) → False) ∧ (((n0 = 0) → False) ∧ ((((n1 * n1) * (n1 * n1)) + ((n0 * n0) * (n0 * n0))) = (n2 * n2)))) → (((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)))) → ((((n3 * n0) = 0) → False) ∧ ((((n3 * n1) = 0) → False) ∧ (((((n3 * n0) * (n3 * n0)) * ((n3 * n0) * (n3 * n0))) + (((n3 * n1) * (n3 * n1)) * ((n3 * n1) * (n3 * n1)))) = (((n3 * n3) * n2) * ((n3 * n3) * n2)))))) ∧ (((((n3 * n0) = 0) → False) ∧ ((((n3 * n1) = 0) → False) ∧ (((((n3 * n0) * (n3 * n0)) * ((n3 * n0) * (n3 * n0))) + (((n3 * n1) * (n3 * n1)) * ((n3 * n1) * (n3 * n1)))) = (((n3 * n3) * n2) * ((n3 * n3) * n2))))) → (((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)))) → ((n2 = 0) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((n3 = 0) → False) ∧ (((n4 = 0) → False) ∧ ((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n6 = 0) → False) ∧ (((n7 = 0) → False) ∧ ((((n6 * n6) * (n6 * n6)) + ((n7 * n7) * (n7 * n7))) = (n8 * n8)))) → (∃ n9 : Nat, ((n5 + n9) = n8)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n3 = 0) → False) ∧ (((n4 = 0) → False) ∧ ((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)))) → (∃ n6 : Nat, ((n2 + n6) = n5))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n3 = 0) → False) ∧ (((n4 = 0) → False) ∧ ((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)))) → (∃ n6 : Nat, ((n2 + n6) = n5))))))) → ((((n1 = 0) → False) ∧ (((n0 = 0) → False) ∧ ((((n1 * n1) * (n1 * n1)) + ((n0 * n0) * (n0 * n0))) = (n2 * n2)))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n3 = 0) → False) ∧ (((n4 = 0) → False) ∧ ((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)))) → (∃ n6 : Nat, ((n2 + n6) = n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((((n3 = 0) → False) ∧ (((n4 = 0) → False) ∧ ((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n6 = 0) → False) ∧ (((n7 = 0) → False) ∧ ((((n6 * n6) * (n6 * n6)) + ((n7 * n7) * (n7 * n7))) = (n8 * n8)))) → (∃ n9 : Nat, ((n5 + n9) = n8))))))) ∧ (∃ n6 : Nat, (n3 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((((n3 = 0) → False) ∧ (((n4 = 0) → False) ∧ ((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n6 = 0) → False) ∧ (((n7 = 0) → False) ∧ ((((n6 * n6) * (n6 * n6)) + ((n7 * n7) * (n7 * n7))) = (n8 * n8)))) → (∃ n9 : Nat, ((n5 + n9) = n8))))))) ∧ ((∃ n6 : Nat, (n3 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0)))) ∧ (∃ n6 : Nat, (((Nat.succ 0) + n6) = n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → False) ∧ (((n1 = 0) → False) ∧ ((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n3 = 0) → False) ∧ (((n4 = 0) → False) ∧ ((((n3 * n3) * (n3 * n3)) + ((n4 * n4) * (n4 * n4))) = (n5 * n5)))) → (∃ n6 : Nat, ((n2 + n6) = n5))))))) → ((∃ n3 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → False)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((((n0 * n0) * (n0 * n0)) + ((n1 * n1) * (n1 * n1))) = (n2 * n2)) → False))))))))))))))) :=
  Fermat42AuxPA.Peanis.export_correct verified Fermat42AuxPA.Peanis.emptyEnv em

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
end Fermat42AuxReplay
