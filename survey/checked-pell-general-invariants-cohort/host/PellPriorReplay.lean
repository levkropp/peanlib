-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact PellPriorReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PellPriorPeanis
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

end PellPriorPeanis



namespace PellPriorPeanis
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

end PellPriorPeanis



namespace PellPriorPeanis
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

end PellPriorPeanis



namespace PellPriorPeanis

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

end PellPriorPeanis



namespace PellPriorPeanis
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

end PellPriorPeanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PellPriorPeanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PellPriorPeanis.Term.var
  | "z" => some ``PellPriorPeanis.Term.zero
  | "s" => some ``PellPriorPeanis.Term.succ
  | "+" => some ``PellPriorPeanis.Term.add
  | "*" => some ``PellPriorPeanis.Term.mul
  | "bot" => some ``PellPriorPeanis.Form.bot
  | "=" => some ``PellPriorPeanis.Form.eq
  | "in" => some ``PellPriorPeanis.Form.mem
  | "imp" => some ``PellPriorPeanis.Form.imp
  | "all" => some ``PellPriorPeanis.Form.allN
  | "allS" => some ``PellPriorPeanis.Form.allS
  | "refl" => some ``PellPriorPeanis.Law.refl
  | "inj" => some ``PellPriorPeanis.Law.injective
  | "nz" => some ``PellPriorPeanis.Law.nonzero
  | "add0" => some ``PellPriorPeanis.Law.addZero
  | "addS" => some ``PellPriorPeanis.Law.addSucc
  | "mul0" => some ``PellPriorPeanis.Law.mulZero
  | "mulS" => some ``PellPriorPeanis.Law.mulSucc
  | "?" => some ``PellPriorPeanis.Proof.hole
  | "hyp" => some ``PellPriorPeanis.Proof.hyp
  | "law" => some ``PellPriorPeanis.Proof.law
  | "intro" => some ``PellPriorPeanis.Proof.intro
  | "mp" => some ``PellPriorPeanis.Proof.app
  | "dne" => some ``PellPriorPeanis.Proof.dne
  | "gen" => some ``PellPriorPeanis.Proof.genN
  | "genS" => some ``PellPriorPeanis.Proof.genS
  | "spec" => some ``PellPriorPeanis.Proof.specN
  | "specS" => some ``PellPriorPeanis.Proof.specS
  | "subst" => some ``PellPriorPeanis.Proof.subst
  | "ind" => some ``PellPriorPeanis.Proof.ind
  | "comp" => some ``PellPriorPeanis.Proof.comp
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

end PellPriorPeanis.Export



namespace PellPriorPeanisMeta.Direct
open PellPriorPeanis Lean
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
  | term (t : PellPriorPeanis.Term)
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

def termM : PellPriorPeanis.Term → M Expr
  | .var n => do aM ``PellPriorPeanis.Term.var #[← natM n]
  | .zero => cM ``PellPriorPeanis.Term.zero
  | .succ x => do aM ``PellPriorPeanis.Term.succ #[← termM x]
  | .add x y => do aM ``PellPriorPeanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PellPriorPeanis.Term.mul #[← termM x,← termM y]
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

end PellPriorPeanisMeta.Direct

open PellPriorPeanis Lean
namespace PellPriorPeanisMeta.Checked
open PellPriorPeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PellPriorPeanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : PellPriorPeanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PellPriorPeanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PellPriorPeanisMeta.Checked

namespace PellPriorPeanisMeta.Checked
open PellPriorPeanis Lean Direct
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
end PellPriorPeanisMeta.Checked



namespace PellPriorReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PellPriorPeanis.Form :=
  peanis_table% "v n3
* 0 0
v n2
* 2 2
+ 1 3
v n5
v n1
* 5 6
v n4
v n0
* 8 9
+ 7 10
* 11 9
* 8 6
* 5 9
+ 13 14
* 15 6
+ 12 16
+ 4 17
* 2 0
* 0 2
+ 19 20
* 6 6
* 9 9
+ 22 23
* 5 24
* 9 6
* 6 9
+ 26 27
* 8 28
+ 25 29
+ 21 30
+ 18 31
* 15 9
* 11 6
+ 33 34
+ 21 35
* 8 24
* 5 28
+ 37 38
+ 4 39
+ 36 40
= 32 41
all 42
all 43
all 44
all 45
all 46
all 47
* 0 9
* 2 6
+ 49 50
* 6 0
* 9 2
+ 52 53
+ 51 54
z
+ 55 56
* 2 9
* 0 6
+ 58 59
* 9 0
* 6 2
+ 61 62
+ 60 63
+ 64 56
= 57 65
all 66
all 67
all 68
all 69
+ 14 13
* 71 6
+ 10 7
* 73 9
+ 72 74
+ 4 75
+ 76 31
* 73 6
* 71 9
+ 78 79
+ 21 80
+ 81 40
= 77 82
all 83
all 84
all 85
all 86
all 87
all 88
+ 59 58
+ 90 63
+ 91 56
+ 50 49
+ 93 54
+ 94 56
= 92 95
all 96
all 97
all 98
all 99
+ 40 56
s 56
+ 31 102
= 101 103
+ 56 39
+ 4 105
+ 102 30
+ 21 107
= 106 108
imp 104 109
all 110
all 111
all 112
all 113
all 114
all 115
+ 21 102
+ 30 117
+ 4 56
+ 39 119
= 118 120
imp 104 121
all 122
all 123
all 124
all 125
all 126
all 127
* 102 9
* 129 9
= 130 23
all 131
bot
imp 132 133
imp 128 134
imp 135 133
imp 136 133
imp 116 137
imp 138 133
imp 139 133
imp 100 140
imp 141 133
imp 142 133
imp 89 143
imp 144 133
imp 145 133
imp 70 146
imp 147 133
imp 148 133
imp 48 149
imp 150 133"
noncomputable def certificate : PellPriorPeanis.Proof :=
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
* 54 1
* 17 44
= 67 68
all 69
all 70
all 71
v n3
* 73 73
* 17 17
+ 74 75
v n5
* 77 5
v n4
* 79 1
+ 78 80
* 81 1
* 79 5
* 77 1
+ 83 84
* 85 5
+ 82 86
+ 76 87
* 17 73
* 73 17
+ 89 90
* 5 5
* 1 1
+ 92 93
* 77 94
+ 49 44
* 79 96
+ 95 97
+ 91 98
+ 88 99
* 85 1
* 81 5
+ 101 102
+ 91 103
* 79 94
* 77 96
+ 105 106
+ 76 107
+ 104 108
= 100 109
all 110
all 111
all 112
all 113
all 114
all 115
* 73 1
+ 117 54
* 5 73
* 1 17
+ 119 120
+ 118 121
+ 122 0
* 73 5
+ 55 124
* 1 73
* 5 17
+ 126 127
+ 125 128
+ 129 0
= 123 130
all 131
all 132
all 133
all 134
+ 84 83
* 136 5
+ 80 78
* 138 1
+ 137 139
+ 76 140
+ 141 99
* 138 5
* 136 1
+ 143 144
+ 91 145
+ 146 108
= 142 147
all 148
all 149
all 150
all 151
all 152
all 153
+ 124 55
+ 155 128
+ 156 0
+ 54 117
+ 158 121
+ 159 0
= 157 160
all 161
all 162
all 163
all 164
+ 108 0
+ 99 39
= 166 167
+ 0 107
+ 76 169
+ 39 98
+ 91 171
= 170 172
imp 168 173
all 174
all 175
all 176
all 177
all 178
all 179
+ 91 39
+ 98 181
+ 76 0
+ 107 183
= 182 184
imp 168 185
all 186
all 187
all 188
all 189
all 190
all 191
* 40 1
= 193 93
all 194
bot
imp 195 196
imp 192 197
imp 198 196
imp 199 196
imp 180 200
imp 201 196
imp 202 196
imp 165 203
imp 204 196
imp 205 196
imp 154 206
imp 207 196
imp 208 196
imp 135 209
imp 210 196
hyp
mp 116 212 212
mp 135 212 212
mp 154 212 212
mp 165 212 212
mp 180 212 212
mp 192 212 212
mp 195 218 212
intro 219
mp 199 217 220
intro 221
mp 202 216 222
intro 223
mp 205 215 224
intro 225
mp 208 214 226
intro 227
mp 211 213 228
intro 229
intro 230
* 39 5
* 232 5
= 233 49
spec 41 1 212
refl 193
law 236
subst 234 40 1 235 237
gen 238
mp 195 231 239
intro 240
v n6
+ 75 92
* 242 243
+ 127 54
* 77 245
+ 244 246
* 73 79
* 79 73
+ 248 249
+ 250 39
+ 247 251
= 252 1
+ 250 247
+ 254 39
= 255 1
* 79 79
+ 257 74
* 77 243
* 242 245
+ 259 260
+ 258 261
+ 262 0
= 263 1
* 1 79
* 1 265
* 5 77
* 1 267
* 5 79
* 5 269
+ 75 74
+ 270 271
+ 268 272
+ 268 273
+ 266 274
+ 258 0
+ 261 276
= 1 277
= 277 1
+ 268 270
+ 268 280
+ 266 281
+ 282 271
* 5 267
* 17 242
* 5 285
* 17 77
* 17 287
+ 286 288
+ 286 289
+ 284 290
+ 74 257
+ 291 292
= 293 1
+ 281 271
+ 266 295
+ 290 292
+ 284 297
+ 284 1
= 298 299
= 297 1
+ 280 271
+ 268 302
+ 289 292
+ 286 304
+ 286 1
= 305 306
+ 289 1
+ 288 1
+ 286 309
= 308 310
v n7
* 73 312
* 17 313
+ 314 5
+ 315 1
+ 314 8
= 316 317
all 318
spec 23 268 212
spec 319 270 320
spec 311 271 321
refl 303
law 323
subst 307 302 273 322 324
+ 290 1
+ 286 308
= 326 327
spec 319 280 320
spec 328 271 329
subst 301 303 274 325 330
refl 296
law 332
subst 300 295 274 331 333
+ 291 1
+ 284 326
= 335 336
* 17 285
+ 338 5
+ 339 1
+ 338 8
= 340 341
all 342
spec 23 266 212
spec 343 281 344
spec 337 271 345
subst 294 296 275 334 346
+ 282 183
+ 291 276
= 349 335
= 276 1
+ 271 0
add0 271
law 353
+ 1 0
= 276 355
+ 257 1
+ 1 257
= 357 358
spec 15 74 212
spec 359 75 360
refl 183
law 362
subst 356 76 271 361 363
subst 351 352 271 354 364
refl 348
law 366
subst 350 183 271 365 367
+ 1 276
= 277 369
= 261 1
+ 266 270
+ 268 268
+ 372 373
+ 284 288
+ 286 286
+ 375 376
= 377 1
+ 270 373
+ 266 379
+ 288 376
+ 284 381
= 382 299
= 381 1
+ 270 268
+ 268 385
+ 288 286
+ 286 387
= 388 306
+ 1 288
= 309 390
spec 15 270 212
spec 391 268 392
refl 386
law 394
subst 389 385 280 393 395
+ 288 306
= 397 310
* 73 242
* 73 399
+ 400 8
+ 400 1
+ 5 402
= 401 403
all 404
spec 34 270 212
spec 405 268 406
spec 398 268 407
subst 384 386 281 396 408
refl 380
law 410
subst 383 379 281 409 411
+ 375 1
+ 284 309
= 413 414
spec 343 270 344
spec 415 373 416
subst 378 380 282 412 417
+ 372 106
+ 375 260
= 420 413
= 260 1
+ 49 49
* 77 423
+ 127 127
* 242 425
= 426 1
* 77 49
+ 428 428
* 242 127
+ 430 430
= 431 1
+ 268 428
+ 286 430
= 434 306
= 430 1
* 1 78
* 242 17
* 5 438
= 439 44
* 242 1
* 1 242
= 441 442
spec 51 77 212
spec 443 5 444
refl 437
law 446
subst 440 78 267 445 447
* 1 77
* 449 5
* 5 242
* 451 1
* 5 441
= 452 453
spec 71 1 212
spec 70 77 455
spec 454 5 456
* 84 5
* 242 5
* 459 17
= 460 120
spec 443 1 444
refl 458
law 463
subst 461 84 449 462 464
= 1 460
* 459 1
* 242 44
= 467 468
* 312 5
* 470 1
* 312 44
= 471 472
all 473
spec 71 77 212
spec 474 1 475
spec 469 5 476
subst 466 458 428 477 464
subst 436 458 450 465 478
subst 436 450 437 457 479
subst 436 437 268 448 480
refl 433
law 482
subst 435 428 268 481 483
+ 1 430
= 431 485
refl 429
law 487
subst 486 428 268 481 488
subst 432 433 373 484 489
+ 127 1
* 242 491
+ 430 441
= 492 493
* 312 8
* 312 1
+ 470 496
= 495 497
all 498
spec 59 77 212
spec 499 49 500
spec 494 49 501
subst 427 429 373 490 502
= 260 441
= 245 491
= 55 120
spec 51 5 212
spec 506 1 507
refl 96
law 509
subst 505 44 49 508 510
refl 106
law 512
subst 504 96 423 511 513
subst 422 424 373 503 514
refl 419
law 516
subst 421 106 373 515 517
+ 1 260
= 261 519
= 259 1
+ 93 92
* 79 522
+ 92 75
* 77 524
= 525 1
* 79 93
* 79 92
+ 527 528
* 77 92
* 77 75
+ 530 531
= 532 1
+ 266 528
+ 284 531
= 535 299
= 531 1
* 5 83
* 77 17
* 17 539
= 540 55
= 84 449
spec 51 79 212
spec 542 5 543
refl 538
law 545
subst 541 83 269 544 546
* 269 5
* 287 1
* 17 84
= 549 550
* 124 1
* 73 44
= 552 553
all 554
spec 71 5 212
spec 555 79 556
spec 551 5 557
* 83 5
* 539 17
= 560 120
refl 559
law 562
subst 561 83 269 544 563
= 1 560
* 539 1
* 77 55
= 566 567
all 469
spec 71 79 212
spec 569 5 570
spec 568 5 571
subst 565 559 528 572 563
subst 537 559 548 564 573
subst 537 548 538 558 574
subst 537 538 270 547 575
refl 534
law 577
subst 536 528 270 576 578
+ 1 531
= 532 580
= 530 1
* 1 80
* 5 78
= 584 44
spec 542 1 543
refl 583
law 587
subst 585 80 265 586 588
* 265 1
* 267 1
* 5 84
= 591 592
spec 70 79 455
spec 593 1 594
* 80 1
* 78 5
= 597 49
refl 596
law 599
subst 598 80 265 586 600
= 1 597
* 78 1
* 77 44
= 603 604
spec 569 1 570
spec 605 1 606
subst 602 596 527 607 600
subst 582 596 590 601 608
subst 582 590 583 595 609
subst 582 583 266 589 610
refl 529
law 612
subst 581 527 266 611 613
subst 533 534 372 579 614
+ 92 1
* 77 616
+ 530 84
= 617 618
* 242 8
+ 459 441
= 620 621
all 622
spec 59 79 212
spec 623 93 624
spec 619 92 625
subst 526 529 372 615 626
= 259 84
+ 75 1
+ 1 75
= 629 630
spec 15 92 212
spec 631 93 632
refl 105
law 634
subst 628 94 522 633 635
subst 521 523 372 627 636
refl 107
law 638
subst 520 105 372 637 639
subst 371 419 374 518 640
subst 371 374 282 418 641
refl 184
law 643
subst 370 107 282 642 644
subst 279 348 283 368 645
subst 279 283 275 347 646
subst 278 184 275 647 644
+ 275 0
add0 275
law 650
= 263 355
= 262 1
+ 271 282
+ 292 291
= 655 1
+ 270 74
+ 268 657
+ 268 658
+ 266 659
+ 75 660
+ 288 257
+ 286 662
+ 286 663
+ 284 664
+ 74 665
= 666 1
+ 75 659
+ 266 668
+ 74 664
+ 284 670
= 671 299
= 670 1
+ 75 658
+ 268 674
+ 74 663
+ 286 676
= 677 306
= 676 1
+ 75 657
+ 268 680
+ 74 662
+ 286 682
= 683 306
+ 74 309
+ 74 1
+ 288 686
= 685 687
+ 257 8
+ 5 357
= 689 690
all 691
spec 34 75 212
spec 692 270 693
spec 688 74 694
refl 681
law 696
subst 684 680 272 695 697
+ 74 306
+ 286 686
= 699 700
spec 692 268 693
spec 701 657 702
subst 679 681 273 698 703
refl 675
law 705
subst 678 674 273 704 706
spec 701 658 702
subst 673 675 274 707 708
refl 669
law 710
subst 672 668 274 709 711
+ 74 299
+ 284 686
= 713 714
spec 692 266 693
spec 715 659 716
subst 667 669 275 712 717
+ 74 282
+ 75 719
+ 257 291
+ 74 721
= 722 686
= 721 1
+ 74 281
+ 266 725
+ 257 290
+ 284 727
= 728 299
= 727 1
+ 74 280
+ 268 731
+ 257 289
+ 286 733
= 734 306
= 733 1
+ 74 270
+ 268 737
+ 257 288
+ 286 739
= 740 306
spec 359 270 360
refl 738
law 743
subst 741 737 657 742 744
+ 257 306
+ 286 357
= 746 747
* 77 77
+ 749 8
+ 749 1
+ 5 751
= 750 752
all 753
spec 34 74 212
spec 754 268 755
spec 748 270 756
subst 736 738 658 745 757
refl 732
law 759
subst 735 731 658 758 760
spec 748 280 756
subst 730 732 659 761 762
refl 726
law 764
subst 729 725 659 763 765
+ 257 299
+ 284 357
= 767 768
spec 754 266 755
spec 769 281 770
subst 724 726 660 766 771
refl 720
law 773
subst 723 719 660 772 774
+ 292 1
+ 74 357
= 776 777
+ 257 5
+ 779 1
= 780 689
all 781
spec 23 75 212
spec 782 74 783
spec 778 282 784
subst 656 720 661 775 785
subst 656 661 275 718 786
+ 271 107
+ 292 261
= 789 776
refl 788
law 791
subst 790 107 282 642 792
+ 1 261
= 262 794
refl 108
law 796
subst 795 76 271 361 797
subst 653 788 654 793 798
subst 653 654 275 787 799
refl 166
law 801
subst 652 108 275 800 802
subst 264 649 275 651 803
subst 264 275 184 648 804
= 1 263
subst 806 166 167 212 802
subst 256 166 184 805 807
* 1 449
* 1 269
+ 89 89
+ 284 811
+ 810 812
+ 810 813
+ 809 814
+ 39 815
= 1 255
+ 815 39
* 5 451
* 5 287
+ 248 248
+ 338 821
+ 820 822
+ 820 823
+ 819 824
+ 825 39
= 826 1
+ 39 814
+ 809 828
+ 39 1
+ 819 830
+ 819 1
+ 39 832
= 831 833
* 17 312
* 17 835
+ 836 8
+ 836 1
+ 5 838
= 837 839
all 840
spec 34 809 212
spec 841 39 842
spec 834 814 843
+ 814 39
+ 809 845
+ 824 39
+ 819 847
= 848 832
= 847 1
+ 39 813
+ 810 851
+ 820 830
+ 820 1
+ 39 854
= 853 855
* 17 399
+ 857 8
+ 857 1
+ 5 859
= 858 860
all 861
spec 34 810 212
spec 862 39 863
spec 856 813 864
+ 813 39
+ 810 866
+ 823 39
+ 820 868
= 869 854
= 868 1
+ 39 812
+ 810 872
spec 856 812 864
+ 812 39
+ 810 875
+ 822 39
+ 820 877
= 878 854
= 877 1
+ 39 811
+ 284 881
+ 338 830
+ 338 1
+ 39 884
= 883 885
* 73 313
+ 887 8
+ 887 1
+ 5 889
= 888 890
all 891
spec 34 284 212
spec 892 39 893
spec 886 811 894
+ 811 39
+ 284 896
+ 821 39
+ 338 898
= 899 884
= 898 1
+ 39 89
+ 89 902
+ 248 830
+ 248 1
+ 39 905
= 904 906
* 79 77
+ 908 8
+ 908 1
+ 5 910
= 909 911
all 912
spec 34 89 212
spec 913 39 914
spec 907 89 915
+ 89 39
+ 89 917
+ 248 39
+ 248 919
= 920 905
+ 1 248
= 905 922
spec 15 89 212
spec 923 39 924
refl 918
law 926
subst 921 917 902 925 927
+ 821 1
+ 248 905
= 929 930
+ 908 5
+ 932 1
= 933 909
all 934
spec 23 89 212
spec 935 89 936
spec 931 39 937
subst 901 918 903 928 938
subst 901 903 881 916 939
refl 897
law 941
subst 900 896 881 940 942
+ 822 1
+ 338 929
= 944 945
+ 887 5
+ 947 1
= 948 888
all 949
spec 23 284 212
spec 950 811 951
spec 946 39 952
subst 880 897 882 943 953
subst 880 882 872 895 954
refl 876
law 956
subst 879 875 872 955 957
+ 823 1
+ 820 944
= 959 960
+ 857 5
+ 962 1
= 963 858
all 964
spec 23 810 212
spec 965 812 966
spec 961 39 967
subst 871 876 873 958 968
subst 871 873 851 874 969
refl 867
law 971
subst 870 866 851 970 972
+ 824 1
+ 820 959
= 974 975
spec 965 813 966
spec 976 39 977
subst 850 867 852 973 978
subst 850 852 828 865 979
refl 846
law 981
subst 849 845 828 980 982
+ 825 1
+ 819 974
= 984 985
+ 836 5
+ 987 1
= 988 837
all 989
spec 23 809 212
spec 990 814 991
spec 986 39 992
subst 827 846 829 983 993
subst 827 829 816 844 994
+ 1 39
= 255 996
= 254 1
+ 810 284
+ 810 999
+ 809 1000
+ 811 1001
+ 820 338
+ 820 1003
+ 819 1004
+ 821 1005
= 1006 1
+ 284 89
+ 810 1008
+ 810 1009
+ 809 1010
+ 89 1011
+ 338 248
+ 820 1013
+ 820 1014
+ 819 1015
+ 248 1016
= 1017 1
+ 89 1010
+ 809 1019
+ 248 1015
+ 819 1021
= 1022 832
= 1021 1
+ 89 1009
+ 810 1025
+ 248 1014
+ 820 1027
= 1028 854
= 1027 1
+ 89 1008
+ 810 1031
+ 248 1013
+ 820 1033
= 1034 854
+ 248 884
+ 338 905
= 1036 1037
spec 913 284 914
spec 1038 89 1039
refl 1032
law 1041
subst 1035 1031 812 1040 1042
+ 248 854
+ 820 905
= 1044 1045
spec 913 810 914
spec 1046 1008 1047
subst 1030 1032 813 1043 1048
refl 1026
law 1050
subst 1029 1025 813 1049 1051
spec 1046 1009 1047
subst 1024 1026 814 1052 1053
refl 1020
law 1055
subst 1023 1019 814 1054 1056
+ 248 832
+ 819 905
= 1058 1059
spec 913 809 914
spec 1060 1010 1061
subst 1018 1020 815 1057 1062
+ 89 1001
+ 89 1064
+ 248 1005
+ 248 1066
= 1067 905
= 1066 1
+ 89 1000
+ 809 1070
+ 248 1004
+ 819 1072
= 1073 832
= 1072 1
+ 89 999
+ 810 1076
+ 248 1003
+ 820 1078
= 1079 854
= 1078 1
+ 89 284
+ 810 1082
+ 248 338
+ 820 1084
= 1085 854
spec 923 284 924
refl 1083
law 1088
subst 1086 1082 1008 1087 1089
spec 1046 284 1047
subst 1081 1083 1009 1090 1091
refl 1077
law 1093
subst 1080 1076 1009 1092 1094
spec 1046 999 1047
subst 1075 1077 1010 1095 1096
refl 1071
law 1098
subst 1074 1070 1010 1097 1099
spec 1060 1000 1061
subst 1069 1071 1011 1100 1101
refl 1065
law 1103
subst 1068 1064 1011 1102 1104
spec 931 1001 937
subst 1007 1065 1012 1105 1106
subst 1007 1012 815 1063 1107
+ 811 98
+ 821 247
= 1110 929
= 247 1
+ 809 284
+ 810 810
+ 1113 1114
+ 819 338
+ 820 820
+ 1116 1117
= 1118 1
+ 284 1114
+ 809 1120
+ 338 1117
+ 819 1122
= 1123 832
= 1122 1
+ 284 810
+ 810 1126
+ 338 820
+ 820 1128
= 1129 854
+ 1 338
= 884 1131
spec 15 284 212
spec 1132 810 1133
refl 1127
law 1135
subst 1130 1126 999 1134 1136
+ 338 854
+ 820 884
= 1138 1139
spec 892 810 893
spec 1140 810 1141
subst 1125 1127 1000 1137 1142
refl 1121
law 1144
subst 1124 1120 1000 1143 1145
+ 1116 1
+ 819 884
= 1147 1148
spec 990 284 991
spec 1149 1114 1150
subst 1119 1121 1001 1146 1151
+ 1113 97
+ 1116 246
= 1154 1147
= 246 1
* 79 423
* 77 425
= 1158 1
* 79 49
+ 1160 1160
* 77 127
+ 1162 1162
= 1163 1
+ 810 1160
+ 820 1162
= 1166 854
= 1162 1
* 1 83
* 5 539
= 1170 44
refl 1169
law 1172
subst 1171 83 269 544 1173
* 265 5
spec 593 5 594
* 80 5
* 78 17
= 1178 120
refl 1177
law 1180
subst 1179 80 265 586 1181
= 1 1178
spec 605 5 606
subst 1183 1177 1160 1184 1181
subst 1168 1177 1175 1182 1185
subst 1168 1175 1169 1176 1186
subst 1168 1169 810 1174 1187
refl 1165
law 1189
subst 1167 1160 810 1188 1190
+ 1 1162
= 1163 1192
refl 1161
law 1194
subst 1193 1160 810 1188 1195
subst 1164 1165 1114 1191 1196
* 77 491
+ 1162 84
= 1198 1199
spec 623 49 624
spec 1200 49 1201
subst 1159 1161 1114 1197 1202
= 246 84
refl 97
law 1205
subst 1204 96 423 511 1206
subst 1156 1157 1114 1203 1207
refl 1153
law 1209
subst 1155 97 1114 1208 1210
+ 1 246
= 247 1212
= 244 1
* 77 522
* 242 524
= 1216 1
* 77 93
+ 1218 530
* 242 92
* 242 75
+ 1220 1221
= 1222 1
+ 809 530
+ 819 1221
= 1225 832
= 1221 1
* 17 438
= 1228 55
refl 584
law 1230
subst 1229 78 267 445 1231
* 267 5
* 285 1
* 17 441
= 1234 1235
spec 555 77 556
spec 1236 5 1237
* 438 17
= 1239 120
refl 597
law 1241
subst 1240 78 267 445 1242
= 1 1239
* 438 1
* 242 55
= 1245 1246
spec 474 5 475
spec 1247 5 1248
subst 1244 597 530 1249 1242
subst 1227 597 1233 1243 1250
subst 1227 1233 584 1238 1251
subst 1227 584 284 1232 1252
refl 1224
law 1254
subst 1226 530 284 1253 1255
+ 1 1221
= 1222 1257
= 1220 1
* 1 84
* 5 459
= 1261 44
refl 1260
law 1263
subst 1262 84 449 462 1264
* 449 1
spec 454 1 456
* 84 1
* 459 5
= 1269 49
refl 1268
law 1271
subst 1270 84 449 462 1272
= 1 1269
spec 469 1 476
subst 1274 1268 1218 1275 1272
subst 1259 1268 1266 1273 1276
subst 1259 1266 1260 1267 1277
subst 1259 1260 809 1265 1278
refl 1219
law 1280
subst 1258 1218 809 1279 1281
subst 1223 1224 1113 1256 1282
* 242 616
+ 1220 441
= 1284 1285
spec 499 93 500
spec 1286 92 1287
subst 1217 1219 1113 1283 1288
= 244 441
refl 95
law 1291
subst 1290 94 522 633 1292
subst 1214 1215 1113 1289 1293
refl 98
law 1295
subst 1213 95 1113 1294 1296
subst 1112 1153 1115 1211 1297
subst 1112 1115 1001 1152 1298
refl 1109
law 1300
subst 1111 98 1001 1299 1301
+ 1 247
= 254 1303
= 250 905
= 80 265
spec 51 73 212
spec 1306 17 1307
refl 91
law 1309
subst 1305 90 89 1308 1310
refl 99
law 1312
subst 1304 91 811 1311 1313
subst 998 1109 1002 1302 1314
subst 998 1002 815 1108 1315
refl 167
law 1317
subst 997 99 815 1316 1318
subst 256 818 816 995 1319
subst 817 167 816 1320 1318
+ 1001 881
+ 39 821
+ 1005 1323
= 1324 1
+ 1000 881
+ 809 1326
+ 1004 1323
+ 819 1328
= 1329 832
= 1328 1
+ 999 881
+ 810 1332
+ 1003 1323
+ 820 1334
= 1335 854
= 1334 1
+ 810 882
+ 338 1323
+ 820 1339
= 1340 854
refl 1338
law 1342
subst 1341 882 872 895 1343
+ 1003 1
= 1345 1139
spec 965 284 966
spec 1346 881 1347
subst 1337 1338 873 1344 1348
subst 1337 873 851 874 1349
refl 1333
law 1351
subst 1336 1332 851 1350 1352
+ 1004 1
+ 820 1345
= 1354 1355
spec 965 999 966
spec 1356 881 1357
subst 1331 1333 852 1353 1358
subst 1331 852 828 865 1359
refl 1327
law 1361
subst 1330 1326 828 1360 1362
+ 1005 1
+ 819 1354
= 1364 1365
spec 990 1000 991
spec 1366 881 1367
subst 1325 1327 829 1363 1368
subst 1325 829 816 844 1369
+ 1001 181
+ 1005 251
= 1372 1364
= 251 1
= 251 996
refl 181
law 1376
subst 1375 91 811 1311 1377
subst 1374 896 881 940 1378
refl 1371
law 1380
subst 1373 181 881 1379 1381
+ 1 251
= 252 1383
refl 182
law 1385
subst 1384 98 1001 1299 1386
subst 253 1371 1322 1382 1387
subst 253 1322 816 1370 1388
subst 253 816 167 1321 1389
subst 253 167 184 808 1390
intro 1391
gen 1392
gen 1393
gen 1394
gen 1395
gen 1396
gen 1397
mp 192 241 1398
intro 1399
+ 0 261
+ 258 1401
= 1402 1
+ 39 247
+ 250 1404
= 1 1405
= 1405 1
+ 39 1001
+ 811 1408
+ 39 1005
+ 821 1410
= 1411 1
+ 39 1011
+ 89 1413
+ 39 1016
+ 248 1415
= 1416 1
+ 39 1012
+ 39 1017
= 1419 830
refl 1418
law 1421
subst 1420 1012 815 1063 1422
spec 907 1011 915
subst 1417 1418 816 1423 1424
+ 89 1408
+ 89 1426
+ 248 1410
+ 248 1428
= 1429 905
= 1428 1
+ 39 1064
+ 39 1066
= 1433 830
refl 1432
law 1435
subst 1434 1064 1011 1102 1436
spec 907 1001 915
subst 1431 1432 1413 1437 1438
refl 1427
law 1440
subst 1430 1426 1413 1439 1441
spec 931 1408 937
subst 1412 1427 1414 1442 1443
subst 1412 1414 816 1425 1444
+ 811 171
+ 821 1404
= 1447 929
= 1404 830
refl 171
law 1450
subst 1449 98 1001 1299 1451
refl 1446
law 1453
subst 1448 171 1408 1452 1454
+ 1 1404
= 1405 1456
refl 172
law 1458
subst 1457 91 811 1311 1459
subst 1407 1446 1409 1455 1460
subst 1407 1409 816 1445 1461
subst 1406 172 816 1462 1459
subst 256 816 172 1463 1320
subst 264 167 172 1464 212
subst 806 166 275 804 802
+ 271 169
+ 292 1401
= 1468 776
= 1401 1
+ 0 282
spec 3 282 212
= 1401 2
refl 169
law 1474
subst 1473 107 282 642 1475
subst 1470 1471 282 1472 1476
refl 1467
law 1478
subst 1469 169 282 1477 1479
+ 1 1401
= 1402 1481
refl 170
law 1483
subst 1482 76 271 361 1484
subst 1403 1467 654 1480 1485
subst 1403 654 275 787 1486
subst 1403 275 166 1466 1487
subst 1403 166 172 1465 1488
intro 1489
gen 1490
gen 1491
gen 1492
gen 1493
gen 1494
gen 1495
mp 180 1400 1496
intro 1497
* 79 17
+ 1499 124
+ 269 89
+ 1500 1501
+ 1502 0
= 1503 1
+ 127 119
+ 126 1505
+ 120 1506
+ 90 83
* 17 79
+ 1509 119
+ 1508 1510
+ 1511 0
= 1 1512
= 1512 1
+ 1507 0
add0 1507
law 1516
= 1512 355
= 1511 1
+ 120 119
+ 128 1520
+ 119 1509
+ 1501 1522
= 1523 1
+ 120 1505
+ 126 1525
+ 119 1
+ 269 1527
+ 269 1
+ 119 1529
= 1528 1530
+ 287 8
+ 287 1
+ 5 1533
= 1532 1534
all 1535
spec 34 126 212
spec 1536 120 1537
spec 1531 1505 1538
+ 127 1520
+ 126 1540
+ 89 1522
+ 269 1542
= 1543 1529
+ 89 1527
+ 89 1
+ 119 1546
= 1545 1547
+ 248 8
+ 5 905
= 1549 1550
all 1551
spec 34 127 212
spec 1552 120 1553
spec 1548 119 1554
refl 1541
law 1556
subst 1544 1540 1525 1555 1557
+ 1501 1
+ 269 1546
= 1559 1560
+ 287 5
+ 1562 1
= 1563 1532
all 1564
spec 23 126 212
spec 1565 127 1566
spec 1561 1520 1567
subst 1524 1541 1526 1558 1568
subst 1524 1526 1507 1539 1569
+ 128 121
+ 1501 1510
= 1572 1559
+ 1509 1
+ 1 1509
= 1574 1575
spec 15 119 212
spec 1576 120 1577
refl 1571
law 1579
subst 1573 121 1520 1578 1580
+ 1 1510
= 1511 1582
= 1508 1
+ 127 126
+ 1 89
= 1546 1586
spec 15 127 212
spec 1587 126 1588
+ 127 117
+ 89 83
= 1591 1546
spec 1306 1 1307
refl 1590
law 1594
subst 1592 117 126 1593 1595
+ 1 83
= 1508 1597
= 117 126
spec 51 17 212
spec 1599 5 1600
refl 158
law 1602
subst 1598 54 127 1601 1603
subst 1584 1590 1585 1596 1604
subst 1584 1585 128 1589 1605
refl 159
law 1607
subst 1583 158 128 1606 1608
subst 1519 1571 1521 1581 1609
subst 1519 1521 1507 1570 1610
refl 160
law 1612
subst 1518 159 1507 1611 1613
subst 1514 1515 1507 1517 1614
subst 1513 160 1507 1615 1613
= 1503 355
= 1502 1
+ 1520 128
+ 1522 1501
= 1620 1
+ 119 128
+ 120 1622
+ 1509 1501
+ 119 1624
= 1625 1527
= 1624 1
+ 119 127
+ 126 1628
+ 1509 89
+ 269 1630
= 1631 1529
spec 1576 127 1577
refl 1629
law 1634
subst 1632 1628 1505 1633 1635
+ 1509 1529
+ 269 1574
= 1637 1638
* 73 77
+ 1640 8
+ 1640 1
+ 5 1642
= 1641 1643
all 1644
spec 34 119 212
spec 1645 126 1646
spec 1639 127 1647
subst 1627 1629 1506 1636 1648
refl 1623
law 1650
subst 1626 1622 1506 1649 1651
+ 1522 1
+ 119 1574
= 1653 1654
+ 1509 5
+ 1656 1
+ 1509 8
= 1657 1658
all 1659
spec 23 120 212
spec 1660 119 1661
spec 1655 128 1662
subst 1621 1623 1507 1652 1663
+ 1 1501
= 1502 1665
= 1500 1
+ 119 55
+ 1509 124
= 1669 1574
spec 1599 1 1600
refl 1668
law 1672
subst 1670 55 120 1671 1673
+ 1 124
= 1500 1675
spec 1306 5 1307
refl 155
law 1678
subst 1676 124 119 1677 1679
subst 1667 1668 121 1674 1680
subst 1667 121 1520 1578 1681
refl 156
law 1683
subst 1666 155 1520 1682 1684
subst 1618 1619 1507 1664 1685
refl 157
law 1687
subst 1617 156 1507 1686 1688
subst 1504 1515 1507 1517 1689
subst 1504 1507 160 1616 1690
gen 1691
gen 1692
gen 1693
gen 1694
mp 165 1498 1695
intro 1696
+ 459 539
* 1698 17
+ 78 438
* 1700 5
+ 1699 1701
+ 258 1702
+ 1703 254
= 1704 1
+ 89 74
+ 89 1706
+ 75 1707
+ 284 1708
+ 270 1709
+ 268 1710
+ 268 1711
+ 810 1712
+ 810 1713
+ 809 1714
+ 266 1715
* 1700 17
* 1698 5
+ 1717 1718
+ 250 1719
+ 1720 262
= 1 1721
= 1721 1
+ 815 275
+ 288 292
+ 286 1725
+ 286 1726
+ 284 1727
+ 825 1728
= 1729 1
+ 266 1714
+ 809 1731
+ 819 299
+ 284 832
= 1733 1734
spec 841 266 842
spec 1735 1714 1736
+ 814 275
+ 809 1738
+ 824 1728
+ 819 1740
= 1741 832
= 1740 1
+ 266 1713
+ 810 1744
+ 820 299
+ 284 854
= 1746 1747
spec 862 266 863
spec 1748 1713 1749
+ 813 275
+ 810 1751
+ 823 1728
+ 820 1753
= 1754 854
= 1753 1
+ 266 1712
+ 810 1757
spec 1748 1712 1749
+ 812 275
+ 810 1760
+ 822 1728
+ 820 1762
= 1763 854
= 1762 1
+ 270 1708
+ 268 1766
+ 268 1767
+ 266 1768
+ 284 1769
+ 248 257
+ 248 1771
+ 74 1772
+ 288 1773
+ 286 1774
+ 286 1775
+ 284 1776
+ 338 1777
= 1778 1
+ 284 1768
+ 266 1780
+ 338 1776
+ 284 1782
= 1783 299
= 1782 1
+ 284 1767
+ 268 1786
+ 338 1775
+ 286 1788
= 1789 306
= 1788 1
+ 284 1766
+ 268 1792
+ 338 1774
+ 286 1794
= 1795 306
+ 338 309
+ 288 884
= 1797 1798
spec 892 270 893
spec 1799 1708 1800
refl 1793
law 1802
subst 1796 1792 1710 1801 1803
+ 338 306
+ 286 884
= 1805 1806
spec 892 268 893
spec 1807 1766 1808
subst 1791 1793 1711 1804 1809
refl 1787
law 1811
subst 1790 1786 1711 1810 1812
spec 1807 1767 1808
subst 1785 1787 1712 1813 1814
refl 1781
law 1816
subst 1784 1780 1712 1815 1817
+ 338 299
+ 284 884
= 1819 1820
spec 892 266 893
spec 1821 1768 1822
subst 1779 1781 1757 1818 1823
+ 811 275
+ 284 1825
+ 821 1728
+ 338 1827
= 1828 884
= 1827 1
+ 75 1706
+ 270 1831
+ 268 1832
+ 268 1833
+ 266 1834
+ 89 1835
+ 74 1771
+ 288 1837
+ 286 1838
+ 286 1839
+ 284 1840
+ 248 1841
= 1842 1
+ 89 1834
+ 266 1844
+ 248 1840
+ 284 1846
= 1847 299
= 1846 1
+ 89 1833
+ 268 1850
+ 248 1839
+ 286 1852
= 1853 306
= 1852 1
+ 89 1832
+ 268 1856
+ 248 1838
+ 286 1858
= 1859 306
= 1858 1
+ 89 1831
+ 270 1862
+ 248 1837
+ 288 1864
= 1865 309
+ 248 686
+ 74 905
= 1867 1868
spec 913 75 914
spec 1869 1706 1870
refl 1863
law 1872
subst 1866 1862 1708 1871 1873
+ 248 309
+ 288 905
= 1875 1876
spec 913 270 914
spec 1877 1831 1878
subst 1861 1863 1766 1874 1879
refl 1857
law 1881
subst 1860 1856 1766 1880 1882
+ 248 306
+ 286 905
= 1884 1885
spec 913 268 914
spec 1886 1832 1887
subst 1855 1857 1767 1883 1888
refl 1851
law 1890
subst 1854 1850 1767 1889 1891
spec 1886 1833 1887
subst 1849 1851 1768 1892 1893
refl 1845
law 1895
subst 1848 1844 1768 1894 1896
+ 248 299
+ 284 905
= 1898 1899
spec 913 266 914
spec 1900 1834 1901
subst 1843 1845 1769 1897 1902
+ 89 275
+ 89 1904
+ 248 1728
+ 248 1906
= 1907 905
= 1906 1
+ 89 274
+ 266 1910
+ 248 1727
+ 284 1912
= 1913 299
= 1912 1
+ 89 273
+ 268 1916
+ 248 1726
+ 286 1918
= 1919 306
= 1918 1
+ 89 272
+ 268 1922
+ 248 1725
+ 286 1924
= 1925 306
= 1924 1
+ 89 271
+ 270 1928
+ 248 292
+ 288 1930
= 1931 309
spec 1869 74 1870
refl 1929
law 1934
subst 1932 1928 1831 1933 1935
spec 1877 271 1878
subst 1927 1929 1832 1936 1937
refl 1923
law 1939
subst 1926 1922 1832 1938 1940
spec 1886 272 1887
subst 1921 1923 1833 1941 1942
refl 1917
law 1944
subst 1920 1916 1833 1943 1945
spec 1886 273 1887
subst 1915 1917 1834 1946 1947
refl 1911
law 1949
subst 1914 1910 1834 1948 1950
spec 1900 274 1901
subst 1909 1911 1835 1951 1952
refl 1905
law 1954
subst 1908 1904 1835 1953 1955
spec 931 275 937
subst 1830 1905 1836 1956 1957
subst 1830 1836 1769 1903 1958
refl 1826
law 1960
subst 1829 1825 1769 1959 1961
spec 946 275 952
subst 1765 1826 1770 1962 1963
subst 1765 1770 1757 1824 1964
refl 1761
law 1966
subst 1764 1760 1757 1965 1967
spec 961 275 967
subst 1756 1761 1758 1968 1969
subst 1756 1758 1744 1759 1970
refl 1752
law 1972
subst 1755 1751 1744 1971 1973
spec 976 275 977
subst 1743 1752 1745 1974 1975
subst 1743 1745 1731 1750 1976
refl 1739
law 1978
subst 1742 1738 1731 1977 1979
spec 986 275 992
subst 1730 1739 1732 1980 1981
subst 1730 1732 1716 1737 1982
+ 815 108
+ 825 262
= 1985 984
refl 1984
law 1987
subst 1986 108 275 800 1988
+ 1 262
= 1721 1990
= 1720 1
+ 811 145
+ 821 1719
= 1994 929
= 1719 1
+ 809 810
+ 999 1997
+ 819 820
+ 1003 1999
= 2000 1
+ 809 999
+ 810 2002
+ 820 832
+ 819 854
= 2004 2005
spec 862 809 863
spec 2006 999 2007
+ 284 1997
+ 810 2009
+ 338 1999
+ 820 2011
= 2012 854
= 2011 1
+ 809 1126
+ 819 1128
= 2016 832
refl 2015
law 2018
subst 2017 1126 999 1134 2019
+ 338 832
= 2021 1148
spec 892 809 893
spec 2022 810 2023
subst 2014 2015 2002 2020 2024
refl 2010
law 2026
subst 2013 2009 2002 2025 2027
spec 1346 1997 1347
subst 2001 2010 2003 2028 2029
subst 2001 2003 1001 2008 2030
+ 999 144
+ 1003 1718
= 2033 1345
= 1718 1
+ 449 269
* 2036 1
+ 451 287
* 2038 5
= 2039 1
* 269 1
+ 1266 2041
* 451 5
* 287 5
+ 2043 2044
= 2045 1
+ 809 2041
+ 819 2044
= 2048 832
= 2044 1
* 5 265
* 17 267
= 2052 1
* 49 79
* 127 1
* 5 55
= 2055 2056
spec 70 5 455
spec 2057 79 2058
* 44 79
* 54 77
= 2061 449
refl 2060
law 2063
subst 2062 44 49 508 2064
= 1 2061
spec 555 1 556
spec 69 79 2067
subst 2066 2060 2051 2068 2064
subst 2053 2060 2054 2065 2069
subst 2053 2054 810 2059 2070
* 5 80
* 17 78
= 2073 55
refl 2072
law 2075
subst 2074 80 265 586 2076
spec 551 1 557
subst 2050 2072 2051 2077 2078
subst 2050 2051 810 2071 2079
refl 2047
law 2081
subst 2049 2041 810 2080 2082
+ 1 2044
= 2045 2084
= 2043 1
subst 2086 1260 809 1265 1267
refl 2042
law 2088
subst 2085 1266 809 2087 2089
subst 2046 2047 1997 2083 2090
* 2038 1
+ 452 549
= 2092 2093
+ 835 5
* 2095 1
* 835 1
+ 2097 44
= 2096 2098
all 2099
spec 65 449 212
spec 2100 269 2101
spec 2094 1 2102
subst 2040 2042 1997 2091 2103
= 1718 49
= 1698 1
+ 449 83
+ 451 539
+ 451 1
= 2108 2109
refl 2107
law 2111
subst 2110 83 269 544 2112
+ 1 539
= 1698 2114
refl 136
law 2116
subst 2115 84 449 462 2117
subst 2106 2107 2036 2113 2118
refl 144
law 2120
subst 2105 136 2036 2119 2121
subst 2035 2037 1997 2104 2122
refl 2032
law 2124
subst 2034 144 1997 2123 2125
+ 1 1718
= 1719 2127
= 1717 1
+ 265 267
* 2130 5
+ 267 285
* 2132 17
= 2133 1
+ 1175 1233
* 267 17
* 285 17
+ 2136 2137
= 2138 1
+ 810 1233
+ 820 2137
= 2141 854
= 2137 1
subst 2143 584 284 1232 1238
refl 2140
law 2145
subst 2142 1233 284 2144 2146
+ 1 2137
= 2138 2148
= 2136 1
subst 2150 1169 810 1174 1176
refl 2135
law 2152
subst 2149 1175 810 2151 2153
subst 2139 2140 999 2147 2154
* 2132 1
+ 591 1234
= 2156 2157
+ 285 5
* 2159 1
+ 1234 44
= 2160 2161
all 2162
spec 65 265 212
spec 2163 267 2164
spec 2158 5 2165
subst 2134 2135 999 2155 2166
= 1717 120
= 1700 1
+ 265 78
+ 267 438
+ 267 1
= 2171 2172
refl 2170
law 2174
subst 2173 78 267 445 2175
+ 1 438
= 1700 2177
refl 138
law 2179
subst 2178 80 265 586 2180
subst 2169 2170 2130 2176 2181
refl 143
law 2183
subst 2168 138 2130 2182 2184
subst 2129 2131 999 2167 2185
refl 145
law 2187
subst 2128 143 999 2186 2188
subst 1996 2032 1998 2126 2189
subst 1996 1998 1001 2031 2190
refl 1993
law 2192
subst 1995 145 1001 2191 2193
+ 1 1719
= 1720 2195
refl 146
law 2197
subst 2196 91 811 1311 2198
subst 1992 1993 1002 2194 2199
subst 1992 1002 815 1108 2200
refl 147
law 2202
subst 1991 146 815 2201 2203
subst 1723 1984 1724 1989 2204
subst 1723 1724 1716 1983 2205
subst 1722 147 1716 2206 2203
+ 275 815
+ 1728 825
= 2209 1
+ 274 815
+ 266 2211
+ 1727 825
+ 284 2213
= 2214 299
= 2213 1
+ 810 1711
+ 810 2217
+ 809 2218
+ 268 2219
+ 338 1773
+ 288 2221
+ 286 2222
+ 820 2223
+ 820 2224
+ 819 2225
+ 286 2226
= 2227 1
+ 268 2218
+ 809 2229
+ 286 2225
+ 819 2231
= 2232 832
= 2231 1
+ 268 2217
+ 810 2235
+ 286 2224
+ 820 2237
= 2238 854
+ 286 854
+ 820 306
= 2240 2241
+ 314 1
+ 5 2243
= 317 2244
all 2245
spec 34 268 212
spec 2246 810 2247
spec 2242 1711 2248
refl 2236
law 2250
subst 2239 2235 1713 2249 2251
spec 2242 2217 2248
subst 2234 2236 1714 2252 2253
refl 2230
law 2255
subst 2233 2229 1714 2254 2256
+ 286 832
+ 819 306
= 2258 2259
spec 2246 809 2247
spec 2260 2218 2261
subst 2228 2230 1715 2257 2262
+ 273 815
+ 268 2264
+ 1726 825
+ 286 2266
= 2267 306
= 2266 1
+ 810 1710
+ 810 2270
+ 809 2271
+ 268 2272
+ 820 2222
+ 820 2274
+ 819 2275
+ 286 2276
= 2277 1
+ 268 2271
+ 809 2279
+ 286 2275
+ 819 2281
= 2282 832
= 2281 1
+ 268 2270
+ 810 2285
+ 286 2274
+ 820 2287
= 2288 854
spec 2242 1710 2248
refl 2286
law 2291
subst 2289 2285 2217 2290 2292
spec 2242 2270 2248
subst 2284 2286 2218 2293 2294
refl 2280
law 2296
subst 2283 2279 2218 2295 2297
spec 2260 2271 2261
subst 2278 2280 2219 2298 2299
+ 272 815
+ 268 2301
+ 1725 825
+ 286 2303
= 2304 306
= 2303 1
+ 810 1709
+ 810 2307
+ 809 2308
+ 270 2309
+ 820 2221
+ 820 2311
+ 819 2312
+ 288 2313
= 2314 1
+ 270 2308
+ 809 2316
+ 288 2312
+ 819 2318
= 2319 832
= 2318 1
+ 270 2307
+ 810 2322
+ 288 2311
+ 820 2324
= 2325 854
+ 288 854
+ 820 309
= 2327 2328
spec 405 810 406
spec 2329 1709 2330
refl 2323
law 2332
subst 2326 2322 2270 2331 2333
spec 2329 2307 2330
subst 2321 2323 2271 2334 2335
refl 2317
law 2337
subst 2320 2316 2271 2336 2338
+ 288 832
+ 819 309
= 2340 2341
spec 405 809 406
spec 2342 2308 2343
subst 2315 2317 2272 2339 2344
+ 271 815
+ 270 2346
+ 292 825
+ 288 2348
= 2349 309
= 2348 1
+ 284 1707
+ 810 2352
+ 810 2353
+ 809 2354
+ 75 2355
+ 338 1772
+ 820 2357
+ 820 2358
+ 819 2359
+ 74 2360
= 2361 1
+ 75 2354
+ 809 2363
+ 74 2359
+ 819 2365
= 2366 832
= 2365 1
+ 75 2353
+ 810 2369
+ 74 2358
+ 820 2371
= 2372 854
= 2371 1
+ 75 2352
+ 810 2375
+ 74 2357
+ 820 2377
= 2378 854
+ 74 884
+ 338 686
= 2380 2381
spec 692 284 693
spec 2382 1707 2383
refl 2376
law 2385
subst 2379 2375 1709 2384 2386
+ 74 854
+ 820 686
= 2388 2389
spec 692 810 693
spec 2390 2352 2391
subst 2374 2376 2307 2387 2392
refl 2370
law 2394
subst 2373 2369 2307 2393 2395
spec 2390 2353 2391
subst 2368 2370 2308 2396 2397
refl 2364
law 2399
subst 2367 2363 2308 2398 2400
+ 74 832
+ 819 686
= 2402 2403
spec 692 809 693
spec 2404 2354 2405
subst 2362 2364 2309 2401 2406
+ 74 815
+ 75 2408
+ 257 825
+ 74 2410
= 2411 686
= 2410 1
+ 74 814
+ 809 2414
+ 257 824
+ 819 2416
= 2417 832
= 2416 1
+ 74 813
+ 810 2420
+ 257 823
+ 820 2422
= 2423 854
= 2422 1
+ 74 812
+ 810 2426
+ 257 822
+ 820 2428
= 2429 854
= 2428 1
+ 74 811
+ 284 2432
+ 257 821
+ 338 2434
= 2435 884
= 2434 1
+ 74 89
+ 89 2438
+ 257 248
+ 248 2440
= 2441 905
spec 359 89 360
refl 2439
law 2444
subst 2442 2438 1706 2443 2445
+ 257 905
+ 248 357
= 2447 2448
spec 754 89 755
spec 2449 89 2450
subst 2437 2439 1707 2446 2451
refl 2433
law 2453
subst 2436 2432 1707 2452 2454
+ 257 884
+ 338 357
= 2456 2457
spec 754 284 755
spec 2458 811 2459
subst 2431 2433 2352 2455 2460
refl 2427
law 2462
subst 2430 2426 2352 2461 2463
+ 257 854
+ 820 357
= 2465 2466
spec 754 810 755
spec 2467 812 2468
subst 2425 2427 2353 2464 2469
refl 2421
law 2471
subst 2424 2420 2353 2470 2472
spec 2467 813 2468
subst 2419 2421 2354 2473 2474
refl 2415
law 2476
subst 2418 2414 2354 2475 2477
+ 257 832
+ 819 357
= 2479 2480
spec 754 809 755
spec 2481 814 2482
subst 2413 2415 2355 2478 2483
refl 2409
law 2485
subst 2412 2408 2355 2484 2486
spec 778 815 784
subst 2351 2409 2356 2487 2488
subst 2351 2356 2309 2407 2489
refl 2347
law 2491
subst 2350 2346 2309 2490 2492
+ 1725 1
+ 288 776
= 2494 2495
+ 400 5
+ 2497 1
= 2498 401
all 2499
spec 23 270 212
spec 2500 271 2501
spec 2496 815 2502
subst 2306 2347 2310 2493 2503
subst 2306 2310 2272 2345 2504
refl 2302
law 2506
subst 2305 2301 2272 2505 2507
+ 1726 1
+ 286 2494
= 2509 2510
spec 319 272 320
spec 2511 815 2512
subst 2269 2302 2273 2508 2513
subst 2269 2273 2219 2300 2514
refl 2265
law 2516
subst 2268 2264 2219 2515 2517
+ 1727 1
+ 286 2509
= 2519 2520
spec 319 273 320
spec 2521 815 2522
subst 2216 2265 2220 2518 2523
subst 2216 2220 1715 2263 2524
refl 2212
law 2526
subst 2215 2211 1715 2525 2527
+ 1728 1
+ 284 2519
= 2529 2530
spec 343 274 344
spec 2531 815 2532
subst 2210 2212 1716 2528 2533
+ 275 99
+ 1728 254
= 2536 2529
refl 2535
law 2538
subst 2537 99 815 1316 2539
+ 1 254
= 1704 2541
= 1703 1
+ 271 140
+ 292 1702
= 2545 776
= 1702 1
+ 266 268
+ 280 2548
+ 284 286
+ 289 2550
= 2551 1
+ 266 280
+ 268 2553
+ 286 299
+ 284 306
= 2555 2556
spec 2246 266 2247
spec 2557 280 2558
+ 270 2548
+ 268 2560
+ 288 2550
+ 286 2562
= 2563 306
= 2562 1
+ 266 385
+ 284 387
= 2567 299
refl 2566
law 2569
subst 2568 385 280 393 2570
+ 288 299
= 2572 414
spec 405 266 406
spec 2573 268 2574
subst 2565 2566 2553 2571 2575
refl 2561
law 2577
subst 2564 2560 2553 2576 2578
spec 311 2548 321
subst 2552 2561 2554 2579 2580
subst 2552 2554 282 2559 2581
+ 280 139
+ 289 1701
= 2584 308
= 1701 1
* 2130 1
* 2132 5
= 2588 1
+ 590 591
* 285 5
+ 1233 2591
= 2592 1
+ 266 591
+ 284 2591
= 2595 299
= 2591 1
* 5 449
* 17 451
= 2599 1
* 49 77
spec 2057 77 2058
* 44 77
* 54 242
= 2604 442
refl 2603
law 2606
subst 2605 44 49 508 2607
= 1 2604
spec 69 77 2067
subst 2609 2603 2598 2610 2607
subst 2600 2603 2601 2608 2611
subst 2600 2601 268 2602 2612
* 17 459
= 2614 55
refl 592
law 2616
subst 2615 84 449 462 2617
spec 1236 1 1237
subst 2597 592 2598 2618 2619
subst 2597 2598 268 2613 2620
refl 2594
law 2622
subst 2596 591 268 2621 2623
+ 1 2591
= 2592 2625
= 1233 1
subst 2627 583 266 589 595
refl 2590
law 2629
subst 2626 590 266 2628 2630
subst 2593 2594 2548 2624 2631
spec 2158 1 2165
subst 2589 2590 2548 2632 2633
= 1701 49
refl 139
law 2636
subst 2635 138 2130 2182 2637
subst 2586 2587 2548 2634 2638
refl 2583
law 2640
subst 2585 139 2548 2639 2641
+ 1 1701
= 1702 2643
= 1699 1
* 2036 5
* 2038 17
= 2647 1
+ 450 548
* 451 17
* 287 17
+ 2650 2651
= 2652 1
+ 268 548
+ 286 2651
= 2655 306
= 2651 1
subst 2657 538 270 547 558
refl 2654
law 2659
subst 2656 548 270 2658 2660
+ 1 2651
= 2652 2662
= 2650 1
subst 2664 437 268 448 457
refl 2649
law 2666
subst 2663 450 268 2665 2667
subst 2653 2654 280 2661 2668
spec 2094 5 2102
subst 2648 2649 280 2669 2670
= 1699 120
refl 137
law 2673
subst 2672 136 2036 2119 2674
subst 2645 2646 280 2671 2675
refl 140
law 2677
subst 2644 137 280 2676 2678
subst 2547 2583 2549 2642 2679
subst 2547 2549 282 2582 2680
refl 2544
law 2682
subst 2546 140 282 2681 2683
+ 1 1702
= 1703 2685
refl 141
law 2687
subst 2686 76 271 361 2688
subst 2543 2544 654 2684 2689
subst 2543 654 275 787 2690
refl 142
law 2692
subst 2542 141 275 2691 2693
subst 1705 2535 2208 2540 2694
subst 1705 2208 1716 2534 2695
subst 1705 1716 147 2207 2696
gen 2697
gen 2698
gen 2699
gen 2700
gen 2701
gen 2702
mp 154 1697 2703
intro 2704
+ 83 90
+ 2706 1510
+ 2707 0
= 2708 1
+ 124 1499
+ 2710 1501
+ 2711 0
= 1 2712
= 2712 1
= 2712 355
= 2711 1
= 2711 1665
= 2710 1
+ 120 124
+ 119 1499
= 2720 1527
refl 2719
law 2722
subst 2721 124 119 1677 2723
+ 1 1499
= 2710 2725
refl 125
law 2727
subst 2726 55 120 1671 2728
subst 2718 2719 1520 2724 2729
refl 129
law 2731
subst 2717 125 1520 2730 2732
subst 2716 1619 1507 1664 2733
refl 130
law 2735
subst 2715 129 1507 2734 2736
subst 2714 1515 1507 1517 2737
subst 2713 130 1507 2738 2736
= 2708 355
= 2707 1
= 2707 1582
= 2706 1
+ 126 54
+ 269 90
= 2745 1529
refl 2744
law 2747
subst 2746 54 127 1601 2748
+ 1 90
= 2706 2750
refl 118
law 2752
subst 2751 117 126 1593 2753
subst 2743 2744 128 2749 2754
refl 122
law 2756
subst 2742 118 128 2755 2757
subst 2741 1571 1521 1581 2758
subst 2741 1521 1507 1570 2759
refl 123
law 2761
subst 2740 122 1507 2760 2762
subst 2709 1515 1507 1517 2763
subst 2709 1507 130 2739 2764
gen 2765
gen 2766
gen 2767
gen 2768
mp 135 2705 2769
intro 2770
+ 438 78
* 2772 5
+ 539 459
* 2774 17
+ 2773 2775
+ 258 2776
+ 2777 254
= 2778 1
* 2774 5
* 2772 17
+ 2780 2781
+ 250 2782
+ 2783 262
= 1 2784
= 2784 1
= 2784 1990
= 2783 1
+ 811 103
+ 821 2782
= 2790 929
= 2782 1
+ 1997 999
+ 1999 1
= 2794 2005
spec 990 810 991
spec 2795 999 2796
+ 1997 102
+ 1999 2781
= 2799 2794
= 2781 1
= 2781 120
= 2772 1
+ 267 265
+ 285 1
+ 1 285
= 2805 2806
spec 15 267 212
spec 2807 265 2808
+ 267 80
+ 285 78
= 2811 2805
refl 2810
law 2813
subst 2812 80 265 586 2814
+ 1 78
= 2772 2816
refl 81
law 2818
subst 2817 78 267 445 2819
subst 2803 2810 2804 2815 2820
subst 2803 2804 2130 2809 2821
refl 102
law 2823
subst 2802 81 2130 2822 2824
subst 2801 2131 999 2167 2825
refl 2798
law 2827
subst 2800 102 999 2826 2828
+ 1 2781
= 2782 2830
= 2780 1
= 2780 49
= 2774 1
+ 269 449
+ 1 287
= 1533 2836
spec 15 269 212
spec 2837 449 2838
+ 269 84
+ 287 459
= 2841 1533
refl 2840
law 2843
subst 2842 84 449 462 2844
+ 1 459
= 2774 2846
refl 85
law 2848
subst 2847 83 269 544 2849
subst 2834 2840 2835 2845 2850
subst 2834 2835 2036 2839 2851
refl 101
law 2853
subst 2833 85 2036 2852 2854
subst 2832 2037 1997 2104 2855
refl 103
law 2857
subst 2831 101 1997 2856 2858
subst 2792 2798 2793 2829 2859
subst 2792 2793 1001 2797 2860
refl 2789
law 2862
subst 2791 103 1001 2861 2863
+ 1 2782
= 2783 2865
refl 104
law 2867
subst 2866 91 811 1311 2868
subst 2788 2789 1002 2864 2869
subst 2788 1002 815 1108 2870
refl 109
law 2872
subst 2787 104 815 2871 2873
subst 2786 1984 1724 1989 2874
subst 2786 1724 1716 1983 2875
subst 2785 109 1716 2876 2873
= 2778 2541
= 2777 1
+ 271 87
+ 292 2776
= 2881 776
= 2776 1
+ 2548 280
+ 2550 1
= 2885 2556
spec 343 268 344
spec 2886 280 2887
+ 2548 86
+ 2550 2775
= 2890 2885
= 2775 1
= 2775 120
refl 86
law 2894
subst 2893 85 2036 2852 2895
subst 2892 2646 280 2671 2896
refl 2889
law 2898
subst 2891 86 280 2897 2899
+ 1 2775
= 2776 2901
= 2773 1
= 2773 49
refl 82
law 2905
subst 2904 81 2130 2822 2906
subst 2903 2587 2548 2634 2907
refl 87
law 2909
subst 2902 82 2548 2908 2910
subst 2883 2889 2884 2900 2911
subst 2883 2884 282 2888 2912
refl 2880
law 2914
subst 2882 87 282 2913 2915
+ 1 2776
= 2777 2917
refl 88
law 2919
subst 2918 76 271 361 2920
subst 2879 2880 654 2916 2921
subst 2879 654 275 787 2922
refl 100
law 2924
subst 2878 88 275 2923 2925
subst 2779 2535 2208 2540 2926
subst 2779 2208 1716 2534 2927
subst 2779 1716 109 2877 2928
gen 2929
gen 2930
gen 2931
gen 2932
gen 2933
gen 2934
mp 116 2771 2935
intro 2936
s 1
* 54 2938
* 5 2938
* 17 2940
= 2939 2941
imp 69 2942
all 2943
* 44 0
* 1 0
* 5 2946
= 2945 2947
ind 69
* 54 0
= 2950 1
= 0 1
* 5 0
* 17 0
= 2954 55
= 1 2953
mul0 1
law 2957
refl 2946
law 2959
subst 2956 2946 0 2958 2960
refl 2953
law 2962
subst 2955 0 2946 2961 2963
= 1 2954
mul0 5
law 2966
subst 2965 2953 0 2967 2963
subst 2952 2953 2947 2964 2968
mul0 44
law 2970
subst 2951 0 2947 2969 2971
mp 2948 2949 2972
* 90 6
= 2974 1
+ 67 54
* 90 5
+ 2977 90
= 2978 1
+ 68 54
* 73 54
+ 2981 90
= 2982 1
+ 44 5
* 17 2984
+ 54 17
* 73 2986
= 2987 117
* 17 6
= 1 2989
mulS 5 1
law 2991
refl 2940
law 2993
subst 2990 2940 2984 2992 2994
refl 2985
law 2996
subst 2988 2984 2940 2995 2997
= 1 2987
+ 54 1
* 73 3000
+ 2981 117
= 3001 3002
* 79 8
+ 83 80
= 3004 3005
all 3006
spec 59 17 212
spec 3007 44 3008
spec 3003 5 3009
subst 2999 2985 2980 3010 2997
subst 2983 2985 2941 2998 3011
= 2978 2750
refl 2976
law 3014
subst 3013 67 68 212 3015
subst 2979 2980 2941 3012 3016
mulS 54 1
law 3018
subst 2975 2976 2941 3017 3019
intro 3020
gen 3021
mp 2944 2973 3022
gen 3023
gen 3024
mp 72 2937 3025
intro 3026
+ 73 17
* 3028 5
= 3029 1
* 1 18
* 5 3028
= 3032 1
+ 120 49
= 1628 1
+ 55 49
+ 124 127
+ 124 1
= 3037 3038
spec 51 1 212
spec 50 5 3040
refl 3036
law 3042
subst 3039 49 44 3041 3043
+ 1 127
= 1628 3045
spec 50 17 3040
refl 3034
law 3048
subst 3046 120 55 3047 3049
subst 3035 3036 62 3044 3050
+ 73 1
* 5 3052
+ 119 44
= 3053 3054
spec 59 1 212
spec 58 17 3056
spec 3055 5 3057
subst 3033 3034 62 3051 3058
* 3028 1
* 1 3028
= 3060 3061
spec 51 18 212
spec 3062 1 3063
subst 3030 3031 62 3059 3064
gen 3065
gen 3066
gen 3067
mp 66 3027 3068
intro 3069
+ 5 2938
* 17 3071
* 17 2938
+ 54 3073
= 3072 3074
imp 57 3075
all 3076
* 5 355
+ 44 2953
= 3078 3079
ind 57
+ 5 0
* 17 3082
= 3083 1
= 54 1
+ 44 0
+ 54 0
= 3087 3000
refl 3086
law 3089
subst 3088 0 2953 2968 3090
= 1 3087
add0 44
law 3093
subst 3092 3086 44 3094 3090
subst 3085 3086 3079 3091 3095
= 3083 55
add0 1
law 3098
refl 3078
law 3100
subst 3097 355 1 3099 3101
subst 3084 44 3079 3096 3102
mp 3080 3081 3103
+ 17 6
* 73 3105
= 3106 1
* 17 9
s 18
* 73 3109
= 3110 1
+ 53 17
* 73 18
+ 3113 73
= 3114 1
+ 56 17
+ 90 124
+ 3117 73
= 3118 1
+ 55 17
+ 54 3120
+ 124 73
+ 90 3122
+ 90 1
= 3123 3124
* 73 6
= 1 3126
mulS 17 1
law 3128
refl 3073
law 3130
subst 3127 3073 3120 3129 3131
refl 3121
law 3133
subst 3125 3120 3073 3132 3134
+ 3117 1
+ 90 3038
= 3136 3137
+ 249 5
+ 3139 1
+ 249 8
= 3140 3141
all 3142
spec 23 54 212
spec 3143 55 3144
spec 3138 17 3145
subst 3119 3121 3074 3135 3146
+ 1 73
= 3114 3148
refl 3112
law 3150
subst 3149 53 56 212 3151
subst 3115 3116 3074 3147 3152
mulS 17 8
law 3154
subst 3111 3112 3074 3153 3155
= 3106 117
addS 5 1
law 3158
refl 3072
law 3160
subst 3157 3071 9 3159 3161
subst 3107 3108 3074 3156 3162
intro 3163
gen 3164
mp 3077 3104 3165
gen 3166
gen 3167
mp 60 3070 3168
intro 3169
* 2938 5
= 2940 3171
imp 50 3172
all 3173
= 2946 36
ind 50
= 2953 1
* 0 5
= 1 3178
spec 37 1 212
refl 36
law 3181
subst 3179 36 0 3180 3182
subst 3177 0 36 3183 2958
mp 3175 3176 3184
= 2989 1
= 2986 1
+ 49 5
* 6 17
= 1 3189
spec 47 1 212
spec 46 5 3191
refl 3171
law 3193
subst 3190 3171 3188 3192 3194
+ 1 17
= 2986 3196
refl 2984
law 3198
subst 3197 44 49 212 3199
subst 3187 3188 3171 3195 3200
subst 3186 2984 3171 3201 2992
intro 3202
gen 3203
mp 3174 3185 3204
gen 3205
mp 52 3170 3206
intro 3207
* 6 2938
+ 2940 2938
= 3209 3210
imp 46 3211
all 3212
* 2938 0
+ 2946 0
= 3214 3215
ind 46
* 6 0
= 3218 1
+ 2953 0
= 1 3220
add0 2946
law 3222
refl 3215
law 3224
subst 3221 3215 2946 3223 3225
subst 2952 2946 3215 3226 2961
mul0 2938
law 3228
subst 3219 0 3215 3227 3229
mp 3216 3217 3230
s 17
* 3232 6
= 3233 1
+ 43 6
* 3232 5
+ 3236 3232
= 3237 1
+ 45 6
+ 54 5
+ 3240 3232
= 3241 1
+ 45 5
s 3243
+ 3240 17
s 3245
= 3246 1
+ 2984 1
s 3248
+ 2986 5
s 3250
= 3251 1
+ 2984 2938
+ 2986 6
+ 1 6
= 3254 3255
refl 3253
law 3257
subst 3256 2984 2940 2995 3258
= 1 3254
addS 2984 1
law 3261
subst 3260 3253 3249 3262 3258
subst 3252 3253 3210 3259 3263
= 3246 2938
+ 3240 1
+ 3000 5
= 3266 3267
+ 90 5
+ 3269 1
+ 3124 5
= 3270 3271
all 3272
spec 29 44 212
spec 3273 1 3274
spec 3268 5 3275
refl 3244
law 3277
subst 3265 3243 3248 3276 3278
subst 3247 3249 3210 3264 3279
addS 45 5
law 3281
subst 3242 3244 3210 3280 3282
+ 1 3232
= 3237 3284
refl 3235
law 3286
subst 3285 43 45 212 3287
subst 3238 3239 3210 3283 3288
mulS 6 1
law 3290
subst 3234 3235 3210 3289 3291
intro 3292
gen 3293
mp 3213 3231 3294
gen 3295
mp 48 3208 3296
intro 3297
* 39 2938
= 3299 2938
imp 41 3300
all 3301
* 39 0
= 3303 0
ind 41
mul0 39
law 3306
mp 3304 3305 3307
* 39 6
= 3309 1
+ 40 39
+ 232 39
= 3312 1
+ 40 0
s 3314
+ 232 0
s 3316
= 3317 1
s 40
s 232
= 3320 2938
refl 3319
law 3322
subst 3321 40 1 212 3323
= 3317 2938
add0 40
law 3326
refl 3315
law 3328
subst 3325 3314 40 3327 3329
subst 3318 3319 2938 3324 3330
addS 40 0
law 3332
subst 3313 3315 2938 3331 3333
mulS 39 1
law 3335
subst 3310 3311 2938 3334 3336
intro 3337
gen 3338
mp 3302 3308 3339
mp 42 3298 3340
intro 3341
* 0 2938
= 3343 0
imp 37 3344
all 3345
* 0 0
= 3347 0
ind 37
mul0 0
law 3350
mp 3348 3349 3351
* 0 6
= 3353 1
+ 36 0
+ 3178 0
= 3356 1
add0 36
law 3358
subst 3357 36 0 212 3359
mulS 0 1
law 3361
subst 3354 3355 0 3360 3362
intro 3363
gen 3364
mp 3346 3352 3365
mp 38 3342 3366
intro 3367
+ 73 18
= 3369 1
+ 3028 5
= 3371 1
+ 5 17
+ 3373 1
+ 17 73
+ 3375 1
+ 17 3052
= 3376 3377
+ 73 5
+ 3379 1
+ 73 8
= 3380 3381
all 3382
spec 23 5 212
spec 3383 17 3384
spec 3378 1 3385
= 3371 13
= 3052 3148
spec 15 17 212
spec 3388 5 3389
refl 19
law 3391
subst 3387 18 3373 3390 3392
subst 3372 3374 31 3386 3393
= 1 3371
+ 3028 1
+ 73 25
= 3396 3397
+ 79 5
+ 3399 1
+ 79 8
= 3400 3401
all 3402
spec 23 17 212
spec 3403 5 3404
spec 3398 1 3405
subst 3395 19 20 3406 3392
subst 3370 19 31 3394 3407
gen 3408
gen 3409
gen 3410
mp 35 3368 3411
intro 3412
+ 17 13
+ 3379 17
= 1 3415
spec 3403 1 3404
spec 3382 5 3417
refl 26
law 3419
subst 3416 26 3414 3418 3420
= 3369 3052
= 25 3196
spec 15 5 212
spec 3423 1 3424
refl 20
law 3426
subst 3422 8 13 3425 3427
subst 3370 3414 26 3421 3428
subst 3372 20 26 3429 3406
gen 3430
gen 3431
gen 3432
mp 30 3413 3433
intro 3434
+ 18 2938
+ 17 3071
= 3436 3437
imp 21 3438
all 3439
+ 8 0
+ 5 355
= 3441 3442
ind 21
+ 18 0
= 3445 1
= 18 25
= 1 3082
refl 355
law 3449
subst 3448 355 1 3099 3450
refl 8
law 3452
subst 3447 1 355 3451 3453
add0 8
law 3455
subst 3446 8 3442 3454 3456
mp 3443 3444 3457
+ 3028 6
= 3459 1
s 19
s 3371
= 3462 1
s 20
s 3369
= 3465 1
+ 17 9
+ 73 3109
= 3468 3052
= 1 3105
refl 3071
law 3471
subst 3470 3071 9 3159 3472
refl 3467
law 3474
subst 3469 9 3071 3473 3475
= 1 3468
addS 17 8
law 3478
subst 3477 3467 3464 3479 3475
subst 3466 3467 3437 3476 3480
= 3462 2938
refl 3461
law 3483
subst 3482 19 20 212 3484
subst 3463 3464 3437 3481 3485
addS 18 1
law 3487
subst 3460 3461 3437 3486 3488
intro 3489
gen 3490
mp 3440 3458 3491
gen 3492
gen 3493
mp 24 3435 3494
intro 3495
+ 2938 5
= 3071 3497
imp 14 3498
all 3499
= 355 2
ind 14
= 3082 1
+ 0 5
= 1 3504
spec 3 1 212
refl 2
law 3507
subst 3505 2 1 3506 3508
subst 3503 1 2 3509 3099
mp 3501 3502 3510
= 3105 1
= 3109 1
s 13
+ 6 17
= 1 3515
spec 11 1 212
spec 10 5 3517
refl 3497
law 3519
subst 3516 3497 3514 3518 3520
= 3109 2938
refl 9
law 3523
subst 3522 8 13 212 3524
subst 3513 3514 3497 3521 3525
subst 3512 9 3497 3526 3159
intro 3527
gen 3528
mp 3500 3511 3529
gen 3530
mp 16 3496 3531
intro 3532
+ 6 2938
s 3071
= 3534 3535
imp 10 3536
all 3537
+ 2938 0
s 355
= 3539 3540
ind 10
+ 6 0
= 3543 1
= 6 2938
refl 2938
law 3546
subst 3545 1 355 3451 3547
add0 2938
law 3549
subst 3544 2938 3540 3548 3550
mp 3541 3542 3551
+ 3232 6
= 3553 1
s 7
+ 3232 5
s 3556
= 3557 1
s 9
s 3109
= 3560 2938
refl 3559
law 3562
subst 3561 9 3071 3473 3563
= 3557 2938
refl 3555
law 3566
subst 3565 7 9 212 3567
subst 3558 3559 3535 3564 3568
addS 6 1
law 3570
subst 3554 3555 3535 3569 3571
intro 3572
gen 3573
mp 3538 3552 3574
gen 3575
mp 12 3533 3576
intro 3577
+ 0 2938
= 3579 2938
imp 3 3580
all 3581
+ 0 0
= 3583 0
ind 3
add0 0
law 3586
mp 3584 3585 3587
+ 0 6
= 3589 1
s 2
s 3504
= 3592 2938
refl 3591
law 3594
subst 3593 2 1 212 3595
addS 0 1
law 3597
subst 3590 3591 2938 3596 3598
intro 3599
gen 3600
mp 3582 3588 3601
mp 4 3578 3602"
run_cmd PellPriorPeanisMeta.Checked.install ``target ``certificate `PellPriorReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PellPriorPeanis.Derives .pa [] target :=
  (PellPriorPeanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PellPriorPeanis.Env) : PellPriorPeanis.Holds ρ target :=
  PellPriorPeanis.accept_sound verified ρ
theorem paConsistent : ¬ PellPriorPeanis.Derives .pa [] .bot := PellPriorPeanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + (((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5)))))) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n3) + (n1 * n2)) + ((n2 * n0) + (n3 * n1))) + 0) = ((((n1 * n3) + (n0 * n2)) + ((n3 * n0) + (n2 * n1))) + 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 * n2) + (n3 * n3)) + ((((n0 * n5) + (n1 * n4)) * n4) + (((n1 * n5) + (n0 * n4)) * n5))) + (((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5)))))) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n5) + (n0 * n4)) * n4) + (((n0 * n5) + (n1 * n4)) * n5))) + (((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n2) + (n1 * n3)) + ((n3 * n0) + (n2 * n1))) + 0) = ((((n1 * n2) + (n0 * n3)) + ((n2 * n0) + (n3 * n1))) + 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((n2 * n2) + (n3 * n3)) + (0 + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5)))))) = (((n3 * n2) + (n2 * n3)) + ((Nat.succ 0) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5)))) + (((n3 * n2) + (n2 * n3)) + (Nat.succ 0))) = (((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5)))) + (((n2 * n2) + (n3 * n3)) + 0)))))))))) → ((∀ n0 : Nat, ((((Nat.succ 0) * n0) * n0) = (n0 * n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  PellPriorPeanis.export_negative verified PellPriorPeanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + (((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5)))))) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n3) + (n1 * n2)) + ((n2 * n0) + (n3 * n1))) + 0) = ((((n1 * n3) + (n0 * n2)) + ((n3 * n0) + (n2 * n1))) + 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 * n2) + (n3 * n3)) + ((((n0 * n5) + (n1 * n4)) * n4) + (((n1 * n5) + (n0 * n4)) * n5))) + (((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5)))))) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n5) + (n0 * n4)) * n4) + (((n0 * n5) + (n1 * n4)) * n5))) + (((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n2) + (n1 * n3)) + ((n3 * n0) + (n2 * n1))) + 0) = ((((n1 * n2) + (n0 * n3)) + ((n2 * n0) + (n3 * n1))) + 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((n2 * n2) + (n3 * n3)) + (0 + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5)))))) = (((n3 * n2) + (n2 * n3)) + ((Nat.succ 0) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5)))) + (((n3 * n2) + (n2 * n3)) + (Nat.succ 0))) = (((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5)))) + (((n2 * n2) + (n3 * n3)) + 0)))))))))) ∧ (∀ n0 : Nat, ((((Nat.succ 0) * n0) * n0) = (n0 * n0))))))))) :=
  PellPriorPeanis.export_correct verified PellPriorPeanis.emptyEnv em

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
end PellPriorReplay
