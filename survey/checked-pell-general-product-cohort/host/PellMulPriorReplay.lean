-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact PellMulPriorReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PellMulPriorPeanis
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

end PellMulPriorPeanis



namespace PellMulPriorPeanis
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

end PellMulPriorPeanis



namespace PellMulPriorPeanis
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

end PellMulPriorPeanis



namespace PellMulPriorPeanis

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

end PellMulPriorPeanis



namespace PellMulPriorPeanis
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

end PellMulPriorPeanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PellMulPriorPeanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PellMulPriorPeanis.Term.var
  | "z" => some ``PellMulPriorPeanis.Term.zero
  | "s" => some ``PellMulPriorPeanis.Term.succ
  | "+" => some ``PellMulPriorPeanis.Term.add
  | "*" => some ``PellMulPriorPeanis.Term.mul
  | "bot" => some ``PellMulPriorPeanis.Form.bot
  | "=" => some ``PellMulPriorPeanis.Form.eq
  | "in" => some ``PellMulPriorPeanis.Form.mem
  | "imp" => some ``PellMulPriorPeanis.Form.imp
  | "all" => some ``PellMulPriorPeanis.Form.allN
  | "allS" => some ``PellMulPriorPeanis.Form.allS
  | "refl" => some ``PellMulPriorPeanis.Law.refl
  | "inj" => some ``PellMulPriorPeanis.Law.injective
  | "nz" => some ``PellMulPriorPeanis.Law.nonzero
  | "add0" => some ``PellMulPriorPeanis.Law.addZero
  | "addS" => some ``PellMulPriorPeanis.Law.addSucc
  | "mul0" => some ``PellMulPriorPeanis.Law.mulZero
  | "mulS" => some ``PellMulPriorPeanis.Law.mulSucc
  | "?" => some ``PellMulPriorPeanis.Proof.hole
  | "hyp" => some ``PellMulPriorPeanis.Proof.hyp
  | "law" => some ``PellMulPriorPeanis.Proof.law
  | "intro" => some ``PellMulPriorPeanis.Proof.intro
  | "mp" => some ``PellMulPriorPeanis.Proof.app
  | "dne" => some ``PellMulPriorPeanis.Proof.dne
  | "gen" => some ``PellMulPriorPeanis.Proof.genN
  | "genS" => some ``PellMulPriorPeanis.Proof.genS
  | "spec" => some ``PellMulPriorPeanis.Proof.specN
  | "specS" => some ``PellMulPriorPeanis.Proof.specS
  | "subst" => some ``PellMulPriorPeanis.Proof.subst
  | "ind" => some ``PellMulPriorPeanis.Proof.ind
  | "comp" => some ``PellMulPriorPeanis.Proof.comp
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

end PellMulPriorPeanis.Export



namespace PellMulPriorPeanisMeta.Direct
open PellMulPriorPeanis Lean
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
  | term (t : PellMulPriorPeanis.Term)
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

def termM : PellMulPriorPeanis.Term → M Expr
  | .var n => do aM ``PellMulPriorPeanis.Term.var #[← natM n]
  | .zero => cM ``PellMulPriorPeanis.Term.zero
  | .succ x => do aM ``PellMulPriorPeanis.Term.succ #[← termM x]
  | .add x y => do aM ``PellMulPriorPeanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PellMulPriorPeanis.Term.mul #[← termM x,← termM y]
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

end PellMulPriorPeanisMeta.Direct

open PellMulPriorPeanis Lean
namespace PellMulPriorPeanisMeta.Checked
open PellMulPriorPeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PellMulPriorPeanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : PellMulPriorPeanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PellMulPriorPeanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PellMulPriorPeanisMeta.Checked

namespace PellMulPriorPeanisMeta.Checked
open PellMulPriorPeanis Lean Direct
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
end PellMulPriorPeanisMeta.Checked



namespace PellMulPriorReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PellMulPriorPeanis.Form :=
  peanis_table% "z
s 0
+ 1 0
+ 0 1
= 2 3
+ 0 0
= 5 5
v n9
v n7
* 7 8
v n8
v n6
* 10 11
+ 9 12
v n5
v n3
* 14 15
v n4
v n2
* 17 18
+ 16 19
v n1
* 20 21
* 17 15
* 14 18
+ 23 24
v n0
* 25 26
+ 22 27
+ 13 28
* 10 8
* 7 11
+ 30 31
* 15 21
* 18 26
+ 33 34
* 17 35
* 18 21
* 15 26
+ 37 38
* 14 39
+ 36 40
+ 32 41
+ 29 42
* 25 21
* 20 26
+ 44 45
+ 32 46
* 14 35
* 17 39
+ 48 49
+ 13 50
+ 47 51
= 43 52
all 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60
all 61
all 62
* 8 14
* 11 17
+ 64 65
+ 66 35
* 11 14
* 8 17
+ 68 69
+ 70 39
+ 67 71
+ 71 67
= 72 73
all 74
all 75
all 76
all 77
all 78
all 79
all 80
all 81
+ 21 26
+ 26 21
= 83 84
all 85
all 86
= 84 83
all 88
all 89
bot
imp 87 91
imp 87 92
imp 93 91
imp 94 91
imp 87 95
imp 96 91
imp 97 91
imp 87 98
imp 99 91
imp 100 91
imp 90 101
imp 102 91
imp 103 91
imp 90 104
imp 105 91
imp 106 91
imp 90 107
imp 108 91
imp 109 91
imp 87 110
imp 111 91
imp 112 91
imp 82 113
imp 114 91
imp 115 91
imp 63 116
imp 117 91
imp 118 91
imp 6 119
imp 120 91
imp 121 91
imp 4 122
imp 123 91"
noncomputable def certificate : PellMulPriorPeanis.Proof :=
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
* 50 1
* 17 40
= 63 64
all 65
all 66
all 67
s 0
+ 69 0
+ 0 69
= 70 71
+ 0 0
= 73 73
v n9
v n7
* 75 76
v n8
v n6
* 78 79
+ 77 80
v n5
v n3
* 82 83
v n4
* 85 17
+ 84 86
* 87 5
* 85 83
* 82 17
+ 89 90
* 91 1
+ 88 92
+ 81 93
* 78 76
* 75 79
+ 95 96
* 83 5
+ 98 51
* 85 99
* 83 1
+ 50 101
* 82 102
+ 100 103
+ 97 104
+ 94 105
* 91 5
* 87 1
+ 107 108
+ 97 109
* 82 99
* 85 102
+ 111 112
+ 81 113
+ 110 114
= 106 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122
all 123
all 124
all 125
* 76 82
* 79 85
+ 127 128
+ 129 99
* 79 82
* 76 85
+ 131 132
+ 133 102
+ 130 134
+ 134 130
= 135 136
all 137
all 138
all 139
all 140
all 141
all 142
all 143
all 144
= 13 8
all 146
all 147
bot
imp 16 149
imp 16 150
imp 151 149
imp 152 149
imp 16 153
imp 154 149
imp 155 149
imp 16 156
imp 157 149
imp 158 149
imp 148 159
imp 160 149
imp 161 149
imp 148 162
imp 163 149
imp 164 149
imp 148 165
imp 166 149
imp 167 149
imp 16 168
imp 169 149
imp 170 149
imp 145 171
imp 172 149
imp 173 149
imp 126 174
imp 175 149
imp 176 149
imp 74 177
imp 178 149
hyp
mp 72 180 180
mp 74 180 180
mp 126 180 180
mp 145 180 180
mp 16 180 180
mp 148 180 180
mp 16 185 180
intro 187
mp 152 185 188
intro 189
mp 155 185 190
intro 191
mp 158 186 192
intro 193
mp 161 186 194
intro 195
mp 164 186 196
intro 197
mp 167 185 198
intro 199
mp 170 184 200
intro 201
mp 173 183 202
intro 203
mp 176 182 204
intro 205
mp 179 181 206
intro 207
intro 208
+ 1 17
= 25 210
spec 15 5 180
spec 211 1 212
gen 213
gen 214
mp 16 209 215
intro 216
mp 16 217 215
intro 218
mp 16 219 215
intro 220
mp 16 221 215
intro 222
= 1 18
refl 8
law 225
subst 224 8 13 213 226
gen 227
gen 228
mp 148 223 229
intro 230
mp 148 231 229
intro 232
mp 148 233 229
intro 234
mp 16 235 215
intro 236
+ 80 127
+ 86 98
+ 238 239
* 76 79
* 78 82
+ 241 242
* 83 17
* 85 5
+ 244 245
+ 243 246
+ 240 247
= 248 1
* 1 17
* 1 83
* 5 17
* 5 83
* 85 79
* 85 76
* 82 79
* 82 76
+ 256 257
+ 255 258
+ 254 259
+ 253 260
+ 252 261
+ 251 262
+ 250 263
+ 247 240
= 1 265
= 265 1
+ 255 256
+ 252 268
+ 251 269
+ 254 257
+ 253 271
+ 250 272
+ 270 273
* 5 85
* 17 83
* 82 78
* 79 76
+ 277 278
+ 276 279
+ 275 280
* 17 85
* 79 78
+ 257 283
+ 282 284
+ 253 285
+ 281 286
= 287 1
+ 250 262
+ 251 289
+ 253 1
+ 275 291
+ 275 1
+ 253 293
= 292 294
* 17 82
+ 296 8
+ 296 1
+ 5 298
= 297 299
all 300
spec 34 251 180
spec 301 250 302
spec 295 262 303
+ 269 273
+ 251 305
+ 280 286
+ 275 307
= 308 293
= 307 1
+ 250 261
+ 252 311
+ 276 291
+ 276 1
+ 253 314
= 313 315
* 83 85
+ 317 8
+ 317 1
+ 5 319
= 318 320
all 321
spec 34 252 180
spec 322 250 323
spec 316 261 324
+ 268 273
+ 252 326
+ 279 286
+ 276 328
= 329 314
= 328 1
+ 254 258
+ 253 332
+ 250 333
+ 255 334
+ 278 283
+ 257 336
+ 282 337
+ 253 338
+ 277 339
= 340 1
+ 255 333
+ 250 342
+ 277 338
+ 253 344
= 345 291
= 344 1
+ 255 332
+ 253 348
+ 277 337
+ 282 350
+ 282 1
= 351 352
+ 257 1
+ 277 354
+ 277 1
+ 257 356
= 355 357
* 79 75
+ 359 8
+ 359 1
+ 5 361
= 360 362
all 363
spec 34 255 180
spec 364 254 365
spec 358 258 366
refl 349
law 368
subst 353 348 260 367 369
+ 277 352
+ 282 356
= 371 372
spec 364 253 365
spec 373 332 374
subst 347 349 261 370 375
refl 343
law 377
subst 346 342 261 376 378
+ 277 291
+ 253 356
= 380 381
spec 364 250 365
spec 382 333 383
subst 341 343 311 379 384
+ 256 273
+ 255 386
+ 278 286
+ 277 388
= 389 356
= 388 1
+ 256 272
+ 250 392
+ 278 285
+ 253 394
= 395 291
= 394 1
+ 256 271
+ 253 398
+ 278 284
+ 282 400
= 401 352
+ 278 354
+ 278 1
+ 257 404
= 403 405
* 76 78
+ 407 8
+ 407 1
+ 5 409
= 408 410
all 411
spec 34 256 180
spec 412 254 413
spec 406 257 414
refl 399
law 416
subst 402 398 332 415 417
+ 278 352
+ 282 404
= 419 420
spec 412 253 413
spec 421 271 422
subst 397 399 333 418 423
refl 393
law 425
subst 396 392 333 424 426
+ 278 291
+ 253 404
= 428 429
spec 412 250 413
spec 430 272 431
subst 391 393 334 427 432
refl 387
law 434
subst 390 386 334 433 435
+ 279 1
+ 277 404
= 437 438
+ 359 5
+ 440 1
= 441 360
all 442
spec 23 255 180
spec 443 256 444
spec 439 273 445
subst 331 387 335 436 446
subst 331 335 311 385 447
refl 327
law 449
subst 330 326 311 448 450
+ 280 1
+ 276 437
= 452 453
+ 317 5
+ 455 1
= 456 318
all 457
spec 23 252 180
spec 458 268 459
spec 454 273 460
subst 310 327 312 451 461
subst 310 312 289 325 462
refl 306
law 464
subst 309 305 289 463 465
+ 281 1
+ 275 452
= 467 468
+ 296 5
+ 470 1
= 471 297
all 472
spec 23 251 180
spec 473 269 474
spec 469 273 475
subst 288 306 290 466 476
subst 288 290 264 304 477
+ 270 130
+ 281 240
= 480 467
= 240 1
+ 250 253
+ 271 483
+ 253 282
+ 284 485
= 486 1
+ 253 257
+ 250 488
+ 254 489
+ 282 283
+ 253 491
+ 257 492
= 493 1
+ 254 488
+ 250 495
+ 257 491
+ 253 497
= 498 291
+ 257 352
+ 282 354
= 500 501
+ 283 8
+ 283 1
+ 5 504
= 503 505
all 506
spec 34 254 180
spec 507 253 508
spec 502 257 509
refl 496
law 511
subst 499 495 272 510 512
+ 257 291
+ 253 354
= 514 515
spec 507 250 508
spec 516 488 517
subst 494 496 273 513 518
+ 257 483
+ 254 520
+ 283 485
+ 257 522
= 523 354
= 522 1
+ 257 253
+ 250 526
+ 283 282
+ 253 528
= 529 291
+ 1 283
= 504 531
spec 15 257 180
spec 532 253 533
refl 527
law 535
subst 530 526 488 534 536
+ 283 291
+ 253 504
= 538 539
* 76 75
+ 541 8
+ 541 1
+ 5 543
= 542 544
all 545
spec 34 257 180
spec 546 250 547
spec 540 253 548
subst 525 527 489 537 549
refl 521
law 551
subst 524 520 489 550 552
+ 284 1
+ 257 504
= 554 555
+ 283 5
+ 557 1
= 558 503
all 559
spec 23 254 180
spec 560 257 561
spec 556 483 562
subst 487 521 490 553 563
subst 487 490 273 519 564
+ 271 99
+ 284 239
= 567 554
= 239 1
+ 253 250
+ 1 282
= 352 571
spec 15 253 180
spec 572 250 573
+ 253 51
+ 282 98
= 576 352
= 101 251
spec 47 17 180
spec 578 1 579
refl 575
law 581
subst 577 51 250 580 582
+ 1 98
= 239 584
* 85 1
* 1 85
= 586 587
spec 47 83 180
spec 588 5 589
refl 99
law 591
subst 585 98 253 590 592
subst 569 575 570 583 593
subst 569 570 483 574 594
refl 566
law 596
subst 568 99 483 595 597
+ 1 239
= 240 599
= 238 1
+ 257 254
spec 532 254 533
+ 257 128
+ 283 127
= 605 504
* 76 1
* 1 76
= 607 608
spec 47 79 180
spec 609 85 610
refl 604
law 612
subst 606 128 254 611 613
+ 1 127
= 238 615
* 78 1
* 1 78
= 617 618
spec 47 76 180
spec 619 82 620
refl 129
law 622
subst 616 127 257 621 623
subst 601 604 602 614 624
subst 601 602 271 603 625
refl 130
law 627
subst 600 129 271 626 628
subst 482 566 484 598 629
subst 482 484 273 565 630
refl 479
law 632
subst 481 130 273 631 633
+ 1 240
= 265 635
= 247 1
+ 251 252
+ 268 638
+ 275 276
+ 279 640
= 641 1
+ 252 256
+ 251 643
+ 255 644
+ 276 278
+ 275 646
+ 277 647
= 648 1
+ 255 643
+ 251 650
+ 277 646
+ 275 652
= 653 293
+ 277 314
+ 276 356
= 655 656
spec 364 252 365
spec 657 256 658
refl 651
law 660
subst 654 650 269 659 661
+ 277 293
+ 275 356
= 663 664
spec 364 251 365
spec 665 643 666
subst 649 651 270 662 667
+ 256 638
+ 255 669
+ 278 640
+ 277 671
= 672 356
= 671 1
+ 256 252
+ 251 675
+ 278 276
+ 275 677
= 678 293
+ 1 278
= 404 680
spec 15 256 180
spec 681 252 682
refl 676
law 684
subst 679 675 643 683 685
+ 278 293
+ 275 404
= 687 688
spec 412 251 413
spec 689 252 690
subst 674 676 644 686 691
refl 670
law 693
subst 673 669 644 692 694
spec 439 638 445
subst 642 670 645 695 696
subst 642 645 270 668 697
+ 268 102
+ 279 246
= 700 437
= 246 1
+ 252 251
+ 1 276
= 314 704
spec 15 252 180
spec 705 251 706
+ 252 101
+ 276 245
= 709 314
spec 588 1 589
refl 708
law 712
subst 710 101 251 711 713
+ 1 245
= 246 715
spec 578 5 579
refl 102
law 718
subst 716 50 252 717 719
subst 702 708 703 714 720
subst 702 703 638 707 721
refl 699
law 723
subst 701 102 638 722 724
+ 1 246
= 247 726
= 243 1
+ 256 255
spec 681 255 682
+ 256 132
+ 278 242
= 732 404
spec 619 85 620
refl 731
law 735
subst 733 132 255 734 736
+ 1 242
= 243 738
spec 609 82 610
refl 133
law 741
subst 739 131 256 740 742
subst 728 731 729 737 743
subst 728 729 268 730 744
refl 134
law 746
subst 727 133 268 745 747
subst 637 699 639 725 748
subst 637 639 270 698 749
refl 136
law 751
subst 636 134 270 750 752
subst 267 479 274 634 753
subst 267 274 264 478 754
subst 266 136 264 755 752
+ 273 270
+ 286 281
= 758 1
+ 272 270
+ 250 760
+ 285 281
+ 253 762
= 763 291
= 762 1
+ 252 260
+ 251 766
+ 253 767
+ 277 336
+ 257 769
+ 276 770
+ 275 771
+ 282 772
= 773 1
+ 253 766
+ 251 775
+ 282 771
+ 275 777
= 778 293
+ 282 314
+ 276 352
= 780 781
* 83 82
+ 783 8
+ 783 1
+ 5 785
= 784 786
all 787
spec 34 253 180
spec 788 252 789
spec 782 260 790
refl 776
law 792
subst 779 775 262 791 793
+ 282 293
+ 275 352
= 795 796
spec 788 251 789
spec 797 766 798
subst 774 776 263 794 799
+ 271 270
+ 253 801
+ 284 281
+ 282 803
= 804 352
= 803 1
+ 252 259
+ 251 807
+ 254 808
+ 276 769
+ 275 810
+ 257 811
= 812 1
+ 254 807
+ 251 814
+ 257 810
+ 275 816
= 817 293
+ 257 314
+ 276 354
= 819 820
spec 507 252 508
spec 821 259 822
refl 815
law 824
subst 818 814 766 823 825
+ 257 293
+ 275 354
= 827 828
spec 507 251 508
spec 829 807 830
subst 813 815 767 826 831
+ 257 270
+ 254 833
+ 283 281
+ 257 835
= 836 354
= 835 1
+ 257 269
+ 251 839
+ 283 280
+ 275 841
= 842 293
= 841 1
+ 257 268
+ 252 845
+ 283 279
+ 276 847
= 848 314
= 847 1
+ 257 256
+ 255 851
+ 283 278
+ 277 853
= 854 356
spec 532 256 533
refl 852
law 857
subst 855 851 258 856 858
+ 283 356
+ 277 504
= 860 861
spec 546 255 547
spec 862 256 863
subst 850 852 259 859 864
refl 846
law 866
subst 849 845 259 865 867
+ 283 314
+ 276 504
= 869 870
spec 546 252 547
spec 871 268 872
subst 844 846 807 868 873
refl 840
law 875
subst 843 839 807 874 876
+ 283 293
+ 275 504
= 878 879
spec 546 251 547
spec 880 269 881
subst 838 840 808 877 882
refl 834
law 884
subst 837 833 808 883 885
spec 556 270 562
subst 806 834 809 886 887
subst 806 809 767 832 888
refl 802
law 890
subst 805 801 767 889 891
+ 285 1
+ 282 554
= 893 894
+ 783 5
+ 896 1
= 897 784
all 898
spec 23 253 180
spec 899 271 900
spec 895 270 901
subst 765 802 768 892 902
subst 765 768 263 800 903
refl 761
law 905
subst 764 760 263 904 906
+ 286 1
+ 253 893
= 908 909
+ 282 5
+ 911 1
+ 282 8
= 912 913
all 914
spec 23 250 180
spec 915 272 916
spec 910 270 917
subst 759 761 264 907 918
+ 273 134
+ 286 247
= 921 908
refl 920
law 923
subst 922 134 270 750 924
+ 1 247
= 248 926
refl 135
law 928
subst 927 130 273 631 929
subst 249 920 757 925 930
subst 249 757 264 919 931
subst 249 264 136 756 932
gen 933
gen 934
gen 935
gen 936
gen 937
gen 938
gen 939
gen 940
mp 145 237 941
intro 942
v n10
* 944 78
+ 945 77
+ 128 84
* 947 17
* 82 85
* 79 83
+ 949 950
* 951 5
+ 948 952
+ 946 953
* 75 78
* 944 76
+ 955 956
* 82 239
* 79 246
+ 958 959
+ 957 960
+ 954 961
= 962 1
* 1 282
* 1 296
* 1 317
* 1 783
* 5 282
* 5 296
* 5 317
* 5 783
+ 407 541
+ 359 972
+ 283 973
+ 971 974
+ 970 975
+ 969 976
+ 968 977
+ 967 978
+ 966 979
+ 965 980
+ 964 981
* 951 17
* 947 5
+ 983 984
+ 957 985
* 79 239
* 82 246
+ 987 988
+ 946 989
+ 986 990
= 1 991
= 991 1
+ 359 407
+ 970 994
+ 969 995
+ 967 996
+ 964 997
+ 283 541
+ 971 999
+ 968 1000
+ 966 1001
+ 965 1002
+ 998 1003
* 5 254
* 83 79
* 17 1006
* 85 82
* 17 1008
* 76 944
* 78 75
+ 1010 1011
+ 1009 1012
+ 1007 1013
+ 1005 1014
+ 971 1015
* 5 1006
* 5 1008
* 17 783
* 17 254
* 78 944
+ 541 1021
+ 1020 1022
+ 1019 1023
+ 1018 1024
+ 1017 1025
+ 1016 1026
= 1027 1
+ 997 1003
+ 964 1029
+ 1015 1026
+ 971 1031
+ 971 1
= 1032 1033
= 1031 1
+ 966 978
+ 965 1036
+ 967 1037
+ 1011 1021
+ 1010 1039
+ 541 1040
+ 1020 1041
+ 1009 1042
+ 1007 1043
+ 1019 1044
+ 1018 1045
+ 1017 1046
+ 1005 1047
= 1048 1
+ 967 1036
+ 965 1050
+ 1005 1046
+ 1017 1052
+ 1017 1
= 1053 1054
+ 1018 1
+ 1005 1056
+ 1005 1
+ 1018 1058
= 1057 1059
* 17 257
+ 1061 8
+ 1061 1
+ 5 1063
= 1062 1064
all 1065
spec 34 967 180
spec 1066 966 1067
spec 1060 978 1068
refl 1051
law 1070
subst 1055 1050 980 1069 1071
+ 1005 1054
+ 1017 1058
= 1073 1074
spec 1066 965 1067
spec 1075 1036 1076
subst 1049 1051 981 1072 1077
+ 996 1003
+ 967 1079
+ 1014 1026
+ 1005 1081
= 1082 1058
= 1081 1
+ 968 976
+ 966 1085
+ 965 1086
+ 969 1087
+ 1019 1043
+ 1018 1089
+ 1017 1090
+ 1007 1091
= 1092 1
+ 969 1086
+ 965 1094
+ 1007 1090
+ 1017 1096
= 1097 1054
= 1096 1
+ 969 1085
+ 966 1100
+ 1007 1089
+ 1018 1102
= 1103 1056
+ 1019 1
+ 1007 1105
+ 1007 1
+ 1019 1107
= 1106 1108
* 83 255
+ 1110 8
+ 1110 1
+ 5 1112
= 1111 1113
all 1114
spec 34 969 180
spec 1115 968 1116
spec 1109 976 1117
refl 1101
law 1119
subst 1104 1100 978 1118 1120
+ 1007 1056
+ 1018 1107
= 1122 1123
spec 1115 966 1116
spec 1124 1085 1125
subst 1099 1101 1036 1121 1126
refl 1095
law 1128
subst 1098 1094 1036 1127 1129
+ 1007 1054
+ 1017 1107
= 1131 1132
spec 1115 965 1116
spec 1133 1086 1134
subst 1093 1095 1037 1130 1135
+ 995 1003
+ 969 1137
+ 1013 1026
+ 1007 1139
= 1140 1107
= 1139 1
+ 968 975
+ 966 1143
+ 965 1144
+ 970 1145
+ 1019 1042
+ 1018 1147
+ 1017 1148
+ 1009 1149
= 1150 1
+ 970 1144
+ 965 1152
+ 1009 1148
+ 1017 1154
= 1155 1054
= 1154 1
+ 970 1143
+ 966 1158
+ 1009 1147
+ 1018 1160
= 1161 1056
+ 1009 1105
+ 1009 1
+ 1019 1164
= 1163 1165
* 83 256
+ 1167 8
+ 1167 1
+ 5 1169
= 1168 1170
all 1171
spec 34 970 180
spec 1172 968 1173
spec 1166 975 1174
refl 1159
law 1176
subst 1162 1158 1085 1175 1177
+ 1009 1056
+ 1018 1164
= 1179 1180
spec 1172 966 1173
spec 1181 1143 1182
subst 1157 1159 1086 1178 1183
refl 1153
law 1185
subst 1156 1152 1086 1184 1186
+ 1009 1054
+ 1017 1164
= 1188 1189
spec 1172 965 1173
spec 1190 1144 1191
subst 1151 1153 1087 1187 1192
+ 994 1003
+ 970 1194
+ 1012 1026
+ 1009 1196
= 1197 1164
= 1196 1
+ 283 972
+ 971 1200
+ 968 1201
+ 966 1202
+ 965 1203
+ 359 1204
+ 541 1039
+ 1020 1206
+ 1019 1207
+ 1018 1208
+ 1017 1209
+ 1010 1210
= 1211 1
+ 359 1203
+ 965 1213
+ 1010 1209
+ 1017 1215
= 1216 1054
= 1215 1
+ 359 1202
+ 966 1219
+ 1010 1208
+ 1018 1221
= 1222 1056
= 1221 1
+ 359 1201
+ 968 1225
+ 1010 1207
+ 1019 1227
= 1228 1105
= 1227 1
+ 359 1200
+ 971 1231
+ 1010 1206
+ 1020 1233
+ 1020 1
= 1234 1235
+ 1010 543
+ 1010 1
+ 541 1238
= 1237 1239
v n11
* 78 1241
+ 1242 8
+ 1242 1
+ 5 1244
= 1243 1245
all 1246
spec 34 359 180
spec 1247 283 1248
spec 1240 972 1249
refl 1232
law 1251
subst 1236 1231 974 1250 1252
+ 1010 1235
+ 1020 1238
= 1254 1255
spec 1247 971 1248
spec 1256 1200 1257
subst 1230 1232 975 1253 1258
refl 1226
law 1260
subst 1229 1225 975 1259 1261
+ 1010 1105
+ 1019 1238
= 1263 1264
spec 1247 968 1248
spec 1265 1201 1266
subst 1224 1226 1143 1262 1267
refl 1220
law 1269
subst 1223 1219 1143 1268 1270
+ 1010 1056
+ 1018 1238
= 1272 1273
spec 1247 966 1248
spec 1274 1202 1275
subst 1218 1220 1144 1271 1276
refl 1214
law 1278
subst 1217 1213 1144 1277 1279
+ 1010 1054
+ 1017 1238
= 1281 1282
spec 1247 965 1248
spec 1283 1203 1284
subst 1212 1214 1145 1280 1285
+ 407 1003
+ 359 1287
+ 1011 1026
+ 1010 1289
= 1290 1238
= 1289 1
+ 407 1002
+ 965 1293
+ 1011 1025
+ 1017 1295
= 1296 1054
= 1295 1
+ 407 1001
+ 966 1299
+ 1011 1024
+ 1018 1301
= 1302 1056
= 1301 1
+ 407 1000
+ 968 1305
+ 1011 1023
+ 1019 1307
= 1308 1105
= 1307 1
+ 407 999
+ 971 1311
+ 1011 1022
+ 1020 1313
= 1314 1235
+ 1011 543
+ 1011 1
+ 541 1317
= 1316 1318
* 75 944
+ 1320 8
+ 1320 1
+ 5 1322
= 1321 1323
all 1324
spec 34 407 180
spec 1325 283 1326
spec 1319 541 1327
refl 1312
law 1329
subst 1315 1311 1200 1328 1330
+ 1011 1235
+ 1020 1317
= 1332 1333
spec 1325 971 1326
spec 1334 999 1335
subst 1310 1312 1201 1331 1336
refl 1306
law 1338
subst 1309 1305 1201 1337 1339
+ 1011 1105
+ 1019 1317
= 1341 1342
spec 1325 968 1326
spec 1343 1000 1344
subst 1304 1306 1202 1340 1345
refl 1300
law 1347
subst 1303 1299 1202 1346 1348
+ 1011 1056
+ 1018 1317
= 1350 1351
spec 1325 966 1326
spec 1352 1001 1353
subst 1298 1300 1203 1349 1354
refl 1294
law 1356
subst 1297 1293 1203 1355 1357
+ 1011 1054
+ 1017 1317
= 1359 1360
spec 1325 965 1326
spec 1361 1002 1362
subst 1292 1294 1204 1358 1363
refl 1288
law 1365
subst 1291 1287 1204 1364 1366
+ 1012 1
+ 1010 1317
= 1368 1369
+ 1242 5
+ 1371 1
= 1372 1243
all 1373
spec 23 359 180
spec 1374 407 1375
spec 1370 1003 1376
subst 1199 1288 1205 1367 1377
subst 1199 1205 1145 1286 1378
refl 1195
law 1380
subst 1198 1194 1145 1379 1381
+ 1013 1
+ 1009 1368
= 1383 1384
+ 1167 5
+ 1386 1
= 1387 1168
all 1388
spec 23 970 180
spec 1389 994 1390
spec 1385 1003 1391
subst 1142 1195 1146 1382 1392
subst 1142 1146 1087 1193 1393
refl 1138
law 1395
subst 1141 1137 1087 1394 1396
+ 1014 1
+ 1007 1383
= 1398 1399
+ 1110 5
+ 1401 1
= 1402 1111
all 1403
spec 23 969 180
spec 1404 995 1405
spec 1400 1003 1406
subst 1084 1138 1088 1397 1407
subst 1084 1088 1037 1136 1408
refl 1080
law 1410
subst 1083 1079 1037 1409 1411
+ 1015 1
+ 1005 1398
= 1413 1414
+ 1061 5
+ 1416 1
= 1417 1062
all 1418
spec 23 967 180
spec 1419 996 1420
spec 1415 1003 1421
subst 1035 1080 1038 1412 1422
subst 1035 1038 981 1078 1423
refl 1030
law 1425
subst 1034 1029 981 1424 1426
+ 1016 1
+ 971 1413
= 1428 1429
+ 1020 5
+ 1431 1
+ 1020 8
= 1432 1433
all 1434
spec 23 964 180
spec 1435 997 1436
spec 1430 1003 1437
subst 1028 1030 982 1427 1438
+ 998 114
+ 1016 990
= 1441 1428
= 990 1
+ 968 971
+ 966 1444
+ 965 1445
+ 999 1446
+ 1019 1020
+ 1018 1448
+ 1017 1449
+ 1022 1450
= 1451 1
+ 971 541
+ 968 1453
+ 966 1454
+ 965 1455
+ 283 1456
+ 1020 1021
+ 1019 1458
+ 1018 1459
+ 1017 1460
+ 541 1461
= 1462 1
+ 283 1455
+ 965 1464
+ 541 1460
+ 1017 1466
= 1467 1054
= 1466 1
+ 283 1454
+ 966 1470
+ 541 1459
+ 1018 1472
= 1473 1056
= 1472 1
+ 283 1453
+ 968 1476
+ 541 1458
+ 1019 1478
= 1479 1105
+ 541 1235
+ 1020 543
= 1481 1482
+ 1021 8
+ 1021 1
+ 5 1485
= 1484 1486
all 1487
spec 34 283 180
spec 1488 971 1489
spec 1483 541 1490
refl 1477
law 1492
subst 1480 1476 1000 1491 1493
+ 541 1105
+ 1019 543
= 1495 1496
spec 1488 968 1489
spec 1497 1453 1498
subst 1475 1477 1001 1494 1499
refl 1471
law 1501
subst 1474 1470 1001 1500 1502
+ 541 1056
+ 1018 543
= 1504 1505
spec 1488 966 1489
spec 1506 1454 1507
subst 1469 1471 1002 1503 1508
refl 1465
law 1510
subst 1468 1464 1002 1509 1511
+ 541 1054
+ 1017 543
= 1513 1514
spec 1488 965 1489
spec 1515 1455 1516
subst 1463 1465 1003 1512 1517
+ 541 1446
+ 283 1519
+ 1021 1450
+ 541 1521
= 1522 543
= 1521 1
+ 541 1445
+ 965 1525
+ 1021 1449
+ 1017 1527
= 1528 1054
= 1527 1
+ 541 1444
+ 966 1531
+ 1021 1448
+ 1018 1533
= 1534 1056
= 1533 1
+ 541 971
+ 968 1537
+ 1021 1020
+ 1019 1539
= 1540 1105
+ 1 1021
= 1485 1542
spec 15 541 180
spec 1543 971 1544
refl 1538
law 1546
subst 1541 1537 1453 1545 1547
+ 1021 1105
+ 1019 1485
= 1549 1550
* 75 1241
+ 1552 8
+ 1552 1
+ 5 1554
= 1553 1555
all 1556
spec 34 541 180
spec 1557 968 1558
spec 1551 971 1559
subst 1536 1538 1454 1548 1560
refl 1532
law 1562
subst 1535 1531 1454 1561 1563
+ 1021 1056
+ 1018 1485
= 1565 1566
spec 1557 966 1558
spec 1567 1444 1568
subst 1530 1532 1455 1564 1569
refl 1526
law 1571
subst 1529 1525 1455 1570 1572
+ 1021 1054
+ 1017 1485
= 1574 1575
spec 1557 965 1558
spec 1576 1445 1577
subst 1524 1526 1456 1573 1578
refl 1520
law 1580
subst 1523 1519 1456 1579 1581
+ 1022 1
+ 541 1485
= 1583 1584
+ 1021 5
+ 1586 1
= 1587 1484
all 1588
spec 23 283 180
spec 1589 541 1590
spec 1585 1446 1591
subst 1452 1520 1457 1582 1592
subst 1452 1457 1003 1518 1593
+ 999 113
+ 1022 989
= 1596 1583
= 989 1
+ 965 971
+ 966 968
+ 1599 1600
+ 1017 1020
+ 1018 1019
+ 1602 1603
= 1604 1
+ 971 1600
+ 965 1606
+ 1020 1603
+ 1017 1608
= 1609 1054
= 1608 1
+ 971 968
+ 966 1612
+ 1020 1019
+ 1018 1614
= 1615 1056
+ 1 1020
= 1235 1617
spec 15 971 180
spec 1618 968 1619
refl 1613
law 1621
subst 1616 1612 1444 1620 1622
+ 1020 1056
+ 1018 1235
= 1624 1625
* 83 257
+ 1627 8
+ 1627 1
+ 5 1629
= 1628 1630
all 1631
spec 34 971 180
spec 1632 966 1633
spec 1626 968 1634
subst 1611 1613 1445 1623 1635
refl 1607
law 1637
subst 1610 1606 1445 1636 1638
+ 1602 1
+ 1017 1235
= 1640 1641
* 17 255
+ 1643 5
+ 1644 1
+ 1643 8
= 1645 1646
all 1647
spec 23 965 180
spec 1648 971 1649
spec 1642 1600 1650
subst 1605 1607 1446 1639 1651
+ 1599 112
+ 1602 988
= 1654 1640
= 988 1
* 85 638
* 82 640
= 1658 1
* 85 251
* 85 252
+ 1660 1661
* 82 275
* 82 276
+ 1663 1664
= 1665 1
+ 966 1661
+ 1018 1664
= 1668 1056
= 1664 1
* 5 86
* 17 84
= 1672 51
* 82 1
* 1 82
= 1674 1675
spec 47 85 180
spec 1676 17 1677
refl 1671
law 1679
subst 1673 86 282 1678 1680
* 275 17
* 296 1
* 17 1674
= 1683 1684
* 98 1
* 83 40
= 1686 1687
all 1688
spec 67 5 180
spec 1689 85 1690
spec 1685 17 1691
* 245 17
* 90 83
= 1694 251
spec 1676 5 1677
refl 1693
law 1697
subst 1695 245 275 1696 1698
= 1 1694
* 90 1
* 82 51
= 1701 1702
* 79 5
* 1704 1
* 79 40
= 1705 1706
all 1707
spec 67 85 180
spec 1708 5 1709
spec 1703 17 1710
subst 1700 1693 1661 1711 1698
subst 1670 1693 1682 1699 1712
subst 1670 1682 1671 1692 1713
subst 1670 1671 968 1681 1714
refl 1667
law 1716
subst 1669 1661 968 1715 1717
+ 1 1664
= 1665 1719
= 1663 1
* 1 89
* 5 949
= 1723 40
spec 1676 83 1677
refl 1722
law 1726
subst 1724 89 317 1725 1727
* 587 83
* 5 82
* 1730 1
* 5 1674
= 1731 1732
spec 67 1 180
spec 66 85 1734
spec 1733 83 1735
* 586 83
* 82 5
* 1738 85
= 1739 587
spec 1676 1 1677
refl 1737
law 1742
subst 1740 586 587 1741 1743
= 1 1739
* 1738 1
* 82 40
= 1746 1747
spec 1708 1 1709
spec 1748 83 1749
subst 1745 1737 1660 1750 1743
subst 1721 1737 1729 1744 1751
subst 1721 1729 1722 1736 1752
subst 1721 1722 966 1728 1753
refl 1662
law 1755
subst 1720 1660 966 1754 1756
subst 1666 1667 1600 1718 1757
* 82 293
+ 1663 1674
= 1759 1760
* 79 8
* 79 1
+ 1704 1763
= 1762 1764
all 1765
spec 55 85 180
spec 1766 251 1767
spec 1761 252 1768
subst 1659 1662 1600 1758 1769
= 988 1674
refl 112
law 1772
subst 1771 102 638 722 1773
subst 1656 1657 1600 1770 1774
refl 1653
law 1776
subst 1655 112 1600 1775 1777
+ 1 988
= 989 1779
= 987 1
* 82 483
* 79 485
= 1783 1
* 82 250
* 82 253
+ 1785 1786
* 79 253
* 79 282
+ 1788 1789
= 1790 1
+ 965 1786
+ 1017 1789
= 1793 1054
= 1789 1
* 5 84
* 17 128
= 1797 51
* 1 79
= 1763 1799
spec 47 82 180
spec 1800 83 1801
refl 1796
law 1803
subst 1798 84 783 1802 1804
* 1730 83
* 17 79
* 1807 1
* 17 1763
= 1808 1809
spec 1689 82 1690
spec 1810 83 1811
* 1738 83
* 79 17
* 1814 85
= 1815 587
spec 1800 5 1801
refl 1813
law 1818
subst 1816 1738 1730 1817 1819
= 1 1815
* 1814 1
* 79 51
= 1822 1823
* 76 5
* 1825 1
* 76 40
= 1826 1827
all 1828
spec 67 82 180
spec 1829 5 1830
spec 1824 83 1831
subst 1821 1813 1786 1832 1819
subst 1795 1813 1806 1820 1833
subst 1795 1806 1796 1812 1834
subst 1795 1796 971 1805 1835
refl 1792
law 1837
subst 1794 1786 971 1836 1838
+ 1 1789
= 1790 1840
= 1788 1
* 1 90
* 5 950
= 1844 40
spec 1800 17 1801
refl 1843
law 1847
subst 1845 90 296 1846 1848
* 1675 17
* 5 79
* 1851 1
* 5 1763
= 1852 1853
spec 66 82 1734
spec 1854 17 1855
* 1674 17
* 1704 83
= 1858 251
spec 1800 1 1801
refl 1857
law 1861
subst 1859 1674 1675 1860 1862
= 1 1858
spec 1829 1 1830
spec 1707 17 1865
subst 1864 1857 1785 1866 1862
subst 1842 1857 1850 1863 1867
subst 1842 1850 1843 1856 1868
subst 1842 1843 965 1849 1869
refl 1787
law 1871
subst 1841 1785 965 1870 1872
subst 1791 1792 1599 1839 1873
* 79 291
+ 1788 1763
= 1875 1876
* 76 8
+ 1825 607
= 1878 1879
all 1880
spec 55 82 180
spec 1881 250 1882
spec 1877 253 1883
subst 1784 1787 1599 1874 1884
= 987 1763
refl 111
law 1887
subst 1886 99 483 595 1888
subst 1781 1782 1599 1885 1889
refl 113
law 1891
subst 1780 111 1599 1890 1892
subst 1598 1653 1601 1778 1893
subst 1598 1601 1446 1652 1894
refl 1595
law 1896
subst 1597 113 1446 1895 1897
+ 1 989
= 990 1899
= 946 1
+ 541 283
spec 1543 283 1544
+ 541 80
+ 1021 77
= 1905 1485
* 75 1
* 1 75
= 1907 1908
spec 47 78 180
spec 1909 79 1910
refl 1904
law 1912
subst 1906 80 283 1911 1913
+ 1 77
= 946 1915
* 944 1
* 1 944
= 1917 1918
spec 47 75 180
spec 1919 76 1920
refl 81
law 1922
subst 1916 77 541 1921 1923
subst 1901 1904 1902 1914 1924
subst 1901 1902 999 1903 1925
refl 114
law 1927
subst 1900 81 999 1926 1928
subst 1443 1595 1447 1898 1929
subst 1443 1447 1003 1594 1930
refl 1440
law 1932
subst 1442 114 1003 1931 1933
+ 1 990
= 991 1935
= 986 1
+ 969 970
+ 967 1938
+ 964 1939
+ 994 1940
+ 1007 1009
+ 1005 1942
+ 971 1943
+ 1012 1944
= 1945 1
+ 970 407
+ 969 1947
+ 967 1948
+ 964 1949
+ 359 1950
+ 1009 1011
+ 1007 1952
+ 1005 1953
+ 971 1954
+ 1010 1955
= 1956 1
+ 359 1949
+ 964 1958
+ 1010 1954
+ 971 1960
= 1961 1033
= 1960 1
+ 359 1948
+ 967 1964
+ 1010 1953
+ 1005 1966
= 1967 1058
= 1966 1
+ 359 1947
+ 969 1970
+ 1010 1952
+ 1007 1972
= 1973 1107
+ 1010 1164
+ 1009 1238
= 1975 1976
spec 1247 970 1248
spec 1977 407 1978
refl 1971
law 1980
subst 1974 1970 995 1979 1981
+ 1010 1107
+ 1007 1238
= 1983 1984
spec 1247 969 1248
spec 1985 1947 1986
subst 1969 1971 996 1982 1987
refl 1965
law 1989
subst 1968 1964 996 1988 1990
+ 1010 1058
+ 1005 1238
= 1992 1993
spec 1247 967 1248
spec 1994 1948 1995
subst 1963 1965 997 1991 1996
refl 1959
law 1998
subst 1962 1958 997 1997 1999
+ 1010 1033
+ 971 1238
= 2001 2002
spec 1247 964 1248
spec 2003 1949 2004
subst 1957 1959 998 2000 2005
+ 407 1940
+ 359 2007
+ 1011 1944
+ 1010 2009
= 2010 1238
= 2009 1
+ 407 1939
+ 964 2013
+ 1011 1943
+ 971 2015
= 2016 1033
= 2015 1
+ 407 1938
+ 967 2019
+ 1011 1942
+ 1005 2021
= 2022 1058
= 2021 1
+ 407 970
+ 969 2025
+ 1011 1009
+ 1007 2027
= 2028 1107
+ 1 1011
= 1317 2030
spec 15 407 180
spec 2031 970 2032
refl 2026
law 2034
subst 2029 2025 1947 2033 2035
+ 1011 1107
+ 1007 1317
= 2037 2038
spec 1325 969 1326
spec 2039 970 2040
subst 2024 2026 1948 2036 2041
refl 2020
law 2043
subst 2023 2019 1948 2042 2044
+ 1011 1058
+ 1005 1317
= 2046 2047
spec 1325 967 1326
spec 2048 1938 2049
subst 2018 2020 1949 2045 2050
refl 2014
law 2052
subst 2017 2013 1949 2051 2053
+ 1011 1033
+ 971 1317
= 2055 2056
spec 1325 964 1326
spec 2057 1939 2058
subst 2012 2014 1950 2054 2059
refl 2008
law 2061
subst 2011 2007 1950 2060 2062
spec 1370 1940 1376
subst 1946 2008 1951 2063 2064
subst 1946 1951 998 2006 2065
+ 994 109
+ 1012 985
= 2068 1368
= 985 1
+ 964 967
+ 1938 2071
+ 971 1005
+ 1942 2073
= 2074 1
+ 967 970
+ 964 2076
+ 969 2077
+ 1005 1009
+ 971 2079
+ 1007 2080
= 2081 1
+ 969 2076
+ 964 2083
+ 1007 2079
+ 971 2085
= 2086 1033
+ 1007 1058
+ 1005 1107
= 2088 2089
spec 1115 967 1116
spec 2090 970 2091
refl 2084
law 2093
subst 2087 2083 1939 2092 2094
+ 1007 1033
+ 971 1107
= 2096 2097
spec 1115 964 1116
spec 2098 2076 2099
subst 2082 2084 1940 2095 2100
+ 970 2071
+ 969 2102
+ 1009 2073
+ 1007 2104
= 2105 1107
= 2104 1
+ 970 967
+ 964 2108
+ 1009 1005
+ 971 2110
= 2111 1033
+ 1 1009
= 1164 2113
spec 15 970 180
spec 2114 967 2115
refl 2109
law 2117
subst 2112 2108 2076 2116 2118
+ 1009 1033
+ 971 1164
= 2120 2121
spec 1172 964 1173
spec 2122 967 2123
subst 2107 2109 2077 2119 2124
refl 2103
law 2126
subst 2106 2102 2077 2125 2127
+ 1942 1
+ 1007 1164
= 2129 2130
spec 1404 970 1405
spec 2131 2071 2132
subst 2075 2103 2078 2128 2133
subst 2075 2078 1940 2101 2134
+ 1938 108
+ 1942 984
= 2137 2129
= 984 1
+ 282 783
* 2140 1
+ 783 254
* 2142 5
= 2143 1
* 282 1
* 783 1
+ 2145 2146
* 783 5
* 254 5
+ 2148 2149
= 2150 1
+ 964 2146
+ 971 2149
= 2153 1033
= 2149 1
* 83 1675
* 85 1851
= 2157 1
* 251 82
* 275 1
* 5 586
= 2160 2161
spec 66 83 1734
spec 2162 82 2163
* 101 82
* 245 79
= 2166 1799
refl 2165
law 2168
subst 2167 101 251 711 2169
= 1 2166
* 245 1
* 85 40
= 2172 2173
all 1748
spec 67 83 180
spec 2175 1 2176
spec 2174 82 2177
subst 2171 2165 2156 2178 2169
subst 2158 2165 2159 2170 2179
subst 2158 2159 967 2164 2180
* 83 1674
* 85 1704
= 2183 586
refl 2182
law 2185
subst 2184 1674 1675 1860 2186
* 254 1
* 85 1763
= 2188 2189
spec 2175 82 2176
spec 2190 1 2191
subst 2155 2182 2156 2187 2192
subst 2155 2156 967 2181 2193
refl 2152
law 2195
subst 2154 2146 967 2194 2196
+ 1 2149
= 2150 2198
= 2148 1
* 17 587
* 83 1730
= 2202 1
* 250 85
* 253 1
* 5 101
= 2205 2206
spec 66 17 1734
spec 2207 85 2208
* 51 85
* 98 82
= 2211 1675
refl 2210
law 2213
subst 2212 51 250 580 2214
= 1 2211
all 2174
spec 67 17 180
spec 2217 1 2218
spec 1688 85 2219
subst 2216 2210 2201 2220 2214
subst 2203 2210 2204 2215 2221
subst 2203 2204 964 2209 2222
* 17 586
* 83 1738
= 2225 101
refl 2224
law 2227
subst 2226 586 587 1741 2228
= 2146 2182
spec 2217 85 2218
spec 2230 1 2231
subst 2200 2224 2201 2229 2232
subst 2200 2201 964 2223 2233
refl 2147
law 2235
subst 2199 2145 964 2234 2236
subst 2151 2152 2071 2197 2237
* 2142 1
+ 2146 2188
= 2239 2240
+ 254 5
* 2242 1
+ 2188 40
= 2243 2244
all 2245
spec 61 282 180
spec 2246 783 2247
spec 2241 1 2248
subst 2144 2147 2071 2238 2249
= 984 45
= 947 1
+ 783 282
+ 254 1
+ 1 254
= 2254 2255
spec 15 783 180
spec 2256 282 2257
+ 783 86
+ 254 84
= 2260 2254
refl 2259
law 2262
subst 2261 86 282 1678 2263
+ 1 84
= 947 2265
refl 87
law 2267
subst 2266 84 783 1802 2268
subst 2252 2259 2253 2264 2269
subst 2252 2253 2140 2258 2270
refl 108
law 2272
subst 2251 87 2140 2271 2273
subst 2139 2141 2071 2250 2274
refl 2136
law 2276
subst 2138 108 2071 2275 2277
+ 1 984
= 985 2279
= 983 1
+ 296 317
* 2282 5
+ 1006 1008
* 2284 17
= 2285 1
* 296 5
* 317 5
+ 2287 2288
* 1006 17
* 1008 17
+ 2290 2291
= 2292 1
+ 969 2288
+ 1007 2291
= 2295 1107
= 2291 1
* 83 275
* 85 296
= 2299 1
* 253 85
= 2145 2224
spec 1689 83 1690
spec 2302 85 2303
* 98 85
* 86 82
= 2306 1675
refl 2305
law 2308
subst 2307 98 253 590 2309
= 1 2306
* 86 1
* 85 51
= 2312 2313
spec 2175 5 2176
spec 2314 85 2315
subst 2311 2305 2298 2316 2309
subst 2300 2305 2301 2310 2317
subst 2300 2301 970 2304 2318
* 83 245
* 85 90
= 2321 586
refl 2320
law 2323
subst 2322 245 275 1696 2324
* 1008 1
* 85 1674
= 2326 2327
spec 2175 85 2176
spec 2328 5 2329
subst 2297 2320 2298 2325 2330
subst 2297 2298 970 2319 2331
refl 2294
law 2333
subst 2296 2288 970 2332 2334
+ 1 2291
= 2292 2336
= 2290 1
* 17 1730
* 83 1807
= 2340 1
* 252 82
* 276 1
* 17 101
= 2343 2344
spec 1689 17 1690
spec 2345 82 2346
* 50 82
* 244 79
= 2349 1799
refl 2348
law 2351
subst 2350 50 252 717 2352
= 1 2349
* 244 1
* 83 51
= 2355 2356
spec 2217 5 2218
spec 2357 82 2358
subst 2354 2348 2339 2359 2352
subst 2341 2348 2342 2353 2360
subst 2341 2342 969 2347 2361
* 17 1738
* 83 1814
= 2364 101
refl 2363
law 2366
subst 2365 1738 1730 1817 2367
* 1006 1
* 83 1763
= 2369 2370
spec 2217 82 2218
spec 2371 5 2372
subst 2338 2363 2339 2368 2373
subst 2338 2339 969 2362 2374
refl 2289
law 2376
subst 2337 2287 969 2375 2377
subst 2293 2294 1938 2335 2378
* 2284 1
+ 2369 2326
= 2380 2381
+ 255 5
* 2383 1
* 255 1
+ 2385 40
= 2384 2386
all 2387
spec 61 296 180
spec 2388 317 2389
spec 2382 5 2390
subst 2286 2289 1938 2379 2391
= 983 250
= 951 1
+ 317 296
+ 1008 1
+ 1 1008
= 2396 2397
spec 15 317 180
spec 2398 296 2399
+ 317 90
+ 1008 950
= 2402 2396
refl 2401
law 2404
subst 2403 90 296 1846 2405
+ 1 950
= 951 2407
refl 91
law 2409
subst 2408 89 317 1725 2410
subst 2394 2401 2395 2406 2411
subst 2394 2395 2282 2400 2412
refl 107
law 2414
subst 2393 91 2282 2413 2415
subst 2281 2283 1938 2392 2416
refl 109
law 2418
subst 2280 107 1938 2417 2419
subst 2070 2136 2072 2278 2420
subst 2070 2072 1940 2135 2421
refl 2067
law 2423
subst 2069 109 1940 2422 2424
+ 1 985
= 986 2426
= 957 1
+ 407 359
spec 2031 359 2032
+ 407 96
+ 1011 956
= 2432 1317
spec 1919 79 1920
refl 2431
law 2435
subst 2433 96 359 2434 2436
+ 1 956
= 957 2438
spec 1909 76 1910
refl 97
law 2441
subst 2439 95 407 2440 2442
subst 2428 2431 2429 2437 2443
subst 2428 2429 994 2430 2444
refl 110
law 2446
subst 2427 97 994 2445 2447
subst 1937 2067 1941 2425 2448
subst 1937 1941 998 2066 2449
refl 115
law 2451
subst 1936 110 998 2450 2452
subst 993 1440 1004 1934 2453
subst 993 1004 982 1439 2454
subst 992 115 982 2455 2452
+ 1003 998
+ 1026 1016
= 2458 1
+ 964 980
+ 965 2460
+ 1017 1033
+ 971 1054
= 2462 2463
+ 1643 1
+ 5 2465
= 1646 2466
all 2467
spec 34 965 180
spec 2468 964 2469
spec 2464 980 2470
+ 1002 998
+ 965 2472
+ 1025 1016
+ 1017 2474
= 2475 1054
= 2474 1
+ 964 979
+ 966 2478
+ 1018 1033
+ 971 1056
= 2480 2481
* 17 256
+ 2483 8
+ 2483 1
+ 5 2485
= 2484 2486
all 2487
spec 34 966 180
spec 2488 964 2489
spec 2482 979 2490
+ 1001 998
+ 966 2492
+ 1024 1016
+ 1018 2494
= 2495 1056
= 2494 1
+ 967 977
+ 964 2498
+ 968 2499
+ 1005 1044
+ 971 2501
+ 1019 2502
= 2503 1
+ 968 2498
+ 964 2505
+ 1019 2501
+ 971 2507
= 2508 1033
+ 1019 1058
+ 1005 1105
= 2510 2511
* 83 254
+ 2513 8
+ 2513 1
+ 5 2515
= 2514 2516
all 2517
spec 34 968 180
spec 2518 967 2519
spec 2512 977 2520
refl 2506
law 2522
subst 2509 2505 979 2521 2523
+ 1019 1033
+ 971 1105
= 2525 2526
spec 2518 964 2519
spec 2527 2498 2528
subst 2504 2506 2478 2524 2529
+ 1000 998
+ 968 2531
+ 1023 1016
+ 1019 2533
= 2534 1105
= 2533 1
+ 970 974
+ 969 2537
+ 967 2538
+ 964 2539
+ 971 2540
+ 1009 1041
+ 1007 2542
+ 1005 2543
+ 971 2544
+ 1020 2545
= 2546 1
+ 971 2539
+ 964 2548
+ 1020 2544
+ 971 2550
= 2551 1033
= 2550 1
+ 971 2538
+ 967 2554
+ 1020 2543
+ 1005 2556
= 2557 1058
= 2556 1
+ 971 2537
+ 969 2560
+ 1020 2542
+ 1007 2562
= 2563 1107
+ 1020 1164
+ 1009 1235
= 2565 2566
spec 1632 970 1633
spec 2567 974 2568
refl 2561
law 2570
subst 2564 2560 976 2569 2571
+ 1020 1107
+ 1007 1235
= 2573 2574
spec 1632 969 1633
spec 2575 2537 2576
subst 2559 2561 977 2572 2577
refl 2555
law 2579
subst 2558 2554 977 2578 2580
+ 1020 1058
+ 1005 1235
= 2582 2583
spec 1632 967 1633
spec 2584 2538 2585
subst 2553 2555 2498 2581 2586
refl 2549
law 2588
subst 2552 2548 2498 2587 2589
+ 1020 1033
+ 971 1235
= 2591 2592
spec 1632 964 1633
spec 2593 2539 2594
subst 2547 2549 2499 2590 2595
+ 999 998
+ 971 2597
+ 1022 1016
+ 1020 2599
= 2600 1235
= 2599 1
+ 970 973
+ 969 2603
+ 967 2604
+ 964 2605
+ 283 2606
+ 1009 1040
+ 1007 2608
+ 1005 2609
+ 971 2610
+ 541 2611
= 2612 1
+ 283 2605
+ 964 2614
+ 541 2610
+ 971 2616
= 2617 1033
= 2616 1
+ 283 2604
+ 967 2620
+ 541 2609
+ 1005 2622
= 2623 1058
= 2622 1
+ 283 2603
+ 969 2626
+ 541 2608
+ 1007 2628
= 2629 1107
+ 541 1164
+ 1009 543
= 2631 2632
spec 1488 970 1489
spec 2633 973 2634
refl 2627
law 2636
subst 2630 2626 2537 2635 2637
+ 541 1107
+ 1007 543
= 2639 2640
spec 1488 969 1489
spec 2641 2603 2642
subst 2625 2627 2538 2638 2643
refl 2621
law 2645
subst 2624 2620 2538 2644 2646
+ 541 1058
+ 1005 543
= 2648 2649
spec 1488 967 1489
spec 2650 2604 2651
subst 2619 2621 2539 2647 2652
refl 2615
law 2654
subst 2618 2614 2539 2653 2655
+ 541 1033
+ 971 543
= 2657 2658
spec 1488 964 1489
spec 2659 2605 2660
subst 2613 2615 2540 2656 2661
+ 541 998
+ 283 2663
+ 1021 1016
+ 541 2665
= 2666 543
= 2665 1
+ 541 997
+ 964 2669
+ 1021 1015
+ 971 2671
= 2672 1033
= 2671 1
+ 541 996
+ 967 2675
+ 1021 1014
+ 1005 2677
= 2678 1058
= 2677 1
+ 541 995
+ 969 2681
+ 1021 1013
+ 1007 2683
= 2684 1107
= 2683 1
+ 541 994
+ 970 2687
+ 1021 1012
+ 1009 2689
= 2690 1164
= 2689 1
+ 541 407
+ 359 2693
+ 1021 1011
+ 1010 2695
= 2696 1238
spec 1543 407 1544
refl 2694
law 2699
subst 2697 2693 972 2698 2700
+ 1021 1238
+ 1010 1485
= 2702 2703
spec 1557 359 1558
spec 2704 407 2705
subst 2692 2694 973 2701 2706
refl 2688
law 2708
subst 2691 2687 973 2707 2709
+ 1021 1164
+ 1009 1485
= 2711 2712
spec 1557 970 1558
spec 2713 994 2714
subst 2686 2688 2603 2710 2715
refl 2682
law 2717
subst 2685 2681 2603 2716 2718
+ 1021 1107
+ 1007 1485
= 2720 2721
spec 1557 969 1558
spec 2722 995 2723
subst 2680 2682 2604 2719 2724
refl 2676
law 2726
subst 2679 2675 2604 2725 2727
+ 1021 1058
+ 1005 1485
= 2729 2730
spec 1557 967 1558
spec 2731 996 2732
subst 2674 2676 2605 2728 2733
refl 2670
law 2735
subst 2673 2669 2605 2734 2736
+ 1021 1033
+ 971 1485
= 2738 2739
spec 1557 964 1558
spec 2740 997 2741
subst 2668 2670 2606 2737 2742
refl 2664
law 2744
subst 2667 2663 2606 2743 2745
spec 1585 998 1591
subst 2602 2664 2607 2746 2747
subst 2602 2607 2540 2662 2748
refl 2598
law 2750
subst 2601 2597 2540 2749 2751
+ 1023 1
+ 1020 1583
= 2753 2754
+ 1627 5
+ 2756 1
= 2757 1628
all 2758
spec 23 971 180
spec 2759 999 2760
spec 2755 998 2761
subst 2536 2598 2541 2752 2762
subst 2536 2541 2499 2596 2763
refl 2532
law 2765
subst 2535 2531 2499 2764 2766
+ 1024 1
+ 1019 2753
= 2768 2769
+ 2513 5
+ 2771 1
= 2772 2514
all 2773
spec 23 968 180
spec 2774 1000 2775
spec 2770 998 2776
subst 2497 2532 2500 2767 2777
subst 2497 2500 2478 2530 2778
refl 2493
law 2780
subst 2496 2492 2478 2779 2781
+ 1025 1
+ 1018 2768
= 2783 2784
+ 2483 5
+ 2786 1
= 2787 2484
all 2788
spec 23 966 180
spec 2789 1001 2790
spec 2785 998 2791
subst 2477 2493 2479 2782 2792
subst 2477 2479 2460 2491 2793
refl 2473
law 2795
subst 2476 2472 2460 2794 2796
+ 1026 1
+ 1017 2783
= 2798 2799
spec 1648 1002 1649
spec 2800 998 2801
subst 2459 2473 2461 2797 2802
subst 2459 2461 982 2471 2803
+ 1003 105
+ 1026 961
= 2806 2798
= 961 1
+ 994 104
+ 1012 960
= 2810 1368
= 960 1
+ 964 970
+ 967 969
+ 2813 2814
+ 971 1009
+ 1005 1007
+ 2816 2817
= 2818 1
+ 970 2814
+ 964 2820
+ 1009 2817
+ 971 2822
= 2823 1033
= 2822 1
+ 970 969
+ 967 2826
+ 1009 1007
+ 1005 2828
= 2829 1058
spec 2114 969 2115
refl 2827
law 2832
subst 2830 2826 1938 2831 2833
+ 1009 1058
+ 1005 1164
= 2835 2836
spec 1172 967 1173
spec 2837 969 2838
subst 2825 2827 1939 2834 2839
refl 2821
law 2841
subst 2824 2820 1939 2840 2842
+ 2816 1
= 2844 2121
spec 1435 970 1436
spec 2845 2814 2846
subst 2819 2821 1940 2843 2847
+ 2813 103
+ 2816 959
= 2850 2844
= 959 1
* 82 638
* 79 640
= 2854 1
* 82 251
* 82 252
+ 2856 2857
* 79 275
* 79 276
+ 2859 2860
= 2861 1
+ 967 2857
+ 1005 2860
= 2864 1058
= 2860 1
* 5 90
* 17 950
= 2868 51
refl 2867
law 2870
subst 2869 90 296 1846 2871
* 1730 17
spec 1810 17 1811
* 1738 17
* 1814 83
= 2876 251
refl 2875
law 2878
subst 2877 1738 1730 1817 2879
= 1 2876
spec 1824 17 1831
subst 2881 2875 2857 2882 2879
subst 2866 2875 2873 2880 2883
subst 2866 2873 2867 2874 2884
subst 2866 2867 969 2872 2885
refl 2863
law 2887
subst 2865 2857 969 2886 2888
+ 1 2860
= 2861 2890
= 2859 1
* 1 84
* 5 128
= 2894 40
refl 2893
law 2896
subst 2895 84 783 1802 2897
* 1675 83
spec 1854 83 1855
* 1674 83
* 1704 85
= 2902 587
refl 2901
law 2904
subst 2903 1674 1675 1860 2905
= 1 2902
spec 1707 83 1865
subst 2907 2901 2856 2908 2905
subst 2892 2901 2899 2906 2909
subst 2892 2899 2893 2900 2910
subst 2892 2893 967 2898 2911
refl 2858
law 2913
subst 2891 2856 967 2912 2914
subst 2862 2863 2814 2889 2915
* 79 293
+ 2859 1763
= 2917 2918
spec 1881 251 1882
spec 2919 252 2920
subst 2855 2858 2814 2916 2921
= 959 1763
refl 103
law 2924
subst 2923 102 638 722 2925
subst 2852 2853 2814 2922 2926
refl 2849
law 2928
subst 2851 103 2814 2927 2929
+ 1 959
= 960 2931
= 958 1
* 85 483
* 82 485
= 2935 1
* 85 250
* 85 253
+ 2937 2938
* 82 282
+ 1786 2940
= 2941 1
+ 964 2938
+ 971 2940
= 2944 1033
= 2940 1
* 5 89
* 17 949
= 2948 51
refl 2947
law 2950
subst 2949 89 317 1725 2951
* 275 83
spec 1685 83 1691
* 245 83
* 90 85
= 2956 587
refl 2955
law 2958
subst 2957 245 275 1696 2959
= 1 2956
spec 1703 83 1710
subst 2961 2955 2938 2962 2959
subst 2946 2955 2953 2960 2963
subst 2946 2953 2947 2954 2964
subst 2946 2947 970 2952 2965
refl 2943
law 2967
subst 2945 2938 970 2966 2968
+ 1 2940
= 2941 2970
= 1786 1
* 1 86
= 1796 40
refl 2973
law 2975
subst 2974 86 282 1678 2976
* 587 17
spec 1733 17 1735
* 586 17
= 1813 251
refl 2980
law 2982
subst 2981 586 587 1741 2983
= 1 1813
spec 1748 17 1749
subst 2985 2980 2937 2986 2983
subst 2972 2980 2978 2984 2987
subst 2972 2978 2973 2979 2988
subst 2972 2973 964 2977 2989
refl 2939
law 2991
subst 2971 2937 964 2990 2992
subst 2942 2943 2813 2969 2993
* 82 291
+ 1786 1674
= 2995 2996
spec 1766 250 1767
spec 2997 253 2998
subst 2936 2939 2813 2994 2999
= 958 1674
refl 100
law 3002
subst 3001 99 483 595 3003
subst 2933 2934 2813 3000 3004
refl 104
law 3006
subst 2932 100 2813 3005 3007
subst 2812 2849 2815 2930 3008
subst 2812 2815 1940 2848 3009
refl 2809
law 3011
subst 2811 104 1940 3010 3012
+ 1 960
= 961 3014
refl 105
law 3016
subst 3015 97 994 2445 3017
subst 2808 2809 1941 3013 3018
subst 2808 1941 998 2066 3019
refl 2805
law 3021
subst 2807 105 998 3020 3022
+ 1 961
= 962 3024
= 954 1
+ 999 93
+ 1022 953
= 3028 1583
= 953 1
+ 965 966
+ 1444 3031
+ 1017 1018
+ 1448 3033
= 3034 1
+ 966 971
+ 965 3036
+ 968 3037
+ 1018 1020
+ 1017 3039
+ 1019 3040
= 3041 1
+ 968 3036
+ 965 3043
+ 1019 3039
+ 1017 3045
= 3046 1054
+ 1019 1056
+ 1018 1105
= 3048 3049
spec 2518 966 2519
spec 3050 971 3051
refl 3044
law 3053
subst 3047 3043 1445 3052 3054
+ 1019 1054
+ 1017 1105
= 3056 3057
spec 2518 965 2519
spec 3058 3036 3059
subst 3042 3044 1446 3055 3060
+ 971 3031
+ 968 3062
+ 1020 3033
+ 1019 3064
= 3065 1105
= 3064 1
+ 971 966
+ 965 3068
+ 1020 1018
+ 1017 3070
= 3071 1054
spec 1618 966 1619
refl 3069
law 3074
subst 3072 3068 3036 3073 3075
+ 1020 1054
= 3077 1641
spec 1632 965 1633
spec 3078 966 3079
subst 3067 3069 3037 3076 3080
refl 3063
law 3082
subst 3066 3062 3037 3081 3083
+ 1448 1
+ 1019 1235
= 3085 3086
spec 2774 971 2775
spec 3087 3031 3088
subst 3035 3063 3038 3084 3089
subst 3035 3038 1446 3061 3090
+ 1444 92
+ 1448 952
= 3093 3085
= 952 1
* 2282 1
* 2284 5
= 3097 1
* 317 1
+ 1683 3099
* 1006 5
* 1008 5
+ 3101 3102
= 3103 1
+ 965 3099
+ 1017 3102
= 3106 1054
= 3102 1
* 83 587
* 85 1730
= 3110 1
* 251 85
spec 2162 85 2163
* 101 85
* 245 82
= 3115 1675
refl 3114
law 3117
subst 3116 101 251 711 3118
= 1 3115
spec 2174 85 2177
subst 3120 3114 3109 3121 3118
subst 3111 3114 3112 3119 3122
subst 3111 3112 966 3113 3123
* 83 586
* 85 1738
= 3126 586
refl 3125
law 3128
subst 3127 586 587 1741 3129
spec 2328 1 2329
subst 3108 3125 3109 3130 3131
subst 3108 3109 966 3124 3132
refl 3105
law 3134
subst 3107 3099 966 3133 3135
+ 1 3102
= 3103 3137
= 3101 1
* 17 1675
* 83 1851
= 3141 1
* 250 82
spec 2207 82 2208
* 51 82
* 98 79
= 3146 1799
refl 3145
law 3148
subst 3147 51 250 580 3149
= 1 3146
spec 1688 82 2219
subst 3151 3145 3140 3152 3149
subst 3142 3145 3143 3150 3153
subst 3142 3143 965 3144 3154
* 83 1704
= 3156 101
refl 1684
law 3158
subst 3157 1674 1675 1860 3159
spec 2371 1 2372
subst 3139 1684 3140 3160 3161
subst 3139 3140 965 3155 3162
refl 3100
law 3164
subst 3138 1683 965 3163 3165
subst 3104 3105 3031 3136 3166
spec 2382 1 2390
subst 3098 3100 3031 3167 3168
= 952 45
refl 92
law 3171
subst 3170 91 2282 2413 3172
subst 3095 3096 3031 3169 3173
refl 3092
law 3175
subst 3094 92 3031 3174 3176
+ 1 952
= 953 3178
= 948 1
* 2140 5
* 2142 17
= 3182 1
* 282 5
+ 3184 2148
* 783 17
* 254 17
+ 3186 3187
= 3188 1
+ 968 2148
+ 1019 3187
= 3191 1105
= 3187 1
* 85 1807
= 3194 1
* 253 82
spec 2302 82 2303
* 86 79
= 3198 1799
refl 2211
law 3200
subst 3199 98 253 590 3201
= 1 3198
spec 2314 82 2315
subst 3203 2211 2202 3204 3201
subst 3195 2211 3196 3202 3205
subst 3195 3196 971 3197 3206
* 85 1814
= 3208 586
refl 2225
law 3210
subst 3209 1738 1730 1817 3211
spec 2190 5 2191
subst 3193 2225 2202 3212 3213
subst 3193 2202 971 3207 3214
refl 3190
law 3216
subst 3192 2148 971 3215 3217
+ 1 3187
= 3188 3219
= 3186 1
* 17 275
* 83 296
= 3223 1
* 252 85
spec 2345 85 2346
* 50 85
* 244 82
= 3228 1675
refl 3227
law 3230
subst 3229 50 252 717 3231
= 1 3228
spec 2357 85 2358
subst 3233 3227 3222 3234 3231
subst 3224 3227 3225 3232 3235
subst 3224 3225 968 3226 3236
* 17 245
* 83 90
= 3239 101
refl 3238
law 3241
subst 3240 245 275 1696 3242
spec 2230 5 2231
subst 3221 3238 3222 3243 3244
subst 3221 3222 968 3237 3245
refl 3185
law 3247
subst 3220 3184 968 3246 3248
subst 3189 3190 1444 3218 3249
spec 2241 5 2248
subst 3183 3185 1444 3250 3251
= 948 250
refl 88
law 3254
subst 3253 87 2140 2271 3255
subst 3180 3181 1444 3252 3256
refl 93
law 3258
subst 3179 88 1444 3257 3259
subst 3030 3092 3032 3177 3260
subst 3030 3032 1446 3091 3261
refl 3027
law 3263
subst 3029 93 1446 3262 3264
+ 1 953
= 954 3266
refl 94
law 3268
subst 3267 81 999 1926 3269
subst 3026 3027 1447 3265 3270
subst 3026 1447 1003 1594 3271
refl 106
law 3273
subst 3025 94 1003 3272 3274
subst 963 2805 2457 3023 3275
subst 963 2457 982 2804 3276
subst 963 982 115 2456 3277
gen 3278
gen 3279
gen 3280
gen 3281
gen 3282
gen 3283
gen 3284
gen 3285
gen 3286
gen 3287
mp 126 943 3288
intro 3289
refl 73
law 3291
mp 74 3290 3292
intro 3293
= 70 1
= 1 71
spec 3 69 180
refl 71
law 3298
subst 3296 71 69 3297 3299
add0 69
law 3301
subst 3295 69 71 3300 3302
mp 72 3294 3303
intro 3304
s 1
* 50 3306
* 5 3306
* 17 3308
= 3307 3309
imp 65 3310
all 3311
* 40 0
* 1 0
* 5 3314
= 3313 3315
ind 65
* 50 0
= 3318 1
= 0 1
* 5 0
* 17 0
= 3322 51
= 1 3321
mul0 1
law 3325
refl 3314
law 3327
subst 3324 3314 0 3326 3328
refl 3321
law 3330
subst 3323 0 3314 3329 3331
= 1 3322
mul0 5
law 3334
subst 3333 3321 0 3335 3331
subst 3320 3321 3315 3332 3336
mul0 40
law 3338
subst 3319 0 3315 3337 3339
mp 3316 3317 3340
* 244 6
= 3342 1
+ 63 50
* 244 5
+ 3345 244
= 3346 1
+ 64 50
* 83 50
+ 3349 244
= 3350 1
+ 40 5
* 17 3352
+ 50 17
* 83 3354
= 3355 101
* 17 6
= 1 3357
mulS 5 1
law 3359
refl 3308
law 3361
subst 3358 3308 3352 3360 3362
refl 3353
law 3364
subst 3356 3352 3308 3363 3365
= 1 3355
+ 50 1
* 83 3368
+ 3349 101
= 3369 3370
* 85 8
+ 245 586
= 3372 3373
all 3374
spec 55 17 180
spec 3375 40 3376
spec 3371 5 3377
subst 3367 3353 3348 3378 3365
subst 3351 3353 3309 3366 3379
+ 1 244
= 3346 3381
refl 3344
law 3383
subst 3382 63 64 180 3384
subst 3347 3348 3309 3380 3385
mulS 50 1
law 3387
subst 3343 3344 3309 3386 3388
intro 3389
gen 3390
mp 3312 3341 3391
gen 3392
gen 3393
mp 68 3305 3394
intro 3395
+ 83 17
* 3397 5
= 3398 1
* 1 18
* 5 3397
= 3401 1
+ 250 45
+ 253 252
= 3404 1
+ 51 45
+ 98 252
+ 98 1
= 3407 3408
spec 47 1 180
spec 46 5 3410
refl 3406
law 3412
subst 3409 45 40 3411 3413
+ 1 252
= 3404 3415
spec 46 17 3410
refl 3403
law 3418
subst 3416 250 51 3417 3419
subst 3405 3406 58 3414 3420
+ 83 1
* 5 3422
+ 253 40
= 3423 3424
spec 55 1 180
spec 54 17 3426
spec 3425 5 3427
subst 3402 3403 58 3421 3428
* 3397 1
* 1 3397
= 3430 3431
spec 47 18 180
spec 3432 1 3433
subst 3399 3400 58 3429 3434
gen 3435
gen 3436
gen 3437
mp 62 3396 3438
intro 3439
+ 5 3306
* 17 3441
* 17 3306
+ 50 3443
= 3442 3444
imp 53 3445
all 3446
+ 1 0
* 5 3448
+ 40 3321
= 3449 3450
ind 53
+ 5 0
* 17 3453
= 3454 1
= 50 1
+ 40 0
+ 50 0
= 3458 3368
refl 3457
law 3460
subst 3459 0 3321 3336 3461
= 1 3458
add0 40
law 3464
subst 3463 3457 40 3465 3461
subst 3456 3457 3450 3462 3466
= 3454 51
add0 1
law 3469
refl 3449
law 3471
subst 3468 3448 1 3470 3472
subst 3455 40 3450 3467 3473
mp 3451 3452 3474
+ 17 6
* 83 3476
= 3477 1
* 17 9
s 18
* 83 3480
= 3481 1
+ 49 17
* 83 18
+ 3484 83
= 3485 1
+ 52 17
+ 244 98
+ 3488 83
= 3489 1
+ 51 17
+ 50 3491
+ 98 83
+ 244 3493
+ 244 1
= 3494 3495
* 83 6
= 1 3497
mulS 17 1
law 3499
refl 3443
law 3501
subst 3498 3443 3491 3500 3502
refl 3492
law 3504
subst 3496 3491 3443 3503 3505
+ 3488 1
+ 244 3408
= 3507 3508
+ 89 5
+ 3510 1
+ 89 8
= 3511 3512
all 3513
spec 23 50 180
spec 3514 51 3515
spec 3509 17 3516
subst 3490 3492 3444 3506 3517
+ 1 83
= 3485 3519
refl 3483
law 3521
subst 3520 49 52 180 3522
subst 3486 3487 3444 3518 3523
mulS 17 8
law 3525
subst 3482 3483 3444 3524 3526
= 3477 101
addS 5 1
law 3529
refl 3442
law 3531
subst 3528 3441 9 3530 3532
subst 3478 3479 3444 3527 3533
intro 3534
gen 3535
mp 3447 3475 3536
gen 3537
gen 3538
mp 56 3440 3539
intro 3540
* 3306 5
= 3308 3542
imp 46 3543
all 3544
= 3314 36
ind 46
= 3321 1
* 0 5
= 1 3549
spec 37 1 180
refl 36
law 3552
subst 3550 36 0 3551 3553
subst 3548 0 36 3554 3326
mp 3546 3547 3555
= 3357 1
= 3354 1
+ 45 5
* 6 17
= 1 3560
spec 43 1 180
spec 42 5 3562
refl 3542
law 3564
subst 3561 3542 3559 3563 3565
= 3354 210
refl 3352
law 3568
subst 3567 40 45 180 3569
subst 3558 3559 3542 3566 3570
subst 3557 3352 3542 3571 3360
intro 3572
gen 3573
mp 3545 3556 3574
gen 3575
mp 48 3541 3576
intro 3577
* 6 3306
+ 3308 3306
= 3579 3580
imp 42 3581
all 3582
* 3306 0
+ 3314 0
= 3584 3585
ind 42
* 6 0
= 3588 1
+ 3321 0
= 1 3590
add0 3314
law 3592
refl 3585
law 3594
subst 3591 3585 3314 3593 3595
subst 3320 3314 3585 3596 3329
mul0 3306
law 3598
subst 3589 0 3585 3597 3599
mp 3586 3587 3600
s 17
* 3602 6
= 3603 1
+ 39 6
* 3602 5
+ 3606 3602
= 3607 1
+ 41 6
+ 50 5
+ 3610 3602
= 3611 1
+ 41 5
s 3613
+ 3610 17
s 3615
= 3616 1
+ 3352 1
s 3618
+ 3354 5
s 3620
= 3621 1
+ 3352 3306
+ 3354 6
+ 1 6
= 3624 3625
refl 3623
law 3627
subst 3626 3352 3308 3363 3628
= 1 3624
addS 3352 1
law 3631
subst 3630 3623 3619 3632 3628
subst 3622 3623 3580 3629 3633
= 3616 3306
+ 3610 1
+ 3368 5
= 3636 3637
+ 244 5
+ 3639 1
+ 3495 5
= 3640 3641
all 3642
spec 29 40 180
spec 3643 1 3644
spec 3638 5 3645
refl 3614
law 3647
subst 3635 3613 3618 3646 3648
subst 3617 3619 3580 3634 3649
addS 41 5
law 3651
subst 3612 3614 3580 3650 3652
+ 1 3602
= 3607 3654
refl 3605
law 3656
subst 3655 39 41 180 3657
subst 3608 3609 3580 3653 3658
mulS 6 1
law 3660
subst 3604 3605 3580 3659 3661
intro 3662
gen 3663
mp 3583 3601 3664
gen 3665
mp 44 3578 3666
intro 3667
* 0 3306
= 3669 0
imp 37 3670
all 3671
* 0 0
= 3673 0
ind 37
mul0 0
law 3676
mp 3674 3675 3677
* 0 6
= 3679 1
+ 36 0
+ 3549 0
= 3682 1
add0 36
law 3684
subst 3683 36 0 180 3685
mulS 0 1
law 3687
subst 3680 3681 0 3686 3688
intro 3689
gen 3690
mp 3672 3678 3691
mp 38 3668 3692
intro 3693
+ 83 18
= 3695 1
+ 3397 5
= 3697 1
+ 5 17
+ 3699 1
+ 17 83
+ 3701 1
+ 17 3422
= 3702 3703
+ 83 5
+ 3705 1
+ 83 8
= 3706 3707
all 3708
spec 23 5 180
spec 3709 17 3710
spec 3704 1 3711
= 3697 13
= 3422 3519
spec 15 17 180
spec 3714 5 3715
refl 19
law 3717
subst 3713 18 3699 3716 3718
subst 3698 3700 31 3712 3719
= 1 3697
+ 3397 1
+ 83 25
= 3722 3723
+ 85 5
+ 3725 1
+ 85 8
= 3726 3727
all 3728
spec 23 17 180
spec 3729 5 3730
spec 3724 1 3731
subst 3721 19 20 3732 3718
subst 3696 19 31 3720 3733
gen 3734
gen 3735
gen 3736
mp 35 3694 3737
intro 3738
+ 17 13
+ 3705 17
= 1 3741
spec 3729 1 3730
spec 3708 5 3743
refl 26
law 3745
subst 3742 26 3740 3744 3746
= 3695 3422
refl 20
law 3749
subst 3748 8 13 213 3750
subst 3696 3740 26 3747 3751
subst 3698 20 26 3752 3732
gen 3753
gen 3754
gen 3755
mp 30 3739 3756
intro 3757
+ 18 3306
+ 17 3441
= 3759 3760
imp 21 3761
all 3762
+ 8 0
+ 5 3448
= 3764 3765
ind 21
+ 18 0
= 3768 1
= 18 25
= 1 3453
refl 3448
law 3772
subst 3771 3448 1 3470 3773
subst 3770 1 3448 3774 226
add0 8
law 3776
subst 3769 8 3765 3775 3777
mp 3766 3767 3778
+ 3397 6
= 3780 1
s 19
s 3697
= 3783 1
s 20
s 3695
= 3786 1
+ 17 9
+ 83 3480
= 3789 3422
= 1 3476
refl 3441
law 3792
subst 3791 3441 9 3530 3793
refl 3788
law 3795
subst 3790 9 3441 3794 3796
= 1 3789
addS 17 8
law 3799
subst 3798 3788 3785 3800 3796
subst 3787 3788 3760 3797 3801
= 3783 3306
refl 3782
law 3804
subst 3803 19 20 180 3805
subst 3784 3785 3760 3802 3806
addS 18 1
law 3808
subst 3781 3782 3760 3807 3809
intro 3810
gen 3811
mp 3763 3779 3812
gen 3813
gen 3814
mp 24 3758 3815
intro 3816
+ 3306 5
= 3441 3818
imp 14 3819
all 3820
= 3448 2
ind 14
= 3453 1
+ 0 5
= 1 3825
spec 3 1 180
refl 2
law 3828
subst 3826 2 1 3827 3829
subst 3824 1 2 3830 3470
mp 3822 3823 3831
= 3476 1
= 3480 1
s 13
+ 6 17
= 1 3836
spec 11 1 180
spec 10 5 3838
refl 3818
law 3840
subst 3837 3818 3835 3839 3841
= 3480 3306
refl 9
law 3844
subst 3843 8 13 180 3845
subst 3834 3835 3818 3842 3846
subst 3833 9 3818 3847 3530
intro 3848
gen 3849
mp 3821 3832 3850
gen 3851
mp 16 3817 3852
intro 3853
+ 6 3306
s 3441
= 3855 3856
imp 10 3857
all 3858
+ 3306 0
s 3448
= 3860 3861
ind 10
+ 6 0
= 3864 1
= 6 3306
refl 3306
law 3867
subst 3866 1 3448 3774 3868
add0 3306
law 3870
subst 3865 3306 3861 3869 3871
mp 3862 3863 3872
+ 3602 6
= 3874 1
s 7
+ 3602 5
s 3877
= 3878 1
s 9
s 3480
= 3881 3306
refl 3880
law 3883
subst 3882 9 3441 3794 3884
= 3878 3306
refl 3876
law 3887
subst 3886 7 9 180 3888
subst 3879 3880 3856 3885 3889
addS 6 1
law 3891
subst 3875 3876 3856 3890 3892
intro 3893
gen 3894
mp 3859 3873 3895
gen 3896
mp 12 3854 3897
intro 3898
+ 0 3306
= 3900 3306
imp 3 3901
all 3902
= 73 0
ind 3
add0 0
law 3906
mp 3904 3905 3907
+ 0 6
= 3909 1
s 2
s 3825
= 3912 3306
refl 3911
law 3914
subst 3913 2 1 180 3915
addS 0 1
law 3917
subst 3910 3911 3306 3916 3918
intro 3919
gen 3920
mp 3903 3908 3921
mp 4 3899 3922"
run_cmd PellMulPriorPeanisMeta.Checked.install ``target ``certificate `PellMulPriorReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PellMulPriorPeanis.Derives .pa [] target :=
  (PellMulPriorPeanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PellMulPriorPeanis.Env) : PellMulPriorPeanis.Holds ρ target :=
  PellMulPriorPeanis.accept_sound verified ρ
theorem paConsistent : ¬ PellMulPriorPeanis.Derives .pa [] .bot := PellMulPriorPeanis.consistent .pa
theorem exportedNegative :
    (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((0 + 0) = (0 + 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * n6) + (n5 * n7)) * n8) + (((n5 * n6) + (n4 * n7)) * n9))) + (((n1 * n2) + (n0 * n3)) + ((n5 * ((n6 * n8) + (n7 * n9))) + (n4 * ((n7 * n8) + (n6 * n9)))))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * n6) + (n4 * n7)) * n8) + (((n4 * n6) + (n5 * n7)) * n9))) + (((n0 * n2) + (n1 * n3)) + ((n4 * ((n6 * n8) + (n7 * n9))) + (n5 * ((n7 * n8) + (n6 * n9))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((n4 * n6) + (n5 * n7))) + (((n1 * n2) + (n0 * n3)) + ((n5 * n6) + (n4 * n7)))) = ((((n1 * n2) + (n0 * n3)) + ((n5 * n6) + (n4 * n7))) + (((n0 * n2) + (n1 * n3)) + ((n4 * n6) + (n5 * n7))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  PellMulPriorPeanis.export_negative verified PellMulPriorPeanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((0 + 0) = (0 + 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * n6) + (n5 * n7)) * n8) + (((n5 * n6) + (n4 * n7)) * n9))) + (((n1 * n2) + (n0 * n3)) + ((n5 * ((n6 * n8) + (n7 * n9))) + (n4 * ((n7 * n8) + (n6 * n9)))))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * n6) + (n4 * n7)) * n8) + (((n4 * n6) + (n5 * n7)) * n9))) + (((n0 * n2) + (n1 * n3)) + ((n4 * ((n6 * n8) + (n7 * n9))) + (n5 * ((n7 * n8) + (n6 * n9))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((n4 * n6) + (n5 * n7))) + (((n1 * n2) + (n0 * n3)) + ((n5 * n6) + (n4 * n7)))) = ((((n1 * n2) + (n0 * n3)) + ((n5 * n6) + (n4 * n7))) + (((n0 * n2) + (n1 * n3)) + ((n4 * n6) + (n5 * n7))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0))))))))))))))) :=
  PellMulPriorPeanis.export_correct verified PellMulPriorPeanis.emptyEnv em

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
end PellMulPriorReplay
