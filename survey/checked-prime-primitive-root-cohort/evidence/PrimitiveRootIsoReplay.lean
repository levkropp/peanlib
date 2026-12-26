-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact PrimitiveRootIsoReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PrimitiveRootPA.Peanis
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

end PrimitiveRootPA.Peanis



namespace PrimitiveRootPA.Peanis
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

end PrimitiveRootPA.Peanis



namespace PrimitiveRootPA.Peanis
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

end PrimitiveRootPA.Peanis



namespace PrimitiveRootPA.Peanis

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

end PrimitiveRootPA.Peanis



namespace PrimitiveRootPA.Peanis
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

end PrimitiveRootPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PrimitiveRootPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PrimitiveRootPA.Peanis.Term.var
  | "z" => some ``PrimitiveRootPA.Peanis.Term.zero
  | "s" => some ``PrimitiveRootPA.Peanis.Term.succ
  | "+" => some ``PrimitiveRootPA.Peanis.Term.add
  | "*" => some ``PrimitiveRootPA.Peanis.Term.mul
  | "bot" => some ``PrimitiveRootPA.Peanis.Form.bot
  | "=" => some ``PrimitiveRootPA.Peanis.Form.eq
  | "in" => some ``PrimitiveRootPA.Peanis.Form.mem
  | "imp" => some ``PrimitiveRootPA.Peanis.Form.imp
  | "all" => some ``PrimitiveRootPA.Peanis.Form.allN
  | "allS" => some ``PrimitiveRootPA.Peanis.Form.allS
  | "refl" => some ``PrimitiveRootPA.Peanis.Law.refl
  | "inj" => some ``PrimitiveRootPA.Peanis.Law.injective
  | "nz" => some ``PrimitiveRootPA.Peanis.Law.nonzero
  | "add0" => some ``PrimitiveRootPA.Peanis.Law.addZero
  | "addS" => some ``PrimitiveRootPA.Peanis.Law.addSucc
  | "mul0" => some ``PrimitiveRootPA.Peanis.Law.mulZero
  | "mulS" => some ``PrimitiveRootPA.Peanis.Law.mulSucc
  | "?" => some ``PrimitiveRootPA.Peanis.Proof.hole
  | "hyp" => some ``PrimitiveRootPA.Peanis.Proof.hyp
  | "law" => some ``PrimitiveRootPA.Peanis.Proof.law
  | "intro" => some ``PrimitiveRootPA.Peanis.Proof.intro
  | "mp" => some ``PrimitiveRootPA.Peanis.Proof.app
  | "dne" => some ``PrimitiveRootPA.Peanis.Proof.dne
  | "gen" => some ``PrimitiveRootPA.Peanis.Proof.genN
  | "genS" => some ``PrimitiveRootPA.Peanis.Proof.genS
  | "spec" => some ``PrimitiveRootPA.Peanis.Proof.specN
  | "specS" => some ``PrimitiveRootPA.Peanis.Proof.specS
  | "subst" => some ``PrimitiveRootPA.Peanis.Proof.subst
  | "ind" => some ``PrimitiveRootPA.Peanis.Proof.ind
  | "comp" => some ``PrimitiveRootPA.Peanis.Proof.comp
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

elab "primitive_root_pa_table% " table:str : term => readTable constructorName table.getString

end PrimitiveRootPA.Peanis.Export



namespace PrimitiveRootPA.PeanisMeta.Direct
open PrimitiveRootPA.Peanis Lean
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
  | term (t : PrimitiveRootPA.Peanis.Term)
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

def termM : PrimitiveRootPA.Peanis.Term → M Expr
  | .var n => do aM ``PrimitiveRootPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``PrimitiveRootPA.Peanis.Term.zero
  | .succ x => do aM ``PrimitiveRootPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``PrimitiveRootPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PrimitiveRootPA.Peanis.Term.mul #[← termM x,← termM y]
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

end PrimitiveRootPA.PeanisMeta.Direct

open PrimitiveRootPA.Peanis Lean
namespace PrimitiveRootPA.PeanisMeta.Checked
open PrimitiveRootPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PrimitiveRootPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : PrimitiveRootPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PrimitiveRootPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PrimitiveRootPA.PeanisMeta.Checked

namespace PrimitiveRootPA.PeanisMeta.Checked
open PrimitiveRootPA.Peanis Lean Direct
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
end PrimitiveRootPA.PeanisMeta.Checked



namespace PrimitiveRootIsoReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PrimitiveRootPA.Peanis.Form :=
  primitive_root_pa_table% "z
s 0
s 1
v n0
+ 2 3
v n1
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
* 5 3
v n2
s 13
= 12 14
imp 15 8
all 16
imp 17 8
= 3 1
imp 19 8
= 3 6
imp 20 21
imp 18 22
all 23
imp 24 8
imp 11 25
imp 26 8
+ 1 3
= 28 13
imp 29 8
all 30
imp 31 8
* 1 5
s 33
= 4 34
imp 35 8
all 36
imp 37 8
* 3 34
+ 39 1
= 13 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 38 45
imp 46 8
+ 14 3
v n6
= 48 49
imp 50 8
all 51
imp 52 8
+ 6 3
v n3
* 14 55
s 56
= 54 57
imp 58 8
all 59
imp 60 8
v n4
* 3 57
+ 63 5
= 62 64
imp 65 8
all 66
imp 67 8
imp 68 8
imp 61 69
imp 70 8
v n7
* 5 72
s 73
+ 74 3
s 14
* 76 55
s 77
= 75 78
imp 79 8
all 80
imp 81 8
* 3 78
+ 83 73
= 62 84
imp 85 8
all 86
imp 87 8
imp 88 8
imp 82 89
imp 90 8
imp 71 91
imp 53 92
all 93
all 94
s 55
+ 96 3
s 62
* 98 5
s 99
= 97 100
imp 101 8
all 102
imp 103 8
* 3 100
+ 105 55
= 13 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 104 111
imp 112 8
imp 113 8
imp 95 114
imp 115 8
imp 116 8
imp 47 117
imp 118 8
imp 119 8
all 120
imp 121 8
imp 122 8
all 123
imp 124 8
v n5
s 126
* 127 5
+ 13 128
* 127 3
+ 1 130
= 129 131
imp 132 8
all 133
imp 134 8
imp 135 8
all 136
imp 137 8
imp 138 8
imp 125 139
imp 140 8
imp 141 8
all 142
imp 143 8
* 55 3
= 145 5
imp 146 8
all 147
imp 148 8
imp 144 149
imp 149 144
imp 151 8
imp 150 152
imp 153 8
all 154
imp 155 8
imp 32 156
imp 157 8
imp 158 8
all 159
imp 160 8
imp 27 161
all 162
= 55 6
= 48 72
imp 165 8
all 166
imp 167 8
v n8
* 5 169
s 170
+ 171 3
= 172 78
imp 173 8
all 174
imp 175 8
+ 83 170
= 62 177
imp 178 8
all 179
imp 180 8
imp 181 8
imp 176 182
imp 183 8
imp 71 184
imp 168 185
all 186
all 187
s 128
= 97 189
imp 190 8
all 191
imp 192 8
* 3 189
+ 194 55
= 13 195
imp 196 8
all 197
imp 198 8
imp 199 8
imp 193 200
imp 201 8
imp 202 8
imp 188 203
imp 204 8
imp 205 8
imp 47 206
imp 207 8
imp 208 8
all 209
imp 210 8
imp 211 8
all 212
imp 213 8
* 49 5
+ 13 215
* 49 3
+ 1 217
= 216 218
imp 219 8
all 220
imp 221 8
imp 222 8
all 223
imp 224 8
imp 225 8
imp 214 226
imp 227 8
imp 228 8
all 229
imp 230 8
= 4 55
imp 232 8
all 233
imp 234 8
= 12 62
imp 236 8
all 237
imp 238 8
= 3 55
imp 20 240
imp 239 241
all 242
imp 243 8
imp 235 244
imp 245 8
= 145 126
imp 247 8
all 248
imp 249 8
= 13 0
= 5 0
imp 251 252
= 28 55
imp 254 8
all 255
imp 256 8
= 54 62
imp 258 8
all 259
imp 260 8
* 55 13
+ 262 3
= 263 126
imp 264 8
imp 261 265
imp 266 8
imp 267 8
all 268
imp 269 8
imp 257 270
imp 271 8
imp 253 272
imp 273 8
v n10
* 5 275
s 276
+ 277 3
= 278 78
imp 279 8
all 280
imp 281 8
+ 83 276
= 62 283
imp 284 8
all 285
imp 286 8
imp 287 8
imp 282 288
imp 289 8
imp 71 290
imp 53 291
all 292
all 293
imp 294 114
imp 295 8
imp 296 8
imp 47 297
imp 298 8
imp 299 8
all 300
imp 301 8
imp 302 8
all 303
imp 304 8
* 169 5
+ 13 306
* 169 3
+ 1 308
= 307 309
imp 310 8
all 311
imp 312 8
imp 313 8
all 314
imp 315 8
imp 316 8
imp 305 317
imp 274 318
imp 250 319
imp 246 320
all 321
all 322
all 323
= 28 5
imp 325 8
all 326
imp 327 8
= 48 62
imp 329 8
all 330
imp 331 8
v n9
* 5 333
s 334
+ 335 3
= 336 78
imp 337 8
all 338
imp 339 8
+ 83 334
= 62 341
imp 342 8
all 343
imp 344 8
imp 345 8
imp 340 346
imp 347 8
imp 71 348
imp 53 349
all 350
all 351
imp 352 114
imp 353 8
imp 354 8
imp 47 355
imp 356 8
imp 357 8
all 358
imp 359 8
imp 360 8
all 361
imp 362 8
* 72 5
+ 13 364
* 72 3
+ 62 366
= 365 367
imp 368 8
all 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 374 8
imp 363 375
imp 376 8
imp 377 8
imp 332 378
imp 379 8
imp 380 8
all 381
imp 382 8
imp 383 8
all 384
imp 385 8
imp 261 386
imp 328 387
imp 324 388
imp 231 389
imp 32 390
imp 164 391
all 392
all 393
all 394
all 395
s 3
= 13 397
* 126 5
+ 13 399
* 126 3
+ 1 401
= 400 402
imp 403 8
all 404
imp 405 8
imp 406 8
all 407
imp 408 8
imp 409 8
imp 125 410
imp 411 8
imp 412 8
all 413
imp 414 8
= 145 62
imp 416 8
all 417
imp 418 8
= 263 62
imp 420 8
imp 261 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 257 426
imp 427 8
imp 253 428
imp 429 8
+ 1 366
= 365 431
imp 432 8
all 433
imp 434 8
imp 435 8
all 436
imp 437 8
imp 438 8
imp 363 439
imp 430 440
imp 419 441
imp 246 442
all 443
all 444
all 445
imp 446 246
imp 415 447
imp 328 448
imp 398 449
all 450
all 451
all 452
= 54 14
imp 454 8
all 455
imp 456 8
* 5 49
s 458
+ 459 3
= 460 78
imp 461 8
all 462
imp 463 8
+ 83 458
= 62 465
imp 466 8
all 467
imp 468 8
imp 469 8
imp 464 470
imp 471 8
imp 71 472
imp 168 473
all 474
all 475
imp 476 203
imp 477 8
imp 478 8
imp 47 479
imp 480 8
imp 481 8
all 482
imp 483 8
imp 484 8
all 485
imp 486 8
+ 13 99
* 98 3
+ 1 489
= 488 490
imp 491 8
all 492
imp 493 8
imp 494 8
all 495
imp 496 8
imp 497 8
imp 487 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 53 185
all 504
all 505
imp 506 114
imp 507 8
imp 508 8
imp 47 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
s 49
* 518 5
+ 13 519
* 518 3
+ 1 521
= 520 522
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 529 8
imp 517 530
imp 274 531
imp 250 532
imp 246 533
all 534
all 535
all 536
= 54 96
imp 538 8
all 539
imp 540 8
= 48 126
imp 542 8
all 543
imp 544 8
+ 62 521
= 520 546
imp 547 8
all 548
imp 549 8
imp 550 8
all 551
imp 552 8
imp 553 8
imp 517 554
imp 555 8
imp 556 8
imp 545 557
imp 558 8
imp 559 8
all 560
imp 561 8
imp 562 8
all 563
imp 564 8
imp 541 565
imp 328 566
all 567
imp 568 8
imp 537 569
imp 570 8
imp 571 8
imp 503 572
imp 573 8
imp 574 8
imp 457 575
imp 576 8
imp 577 8
imp 328 578
imp 579 8
imp 580 8
all 581
imp 582 8
imp 27 583
all 584
imp 453 8
imp 585 586
imp 587 8
imp 453 588
imp 396 589
imp 163 590"
noncomputable def certificate : PrimitiveRootPA.Peanis.Proof :=
  primitive_root_pa_table% "z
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
s 51
+ 226 1
= 227 6
imp 228 89
all 229
imp 230 89
= 59 178
imp 232 89
all 233
imp 234 89
= 1 51
imp 236 89
= 1 6
imp 237 238
imp 235 239
all 240
imp 241 89
imp 231 242
imp 243 89
+ 51 1
= 245 17
imp 246 89
all 247
imp 248 89
* 51 5
s 250
= 227 251
imp 252 89
all 253
imp 254 89
* 1 251
+ 256 51
= 17 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
v n6
= 179 265
imp 266 89
all 267
imp 268 89
* 178 122
s 270
= 7 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 5
= 137 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n7
* 5 285
s 286
+ 287 1
s 178
* 289 122
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 286
= 137 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 284 304
imp 269 305
all 306
all 307
s 122
+ 309 1
s 137
* 311 5
s 312
= 310 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 122
= 17 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
imp 308 327
imp 328 89
imp 329 89
imp 264 330
imp 331 89
imp 332 89
all 333
imp 334 89
imp 335 89
all 336
imp 337 89
v n5
s 339
* 340 5
+ 17 341
* 340 1
+ 51 343
= 342 344
imp 345 89
all 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
imp 338 352
imp 353 89
imp 354 89
all 355
imp 356 89
* 122 1
= 358 5
imp 359 89
all 360
imp 361 89
imp 357 362
imp 362 357
imp 364 89
imp 363 365
imp 366 89
all 367
imp 368 89
imp 249 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 244 374
all 375
= 122 6
= 179 285
imp 378 89
all 379
imp 380 89
v n8
* 5 382
s 383
+ 384 1
= 385 291
imp 386 89
all 387
imp 388 89
+ 296 383
= 137 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 389 395
imp 396 89
imp 284 397
imp 381 398
all 399
all 400
s 341
= 310 402
imp 403 89
all 404
imp 405 89
* 1 402
+ 407 122
= 17 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 406 413
imp 414 89
imp 415 89
imp 401 416
imp 417 89
imp 418 89
imp 264 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 424 89
all 425
imp 426 89
* 265 5
+ 17 428
* 265 1
+ 51 430
= 429 431
imp 432 89
all 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 89
imp 427 439
imp 440 89
imp 441 89
all 442
imp 443 89
= 227 122
imp 445 89
all 446
imp 447 89
= 59 137
imp 449 89
all 450
imp 451 89
= 1 122
imp 237 453
imp 452 454
all 455
imp 456 89
imp 448 457
imp 458 89
= 358 339
imp 460 89
all 461
imp 462 89
= 17 0
= 5 0
imp 464 465
= 245 122
imp 467 89
all 468
imp 469 89
= 7 137
imp 471 89
all 472
imp 473 89
* 122 17
+ 475 1
= 476 339
imp 477 89
imp 474 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 470 483
imp 484 89
imp 466 485
imp 486 89
v n10
* 5 488
s 489
+ 490 1
= 491 291
imp 492 89
all 493
imp 494 89
+ 296 489
= 137 496
imp 497 89
all 498
imp 499 89
imp 500 89
imp 495 501
imp 502 89
imp 284 503
imp 269 504
all 505
all 506
imp 507 327
imp 508 89
imp 509 89
imp 264 510
imp 511 89
imp 512 89
all 513
imp 514 89
imp 515 89
all 516
imp 517 89
* 382 5
+ 17 519
* 382 1
+ 51 521
= 520 522
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 529 89
imp 518 530
imp 487 531
imp 463 532
imp 459 533
all 534
all 535
all 536
= 245 5
imp 538 89
all 539
imp 540 89
= 179 137
imp 542 89
all 543
imp 544 89
v n9
* 5 546
s 547
+ 548 1
= 549 291
imp 550 89
all 551
imp 552 89
+ 296 547
= 137 554
imp 555 89
all 556
imp 557 89
imp 558 89
imp 553 559
imp 560 89
imp 284 561
imp 269 562
all 563
all 564
imp 565 327
imp 566 89
imp 567 89
imp 264 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
* 285 5
+ 17 577
* 285 1
+ 137 579
= 578 580
imp 581 89
all 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 587 89
imp 576 588
imp 589 89
imp 590 89
imp 545 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 474 599
imp 541 600
imp 537 601
imp 444 602
imp 249 603
imp 377 604
all 605
all 606
all 607
all 608
= 17 203
* 339 5
+ 17 611
* 339 1
+ 51 613
= 612 614
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
imp 338 622
imp 623 89
imp 624 89
all 625
imp 626 89
= 358 137
imp 628 89
all 629
imp 630 89
= 476 137
imp 632 89
imp 474 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 470 638
imp 639 89
imp 466 640
imp 641 89
+ 51 579
= 578 643
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
imp 576 651
imp 642 652
imp 631 653
imp 459 654
all 655
all 656
all 657
imp 658 459
imp 627 659
imp 541 660
imp 610 661
all 662
all 663
all 664
imp 665 375
imp 609 666
imp 376 667
all 668
imp 541 207
all 670
= 245 6
imp 672 89
all 673
imp 674 89
all 675
= 7 309
imp 677 89
all 678
imp 679 89
* 309 1
+ 681 5
= 682 17
imp 683 89
all 684
imp 685 89
imp 686 89
imp 680 687
imp 688 89
imp 689 89
all 690
imp 691 89
all 692
all 693
= 7 122
imp 695 89
all 696
imp 697 89
+ 69 1
= 699 122
imp 700 89
imp 698 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 541 709
all 710
all 711
imp 464 453
+ 358 5
= 714 137
imp 715 89
all 716
imp 717 89
imp 718 89
imp 698 719
imp 720 89
imp 470 721
imp 722 89
imp 713 723
imp 724 89
imp 703 725
all 726
all 727
all 728
all 729
= 1 17
imp 465 731
= 7 17
imp 733 89
all 734
imp 735 89
+ 70 5
= 737 122
imp 738 89
all 739
imp 740 89
imp 741 89
imp 736 742
imp 743 89
imp 249 744
imp 745 89
imp 732 746
imp 747 89
imp 748 89
all 749
imp 750 89
all 751
all 752
= 179 0
imp 754 89
all 755
imp 756 89
* 5 339
s 758
+ 759 1
= 760 291
imp 761 89
all 762
imp 763 89
+ 296 758
= 137 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 764 770
imp 771 89
imp 284 772
imp 757 773
all 774
all 775
imp 264 89
imp 776 777
imp 778 89
imp 779 89
imp 264 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 785 89
all 786
imp 787 89
all 788
= 245 69
imp 790 89
all 791
imp 792 89
imp 541 793
imp 249 794
all 795
all 796
= 358 17
imp 798 89
all 799
imp 800 89
= 358 69
imp 802 89
all 803
imp 804 89
imp 801 805
all 806
all 807
all 808
imp 183 118
all 810
all 811
= 25 69
imp 813 89
all 814
imp 815 89
imp 541 816
all 817
all 818
= 8 122
imp 820 89
all 821
imp 822 89
= 59 17
imp 824 89
all 825
imp 826 89
imp 823 827
imp 541 828
all 829
imp 131 89
imp 830 831
imp 832 89
imp 833 89
imp 541 834
imp 835 89
imp 836 89
all 837
imp 838 89
all 839
all 840
* 271 1
+ 842 5
= 843 137
imp 844 89
all 845
imp 846 89
imp 847 89
imp 275 848
imp 849 89
imp 850 284
all 851
all 852
all 853
all 854
imp 284 89
all 856
imp 857 89
all 858
all 859
all 860
* 5 5
* 5 862
s 863
= 58 864
imp 865 89
all 866
imp 867 89
imp 541 868
all 869
* 475 59
* 158 70
= 871 872
all 873
all 874
all 875
all 876
= 245 137
imp 878 89
all 879
imp 880 89
= 8 137
imp 882 89
all 883
imp 884 89
= 59 339
imp 886 89
all 887
imp 888 89
imp 885 889
imp 541 890
all 891
= 25 122
imp 893 89
all 894
imp 895 89
* 178 339
s 897
* 898 5
* 309 339
s 900
* 901 1
s 902
= 899 903
imp 904 89
all 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 736 910
imp 896 911
imp 892 912
imp 881 913
all 914
all 915
all 916
all 917
s 70
* 5 919
+ 920 1
* 17 921
s 922
s 69
* 924 919
= 923 925
all 926
all 927
all 928
= 59 122
imp 930 89
all 931
imp 932 89
imp 214 933
imp 541 934
all 935
* 6 137
s 937
* 938 1
* 309 137
s 940
* 941 17
s 942
= 939 943
imp 944 89
all 945
imp 946 89
imp 698 947
all 948
imp 949 89
all 950
imp 951 89
imp 936 952
imp 249 953
all 954
all 955
s 681
+ 475 5
* 957 958
+ 17 959
* 1 958
+ 961 17
* 962 309
+ 963 5
= 960 964
all 965
all 966
all 967
all 968
= 179 941
imp 970 89
all 971
imp 972 89
* 1 941
+ 974 17
= 339 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 973 980
imp 981 89
* 941 1
= 983 5
imp 984 89
all 985
imp 986 89
+ 339 5
= 988 975
imp 989 89
all 990
imp 991 89
imp 992 89
imp 973 993
imp 994 89
imp 987 995
imp 982 996
all 997
all 998
all 999
all 1000
all 1001
imp 823 452
imp 541 1003
all 1004
= 5 975
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 973 1010
imp 1011 89
= 179 339
imp 1013 89
all 1014
imp 1015 89
* 178 265
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 5
= 285 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
= 122 1024
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1022 1036
imp 1037 89
imp 1031 1038
imp 1016 1039
all 1040
all 1041
imp 1042 89
imp 1012 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 823 1048
imp 1005 1049
imp 470 1050
all 1051
all 1052
all 1053
all 1054
imp 284 885
all 1056
all 1057
all 1058
all 1059
imp 210 736
all 1061
all 1062
+ 311 1
= 1064 340
imp 1065 89
all 1066
imp 1067 89
+ 312 122
= 1069 339
* 311 1
+ 1071 17
= 1072 339
imp 1073 214
imp 1070 1074
imp 1068 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
= 179 309
imp 1083 89
all 1084
imp 1085 89
+ 681 17
= 1087 137
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1093 89
= 682 137
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 680 1099
imp 1100 89
imp 1101 114
imp 1094 1102
all 1103
all 1104
all 1105
all 1106
imp 284 850
all 1108
all 1109
all 1110
all 1111
= 7 941
imp 1113 89
all 1114
imp 1115 89
+ 974 5
= 339 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
imp 1124 114
imp 982 1125
all 1126
all 1127
all 1128
all 1129
all 1130
= 138 5
imp 1132 89
all 1133
imp 1134 89
* 178 137
s 1136
= 7 1137
imp 1138 89
all 1139
imp 1140 89
* 1 1137
+ 1142 5
= 122 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1141 1148
imp 1149 89
imp 1031 1150
imp 1016 1151
all 1152
all 1153
imp 1154 89
all 1155
imp 1156 89
imp 1135 1157
imp 830 1158
imp 541 1159
all 1160
all 1161
all 1162
all 1163
* 178 285
s 1165
= 7 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 5
= 382 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 284
imp 269 1180
all 1181
all 1182
imp 1183 89
imp 326 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
all 1192
all 1193
all 1194
all 1195
* 178 382
s 1197
= 7 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 5
= 546 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 1031
imp 1016 1212
all 1213
all 1214
= 179 122
imp 1216 89
all 1217
imp 1218 89
= 339 1143
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1141 1224
imp 1225 89
imp 1226 1031
imp 1219 1227
imp 1215 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
s 265
= 179 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 305
all 1242
all 1243
* 122 339
s 1245
+ 1246 1
s 311
* 1248 5
s 1249
= 1247 1250
imp 1251 89
all 1252
imp 1253 89
* 1 1250
+ 1255 1245
= 17 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1254 1261
imp 1262 89
imp 1263 89
imp 1244 1264
imp 1265 89
imp 1266 89
imp 264 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 338 1275
all 1276
all 1277
all 1278
imp 338 89
all 1280
imp 1281 89
all 1282
all 1283
+ 137 611
+ 122 613
= 1285 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
+ 122 611
+ 17 613
= 1294 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 1285 1295
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1302 1309
imp 1293 1310
all 1311
all 1312
all 1313
all 1314
* 137 5
+ 122 1316
* 137 1
+ 17 1318
= 1317 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
+ 17 1316
+ 122 1318
= 1327 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1326 1335
all 1336
all 1337
all 1338
* 5 265
s 1340
+ 1341 1
= 1342 291
imp 1343 89
all 1344
imp 1345 89
+ 296 1340
= 137 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1346 1352
imp 1353 89
imp 284 1354
imp 757 1355
all 1356
all 1357
= 310 251
imp 1359 89
all 1360
imp 1361 89
+ 256 122
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 1358 1371
imp 1372 89
imp 1373 89
imp 264 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 236
all 1383
all 1384
+ 17 158
+ 17 358
= 1386 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
all 1394
all 1395
= 310 1250
imp 1397 89
all 1398
imp 1399 89
+ 1255 122
= 17 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1400 1406
imp 1407 89
imp 1408 89
imp 1244 1409
imp 1410 89
imp 1411 89
imp 264 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
* 1 122
= 5 1421
imp 1422 89
imp 427 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1420 1428
all 1429
all 1430
all 1431
+ 156 611
+ 475 613
= 1433 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1293 1441
all 1442
all 1443
all 1444
all 1445
* 17 137
+ 1447 611
* 17 122
+ 1449 613
= 1448 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1293 1457
all 1458
all 1459
all 1460
all 1461
+ 339 428
+ 137 430
= 1463 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
+ 122 428
+ 17 430
= 1472 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
* 339 122
+ 1481 428
+ 156 430
= 1482 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1480 1490
imp 1471 1491
all 1492
all 1493
all 1494
all 1495
all 1496
imp 381 562
all 1498
all 1499
= 1064 402
imp 1501 89
all 1502
imp 1503 89
+ 407 137
= 17 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1504 1510
imp 1511 89
imp 1512 89
imp 1500 1513
imp 1514 89
imp 1515 89
imp 264 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
+ 122 577
+ 17 579
= 1525 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 427 1533
imp 1524 1534
all 1535
all 1536
all 1537
imp 1326 1538
all 1539
all 1540
all 1541
s 285
* 1543 5
+ 17 1544
* 1543 1
+ 51 1546
= 1545 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 576 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
= 70 5
imp 1561 89
all 1562
imp 1563 89
imp 1560 1564
imp 1564 1560
imp 1566 89
imp 1565 1567
imp 1568 89
all 1569
imp 1570 89
imp 541 1571
imp 1572 89
+ 122 341
+ 137 343
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 269 398
all 1583
all 1584
imp 1585 327
imp 1586 89
imp 1587 89
imp 264 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 1555
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 1564
imp 1564 1601
imp 1603 89
imp 1602 1604
imp 1605 89
all 1606
imp 1607 89
imp 541 1608
imp 1609 89
imp 1582 1610
imp 1573 1611
all 1612
all 1613
all 1614
all 1615
imp 703 642
all 1617
all 1618
all 1619
all 1620
imp 465 201
imp 249 706
imp 1623 89
imp 1622 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
all 1629
all 1630
= 310 339
imp 1632 89
all 1633
imp 1634 89
* 137 122
+ 1636 17
= 1637 339
imp 1638 89
imp 1635 1639
imp 1640 89
= 7 339
imp 1642 89
all 1643
imp 1644 89
+ 1316 1
= 1646 339
imp 1647 89
imp 1645 1648
imp 1649 89
= 122 5
= 17 1
imp 1652 89
imp 1651 1653
imp 1654 89
imp 1650 1655
imp 1641 1656
all 1657
all 1658
all 1659
all 1660
all 1661
all 1662
imp 725 703
imp 642 1664
imp 470 1665
all 1666
all 1667
all 1668
all 1669
imp 725 700
imp 642 1671
all 1672
all 1673
all 1674
all 1675
+ 137 358
= 1386 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 748 1684
all 1685
all 1686
all 1687
imp 202 118
imp 1564 1689
all 1690
all 1691
= 8 0
imp 1693 89
all 1694
imp 1695 89
imp 1696 201
all 1697
= 358 18
imp 1699 89
all 1700
imp 1701 89
imp 1702 362
imp 801 1703
all 1704
all 1705
all 1706
imp 1702 801
imp 362 1708
all 1709
all 1710
all 1711
+ 0 358
= 1386 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 1564
all 1721
all 1722
+ 17 137
+ 1724 611
+ 17 122
+ 1726 613
= 1725 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 1293
all 1735
all 1736
all 1737
all 1738
imp 1293 1734
all 1740
all 1741
all 1742
all 1743
imp 1564 1720
all 1745
all 1746
+ 122 17
+ 1748 1318
= 1317 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 362
imp 362 1756
imp 1758 89
imp 1757 1759
imp 1760 89
all 1761
all 1762
all 1763
+ 1726 1
= 1765 5
imp 1766 89
all 1767
imp 1768 89
imp 196 1769
imp 1326 1770
all 1771
all 1772
all 1773
+ 5 122
= 179 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 118
imp 1326 1780
all 1781
all 1782
all 1783
imp 698 114
imp 1219 1785
imp 1326 1786
all 1787
all 1788
all 1789
* 5 0
s 1791
+ 1792 1
= 1793 291
imp 1794 89
all 1795
imp 1796 89
+ 296 1791
= 137 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
imp 284 1805
imp 1241 1806
all 1807
all 1808
imp 1809 1409
imp 1810 89
imp 1811 89
imp 264 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 201
all 1821
all 1822
= 7 178
imp 1824 89
all 1825
imp 1826 89
imp 1827 372
imp 1828 89
imp 1829 89
imp 541 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 244 1835
imp 665 1836
imp 609 1837
imp 376 1838
all 1839
imp 464 201
+ 158 1
= 1842 137
imp 1843 89
imp 474 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 470 1849
imp 1850 89
imp 1841 1851
imp 1852 89
imp 1853 114
imp 642 1854
all 1855
all 1856
all 1857
all 1858
= 227 5
imp 1860 89
all 1861
imp 1862 89
= 1 5
imp 237 1864
imp 827 1865
all 1866
imp 1867 89
imp 1863 1868
imp 1869 89
imp 1870 541
all 1871
= 1064 122
imp 1873 89
all 1874
imp 1875 89
s 156
+ 1877 1
= 1878 158
imp 1879 89
all 1880
imp 1881 89
imp 118 1882
imp 249 1883
imp 1876 1884
all 1885
all 1886
all 1887
all 1888
= 227 178
imp 1890 89
all 1891
imp 1892 89
= 59 309
imp 1894 89
all 1895
imp 1896 89
= 1 178
imp 237 1898
imp 1897 1899
all 1900
imp 1901 89
imp 1893 1902
imp 1903 89
* 1237 5
+ 17 1905
* 1237 1
+ 51 1907
= 1906 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1596 1916
imp 487 1917
imp 463 1918
imp 459 1919
all 1920
all 1921
all 1922
imp 371 1923
imp 1904 1924
all 1925
all 1926
imp 665 605
imp 609 1928
imp 376 1929
all 1930
all 1931
all 1932
all 1933
imp 381 1355
all 1935
all 1936
imp 1937 416
imp 1938 89
imp 1939 89
imp 264 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
+ 17 312
+ 51 1071
= 1949 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1948 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
+ 137 1907
= 1906 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1596 1972
imp 1973 89
imp 1974 89
imp 1016 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 680 1983
imp 541 1984
all 1985
imp 1986 89
imp 1923 1987
imp 1988 89
imp 1989 89
imp 1963 1990
imp 1991 89
imp 1992 89
imp 1827 1993
imp 1994 89
imp 1995 89
imp 541 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 244 2001
imp 665 2002
imp 609 2003
imp 376 2004
all 2005
imp 665 662
imp 609 2007
imp 376 2008
all 2009
all 2010
all 2011
all 2002
hyp
spec 2005 1 2014
mp 376 2015 2014
mp 609 2016 2014
mp 665 2017 2014
gen 2018
mp 2013 2014 2019
= 122 203
imp 1596 439
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 642 531
imp 631 2027
imp 459 2028
all 2029
all 2030
all 2031
= 227 137
imp 2033 89
all 2034
imp 2035 89
= 1 137
imp 237 2037
imp 889 2038
all 2039
imp 2040 89
imp 2036 2041
imp 2042 89
imp 2032 2043
imp 2026 2044
imp 541 2045
imp 2021 2046
imp 665 2047
imp 609 2048
imp 376 2049
= 137 203
imp 338 651
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
* 546 5
+ 17 2057
* 546 1
+ 51 2059
= 2058 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 576 2068
imp 642 2069
imp 631 2070
imp 459 2071
all 2072
all 2073
all 2074
= 227 339
imp 2076 89
all 2077
imp 2078 89
= 59 265
imp 2080 89
all 2081
imp 2082 89
= 1 339
imp 237 2084
imp 2083 2085
all 2086
imp 2087 89
imp 2079 2088
imp 2089 89
imp 2075 2090
imp 2056 2091
imp 541 2092
imp 2051 2093
imp 665 2094
imp 609 2095
imp 376 2096
all 2097
spec 2011 17 2014
spec 2098 5 2099
spec 2050 1 2100
mp 376 2101 2014
mp 609 2102 2014
mp 665 2103 2014
gen 2104
gen 2105
gen 2106
mp 665 2020 2107
intro 2108
intro 2109
intro 2110
intro 2111
intro 2112
all 2094
spec 664 17 2014
spec 2114 5 2115
spec 2047 1 2116
intro 2117
intro 2118
intro 2119
gen 2120
gen 2121
gen 2122
mp 2012 2113 2123
intro 2124
spec 1839 1 2014
mp 376 2126 2014
mp 609 2127 2014
mp 665 2128 2014
mp 244 2129 2014
= 179 382
imp 2131 89
all 2132
imp 2133 89
imp 2134 1355
all 2135
all 2136
s 1905
= 310 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 122
= 17 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
imp 2151 89
imp 2137 2152
imp 2153 89
imp 2154 89
imp 264 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 352
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
= 358 265
imp 2169 89
all 2170
imp 2171 89
= 476 265
imp 2173 89
imp 474 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 470 2179
imp 2180 89
imp 466 2181
imp 2182 89
imp 2183 1597
imp 2172 2184
imp 459 2185
all 2186
all 2187
all 2188
= 7 311
imp 2190 89
all 2191
imp 2192 89
+ 137 1546
= 1545 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 1596 2202
imp 2203 89
imp 2204 89
imp 269 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2193 2213
imp 541 2214
all 2215
imp 2216 89
imp 2189 2217
imp 2218 89
imp 2219 89
imp 2168 2220
imp 2221 89
imp 2222 89
imp 680 2223
imp 2224 89
imp 2225 89
imp 541 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
spec 2229 1 2014
mp 541 2014 2014
mp 1827 2014 2014
= 70 17
imp 2235 89
all 2236
imp 2237 89
imp 1963 2238
imp 2238 1963
imp 2240 89
imp 2239 2241
mp 368 2014 2014
intro 2243
intro 2244
mp 370 2014 2245
intro 2246
dne 2247
spec 367 5 2248
mp 2240 2014 2014
intro 2250
intro 2251
mp 2242 2249 2252
intro 2253
dne 2254
spec 92 5 2014
mp 2238 2255 2256
mp 1963 2014 2257
= 227 309
imp 2259 89
all 2260
imp 2261 89
= 59 311
imp 2263 89
all 2264
imp 2265 89
= 1 309
imp 237 2267
imp 2266 2268
all 2269
imp 2270 89
imp 2262 2271
imp 2272 89
imp 338 1916
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
= 1318 5
imp 2279 89
all 2280
imp 2281 89
imp 2278 2282
imp 2282 2278
imp 2284 89
imp 2283 2285
imp 2286 89
all 2287
imp 2288 89
imp 470 2289
imp 2290 89
imp 2291 2189
imp 2273 2292
spec 1926 5 2014
spec 2293 1 2294
mp 1904 2295 2014
mp 371 2296 2014
mp 1923 2014 2297
imp 2183 1556
imp 2172 2299
imp 459 2300
all 2301
all 2302
all 2303
imp 2134 305
all 2305
all 2306
imp 2307 2152
imp 2308 89
imp 2309 89
imp 264 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 352
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
= 178 178
= 309 309
= 179 546
imp 2326 89
all 2327
imp 2328 89
imp 2329 398
all 2330
all 2331
s 1544
= 310 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 122
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2332 2347
imp 2348 89
imp 2349 89
imp 264 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 1916
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
= 358 285
imp 2364 89
all 2365
imp 2366 89
= 476 285
imp 2368 89
imp 474 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 470 2374
imp 2375 89
imp 466 2376
imp 2377 89
s 382
* 2379 5
+ 17 2380
* 2379 1
+ 51 2382
= 2381 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 518 2391
imp 2378 2392
imp 2367 2393
imp 459 2394
all 2395
all 2396
all 2397
imp 576 2202
imp 2399 89
imp 2400 89
imp 269 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2193 2409
imp 541 2410
imp 2398 2411
imp 2363 2412
imp 881 2413
imp 2325 2414
imp 665 2415
imp 609 2416
imp 376 2417
= 311 6
imp 1500 416
imp 2420 89
imp 2421 89
imp 264 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 1555
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
v n11
* 5 2436
s 2437
+ 2438 1
= 2439 291
imp 2440 89
all 2441
imp 2442 89
+ 296 2437
= 137 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 284 2451
imp 269 2452
all 2453
all 2454
imp 2455 327
imp 2456 89
imp 2457 89
imp 264 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
s 546
* 2467 5
+ 17 2468
* 2467 1
+ 51 2470
= 2469 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2466 2479
imp 487 2480
imp 463 2481
imp 459 2482
all 2483
all 2484
all 2485
= 7 340
imp 2487 89
all 2488
imp 2489 89
+ 137 2382
= 2381 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 518 2499
imp 2500 89
imp 2501 89
imp 545 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2490 2510
imp 541 2511
imp 2486 2512
imp 2435 2513
imp 249 2514
imp 2419 2515
imp 665 2516
imp 609 2517
imp 376 2518
all 2519
= 340 6
imp 427 2391
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
s 488
* 2527 5
+ 17 2528
* 2527 1
+ 51 2530
= 2529 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 518 2539
imp 487 2540
imp 463 2541
imp 459 2542
all 2543
all 2544
all 2545
= 7 1237
imp 2547 89
all 2548
imp 2549 89
+ 137 2470
= 2469 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 576 2559
imp 2560 89
imp 2561 89
imp 545 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2550 2570
imp 541 2571
imp 2546 2572
imp 2526 2573
imp 249 2574
imp 2521 2575
imp 665 2576
imp 609 2577
imp 376 2578
all 2579
all 2580
spec 1933 178 2014
spec 2581 5 2582
spec 2520 17 2583
spec 2418 1 2584
mp 376 2585 2014
mp 609 2586 2014
mp 665 2587 2014
refl 178
law 2589
mp 2324 2588 2590
imp 231 541
spec 811 51 2014
spec 2592 17 2593
mp 2262 2014 2014
intro 2595
intro 2596
mp 2272 2014 2597
intro 2598
dne 2599
mp 2262 2594 2600
mp 470 2591 2601
= 358 122
imp 2603 89
all 2604
imp 2605 89
imp 2323 2606
imp 2606 2323
imp 2608 89
imp 2607 2609
imp 1917 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 2282
imp 2282 2614
imp 2616 89
imp 2615 2617
imp 2618 89
all 2619
imp 2620 89
imp 470 2621
mp 2620 2014 2014
intro 2623
intro 2624
mp 2622 2014 2625
intro 2626
dne 2627
spec 2619 17 2628
mp 2608 2014 2014
intro 2630
intro 2631
mp 2610 2629 2632
intro 2633
dne 2634
spec 92 17 2014
mp 2606 2635 2636
mp 2323 2602 2637
imp 2622 89
= 227 311
imp 2640 89
all 2641
imp 2642 89
= 59 340
imp 2644 89
all 2645
imp 2646 89
= 1 311
imp 237 2648
imp 2647 2649
all 2650
imp 2651 89
imp 2643 2652
imp 2653 89
imp 338 1555
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
= 613 5
imp 2660 89
all 2661
imp 2662 89
imp 2659 2663
imp 2663 2659
imp 2665 89
imp 2664 2666
imp 2667 89
all 2668
imp 2669 89
imp 881 2670
imp 2671 89
imp 1596 2391
imp 2378 2673
imp 2367 2674
imp 459 2675
all 2676
all 2677
all 2678
imp 2672 2679
imp 2654 2680
spec 1926 17 2014
spec 2681 5 2682
mp 2273 2683 2014
mp 2639 2684 2014
mp 2304 2638 2685
mp 541 2686 2014
mp 680 2687 2014
intro 2688
intro 2689
gen 2690
mp 1986 2298 2691
intro 2692
mp 1989 2258 2693
intro 2694
mp 1992 2234 2695
intro 2696
mp 1995 2233 2697
intro 2698
mp 1998 2232 2699
intro 2700
intro 2701
mp 371 2014 2014
intro 2703
intro 2704
mp 1828 2014 2705
intro 2706
dne 2707
mp 371 2702 2708
intro 2709
intro 2234
intro 2711
mp 1828 2014 2712
intro 2713
dne 2714
mp 1827 2710 2715
intro 2716
mp 1829 2014 2014
intro 2718
intro 2719
mp 1831 2014 2720
intro 2721
dne 2722
mp 1829 2717 2723
intro 2724
intro 2233
intro 2726
mp 1831 2014 2727
intro 2728
dne 2729
mp 541 2725 2730
intro 2731
mp 1832 2732 2014
mp 2231 2014 2733
intro 2734
gen 2735
mp 1834 2130 2736
intro 2737
dne 2738
intro 2739
intro 2740
intro 2741
intro 2742
gen 2743
mp 2006 2125 2744
intro 2745
= 137 178
imp 2134 562
all 2748
all 2749
imp 2750 2152
imp 2751 89
imp 2752 89
imp 264 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 651
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2466 2068
imp 2183 2767
imp 2172 2768
imp 459 2769
all 2770
all 2771
all 2772
+ 137 521
= 520 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 518 2782
imp 2783 89
imp 2784 89
imp 1016 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 1645 2793
imp 541 2794
imp 2773 2795
imp 2766 2796
imp 470 2797
imp 2747 2798
= 339 6
imp 381 504
all 2801
all 2802
imp 2803 416
imp 2804 89
imp 2805 89
imp 264 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 530
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
v n12
* 5 2820
s 2821
+ 2822 1
= 2823 291
imp 2824 89
all 2825
imp 2826 89
+ 296 2821
= 137 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 284 2835
imp 269 2836
all 2837
all 2838
imp 2839 327
imp 2840 89
imp 2841 89
imp 264 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
* 488 5
+ 17 2851
* 488 1
+ 51 2853
= 2852 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2850 2862
imp 487 2863
imp 463 2864
imp 459 2865
all 2866
all 2867
all 2868
= 7 265
imp 2870 89
all 2871
imp 2872 89
+ 137 2059
= 2058 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2466 2882
imp 2883 89
imp 2884 89
imp 545 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2873 2893
imp 541 2894
imp 2869 2895
imp 2819 2896
imp 249 2897
imp 2800 2898
all 2899
= 265 6
imp 427 2068
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
* 2436 5
+ 17 2907
* 2436 1
+ 51 2909
= 2908 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 518 2918
imp 487 2919
imp 463 2920
imp 459 2921
all 2922
all 2923
all 2924
= 7 285
imp 2926 89
all 2927
imp 2928 89
+ 137 2853
= 2852 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 576 2938
imp 2939 89
imp 2940 89
imp 545 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2929 2949
imp 541 2950
imp 2925 2951
imp 2906 2952
imp 249 2953
imp 2901 2954
all 2955
all 2956
spec 608 122 2014
spec 2957 17 2958
spec 2900 5 2959
spec 2799 1 2960
intro 2961
intro 2962
intro 2963
gen 2964
gen 2965
gen 2966
gen 2967
mp 1934 2746 2968
intro 2969
+ 122 1544
= 2971 1547
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
= 310 122
imp 2980 89
all 2981
imp 2982 89
spec 191 17 2014
+ 265 1
= 2985 122
imp 2986 89
all 2987
imp 2988 89
= 310 265
imp 2990 89
all 2991
imp 2992 89
= 1064 285
imp 2994 89
all 2995
imp 2996 89
+ 285 1
= 2998 5
imp 2999 89
all 3000
imp 3001 89
= 1064 5
imp 3003 89
all 3004
imp 3005 89
imp 3002 3006
imp 2997 3007
+ 340 1
= 3009 17
imp 3010 89
all 3011
imp 3012 89
= 3009 5
imp 3014 89
all 3015
imp 3016 89
imp 118 3017
imp 3013 3018
all 3019
spec 135 178 2014
spec 3020 339 3021
spec 3008 17 3022
= 122 0
imp 3024 201
= 1646 265
imp 3026 89
imp 1645 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 881 3032
imp 3033 89
imp 3025 3034
imp 3035 89
imp 3024 464
+ 1636 1
= 3038 265
imp 3039 89
imp 1645 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 881 3045
imp 3046 89
imp 3037 3047
imp 3048 89
= 137 0
imp 3050 3024
= 245 339
imp 3052 89
all 3053
imp 3054 89
* 339 137
+ 3056 1
= 3057 285
imp 3058 89
imp 2873 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3055 3064
imp 3065 89
imp 3051 3066
imp 3067 89
imp 3050 201
+ 611 1
= 3070 285
imp 3071 89
imp 2873 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3055 3077
imp 3078 89
imp 3069 3079
imp 3080 89
= 122 1
imp 3081 3082
imp 3068 3083
= 339 0
imp 3085 465
= 245 265
imp 3087 89
all 3088
imp 3089 89
* 265 17
+ 3091 1
= 3092 382
imp 3093 89
imp 2929 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3090 3099
imp 3100 89
imp 3086 3101
imp 3102 89
imp 3085 201
+ 428 1
= 3105 382
imp 3106 89
imp 2929 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3090 3112
imp 3113 89
imp 3104 3114
imp 3115 89
imp 3116 114
imp 3103 3117
all 3118
= 476 546
imp 3120 89
imp 474 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 470 3126
imp 3127 89
imp 466 3128
imp 3129 89
= 1842 546
imp 3131 89
imp 474 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 470 3137
imp 3138 89
imp 1841 3139
imp 3140 89
imp 3141 114
imp 3130 3142
all 3143
all 3144
spec 1858 339 2014
spec 3145 122 3146
spec 3119 17 3147
spec 3084 1 3148
mp 3049 3149 2014
+ 358 0
= 3151 339
imp 3152 89
imp 881 3153
imp 3154 89
imp 3050 465
* 339 17
+ 3157 1
= 3158 285
imp 3159 89
imp 2873 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3055 3165
imp 3166 89
imp 3156 3167
imp 3168 89
imp 3029 3169
imp 3074 3103
all 3171
= 699 382
imp 3173 89
imp 698 3174
imp 3175 89
imp 3176 3130
all 3177
all 3178
spec 1620 339 2014
spec 3179 122 3180
spec 3172 1 3181
spec 3170 0 3182
spec 1871 122 2014
mp 2043 3184 2014
mp 881 2014 3185
+ 1316 0
= 3187 1
= 1 1316
* 1 137
= 1318 3190
spec 66 122 2014
spec 3191 1 3192
refl 358
law 3194
subst 3189 358 1421 3193 3195
+ 1421 0
add0 1421
law 3198
+ 1 0
= 3187 3200
refl 3151
law 3202
subst 3201 358 1421 3193 3203
subst 3188 3197 1421 3199 3204
subst 3188 1421 358 3196 3205
subst 3188 358 339 2014 3206
mp 3152 3186 3207
intro 3208
mp 3155 3183 3209
mp 3036 3150 3210
refl 17
law 3212
subst 453 17 1 3211 3213
= 7 3157
imp 3215 89
all 3216
imp 3217 89
spec 56 1 2014
* 51 17
s 3220
+ 3221 1
= 3222 611
imp 3223 89
all 3224
imp 3225 89
imp 118 3226
imp 249 3227
imp 2079 3228
= 227 265
imp 3230 89
all 3231
imp 3232 89
= 3222 428
imp 3234 89
all 3235
imp 3236 89
imp 118 3237
imp 249 3238
imp 3233 3239
all 3240
= 3222 158
imp 3242 89
all 3243
imp 3244 89
imp 118 3245
imp 249 3246
imp 448 3247
all 3248
all 3249
spec 1888 51 2014
spec 3250 122 3251
spec 3241 1 3252
spec 3229 1 3253
mp 2036 2014 2014
intro 3255
intro 3256
mp 2042 2014 3257
intro 3258
dne 3259
mp 2036 3254 3260
= 0 1
imp 3262 89
imp 3263 541
imp 107 3264
spec 220 0 2014
spec 3265 1 3266
spec 107 1 2014
mp 107 3267 3268
= 0 339
imp 541 3263
spec 199 0 2014
spec 3271 339 3272
= 227 1237
imp 3274 89
all 3275
imp 3276 89
spec 2592 339 2593
= 59 1543
imp 3279 89
all 3280
imp 3281 89
= 1 1237
imp 237 3283
imp 3282 3284
all 3285
imp 3286 89
imp 3277 3287
mp 3277 2014 2014
intro 3289
intro 3290
mp 3288 2014 3291
intro 3292
dne 3293
mp 3277 3278 3294
mp 3090 3273 3295
= 1 265
refl 339
law 3298
subst 3297 339 0 2014 3299
mp 3270 3296 3300
intro 3301
= 265 1
= 1318 0
refl 1
law 3305
subst 1864 1 0 2014 3306
mul0 122
law 3308
subst 3304 0 1 3307 3309
subst 3189 358 339 2014 3195
subst 3303 358 0 3310 3311
mp 3085 3302 3312
intro 3313
refl 0
law 3315
subst 201 0 1 2014 3316
mp 201 3314 3317
intro 3318
mp 3263 3269 3319
mp 541 3261 3320
spec 102 1 2014
mp 102 3321 3322
subst 3218 55 1 3219 3323
subst 196 358 339 2014 3324
subst 2929 1 17 3214 3325
mp 2993 3023 3326
imp 464 89
= 430 122
imp 3329 89
all 3330
imp 3331 89
= 579 5
imp 3333 89
all 3334
imp 3335 89
imp 202 3002
imp 3336 3337
spec 1691 339 2014
spec 3338 17 3339
imp 2134 504
all 3341
all 3342
imp 3343 2152
imp 3344 89
imp 3345 89
imp 264 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 2391
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 3332
imp 3332 3359
imp 3361 89
imp 3360 3362
imp 2480 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 3336
imp 3336 3367
imp 3369 89
imp 3368 3370
imp 3371 89
all 3372
imp 3373 89
imp 3090 3374
mp 3373 2014 2014
intro 3376
intro 3377
mp 3375 2014 3378
intro 3379
dne 3380
spec 3372 17 3381
mp 3360 2014 2014
intro 3383
intro 3384
mp 3363 3382 3385
intro 3386
dne 3387
imp 1524 2979
imp 3389 89
spec 3357 5 2014
mp 1524 2014 2014
mp 2978 3392 2014
intro 3393
mp 3390 3391 3394
intro 3395
mp 3359 3388 3396
mp 3332 3340 3397
= 0 17
spec 3271 17 3272
subst 541 1 17 3214 3320
mp 470 3400 3401
subst 453 17 0 2014 3213
mp 3399 3402 3403
intro 3404
mp 3328 3398 3405
mp 2989 3327 3406
mp 2983 2984 3407
intro 3408
mp 2979 2014 3409
intro 3410
gen 3411
mp 462 2014 3412
intro 3413
dne 3414
intro 3415
intro 3416
intro 3417
intro 3418
gen 3419
gen 3420
gen 3421
intro 3422
intro 3423
gen 3424
gen 3425
mp 1927 2970 3426
intro 3427
* 311 17
+ 3429 1
= 3430 158
imp 3431 89
all 3432
imp 3433 89
= 1878 3429
imp 3435 89
all 3436
imp 3437 89
s 1481
+ 3439 1
* 340 122
= 3440 3441
imp 3442 89
all 3443
imp 3444 89
+ 3441 1
= 3446 5
imp 3447 89
all 3448
imp 3449 89
= 3440 5
imp 3451 89
all 3452
imp 3453 89
imp 3450 3454
imp 3445 3455
* 265 137
s 3457
+ 3458 1
= 3459 17
imp 3460 89
all 3461
imp 3462 89
= 3459 5
imp 3464 89
all 3465
imp 3466 89
imp 118 3467
imp 3463 3468
all 3469
* 309 5
s 158
spec 135 3472 2014
spec 3470 3471 3473
spec 3456 70 3474
+ 156 51
+ 3476 1
= 3477 3429
imp 3478 89
all 3479
imp 3480 89
= 1878 3476
imp 3482 89
all 3483
imp 3484 89
+ 1481 51
= 3440 3486
imp 3487 89
all 3488
imp 3489 89
+ 3486 1
= 3491 5
imp 3492 89
all 3493
imp 3494 89
imp 3495 3454
imp 3490 3496
+ 158 51
spec 3470 3498 3473
spec 3497 3471 3499
= 3472 3498
= 1877 1
imp 3502 3454
spec 120 3472 2014
spec 3503 3498 3504
* 5 122
+ 51 3506
= 1 3476
= 3476 1
+ 3506 51
+ 1447 1
+ 1 1447
= 3511 3512
spec 15 3506 2014
spec 3513 51 3514
+ 1 51
= 3476 3516
spec 3191 5 3192
refl 3498
law 3519
subst 3517 158 3506 3518 3520
subst 3509 3510 3507 3515 3521
subst 3508 3498 3507 3522 3520
s 3506
+ 1447 51
= 1 3525
= 3525 1
+ 3506 0
s 3528
+ 1447 0
s 3530
= 3531 203
add0 3506
law 3533
refl 3529
law 3535
subst 3532 3528 3506 3534 3536
addS 3506 0
law 3538
subst 3527 3529 3524 3537 3539
refl 3510
law 3541
subst 3526 3510 3524 3540 3542
= 1877 203
refl 3472
law 3545
subst 3544 158 3506 3518 3546
subst 3502 3524 3510 3543 3547
subst 3502 3510 3507 3515 3548
subst 3502 3507 3498 3523 3549
mp 3501 3505 3550
mp 3485 3500 3551
+ 156 17
+ 3553 1
= 3554 3429
imp 3555 89
all 3556
imp 3557 89
= 3477 3553
imp 3559 89
all 3560
imp 3561 89
+ 1481 122
= 3491 3563
imp 3564 89
all 3565
imp 3566 89
+ 3563 1
= 3568 5
imp 3569 89
all 3570
imp 3571 89
imp 3572 3495
imp 3567 3573
+ 3457 51
+ 3575 1
= 3576 17
imp 3577 89
all 3578
imp 3579 89
= 3576 5
imp 3581 89
all 3582
imp 3583 89
imp 118 3584
imp 3580 3585
all 3586
+ 158 5
spec 135 3498 2014
spec 3587 3588 3589
spec 3574 3471 3590
= 157 156
imp 3592 89
all 3593
imp 3594 89
+ 1481 1
= 3596 1481
imp 3597 89
all 3598
imp 3599 89
+ 1481 5
= 3491 3601
imp 3602 89
all 3603
imp 3604 89
imp 541 3605
imp 3600 3606
+ 3457 1
= 3608 3457
imp 3609 89
all 3610
imp 3611 89
+ 3457 17
+ 3613 1
+ 3457 5
= 3614 3615
imp 3616 89
all 3617
imp 3618 89
imp 118 3619
imp 3612 3620
all 3621
* 285 339
+ 3623 1
= 3624 122
imp 3625 89
all 3626
imp 3627 89
+ 3623 17
+ 3629 1
= 3630 145
imp 3631 89
all 3632
imp 3633 89
imp 118 3634
imp 3628 3635
all 3636
all 3637
spec 154 158 2014
spec 3638 158 3639
spec 3622 51 3640
spec 3607 5 3641
spec 102 158 2014
mp 3595 3642 3643
mp 249 3644 2014
mp 3562 3591 3645
= 3588 3471
= 3553 1
imp 3648 3572
spec 120 3588 2014
spec 3649 3471 3650
+ 5 3506
= 1 3429
= 3429 1
+ 51 122
* 3655 5
+ 51 137
* 3657 17
= 3658 1
+ 250 158
+ 3220 156
= 3661 1
+ 5 158
+ 17 156
= 3664 25
refl 3663
law 3666
subst 3665 158 3506 3518 3667
+ 1 156
= 3661 3669
spec 56 5 2014
refl 3660
law 3672
subst 3670 250 5 3671 3673
subst 3662 3663 3652 3668 3674
* 3657 1
+ 55 1318
= 3676 3677
+ 51 5
* 3679 1
+ 55 59
= 3680 3681
all 3682
spec 80 51 2014
spec 3683 122 3684
spec 3678 5 3685
subst 3659 3660 3652 3675 3686
* 1 17
= 3429 3688
= 311 1
+ 122 51
+ 1 137
= 138 3692
spec 15 122 2014
spec 3693 51 3694
+ 137 51
= 1 3696
= 3696 1
+ 122 0
s 3699
+ 137 0
s 3701
= 3702 203
add0 122
law 3704
refl 3700
law 3706
subst 3703 3699 122 3705 3707
addS 122 0
law 3709
subst 3698 3700 309 3708 3710
refl 3691
law 3712
subst 3697 3691 309 3711 3713
subst 3690 3691 3655 3695 3714
refl 3471
law 3716
subst 3689 309 3655 3715 3717
subst 3654 3656 3652 3687 3718
subst 3653 3471 3652 3719 3717
+ 3506 5
spec 3513 5 3514
= 3553 42
refl 3588
law 3724
subst 3723 158 3506 3518 3725
subst 3648 3721 3652 3722 3726
subst 3648 3652 3471 3720 3727
mp 3647 3651 3728
mp 3558 3646 3729
mp 3481 3552 3730
mp 3438 3475 3731
= 3009 137
imp 3733 89
all 3734
imp 3735 89
= 3446 1316
imp 3737 89
all 3738
imp 3739 89
imp 131 3740
imp 3736 3741
+ 1237 1
= 3743 339
imp 3744 89
all 3745
imp 3746 89
* 1237 17
+ 3748 1
= 3749 611
imp 3750 89
all 3751
imp 3752 89
imp 118 3753
imp 3747 3754
all 3755
+ 1543 1
= 3757 122
imp 3758 89
all 3759
imp 3760 89
* 1543 17
+ 3762 1
= 3763 158
imp 3764 89
all 3765
imp 3766 89
imp 118 3767
imp 3761 3768
all 3769
all 3770
spec 167 309 2014
spec 3771 17 3772
spec 3756 5 3773
spec 3742 1 3774
mp 1876 3775 2014
mp 118 3776 2014
mp 3434 3732 3777
intro 3778
intro 3779
intro 3780
gen 3781
gen 3782
gen 3783
gen 3784
mp 1889 3428 3785
intro 3786
= 245 226
imp 3788 89
all 3789
imp 3790 89
imp 1863 541
imp 3791 3792
imp 118 541
imp 249 3794
all 3795
spec 135 51 2014
spec 3796 226 3797
spec 3793 1 3798
spec 112 51 2014
mp 3791 3799 3800
mp 1863 2014 2014
intro 3802
intro 3803
mp 1869 2014 3804
intro 3805
dne 3806
mp 1863 3801 3807
intro 3808
gen 3809
mp 1872 3787 3810
intro 3811
mp 639 2014 2014
intro 3813
intro 3814
mp 641 2014 3815
intro 3816
dne 3817
imp 3399 89
= 2 122
imp 3820 89
all 3821
imp 3822 89
spec 3265 17 3266
spec 107 17 2014
mp 3823 3824 3825
subst 201 0 17 2014 3316
mp 464 2014 3827
intro 3828
mp 3819 3826 3829
mp 470 3818 3830
= 157 339
imp 3832 89
imp 1645 3833
imp 3834 89
imp 3835 89
all 3836
imp 3024 465
imp 3837 89
imp 881 3839
imp 3840 89
imp 3838 3841
mp 3840 2014 2014
intro 3843
intro 3844
mp 3842 2014 3845
intro 3846
dne 3847
= 0 122
imp 3849 89
= 2 137
imp 3851 89
all 3852
imp 3853 89
spec 3265 122 3266
spec 107 122 2014
mp 3854 3855 3856
subst 201 0 122 2014 3316
mp 3024 2014 3858
intro 3859
mp 3850 3857 3860
mp 881 3848 3861
= 122 17
imp 3863 197
+ 1636 5
= 3865 339
imp 3866 89
imp 1016 3867
imp 3868 89
+ 3056 17
= 3870 265
imp 3871 89
imp 2993 3872
imp 3873 89
= 3596 265
imp 3875 89
imp 2873 3876
imp 3877 89
= 137 122
imp 3879 1653
imp 3880 89
imp 3878 3881
imp 3874 3882
* 265 339
+ 3884 122
= 3885 285
imp 3886 89
imp 2997 3887
imp 3888 89
= 3105 285
imp 3890 89
imp 2929 3891
imp 3892 89
= 339 5
imp 3082 89
imp 3894 3895
imp 3896 89
imp 3893 3897
imp 3889 3898
all 3899
= 310 382
imp 3901 89
all 3902
imp 3903 89
* 285 265
+ 3905 17
= 3906 382
imp 3907 89
imp 3904 3908
imp 3909 89
= 7 382
imp 3911 89
all 3912
imp 3913 89
+ 577 1
= 3915 382
imp 3916 89
imp 3914 3917
imp 3918 89
= 265 5
imp 3920 1653
imp 3921 89
imp 3919 3922
imp 3910 3923
all 3924
all 3925
= 310 546
imp 3927 89
all 3928
imp 3929 89
* 382 122
+ 3931 17
= 3932 546
imp 3933 89
imp 3930 3934
imp 3935 89
= 7 546
imp 3937 89
all 3938
imp 3939 89
+ 519 1
= 3941 546
imp 3942 89
imp 3940 3943
imp 3944 89
imp 3945 1655
imp 3936 3946
all 3947
all 3948
all 3949
= 1637 488
imp 3951 89
imp 1635 3952
imp 3953 89
= 1646 488
imp 3955 89
imp 1645 3956
imp 3957 89
imp 3958 1655
imp 3954 3959
all 3960
all 3961
all 3962
all 3963
spec 1662 339 2014
spec 3964 137 3965
spec 3950 122 3966
spec 3926 5 3967
spec 3900 17 3968
spec 3883 1 3969
mp 3869 3970 2014
mp 3835 3971 2014
mp 3863 2014 2014
intro 3973
intro 3974
mp 3864 3972 3975
intro 3976
dne 3977
intro 3978
mp 3832 2014 2014
intro 3980
intro 3981
mp 3834 2014 3982
intro 3983
dne 3984
mp 3832 3979 3985
intro 3986
mp 1645 2014 2014
intro 3988
intro 3989
mp 3834 2014 3990
intro 3991
dne 3992
mp 1645 3987 3993
intro 3994
mp 3835 3995 2014
mp 3863 2014 3996
intro 3997
gen 3998
mp 3837 3862 3999
intro 4000
dne 4001
intro 4002
mp 632 2014 2014
intro 4004
intro 4005
mp 634 2014 4006
intro 4007
dne 4008
mp 632 4003 4009
intro 4010
mp 474 2014 2014
intro 4012
intro 4013
mp 634 2014 4014
intro 4015
dne 4016
mp 474 4011 4017
intro 4018
mp 635 4019 2014
mp 37 2014 4020
intro 4021
gen 4022
mp 637 3831 4023
intro 4024
dne 4025
mp 114 2014 4026
intro 4027
mp 1841 2014 2014
intro 4029
intro 4030
mp 1852 2014 4031
intro 4032
dne 4033
mp 464 4034 2014
subst 1864 1 0 4035 3306
mp 466 2014 2014
intro 4037
intro 4038
mp 641 2014 4039
intro 4040
dne 4041
mp 464 4042 2014
subst 1652 0 1 4036 4043
mp 114 2014 4044
intro 4045
mp 3328 4028 4046
intro 4047
dne 4048
intro 4049
intro 4050
gen 4051
gen 4052
gen 4053
gen 4054
mp 1859 3812 4055
intro 4056
spec 668 1 2014
mp 376 4058 2014
mp 609 4059 2014
mp 665 4060 2014
mp 244 4061 2014
imp 2291 89
imp 680 4063
imp 4064 89
imp 4065 89
imp 541 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
= 178 0
imp 4072 1864
= 245 309
imp 4074 89
all 4075
imp 4076 89
imp 4077 689
imp 4078 89
imp 4073 4079
imp 4080 89
imp 4081 89
all 4082
spec 752 1 2014
spec 751 6 4084
imp 2672 89
imp 2193 4086
imp 4087 89
imp 4088 89
imp 541 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
spec 4092 1 2014
imp 2021 89
all 4096
spec 208 17 2014
mp 470 3400 2601
mp 3399 4099 3403
intro 4100
mp 3328 4098 4101
imp 2329 305
all 4103
all 4104
imp 4105 2347
imp 4106 89
imp 4107 89
imp 264 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 1916
imp 4117 89
imp 4118 89
all 4119
= 1318 137
imp 4121 89
all 4122
imp 4123 89
imp 4120 89
imp 4125 4124
imp 4124 4125
imp 4127 89
imp 4126 4128
imp 1601 2663
imp 2663 1601
imp 4131 89
imp 4130 4132
imp 4133 89
all 4134
imp 4135 89
imp 881 4136
mp 4135 2014 2014
intro 4138
intro 4139
mp 4137 2014 4140
intro 4141
dne 4142
spec 4134 122 4143
mp 4127 2014 2014
intro 4145
intro 4146
mp 4129 4144 4147
intro 4148
dne 4149
spec 92 122 2014
mp 4124 4150 4151
= 0 51
= 245 51
imp 4154 89
all 4155
imp 4156 89
spec 3271 51 3272
spec 675 0 2014
mp 4157 4158 4159
= 227 340
imp 4161 89
all 4162
imp 4163 89
= 245 340
imp 4165 89
all 4166
imp 4167 89
+ 0 1905
= 4169 1908
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
+ 0 1544
+ 17 1546
= 4177 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
= 245 1237
imp 4186 89
all 4187
imp 4188 89
imp 2550 3262
imp 4189 4190
imp 4185 4191
+ 122 2380
+ 17 2382
= 4193 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
= 179 1543
imp 4202 89
all 4203
imp 4204 89
= 7 1543
imp 4206 89
all 4207
imp 4208 89
imp 4209 114
imp 4205 4210
imp 4201 4211
all 4212
spec 1789 311 2014
spec 4213 0 4214
spec 4192 51 4215
imp 4205 1806
all 4217
all 4218
s 340
* 4220 5
s 4221
= 310 4222
imp 4223 89
all 4224
imp 4225 89
* 1 4222
+ 4227 122
= 17 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4226 4233
imp 4234 89
imp 4235 89
imp 4219 4236
imp 4237 89
imp 4238 89
imp 264 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 201
spec 1822 5 2014
spec 4248 1 4249
imp 1016 1806
all 4251
all 4252
s 3471
= 1064 4254
imp 4255 89
all 4256
imp 4257 89
* 1 4254
+ 4259 137
= 17 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4258 4265
imp 4266 89
imp 4267 89
imp 4253 4268
imp 4269 89
imp 4270 89
imp 264 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
= 179 488
imp 4280 89
all 4281
imp 4282 89
imp 4283 773
all 4284
all 4285
s 2380
= 1064 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 137
= 17 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
imp 4300 89
imp 4286 4301
imp 4302 89
imp 4303 89
imp 264 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
subst 4312 17 0 2014 2014
subst 4279 137 6 2014 4313
mp 1820 4250 4314
subst 1554 1 0 4315 2014
mp 4176 4216 4316
spec 675 137 2014
mp 4168 4317 4318
= 59 1237
imp 4320 89
all 4321
imp 4322 89
= 1 340
imp 237 4324
imp 4323 4325
all 4326
imp 4327 89
imp 4164 4328
mp 4164 2014 2014
intro 4330
intro 4331
mp 4329 2014 4332
intro 4333
dne 4334
mp 4164 4319 4335
mp 4153 4160 4336
intro 4337
mp 1915 2014 2014
intro 4339
intro 4340
mp 4117 2014 4341
intro 4342
dne 4343
mp 1915 4338 4344
intro 4345
mp 4116 2014 2014
intro 4347
intro 4348
mp 4117 2014 4349
intro 4350
dne 4351
mp 4116 4346 4352
intro 4353
mp 4118 4354 2014
mp 89 2014 4355
intro 4356
gen 4357
mp 4120 4152 4358
intro 4359
dne 4360
mp 89 2014 4361
intro 4362
gen 4363
mp 4097 4102 4364
intro 4365
dne 4366
intro 4367
mp 201 4368 3317
intro 4369
mp 3263 3269 4370
mp 541 2014 4371
mp 4078 2014 2014
intro 4373
intro 4374
mp 4080 2014 4375
intro 4376
dne 4377
spec 675 17 2014
mp 4077 4378 4379
mp 680 2014 2014
intro 4381
intro 4382
mp 688 4380 4383
intro 4384
dne 4385
mp 680 2014 4386
mp 2291 4387 2014
intro 4388
mp 4065 4372 4389
intro 4390
mp 4068 4095 4391
intro 4392
intro 4393
+ 122 1071
= 1949 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 2392 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 1564
imp 1564 4406
imp 4408 89
imp 4407 4409
imp 4410 89
all 4411
imp 4412 89
imp 541 4413
imp 4414 89
+ 122 1905
+ 339 1907
= 4416 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 2673 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 1564
imp 1564 4428
imp 4430 89
imp 4429 4431
imp 4432 89
all 4433
imp 4434 89
imp 541 4435
imp 4436 89
imp 4424 4437
imp 4415 4438
all 4439
imp 576 2479
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 1564
imp 1564 4445
imp 4447 89
imp 4446 4448
imp 4449 89
all 4450
imp 4451 89
imp 541 4452
imp 4453 89
= 2971 2194
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 1596 2479
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 1564
imp 1564 4466
imp 4468 89
imp 4467 4469
imp 4470 89
all 4471
imp 4472 89
imp 541 4473
imp 4474 89
imp 4461 4475
imp 4454 4476
all 4477
all 4478
spec 1615 17 2014
spec 4479 5 4480
spec 4440 1 4481
spec 1612 17 4482
mp 2639 4483 2014
= 309 0
imp 4485 731
= 245 311
imp 4487 89
all 4488
imp 4489 89
+ 1071 5
= 4491 122
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 2193 4496
imp 4497 89
imp 4490 4498
imp 4499 89
imp 4486 4500
imp 4501 89
= 342 1575
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4502 4509
imp 465 453
= 737 137
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 736 4516
imp 4517 89
imp 249 4518
imp 4519 89
imp 4511 4520
imp 4521 89
+ 339 358
= 1386 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4522 4530
all 4531
spec 1687 5 2014
spec 4532 178 4533
spec 4510 1 4534
mp 4081 4535 2014
mp 4402 4484 4536
mp 2291 4394 4537
mp 4094 2014 4538
intro 4539
gen 4540
mp 4083 4085 4541
intro 4542
dne 4543
mp 4071 2014 4544
intro 4545
gen 4546
mp 373 4062 4547
intro 4548
dne 4549
intro 4550
intro 4551
intro 4552
intro 4553
gen 4554
mp 1840 4057 4555
intro 4556
imp 381 1806
all 4558
all 4559
imp 4560 416
imp 4561 89
imp 4562 89
imp 264 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
* 1 0
= 5 4572
imp 4573 89
imp 4571 4574
imp 4575 89
imp 4576 89
all 4577
imp 2134 1806
all 4579
all 4580
imp 4581 2152
imp 4582 89
imp 4583 89
imp 264 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 4574
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4247 4597
imp 4578 89
imp 1820 4599
all 4600
spec 1431 0 2014
spec 4601 5 4602
spec 4598 1 4603
mp 1820 4604 2014
mul0 1
law 4606
subst 1652 4572 0 4607 2014
intro 4608
mp 4573 2014 2014
intro 4610
intro 4611
mp 4575 2014 4612
intro 4613
dne 4614
mp 4573 4609 4615
intro 4616
mp 4571 2014 2014
intro 4618
intro 4619
mp 4575 2014 4620
intro 4621
dne 4622
mp 4571 4617 4623
intro 4624
mp 4576 4625 2014
mp 465 2014 4626
intro 4627
gen 4628
mp 4578 4605 4629
intro 4630
dne 4631
intro 4632
gen 4633
gen 4634
mp 1823 4557 4635
intro 4636
imp 823 1652
imp 131 4638
spec 224 5 2014
spec 4639 1 4640
+ 5 137
= 310 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 131
imp 1309 4647
+ 5 339
= 179 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 118
imp 1480 4654
all 4655
spec 1783 17 2014
spec 4656 5 4657
spec 4648 1 4658
mp 1326 4659 2014
= 123 1775
imp 4661 89
all 4662
imp 4663 89
= 310 137
imp 4665 89
all 4666
imp 4667 89
= 310 5
imp 4669 89
all 4670
imp 4671 89
imp 1135 4672
imp 4668 4673
= 1064 17
imp 4675 89
all 4676
imp 4677 89
imp 118 3006
imp 4678 4679
all 4680
spec 135 6 2014
spec 4681 17 4682
spec 4674 42 4683
mp 1219 4684 2014
= 25 42
spec 4662 1 2014
+ 1 122
= 123 4688
spec 15 17 2014
spec 4689 1 4690
mp 4686 4687 4691
intro 4692
mp 4664 4685 4693
mp 1779 4660 4694
mp 118 4641 4695
= 7 1726
imp 4697 89
all 4698
imp 4699 89
= 179 4642
imp 4701 89
all 4702
imp 4703 89
imp 4704 118
imp 1302 4705
spec 4656 1 4657
spec 4706 5 4707
+ 137 613
= 612 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 1309 4716
+ 122 430
= 429 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 1480 4725
all 4726
spec 1338 17 2014
spec 4727 5 4728
spec 4717 1 4729
mp 1326 4730 2014
mp 1335 4708 4731
= 123 1726
imp 4733 89
all 4734
imp 4735 89
imp 1135 196
imp 545 4737
+ 5 17
= 310 17
imp 4740 89
all 4741
imp 4742 89
imp 118 4672
imp 4743 4744
all 4745
spec 135 203 2014
spec 4746 17 4747
spec 4738 4739 4748
mp 698 4749 2014
= 18 4739
spec 4734 5 2014
spec 4689 5 4690
mp 4751 4752 4753
intro 4754
mp 4736 4750 4755
mp 4700 4732 4756
mp 214 4696 4757
intro 4758
intro 4759
intro 4760
gen 4761
gen 4762
gen 4763
mp 1790 4637 4764
intro 4765
= 179 17
imp 4767 89
all 4768
imp 4769 89
spec 191 5 2014
+ 1775 1
= 4772 17
imp 4773 89
all 4774
imp 4775 89
= 310 1724
imp 4777 89
all 4778
imp 4779 89
+ 1724 1
= 4781 5
imp 4782 89
all 4783
imp 4784 89
imp 4785 4672
imp 4780 4786
spec 4681 42 4682
spec 4787 5 4788
mp 1779 4789 2014
imp 196 4785
imp 1302 4791
+ 17 339
+ 4793 1
= 4794 5
imp 4795 89
all 4796
imp 4797 89
imp 196 4798
imp 1480 4799
all 4800
spec 1773 17 2014
spec 4801 1 4802
spec 4792 5 4803
mp 1335 4804 4731
imp 831 698
spec 1062 5 2014
spec 4806 1 4807
mp 210 4808 2014
mp 736 4805 4809
mp 4776 4790 4810
mp 4770 4771 4811
intro 4812
dne 4813
intro 4814
intro 4815
gen 4816
gen 4817
gen 4818
mp 1784 4766 4819
intro 4820
= 25 178
imp 4822 89
all 4823
imp 4824 89
= 123 309
imp 4826 89
all 4827
imp 4828 89
imp 4672 131
imp 4829 4830
= 138 17
imp 4832 89
all 4833
imp 4834 89
imp 118 1135
imp 4835 4836
all 4837
spec 135 5 2014
spec 4838 6 4839
spec 4831 1 4840
spec 112 5 2014
mp 4825 4841 4842
mp 196 4843 2014
+ 122 137
+ 4845 1
= 4846 17
imp 4847 89
all 4848
imp 4849 89
= 169 17
imp 4851 89
all 4852
imp 4853 89
= 4846 145
imp 4855 89
all 4856
imp 4857 89
+ 137 339
+ 4859 1
= 4860 143
imp 4861 89
all 4862
imp 4863 89
= 144 5
imp 4865 89
all 4866
imp 4867 89
= 4860 5
imp 4869 89
all 4870
imp 4871 89
imp 4868 4872
imp 4864 4873
+ 339 265
+ 4875 1
= 4876 17
imp 4877 89
all 4878
imp 4879 89
= 4876 5
imp 4881 89
all 4882
imp 4883 89
imp 118 4884
imp 4880 4885
all 4886
spec 135 1726 2014
spec 4887 25 4888
spec 4874 5 4889
= 123 122
imp 4891 89
all 4892
imp 4893 89
= 138 137
imp 4895 89
all 4896
imp 4897 89
+ 339 1
= 4899 5
imp 4900 89
all 4901
imp 4902 89
+ 137 5
= 4860 4904
imp 4905 89
all 4906
imp 4907 89
imp 4903 4908
imp 4898 4909
= 4899 339
imp 4911 89
all 4912
imp 4913 89
+ 339 17
+ 4915 1
= 4916 988
imp 4917 89
all 4918
imp 4919 89
imp 118 4920
imp 4914 4921
all 4922
+ 265 17
+ 4924 1
= 4925 145
imp 4926 89
all 4927
imp 4928 89
imp 118 4929
imp 2989 4930
all 4931
all 4932
spec 154 17 2014
spec 4933 17 4934
spec 4923 122 4935
spec 4910 1 4936
spec 102 17 2014
mp 4894 4937 4938
imp 202 4903
imp 2663 4940
spec 1691 122 2014
spec 4941 1 4942
+ 143 613
= 1285 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 2282
imp 2282 4951
imp 4953 89
imp 4952 4954
+ 4915 430
= 1463 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 2663
imp 2663 4963
imp 4965 89
imp 4964 4966
imp 4967 89
+ 1748 579
= 1525 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
= 430 5
imp 4977 89
all 4978
imp 4979 89
imp 4976 4980
imp 4980 4976
imp 4982 89
imp 4981 4983
imp 4984 89
all 4985
spec 1763 122 2014
spec 4986 17 4987
spec 4968 1 4988
mp 4952 2014 2014
intro 4990
intro 4991
mp 4955 4989 4992
intro 4993
dne 4994
= 1463 1473
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
= 1 145
refl 25
law 5004
subst 5003 25 5 2014 5005
subst 5002 5 25 5006 2014
mp 4951 4995 5007
mp 2282 4943 5008
mp 202 5009 2014
mp 1135 4939 5010
mp 4858 4890 5011
= 145 1
imp 5013 4868
spec 120 25 2014
spec 5014 5 5015
mp 115 5016 2014
mp 4854 5012 5017
intro 5018
imp 3006 3895
spec 199 17 2014
spec 5020 5 5021
mp 4743 5022 2014
+ 17 0
= 3699 1
= 3699 123
refl 5024
law 5027
subst 5026 0 1 3307 5028
subst 5025 25 5 2014 5029
= 1 3699
add0 17
law 5032
subst 5031 5024 17 5033 5028
subst 3082 5024 5 5030 5034
mp 37 5023 5035
intro 5036
mp 202 5019 5037
mp 4850 2014 5038
intro 5039
gen 5040
mp 117 4844 5041
intro 5042
dne 5043
intro 5044
intro 5045
gen 5046
gen 5047
gen 5048
mp 1774 4821 5049
intro 5050
+ 0 1318
= 1327 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
+ 0 613
= 612 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 2282
spec 1722 17 2014
spec 5068 1 5069
+ 1748 1316
+ 3699 1318
= 5071 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
+ 1726 611
+ 5024 613
= 5080 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
= 1294 5060
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5088 5095
+ 1724 428
+ 1726 430
= 5097 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
+ 137 428
= 5106 4718
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5105 5113
all 5114
+ 1724 577
+ 1726 579
= 5116 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
+ 137 577
+ 122 579
= 5125 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5124 5133
all 5134
all 5135
spec 1738 17 2014
spec 5136 1 5137
spec 5115 0 5138
spec 5096 5 5139
+ 137 122
+ 5141 611
= 5142 1295
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
+ 5 0
= 1 5024
add0 5
law 5152
refl 5150
law 5154
subst 5151 5150 5 5153 5155
refl 8
law 5157
spec 4717 8 4729
mp 1756 5159 2014
subst 4716 8 8 5158 5160
subst 5149 5 5150 5156 5161
mp 5079 5140 5162
mp 5059 5070 5163
intro 5164
mp 1757 2014 5165
= 5071 1328
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
+ 5141 613
= 612 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5149 5181
spec 4727 8 4728
spec 5182 5 5183
+ 3701 613
= 612 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5095 5088
imp 5113 5105
all 5194
imp 5133 5124
all 5196
all 5197
spec 1743 17 2014
spec 5198 1 5199
spec 5195 0 5200
spec 5193 5 5201
imp 2282 5067
spec 1746 17 2014
spec 5203 1 5204
mp 362 5205 2014
mp 5059 5202 5206
subst 5192 8 8 5158 5207
subst 5149 5150 5 5153 5208
mp 5173 5184 5209
intro 5210
mp 1758 5166 5211
intro 5212
gen 5213
gen 5214
gen 5215
mp 1764 5051 5216
intro 5217
= 1317 5052
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
* 122 0
+ 17 5226
= 5227 1713
imp 5228 89
all 5229
imp 5230 89
spec 5223 0 2014
* 17 0
+ 5 5233
+ 0 70
= 5234 5235
spec 5229 1 2014
= 5227 1
= 158 1
+ 0 158
= 1 5240
= 5240 1
+ 0 3688
spec 3 3688 2014
= 5240 2
= 358 1421
spec 66 17 2014
spec 5246 1 5247
refl 5235
law 5249
subst 5245 70 3688 5248 5250
subst 5242 5243 3688 5244 5251
subst 5241 5235 3688 5252 5250
subst 5239 3688 5235 5253 5248
= 1 158
refl 70
law 5256
subst 5255 70 5 2014 5257
subst 1652 70 5235 5254 5258
= 5227 25
mul0 17
law 5261
refl 5234
law 5263
subst 5260 5233 0 5262 5264
subst 5238 5150 5 5153 5265
subst 5238 5 5235 5259 5266
mp 5236 5237 5267
intro 5268
mp 5231 5232 5269
intro 5270
mp 5225 2014 5271
intro 5272
gen 5273
mp 1563 2014 5274
intro 5275
dne 5276
intro 5277
gen 5278
gen 5279
mp 1747 5218 5280
intro 5281
+ 122 339
+ 5283 428
+ 4845 430
= 5284 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
+ 137 265
+ 5293 577
+ 4859 579
= 5294 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
+ 5283 3091
= 5303 5285
imp 5304 89
all 5305
imp 5306 89
spec 5300 5 2014
spec 5305 1 2014
= 5303 1
+ 17 1285
+ 339 3091
+ 122 5312
= 5313 1
+ 17 1286
+ 122 5106
= 5316 1
* 1 339
+ 5318 1726
+ 4845 428
= 1 5320
= 5320 1
+ 1726 5318
+ 4845 1340
= 5324 1
+ 5318 122
+ 17 5326
+ 1340 1
+ 122 5328
+ 1340 123
= 5329 5330
+ 137 8
+ 5 138
= 5332 5333
all 5334
spec 34 17 2014
spec 5335 5318 5336
spec 5331 122 5337
+ 122 5318
+ 17 5339
+ 137 1340
+ 122 5341
= 5342 123
spec 3693 5318 3694
refl 5340
law 5345
subst 5343 5339 5326 5344 5346
+ 122 138
= 4846 5348
+ 4904 1
= 5350 5332
all 5351
spec 23 17 2014
spec 5352 122 5353
spec 5349 5318 5354
subst 5325 5340 5327 5347 5355
subst 5325 5327 5319 5338 5356
= 5320 4846
* 1 265
= 430 5359
spec 66 339 2014
spec 5360 1 5361
refl 1727
law 5363
subst 5358 613 5318 5362 5364
subst 5322 5323 5319 5357 5365
subst 5321 1727 5319 5366 5364
= 5316 123
= 5106 1
= 5106 138
refl 1286
law 5371
subst 5370 613 5318 5362 5372
subst 5369 5339 5326 5344 5373
refl 5315
law 5375
subst 5368 1286 5326 5374 5376
subst 5317 5327 5319 5338 5377
subst 5317 5319 1727 5367 5378
= 5313 123
refl 5311
law 5381
subst 5380 1285 1286 2014 5382
subst 5314 5315 1727 5379 5383
+ 758 1724
= 1 5313
+ 758 137
+ 17 5387
* 17 265
+ 5389 1
+ 122 5390
+ 5389 123
= 5391 5392
spec 5335 758 5336
spec 5393 137 5394
= 5312 1
+ 137 758
+ 1 339
= 4899 5398
spec 15 137 2014
spec 5399 758 5400
= 5312 4899
spec 5360 5 5361
refl 1285
law 5404
subst 5402 611 758 5403 5405
subst 5396 5397 5387 5401 5406
subst 5380 1285 5387 5407 5382
subst 5314 5388 5385 5395 5408
subst 5386 5311 5385 5409 5382
+ 1724 758
+ 5283 5389
= 5412 1
+ 17 5397
+ 339 5389
+ 122 5415
= 5416 123
refl 5414
law 5418
subst 5417 5397 5387 5401 5419
+ 5283 1
+ 122 4899
= 5421 5422
spec 5352 137 5353
spec 5423 758 5424
subst 5413 5414 5388 5420 5425
subst 5413 5388 5385 5395 5426
= 5303 5421
refl 1725
law 5429
subst 5428 611 758 5403 5430
subst 5310 5411 5385 5427 5431
subst 5310 5385 5311 5410 5432
subst 5310 5311 1727 5384 5433
mp 1728 5309 5434
intro 5435
mp 5307 5308 5436
intro 5437
mp 5302 2014 5438
intro 5439
gen 5440
mp 1289 2014 5441
intro 5442
dne 5443
mp 5292 2014 5444
intro 5445
gen 5446
mp 1292 2014 5447
intro 5448
dne 5449
intro 5450
gen 5451
gen 5452
gen 5453
gen 5454
mp 1744 5282 5455
intro 5456
+ 265 577
+ 339 579
= 5458 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
= 5312 1464
imp 5467 89
all 5468
imp 5469 89
spec 5464 5 2014
spec 5468 1 2014
= 5311 5315
+ 1 5312
+ 1 5106
= 5474 5475
= 5312 5106
imp 5476 5477
* 285 122
+ 265 5479
+ 1 5480
= 5481 13
= 5480 5
imp 5482 5483
all 5484
spec 46 1285 2014
spec 5485 1286 5486
spec 5478 17 5487
= 1 5316
subst 5489 5315 5319 5378 5376
subst 5322 5319 5315 5490 5366
subst 5310 1727 5315 5491 2014
= 1 5303
subst 5493 1725 5385 5432 5430
subst 5314 5385 1725 5494 5409
subst 5314 1725 5315 5492 5495
mp 5473 5488 5496
mp 1287 5472 5497
intro 5498
mp 5470 5471 5499
intro 5500
mp 5466 2014 5501
intro 5502
gen 5503
mp 1730 2014 5504
intro 5505
dne 5506
mp 1471 2014 5507
intro 5508
gen 5509
mp 1733 2014 5510
intro 5511
dne 5512
intro 5513
gen 5514
gen 5515
gen 5516
gen 5517
mp 1739 5457 5518
intro 5519
= 1318 122
imp 5521 89
all 5522
imp 5523 89
+ 122 156
= 1318 5525
imp 5526 89
all 5527
imp 5528 89
= 1318 156
imp 5530 89
all 5531
imp 5532 89
= 613 4904
imp 5534 89
all 5535
imp 5536 89
= 613 137
imp 5538 89
all 5539
imp 5540 89
imp 5537 5541
imp 2663 5542
= 430 18
imp 5544 89
all 5545
imp 5546 89
= 430 17
imp 5548 89
all 5549
imp 5550 89
imp 5547 5551
imp 4980 5552
all 5553
spec 1711 122 2014
spec 5554 17 5555
spec 5543 158 5556
= 158 158
spec 5531 5 2014
refl 158
law 5560
mp 5558 5559 5561
intro 5562
mp 5533 5557 5563
= 358 1386
spec 5527 1 2014
= 1316 1
= 1 5525
refl 1386
law 5569
subst 5568 1386 1713 2014 5570
+ 0 1316
= 1 5572
= 5572 1
+ 0 1421
spec 3 1421 2014
= 5572 2
refl 1713
law 5578
subst 5577 358 1421 3193 5579
subst 5574 5575 1421 5576 5580
subst 5573 1713 1421 5581 5579
subst 5567 1421 1713 5582 3193
subst 5567 1713 1386 5571 5583
mp 5565 5566 5584
intro 5585
mp 5529 5564 5586
mp 5524 2014 5587
intro 5588
gen 5589
mp 1716 2014 5590
intro 5591
dne 5592
mp 801 2014 5593
intro 5594
gen 5595
mp 1719 2014 5596
intro 5597
dne 5598
intro 5599
gen 5600
gen 5601
mp 1723 5520 5602
intro 5603
= 358 4739
imp 5605 89
all 5606
imp 5607 89
= 1318 17
imp 5609 89
all 5610
imp 5611 89
= 1318 18
imp 5613 89
all 5614
imp 5615 89
imp 5616 2282
imp 5612 5617
= 613 17
imp 5619 89
all 5620
imp 5621 89
= 613 18
imp 5623 89
all 5624
imp 5625 89
imp 5626 2663
imp 5622 5627
all 5628
spec 1706 17 2014
spec 5629 1 5630
spec 5618 5 5631
mp 362 5632 2014
spec 15 5 2014
spec 4686 1 5634
subst 2282 8 13 5635 2014
mp 5608 5633 5636
intro 5637
intro 5638
gen 5639
gen 5640
gen 5641
mp 1712 5604 5642
intro 5643
= 1318 1748
imp 5645 89
all 5646
= 613 122
imp 5648 89
all 5649
imp 5650 89
+ 5141 1
= 5652 137
imp 5653 89
all 5654
imp 5655 89
spec 97 137 2014
subst 4980 0 17 3403 5657
intro 5658
= 123 0
imp 5660 89
all 5661
imp 5662 89
spec 1697 17 2014
+ 0 137
= 4846 5665
imp 5666 89
all 5667
imp 5668 89
+ 0 5
= 5350 5670
imp 5671 89
all 5672
imp 5673 89
= 138 0
imp 5675 89
all 5676
imp 5677 89
imp 5674 5678
+ 988 1
= 5680 18
imp 5681 89
all 5682
imp 5683 89
= 4899 17
imp 5685 89
all 5686
imp 5687 89
imp 5684 5688
all 5689
spec 176 17 2014
spec 5690 0 5691
spec 5679 122 5692
= 5652 5665
imp 5694 89
all 5695
imp 5696 89
= 4846 5141
imp 5698 89
all 5699
imp 5700 89
+ 339 137
= 4860 5702
imp 5703 89
all 5704
imp 5705 89
+ 5702 1
= 5707 5
imp 5708 89
all 5709
imp 5710 89
imp 5711 4872
imp 5706 5712
+ 0 122
spec 4887 1748 4888
spec 5713 5714 5715
= 1726 1748
= 4845 1
imp 5718 4872
spec 120 1726 2014
spec 5719 1748 5720
= 1 5141
spec 3693 17 3694
refl 1748
law 5724
subst 5722 1748 1726 5723 5725
mp 5717 5721 5726
mp 5701 5716 5727
= 138 5665
imp 5729 89
all 5730
imp 5731 89
= 5707 339
imp 5733 89
all 5734
imp 5735 89
imp 4903 5711
imp 5736 5737
+ 265 339
+ 5739 1
= 5740 17
imp 5741 89
all 5742
imp 5743 89
= 5740 5
imp 5745 89
all 5746
imp 5747 89
imp 118 5748
imp 5744 5749
all 5750
spec 135 1748 2014
spec 5751 122 5752
spec 5738 5714 5753
mp 5656 5754 2014
= 122 5714
= 137 1
imp 5757 4903
spec 120 122 2014
spec 5758 5714 5759
= 1 5665
spec 3 122 2014
refl 5714
law 5763
subst 5761 5714 122 5762 5764
mp 5756 5760 5765
mp 5732 5755 5766
mp 5697 5728 5767
mp 5669 5693 5768
mp 5663 5664 5769
mp 464 5659 5770
intro 5771
= 3070 137
imp 5773 89
all 5774
imp 5775 89
= 5652 611
imp 5777 89
all 5778
imp 5779 89
= 5707 3091
imp 5781 89
all 5782
imp 5783 89
= 3092 5
imp 5785 89
all 5786
imp 5787 89
imp 5788 5711
imp 5784 5789
spec 5751 1318 5752
spec 5790 122 5791
= 1748 1318
= 5141 1
imp 5794 5711
spec 120 1748 2014
spec 5795 1318 5796
= 1 611
refl 1318
law 5799
subst 5798 1318 1748 2014 5800
mp 5793 5797 5801
mp 5780 5792 5802
= 3158 137
imp 5804 89
all 5805
imp 5806 89
= 3070 3157
imp 5808 89
all 5809
imp 5810 89
* 265 122
= 3092 5812
imp 5813 89
all 5814
imp 5815 89
+ 5812 1
= 5817 5
imp 5818 89
all 5819
imp 5820 89
imp 5821 5788
imp 5816 5822
+ 5479 1
= 5824 17
imp 5825 89
all 5826
imp 5827 89
= 5824 5
imp 5829 89
all 5830
imp 5831 89
imp 118 5832
imp 5828 5833
all 5834
spec 135 1318 2014
spec 5835 1316 5836
spec 5823 122 5837
= 2985 265
imp 5839 89
all 5840
imp 5841 89
= 3092 428
imp 5843 89
all 5844
imp 5845 89
imp 118 5846
imp 5842 5847
= 2998 285
imp 5849 89
all 5850
imp 5851 89
* 285 17
+ 5853 1
= 5854 577
imp 5855 89
all 5856
imp 5857 89
imp 118 5858
imp 5852 5859
all 5860
+ 382 1
= 5862 122
imp 5863 89
all 5864
imp 5865 89
* 382 17
+ 5867 1
= 5868 158
imp 5869 89
all 5870
imp 5871 89
imp 118 5872
imp 5866 5873
all 5874
all 5875
spec 167 137 2014
spec 5876 137 5877
spec 5861 1 5878
spec 5848 5 5879
spec 102 137 2014
mp 4914 5880 5881
imp 831 823
spec 216 5 2014
spec 5883 1 5884
mp 210 5885 2014
mp 214 5882 5886
mp 5811 5838 5887
= 1316 122
= 3157 1
imp 5890 5821
spec 120 1316 2014
spec 5891 122 5892
mp 5889 5893 2014
mp 5807 5888 5894
mp 5776 5803 5895
mp 5656 5772 5896
mp 5651 2014 5897
intro 5898
= 430 137
imp 5900 89
all 5901
imp 5902 89
spec 5901 1 2014
= 4709 5141
+ 1 428
= 5906 3692
= 428 137
imp 5907 5908
+ 1 5853
= 5910 13
= 5853 5
imp 5911 5912
all 5913
spec 46 613 2014
spec 5914 122 5915
spec 5909 137 5916
= 1463 1
+ 3157 613
+ 5812 428
= 5920 1
* 339 25
* 265 145
= 5923 1
= 5923 430
refl 5922
law 5926
subst 5925 25 5 2014 5927
subst 5924 611 5141 2014 5928
= 1 5923
* 265 123
+ 5812 430
= 5931 5932
* 285 8
+ 577 579
= 5934 5935
all 5936
spec 74 339 2014
spec 5937 17 5938
spec 5933 1 5939
subst 5930 5922 5919 5940 5927
subst 5921 5922 5141 5929 5941
= 1463 5906
= 1 5812
refl 3157
law 5945
subst 5944 3157 137 2014 5946
refl 4709
law 5948
subst 5943 137 3157 5947 5949
subst 5918 5919 5141 5942 5950
mp 5905 5917 5951
mp 5648 5904 5952
intro 5953
mp 5903 2014 5954
intro 5955
gen 5956
mp 117 2014 5957
intro 5958
dne 5959
mp 5651 2014 5960
intro 5961
mp 210 5899 5962
intro 5963
dne 5964
mp 5651 2014 5965
intro 5966
gen 5967
mp 5647 2014 5968
intro 5969
dne 5970
mp 5612 2014 5971
intro 5972
gen 5973
mp 800 2014 5974
intro 5975
dne 5976
intro 5977
intro 5978
gen 5979
gen 5980
gen 5981
mp 1707 5644 5982
intro 5983
spec 224 1 2014
spec 223 0 5985
mp 1696 5986 2014
mp 107 5987 3268
intro 5988
gen 5989
mp 1698 5984 5990
intro 5991
= 1842 17
imp 5993 89
all 5994
imp 5995 89
= 123 158
imp 5997 89
all 5998
imp 5999 89
= 138 156
imp 6001 89
all 6002
imp 6003 89
= 157 5
imp 6005 89
all 6006
imp 6007 89
imp 6008 1135
imp 6004 6009
imp 118 4903
imp 5688 6011
all 6012
spec 135 17 2014
spec 6013 70 6014
spec 6010 5 6015
= 138 1316
imp 6017 89
all 6018
imp 6019 89
imp 541 6020
spec 818 17 2014
spec 6021 1 6022
mp 201 2014 3317
intro 6024
mp 3263 3269 6025
mp 541 6023 6026
mp 6000 6016 6027
imp 5239 6008
spec 120 70 2014
spec 6029 5 6030
mp 1561 6031 2014
mp 5996 6028 6032
intro 6033
= 158 358
subst 6035 1 0 2014 5257
subst 5239 5233 0 5262 6036
subst 1652 70 0 6037 5258
mp 465 2014 6038
intro 6039
mp 202 6034 6040
mp 127 2014 6041
intro 6042
gen 6043
mp 1563 2014 6044
intro 6045
dne 6046
intro 6047
intro 6048
gen 6049
gen 6050
mp 1692 5992 6051
intro 6052
imp 1853 89
all 6054
= 699 339
imp 6056 89
imp 698 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 249 6062
imp 6063 89
imp 1622 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
spec 1630 17 2014
spec 6069 5 6070
+ 339 1318
= 1317 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
spec 6077 1 2014
+ 5 70
+ 122 5233
= 6081 6082
spec 1679 0 2014
= 1386 1
+ 158 17
= 6086 1
+ 137 5226
= 1 6088
= 6088 1
= 6088 138
refl 6082
law 6092
subst 6091 5233 0 5262 6093
subst 6090 3699 122 3705 6094
subst 6089 6082 122 6095 6093
= 5 122
imp 464 6097
+ 358 17
= 6099 137
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 1219 6104
imp 6105 89
imp 470 6106
imp 6107 89
imp 6098 6108
imp 6109 89
imp 3842 89
imp 3024 2037
+ 1318 5
= 6113 339
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 474 6118
imp 6119 89
imp 881 6120
imp 6121 89
imp 6112 6122
imp 6123 89
imp 6124 1843
imp 6111 6125
= 3158 265
imp 6127 89
imp 2873 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 3055 6133
imp 6134 89
imp 3156 6135
imp 6136 89
imp 3050 2084
+ 613 5
= 6139 265
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 1645 6144
imp 6145 89
imp 3055 6146
imp 6147 89
imp 6138 6148
imp 6149 89
imp 6150 1647
imp 6137 6151
all 6152
imp 464 3297
= 714 285
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 698 6159
imp 6160 89
imp 470 6161
imp 6162 89
imp 6154 6163
imp 6164 89
= 699 265
imp 6165 6166
imp 2378 6167
all 6168
all 6169
spec 1675 122 2014
spec 6170 17 6171
spec 6153 1 6172
spec 6126 5 6173
mp 1853 6174 2014
mp 6110 6175 2014
subst 6087 122 6082 6096 6176
+ 3688 5
= 1 6086
= 6086 42
refl 737
law 6181
subst 6180 70 3688 5248 6182
subst 6179 737 6178 6183 6182
+ 5 3688
spec 4686 3688 5634
= 1386 25
refl 6081
law 6188
subst 6187 70 3688 5248 6189
subst 6085 6185 6178 6186 6190
subst 6085 6178 737 6184 6191
subst 6085 737 6082 6177 6192
mp 6083 6084 6193
intro 6194
mp 1681 6080 6195
intro 6196
mp 6079 2014 6197
intro 6198
gen 6199
mp 6055 6071 6200
intro 6201
dne 6202
intro 6203
gen 6204
gen 6205
gen 6206
mp 1688 6053 6207
intro 6208
= 3038 339
imp 6210 89
imp 1645 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 881 6216
imp 6217 89
imp 3037 6218
imp 6219 89
imp 6124 635
imp 6220 6221
imp 881 6222
imp 6150 1650
imp 6137 6224
imp 3055 6225
all 6226
imp 6166 89
imp 698 6228
imp 6229 89
imp 6165 6230
imp 2378 6231
imp 470 6232
all 6233
all 6234
spec 1669 122 2014
spec 6235 17 6236
spec 6227 5 6237
spec 6223 1 6238
mp 470 6239 3830
mp 642 6240 2014
mp 725 6241 2014
mp 700 2014 2014
intro 6243
intro 6244
mp 702 6242 6245
intro 6246
dne 6247
mp 700 2014 6248
intro 6249
= 958 1
mp 713 2014 2014
intro 6252
intro 6253
mp 724 2014 6254
intro 6255
dne 6256
mp 464 6257 2014
spec 3 1 2014
= 958 13
= 475 1
* 0 5
spec 49 5 2014
= 475 3688
refl 69
law 6265
subst 6264 17 0 2014 6266
subst 6261 6262 0 6263 6267
refl 699
law 6269
subst 6260 69 0 6268 6270
subst 6251 2 1 6259 6271
subst 6251 1 122 6258 6272
mp 700 2014 6273
intro 6274
mp 3328 6250 6275
intro 6276
dne 6277
intro 6278
intro 6279
gen 6280
gen 6281
gen 6282
gen 6283
mp 1676 6209 6284
intro 6285
mp 470 3818 2014
= 958 137
imp 6288 89
imp 545 6289
imp 6290 89
+ 1318 17
= 6292 339
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 545 6297
imp 6298 89
imp 1635 6294
imp 6300 89
= 3057 265
imp 6302 89
imp 2873 6303
imp 6304 89
= 5 17
imp 6306 89
imp 3082 6307
= 3070 265
imp 6309 89
imp 2873 6310
imp 6311 89
= 137 5
imp 6313 1653
imp 6314 89
imp 6312 6315
imp 3874 6316
spec 3900 1 3968
spec 6317 17 6318
mp 3869 6319 2014
mp 6301 6320 2014
mp 6306 2014 2014
intro 6322
intro 6323
mp 6308 6321 6324
intro 6325
dne 6326
subst 6305 5 17 6327 2014
intro 6328
mp 1635 2014 2014
mp 6293 6330 2014
intro 6331
mp 6301 6329 6332
mp 1641 2014 6333
intro 6334
gen 6335
mp 6295 2014 6336
intro 6337
dne 6338
intro 6339
mp 6296 2014 2014
intro 6341
intro 6342
mp 6298 2014 6343
intro 6344
dne 6345
mp 6296 6340 6346
intro 6347
mp 545 2014 2014
intro 6349
intro 6350
mp 6298 2014 6351
intro 6352
dne 6353
mp 545 6348 6354
intro 6355
= 5 137
imp 3024 6357
imp 881 6299
imp 6359 89
imp 6358 6360
mp 6359 2014 2014
intro 6362
intro 6363
mp 6361 2014 6364
intro 6365
dne 6366
mp 881 6367 2014
mp 6299 6356 6368
intro 6369
mp 632 6370 4009
intro 6371
mp 474 6372 4017
intro 6373
mp 635 6374 2014
mp 6291 2014 6375
intro 6376
gen 6377
mp 637 6287 6378
intro 6379
dne 6380
intro 6381
intro 6382
intro 6383
gen 6384
gen 6385
gen 6386
gen 6387
mp 1670 6286 6388
intro 6389
= 339 203
imp 6391 89
all 6392
spec 670 137 2014
imp 3006 541
imp 4490 6395
spec 3796 178 3797
spec 6396 137 6397
imp 107 675
spec 185 0 2014
spec 6399 17 6400
mp 3823 6401 3825
mp 4077 6398 6402
intro 6330
intro 6404
mp 1640 2014 6405
intro 6406
dne 6407
mp 1635 6403 6408
mp 3055 6394 6409
= 137 17
imp 1651 89
imp 6411 6412
imp 6413 89
= 1064 6
imp 6415 89
all 6416
imp 6417 89
* 203 137
+ 6419 122
= 6420 265
imp 6421 89
imp 6418 6422
imp 6423 89
* 203 17
+ 6425 5
= 6426 265
imp 6427 89
imp 183 6428
imp 6429 89
= 123 339
imp 6431 89
all 6432
imp 6433 89
= 4899 122
imp 6435 89
all 6436
imp 6437 89
= 2985 5
imp 6439 89
all 6440
imp 6441 89
= 8 265
imp 6443 89
all 6444
imp 6445 89
= 339 1
imp 6446 6447
imp 6442 6448
spec 224 137 2014
spec 6449 17 6450
= 310 178
imp 6452 89
all 6453
imp 6454 89
* 6 122
+ 6456 17
= 6457 285
+ 58 137
= 6459 285
imp 6460 885
imp 6458 6461
imp 6455 6462
= 1064 309
imp 6464 89
all 6465
imp 6466 89
* 178 5
+ 6468 122
= 6469 382
* 178 1
+ 6471 339
= 6472 382
imp 6473 214
imp 6470 6474
imp 6467 6475
all 6476
= 3009 311
imp 6478 89
all 6479
imp 6480 89
+ 3471 137
= 6482 546
= 1087 546
imp 6484 214
imp 6483 6485
imp 6481 6486
all 6487
all 6488
= 1069 488
= 1072 488
imp 6491 214
imp 6490 6492
imp 1068 6493
all 6494
all 6495
all 6496
= 1069 2436
= 1072 2436
imp 6499 214
imp 6498 6500
imp 1068 6501
all 6502
all 6503
all 6504
all 6505
spec 1081 265 2014
spec 6506 1 6507
spec 6497 5 6508
spec 6489 122 6509
spec 6477 17 6510
spec 6463 137 6511
mp 183 6512 2014
mp 6427 6513 2014
mp 6421 6514 2014
mp 6438 6451 6515
= 3009 178
imp 6517 89
all 6518
imp 6519 89
* 6 339
+ 6521 137
= 6522 285
+ 58 17
= 6524 285
imp 6525 6446
imp 6523 6526
imp 6520 6527
= 3743 309
imp 6529 89
all 6530
imp 6531 89
+ 6468 339
= 6533 382
+ 6471 122
= 6535 382
imp 6536 214
imp 6534 6537
imp 6532 6538
all 6539
= 3757 311
imp 6541 89
all 6542
imp 6543 89
+ 3471 265
= 6545 546
imp 6546 6485
imp 6544 6547
all 6548
all 6549
spec 6497 122 6508
spec 6550 5 6551
spec 6540 137 6552
spec 6528 17 6553
mp 6418 6554 2014
mp 6421 6555 2014
mp 6427 6556 2014
mp 6434 6516 6557
mp 6411 2014 6558
+ 6419 5
= 6420 6560
= 3692 42
imp 6562 6411
= 5398 13
imp 6564 3894
all 6565
spec 46 122 2014
spec 6566 5 6567
spec 6563 6419 6568
= 6522 1
= 285 1
= 6457 6524
refl 137
law 6573
subst 2084 137 17 6558 6574
refl 6426
law 6576
subst 6572 17 137 6575 6577
= 1 6457
subst 6579 6426 265 2014 6577
subst 6571 6426 6560 6578 6580
subst 6570 265 6560 6581 2014
mp 6561 6569 6582
mp 1651 6559 6583
intro 6584
intro 6585
mp 6427 2014 2014
intro 6587
intro 6588
mp 6429 2014 6589
intro 6590
dne 6591
mp 6427 6586 6592
intro 6593
mp 183 2014 2014
intro 6595
intro 6596
mp 6429 2014 6597
intro 6598
dne 6599
mp 183 6594 6600
intro 6601
+ 1421 17
= 6603 285
imp 6604 89
imp 4672 6605
imp 6606 89
subst 6607 339 203 2014 2014
mp 6430 6602 6608
intro 6609
mp 6421 2014 2014
intro 6611
intro 6612
mp 6423 2014 6613
intro 6614
dne 6615
mp 6421 6610 6616
intro 6617
mp 6418 2014 2014
intro 6619
intro 6620
mp 6423 2014 6621
intro 6622
dne 6623
mp 6418 6618 6624
intro 6625
+ 5318 137
= 6627 285
imp 6628 89
imp 3017 6629
imp 6630 89
subst 6631 339 203 2014 2014
mp 6424 6626 6632
mp 6414 2014 6633
intro 6634
gen 6635
mp 6393 6410 6636
intro 6637
dne 6638
intro 6639
intro 6640
gen 6641
gen 6642
gen 6643
gen 6644
gen 6645
gen 6646
mp 1663 6390 6647
intro 6648
= 699 137
imp 6650 89
imp 698 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 541 6659
spec 711 5 2014
spec 6660 1 6661
mp 541 6662 6026
imp 6055 89
imp 1650 89
all 6665
imp 6666 89
imp 881 6667
imp 6668 89
imp 3025 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
spec 6672 5 2014
imp 635 6220
imp 1650 6137
all 6677
imp 6230 2378
all 6679
all 6680
spec 1620 122 2014
spec 6681 17 6682
spec 6678 5 6683
spec 6676 1 6684
mp 703 6685 2014
mp 642 6675 6686
intro 6687
mp 6674 2014 6688
intro 6689
gen 6690
mp 705 2014 6691
intro 6692
dne 6693
mp 6664 2014 6694
intro 6695
gen 6696
mp 708 6663 6697
intro 6698
dne 6699
mp 1629 2014 6700
intro 6701
= 0 0
imp 201 6703
+ 1791 1
= 6705 17
imp 6706 89
imp 736 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 541 6712
imp 6713 89
imp 6704 6714
imp 6715 89
spec 1627 0 2014
intro 3316
mp 6704 2014 6718
spec 3271 1 3272
mp 541 6720 2014
mp 3262 6721 3307
intro 6722
dne 6723
intro 6724
mp 6713 6719 6725
intro 6726
mp 6716 6717 6727
intro 6728
mp 1629 2014 6729
intro 6730
mp 202 6702 6731
intro 6732
dne 6733
gen 6734
gen 6735
mp 1631 6649 6736
intro 6737
= 245 178
imp 6739 89
all 6740
imp 6741 89
imp 196 541
imp 6742 6743
spec 3796 203 3797
spec 6744 17 6745
spec 6399 1 6400
mp 107 6747 3268
mp 675 6746 6748
mp 698 2014 2014
intro 6750
intro 6751
mp 702 2014 6752
intro 6753
dne 6754
mp 698 6749 6755
mp 470 3400 6756
mp 3399 6757 3403
intro 6758
dne 6759
intro 6760
mp 466 2014 6761
spec 636 1 2014
mp 703 6763 2014
intro 6764
intro 6765
mp 639 6762 6766
intro 6767
intro 6768
gen 6769
gen 6770
gen 6771
gen 6772
mp 1621 6738 6773
intro 6774
mp 1572 2014 2727
intro 6776
dne 6777
mp 541 2014 6778
imp 4406 362
imp 362 4406
imp 6781 89
imp 6780 6782
imp 6783 89
all 6784
imp 6785 89
imp 249 6786
mp 6785 2014 2014
intro 6788
intro 6789
mp 6787 2014 6790
intro 6791
dne 6792
spec 6784 1 6793
mp 1565 2014 2014
intro 6795
intro 6796
mp 1568 6794 6797
intro 6798
dne 6799
imp 2814 2391
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 2814 89
all 6806
imp 2466 89
all 6808
imp 6809 89
spec 1283 137 2014
spec 6810 5 6811
imp 2134 2452
all 6813
all 6814
imp 6815 2152
imp 6816 89
imp 6817 89
imp 264 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 2479
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
spec 6829 1 2014
mp 2814 2014 2014
= 4193 2383
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
+ 122 2382
= 2381 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
+ 122 2468
= 6849 2551
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
+ 137 2468
+ 17 2470
= 6857 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
= 6849 6858
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6865 6872
imp 6856 6873
+ 137 2528
+ 122 2530
= 6875 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
+ 122 2528
+ 17 2530
= 6884 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
= 6875 6885
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6892 6899
imp 6883 6900
all 6901
s 2436
* 6903 5
+ 137 6904
* 6903 1
+ 122 6906
= 6905 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
+ 122 6904
+ 17 6906
= 6915 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
= 6905 6916
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6923 6930
imp 6914 6931
all 6932
all 6933
spec 1314 1237 2014
spec 6934 1 6935
spec 6902 5 6936
spec 6874 51 6937
imp 6865 2558
= 2529 6876
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6892 6946
all 6947
spec 1338 1237 2014
spec 6948 5 6949
spec 6939 1 6950
= 3009 2138
imp 6952 89
all 6953
imp 6954 89
+ 2143 339
= 17 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
imp 6963 89
imp 3343 6964
imp 6965 89
imp 6966 89
imp 264 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6826 6865
imp 6975 6976
imp 2329 2452
all 6978
all 6979
= 1064 2333
imp 6981 89
all 6982
imp 6983 89
+ 2338 137
= 17 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6984 6990
imp 6991 89
imp 6992 89
imp 6980 6993
imp 6994 89
imp 6995 89
imp 264 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 2329 2836
all 7005
all 7006
imp 7007 2347
imp 7008 89
imp 7009 89
imp 264 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 6892
imp 7004 7019
all 7020
imp 381 2836
all 7022
all 7023
imp 7024 1513
imp 7025 89
imp 7026 89
imp 264 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
v n13
* 5 7036
s 7037
+ 7038 1
= 7039 291
imp 7040 89
all 7041
imp 7042 89
+ 296 7037
= 137 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7043 7049
imp 7050 89
imp 284 7051
imp 381 7052
all 7053
all 7054
imp 7055 416
imp 7056 89
imp 7057 89
imp 264 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7066 6923
imp 7035 7067
all 7068
all 7069
+ 265 2380
+ 285 2382
= 7071 7072
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
+ 285 2468
= 7080 6858
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7055 1513
imp 7088 89
imp 7089 89
imp 264 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
s 2820
* 7099 5
+ 122 7100
* 7099 1
+ 17 7102
= 7101 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 427 7110
imp 7098 7111
all 7112
all 7113
all 7114
imp 7087 7115
s 7036
* 7117 5
+ 122 7118
* 7117 1
+ 17 7120
= 7119 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 427 7128
imp 1524 7129
all 7130
all 7131
all 7132
imp 6892 7133
all 7134
spec 1541 1237 2014
spec 7135 137 7136
spec 7116 339 7137
mp 7079 7138 2014
spec 7070 17 7139
spec 7021 5 7140
spec 6977 1 7141
mp 1524 7142 2014
mp 2814 7143 2014
mp 4201 6951 7144
mp 6848 6938 7145
mp 6840 7146 2014
mp 2390 6833 7147
intro 7148
mp 6802 6832 7149
intro 7150
mp 6831 2014 7151
intro 7152
gen 7153
mp 6807 6812 7154
intro 7155
dne 7156
intro 7157
mp 1554 2014 2014
intro 7159
intro 7160
mp 1597 2014 7161
intro 7162
dne 7163
mp 1554 7158 7164
intro 7165
mp 1596 2014 2014
intro 7167
intro 7168
mp 1597 2014 7169
intro 7170
dne 7171
mp 1596 7166 7172
intro 7173
mp 1598 7174 2014
mp 6805 2014 7175
intro 7176
gen 7177
mp 1600 2014 7178
intro 7179
dne 7180
mp 1560 6800 7181
intro 7182
mp 1602 2014 7183
mp 1566 2014 2014
intro 7185
intro 7186
mp 1568 6794 7187
intro 7188
dne 7189
mp 1564 7190 2014
imp 2430 2391
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 2430 89
all 7197
imp 518 89
all 7199
imp 7200 89
spec 1283 122 2014
spec 7201 5 7202
imp 3354 2479
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
spec 7206 1 2014
mp 2430 2014 2014
imp 2803 1513
imp 7211 89
imp 7212 89
imp 264 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 6815 6964
imp 7222 89
imp 7223 89
imp 264 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 3354 6865
imp 7232 7233
imp 7007 6993
imp 7235 89
imp 7236 89
imp 264 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 6980 2347
imp 7246 89
imp 7247 89
imp 264 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 6892
imp 7245 7257
all 7258
imp 7024 416
imp 7260 89
imp 7261 89
imp 264 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 6923
imp 7098 7271
all 7272
all 7273
+ 285 2380
+ 265 2382
= 7275 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
+ 382 2468
= 7284 6858
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
v n14
* 5 7292
s 7293
+ 7294 1
= 7295 291
imp 7296 89
all 7297
imp 7298 89
+ 296 7293
= 137 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7299 7305
imp 7306 89
imp 284 7307
imp 381 7308
all 7309
all 7310
imp 7311 1513
imp 7312 89
imp 7313 89
imp 264 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 7111
all 7323
all 7324
all 7325
imp 7291 7326
spec 7135 339 7136
spec 7327 137 7328
+ 285 2470
= 2469 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7087 7337
spec 6948 137 6949
spec 7338 339 7339
mp 7079 7340 2014
mp 7283 7329 7341
spec 7274 17 7342
spec 7259 5 7343
spec 7234 1 7344
mp 7221 7345 2014
mp 2430 7346 2014
mp 4201 6951 7347
mp 6848 6938 7348
mp 6840 7349 2014
mp 2390 7210 7350
intro 7351
mp 7193 7209 7352
intro 7353
mp 7208 2014 7354
intro 7355
gen 7356
mp 7198 7203 7357
intro 7358
dne 7359
intro 7360
mp 1556 2014 7161
intro 7362
dne 7363
mp 1554 7361 7364
intro 7365
mp 576 2014 2014
intro 7367
intro 7368
mp 1556 2014 7369
intro 7370
dne 7371
mp 576 7366 7372
intro 7373
mp 1557 7374 2014
mp 7196 2014 7375
intro 7376
gen 7377
mp 1559 7191 7378
intro 7379
dne 7380
intro 7381
mp 1603 7184 7382
intro 7383
gen 7384
mp 1607 6779 7385
intro 7386
intro 7387
intro 7388
gen 7389
gen 7390
gen 7391
gen 7392
mp 1616 6775 7393
intro 7394
imp 4205 562
all 7396
all 7397
= 1064 4222
imp 7399 89
all 7400
imp 7401 89
+ 4227 137
= 17 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7402 7408
imp 7409 89
imp 7410 89
imp 7398 7411
imp 7412 89
imp 7413 89
imp 264 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 4205 398
all 7423
all 7424
imp 7425 4236
imp 7426 89
imp 7427 89
imp 264 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 1533
imp 7422 7437
all 7438
all 7439
imp 1537 7440
all 7441
imp 757 398
all 7443
all 7444
= 1064 251
imp 7446 89
all 7447
imp 7448 89
+ 256 137
= 17 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7449 7455
imp 7456 89
imp 7457 89
imp 7445 7458
imp 7459 89
imp 7460 89
imp 264 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 757 305
all 7470
all 7471
imp 7472 1371
imp 7473 89
imp 7474 89
imp 264 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 1480
imp 7469 7484
all 7485
all 7486
ind 1537
= 5125 1526
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7445 1371
imp 7496 89
imp 7497 89
imp 264 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 236
spec 1384 17 2014
spec 7507 1 7508
mp 7483 7509 2014
subst 1864 1 51 7510 3306
imp 757 562
all 7512
all 7513
imp 7514 1371
imp 7515 89
imp 7516 89
imp 264 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 236
spec 1384 122 2014
spec 7526 5 7527
mp 7469 7528 2014
refl 5
law 7530
subst 731 5 51 7529 7531
= 578 1526
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
spec 1395 137 2014
spec 7539 51 7540
subst 650 51 5 7532 7541
subst 7495 51 1 7511 7542
intro 7543
intro 7544
gen 7545
gen 7546
mp 7487 7488 7547
= 17 5318
imp 7549 89
imp 3354 7550
imp 7551 89
imp 7552 89
all 7553
= 179 2379
imp 7555 89
all 7556
imp 7557 89
imp 7558 504
all 7559
all 7560
s 1237
* 7562 5
s 7563
= 310 7564
imp 7565 89
all 7566
imp 7567 89
* 1 7564
+ 7569 122
= 17 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7568 7575
imp 7576 89
imp 7577 89
imp 7561 7578
imp 7579 89
imp 7580 89
imp 264 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
= 5 5359
imp 7590 89
imp 7256 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7589 7596
imp 1241 2452
all 7598
all 7599
imp 7600 1409
imp 7601 89
imp 7602 89
imp 264 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
* 1 285
= 5 7612
imp 7613 89
imp 7270 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7611 7619
all 7620
spec 1431 137 2014
spec 7621 17 7622
spec 7597 5 7623
mp 7422 7624 2014
+ 137 519
+ 122 521
= 7626 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 2329 504
all 7635
all 7636
imp 7637 2347
imp 7638 89
imp 7639 89
imp 264 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 7550
imp 7649 89
imp 7650 89
all 7651
imp 7558 562
all 7653
all 7654
= 1064 7564
imp 7656 89
all 7657
imp 7658 89
+ 7569 137
= 17 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
imp 7659 7665
imp 7666 89
imp 7667 89
imp 7655 7668
imp 7669 89
imp 7670 89
imp 264 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
= 179 2467
imp 7680 89
all 7681
imp 7682 89
imp 7683 504
all 7684
all 7685
s 1543
* 7687 5
s 7688
= 310 7689
imp 7690 89
all 7691
imp 7692 89
* 1 7689
+ 7694 122
= 17 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7693 7700
imp 7701 89
imp 7702 89
imp 7686 7703
imp 7704 89
imp 7705 89
imp 264 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 4283 2452
all 7715
all 7716
= 310 4287
imp 7718 89
all 7719
imp 7720 89
+ 4292 122
= 17 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7721 7727
imp 7728 89
imp 7729 89
imp 7717 7730
imp 7731 89
imp 7732 89
imp 264 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 7591
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7714 7746
spec 7621 122 7622
spec 7747 5 7748
mp 7679 7749 2014
+ 339 2057
= 7751 2874
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
+ 265 2851
+ 17 2853
= 7759 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
subst 453 17 5318 2014 3213
* 122 382
+ 7769 2853
= 2852 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
refl 122
law 7778
subst 2037 122 1340 2014 7779
+ 382 2057
+ 285 2059
= 7781 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
+ 122 2057
+ 17 2059
= 7790 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
+ 137 2851
+ 122 2853
= 7799 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
+ 546 2851
= 7808 7760
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
* 137 546
+ 7816 2851
+ 475 2853
= 7817 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7815 7825
imp 7807 7826
+ 339 2907
+ 137 2909
= 7828 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
+ 122 2907
+ 17 2909
= 7837 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
+ 1481 2907
+ 156 2909
= 7846 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7845 7854
imp 7836 7855
all 7856
* 2820 5
+ 265 7858
* 2820 1
+ 137 7860
= 7859 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
+ 122 7858
+ 17 7860
= 7869 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
+ 5812 7858
+ 156 7860
= 7878 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7877 7886
imp 7868 7887
all 7888
all 7889
* 7036 5
+ 339 7891
* 7036 1
+ 137 7893
= 7892 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
+ 122 7891
+ 17 7893
= 7902 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
+ 1481 7891
+ 156 7893
= 7911 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7910 7919
imp 7901 7920
all 7921
all 7922
all 7923
spec 1496 285 2014
spec 7924 5 7925
spec 7890 1 7926
spec 7857 265 7927
spec 7827 339 7928
imp 4283 2836
all 7930
all 7931
= 3009 4287
imp 7933 89
all 7934
imp 7935 89
+ 4292 339
= 17 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7936 7942
imp 7943 89
imp 7944 89
imp 7932 7945
imp 7946 89
imp 7947 89
imp 264 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
= 7799 7760
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7741 7963
imp 7956 7964
= 179 2436
imp 7966 89
all 7967
imp 7968 89
imp 7969 7052
all 7970
all 7971
s 2468
= 1064 7973
imp 7974 89
all 7975
imp 7976 89
* 1 7973
+ 7978 137
= 17 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7977 7984
imp 7985 89
imp 7986 89
imp 7972 7987
imp 7988 89
imp 7989 89
imp 264 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7969 2836
all 7999
all 8000
= 310 7973
imp 8002 89
all 8003
imp 8004 89
+ 7978 122
= 17 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8005 8011
imp 8012 89
imp 8013 89
imp 8001 8014
imp 8015 89
imp 8016 89
imp 264 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 7845
imp 7998 8026
all 8027
spec 8028 5 2014
spec 7965 1 8029
mp 7004 8030 2014
mp 7648 8031 2014
mp 7798 7929 8032
mp 7789 8033 2014
subst 7777 1340 122 7780 8034
subst 7767 5318 17 7768 8035
intro 8036
mp 7549 2014 2014
intro 8038
intro 8039
mp 7649 2014 8040
intro 8041
dne 8042
mp 7549 8037 8043
intro 8044
mp 7648 2014 2014
intro 8046
intro 8047
mp 7649 2014 8048
intro 8049
dne 8050
mp 7648 8045 8051
intro 8052
mp 7650 8053 2014
mp 7758 2014 8054
intro 8055
gen 8056
mp 7652 7750 8057
intro 8058
dne 8059
intro 8060
mp 7551 2014 8040
intro 8062
dne 8063
mp 7549 8061 8064
intro 8065
mp 3354 2014 2014
intro 8067
intro 8068
mp 7551 2014 8069
intro 8070
dne 8071
mp 3354 8066 8072
intro 8073
mp 7552 8074 2014
mp 7634 2014 8075
intro 8076
gen 8077
mp 7554 7625 8078
intro 8079
dne 8080
intro 8081
intro 8082
gen 8083
gen 8084
intro 8085
gen 8086
mp 7442 7548 8087
intro 8088
gen 8089
gen 8090
gen 8091
mp 1542 7395 8092
intro 8093
+ 1636 428
= 8095 1483
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
+ 1636 430
= 1482 8103
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
+ 3457 577
+ 3056 579
= 8111 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
+ 3056 577
= 8120 1526
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
= 8111 1526
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8127 8134
imp 8119 8135
+ 3623 519
= 8137 7627
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
+ 122 519
+ 17 521
= 8145 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
= 8137 8146
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8153 8160
imp 8144 8161
all 8162
+ 137 2057
+ 122 2059
= 8164 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
= 8164 7791
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 7798 8179
imp 8172 8180
all 8181
all 8182
spec 1314 137 2014
spec 8183 158 8184
spec 8163 69 8185
spec 8136 70 8186
+ 3091 577
+ 3157 579
= 8188 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 5466 8196
+ 285 519
= 8198 7627
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
+ 5853 519
+ 475 521
= 8206 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8205 8214
all 8215
+ 156 2057
+ 475 2059
= 8217 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8172 8225
all 8226
all 8227
spec 1445 137 2014
spec 8228 122 8229
spec 8216 17 8230
spec 8197 5 8231
mp 1471 8232 2014
mp 8110 8187 8233
+ 1447 577
+ 1449 579
= 8235 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 5133 8243
+ 339 519
= 8245 7627
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
* 17 339
+ 8253 519
+ 1449 521
= 8254 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8252 8262
all 8263
+ 1447 2057
+ 1449 2059
= 8265 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8172 8273
all 8274
all 8275
spec 1461 137 2014
spec 8276 5 8277
spec 8264 1 8278
spec 8244 17 8279
mp 1480 8280 2014
mp 8102 8234 8281
intro 8282
intro 8283
gen 8284
gen 8285
gen 8286
gen 8287
gen 8288
mp 1497 8094 8289
intro 8290
+ 1245 428
* 122 137
+ 8293 430
= 8292 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
* 137 265
+ 8302 577
* 137 339
+ 8304 579
= 8303 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
* 265 475
+ 1245 8313
= 8314 8294
imp 8315 89
all 8316
imp 8317 89
spec 8310 69 2014
* 339 69
+ 1447 8320
* 339 70
+ 1449 8322
= 8321 8323
spec 8316 70 2014
= 8314 1
* 17 1285
* 122 5312
= 8328 1
* 17 1286
* 122 5106
= 8331 1
* 1 8253
+ 8333 1449
* 265 158
+ 8293 8335
= 1 8336
= 8336 1
+ 1449 8333
+ 8293 1
+ 1 8293
= 8340 8341
spec 15 1449 2014
spec 8342 8333 8343
= 8336 8340
= 8335 1
* 339 3688
* 265 3506
= 8348 1
* 1 3157
* 5 5812
= 8351 59
spec 5360 17 5361
refl 8350
law 8354
subst 8352 3157 8253 8353 8355
* 5318 17
* 1340 1
* 5 430
= 8358 8359
spec 86 1 2014
spec 85 339 8361
spec 8360 17 8362
* 613 17
* 428 122
= 8365 1421
refl 8364
law 8367
subst 8366 613 5318 5362 8368
= 1 8365
* 428 1
* 265 59
= 8371 8372
* 577 1
* 285 59
= 8374 8375
all 8376
spec 86 339 2014
spec 8377 1 8378
spec 8373 17 8379
subst 8370 8364 8347 8380 8368
subst 8349 8364 8357 8369 8381
subst 8349 8357 8350 8363 8382
subst 8349 8350 8333 8356 8383
= 8335 430
refl 8322
law 8386
subst 8385 70 3688 5248 8387
subst 8346 8347 8333 8384 8388
refl 8323
law 8390
subst 8345 8322 8333 8389 8391
subst 8338 8339 8334 8344 8392
subst 8337 8323 8334 8393 8391
* 17 5326
+ 1340 137
* 122 8396
= 8397 1
* 17 5318
+ 8399 1449
* 122 1340
+ 8401 8293
= 8402 8341
= 8401 1
* 3688 339
* 3506 1
* 5 358
= 8406 8407
spec 85 17 8361
spec 8408 339 8409
* 70 339
* 158 265
= 8412 5359
refl 8411
law 8414
subst 8413 70 3688 5248 8415
= 1 8412
* 158 1
* 122 59
= 8418 8419
* 1316 1
* 137 59
= 8421 8422
all 8423
spec 86 17 2014
spec 8424 1 8425
spec 8420 339 8426
subst 8417 8411 8399 8427 8415
subst 8404 8411 8405 8416 8428
subst 8404 8405 8333 8410 8429
refl 8400
law 8431
subst 8403 8399 8333 8430 8432
* 122 5328
+ 8401 358
= 8434 8435
* 137 8
+ 1316 1318
= 8437 8438
all 8439
spec 74 17 2014
spec 8440 5318 8441
spec 8436 122 8442
subst 8398 8400 8334 8433 8443
= 8331 358
refl 8330
law 8446
subst 8445 1286 5326 5374 8447
subst 8332 8395 8334 8444 8448
subst 8332 8334 8323 8394 8449
= 8328 358
refl 8327
law 8452
subst 8451 1285 1286 2014 8453
subst 8329 8330 8323 8450 8454
* 5 8253
+ 8456 1447
= 1 8328
* 17 5387
+ 5389 339
* 122 8460
= 8461 1
* 17 758
+ 8463 1447
* 122 5389
+ 8465 1245
+ 1 1245
= 8466 8467
= 8465 1
* 5 17
* 8470 339
* 1449 1
* 17 358
= 8472 8473
all 8420
spec 86 5 2014
spec 8475 17 8476
spec 8474 339 8477
* 69 339
* 475 265
= 8480 5359
spec 5246 5 5247
refl 8479
law 8483
subst 8481 69 8470 8482 8484
= 1 8480
* 475 1
* 122 70
= 8487 8488
spec 8424 5 8425
spec 8489 339 8490
subst 8486 8479 8463 8491 8484
subst 8469 8479 8471 8485 8492
subst 8469 8471 8456 8478 8493
refl 8464
law 8495
subst 8468 8463 8456 8494 8496
* 122 5390
+ 8465 358
= 8498 8499
spec 8440 758 8441
spec 8500 137 8501
subst 8462 8464 8457 8497 8502
subst 8451 1285 5387 5407 8453
subst 8329 8459 8457 8503 8504
subst 8458 8327 8457 8505 8453
+ 1447 8456
+ 1245 1
= 8508 8467
spec 15 1447 2014
spec 8509 8456 8510
= 8314 8508
= 8313 1
* 339 8470
* 265 1449
= 8515 1
* 5 3157
* 17 5812
= 8518 70
refl 8517
law 8520
subst 8519 3157 8253 8353 8521
* 758 17
* 5389 1
* 17 430
= 8524 8525
spec 8475 339 8476
spec 8526 17 8527
* 611 17
* 3091 122
= 8530 1421
refl 8529
law 8532
subst 8531 611 758 5403 8533
= 1 8530
* 3091 1
* 265 70
= 8536 8537
spec 8377 5 8378
spec 8538 17 8539
subst 8535 8529 8514 8540 8533
subst 8516 8529 8523 8534 8541
subst 8516 8523 8517 8528 8542
subst 8516 8517 8456 8522 8543
= 8313 430
refl 8320
law 8546
subst 8545 69 8470 8482 8547
subst 8513 8514 8456 8544 8548
refl 8321
law 8550
subst 8512 8320 8456 8549 8551
subst 8326 8507 8457 8511 8552
subst 8326 8457 8327 8506 8553
subst 8326 8327 8323 8455 8554
mp 8324 8325 8555
intro 8556
mp 8318 8319 8557
intro 8558
mp 8312 2014 8559
intro 8560
gen 8561
mp 1289 2014 8562
intro 8563
dne 8564
mp 8301 2014 8565
intro 8566
gen 8567
mp 1292 2014 8568
intro 8569
dne 8570
intro 8571
gen 8572
gen 8573
gen 8574
gen 8575
mp 1462 8291 8576
intro 8577
+ 1481 8313
= 8579 8103
imp 8580 89
all 8581
imp 8582 89
spec 8117 69 2014
+ 156 8320
+ 475 8322
= 8585 8586
spec 8581 70 2014
= 8579 1
* 1285 17
* 5312 122
= 8591 1
* 1286 17
* 5106 122
= 8594 1
+ 1636 8335
= 1 8596
= 8596 1
+ 1 8335
= 8596 8599
spec 3191 17 3192
refl 8586
law 8602
subst 8600 475 1449 8601 8603
subst 8598 8323 8339 8392 8604
subst 8598 8339 8334 8344 8605
subst 8597 8586 8334 8606 8603
* 5326 17
* 8396 122
= 8609 1
+ 8357 475
* 1340 122
+ 8612 1636
= 8613 1
+ 8333 475
* 122 265
* 5 8616
+ 8617 1636
+ 8617 1
= 8618 8619
refl 8615
law 8621
subst 8620 475 1449 8601 8622
+ 1 1636
= 8613 8624
= 8612 1
subst 8626 8350 8333 8356 8363
refl 8611
law 8628
subst 8625 8357 8333 8627 8629
subst 8614 8615 8334 8623 8630
* 8396 1
+ 8358 1318
= 8632 8633
* 17 285
+ 8635 5
* 8636 1
* 8635 1
+ 8638 59
= 8637 8639
all 8640
spec 80 5318 2014
spec 8641 122 8642
spec 8634 17 8643
subst 8610 8611 8334 8631 8644
= 8594 1421
refl 8593
law 8647
subst 8646 1286 5326 5374 8648
subst 8595 8608 8334 8645 8649
subst 8595 8334 8586 8607 8650
= 8591 1421
refl 8590
law 8653
subst 8652 1285 1286 2014 8654
subst 8592 8593 8586 8651 8655
= 1 8591
* 5387 17
* 8460 122
= 8659 1
+ 8523 156
* 5389 122
+ 8662 1481
= 8663 1
+ 8456 156
* 17 8616
+ 8666 1481
+ 8666 1
= 8667 8668
= 613 5318
spec 66 137 2014
spec 8670 17 8671
refl 8665
law 8673
subst 8669 156 1447 8672 8674
+ 1 1481
= 8663 8676
= 8662 1
subst 8678 8517 8456 8522 8528
refl 8661
law 8680
subst 8677 8523 8456 8679 8681
subst 8664 8665 8457 8675 8682
* 8460 1
+ 8524 613
= 8684 8685
* 122 285
+ 8687 5
* 8688 1
* 8687 1
+ 8690 59
= 8689 8691
all 8692
spec 80 758 2014
spec 8693 137 8694
spec 8686 17 8695
subst 8660 8661 8457 8683 8696
subst 8652 1285 5387 5407 8654
subst 8592 8658 8457 8697 8698
subst 8657 8590 8457 8699 8654
+ 1 8313
= 8579 8701
refl 8585
law 8703
subst 8702 156 1447 8672 8704
subst 8589 8321 8507 8552 8705
subst 8589 8507 8457 8511 8706
subst 8589 8457 8590 8700 8707
subst 8589 8590 8586 8656 8708
mp 8587 8588 8709
intro 8710
mp 8583 8584 8711
intro 8712
mp 8119 2014 8713
intro 8714
gen 8715
mp 1289 2014 8716
intro 8717
dne 8718
mp 8110 2014 8719
intro 8720
gen 8721
mp 1292 2014 8722
intro 8723
dne 8724
intro 8725
gen 8726
gen 8727
gen 8728
gen 8729
mp 1446 8578 8730
intro 8731
= 17 3190
imp 8733 89
imp 2761 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
= 122 5318
imp 8740 89
imp 7648 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
* 340 17
s 8747
= 7 8748
imp 8749 89
all 8750
imp 8751 89
* 1 8748
+ 8753 5
= 122 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8752 8759
imp 8760 89
imp 8761 89
all 8762
= 339 277
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 275 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
all 8773
spec 860 5 2014
spec 8774 1 8775
spec 858 122 8776
= 137 5359
imp 8778 89
imp 7741 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
spec 8782 1 2014
= 137 257
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 255 8790
imp 8791 89
= 265 277
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 275 8797
imp 8798 89
= 265 554
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 553 8804
imp 8805 89
imp 8799 8806
imp 2134 8807
all 8808
all 8809
= 179 2138
imp 8811 89
all 8812
imp 8813 89
+ 2143 17
= 137 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8814 8820
imp 8821 89
imp 8822 89
imp 8810 8823
imp 8824 89
imp 8825 89
imp 8792 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
spec 7646 17 2014
= 227 3221
imp 8833 89
all 8834
imp 8835 89
* 1 3221
+ 8837 51
= 122 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8836 8843
imp 8844 89
* 289 137
s 8846
= 385 8847
imp 8848 89
all 8849
imp 8850 89
* 1 8847
+ 8852 383
= 339 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8851 8858
imp 8859 89
imp 1226 8860
imp 381 8861
all 8862
all 8863
imp 8864 8762
imp 8865 89
imp 8866 89
imp 8845 8867
imp 8868 89
spec 8829 5 2014
mp 8845 2014 2014
= 310 2379
imp 8872 89
all 8873
imp 8874 89
= 7 901
imp 8876 89
all 8877
imp 8878 89
* 1 901
+ 8880 5
= 265 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8879 8886
imp 8887 89
s 309
* 8889 339
s 8890
= 549 8891
imp 8892 89
all 8893
imp 8894 89
* 1 8891
+ 8896 547
= 265 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8895 8902
imp 8903 89
imp 8888 8904
imp 8875 8905
* 289 265
s 8907
= 491 8908
imp 8909 89
all 8910
imp 8911 89
* 1 8908
+ 8913 489
= 285 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 8912 8919
imp 8920 89
imp 1031 8921
imp 7683 8922
all 8923
spec 8924 5 2014
spec 8906 1 8925
= 2998 1543
imp 8927 89
all 8928
imp 8929 89
= 5862 5
imp 8931 89
all 8932
imp 8933 89
imp 8934 4672
imp 3904 8935
spec 4681 265 4682
spec 8936 1237 8937
mp 381 8938 2014
spec 112 265 2014
mp 8930 8939 8940
mp 4205 8926 8941
mp 1226 8942 2014
intro 8943
intro 8944
gen 8945
gen 8946
mp 8864 2014 8947
mp 8761 8948 2014
intro 8949
mp 8866 8871 8950
intro 8951
mp 8869 8870 8952
intro 8953
mp 8831 8832 8954
intro 8955
mp 7648 2014 8956
* 4220 17
s 8958
= 1342 8959
imp 8960 89
all 8961
imp 8962 89
* 1 8959
+ 8964 1340
= 122 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8963 8970
imp 8971 89
= 1064 8959
imp 8973 89
all 8974
imp 8975 89
+ 8964 137
= 122 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8976 8982
imp 8983 89
* 7562 122
s 8985
= 3009 8986
imp 8987 89
all 8988
imp 8989 89
* 1 8986
+ 8991 339
= 137 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8990 8997
imp 8998 89
= 7 8986
imp 9000 89
all 9001
imp 9002 89
+ 8991 5
= 137 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
imp 9011 5757
imp 8999 9012
* 7687 137
s 9014
= 179 9015
imp 9016 89
all 9017
imp 9018 89
* 1 9015
+ 9020 17
= 339 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 9019 9026
imp 9027 89
= 7 9015
imp 9029 89
all 9030
imp 9031 89
+ 9020 5
= 339 9033
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 9032 9038
imp 9039 89
imp 9040 114
imp 9028 9041
all 9042
= 179 901
imp 9044 89
all 9045
imp 9046 89
+ 8880 17
= 265 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9047 9053
imp 9054 89
imp 8888 114
imp 9055 9056
all 9057
all 9058
= 285 975
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 973 9064
imp 9065 89
= 285 1117
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 1116 9071
imp 9072 89
imp 9073 114
imp 9066 9074
all 9075
all 9076
all 9077
spec 1130 17 2014
spec 9078 5 9079
spec 9059 311 9080
spec 9043 122 9081
spec 9013 5318 9082
mp 8984 9083 2014
= 3009 340
imp 9085 89
all 9086
imp 9087 89
= 3743 1237
imp 9089 89
all 9090
imp 9091 89
* 1237 122
s 9093
= 7 9094
imp 9095 89
all 9096
imp 9097 89
* 1 9094
+ 9099 5
= 137 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9098 9105
imp 9106 89
= 288 8986
imp 9108 89
all 9109
imp 9110 89
+ 8991 286
= 137 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9111 9117
imp 9118 89
imp 9107 9119
imp 9092 9120
imp 4205 8861
all 9122
spec 9123 137 2014
spec 9121 1 9124
spec 102 311 2014
mp 9088 9125 9126
mp 8761 9127 2014
mp 8972 9084 9128
mp 8740 8957 9129
intro 9130
mp 8743 8785 9131
intro 9132
mp 8784 2014 9133
intro 9134
gen 9135
mp 8763 8777 9136
intro 9137
dne 9138
intro 9139
mp 1408 2014 2014
intro 9141
intro 9142
mp 1410 2014 9143
intro 9144
dne 9145
mp 1408 9140 9146
intro 9147
mp 1244 2014 2014
intro 9149
intro 9150
mp 1410 2014 9151
intro 9152
dne 9153
mp 1244 9148 9154
intro 9155
mp 1411 2014 2014
intro 9157
intro 9158
mp 1413 2014 9159
intro 9160
dne 9161
mp 1411 9156 9162
intro 9163
mp 264 2014 2014
intro 9165
intro 9166
mp 1413 2014 9167
intro 9168
dne 9169
mp 264 9164 9170
intro 9171
mp 1414 9172 2014
mp 8746 2014 9173
intro 9174
gen 9175
mp 1416 2014 9176
intro 9177
dne 9178
mp 8739 2014 9179
intro 9180
gen 9181
mp 1419 2014 9182
intro 9183
dne 9184
intro 9185
gen 9186
gen 9187
gen 9188
mp 1432 8732 9189
intro 9190
= 5234 6081
imp 9192 89
all 9193
imp 9194 89
spec 1392 0 2014
+ 1 1791
= 9197 9197
spec 9193 0 2014
refl 9197
law 9200
mp 9198 9199 9201
intro 9202
mp 9195 9196 9203
intro 9204
gen 9205
gen 9206
mp 1396 9191 9207
intro 9208
= 5 51
= 17 51
= 1064 3221
imp 9212 89
all 9213
imp 9214 89
+ 8837 137
= 122 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9215 9221
imp 9222 89
= 7 3221
imp 9224 89
all 9225
imp 9226 89
+ 8837 5
= 122 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9227 9233
imp 9234 89
imp 9235 3082
imp 9223 9236
* 51 122
s 9238
= 179 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 17
= 137 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
= 7 9239
imp 9253 89
all 9254
imp 9255 89
+ 9244 5
= 137 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9256 9262
imp 9263 89
imp 9264 114
imp 9252 9265
all 9266
= 265 975
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
imp 973 9272
imp 9273 89
= 265 1117
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
imp 1116 9279
imp 9280 89
imp 9281 114
imp 9274 9282
all 9283
all 9284
all 9285
spec 1130 5 2014
spec 9286 1 9287
spec 1128 0 9288
spec 9267 17 9289
spec 9237 51 9290
mp 1370 9291 2014
mp 264 9292 2014
intro 9293
mp 1370 2014 2014
intro 9295
intro 9296
mp 1372 2014 9297
intro 9298
dne 9299
mp 1370 9294 9300
intro 9301
mp 1358 2014 2014
intro 9303
intro 9304
mp 1372 2014 9305
intro 9306
dne 9307
mp 1358 9302 9308
intro 9309
mp 1373 2014 2014
intro 9311
intro 9312
mp 1375 2014 9313
intro 9314
dne 9315
mp 1373 9310 9316
intro 9317
mp 1375 2014 9167
intro 9319
dne 9320
mp 264 9318 9321
intro 9322
mp 1376 9323 2014
mp 9211 2014 9324
intro 9325
gen 9326
mp 1378 2014 9327
intro 9328
dne 9329
mp 9210 2014 9330
intro 9331
gen 9332
mp 1381 2014 9333
intro 9334
dne 9335
intro 9336
gen 9337
gen 9338
mp 1385 9209 9339
intro 9340
= 1294 4709
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
+ 339 430
= 5106 9349
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
spec 9354 1 2014
= 1319 1317
spec 9343 5 2014
+ 137 3157
= 1 9360
refl 1317
law 9362
subst 9361 1317 1319 2014 9363
mp 9358 9359 9364
intro 9365
mp 9345 9357 9366
intro 9367
mp 9356 2014 9368
intro 9369
gen 9370
mp 1322 2014 9371
intro 9372
dne 9373
mp 9348 2014 9374
intro 9375
gen 9376
mp 1325 2014 9377
intro 9378
dne 9379
intro 9380
gen 9381
gen 9382
gen 9383
mp 1339 9341 9384
intro 9385
= 1463 4718
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
= 5458 580
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
+ 339 577
= 9401 580
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
+ 339 521
= 8198 9408
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
+ 265 2059
= 7781 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
* 382 143
+ 285 9424
= 9425 9408
imp 9426 89
all 9427
imp 9428 89
spec 9421 145 2014
* 285 145
+ 265 9431
* 285 25
+ 137 9433
= 9432 9434
spec 9427 25 2014
= 9425 1
+ 5480 577
* 382 137
+ 285 9439
+ 9440 5867
= 9441 1
+ 339 5853
+ 9443 577
+ 265 3931
+ 9445 5867
= 9446 1
+ 9401 5853
+ 265 5867
+ 9449 3931
= 9450 1
+ 580 5853
+ 8245 3931
= 9453 1
+ 8635 137
+ 7612 9455
* 382 145
+ 339 9457
= 1 9458
= 9458 1
+ 7612 8635
+ 137 9461
+ 383 7769
+ 339 9463
= 9464 1
+ 137 8635
+ 7612 9466
+ 339 7769
+ 383 9468
+ 383 1
= 9469 9470
spec 5399 8635 5400
refl 9467
law 9473
subst 9471 9466 9455 9472 9474
+ 339 9470
+ 383 4899
= 9476 9477
+ 265 8
+ 5 2985
= 9479 9480
all 9481
spec 34 137 2014
spec 9482 7612 9483
spec 9478 8635 9484
subst 9465 9467 9456 9475 9485
= 9458 4899
= 9457 1
* 285 42
* 382 1775
= 9490 1
+ 579 5853
+ 519 3931
= 9493 1
+ 7612 5853
+ 383 3931
= 9496 9470
* 1 382
= 521 9498
spec 66 285 2014
spec 9499 17 9500
refl 9495
law 9502
subst 9497 5853 8635 9501 9503
+ 1 3931
= 9493 9505
spec 9499 1 9500
refl 9492
law 9508
subst 9506 579 7612 9507 9509
subst 9494 9495 9461 9504 9510
* 382 8
+ 519 521
= 9512 9513
* 546 8
+ 2057 2059
= 9515 9516
all 9517
spec 74 285 2014
spec 9518 1 9519
spec 9514 17 9520
subst 9491 9492 9461 9511 9521
= 9457 521
refl 9433
law 9524
subst 9523 25 42 4691 9525
subst 9488 9489 9461 9522 9526
refl 9434
law 9528
subst 9487 9433 9461 9527 9529
subst 9460 9462 9456 9486 9530
subst 9459 9434 9456 9531 9529
+ 7612 137
+ 9533 8635
+ 383 339
+ 9535 7769
= 9536 1
+ 9535 1
= 9538 9477
* 17 546
+ 9540 5
+ 9541 1
+ 9540 8
= 9542 9543
all 9544
spec 23 7612 2014
spec 9545 137 9546
spec 9539 8635 9547
subst 9537 9467 9456 9475 9548
+ 9533 5853
+ 9535 3931
= 9551 9538
refl 9550
law 9553
subst 9552 5853 8635 9501 9554
= 9453 9505
= 8245 1
+ 137 7612
spec 5399 7612 5400
= 8245 4899
refl 580
law 9561
subst 9560 579 7612 9507 9562
subst 9557 9558 9533 9559 9563
refl 9452
law 9565
subst 9556 580 9533 9564 9566
subst 9454 9550 9534 9555 9567
subst 9454 9534 9456 9549 9568
subst 9454 9456 9434 9532 9569
= 9450 9505
refl 9448
law 9572
subst 9571 9401 580 2014 9573
subst 9451 9452 9434 9570 9574
+ 8635 339
+ 286 9576
= 1 9450
+ 286 339
+ 9579 8635
* 17 382
+ 9581 265
+ 9582 7769
= 9583 1
+ 339 8635
+ 286 9585
+ 265 7769
+ 9581 9587
+ 9581 1
= 9588 9589
+ 1 265
= 2985 9591
spec 15 339 2014
spec 9592 8635 9593
refl 9586
law 9595
subst 9590 9585 9576 9594 9596
+ 9582 1
+ 9581 2985
= 9598 9599
* 122 546
+ 9601 5
+ 9602 1
+ 9601 8
= 9603 9604
all 9605
spec 23 286 2014
spec 9606 339 9607
spec 9600 8635 9608
subst 9584 9586 9577 9597 9609
+ 9579 5853
+ 9582 3931
= 9612 9598
refl 9611
law 9614
subst 9613 5853 8635 9501 9615
= 9449 1
+ 339 286
spec 9592 286 9593
= 9449 2985
spec 9499 5 9500
refl 9401
law 9622
subst 9620 577 286 9621 9623
subst 9617 9618 9579 9619 9624
subst 9571 9401 9579 9625 9573
subst 9451 9611 9580 9616 9626
subst 9451 9580 9577 9610 9627
subst 9578 9448 9577 9628 9573
+ 9576 286
+ 7769 265
+ 9631 9581
= 9632 1
+ 8635 9579
+ 7769 9589
+ 7769 1
+ 9581 9636
= 9635 9637
+ 7816 8
+ 7816 1
+ 5 9640
= 9639 9641
all 9642
spec 34 8635 2014
spec 9643 286 9644
spec 9638 339 9645
+ 8635 9618
+ 265 9581
+ 7769 9648
= 9649 9636
refl 9647
law 9651
subst 9650 9618 9579 9619 9652
+ 9631 1
+ 7769 2985
= 9654 9655
+ 7816 5
+ 9657 1
= 9658 9639
all 9659
spec 23 8635 2014
spec 9660 339 9661
spec 9656 286 9662
subst 9633 9647 9634 9653 9663
subst 9633 9634 9577 9646 9664
+ 9576 577
+ 9631 5867
= 9667 9654
refl 9666
law 9669
subst 9668 577 286 9621 9670
+ 1 5867
= 9446 9672
= 9445 1
= 9445 2985
refl 9443
law 9676
subst 9675 5853 8635 9501 9677
subst 9674 9585 9576 9594 9678
refl 9444
law 9680
subst 9673 9443 9576 9679 9681
subst 9447 9666 9630 9671 9682
subst 9447 9630 9577 9665 9683
subst 9447 9577 9448 9629 9684
subst 9447 9448 9434 9575 9685
= 9441 9672
refl 9438
law 9688
subst 9687 5480 9443 2014 9689
subst 9442 9444 9434 9686 9690
+ 8687 265
+ 286 9692
= 1 9441
+ 9692 286
* 137 382
+ 9696 285
+ 9697 9581
= 9698 1
+ 286 265
+ 8687 9700
+ 9696 9589
+ 9696 1
+ 9581 9703
= 9702 9704
* 339 546
+ 9706 8
+ 9706 1
+ 5 9708
= 9707 9709
all 9710
spec 34 8687 2014
spec 9711 286 9712
spec 9705 265 9713
+ 265 286
+ 8687 9715
+ 285 9581
+ 9696 9717
= 9718 9703
+ 1 285
= 2998 9720
spec 15 265 2014
spec 9721 286 9722
refl 9716
law 9724
subst 9719 9715 9700 9723 9725
+ 9697 1
+ 9696 2998
= 9727 9728
+ 9706 5
+ 9730 1
= 9731 9707
all 9732
spec 23 8687 2014
spec 9733 265 9734
spec 9729 286 9735
subst 9699 9716 9701 9726 9736
subst 9699 9701 9693 9714 9737
+ 9692 577
+ 9697 5867
= 9740 9727
refl 9739
law 9742
subst 9741 577 286 9621 9743
= 9440 1
+ 265 8687
spec 9721 8687 9722
= 9440 2998
spec 9499 122 9500
refl 5480
law 9750
subst 9748 5479 8687 9749 9751
subst 9745 9746 9692 9747 9752
subst 9687 5480 9692 9753 9689
subst 9442 9739 9695 9744 9754
subst 9442 9695 9693 9738 9755
subst 9694 9438 9693 9756 9689
+ 286 8687
+ 265 9758
+ 9581 9696
+ 285 9760
= 9761 1
+ 286 9746
+ 285 9696
+ 9581 9764
= 9765 9589
refl 9763
law 9767
subst 9766 9746 9692 9747 9768
+ 285 9589
+ 9581 2998
= 9770 9771
+ 382 8
+ 5 5862
= 9773 9774
all 9775
spec 34 265 2014
spec 9776 286 9777
spec 9772 8687 9778
subst 9762 9763 9693 9769 9779
= 9425 2998
= 9424 1
* 285 1775
* 382 1724
= 9784 1
+ 577 5479
+ 5867 9439
= 9787 1
+ 286 5479
+ 9581 9439
= 9790 9589
refl 9789
law 9792
subst 9791 5479 8687 9749 9793
+ 1 9439
= 9787 9795
refl 9786
law 9797
subst 9796 577 286 9621 9798
subst 9788 9789 9758 9794 9799
* 382 25
+ 5867 521
= 9801 9802
spec 9518 5 9519
spec 9803 122 9804
subst 9785 9786 9758 9800 9805
= 9424 521
spec 3693 5 3694
refl 9431
law 9809
subst 9807 145 1775 9808 9810
subst 9782 9783 9758 9806 9811
refl 9432
law 9813
subst 9781 9431 9758 9812 9814
subst 9437 9759 9693 9780 9815
subst 9437 9693 9438 9757 9816
subst 9437 9438 9434 9691 9817
mp 9435 9436 9818
intro 9819
mp 9429 9430 9820
intro 9821
mp 9423 2014 9822
intro 9823
gen 9824
mp 9404 2014 9825
intro 9826
dne 9827
mp 9415 2014 9828
intro 9829
gen 9830
mp 9407 2014 9831
intro 9832
dne 9833
mp 9400 2014 9834
intro 9835
gen 9836
mp 1289 2014 9837
intro 9838
dne 9839
mp 9393 2014 9840
intro 9841
gen 9842
mp 1292 2014 9843
intro 9844
dne 9845
intro 9846
intro 9847
gen 9848
gen 9849
gen 9850
gen 9851
mp 1315 9386 9852
intro 9853
imp 1420 89
all 9855
imp 9856 89
imp 1282 9857
all 9858
imp 1382 89
all 9860
imp 9861 89
ind 1282
spec 9860 51 2014
spec 788 1 2014
mp 788 9864 9865
intro 9866
mp 9862 9863 9867
imp 7436 89
all 9869
imp 9870 89
spec 9869 3688 2014
s 8616
+ 9873 1
= 9874 4222
imp 9875 89
all 9876
imp 9877 89
+ 4227 8616
= 17 9879
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
imp 9878 9884
imp 9885 89
imp 9886 89
imp 7425 9887
imp 9888 89
imp 9889 89
imp 264 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 427 9898
imp 1241 562
all 9900
all 9901
s 8687
+ 9903 1
= 9904 1250
imp 9905 89
all 9906
imp 9907 89
+ 1255 8687
= 17 9909
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 9908 9914
imp 9915 89
imp 9916 89
imp 9902 9917
imp 9918 89
imp 9919 89
imp 264 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 576 9928
all 9929
spec 1278 17 2014
spec 9930 5 9931
spec 9899 1 9932
mp 338 9933 2014
mp 1275 9872 9934
intro 9935
mp 9871 2014 9936
intro 9937
gen 9938
mp 1281 2014 9939
intro 9940
dne 9941
intro 9942
gen 9943
mp 9859 9868 9944
gen 9945
mp 1284 9854 9946
intro 9947
s 8302
+ 9949 1
= 9950 4222
imp 9951 89
all 9952
imp 9953 89
+ 4227 8302
= 17 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9954 9960
imp 9961 89
imp 9962 89
imp 7425 9963
imp 9964 89
imp 9965 89
imp 264 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
* 339 285
s 9975
+ 9976 1
= 9977 7564
imp 9978 89
all 9979
imp 9980 89
+ 7569 9975
= 17 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9981 9987
imp 9988 89
imp 9989 89
imp 7655 9990
imp 9991 89
imp 9992 89
imp 264 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
= 7 898
imp 10002 89
all 10003
imp 10004 89
* 1 898
+ 10006 5
= 265 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 10005 10012
imp 10013 89
imp 10014 284
imp 7558 10015
all 10016
all 10017
imp 10018 89
imp 9989 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 1031 284
imp 7683 10027
all 10028
all 10029
imp 10030 89
imp 7702 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
= 546 1172
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 1170 10044
imp 10045 89
imp 10046 284
imp 269 10047
all 10048
all 10049
imp 10050 89
imp 326 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
all 10059
all 10060
spec 1195 5 2014
spec 10061 1 10062
spec 1193 309 10063
spec 10039 1447 10064
* 265 382
s 10066
+ 10067 1
= 10068 7689
imp 10069 89
all 10070
imp 10071 89
+ 7694 10066
= 17 10073
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10072 10078
imp 10079 89
imp 10080 89
imp 7686 10081
imp 10082 89
imp 10083 89
imp 264 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
= 179 2527
imp 10093 89
all 10094
imp 10095 89
imp 10096 2452
all 10097
all 10098
* 285 546
s 10100
+ 10101 1
s 2379
* 10103 5
s 10104
= 10102 10105
imp 10106 89
all 10107
imp 10108 89
* 1 10105
+ 10110 10100
= 17 10111
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10109 10116
imp 10117 89
imp 10118 89
imp 10099 10119
imp 10120 89
imp 10121 89
imp 264 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
= 122 257
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
imp 255 10135
imp 10136 89
= 339 496
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
imp 495 10142
imp 10143 89
imp 8770 10144
imp 7683 10145
all 10146
all 10147
= 122 10073
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10072 10153
imp 10154 89
imp 10155 89
imp 10148 10156
imp 10157 89
imp 10158 89
imp 10137 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
spec 10128 5 2014
spec 10162 1 2014
= 227 9239
imp 10167 89
all 10168
imp 10169 89
+ 9244 51
= 137 10171
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 10170 10176
imp 10177 89
= 245 1543
imp 10179 89
all 10180
imp 10181 89
* 51 137
s 10183
= 7 10184
imp 10185 89
all 10186
imp 10187 89
* 1 10184
+ 10189 5
= 339 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10188 10195
imp 10196 89
imp 10197 9235
imp 10182 10198
spec 10017 0 2014
spec 10199 51 10200
spec 675 339 2014
mp 4189 10201 10202
mp 10178 10203 2014
mp 264 2014 10204
= 5 285
imp 10206 89
* 289 339
s 10208
= 549 10209
imp 10210 89
all 10211
imp 10212 89
* 1 10209
+ 10214 547
= 265 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10213 10220
imp 10221 89
+ 289 1
= 10223 2379
imp 10224 89
all 10225
imp 10226 89
+ 8889 1
= 10228 2467
imp 10229 89
all 10230
imp 10231 89
* 8889 265
s 10233
= 7 10234
imp 10235 89
all 10236
imp 10237 89
* 1 10234
+ 10239 5
= 285 10240
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10238 10245
imp 10246 89
* 8889 137
s 10248
= 7 10249
imp 10250 89
all 10251
imp 10252 89
* 1 10249
+ 10254 5
= 339 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10253 10260
imp 10261 89
imp 10247 10262
imp 10232 10263
imp 1179 10014
imp 10096 10265
all 10266
spec 10267 6 2014
spec 10264 9498 10268
= 10228 6
imp 10270 89
all 10271
imp 10272 89
imp 4672 10273
spec 185 6 2014
spec 10274 285 10275
mp 2134 10276 2014
mp 10227 10269 10277
* 309 265
s 10279
= 7 10280
imp 10281 89
all 10282
imp 10283 89
* 1 10280
+ 10285 5
= 285 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10284 10291
imp 10292 89
= 491 10234
imp 10294 89
all 10295
imp 10296 89
+ 10239 489
= 285 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 10297 10303
imp 10304 89
imp 10293 10305
imp 3930 10306
* 289 285
s 10308
= 2439 10309
imp 10310 89
all 10311
imp 10312 89
* 1 10309
+ 10314 2437
= 382 10315
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 10313 10320
imp 10321 89
imp 1179 10322
imp 4283 10323
all 10324
spec 10325 5 2014
spec 10307 1 10326
mp 2134 10327 2014
all 10267
= 179 6903
imp 10330 89
all 10331
imp 10332 89
imp 10333 1212
all 10334
all 10335
= 310 2467
imp 10337 89
all 10338
imp 10339 89
imp 1124 10293
imp 10340 10341
imp 10336 10342
= 179 7099
imp 10344 89
all 10345
imp 10346 89
* 178 546
s 10348
= 7 10349
imp 10350 89
all 10351
imp 10352 89
* 1 10349
+ 10354 5
= 488 10355
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 10353 10360
imp 10361 89
imp 10362 1179
imp 10347 10363
all 10364
all 10365
imp 10014 1179
imp 10096 10367
imp 10366 10368
all 10369
* 178 488
s 10371
= 7 10372
imp 10373 89
all 10374
imp 10375 89
* 1 10372
+ 10377 5
= 2436 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10376 10383
imp 10384 89
imp 10385 1211
imp 1016 10386
all 10387
all 10388
imp 1031 1211
imp 1219 10390
imp 10389 10391
all 10392
all 10393
* 178 2436
s 10395
= 7 10396
imp 10397 89
all 10398
imp 10399 89
* 1 10396
+ 10401 5
= 2820 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10400 10407
imp 10408 89
= 488 1024
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 1022 10414
imp 10415 89
imp 10409 10416
imp 1016 10417
all 10418
all 10419
= 382 1143
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 1141 10425
imp 10426 89
imp 10427 10362
imp 1219 10428
imp 10420 10429
all 10430
all 10431
all 10432
* 178 2820
s 10434
= 7 10435
imp 10436 89
all 10437
imp 10438 89
* 1 10435
+ 10440 5
= 7036 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10439 10446
imp 10447 89
imp 10448 1031
imp 1016 10449
all 10450
all 10451
imp 1226 10385
imp 1219 10453
imp 10452 10454
all 10455
all 10456
all 10457
all 10458
= 7292 1204
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 1202 10464
imp 10465 89
imp 10466 1031
imp 1016 10467
all 10468
all 10469
= 2820 1024
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 1022 10475
imp 10476 89
imp 1226 10477
imp 1219 10478
imp 10470 10479
all 10480
all 10481
all 10482
all 10483
all 10484
spec 1235 339 2014
spec 10485 137 10486
spec 10459 122 10487
spec 10433 17 10488
spec 10394 1543 10489
spec 10370 5 10490
spec 10343 1 10491
mp 10329 10492 2014
mp 7558 10493 2014
mp 284 10494 2014
mp 10014 10328 10495
mp 10222 10278 10496
intro 10497
= 25 382
imp 10499 89
all 10500
imp 10501 89
imp 1653 4672
imp 131 10503
spec 220 5 2014
spec 10504 285 10505
= 310 6
imp 10507 89
all 10508
imp 10509 89
imp 10510 131
spec 811 5 2014
spec 10511 285 10512
mp 7558 10513 2014
mp 10502 10506 10514
mp 10207 10515 2014
mp 2134 10498 10516
mp 561 2014 10517
intro 10518
* 17 488
s 10520
+ 10521 1
s 6
* 10523 137
s 10524
= 10522 10525
imp 10526 89
all 10527
imp 10528 89
* 1 10525
+ 10530 10520
= 339 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10529 10536
imp 10537 89
subst 731 5 285 2014 7531
s 2467
* 10540 137
s 10541
= 491 10542
imp 10543 89
all 10544
imp 10545 89
* 1 10542
+ 10547 489
= 339 10548
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 10546 10553
imp 10554 89
* 2379 122
s 10556
= 7 10557
imp 10558 89
all 10559
imp 10560 89
* 1 10557
+ 10562 5
= 137 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10561 10568
imp 10569 89
= 3757 10557
imp 10571 89
all 10572
imp 10573 89
+ 10562 285
= 137 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10574 10580
imp 10581 89
+ 2379 1
* 2467 137
s 10584
= 10583 10585
imp 10586 89
all 10587
imp 10588 89
* 1 10585
+ 10590 382
= 339 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10589 10596
imp 10597 89
= 7 10585
imp 10599 89
all 10600
imp 10601 89
+ 10590 5
= 339 10603
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
imp 10602 10608
imp 10609 89
imp 10610 6571
imp 10598 10611
* 2527 339
s 10613
= 179 10614
imp 10615 89
all 10616
imp 10617 89
* 1 10614
+ 10619 17
= 265 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10618 10625
imp 10626 89
= 7 10614
imp 10628 89
all 10629
imp 10630 89
+ 10619 5
= 265 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10631 10637
imp 10638 89
imp 10639 114
imp 10627 10640
all 10641
= 179 10280
imp 10643 89
all 10644
imp 10645 89
+ 10285 17
= 285 10647
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
imp 10646 10652
imp 10653 89
imp 10293 114
imp 10654 10655
all 10656
all 10657
= 382 975
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 973 10663
imp 10664 89
= 382 1117
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 1116 10670
imp 10671 89
imp 10672 114
imp 10665 10673
all 10674
all 10675
all 10676
spec 1130 122 2014
spec 10677 17 10678
spec 10658 285 10679
spec 10642 265 10680
spec 10612 1 10681
* 2379 339
s 10683
= 3757 10684
imp 10685 89
all 10686
imp 10687 89
* 1 10684
+ 10689 285
= 265 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10688 10695
imp 10696 89
= 10583 2379
imp 10698 89
all 10699
imp 10700 89
+ 2467 1
= 10702 2467
imp 10703 89
all 10704
imp 10705 89
* 2467 265
s 10707
= 7 10708
imp 10709 89
all 10710
imp 10711 89
* 1 10708
+ 10713 5
= 285 10714
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 10712 10719
imp 10720 89
imp 10721 10610
imp 10706 10722
spec 10267 285 2014
spec 10723 265 10724
spec 102 1543 2014
mp 10701 10725 10726
mp 10697 10727 2014
mp 10582 10682 10728
= 179 938
imp 10730 89
all 10731
imp 10732 89
* 1 938
+ 10734 17
= 339 10735
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 10733 10740
imp 10741 89
subst 10742 5 285 2014 2014
mp 10570 10729 10743
subst 10555 265 1 10744 2014
subst 10538 285 5 10539 10745
mp 561 2014 10746
intro 10747
mp 10207 10519 10748
intro 10749
dne 10750
intro 10751
intro 10752
gen 10753
gen 10754
mp 7655 2014 10755
mp 9989 10756 2014
intro 10757
mp 9992 10205 10758
intro 10759
mp 9995 10166 10760
intro 10761
mp 10164 10165 10762
intro 10763
intro 10764
mp 10018 2014 2014
intro 10766
intro 10767
mp 10020 2014 10768
intro 10769
dne 10770
mp 10018 10765 10771
intro 10772
mp 9989 2014 2014
intro 10774
intro 10775
mp 10020 2014 10776
intro 10777
dne 10778
mp 9989 10773 10779
intro 10780
mp 10021 10781 2014
mp 10130 2014 10782
intro 10783
gen 10784
mp 10023 2014 10785
intro 10786
dne 10787
mp 10092 2014 10788
intro 10789
gen 10790
mp 10026 10065 10791
intro 10792
dne 10793
intro 10794
mp 326 2014 2014
intro 10796
intro 10797
mp 328 2014 10798
intro 10799
dne 10800
mp 326 10795 10801
intro 10802
mp 308 2014 2014
intro 10804
intro 10805
mp 328 2014 10806
intro 10807
dne 10808
mp 308 10803 10809
intro 10810
mp 329 2014 2014
intro 10812
intro 10813
mp 331 2014 10814
intro 10815
dne 10816
mp 329 10811 10817
intro 10818
mp 331 2014 9167
intro 10820
dne 10821
mp 264 10819 10822
intro 10823
mp 332 10824 2014
mp 10001 2014 10825
intro 10826
gen 10827
mp 334 2014 10828
intro 10829
dne 10830
mp 9974 2014 10831
intro 10832
gen 10833
mp 337 2014 10834
intro 10835
dne 10836
intro 10837
gen 10838
gen 10839
gen 10840
mp 1279 9948 10841
intro 10842
* 309 285
s 10844
= 7 10845
imp 10846 89
all 10847
imp 10848 89
* 1 10845
+ 10850 5
= 382 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10849 10856
imp 10857 89
imp 10858 89
all 10859
imp 1211 89
all 10861
imp 10862 89
= 488 277
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 275 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
all 10873
spec 860 265 2014
spec 10874 339 10875
spec 10863 5 10876
= 179 10845
imp 10878 89
all 10879
imp 10880 89
+ 10850 17
= 382 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10881 10887
imp 10888 89
* 311 382
s 10890
= 7 10891
imp 10892 89
all 10893
imp 10894 89
* 1 10891
+ 10896 5
= 546 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10895 10902
imp 10903 89
* 311 265
s 10905
= 179 10906
imp 10907 89
all 10908
imp 10909 89
* 1 10906
+ 10911 17
= 285 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10910 10917
imp 10918 89
= 7 10906
imp 10920 89
all 10921
imp 10922 89
+ 10911 5
= 285 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10923 10929
imp 10930 89
imp 10931 114
imp 10919 10932
* 340 285
s 10934
= 179 10935
imp 10936 89
all 10937
imp 10938 89
* 1 10935
+ 10940 17
= 382 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10939 10946
imp 10947 89
= 7 10935
imp 10949 89
all 10950
imp 10951 89
+ 10940 5
= 382 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10952 10958
imp 10959 89
imp 10960 114
imp 10948 10961
all 10962
* 309 382
s 10964
= 179 10965
imp 10966 89
all 10967
imp 10968 89
* 1 10965
+ 10970 17
= 546 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10969 10976
imp 10977 89
= 7 10965
imp 10979 89
all 10980
imp 10981 89
+ 10970 5
= 546 10983
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10982 10988
imp 10989 89
imp 10990 114
imp 10978 10991
all 10992
all 10993
= 488 975
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 973 10999
imp 11000 89
= 488 1117
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 1116 11006
imp 11007 89
imp 11008 114
imp 11001 11009
all 11010
all 11011
all 11012
spec 1130 339 2014
spec 11013 137 11014
spec 10994 17 11015
spec 10963 1 11016
spec 10933 5 11017
= 1064 339
imp 11019 89
all 11020
imp 11021 89
imp 10904 10931
imp 11022 11023
imp 269 10363
all 11025
spec 11026 17 2014
spec 11024 1 11027
mp 4668 11028 2014
mp 10858 11029 2014
mp 8888 11018 11030
mp 9055 11031 2014
subst 10904 1 5 11032 2014
mp 10889 2014 11033
intro 11034
gen 11035
mp 10860 10877 11036
intro 11037
dne 11038
intro 11039
intro 11040
intro 11041
gen 11042
gen 11043
gen 11044
gen 11045
gen 11046
gen 11047
gen 11048
mp 1236 10843 11049
intro 11050
imp 885 827
imp 541 11052
all 11053
= 4916 5
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11054 11059
imp 11060 89
imp 11061 89
imp 541 11062
imp 11063 89
imp 11064 89
all 11065
+ 265 122
+ 11067 1
= 11068 5
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 830 11073
imp 11074 89
imp 11075 89
imp 541 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
spec 840 123 2014
spec 11081 5 11082
imp 1211 284
imp 381 11084
all 11085
all 11086
imp 11087 89
imp 1512 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 1179 1150
imp 269 11097
all 11098
all 11099
imp 11100 89
all 11101
= 8 339
imp 11103 89
all 11104
imp 11105 89
imp 11106 827
imp 541 11107
all 11108
imp 1211 1150
imp 381 11110
all 11111
all 11112
imp 11113 89
all 11114
imp 11115 89
imp 6442 11116
imp 11109 11117
imp 541 11118
imp 10362 1150
imp 1016 11120
all 11121
all 11122
imp 11123 89
all 11124
imp 11125 89
imp 3002 11126
imp 830 11127
imp 541 11128
all 11129
= 2436 1024
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 1022 11135
imp 11136 89
imp 11137 1150
imp 1016 11138
all 11139
all 11140
imp 11141 89
all 11142
imp 11143 89
imp 8934 11144
imp 830 11145
imp 541 11146
all 11147
all 11148
spec 1163 137 2014
spec 11149 122 11150
spec 11130 17 11151
spec 11119 1 11152
mp 541 11153 2014
mp 11054 11154 2014
= 4899 4915
imp 11156 89
all 11157
imp 11158 89
= 2985 11067
imp 11160 89
all 11161
imp 11162 89
imp 11072 6442
imp 11163 11164
= 2998 17
imp 11166 89
all 11167
imp 11168 89
imp 118 3002
imp 11169 11170
all 11171
spec 135 137 2014
spec 11172 4904 11173
spec 11165 1 11174
= 4904 4904
spec 11157 5 2014
refl 4904
law 11178
mp 11176 11177 11179
intro 11180
mp 11159 11175 11181
mp 11058 11182 2014
mp 4903 11155 11183
imp 10362 284
imp 2134 11185
all 11186
all 11187
imp 11188 89
imp 6963 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
s 3441
= 1064 11198
imp 11199 89
all 11200
imp 11201 89
* 1 11198
+ 11203 137
= 5 11204
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 11202 11209
imp 11210 89
= 137 10007
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 10005 11216
imp 11217 89
= 122 10007
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 10005 11223
imp 11224 89
imp 11218 11225
imp 381 11226
all 11227
all 11228
imp 11229 89
imp 11211 11230
imp 11231 89
imp 11232 89
all 11233
imp 11106 933
imp 541 11235
all 11236
imp 6446 452
imp 541 11238
all 11239
* 1237 137
s 11241
= 179 11242
imp 11243 89
all 11244
imp 11245 89
* 1 11242
+ 11247 17
= 5 11248
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 11246 11253
imp 11254 89
= 339 1024
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 1022 11260
imp 11261 89
imp 11262 1038
imp 2134 11263
all 11264
all 11265
imp 11266 89
imp 11255 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 823 11272
imp 11240 11273
imp 470 11274
imp 823 889
imp 541 11276
all 11277
= 5 9048
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 9047 11283
imp 11284 89
= 265 1172
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 1170 11290
imp 11291 89
= 122 1172
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 1170 11297
imp 11298 89
imp 11292 11299
imp 1016 11300
all 11301
all 11302
imp 11303 89
imp 11285 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 885 11309
imp 11278 11310
imp 881 11311
all 11312
spec 1054 1 2014
spec 1053 5 11314
spec 11313 122 11315
spec 11275 17 11316
mp 249 11317 2014
mp 11237 11318 2014
= 11068 17
imp 11320 89
all 11321
imp 11322 89
= 123 11067
imp 11324 89
all 11325
imp 11326 89
+ 285 137
= 138 11328
imp 11329 89
all 11330
imp 11331 89
+ 11328 1
= 11333 5
imp 11334 89
all 11335
imp 11336 89
imp 11337 1135
imp 11332 11338
spec 6013 4915 6014
spec 11339 5 11340
= 4793 4915
spec 11325 339 2014
spec 4689 339 4690
mp 11342 11343 11344
intro 11345
mp 11327 11341 11346
mp 11323 11347 2014
mp 127 11319 11348
= 3743 2333
imp 11350 89
all 11351
imp 11352 89
+ 2338 265
= 17 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11353 11359
imp 11360 89
imp 10385 284
imp 2329 11362
all 11363
all 11364
imp 11365 89
imp 11361 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
spec 11372 1 2014
imp 1211 11225
imp 381 11376
all 11377
all 11378
imp 11379 89
imp 11211 11380
imp 11381 89
spec 11192 17 2014
mp 11211 2014 2014
= 339 10286
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 10284 11389
imp 11390 89
= 137 10286
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 10284 11396
imp 11397 89
imp 11391 11398
imp 3904 11399
= 339 1172
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 1170 11405
imp 11406 89
imp 11292 11407
imp 2329 11408
all 11409
spec 11410 5 2014
spec 11400 1 11411
mp 381 11412 2014
* 309 546
s 11414
= 7 11415
imp 11416 89
all 11417
imp 11418 89
* 1 11415
+ 11420 5
= 488 11421
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 11419 11426
imp 11427 89
imp 11428 11391
imp 3904 11429
imp 10385 11292
imp 2329 11431
all 11432
spec 11433 5 2014
spec 11430 1 11434
mp 381 11435 2014
mp 1211 11436 2014
mp 11218 11413 11437
intro 11438
intro 11439
gen 11440
gen 11441
mp 11379 11384 11442
intro 11443
mp 11382 11383 11444
intro 11445
mp 11194 11375 11446
intro 11447
intro 11448
mp 11229 2014 2014
intro 11450
intro 11451
mp 11231 2014 11452
intro 11453
dne 11454
mp 11229 11449 11455
intro 11456
intro 11384
intro 11458
mp 11231 2014 11459
intro 11460
dne 11461
mp 11211 11457 11462
intro 11463
mp 11232 11464 2014
mp 11374 2014 11465
intro 11466
gen 11467
mp 11234 11349 11468
intro 11469
dne 11470
mp 11197 2014 11471
intro 11472
gen 11473
mp 11102 11184 11474
intro 11475
dne 11476
intro 11477
mp 11058 2014 2014
intro 11479
intro 11480
mp 11060 2014 11481
intro 11482
dne 11483
mp 11058 11478 11484
intro 11485
mp 11054 2014 2014
intro 11487
intro 11488
mp 11060 2014 11489
intro 11490
dne 11491
mp 11054 11486 11492
intro 11493
mp 11061 2014 2014
intro 11495
intro 11496
mp 11063 2014 11497
intro 11498
dne 11499
mp 11061 11494 11500
intro 11501
mp 11063 2014 2727
intro 11503
dne 11504
mp 541 11502 11505
intro 11506
mp 11064 11507 2014
mp 11096 2014 11508
intro 11509
gen 11510
mp 11066 11083 11511
intro 11512
dne 11513
gen 11514
gen 11515
gen 11516
gen 11517
mp 1196 11051 11518
intro 11519
imp 1179 11225
imp 545 11521
all 11522
all 11523
imp 11524 89
all 11525
imp 11526 89
imp 823 11527
all 11528
= 25 17
imp 11530 89
all 11531
imp 11532 89
spec 11528 5 2014
spec 102 5 2014
mp 11533 11534 11535
intro 11536
= 179 311
imp 11538 89
all 11539
imp 11540 89
imp 11541 11521
all 11542
all 11543
imp 11544 89
all 11545
imp 11546 89
imp 698 11547
imp 11528 11548
all 11549
= 2 17
imp 11551 89
all 11552
imp 11553 89
imp 757 1151
all 11555
all 11556
imp 11557 89
all 11558
imp 11559 89
imp 11554 11560
ind 11528
= 0 277
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
imp 275 11567
imp 11568 89
imp 10014 11569
imp 757 11570
all 11571
all 11572
spec 11558 0 2014
= 310 0
imp 11575 89
all 11576
imp 11577 89
imp 107 4672
imp 11578 11579
spec 4681 0 4682
spec 11580 5 11581
mp 757 11582 2014
spec 107 5 2014
mp 11554 11583 11584
mp 4770 4771 11585
intro 11586
dne 11587
intro 11588
intro 11589
gen 11590
gen 11591
mp 11573 11574 11592
intro 11593
intro 11594
mp 11561 11562 11595
mp 823 2014 2014
= 179 340
imp 11598 89
all 11599
imp 11600 89
imp 1211 1038
imp 11601 11602
all 11603
all 11604
imp 11605 89
all 11606
imp 11607 89
imp 10293 89
all 11609
imp 1179 89
all 11611
imp 11612 89
= 546 277
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 275 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
all 11623
spec 860 339 2014
spec 11624 137 11625
spec 11613 5 11626
imp 10362 11299
imp 1241 11628
all 11629
all 11630
imp 11631 89
all 11632
imp 11633 89
* 311 339
s 11635
= 179 11636
imp 11637 89
all 11638
imp 11639 89
* 1 11636
+ 11641 17
= 5 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11640 11647
imp 11648 89
imp 11407 11299
imp 269 11650
all 11651
all 11652
imp 11653 89
imp 11649 11654
imp 11655 89
imp 11656 89
all 11657
imp 11106 2083
imp 541 11659
all 11660
* 340 265
s 11662
= 179 11663
imp 11664 89
all 11665
imp 11666 89
* 1 11663
+ 11668 17
= 5 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11667 11674
imp 11675 89
= 265 1204
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 1202 11681
imp 11682 89
= 122 1204
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
imp 1202 11688
imp 11689 89
imp 11683 11690
imp 381 11691
all 11692
all 11693
imp 11694 89
imp 11676 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11106 11700
imp 11661 11701
imp 3055 11702
= 59 285
imp 11704 89
all 11705
imp 11706 89
imp 823 11707
imp 541 11708
all 11709
= 5 10882
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 10881 11715
imp 11716 89
= 285 10355
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 10353 11722
imp 11723 89
= 122 10355
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 10353 11729
imp 11730 89
imp 11724 11731
imp 1016 11732
all 11733
all 11734
imp 11735 89
imp 11717 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 6446 11741
imp 11710 11742
imp 3090 11743
all 11744
= 382 1024
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 1022 11750
imp 11751 89
imp 11752 1038
imp 1016 11753
all 11754
all 11755
imp 11756 89
imp 1012 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 823 11762
imp 1005 11763
imp 470 11764
all 11765
all 11766
spec 1054 5 2014
spec 11767 122 11768
spec 11745 17 11769
spec 11703 1 11770
mp 881 11771 2014
= 8 285
imp 11773 89
all 11774
imp 11775 89
imp 11776 2083
imp 541 11777
spec 11778 1 2014
mp 541 11779 2014
= 138 265
imp 11781 89
all 11782
imp 11783 89
= 25 339
imp 11785 89
all 11786
imp 11787 89
imp 4903 118
imp 11788 11789
spec 135 1 2014
spec 134 122 11791
spec 11790 339 11792
mp 885 11793 2014
mp 11784 11794 2014
mp 6446 11780 11795
intro 11796
intro 11797
gen 11798
mp 892 11772 11799
= 2998 137
imp 11801 89
all 11802
imp 11803 89
imp 8934 118
imp 10502 11805
spec 134 265 11791
spec 11806 122 11807
* 311 285
s 11809
= 7 11810
imp 11811 89
all 11812
imp 11813 89
* 1 11810
+ 11815 5
= 382 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11814 11821
imp 11822 89
= 8 382
imp 11824 89
all 11825
imp 11826 89
imp 11823 11827
= 8 546
imp 11829 89
all 11830
imp 11831 89
imp 1211 11832
all 11833
= 8 488
imp 11835 89
all 11836
imp 11837 89
imp 10870 11838
all 11839
all 11840
spec 1059 265 2014
spec 11841 339 11842
spec 11834 17 11843
spec 11828 1 11844
mp 10293 11845 2014
mp 11776 11808 11846
mp 11804 11847 2014
mp 885 11800 11848
imp 10385 11690
imp 4205 11850
all 11851
all 11852
imp 11853 89
all 11854
imp 11855 89
spec 11854 1 2014
= 5 339
imp 11858 89
= 310 285
imp 11860 89
all 11861
imp 11862 89
= 265 10983
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 10982 11868
imp 11869 89
= 137 10983
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 10982 11875
imp 11876 89
imp 11870 11877
imp 11863 11878
= 339 10355
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 10353 11884
imp 11885 89
imp 11724 11886
imp 2134 11887
all 11888
spec 11889 5 2014
spec 11879 1 11890
mp 269 11891 2014
* 309 488
s 11893
= 7 11894
imp 11895 89
all 11896
imp 11897 89
* 1 11894
+ 11899 5
= 2436 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11898 11905
imp 11906 89
imp 11907 11870
imp 11863 11908
imp 10409 11724
imp 2134 11910
all 11911
spec 11912 5 2014
spec 11909 1 11913
mp 269 11914 2014
mp 10362 11915 2014
mp 11407 11892 11916
intro 11917
= 25 265
imp 11919 89
all 11920
imp 11921 89
spec 10504 339 10505
spec 10511 339 10512
mp 1241 11924 2014
mp 11922 11923 11925
mp 11859 11926 2014
mp 269 11918 11927
mp 11299 2014 11928
intro 11929
* 6 382
s 11931
= 179 11932
imp 11933 89
all 11934
imp 11935 89
* 1 11932
+ 11937 17
= 137 11938
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 11936 11943
imp 11944 89
subst 731 5 339 2014 7531
* 1237 546
s 11947
= 7 11948
imp 11949 89
all 11950
imp 11951 89
* 1 11948
+ 11953 5
= 488 11954
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 11952 11959
imp 11960 89
* 1543 382
s 11962
= 7 11963
imp 11964 89
all 11965
imp 11966 89
* 1 11963
+ 11968 5
= 137 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
= 1064 11948
imp 11977 89
all 11978
imp 11979 89
+ 11953 137
= 488 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
imp 11980 11986
imp 11987 89
* 1543 488
s 11989
= 3009 11990
imp 11991 89
all 11992
imp 11993 89
* 1 11990
+ 11995 339
= 2436 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11994 12001
imp 12002 89
= 7 11990
imp 12004 89
all 12005
imp 12006 89
+ 11995 5
= 2436 12008
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 12007 12013
imp 12014 89
imp 12015 5757
imp 12003 12016
* 2379 2436
s 12018
= 179 12019
imp 12020 89
all 12021
imp 12022 89
* 1 12019
+ 12024 17
= 2820 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12023 12030
imp 12031 89
= 7 12019
imp 12033 89
all 12034
imp 12035 89
+ 12024 5
= 2820 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 12036 12042
imp 12043 89
imp 12044 114
imp 12032 12045
all 12046
* 309 2820
s 12048
= 179 12049
imp 12050 89
all 12051
imp 12052 89
* 1 12049
+ 12054 17
= 7036 12055
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 12053 12060
imp 12061 89
= 7 12049
imp 12063 89
all 12064
imp 12065 89
+ 12054 5
= 7036 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12066 12072
imp 12073 89
imp 12074 114
imp 12062 12075
all 12076
all 12077
= 7292 975
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 973 12083
imp 12084 89
= 7292 1117
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 1116 12090
imp 12091 89
imp 12092 114
imp 12085 12093
all 12094
all 12095
all 12096
spec 1130 546 2014
spec 12097 382 12098
spec 12078 339 12099
spec 12047 122 12100
spec 12017 1 12101
mp 11988 12102 2014
mp 11961 12103 2014
subst 11976 122 1 12104 2014
intro 12105
* 6 488
s 12107
= 179 12108
imp 12109 89
all 12110
imp 12111 89
* 1 12108
+ 12113 17
= 2436 12114
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 12112 12119
imp 12120 89
subst 3297 339 5 11946 3299
subst 12121 5 339 12122 2014
mp 11961 12106 12123
subst 11945 339 5 11946 12124
mp 11299 2014 12125
intro 12126
mp 11859 11930 12127
intro 12128
dne 12129
intro 12130
intro 12131
gen 12132
gen 12133
mp 11631 11857 12134
intro 12135
intro 12136
mp 11653 2014 2014
intro 12138
intro 12139
mp 11655 2014 12140
intro 12141
dne 12142
mp 11653 12137 12143
intro 12144
mp 11649 2014 2014
intro 12146
intro 12147
mp 11655 2014 12148
intro 12149
dne 12150
mp 11649 12145 12151
intro 12152
mp 11656 12153 2014
mp 11856 2014 12154
intro 12155
gen 12156
mp 11658 11849 12157
intro 12158
dne 12159
mp 11634 2014 12160
intro 12161
gen 12162
mp 11610 11627 12163
intro 12164
dne 12165
mp 11608 2014 12166
intro 12167
gen 12168
mp 11526 11597 12169
intro 12170
dne 12171
intro 12172
imp 196 118
imp 4825 12174
spec 134 203 11791
spec 12175 17 12176
spec 112 1 2014
mp 112 12177 12178
mp 698 12179 2014
mp 823 12173 12180
intro 12181
intro 12182
gen 12183
mp 11550 11596 12184
mp 11529 11537 12185
intro 12186
intro 12187
intro 12188
gen 12189
gen 12190
gen 12191
gen 12192
mp 1164 11520 12193
intro 12194
+ 983 5
= 12196 339
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 1116 12201
imp 12202 89
+ 983 17
= 12204 339
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
imp 973 12209
imp 12210 89
= 310 11636
imp 12212 89
all 12213
imp 12214 89
* 11636 1
+ 12216 122
= 12217 265
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12215 12222
imp 12223 89
= 7 11636
imp 12225 89
all 12226
imp 12227 89
+ 12216 5
= 12229 265
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12228 12234
imp 12235 89
imp 12236 1652
imp 12224 12237
* 11663 1
+ 12239 17
= 12240 285
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 11667 12245
imp 12246 89
= 7 11663
imp 12248 89
all 12249
imp 12250 89
+ 12239 5
= 12252 285
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12251 12257
imp 12258 89
imp 12259 114
imp 12247 12260
all 12261
= 1087 382
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 1086 12267
imp 12268 89
= 682 382
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 680 12274
imp 12275 89
imp 12276 114
imp 12269 12277
all 12278
all 12279
spec 1106 137 2014
spec 12280 270 12281
spec 12262 5 12282
spec 12238 1 12283
+ 11641 5
= 265 12285
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
imp 12228 12290
imp 12291 89
imp 12292 12236
* 1018 1
+ 12294 5
= 12295 285
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
imp 1022 12300
imp 12301 89
imp 1031 12302
all 12303
= 382 277
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
imp 275 12309
imp 12310 89
= 843 382
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
imp 275 12316
imp 12317 89
imp 12311 12318
all 12319
all 12320
spec 1111 137 2014
spec 12321 122 12322
spec 12304 17 12323
spec 12293 5 12324
mp 982 12325 2014
mp 12211 12284 12326
spec 12293 1 12324
mp 1124 12328 2014
mp 12203 12327 12329
intro 12330
intro 12331
gen 12332
gen 12333
gen 12334
gen 12335
gen 12336
mp 1131 12195 12337
intro 12338
mp 275 2014 2014
intro 12340
intro 12341
mp 283 2014 12342
intro 12343
dne 12344
mp 275 2014 12345
mp 281 2014 2014
intro 12347
intro 12348
mp 283 2014 12349
intro 12350
dne 12351
spec 12206 1 2014
* 941 5
+ 12354 17
= 12355 1
subst 2084 137 277 2014 6574
= 12355 42
= 983 974
spec 66 271 2014
spec 12359 1 12360
refl 843
law 12362
subst 12358 842 276 12361 12363
subst 12356 277 137 12357 12364
mp 844 12353 12365
intro 12366
mp 12208 2014 12367
intro 12368
gen 12369
mp 280 12352 12370
intro 12371
dne 12372
mp 847 12346 12373
intro 12374
intro 12375
gen 12376
gen 12377
gen 12378
gen 12379
mp 1112 12339 12380
intro 12381
imp 1073 89
all 12383
+ 312 17
= 1069 12385
= 3692 4688
imp 12387 3879
spec 6566 17 6567
spec 12388 312 12389
+ 8747 137
= 12391 1
+ 343 122
+ 8747 122
= 12393 12394
= 310 340
imp 12396 89
all 12397
imp 12398 89
= 1064 1237
imp 12400 89
all 12401
imp 12402 89
+ 341 122
= 12404 265
+ 343 137
= 12406 265
imp 12407 214
imp 12405 12408
imp 12403 12409
= 3009 1543
imp 12411 89
all 12412
imp 12413 89
+ 1905 137
= 12415 285
+ 1907 339
= 12417 285
imp 12418 214
imp 12416 12419
imp 12414 12420
all 12421
= 3743 2379
imp 12423 89
all 12424
imp 12425 89
+ 1544 339
= 12427 382
+ 1546 17
= 12429 382
imp 12430 214
imp 12428 12431
imp 12426 12432
all 12433
all 12434
= 1064 2467
imp 12436 89
all 12437
imp 12438 89
+ 2380 122
= 12440 546
+ 2382 17
= 12442 546
imp 12443 214
imp 12441 12444
imp 12439 12445
all 12446
all 12447
all 12448
all 6497
spec 1081 339 2014
spec 12450 137 12451
spec 12449 17 12452
spec 12435 122 12453
spec 12422 1 12454
spec 12410 5 12455
mp 12399 12456 2014
mp 1073 12457 2014
mp 1070 12458 2014
mp 118 4641 12459
= 3009 1237
imp 12461 89
all 12462
imp 12463 89
= 12391 265
= 12393 265
imp 12466 823
imp 12465 12467
imp 12464 12468
= 3743 1543
imp 12470 89
all 12471
imp 12472 89
+ 1905 339
= 12474 285
+ 1907 137
= 12476 285
imp 12477 214
imp 12475 12478
imp 12473 12479
all 12480
= 3757 2379
imp 12482 89
all 12483
imp 12484 89
+ 1544 265
= 12486 382
imp 12487 12431
imp 12485 12488
all 12489
all 12490
spec 12449 122 12452
spec 12491 17 12492
spec 12481 5 12493
spec 12469 1 12494
mp 1068 12495 2014
mp 1070 12496 2014
mp 1073 12497 2014
mp 214 12460 12498
subst 731 5 1 12499 7531
subst 1864 1 5 12500 3306
refl 12385
law 12502
subst 12395 5 1 12501 12503
= 1 12404
refl 1072
law 12506
subst 12505 1072 339 2014 12507
subst 3303 1072 12385 12504 12508
subst 12392 339 12385 12509 2014
mp 12386 12390 12510
mp 3863 2014 12511
intro 12512
gen 12513
mp 12384 2014 12514
intro 12515
dne 12516
mp 37 2014 12517
intro 12518
gen 12519
mp 1090 2014 12520
intro 12521
dne 12522
intro 12523
mp 1098 2014 2014
intro 12525
intro 12526
mp 1100 2014 12527
intro 12528
dne 12529
mp 1098 12524 12530
intro 12531
mp 1100 2014 4383
intro 12533
dne 12534
mp 680 12532 12535
intro 12536
mp 1101 12537 2014
intro 12538
mp 1091 2014 2014
intro 12540
intro 12541
mp 1093 2014 12542
intro 12543
dne 12544
mp 1091 12539 12545
intro 12546
mp 1086 2014 2014
intro 12548
intro 12549
mp 1093 2014 12550
intro 12551
dne 12552
mp 1086 12547 12553
intro 12554
mp 1094 12555 2014
intro 12556
intro 12557
gen 12558
gen 12559
gen 12560
gen 12561
mp 1107 12382 12562
intro 12563
s 12391
+ 12565 1
= 12566 12391
imp 12567 89
all 12568
imp 12569 89
spec 191 1069 2014
+ 12404 1
= 12572 12391
imp 12573 89
all 12574
imp 12575 89
= 12566 12404
imp 12577 89
all 12578
imp 12579 89
+ 9093 339
s 12581
+ 12582 1
+ 3748 137
= 12583 12584
imp 12585 89
all 12586
imp 12587 89
+ 12584 1
= 12589 5
imp 12590 89
all 12591
imp 12592 89
= 12583 5
imp 12594 89
all 12595
imp 12596 89
imp 12593 12597
imp 12588 12598
* 1543 137
+ 12600 265
s 12601
+ 12602 1
= 12603 17
imp 12604 89
all 12605
imp 12606 89
= 12603 5
imp 12608 89
all 12609
imp 12610 89
imp 118 12611
imp 12607 12612
all 12613
s 1069
spec 135 12615 2014
spec 12614 1072 12616
spec 12599 1069 12617
+ 8747 340
+ 12619 1
= 12620 12404
imp 12621 89
all 12622
imp 12623 89
= 12566 12619
imp 12625 89
all 12626
imp 12627 89
+ 9093 1237
= 12583 12629
imp 12630 89
all 12631
imp 12632 89
+ 12629 1
= 12634 5
imp 12635 89
all 12636
imp 12637 89
imp 12638 12597
imp 12633 12639
+ 312 311
spec 12614 12641 12616
spec 12640 1072 12642
+ 8747 311
+ 12644 1
= 12645 12619
imp 12646 89
all 12647
imp 12648 89
= 12566 12644
imp 12650 89
all 12651
imp 12652 89
+ 9093 340
= 12583 12654
imp 12655 89
all 12656
imp 12657 89
+ 12654 1
= 12659 5
imp 12660 89
all 12661
imp 12662 89
imp 12663 12597
imp 12658 12664
+ 312 309
spec 12614 12666 12616
spec 12665 12641 12667
= 12615 12666
= 12565 1
imp 12670 12597
spec 120 12615 2014
spec 12671 12666 12672
= 1 12644
addS 312 122
law 12675
refl 12666
law 12677
subst 12674 12666 12615 12676 12678
mp 12669 12673 12679
mp 12653 12668 12680
+ 8747 1
= 12682 8747
imp 12683 89
all 12684
imp 12685 89
+ 9093 1
= 12687 9093
imp 12688 89
all 12689
imp 12690 89
+ 9093 5
= 12659 12692
imp 12693 89
all 12694
imp 12695 89
imp 3017 12696
imp 12691 12697
+ 12600 1
= 12699 12600
imp 12700 89
all 12701
imp 12702 89
+ 12600 17
+ 12704 1
+ 12600 5
= 12705 12706
imp 12707 89
all 12708
imp 12709 89
imp 118 12710
imp 12703 12711
all 12712
+ 10683 1
= 12714 122
imp 12715 89
all 12716
imp 12717 89
+ 10683 17
+ 12719 1
= 12720 145
imp 12721 89
all 12722
imp 12723 89
imp 118 12724
imp 12718 12725
all 12726
all 12727
spec 154 312 2014
spec 12728 312 12729
spec 12713 309 12730
spec 12698 311 12731
spec 102 312 2014
mp 12686 12732 12733
mp 1068 12734 2014
mp 12649 12681 12735
mp 12628 12643 12736
+ 341 1
= 12738 12404
imp 12739 89
all 12740
imp 12741 89
= 12620 341
imp 12743 89
all 12744
imp 12745 89
= 12634 3748
imp 12747 89
all 12748
imp 12749 89
= 3749 5
imp 12751 89
all 12752
imp 12753 89
imp 12754 12638
imp 12750 12755
+ 12600 1543
+ 12757 1
= 12758 17
imp 12759 89
all 12760
imp 12761 89
= 12758 5
imp 12763 89
all 12764
imp 12765 89
imp 118 12766
imp 12762 12767
all 12768
spec 135 12641 2014
spec 12769 1071 12770
spec 12756 1072 12771
* 340 178
+ 12773 1
= 12774 341
imp 12775 89
all 12776
imp 12777 89
= 12620 12773
imp 12779 89
all 12780
imp 12781 89
* 1237 309
= 12634 12783
imp 12784 89
all 12785
imp 12786 89
+ 12783 1
= 12788 5
imp 12789 89
all 12790
imp 12791 89
imp 12792 12638
imp 12787 12793
* 311 6
spec 12769 12795 12770
spec 12794 1071 12796
= 12641 12795
= 12619 1
imp 12799 12638
spec 120 12641 2014
spec 12800 12795 12801
= 1 12773
mulS 311 5
law 12804
refl 12795
law 12806
subst 12803 12795 12641 12805 12807
mp 12798 12802 12808
mp 12782 12797 12809
= 12788 1905
imp 12811 89
all 12812
imp 12813 89
imp 4672 12814
imp 9092 12815
= 3757 1543
imp 12817 89
all 12818
imp 12819 89
= 3763 1544
imp 12821 89
all 12822
imp 12823 89
imp 118 12824
imp 12820 12825
all 12826
= 10583 122
imp 12828 89
all 12829
imp 12830 89
* 2379 17
+ 12832 1
= 12833 158
imp 12834 89
all 12835
imp 12836 89
imp 118 12837
imp 12831 12838
all 12839
all 12840
spec 167 311 2014
spec 12841 311 12842
spec 12827 6 12843
spec 12816 1 12844
mp 9088 12845 9126
mp 196 12846 2014
mp 12778 12810 12847
mp 12746 12772 12848
= 1072 1072
spec 12740 17 2014
mp 12850 12851 12507
intro 12852
mp 12742 12849 12853
mp 12624 12737 12854
mp 12580 12618 12855
= 1072 1069
= 12404 1
imp 12858 12593
spec 120 1072 2014
spec 12859 1069 12860
= 1 12391
refl 1069
law 12863
subst 12862 1069 339 2014 12864
subst 12858 339 1069 12865 2014
mp 12857 12861 12866
mp 12576 12856 12867
mp 12570 12571 12868
intro 12869
imp 214 89
spec 1062 1 2014
spec 1061 5 12872
mp 12871 12873 2014
mp 196 12870 12874
intro 12875
dne 12876
intro 12877
intro 12878
intro 12879
gen 12880
gen 12881
gen 12882
gen 12883
gen 12884
gen 12885
mp 1082 12564 12886
intro 12887
imp 1864 89
spec 220 1 2014
spec 219 5 12890
mp 214 12891 5886
imp 1652 131
spec 120 5 2014
spec 12893 1 12894
subst 1864 1 5 2014 3306
mp 114 12895 12896
mp 118 2014 12897
intro 12898
mp 12889 12892 12899
intro 12900
gen 12901
gen 12902
mp 1063 12888 12903
intro 12904
+ 5 276
= 12906 137
spec 11786 276 2014
* 5 941
+ 17 12909
= 12910 1
spec 4686 276 5634
subst 12911 277 137 12357 12912
mp 12907 12908 12913
intro 12914
mp 11788 2014 12915
intro 12916
gen 12917
mp 280 12352 12918
intro 12919
dne 12920
intro 12921
gen 12922
gen 12923
gen 12924
gen 12925
mp 1060 12905 12926
intro 12927
s 6521
* 12929 1
* 11636 17
s 12931
= 12930 12932
imp 12933 89
all 12934
imp 12935 89
imp 474 12936
all 12937
imp 12938 89
all 12939
imp 214 889
imp 541 12941
all 12942
* 6 265
s 12944
* 12945 1
* 10280 17
s 12947
= 12946 12948
imp 12949 89
all 12950
imp 12951 89
imp 698 12952
all 12953
imp 12954 89
all 12955
imp 12956 89
imp 12943 12957
imp 881 12958
spec 955 17 2014
spec 12959 5 12960
mp 470 12961 2014
mp 1005 12962 2014
+ 11641 122
= 5 12964
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
imp 12215 12969
imp 12970 89
imp 1179 11299
imp 269 12972
all 12973
all 12974
imp 12975 89
imp 12971 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
s 12354
* 940 339
+ 12983 17
* 12982 12984
+ 339 12985
= 12986 975
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 973 12991
imp 12992 89
* 11663 122
s 12994
* 11662 285
+ 12996 137
* 12995 12997
+ 285 12998
= 12999 1024
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 1022 13004
imp 13005 89
imp 1031 13006
imp 1016 13007
all 13008
all 13009
imp 13010 89
imp 12993 13011
imp 13012 89
s 842
* 270 137
+ 13015 5
* 13014 13016
+ 137 13017
spec 12979 13018 2014
= 25 940
imp 13020 89
all 13021
imp 13022 89
imp 131 10510
spec 185 5 2014
spec 13024 270 13025
= 138 940
imp 13027 89
all 13028
imp 13029 89
= 25 137
imp 13031 89
all 13032
imp 13033 89
imp 4903 131
imp 6434 13035
spec 4838 122 4839
spec 13036 270 13037
mp 13034 13038 2014
+ 10183 1
= 13040 940
imp 13041 89
all 13042
imp 13043 89
= 138 10183
imp 13045 89
all 13046
imp 13047 89
* 51 339
= 4899 13049
imp 13050 89
all 13051
imp 13052 89
+ 13049 1
= 13054 5
imp 13055 89
all 13056
imp 13057 89
imp 13058 4903
imp 13053 13059
= 2985 17
imp 13061 89
all 13062
imp 13063 89
imp 118 6442
imp 13064 13065
all 13066
spec 135 122 2014
spec 13067 9238 13068
spec 13060 270 13069
= 122 9238
spec 5758 9238 5759
= 1 10183
spec 56 122 2014
refl 9238
law 13075
subst 13073 9238 122 13074 13076
mp 13071 13072 13077
mp 13048 13070 13078
= 13054 312
imp 13080 89
all 13081
imp 13082 89
imp 4903 13083
imp 4490 13084
+ 3220 1
= 13086 341
imp 13087 89
all 13088
imp 13089 89
imp 118 13090
imp 4168 13091
all 13092
= 13086 158
imp 13094 89
all 13095
imp 13096 89
imp 118 13097
imp 470 13098
all 13099
all 13100
spec 167 51 2014
spec 13101 178 13102
spec 13093 122 13103
spec 13085 122 13104
mp 4077 13105 4379
spec 102 122 2014
mp 4898 13106 13107
mp 13044 13079 13108
mp 13030 13039 13109
mp 13023 13026 13110
mp 973 2014 13111
* 1 13016
+ 13113 137
* 13114 271
+ 13115 5
= 13018 13116
spec 12988 13114 2014
s 983
* 13119 12984
+ 339 13120
* 1 12984
+ 13122 339
* 13123 941
+ 13124 17
= 13121 13125
s 12216
* 11635 265
+ 13128 5
* 13127 13129
+ 265 13130
* 1 13129
+ 13132 265
* 13133 11636
+ 13134 5
= 13131 13135
all 13136
s 12239
* 11662 17
+ 13139 5
* 13138 13140
+ 17 13141
* 1 13140
+ 13143 17
* 13144 11663
+ 13145 5
= 13142 13146
all 13147
all 13148
spec 968 270 2014
spec 13149 137 13150
spec 13137 5 13151
spec 13126 1 13152
mp 13117 13118 13153
intro 13154
mp 12990 13112 13155
intro 13156
mp 12993 2014 13157
= 12294 12998
imp 13159 89
all 13160
imp 13161 89
* 10845 1
= 13163 5
imp 13164 89
all 13165
imp 13166 89
+ 382 5
= 13168 10882
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 10881 13173
imp 13174 89
imp 13167 13175
imp 10889 13176
+ 13128 122
* 12932 13178
= 179 10891
imp 13180 89
all 13181
imp 13182 89
+ 10896 17
= 546 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13183 13189
imp 13190 89
* 10891 1
= 13192 5
imp 13193 89
all 13194
imp 13195 89
+ 546 5
= 13197 13184
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 13183 13202
imp 13203 89
imp 13196 13204
imp 13191 13205
all 13206
= 179 11415
imp 13208 89
all 13209
imp 13210 89
+ 11420 17
= 488 13212
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
imp 13211 13217
imp 13218 89
* 11415 1
= 13220 5
imp 13221 89
all 13222
imp 13223 89
+ 488 5
= 13225 13212
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 13211 13230
imp 13231 89
imp 13224 13232
imp 13219 13233
all 13234
all 13235
= 2436 975
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 973 13241
imp 13242 89
+ 2436 5
= 13244 975
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 973 13249
imp 13250 89
imp 987 13251
imp 13243 13252
all 13253
all 13254
all 13255
spec 1001 265 2014
spec 13256 339 13257
spec 13236 5 13258
spec 13207 1 13259
spec 13177 13179 13260
mp 1031 13261 2014
= 12294 12995
imp 13263 89
all 13264
imp 13265 89
* 1237 285
s 13267
* 13268 137
s 13269
= 13163 13270
imp 13271 89
all 13272
imp 13273 89
* 13270 5
= 13163 13275
imp 13276 89
all 13277
imp 13278 89
imp 13274 13279
= 13192 17
imp 13281 89
all 13282
imp 13283 89
= 13192 69
imp 13285 89
all 13286
imp 13287 89
imp 13284 13288
all 13289
spec 808 12929 2014
spec 13290 12932 13291
spec 13280 13178 13292
* 6 285
s 13294
* 13295 1
= 13296 13270
imp 13297 89
all 13298
imp 13299 89
imp 2873 13300
spec 13301 5 2014
mp 1016 13302 2014
mp 13266 13293 13303
mp 13162 13262 13304
intro 13305
intro 13306
gen 13307
gen 13308
mp 13010 13158 13309
intro 13310
mp 13013 13019 13311
intro 13312
mp 12981 2014 13313
intro 13314
gen 13315
mp 12940 12963 13316
intro 13317
dne 13318
intro 13319
intro 13320
intro 13321
gen 13322
gen 13323
gen 13324
gen 13325
mp 1055 12928 13326
intro 13327
mp 973 2014 2014
intro 13329
intro 13330
mp 981 2014 13331
intro 13332
dne 13333
mp 973 2014 13334
mp 979 2014 2014
intro 13336
intro 13337
mp 981 2014 13338
intro 13339
dne 13340
= 4924 12964
imp 13342 89
all 13343
imp 13344 89
= 12216 17
imp 13346 89
all 13347
+ 285 122
+ 11668 137
= 13349 13350
imp 13351 89
all 13352
imp 13353 89
* 8 11636
+ 13355 122
= 4924 13356
spec 13352 8 2014
* 18 11663
+ 13359 137
= 4688 13360
* 5 11636
+ 13362 122
= 1 285
refl 265
law 13365
subst 13364 265 13363 2014 13366
* 17 11663
+ 13368 137
+ 13369 1
= 13370 13360
* 11663 5
= 1 13372
refl 12216
law 13374
subst 13373 12216 17 2014 13375
subst 453 17 12216 13376 3213
+ 13369 13372
= 13378 1
* 1 8304
* 5 8304
+ 758 122
+ 13381 13382
+ 5 13383
+ 5318 13384
+ 13380 13385
+ 1 13386
= 1 13360
= 13360 1
+ 13381 758
+ 5 13390
+ 5318 13391
+ 13380 13392
+ 1 13393
+ 13394 122
* 339 265
* 5 13396
* 17 13396
+ 13398 5389
+ 17 13399
+ 1340 13400
+ 13397 13401
+ 5 13402
+ 13403 137
= 13404 1
+ 13393 122
+ 1 13406
+ 13402 137
+ 5 13408
= 13409 8
= 13408 1
+ 13392 122
+ 13380 13412
+ 13401 137
+ 13397 13414
+ 13397 1
= 13415 13416
= 13414 1
+ 13391 122
+ 5318 13419
+ 13400 137
+ 1340 13421
= 13422 5328
= 13421 1
+ 13390 122
+ 5 13425
+ 13399 137
+ 17 13427
= 13428 25
+ 13399 1
+ 13398 5390
= 13430 13431
* 265 285
* 122 13433
+ 13434 5
+ 13435 1
+ 13434 8
= 13436 13437
all 13438
spec 23 13381 2014
spec 13439 758 13440
spec 13432 122 13441
refl 13426
law 13443
subst 13429 13425 13383 13442 13444
+ 13400 1
+ 17 13430
= 13446 13447
+ 122 8
= 169 13449
all 13450
spec 23 5 2014
spec 13451 13390 13452
spec 13448 122 13453
subst 13424 13426 13384 13445 13454
refl 13420
law 13456
subst 13423 13419 13384 13455 13457
+ 13401 1
+ 1340 13446
= 13459 13460
+ 8636 1
+ 8635 8
= 13462 13463
all 13464
spec 23 5318 2014
spec 13465 13391 13466
spec 13461 122 13467
subst 13418 13420 13385 13458 13468
refl 13413
law 13470
subst 13417 13412 13385 13469 13471
+ 13402 1
+ 13397 13459
= 13473 13474
* 17 13433
+ 13476 5
+ 13477 1
+ 13476 8
= 13478 13479
all 13480
spec 23 13380 2014
spec 13481 13392 13482
spec 13475 122 13483
subst 13411 13413 13386 13472 13484
refl 13407
law 13486
subst 13410 13406 13386 13485 13487
+ 13403 1
+ 5 13473
= 13489 13490
spec 23 1 2014
spec 22 13393 13492
spec 13491 122 13493
subst 13405 13407 13387 13488 13494
= 13360 3692
= 13359 1
+ 8304 339
+ 51 13498
* 13 13499
+ 13396 265
+ 51 13501
* 4739 13502
= 13503 1
+ 13380 5318
+ 1 13505
+ 13506 13391
+ 13397 1340
+ 5 13508
+ 13509 13400
= 13510 1
+ 13505 13391
+ 1 13512
+ 13508 13400
+ 5 13514
= 13515 8
+ 13508 1
+ 13397 5328
= 13517 13518
spec 13481 5318 13482
spec 13519 13391 13520
refl 13513
law 13522
subst 13516 13512 13393 13521 13523
+ 13509 1
+ 5 13517
= 13525 13526
spec 22 13505 13492
spec 13527 13391 13528
subst 13511 13513 13394 13524 13529
* 1 13499
* 5 13499
+ 13531 13532
* 5 13502
* 17 13502
+ 13534 13535
= 13536 1
+ 13506 13532
+ 13509 13535
= 13539 13525
= 13535 1
* 5 51
* 5 13498
+ 13542 13543
* 17 51
* 17 13501
+ 13545 13546
= 13547 1
+ 5 13543
+ 17 13546
= 13550 25
+ 13396 1
* 17 13552
+ 13398 70
= 13553 13554
* 122 8
+ 158 358
= 13556 13557
all 13558
spec 74 5 2014
spec 13559 8304 13560
spec 13555 339 13561
refl 13549
law 13563
subst 13551 13543 13390 13562 13564
+ 1 13546
= 13547 13566
spec 53 5 2014
refl 13544
law 13569
subst 13567 13542 5 13568 13570
subst 13548 13549 13391 13565 13571
* 17 245
+ 13545 70
= 13573 13574
spec 13559 51 13560
spec 13575 13498 13576
subst 13541 13544 13391 13572 13577
refl 13538
law 13579
subst 13540 13532 13391 13578 13580
+ 1 13535
= 13536 13582
= 13534 1
* 1 13498
+ 52 13585
* 5 13501
+ 13542 13587
= 13588 1
+ 1 13585
+ 5 13587
= 13591 8
* 5 13552
+ 13397 59
= 13593 13594
spec 74 1 2014
spec 73 8304 13596
spec 13595 339 13597
refl 13590
law 13599
subst 13592 13585 13505 13598 13600
+ 1 13587
= 13588 13602
spec 53 1 2014
refl 13586
law 13605
subst 13603 52 1 13604 13606
subst 13589 13590 13506 13601 13607
* 5 245
+ 13542 59
= 13609 13610
spec 73 51 13596
spec 13611 13498 13612
subst 13584 13586 13506 13608 13613
refl 13533
law 13615
subst 13583 13531 13506 13614 13616
subst 13537 13538 13507 13581 13617
* 4739 1
+ 59 70
= 13619 13620
spec 80 1 2014
spec 79 5 13622
spec 13621 13499 13623
subst 13504 13533 13507 13618 13624
subst 13504 13507 13394 13530 13625
* 13 11636
* 4739 11663
= 13628 13619
= 11663 1
+ 13498 51
+ 13501 51
= 13632 1
+ 51 339
+ 8304 13634
+ 13396 245
+ 51 13552
= 13636 13637
+ 13433 8
+ 13433 1
+ 5 13640
= 13639 13641
all 13642
spec 34 8304 2014
spec 13643 51 13644
spec 13638 339 13645
+ 339 51
+ 8304 13647
+ 265 51
+ 13396 13649
= 13650 13552
spec 9592 51 9593
refl 13648
law 13653
subst 13651 13647 13634 13652 13654
+ 13501 1
+ 13396 2985
= 13656 13657
+ 13433 5
+ 13659 1
= 13660 13639
all 13661
spec 23 8304 2014
spec 13662 339 13663
spec 13658 51 13664
subst 13633 13648 13635 13655 13665
subst 13633 13635 13499 13646 13666
s 13498
= 1 13632
+ 13498 0
s 13670
+ 13501 0
s 13672
= 13673 203
add0 13498
law 13675
refl 13671
law 13677
subst 13674 13670 13498 13676 13678
addS 13498 0
law 13680
subst 13633 13671 13668 13679 13681
refl 13631
law 13683
subst 13669 13631 13668 13682 13684
= 11663 203
= 11662 1
* 3657 339
* 13634 265
= 13689 1
+ 339 8304
spec 9592 8304 9593
+ 13049 8304
* 51 265
+ 13694 13396
+ 1 13396
= 13695 13696
spec 56 339 2014
refl 13693
law 13699
subst 13697 13049 339 13698 13700
* 13634 1
+ 55 613
= 13702 13703
spec 3683 137 3684
spec 13704 339 13705
subst 13690 13693 13691 13701 13706
subst 13690 13691 13498 13692 13707
= 11662 5359
= 340 1
spec 5399 51 5400
= 1 13647
= 13647 1
+ 339 0
s 13714
= 13715 203
add0 137
law 13717
refl 3702
law 13719
subst 13716 3701 137 13718 13720
addS 137 0
law 13722
subst 13713 3702 311 13721 13723
refl 3696
law 13725
subst 13712 3696 311 13724 13726
subst 13710 3696 3657 13711 13727
refl 11635
law 13729
subst 13709 311 3657 13728 13730
subst 13687 13688 13498 13708 13731
refl 11636
law 13733
subst 13686 11635 13498 13732 13734
subst 13630 13668 13631 13685 13735
subst 13630 13631 13499 13667 13736
refl 13627
law 13738
subst 13629 11636 13499 13737 13739
= 13359 11668
refl 13355
law 13742
subst 13741 8 13 5635 13743
subst 13497 13627 13500 13740 13744
subst 13497 13500 13394 13626 13745
refl 13356
law 13747
subst 13496 13355 13394 13746 13748
subst 13389 13395 13387 13495 13749
subst 13388 13356 13387 13750 13748
+ 13384 13506
+ 5389 137
+ 13398 13753
+ 17 13754
+ 13755 13509
= 13756 1
+ 5318 13383
+ 13380 13758
+ 1 13759
+ 5 13760
+ 1340 13754
+ 13397 13762
+ 5 13763
+ 17 13764
= 13765 1
+ 5 13759
+ 1 13767
+ 17 13763
+ 5 13769
= 13770 8
= 13769 1
+ 5 13758
+ 13380 13773
+ 17 13762
+ 13397 13775
= 13776 13416
+ 17 5328
+ 1340 25
= 13778 13779
+ 5 123
= 13449 13781
all 13782
spec 34 5 2014
spec 13783 5318 13784
spec 13780 13383 13785
refl 13774
law 13787
subst 13777 13773 13385 13786 13788
+ 17 13416
+ 13397 25
= 13790 13791
spec 13783 13380 13784
spec 13792 13758 13793
subst 13772 13774 13386 13789 13794
refl 13768
law 13796
subst 13771 13767 13386 13795 13797
spec 13783 1 13784
spec 32 13759 13799
subst 13766 13768 13387 13798 13800
+ 13383 13506
+ 5 13802
+ 13754 13509
+ 17 13804
= 13805 25
= 13804 1
+ 5318 13382
+ 13380 13808
+ 1 13809
+ 13381 13810
+ 1340 13753
+ 13397 13812
+ 5 13813
+ 13398 13814
= 13815 1
+ 13381 13809
+ 1 13817
+ 13398 13813
+ 5 13819
= 13820 8
= 13819 1
+ 13381 13808
+ 13380 13823
+ 13398 13812
+ 13397 13825
= 13826 13416
+ 13398 5328
+ 13398 1
+ 1340 13829
= 13828 13830
+ 13434 1
+ 5 13832
= 13437 13833
all 13834
spec 34 13381 2014
spec 13835 5318 13836
spec 13831 13382 13837
refl 13824
law 13839
subst 13827 13823 13758 13838 13840
+ 13398 13416
+ 13397 13829
= 13842 13843
spec 13835 13380 13836
spec 13844 13808 13845
subst 13822 13824 13759 13841 13846
refl 13818
law 13848
subst 13821 13817 13759 13847 13849
+ 13398 8
+ 5 13829
= 13851 13852
spec 13835 1 13836
spec 13853 13809 13854
subst 13816 13818 13760 13850 13855
+ 13382 13506
+ 13381 13857
+ 13753 13509
+ 13398 13859
= 13860 13829
= 13859 1
+ 13380 5326
+ 1 13863
+ 758 13864
+ 13397 8396
+ 5 13866
+ 5389 13867
= 13868 1
+ 758 13863
+ 1 13870
+ 5389 13866
+ 5 13872
= 13873 8
= 13872 1
+ 758 5326
+ 13380 13876
+ 5389 8396
+ 13397 13878
= 13879 13416
+ 5389 5328
+ 1340 5390
= 13881 13882
+ 8687 8
+ 8687 1
+ 5 13885
= 13884 13886
all 13887
spec 34 758 2014
spec 13888 5318 13889
spec 13883 122 13890
refl 13877
law 13892
subst 13880 13876 13808 13891 13893
+ 5389 13416
+ 13397 5390
= 13895 13896
spec 13888 13380 13889
spec 13897 5326 13898
subst 13875 13877 13809 13894 13899
refl 13871
law 13901
subst 13874 13870 13809 13900 13902
+ 5389 8
+ 5 5390
= 13904 13905
spec 13888 1 13889
spec 13906 13863 13907
subst 13869 13871 13810 13903 13908
+ 122 13506
+ 758 13910
+ 137 13509
+ 5389 13912
= 13913 5390
= 13912 1
+ 122 13505
+ 1 13916
+ 137 13508
+ 5 13918
= 13919 8
= 13918 1
+ 13380 5339
+ 13397 5341
= 13923 13416
refl 13922
law 13925
subst 13924 5339 5326 5344 13926
+ 137 13416
+ 13397 138
= 13928 13929
+ 339 8
+ 5 4899
= 13931 13932
all 13933
spec 34 122 2014
spec 13934 13380 13935
spec 13930 5318 13936
subst 13921 13922 13863 13927 13937
refl 13917
law 13939
subst 13920 13916 13863 13938 13940
spec 13934 1 13935
spec 5334 13505 13942
subst 13915 13917 13864 13941 13943
refl 13911
law 13945
subst 13914 13910 13864 13944 13946
+ 13753 1
+ 5389 138
= 13948 13949
+ 8688 1
= 13951 13884
all 13952
spec 23 758 2014
spec 13953 122 13954
spec 13950 13506 13955
subst 13862 13911 13865 13947 13956
subst 13862 13865 13810 13909 13957
refl 13858
law 13959
subst 13861 13857 13810 13958 13960
+ 13754 1
+ 13398 13948
= 13962 13963
spec 13439 13382 13440
spec 13964 13506 13965
subst 13807 13858 13811 13961 13966
subst 13807 13811 13760 13856 13967
refl 13803
law 13969
subst 13806 13802 13760 13968 13970
+ 13755 1
+ 17 13962
= 13972 13973
spec 13451 13383 13452
spec 13974 13506 13975
subst 13757 13803 13761 13971 13976
subst 13757 13761 13387 13801 13977
+ 13384 12216
+ 13755 13372
= 13980 13972
= 13372 1
* 13499 1
* 13502 5
= 13984 1
* 13498 1
+ 55 13986
* 13501 5
+ 250 13988
= 13989 1
+ 1 13986
+ 5 13988
= 13992 8
= 13988 1
* 8304 1
+ 13995 613
* 13396 5
+ 13997 428
= 13998 1
+ 13380 613
+ 13397 428
= 14001 13416
refl 14000
law 14003
subst 14002 613 5318 5362 14004
= 13998 5906
= 13997 1
* 137 5318
* 339 1340
= 14009 1
* 3190 339
* 758 1
* 5 613
= 14012 14013
spec 85 137 8361
spec 14014 339 14015
* 1318 339
* 611 265
= 14018 5359
spec 8670 1 8671
refl 14017
law 14021
subst 14019 1318 3190 14020 14022
= 1 14018
* 611 1
* 339 59
= 14025 14026
all 8373
spec 86 137 2014
spec 14028 1 14029
spec 14027 339 14030
subst 14024 14017 14008 14031 14022
subst 14010 14017 14011 14023 14032
subst 14010 14011 13380 14016 14033
* 137 613
* 339 428
= 14036 613
refl 14035
law 14038
subst 14037 613 5318 5362 14039
* 13396 1
* 339 430
= 14041 14042
spec 14028 339 14029
spec 14043 1 14044
subst 14007 14035 14008 14040 14045
subst 14007 14008 13380 14034 14046
refl 13996
law 14048
subst 14006 13995 13380 14047 14049
subst 13999 14000 13505 14005 14050
* 13501 1
+ 14041 430
= 14052 14053
* 13659 1
* 13433 1
+ 14056 59
= 14055 14057
all 14058
spec 80 8304 2014
spec 14059 339 14060
spec 14054 1 14061
subst 13994 13996 13505 14051 14062
refl 13991
law 14064
subst 13993 13986 13505 14063 14065
+ 1 13988
= 13989 14067
refl 13987
law 14069
subst 14068 55 1 3219 14070
subst 13990 13991 13506 14066 14071
* 13502 1
+ 55 14052
= 14073 14074
spec 3683 13498 3684
spec 14075 1 14076
subst 13985 13987 13506 14072 14077
= 13372 64
subst 14079 11636 13499 13737 13375
subst 13982 13983 13506 14078 14080
refl 13979
law 14082
subst 13981 12216 13506 14081 14083
+ 1 13372
= 13378 14085
= 13369 1
= 13369 3692
= 13368 1
= 13368 70
refl 13362
law 14091
subst 14090 11636 13499 13737 14092
subst 14089 13532 13391 13578 14093
refl 13363
law 14095
subst 14088 13362 13391 14094 14096
subst 14087 13419 13384 13455 14097
+ 13363 12216
refl 14099
law 14100
subst 14086 13363 13384 14098 14101
subst 13379 13979 13752 14084 14102
subst 13379 13752 13387 13978 14103
subst 13379 13387 13356 13751 14104
subst 13371 12216 17 13377 14105
subst 13361 13363 265 13367 14106
mp 13357 13358 14107
intro 14108
mp 13354 2014 14109
intro 14110
gen 14111
mp 13348 2014 14112
intro 14113
dne 14114
mp 13345 2014 14115
intro 14116
gen 14117
mp 978 13341 14118
intro 14119
dne 14120
mp 992 13335 14121
intro 14122
intro 14123
intro 14124
gen 14125
gen 14126
gen 14127
gen 14128
gen 14129
mp 1002 13328 14130
intro 14131
* 313 1637
+ 122 14133
= 14134 1
* 1 3506
* 1 1449
* 122 122
* 17 14138
* 1 14139
+ 17 1449
+ 5 14141
+ 14140 14142
+ 14137 14143
+ 14136 14144
+ 64 14145
* 5 1637
+ 14147 122
* 14148 311
+ 14149 17
= 1 14150
= 14150 1
+ 14140 14141
+ 14137 14153
+ 14136 14154
+ 64 14155
+ 14156 5
* 5 1447
* 5 8293
* 137 137
* 122 14160
* 5 14161
+ 122 8293
+ 14162 14163
+ 14159 14164
+ 14158 14165
+ 8470 14166
+ 14167 17
= 14168 1
+ 14155 5
+ 64 14170
+ 14166 17
+ 8470 14172
+ 8470 1
= 14173 14174
= 14172 1
+ 14154 5
+ 14136 14177
+ 14165 17
+ 14158 14179
+ 14158 1
= 14180 14181
= 14179 1
+ 14153 5
+ 14137 14184
+ 14164 17
+ 14159 14186
+ 14159 1
= 14187 14188
= 14186 1
+ 14141 5
+ 14140 14191
+ 14163 17
+ 14162 14193
+ 14162 1
= 14194 14195
= 14193 1
+ 5 1449
+ 17 14198
+ 122 25
+ 17 123
= 14200 14201
spec 5335 5 5336
spec 14202 1449 14203
+ 1449 5
+ 17 14205
+ 8293 17
+ 122 14207
= 14208 123
spec 8342 5 8343
refl 14206
law 14211
subst 14209 14205 14198 14210 14212
+ 14163 1
+ 122 8340
= 14214 14215
spec 5352 1449 5353
spec 14216 5 14217
subst 14197 14206 14199 14213 14218
subst 14197 14199 14142 14204 14219
refl 14192
law 14221
subst 14196 14191 14142 14220 14222
+ 14164 1
+ 14162 14214
= 14224 14225
* 339 339
* 137 14227
* 17 14228
+ 14229 5
+ 14230 1
+ 14229 8
= 14231 14232
all 14233
spec 23 14140 2014
spec 14234 14141 14235
spec 14226 5 14236
subst 14190 14192 14143 14223 14237
refl 14185
law 14239
subst 14189 14184 14143 14238 14240
+ 14165 1
+ 14159 14224
= 14242 14243
* 17 8304
+ 14245 5
+ 14246 1
+ 14245 8
= 14247 14248
all 14249
spec 23 14137 2014
spec 14250 14153 14251
spec 14244 5 14252
subst 14183 14185 14144 14241 14253
refl 14178
law 14255
subst 14182 14177 14144 14254 14256
+ 14166 1
+ 14158 14242
= 14258 14259
* 17 1245
+ 14261 5
+ 14262 1
+ 14261 8
= 14263 14264
all 14265
spec 23 14136 2014
spec 14266 14154 14267
spec 14260 5 14268
subst 14176 14178 14145 14257 14269
refl 14171
law 14271
subst 14175 14170 14145 14270 14272
+ 14167 1
+ 8470 14258
= 14274 14275
+ 14205 1
+ 1449 8
= 14277 14278
all 14279
spec 23 64 2014
spec 14280 14155 14281
spec 14276 5 14282
subst 14169 14171 14146 14273 14283
= 14150 42
= 14149 1
+ 14137 17
+ 64 14287
* 14288 3655
+ 14159 122
+ 8470 14290
* 14291 3657
= 14292 1
+ 64 14136
+ 14294 14154
+ 8470 14158
+ 14296 1
+ 8470 14181
= 14297 14298
spec 14280 14136 14281
spec 14299 14154 14300
* 64 3655
* 14287 3655
+ 14302 14303
* 8470 3657
* 14290 3657
+ 14305 14306
= 14307 1
+ 14294 14303
+ 14296 14306
= 14310 14297
= 14306 1
+ 14137 14140
+ 14313 14141
+ 14159 14162
+ 14315 1
+ 14159 14195
= 14316 14317
spec 14250 14140 14251
spec 14318 14141 14319
* 14137 3655
* 17 3655
+ 14321 14322
* 14159 3657
* 122 3657
+ 14324 14325
= 14326 1
+ 14313 14322
+ 14315 14325
= 14329 14316
= 14325 1
+ 13545 1449
* 122 51
+ 14333 8293
= 14334 8341
spec 53 17 2014
refl 14332
law 14337
subst 14335 13545 17 14336 14338
* 122 245
+ 14333 358
= 14340 14341
spec 8440 51 8441
spec 14342 122 14343
subst 14331 14332 14141 14339 14344
refl 14328
law 14346
subst 14330 14322 14141 14345 14347
+ 1 14325
= 14326 14349
= 14324 1
* 14137 51
* 14137 122
+ 14352 14353
* 14159 51
* 14159 137
+ 14355 14356
= 14357 1
+ 14137 14353
+ 14159 14356
= 14360 14188
= 14356 1
* 1449 122
* 1 14363
* 8293 137
* 5 14365
= 14366 59
* 8293 1
* 122 1318
= 14368 14369
spec 8424 122 8425
spec 14370 122 14371
refl 14364
law 14373
subst 14367 14363 14139 14372 14374
* 14159 1
* 5 14368
= 14376 14377
spec 85 1449 8361
spec 14378 122 14379
subst 14362 14364 14140 14375 14380
refl 14359
law 14382
subst 14361 14353 14140 14381 14383
+ 1 14356
= 14357 14385
spec 53 14137 2014
refl 14354
law 14388
subst 14386 14352 14137 14387 14389
subst 14358 14359 14313 14384 14390
* 14159 245
+ 14355 14376
= 14392 14393
* 14245 8
* 14245 5
* 14245 1
+ 14396 14397
= 14395 14398
all 14399
spec 74 14137 2014
spec 14400 51 14401
spec 14394 122 14402
subst 14351 14354 14313 14391 14403
refl 14323
law 14405
subst 14350 14321 14313 14404 14406
subst 14327 14328 14314 14348 14407
* 14290 1
+ 14376 358
= 14409 14410
* 14246 1
+ 14397 59
= 14412 14413
all 14414
spec 80 14137 2014
spec 14415 17 14416
spec 14411 3655 14417
subst 14312 14323 14314 14408 14418
subst 14312 14314 14154 14320 14419
refl 14309
law 14421
subst 14311 14303 14154 14420 14422
+ 1 14306
= 14307 14424
= 14305 1
* 64 51
* 64 122
+ 14427 14428
* 8470 51
* 8470 137
+ 14430 14431
= 14432 1
+ 64 14428
+ 8470 14431
= 14435 14174
* 8470 1
* 5 70
= 14437 14438
spec 85 5 8361
spec 14439 122 14440
refl 14434
law 14442
subst 14436 14428 14136 14441 14443
+ 1 14431
= 14432 14445
spec 53 64 2014
refl 14429
law 14448
subst 14446 14427 64 14447 14449
subst 14433 14434 14294 14444 14450
* 8470 245
+ 14430 14437
= 14452 14453
* 1449 8
* 1449 5
+ 14456 8472
= 14455 14457
all 14458
spec 74 64 2014
spec 14459 51 14460
spec 14454 122 14461
subst 14426 14429 14294 14451 14462
refl 14304
law 14464
subst 14425 14302 14294 14463 14465
subst 14308 14309 14295 14423 14466
* 14291 1
+ 14437 14409
= 14468 14469
* 14205 1
+ 8472 59
= 14471 14472
all 14473
spec 80 64 2014
spec 14474 14287 14475
spec 14470 3655 14476
subst 14293 14304 14295 14467 14477
subst 14293 14295 14156 14301 14478
* 14288 309
* 14291 311
= 14481 14468
refl 14480
law 14483
subst 14482 309 3655 3715 14484
* 1 311
= 14149 14486
= 14148 1
+ 64 14137
+ 14489 17
+ 8470 14159
+ 14491 1
+ 8470 14188
= 14492 14493
spec 14280 14137 14281
spec 14494 17 14495
= 14148 4688
= 14147 1
* 1 14198
* 5 25
+ 8470 59
= 14500 14501
spec 73 5 13596
spec 14502 1449 14503
= 14147 59
= 1637 1
= 1637 42
refl 958
law 14508
subst 14507 475 1449 8601 14509
subst 14506 14205 14198 14210 14510
refl 961
law 14512
subst 14505 958 14198 14511 14513
subst 14498 14499 14489 14504 14514
refl 962
law 14516
subst 14497 961 14489 14515 14517
subst 14488 14490 14288 14496 14518
refl 963
law 14520
subst 14487 962 14288 14519 14521
subst 14286 14480 14289 14485 14522
subst 14286 14289 14156 14479 14523
refl 964
law 14525
subst 14285 963 14156 14524 14526
subst 14152 14157 14146 14284 14527
subst 14151 964 14146 14528 14526
+ 14140 14198
+ 14137 14530
+ 14136 14531
+ 64 14532
+ 17 14533
+ 17 8293
+ 14162 14535
+ 14159 14536
+ 14158 14537
+ 8470 14538
+ 122 14539
= 14540 1
+ 17 14532
+ 64 14542
+ 122 14538
+ 8470 14544
= 14545 14174
= 14544 1
+ 17 14531
+ 14136 14548
+ 122 14537
+ 14158 14550
= 14551 14181
= 14550 1
+ 17 14530
+ 14137 14554
+ 122 14536
+ 14159 14556
= 14557 14188
= 14556 1
+ 14140 14199
+ 122 14535
+ 14162 14561
= 14562 14195
refl 14560
law 14564
subst 14563 14199 14142 14204 14565
+ 122 14195
+ 14162 123
= 14567 14568
spec 5335 14140 5336
spec 14569 14198 14570
subst 14559 14560 14143 14566 14571
refl 14555
law 14573
subst 14558 14554 14143 14572 14574
+ 122 14188
+ 14159 123
= 14576 14577
spec 5335 14137 5336
spec 14578 14530 14579
subst 14553 14555 14144 14575 14580
refl 14549
law 14582
subst 14552 14548 14144 14581 14583
+ 122 14181
+ 14158 123
= 14585 14586
spec 5335 14136 5336
spec 14587 14531 14588
subst 14547 14549 14145 14584 14589
refl 14543
law 14591
subst 14546 14542 14145 14590 14592
+ 122 14174
+ 8470 123
= 14594 14595
spec 5335 64 5336
spec 14596 14532 14597
subst 14541 14543 14146 14593 14598
= 14134 123
= 14133 1
+ 1 1421
+ 51 14602
* 14603 14198
* 5 137
+ 5 14605
+ 51 14606
* 14607 14535
= 14608 1
+ 14136 14313
+ 64 14610
+ 14198 14611
+ 14158 14315
+ 8470 14613
+ 14535 14614
= 14615 1
+ 14140 1449
+ 14137 14617
+ 14136 14618
+ 64 14619
+ 5 14620
+ 14162 8293
+ 14159 14622
+ 14158 14623
+ 8470 14624
+ 17 14625
= 14626 1
+ 5 14619
+ 64 14628
+ 17 14624
+ 8470 14630
= 14631 14174
= 14630 1
+ 5 14618
+ 14136 14634
+ 17 14623
+ 14158 14636
= 14637 14181
= 14636 1
+ 5 14617
+ 14137 14640
+ 17 14622
+ 14159 14642
= 14643 14188
+ 17 14195
+ 14162 25
= 14645 14646
spec 13783 14140 13784
spec 14647 1449 14648
refl 14641
law 14650
subst 14644 14640 14530 14649 14651
+ 17 14188
+ 14159 25
= 14653 14654
spec 13783 14137 13784
spec 14655 14617 14656
subst 14639 14641 14531 14652 14657
refl 14635
law 14659
subst 14638 14634 14531 14658 14660
+ 17 14181
+ 14158 25
= 14662 14663
spec 13783 14136 13784
spec 14664 14618 14665
subst 14633 14635 14532 14661 14666
refl 14629
law 14668
subst 14632 14628 14532 14667 14669
+ 17 14174
+ 8470 25
= 14671 14672
spec 13783 64 13784
spec 14673 14619 14674
subst 14627 14629 14533 14670 14675
+ 1449 14611
+ 5 14677
+ 8293 14614
+ 17 14679
= 14680 25
= 14679 1
+ 1449 14610
+ 64 14683
+ 8293 14613
+ 8470 14685
= 14686 14174
= 14685 1
+ 1449 14313
+ 14136 14689
+ 8293 14315
+ 14158 14691
= 14692 14181
= 14691 1
+ 1449 14140
+ 14137 14695
+ 8293 14162
+ 14159 14697
= 14698 14188
spec 8342 14140 8343
refl 14696
law 14701
subst 14699 14695 14617 14700 14702
+ 8293 14188
+ 14159 8340
= 14704 14705
+ 8304 8
+ 8304 1
+ 5 14708
= 14707 14709
all 14710
spec 34 1449 2014
spec 14711 14137 14712
spec 14706 14140 14713
subst 14694 14696 14618 14703 14714
refl 14690
law 14716
subst 14693 14689 14618 14715 14717
+ 8293 14181
+ 14158 8340
= 14719 14720
spec 14711 14136 14712
spec 14721 14313 14722
subst 14688 14690 14619 14718 14723
refl 14684
law 14725
subst 14687 14683 14619 14724 14726
+ 8293 14174
+ 8470 8340
= 14728 14729
spec 14711 64 14712
spec 14730 14610 14731
subst 14682 14684 14620 14727 14732
refl 14678
law 14734
subst 14681 14677 14620 14733 14735
+ 14535 1
+ 17 8340
= 14737 14738
spec 13451 1449 13452
spec 14739 14611 14740
subst 14616 14678 14621 14736 14741
subst 14616 14621 14533 14676 14742
* 51 14198
* 14602 14198
+ 14744 14745
* 51 14535
* 14606 14535
+ 14747 14748
= 14749 1
+ 14198 14745
+ 14535 14748
= 14752 14737
= 14748 1
+ 14136 14140
+ 14489 14755
+ 14158 14162
+ 14491 14757
= 14758 1
+ 14137 14755
+ 64 14760
+ 14159 14757
+ 8470 14762
= 14763 14174
+ 14159 14181
+ 14158 14188
= 14765 14766
+ 14245 1
+ 5 14768
= 14248 14769
all 14770
spec 34 14137 2014
spec 14771 14136 14772
spec 14767 14140 14773
refl 14761
law 14775
subst 14764 14760 14610 14774 14776
spec 14494 14755 14495
subst 14759 14761 14611 14777 14778
* 1421 14198
+ 14499 14780
* 5 14535
* 14605 14535
+ 14782 14783
= 14784 1
+ 14489 14780
+ 14491 14783
= 14787 14492
= 14783 1
* 1421 5
* 1421 1449
+ 14790 14791
* 14605 17
* 14605 8293
+ 14793 14794
= 14795 1
+ 14136 14791
+ 14158 14794
= 14798 14181
= 14794 1
* 122 1449
* 1 14801
* 137 8293
* 5 14803
= 14804 59
= 14803 1
* 475 122
* 1636 137
= 14808 3190
refl 14807
law 14810
subst 14809 475 1449 8601 14811
= 1 14808
* 1636 1
* 137 358
= 14814 14815
all 14027
spec 86 122 2014
spec 14817 17 14818
spec 14816 122 14819
subst 14813 14807 14801 14820 14811
subst 14806 14807 14363 14812 14821
subst 14806 14363 14139 14372 14822
refl 14802
law 14824
subst 14805 14801 14139 14823 14825
* 14605 1
* 5 1318
= 14827 14828
spec 85 122 8361
spec 14829 1449 14830
subst 14800 14802 14140 14826 14831
refl 14797
law 14833
subst 14799 14791 14140 14832 14834
+ 1 14794
= 14795 14836
= 14793 1
* 1 158
* 5 156
= 14840 59
refl 14839
law 14842
subst 14841 158 3506 3518 14843
spec 14829 5 14830
subst 14838 14839 14136 14844 14845
refl 14792
law 14847
subst 14837 14790 14136 14846 14848
subst 14796 14797 14755 14835 14849
* 14605 25
+ 14793 14827
= 14851 14852
* 8253 8
* 8253 5
* 8253 1
+ 14855 14856
= 14854 14857
all 14858
spec 74 1421 2014
spec 14859 5 14860
spec 14853 1449 14861
subst 14789 14792 14755 14850 14862
refl 14786
law 14864
subst 14788 14780 14755 14863 14865
+ 1 14783
= 14784 14867
refl 14781
law 14869
subst 14868 14499 14489 14504 14870
subst 14785 14786 14756 14866 14871
* 14606 1
+ 59 14827
= 14873 14874
spec 79 1421 13622
spec 14875 14198 14876
subst 14754 14781 14756 14872 14877
subst 14754 14756 14611 14779 14878
refl 14751
law 14880
subst 14753 14745 14611 14879 14881
+ 1 14748
= 14749 14883
= 14747 1
* 51 1449
+ 250 14886
* 51 8293
+ 3220 14888
= 14889 1
+ 5 14886
+ 17 14888
= 14892 25
spec 56 1449 2014
refl 14891
law 14895
subst 14893 14886 1449 14894 14896
+ 1 14888
= 14889 14898
refl 14887
law 14900
subst 14899 250 5 3671 14901
subst 14890 14891 14198 14897 14902
* 51 25
+ 3220 55
= 14904 14905
* 51 8
+ 250 55
= 14907 14908
all 14909
spec 74 51 2014
spec 14910 5 14911
spec 14906 1449 14912
subst 14885 14887 14198 14903 14913
refl 14746
law 14915
subst 14884 14744 14198 14914 14916
subst 14750 14751 14612 14882 14917
* 14607 1
+ 55 14873
= 14919 14920
spec 3683 14602 3684
spec 14921 14198 14922
subst 14609 14746 14612 14918 14923
subst 14609 14612 14533 14743 14924
* 14603 958
* 14607 1637
= 14927 14919
refl 14926
law 14929
subst 14928 958 14198 14511 14930
* 1 1637
= 14133 14932
= 313 1
+ 14602 51
+ 14606 51
= 14936 1
+ 51 1421
+ 1 14938
+ 5 245
+ 51 8
= 14940 14941
spec 34 1 2014
spec 33 51 14943
spec 14942 1421 14944
+ 1421 51
+ 1 14946
+ 14605 51
+ 5 14948
= 14949 8
+ 14605 1
+ 1 14605
= 14951 14952
spec 15 1421 2014
spec 14953 51 14954
refl 14947
law 14956
subst 14950 14946 14938 14955 14957
+ 14606 1
+ 5 14951
= 14959 14960
spec 22 1421 13492
spec 14961 51 14962
subst 14937 14947 14939 14958 14963
subst 14937 14939 14603 14945 14964
s 14602
= 1 14936
+ 14602 0
s 14968
+ 14606 0
s 14970
= 14971 203
add0 14602
law 14973
refl 14969
law 14975
subst 14972 14968 14602 14974 14976
addS 14602 0
law 14978
subst 14937 14969 14966 14977 14979
refl 14935
law 14981
subst 14967 14935 14966 14980 14982
= 313 203
= 312 1
* 3655 1
* 3657 5
= 14987 1
+ 55 358
+ 250 1316
= 14990 1
+ 1 358
+ 5 1316
= 14993 8
refl 14992
law 14995
subst 14994 358 1421 3193 14996
+ 1 1316
= 14990 14998
refl 14989
law 15000
subst 14999 55 1 3219 15001
subst 14991 14992 14602 14997 15002
spec 3678 1 3685
subst 14988 14989 14602 15003 15004
= 312 64
refl 681
law 15007
subst 15006 309 3655 3715 15008
subst 14985 14986 14602 15005 15009
refl 957
law 15011
subst 14984 681 14602 15010 15012
subst 14934 14966 14935 14983 15013
subst 14934 14935 14603 14965 15014
refl 959
law 15016
subst 14933 957 14603 15015 15017
subst 14601 14926 14604 14931 15018
subst 14601 14604 14533 14925 15019
refl 960
law 15021
subst 14600 959 14533 15020 15022
subst 14135 14534 14146 14599 15023
subst 14135 14146 964 14529 15024
gen 15025
gen 15026
gen 15027
gen 15028
mp 969 14132 15029
intro 15030
imp 698 12936
all 15032
imp 15033 89
all 15034
imp 15035 89
imp 214 15036
all 15037
spec 15037 1 2014
mp 102 15039 3322
intro 15040
imp 680 12936
all 15042
imp 15043 89
all 15044
imp 15045 89
imp 736 15046
imp 15037 15047
all 15048
= 7 0
imp 15050 89
all 15051
imp 15052 89
imp 15053 947
all 15054
imp 15055 89
all 15056
imp 15057 89
imp 107 15058
ind 15037
s 6456
* 15061 1
* 271 0
s 15063
= 15062 15064
imp 15065 89
all 15066
imp 15067 89
imp 15053 15068
all 15069
spec 15056 0 2014
spec 191 1 2014
imp 107 196
imp 757 15073
spec 4746 0 4747
spec 15074 1 15075
mp 15053 15076 2014
mp 107 15077 3268
mp 190 15072 15078
intro 15079
dne 15080
intro 15081
gen 15082
mp 15070 15071 15083
intro 15084
intro 15085
mp 15059 15060 15086
spec 12175 5 12176
mp 112 15088 12178
mp 736 15089 2014
mp 214 2014 15090
* 11663 17
s 15092
= 12946 15093
imp 15094 89
all 15095
imp 15096 89
imp 2193 15097
all 15098
imp 15099 89
all 15100
imp 15101 89
* 901 5
= 15103 13127
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
all 15108
* 1018 5
= 15110 13138
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 474 15117
imp 4898 15118
imp 11661 15119
imp 3055 15120
imp 6446 11707
imp 541 15122
all 15123
* 1166 5
s 13163
= 15125 15126
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 736 15133
imp 11788 15134
imp 15124 15135
imp 3090 15136
all 15137
= 245 285
imp 15139 89
all 15140
imp 15141 89
= 59 382
imp 15143 89
all 15144
imp 15145 89
imp 885 15146
imp 541 15147
all 15148
* 1198 5
* 10965 1
s 15151
= 15150 15152
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 736 15159
imp 896 15160
imp 15149 15161
imp 15142 15162
all 15163
all 15164
spec 917 122 2014
spec 15165 17 15166
spec 15138 17 15167
spec 15121 5 15168
mp 881 15169 2014
mp 892 15170 2014
mp 4894 15171 4938
mp 1219 15172 2014
* 13268 17
s 15174
= 13296 15175
imp 15176 89
all 15177
imp 15178 89
imp 2490 15179
all 15180
imp 15181 89
all 15182
imp 15183 89
* 11932 1
* 11963 17
s 15186
= 15185 15187
imp 15188 89
all 15189
imp 15190 89
imp 2550 15191
all 15192
imp 15193 89
all 15194
imp 15195 89
* 137 15175
+ 15197 17
* 13268 15198
s 15199
= 13296 15200
imp 15201 89
all 15202
imp 15203 89
imp 2490 15204
all 15205
* 17 13127
+ 15207 1
spec 15194 15208 2014
* 1198 1
= 15210 5
imp 15211 89
all 15212
imp 15213 89
s 13372
* 12995 15215
* 122 15215
+ 15217 5
* 11663 15218
s 15219
= 1 15200
* 13268 1
s 15222
* 137 15223
+ 15224 1
* 13268 15225
s 15226
* 13270 15223
= 15227 15228
* 11963 1
s 15230
* 5 15231
+ 15232 1
* 11963 15233
s 15234
* 11963 5
s 15236
* 15237 15231
= 15235 15238
all 15239
spec 928 11663 2014
spec 15240 122 15241
spec 15229 5 15242
refl 15220
law 15244
subst 15221 15220 15216 15243 15245
imp 2037 89
* 13270 15175
= 13296 15248
imp 15249 89
all 15250
imp 15251 89
* 11963 339
s 15253
= 15210 15254
imp 15255 89
all 15256
imp 15257 89
* 15254 5
= 15210 15259
imp 15260 89
all 15261
imp 15262 89
imp 15258 15263
= 13220 17
imp 15265 89
all 15266
imp 15267 89
= 13220 69
imp 15269 89
all 15270
imp 15271 89
imp 15268 15272
all 15273
* 203 265
s 15275
spec 808 15276 2014
spec 15274 12995 15277
spec 15264 15215 15278
= 15185 15254
imp 15280 89
all 15281
imp 15282 89
imp 2873 15283
spec 15284 1 2014
spec 219 137 12890
spec 811 1 2014
spec 810 137 15287
mp 2490 15288 2014
mp 11106 15286 15289
mp 15247 15290 2014
mp 1645 15285 15291
mp 13300 15279 15292
mp 15252 2014 15293
intro 15294
* 11963 122
s 15296
* 15254 15297
= 15185 15298
imp 15299 89
all 15300
imp 15301 89
subst 1864 1 137 2014 3306
* 1237 382
s 15304
* 15305 1
= 15306 5
imp 15307 89
all 15308
imp 15309 89
* 15215 12995
= 1 15248
* 13270 1
* 1 13270
= 15313 15314
spec 66 12995 2014
spec 15315 15215 15316
refl 15216
law 15318
subst 15312 15216 15311 15317 15319
* 10935 1
= 15321 15175
imp 15322 89
all 15323
imp 15324 89
= 15306 15297
imp 15326 89
all 15327
imp 15328 89
* 15297 5
= 15306 15330
imp 15331 89
all 15332
imp 15333 89
imp 15329 15334
* 1543 546
s 15336
* 15337 1
= 15338 17
imp 15339 89
all 15340
imp 15341 89
= 15338 69
imp 15343 89
all 15344
imp 15345 89
imp 15342 15346
all 15347
spec 808 10906 2014
spec 15348 15215 15349
spec 15335 12995 15350
* 10906 17
= 15352 15215
spec 15323 17 2014
mp 15353 15354 2014
intro 15355
mp 15325 15351 15356
subst 15310 15311 15216 15320 15357
subst 15302 137 1 15303 15358
mp 15252 2014 15359
intro 15360
mp 15247 15295 15361
intro 15362
dne 15363
subst 15214 15216 15220 15246 15364
intro 15365
gen 15366
mp 15206 15209 15367
intro 15368
mp 15196 2014 15369
intro 15370
gen 15371
mp 15106 2014 15372
intro 15373
dne 15374
mp 15184 2014 15375
intro 15376
gen 15377
mp 15109 15173 15378
intro 15379
dne 15380
mp 15102 2014 15381
intro 15382
gen 15383
mp 15035 15091 15384
intro 15385
dne 15386
intro 15387
intro 15388
gen 15389
mp 15049 15087 15390
mp 15038 15041 15391
intro 15392
intro 15393
gen 15394
gen 15395
mp 956 15031 15396
intro 15397
* 17 3472
+ 15399 5
* 122 15400
s 15401
= 15402 1
* 17 17
* 5 15404
* 1 15405
+ 3688 8470
+ 15406 15407
+ 51 15408
s 475
* 15410 3472
= 1 15411
= 15411 1
+ 51 8470
+ 51 3688
* 15414 15415
+ 51 1449
* 15417 3507
= 15418 1
+ 15406 8470
+ 15415 15420
* 5 14139
+ 15422 1449
+ 3507 15423
= 15424 1
+ 3688 15420
+ 51 15426
+ 3506 15423
+ 51 15428
= 15429 245
+ 15422 1
+ 3506 15431
+ 3506 1
+ 15422 15433
= 15432 15434
+ 1447 8
+ 5 3511
= 15436 15437
all 15438
spec 34 3688 2014
spec 15439 15406 15440
spec 15435 8470 15441
refl 15427
law 15443
subst 15430 15426 15408 15442 15444
+ 3507 1
+ 51 15433
= 15446 15447
+ 3679 1
= 15449 14941
all 15450
spec 23 51 2014
spec 15451 3688 15452
spec 15448 15420 15453
subst 15425 15427 15409 15445 15454
* 51 15415
* 8470 15415
+ 15456 15457
* 51 3507
* 1449 3507
+ 15459 15460
= 15461 1
+ 15415 15457
+ 3507 15460
= 15464 15446
= 15460 1
+ 8470 15406
+ 1449 1
+ 1 1449
= 15468 15469
spec 15 8470 2014
spec 15470 15406 15471
* 8470 3688
+ 14430 15473
* 1449 51
* 1449 3506
+ 15475 15476
= 15477 1
+ 8470 15473
+ 1449 15476
= 15480 15468
= 15476 1
* 1 15404
* 5 15483
* 5 14138
* 17 15485
= 15486 1
* 64 15404
spec 14439 15404 14440
* 59 15404
* 69 14138
* 1 14138
= 15491 15492
= 70 3688
spec 66 5 2014
spec 15494 1 15495
refl 15490
law 15497
subst 15493 59 64 15496 15498
= 1 15491
spec 8475 1 8476
spec 84 15404 15501
subst 15500 15490 15484 15502 15498
subst 15487 15490 15488 15499 15503
subst 15487 15488 15406 15489 15504
* 17 3688
* 5 15506
* 122 3506
* 17 15508
= 15509 70
= 15508 1
* 3688 17
spec 8408 17 8409
* 70 17
* 158 122
= 15515 1421
refl 15514
law 15517
subst 15516 70 3688 5248 15518
= 1 15515
spec 8420 17 8426
subst 15520 15514 15506 15521 15518
subst 15511 15514 15512 15519 15522
subst 15511 15512 15483 15513 15523
refl 15507
law 15525
subst 15510 15506 15483 15524 15526
spec 8474 3688 8477
subst 15482 15507 15484 15527 15528
subst 15482 15484 15406 15505 15529
refl 15479
law 15531
subst 15481 15473 15406 15530 15532
+ 1 15476
= 15477 15534
spec 53 8470 2014
refl 15474
law 15537
subst 15535 14430 8470 15536 15538
subst 15478 15479 15467 15533 15539
* 1449 245
+ 15475 8472
= 15541 15542
* 8293 8
* 8293 5
+ 15545 14368
= 15544 15546
all 15547
spec 74 8470 2014
spec 15548 51 15549
spec 15543 3688 15550
subst 15466 15474 15467 15540 15551
subst 15466 15467 15420 15472 15552
refl 15463
law 15554
subst 15465 15457 15420 15553 15555
+ 1 15460
= 15461 15557
= 15459 1
* 51 51
* 51 3688
+ 15560 15561
* 51 3506
+ 15560 15563
= 15564 1
+ 51 15561
+ 51 15563
= 15567 245
spec 56 3688 2014
refl 15566
law 15570
subst 15568 15561 3688 15569 15571
+ 1 15563
= 15564 15573
spec 56 51 2014
refl 15562
law 15576
subst 15574 15560 51 15575 15577
subst 15565 15566 15415 15572 15578
* 51 245
+ 15560 55
= 15580 15581
spec 14910 51 14911
spec 15582 3688 15583
subst 15559 15562 15415 15579 15584
refl 15458
law 15586
subst 15558 15456 15415 15585 15587
subst 15462 15463 15421 15556 15588
* 15417 1
+ 55 8472
= 15590 15591
spec 3683 8470 3684
spec 15592 15415 15593
subst 15419 15458 15421 15589 15594
subst 15419 15421 15409 15455 15595
* 15414 919
* 15417 3472
= 15598 15590
= 3472 1
+ 3688 51
+ 1 3506
= 15433 15602
spec 15 3688 2014
spec 15603 51 15604
s 3688
= 1 3510
= 3510 1
+ 3688 0
s 15609
= 3529 203
add0 3688
law 15612
refl 15610
law 15614
subst 15611 15609 3688 15613 15615
addS 3688 0
law 15617
subst 15608 15610 15606 15616 15618
refl 15601
law 15620
subst 15607 15601 15606 15619 15621
= 3472 203
refl 919
law 15624
subst 15623 70 3688 5248 15625
subst 15600 15606 15601 15622 15626
subst 15600 15601 15415 15605 15627
refl 15597
law 15629
subst 15599 919 15415 15628 15630
* 1 3472
= 15411 15632
= 15410 1
+ 8470 51
spec 15470 51 15471
s 8470
+ 1449 51
= 1 15638
= 15638 1
+ 8470 0
s 15641
+ 1449 0
s 15643
= 15644 203
add0 8470
law 15646
refl 15642
law 15648
subst 15645 15641 8470 15647 15649
addS 8470 0
law 15651
subst 15640 15642 15637 15650 15652
refl 15635
law 15654
subst 15639 15635 15637 15653 15655
= 15410 203
refl 924
law 15658
subst 15657 69 8470 8482 15659
subst 15634 15637 15635 15656 15660
subst 15634 15635 15414 15636 15661
refl 925
law 15663
subst 15633 924 15414 15662 15664
subst 15413 15597 15416 15631 15665
subst 15413 15416 15409 15596 15666
subst 15412 925 15409 15667 15664
+ 15408 51
+ 3506 1449
+ 15422 15670
+ 15671 51
= 15672 1
+ 51 15407
+ 15406 15674
+ 15422 245
+ 51 15431
= 15676 15677
* 17 14161
+ 15679 8
+ 15679 1
+ 5 15681
= 15680 15682
all 15683
spec 34 15406 2014
spec 15684 51 15685
spec 15678 15407 15686
+ 15407 51
+ 15406 15688
+ 15670 51
+ 15422 15690
= 15691 15431
= 15690 1
+ 3688 15414
+ 3506 245
= 15695 15447
spec 15439 51 15440
spec 15696 8470 15697
+ 3688 15635
+ 3506 15638
= 15700 15433
refl 15699
law 15702
subst 15701 15635 15414 15636 15703
+ 15670 1
+ 3506 15468
= 15705 15706
+ 1447 5
+ 15708 1
= 15709 15436
all 15710
spec 23 3688 2014
spec 15711 8470 15712
spec 15707 51 15713
subst 15693 15699 15694 15704 15714
subst 15693 15694 15674 15698 15715
refl 15689
law 15717
subst 15692 15688 15674 15716 15718
+ 15671 1
+ 15422 15705
= 15720 15721
+ 15679 5
+ 15723 1
= 15724 15680
all 15725
spec 23 15406 2014
spec 15726 15407 15727
spec 15722 51 15728
subst 15673 15689 15675 15719 15729
subst 15673 15675 15409 15687 15730
s 15408
= 1 15672
+ 15408 0
s 15734
+ 15671 0
s 15736
= 15737 203
add0 15408
law 15739
refl 15735
law 15741
subst 15738 15734 15408 15740 15742
addS 15408 0
law 15744
subst 15673 15735 15732 15743 15745
refl 15669
law 15747
subst 15733 15669 15732 15746 15748
= 15402 203
= 15401 1
* 1 8470
+ 15752 5
+ 1 15753
* 17 15754
* 5 1449
+ 15756 17
+ 5 15757
* 122 15758
= 15759 1
* 17 15753
+ 70 15761
* 122 15757
+ 158 15763
= 15764 1
+ 3688 15761
+ 3506 15763
= 15767 15433
= 15763 1
* 17 15752
+ 15770 69
* 122 15756
+ 15772 475
= 15773 1
+ 15406 69
+ 15422 475
= 15776 15431
refl 15775
law 15778
subst 15777 69 8470 8482 15779
+ 1 475
= 15773 15781
= 15772 1
* 17 8470
* 1 15784
* 5 14801
= 15786 59
= 14801 1
* 8470 17
spec 8474 17 8477
* 69 17
= 14807 1421
refl 15791
law 15793
subst 15792 69 8470 8482 15794
= 1 14807
spec 8489 17 8490
subst 15796 15791 15784 15797 15794
subst 15788 15791 15789 15795 15798
subst 15788 15789 15405 15790 15799
refl 15785
law 15801
subst 15787 15784 15405 15800 15802
* 3688 8470
spec 8408 8470 8409
* 70 8470
* 158 1449
= 15807 14137
refl 15806
law 15809
subst 15808 70 3688 5248 15810
= 1 15807
spec 8420 8470 8426
subst 15812 15806 15770 15813 15810
subst 15783 15806 15804 15811 15814
subst 15783 15804 15785 15805 15815
subst 15783 15785 15406 15803 15816
refl 15771
law 15818
subst 15782 15770 15406 15817 15819
subst 15774 15775 15420 15780 15820
+ 15756 1
* 122 15822
+ 15772 358
= 15823 15824
spec 8440 15752 8441
spec 15825 5 15826
subst 15769 15771 15420 15821 15827
refl 15766
law 15829
subst 15768 15761 15420 15828 15830
+ 1 15763
= 15764 15832
refl 15762
law 15834
subst 15833 70 3688 5248 15835
subst 15765 15766 15426 15831 15836
spec 8440 1 8441
spec 13558 15753 15838
subst 15760 15762 15426 15837 15839
subst 15760 15426 15408 15442 15840
= 15401 358
= 15400 1
+ 15753 1
+ 15757 5
= 15845 1
+ 15752 13
+ 15756 8
+ 5 15822
= 15848 15849
* 17 8293
+ 15851 8
+ 15851 1
+ 5 15853
= 15852 15854
all 15855
spec 34 15752 2014
spec 15856 1 15857
spec 15850 5 15858
+ 15752 8
+ 15756 18
= 15861 15822
refl 15860
law 15863
subst 15862 8 13 5635 15864
+ 15757 1
+ 15756 25
= 15866 15867
+ 15851 5
+ 15869 1
= 15870 15852
all 15871
spec 23 15752 2014
spec 15872 5 15873
spec 15868 1 15874
subst 15846 15860 15847 15865 15875
subst 15846 15847 15754 15859 15876
= 15400 13
= 15399 1
* 5 15415
* 17 3507
= 15881 1
+ 5 15752
spec 4686 15752 5634
* 5 3688
+ 13542 15885
* 17 3506
+ 13545 15887
= 15888 1
+ 5 15885
+ 17 15887
= 15891 25
= 15887 1
* 64 17
spec 14439 17 14440
* 59 17
* 69 122
= 15897 1421
refl 15896
law 15899
subst 15898 59 64 15496 15900
= 1 15897
spec 84 17 15501
subst 15902 15896 15885 15903 15900
subst 15893 15896 15894 15901 15904
subst 15893 15894 15752 15895 15905
refl 15890
law 15907
subst 15892 15885 15752 15906 15908
+ 1 15887
= 15888 15910
refl 15886
law 15912
subst 15911 13542 5 13568 15913
subst 15889 15890 15883 15909 15914
spec 13575 3688 13576
subst 15882 15886 15883 15915 15916
subst 15882 15883 15753 15884 15917
= 15399 70
refl 920
law 15920
subst 15919 919 15415 15628 15921
subst 15879 15880 15753 15918 15922
refl 921
law 15924
subst 15878 920 15753 15923 15925
subst 15843 15844 15754 15877 15926
refl 922
law 15928
subst 15842 921 15754 15927 15929
subst 15751 15755 15408 15841 15930
refl 923
law 15932
subst 15750 922 15408 15931 15933
subst 15403 15732 15669 15749 15934
subst 15403 15669 15409 15731 15935
subst 15403 15409 925 15668 15936
gen 15937
gen 15938
gen 15939
mp 929 15398 15940
intro 15941
* 10280 5
* 10906 1
s 15944
= 15943 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
= 58 339
imp 15953 89
all 15954
spec 11660 203 2014
spec 675 1 2014
mp 675 15956 15957
= 123 137
imp 15959 89
all 15960
imp 15961 89
spec 4738 122 4748
+ 203 5
= 15964 17
spec 696 5 2014
+ 6 17
= 15967 1
+ 51 13
+ 178 5
= 1 15970
= 15970 1
+ 51 17
+ 15973 5
= 15974 1
+ 51 18
= 15976 245
refl 14941
law 15978
subst 15977 8 13 5635 15979
+ 15973 1
+ 51 25
= 15981 15982
spec 15451 5 15452
spec 15983 1 15984
subst 15975 14941 15969 15980 15985
= 15970 13
= 178 1
+ 5 51
spec 4686 51 5634
+ 17 51
= 1 15991
= 15991 1
s 5150
s 5024
= 15995 203
refl 15994
law 15997
subst 15996 5150 5 5153 15998
addS 5 0
law 16000
subst 15993 15994 6 15999 16001
refl 15989
law 16003
subst 15992 15989 6 16002 16004
subst 15988 15989 3679 15990 16005
refl 7
law 16007
subst 15987 6 3679 16006 16008
subst 15972 15449 15969 15986 16009
subst 15971 7 15969 16010 16008
+ 245 5
spec 15451 1 15452
spec 15450 5 16013
= 15967 42
= 6 1
spec 15 1 2014
spec 14 51 16017
= 1 15989
= 15989 1
s 3200
= 15994 203
add0 1
law 16023
refl 16021
law 16025
subst 16022 3200 1 16024 16026
addS 1 0
law 16028
subst 16020 16021 203 16027 16029
refl 3516
law 16031
subst 16019 3516 203 16030 16032
subst 16016 3516 245 16018 16033
refl 15964
law 16035
subst 16015 203 245 16034 16036
subst 15968 16012 15969 16014 16037
subst 15968 15969 7 16011 16038
subst 15968 7 17 2014 16039
mp 15965 15966 16040
intro 16041
mp 698 15963 16042
mp 15962 16043 2014
mp 474 15958 16044
* 11810 5
s 15321
= 16046 16047
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
* 10280 1
* 10279 10279
* 10279 16056
s 16057
= 16055 16058
imp 16059 89
all 16060
= 245 10279
imp 16062 89
all 16063
imp 16064 89
spec 869 897 2014
= 245 312
imp 16067 89
all 16068
imp 16069 89
imp 541 16070
imp 4490 16071
spec 796 178 2014
spec 16072 339 16073
mp 4077 16074 4379
mp 3090 16075 2014
mp 16065 16066 16076
* 340 382
s 16078
* 16079 5
s 15306
= 16080 16081
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
* 311 11809
* 3429 16089
+ 16090 5
* 11810 16091
= 16092 16047
imp 16093 89
all 16094
imp 16095 89
* 309 10279
* 3471 16097
+ 16098 1
spec 16086 16099 2014
* 10280 16099
* 10906 16098
s 16102
= 16101 16103
spec 16094 16098 2014
= 16092 1
* 10280 16098
+ 16107 16055
* 11810 16090
+ 16109 16046
= 16110 1
+ 16107 16058
* 11809 11809
* 11809 16113
s 16114
+ 16109 16115
= 16116 1
* 1017 16098
s 16118
+ 16107 16119
* 10844 16090
s 16121
+ 16109 16122
= 16123 1
+ 10280 1017
* 16125 16098
s 16126
+ 11810 10844
* 16128 16090
s 16129
* 1 16090
s 16131
= 16130 16132
= 1 10935
= 10935 1
+ 309 178
* 16136 265
s 16137
+ 311 309
* 16139 285
s 16140
= 16141 1
+ 10279 1017
s 16143
= 1 16128
+ 11810 1
+ 11809 1
s 16147
= 16146 16148
spec 11 10279 2014
spec 16149 1017 16150
refl 16125
law 16152
subst 16145 16125 16144 16151 16153
= 16141 203
* 16139 1
+ 1071 681
= 16156 16157
+ 340 5
* 16159 1
+ 343 59
= 16160 16161
all 16162
spec 80 309 2014
spec 16163 178 16164
spec 16158 265 16165
refl 16138
law 16167
subst 16155 16137 16143 16166 16168
subst 16142 16144 16125 16154 16169
s 7612
= 10935 16171
+ 309 17
s 16173
= 1 16139
addS 309 17
law 16176
refl 16136
law 16178
subst 16175 16136 16174 16177 16179
= 340 203
+ 311 122
= 1 16182
refl 16173
law 16184
subst 16183 16173 137 2014 16185
refl 311
law 16187
subst 16181 137 16173 16186 16188
subst 13710 16174 16136 16180 16189
refl 10906
law 16191
subst 16172 311 16136 16190 16192
subst 16135 16138 16125 16170 16193
subst 16134 10906 16125 16194 16192
refl 16127
law 16196
subst 16133 16125 10906 16195 16197
+ 16107 16118
s 16199
+ 16109 16121
s 16201
= 16202 203
= 1 16129
* 16128 1
* 11810 1
* 10844 1
+ 16206 16207
= 16205 16208
+ 16079 5
* 16210 1
* 16079 1
+ 16212 59
= 16211 16213
all 16214
spec 80 10280 2014
spec 16215 1017 16216
spec 16209 16098 16217
refl 16126
law 16219
subst 16204 16126 16199 16218 16220
refl 16200
law 16222
subst 16203 16199 16126 16221 16223
addS 16107 16118
law 16225
subst 16124 16200 16127 16224 16226
subst 16124 16127 16103 16198 16227
+ 16109 203
= 16116 16229
= 1 16121
= 16121 1
* 178 3471
* 265 16097
* 16233 16234
* 285 16089
* 1 16236
= 16237 16114
* 309 3429
= 1 16239
= 16239 1
* 309 6468
* 309 17
* 311 16243
= 16244 1071
refl 16242
law 16246
subst 16245 6468 265 2014 16247
+ 15756 3506
+ 8470 16249
+ 5 16250
= 1 16244
= 16244 1
+ 5 8470
* 3655 16254
* 3657 14141
= 16256 1
+ 16254 16249
+ 14141 1
+ 17 15468
= 16259 16260
spec 13451 8470 13452
spec 16261 16249 16262
* 51 16254
* 122 16254
+ 16264 16265
* 51 14141
* 137 14141
+ 16267 16268
= 16269 1
+ 16254 16265
+ 14141 16268
= 16272 16259
= 16268 1
+ 3506 15756
spec 3513 15756 3514
* 122 8470
+ 158 16277
* 137 1449
+ 156 16279
= 16280 1
+ 3506 16277
+ 1447 16279
= 16283 3511
= 16279 1
* 5 475
* 17 1636
= 16287 70
refl 16286
law 16289
subst 16288 475 1449 8601 16290
* 3506 17
* 1447 1
* 17 1318
= 16293 16294
spec 8475 122 8476
spec 16295 17 16296
* 158 17
* 156 122
= 16299 1421
refl 16298
law 16301
subst 16300 158 3506 3518 16302
= 1 16299
* 156 1
* 137 70
= 16305 16306
spec 14817 5 14818
spec 16307 17 16308
subst 16304 16298 16277 16309 16302
subst 16285 16298 16292 16303 16310
subst 16285 16292 16286 16297 16311
subst 16285 16286 15756 16291 16312
refl 16282
law 16314
subst 16284 16277 15756 16313 16315
+ 1 16279
= 16280 16317
refl 16278
law 16319
subst 16318 158 3506 3518 16320
subst 16281 16282 16275 16316 16321
* 137 25
+ 156 1318
= 16323 16324
* 339 8
+ 611 613
= 16326 16327
all 16328
spec 74 122 2014
spec 16329 5 16330
spec 16325 8470 16331
subst 16274 16278 16275 16322 16332
subst 16274 16275 16249 16276 16333
refl 16271
law 16335
subst 16273 16265 16249 16334 16336
+ 1 16268
= 16269 16338
= 16267 1
* 51 8470
+ 250 16341
+ 3220 14886
= 16343 1
+ 5 16341
+ 17 14886
= 16346 25
spec 56 8470 2014
refl 16345
law 16349
subst 16347 16341 8470 16348 16350
+ 1 14886
= 16343 16352
refl 16342
law 16354
subst 16353 250 5 3671 16355
subst 16344 16345 16254 16351 16356
spec 14906 8470 14912
subst 16340 16342 16254 16357 16358
refl 16266
law 16360
subst 16339 16264 16254 16359 16361
subst 16270 16271 16258 16337 16362
spec 3678 16254 3685
subst 16257 16266 16258 16363 16364
subst 16257 16258 16251 16263 16365
* 3655 6468
* 3657 16243
= 16368 3676
= 16243 1
* 15973 5
* 3655 17
= 16372 1
+ 250 69
+ 3220 475
= 16375 1
+ 5 69
+ 17 475
= 16378 25
refl 16377
law 16380
subst 16379 69 8470 8482 16381
= 16375 15781
refl 16374
law 16384
subst 16383 250 5 3671 16385
subst 16376 16377 16254 16382 16386
= 14986 14989
spec 3683 17 3684
spec 16388 5 16389
subst 16373 16374 16254 16387 16390
= 16243 3688
= 309 1
spec 4689 51 4690
= 1 3691
= 3691 1
= 3700 203
refl 15995
law 16398
subst 16397 5024 17 5033 16399
addS 17 0
law 16401
subst 16396 15995 178 16400 16402
refl 15991
law 16404
subst 16395 15991 178 16403 16405
subst 16393 15991 15973 16394 16406
refl 6468
law 16408
subst 16392 178 15973 16407 16409
subst 16370 16371 16254 16391 16410
refl 16367
law 16412
subst 16369 6468 16254 16411 16413
* 1 16243
= 16244 16415
subst 16416 309 3655 3715 16247
subst 16253 16367 16255 16414 16417
subst 16253 16255 16251 16366 16418
subst 16252 16242 16251 16419 16247
* 15973 3652
+ 17 1447
* 3655 16422
= 16423 1
+ 8470 15756
+ 3652 16425
+ 1449 15851
+ 16422 16427
= 16428 1
+ 3506 16425
+ 5 16430
+ 1447 16427
+ 17 16432
= 16433 25
= 16432 1
+ 8470 16275
+ 1447 15851
+ 1449 16437
= 16438 15468
refl 16436
law 16440
subst 16439 16275 16249 16276 16441
+ 1447 15468
+ 1449 3511
= 16443 16444
+ 1245 8
+ 5 8508
= 16446 16447
all 16448
spec 34 3506 2014
spec 16449 8470 16450
spec 16445 15756 16451
subst 16435 16436 16250 16442 16452
refl 16431
law 16454
subst 16434 16430 16250 16453 16455
+ 16422 1
+ 17 3511
= 16457 16458
spec 13451 3506 13452
spec 16459 16425 16460
subst 16429 16431 16251 16456 16461
* 51 3652
* 17 3652
+ 16463 16464
* 51 16422
* 122 16422
+ 16466 16467
= 16468 1
+ 3652 16464
+ 16422 16467
= 16471 16457
= 16467 1
+ 69 15887
* 122 1447
+ 475 16475
= 16476 1
+ 8470 15887
+ 1449 16475
= 16479 15468
= 16475 1
* 8470 122
spec 8474 122 8477
* 475 137
= 16484 3190
refl 15897
law 16486
subst 16485 69 8470 8482 16487
= 1 16484
spec 8489 122 8490
subst 16489 15897 15887 16490 16487
subst 16481 15897 16482 16488 16491
subst 16481 16482 15756 16483 16492
refl 16478
law 16494
subst 16480 15887 15756 16493 16495
+ 1 16475
= 16476 16497
refl 16474
law 16499
subst 16498 69 8470 8482 16500
subst 16477 16478 16425 16496 16501
* 122 25
+ 475 358
= 16503 16504
spec 8440 5 8441
spec 16505 3506 16506
subst 16473 16474 16425 16502 16507
refl 16470
law 16509
subst 16472 16464 16425 16508 16510
+ 1 16467
= 16468 16512
= 16466 1
+ 250 15563
* 51 1447
+ 3220 16516
= 16517 1
+ 5 15563
+ 17 16516
= 16520 25
spec 56 3506 2014
refl 16519
law 16523
subst 16521 15563 3506 16522 16524
+ 1 16516
= 16517 16526
refl 16515
law 16528
subst 16527 250 5 3671 16529
subst 16518 16519 3652 16525 16530
spec 14906 3506 14912
subst 16514 16515 3652 16531 16532
refl 16465
law 16534
subst 16513 16463 3652 16533 16535
subst 16469 16470 16426 16511 16536
spec 16388 3652 16389
subst 16424 16465 16426 16537 16538
subst 16424 16426 16251 16462 16539
* 15973 3471
* 3655 3429
= 16542 14986
refl 16541
law 16544
subst 16543 3471 3652 3719 16545
* 1 3429
= 16239 16547
refl 16233
law 16549
subst 16548 178 15973 16407 16550
subst 16241 16541 16421 16546 16551
subst 16241 16421 16251 16540 16552
subst 16241 16251 16242 16420 16553
subst 16241 16242 10279 16248 16554
subst 16240 16233 10279 16555 16550
* 11809 1
= 16557 16114
= 1 16236
= 16236 1
* 265 309
* 16561 10279
* 285 311
* 16563 11809
* 1 11809
= 16564 16565
= 579 7612
spec 66 265 2014
spec 16567 309 16568
refl 16562
law 16570
subst 16566 16561 10279 16569 16571
= 1 16564
* 16563 1
* 285 1071
= 16574 16575
* 519 1
* 382 59
= 16577 16578
all 16579
spec 86 265 2014
spec 16580 309 16581
spec 16576 10279 16582
subst 16573 16562 16234 16583 16571
subst 16560 16562 16056 16572 16584
refl 16234
law 16586
subst 16559 16234 16056 16585 16587
refl 16057
law 16589
subst 16558 16056 16234 16588 16590
subst 16238 10279 16233 16556 16591
* 3429 1
* 10844 16593
* 16239 579
= 16594 16595
* 10890 59
* 312 521
= 16597 16598
all 16599
* 8747 59
* 341 70
= 16601 16602
all 16603
all 16604
spec 876 178 2014
spec 16605 265 16606
spec 16600 3471 16607
spec 16596 16097 16608
subst 16232 16235 16057 16592 16609
refl 16118
law 16611
subst 16231 16118 16057 16610 16612
refl 16112
law 16614
subst 16230 16057 16118 16613 16615
subst 16117 16120 16103 16228 16616
+ 16109 1
= 16110 16618
refl 16108
law 16620
subst 16619 16055 16058 2014 16621
subst 16111 16112 16103 16617 16622
+ 16090 1
* 11810 16624
+ 16109 16206
= 16625 16626
* 16079 8
+ 16080 16212
= 16628 16629
all 16630
spec 74 10280 2014
spec 16631 16098 16632
spec 16627 1 16633
subst 16106 16108 16103 16623 16634
mp 16104 16105 16635
intro 16636
mp 16096 16100 16637
intro 16638
mp 16088 2014 16639
intro 16640
gen 16641
mp 16061 16077 16642
intro 16643
dne 16644
mp 16054 2014 16645
intro 16646
gen 16647
mp 15955 16045 16648
intro 16649
dne 16650
mp 15952 2014 16651
intro 16652
gen 16653
mp 735 2014 16654
intro 16655
dne 16656
intro 16657
intro 16658
intro 16659
intro 16660
gen 16661
gen 16662
gen 16663
gen 16664
mp 918 15942 16665
intro 16666
* 1636 69
= 16668 1
* 122 83
* 122 69
* 137 16671
= 16672 1
* 122 14438
* 156 158
= 1 16675
spec 16307 70 16308
refl 872
law 16678
subst 16676 872 16674 16677 16679
= 16672 1318
= 16671 1
* 17 158
= 1 16683
= 16683 1
= 16683 70
refl 14438
law 16687
subst 16686 70 3688 5248 16688
subst 16685 15885 15752 15906 16689
subst 16684 14438 15752 16690 16688
* 17 64
= 16277 1
* 1 69
= 16286 59
refl 16694
law 16696
subst 16695 69 8470 8482 16697
* 3688 5
spec 8408 5 8409
* 70 5
= 16298 3688
refl 16701
law 16703
subst 16702 70 3688 5248 16704
= 1 16298
spec 8420 5 8426
subst 16706 16701 16692 16707 16704
subst 16693 16701 16699 16705 16708
subst 16693 16699 16694 16700 16709
subst 16693 16694 15752 16698 16710
= 16671 358
refl 83
law 16713
subst 16712 59 64 15496 16714
subst 16682 16692 15752 16711 16715
subst 16682 15752 14438 16691 16716
refl 16670
law 16718
subst 16681 83 14438 16717 16719
subst 16673 16674 872 16680 16720
spec 14816 59 14819
subst 16669 16670 872 16721 16722
gen 16723
gen 16724
gen 16725
gen 16726
mp 877 16667 16727
intro 16728
spec 670 1 2014
mp 541 16730 2014
* 17 15404
s 16732
= 6471 16733
imp 16734 89
all 16735
imp 16736 89
s 59
* 6 16738
= 16739 864
spec 16735 16738 2014
s 64
* 203 16742
* 1 1
* 1 16744
s 16745
= 16743 16746
subst 731 5 203 2014 7531
* 6 5
s 16749
* 10523 16750
= 16751 1
+ 16744 16745
+ 16744 16753
+ 16744 16754
+ 1 16755
+ 1 16756
+ 1 16757
+ 51 16758
+ 51 16759
* 203 203
* 203 16761
s 16762
* 6 6
* 6 16764
s 16765
= 1 16766
= 16766 1
+ 16759 51
+ 862 863
+ 862 16770
+ 862 16771
+ 5 16772
+ 5 16773
+ 5 16774
+ 51 16775
+ 16776 51
= 16777 1
+ 16758 51
+ 51 16779
+ 16775 51
+ 51 16781
= 16782 245
= 16781 1
+ 51 16757
+ 1 16785
spec 14942 16757 14944
+ 16757 51
+ 1 16788
+ 16774 51
+ 5 16790
= 16791 8
= 16790 1
+ 51 16756
+ 1 16794
spec 14942 16756 14944
+ 16756 51
+ 1 16797
+ 16773 51
+ 5 16799
= 16800 8
= 16799 1
+ 51 16755
+ 1 16803
spec 14942 16755 14944
+ 16755 51
+ 1 16806
+ 16772 51
+ 5 16808
= 16809 8
= 16808 1
+ 51 16754
+ 16744 16812
+ 862 245
+ 862 1
+ 51 16815
= 16814 16816
+ 15404 8
+ 15404 1
+ 5 16819
= 16818 16820
all 16821
spec 34 16744 2014
spec 16822 51 16823
spec 16817 16754 16824
+ 16754 51
+ 16744 16826
+ 16771 51
+ 862 16828
= 16829 16815
= 16828 1
+ 51 16753
+ 16744 16832
spec 16817 16753 16824
+ 16753 51
+ 16744 16835
+ 16770 51
+ 862 16837
= 16838 16815
= 16837 1
+ 51 16745
+ 16744 16841
spec 16817 16745 16824
+ 16745 51
+ 16744 16844
+ 863 51
+ 862 16846
= 16847 16815
+ 863 1
+ 1 863
= 16849 16850
spec 15 16745 2014
spec 16851 51 16852
refl 16845
law 16854
subst 16848 16844 16841 16853 16855
+ 16770 1
+ 862 16849
= 16857 16858
+ 15404 5
+ 16860 1
= 16861 16818
all 16862
spec 23 16744 2014
spec 16863 16745 16864
spec 16859 51 16865
subst 16840 16845 16842 16856 16866
subst 16840 16842 16832 16843 16867
refl 16836
law 16869
subst 16839 16835 16832 16868 16870
+ 16771 1
+ 862 16857
= 16872 16873
spec 16863 16753 16864
spec 16874 51 16875
subst 16831 16836 16833 16871 16876
subst 16831 16833 16812 16834 16877
refl 16827
law 16879
subst 16830 16826 16812 16878 16880
+ 16772 1
+ 862 16872
= 16882 16883
spec 16863 16754 16864
spec 16884 51 16885
subst 16811 16827 16813 16881 16886
subst 16811 16813 16803 16825 16887
refl 16807
law 16889
subst 16810 16806 16803 16888 16890
+ 16773 1
+ 5 16882
= 16892 16893
spec 22 16755 13492
spec 16894 51 16895
subst 16802 16807 16804 16891 16896
subst 16802 16804 16794 16805 16897
refl 16798
law 16899
subst 16801 16797 16794 16898 16900
+ 16774 1
+ 5 16892
= 16902 16903
spec 22 16756 13492
spec 16904 51 16905
subst 16793 16798 16795 16901 16906
subst 16793 16795 16785 16796 16907
refl 16789
law 16909
subst 16792 16788 16785 16908 16910
+ 16775 1
+ 5 16902
= 16912 16913
spec 22 16757 13492
spec 16914 51 16915
subst 16784 16789 16786 16911 16916
subst 16784 16786 16759 16787 16917
refl 16780
law 16919
subst 16783 16779 16759 16918 16920
+ 16776 1
+ 51 16912
= 16922 16923
spec 15451 16758 15452
spec 16924 51 16925
subst 16778 16780 16760 16921 16926
s 16759
= 1 16777
+ 16759 0
s 16930
+ 16776 0
s 16932
= 16933 203
add0 16759
law 16935
refl 16931
law 16937
subst 16934 16930 16759 16936 16938
addS 16759 0
law 16940
subst 16778 16931 16928 16939 16941
refl 16769
law 16943
subst 16929 16769 16928 16942 16944
= 16766 203
= 16765 1
+ 1 16744
+ 1 16948
+ 51 16949
* 245 16950
+ 5 862
+ 5 16952
+ 51 16953
* 3679 16954
= 16955 1
+ 1 16754
+ 16950 16957
+ 5 16771
+ 16954 16959
= 16960 1
+ 16949 16957
+ 51 16962
+ 16953 16959
+ 51 16964
= 16965 245
= 16964 1
+ 16948 16957
+ 1 16968
+ 16952 16959
+ 5 16970
= 16971 8
= 16970 1
+ 16744 16957
+ 1 16974
+ 862 16959
+ 5 16976
= 16977 8
+ 862 8
+ 5 16815
= 16979 16980
spec 16822 1 16823
spec 16981 16754 16982
refl 16975
law 16984
subst 16978 16974 16756 16983 16985
+ 16952 1
= 16987 16980
spec 22 16744 13492
spec 16988 16957 16989
subst 16973 16975 16757 16986 16990
refl 16969
law 16992
subst 16972 16968 16757 16991 16993
+ 16953 1
+ 5 16987
= 16995 16996
spec 22 16948 13492
spec 16997 16957 16998
subst 16967 16969 16758 16994 16999
refl 16963
law 17001
subst 16966 16962 16758 17000 17002
+ 16954 1
+ 51 16995
= 17004 17005
spec 15451 16949 15452
spec 17006 16957 17007
subst 16961 16963 16759 17003 17008
* 51 16950
* 1 16950
+ 17010 17011
* 51 16954
* 5 16954
+ 17013 17014
= 17015 1
+ 16950 17011
+ 16954 17014
= 17018 17004
= 17014 1
* 1 16949
+ 52 17021
* 5 16953
+ 13542 17023
= 17024 1
+ 1 17021
+ 5 17023
= 17027 8
= 17023 1
* 1 16948
+ 16744 17030
* 5 16952
+ 862 17032
= 17033 16815
* 5 8
+ 862 59
= 17035 17036
spec 73 1 13596
spec 17037 16744 17038
refl 17031
law 17040
subst 17034 17030 16753 17039 17041
spec 17037 16948 17038
subst 17029 17031 16754 17042 17043
refl 17026
law 17045
subst 17028 17021 16754 17044 17046
+ 1 17023
= 17024 17048
refl 17022
law 17050
subst 17049 52 1 13604 17051
subst 17025 17026 16957 17047 17052
spec 13611 16949 13612
subst 17020 17022 16957 17053 17054
refl 17017
law 17056
subst 17019 17011 16957 17055 17057
+ 1 17014
= 17015 17059
= 17013 1
* 51 16949
+ 15560 17062
* 51 16953
+ 15560 17064
= 17065 1
+ 51 17062
+ 51 17064
= 17068 245
= 17064 1
* 51 16948
+ 55 17071
* 51 16952
+ 250 17073
= 17074 1
+ 1 17071
+ 5 17073
= 17077 8
= 17073 1
* 51 16744
+ 55 17080
* 51 862
+ 250 17082
= 17083 1
+ 1 17080
+ 5 17082
= 17086 8
spec 56 16744 2014
refl 17085
law 17089
subst 17087 17080 16744 17088 17090
+ 1 17082
= 17083 17092
refl 17081
law 17094
subst 17093 55 1 3219 17095
subst 17084 17085 16948 17091 17096
spec 14910 1 14911
spec 14909 16744 17098
subst 17079 17081 16948 17097 17099
refl 17076
law 17101
subst 17078 17071 16948 17100 17102
+ 1 17073
= 17074 17104
refl 17072
law 17106
subst 17105 55 1 3219 17107
subst 17075 17076 16949 17103 17108
spec 14909 16948 17098
subst 17070 17072 16949 17109 17110
refl 17067
law 17112
subst 17069 17062 16949 17111 17113
+ 1 17064
= 17065 17115
refl 17063
law 17117
subst 17116 15560 51 15575 17118
subst 17066 17067 16950 17114 17119
spec 15582 16949 15583
subst 17061 17063 16950 17120 17121
refl 17012
law 17123
subst 17060 17010 16950 17122 17124
subst 17016 17017 16958 17058 17125
spec 3683 1 3684
spec 3682 16950 17127
subst 16956 17012 16958 17126 17128
subst 16956 16958 16759 17009 17129
* 245 16761
* 3679 16764
= 17132 3680
= 16764 1
* 245 245
* 3679 3679
= 17136 1
+ 245 16948
spec 15450 16948 16013
* 1 245
+ 15580 17140
* 51 3679
* 5 3679
+ 17142 17143
= 17144 1
+ 245 17140
+ 3679 17143
= 17147 15449
= 17143 1
+ 52 16744
+ 13542 862
+ 1 862
= 17151 17152
refl 17150
law 17154
subst 17153 52 1 13604 17155
spec 13611 1 13612
subst 17149 17150 16948 17156 17157
refl 17146
law 17159
subst 17148 17140 16948 17158 17160
+ 1 17143
= 17144 17162
= 17142 1
+ 15560 250
= 17165 1
+ 51 55
+ 51 250
= 17168 245
refl 17167
law 17170
subst 17169 55 1 3219 17171
+ 1 250
= 17165 17173
refl 15581
law 17175
subst 17174 15560 51 15575 17176
subst 17166 17167 245 17172 17177
spec 15582 1 15583
subst 17164 15581 245 17178 17179
refl 17141
law 17181
subst 17163 15580 245 17180 17182
subst 17145 17146 17138 17161 17183
spec 3682 245 17127
subst 17137 17141 17138 17184 17185
subst 17137 17138 16950 17139 17186
* 245 203
* 3679 6
= 17189 3680
refl 17188
law 17191
subst 17190 203 245 16034 17192
* 1 6
= 16764 17194
refl 16761
law 17196
subst 17195 203 245 16034 17197
subst 17134 17188 17135 17193 17198
subst 17134 17135 16950 17187 17199
refl 17131
law 17201
subst 17133 16761 16950 17200 17202
* 1 16764
= 16765 17204
refl 16762
law 17206
subst 17205 203 245 16034 17207
subst 16947 17131 16951 17203 17208
subst 16947 16951 16759 17130 17209
refl 16763
law 17211
subst 16946 16762 16759 17210 17212
subst 16768 16928 16769 16945 17213
subst 16768 16769 16760 16927 17214
subst 16767 16763 16760 17215 17212
+ 51 245
+ 51 16948
* 17217 17218
+ 51 3679
+ 51 16952
* 17220 17221
= 17222 1
+ 1 16957
+ 51 17224
+ 17218 17225
+ 5 16959
+ 51 17227
+ 17221 17228
= 17229 1
+ 16948 17225
+ 51 17231
+ 16952 17228
+ 51 17233
= 17234 245
= 17233 1
+ 16744 17225
+ 1 17237
+ 862 17228
+ 5 17239
= 17240 8
= 17239 1
+ 16744 17224
+ 51 17243
+ 862 17227
+ 51 17245
= 17246 245
= 17245 1
spec 16981 16957 16982
subst 17248 16975 16757 16986 17249
refl 17244
law 17251
subst 17247 17243 16757 17250 17252
spec 16817 17224 16824
subst 17242 17244 16785 17253 17254
refl 17238
law 17256
subst 17241 17237 16785 17255 17257
spec 16988 17225 16989
subst 17236 17238 16786 17258 17259
subst 17236 16786 16759 16787 17260
refl 17232
law 17262
subst 17235 17231 16759 17261 17263
+ 17221 1
+ 51 16987
= 17265 17266
spec 15451 16948 15452
spec 17267 17225 17268
subst 17230 17232 16760 17264 17269
* 51 17218
* 245 17218
+ 17271 17272
* 51 17221
* 3679 17221
+ 17274 17275
= 17276 1
+ 17218 17272
+ 17221 17275
= 17279 17265
= 17275 1
+ 1 16753
+ 17218 17282
+ 5 16770
+ 17221 17284
= 17285 1
+ 16948 17282
+ 51 17287
+ 16952 17284
+ 51 17289
= 17290 245
= 17289 1
+ 16744 17282
+ 1 17293
+ 862 17284
+ 5 17295
= 17296 8
spec 16981 16753 16982
refl 17294
law 17299
subst 17297 17293 16957 17298 17300
spec 16988 17282 16989
subst 17292 17294 17224 17301 17302
refl 17288
law 17304
subst 17291 17287 17224 17303 17305
spec 17267 17282 17268
subst 17286 17288 17225 17306 17307
* 1 17218
+ 17271 17309
* 5 17221
+ 17274 17311
= 17312 1
+ 17218 17309
+ 17221 17311
= 17315 17265
= 17311 1
+ 52 17030
+ 13542 17032
= 17319 1
+ 1 17030
+ 5 17032
= 17322 8
refl 17321
law 17324
subst 17323 17030 16753 17039 17325
+ 1 17032
= 17319 17327
refl 17318
law 17329
subst 17328 52 1 13604 17330
subst 17320 17321 17282 17326 17331
spec 13611 16948 13612
subst 17317 17318 17282 17332 17333
refl 17314
law 17335
subst 17316 17309 17282 17334 17336
+ 1 17311
= 17312 17338
= 17274 1
+ 15560 17071
+ 15560 17073
= 17342 1
+ 51 17071
+ 51 17073
= 17345 245
refl 17344
law 17347
subst 17346 17071 16948 17100 17348
= 17342 17104
refl 17341
law 17351
subst 17350 15560 51 15575 17352
subst 17343 17344 17218 17349 17353
spec 15582 16948 15583
subst 17340 17341 17218 17354 17355
refl 17310
law 17357
subst 17339 17271 17218 17356 17358
subst 17313 17314 17283 17337 17359
spec 3682 17218 17127
subst 17281 17310 17283 17360 17361
subst 17281 17283 17225 17308 17362
refl 17278
law 17364
subst 17280 17272 17225 17363 17365
+ 1 17275
= 17276 17367
refl 17273
law 17369
subst 17368 17271 17218 17356 17370
subst 17277 17278 17226 17366 17371
* 17220 1
+ 55 3680
= 17373 17374
spec 3683 245 3684
spec 17375 17218 17376
subst 17223 17273 17226 17372 17377
subst 17223 17226 16760 17270 17378
* 203 1
s 17380
* 17217 17381
* 17220 16750
= 17383 17373
= 16750 1
+ 16948 51
+ 16952 51
= 17387 1
+ 51 16744
+ 1 17389
spec 14942 16744 14944
+ 16744 51
+ 1 17392
+ 862 51
+ 5 17394
= 17395 8
= 16815 17152
spec 15 16744 2014
spec 17397 51 17398
refl 17393
law 17400
subst 17396 17392 17389 17399 17401
spec 16988 51 16989
subst 17388 17393 17390 17402 17403
subst 17388 17390 17218 17391 17404
s 16948
= 1 17387
+ 16948 0
s 17408
+ 16952 0
s 17410
= 17411 203
add0 16948
law 17413
refl 17409
law 17415
subst 17412 17408 16948 17414 17416
addS 16948 0
law 17418
subst 17388 17409 17406 17417 17419
refl 17386
law 17421
subst 17407 17386 17406 17420 17422
= 16750 203
= 16749 1
* 245 1
* 3679 5
= 17427 1
+ 55 16744
+ 250 862
= 17430 17152
refl 17429
law 17432
subst 17431 55 1 3219 17433
spec 3682 1 17127
subst 17428 17429 16948 17434 17435
= 16749 64
refl 17380
law 17438
subst 17437 203 245 16034 17439
subst 17425 17426 16948 17436 17440
refl 17381
law 17442
subst 17424 17380 16948 17441 17443
subst 17385 17406 17386 17423 17444
subst 17385 17386 17218 17405 17445
refl 17382
law 17447
subst 17384 17381 17218 17446 17448
* 1 16750
= 16751 17450
s 203
= 10523 1
+ 245 51
+ 3679 51
= 17455 1
+ 51 3516
+ 51 15989
= 17458 245
refl 17457
law 17460
subst 17459 3516 245 16018 17461
spec 15450 51 16013
subst 17456 17457 17217 17462 17463
s 245
= 1 17455
+ 245 0
s 17467
+ 3679 0
s 17469
= 17470 203
add0 245
law 17472
refl 17468
law 17474
subst 17471 17467 245 17473 17475
addS 245 0
law 17477
subst 17456 17468 17465 17476 17478
refl 17454
law 17480
subst 17466 17454 17465 17479 17481
= 10523 203
refl 17452
law 17484
subst 17483 203 245 16034 17485
subst 17453 17465 17454 17482 17486
subst 17453 17454 17217 17464 17487
* 17452 17381
refl 17489
law 17490
subst 17451 17452 17217 17488 17491
subst 16752 17382 17219 17449 17492
subst 16752 17219 16760 17379 17493
subst 16752 16760 16763 17216 17494
subst 16747 203 5 16748 17495
mp 16740 16741 17496
intro 17497
mp 16737 2014 17498
intro 17499
gen 17500
mp 206 16731 17501
intro 17502
dne 17503
intro 17504
gen 17505
mp 870 16729 17506
intro 17507
imp 850 89
all 17509
= 12196 17
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 1116 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
* 203 5
spec 693 17521 2014
spec 17520 17 17522
imp 1124 89
all 17524
imp 17525 89
spec 17524 1 2014
imp 12203 1124
* 898 1
+ 17529 5
= 17530 265
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 10005 17535
imp 17536 89
imp 17537 10014
all 17538
= 843 285
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 275 17544
imp 17545 89
= 285 277
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
imp 275 17551
imp 17552 89
imp 17546 17553
all 17554
all 17555
spec 854 122 2014
spec 17556 17 17557
spec 17539 5 17558
spec 17528 1 17559
mp 850 17560 2014
mp 284 17527 17561
intro 17562
mp 17526 2014 17563
intro 17564
gen 17565
mp 17510 17523 17566
intro 17567
dne 17568
gen 17569
gen 17570
gen 17571
mp 861 17508 17572
intro 17573
mp 849 2014 12342
intro 17575
dne 17576
mp 275 2014 17577
mp 847 2014 2014
intro 17579
intro 17580
mp 849 2014 17581
intro 17582
dne 17583
spec 977 1 2014
= 1 12355
subst 17586 843 137 2014 12363
subst 6447 843 277 12364 17587
mp 278 17585 17588
intro 17589
mp 979 2014 17590
intro 17591
gen 17592
mp 846 17584 17593
intro 17594
dne 17595
mp 281 17578 17596
intro 17597
intro 17598
gen 17599
gen 17600
gen 17601
gen 17602
mp 855 17574 17603
intro 17604
= 8 309
imp 17606 89
all 17607
imp 17608 89
imp 17609 827
imp 541 17610
all 17611
imp 17612 831
imp 17613 89
imp 17614 89
imp 541 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
imp 839 17620
all 17621
imp 1696 827
imp 541 17623
all 17624
imp 17625 210
imp 17626 89
imp 17627 89
imp 541 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
ind 839
imp 1696 235
imp 541 17635
all 17636
imp 112 89
imp 17637 17638
imp 17639 89
imp 17640 89
imp 675 17641
imp 17642 89
spec 17631 203 2014
mp 675 2014 15957
= 245 0
imp 17646 89
all 17647
imp 17648 89
spec 191 0 2014
spec 3796 1 3797
spec 3795 0 17651
mp 541 17652 2014
mp 1696 17653 2014
mp 17649 17650 17654
intro 17655
dne 17656
intro 17657
intro 17658
gen 17659
mp 17637 2014 17660
mp 112 17661 12178
intro 17662
mp 17640 17645 17663
intro 17664
mp 17643 17644 17665
intro 17666
mp 17633 17634 17667
= 8 311
imp 17669 89
all 17670
imp 17671 89
imp 17672 827
imp 541 17673
all 17674
imp 1135 89
imp 17675 17676
imp 17677 89
imp 17678 89
imp 541 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
* 5 178
= 245 17685
imp 17686 89
all 17687
imp 17688 89
* 17 309
= 59 17690
imp 17691 89
all 17692
imp 17693 89
imp 17609 17694
imp 541 17695
all 17696
= 123 17685
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
imp 17697 17702
imp 17703 89
imp 17704 89
imp 17689 17705
imp 17706 89
spec 17682 17194 2014
spec 796 1 2014
spec 795 6 17709
mp 541 17710 2014
spec 675 5 2014
mp 6742 17711 17712
mp 17689 2014 17713
imp 1898 89
= 70 122
imp 17716 89
all 17717
imp 17718 89
= 70 158
imp 17720 89
all 17721
imp 17722 89
imp 17719 17723
spec 808 1 2014
spec 807 5 17725
spec 17724 178 17726
imp 885 933
imp 541 17728
spec 17729 1 2014
mp 541 17730 2014
spec 810 17 15287
spec 219 178 12890
mp 17609 17733 2014
mp 17715 17734 2014
mp 680 17732 17735
mp 823 17731 17736
mp 827 17727 17737
mp 17694 2014 17738
intro 17739
= 64 17685
spec 17692 5 2014
= 3688 17690
subst 1864 1 178 2014 3306
* 1 309
= 681 17745
spec 66 178 2014
spec 17746 5 17747
subst 17743 178 1 17744 17748
mp 17741 17742 17749
intro 17750
mp 17694 2014 17751
intro 17752
mp 17715 17740 17753
intro 17754
dne 17755
intro 17756
intro 17757
gen 17758
mp 17697 2014 17759
= 8 17685
imp 17761 89
all 17762
imp 17763 89
spec 6013 1 6014
spec 4837 17194 17765
mp 131 17766 2014
spec 818 1 2014
spec 817 6 17768
mp 6742 17769 17712
mp 17764 17767 17770
mp 17701 17760 17771
intro 17772
mp 17704 17714 17773
intro 17774
mp 17707 17708 17775
intro 17776
intro 17777
mp 131 2014 2014
intro 17779
intro 17780
mp 832 2014 17781
intro 17782
dne 17783
mp 131 17778 17784
intro 17785
mp 830 2014 2014
intro 17787
intro 17788
mp 832 2014 17789
intro 17790
dne 17791
mp 830 17786 17792
intro 17793
mp 833 2014 2014
intro 17795
intro 17796
mp 835 2014 17797
intro 17798
dne 17799
mp 833 17794 17800
intro 17801
mp 835 2014 2727
intro 17803
dne 17804
mp 541 17802 17805
intro 17806
mp 836 17807 2014
mp 17684 2014 17808
intro 17809
gen 17810
mp 838 2014 17811
intro 17812
dne 17813
intro 17814
gen 17815
mp 17622 17668 17816
gen 17817
mp 841 17605 17818
intro 17819
+ 13545 1
= 17821 69
imp 17822 89
all 17823
imp 17824 89
= 25 13545
imp 17826 89
all 17827
imp 17828 89
= 123 14333
imp 17830 89
all 17831
imp 17832 89
+ 14333 1
= 17834 5
imp 17835 89
all 17836
imp 17837 89
imp 17838 131
imp 17833 17839
spec 4838 13542 4839
spec 17840 59 17841
= 5 13542
spec 12893 13542 12894
= 1 13545
refl 13542
law 17846
subst 17845 13542 5 13568 17847
mp 17843 17844 17848
mp 17829 17842 17849
= 17834 158
imp 17851 89
all 17852
imp 17853 89
imp 541 17854
imp 4894 17855
= 157 1316
imp 17857 89
all 17858
imp 17859 89
imp 118 17860
imp 4898 17861
all 17862
= 3158 158
imp 17864 89
all 17865
imp 17866 89
imp 118 17867
imp 6438 17868
all 17869
all 17870
spec 167 5 2014
spec 17871 5 17872
spec 17863 51 17873
spec 17856 1 17874
mp 11533 17875 11535
mp 541 17876 2014
mp 17825 17850 17877
intro 17878
gen 17879
gen 17880
mp 819 17820 17881
intro 17882
+ 15991 1
= 17884 15989
imp 17885 89
all 17886
imp 17887 89
= 5350 18
imp 17889 89
all 17890
imp 17891 89
imp 17892 4835
all 17893
spec 176 5 2014
spec 17894 1 17895
spec 174 51 17896
= 179 15989
imp 17898 89
all 17899
imp 17900 89
= 17884 178
imp 17902 89
all 17903
imp 17904 89
+ 3691 1
= 17906 309
imp 17907 89
all 17908
imp 17909 89
= 17906 5
imp 17911 89
all 17912
imp 17913 89
imp 4672 17914
imp 17910 17915
+ 3696 1
= 17917 17
imp 17918 89
all 17919
imp 17920 89
= 17917 5
imp 17922 89
all 17923
imp 17924 89
imp 118 17925
imp 17921 17926
all 17927
spec 135 15989 2014
spec 17928 6 17929
spec 17916 3516 17930
= 15989 6
imp 15993 17914
spec 120 15989 2014
spec 17933 6 17934
refl 6
law 17936
subst 1898 6 3679 16006 17937
subst 15993 3679 6 17938 15990
mp 17932 17935 17939
mp 17905 17931 17940
= 7 15989
imp 17942 89
all 17943
imp 17944 89
imp 196 4672
imp 6455 17946
spec 4681 203 4682
spec 17947 3516 17948
mp 183 17949 2014
= 203 3516
imp 16016 196
spec 120 203 2014
spec 17952 3516 17953
subst 16019 3516 245 16018 16032
subst 16016 245 3516 17955 16034
mp 17951 17954 17956
mp 17945 17950 17957
mp 17901 17941 17958
mp 17888 17897 17959
intro 17960
gen 17961
gen 17962
mp 812 17883 17963
intro 17964
= 1318 475
imp 17966 89
all 17967
imp 17968 89
* 122 64
= 17970 69
spec 17967 64 2014
* 137 8470
= 17973 1
* 358 5
* 1316 17
= 17976 3688
refl 17975
law 17978
subst 17977 358 17 2014 17979
= 1 17976
spec 14817 1 14818
spec 8423 5 17982
subst 17981 17975 17970 17983 17979
subst 17974 17975 69 17980 17984
mp 17971 17972 17985
intro 17986
mp 17969 2014 17987
intro 17988
gen 17989
mp 800 2014 17990
intro 17991
dne 17992
intro 17993
gen 17994
gen 17995
gen 17996
mp 809 17965 17997
intro 17998
+ 15560 1
= 18000 69
imp 18001 89
all 18002
imp 18003 89
= 245 15560
imp 18005 89
all 18006
imp 18007 89
= 18000 5
imp 18009 89
all 18010
imp 18011 89
imp 18012 541
imp 18008 18013
spec 3796 15560 3797
spec 18014 59 18015
= 51 15560
= 51 1
imp 18018 541
spec 120 51 2014
spec 18019 15560 18020
= 1 15560
refl 15560
law 18023
subst 18022 15560 51 15575 18024
mp 18017 18021 18025
mp 18008 18016 18026
= 18000 158
imp 18028 89
all 18029
imp 18030 89
imp 541 18031
imp 470 18032
= 13086 1316
imp 18034 89
all 18035
imp 18036 89
imp 118 18037
imp 881 18038
all 18039
spec 13101 5 13102
spec 18040 51 18041
spec 18033 1 18042
mp 249 18043 2014
mp 541 18044 2014
mp 18004 18027 18045
intro 18046
intro 18047
gen 18048
gen 18049
mp 797 17999 18050
intro 18051
= 51 257
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 255 18057
imp 18058 89
= 51 277
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 275 18064
imp 18065 89
s 14605
+ 18067 1
= 18068 291
imp 18069 89
all 18070
imp 18071 89
+ 296 14605
= 51 18073
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 18072 18078
imp 18079 89
imp 18066 18080
imp 757 18081
all 18082
all 18083
imp 18059 89
imp 18084 18085
imp 18086 89
imp 18087 89
imp 18059 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
spec 786 51 2014
s 15560
= 227 18095
imp 18096 89
all 18097
imp 18098 89
* 1 18095
+ 18100 51
= 51 18101
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 18099 18106
imp 18107 89
* 178 51
s 18109
= 7 18110
imp 18111 89
all 18112
imp 18113 89
* 1 18110
+ 18115 5
= 51 18116
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18114 18121
imp 18122 89
+ 3524 1
* 289 51
s 18125
= 18124 18126
imp 18127 89
all 18128
imp 18129 89
* 1 18126
+ 18131 3506
= 51 18132
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
imp 18130 18137
imp 18138 89
imp 18123 18139
imp 757 18140
all 18141
all 18142
imp 18108 89
imp 18143 18144
imp 18145 89
imp 18146 89
imp 18108 18147
imp 18148 89
spec 18091 51 2014
+ 226 0
= 18151 18095
spec 18097 0 2014
= 18151 1
+ 51 51
= 1 18095
= 18095 1
= 1 18155
= 18155 1
+ 51 0
s 18160
= 18161 203
add0 51
law 18163
refl 18161
law 18165
subst 18162 18160 51 18164 18166
addS 51 0
law 18168
subst 18159 18161 226 18167 18169
refl 18155
law 18171
subst 18158 18155 226 18170 18172
= 18095 203
refl 18095
law 18175
subst 18174 15560 51 15575 18176
subst 18157 226 18155 18173 18177
subst 18156 18095 18155 18178 18176
+ 18155 0
add0 18155
law 18181
= 18151 3200
refl 18151
law 18184
subst 18183 226 18155 18173 18185
subst 18154 18180 18155 18182 18186
subst 18154 18155 18095 18179 18187
mp 18152 18153 18188
intro 18189
mp 18099 2014 18190
* 0 18095
+ 18192 51
= 51 18193
spec 18103 0 2014
= 1 18193
= 18193 1
+ 0 51
spec 3 51 2014
= 18193 3516
= 18192 1
* 0 18155
spec 49 18155 2014
= 18192 48
refl 18192
law 18205
subst 18204 18095 18155 18178 18206
subst 18201 18202 0 18203 18207
refl 18193
law 18209
subst 18200 18192 0 18208 18210
subst 18197 18198 51 18199 18211
subst 18196 18193 51 18212 18210
mp 18194 18195 18213
intro 18214
mp 18105 18191 18215
intro 18216
mp 18108 2014 18217
mp 18143 2014 11592
mp 18108 18219 18217
intro 18220
mp 18146 18218 18221
intro 18222
mp 18149 18150 18223
intro 18224
mp 18093 18094 18225
intro 18226
gen 18227
mp 789 18052 18228
intro 18229
imp 725 89
all 18231
imp 18232 89
imp 6124 89
all 18234
imp 18235 89
spec 18234 1 2014
imp 635 6124
imp 1650 6150
all 18239
imp 6230 6165
all 18241
all 18242
spec 729 122 2014
spec 18243 17 18244
spec 18240 5 18245
spec 18238 1 18246
mp 703 18247 2014
mp 725 18237 18248
intro 18249
mp 18236 2014 18250
intro 18251
gen 18252
mp 705 2014 18253
intro 18254
dne 18255
mp 18233 2014 18256
intro 18257
gen 18258
mp 708 6663 18259
intro 18260
dne 18261
mp 751 2014 18262
intro 18263
= 5 5
imp 201 18265
+ 59 17
= 18267 17
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
imp 196 18272
imp 18273 89
imp 541 18274
imp 18275 89
imp 18266 18276
imp 18277 89
spec 749 5 2014
intro 7531
mp 18266 2014 18280
mp 18275 18281 6725
intro 18282
mp 18278 18279 18283
intro 18284
mp 751 2014 18285
intro 18286
mp 202 18264 18287
intro 18288
dne 18289
gen 18290
gen 18291
mp 753 18230 18292
intro 18293
mp 713 2014 6761
mp 698 2014 6755
spec 716 5 2014
mp 702 2014 6245
intro 18298
dne 18299
mp 700 18297 18300
intro 18301
mp 718 18296 18302
intro 18303
intro 18304
mp 722 18295 18305
intro 18306
intro 18307
gen 18308
gen 18309
gen 18310
gen 18311
mp 730 18294 18312
intro 18313
imp 1849 89
all 18315
imp 18316 89
imp 6062 89
all 18318
imp 18319 89
+ 6471 5
= 18321 137
imp 18322 89
all 18323
imp 18324 89
imp 18325 89
imp 1827 18326
imp 18327 89
imp 18328 89
all 18329
spec 693 1 2014
spec 692 17 18331
+ 3471 1
= 18333 339
imp 18334 89
imp 2193 18335
imp 18336 89
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
all 18341
imp 18342 89
+ 312 1
= 18344 265
imp 18345 89
imp 2490 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
spec 18352 1 2014
imp 1086 18323
imp 18356 89
spec 18338 5 2014
mp 18322 12548 2014
intro 18359
mp 18357 18358 18360
intro 18361
mp 18340 18355 18362
intro 18363
mp 18354 2014 18364
intro 18365
gen 18366
mp 18324 2014 18367
intro 18368
dne 18369
intro 18370
mp 18325 2014 2014
intro 18372
intro 18373
mp 18327 2014 18374
intro 18375
dne 18376
mp 18325 18371 18377
intro 18378
mp 18327 2014 2712
intro 18380
dne 18381
mp 1827 18379 18382
intro 18383
mp 18328 18384 2014
mp 18343 2014 18385
intro 18386
gen 18387
mp 18330 18332 18388
intro 18389
dne 18390
subst 18320 203 5 16748 18391
mp 18317 2014 18392
intro 18393
gen 18394
mp 206 16731 18395
intro 18396
dne 18397
intro 18398
gen 18399
gen 18400
mp 712 18314 18401
intro 18402
= 682 178
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
imp 680 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 692 18413
all 18414
= 18321 0
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
imp 1827 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
ind 692
+ 58 0
= 18427 0
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
imp 675 18432
imp 18433 89
spec 18423 0 2014
* 203 0
+ 18436 0
= 18437 0
spec 18429 0 2014
* 6 0
+ 18440 0
= 18441 1
mul0 203
law 18443
add0 18436
law 18445
subst 18442 18436 0 18444 18446
mp 18438 18439 18447
intro 18448
mp 18431 17645 18449
intro 18450
mp 18434 18435 18451
intro 18452
mp 18425 18426 18453
= 4491 309
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 2193 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
mp 686 2014 2014
intro 18465
intro 18466
mp 688 2014 18467
intro 18468
dne 18469
+ 343 5
= 18471 311
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 2490 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
= 6 309
imp 18482 89
= 10223 311
imp 18484 89
all 18485
imp 18486 89
+ 1071 178
= 18488 309
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
imp 18487 18493
imp 18494 89
spec 18479 6 2014
imp 15988 89
= 10228 5
imp 18498 89
all 18499
imp 18500 89
imp 18497 18501
imp 4672 18502
spec 220 6 2014
spec 18503 309 18504
mp 11541 18505 2014
mp 18483 18506 2014
mp 18487 2014 18507
+ 681 6
= 18509 178
spec 18490 1 2014
+ 312 178
= 18512 1
s 682
s 12385
= 18515 203
refl 18514
law 18517
subst 18516 682 17 2014 18518
addS 681 5
law 18520
subst 18513 18514 178 18519 18521
mp 18510 18511 18522
intro 18523
mp 18492 18508 18524
intro 18525
mp 18495 18496 18526
intro 18527
mp 18481 2014 18528
intro 18529
+ 1071 0
= 18531 309
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
imp 4490 18536
imp 18537 89
spec 18479 0 2014
spec 675 122 2014
mp 4490 2014 18540
* 309 203
+ 18542 0
= 18543 178
spec 18533 203 2014
+ 12795 0
= 18546 1
+ 681 309
= 12641 1
+ 64 1
+ 64 178
= 18550 18551
subst 1898 6 309 2014 17937
refl 309
law 18554
subst 2648 309 6 18553 18555
+ 58 6
refl 18557
law 18558
subst 18552 6 309 18556 18559
subst 18549 18509 178 18522 18560
mulS 309 1
law 18562
add0 18542
law 18564
subst 18547 18542 18548 18563 18565
subst 18547 18548 178 18561 18566
mp 18544 18545 18567
intro 18568
mp 18535 18541 18569
intro 18570
mp 18538 18539 18571
intro 18572
mp 18481 2014 18573
intro 18574
mp 18483 18530 18575
intro 18576
dne 18577
mp 18481 2014 18578
intro 18579
gen 18580
mp 685 18470 18581
intro 18582
dne 18583
intro 18584
mp 688 2014 4383
intro 18586
dne 18587
mp 680 18585 18588
mp 18464 2014 18589
intro 18590
gen 18591
mp 691 2014 18592
intro 18593
dne 18594
intro 18595
gen 18596
mp 18415 18454 18597
gen 18598
mp 694 18403 18599
intro 18600
gen 6748
mp 676 18601 18602
intro 18603
spec 208 1 2014
mp 202 18605 6723
intro 18606
gen 18607
mp 671 18604 18608
intro 18609
spec 375 1 2014
intro 18611
intro 18612
intro 18613
gen 18614
mp 669 18610 18615
intro 18616
spec 4681 1 4682
spec 4745 5 18618
spec 10504 1 10505
mp 118 18620 2014
mp 197 18621 2014
mp 196 18619 18622
mp 214 18623 2014
mp 4770 4771 18624
intro 18625
dne 18626
intro 18627
intro 18628
gen 18629
gen 18630
mp 225 18617 18631
intro 18632
mp 202 18605 2014
spec 1874 1 2014
+ 311 5
= 18636 1
= 1 143
refl 145
law 18639
subst 18638 145 17 2014 18640
subst 453 17 145 18641 3213
= 18636 138
+ 51 4688
+ 122 203
+ 137 6
= 1 18646
= 18646 1
+ 122 245
+ 137 3679
= 18650 1
+ 51 123
+ 51 4904
= 18653 245
spec 3693 1 3694
refl 18652
law 18656
subst 18654 123 4688 18655 18657
+ 137 245
+ 51 138
= 18659 18660
spec 13934 51 13935
spec 18661 1 18662
subst 18651 18652 18644 18658 18663
= 18646 138
refl 18645
law 18666
subst 18665 203 245 16034 18667
subst 18648 18649 18644 18664 18668
subst 18647 18645 18644 18669 18667
+ 3655 1
+ 3657 5
= 18672 1
+ 3657 1
= 18674 18660
spec 15451 122 15452
spec 18675 1 18676
subst 18673 18652 18644 18658 18677
= 18636 13
refl 310
law 18680
subst 18679 309 3655 3715 18681
subst 18637 18671 18644 18678 18682
subst 18637 18644 18645 18670 18683
subst 18643 203 5 16748 18684
subst 18637 145 17 18642 18685
mp 4740 18635 18686
intro 18687
mp 1876 2014 18688
intro 18689
gen 18690
mp 206 18634 18691
intro 18692
dne 18693
mp 4743 2014 18694
intro 18695
= 122 123
subst 18697 0 1 3307 5034
subst 3082 25 5 2014 18698
mp 37 2014 18699
intro 18700
dne 18701
mp 4743 2014 18702
intro 18703
mp 202 18696 18704
intro 18705
dne 18706
mp 4743 2014 18707
intro 18708
gen 18709
mp 117 2014 18710
intro 18711
dne 18712
intro 18713
intro 18714
gen 18715
gen 18716
mp 221 18633 18717
intro 18718
imp 196 89
= 8 178
imp 18721 89
all 18722
imp 18723 89
imp 18720 18724
all 18725
imp 216 18726
all 18727
imp 107 89
imp 18729 1696
all 18730
ind 216
mp 107 2014 3268
intro 18733
dne 18734
intro 18735
gen 18736
mp 18731 18732 18737
= 25 309
imp 18739 89
all 18740
imp 18741 89
spec 185 1 2014
spec 184 17 18743
imp 17676 885
spec 18745 1 2014
imp 1135 6418
spec 185 17 2014
spec 18747 1 18748
mp 131 18749 2014
subst 3006 203 5 16748 18750
mp 4743 2014 18751
intro 18752
mp 831 18746 18753
mp 823 18744 18754
subst 17672 203 5 16748 18755
mp 18742 2014 18756
intro 18757
gen 18758
mp 206 18634 18759
intro 18760
dne 18761
mp 18724 2014 18762
intro 18763
spec 107 6 2014
subst 17609 0 1 3307 18765
mp 18724 2014 18766
intro 18767
mp 202 18764 18768
intro 18769
dne 18770
intro 18771
gen 18772
intro 18773
gen 18774
mp 18728 18738 18775
mp 217 18719 18776
intro 18777
= 203 0
imp 18779 89
= 6 203
imp 18781 89
all 18782
imp 18783 89
imp 18780 18784
imp 208 18785
all 18786
imp 6703 89
= 0 203
imp 18789 89
all 18790
imp 18791 89
imp 18788 18792
ind 208
mp 6703 2014 3316
intro 18795
dne 18796
intro 18797
mp 18793 18794 18798
= 203 203
spec 18782 1 2014
refl 203
law 18802
mp 18800 18801 18803
intro 18804
intro 18805
intro 18806
gen 18807
mp 18787 18799 18808
mp 209 18778 18809
intro 18810
mp 196 18619 2014
spec 120 1 2014
spec 119 5 18813
subst 731 5 1 2014 7531
mp 1864 18814 18815
mp 214 18812 18816
mp 4770 4771 18817
intro 18818
intro 18819
gen 18820
gen 18821
mp 200 18811 18822
intro 18823
nz 1
law 18825
+ 5 203
= 18827 5150
+ 1 6
= 18829 3200
= 6 0
imp 18830 18831
+ 1 178
= 18833 13
= 178 5
imp 18834 18835
all 18836
spec 46 203 2014
spec 18837 0 18838
spec 18832 5 18839
+ 17 6
= 18841 1
subst 15972 5 5150 5156 2014
+ 17 3679
= 18844 1
+ 17 245
= 18846 15982
spec 13783 51 13784
spec 18847 1 18848
subst 18845 14941 15969 15980 18849
= 18841 25
refl 18827
law 18852
subst 18851 203 245 16034 18853
subst 18842 14940 15969 18850 18854
subst 18842 15969 7 16011 18855
subst 18842 7 5150 18843 18856
mp 18828 18840 18857
mp 18779 18826 18858
mp 89 2014 18859
intro 18860
gen 18861
mp 189 2014 18862
intro 18863
dne 18864
intro 18865
gen 18866
mp 192 18824 18867
intro 18868
spec 6453 1 2014
+ 309 5
= 18871 203
subst 731 5 25 5006 7531
= 18871 1
+ 51 42
s 25
s 145
= 1 18877
= 18877 1
+ 42 51
+ 1775 51
= 18881 1
+ 1 15973
spec 14942 17 14944
+ 1 15991
+ 5 3691
= 18886 8
refl 18885
law 18888
subst 18887 15991 15973 16394 18889
= 4772 13781
spec 22 17 13492
spec 18891 51 18892
subst 18882 18885 18883 18890 18893
subst 18882 18883 18875 18884 18894
s 42
= 1 18881
+ 42 0
s 18898
+ 1775 0
s 18900
= 18901 203
add0 42
law 18903
refl 18899
law 18905
subst 18902 18898 42 18904 18906
addS 42 0
law 18908
subst 18882 18899 18896 18907 18909
refl 18880
law 18911
subst 18897 18880 18896 18910 18912
= 18877 203
refl 18876
law 18915
subst 18914 25 42 4691 18916
subst 18879 18896 18880 18913 18917
subst 18879 18880 18875 18895 18918
subst 18878 18876 18875 18919 18916
+ 3655 5
= 18921 1
+ 51 145
= 18923 245
refl 15982
law 18925
subst 18924 25 42 4691 18926
= 18671 18652
spec 15451 17 15452
spec 18928 1 18929
subst 18922 15982 18875 18927 18930
= 18871 13
refl 179
law 18933
subst 18932 178 15973 16407 18934
subst 18874 15981 18875 18931 18935
subst 18874 18875 18876 18920 18936
subst 18872 25 5 18873 18937
mp 180 18870 18938
intro 18939
mp 6455 2014 18940
intro 18941
gen 18942
mp 117 2014 18943
intro 18944
dne 18945
intro 18946
gen 18947
gen 18948
mp 186 18869 18949
intro 18950
spec 140 1 2014
+ 123 5
= 18953 18
= 5350 123
= 4904 122
imp 18955 18956
= 4916 8
= 4915 5
imp 18958 18959
all 18960
spec 40 123 2014
spec 18961 17 18962
spec 18957 5 18963
+ 4904 17
= 18965 1
+ 1 1775
+ 143 5
= 1 18968
= 18968 1
+ 1724 5
= 18971 1
+ 5 4688
spec 32 122 13799
+ 17 4904
= 18975 25
refl 13781
law 18977
subst 18976 123 4688 18655 18978
+ 17 138
= 4781 18980
spec 13451 122 13452
spec 18981 1 18982
subst 18972 13781 18973 18979 18983
subst 18972 18973 18967 18974 18984
= 18968 13
refl 169
law 18987
subst 18986 145 1775 9808 18988
subst 18970 4772 18967 18985 18989
subst 18969 169 18967 18990 18988
+ 4688 5
+ 4642 17
= 18993 1
+ 1 145
+ 5 143
= 18996 8
refl 18995
law 18998
subst 18997 145 1775 9808 18999
+ 4642 1
= 19001 5333
spec 22 122 13492
spec 19002 5 19003
subst 18994 18995 18967 19000 19004
= 18965 42
refl 18953
law 19007
subst 19006 123 4688 18655 19008
subst 18966 18992 18967 19005 19009
subst 18966 18967 169 18991 19010
subst 18966 169 18 2014 19011
mp 18954 18964 19012
mp 124 18952 19013
intro 19014
mp 142 2014 19015
intro 19016
gen 19017
mp 172 2014 19018
intro 19019
dne 19020
intro 19021
gen 19022
gen 19023
gen 19024
mp 177 18951 19025
intro 19026
= 3596 156
imp 19028 89
all 19029
imp 19030 89
= 3608 1481
imp 19032 89
all 19033
imp 19034 89
+ 3506 1318
+ 1481 19036
= 19037 156
spec 19033 19036 2014
+ 1447 64
+ 3457 19040
= 19041 1421
= 1 4924
refl 988
law 19044
subst 19043 988 137 2014 19045
subst 2084 137 988 19046 6574
* 4924 5
+ 1447 19048
+ 3457 19049
* 4924 1
= 19050 19051
= 1 4904
refl 123
law 19054
subst 19053 123 17 2014 19055
subst 453 17 123 19056 3213
= 19050 1
+ 3506 1245
+ 5318 19059
+ 64 19060
* 988 123
* 4924 4904
= 1 19063
= 19063 1
* 4649 4688
+ 17 265
* 19067 4642
= 19068 1
+ 64 3506
+ 5318 1245
+ 19070 19071
+ 8470 1447
+ 1340 8302
+ 19073 19074
= 19075 1
+ 3506 19071
+ 64 19077
+ 1447 19074
+ 8470 19079
= 19080 14174
+ 1447 5328
+ 1340 3511
= 19082 19083
spec 16449 5318 16450
spec 19084 1245 19085
refl 19078
law 19087
subst 19081 19077 19060 19086 19088
+ 19073 1
+ 8470 3511
= 19090 19091
spec 14280 3506 14281
spec 19092 19071 19093
subst 19076 19078 19061 19089 19094
* 5 4688
* 339 4688
+ 19096 19097
* 17 4642
* 265 4642
+ 19099 19100
= 19101 1
+ 19070 19097
+ 19073 19100
= 19104 19090
= 19100 1
+ 613 1481
+ 428 3457
= 19108 1
+ 5318 1481
+ 1340 3457
= 19111 5328
spec 5360 122 5361
refl 19110
law 19114
subst 19112 1481 1245 19113 19115
+ 1 3457
= 19108 19117
refl 19107
law 19119
subst 19118 613 5318 5362 19120
subst 19109 19110 19071 19116 19121
* 265 8
+ 428 430
= 19123 19124
spec 5937 1 5938
spec 19125 122 19126
subst 19106 19107 19071 19122 19127
refl 19103
law 19129
subst 19105 19097 19071 19128 19130
+ 1 19100
= 19101 19132
= 19099 1
+ 59 3506
+ 69 1447
= 19136 3512
refl 19135
law 19138
subst 19137 59 64 15496 19139
spec 13559 1 13560
spec 72 122 19141
subst 19134 19135 19070 19140 19142
refl 19098
law 19144
subst 19133 19096 19070 19143 19145
subst 19102 19103 19072 19131 19146
* 19067 1
+ 70 430
= 19148 19149
* 145 1
+ 358 59
= 19151 19152
all 19153
spec 80 5 2014
spec 19154 339 19155
spec 19150 4688 19156
subst 19069 19098 19072 19147 19157
subst 19069 19072 19061 19095 19158
* 4649 123
* 19067 4904
= 19161 19148
refl 19160
law 19163
subst 19162 123 4688 18655 19164
* 1 4904
= 19063 19166
spec 9592 5 9593
refl 19062
law 19169
subst 19167 988 4649 19168 19170
subst 19065 19160 19066 19165 19171
subst 19065 19066 19061 19159 19172
subst 19064 19062 19061 19173 19170
+ 5318 3506
+ 64 19175
+ 1245 19176
+ 1340 1447
+ 8470 19178
+ 8302 19179
= 19180 1
+ 1245 19175
+ 64 19182
+ 8302 19178
+ 8470 19184
= 19185 14174
= 19184 1
+ 1245 3506
+ 5318 19188
+ 8302 1447
+ 1340 19190
= 19191 5328
+ 8302 1
+ 1 8302
= 19193 19194
spec 15 1245 2014
spec 19195 3506 19196
refl 19189
law 19198
subst 19192 19188 19059 19197 19199
+ 8302 5328
+ 1340 19193
= 19201 19202
+ 9975 8
+ 9975 1
+ 5 19205
= 19204 19206
all 19207
spec 34 1245 2014
spec 19208 5318 19209
spec 19203 3506 19210
subst 19187 19189 19060 19200 19211
refl 19183
law 19213
subst 19186 19182 19060 19212 19214
+ 8302 14174
+ 8470 19193
= 19216 19217
spec 19208 64 19209
spec 19218 19175 19219
subst 19181 19183 19061 19215 19220
* 988 1
+ 3506 19222
+ 1245 19223
+ 8302 19049
= 19225 19193
= 19049 1
+ 64 5318
+ 3506 19228
+ 8470 1340
+ 1447 19230
= 19231 1
+ 3506 5318
+ 64 19233
+ 1447 1340
+ 8470 19235
= 19236 14174
spec 3513 5318 3514
refl 19234
law 19239
subst 19237 19233 19175 19238 19240
+ 1447 14174
= 19242 19091
spec 16449 64 16450
spec 19243 5318 19244
subst 19232 19234 19176 19241 19245
= 19049 3511
= 19048 1
* 4649 1
* 19067 5
= 19250 1
+ 59 613
+ 69 428
= 19253 1
+ 64 613
+ 8470 428
= 19256 14174
refl 19255
law 19258
subst 19257 613 5318 5362 19259
= 19253 5906
refl 19252
law 19262
subst 19261 59 64 15496 19263
subst 19254 19255 19228 19260 19264
spec 19150 1 19156
subst 19251 19252 19228 19265 19266
= 19048 64
refl 19222
law 19269
subst 19268 988 4649 19168 19270
subst 19248 19249 19228 19267 19271
refl 19223
law 19273
subst 19247 19222 19228 19272 19274
subst 19227 19229 19176 19246 19275
refl 19224
law 19277
subst 19226 19223 19176 19276 19278
+ 1 19049
= 19050 19280
+ 1481 19223
refl 19282
law 19283
subst 19281 1481 1245 19113 19284
subst 19058 19224 19177 19279 19285
subst 19058 19177 19061 19221 19286
subst 19058 19061 19062 19174 19287
subst 19052 123 17 19057 19288
subst 19042 988 137 19047 19289
mp 19038 19039 19290
intro 19291
mp 19035 2014 19292
intro 19293
gen 19294
mp 126 2014 19295
intro 19296
dne 19297
mp 19031 2014 19298
intro 19299
gen 19300
mp 141 2014 19301
intro 19302
dne 19303
intro 19304
intro 19305
gen 19306
gen 19307
gen 19308
gen 19309
mp 168 19027 19310
intro 19311
+ 339 122
+ 19313 1
= 19314 143
imp 19315 89
all 19316
imp 19317 89
+ 265 137
+ 19319 1
= 19320 19313
imp 19321 89
all 19322
imp 19323 89
+ 19313 8
= 19325 143
spec 19322 8 2014
+ 19319 18
= 19328 4688
= 19328 4925
= 19328 1
+ 5 5283
+ 1 19332
+ 988 123
+ 4924 4904
= 1 19335
= 19335 1
+ 4649 4688
+ 19067 4642
= 19339 1
+ 1 5283
+ 5 19341
spec 32 5283 13799
+ 339 4688
+ 5 19344
+ 265 4642
+ 17 19346
= 19347 25
= 19346 1
+ 1 19313
+ 5 19319
= 19351 8
spec 9592 122 9593
refl 19350
law 19354
subst 19352 19313 5283 19353 19355
+ 285 8
+ 5 2998
= 19357 19358
all 19359
spec 34 339 2014
spec 19360 1 19361
spec 9481 122 19362
subst 19349 19350 19341 19356 19363
refl 19345
law 19365
subst 19348 19344 19341 19364 19366
+ 19067 1
+ 17 2985
= 19368 19369
spec 13451 339 13452
spec 19370 4688 19371
subst 19340 19345 19342 19367 19372
subst 19340 19342 19333 19343 19373
+ 4649 123
+ 19067 4904
= 19376 19368
refl 19375
law 19378
subst 19377 123 4688 18655 19379
+ 1 4904
= 19335 19381
refl 19334
law 19383
subst 19382 988 4649 19168 19384
subst 19337 19375 19338 19380 19385
subst 19337 19338 19333 19374 19386
subst 19336 19334 19333 19387 19384
+ 5283 13
+ 5293 4739
= 19390 1
+ 1 4649
+ 122 19392
+ 5 19067
+ 137 19394
= 19395 1
+ 122 4649
+ 1 19397
+ 137 19067
+ 5 19399
= 19400 8
+ 137 25
= 19402 18980
spec 13934 5 13935
spec 19403 339 19404
refl 19398
law 19406
subst 19401 19397 19332 19405 19407
spec 5334 4649 13942
subst 19396 19398 19333 19408 19409
+ 339 13
+ 122 19411
+ 265 4739
+ 137 19413
= 19414 138
= 19413 1
+ 1 988
+ 5 4924
= 19418 8
refl 19417
law 19420
subst 19419 988 4649 19168 19421
spec 9481 5 19362
subst 19416 19417 19392 19422 19423
refl 19412
law 19425
subst 19415 19411 19392 19424 19426
+ 5293 1
+ 137 2985
= 19428 19429
= 5680 13931
all 19431
spec 23 122 2014
spec 19432 339 19433
spec 19430 13 19434
subst 19391 19412 19393 19427 19435
subst 19391 19393 19333 19410 19436
+ 5283 8
+ 5293 18
= 19439 19428
refl 19438
law 19441
subst 19440 8 13 5635 19442
+ 1 18
= 19328 19444
refl 19325
law 19446
subst 19445 19313 5283 19353 19447
subst 19331 19438 19389 19443 19448
subst 19331 19389 19333 19437 19449
subst 19331 19333 19334 19388 19450
subst 19330 123 17 19057 19451
subst 19329 988 137 19047 19452
mp 19326 19327 19453
intro 19454
mp 19324 2014 19455
intro 19456
gen 19457
mp 126 2014 19458
intro 19459
dne 19460
mp 19318 2014 19461
intro 19462
gen 19463
mp 141 2014 19464
intro 19465
dne 19466
intro 19467
intro 19468
gen 19469
gen 19470
gen 19471
gen 19472
mp 155 19312 19473
intro 19474
= 5332 17
spec 6436 8 2014
+ 339 18
= 19478 1
= 19478 13
= 1 4915
subst 19481 4904 122 2014 11179
subst 2037 122 4904 19482 7779
+ 1 4642
+ 4915 5
= 1 19485
= 19485 1
+ 4793 5
= 19488 1
+ 5 3692
spec 32 137 13799
+ 17 988
= 19492 25
spec 5399 1 5400
refl 5333
law 19495
subst 19493 138 3692 19494 19496
+ 17 4899
= 4794 19498
spec 13451 137 13452
spec 19499 1 19500
subst 19489 5333 19490 19497 19501
subst 19489 19490 19484 19491 19502
= 19485 13
spec 5399 5 5400
refl 5350
law 19506
subst 19504 4904 4642 19505 19507
subst 19487 19001 19484 19503 19508
subst 19486 5350 19484 19509 19507
+ 137 13
+ 339 4739
= 19512 1
+ 5 4915
= 19514 8
refl 19381
law 19516
subst 19515 4904 4642 19505 19517
spec 9482 1 9483
spec 13933 5 19519
subst 19513 19381 19484 19518 19520
= 19478 4899
refl 5332
law 19523
subst 19522 8 13 5635 19524
subst 19479 19511 19484 19521 19525
subst 19479 19484 5350 19510 19526
subst 19480 4904 122 19483 19527
subst 19479 123 17 19057 19528
mp 19476 19477 19529
intro 19530
mp 6438 2014 19531
intro 19532
gen 19533
mp 126 2014 19534
intro 19535
dne 19536
mp 4835 2014 19537
intro 19538
gen 19539
mp 126 2014 19540
intro 19541
dne 19542
intro 19543
intro 19544
gen 19545
gen 19546
gen 19547
mp 136 19475 19548
intro 19549
= 5150 1
spec 116 0 2014
= 5024 1
subst 19553 5 1 2014 5153
mp 19551 19552 19554
intro 19555
intro 19556
gen 19557
gen 19558
mp 121 19550 19559
intro 19560
= 3516 203
spec 110 51 2014
subst 238 203 245 16034 18803
subst 16020 245 203 19564 16018
mp 19562 19563 19565
intro 19566
gen 19567
mp 113 19561 19568
intro 19569
spec 105 1 2014
mp 3 19571 6259
intro 19572
gen 19573
mp 108 19570 19574
intro 19575
= 3200 1
spec 100 0 2014
mp 19577 19578 16024
intro 19579
gen 19580
mp 103 19576 19581
intro 19582
= 4572 0
spec 95 0 2014
mp 19584 19585 4607
intro 19586
gen 19587
mp 98 19583 19588
intro 19589
spec 90 51 2014
mp 53 19591 13604
intro 19592
gen 19593
mp 93 19590 19594
intro 19595
* 69 203
* 5 203
* 17 19598
= 19597 19599
imp 84 19600
all 19601
* 59 0
* 5 4572
= 19603 19604
ind 84
* 69 0
= 19607 1
= 5233 70
= 1 1791
refl 4572
law 19611
subst 19610 4572 0 4607 19612
refl 1791
law 19614
subst 19609 0 4572 19613 19615
= 1 5233
mul0 5
law 19618
subst 19617 1791 0 19619 19615
subst 3262 1791 19604 19616 19620
mul0 59
law 19622
subst 19608 0 19604 19621 19623
mp 19605 19606 19624
* 475 6
= 19626 1
+ 82 69
* 475 5
+ 19629 475
= 19630 1
+ 83 69
+ 16671 475
= 19633 1
+ 59 5
* 17 19635
+ 69 17
* 122 19637
= 19638 358
* 17 6
= 1 19640
mulS 5 1
law 19642
refl 19598
law 19644
subst 19641 19598 19635 19643 19645
refl 19636
law 19647
subst 19639 19635 19598 19646 19648
= 1 19638
* 122 699
+ 16671 358
= 19651 19652
spec 8440 59 8441
spec 19653 5 19654
subst 19650 19636 19632 19655 19648
subst 19634 19636 19599 19649 19656
= 19630 15781
refl 19628
law 19659
subst 19658 82 83 2014 19660
subst 19631 19632 19599 19657 19661
mulS 69 1
law 19663
subst 19627 19628 19599 19662 19664
intro 19665
gen 19666
mp 19602 19625 19667
gen 19668
gen 19669
mp 87 19596 19670
intro 19671
* 1748 5
= 19673 1
* 1 18
* 5 1748
= 19676 1
+ 3688 64
+ 3506 8470
= 19679 1
+ 70 64
+ 158 8470
= 19682 1842
spec 66 1 2014
spec 65 5 19684
refl 19681
law 19686
subst 19683 64 59 19685 19687
+ 1 8470
= 19679 19689
spec 65 17 19684
refl 19678
law 19692
subst 19690 3688 70 19691 19693
subst 19680 19681 77 19688 19694
* 5 123
+ 3506 59
= 19696 19697
spec 73 17 13596
spec 19698 5 19699
subst 19677 19678 77 19695 19700
* 1748 1
* 1 1748
= 19702 19703
spec 66 18 2014
spec 19704 1 19705
subst 19674 19675 77 19701 19706
gen 19707
gen 19708
gen 19709
mp 81 19672 19710
intro 19711
* 17 18827
* 17 203
+ 69 19714
= 19713 19715
imp 72 19716
all 19717
* 5 3200
+ 59 1791
= 19719 19720
ind 72
* 17 5150
= 19723 1
= 69 1
+ 59 0
+ 69 0
= 19727 699
refl 19726
law 19729
subst 19728 0 1791 19620 19730
= 1 19727
add0 59
law 19733
subst 19732 19726 59 19734 19730
subst 19725 19726 19720 19731 19735
= 19723 70
refl 19719
law 19738
subst 19737 3200 1 16024 19739
subst 19724 59 19720 19736 19740
mp 19721 19722 19741
* 122 18841
= 19743 1
* 17 9
s 18
* 122 19746
= 19747 1
+ 68 17
* 122 18
+ 19750 122
= 19751 1
+ 71 17
+ 475 158
+ 19754 122
= 19755 1
+ 70 17
+ 69 19757
+ 158 122
+ 475 19759
= 19760 476
* 122 6
= 1 19762
mulS 17 1
law 19764
refl 19714
law 19766
subst 19763 19714 19757 19765 19767
refl 19758
law 19769
subst 19761 19757 19714 19768 19770
+ 19754 1
+ 475 1842
= 19772 19773
+ 3865 1
+ 1636 8
= 19775 19776
all 19777
spec 23 69 2014
spec 19778 70 19779
spec 19774 17 19780
subst 19756 19758 19715 19771 19781
= 19751 4688
refl 19749
law 19784
subst 19783 68 71 2014 19785
subst 19752 19753 19715 19782 19786
mulS 17 8
law 19788
subst 19748 19749 19715 19787 19789
= 19743 358
addS 5 1
law 19792
refl 19713
law 19794
subst 19791 18827 9 19793 19795
subst 19744 19745 19715 19790 19796
intro 19797
gen 19798
mp 19718 19742 19799
gen 19800
gen 19801
mp 75 19712 19802
intro 19803
= 19598 17521
imp 65 19805
all 19806
= 4572 48
ind 65
= 1791 1
= 1 6262
spec 49 1 2014
refl 48
law 19813
subst 19811 48 0 19812 19814
subst 19810 0 48 19815 4607
mp 19808 19809 19816
= 19640 1
= 19637 1
+ 64 5
* 6 17
= 1 19821
spec 62 1 2014
spec 61 5 19823
refl 17521
law 19825
subst 19822 17521 19820 19824 19826
= 19637 42
refl 19635
law 19829
subst 19828 59 64 2014 19830
subst 19819 19820 17521 19827 19831
subst 19818 19635 17521 19832 19643
intro 19833
gen 19834
mp 19807 19817 19835
gen 19836
mp 67 19804 19837
intro 19838
* 6 203
+ 19598 203
= 19840 19841
imp 61 19842
all 19843
+ 4572 0
= 18436 19845
ind 61
= 18440 1
+ 1791 0
= 1 19849
add0 4572
law 19851
refl 19845
law 19853
subst 19850 19845 4572 19852 19854
subst 3262 4572 19845 19855 19613
subst 19848 0 19845 19856 18444
mp 19846 19847 19857
* 178 6
= 19859 1
+ 6468 178
= 19861 1
+ 60 6
+ 69 5
+ 19864 178
= 19865 1
+ 60 5
s 19867
+ 19864 17
s 19869
= 19870 1
+ 19635 1
s 19872
+ 19637 5
s 19874
= 19875 1
+ 19635 203
+ 19637 6
= 19878 18829
refl 19877
law 19880
subst 19879 19635 19598 19646 19881
= 1 19878
addS 19635 1
law 19884
subst 19883 19877 19873 19885 19881
subst 19876 19877 19841 19882 19886
= 19870 203
+ 19864 1
+ 699 5
= 19889 19890
+ 958 1
+ 476 5
= 19892 19893
all 19894
spec 29 59 2014
spec 19895 1 19896
spec 19891 5 19897
refl 19868
law 19899
subst 19888 19867 19872 19898 19900
subst 19871 19873 19841 19887 19901
addS 60 5
law 19903
subst 19866 19868 19841 19902 19904
= 19861 18833
subst 19906 58 60 2014 18559
subst 19862 19863 19841 19905 19907
mulS 6 1
law 19909
subst 19860 18557 19841 19908 19910
intro 19911
gen 19912
mp 19844 19858 19913
gen 19914
mp 63 19839 19915
intro 19916
* 51 203
= 19918 203
imp 56 19919
all 19920
* 51 0
= 19922 0
ind 56
mul0 51
law 19925
mp 19923 19924 19926
* 51 6
= 19928 1
+ 55 51
+ 250 51
= 19931 1
+ 55 0
s 19933
+ 250 0
s 19935
= 19936 1
s 55
= 251 203
refl 19938
law 19940
subst 19939 55 1 2014 19941
= 19936 203
add0 55
law 19944
refl 19934
law 19946
subst 19943 19933 55 19945 19947
subst 19937 19938 203 19942 19948
addS 55 0
law 19950
subst 19932 19934 203 19949 19951
mulS 51 1
law 19953
subst 19929 19930 203 19952 19954
intro 19955
gen 19956
mp 19921 19927 19957
mp 57 19917 19958
intro 19959
= 13542 1
+ 4572 1
+ 1791 5
= 19963 1
= 19963 13
refl 19962
law 19966
subst 19965 4572 0 4607 19967
subst 19964 2 1 6259 19968
mulS 1 0
law 19970
subst 19961 19962 1 19969 19971
gen 19972
mp 54 19960 19973
intro 19974
* 0 203
= 19976 0
imp 49 19977
all 19978
* 0 0
= 19980 0
ind 49
mul0 0
law 19983
mp 19981 19982 19984
* 0 6
= 19986 1
+ 48 0
+ 6262 0
= 19989 1
add0 48
law 19991
subst 19990 48 0 2014 19992
mulS 0 1
law 19994
subst 19987 19988 0 19993 19995
intro 19996
gen 19997
mp 19979 19985 19998
mp 50 19975 19999
intro 20000
= 123 25
imp 20002 3863
= 138 8
imp 20004 6313
all 20005
spec 40 17 2014
spec 20006 5 20007
spec 20003 1 20008
= 1775 1
spec 14 5 16017
subst 20010 13 8 20011 2014
subst 5013 42 8 20012 4691
mp 36 20009 20013
intro 20014
gen 20015
gen 20016
gen 20017
mp 47 20001 20018
intro 20019
+ 17 203
= 20021 18827
imp 20022 37
imp 38 20023
all 20024
= 5150 3200
imp 20026 114
ind 38
subst 19553 3200 1 16024 2014
subst 1652 5150 1 20029 5156
intro 20030
mp 20027 20028 20031
= 18876 9
inj 25 8
law 20034
+ 122 6
= 20036 1
subst 20037 18827 9 19793 2014
= 1 20036
addS 17 1
law 20040
refl 20021
law 20042
subst 20039 20021 18876 20041 20043
subst 18879 20021 9 20038 20044
mp 20033 20035 20045
mp 36 2014 20046
intro 20047
intro 20048
gen 20049
mp 20025 20032 20050
gen 20051
gen 20052
mp 41 20020 20053
intro 20054
+ 122 18
= 20056 1
+ 1748 5
= 20058 1
+ 4739 1
= 1765 14201
spec 13451 17 13452
spec 20061 1 20062
= 20058 13
refl 19
law 20065
subst 20064 18 4739 4753 20066
subst 20059 20060 31 20063 20067
= 1 20058
+ 1748 1
= 20070 14200
spec 5352 5 5353
spec 20071 1 20072
subst 20069 19 20 20073 20066
subst 20057 19 31 20068 20074
gen 20075
gen 20076
gen 20077
mp 35 20055 20078
intro 20079
+ 17 13
+ 145 17
= 1 20082
spec 5352 1 5353
spec 13450 5 20084
refl 26
law 20086
subst 20083 26 20081 20085 20087
= 20056 123
refl 20
law 20090
subst 20089 8 13 5635 20091
subst 20057 20081 26 20088 20092
subst 20059 20 26 20093 20073
gen 20094
gen 20095
gen 20096
mp 30 20080 20097
intro 20098
+ 18 203
+ 17 18827
= 20100 20101
imp 21 20102
all 20103
+ 8 0
+ 5 3200
= 20105 20106
ind 21
+ 18 0
= 20109 1
= 18 25
= 1 5150
refl 3200
law 20113
subst 20112 3200 1 16024 20114
subst 20111 1 3200 20115 5158
add0 8
law 20117
subst 20110 8 20106 20116 20118
mp 20107 20108 20119
+ 1748 6
= 20121 1
s 19
s 20058
= 20124 1
s 20
s 20056
= 20127 1
+ 17 9
+ 122 19746
= 20130 123
= 1 18841
subst 20132 18827 9 19793 18853
refl 20129
law 20134
subst 20131 9 18827 20133 20135
= 1 20130
addS 17 8
law 20138
subst 20137 20129 20126 20139 20135
subst 20128 20129 20101 20136 20140
= 20124 203
refl 20123
law 20143
subst 20142 19 20 2014 20144
subst 20125 20126 20101 20141 20145
addS 18 1
law 20147
subst 20122 20123 20101 20146 20148
intro 20149
gen 20150
mp 20104 20120 20151
gen 20152
gen 20153
mp 24 20099 20154
intro 20155
= 18827 15964
imp 14 20157
all 20158
= 3200 2
ind 14
= 1 5670
refl 2
law 20163
subst 20162 2 1 6259 20164
subst 19551 1 2 20165 16024
mp 20160 20161 20166
= 19746 1
s 13
= 1 15967
spec 11 1 2014
spec 10 5 20171
subst 20170 15964 20169 20172 16036
= 19746 203
refl 9
law 20175
subst 20174 8 13 2014 20176
subst 20168 20169 15964 20173 20177
subst 18842 9 15964 20178 19793
intro 20179
gen 20180
mp 20159 20167 20181
gen 20182
mp 16 20156 20183
intro 20184
+ 6 203
s 18827
= 20186 20187
imp 10 20188
all 20189
+ 203 0
= 20191 16021
ind 10
+ 6 0
= 20194 1
subst 18781 1 3200 20115 18803
add0 203
law 20197
subst 20195 203 16021 20196 20198
mp 20192 20193 20199
+ 178 6
= 20201 1
s 7
s 15970
= 20204 1
s 9
s 19746
= 20207 203
refl 20206
law 20209
subst 20208 9 18827 20133 20210
= 20204 203
refl 20203
law 20213
subst 20212 7 9 2014 20214
subst 20205 20206 20187 20211 20215
addS 6 1
law 20217
subst 20202 20203 20187 20216 20218
intro 20219
gen 20220
mp 20190 20200 20221
gen 20222
mp 12 20185 20223
intro 20224
+ 0 203
= 20226 203
imp 3 20227
all 20228
+ 0 0
= 20230 0
ind 3
add0 0
law 20233
mp 20231 20232 20234
+ 0 6
= 20236 1
s 2
s 5670
= 20239 203
refl 20238
law 20241
subst 20240 2 1 2014 20242
addS 0 1
law 20244
subst 20237 20238 203 20243 20245
intro 20246
gen 20247
mp 20229 20235 20248
mp 4 20225 20249"
run_cmd PrimitiveRootPA.PeanisMeta.Checked.install ``target ``certificate `PrimitiveRootIsoReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PrimitiveRootPA.Peanis.Derives .pa [] target :=
  (PrimitiveRootPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PrimitiveRootPA.Peanis.Env) : PrimitiveRootPA.Peanis.Holds ρ target :=
  PrimitiveRootPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ PrimitiveRootPA.Peanis.Derives .pa [] .bot := PrimitiveRootPA.Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ n0)) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (Nat.succ n2)) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n4)))) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n2) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((((n4 * n5) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)))))))) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = (n3 + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (Nat.succ n2)) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n3)))) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = n2) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((((n3 * n4) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)))))))) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False)))))))) → (((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ n0)) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ n0) * n3)) = ((Nat.succ 0) + ((Nat.succ n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ n0) * n5)) = ((Nat.succ 0) + ((Nat.succ n0) * n6))) → False)) → False) → False)) → False) → False)))))))) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ n0) * n5)) = (n2 + ((Nat.succ n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (Nat.succ n2)) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n3)))) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = n2) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((((n3 * n4) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)))))))) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False)))))))) → False)) → False)))) :=
  PrimitiveRootPA.Peanis.export_negative verified PrimitiveRootPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ n0))) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0)))))) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5))))))) → (∃ n3 : Nat, ((n0 * n3) = n2))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n2)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ n0) * n4)) = ((Nat.succ 0) + ((Nat.succ n0) * n5)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (Nat.succ n2)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n4)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n4)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n4))))) → ((∃ n7 : Nat, ((n4 * n7) = n2)) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (((n4 * n5) + n7) = n2))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))) → False)))))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = (n3 + (n0 * n7))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (Nat.succ n2)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n3)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n3)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n3))))) → ((∃ n6 : Nat, ((n3 * n6) = n2)) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (((n3 * n4) + n6) = n2))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))) → False)))))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))))))))))) → ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ n0))) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0)))))) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) ∧ ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ n0) * n3)) = ((Nat.succ 0) + ((Nat.succ n0) * n4))))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → ((∃ n5 : Nat, ((n2 * n5) = n0)) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (((n2 * n3) + n5) = n0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((Nat.succ n0) * n5)) = ((Nat.succ 0) + ((Nat.succ n0) * n6))))) → False)))))))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) → (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((Nat.succ n0) * n5)) = (n2 + ((Nat.succ n0) * n6))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (Nat.succ n2)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n3)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n3)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n3))))) → ((∃ n6 : Nat, ((n3 * n6) = n2)) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (((n3 * n4) + n6) = n2))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))) → False)))))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))))))))))))))) :=
  PrimitiveRootPA.Peanis.export_correct verified PrimitiveRootPA.Peanis.emptyEnv em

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
end PrimitiveRootIsoReplay
