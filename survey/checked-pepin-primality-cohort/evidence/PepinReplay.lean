-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact PepinReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PepinPA.Peanis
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

end PepinPA.Peanis



namespace PepinPA.Peanis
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

end PepinPA.Peanis



namespace PepinPA.Peanis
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

end PepinPA.Peanis



namespace PepinPA.Peanis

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

end PepinPA.Peanis



namespace PepinPA.Peanis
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

end PepinPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PepinPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PepinPA.Peanis.Term.var
  | "z" => some ``PepinPA.Peanis.Term.zero
  | "s" => some ``PepinPA.Peanis.Term.succ
  | "+" => some ``PepinPA.Peanis.Term.add
  | "*" => some ``PepinPA.Peanis.Term.mul
  | "bot" => some ``PepinPA.Peanis.Form.bot
  | "=" => some ``PepinPA.Peanis.Form.eq
  | "in" => some ``PepinPA.Peanis.Form.mem
  | "imp" => some ``PepinPA.Peanis.Form.imp
  | "all" => some ``PepinPA.Peanis.Form.allN
  | "allS" => some ``PepinPA.Peanis.Form.allS
  | "refl" => some ``PepinPA.Peanis.Law.refl
  | "inj" => some ``PepinPA.Peanis.Law.injective
  | "nz" => some ``PepinPA.Peanis.Law.nonzero
  | "add0" => some ``PepinPA.Peanis.Law.addZero
  | "addS" => some ``PepinPA.Peanis.Law.addSucc
  | "mul0" => some ``PepinPA.Peanis.Law.mulZero
  | "mulS" => some ``PepinPA.Peanis.Law.mulSucc
  | "?" => some ``PepinPA.Peanis.Proof.hole
  | "hyp" => some ``PepinPA.Peanis.Proof.hyp
  | "law" => some ``PepinPA.Peanis.Proof.law
  | "intro" => some ``PepinPA.Peanis.Proof.intro
  | "mp" => some ``PepinPA.Peanis.Proof.app
  | "dne" => some ``PepinPA.Peanis.Proof.dne
  | "gen" => some ``PepinPA.Peanis.Proof.genN
  | "genS" => some ``PepinPA.Peanis.Proof.genS
  | "spec" => some ``PepinPA.Peanis.Proof.specN
  | "specS" => some ``PepinPA.Peanis.Proof.specS
  | "subst" => some ``PepinPA.Peanis.Proof.subst
  | "ind" => some ``PepinPA.Peanis.Proof.ind
  | "comp" => some ``PepinPA.Peanis.Proof.comp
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

elab "pepin_pa_table% " table:str : term => readTable constructorName table.getString

end PepinPA.Peanis.Export



namespace PepinPA.PeanisMeta.Direct
open PepinPA.Peanis Lean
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
  | term (t : PepinPA.Peanis.Term)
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

def termM : PepinPA.Peanis.Term → M Expr
  | .var n => do aM ``PepinPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``PepinPA.Peanis.Term.zero
  | .succ x => do aM ``PepinPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``PepinPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PepinPA.Peanis.Term.mul #[← termM x,← termM y]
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

end PepinPA.PeanisMeta.Direct

open PepinPA.Peanis Lean
namespace PepinPA.PeanisMeta.Checked
open PepinPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PepinPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : PepinPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PepinPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PepinPA.PeanisMeta.Checked

namespace PepinPA.PeanisMeta.Checked
open PepinPA.Peanis Lean Direct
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
end PepinPA.PeanisMeta.Checked



namespace PepinReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PepinPA.Peanis.Form :=
  pepin_pa_table% "z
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
v n10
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
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n7
s 72
+ 73 3
v n8
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
+ 1 3
v n5
= 104 105
imp 106 9
all 107
imp 108 9
+ 1 32
= 110 39
imp 109 111
+ 105 3
= 113 1
imp 114 9
all 115
imp 116 9
= 32 0
imp 117 118
imp 119 9
imp 112 120
imp 121 9
= 24 75
imp 123 9
all 124
imp 125 9
imp 126 68
all 127
all 128
s 105
+ 130 3
v n6
s 132
* 133 5
s 134
= 131 135
imp 136 9
all 137
imp 138 9
* 3 135
+ 140 105
= 13 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 148 9
imp 129 149
imp 150 9
imp 151 9
imp 22 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
v n9
= 24 161
imp 162 9
all 163
imp 164 9
imp 165 68
all 166
all 167
s 39
+ 169 3
* 73 5
s 171
= 170 172
imp 173 9
all 174
imp 175 9
* 3 172
+ 177 39
= 13 178
imp 179 9
all 180
imp 181 9
imp 182 9
imp 176 183
imp 184 9
imp 185 9
imp 168 186
imp 187 9
imp 188 9
imp 22 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
= 24 72
imp 198 9
all 199
imp 200 9
s 2
* 5 202
s 203
+ 204 3
= 205 54
imp 206 9
all 207
imp 208 9
+ 59 203
= 39 210
imp 211 9
all 212
imp 213 9
imp 214 9
imp 209 215
imp 216 9
imp 48 217
imp 201 218
all 219
all 220
s 32
+ 222 3
* 130 5
s 224
= 223 225
imp 226 9
all 227
imp 228 9
* 3 225
+ 230 32
= 13 231
imp 232 9
all 233
imp 234 9
imp 235 9
imp 229 236
imp 237 9
imp 238 9
imp 221 239
imp 240 9
imp 241 9
imp 22 242
imp 243 9
imp 244 9
all 245
imp 246 9
imp 247 9
all 248
imp 249 9
* 222 5
+ 13 251
* 222 3
+ 32 253
= 252 254
imp 255 9
all 256
imp 257 9
imp 258 9
all 259
imp 260 9
= 4 23
imp 262 9
all 263
imp 264 9
* 5 3
= 266 222
imp 267 9
all 268
imp 269 9
= 3 1
imp 271 9
= 3 23
imp 272 273
imp 270 274
all 275
imp 276 9
imp 265 277
imp 278 9
imp 261 279
imp 250 280
imp 197 281
imp 160 282
imp 122 283
imp 103 284
all 285
all 286
all 287
all 288
all 289
all 290
+ 133 3
= 292 172
imp 293 9
all 294
imp 295 9
+ 177 132
= 13 297
imp 298 9
all 299
imp 300 9
imp 301 9
imp 296 302
imp 303 9
imp 304 9
imp 168 305
imp 306 9
imp 307 9
imp 22 308
imp 309 9
imp 310 9
all 311
imp 312 9
imp 313 9
all 314
imp 315 9
= 2 0
= 5 0
imp 317 318
= 104 2
imp 320 9
all 321
imp 322 9
= 31 2
imp 324 9
all 325
imp 326 9
* 2 13
+ 328 3
= 329 32
imp 330 9
imp 327 331
imp 332 9
imp 333 9
all 334
imp 335 9
imp 323 336
imp 337 9
imp 319 338
imp 339 9
= 24 132
imp 341 9
all 342
imp 343 9
imp 344 218
all 345
all 346
* 169 5
s 348
= 223 349
imp 350 9
all 351
imp 352 9
* 3 349
+ 354 32
= 13 355
imp 356 9
all 357
imp 358 9
imp 359 9
imp 353 360
imp 361 9
imp 362 9
imp 347 363
imp 364 9
imp 365 9
imp 22 366
imp 367 9
imp 368 9
all 369
imp 370 9
imp 371 9
all 372
imp 373 9
+ 13 348
* 169 3
+ 39 376
= 375 377
imp 378 9
all 379
imp 380 9
imp 381 9
all 382
imp 383 9
= 4 222
imp 385 9
all 386
imp 387 9
= 266 169
imp 389 9
all 390
imp 391 9
= 3 222
imp 272 393
imp 392 394
all 395
imp 396 9
imp 388 397
imp 398 9
imp 384 399
imp 374 400
imp 340 401
imp 160 402
imp 316 403
all 404
all 405
all 406
all 407
all 408
imp 409 9
imp 291 410
imp 411 9"
noncomputable def certificate : PepinPA.Peanis.Proof :=
  pepin_pa_table% "z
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
* 183 720
s 747
= 7 748
imp 749 89
all 750
imp 751 89
v n9
* 1 748
+ 754 5
= 753 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 752 760
imp 761 89
imp 762 558
imp 541 763
all 764
all 765
= 184 127
imp 767 89
all 768
imp 769 89
= 394 673
imp 771 89
all 772
imp 773 89
imp 774 89
imp 671 775
imp 776 89
imp 777 558
imp 770 778
imp 766 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
s 51
+ 788 1
* 51 5
s 790
= 789 791
imp 792 89
all 793
imp 794 89
* 1 791
+ 796 51
= 17 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 795 802
imp 803 89
= 184 549
imp 805 89
all 806
imp 807 89
v n10
* 5 809
s 810
+ 811 1
s 183
* 813 127
s 814
= 812 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 810
= 142 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 355 828
imp 808 829
all 830
all 831
* 593 5
s 833
= 695 834
imp 835 89
all 836
imp 837 89
* 1 834
+ 839 127
= 17 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 838 845
imp 846 89
imp 847 89
imp 832 848
imp 849 89
imp 850 89
imp 804 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
* 720 5
+ 17 860
* 720 1
+ 313 862
= 861 863
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
= 59 720
imp 871 89
all 872
imp 873 89
= 59 313
imp 875 89
all 876
imp 877 89
= 1 51
imp 878 879
imp 874 880
all 881
imp 882 89
imp 541 883
imp 884 89
imp 885 89
imp 870 886
imp 887 89
imp 888 89
imp 859 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 409 897
all 898
v n12
* 5 900
s 901
+ 902 1
= 903 815
imp 904 89
all 905
imp 906 89
+ 820 901
= 142 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 907 913
imp 914 89
imp 355 915
imp 808 916
all 917
all 918
imp 919 848
imp 920 89
imp 921 89
imp 804 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
* 809 5
+ 17 931
* 809 1
+ 313 933
= 932 934
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
= 59 809
imp 942 89
all 943
imp 944 89
imp 945 880
all 946
imp 947 89
imp 808 948
imp 949 89
imp 950 89
imp 941 951
imp 952 89
imp 953 89
imp 930 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 355 959
imp 541 960
all 961
all 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 899 969
all 970
all 971
all 972
all 973
= 184 0
imp 975 89
all 976
imp 977 89
* 5 394
s 979
+ 980 1
= 981 815
imp 982 89
all 983
imp 984 89
+ 820 979
= 142 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 355 993
imp 978 994
all 995
all 996
imp 804 89
imp 997 998
imp 999 89
imp 1000 89
imp 804 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
all 1009
* 5 549
s 1011
+ 1012 1
= 1013 815
imp 1014 89
all 1015
imp 1016 89
+ 820 1011
= 142 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1017 1023
imp 1024 89
imp 355 1025
imp 713 1026
all 1027
all 1028
imp 709 89
imp 1029 1030
imp 1031 89
imp 1032 89
imp 804 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
s 542
= 184 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 1026
all 1047
all 1048
* 127 394
s 1050
+ 1051 1
s 591
* 1053 5
s 1054
= 1052 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 1050
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1049 1069
imp 1070 89
imp 1071 89
imp 804 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1041 1080
all 1081
all 1082
all 1083
imp 1041 89
all 1085
imp 1086 89
all 1087
all 1088
+ 69 1
= 1090 127
imp 1091 89
imp 453 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 259 1100
all 1101
all 1102
= 17 0
= 1 127
imp 1104 1105
+ 268 5
= 1107 142
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 453 1112
imp 1113 89
imp 523 1114
imp 1115 89
imp 1106 1116
imp 1117 89
imp 1094 1118
all 1119
all 1120
all 1121
all 1122
= 5 0
= 1 17
imp 1124 1125
+ 70 5
= 1127 127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 409 1132
imp 1133 89
imp 255 1134
imp 1135 89
imp 1126 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
all 1141
all 1142
imp 298 879
imp 446 1144
all 1145
imp 446 879
imp 298 1147
all 1148
imp 1146 1149
all 1150
all 1151
imp 231 89
all 1153
imp 1154 89
imp 1155 206
all 1156
= 268 18
imp 1158 89
all 1159
imp 1160 89
= 268 5
imp 1162 89
all 1163
imp 1164 89
imp 1161 1165
imp 272 1166
all 1167
all 1168
all 1169
imp 1161 272
imp 1165 1171
all 1172
all 1173
all 1174
+ 17 163
+ 0 268
= 1176 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
= 70 5
imp 1185 89
all 1186
imp 1187 89
imp 1184 1188
all 1189
all 1190
* 394 5
+ 142 1192
* 394 1
+ 127 1194
= 1193 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
+ 127 1192
+ 17 1194
= 1203 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
= 1193 1204
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1211 1218
imp 1202 1219
all 1220
all 1221
all 1222
all 1223
* 142 5
+ 127 1225
* 142 1
+ 17 1227
= 1226 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
+ 17 1225
+ 127 1227
= 1236 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1235 1244
all 1245
all 1246
all 1247
= 1227 127
imp 1249 89
all 1250
imp 1251 89
imp 1235 1211
imp 1252 1253
all 1254
all 1255
all 1256
all 1257
imp 1188 1184
all 1259
all 1260
imp 527 879
imp 446 1262
all 1263
imp 298 1262
all 1265
imp 1264 1266
imp 1235 1267
all 1268
all 1269
all 1270
imp 1104 1124
= 7 142
imp 1273 89
all 1274
imp 1275 89
+ 378 1
= 1277 142
imp 1278 89
imp 1276 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 523 1284
imp 1285 89
imp 1272 1286
imp 1287 89
imp 1094 1288
all 1289
all 1290
all 1291
all 1292
imp 1124 206
imp 255 1097
imp 1295 89
imp 1294 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
all 1301
all 1302
= 695 394
imp 1304 89
all 1305
imp 1306 89
* 142 127
+ 1308 17
= 1309 394
imp 1310 89
imp 1307 1311
imp 1312 89
= 7 394
imp 1314 89
all 1315
imp 1316 89
+ 1225 1
= 1318 394
imp 1319 89
imp 1317 1320
imp 1321 89
= 127 5
= 17 1
imp 1324 89
imp 1323 1325
imp 1326 89
imp 1322 1327
imp 1313 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
imp 1118 1094
imp 1288 1336
imp 523 1337
all 1338
all 1339
all 1340
all 1341
imp 1118 1091
imp 1288 1343
all 1344
all 1345
all 1346
all 1347
+ 142 268
= 1176 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1138 1356
all 1357
all 1358
all 1359
* 5 542
s 1361
+ 1362 1
= 1363 815
imp 1364 89
all 1365
imp 1366 89
+ 820 1361
= 142 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1367 1373
imp 1374 89
imp 355 1375
imp 978 1376
all 1377
all 1378
= 695 791
imp 1380 89
all 1381
imp 1382 89
+ 796 127
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 1391 89
imp 1379 1392
imp 1393 89
imp 1394 89
imp 804 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 879
all 1404
all 1405
= 695 1055
imp 1407 89
all 1408
imp 1409 89
+ 1060 127
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
imp 1418 89
imp 1049 1419
imp 1420 89
imp 1421 89
imp 804 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
* 5 720
s 1431
+ 1432 1
= 1433 815
imp 1434 89
all 1435
imp 1436 89
+ 820 1431
= 142 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1437 1443
imp 1444 89
imp 355 1445
imp 808 1446
all 1447
all 1448
imp 1449 848
imp 1450 89
imp 1451 89
imp 804 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
* 1 127
= 5 1461
imp 1462 89
imp 1460 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1430 1468
all 1469
all 1470
all 1471
= 592 834
imp 1473 89
all 1474
imp 1475 89
+ 839 142
= 17 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1476 1482
imp 1483 89
imp 1484 89
imp 1449 1485
imp 1486 89
imp 1487 89
imp 804 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1460 119
imp 1496 1497
all 1498
all 1499
all 1500
all 1501
* 5 753
s 1503
+ 1504 1
= 1505 815
imp 1506 89
all 1507
imp 1508 89
+ 820 1503
= 142 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1509 1515
imp 1516 89
imp 355 1517
imp 713 1518
all 1519
all 1520
imp 1521 1030
imp 1522 89
imp 1523 89
imp 804 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
+ 720 542
= 184 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 1518
all 1538
all 1539
* 394 127
s 1541
+ 1542 1
+ 542 142
s 1544
* 1545 5
s 1546
= 1543 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 1541
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 89
imp 1540 1561
imp 1562 89
imp 1563 89
imp 804 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1532 1572
all 1573
all 1574
imp 1041 1575
all 1576
all 1577
all 1578
imp 207 123
imp 1188 1580
all 1581
all 1582
= 48 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 206
all 1588
imp 298 119
imp 1188 1590
all 1591
all 1592
= 59 51
imp 1594 89
all 1595
imp 1596 89
imp 1597 879
all 1598
* 127 142
+ 1600 69
+ 51 70
= 1601 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 1146
all 1610
all 1611
all 1612
= 184 720
imp 1614 89
all 1615
imp 1616 89
imp 1617 1518
all 1618
all 1619
* 1042 5
s 1621
= 695 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 127
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1635 89
imp 1620 1636
imp 1637 89
imp 1638 89
imp 804 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
* 549 5
+ 17 1648
* 549 1
+ 51 1650
= 1649 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1647 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 713 1446
all 1665
all 1666
imp 1667 1030
imp 1668 89
imp 1669 89
imp 804 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 59 542
imp 1679 89
all 1680
imp 1681 89
imp 1682 1144
all 1683
imp 1678 1684
imp 405 1685
imp 1664 1686
all 1687
all 1688
all 1689
all 1690
all 1691
= 789 5
imp 1693 89
all 1694
imp 1695 89
imp 879 89
= 1 5
imp 1697 1698
imp 298 1699
all 1700
imp 1701 89
imp 1696 1702
imp 1703 89
imp 1704 89
imp 1698 89
imp 1706 89
imp 1697 1707
imp 1708 89
imp 1709 89
imp 298 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1705 1715
imp 1696 1716
all 1717
imp 1124 89
imp 207 1719
imp 1188 1720
all 1721
all 1722
imp 409 89
imp 1696 1724
imp 1725 89
imp 1726 89
imp 298 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1705 1732
imp 1696 1733
all 1734
* 313 549
s 1736
= 7 1737
imp 1738 89
all 1739
imp 1740 89
* 1 1737
+ 1742 5
= 720 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1741 1748
imp 1749 89
= 1 394
= 5 142
imp 1751 1752
imp 1751 89
imp 1754 119
imp 1755 89
imp 1753 1756
imp 1757 89
imp 1758 89
imp 1750 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 409 1767
all 1768
* 313 753
s 1770
= 7 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 5
= 809 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
= 1 549
= 5 542
imp 1785 1786
imp 1785 89
imp 1788 119
imp 1789 89
imp 1787 1790
imp 1791 89
imp 1792 89
imp 1784 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 355 1798
imp 541 1799
all 1800
all 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1769 1808
all 1809
all 1810
all 1811
all 1812
all 1813
= 142 127
imp 1815 1125
imp 1815 89
imp 1817 1698
imp 1818 89
imp 1816 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
all 1824
all 1825
all 1826
all 1827
all 1808
all 1829
all 1830
all 1831
all 1832
= 128 142
imp 1834 89
all 1835
imp 1836 89
= 25 142
imp 1838 89
all 1839
imp 1840 89
= 5 17
imp 1842 89
= 5 127
imp 1844 1125
imp 1844 89
imp 1846 1698
imp 1847 89
imp 1845 1848
imp 1849 89
imp 1850 1276
imp 1843 1851
imp 1841 1852
imp 1837 1853
all 1854
all 1855
all 1856
all 1857
= 17 127
imp 1859 89
= 17 142
imp 1861 1105
imp 1861 89
imp 1863 1125
imp 1864 89
imp 1862 1865
imp 1866 89
imp 1752 1105
imp 1752 89
imp 1869 1698
imp 1870 89
imp 1868 1871
imp 1872 89
imp 1873 37
imp 1867 1874
imp 1846 1875
imp 1860 1876
all 1877
all 1878
all 1879
all 1880
all 1881
= 184 593
imp 1883 89
all 1884
imp 1885 89
= 7 591
imp 1887 89
all 1888
imp 1889 89
imp 762 1890
imp 1886 1891
all 1892
all 1893
= 695 1042
imp 1895 89
all 1896
imp 1897 89
* 183 753
s 1899
= 7 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 5
= 809 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 37
imp 1784 1914
imp 1046 1915
imp 1898 1916
all 1917
all 1918
all 1919
* 313 542
s 1921
= 7 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 5
= 549 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
= 1 142
imp 1936 1844
imp 1936 89
imp 1938 119
imp 1939 89
imp 1937 1940
imp 1941 89
imp 1942 89
imp 1784 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 558 1948
imp 541 1949
all 1950
all 1951
imp 558 1276
imp 541 1953
all 1954
all 1955
= 695 542
imp 1957 89
all 1958
imp 1959 89
imp 729 37
imp 1750 1961
imp 713 1962
imp 1960 1963
all 1964
all 1965
all 1966
imp 1967 89
imp 1956 1968
imp 1969 89
imp 1952 1970
imp 1935 1971
imp 1920 1972
imp 1894 1973
all 1974
all 1975
all 1976
all 1977
all 1978
all 1979
all 1980
= 7 753
imp 1982 89
all 1983
imp 1984 89
imp 355 1985
imp 541 1986
all 1987
all 1988
imp 777 37
imp 654 1990
imp 713 1991
imp 1960 1992
all 1993
all 1994
all 1995
= 128 549
imp 1997 89
all 1998
imp 1999 89
imp 1996 2000
imp 1989 2001
all 2002
all 2003
all 2004
= 7 1042
imp 2006 89
all 2007
imp 2008 89
imp 355 2009
imp 1886 2010
all 2011
all 2012
imp 1046 1991
imp 1898 2014
all 2015
all 2016
all 2017
= 695 591
imp 2019 89
all 2020
imp 2021 89
imp 2018 2022
imp 2013 2023
imp 2005 2024
all 2025
all 2026
all 2027
all 2028
= 7 542
imp 2030 89
all 2031
imp 2032 89
imp 355 2033
imp 541 2034
all 2035
all 2036
imp 1996 1837
imp 2037 2038
all 2039
all 2040
all 2041
all 2042
* 6 394
s 2044
= 184 2045
imp 2046 89
all 2047
imp 2048 89
* 1 2045
+ 2050 17
= 542 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2049 2056
imp 2057 89
imp 2058 89
imp 1276 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
= 695 17
imp 2066 89
all 2067
imp 2068 89
imp 2065 2069
imp 409 2070
imp 1967 2071
imp 1956 2072
all 2073
all 2074
all 2075
all 2076
all 2077
imp 777 453
imp 770 2079
all 2080
all 2081
= 695 142
imp 2083 89
all 2084
imp 2085 89
= 184 142
imp 2087 89
all 2088
imp 2089 89
= 7 414
imp 2091 89
all 2092
imp 2093 89
* 1 414
+ 2095 5
= 542 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
= 7 411
imp 2104 89
all 2105
imp 2106 89
* 1 411
+ 2108 5
= 542 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
imp 2116 37
imp 2103 2117
imp 2090 2118
imp 2086 2119
all 2120
all 2121
all 2122
= 184 455
imp 2124 89
all 2125
imp 2126 89
* 1 455
+ 2128 17
= 394 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
imp 2136 89
imp 453 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 409 2142
all 2143
imp 2123 2144
imp 2082 2145
all 2146
all 2147
all 2148
imp 201 89
imp 2150 219
all 2151
all 2152
+ 17 1192
+ 51 1194
= 2154 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 1041 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
* 542 5
+ 17 2169
* 542 1
+ 51 2171
= 2170 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 1678 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 1532 1659
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 409 2191
imp 259 2192
all 2193
imp 2194 89
imp 2185 2195
imp 2196 89
imp 2197 89
imp 219 2198
imp 2199 89
imp 2200 89
imp 259 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2168 2206
imp 259 2207
all 2208
all 2209
all 2210
+ 161 1192
+ 378 1194
= 2212 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 1202 2220
all 2221
all 2222
all 2223
all 2224
imp 1460 2180
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
+ 549 542
= 184 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 1446
all 2236
all 2237
+ 394 142
s 2239
* 2240 5
s 2241
= 695 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 127
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 89
imp 2238 2256
imp 2257 89
imp 2258 89
imp 804 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 2180
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 2185
imp 2230 2273
all 2274
all 2275
all 2276
all 2277
+ 17 268
= 1176 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
all 2286
all 2287
* 17 142
+ 2289 1192
* 17 127
+ 2291 1194
= 2290 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 1202 2299
all 2300
all 2301
all 2302
all 2303
+ 394 2169
+ 142 2171
= 2305 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
+ 127 2169
+ 17 2171
= 2314 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
+ 1541 2169
+ 161 2171
= 2323 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2322 2331
imp 2313 2332
all 2333
all 2334
all 2335
all 2336
all 2337
imp 2185 2272
imp 2230 2339
all 2340
all 2341
all 2342
all 2343
* 549 542
= 184 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 1446
all 2350
all 2351
* 394 142
s 2353
* 2354 5
s 2355
= 695 2356
imp 2357 89
all 2358
imp 2359 89
* 1 2356
+ 2361 127
= 17 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2360 2367
imp 2368 89
imp 2369 89
imp 2352 2370
imp 2371 89
imp 2372 89
imp 804 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 2180
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
all 2386
imp 2168 2387
all 2388
all 2389
all 2390
imp 453 2191
imp 259 2392
all 2393
imp 2185 1188
imp 2394 2395
imp 2230 2396
imp 255 2397
all 2398
all 2399
all 2400
all 2401
imp 1188 1165
imp 272 2403
all 2404
all 2405
all 2406
* 0 0
+ 2408 1
= 2409 0
imp 2410 89
all 2411
imp 2412 89
* 51 51
= 246 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
s 369
+ 2422 1
* 6 6
= 2423 2424
imp 2425 89
all 2426
imp 2427 89
all 2428
+ 369 1
= 2430 369
imp 2431 89
all 2432
imp 2433 89
imp 2428 89
imp 2434 2435
imp 2436 89
all 2437
= 2430 17
imp 2439 89
all 2440
imp 2441 89
= 184 2424
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2442 2447
imp 2448 89
= 2430 313
imp 2450 89
all 2451
imp 2452 89
s 313
+ 2454 1
= 2455 2424
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2453 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2449 2465
all 2466
all 2467
imp 2449 89
all 2469
imp 2470 89
all 2471
= 5 51
imp 2473 89
imp 202 1705
imp 2474 2475
imp 1188 2476
all 2477
all 2478
= 789 17
imp 2480 89
all 2481
imp 2482 89
imp 201 1705
imp 2483 2484
imp 1188 2485
all 2486
all 2487
= 592 127
imp 2489 89
all 2490
imp 2491 89
s 161
+ 2493 1
= 2494 163
imp 2495 89
all 2496
imp 2497 89
imp 123 2498
imp 255 2499
imp 2492 2500
all 2501
all 2502
all 2503
all 2504
= 7 369
imp 2506 89
all 2507
imp 2508 89
imp 1696 2509
all 2510
imp 2449 409
imp 2483 2512
all 2513
all 2514
all 2512
imp 1696 2516
all 2517
* 17 17
+ 2519 1
= 2520 127
imp 2521 89
all 2522
imp 2523 89
= 2430 127
imp 2525 89
all 2526
imp 2527 89
= 695 2424
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2528 2533
imp 2534 89
imp 2535 123
imp 2524 2536
all 2537
all 2538
all 2539
all 2536
imp 298 89
imp 2541 2542
imp 1696 2543
all 2544
imp 2545 89
imp 1696 2546
imp 2547 89
imp 1704 2548
imp 2548 1704
imp 2550 89
imp 2549 2551
imp 2552 89
all 2553
imp 446 89
imp 219 2555
imp 1696 2556
all 2557
imp 1697 1125
imp 446 2559
all 2560
imp 2561 89
imp 2483 2562
imp 2563 89
imp 2558 2564
imp 2446 2565
imp 2483 2566
all 2567
all 2568
= 789 788
imp 2570 89
all 2571
imp 2572 89
= 59 788
imp 2574 89
all 2575
imp 2576 89
= 1 788
imp 1697 2578
imp 2577 2579
all 2580
imp 2581 89
imp 2573 2582
imp 2583 89
imp 1704 2542
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 1697 2589
all 2590
imp 1704 259
all 2592
= 789 127
imp 2594 89
all 2595
imp 2596 89
imp 1697 1105
imp 527 2598
all 2599
imp 2600 89
imp 2597 2601
imp 2602 89
= 268 394
imp 2604 89
all 2605
imp 2606 89
= 1277 394
imp 2608 89
imp 1276 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 523 2614
imp 2615 89
imp 1272 2616
imp 2617 89
imp 713 829
all 2619
all 2620
imp 2621 1030
imp 2622 89
imp 2623 89
imp 804 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
+ 51 862
= 861 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2632 2641
imp 2618 2642
imp 2607 2643
imp 2603 2644
all 2645
all 2646
all 2647
imp 2185 89
imp 409 2649
imp 259 2650
imp 2648 2651
imp 2230 2652
all 2653
all 2654
all 2655
all 2656
+ 17 142
+ 2658 1192
+ 17 127
+ 2660 1194
= 2659 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 1202
all 2669
all 2670
all 2671
all 2672
imp 1202 2668
all 2674
all 2675
all 2676
all 2677
+ 127 17
+ 2679 1227
= 1226 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 1165
imp 1165 2687
imp 2689 89
imp 2688 2690
imp 2691 89
all 2692
all 2693
all 2694
= 1227 5
imp 2696 89
all 2697
imp 2698 89
imp 1202 2699
imp 2699 1202
imp 2701 89
imp 2700 2702
imp 2703 89
imp 120 2704
all 2705
all 2706
all 2707
all 2708
+ 1050 2169
+ 1600 2171
= 2710 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
= 2171 163
imp 2719 89
all 2720
imp 2721 89
imp 2722 1188
all 2723
+ 394 69
+ 142 70
= 2725 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2724 2733
imp 2718 2734
all 2735
all 2736
all 2737
all 2738
all 2739
imp 298 298
imp 102 2741
all 2742
imp 2743 89
imp 92 2744
imp 2745 89
imp 2746 89
imp 102 2747
imp 2748 89
all 2749
imp 446 298
imp 527 2751
all 2752
imp 2753 89
imp 298 2754
imp 2755 89
imp 2756 89
imp 446 2757
imp 2758 89
imp 527 298
imp 446 2760
all 2761
imp 2762 89
imp 446 2763
imp 2764 89
imp 2765 89
imp 298 2766
imp 2767 89
imp 2759 2768
all 2769
all 2770
all 2771
imp 398 298
imp 527 2773
all 2774
imp 2775 89
imp 527 2776
imp 2777 89
imp 2778 89
imp 446 2779
imp 2780 89
imp 446 2773
all 2782
imp 2783 89
imp 527 2784
imp 2785 89
imp 2786 89
imp 298 2787
imp 2788 89
imp 2781 2789
imp 1202 2790
all 2791
all 2792
all 2793
all 2794
= 127 0
imp 2796 1842
+ 1227 17
= 2798 127
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2090 2803
imp 2804 89
imp 389 2805
imp 2806 89
imp 2797 2807
imp 2808 89
imp 398 2760
all 2810
imp 2811 89
imp 446 2812
imp 2813 89
imp 2814 89
imp 527 2815
imp 2816 89
imp 2789 2817
imp 2809 2818
all 2819
all 2820
all 2821
all 2822
imp 2759 89
all 2824
imp 2825 89
imp 405 2826
all 2827
all 2828
all 2829
all 2826
all 2831
* 378 1
= 2833 163
imp 2834 89
all 2835
imp 2836 89
imp 1188 2837
all 2838
all 2839
all 2840
imp 1104 89
imp 2837 1188
imp 2842 2843
all 2844
all 2845
all 2846
= 268 142
imp 2848 89
all 2849
imp 2850 89
imp 398 527
imp 1682 2852
all 2853
imp 2854 89
imp 2851 2855
imp 2856 89
imp 2857 89
imp 2607 2858
imp 2859 89
* 17 394
= 59 2861
imp 2862 89
all 2863
imp 2864 89
= 59 2289
imp 2866 89
all 2867
imp 2868 89
= 59 2291
imp 2870 89
all 2871
imp 2872 89
imp 2869 2873
imp 2865 2874
imp 2860 2875
all 2876
all 2877
all 2878
all 2879
all 2880
imp 119 1188
all 2882
all 2883
= 55 17
imp 2885 89
all 2886
imp 2887 89
imp 298 1597
imp 446 2889
all 2890
imp 2891 89
imp 97 2892
imp 2893 89
imp 2894 89
imp 2888 2895
imp 2896 89
imp 1146 2897
all 2898
all 2899
= 59 378
imp 2901 89
all 2902
imp 2903 89
imp 2904 446
imp 446 2904
imp 2906 89
imp 2905 2907
imp 2908 89
imp 1149 2909
all 2910
all 2911
all 2912
imp 398 1144
all 2914
imp 2299 1202
imp 2915 2916
all 2917
all 2918
all 2919
all 2920
= 184 809
imp 2922 89
all 2923
imp 2924 89
v n11
* 5 2926
s 2927
+ 2928 1
= 2929 815
imp 2930 89
all 2931
imp 2932 89
+ 820 2927
= 142 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 355 2941
imp 2925 2942
all 2943
all 2944
s 720
* 2946 5
s 2947
= 695 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 127
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2961 89
imp 2945 2962
imp 2963 89
imp 2964 89
imp 804 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 753 5
+ 17 2974
* 753 1
+ 51 2976
= 2975 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2973 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
= 268 720
imp 2991 89
all 2992
imp 2993 89
= 1277 720
imp 2995 89
imp 1276 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 523 3001
imp 3002 89
imp 1272 3003
imp 3004 89
v n13
* 5 3006
s 3007
+ 3008 1
= 3009 815
imp 3010 89
all 3011
imp 3012 89
+ 820 3007
= 142 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3013 3019
imp 3020 89
imp 355 3021
imp 713 3022
all 3023
all 3024
imp 3025 1030
imp 3026 89
imp 3027 89
imp 804 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
* 2926 5
+ 17 3037
* 2926 1
+ 51 3039
= 3038 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3036 3048
imp 3005 3049
imp 2994 3050
imp 2603 3051
all 3052
all 3053
all 3054
= 592 394
imp 3056 89
all 3057
imp 3058 89
imp 1617 829
all 3060
all 3061
= 592 1622
imp 3063 89
all 3064
imp 3065 89
+ 1627 142
= 17 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
imp 3074 89
imp 3062 3075
imp 3076 89
imp 3077 89
imp 804 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
+ 127 860
+ 17 862
= 3087 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
= 127 17
imp 3095 3096
imp 859 3097
imp 3086 3098
imp 1307 3099
imp 3059 3100
imp 3055 3101
imp 2990 3102
all 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
= 17 208
imp 1288 2186
imp 2851 3112
imp 2603 3113
all 3114
all 3115
all 3116
imp 3117 2603
imp 2168 3118
imp 259 3119
imp 3111 3120
all 3121
all 3122
all 3123
* 183 5
+ 2519 3125
* 183 1
+ 51 3127
= 3126 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 1696 3135
all 3136
+ 2660 1
= 3138 5
imp 3139 89
all 3140
imp 3141 89
imp 201 3142
imp 1235 3143
all 3144
all 3145
all 3146
+ 5 127
= 184 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 123
imp 1235 3153
all 3154
all 3155
all 3156
imp 453 119
imp 770 3158
imp 1235 3159
all 3160
all 3161
all 3162
imp 1104 206
+ 163 1
= 3165 142
imp 3166 89
imp 1276 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 523 3172
imp 3173 89
imp 3164 3174
imp 3175 89
imp 3176 119
imp 1288 3177
all 3178
all 3179
all 3180
all 3181
imp 1597 89
imp 1704 3183
all 3184
imp 2904 298
imp 298 2904
imp 3187 89
imp 3186 3188
imp 3189 89
imp 1266 3190
all 3191
all 3192
all 3193
* 5 788
s 3195
+ 3196 1
= 3197 815
imp 3198 89
all 3199
imp 3200 89
+ 820 3195
= 142 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3201 3207
imp 3208 89
imp 355 3209
imp 713 3210
all 3211
all 3212
imp 3213 1030
imp 3214 89
imp 3215 89
imp 804 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
= 17 788
imp 1165 3225
imp 3224 3226
all 3227
all 3228
imp 1704 3229
all 3230
imp 1617 3210
all 3232
all 3233
imp 3234 3075
imp 3235 89
imp 3236 89
imp 804 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
* 788 17
= 5 3246
s 788
* 5 3248
s 3249
+ 3250 1
= 3251 815
imp 3252 89
all 3253
imp 3254 89
+ 820 3249
= 142 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 355 3263
imp 808 3264
all 3265
all 3266
imp 3267 848
imp 3268 89
imp 3269 89
imp 804 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
* 313 5
+ 17 3279
+ 127 318
= 3280 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
= 789 183
imp 3289 89
all 3290
imp 3291 89
= 1 183
imp 1697 3293
imp 878 3294
all 3295
imp 3296 89
imp 3292 3297
imp 3298 89
imp 3288 3299
imp 3278 3300
imp 2842 3301
imp 3247 3302
imp 3245 3303
all 3304
all 3305
all 3306
all 3307
s 549
= 184 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 1446
all 3314
all 3315
s 593
* 3317 5
s 3318
= 695 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 127
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 89
imp 3316 3333
imp 3334 89
imp 3335 89
imp 804 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
* 5 127
= 1 3345
imp 3344 3346
imp 1496 3347
all 3348
all 3349
all 3350
all 3351
imp 1041 259
all 3353
all 3354
imp 259 3355
all 3356
= 184 753
imp 3358 89
all 3359
imp 3360 89
imp 3361 3210
all 3362
all 3363
+ 1042 1
* 3309 5
s 3366
= 3365 3367
imp 3368 89
all 3369
imp 3370 89
* 1 3367
+ 3372 542
= 17 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3371 3378
imp 3379 89
imp 3380 89
imp 3364 3381
imp 3382 89
imp 3383 89
imp 804 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
+ 51 17
= 3393 127
imp 389 3394
= 143 51
imp 3396 89
all 3397
imp 3398 89
imp 3399 1104
imp 3400 89
imp 3395 3401
imp 3402 89
imp 808 3210
all 3404
all 3405
imp 3406 1485
imp 3407 89
imp 3408 89
imp 804 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3234 1636
imp 3418 89
imp 3419 89
imp 804 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
* 788 5
= 1 3429
imp 3428 3430
imp 3417 3431
imp 3403 3432
imp 3392 3433
all 3434
all 3435
all 3436
all 3437
all 3438
imp 2925 3210
all 3440
all 3441
+ 3309 1
= 3443 2948
imp 3444 89
all 3445
imp 3446 89
+ 2953 549
= 17 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
imp 3455 89
imp 3442 3456
imp 3457 89
imp 3458 89
imp 804 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
= 246 394
imp 3468 89
all 3469
imp 3470 89
+ 51 127
= 3472 142
imp 3471 3473
+ 394 1
= 3475 51
imp 3476 89
all 3477
imp 3478 89
imp 3479 2796
imp 3480 89
imp 3474 3481
imp 3482 89
+ 593 1
= 3484 1622
imp 3485 89
all 3486
imp 3487 89
+ 1627 394
= 17 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3488 3494
imp 3495 89
imp 3496 89
imp 3234 3497
imp 3498 89
imp 3499 89
imp 804 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
= 592 3367
imp 3509 89
all 3510
imp 3511 89
+ 3372 142
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
imp 3520 89
imp 3364 3521
imp 3522 89
imp 3523 89
imp 804 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 3301
imp 3508 3533
imp 3483 3534
imp 3467 3535
all 3536
all 3537
all 3538
all 3539
all 3540
all 3541
imp 405 216
imp 132 206
imp 3544 89
imp 3543 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
all 3550
all 3551
= 788 0
imp 3553 1124
= 246 788
imp 3555 89
all 3556
imp 3557 89
= 7 788
imp 3559 89
all 3560
imp 3561 89
+ 3246 1
= 3563 127
imp 3564 89
imp 3562 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3558 3570
imp 3571 89
imp 3554 3572
imp 3573 89
imp 713 3264
all 3575
all 3576
imp 3577 1030
imp 3578 89
imp 3579 89
imp 804 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
+ 17 598
+ 142 601
= 3589 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
= 789 313
imp 3598 89
all 3599
imp 3600 89
= 59 591
imp 3602 89
all 3603
imp 3604 89
= 1 313
imp 1697 3606
imp 3605 3607
all 3608
imp 3609 89
imp 3601 3610
imp 3611 89
imp 3597 3612
imp 3588 3613
imp 3574 3614
imp 3508 3615
imp 3392 3616
all 3617
all 3618
all 3619
all 3620
all 3621
hyp
mp 3542 3623 3623
mp 3622 3624 3623
intro 3625
intro 3626
imp 3471 386
imp 3479 206
imp 3629 89
imp 3628 3630
imp 3631 89
imp 3632 89
all 3633
= 25 542
imp 3635 89
all 3636
imp 3637 89
= 8 394
imp 3638 3639
+ 542 1
= 3641 17
imp 3642 89
all 3643
imp 3644 89
imp 3645 206
imp 3646 89
imp 3640 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
spec 3551 127 3623
spec 3652 51 3653
= 789 591
imp 3655 89
all 3656
imp 3657 89
= 59 593
imp 3659 89
all 3660
imp 3661 89
= 1 591
imp 1697 3663
imp 3662 3664
all 3665
imp 3666 89
imp 3658 3667
imp 3668 89
imp 3224 89
all 3670
imp 3671 89
spec 1088 788 3623
spec 3672 1 3673
= 789 593
imp 3675 89
all 3676
imp 3677 89
= 59 1042
imp 3679 89
all 3680
imp 3681 89
= 1 593
imp 1697 3683
imp 3682 3684
all 3685
imp 3686 89
imp 3678 3687
imp 3688 89
* 788 1
= 142 3690
imp 3553 206
+ 3429 1
= 3693 394
imp 3694 89
imp 3562 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3558 3700
imp 3701 89
imp 3692 3702
imp 3703 89
= 127 1
+ 142 1621
* 1042 1
+ 542 3707
= 3706 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 541 3264
all 3716
all 3717
s 3279
= 3484 3719
imp 3720 89
all 3721
imp 3722 89
* 1 3719
+ 3724 394
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3723 3730
imp 3731 89
imp 3732 89
imp 3718 3733
imp 3734 89
imp 3735 89
imp 804 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
= 246 542
imp 3745 89
all 3746
imp 3747 89
+ 51 5
= 3749 394
imp 3748 3750
= 3641 51
imp 3752 89
all 3753
imp 3754 89
imp 3755 1124
imp 3756 89
imp 3751 3757
imp 3758 89
= 184 2926
imp 3760 89
all 3761
imp 3762 89
imp 3763 3210
all 3764
all 3765
+ 2946 1
s 753
* 3768 5
s 3769
= 3767 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 720
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
imp 3783 89
imp 3766 3784
imp 3785 89
imp 3786 89
imp 804 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
= 184 900
imp 3796 89
all 3797
imp 3798 89
imp 3799 3210
all 3800
all 3801
+ 3768 1
s 809
* 3804 5
s 3805
= 3803 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 753
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3819 89
imp 3802 3820
imp 3821 89
imp 3822 89
imp 804 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
= 246 549
imp 3832 89
all 3833
imp 3834 89
= 3393 542
imp 3835 3836
+ 549 1
= 3838 51
imp 3839 89
all 3840
imp 3841 89
imp 3842 1104
imp 3843 89
imp 3837 3844
imp 3845 89
+ 17 3366
* 3309 1
+ 549 3848
= 3847 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
= 789 1042
imp 3857 89
all 3858
imp 3859 89
= 59 3309
imp 3861 89
all 3862
imp 3863 89
= 1 1042
imp 1697 3865
imp 3864 3866
all 3867
imp 3868 89
imp 3860 3869
imp 3870 89
imp 3856 3871
imp 3588 3872
imp 3795 3873
imp 3417 3874
imp 3846 3875
imp 3831 3876
= 184 3006
imp 3878 89
all 3879
imp 3880 89
imp 3881 3210
all 3882
all 3883
+ 3804 1
s 2926
* 3886 5
s 3887
= 3885 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 809
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
imp 3901 89
imp 3884 3902
imp 3903 89
imp 3904 89
imp 804 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
= 246 720
imp 3914 89
all 3915
imp 3916 89
= 3472 549
imp 3917 3918
+ 720 1
= 3920 51
imp 3921 89
all 3922
imp 3923 89
imp 3924 2796
imp 3925 89
imp 3919 3926
imp 3927 89
= 592 3806
imp 3929 89
all 3930
imp 3931 89
+ 3811 142
= 17 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3932 3938
imp 3939 89
imp 3940 89
imp 3802 3941
imp 3942 89
imp 3943 89
imp 804 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 3301
imp 3508 3953
imp 3928 3954
imp 3913 3955
all 3956
v n14
= 184 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 3210
all 3963
all 3964
+ 3886 1
s 900
* 3967 5
s 3968
= 3966 3969
imp 3970 89
all 3971
imp 3972 89
* 1 3969
+ 3974 2926
= 17 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3973 3980
imp 3981 89
imp 3982 89
imp 3965 3983
imp 3984 89
imp 3985 89
imp 804 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
= 246 753
imp 3995 89
all 3996
imp 3997 89
+ 51 142
= 3999 720
imp 3998 4000
+ 753 1
= 4002 51
imp 4003 89
all 4004
imp 4005 89
= 142 0
imp 4006 4007
imp 4008 89
imp 4001 4009
imp 4010 89
= 3484 3367
imp 4012 89
all 4013
imp 4014 89
+ 3372 394
= 17 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4015 4021
imp 4022 89
imp 4023 89
imp 3364 4024
imp 4025 89
imp 4026 89
imp 804 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
= 592 3888
imp 4036 89
all 4037
imp 4038 89
+ 3893 142
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4047 89
imp 3884 4048
imp 4049 89
imp 4050 89
imp 804 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 3301
imp 4035 4060
imp 4011 4061
imp 3994 4062
all 4063
all 4064
v n15
= 184 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 3210
all 4071
all 4072
+ 3967 1
s 3006
* 4075 5
s 4076
= 4074 4077
imp 4078 89
all 4079
imp 4080 89
* 1 4077
+ 4082 900
= 17 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4081 4088
imp 4089 89
imp 4090 89
imp 4073 4091
imp 4092 89
imp 4093 89
imp 804 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
= 246 809
imp 4103 89
all 4104
imp 4105 89
= 3472 753
imp 4106 4107
+ 809 1
= 4109 51
imp 4110 89
all 4111
imp 4112 89
imp 4113 2796
imp 4114 89
imp 4108 4115
imp 4116 89
= 592 3969
imp 4118 89
all 4119
imp 4120 89
+ 3974 142
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4121 4127
imp 4128 89
imp 4129 89
imp 3965 4130
imp 4131 89
imp 4132 89
imp 804 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 3301
imp 3508 4142
imp 4117 4143
imp 4102 4144
all 4145
all 4146
all 4147
v n16
= 184 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 3210
all 4154
all 4155
s 3958
* 4157 5
s 4158
= 3443 4159
imp 4160 89
all 4161
imp 4162 89
* 1 4159
+ 4164 549
= 17 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 4163 4170
imp 4171 89
imp 4172 89
imp 4156 4173
imp 4174 89
imp 4175 89
imp 804 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 3535
all 4185
all 4186
all 4187
all 4188
spec 3541 542 3623
spec 4189 394 4190
spec 4148 5 4191
spec 4065 1 4192
spec 3957 142 4193
spec 3877 17 4194
mp 3795 4195 3623
mp 3759 4196 3623
mp 3224 4197 3623
mp 3467 4198 3623
= 3365 3719
imp 4200 89
all 4201
imp 4202 89
+ 3724 542
= 17 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
imp 4211 89
imp 3718 4212
imp 4213 89
imp 4214 89
imp 804 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
subst 4223 127 1 3623 3623
mp 3744 4199 4224
mp 3715 4225 3623
intro 4226
imp 3553 2796
* 788 142
+ 4229 1
= 4230 394
imp 4231 89
imp 3562 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 3558 4237
imp 4238 89
imp 4228 4239
imp 4240 89
imp 3553 4007
* 788 394
+ 4243 1
= 4244 542
imp 4245 89
imp 3562 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 3558 4251
imp 4252 89
imp 4242 4253
imp 4254 89
= 3693 542
imp 4256 89
imp 3562 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 3558 4262
imp 4263 89
imp 3692 4264
imp 4265 89
= 142 1
imp 4266 4267
imp 4255 4268
= 3563 549
imp 4270 89
imp 3562 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 3558 4276
imp 4277 89
imp 3554 4278
imp 4279 89
= 3693 549
imp 4281 89
imp 3562 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 3558 4287
imp 4288 89
imp 3692 4289
imp 4290 89
imp 4291 119
imp 4280 4292
all 4293
= 3165 720
imp 4295 89
imp 1276 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 523 4301
imp 4302 89
imp 3164 4303
imp 4304 89
imp 4305 119
imp 3005 4306
all 4307
all 4308
spec 3181 142 3623
spec 4309 788 4310
spec 4294 127 4311
spec 4269 1 4312
mp 4241 4313 3623
mp 3704 4314 3623
mp 3705 4227 4315
intro 4316
+ 3690 0
= 4318 142
imp 4319 89
imp 3558 4320
imp 4321 89
= 3563 542
imp 4323 89
imp 3562 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 3558 4329
imp 4330 89
imp 3554 4331
imp 4332 89
imp 3697 4333
imp 4259 4280
all 4335
= 1090 549
imp 4337 89
imp 453 4338
imp 4339 89
imp 4340 3005
all 4341
all 4342
spec 1292 142 3623
spec 4343 788 4344
spec 4336 1 4345
spec 4334 0 4346
+ 51 51
= 4348 788
spec 3556 51 3623
= 1 4348
= 4348 1
+ 51 0
s 4353
= 4354 208
add0 51
law 4356
refl 4354
law 4358
subst 4355 4353 51 4357 4359
addS 51 0
law 4361
subst 4352 4354 788 4360 4362
refl 4348
law 4364
subst 4351 4348 788 4363 4365
refl 788
law 4367
subst 2578 788 4348 4366 4368
mp 4349 4350 4369
intro 4370
mp 3558 3623 4371
+ 3429 0
= 4373 1
refl 142
law 4375
subst 1751 142 3690 3623 4376
+ 1 1
= 3429 1
* 4348 1
* 4348 5
= 4381 1
+ 55 55
+ 790 790
= 4384 1
+ 1 55
+ 5 790
= 4387 8
spec 56 1 3623
refl 4386
law 4390
subst 4388 55 1 4389 4391
+ 1 790
= 4384 4393
refl 4383
law 4395
subst 4394 55 1 4389 4396
subst 4385 4386 4378 4392 4397
= 4380 4383
* 3749 1
+ 55 59
= 4400 4401
all 4402
spec 80 51 3623
spec 4403 51 4404
spec 4399 1 4405
subst 4382 4383 4378 4398 4406
= 3429 64
refl 3690
law 4409
subst 4408 788 4348 4366 4410
subst 4379 4380 4378 4407 4411
subst 3430 3690 4378 4412 4410
+ 4378 0
add0 4378
law 4415
+ 1 0
= 4373 4417
refl 4318
law 4419
subst 4418 3690 4378 4412 4420
subst 4374 4414 4378 4416 4421
subst 4374 4378 3690 4413 4422
subst 4374 3690 142 4377 4423
mp 4319 4372 4424
intro 4425
mp 4322 4347 4426
mp 3704 4317 4427
intro 4428
= 695 3770
imp 4430 89
all 4431
imp 4432 89
+ 3775 127
= 17 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4433 4439
imp 4440 89
imp 4441 89
imp 3766 4442
imp 4443 89
imp 4444 89
imp 804 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 3430
imp 3417 4454
imp 3846 4455
imp 3831 4456
= 695 3806
imp 4458 89
all 4459
imp 4460 89
+ 3811 127
= 17 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 4469 89
imp 3802 4470
imp 4471 89
imp 4472 89
imp 804 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 3430
imp 3245 4482
imp 3928 4483
imp 3913 4484
all 4485
= 3393 720
imp 3998 4487
imp 4006 1104
imp 4489 89
imp 4488 4490
imp 4491 89
= 695 3888
imp 4493 89
all 4494
imp 4495 89
+ 3893 127
= 17 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4496 4502
imp 4503 89
imp 4504 89
imp 3884 4505
imp 4506 89
imp 4507 89
imp 804 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 3430
imp 3417 4517
imp 4492 4518
imp 3994 4519
all 4520
all 4521
= 3365 4077
imp 4523 89
all 4524
imp 4525 89
+ 4082 542
= 17 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4526 4532
imp 4533 89
imp 4534 89
imp 4073 4535
imp 4536 89
imp 4537 89
imp 804 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 3433
all 4547
all 4548
all 4549
spec 3438 542 3623
spec 4550 394 4551
spec 4522 5 4552
spec 4486 1 4553
spec 4457 142 4554
mp 3795 4555 3623
mp 3759 4556 3623
mp 3224 4557 3623
mp 3467 4558 3623
mp 3691 4429 4559
mp 3689 3623 4560
intro 4561
gen 4562
mp 3671 3674 4563
intro 4564
dne 4565
mp 3669 3623 4566
intro 4567
gen 4568
mp 3634 3654 4569
intro 4570
dne 4571
intro 4572
intro 4573
intro 4574
intro 4575
intro 4576
gen 4577
gen 4578
gen 4579
gen 4580
gen 4581
mp 3622 3627 4582
intro 4583
imp 302 294
spec 221 5 3623
spec 4585 1 4586
mp 215 4587 3623
imp 1837 402
imp 147 206
imp 4590 89
imp 4589 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
spec 4594 1 3623
intro 3623
mp 3543 3623 4598
mp 132 3623 3623
intro 4600
dne 4601
intro 4602
mp 3544 4599 4603
intro 4604
mp 3547 4597 4605
intro 4606
mp 4596 3623 4607
intro 4608
gen 4609
mp 218 4588 4610
intro 4611
dne 4612
mp 3550 3623 4613
intro 4614
= 4417 5
imp 219 4616
= 0 0
imp 123 4618
imp 4619 89
imp 4617 4620
imp 4621 89
spec 3548 0 3623
+ 5 0
= 4624 1
spec 229 1 3623
spec 228 5 4626
mp 219 4627 3623
mp 123 4628 3623
add0 1
law 4630
subst 4625 1 5 4629 4631
intro 4632
mp 4617 3623 4633
refl 0
law 4635
intro 4636
mp 4619 4634 4637
intro 4638
mp 4622 4623 4639
intro 4640
mp 3550 3623 4641
intro 4642
mp 215 4615 4643
intro 4644
dne 4645
gen 4646
gen 4647
mp 3552 4584 4648
intro 4649
= 3484 2948
imp 4651 89
all 4652
imp 4653 89
+ 2953 394
= 17 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
imp 4662 89
imp 3442 4663
imp 4664 89
imp 4665 89
imp 804 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
* 788 127
= 17 4675
imp 2796 89
imp 1617 3264
all 4678
all 4679
imp 4680 1636
imp 4681 89
imp 4682 89
imp 804 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 3613
imp 4677 4692
imp 4676 4693
imp 4674 4694
= 592 3770
imp 4696 89
all 4697
imp 4698 89
+ 3775 142
= 17 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4699 4705
imp 4706 89
imp 4707 89
imp 3766 4708
imp 4709 89
imp 4710 89
imp 804 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
= 5 4229
imp 4007 89
imp 3361 3264
all 4722
all 4723
= 695 3367
imp 4725 89
all 4726
imp 4727 89
+ 3372 127
= 17 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4728 4734
imp 4735 89
imp 4736 89
imp 4724 4737
imp 4738 89
imp 4739 89
imp 804 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 3300
imp 4721 4749
imp 4720 4750
imp 4719 4751
all 4752
imp 3952 3303
all 4754
all 4755
spec 3307 142 3623
spec 4756 17 4757
spec 4753 5 4758
spec 4695 1 4759
mp 3532 4760 3623
= 3999 394
imp 3748 4762
imp 3755 4007
imp 4764 89
imp 4763 4765
imp 4766 89
imp 3442 2962
imp 4768 89
imp 4769 89
imp 804 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
= 1 4675
imp 4778 4779
imp 3392 4780
imp 4767 4781
imp 3795 4782
+ 51 394
= 4784 542
imp 3835 4785
= 394 0
imp 3842 4787
imp 4788 89
imp 4786 4789
imp 4790 89
= 592 2948
imp 4792 89
all 4793
imp 4794 89
+ 2953 142
= 17 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4795 4801
imp 4802 89
imp 4803 89
imp 3442 4804
imp 4805 89
imp 4806 89
imp 804 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 4454
imp 4791 4816
imp 3831 4817
all 4818
= 3393 549
imp 3917 4820
imp 3924 1104
imp 4822 89
imp 4821 4823
imp 4824 89
imp 3417 4482
imp 4825 4826
imp 3913 4827
all 4828
all 4829
= 3365 3969
imp 4831 89
all 4832
imp 4833 89
+ 3974 542
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4834 4840
imp 4841 89
imp 4842 89
imp 3965 4843
imp 4844 89
imp 4845 89
imp 804 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 3433
all 4855
all 4856
all 4857
spec 3438 394 3623
spec 4858 142 4859
spec 4830 127 4860
spec 4819 17 4861
spec 4783 5 4862
mp 3467 4863 3623
mp 3483 4864 3623
mp 3508 4865 3623
mp 3532 4866 3623
mp 3247 4761 4867
= 0 17
= 0 1
imp 4870 89
imp 259 4871
spec 204 0 3623
spec 4872 17 4873
imp 3364 4737
imp 4875 89
imp 4876 89
imp 804 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 259
imp 3224 259
all 4887
spec 3356 788 3623
mp 3558 4889 4371
spec 4888 127 4890
spec 4886 17 4891
mp 3508 4892 3623
mp 523 4874 4893
refl 17
law 4895
subst 1105 17 0 3623 4896
mp 4869 4894 4897
intro 4898
mp 2842 4868 4899
mp 3278 4900 3623
mp 3288 4901 3623
intro 4902
intro 4903
intro 4904
intro 4905
intro 4906
intro 4907
gen 4908
gen 4909
gen 4910
gen 4911
gen 4912
gen 4913
mp 3542 4650 4914
intro 4915
* 17 788
= 4917 1
+ 5 5
= 1 3246
= 3246 1
* 4348 17
= 4922 1
* 51 17
+ 4924 4924
= 4925 1
+ 17 4924
= 4927 25
spec 56 5 3623
refl 4387
law 4930
subst 4928 790 5 4929 4931
+ 1 4924
= 4925 4933
refl 4384
law 4935
subst 4934 790 5 4929 4936
subst 4926 4387 4919 4932 4937
spec 4399 5 4405
subst 4923 4384 4919 4938 4939
* 1 17
= 3246 4941
refl 3429
law 4943
subst 4942 788 4348 4366 4944
subst 4921 4381 4919 4940 4945
subst 4920 3429 4919 4946 4944
* 5 4348
* 17 4348
= 4949 1
* 5 51
+ 4951 4951
* 17 51
+ 4953 4953
= 4954 1
+ 5 4951
+ 17 4953
= 4957 25
spec 53 5 3623
refl 4956
law 4960
subst 4958 4951 5 4959 4961
+ 1 4953
= 4954 4963
refl 4952
law 4965
subst 4964 4951 5 4959 4966
subst 4955 4956 4919 4962 4967
* 17 246
+ 4953 70
= 4969 4970
* 127 8
+ 163 268
= 4972 4973
all 4974
spec 74 5 3623
spec 4975 51 4976
spec 4971 51 4977
subst 4950 4952 4919 4968 4978
= 4917 70
refl 3195
law 4981
subst 4980 788 4348 4366 4982
subst 4918 4948 4919 4979 4983
subst 4918 4919 3429 4947 4984
imp 3313 3210
all 4986
all 4987
imp 4988 3333
imp 4989 89
imp 4990 89
imp 804 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
= 184 2946
imp 5000 89
all 5001
imp 5002 89
imp 5003 3210
all 5004
all 5005
s 1042
* 5007 5
s 5008
= 695 5009
imp 5010 89
all 5011
imp 5012 89
* 1 5009
+ 5014 127
= 17 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5013 5020
imp 5021 89
imp 5022 89
imp 5006 5023
imp 5024 89
imp 5025 89
imp 804 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
= 1 4917
imp 5034 5035
imp 3508 5036
= 184 3768
imp 5038 89
all 5039
imp 5040 89
imp 5041 3210
all 5042
all 5043
s 3309
* 5045 5
s 5046
= 695 5047
imp 5048 89
all 5049
imp 5050 89
* 1 5047
+ 5052 127
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5051 5058
imp 5059 89
imp 5060 89
imp 5044 5061
imp 5062 89
imp 5063 89
imp 804 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
= 1 3195
imp 5072 5073
imp 3532 5074
all 5075
imp 4999 5073
imp 3417 5077
all 5078
all 5079
spec 3351 788 3623
spec 5080 17 5081
spec 5076 5 5082
spec 5037 1 5083
mp 3417 5084 3623
imp 541 3210
all 5086
all 5087
= 592 3719
imp 5089 89
all 5090
imp 5091 89
+ 3724 142
= 17 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5092 5098
imp 5099 89
imp 5100 89
imp 5088 5101
imp 5102 89
imp 5103 89
imp 804 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
= 313 1
+ 17 51
+ 1 127
= 128 5115
spec 15 17 3623
spec 5116 51 5117
+ 127 51
= 1 5119
= 5119 1
+ 17 0
s 5122
+ 127 0
s 5124
= 5125 208
add0 17
law 5127
refl 5123
law 5129
subst 5126 5122 17 5128 5130
addS 17 0
law 5132
subst 5121 5123 183 5131 5133
refl 5114
law 5135
subst 5120 5114 183 5134 5136
subst 5113 5114 3393 5118 5137
refl 183
law 5139
subst 3606 183 3393 5138 5140
= 1 3472
mp 3395 3623 3623
intro 5143
intro 5144
mp 3402 3623 5145
intro 5146
dne 5147
imp 4778 259
spec 4888 142 4890
spec 5149 127 5150
mp 3392 5151 3623
mp 389 5148 5152
refl 3393
law 5154
subst 5142 3393 127 5153 5155
subst 4267 3393 183 5141 5156
subst 5112 127 183 5157 3623
mp 4999 5085 5158
subst 119 3195 3429 4985 5159
intro 5160
intro 5161
intro 5162
intro 5163
gen 5164
gen 5165
gen 5166
gen 5167
gen 5168
mp 3439 4916 5169
intro 5170
imp 1430 259
all 5172
imp 3354 5173
all 5174
imp 1403 259
all 5176
ind 3354
imp 978 1026
all 5179
all 5180
imp 5181 1392
imp 5182 89
imp 5183 89
imp 804 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 879
spec 1405 5 3623
spec 5193 1 5194
mp 1403 5195 3623
refl 1
law 5197
subst 1698 1 51 5196 5198
spec 107 51 3623
subst 259 51 1 5199 5200
intro 5201
gen 5202
mp 5177 5178 5203
* 1 142
= 5 5205
imp 5206 89
imp 1647 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 3344 5212
imp 1046 1518
all 5214
all 5215
imp 5216 1419
imp 5217 89
imp 5218 89
imp 804 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
* 1 394
= 5 5228
imp 5229 89
imp 859 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5227 5235
all 5236
spec 1471 17 3623
spec 5237 5 5238
spec 5213 1 5239
mp 1430 5240 3623
mp 1462 3623 3623
intro 5242
intro 5243
mp 1464 3623 5244
intro 5245
dne 5246
refl 5
law 5248
subst 1125 5 1461 5247 5249
spec 266 1 3623
spec 265 127 5251
imp 1647 259
spec 5253 1 3623
mp 1460 3623 3623
intro 5255
intro 5256
mp 1464 3623 5257
intro 5258
dne 5259
mp 1460 5254 5260
mp 259 5252 5261
mp 389 5262 3623
subst 259 1461 5 5250 5263
mp 255 3623 5264
intro 5265
gen 5266
mp 1467 5241 5267
intro 5268
dne 5269
intro 5270
gen 5271
intro 5272
gen 5273
mp 5175 5204 5274
intro 5275
gen 5276
mp 3357 5171 5277
intro 5278
* 142 542
s 5280
+ 5281 1
= 5282 3319
imp 5283 89
all 5284
imp 5285 89
+ 3324 5280
= 17 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 3316 5295
imp 5296 89
imp 5297 89
imp 804 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5003 1518
all 5307
all 5308
= 592 5009
imp 5310 89
all 5311
imp 5312 89
+ 5014 142
= 17 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5313 5319
imp 5320 89
imp 5321 89
imp 5309 5322
imp 5323 89
imp 5324 89
imp 804 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5309 5023
imp 5334 89
imp 5335 89
imp 804 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 119
imp 5333 5345
imp 5041 829
all 5347
all 5348
= 592 5047
imp 5350 89
all 5351
imp 5352 89
+ 5052 142
= 17 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
imp 5361 89
imp 5349 5362
imp 5363 89
imp 5364 89
imp 804 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5349 5061
imp 5374 89
imp 5375 89
imp 804 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 119
imp 5373 5385
all 5386
imp 808 2942
all 5388
all 5389
imp 5390 1485
imp 5391 89
imp 5392 89
imp 804 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5390 848
imp 5402 89
imp 5403 89
imp 804 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 119
imp 5401 5413
all 5414
all 5415
spec 1501 127 3623
spec 5416 183 5417
spec 5387 1 5418
spec 5346 3345 5419
mp 3344 5420 3623
* 127 549
s 5422
+ 5423 1
= 5424 5009
imp 5425 89
all 5426
imp 5427 89
+ 5014 5422
= 17 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5428 5434
imp 5435 89
imp 5436 89
imp 5309 5437
imp 5438 89
imp 5439 89
imp 804 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 1647 5448
imp 1046 829
all 5450
all 5451
* 127 720
s 5453
+ 5454 1
= 5455 1055
imp 5456 89
all 5457
imp 5458 89
+ 1060 5453
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
imp 5467 89
imp 5452 5468
imp 5469 89
imp 5470 89
imp 804 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 2632 5479
all 5480
spec 1083 127 3623
spec 5481 17 5482
spec 5449 5 5483
mp 1496 5484 3623
mp 5306 5421 5485
intro 5486
intro 5487
gen 5488
gen 5489
gen 5490
gen 5491
mp 3352 5279 5492
intro 5493
+ 17 1621
+ 51 3707
= 5495 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 3588 5504
imp 2618 5505
imp 2607 5506
imp 2603 5507
all 5508
all 5509
all 5510
+ 51 601
= 3589 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 3278 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
= 6 6
= 183 208
+ 17 833
* 593 1
+ 51 5529
= 5528 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 3588 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
+ 51 3848
= 3847 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 3588 5552
imp 1288 5553
imp 2851 5554
imp 2603 5555
all 5556
all 5557
all 5558
imp 5559 3612
imp 5543 5560
imp 259 5561
imp 5527 5562
= 313 208
imp 1041 5504
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
+ 17 2947
* 2946 1
+ 51 5571
= 5570 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 1532 5580
imp 1288 5581
imp 2851 5582
imp 2603 5583
all 5584
all 5585
all 5586
imp 5587 3669
imp 5569 5588
imp 259 5589
imp 5564 5590
all 5591
spec 3123 6 3623
spec 5592 3248 5593
spec 5563 5 5594
refl 6
law 5596
mp 5526 5595 5597
imp 1696 259
imp 3558 5599
imp 123 259
imp 255 5601
all 5602
spec 140 51 3623
spec 5603 788 5604
spec 5600 5 5605
= 2 51
imp 5607 89
all 5608
imp 5609 89
imp 112 250
spec 190 0 3623
spec 5611 51 5612
spec 112 51 3623
mp 5610 5613 5614
mp 3558 5606 5615
imp 1696 1696
imp 2573 5617
imp 123 1696
imp 2483 5619
all 5620
spec 140 788 3623
spec 5621 788 5622
spec 5618 5 5623
+ 788 0
= 5625 788
spec 2571 0 3623
= 5625 1
+ 4348 0
add0 4348
law 5630
= 5625 4417
refl 5625
law 5633
subst 5632 788 4348 4366 5634
subst 5628 5629 4348 5631 5635
subst 5628 4348 788 4369 5636
mp 5626 5627 5637
intro 5638
mp 2573 5624 5639
subst 1125 5 3246 3623 5249
= 8 4229
imp 5642 89
all 5643
imp 5644 89
* 788 51
= 5646 1
* 4348 51
= 5648 1
+ 2414 2414
= 5650 1
+ 51 2414
= 5652 246
spec 56 51 3623
refl 5652
law 5655
subst 5653 2414 51 5654 5656
+ 1 2414
= 5650 5658
refl 5650
law 5660
subst 5659 2414 51 5654 5661
subst 5651 5652 4348 5657 5662
spec 4399 51 4405
subst 5649 5650 4348 5663 5664
= 5646 52
refl 5646
law 5667
subst 5666 788 4348 4366 5668
subst 5647 5648 4348 5665 5669
subst 5647 4348 788 4369 5670
+ 5646 1
= 5672 3429
imp 5673 89
all 5674
imp 5675 89
imp 259 5676
imp 2573 5677
= 3563 3429
imp 5679 89
all 5680
imp 5681 89
imp 123 5682
imp 2573 5683
all 5684
= 3563 163
imp 5686 89
all 5687
imp 5688 89
imp 123 5689
imp 2597 5690
all 5691
all 5692
spec 172 788 3623
spec 5693 788 5694
spec 5685 51 5695
spec 5678 17 5696
spec 107 788 3623
mp 2573 5697 5698
imp 4869 89
= 2 127
imp 5701 89
all 5702
imp 5703 89
imp 4871 259
imp 112 5705
spec 225 0 3623
spec 5706 17 5707
spec 112 17 3623
mp 5704 5708 5709
subst 206 0 17 3623 4636
mp 1104 3623 5711
intro 5712
mp 5700 5710 5713
mp 523 5699 5714
subst 5645 5646 788 5671 5715
subst 1696 3246 5 5641 5716
mp 2483 5640 5717
mp 2483 5616 5718
mp 255 5598 5719
* 127 127
s 5721
+ 5722 1
= 5723 696
imp 5724 89
all 5725
imp 5726 89
+ 701 5721
= 17 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5727 5733
imp 5734 89
imp 5735 89
imp 3577 5736
imp 5737 89
imp 5738 89
imp 804 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
+ 2519 3279
+ 51 318
= 5748 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5747 5757
imp 5758 89
* 1 1
spec 5523 5760 3623
* 142 142
s 5762
+ 5763 1
= 5764 3719
imp 5765 89
all 5766
imp 5767 89
+ 3724 5762
= 17 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5768 5774
imp 5775 89
imp 5776 89
imp 3718 5777
imp 5778 89
imp 5779 89
imp 804 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
+ 17 17
+ 127 127
= 5790 1
= 4675 1
* 4348 127
= 5793 1
* 51 127
+ 5795 5795
= 5796 1
+ 127 5795
= 5798 128
spec 56 17 3623
refl 4927
law 5801
subst 5799 4924 17 5800 5802
+ 1 5795
= 5796 5804
refl 4925
law 5806
subst 5805 4924 17 5800 5807
subst 5797 4927 5789 5803 5808
spec 4399 17 4405
subst 5794 4925 5789 5809 5810
= 4675 1461
refl 3246
law 5813
subst 5812 788 4348 4366 5814
subst 5792 4922 5789 5811 5815
subst 4779 3246 5789 5816 5814
subst 5791 3246 5 5641 5817
+ 720 720
= 184 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 3264
all 5824
all 5825
s 1308
+ 5827 1
+ 542 542
s 5829
* 5830 5
s 5831
= 5828 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 1308
= 17 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
imp 5845 89
imp 5826 5846
imp 5847 89
imp 5848 89
imp 804 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 4691 5857
+ 753 542
= 184 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 3264
all 5864
all 5865
+ 549 142
s 5867
* 5868 5
s 5869
= 1543 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 1541
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
imp 5883 89
imp 5866 5884
imp 5885 89
imp 5886 89
imp 804 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 3588 5895
all 5896
+ 809 542
= 184 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 3264
all 5903
all 5904
+ 720 142
s 5906
* 5907 5
s 5908
= 1543 5909
imp 5910 89
all 5911
imp 5912 89
* 1 5909
+ 5914 1541
= 17 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5913 5920
imp 5921 89
imp 5922 89
imp 5905 5923
imp 5924 89
imp 5925 89
imp 804 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 3588 5934
all 5935
all 5936
imp 4691 5937
imp 1537 3264
all 5939
all 5940
imp 5941 1561
imp 5942 89
imp 5943 89
imp 804 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 3588 5952
all 5953
all 5954
imp 3588 5955
all 5956
spec 1578 3248 3623
spec 5957 17 5958
spec 5938 1 5959
mp 3278 5960 3623
spec 5897 17 5961
spec 5858 1 5962
mp 3278 5963 3623
subst 5788 5789 5 5818 5964
mp 5747 3623 5965
+ 5721 3279
= 5967 5749
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
+ 5721 318
= 5748 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
+ 5721 598
+ 5762 601
= 5983 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
+ 5762 598
+ 17 601
= 5992 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
= 5983 5993
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6000 6007
imp 5991 6008
+ 5762 833
+ 127 5529
= 6010 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
+ 127 833
+ 17 5529
= 6019 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
= 6010 6020
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6027 6034
imp 6018 6035
all 6036
+ 127 3707
= 3706 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
+ 127 1621
+ 17 3707
= 6046 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
= 3706 6047
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6054 6061
imp 6045 6062
all 6063
all 6064
spec 1223 6 3623
spec 6065 5760 6066
spec 6037 369 6067
spec 6009 51 6068
+ 127 598
= 6070 3590
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
= 6070 5993
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
+ 161 601
= 5983 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6084 6092
imp 6077 6093
+ 142 833
+ 394 5529
= 6095 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
+ 1308 833
* 394 17
+ 6105 5529
= 6104 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6027 6113
imp 6103 6114
all 6115
+ 394 1621
+ 142 3707
= 6117 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
+ 1541 1621
+ 161 3707
= 6126 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6054 6134
imp 6125 6135
all 6136
all 6137
+ 394 3366
+ 142 3848
= 6139 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
+ 127 3366
+ 17 3848
= 6148 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
+ 1541 3366
+ 161 3848
= 6157 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6156 6165
imp 6147 6166
all 6167
all 6168
all 6169
spec 2337 6 3623
spec 6170 1 6171
spec 6138 5 6172
spec 6116 1 6173
spec 6094 5 6174
mp 3288 6175 3623
mp 3288 6176 3623
mp 5982 6069 6177
spec 3136 5 3623
mp 2483 6179 5718
mp 5974 6178 6180
mp 5756 5966 6181
intro 6182
mp 5759 5761 6183
intro 6184
mp 5525 5720 6185
= 51 142
= 789 394
imp 6188 89
all 6189
imp 6190 89
= 51 1
imp 6192 89
imp 1696 6193
spec 204 51 3623
spec 6194 142 6195
spec 5618 142 5623
mp 2573 6197 5639
subst 1751 142 4243 3623 4376
* 788 549
= 8 6200
imp 6201 89
all 6202
imp 6203 89
spec 5678 394 5696
mp 2573 6205 5698
= 0 394
imp 6207 89
= 2 542
imp 6209 89
all 6210
imp 6211 89
spec 5706 394 5707
spec 112 394 3623
mp 6212 6213 6214
subst 206 0 394 3623 4636
mp 4787 3623 6216
intro 6217
mp 6208 6215 6218
mp 3748 6206 6219
subst 6204 5646 788 5671 6220
subst 1696 4243 142 6199 6221
mp 6191 6198 6222
mp 6191 6196 6223
= 3484 593
imp 6225 89
all 6226
imp 6227 89
+ 542 1621
= 6229 5496
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
+ 549 3366
= 6237 6149
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
= 3365 1042
imp 6245 89
all 6246
imp 6247 89
= 394 1
imp 2009 6249
imp 6248 6250
imp 6244 6251
+ 127 2947
+ 17 5571
= 6253 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
= 7 3309
imp 6262 89
all 6263
imp 6264 89
imp 6265 119
imp 3313 6266
imp 6261 6267
all 6268
spec 3162 591 3623
spec 6269 142 6270
spec 6252 51 6271
= 6117 5496
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
+ 394 3707
= 6229 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
+ 542 3848
= 6237 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
+ 542 3366
= 6296 6149
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 6244
imp 6295 6304
+ 720 2947
+ 127 5571
= 6306 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
= 6306 6254
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6261 6321
imp 6314 6322
all 6323
+ 142 3769
* 3768 1
+ 127 6326
= 6325 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
+ 127 3769
+ 17 6326
= 6335 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
= 6325 6336
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6343 6350
imp 6334 6351
all 6352
all 6353
spec 1223 591 3623
spec 6354 142 6355
spec 6324 127 6356
spec 6305 51 6357
= 6117 3708
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
= 3847 6288
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6303 6372
= 5570 6307
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6261 6380
all 6381
spec 1247 591 3623
spec 6382 127 6383
spec 6373 142 6384
mp 6365 6385 3623
mp 6287 6358 6386
imp 2925 3264
all 6388
all 6389
= 3365 2948
imp 6391 89
all 6392
imp 6393 89
+ 2953 542
= 17 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6394 6400
imp 6401 89
imp 6402 89
imp 6390 6403
imp 6404 89
imp 6405 89
imp 804 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6390 2962
imp 6415 89
imp 6416 89
imp 804 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 3763 3264
all 6426
all 6427
imp 6428 4708
imp 6429 89
imp 6430 89
imp 804 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6428 4442
imp 6440 89
imp 6441 89
imp 804 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 119
imp 6439 6451
imp 3799 3264
all 6453
all 6454
imp 6455 3941
imp 6456 89
imp 6457 89
imp 804 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6455 4470
imp 6467 89
imp 6468 89
imp 804 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 119
imp 6466 6478
all 6479
imp 3267 1485
imp 6481 89
imp 6482 89
imp 804 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 3278 119
imp 6491 6492
all 6493
all 6494
spec 1501 3248 3623
spec 6495 394 6496
spec 6480 1 6497
spec 6452 127 6498
imp 3718 5101
imp 6500 89
imp 6501 89
imp 804 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 3553 4787
* 788 542
+ 6512 1
= 6513 394
imp 6514 89
imp 3562 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 3558 6520
imp 6521 89
imp 6511 6522
imp 6523 89
= 3563 394
imp 6525 89
imp 3562 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 3558 6531
imp 6532 89
imp 3554 6533
imp 6534 89
imp 3553 1104
+ 4675 1
= 6537 542
imp 6538 89
imp 3562 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 3558 6544
imp 6545 89
imp 6536 6546
imp 6547 89
imp 4266 1324
imp 6548 6549
spec 4294 5 4311
spec 6550 394 6551
imp 206 1104
+ 3345 1
= 6554 542
imp 6555 89
imp 409 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 259 6561
imp 6562 89
imp 6553 6563
imp 6564 89
= 3443 3770
imp 6566 89
all 6567
imp 6568 89
+ 3775 549
= 17 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6569 6575
imp 6576 89
imp 6577 89
imp 3766 6578
imp 6579 89
imp 6580 89
imp 804 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
= 127 788
imp 2699 6590
imp 4481 6591
= 1194 5
imp 6593 89
all 6594
imp 6595 89
= 142 788
imp 6596 6597
imp 3224 6598
all 6599
spec 3230 17 3623
mp 2603 6601 3623
spec 6600 542 6602
spec 6592 142 6603
mp 6589 6604 3623
mp 2607 6605 3623
subst 6565 17 788 6606 3623
mp 6535 6552 6607
+ 4243 0
= 6609 142
imp 6610 89
imp 3558 6611
imp 6612 89
= 542 0
imp 3553 6614
+ 6200 1
= 6616 542
imp 6617 89
imp 3562 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 3558 6623
imp 6624 89
imp 6615 6625
imp 6626 89
imp 6517 6627
spec 4336 394 4345
spec 6628 0 6629
+ 6512 0
= 6631 1
+ 394 394
= 1 6512
= 6512 1
* 4348 394
* 4348 542
= 6637 1
* 51 394
+ 6639 6639
* 51 542
+ 6641 6641
= 6642 1
+ 394 6639
+ 542 6641
= 6645 3641
spec 56 394 3623
refl 6644
law 6648
subst 6646 6639 394 6647 6649
+ 1 6641
= 6642 6651
refl 6640
law 6653
subst 6652 6639 394 6647 6654
subst 6643 6644 6633 6650 6655
spec 4399 394 4405
subst 6638 6640 6633 6656 6657
* 1 542
= 6512 6659
refl 4243
law 6661
subst 6660 788 4348 4366 6662
subst 6635 6636 6633 6658 6663
subst 6634 4243 6633 6664 6662
+ 6633 0
add0 6633
law 6667
= 6631 4417
refl 6609
law 6670
subst 6669 4243 6633 6664 6671
subst 6632 6666 6633 6668 6672
subst 6632 6633 4243 6665 6673
subst 6632 4243 142 6199 6674
mp 6610 4372 6675
intro 6676
mp 6613 6630 6677
mp 6524 6608 6678
subst 6510 5 394 6679 3623
mp 6425 6499 6680
mp 6414 6681 3623
subst 5551 1 127 6682 3623
mp 6279 6387 6683
mp 6236 6272 6684
spec 107 591 3623
mp 6228 6685 6686
= 789 6
imp 6688 89
all 6689
imp 6690 89
imp 259 6691
spec 190 51 3623
spec 6692 142 6693
spec 5600 142 5605
spec 117 51 3623
mp 3558 6695 6696
mp 6191 6697 6223
mp 3471 6694 6698
mp 3678 6687 6699
subst 1751 142 51 6700 4376
mp 6187 6224 6701
intro 6702
intro 6703
intro 6704
intro 6705
intro 6706
gen 6707
gen 6708
gen 6709
mp 5511 6186 6710
intro 6711
intro 6712
intro 6713
intro 6714
intro 6715
gen 6716
gen 6717
gen 6718
gen 6719
mp 3308 5494 6720
intro 6721
imp 1046 3210
all 6723
all 6724
imp 6725 1419
imp 6726 89
imp 6727 89
imp 804 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 3226
all 6737
imp 3228 6738
all 6739
imp 978 3210
all 6741
all 6742
imp 6743 1392
imp 6744 89
imp 6745 89
imp 804 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
= 5 788
imp 1188 6755
imp 6754 6756
all 6757
ind 3228
= 70 51
imp 6760 89
all 6761
imp 6762 89
spec 3184 5 3623
mp 2564 6764 3623
imp 6754 879
spec 1405 788 3623
spec 6766 1 6767
mp 6754 6768 3623
subst 1165 1 51 6769 3623
mp 6763 6765 6770
intro 6771
dne 6772
intro 6773
intro 6774
gen 6775
mp 6758 6759 6776
imp 3406 848
imp 6778 89
imp 6779 89
imp 804 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
* 1 788
= 5 6789
imp 6790 89
imp 6788 6791
imp 6792 89
imp 6793 89
all 6794
imp 3428 6791
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 4999 6800
imp 6795 89
imp 6736 6802
all 6803
spec 1471 788 3623
spec 6804 5 6805
spec 6801 1 6806
mp 6736 6807 3623
= 1227 3195
imp 6809 89
all 6810
imp 6811 89
imp 2699 89
= 1227 788
imp 6814 89
all 6815
imp 6816 89
= 789 142
imp 6818 89
all 6819
imp 6820 89
= 143 788
imp 6822 89
all 6823
imp 6824 89
= 3475 5
imp 6826 89
all 6827
imp 6828 89
imp 3639 89
all 6830
imp 6831 89
imp 6832 4267
imp 6829 6833
spec 229 127 3623
spec 6834 788 6835
imp 3553 89
imp 207 6829
imp 6596 6838
spec 1582 127 3623
spec 6839 788 6840
mp 6817 6841 3623
= 0 788
spec 4872 788 4873
mp 3558 6844 4371
subst 2578 788 0 3623 4368
mp 6843 6845 6846
intro 6847
mp 6837 6842 6848
mp 6825 6836 6849
imp 1697 1936
imp 398 6851
all 6852
imp 6853 89
imp 6821 6854
mp 6821 3623 3623
intro 6856
intro 6857
mp 6855 3623 6858
intro 6859
dne 6860
mp 6821 6850 6861
intro 6862
imp 6812 6817
imp 6817 6812
imp 6865 89
imp 6864 6866
= 59 4917
imp 6868 89
all 6869
imp 6870 89
imp 6871 2577
imp 2577 6871
imp 6873 89
imp 6872 6874
imp 6875 89
imp 1149 6876
spec 3193 1 3623
spec 3192 788 6878
spec 6877 127 6879
= 1194 17
imp 6881 89
all 6882
imp 6883 89
imp 1697 1751
imp 1682 6885
all 6886
imp 6887 89
imp 6191 6888
mp 6887 3623 3623
intro 6890
intro 6891
mp 6889 3623 6892
intro 6893
dne 6894
spec 6886 1 6895
mp 398 6896 3623
mp 1697 6897 3623
subst 446 1 142 6898 3623
mp 6884 3623 6899
intro 6900
dne 6901
intro 6902
intro 6903
gen 6904
mp 2915 6880 6905
mp 6864 3623 3623
intro 6907
intro 6908
mp 6867 6906 6909
intro 6910
dne 6911
mp 6812 6912 3623
mp 6817 6863 6913
mp 6590 3623 6914
intro 6915
imp 3428 6598
spec 6917 1 3623
mp 6788 6918 3623
mp 2699 6919 3623
mp 6590 3623 6920
intro 6921
mp 6813 6916 6922
intro 6923
dne 6924
intro 6925
subst 6596 5 6789 3623 3623
mp 6812 6926 6927
intro 6928
mp 6790 3623 3623
intro 6930
intro 6931
mp 6792 3623 6932
intro 6933
dne 6934
mp 6790 6929 6935
intro 6936
mp 6788 3623 3623
intro 6938
intro 6939
mp 6792 3623 6940
intro 6941
dne 6942
mp 6788 6937 6943
intro 6944
mp 6793 6945 3623
mp 6590 3623 6946
intro 6947
gen 6948
mp 6795 6808 6949
intro 6950
dne 6951
intro 6952
intro 6953
gen 6954
intro 6955
gen 6956
mp 6740 6777 6957
intro 6958
gen 6959
mp 3231 6722 6960
intro 6961
imp 2873 298
imp 298 2873
imp 6964 89
imp 6963 6965
imp 398 879
imp 298 6967
all 6968
= 59 1600
imp 6970 89
all 6971
imp 6972 89
imp 6973 446
imp 446 6973
imp 6975 89
imp 6974 6976
imp 6977 89
imp 6969 6978
= 59 161
imp 6980 89
all 6981
imp 6982 89
imp 6983 527
imp 527 6983
imp 6985 89
imp 6984 6986
imp 6987 89
imp 1149 6988
all 6989
spec 2912 5 3623
spec 6990 17 6991
spec 6979 1 6992
mp 1266 6993 3623
mp 6963 3623 3623
intro 6995
intro 6996
mp 6966 6994 6997
intro 6998
dne 6999
* 5 17
= 268 1461
spec 66 17 3623
spec 7002 5 7003
subst 1188 69 7001 7004 3623
mp 2873 7000 7005
intro 7006
mp 3186 3623 7007
= 1 378
refl 69
law 7010
subst 7009 69 7001 7004 7011
= 70 127
imp 7013 89
all 7014
imp 7015 89
= 70 163
imp 7017 89
all 7018
imp 7019 89
imp 7016 7020
spec 279 1 3623
spec 278 5 7022
spec 7021 17 7023
mp 298 7024 3623
subst 1188 7001 69 7012 7025
intro 7026
mp 3187 7008 7027
intro 7028
intro 7029
gen 7030
gen 7031
gen 7032
mp 3194 6962 7033
intro 7034
spec 6194 1 6195
mp 1696 3623 3623
intro 7037
intro 7038
mp 1703 3623 7039
intro 7040
dne 7041
mp 1696 7036 7042
subst 1698 1 51 3623 5198
mp 6192 7043 7044
intro 7045
spec 1598 1 3623
mp 1597 7047 3623
mp 879 7046 7048
intro 7049
intro 7050
gen 7051
mp 3185 7035 7052
intro 7053
mp 1285 3623 3623
intro 7055
intro 7056
mp 1287 3623 7057
intro 7058
dne 7059
mp 523 7060 5714
= 162 394
imp 7062 89
imp 1317 7063
imp 7064 89
imp 7065 89
all 7066
imp 2796 1124
imp 7067 89
imp 389 7069
imp 7070 89
imp 7068 7071
mp 7070 3623 3623
intro 7073
intro 7074
mp 7072 3623 7075
intro 7076
dne 7077
= 0 127
imp 7079 89
= 2 142
imp 7081 89
all 7082
imp 7083 89
spec 5706 127 5707
spec 112 127 3623
mp 7084 7085 7086
subst 206 0 127 3623 4636
mp 2796 3623 7088
intro 7089
mp 7080 7087 7090
mp 389 7078 7091
imp 3096 202
+ 1308 5
= 7094 394
imp 7095 89
imp 541 7096
imp 7097 89
+ 2353 17
= 7099 542
imp 7100 89
imp 1960 7101
imp 7102 89
+ 1541 1
= 7104 542
imp 7105 89
imp 2033 7106
imp 7107 89
imp 1815 1325
imp 7109 89
imp 7108 7110
imp 7103 7111
= 592 549
imp 7113 89
all 7114
imp 7115 89
* 542 394
+ 7117 127
= 7118 549
imp 7119 89
imp 7116 7120
imp 7121 89
= 7 549
imp 7123 89
all 7124
imp 7125 89
+ 2169 1
= 7127 549
imp 7128 89
imp 7126 7129
imp 7130 89
= 394 5
imp 3705 89
imp 7132 7133
imp 7134 89
imp 7131 7135
imp 7122 7136
all 7137
= 695 720
imp 7139 89
all 7140
imp 7141 89
+ 2345 17
= 7143 720
imp 7144 89
imp 7142 7145
imp 7146 89
= 7 720
imp 7148 89
all 7149
imp 7150 89
+ 1648 1
= 7152 720
imp 7153 89
imp 7151 7154
imp 7155 89
= 542 5
imp 7157 1325
imp 7158 89
imp 7156 7159
imp 7147 7160
all 7161
all 7162
= 695 753
imp 7164 89
all 7165
imp 7166 89
* 720 127
+ 7168 17
= 7169 753
imp 7170 89
imp 7167 7171
imp 7172 89
+ 860 1
= 7174 753
imp 7175 89
imp 1985 7176
imp 7177 89
imp 7178 1327
imp 7173 7179
all 7180
all 7181
all 7182
= 1309 809
imp 7184 89
imp 1307 7185
imp 7186 89
= 1318 809
imp 7188 89
imp 1317 7189
imp 7190 89
imp 7191 1327
imp 7187 7192
all 7193
all 7194
all 7195
all 7196
spec 1334 394 3623
spec 7197 142 7198
spec 7183 127 7199
spec 7163 5 7200
spec 7138 17 7201
spec 7112 1 7202
mp 7098 7203 3623
mp 7065 7204 3623
mp 3096 3623 3623
intro 7206
intro 7207
mp 7093 7205 7208
intro 7209
dne 7210
intro 7211
mp 7062 3623 3623
intro 7213
intro 7214
mp 7064 3623 7215
intro 7216
dne 7217
mp 7062 7212 7218
intro 7219
mp 1317 3623 3623
intro 7221
intro 7222
mp 7064 3623 7223
intro 7224
dne 7225
mp 1317 7220 7226
intro 7227
mp 7065 7228 3623
mp 3096 3623 7229
intro 7230
gen 7231
mp 7067 7092 7232
intro 7233
dne 7234
intro 7235
mp 1278 3623 3623
intro 7237
intro 7238
mp 1280 3623 7239
intro 7240
dne 7241
mp 1278 7236 7242
intro 7243
mp 1276 3623 3623
intro 7245
intro 7246
mp 1280 3623 7247
intro 7248
dne 7249
mp 1276 7244 7250
intro 7251
mp 1281 7252 3623
mp 37 3623 7253
intro 7254
gen 7255
mp 1283 7061 7256
intro 7257
dne 7258
mp 119 3623 7259
intro 7260
mp 3164 3623 3623
intro 7262
intro 7263
mp 3175 3623 7264
intro 7265
dne 7266
mp 1104 7267 3623
subst 1698 1 0 7268 5198
mp 1272 3623 3623
intro 7270
intro 7271
mp 1287 3623 7272
intro 7273
dne 7274
mp 1104 7275 3623
subst 1324 0 1 7269 7276
mp 119 3623 7277
intro 7278
mp 2842 7261 7279
intro 7280
dne 7281
intro 7282
intro 7283
gen 7284
gen 7285
gen 7286
gen 7287
mp 3182 7054 7288
intro 7289
imp 294 1324
imp 136 7291
spec 229 5 3623
spec 7292 1 7293
+ 5 142
= 695 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 136
imp 1218 7300
+ 5 394
= 184 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 123
imp 2322 7307
all 7308
spec 3156 17 3623
spec 7309 5 7310
spec 7301 1 7311
mp 1235 7312 3623
= 128 3148
imp 7314 89
all 7315
imp 7316 89
= 695 5
imp 7318 89
all 7319
imp 7320 89
imp 665 7321
imp 2086 7322
= 592 17
imp 7324 89
all 7325
imp 7326 89
= 592 5
imp 7328 89
all 7329
imp 7330 89
imp 123 7331
imp 7327 7332
all 7333
spec 140 6 3623
spec 7334 17 7335
spec 7323 42 7336
mp 770 7337 3623
= 25 42
spec 7315 1 3623
spec 5116 1 5117
mp 7339 7340 7341
intro 7342
mp 7317 7338 7343
mp 3152 7313 7344
mp 123 7294 7345
= 7 2660
imp 7347 89
all 7348
imp 7349 89
= 184 7295
imp 7351 89
all 7352
imp 7353 89
imp 7354 123
imp 1211 7355
spec 7309 1 7310
spec 7356 5 7357
+ 142 1194
= 2154 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 1218 7366
+ 127 2171
= 2170 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 2322 7375
all 7376
spec 1247 17 3623
spec 7377 5 7378
spec 7367 1 7379
mp 1235 7380 3623
mp 1244 7358 7381
= 128 2660
imp 7383 89
all 7384
imp 7385 89
imp 665 201
imp 2090 7387
+ 5 17
imp 123 7321
imp 2069 7390
all 7391
spec 140 208 3623
spec 7392 17 7393
spec 7388 7389 7394
mp 453 7395 3623
= 18 7389
spec 7384 5 3623
spec 5116 5 5117
mp 7397 7398 7399
intro 7400
mp 7386 7396 7401
mp 7350 7382 7402
mp 219 7346 7403
intro 7404
intro 7405
intro 7406
gen 7407
gen 7408
gen 7409
mp 3163 7290 7410
intro 7411
= 184 17
imp 7413 89
all 7414
imp 7415 89
spec 196 5 3623
+ 3148 1
= 7418 17
imp 7419 89
all 7420
imp 7421 89
= 695 2658
imp 7423 89
all 7424
imp 7425 89
+ 2658 1
= 7427 5
imp 7428 89
all 7429
imp 7430 89
imp 7431 7321
imp 7426 7432
spec 7334 42 7335
spec 7433 5 7434
mp 3152 7435 3623
imp 201 7431
imp 1211 7437
+ 17 394
+ 7439 1
= 7440 5
imp 7441 89
all 7442
imp 7443 89
imp 201 7444
imp 2322 7445
all 7446
spec 3146 17 3623
spec 7447 1 7448
spec 7438 5 7449
mp 1244 7450 7381
imp 302 453
spec 589 5 3623
spec 7452 1 7453
mp 215 7454 3623
mp 409 7451 7455
mp 7422 7436 7456
mp 7416 7417 7457
intro 7458
dne 7459
intro 7460
intro 7461
gen 7462
gen 7463
gen 7464
mp 3157 7412 7465
intro 7466
= 25 183
imp 7468 89
all 7469
imp 7470 89
= 128 313
imp 7472 89
all 7473
imp 7474 89
imp 7321 136
imp 7475 7476
= 143 17
imp 7478 89
all 7479
imp 7480 89
imp 123 665
imp 7481 7482
all 7483
spec 140 5 3623
spec 7484 6 7485
spec 7477 1 7486
spec 117 5 3623
mp 7471 7487 7488
mp 201 7489 3623
+ 127 142
+ 7491 1
= 7492 17
imp 7493 89
all 7494
imp 7495 89
= 174 17
imp 7497 89
all 7498
imp 7499 89
= 7492 150
imp 7501 89
all 7502
imp 7503 89
+ 142 394
+ 7505 1
= 7506 148
imp 7507 89
all 7508
imp 7509 89
= 149 5
imp 7511 89
all 7512
imp 7513 89
= 7506 5
imp 7515 89
all 7516
imp 7517 89
imp 7514 7518
imp 7510 7519
+ 394 542
+ 7521 1
= 7522 17
imp 7523 89
all 7524
imp 7525 89
= 7522 5
imp 7527 89
all 7528
imp 7529 89
imp 123 7530
imp 7526 7531
all 7532
spec 140 2660 3623
spec 7533 25 7534
spec 7520 5 7535
= 128 127
imp 7537 89
all 7538
imp 7539 89
= 143 142
imp 7541 89
all 7542
imp 7543 89
+ 142 5
= 7506 7545
imp 7546 89
all 7547
imp 7548 89
imp 6829 7549
imp 7544 7550
= 3475 394
imp 7552 89
all 7553
imp 7554 89
+ 394 17
+ 7556 1
= 7557 505
imp 7558 89
all 7559
imp 7560 89
imp 123 7561
imp 7555 7562
all 7563
= 3641 127
imp 7565 89
all 7566
imp 7567 89
+ 542 17
+ 7569 1
= 7570 150
imp 7571 89
all 7572
imp 7573 89
imp 123 7574
imp 7568 7575
all 7576
all 7577
spec 159 17 3623
spec 7578 17 7579
spec 7564 127 7580
spec 7551 1 7581
spec 107 17 3623
mp 7540 7582 7583
spec 6839 1 6840
+ 148 1194
= 1193 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 2699
imp 2699 7593
imp 7595 89
imp 7594 7596
+ 7556 2171
= 2305 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 6596
imp 6596 7605
imp 7607 89
imp 7606 7608
imp 7609 89
+ 127 1648
+ 2679 1650
= 7611 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
= 2171 5
imp 7620 89
all 7621
imp 7622 89
imp 7619 7623
imp 7623 7619
imp 7625 89
imp 7624 7626
imp 7627 89
all 7628
spec 2694 127 3623
spec 7629 17 7630
spec 7610 1 7631
mp 7594 3623 3623
intro 7633
intro 7634
mp 7597 7632 7635
intro 7636
dne 7637
= 2305 2315
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
= 1 150
refl 25
law 7647
subst 7646 25 5 3623 7648
subst 7645 5 25 7649 3623
mp 7593 7638 7650
mp 2699 7585 7651
mp 207 7652 3623
mp 665 7584 7653
mp 7504 7536 7654
= 150 1
imp 7656 7514
spec 125 25 3623
spec 7657 5 7658
mp 120 7659 3623
mp 7500 7655 7660
intro 7661
imp 7331 7133
spec 204 17 3623
spec 7663 5 7664
mp 2069 7665 3623
= 5124 1
= 5124 128
subst 1698 1 0 3623 5198
refl 5122
law 7670
subst 7668 0 1 7669 7671
subst 7667 25 5 3623 7672
= 1 5124
subst 7674 5122 17 5128 7671
subst 3705 5122 5 7673 7675
mp 37 7666 7676
intro 7677
mp 207 7662 7678
mp 7496 3623 7679
intro 7680
gen 7681
mp 122 7490 7682
intro 7683
dne 7684
intro 7685
intro 7686
gen 7687
gen 7688
gen 7689
mp 3147 7467 7690
intro 7691
spec 367 1 3623
spec 5600 1 5605
mp 3558 7694 5615
mp 1696 7695 3623
mp 259 7693 7696
* 183 0
+ 2519 7698
= 7699 3128
imp 7700 89
all 7701
imp 7702 89
spec 5972 0 3623
* 6 0
+ 369 7705
+ 51 58
= 7706 7707
spec 7701 1 3623
* 208 0
+ 5760 7710
* 208 5
+ 51 7712
= 7711 7713
subst 1125 5 208 3623 5249
s 6
* 7716 0
+ 2424 7717
= 7718 1
+ 1 5760
+ 1 7720
+ 51 7721
s 208
* 7723 1
+ 51 7724
* 7716 5
+ 51 7726
= 1 7727
= 7727 246
= 7726 1
+ 51 246
* 7731 1
+ 51 3749
* 7733 5
= 7734 1
* 246 1
+ 55 7736
* 3749 5
+ 790 7738
= 7739 1
+ 1 7736
+ 5 7738
= 7742 8
= 7738 1
+ 55 5760
+ 790 369
+ 1 369
= 7746 7747
refl 7745
law 7749
subst 7748 55 1 4389 7750
spec 4403 1 4404
spec 4402 1 7752
subst 7744 7745 7720 7751 7753
refl 7741
law 7755
subst 7743 7736 7720 7754 7756
+ 1 7738
= 7739 7758
refl 7737
law 7760
subst 7759 55 1 4389 7761
subst 7740 7741 7721 7757 7762
* 7733 1
+ 55 4400
= 7764 7765
spec 4403 246 4404
spec 7766 1 7767
subst 7735 7737 7721 7763 7768
= 7726 64
= 7716 1
+ 246 51
+ 3749 51
= 7773 1
+ 1 51
+ 51 7775
+ 5 51
+ 51 7777
= 7778 246
spec 15 1 3623
spec 14 51 7780
refl 7776
law 7782
subst 7779 7775 246 7781 7783
+ 3749 1
+ 51 8
= 7785 7786
all 7787
spec 23 51 3623
spec 7788 1 7789
spec 7787 51 7790
subst 7774 7776 7731 7784 7791
s 246
= 1 7773
+ 246 0
s 7795
+ 3749 0
s 7797
= 7798 208
add0 246
law 7800
refl 7796
law 7802
subst 7799 7795 246 7801 7803
addS 246 0
law 7805
subst 7774 7796 7793 7804 7806
refl 7772
law 7808
subst 7794 7772 7793 7807 7809
= 7716 208
= 6 1
= 1 7777
= 7777 1
s 4417
s 4624
= 7816 208
refl 7815
law 7818
subst 7817 4417 1 4631 7819
addS 1 0
law 7821
subst 7814 7815 208 7820 7822
refl 7775
law 7824
subst 7813 7775 208 7823 7825
subst 7812 7775 246 7781 7826
refl 7723
law 7828
subst 7811 208 246 7827 7829
subst 7771 7793 7772 7810 7830
subst 7771 7772 7731 7792 7831
refl 7724
law 7833
subst 7770 7723 7731 7832 7834
subst 7730 7732 7721 7769 7835
refl 7725
law 7837
subst 7729 7724 7721 7836 7838
subst 7728 7725 7722 7839 7838
+ 7722 0
add0 7722
law 7842
* 7723 0
+ 7722 7844
+ 5 369
+ 5 7846
+ 51 7847
+ 7848 7717
+ 7848 1
= 7849 7850
= 7717 1
* 7731 0
mul0 7731
law 7854
* 1 0
= 7717 7856
refl 7844
law 7858
subst 7857 7723 7731 7832 7859
subst 7852 7853 0 7855 7860
refl 7845
law 7862
subst 7851 7844 0 7861 7863
+ 1 7717
= 7718 7865
* 208 208
= 2424 1
* 246 246
* 3749 3749
= 7870 1
+ 246 7720
spec 7787 7720 7790
* 51 246
* 1 246
+ 7874 7875
* 51 3749
* 5 3749
+ 7877 7878
= 7879 1
+ 246 7875
+ 3749 7878
= 7882 7785
= 7878 1
+ 52 5760
+ 4951 369
= 7886 7747
spec 53 1 3623
refl 7885
law 7889
subst 7887 52 1 7888 7890
* 5 246
+ 4951 59
= 7892 7893
spec 74 1 3623
spec 73 51 7895
spec 7894 1 7896
subst 7884 7885 7720 7891 7897
refl 7881
law 7899
subst 7883 7875 7720 7898 7900
+ 1 7878
= 7879 7902
= 7877 1
+ 2414 55
+ 2414 790
= 7906 1
+ 51 55
+ 51 790
= 7909 246
refl 7908
law 7911
subst 7910 55 1 4389 7912
= 7906 4393
refl 7905
law 7915
subst 7914 2414 51 5654 7916
subst 7907 7908 246 7913 7917
= 7874 7905
* 51 8
+ 790 55
= 7920 7921
all 7922
spec 74 51 3623
spec 7923 51 7924
spec 7919 1 7925
subst 7904 7905 246 7918 7926
refl 7876
law 7928
subst 7903 7874 246 7927 7929
subst 7880 7881 7872 7901 7930
spec 4402 246 7752
subst 7871 7876 7872 7931 7932
subst 7871 7872 7722 7873 7933
* 246 208
* 3749 6
= 7936 4400
refl 7935
law 7938
subst 7937 208 246 7827 7939
* 1 6
= 2424 7941
refl 7867
law 7943
subst 7942 208 246 7827 7944
subst 7868 7935 7869 7940 7945
subst 7868 7869 7722 7934 7946
+ 7867 7844
refl 7948
law 7949
subst 7866 7867 7722 7947 7950
subst 7719 7845 7841 7864 7951
subst 7719 7841 7722 7843 7952
subst 7719 7722 7725 7840 7953
subst 7714 208 5 7715 7954
mp 7708 7709 7955
intro 7956
mp 7703 7704 7957
intro 7958
mp 5974 3623 7959
intro 7960
gen 7961
mp 211 7697 7962
intro 7963
dne 7964
intro 7965
gen 7966
mp 3137 7692 7967
intro 7968
+ 313 2976
= 2975 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
= 59 753
imp 7978 89
all 7979
imp 7980 89
imp 7981 880
all 7982
imp 7983 89
imp 713 7984
imp 7985 89
imp 7986 89
imp 7977 7987
imp 7988 89
imp 7989 89
imp 5412 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 355 7995
imp 541 7996
all 7997
all 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 808 1518
all 8005
all 8006
imp 8007 848
imp 8008 89
imp 8009 89
imp 804 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
+ 313 1650
= 1649 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
= 59 549
imp 8027 89
all 8028
imp 8029 89
imp 8030 880
all 8031
imp 8032 89
imp 2090 8033
imp 8034 89
imp 8035 89
imp 8026 8036
imp 8037 89
imp 8038 89
imp 8018 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 409 8047
all 8048
imp 541 7984
imp 8050 89
imp 8051 89
imp 7977 8052
imp 8053 89
imp 8054 89
imp 5412 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 409 8063
all 8064
imp 808 3022
all 8066
all 8067
imp 8068 848
imp 8069 89
imp 8070 89
imp 804 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
+ 313 3039
= 3038 8080
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
= 59 2926
imp 8088 89
all 8089
imp 8090 89
imp 8091 880
all 8092
imp 8093 89
imp 808 8094
imp 8095 89
imp 8096 89
imp 8087 8097
imp 8098 89
imp 8099 89
imp 8079 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 355 8105
imp 541 8106
all 8107
all 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8065 8115
all 8116
imp 541 948
imp 8118 89
imp 8119 89
imp 941 8120
imp 8121 89
imp 8122 89
imp 859 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 409 8131
all 8132
* 900 5
+ 17 8134
* 900 1
+ 313 8136
= 8135 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
= 59 900
imp 8145 89
all 8146
imp 8147 89
imp 8148 880
all 8149
imp 8150 89
imp 808 8151
imp 8152 89
imp 8153 89
imp 8144 8154
imp 8155 89
imp 8156 89
imp 930 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 355 8162
imp 541 8163
all 8164
all 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8133 8172
all 8173
all 8174
spec 973 17 3623
spec 8175 5 8176
spec 8117 1 8177
spec 970 1 8178
imp 1678 89
all 8180
imp 1532 89
all 8182
imp 8183 89
spec 1088 17 3623
spec 8184 1 8185
imp 3062 1636
imp 8187 89
imp 8188 89
imp 804 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 889
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 4787 1698
+ 2171 5
= 8207 17
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 2033 8212
imp 8213 89
imp 3748 8214
imp 8215 89
imp 8206 8216
imp 8217 89
imp 8218 89
all 8219
spec 1142 1 3623
spec 1141 142 8221
imp 3361 2942
all 8223
all 8224
imp 8225 4737
imp 8226 89
imp 8227 89
imp 804 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 7990
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8030 1144
all 8245
spec 213 1 3623
mp 207 8247 3623
imp 2925 916
all 8249
all 8250
imp 8251 2962
imp 8252 89
imp 8253 89
imp 804 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 954
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
spec 8268 1 3623
imp 3062 3497
imp 8272 89
imp 8273 89
imp 804 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
+ 142 860
+ 183 862
= 8283 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
= 59 183
imp 8292 89
all 8293
imp 8294 89
imp 8295 879
imp 874 8296
all 8297
imp 8298 89
imp 1317 8299
imp 8300 89
imp 8301 89
imp 8291 8302
imp 8303 89
imp 8304 89
imp 8282 8305
imp 8306 89
spec 8239 17 3623
mp 8282 3623 3623
+ 394 2974
+ 17 2976
= 8310 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
+ 142 862
= 3087 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
+ 142 2974
= 8327 8311
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
+ 142 2976
= 2975 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8334 8342
+ 127 931
+ 17 933
= 8344 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
+ 127 933
= 932 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8352 8360
all 8361
spec 1247 542 3623
spec 8362 5 8363
spec 8343 17 8364
imp 6614 1842
+ 1650 17
= 8367 127
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 808 8372
imp 8373 89
imp 3835 8374
imp 8375 89
imp 8366 8376
imp 8377 89
= 549 0
imp 8379 1105
+ 862 5
= 8381 142
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 7151 8386
imp 8387 89
imp 3917 8388
imp 8389 89
imp 8380 8390
imp 8391 89
+ 394 2976
= 2975 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8392 8400
imp 1124 1936
= 1127 394
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 409 8407
imp 8408 89
imp 255 8409
imp 8410 89
imp 8402 8411
imp 8412 89
+ 542 268
= 1176 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8413 8421
all 8422
spec 1359 17 3623
spec 8423 542 8424
spec 8401 5 8425
mp 8378 8426 3623
mp 8326 8365 8427
subst 8318 5 208 3623 8428
mp 8291 3623 8429
+ 7716 1
= 8431 593
imp 8432 89
all 8433
imp 8434 89
+ 813 1
= 8436 6
imp 8437 89
all 8438
imp 8439 89
imp 8440 201
spec 282 208 3623
spec 8441 142 8442
= 8436 5
imp 8444 89
all 8445
imp 8446 89
subst 7151 5 208 3623 3623
subst 8447 542 591 3623 8448
mp 8435 8443 8449
mp 1317 3623 8450
imp 7981 1144
all 8452
subst 8453 5 208 3623 3623
mp 8298 8451 8454
intro 8455
mp 8301 8430 8456
intro 8457
mp 8304 8309 8458
intro 8459
mp 8307 8308 8460
intro 8461
mp 8241 8271 8462
intro 8463
mp 8270 3623 8464
intro 8465
gen 8466
mp 211 8248 8467
intro 8468
dne 8469
intro 8470
= 394 51
= 51 394
= 789 542
imp 8474 89
all 8475
imp 8476 89
spec 6194 394 6195
= 1 542
refl 394
law 8480
subst 8479 394 313 3623 8481
spec 6692 127 6693
mp 389 8483 3623
subst 1696 313 394 8482 8484
mp 8477 8478 8485
subst 8479 394 51 3623 8481
mp 8473 8486 8487
intro 8488
= 2171 542
imp 8490 89
all 8491
imp 8492 89
spec 8245 394 3623
spec 92 394 3623
mp 8493 8494 8495
= 1650 5
imp 8497 89
all 8498
imp 8499 89
spec 102 394 3623
subst 8500 0 1 7669 8501
mp 7623 8496 8502
mp 8472 8489 8503
intro 8504
mp 207 8471 8505
intro 8506
mp 8215 3623 3623
intro 8508
intro 8509
mp 8217 3623 8510
intro 8511
dne 8512
spec 250 127 3623
subst 259 313 394 8482 8514
mp 3748 8513 8515
mp 2033 3623 3623
intro 8517
intro 8518
mp 8213 8516 8519
intro 8520
dne 8521
mp 2033 8507 8522
intro 8523
imp 8030 879
imp 298 8525
all 8526
spec 1151 1 3623
spec 1150 394 8528
imp 446 8525
all 8530
+ 17 1650
= 7611 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
= 8283 3088
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 874 879
imp 527 8547
all 8548
imp 298 8547
all 8550
imp 8549 8551
imp 8546 8552
+ 127 2974
= 8554 8311
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 7981 879
imp 446 8562
all 8563
imp 298 8562
all 8565
imp 8564 8566
imp 8561 8567
all 8568
spec 1270 394 3623
spec 8569 5 8570
spec 8553 1 8571
+ 127 1650
= 1649 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
+ 127 862
= 861 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 3095 8588
+ 127 2976
= 2975 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8561 8597
all 8598
spec 1247 394 3623
spec 8599 1 8600
spec 8589 5 8601
imp 6614 1125
+ 1650 5
= 8604 127
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 7126 8609
imp 8610 89
imp 3835 8611
imp 8612 89
imp 8603 8613
imp 8614 89
= 861 8319
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8615 8622
imp 1124 1105
= 1127 142
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 409 8629
imp 8630 89
imp 255 8631
imp 8632 89
imp 8624 8633
imp 8634 89
+ 394 268
= 1176 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8635 8643
all 8644
spec 1359 5 3623
spec 8645 394 8646
spec 8623 1 8647
mp 8218 8648 3623
mp 8580 8602 8649
mp 8539 8572 8650
imp 8030 1147
all 8652
imp 874 1144
all 8654
imp 8655 8551
spec 1151 394 3623
spec 8656 5 8657
imp 8007 1485
imp 8659 89
imp 8660 89
imp 804 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 3361 829
all 8670
all 8671
imp 8672 4737
imp 8673 89
imp 8674 89
imp 804 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 2641
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
= 143 394
imp 8689 89
all 8690
imp 8691 89
imp 8197 8655
imp 8692 8693
imp 2990 8694
imp 3763 916
all 8696
all 8697
imp 8698 4442
imp 8699 89
imp 8700 89
imp 804 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
+ 51 933
= 932 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8709 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 713 2942
all 8724
all 8725
imp 8726 1030
imp 8727 89
imp 8728 89
imp 804 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 8453
imp 3638 8738
imp 8723 8739
all 8740
imp 1617 3022
all 8742
all 8743
imp 8744 1636
imp 8745 89
imp 8746 89
imp 804 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 3048
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 713 916
all 8761
all 8762
imp 8763 1030
imp 8764 89
imp 8765 89
imp 804 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 945 1144
all 8775
imp 8774 8776
imp 405 8777
imp 8760 8778
all 8779
all 8780
+ 51 8136
= 8135 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 1647 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8091 1144
all 8796
imp 1678 8797
imp 405 8798
imp 8795 8799
all 8800
all 8801
all 8802
spec 1691 394 3623
spec 8803 142 8804
spec 8781 127 8805
spec 8741 17 8806
spec 8695 5 8807
mp 8688 8808 3623
= 143 591
imp 8810 89
all 8811
imp 8812 89
imp 7331 665
imp 8813 8814
= 3475 17
imp 8816 89
all 8817
imp 8818 89
imp 123 6829
imp 8819 8820
all 8821
spec 140 17 3623
spec 8822 183 8823
spec 8815 127 8824
spec 117 17 3623
mp 7475 8825 8826
mp 2086 8827 3623
mp 1837 8809 8828
mp 8669 8829 3623
mp 8653 8658 8830
mp 8531 8651 8831
mp 8527 8529 8832
mp 8246 8524 8833
mp 8244 3623 8834
intro 8835
gen 8836
mp 8220 8222 8837
intro 8838
dne 8839
mp 8205 3623 8840
intro 8841
gen 8842
mp 8181 8186 8843
intro 8844
dne 8845
intro 8846
gen 8847
mp 8049 8179 8848
imp 2033 89
imp 1696 8850
imp 8851 89
imp 8852 89
imp 1682 8853
imp 8854 89
imp 8855 89
all 8856
imp 6889 89
imp 8858 89
spec 1734 142 3623
subst 1751 142 183 3623 4376
spec 6692 17 6693
mp 523 8862 3623
subst 1696 183 142 8861 8863
mp 6191 8860 8864
mp 8859 8865 3623
spec 4872 1 4873
spec 250 51 3623
mp 3558 7694 8868
mp 1696 8869 3623
mp 259 8867 8870
mp 4870 8871 7669
intro 8872
mp 207 8247 8873
imp 2033 2137
imp 8875 89
imp 8876 89
all 8877
imp 7126 2059
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 2033 8883
imp 558 37
imp 1935 8885
imp 1617 8886
imp 7142 8887
all 8888
all 8889
all 8890
imp 2116 7126
imp 808 8892
all 8893
all 8894
imp 558 453
imp 770 8896
all 8897
all 8898
imp 2090 1962
imp 2086 8900
all 8901
all 8902
all 8903
* 6 542
s 8905
= 184 8906
imp 8907 89
all 8908
imp 8909 89
* 1 8906
+ 8911 17
= 549 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8910 8917
imp 8918 89
imp 8919 89
imp 453 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 409 8925
all 8926
imp 8904 8927
imp 8899 8928
= 720 673
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 671 8934
imp 8935 89
imp 8936 453
imp 770 8937
all 8938
all 8939
= 753 2096
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 2094 8945
imp 8946 89
= 753 2109
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 2107 8952
imp 8953 89
imp 8954 37
imp 8947 8955
imp 2090 8956
imp 2086 8957
all 8958
all 8959
all 8960
= 720 2129
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 2127 8966
imp 8967 89
imp 8968 89
imp 453 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 409 8974
all 8975
imp 8961 8976
imp 8940 8977
all 8978
spec 2148 127 3623
spec 8979 17 8980
spec 8929 142 8981
imp 1617 8094
imp 8983 89
imp 8984 89
imp 8087 8985
imp 8986 89
imp 8987 89
imp 8079 8988
imp 8989 89
imp 8990 89
all 8991
* 5 3958
s 8993
+ 8994 1
= 8995 815
imp 8996 89
all 8997
imp 8998 89
+ 820 8993
= 142 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8999 9005
imp 9006 89
imp 355 9007
imp 1617 9008
all 9009
all 9010
imp 9011 1636
imp 9012 89
imp 9013 89
imp 804 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 3361 8151
imp 9023 89
imp 9024 89
imp 8144 9025
imp 9026 89
imp 9027 89
imp 9022 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 1935 9033
imp 7142 9034
* 5 4066
s 9036
+ 9037 1
= 9038 815
imp 9039 89
all 9040
imp 9041 89
+ 820 9036
= 142 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 9042 9048
imp 9049 89
imp 355 9050
imp 808 9051
all 9052
all 9053
imp 9054 848
imp 9055 89
imp 9056 89
imp 804 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
* 3006 5
+ 17 9066
* 3006 1
+ 313 9068
= 9067 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
= 59 3006
imp 9077 89
all 9078
imp 9079 89
imp 9080 880
all 9081
imp 9082 89
imp 2925 9083
imp 9084 89
imp 9085 89
imp 9076 9086
imp 9087 89
imp 9088 89
imp 9065 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 729 9094
imp 3361 9095
all 9096
spec 9097 5 3623
spec 9035 1 9098
mp 808 9099 3623
mp 2116 9100 3623
mp 8093 3623 3623
intro 9102
intro 9103
mp 8983 3623 9104
intro 9105
dne 9106
mp 8093 4598 9107
intro 9108
mp 1617 3623 3623
intro 9110
intro 9111
mp 8983 3623 9112
intro 9113
dne 9114
mp 1617 9109 9115
intro 9116
mp 8984 3623 3623
intro 9118
intro 9119
mp 8986 3623 9120
intro 9121
dne 9122
mp 8984 9117 9123
intro 9124
mp 8087 3623 3623
intro 9126
intro 9127
mp 8986 3623 9128
intro 9129
dne 9130
mp 8087 9125 9131
intro 9132
mp 8987 3623 3623
intro 9134
intro 9135
mp 8989 3623 9136
intro 9137
dne 9138
mp 8987 9133 9139
intro 9140
mp 8079 3623 3623
intro 9142
intro 9143
mp 8989 3623 9144
intro 9145
dne 9146
mp 8079 9141 9147
intro 9148
mp 8990 9149 3623
mp 1617 3623 9150
intro 9151
gen 9152
mp 8992 9101 9153
intro 9154
dne 9155
intro 9156
intro 9157
gen 9158
gen 9159
mp 8895 8982 9160
= 592 753
imp 9162 89
all 9163
imp 9164 89
* 591 549
s 9166
= 7 9167
imp 9168 89
all 9169
imp 9170 89
* 1 9167
+ 9172 5
= 720 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9171 9178
imp 9179 89
imp 3361 9051
all 9181
all 9182
imp 9183 4737
imp 9184 89
imp 9185 89
imp 804 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 9089
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9180 9199
imp 9165 9200
* 5 4149
s 9202
+ 9203 1
= 9204 815
imp 9205 89
all 9206
imp 9207 89
+ 820 9202
= 142 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9208 9214
imp 9215 89
imp 355 9216
imp 808 9217
all 9218
all 9219
imp 9220 848
imp 9221 89
imp 9222 89
imp 804 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
* 3958 5
+ 17 9232
* 3958 1
+ 313 9234
= 9233 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
= 59 3958
imp 9243 89
all 9244
imp 9245 89
imp 9246 880
all 9247
imp 9248 89
imp 3763 9249
imp 9250 89
imp 9251 89
imp 9242 9252
imp 9253 89
imp 9254 89
imp 9231 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 762 9260
imp 2925 9261
all 9262
spec 9263 17 3623
spec 9201 1 9264
mp 7142 9265 3623
mp 1935 9266 3623
imp 1617 9051
all 9268
all 9269
imp 9270 1636
imp 9271 89
imp 9272 89
imp 804 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
+ 591 9068
= 9067 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
= 695 809
imp 9290 89
all 9291
imp 9292 89
imp 3605 879
imp 9080 9294
all 9295
imp 9296 89
imp 9293 9297
imp 9298 89
imp 9299 89
imp 9289 9300
imp 9301 89
imp 9302 89
imp 9281 9303
imp 9304 89
imp 9305 89
all 9306
= 184 1737
imp 9308 89
all 9309
imp 9310 89
+ 1742 17
= 720 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 9311 9317
imp 9318 89
= 592 809
imp 9320 89
all 9321
imp 9322 89
* 591 720
s 9324
= 7 9325
imp 9326 89
all 9327
imp 9328 89
* 1 9325
+ 9330 5
= 753 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9329 9336
imp 9337 89
imp 3361 9217
all 9339
all 9340
imp 9341 4737
imp 9342 89
imp 9343 89
imp 804 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 9255
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9338 9357
imp 9323 9358
v n17
* 5 9360
s 9361
+ 9362 1
= 9363 815
imp 9364 89
all 9365
imp 9366 89
+ 820 9361
= 142 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9367 9373
imp 9374 89
imp 355 9375
imp 808 9376
all 9377
all 9378
imp 9379 848
imp 9380 89
imp 9381 89
imp 804 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
* 4066 5
+ 17 9391
* 4066 1
+ 313 9393
= 9392 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
= 59 4066
imp 9402 89
all 9403
imp 9404 89
imp 9405 880
all 9406
imp 9407 89
imp 3799 9408
imp 9409 89
imp 9410 89
imp 9401 9411
imp 9412 89
imp 9413 89
imp 9390 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 1913 9419
imp 3763 9420
all 9421
spec 9422 17 3623
spec 9359 5 9423
mp 7167 9424 3623
mp 9319 9425 3623
+ 127 9066
+ 17 9068
= 9427 9428
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9183 3521
imp 9436 89
imp 9437 89
imp 804 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
= 3484 809
imp 9447 89
all 9448
imp 9449 89
= 268 3006
imp 9451 89
all 9452
imp 9453 89
= 1277 3006
imp 9455 89
imp 1276 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 523 9461
imp 9462 89
imp 1272 9463
imp 9464 89
v n18
* 5 9466
s 9467
+ 9468 1
= 9469 815
imp 9470 89
all 9471
imp 9472 89
+ 820 9467
= 142 9474
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 9473 9479
imp 9480 89
imp 355 9481
imp 713 9482
all 9483
all 9484
imp 9485 1030
imp 9486 89
imp 9487 89
imp 804 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
* 4149 5
+ 17 9497
* 4149 1
+ 51 9499
= 9498 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 9496 9508
imp 9465 9509
imp 9454 9510
imp 2603 9511
all 9512
all 9513
all 9514
imp 4070 9217
all 9516
all 9517
= 695 4077
imp 9519 89
all 9520
imp 9521 89
+ 4082 127
= 17 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 9522 9528
imp 9529 89
imp 9530 89
imp 9518 9531
imp 9532 89
imp 9533 89
imp 804 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
+ 51 9234
= 9233 9543
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9542 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 4153 9376
all 9557
all 9558
= 695 4159
imp 9560 89
all 9561
imp 9562 89
+ 4164 127
= 17 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9563 9569
imp 9570 89
imp 9571 89
imp 9559 9572
imp 9573 89
imp 9574 89
imp 804 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
+ 51 9393
= 9392 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9583 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
= 268 3958
imp 9598 89
all 9599
imp 9600 89
= 1277 3958
imp 9602 89
imp 1276 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 523 9608
imp 9609 89
imp 1272 9610
imp 9611 89
v n19
* 5 9613
s 9614
+ 9615 1
= 9616 815
imp 9617 89
all 9618
imp 9619 89
+ 820 9614
= 142 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9620 9626
imp 9627 89
imp 355 9628
imp 713 9629
all 9630
all 9631
imp 9632 1030
imp 9633 89
imp 9634 89
imp 804 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
* 9360 5
+ 17 9644
* 9360 1
+ 51 9646
= 9645 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9643 9655
imp 9612 9656
imp 9601 9657
imp 2603 9658
all 9659
all 9660
all 9661
= 3365 2926
imp 9663 89
all 9664
imp 9665 89
= 3484 2926
imp 9667 89
all 9668
imp 9669 89
imp 2925 9217
all 9671
all 9672
imp 9673 4663
imp 9674 89
imp 9675 89
imp 804 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
+ 142 9232
+ 17 9234
= 9685 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
= 394 142
imp 9693 9694
imp 9352 9695
imp 9684 9696
imp 9670 9697
imp 9666 9698
imp 9662 9699
imp 9597 9700
= 184 9360
imp 9702 89
all 9703
imp 9704 89
imp 9705 9482
all 9706
all 9707
s 4066
* 9709 5
s 9710
= 695 9711
imp 9712 89
all 9713
imp 9714 89
* 1 9711
+ 9716 127
= 17 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 9715 9722
imp 9723 89
imp 9724 89
imp 9708 9725
imp 9726 89
imp 9727 89
imp 804 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 9508
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
= 268 4066
imp 9742 89
all 9743
imp 9744 89
= 1277 4066
imp 9746 89
imp 1276 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 523 9752
imp 9753 89
imp 1272 9754
imp 9755 89
v n20
* 5 9757
s 9758
+ 9759 1
= 9760 815
imp 9761 89
all 9762
imp 9763 89
+ 820 9758
= 142 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9764 9770
imp 9771 89
imp 355 9772
imp 713 9773
all 9774
all 9775
imp 9776 1030
imp 9777 89
imp 9778 89
imp 804 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
* 9466 5
+ 17 9788
* 9466 1
+ 51 9790
= 9789 9791
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 9787 9799
imp 9756 9800
imp 9745 9801
imp 2603 9802
all 9803
all 9804
all 9805
= 3443 900
imp 9807 89
all 9808
imp 9809 89
= 3365 900
imp 9811 89
all 9812
imp 9813 89
imp 3763 9376
all 9815
all 9816
imp 9817 4708
imp 9818 89
imp 9819 89
imp 804 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 2925 9376
all 9829
all 9830
imp 9831 2962
imp 9832 89
imp 9833 89
imp 804 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
+ 127 9391
+ 17 9393
= 9843 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
= 542 394
imp 9851 9852
imp 9842 9853
imp 9828 9854
imp 9814 9855
imp 9810 9856
imp 9806 9857
imp 9741 9858
all 9859
= 184 9466
imp 9861 89
all 9862
imp 9863 89
imp 9864 9629
all 9865
all 9866
s 4149
* 9868 5
s 9869
= 695 9870
imp 9871 89
all 9872
imp 9873 89
* 1 9870
+ 9875 127
= 17 9876
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
imp 9874 9881
imp 9882 89
imp 9883 89
imp 9867 9884
imp 9885 89
imp 9886 89
imp 804 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 9655
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
= 268 4149
imp 9901 89
all 9902
imp 9903 89
= 1277 4149
imp 9905 89
imp 1276 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 523 9911
imp 9912 89
imp 1272 9913
imp 9914 89
v n21
* 5 9916
s 9917
+ 9918 1
= 9919 815
imp 9920 89
all 9921
imp 9922 89
+ 820 9917
= 142 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 9923 9929
imp 9930 89
imp 355 9931
imp 713 9932
all 9933
all 9934
imp 9935 1030
imp 9936 89
imp 9937 89
imp 804 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
* 9613 5
+ 17 9947
* 9613 1
+ 51 9949
= 9948 9950
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 9946 9958
imp 9915 9959
imp 9904 9960
imp 2603 9961
all 9962
all 9963
all 9964
= 3767 3006
imp 9966 89
all 9967
imp 9968 89
= 695 3006
imp 9970 89
all 9971
imp 9972 89
imp 3799 9482
all 9974
all 9975
imp 9976 3941
imp 9977 89
imp 9978 89
imp 804 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 808 9482
all 9988
all 9989
imp 9990 848
imp 9991 89
imp 9992 89
imp 804 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
+ 127 9497
+ 17 9499
= 10002 10003
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
= 549 17
imp 10010 10011
imp 10001 10012
imp 9987 10013
imp 9973 10014
imp 9969 10015
imp 9965 10016
imp 9900 10017
all 10018
all 10019
= 184 9613
imp 10021 89
all 10022
imp 10023 89
imp 10024 9773
all 10025
all 10026
s 9360
* 10028 5
s 10029
= 695 10030
imp 10031 89
all 10032
imp 10033 89
* 1 10030
+ 10035 127
= 17 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10034 10041
imp 10042 89
imp 10043 89
imp 10027 10044
imp 10045 89
imp 10046 89
imp 804 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 9799
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
= 268 9360
imp 10061 89
all 10062
imp 10063 89
= 1277 9360
imp 10065 89
imp 1276 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 523 10071
imp 10072 89
imp 1272 10073
imp 10074 89
v n22
* 5 10076
s 10077
+ 10078 1
= 10079 815
imp 10080 89
all 10081
imp 10082 89
+ 820 10077
= 142 10084
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10083 10089
imp 10090 89
imp 355 10091
imp 713 10092
all 10093
all 10094
imp 10095 1030
imp 10096 89
imp 10097 89
imp 804 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
* 9757 5
+ 17 10107
* 9757 1
+ 51 10109
= 10108 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10106 10118
imp 10075 10119
imp 10064 10120
imp 2603 10121
all 10122
all 10123
all 10124
= 592 3958
imp 10126 89
all 10127
imp 10128 89
= 695 3958
imp 10130 89
all 10131
imp 10132 89
imp 1617 9629
all 10134
all 10135
imp 10136 3075
imp 10137 89
imp 10138 89
imp 804 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 808 9629
all 10148
all 10149
imp 10150 848
imp 10151 89
imp 10152 89
imp 804 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
+ 127 9644
+ 17 9646
= 10162 10163
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 3096
imp 10161 10171
imp 10147 10172
imp 10133 10173
imp 10129 10174
imp 10125 10175
imp 10060 10176
all 10177
all 10178
all 10179
imp 2925 9932
all 10181
all 10182
imp 10183 2962
imp 10184 89
imp 10185 89
imp 804 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 9958
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
v n23
* 5 10200
s 10201
+ 10202 1
= 10203 815
imp 10204 89
all 10205
imp 10206 89
+ 820 10201
= 142 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10207 10213
imp 10214 89
imp 355 10215
imp 713 10216
all 10217
all 10218
imp 10219 1030
imp 10220 89
imp 10221 89
imp 804 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
* 9916 5
+ 17 10231
* 9916 1
+ 51 10233
= 10232 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10230 10242
imp 3005 10243
imp 2994 10244
imp 2603 10245
all 10246
all 10247
all 10248
imp 1617 9773
all 10250
all 10251
imp 10252 3075
imp 10253 89
imp 10254 89
imp 804 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 808 9773
all 10264
all 10265
imp 10266 848
imp 10267 89
imp 10268 89
imp 804 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
+ 127 9788
+ 17 9790
= 10278 10279
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 3096
imp 10277 10287
imp 10263 10288
imp 1307 10289
imp 3059 10290
imp 10249 10291
imp 10199 10292
all 10293
all 10294
all 10295
all 10296
imp 2973 10118
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
* 10076 5
+ 17 10303
* 10076 1
+ 51 10305
= 10304 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 3036 10314
imp 3005 10315
imp 2994 10316
imp 2603 10317
all 10318
all 10319
all 10320
+ 127 9947
+ 17 9949
= 10322 10323
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 3096
imp 859 10331
imp 3086 10332
imp 1307 10333
imp 3059 10334
imp 10321 10335
imp 10302 10336
all 10337
all 10338
all 10339
all 10340
all 10341
spec 3109 2926 3623
spec 10342 809 10343
spec 10297 753 10344
spec 10180 142 10345
spec 10020 127 10346
spec 9860 5 10347
spec 9701 1 10348
mp 9556 10349 3623
mp 9515 10350 3623
mp 9450 10351 3623
mp 9323 10352 3623
mp 9446 10353 3623
mp 9281 10354 3623
+ 591 9066
= 10356 9428
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
= 9427 9282
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
+ 593 9234
= 9685 10371
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
+ 593 9232
= 10379 9686
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 9693
imp 10378 10387
+ 394 9391
+ 127 9393
= 10389 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
= 10389 9844
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 9851 10404
imp 10397 10405
all 10406
+ 142 9497
+ 127 9499
= 10408 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
= 10408 10003
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10010 10423
imp 10416 10424
all 10425
all 10426
spec 1223 2926 3623
spec 10427 5 10428
spec 10407 183 10429
spec 10388 1 10430
mp 10370 10431 3623
+ 127 9232
= 10433 9686
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
+ 127 9234
= 9233 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10440 10448
= 9392 10390
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 9851 10456
all 10457
spec 1247 2926 3623
spec 10458 1 10459
spec 10449 183 10460
mp 9289 10461 3623
mp 10363 10432 10462
mp 9435 10355 10463
intro 10464
mp 9296 3623 3623
intro 10466
intro 10467
mp 9298 3623 10468
intro 10469
dne 10470
mp 9296 10465 10471
intro 10472
mp 9293 3623 3623
intro 10474
intro 10475
mp 9298 3623 10476
intro 10477
dne 10478
mp 9293 10473 10479
intro 10480
mp 9299 3623 3623
intro 10482
intro 10483
mp 9301 3623 10484
intro 10485
dne 10486
mp 9299 10481 10487
intro 10488
mp 9289 3623 3623
intro 10490
intro 10491
mp 9301 3623 10492
intro 10493
dne 10494
mp 9289 10489 10495
intro 10496
mp 9302 3623 3623
intro 10498
intro 10499
mp 9304 3623 10500
intro 10501
dne 10502
mp 9302 10497 10503
intro 10504
mp 9281 3623 3623
intro 10506
intro 10507
mp 9304 3623 10508
intro 10509
dne 10510
mp 9281 10505 10511
intro 10512
mp 9305 10513 3623
mp 1815 3623 10514
intro 10515
gen 10516
mp 9307 9426 10517
intro 10518
dne 10519
intro 10520
mp 8150 3623 3623
intro 10522
intro 10523
mp 9023 3623 10524
intro 10525
dne 10526
mp 8150 10521 10527
intro 10528
mp 3361 3623 3623
intro 10530
intro 10531
mp 9023 3623 10532
intro 10533
dne 10534
mp 3361 10529 10535
intro 10536
mp 9024 3623 3623
intro 10538
intro 10539
mp 9026 3623 10540
intro 10541
dne 10542
mp 9024 10537 10543
intro 10544
mp 8144 3623 3623
intro 10546
intro 10547
mp 9026 3623 10548
intro 10549
dne 10550
mp 8144 10545 10551
intro 10552
mp 9027 3623 3623
intro 10554
intro 10555
mp 9029 3623 10556
intro 10557
dne 10558
mp 9027 10553 10559
intro 10560
mp 9022 3623 3623
intro 10562
intro 10563
mp 9029 3623 10564
intro 10565
dne 10566
mp 9022 10561 10567
intro 10568
mp 9030 10569 3623
mp 3096 3623 10570
intro 10571
gen 10572
mp 9032 9267 10573
intro 10574
dne 10575
intro 10576
intro 10577
intro 10578
intro 10579
gen 10580
gen 10581
gen 10582
mp 8891 9161 10583
spec 8884 1 10584
mp 1317 10585 8450
+ 591 933
= 932 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
= 695 549
imp 10595 89
all 10596
imp 10597 89
imp 945 9294
all 10599
imp 10600 89
imp 10598 10601
imp 10602 89
imp 10603 89
imp 10594 10604
imp 10605 89
imp 10606 89
imp 8774 10607
imp 10608 89
imp 10609 89
all 10610
imp 8992 89
imp 2116 10612
imp 808 10613
imp 808 9008
all 10615
all 10616
imp 10617 848
imp 10618 89
imp 10619 89
imp 804 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 9028
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 558 10633
imp 1617 10634
all 10635
spec 10636 1 3623
spec 10614 5 10637
mp 2033 10638 3623
mp 2136 10639 3623
= 127 51
= 51 127
spec 6194 127 6195
mp 6821 10643 3623
refl 127
law 10645
subst 1936 127 51 3623 10646
mp 10642 10644 10647
intro 10648
= 1227 313
imp 10650 89
all 10651
imp 10652 89
= 1227 753
imp 10654 89
all 10655
imp 10656 89
spec 10599 127 3623
mp 10657 10658 3623
spec 92 127 3623
subst 6596 127 183 3623 10660
mp 10653 10659 10661
mp 10641 10649 10662
intro 10663
mp 10600 3623 3623
intro 10665
intro 10666
mp 10602 3623 10667
intro 10668
dne 10669
mp 10600 10664 10670
intro 10671
mp 10598 3623 3623
intro 10673
intro 10674
mp 10602 3623 10675
intro 10676
dne 10677
mp 10598 10672 10678
intro 10679
mp 10603 3623 3623
intro 10681
intro 10682
mp 10605 3623 10683
intro 10684
dne 10685
mp 10603 10680 10686
intro 10687
mp 10594 3623 3623
intro 10689
intro 10690
mp 10605 3623 10691
intro 10692
dne 10693
mp 10594 10688 10694
intro 10695
mp 10606 3623 3623
intro 10697
intro 10698
mp 10608 3623 10699
intro 10700
dne 10701
mp 10606 10696 10702
intro 10703
mp 8774 3623 3623
intro 10705
intro 10706
mp 10608 3623 10707
intro 10708
dne 10709
mp 8774 10704 10710
intro 10711
mp 10609 10712 3623
mp 89 3623 10713
intro 10714
gen 10715
mp 10611 10640 10716
intro 10717
dne 10718
intro 10719
mp 2136 3623 3623
intro 10721
intro 10722
mp 8875 3623 10723
intro 10724
dne 10725
mp 2136 10720 10726
intro 10727
mp 8875 3623 8519
intro 10729
dne 10730
mp 2033 10728 10731
intro 10732
mp 8876 10733 3623
mp 89 3623 10734
intro 10735
gen 10736
mp 8878 10586 10737
intro 10738
dne 10739
mp 89 3623 10740
intro 10741
gen 10742
mp 211 8874 10743
intro 10744
dne 10745
intro 10746
mp 8851 3623 8519
intro 10748
dne 10749
mp 2033 10747 10750
intro 10751
mp 8851 3623 7039
intro 10753
dne 10754
mp 1696 10752 10755
intro 10756
mp 8852 3623 3623
intro 10758
intro 10759
mp 8854 3623 10760
intro 10761
dne 10762
mp 8852 10757 10763
intro 10764
mp 1682 3623 3623
intro 10766
intro 10767
mp 8854 3623 10768
intro 10769
dne 10770
mp 1682 10765 10771
intro 10772
mp 8855 10773 3623
mp 89 3623 10774
intro 10775
gen 10776
mp 8857 8866 10777
intro 10778
dne 10779
mp 89 3623 10780
intro 10781
gen 10782
mp 8001 3623 10783
intro 10784
dne 10785
mp 89 3623 10786
intro 10787
gen 10788
mp 8004 8849 10789
intro 10790
dne 10791
intro 10792
dne 10793
intro 10794
intro 10795
intro 10796
intro 10797
gen 10798
gen 10799
gen 10800
mp 3124 7969 10801
intro 10802
imp 3096 89
imp 2492 89
imp 8774 89
all 10806
imp 3036 89
all 10808
imp 10809 89
spec 1088 542 3623
spec 10810 1 10811
imp 8079 3048
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
= 268 809
imp 10818 89
all 10819
imp 10820 89
= 1277 809
imp 10822 89
imp 1276 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 523 10828
imp 10829 89
imp 1272 10830
imp 10831 89
imp 713 9051
all 10833
all 10834
imp 10835 1030
imp 10836 89
imp 10837 89
imp 804 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
+ 51 9068
= 9067 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 10846 10855
imp 10832 10856
imp 10821 10857
imp 2603 10858
all 10859
all 10860
all 10861
imp 3799 3022
all 10863
all 10864
imp 10865 4470
imp 10866 89
imp 10867 89
imp 804 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 10876 3048
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 3881 9008
all 10882
all 10883
imp 10884 4505
imp 10885 89
imp 10886 89
imp 804 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 8790
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
= 268 2926
imp 10901 89
all 10902
imp 10903 89
= 1277 2926
imp 10905 89
imp 1276 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 523 10911
imp 10912 89
imp 1272 10913
imp 10914 89
imp 713 9217
all 10916
all 10917
imp 10918 1030
imp 10919 89
imp 10920 89
imp 804 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 9551
imp 10915 10930
imp 10904 10931
imp 2603 10932
all 10933
all 10934
all 10935
imp 713 9008
all 10937
all 10938
imp 10939 1030
imp 10940 89
imp 10941 89
imp 804 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10950 8790
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 7151 10956
imp 259 10957
imp 10936 10958
imp 10900 10959
imp 9065 10855
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 713 9376
all 10966
all 10967
imp 10968 1030
imp 10969 89
imp 10970 89
imp 804 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 9592
imp 2618 10980
imp 2607 10981
imp 2603 10982
all 10983
all 10984
all 10985
imp 10856 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 409 10991
imp 259 10992
imp 10986 10993
imp 10965 10994
all 10995
imp 1460 9551
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 2632 9508
imp 2618 11002
imp 2607 11003
imp 2603 11004
all 11005
all 11006
all 11007
imp 1678 9551
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 409 11014
imp 259 11015
imp 11008 11016
imp 11001 11017
all 11018
all 11019
spec 2656 720 3623
spec 11020 549 11021
spec 10996 542 11022
spec 10960 5 11023
mp 10881 11024 3623
mp 10862 11025 3623
= 0 5
imp 11027 89
= 2 17
imp 11029 89
all 11030
imp 11031 89
spec 5706 5 5707
spec 112 5 3623
mp 11032 11033 11034
= 142 394
= 3484 542
imp 11037 89
all 11038
imp 11039 89
= 3365 5
imp 11041 89
all 11042
imp 11043 89
imp 6249 89
imp 11044 11045
spec 204 142 3623
spec 11046 394 11047
mp 11040 11048 3623
= 1 7556
subst 1125 5 0 3623 5249
add0 142
law 11052
subst 7552 0 5 11051 11053
refl 7545
law 11055
subst 11050 7545 142 11054 11056
subst 6249 7545 394 3623 11057
mp 11036 11049 11058
intro 11059
subst 206 0 5 3623 4636
mp 1124 11060 11061
intro 11062
mp 11028 11035 11063
mp 255 11026 11064
= 3365 549
imp 11066 89
all 11067
imp 11068 89
= 695 3309
imp 11070 89
all 11071
imp 11072 89
= 3443 5
imp 11074 89
all 11075
imp 11076 89
imp 11077 7321
imp 11073 11078
spec 7334 593 7335
spec 11079 542 11080
= 695 6
imp 11082 89
all 11083
imp 11084 89
imp 136 11085
spec 190 5 3623
spec 11086 394 11087
= 7295 394
spec 3636 142 3623
= 7439 1
+ 1 394
= 3475 11092
spec 15 142 3623
spec 11093 5 11094
subst 11050 7545 7295 11095 11056
subst 11091 7545 394 3623 11096
mp 11089 11090 11097
intro 11098
mp 3638 11088 11099
mp 1046 11081 11100
mp 11069 11101 3623
mp 808 11065 11102
imp 8774 8718
imp 11104 89
spec 10815 1 3623
+ 161 931
* 142 51
+ 11108 933
= 11107 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 945 1262
all 11117
+ 2291 3037
+ 4953 3039
= 11119 11120
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
+ 127 3037
= 11128 3040
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11127 11135
imp 8797 11136
imp 8148 1144
all 11138
+ 2289 8134
+ 2291 8136
= 11140 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
+ 142 8134
+ 127 8136
= 11149 11150
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11148 11157
imp 11139 11158
all 11159
imp 9080 1144
all 11161
+ 2289 9066
+ 2291 9068
= 11163 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
+ 142 9066
+ 127 9068
= 11172 11173
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11171 11180
imp 11162 11181
all 11182
all 11183
spec 2920 720 3623
spec 11184 1 11185
spec 11160 51 11186
spec 11137 17 11187
imp 3361 916
all 11189
all 11190
imp 11191 4024
imp 11192 89
imp 11193 89
imp 804 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
= 3475 549
imp 11203 89
all 11204
imp 11205 89
= 3641 720
imp 11207 89
all 11208
imp 11209 89
imp 2925 3022
all 11211
all 11212
imp 11213 2962
imp 11214 89
imp 11215 89
imp 804 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11224 8797
imp 11210 11225
imp 10900 11226
imp 3962 9051
all 11228
all 11229
= 695 3969
imp 11231 89
all 11232
imp 11233 89
+ 3974 127
= 17 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11234 11240
imp 11241 89
imp 11242 89
imp 11230 11243
imp 11244 89
imp 11245 89
imp 804 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 10855
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
= 25 753
imp 11260 89
all 11261
imp 11262 89
imp 10950 11139
imp 11263 11264
imp 11259 11265
all 11266
imp 1617 9217
all 11268
all 11269
imp 11270 1636
imp 11271 89
imp 11272 89
imp 804 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 9551
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 10846 11162
imp 405 11287
imp 11286 11288
all 11289
all 11290
imp 1647 9592
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 9246 1144
all 11297
imp 1678 11298
imp 405 11299
imp 11296 11300
all 11301
all 11302
all 11303
spec 1691 720 3623
spec 11304 549 11305
spec 11291 542 11306
spec 11267 142 11307
spec 11227 17 11308
mp 10881 11309 3623
= 3484 549
imp 11311 89
all 11312
imp 11313 89
= 3475 593
imp 11315 89
all 11316
imp 11317 89
= 3641 1042
imp 11319 89
all 11320
imp 11321 89
= 3641 5
imp 11323 89
all 11324
imp 11325 89
imp 11044 11326
imp 11322 11327
= 3838 17
imp 11329 89
all 11330
imp 11331 89
= 3838 5
imp 11333 89
all 11334
imp 11335 89
imp 123 11336
imp 11332 11337
all 11338
spec 140 142 3623
spec 11339 591 11340
spec 11328 542 11341
spec 117 142 3623
mp 11318 11342 11343
mp 11314 11344 3623
mp 11206 11310 11345
mp 11202 11346 3623
mp 11118 11188 11347
+ 1541 3037
+ 17 3039
= 11349 11350
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
* 127 51
= 1 11358
spec 53 17 3623
refl 4953
law 11361
subst 11359 4953 17 11360 11362
+ 394 3039
= 3038 11364
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
= 1 163
refl 70
law 11373
subst 11372 70 127 3623 11374
+ 142 931
+ 394 933
= 11376 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
+ 394 3037
= 11385 11350
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 11371
+ 127 8134
+ 17 8136
= 11394 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
= 8135 11150
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11402 11409
all 11410
spec 1247 720 3623
spec 11411 17 11412
spec 11393 127 11413
mp 11384 11414 3623
subst 11371 127 70 11375 11415
subst 11357 17 4953 11363 11416
mp 11116 11348 11417
mp 8717 10705 11418
intro 11419
mp 11105 11106 11420
intro 11421
mp 10817 11103 11422
intro 11423
imp 8251 6403
imp 11425 89
imp 11426 89
imp 804 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
= 1543 2948
imp 11436 89
all 11437
imp 11438 89
+ 2953 1541
= 17 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11439 11445
imp 11446 89
imp 11447 89
imp 8251 11448
imp 11449 89
imp 11450 89
imp 804 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 3763 3022
all 11460
all 11461
* 542 142
s 11463
+ 11464 1
= 11465 3770
imp 11466 89
all 11467
imp 11468 89
+ 3775 11463
= 17 11470
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
imp 11469 11475
imp 11476 89
imp 11477 89
imp 11462 11478
imp 11479 89
imp 11480 89
imp 804 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11462 4442
imp 11490 89
imp 11491 89
imp 804 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
= 163 1
imp 11500 11501
imp 11489 11502
imp 3799 9008
all 11504
all 11505
imp 11506 3941
imp 11507 89
imp 11508 89
imp 804 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11506 4470
imp 11518 89
imp 11519 89
imp 804 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 119
imp 11517 11529
all 11530
imp 9054 1485
imp 11532 89
imp 11533 89
imp 804 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 9065 119
imp 11542 11543
all 11544
all 11545
spec 1501 549 3623
spec 11546 394 11547
spec 11531 70 11548
spec 11503 127 11549
imp 541 3022
all 11551
all 11552
= 11465 3719
imp 11554 89
all 11555
imp 11556 89
+ 3724 11463
= 17 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 11557 11563
imp 11564 89
imp 11565 89
imp 11553 11566
imp 11567 89
imp 11568 89
imp 804 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
+ 809 549
= 184 11578
imp 11579 89
all 11580
imp 11581 89
imp 11582 3022
all 11583
all 11584
* 542 127
s 11586
+ 11587 1
+ 720 394
s 11589
* 11590 5
s 11591
= 11588 11592
imp 11593 89
all 11594
imp 11595 89
* 1 11592
+ 11597 11586
= 17 11598
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 11596 11603
imp 11604 89
imp 11605 89
imp 11585 11606
imp 11607 89
imp 11608 89
imp 804 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 8079 11617
+ 2926 542
= 184 11619
imp 11620 89
all 11621
imp 11622 89
imp 11623 9008
all 11624
all 11625
* 549 127
s 11627
+ 11628 1
+ 753 142
s 11630
* 11631 5
s 11632
= 11629 11633
imp 11634 89
all 11635
imp 11636 89
* 1 11633
+ 11638 11627
= 17 11639
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 11637 11644
imp 11645 89
imp 11646 89
imp 11626 11647
imp 11648 89
imp 11649 89
imp 804 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 10950 11658
all 11659
+ 900 542
= 184 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 9051
all 11666
all 11667
+ 809 142
s 11669
* 11670 5
s 11671
= 1543 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 1541
= 17 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
imp 11685 89
imp 11668 11686
imp 11687 89
imp 11688 89
imp 804 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 10846 11697
all 11698
all 11699
imp 11224 11700
imp 1537 9217
all 11702
all 11703
imp 11704 1561
imp 11705 89
imp 11706 89
imp 804 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
imp 10929 11715
all 11716
all 11717
imp 10950 11718
all 11719
spec 1578 549 3623
spec 11720 142 11721
spec 11701 17 11722
mp 11202 11723 3623
spec 11660 5 11724
spec 11618 1 11725
mp 8774 11726 3623
subst 11577 7545 394 3623 11727
mp 11459 11550 11728
mp 11435 11729 3623
mp 7013 11424 11730
mp 89 3623 11731
intro 11732
gen 11733
mp 10807 10812 11734
intro 11735
dne 11736
mp 89 3623 11737
intro 11738
gen 11739
mp 1836 8828 11740
intro 11741
dne 11742
intro 11743
spec 8343 1 8364
mp 3095 11745 3623
mp 8588 11744 11746
intro 11747
imp 7133 7331
imp 665 11749
spec 225 17 3623
spec 11750 127 11751
= 3484 5
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
imp 11757 6832
spec 2152 127 3623
spec 11758 17 11759
mp 10805 11760 3623
mp 1837 11752 11761
subst 1105 17 127 3623 4896
mp 3096 3623 11763
intro 11764
mp 1860 11762 11765
mp 2086 11748 11766
intro 11767
dne 11768
mp 3096 3623 11769
intro 11770
imp 11756 6829
imp 11318 11772
imp 123 11326
imp 3645 11774
all 11775
spec 140 127 3623
spec 11776 313 11777
spec 11773 17 11778
spec 117 127 3623
mp 8813 11779 11780
mp 2492 11781 3623
= 3365 394
imp 11783 89
all 11784
imp 11785 89
= 542 1
imp 11787 89
imp 11077 11788
spec 204 394 3623
spec 11789 142 11790
mp 11786 11791 3623
= 1 7569
= 3641 542
add0 394
law 11795
subst 11794 0 5 11051 11796
refl 505
law 11798
subst 11793 505 394 11797 11799
subst 11787 505 142 3623 11800
mp 9694 11792 11801
intro 11802
mp 1124 11803 11061
intro 11804
mp 11028 11035 11805
mp 255 11026 11806
imp 11044 7321
imp 1898 11808
spec 7334 591 7335
spec 11809 542 11810
= 25 394
imp 11812 89
all 11813
imp 11814 89
spec 11086 142 11087
= 7302 142
spec 11813 394 3623
+ 17 542
= 11819 1
+ 1 542
= 3641 11821
spec 15 394 3623
spec 11822 5 11823
subst 11793 505 7302 11824 11799
subst 11820 505 142 3623 11825
mp 11817 11818 11826
intro 11827
mp 11815 11816 11828
mp 1886 11811 11829
mp 11314 11830 3623
mp 808 11807 11831
+ 6105 931
* 394 51
+ 11834 933
= 11833 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 945 6967
all 11843
spec 11137 127 11187
= 3641 549
imp 11846 89
all 11847
imp 11848 89
= 3838 720
imp 11850 89
all 11851
imp 11852 89
imp 11500 8797
imp 11853 11854
imp 10900 11855
spec 11267 394 11307
spec 11856 127 11857
mp 10881 11858 3623
= 3838 3309
imp 11860 89
all 11861
imp 11862 89
imp 11077 11336
imp 11863 11864
= 3920 17
imp 11866 89
all 11867
imp 11868 89
= 3920 5
imp 11870 89
all 11871
imp 11872 89
imp 123 11873
imp 11869 11874
all 11875
spec 140 394 3623
spec 11876 593 11877
spec 11865 542 11878
spec 117 394 3623
mp 11322 11879 11880
mp 11069 11881 3623
mp 11849 11859 11882
mp 11435 11883 3623
mp 11844 11845 11884
+ 11586 3037
= 11886 11350
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
= 1 11108
spec 53 127 3623
refl 11358
law 11896
subst 11894 11358 127 11895 11897
+ 542 3039
= 3038 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
= 1 1225
refl 268
law 11908
subst 11907 268 17 3623 11909
+ 394 931
+ 142 933
= 11911 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
+ 542 3037
= 11920 11350
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11927 11906
spec 11411 127 11412
spec 11928 17 11929
mp 11919 11930 3623
subst 11906 17 268 11910 11931
subst 11893 127 11358 11898 11932
mp 11842 11885 11933
mp 8717 10705 11934
intro 11935
mp 11105 11106 11936
intro 11937
mp 10817 11832 11938
intro 11939
= 11588 3367
imp 11941 89
all 11942
imp 11943 89
+ 3372 11586
= 17 11945
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 11944 11950
imp 11951 89
imp 11952 89
imp 11191 11953
imp 11954 89
imp 11955 89
imp 804 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
* 549 142
s 11965
+ 11966 1
= 11967 2948
imp 11968 89
all 11969
imp 11970 89
+ 2953 11965
= 17 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11971 11977
imp 11978 89
imp 11979 89
imp 11213 11980
imp 11981 89
imp 11982 89
imp 804 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
= 1225 1
imp 11224 11992
imp 11991 11993
imp 3763 9008
all 11995
all 11996
imp 11997 4708
imp 11998 89
imp 11999 89
imp 804 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 11997 4442
imp 12009 89
imp 12010 89
imp 804 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 119
imp 12008 12020
all 12021
spec 11546 142 11547
spec 12022 268 12023
spec 11994 17 12024
= 11967 3719
imp 12026 89
all 12027
imp 12028 89
+ 3724 11965
= 17 12030
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 12029 12035
imp 12036 89
imp 12037 89
imp 11553 12038
imp 12039 89
imp 12040 89
imp 804 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
+ 2926 549
= 184 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 3022
all 12055
all 12056
+ 753 394
s 12058
* 12059 5
s 12060
= 11629 12061
imp 12062 89
all 12063
imp 12064 89
* 1 12061
+ 12066 11627
= 17 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12065 12072
imp 12073 89
imp 12074 89
imp 12057 12075
imp 12076 89
imp 12077 89
imp 804 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 8079 12086
imp 11665 9008
all 12088
all 12089
s 7168
+ 12091 1
= 12092 11672
imp 12093 89
all 12094
imp 12095 89
+ 11677 7168
= 17 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12096 12102
imp 12103 89
imp 12104 89
imp 12090 12105
imp 12106 89
imp 12107 89
imp 804 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 10950 12116
all 12117
+ 3006 542
= 184 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 9051
all 12124
all 12125
+ 2926 142
s 12127
* 12128 5
s 12129
= 1543 12130
imp 12131 89
all 12132
imp 12133 89
* 1 12130
+ 12135 1541
= 17 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 12134 12141
imp 12142 89
imp 12143 89
imp 12126 12144
imp 12145 89
imp 12146 89
imp 804 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 10846 12155
all 12156
all 12157
imp 11500 12158
spec 11720 394 11721
spec 12159 127 12160
mp 11435 12161 3623
spec 12118 5 12162
spec 12087 1 12163
mp 8774 12164 3623
subst 12049 505 142 3623 12165
mp 11964 12025 12166
mp 11202 12167 3623
mp 269 11940 12168
mp 89 3623 12169
intro 12170
gen 12171
mp 10807 10812 12172
intro 12173
dne 12174
mp 89 3623 12175
intro 12176
gen 12177
mp 146 11782 12178
intro 12179
dne 12180
intro 12181
dne 12182
mp 3096 3623 12183
intro 12184
mp 10805 11771 12185
intro 12186
dne 12187
mp 3096 3623 12188
intro 12189
mp 10804 12190 7207
intro 12191
dne 12192
intro 12193
intro 12194
intro 12195
intro 12196
intro 12197
intro 12198
intro 12199
gen 12200
gen 12201
gen 12202
gen 12203
gen 12204
gen 12205
gen 12206
mp 3110 10803 12207
intro 12208
= 1194 69
imp 12210 89
all 12211
imp 12212 89
imp 12213 6596
all 12214
* 127 542
+ 12216 1648
+ 1050 1650
= 12217 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
= 1650 163
imp 12226 89
all 12227
imp 12228 89
imp 12229 1188
all 12230
+ 542 69
+ 394 70
= 12232 12233
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12231 12240
imp 12225 12241
all 12242
+ 5422 860
+ 1600 862
= 12244 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
= 862 163
imp 12253 89
all 12254
imp 12255 89
imp 12256 1188
all 12257
+ 549 69
= 12259 2726
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12258 12266
imp 12252 12267
all 12268
all 12269
+ 1050 2974
+ 1600 2976
= 12271 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
= 2976 163
imp 12280 89
all 12281
imp 12282 89
imp 12283 1188
all 12284
imp 12285 2733
imp 12279 12286
all 12287
all 12288
all 12289
spec 2739 127 3623
spec 12290 17 12291
spec 12270 5 12292
spec 12243 1 12293
spec 2735 127 12294
mp 2299 12295 3623
= 1194 7001
imp 12297 89
all 12298
imp 12299 89
imp 12300 6596
imp 6596 12300
imp 12302 89
imp 12301 12303
imp 1682 1147
all 12305
imp 6966 89
imp 1266 12307
spec 2912 1 3623
spec 2911 5 12309
spec 12308 142 12310
mp 12306 12311 3623
mp 12301 3623 3623
intro 12313
intro 12314
mp 12304 12312 12315
intro 12316
dne 12317
= 70 4941
spec 66 5 3623
spec 12319 1 12320
subst 7623 59 64 12321 3623
mp 12300 12318 12322
intro 12323
gen 12324
mp 12215 12296 12325
intro 12326
intro 12327
gen 12328
gen 12329
gen 12330
gen 12331
mp 2921 12209 12332
intro 12333
= 59 163
imp 12335 89
all 12336
imp 12337 89
imp 446 1597
imp 298 12339
all 12340
imp 12341 89
imp 2888 12342
imp 12343 89
imp 12344 89
imp 97 12345
imp 12346 89
= 55 127
imp 12348 89
all 12349
imp 12350 89
imp 527 1597
imp 446 12352
all 12353
imp 12354 89
imp 12351 12355
imp 12356 89
imp 12357 89
imp 2888 12358
imp 12359 89
= 59 1308
imp 12361 89
all 12362
imp 12363 89
= 59 11108
imp 12365 89
all 12366
imp 12367 89
imp 12364 12368
imp 6983 12369
imp 12360 12370
= 55 142
imp 12372 89
all 12373
imp 12374 89
imp 398 1597
imp 527 12376
all 12377
imp 12378 89
imp 12375 12379
imp 12380 89
imp 12381 89
imp 12351 12382
imp 12383 89
= 59 4953
imp 12385 89
all 12386
imp 12387 89
imp 2869 12388
imp 2873 12389
imp 12384 12390
all 12391
imp 1682 527
imp 398 12393
all 12394
imp 12395 89
imp 2607 12396
imp 12397 89
imp 12398 89
imp 2851 12399
imp 12400 89
imp 2865 2873
imp 2869 12402
imp 12401 12403
all 12404
all 12405
spec 2880 1 3623
spec 2879 5 12407
spec 12406 51 12408
spec 12392 17 12409
spec 12371 1 12410
spec 2899 1 3623
spec 2898 5 12412
mp 1149 12413 3623
mp 12347 12411 12414
= 4941 70
spec 12336 17 3623
spec 7002 1 7003
subst 11372 70 4941 12418 11374
mp 12416 12417 12419
intro 12420
mp 12338 12415 12421
mp 2904 12422 3623
subst 1188 4953 17 11360 12423
intro 12424
mp 2905 3623 12425
= 70 142
imp 12427 89
all 12428
imp 12429 89
= 70 1225
imp 12431 89
all 12432
imp 12433 89
imp 12430 12434
spec 278 17 7022
spec 12435 5 12436
mp 446 12437 3623
intro 12438
mp 2906 12426 12439
intro 12440
intro 12441
gen 12442
gen 12443
gen 12444
mp 2913 12334 12445
intro 12446
spec 97 5 3623
mp 2888 3623 12448
spec 97 1 3623
mp 97 3623 12450
spec 2883 1 3623
spec 2882 51 12452
imp 527 1147
spec 12454 1 3623
mp 446 12455 3623
mp 298 12456 3623
mp 879 12453 12457
intro 12458
intro 12459
gen 12460
mp 2891 12451 12461
intro 12462
mp 2894 12449 12463
intro 12464
intro 12465
gen 12466
gen 12467
mp 2900 12447 12468
intro 12469
spec 92 5 3623
subst 1165 5 1 3623 12471
intro 12472
gen 12473
gen 12474
mp 2884 12470 12475
intro 12476
= 59 12216
imp 12478 89
all 12479
imp 12480 89
= 59 1050
imp 12482 89
all 12483
imp 12484 89
* 142 549
= 59 12486
imp 12487 89
all 12488
imp 12489 89
= 59 5280
imp 12491 89
all 12492
imp 12493 89
imp 12494 298
imp 12490 12495
all 12496
imp 12497 89
imp 12485 12498
imp 12499 89
imp 12500 89
imp 12481 12501
imp 12502 89
imp 12503 89
all 12504
* 394 720
= 59 12506
imp 12507 89
all 12508
imp 12509 89
imp 12510 2751
all 12511
imp 12512 89
imp 298 12513
imp 12514 89
imp 12515 89
imp 12490 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
* 5 142
spec 2831 12522 3623
spec 12521 3345 12523
= 70 1600
imp 12525 89
all 12526
imp 12527 89
= 268 1050
imp 12529 89
all 12530
imp 12531 89
= 268 12216
imp 12533 89
all 12534
imp 12535 89
mp 12500 3623 3623
intro 12537
intro 12538
mp 12502 3623 12539
intro 12540
dne 12541
mp 12497 3623 3623
intro 12543
intro 12544
mp 12499 12542 12545
intro 12546
dne 12547
spec 12496 17 12548
= 2861 2861
spec 12534 394 3623
refl 2861
law 12552
mp 12550 12551 12553
intro 12554
mp 12536 12549 12555
= 2289 2289
spec 12530 142 3623
refl 2289
law 12559
mp 12557 12558 12560
intro 12561
mp 12532 12556 12562
* 142 394
= 268 12564
imp 12565 89
all 12566
imp 12567 89
= 70 12564
imp 12569 89
all 12570
imp 12571 89
imp 1165 2699
imp 1252 12573
imp 1188 6596
imp 6884 12575
all 12576
spec 2406 17 3623
spec 12577 5 12578
spec 12574 1600 12579
= 268 5280
imp 12581 89
all 12582
imp 12583 89
= 268 12486
imp 12585 89
all 12586
imp 12587 89
* 394 549
= 59 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 446
imp 12510 12594
= 70 5280
imp 12596 89
all 12597
imp 12598 89
all 12595
imp 12600 89
imp 12599 12601
= 70 12486
imp 12603 89
all 12604
imp 12605 89
imp 12602 89
imp 12607 89
imp 12606 12608
mp 12607 3623 3623
intro 12610
intro 12611
mp 12609 3623 12612
intro 12613
dne 12614
mp 12600 3623 3623
intro 12616
intro 12617
mp 12602 12615 12618
intro 12619
dne 12620
spec 12595 17 12621
mp 12588 12622 3623
mp 12584 12623 3623
mp 272 12580 12624
* 394 542
= 59 12626
imp 12627 89
all 12628
imp 12629 89
* 6105 1
= 12631 1192
imp 12632 89
all 12633
imp 12634 89
imp 1188 12635
* 542 17
* 12637 1
= 12638 2169
imp 12639 89
all 12640
imp 12641 89
imp 1188 12642
all 12643
spec 2840 127 3623
spec 12644 1 12645
spec 12636 142 12646
imp 8030 1682
imp 874 12648
= 1194 542
imp 12650 89
all 12651
imp 12652 89
all 12649
imp 12654 89
imp 12653 12655
= 1194 549
imp 12657 89
all 12658
imp 12659 89
imp 12656 89
imp 12661 89
imp 12660 12662
mp 12661 3623 3623
intro 12664
intro 12665
mp 12663 3623 12666
intro 12667
dne 12668
mp 12654 3623 3623
intro 12670
intro 12671
mp 12656 12669 12672
intro 12673
dne 12674
spec 12649 1 12675
* 1225 1
= 12677 12486
imp 12678 89
all 12679
imp 12680 89
imp 12635 1188
imp 4721 12682
imp 4787 89
imp 12642 1188
imp 12684 12685
all 12686
spec 2846 127 3623
spec 12687 1 12688
spec 12683 542 12689
mp 4677 12690 3623
subst 11907 268 5 3623 11909
mp 12606 3623 3623
intro 12693
intro 12694
mp 12609 3623 12695
intro 12696
dne 12697
subst 12510 5 268 12692 12698
mp 12681 12691 12699
mp 8030 12676 12700
= 12677 5280
imp 12702 89
all 12703
imp 12704 89
spec 12683 394 12689
mp 4677 12706 3623
mp 12599 3623 3623
intro 12708
intro 12709
mp 12602 12615 12710
intro 12711
dne 12712
subst 12593 5 268 12692 12713
mp 12705 12707 12714
mp 1682 12701 12715
mp 398 12647 12716
subst 12630 268 5 3623 12717
mp 12572 12625 12718
mp 12568 3623 12719
intro 12720
gen 12721
mp 1164 12563 12722
intro 12723
dne 12724
mp 12528 3623 12725
intro 12726
gen 12727
mp 12505 12524 12728
intro 12729
dne 12730
mp 2873 3623 12731
intro 12732
= 1 2291
= 1461 0
spec 49 17 3623
subst 12735 0 5 11051 12736
refl 7001
law 12738
subst 12734 7001 0 12737 12739
spec 102 1 3623
subst 1188 0 7001 12740 12741
mp 2873 3623 12742
intro 12743
mp 1719 12733 12744
intro 12745
dne 12746
intro 12747
intro 12748
intro 12749
gen 12750
gen 12751
gen 12752
gen 12753
gen 12754
mp 2881 12477 12755
intro 12756
spec 270 1 3623
= 142 208
imp 12759 89
all 12760
spec 213 127 3623
mp 4677 12762 3623
= 163 17
* 163 208
= 12765 235
* 161 208
* 127 208
= 12767 12768
= 161 127
imp 12769 12770
* 1541 208
= 12772 236
= 1541 5
imp 12773 12774
all 12775
spec 244 163 3623
spec 12776 17 12777
spec 12771 1 12778
* 161 1
= 12780 268
* 161 394
= 12782 1
* 1308 5
* 2353 17
= 12785 1
= 1194 5228
spec 66 142 3623
spec 12787 17 12788
subst 12786 161 2289 12789 3623
* 5 1600
= 1 12785
* 1600 5
* 12564 17
= 12794 1
* 127 12522
* 142 2861
= 12797 1
* 3345 142
* 2289 1
* 17 1227
= 12800 12801
* 163 1
* 127 59
= 12803 12804
all 12805
spec 86 5 3623
spec 12806 127 12807
spec 12802 142 12808
* 163 142
= 12782 5228
= 1227 5205
spec 66 127 3623
spec 12812 5 12813
refl 12810
law 12815
subst 12811 163 3345 12814 12816
= 1 12782
* 142 70
= 12780 12819
* 1192 1
* 394 59
= 12821 12822
all 12823
spec 86 127 3623
spec 12824 5 12825
spec 12820 142 12826
subst 12818 12810 12796 12827 12816
subst 12798 12810 12799 12817 12828
subst 12798 12799 12791 12809 12829
* 127 1225
* 142 6105
= 12832 1227
spec 12787 5 12788
refl 12831
law 12835
subst 12833 1225 12522 12834 12836
* 12564 1
* 142 1194
= 12838 12839
spec 12824 142 12825
spec 12840 5 12841
subst 12795 12831 12796 12837 12842
subst 12795 12796 12791 12830 12843
= 12785 4941
spec 12787 127 12788
refl 12784
law 12847
subst 12845 1308 1600 12846 12848
subst 12786 12793 12791 12844 12849
subst 12792 12784 12791 12850 12848
subst 12783 12799 12791 12809 12817
subst 12783 12791 12784 12851 12852
subst 12783 12784 2289 12790 12853
subst 12781 142 208 3623 12854
mp 12766 12779 12855
mp 12764 3623 12856
intro 12857
gen 12858
mp 12761 12763 12859
intro 12860
dne 12861
mp 1185 12758 12862
intro 12863
mp 272 3623 12864
intro 12865
gen 12866
mp 2836 3623 12867
intro 12868
dne 12869
intro 12870
intro 12871
gen 12872
gen 12873
gen 12874
mp 2847 12757 12875
intro 12876
* 1308 1
= 12878 161
imp 12879 89
all 12880
imp 12881 89
spec 12880 1 3623
= 12784 1
* 127 70
* 142 163
= 12886 1227
refl 12885
law 12888
subst 12887 70 5 3623 12889
* 1 2291
= 1 12886
= 12886 1
* 127 4941
* 142 3345
= 12895 1
* 1 378
* 5 1308
= 12898 59
spec 12812 17 12813
refl 12897
law 12901
subst 12899 378 2291 12900 12902
* 1461 17
* 12522 1
* 5 1227
= 12905 12906
spec 86 1 3623
spec 85 127 12908
spec 12907 17 12909
* 268 17
* 1225 127
= 12912 1461
spec 12812 1 12813
refl 12911
law 12915
subst 12913 268 1461 12914 12916
= 1 12912
* 142 59
= 12677 12919
spec 12824 1 12825
spec 12920 17 12921
subst 12918 12911 12894 12922 12916
subst 12896 12911 12904 12917 12923
subst 12896 12904 12897 12910 12924
subst 12896 12897 12891 12903 12925
subst 12887 70 4941 12418 12889
subst 12893 12894 12891 12926 12927
subst 12892 12885 12891 12928 12889
* 2291 1
= 12793 1
* 17 1461
= 12796 1
* 4941 127
* 3345 1
* 5 268
= 12935 12936
spec 85 17 12908
spec 12937 127 12938
* 70 127
= 12810 5205
refl 12940
law 12942
subst 12941 70 4941 12418 12943
= 1 12810
all 12920
spec 86 17 3623
spec 12946 1 12947
spec 12805 127 12948
subst 12945 12940 12932 12949 12943
subst 12933 12940 12934 12944 12950
subst 12933 12934 12891 12939 12951
* 17 268
= 12831 268
refl 12953
law 12955
subst 12954 268 1461 12914 12956
* 1600 1
* 127 1227
= 12958 12959
spec 12946 127 12947
spec 12960 1 12961
subst 12931 12953 12932 12957 12962
subst 12931 12932 12891 12952 12963
= 12784 64
refl 2833
law 12966
subst 12965 378 2291 12900 12967
subst 12884 12930 12891 12964 12968
subst 12884 12891 12885 12929 12969
subst 12884 12885 163 12890 12970
mp 2834 12883 12971
intro 12972
mp 12882 3623 12973
intro 12974
gen 12975
mp 1187 3623 12976
intro 12977
dne 12978
intro 12979
gen 12980
gen 12981
gen 12982
mp 2841 12877 12983
intro 12984
= 25 17
imp 12986 89
all 12987
imp 12988 89
imp 398 2751
all 12990
imp 12991 89
imp 298 12992
imp 12993 89
imp 12994 89
imp 527 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 7540 13000
imp 1841 2826
all 13002
spec 2829 5 3623
spec 13003 5 13004
spec 13001 1 13005
spec 107 5 3623
mp 12989 13006 13007
gen 13008
gen 13009
mp 2832 12985 13010
intro 13011
= 25 313
imp 13013 89
all 13014
imp 13015 89
imp 13016 2826
all 13017
all 13018
imp 2829 13019
all 13020
= 25 0
imp 13022 89
all 13023
imp 13024 89
imp 13025 2826
all 13026
all 13027
ind 2829
imp 446 2741
all 13030
imp 13031 89
imp 92 13032
imp 13033 89
imp 13034 89
imp 298 13035
imp 13036 89
spec 2824 1 3623
= 70 17
imp 13039 89
all 13040
imp 13041 89
imp 446 446
imp 298 13043
all 13044
imp 13045 89
imp 13042 13046
imp 13047 89
imp 13048 89
imp 1188 13049
imp 13050 89
spec 1156 5 3623
mp 13025 13052 3623
subst 1125 5 0 13053 5249
spec 2749 1 3623
subst 13051 0 5 13054 13055
mp 13037 13038 13056
intro 13057
intro 13058
gen 13059
gen 13060
mp 13028 13029 13061
imp 1104 1698
= 1107 17
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 453 13068
imp 13069 89
imp 523 13070
imp 13071 89
imp 13063 13072
imp 13073 89
imp 13074 89
all 13075
spec 1141 5 8221
imp 2817 89
all 13078
imp 13079 89
imp 2789 89
all 13081
imp 11815 2826
imp 3638 2826
all 13084
spec 13085 1 3623
spec 13083 17 13086
spec 282 1 3623
spec 281 127 13088
= 128 591
imp 13090 89
all 13091
imp 13092 89
spec 7388 313 7394
mp 13071 3623 3623
intro 13095
intro 13096
mp 13073 3623 13097
intro 13098
dne 13099
mp 523 13100 5714
mp 453 3623 3623
intro 13102
intro 13103
mp 13069 13101 13104
intro 13105
dne 13106
mp 453 13094 13107
mp 13093 13108 3623
mp 1890 13089 13109
mp 393 13087 13110
imp 1682 2773
all 13112
imp 13113 89
imp 527 13114
imp 13115 89
imp 13116 89
imp 398 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
spec 13120 1 3623
imp 4007 1859
+ 1194 127
= 13125 142
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 1307 13130
imp 13131 89
imp 3471 13132
imp 13133 89
imp 13124 13134
imp 13135 89
imp 1682 298
imp 527 13137
all 13138
imp 13139 89
imp 398 13140
imp 13141 89
imp 13142 89
imp 446 13143
imp 13144 89
imp 13145 13119
imp 13136 13146
imp 4787 1752
+ 2171 17
= 13149 394
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 713 13154
imp 13155 89
imp 3748 13156
imp 13157 89
imp 13148 13158
imp 13159 89
imp 8030 298
imp 446 13161
all 13162
imp 13163 89
imp 1682 13164
imp 13165 89
imp 13166 89
imp 298 13167
imp 13168 89
imp 8030 13137
all 13170
imp 13171 89
imp 398 13172
imp 13173 89
imp 13174 89
imp 1682 13175
imp 13176 89
imp 13169 13177
imp 13160 13178
all 13179
imp 874 298
imp 446 13181
all 13182
imp 13183 89
imp 8030 13184
imp 13185 89
imp 13186 89
imp 298 13187
imp 13188 89
imp 874 2760
all 13190
imp 13191 89
imp 446 13192
imp 13193 89
imp 13194 89
imp 8030 13195
imp 13196 89
imp 13189 13197
imp 8378 13198
all 13199
all 13200
spec 2822 127 3623
spec 13201 17 13202
spec 13180 5 13203
spec 13147 1 13204
mp 2809 13205 3623
mp 2789 13206 3623
mp 2817 13123 13207
intro 13208
mp 13122 3623 13209
intro 13210
gen 13211
mp 13082 13111 13212
intro 13213
dne 13214
mp 13080 3623 13215
intro 13216
gen 13217
mp 13076 13077 13218
intro 13219
dne 13220
mp 2826 3623 13221
intro 13222
subst 13051 0 5 11051 13055
mp 13037 13038 13224
intro 13225
mp 2826 3623 13226
intro 13227
mp 1719 13223 13228
intro 13229
dne 13230
intro 13231
gen 13232
gen 13233
intro 13234
gen 13235
mp 13021 13062 13236
mp 2830 13012 13237
intro 13238
imp 398 13137
all 13240
imp 13241 89
imp 398 13242
imp 13243 89
imp 13244 89
imp 527 13245
imp 13246 89
imp 13247 13119
imp 1682 2751
all 13249
imp 13250 89
imp 298 13251
imp 13252 89
imp 13253 89
imp 398 13254
imp 13255 89
imp 446 13137
all 13257
imp 13258 89
imp 398 13259
imp 13260 89
imp 13261 89
imp 298 13262
imp 13263 89
imp 13256 13264
all 13265
spec 2771 17 3623
spec 13266 127 13267
spec 13248 1 13268
= 1203 7359
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
+ 142 2169
+ 394 2171
= 13277 13278
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13145 13247
imp 13285 13286
+ 394 1648
= 13288 8573
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 398 13161
all 13296
imp 13297 89
imp 1682 13298
imp 13299 89
imp 13300 89
imp 527 13301
imp 13302 89
imp 13303 13169
imp 13295 13304
all 13305
= 8283 8581
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 527 13181
all 13314
imp 13315 89
imp 8030 13316
imp 13317 89
imp 13318 89
imp 446 13319
imp 13320 89
imp 13321 13189
imp 13313 13322
all 13323
all 13324
spec 2794 127 3623
spec 13325 5 13326
spec 13306 17 13327
spec 13287 1 13328
imp 4007 1105
+ 1194 5
= 13331 142
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 1317 13336
imp 13337 89
imp 3471 13338
imp 13339 89
imp 13330 13340
imp 13341 89
= 2170 13278
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13342 13349
spec 8423 127 8424
spec 13350 5 13351
mp 2809 13352 3623
mp 13276 13329 13353
mp 2789 13354 3623
mp 2781 13269 13355
intro 13356
intro 13357
gen 13358
gen 13359
gen 13360
gen 13361
mp 2823 13239 13362
intro 13363
+ 127 69
+ 0 70
= 13365 13366
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
spec 1190 1 3623
spec 1189 5 13374
+ 142 69
= 13376 13366
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
= 13365 2726
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
+ 142 163
= 13391 8636
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
+ 394 163
= 13399 2279
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
= 13391 2279
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 13406 13413
imp 13398 13414
+ 394 1225
= 13416 1237
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
= 13416 1228
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 1235 13430
imp 13423 13431
all 13432
spec 1223 1 3623
spec 1222 5 13434
spec 13433 17 13435
spec 13415 0 13436
+ 127 70
= 13376 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 13406 8643
spec 1247 1 3623
spec 1246 17 13447
spec 13446 5 13448
= 70 394
imp 13450 89
all 13451
imp 13452 89
imp 7645 13406
imp 13453 13454
= 268 542
imp 13456 89
all 13457
imp 13458 89
imp 8539 1235
imp 13459 13460
all 13461
spec 1257 1 3623
spec 1256 127 13463
spec 13462 17 13464
spec 13455 5 13465
mp 2778 3623 3623
intro 13467
intro 13468
mp 2780 3623 13469
intro 13470
dne 13471
mp 527 3623 3623
intro 13473
intro 13474
mp 2777 13472 13475
intro 13476
dne 13477
mp 527 13466 13478
mp 1202 13479 3623
mp 13445 13449 13480
mp 13390 13437 13481
spec 1260 1 3623
spec 1259 17 13483
mp 446 3623 3623
intro 13485
intro 13486
mp 2780 3623 13487
intro 13488
dne 13489
mp 446 13484 13490
mp 13383 13482 13491
mp 13373 13375 13492
mp 298 3623 13493
mp 527 3623 13478
imp 1682 446
imp 398 13496
all 13497
imp 13498 89
imp 13453 13499
imp 13500 89
imp 13501 89
imp 12430 13502
mp 13501 3623 3623
intro 13504
intro 13505
mp 13503 3623 13506
intro 13507
dne 13508
mp 13498 3623 3623
intro 13510
intro 13511
mp 13500 13509 13512
intro 13513
dne 13514
spec 13497 1 13515
= 2725 13366
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
spec 1189 127 13374
+ 542 163
= 13525 8636
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
= 13525 2279
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 13406 13539
imp 13532 13540
+ 549 1225
= 13542 1237
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
= 13542 1228
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 1235 13556
imp 13549 13557
all 13558
spec 1222 127 13434
spec 13559 17 13560
spec 13541 0 13561
= 13376 12233
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
spec 13446 127 13448
= 70 542
imp 13571 89
all 13572
imp 13573 89
= 13288 8532
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13581 13406
imp 13574 13582
= 268 549
imp 13584 89
all 13585
imp 13586 89
imp 3095 1235
imp 13587 13588
all 13589
spec 1256 142 13463
spec 13590 17 13591
spec 13583 127 13592
mp 398 13593 3623
+ 542 1648
= 13595 8532
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
+ 542 1650
= 1649 13603
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13602 13610
all 8589
spec 1247 142 3623
spec 13612 127 13613
spec 13611 17 13614
mp 2313 13615 3623
mp 13285 13594 13616
mp 13569 13570 13617
mp 2733 13562 13618
mp 446 13484 3623
mp 13383 13619 13620
mp 13523 13524 13621
mp 527 13516 13622
mp 398 13623 3623
intro 13624
intro 13625
gen 13626
mp 2783 13495 13627
intro 13628
mp 2786 13494 13629
intro 13630
intro 13631
intro 13632
gen 13633
gen 13634
gen 13635
gen 13636
mp 2795 13364 13637
intro 13638
mp 2756 3623 3623
intro 13640
intro 13641
mp 2758 3623 13642
intro 13643
dne 13644
mp 298 3623 3623
intro 13646
intro 13647
mp 2755 13645 13648
intro 13649
dne 13650
mp 298 3623 13651
mp 2758 3623 13487
intro 13653
dne 13654
mp 446 3623 13655
imp 527 446
imp 398 13657
all 13658
imp 13659 89
imp 7016 13660
imp 13661 89
imp 13662 89
imp 12430 13663
mp 13662 3623 3623
intro 13665
intro 13666
mp 13664 3623 13667
intro 13668
dne 13669
mp 13659 3623 3623
intro 13671
intro 13672
mp 13661 13670 13673
intro 13674
dne 13675
spec 13658 1 13676
mp 527 13677 3623
mp 446 13678 3623
intro 13679
intro 13680
gen 13681
mp 2762 13656 13682
intro 13683
mp 2765 13652 13684
intro 13685
intro 13686
gen 13687
gen 13688
gen 13689
mp 2772 13639 13690
intro 13691
mp 102 3623 12741
spec 92 1 3623
mp 92 3623 13694
intro 4598
gen 13696
mp 2743 13695 13697
intro 13698
mp 2746 13693 13699
intro 13700
gen 13701
mp 2750 13692 13702
intro 13703
imp 147 89
imp 6829 89
imp 13706 6832
spec 221 127 3623
spec 13707 17 13708
mp 13705 13709 3623
= 13399 8414
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 13717 1188
imp 1188 13717
imp 13719 89
imp 13718 13720
+ 542 1225
+ 549 1227
= 13722 13723
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 1165
imp 1165 13730
imp 13732 89
imp 13731 13733
imp 13734 89
imp 8689 13735
+ 549 1192
= 13737 1195
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
imp 13744 2699
imp 2699 13744
imp 13746 89
imp 13745 13747
imp 13748 89
imp 6826 13749
all 13750
= 13277 7368
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 13758 6596
imp 6596 13758
imp 13760 89
imp 13759 13761
imp 13762 89
imp 120 13763
all 13764
all 13765
spec 2708 5 3623
spec 13766 127 13767
spec 13751 142 13768
spec 13736 1 13769
mp 1834 13770 3623
mp 13719 3623 3623
intro 13772
intro 13773
mp 13721 13771 13774
intro 13775
dne 13776
= 1650 1225
imp 13778 89
all 13779
imp 13780 89
imp 13781 1165
spec 13782 1 3623
+ 12564 1648
+ 5280 1650
= 13784 13785
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 13792 2722
imp 2722 13792
imp 13794 89
imp 13793 13795
+ 2291 70
= 13797 2289
+ 1600 1
= 13799 1050
+ 12626 860
+ 12589 862
= 13801 13802
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 8500
imp 8500 13809
imp 13811 89
imp 13810 13812
imp 13813 89
imp 13800 13814
+ 12564 1
= 13816 5
* 542 549
+ 13818 2974
= 13819 8590
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
= 862 5
imp 13827 89
all 13828
imp 13829 89
imp 13826 13830
imp 13830 13826
imp 13832 89
imp 13831 13833
imp 13834 89
imp 13817 13835
all 13836
= 11376 8353
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
= 2976 5
imp 13845 89
all 13846
imp 13847 89
imp 13844 13848
imp 13848 13844
imp 13850 89
imp 13849 13851
imp 13852 89
imp 120 13853
all 13854
all 13855
spec 2708 394 3623
spec 13856 2291 13857
spec 13837 2289 13858
spec 13815 70 13859
+ 1600 163
= 13861 1
* 17 128
* 127 7545
= 13864 268
refl 13863
law 13866
subst 13865 128 142 3623 13867
+ 4941 2291
= 1 13864
= 13864 1
* 17 5115
* 127 7295
= 13873 1
+ 70 2291
+ 163 1600
+ 1 1600
= 13876 13877
refl 13875
law 13879
subst 13878 70 4941 12418 13880
* 142 8
+ 1225 1227
= 13882 13883
all 13884
spec 74 17 3623
spec 13885 1 13886
spec 4974 127 13887
subst 13874 13875 13869 13881 13888
+ 1 142
= 143 13890
spec 15 127 3623
spec 13891 1 13892
subst 13865 128 5115 13893 13867
subst 13871 13872 13869 13889 13894
subst 13870 13863 13869 13895 13867
+ 2291 4941
= 13799 13877
spec 15 2291 3623
spec 13898 4941 13899
= 13861 13799
refl 13797
law 13902
subst 13901 70 4941 12418 13903
subst 13862 13897 13869 13900 13904
subst 13862 13869 13863 13896 13905
subst 13862 13863 2289 13868 13906
mp 13798 13860 13907
mp 13793 3623 3623
intro 13909
intro 13910
mp 13796 13908 13911
intro 13912
dne 13913
+ 5280 1648
+ 12564 1650
= 13915 13916
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
+ 12589 860
= 13924 3088
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
= 861 13802
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13931 13938
spec 8599 2289 8600
spec 13939 2291 13940
mp 13923 13941 3623
mp 13792 13914 13942
mp 2722 13783 13943
mp 1188 13777 13944
mp 13717 3623 13945
intro 13946
gen 13947
mp 1836 13710 13948
intro 13949
dne 13950
mp 13569 13570 13951
mp 2733 3623 13952
intro 13953
imp 13532 1188
imp 1188 13532
imp 13956 89
imp 13955 13957
= 3475 142
+ 542 1227
= 13542 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 1165
imp 1165 13967
imp 13969 89
imp 13968 13970
imp 13971 89
imp 13959 13972
+ 720 1192
= 13974 1195
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 2699
imp 2699 13981
imp 13983 89
imp 13982 13984
imp 13985 89
imp 11323 13986
all 13987
spec 13766 142 13767
spec 13988 127 13989
spec 13973 1 13990
mp 144 13991 3623
mp 13956 3623 3623
intro 13993
intro 13994
mp 13958 13992 13995
intro 13996
dne 13997
imp 13923 2722
imp 2722 13923
imp 14000 89
imp 13999 14001
+ 2289 70
= 14003 2291
+ 1050 1
= 14005 1600
+ 12626 862
= 13924 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 14014 8500
imp 8500 14014
imp 14016 89
imp 14015 14017
imp 14018 89
imp 14006 14019
+ 5280 1
= 14021 5
* 542 720
+ 14023 2974
= 14024 8590
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 13830
imp 13830 14031
imp 14033 89
imp 14032 14034
imp 14035 89
imp 14022 14036
all 14037
spec 13856 2289 13857
spec 14038 2291 14039
spec 14020 70 14040
+ 1050 163
= 14042 1
* 17 143
* 127 505
= 14045 268
refl 14044
law 14047
subst 14046 143 127 3623 14048
+ 4941 2289
= 1 14045
= 14045 1
* 17 13890
* 127 7302
= 14054 1
+ 70 2289
+ 163 1050
+ 1 1050
= 14057 14058
refl 14056
law 14060
subst 14059 70 4941 12418 14061
spec 4974 142 13887
subst 14055 14056 14050 14062 14063
spec 11093 1 11094
subst 14046 143 13890 14065 14048
subst 14052 14053 14050 14064 14066
subst 14051 14044 14050 14067 14048
+ 2289 4941
= 14005 14058
spec 15 2289 3623
spec 14070 4941 14071
= 14042 14005
refl 14003
law 14074
subst 14073 70 4941 12418 14075
subst 14043 14069 14050 14072 14076
subst 14043 14050 14044 14068 14077
subst 14043 14044 2291 14049 14078
mp 14004 14041 14079
mp 13999 3623 3623
intro 14081
intro 14082
mp 14002 14080 14083
intro 14084
dne 14085
mp 13923 14086 3623
mp 2722 13783 14087
mp 1188 13998 14088
mp 13532 3623 14089
intro 14090
gen 14091
mp 146 3623 14092
intro 14093
dne 14094
mp 2733 3623 14095
intro 14096
mp 13705 13954 14097
intro 14098
dne 14099
intro 14100
intro 14101
gen 14102
gen 14103
gen 14104
gen 14105
gen 14106
mp 2740 13704 14107
intro 14108
intro 7651
mp 2700 3623 14110
mp 7595 3623 3623
intro 14112
intro 14113
mp 7597 7632 14114
intro 14115
dne 14116
mp 2699 14117 3623
subst 7645 25 5 3623 14118
intro 14119
mp 2701 14111 14120
intro 14121
intro 14122
gen 14123
gen 14124
gen 14125
gen 14126
mp 2709 14109 14127
intro 14128
+ 0 1227
= 1236 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
+ 0 1194
= 2154 14138
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 2699
spec 1190 17 3623
spec 14146 1 14147
+ 2679 1225
+ 5124 1227
= 14149 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
+ 2660 1192
+ 5122 1194
= 14158 14159
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
= 1203 14138
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 14166 14173
+ 2658 2169
+ 2660 2171
= 14175 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14183 13758
all 14184
+ 2658 1648
+ 2660 1650
= 14186 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
+ 142 1648
= 14195 8573
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 14194 14202
all 14203
all 14204
spec 2672 17 3623
spec 14205 1 14206
spec 14185 0 14207
spec 14174 5 14208
+ 142 127
+ 14210 1192
= 14211 1204
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
= 1 5122
add0 5
law 14220
refl 4624
law 14222
subst 14219 4624 5 14221 14223
refl 8
law 14225
spec 7367 8 7379
mp 2687 14227 3623
subst 7366 8 8 14226 14228
subst 14218 5 4624 14224 14229
mp 14157 14209 14230
mp 14137 14148 14231
intro 14232
mp 2688 3623 14233
= 14149 1237
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
+ 14210 1194
= 2154 14242
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14218 14249
spec 7377 8 7378
spec 14250 5 14251
+ 142 0
+ 14253 1194
= 2154 14254
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14173 14166
imp 13758 14183
all 14263
imp 14202 14194
all 14265
all 14266
spec 2677 17 3623
spec 14267 1 14268
spec 14264 0 14269
spec 14262 5 14270
imp 2699 14145
spec 1260 17 3623
spec 14272 1 14273
mp 1165 14274 3623
mp 14137 14271 14275
subst 14261 8 8 14226 14276
subst 14218 4624 5 14221 14277
mp 14241 14252 14278
intro 14279
mp 2689 14234 14280
intro 14281
gen 14282
gen 14283
gen 14284
mp 2695 14129 14285
intro 14286
+ 127 394
+ 14288 2169
+ 7491 2171
= 14289 14290
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
+ 142 542
+ 14298 1648
+ 7505 1650
= 14299 14300
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
+ 14288 12637
= 14308 14290
imp 14309 89
all 14310
imp 14311 89
spec 14305 5 3623
spec 14310 1 3623
= 14308 1
+ 17 1193
+ 394 12637
+ 127 14317
= 14318 1
+ 17 1195
+ 127 13277
= 14321 1
+ 5228 2660
+ 7491 2169
= 1 14324
= 14324 1
+ 2660 5228
+ 7491 1361
= 14328 1
+ 5228 127
+ 17 14330
+ 1361 1
+ 127 14332
+ 1361 128
= 14333 14334
+ 142 8
+ 5 143
= 14336 14337
all 14338
spec 34 17 3623
spec 14339 5228 14340
spec 14335 127 14341
+ 127 5228
+ 17 14343
+ 142 1361
+ 127 14345
= 14346 128
spec 13891 5228 13892
refl 14344
law 14349
subst 14347 14343 14330 14348 14350
+ 127 143
= 7492 14352
+ 7545 1
= 14354 14336
all 14355
spec 23 17 3623
spec 14356 127 14357
spec 14353 5228 14358
subst 14329 14344 14331 14351 14359
subst 14329 14331 14323 14342 14360
= 14324 7492
= 2171 6659
spec 66 394 3623
spec 14363 1 14364
refl 2661
law 14366
subst 14362 1194 5228 14365 14367
subst 14326 14327 14323 14361 14368
subst 14325 2661 14323 14369 14367
= 14321 128
= 13277 1
= 13277 143
refl 1195
law 14374
subst 14373 1194 5228 14365 14375
subst 14372 14343 14330 14348 14376
refl 14320
law 14378
subst 14371 1195 14330 14377 14379
subst 14322 14331 14323 14342 14380
subst 14322 14323 2661 14370 14381
= 14318 128
refl 14316
law 14384
subst 14383 1193 1195 3623 14385
subst 14319 14320 2661 14382 14386
+ 979 2658
= 1 14318
+ 979 142
+ 17 14390
* 17 542
+ 14392 1
+ 127 14393
+ 14392 128
= 14394 14395
spec 14339 979 14340
spec 14396 142 14397
= 14317 1
+ 142 979
spec 11093 979 11094
= 14317 3475
spec 14363 5 14364
refl 1193
law 14404
subst 14402 1192 979 14403 14405
subst 14399 14400 14390 14401 14406
subst 14383 1193 14390 14407 14385
subst 14319 14391 14388 14398 14408
subst 14389 14316 14388 14409 14385
+ 2658 979
+ 14288 14392
= 14412 1
+ 17 14400
+ 394 14392
+ 127 14415
= 14416 128
refl 14414
law 14418
subst 14417 14400 14390 14401 14419
+ 14288 1
+ 127 3475
= 14421 14422
spec 14356 142 14357
spec 14423 979 14424
subst 14413 14414 14391 14420 14425
subst 14413 14391 14388 14398 14426
= 14308 14421
refl 2659
law 14429
subst 14428 1192 979 14403 14430
subst 14315 14411 14388 14427 14431
subst 14315 14388 14316 14410 14432
subst 14315 14316 2661 14387 14433
mp 2662 14314 14434
intro 14435
mp 14312 14313 14436
intro 14437
mp 14307 3623 14438
intro 14439
gen 14440
mp 1198 3623 14441
intro 14442
dne 14443
mp 14297 3623 14444
intro 14445
gen 14446
mp 1201 3623 14447
intro 14448
dne 14449
intro 14450
gen 14451
gen 14452
gen 14453
gen 14454
mp 2678 14287 14455
intro 14456
+ 394 1650
= 13595 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
= 14317 2306
imp 14466 89
all 14467
imp 14468 89
spec 14463 5 3623
spec 14467 1 3623
= 14316 14320
+ 1 14317
+ 1 13277
= 14473 14474
= 14317 13277
imp 14475 14476
+ 542 11627
+ 1 14478
= 14479 13
= 14478 5
imp 14480 14481
all 14482
spec 46 1193 3623
spec 14483 1195 14484
spec 14477 17 14485
= 1 14321
subst 14487 14320 14323 14381 14379
subst 14326 14323 14320 14488 14369
subst 14315 2661 14320 14489 3623
= 1 14308
subst 14491 2659 14388 14432 14430
subst 14319 14388 2659 14492 14409
subst 14319 2659 14320 14490 14493
mp 14472 14486 14494
mp 1196 14471 14495
intro 14496
mp 14469 14470 14497
intro 14498
mp 14465 3623 14499
intro 14500
gen 14501
mp 2664 3623 14502
intro 14503
dne 14504
mp 2313 3623 14505
intro 14506
gen 14507
mp 2667 3623 14508
intro 14509
dne 14510
intro 14511
gen 14512
gen 14513
gen 14514
gen 14515
mp 2673 14457 14516
intro 14517
imp 2642 89
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 409 14523
imp 259 14524
all 14525
imp 14526 89
imp 2190 14527
imp 14528 89
imp 14529 89
imp 219 14530
imp 14531 89
imp 14532 89
imp 259 14533
imp 14534 89
imp 14535 89
all 14536
imp 8737 2985
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 409 14543
imp 259 14544
all 14545
imp 14546 89
imp 14522 14547
imp 14548 89
imp 14549 89
imp 219 14550
imp 14551 89
imp 14552 89
imp 259 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 2190 14558
imp 259 14559
imp 1041 2641
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 1678 2985
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 1532 8718
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 409 14576
imp 259 14577
all 14578
imp 14579 89
imp 14570 14580
imp 14581 89
imp 14582 89
imp 219 14583
imp 14584 89
imp 14585 89
imp 259 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 14565 14591
imp 259 14592
all 14593
spec 2210 127 3623
spec 14594 17 14595
spec 14560 1 14596
mp 259 14597 3623
mp 2185 14598 3623
imp 859 2641
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 453 14543
imp 259 14605
all 14606
imp 14522 1188
imp 14607 14608
imp 14604 14609
imp 255 14610
imp 5412 2985
imp 14612 89
imp 14613 89
all 14614
imp 14615 89
imp 11105 89
all 14617
imp 14618 89
imp 14619 89
imp 453 14620
imp 259 14621
all 14622
imp 14542 1188
imp 14623 14624
imp 14616 14625
imp 255 14626
all 14627
imp 1460 8718
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 1532 3048
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 453 14639
imp 259 14640
all 14641
imp 1678 8718
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 1188
imp 14642 14648
imp 14633 14649
imp 255 14650
all 14651
all 14652
spec 2401 142 3623
spec 14653 127 14654
spec 14628 1 14655
spec 14611 17 14656
mp 259 14657 3623
mp 2190 14658 3623
mp 14526 14659 3623
mp 1664 14660 3623
spec 2590 1 3623
imp 7321 1325
spec 204 5 3623
spec 14663 127 14664
imp 7331 7321
imp 2022 14666
spec 7334 183 7335
spec 14667 127 14668
spec 11086 17 11087
mp 405 14670 3623
mp 616 14669 14671
mp 2086 14672 3623
mp 2090 14665 14673
= 1 69
subst 13039 51 1 7044 4959
refl 59
law 14677
subst 14675 59 5 14676 14678
subst 1324 59 127 3623 14679
mp 1844 14674 14680
intro 14681
mp 1697 14662 14682
= 12936 394
* 753 542
= 184 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 916
all 14690
all 14691
* 11966 5
s 14693
= 695 14694
imp 14695 89
all 14696
imp 14697 89
* 1 14694
+ 14699 127
= 17 14700
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 14698 14705
imp 14706 89
imp 14707 89
imp 14692 14708
imp 14709 89
imp 14710 89
imp 804 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
imp 14719 8718
imp 14720 89
imp 14721 89
all 14722
* 809 542
= 184 14724
imp 14725 89
all 14726
imp 14727 89
imp 14728 3022
all 14729
all 14730
* 720 142
s 14732
* 14733 5
s 14734
= 695 14735
imp 14736 89
all 14737
imp 14738 89
* 1 14735
+ 14740 127
= 17 14741
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 14739 14746
imp 14747 89
imp 14748 89
imp 14731 14749
imp 14750 89
imp 14751 89
imp 804 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 3048
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 11191 4737
imp 14766 89
imp 14767 89
imp 804 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 8718
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
imp 3049 89
imp 14782 89
all 14783
imp 14784 89
imp 2349 9008
all 14786
all 14787
imp 14788 2370
imp 14789 89
imp 14790 89
imp 804 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 8790
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
all 14804
imp 14785 14805
imp 1041 8790
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 2381 10855
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
all 14816
imp 14811 14817
all 14818
spec 2390 549 3623
spec 14819 542 14820
spec 14806 127 14821
mp 14781 14822 3623
spec 14765 1 14823
= 1225 0
imp 1104 14825
* 127 6105
+ 14827 1
= 14828 549
imp 14829 89
imp 1276 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 523 14835
imp 14836 89
imp 14826 14837
imp 14838 89
imp 6855 89
= 1227 720
imp 14841 89
all 14842
imp 14843 89
= 6105 0
imp 2796 14845
* 142 11586
+ 14847 1
= 14848 720
imp 14849 89
imp 1317 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 389 14855
imp 14856 89
imp 14846 14857
imp 14858 89
* 809 549
= 184 14860
imp 14861 89
all 14862
imp 14863 89
imp 14864 3022
all 14865
all 14866
* 720 394
s 14868
* 14869 5
s 14870
= 695 14871
imp 14872 89
all 14873
imp 14874 89
* 1 14871
+ 14876 127
= 17 14877
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 14875 14882
imp 14883 89
imp 14884 89
imp 14867 14885
imp 14886 89
imp 14887 89
imp 804 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14896 3048
imp 14859 14897
imp 14844 14898
imp 14840 14899
= 1194 753
imp 14901 89
all 14902
imp 14903 89
imp 4007 1124
+ 6105 1
= 14906 753
imp 14907 89
imp 2033 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 3471 14913
imp 14914 89
imp 14905 14915
imp 14916 89
imp 14917 10951
imp 14904 14918
imp 8858 14919
all 14920
spec 10861 17 3623
spec 14921 1225 14922
spec 14900 1 14923
mp 2603 14924 3623
* 17 1225
= 14926 542
spec 13585 1225 3623
mp 14927 14928 3623
intro 14929
mp 13587 14925 14930
+ 14926 0
= 14932 542
imp 14933 89
imp 523 14934
imp 14935 89
imp 14832 14859
= 1318 720
imp 14938 89
imp 1317 14939
imp 14940 89
imp 14941 14917
all 14942
= 1090 753
imp 14944 89
imp 453 14945
imp 14946 89
imp 14947 10832
all 14948
all 14949
spec 1292 542 3623
spec 14950 17 14951
spec 14943 1225 14952
spec 14937 0 14953
spec 2592 17 3623
mp 2603 14955 3623
mp 523 3623 14956
+ 14827 0
= 14958 1
* 5 2289
= 1 14827
= 14827 1
* 17 12522
* 127 2861
= 14964 1
* 7001 142
= 12930 12953
spec 12806 17 12807
spec 14967 142 14968
* 69 142
* 378 394
= 14971 5228
refl 14970
law 14973
subst 14972 69 7001 7004 14974
= 1 14971
= 2833 12885
spec 12946 5 12947
spec 14977 142 14978
subst 14976 14970 14963 14979 14974
subst 14965 14970 14966 14975 14980
subst 14965 14966 14960 14969 14981
= 14827 268
refl 14926
law 14984
subst 14983 1225 12522 12834 14985
subst 14962 14963 14960 14982 14986
subst 14961 14926 14960 14987 14985
+ 14960 0
add0 14960
law 14990
= 14958 4417
refl 14932
law 14993
subst 14992 14926 14960 14987 14994
subst 14959 14989 14960 14991 14995
subst 14959 14960 14926 14988 14996
subst 14959 14926 542 3623 14997
mp 14933 14957 14998
intro 14999
mp 14936 14954 15000
mp 14839 14931 15001
mp 14719 15002 3623
mp 8717 15003 3623
intro 15004
mp 8717 3623 3623
intro 15006
intro 15007
mp 14720 3623 15008
intro 15009
dne 15010
mp 8717 15005 15011
intro 15012
mp 14719 3623 3623
intro 15014
intro 15015
mp 14720 3623 15016
intro 15017
dne 15018
mp 14719 15013 15019
intro 15020
mp 14721 15021 3623
mp 89 3623 15022
intro 15023
gen 15024
mp 14723 14824 15025
intro 15026
dne 15027
intro 15028
= 14926 1
* 142 69
= 15031 1
= 1227 1308
subst 14675 59 17 3623 14678
refl 378
law 15035
subst 15033 17 59 15034 15036
subst 15032 378 394 3623 15037
* 1 3345
= 1 15031
* 127 64
* 142 7001
= 15042 1
* 1 163
* 5 161
= 15045 59
refl 15044
law 15047
subst 15046 163 3345 12814 15048
* 1461 5
spec 12907 5 12909
* 268 5
* 1225 17
= 15053 4941
refl 15052
law 15055
subst 15054 268 1461 12914 15056
= 1 15053
spec 12920 5 12921
subst 15058 15052 15041 15059 15056
subst 15043 15052 15050 15057 15060
subst 15043 15050 15044 15051 15061
subst 15043 15044 15039 15049 15062
= 15031 1227
refl 12804
law 15065
subst 15064 59 64 12321 15066
subst 15032 15041 15039 15063 15067
subst 15040 12804 15039 15068 15066
* 5 1461
= 14963 1
* 64 127
* 7001 1
* 5 70
= 15073 15074
spec 85 5 12908
spec 15075 127 15076
* 59 127
= 14970 5205
refl 15078
law 15080
subst 15079 59 64 12321 15081
= 1 14970
spec 12806 1 12807
spec 84 127 15084
subst 15083 15078 15070 15085 15081
subst 15071 15078 15072 15082 15086
subst 15071 15072 15039 15077 15087
= 14926 70
refl 12936
law 15090
subst 15089 268 1461 12914 15091
subst 15030 15070 15039 15088 15092
subst 15030 15039 12804 15069 15093
subst 15030 12804 394 15038 15094
mp 14684 15029 15095
mp 89 3623 15096
intro 15097
gen 15098
mp 297 3623 15099
intro 15100
dne 15101
intro 15102
mp 2585 3623 13648
intro 15104
dne 15105
mp 298 15103 15106
intro 15107
mp 1704 3623 3623
intro 15109
intro 15110
mp 2585 3623 15111
intro 15112
dne 15113
mp 1704 15108 15114
intro 15115
mp 2586 15116 3623
mp 89 3623 15117
intro 15118
gen 15119
mp 2588 14683 15120
intro 15121
dne 15122
mp 89 3623 15123
intro 15124
gen 15125
mp 445 14661 15126
intro 15127
dne 15128
intro 15129
mp 14526 3623 3623
intro 15131
intro 15132
mp 14528 3623 15133
intro 15134
dne 15135
mp 14526 15130 15136
intro 15137
mp 2190 3623 3623
intro 15139
intro 15140
mp 14528 3623 15141
intro 15142
dne 15143
mp 2190 15138 15144
intro 15145
mp 14529 3623 3623
intro 15147
intro 15148
mp 14531 3623 15149
intro 15150
dne 15151
mp 14529 15146 15152
intro 15153
mp 219 3623 3623
intro 15155
intro 15156
mp 14531 3623 15157
intro 15158
dne 15159
mp 219 15154 15160
intro 15161
mp 14532 3623 3623
intro 15163
intro 15164
mp 14534 3623 15165
intro 15166
dne 15167
mp 14532 15162 15168
intro 15169
mp 259 3623 3623
intro 15171
intro 15172
mp 14534 3623 15173
intro 15174
dne 15175
mp 259 15170 15176
intro 15177
mp 14535 15178 3623
mp 89 3623 15179
intro 15180
gen 15181
mp 14537 14599 15182
intro 15183
dne 15184
intro 15185
intro 15186
intro 15187
intro 15188
intro 15189
gen 15190
gen 15191
gen 15192
gen 15193
mp 2657 14518 15194
intro 15195
mp 3558 7694 6696
mp 1696 15197 7042
intro 15198
gen 15199
mp 2593 15196 15200
intro 15201
imp 409 2590
all 15203
all 15204
= 7 6
imp 15206 89
all 15207
imp 15208 89
= 7 183
imp 15210 89
all 15211
imp 15212 89
imp 15213 2590
spec 15204 208 3623
spec 15214 1 15215
spec 107 208 3623
mp 15209 15216 15217
gen 15218
intro 15219
all 15214
imp 15204 15221
all 15222
= 7 0
imp 15224 89
all 15225
imp 15226 89
imp 15227 2590
all 15228
ind 15204
spec 196 1 3623
imp 112 201
imp 978 15232
spec 7392 0 7393
spec 15233 1 15234
mp 15227 15235 3623
spec 112 1 3623
mp 112 15236 15237
mp 195 15231 15238
intro 15239
dne 15240
intro 15241
gen 15242
mp 15229 15230 15243
spec 1734 1 3623
imp 6193 1696
imp 259 15246
spec 225 51 3623
spec 15247 1 15248
spec 5706 1 5707
mp 112 15250 15237
subst 206 0 1 3623 4636
mp 206 3623 15252
intro 15253
mp 4871 15251 15254
mp 259 15249 15255
refl 51
law 15257
subst 879 51 1 3623 15258
mp 879 3623 15259
intro 15260
mp 6193 15256 15261
mp 1696 15245 15262
mp 1705 15263 3623
imp 1704 2555
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 453 2590
spec 15270 1 3623
mp 409 15271 3623
mp 1696 7036 3623
mp 6192 15273 7044
intro 15274
mp 1697 15272 15275
imp 527 89
imp 1704 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
spec 15280 1 3623
imp 1165 1188
imp 7016 15284
spec 2406 1 3623
spec 2405 5 15286
spec 15285 17 15287
mp 298 15288 3623
mp 7016 15289 3623
mp 446 15109 15290
intro 15291
mp 15266 15283 15292
intro 15293
intro 15294
mp 298 15295 15106
intro 15296
mp 1704 15297 15114
intro 15298
mp 2586 15299 3623
mp 15282 3623 15300
intro 15301
gen 15302
mp 2588 15276 15303
intro 15304
dne 15305
intro 15306
mp 409 3623 3623
intro 15308
intro 15309
mp 1725 3623 15310
intro 15311
dne 15312
mp 409 15307 15313
intro 15314
mp 1725 3623 7039
intro 15316
dne 15317
mp 1696 15315 15318
intro 15319
mp 1726 3623 3623
intro 15321
intro 15322
mp 1728 3623 15323
intro 15324
dne 15325
mp 1726 15320 15326
intro 15327
mp 1728 3623 13648
intro 15329
dne 15330
mp 298 15328 15331
intro 15332
mp 1729 15333 3623
mp 15269 3623 15334
intro 15335
gen 15336
mp 1731 15264 15337
intro 15338
dne 15339
mp 2589 3623 15340
intro 15341
imp 92 89
imp 1704 15343
imp 15344 89
spec 2587 1 3623
mp 92 15109 13694
intro 15347
mp 15345 15346 15348
intro 15349
mp 2589 3623 15350
intro 15351
mp 1705 15342 15352
intro 15353
dne 15354
mp 2589 3623 15355
intro 15356
= 3690 5
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 2584 15362
imp 15363 89
spec 2587 788 3623
mp 2584 3623 3623
spec 102 788 3623
subst 15361 0 1 7669 15367
mp 15361 15366 15368
intro 15369
mp 15364 15365 15370
intro 15371
mp 2589 3623 15372
intro 15373
mp 207 15357 15374
intro 15375
dne 15376
intro 15377
intro 15378
imp 1276 2590
spec 15380 1 3623
imp 136 201
imp 770 15382
spec 7392 5 7393
spec 15383 17 15384
mp 409 15385 3623
imp 11085 136
spec 282 5 3623
spec 15387 17 15388
mp 616 15389 3623
mp 405 15386 15390
mp 453 15381 15391
intro 15392
gen 15393
mp 15204 15379 15394
intro 15395
gen 15396
intro 15397
gen 15398
mp 15223 15244 15399
mp 15205 15220 15400
mp 2591 15202 15401
intro 15402
= 8 51
imp 15404 89
all 15405
imp 15406 89
imp 2577 89
imp 15407 15408
imp 1696 15409
all 15410
+ 3248 1
* 788 788
= 15412 15413
imp 15414 89
all 15415
imp 15416 89
= 15412 2424
imp 15418 89
all 15419
imp 15420 89
imp 219 15408
imp 1696 15422
all 15423
imp 15424 2584
imp 15421 15425
imp 2573 15426
spec 2568 788 3623
spec 15427 51 15428
mp 2573 15429 5639
+ 3248 51
= 15431 15413
spec 15415 51 3623
= 15431 1
+ 51 4348
+ 51 15435
= 1 15413
= 15413 1
* 4348 4348
= 15439 1
+ 4348 4348
+ 4348 1
= 15442 7731
spec 7788 51 7789
spec 15443 4348 15444
* 51 4348
+ 15446 15446
= 15447 1
+ 4348 15446
= 15449 15442
= 15446 1
spec 7919 51 7925
subst 15451 5650 4348 5663 15452
refl 15449
law 15454
subst 15450 15446 4348 15453 15455
+ 1 15446
= 15447 15457
refl 15447
law 15459
subst 15458 15446 4348 15453 15460
subst 15448 15449 15441 15456 15461
spec 4399 4348 4405
subst 15440 15447 15441 15462 15463
subst 15440 15441 15436 15445 15464
* 4348 788
= 15466 4380
refl 15466
law 15468
subst 15467 788 4348 4366 15469
= 15413 6789
refl 15413
law 15472
subst 15471 788 4348 4366 15473
subst 15438 15466 15439 15470 15474
subst 15438 15439 15436 15465 15475
subst 15437 15413 15436 15476 15473
+ 15435 51
= 15478 1
+ 4348 51
+ 51 15480
= 15481 246
spec 15443 51 15444
refl 15481
law 15484
subst 15482 15480 15435 15483 15485
+ 15435 1
+ 51 15442
= 15487 15488
spec 7788 4348 7789
spec 15489 51 15490
subst 15479 15481 15436 15486 15491
= 15431 7775
= 3248 1
s 4348
= 1 15480
= 15480 1
s 5629
= 15498 208
refl 15498
law 15500
subst 15499 5629 4348 5631 15501
addS 4348 0
law 15503
subst 15497 15498 15495 15502 15504
refl 15480
law 15506
subst 15496 15480 15495 15505 15507
= 3248 208
refl 3248
law 15510
subst 15509 788 4348 4366 15511
subst 15494 15495 15480 15508 15512
subst 15494 15480 15435 15483 15513
refl 15431
law 15515
subst 15493 3248 15435 15514 15516
subst 15434 15478 15436 15492 15517
subst 15434 15436 15413 15477 15518
mp 15432 15433 15519
intro 15520
mp 15417 15430 15521
= 789 51
imp 15523 89
all 15524
imp 15525 89
spec 196 51 3623
spec 5621 1 5622
spec 5620 51 15528
mp 1696 15529 3623
mp 15407 15530 3623
mp 15526 15527 15531
intro 15532
intro 15533
intro 15534
gen 15535
mp 15411 15522 15536
mp 2584 15403 15537
intro 15538
= 2430 142
imp 15540 89
all 15541
imp 15542 89
= 592 2424
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 15543 15548
imp 15549 89
imp 15550 123
all 15551
imp 15552 2555
imp 1696 15553
all 15554
imp 15555 89
imp 2483 15556
imp 15557 89
imp 2564 15558
imp 15558 2564
imp 15560 89
imp 15559 15561
spec 2553 5 3623
mp 15560 3623 3623
intro 15564
intro 15565
mp 15562 15563 15566
intro 15567
dne 15568
mp 2483 3623 3623
imp 294 15277
imp 1696 15571
spec 15572 1 3623
mp 1696 15573 3623
imp 7321 89
imp 15575 294
spec 2152 5 3623
spec 15576 1 15577
imp 15550 89
all 15579
spec 2471 17 3623
= 592 142
imp 15582 89
all 15583
imp 15584 89
spec 196 127 3623
* 313 313
+ 15587 1
= 15588 142
imp 15589 89
all 15590
imp 15591 89
= 592 15587
imp 15593 89
all 15594
imp 15595 89
* 591 591
= 3484 15597
imp 15598 89
all 15599
imp 15600 89
+ 15597 1
= 15602 5
imp 15603 89
all 15604
imp 15605 89
imp 15606 11756
imp 15601 15607
= 3365 17
imp 15609 89
all 15610
imp 15611 89
imp 123 11044
imp 15612 15613
all 15614
* 183 183
spec 140 313 3623
spec 15615 15616 15617
spec 15608 127 15618
mp 15596 15619 3623
= 15588 369
imp 15621 89
all 15622
imp 15623 89
= 15602 2519
imp 15625 89
all 15626
imp 15627 89
= 2520 5
imp 15629 89
all 15630
imp 15631 89
imp 15632 15606
imp 15628 15633
* 593 593
+ 15635 1
= 15636 17
imp 15637 89
all 15638
imp 15639 89
= 15636 5
imp 15641 89
all 15642
imp 15643 89
imp 123 15644
imp 15640 15645
all 15646
spec 140 15616 3623
spec 15647 5760 15648
spec 15634 127 15649
= 15602 69
imp 15651 89
all 15652
imp 15653 89
imp 7331 15654
imp 7327 15655
= 3484 127
imp 15657 89
all 15658
imp 15659 89
* 593 17
+ 15661 1
= 15662 163
imp 15663 89
all 15664
imp 15665 89
imp 123 15666
imp 15660 15667
all 15668
= 3365 127
imp 15670 89
all 15671
imp 15672 89
* 1042 17
+ 15674 1
= 15675 163
imp 15676 89
all 15677
imp 15678 89
imp 123 15679
imp 15673 15680
all 15681
all 15682
spec 172 183 3623
spec 15683 1 15684
spec 15669 183 15685
spec 15656 1 15686
imp 136 7331
imp 2492 15688
= 3484 17
imp 15690 89
all 15691
imp 15692 89
imp 123 11756
imp 15693 15694
all 15695
spec 140 183 3623
spec 15696 5 15697
spec 15689 1 15698
mp 2069 15699 3623
= 2430 394
imp 15701 89
all 15702
imp 15703 89
= 3484 2424
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 15704 15709
imp 15710 89
imp 15711 136
spec 15712 1 3623
mp 15550 15713 3623
mp 123 15700 15714
mp 7321 15687 15715
mp 7321 15716 15715
mp 15624 15650 15717
mp 15543 3623 3623
intro 15719
intro 15720
mp 15549 3623 15721
intro 15722
dne 15723
mp 15543 15718 15724
mp 15592 15620 15725
mp 15585 15586 15726
mp 89 3623 15727
intro 15728
gen 15729
mp 15580 15581 15730
intro 15731
dne 15732
intro 15733
mp 2150 15578 15734
mp 219 15574 15735
mp 446 15736 3623
intro 15737
intro 15738
intro 15739
gen 15740
mp 15555 15570 15741
intro 15742
mp 15558 15569 15743
intro 15744
intro 15745
intro 15746
gen 15747
gen 15748
mp 2569 15539 15749
intro 15750
mp 1696 3623 7042
imp 2535 89
all 15753
spec 2471 5 3623
imp 7321 1705
imp 2597 15756
imp 1165 15757
spec 2487 5 3623
spec 15758 17 15759
mp 7016 15760 3623
mp 2483 15761 3623
= 695 183
imp 15763 89
all 15764
imp 15765 89
imp 201 7321
imp 15766 15767
spec 7334 208 7335
spec 15768 17 15769
spec 11086 1 11087
imp 15550 136
spec 15772 1 3623
mp 2535 15773 3623
mp 123 15771 15774
mp 188 15770 15775
imp 15550 1276
spec 2517 17 3623
mp 2597 3623 3623
intro 15779
intro 15780
mp 2602 3623 15781
intro 15782
dne 15783
mp 2597 15778 15784
spec 15777 1 15785
mp 2535 15786 3623
mp 453 15776 15787
mp 770 15762 15788
mp 2603 15789 3623
mp 89 3623 15790
intro 15791
gen 15792
mp 15754 15755 15793
intro 15794
dne 15795
intro 15796
intro 15797
intro 15798
gen 15799
mp 2545 15752 15800
intro 15801
intro 15802
mp 2549 3623 15803
mp 1696 15245 3623
mp 1705 15805 3623
imp 15711 123
all 15807
imp 15808 15277
imp 1696 15809
spec 15810 1 3623
spec 1722 1 3623
spec 1721 17 15812
= 64 17
spec 444 5 3623
= 7001 1
subst 14675 59 64 12321 14678
subst 15816 59 17 3623 15817
mp 15814 15815 15818
intro 15819
mp 446 15813 15820
spec 5600 17 5605
mp 3558 15822 6696
mp 2597 15823 3623
mp 523 4874 15824
mp 4869 15825 4897
intro 15826
mp 2842 15821 15827
mp 206 15828 15252
intro 15829
mp 4871 15251 15830
mp 259 15249 15831
spec 14663 17 14664
mp 770 15833 3623
subst 1324 59 17 3623 14679
mp 1842 15834 15835
intro 15836
mp 879 15837 15259
intro 15838
mp 6193 15832 15839
mp 1696 15811 15840
= 2520 142
imp 15842 89
all 15843
imp 15844 89
+ 5721 1
= 15846 394
imp 15847 89
all 15848
imp 15849 89
imp 15850 15712
= 2520 542
imp 15852 89
all 15853
imp 15854 89
= 2430 542
imp 15856 89
all 15857
imp 15858 89
= 3365 2424
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
imp 15859 15864
imp 15865 89
imp 15866 123
imp 15855 15867
all 15868
spec 2539 127 3623
spec 15869 5 15870
spec 15851 1 15871
all 1279
imp 15873 89
= 2520 378
imp 15875 89
all 15876
imp 15877 89
= 15846 1308
imp 15879 89
all 15880
imp 15881 89
+ 1308 1
= 15883 5
imp 15884 89
all 15885
imp 15886 89
= 15846 5
imp 15888 89
all 15889
imp 15890 89
imp 15887 15891
imp 15882 15892
+ 5762 1
= 15894 17
imp 15895 89
all 15896
imp 15897 89
= 15894 5
imp 15899 89
all 15900
imp 15901 89
imp 123 15902
imp 15898 15903
all 15904
spec 140 369 3623
spec 15905 69 15906
spec 15893 127 15907
= 15846 1225
imp 15909 89
all 15910
imp 15911 89
imp 136 15912
imp 1837 15913
= 162 1192
imp 15915 89
all 15916
imp 15917 89
imp 123 15918
imp 8692 15919
all 15920
= 3475 127
imp 15922 89
all 15923
imp 15924 89
= 14906 163
imp 15926 89
all 15927
imp 15928 89
imp 123 15929
imp 15925 15930
all 15931
all 15932
spec 172 5 3623
spec 15933 17 15934
spec 15921 5 15935
spec 15914 5 15936
imp 132 89
imp 665 89
imp 15939 393
spec 221 17 3623
spec 15940 5 15941
mp 15938 15942 3623
mp 405 15937 15943
mp 12989 15944 13007
mp 15878 15908 15945
= 69 127
= 378 1
imp 15948 15887
spec 125 69 3623
spec 15949 127 15950
mp 15947 15951 3623
mp 15874 15946 15952
mp 15845 15872 15953
mp 15550 15954 3623
intro 15955
gen 15956
mp 15552 15841 15957
mp 446 15958 15820
mp 89 3623 15959
intro 15960
all 15772
spec 15810 5 3623
mp 2483 15963 3623
= 15846 142
imp 15965 89
all 15966
imp 15967 89
= 15894 394
imp 15969 89
all 15970
imp 15971 89
imp 15711 665
imp 15972 15973
spec 15869 17 15870
spec 15974 1 15975
= 15846 378
imp 15977 89
all 15978
imp 15979 89
= 15894 1308
imp 15981 89
all 15982
imp 15983 89
imp 15887 15902
imp 15984 15985
* 394 394
+ 15987 1
= 15988 17
imp 15989 89
all 15990
imp 15991 89
= 15988 5
imp 15993 89
all 15994
imp 15995 89
imp 123 15996
imp 15992 15997
all 15998
spec 140 2519 3623
spec 15999 69 16000
spec 15986 127 16001
= 15894 1225
imp 16003 89
all 16004
imp 16005 89
imp 665 16006
imp 7544 16007
= 14906 1192
imp 16009 89
all 16010
imp 16011 89
imp 123 16012
imp 7555 16013
all 16014
+ 12637 1
= 16016 163
imp 16017 89
all 16018
imp 16019 89
imp 123 16020
imp 7568 16021
all 16022
all 16023
spec 172 17 3623
spec 16024 17 16025
spec 16015 17 16026
spec 16008 5 16027
mp 7540 16028 7583
mp 132 16029 3623
mp 15980 16002 16030
mp 15874 16031 15952
mp 15968 15976 16032
mp 15550 16033 3623
intro 16034
gen 16035
mp 15962 15964 16036
mp 7016 16037 3623
mp 89 3623 16038
intro 16039
mp 215 15961 16040
intro 16041
dne 16042
mp 89 3623 16043
intro 16044
gen 16045
mp 297 3623 16046
intro 16047
dne 16048
intro 16049
mp 409 16050 15313
intro 16051
mp 1696 16052 15318
intro 16053
mp 1726 16054 15326
intro 16055
mp 298 16056 15331
intro 16057
mp 1729 16058 3623
mp 89 3623 16059
intro 16060
gen 16061
mp 1731 15806 16062
intro 16063
dne 16064
intro 16065
dne 16066
intro 16067
mp 2545 3623 3623
intro 16069
intro 16070
mp 2547 3623 16071
intro 16072
dne 16073
mp 2545 16068 16074
intro 16075
mp 2547 3623 7039
intro 16077
dne 16078
mp 1696 16076 16079
intro 16080
mp 2548 16081 3623
intro 16082
mp 2550 15804 16083
intro 16084
gen 16085
mp 2554 15751 16086
intro 16087
spec 2152 1 3623
spec 2151 5 16089
= 695 127
imp 16091 89
all 16092
imp 16093 89
spec 196 17 3623
+ 2424 1
= 16096 127
imp 16097 89
all 16098
imp 16099 89
= 592 15616
imp 16101 89
all 16102
imp 16103 89
+ 15616 1
= 16105 5
imp 16106 89
all 16107
imp 16108 89
imp 16109 7331
imp 16104 16110
spec 15696 7867 15697
spec 16111 17 16112
mp 2532 3623 3623
intro 16114
intro 16115
mp 2534 3623 16116
intro 16117
dne 16118
mp 2532 16113 16119
= 16096 2519
imp 16121 89
all 16122
imp 16123 89
= 16105 5721
imp 16125 89
all 16126
imp 16127 89
imp 15891 16109
imp 16128 16129
= 15588 17
imp 16131 89
all 16132
imp 16133 89
= 15588 5
imp 16135 89
all 16136
imp 16137 89
imp 123 16138
imp 16134 16139
all 16140
spec 140 7867 3623
spec 16141 369 16142
spec 16130 17 16143
= 16105 163
imp 16145 89
all 16146
imp 16147 89
imp 201 16148
imp 770 16149
* 313 17
+ 16151 1
= 16152 1225
imp 16153 89
all 16154
imp 16155 89
imp 123 16156
imp 2086 16157
all 16158
* 591 17
+ 16160 1
= 16161 163
imp 16162 89
all 16163
imp 16164 89
imp 123 16165
imp 2492 16166
all 16167
all 16168
spec 172 208 3623
spec 16169 5 16170
spec 16159 208 16171
spec 16150 5 16172
mp 409 16173 3623
mp 409 16174 3623
mp 16124 16144 16175
mp 2524 16176 3623
mp 16100 16120 16177
mp 16094 16095 16178
intro 16179
mp 1724 16090 16180
intro 16181
intro 16182
gen 16183
gen 16184
gen 16185
mp 2540 16088 16186
intro 16187
imp 2535 453
imp 2597 16189
spec 2514 5 3623
spec 16190 1 16191
mp 2483 16192 3623
mp 2449 16193 3623
intro 16194
gen 16195
intro 16196
gen 16197
mp 2518 16188 16198
intro 16199
= 2520 17
imp 16201 89
all 16202
imp 16203 89
= 184 2519
imp 16205 89
all 16206
imp 16207 89
= 695 5721
imp 16209 89
all 16210
imp 16211 89
imp 15891 7321
imp 16212 16213
spec 7334 369 7335
spec 16214 5 16215
spec 2510 5 3623
mp 2483 16217 3623
mp 16208 16216 16218
= 2520 369
imp 16220 89
all 16221
imp 16222 89
= 15846 2519
imp 16224 89
all 16225
imp 16226 89
imp 15632 15891
imp 16227 16228
spec 15905 5760 15906
spec 16229 5 16230
= 15846 69
imp 16232 89
all 16233
imp 16234 89
imp 136 16235
imp 132 16236
spec 15933 1 15934
spec 170 5 16238
spec 16237 1 16239
mp 123 16240 3623
mp 123 16241 3623
mp 16223 16231 16242
mp 2442 3623 3623
intro 16244
intro 16245
mp 2448 3623 16246
intro 16247
dne 16248
mp 2442 16243 16249
mp 16204 16219 16250
mp 7416 7417 16251
intro 16252
mp 215 7454 16253
intro 16254
intro 16255
gen 16256
gen 16257
mp 2515 16200 16258
intro 16259
+ 791 1
= 16261 369
imp 16262 89
all 16263
imp 16264 89
= 7 791
imp 16266 89
all 16267
imp 16268 89
s 4924
= 184 16270
imp 16271 89
all 16272
imp 16273 89
+ 16270 1
= 16275 5
imp 16276 89
all 16277
imp 16278 89
imp 16279 201
imp 16274 16280
s 55
spec 7392 16282 7393
spec 16281 5760 16283
= 208 16282
imp 7812 201
spec 125 208 3623
spec 16286 16282 16287
= 1 791
= 791 1
= 791 208
refl 16282
law 16292
subst 16291 55 1 4389 16293
subst 16290 208 7775 7826 16294
subst 16290 7775 246 7781 16295
subst 16289 16282 246 16296 16293
subst 7812 246 16282 16297 7827
mp 16285 16288 16298
mp 16269 16284 16299
= 16275 2519
imp 16301 89
all 16302
imp 16303 89
imp 15632 16279
imp 16304 16305
s 5795
+ 16307 1
= 16308 17
imp 16309 89
all 16310
imp 16311 89
= 16308 5
imp 16313 89
all 16314
imp 16315 89
imp 123 16316
imp 16312 16317
all 16318
spec 140 16282 3623
spec 16319 5760 16320
spec 16306 5760 16321
= 16275 69
imp 16323 89
all 16324
imp 16325 89
imp 123 16326
imp 255 16327
imp 2483 16328
= 16275 163
imp 16330 89
all 16331
imp 16332 89
imp 123 16333
imp 255 16334
imp 2597 16335
all 16336
all 16337
spec 2504 51 3623
spec 16338 1 16339
spec 16337 1 16340
spec 16329 1 16341
mp 1696 16342 3623
mp 1696 15197 3623
mp 259 16343 16344
spec 107 1 3623
mp 107 16345 16346
mp 16265 16322 16347
= 5760 5760
= 369 1
imp 16350 15632
spec 125 5760 3623
spec 16351 5760 16352
refl 5760
law 16354
mp 16349 16353 16355
mp 2434 16348 16356
mp 16265 16300 16357
intro 16358
gen 16359
mp 2511 16260 16360
intro 16361
= 2494 16160
imp 16363 89
all 16364
imp 16365 89
* 593 127
= 1543 16367
imp 16368 89
all 16369
imp 16370 89
+ 16367 1
= 16372 5
imp 16373 89
all 16374
imp 16375 89
= 1543 5
imp 16377 89
all 16378
imp 16379 89
imp 16376 16380
imp 16371 16381
= 11465 17
imp 16383 89
all 16384
imp 16385 89
= 11465 5
imp 16387 89
all 16388
imp 16389 89
imp 123 16390
imp 16386 16391
all 16392
s 163
spec 140 16394 3623
spec 16393 3279 16395
spec 16382 70 16396
+ 161 51
+ 16398 1
= 16399 16160
imp 16400 89
all 16401
imp 16402 89
= 2494 16398
imp 16404 89
all 16405
imp 16406 89
+ 1541 51
= 1543 16408
imp 16409 89
all 16410
imp 16411 89
+ 16408 1
= 16413 5
imp 16414 89
all 16415
imp 16416 89
imp 16417 16380
imp 16412 16418
+ 163 51
spec 16393 16420 16395
spec 16419 3279 16421
= 16394 16420
= 2493 1
imp 16424 16380
spec 125 16394 3623
spec 16425 16420 16426
+ 51 3345
= 1 16398
= 16398 1
+ 3345 51
+ 2289 1
+ 1 2289
= 16432 16433
spec 15 3345 3623
spec 16434 51 16435
= 16398 7775
refl 16420
law 16438
subst 16437 163 3345 12814 16439
subst 16430 16431 16428 16436 16440
subst 16429 16420 16428 16441 16439
s 3345
+ 2289 51
= 1 16444
= 16444 1
+ 3345 0
s 16447
+ 2289 0
s 16449
= 16450 208
add0 3345
law 16452
refl 16448
law 16454
subst 16451 16447 3345 16453 16455
addS 3345 0
law 16457
subst 16446 16448 16443 16456 16458
refl 16431
law 16460
subst 16445 16431 16443 16459 16461
= 2493 208
refl 16394
law 16464
subst 16463 163 3345 12814 16465
subst 16424 16443 16431 16462 16466
subst 16424 16431 16428 16436 16467
subst 16424 16428 16420 16442 16468
mp 16423 16427 16469
mp 16407 16422 16470
+ 161 17
+ 16472 1
= 16473 16160
imp 16474 89
all 16475
imp 16476 89
= 16399 16472
imp 16478 89
all 16479
imp 16480 89
+ 1541 127
= 16413 16482
imp 16483 89
all 16484
imp 16485 89
+ 16482 1
= 16487 5
imp 16488 89
all 16489
imp 16490 89
imp 16491 16417
imp 16486 16492
+ 11463 51
+ 16494 1
= 16495 17
imp 16496 89
all 16497
imp 16498 89
= 16495 5
imp 16500 89
all 16501
imp 16502 89
imp 123 16503
imp 16499 16504
all 16505
+ 163 5
spec 140 16420 3623
spec 16506 16507 16508
spec 16493 3279 16509
= 162 161
imp 16511 89
all 16512
imp 16513 89
= 7104 1541
imp 16515 89
all 16516
imp 16517 89
+ 1541 5
= 16413 16519
imp 16520 89
all 16521
imp 16522 89
imp 259 16523
imp 16518 16524
+ 11463 1
= 16526 11463
imp 16527 89
all 16528
imp 16529 89
+ 11463 17
+ 16531 1
+ 11463 5
= 16532 16533
imp 16534 89
all 16535
imp 16536 89
imp 123 16537
imp 16530 16538
all 16539
* 549 394
+ 16541 1
= 16542 127
imp 16543 89
all 16544
imp 16545 89
+ 16541 17
+ 16547 1
= 16548 150
imp 16549 89
all 16550
imp 16551 89
imp 123 16552
imp 16546 16553
all 16554
all 16555
spec 159 163 3623
spec 16556 163 16557
spec 16540 51 16558
spec 16525 5 16559
spec 107 163 3623
mp 16514 16560 16561
mp 255 16562 3623
mp 16481 16510 16563
= 16507 3279
= 16472 1
imp 16566 16491
spec 125 16507 3623
spec 16567 3279 16568
+ 5 3345
= 1 16160
= 16160 1
* 3472 5
* 3999 17
= 16574 1
+ 790 163
+ 4924 161
= 16577 1
+ 5 163
+ 17 161
= 16580 25
refl 16579
law 16582
subst 16581 163 3345 12814 16583
+ 1 161
= 16577 16585
refl 16576
law 16587
subst 16586 790 5 4929 16588
subst 16578 16579 16570 16584 16589
* 3999 1
+ 55 1227
= 16591 16592
spec 4403 127 4404
spec 16593 5 16594
subst 16575 16576 16570 16590 16595
= 16160 4941
= 591 1
spec 13891 51 13892
+ 142 51
= 1 16600
= 16600 1
s 14253
= 16603 208
add0 127
law 16605
refl 5125
law 16607
subst 16604 5124 127 16606 16608
addS 127 0
law 16610
subst 16602 5125 313 16609 16611
refl 5119
law 16613
subst 16601 5119 313 16612 16614
subst 16598 5119 3472 16599 16615
refl 3279
law 16617
subst 16597 313 3472 16616 16618
subst 16572 16573 16570 16596 16619
subst 16571 3279 16570 16620 16618
+ 3345 5
spec 16434 5 16435
= 16472 42
refl 16507
law 16625
subst 16624 163 3345 12814 16626
subst 16566 16622 16570 16623 16627
subst 16566 16570 3279 16621 16628
mp 16565 16569 16629
mp 16477 16564 16630
mp 16403 16471 16631
mp 16366 16397 16632
= 3484 142
imp 16634 89
all 16635
imp 16636 89
= 16372 1225
imp 16638 89
all 16639
imp 16640 89
imp 136 16641
imp 16637 16642
= 15675 1192
imp 16644 89
all 16645
imp 16646 89
imp 123 16647
imp 11786 16648
all 16649
= 3443 127
imp 16651 89
all 16652
imp 16653 89
* 3309 17
+ 16655 1
= 16656 163
imp 16657 89
all 16658
imp 16659 89
imp 123 16660
imp 16654 16661
all 16662
all 16663
spec 172 313 3623
spec 16664 17 16665
spec 16650 5 16666
spec 16643 1 16667
mp 2492 16668 3623
mp 123 16669 3623
mp 16165 16633 16670
intro 16671
intro 16672
intro 16673
gen 16674
gen 16675
gen 16676
gen 16677
mp 2505 16362 16678
intro 16679
= 17 51
imp 16681 89
imp 1325 1705
imp 16682 16683
imp 1165 16684
spec 2478 5 3623
spec 16685 1 16686
mp 1188 16687 3623
= 51 5
spec 6194 5 6195
mp 2483 16690 3623
subst 1125 5 51 3623 5249
mp 16689 16691 16692
intro 16693
mp 2474 16688 16694
spec 14663 1 14664
mp 201 16696 3623
mp 202 16695 16697
intro 16698
intro 16699
intro 16700
gen 16701
gen 16702
mp 2488 16680 16703
intro 16704
mp 1701 3623 3623
intro 16706
intro 16707
mp 1703 3623 16708
intro 16709
dne 16710
spec 1700 5 16711
mp 1188 16712 3623
mp 2474 16713 3623
mp 119 3623 16714
intro 16715
intro 16716
intro 16717
intro 16718
gen 16719
gen 16720
mp 2479 16705 16721
intro 16722
= 2430 183
imp 16724 89
all 16725
imp 16726 89
= 8436 2424
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 16727 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
imp 2471 16737
all 16738
= 2430 0
imp 16740 89
all 16741
imp 16742 89
= 246 2424
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16743 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
ind 2471
spec 16751 0 3623
mp 2421 16755 3623
intro 16756
mp 16753 16754 16757
= 2430 591
imp 16759 89
all 16760
imp 16761 89
+ 1053 1
= 16763 2424
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
imp 16762 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
imp 2535 16773
spec 2467 5 3623
spec 16774 1 16775
mp 2449 16776 3623
mp 2465 3623 16777
intro 16778
gen 16779
mp 2470 3623 16780
intro 16781
dne 16782
intro 16783
gen 16784
mp 16739 16758 16785
mp 2472 16723 16786
intro 16787
= 16096 183
imp 16789 89
all 16790
imp 16791 89
* 7716 7716
= 8436 16793
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 16792 16798
imp 16799 89
spec 2463 208 3623
* 813 813
= 7 16802
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 16109 16807
imp 16808 89
= 8 15616
imp 16810 89
all 16811
imp 16812 89
imp 16813 7868
imp 16109 16814
spec 229 7867 3623
spec 16815 6 16816
= 2455 5
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
= 8 313
imp 16823 89
all 16824
imp 16825 89
imp 16822 16826
spec 2152 6 3623
spec 16827 7867 16828
mp 16732 16829 3623
mp 16792 16817 16830
mp 2446 3623 3623
intro 16832
intro 16833
mp 2448 3623 16834
intro 16835
dne 16836
mp 2446 16831 16837
spec 2437 208 3623
subst 16809 7867 6 16838 16839
mp 16800 16801 16840
intro 16841
mp 2465 3623 16842
intro 16843
spec 2463 1 3623
imp 136 15632
imp 2524 16846
= 15846 17
imp 16848 89
all 16849
imp 16850 89
imp 123 15891
imp 16851 16852
all 16853
spec 140 5760 3623
spec 16854 5 16855
spec 16847 6 16856
mp 2442 16857 16249
mp 7471 16858 7488
mp 16727 3623 16859
mp 16731 16860 3623
intro 16861
mp 16734 16845 16862
intro 16863
mp 2465 3623 16864
intro 16865
mp 16732 16844 16866
intro 16867
dne 16868
intro 16869
gen 16870
gen 16871
mp 2468 16788 16872
intro 16873
spec 107 5760 3623
mp 2434 3623 16875
spec 2428 1 3623
mp 2428 16876 16877
intro 16878
gen 16879
mp 2438 16874 16880
intro 16881
s 5760
+ 16883 4378
= 16884 7867
spec 2426 4378 3623
+ 2422 4919
= 16887 1
= 1 2424
subst 16889 7867 7722 7947 7944
+ 51 5760
+ 16891 4378
+ 51 369
+ 16893 4919
= 16894 1
+ 5760 4378
+ 51 16896
+ 369 4919
+ 51 16898
= 16899 246
= 16898 1
+ 5760 1
+ 1 16902
+ 369 5
+ 5 16904
= 16905 8
= 2430 7747
spec 15 5760 3623
spec 16907 1 16908
refl 16903
law 16910
subst 16906 16902 7720 16909 16911
+ 369 8
+ 5 2430
= 16913 16914
+ 2519 8
+ 5 2520
= 16916 16917
all 16918
spec 34 5760 3623
spec 16919 1 16920
spec 16915 1 16921
subst 16901 16903 7721 16912 16922
refl 16897
law 16924
subst 16900 16896 7721 16923 16925
+ 16893 1
+ 51 2430
= 16927 16928
spec 7788 5760 7789
spec 16929 4378 16930
subst 16895 16897 7722 16926 16931
+ 1 4919
= 16887 16933
= 2422 1
+ 5760 51
spec 16907 51 16908
+ 369 51
= 1 16938
= 16938 1
+ 5760 0
s 16941
+ 369 0
s 16943
= 16944 208
add0 5760
law 16946
refl 16942
law 16948
subst 16945 16941 5760 16947 16949
addS 5760 0
law 16951
subst 16940 16942 16883 16950 16952
refl 16936
law 16954
subst 16939 16936 16883 16953 16955
subst 16935 16936 16891 16937 16956
refl 16884
law 16958
subst 16934 16883 16891 16957 16959
subst 16888 16892 7722 16932 16960
subst 16888 7722 7867 16890 16961
mp 16885 16886 16962
intro 16963
gen 16964
mp 2429 16882 16965
intro 16966
+ 2408 0
= 16968 0
spec 2411 0 3623
= 16968 1
+ 0 0
add0 0
law 16973
= 16968 4417
mul0 0
law 16976
refl 16968
law 16978
subst 16975 2408 0 16977 16979
subst 16971 16972 0 16974 16980
mp 16969 16970 16981
intro 16982
mp 2413 3623 16983
= 4353 2414
spec 2416 0 3623
= 4353 1
= 1 2414
refl 2414
law 16989
subst 16988 2414 51 5654 16990
subst 16987 51 2414 16991 4357
mp 16985 16986 16992
intro 16993
mp 2418 16984 16994
intro 16995
mp 2421 16967 16996
intro 16997
= 1227 17
imp 16999 89
all 17000
imp 17001 89
= 1194 127
imp 17003 89
all 17004
imp 17005 89
= 12919 17
spec 17004 59 3623
* 394 69
= 17009 1
* 6105 5
= 17011 1
= 17011 64
refl 12677
law 17014
subst 17013 1225 127 3623 17015
subst 17012 268 17 3623 17016
= 1 17011
* 394 70
= 12631 17019
* 2169 1
* 542 59
= 17021 17022
all 17023
spec 86 142 3623
spec 17024 5 17025
spec 17020 1 17026
subst 17018 12677 12919 17027 17015
subst 17010 12677 17 17017 17028
mp 17007 17008 17029
intro 17030
mp 17006 3623 17031
intro 17032
gen 17033
mp 271 3623 17034
intro 17035
dne 17036
mp 17002 3623 17037
intro 17038
gen 17039
mp 271 3623 17040
intro 17041
dne 17042
intro 17043
intro 17044
gen 17045
gen 17046
gen 17047
mp 2407 16998 17048
intro 17049
= 3165 17
imp 17051 89
imp 1276 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
all 17058
spec 1102 1 3623
spec 1101 5 17060
mp 255 17061 3623
imp 1317 14543
imp 259 17063
spec 17064 1 3623
mp 259 17065 15255
mp 1276 17066 3623
* 753 549
+ 17068 542
= 184 17069
imp 17070 89
all 17071
imp 17072 89
imp 17073 829
all 17074
all 17075
+ 16541 142
s 17077
* 17078 5
s 17079
= 695 17080
imp 17081 89
all 17082
imp 17083 89
* 1 17080
+ 17085 127
= 17 17086
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 17084 17091
imp 17092 89
imp 17093 89
imp 17076 17094
imp 17095 89
imp 17096 89
imp 804 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 2641
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
= 184 17068
imp 17111 89
all 17112
imp 17113 89
imp 17114 829
all 17115
all 17116
s 16541
* 17118 5
s 17119
= 695 17120
imp 17121 89
all 17122
imp 17123 89
* 1 17120
+ 17125 127
= 17 17126
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
imp 17124 17131
imp 17132 89
imp 17133 89
imp 17117 17134
imp 17135 89
imp 17136 89
imp 804 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17145 2641
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
* 809 720
= 184 17151
imp 17152 89
all 17153
imp 17154 89
imp 17155 2942
all 17156
all 17157
* 720 542
s 17159
* 17160 5
s 17161
= 695 17162
imp 17163 89
all 17164
imp 17165 89
* 1 17162
+ 17167 127
= 17 17168
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
imp 17166 17173
imp 17174 89
imp 17175 89
imp 17158 17176
imp 17177 89
imp 17178 89
imp 804 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17187 2985
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
+ 17151 542
= 184 17193
imp 17194 89
all 17195
imp 17196 89
imp 17197 2942
all 17198
all 17199
+ 17159 142
s 17201
* 17202 5
s 17203
= 695 17204
imp 17205 89
all 17206
imp 17207 89
* 1 17204
+ 17209 127
= 17 17210
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 17208 17215
imp 17216 89
imp 17217 89
imp 17200 17218
imp 17219 89
imp 17220 89
imp 804 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
imp 17229 2985
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
imp 17234 14542
imp 17192 17235
imp 930 8718
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
imp 2235 916
all 17242
all 17243
imp 17244 2256
imp 17245 89
imp 17246 89
imp 804 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 8718
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 14619
imp 17241 17261
all 17262
imp 1460 3048
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 2267 3048
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 1678 3048
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
imp 17273 17278
imp 17268 17279
all 17280
all 17281
spec 2277 394 3623
spec 17282 142 17283
spec 17263 163 17284
spec 17236 1 17285
imp 14728 2942
all 17287
all 17288
imp 17289 14749
imp 17290 89
imp 17291 89
imp 804 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 17300 2985
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 2349 916
all 17306
all 17307
imp 17308 2370
imp 17309 89
imp 17310 89
imp 804 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 8718
imp 17320 89
imp 17321 89
all 17322
imp 17323 89
all 17324
imp 14542 17325
imp 1041 8718
imp 17327 89
imp 17328 89
all 17329
imp 17330 89
imp 2381 3048
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
all 17336
imp 17331 17337
all 17338
spec 2390 394 3623
spec 17339 142 17340
spec 17326 127 17341
mp 8688 17342 3623
spec 17305 5 17343
mp 17150 17286 17344
+ 161 5
= 1 17346
refl 3165
law 17348
subst 17347 3165 17 3623 17349
subst 14542 17 3165 17350 3623
mp 17110 17345 17351
mp 14522 17067 17352
intro 17353
dne 17354
mp 1252 3623 17355
intro 17356
spec 1250 5 3623
= 161 1
= 161 162
+ 163 0
+ 161 0
= 1 17362
= 17362 1
= 17362 4417
refl 17361
law 17366
subst 17365 163 3345 12814 17367
subst 17364 16447 3345 16453 17368
subst 17363 17361 3345 17369 17367
subst 17359 3345 17361 17370 12814
subst 17360 0 1 7669 17371
subst 17359 3165 17 3623 17372
mp 12764 17358 17373
intro 17374
mp 1252 3623 17375
intro 17376
mp 207 17357 17377
intro 17378
dne 17379
intro 17380
mp 17051 3623 3623
intro 17382
intro 17383
mp 17053 3623 17384
intro 17385
dne 17386
mp 17051 17381 17387
intro 17388
mp 17053 3623 7247
intro 17390
dne 17391
mp 1276 17389 17392
intro 17393
mp 17054 17394 3623
mp 1252 3623 17395
intro 17396
gen 17397
mp 17056 3623 17398
intro 17399
dne 17400
mp 272 3623 17401
intro 17402
gen 17403
mp 17059 17062 17404
intro 17405
dne 17406
intro 17407
intro 17408
intro 17409
intro 17410
gen 17411
gen 17412
gen 17413
gen 17414
mp 2402 17050 17415
intro 17416
* 549 1042
= 184 17418
imp 17419 89
all 17420
imp 17421 89
imp 17422 1446
all 17423
all 17424
* 394 591
s 17426
* 17427 5
s 17428
= 695 17429
imp 17430 89
all 17431
imp 17432 89
* 1 17429
+ 17434 127
= 17 17435
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
imp 17433 17440
imp 17441 89
imp 17442 89
imp 17425 17443
imp 17444 89
imp 17445 89
imp 804 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 2180
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 2386 17459
all 17460
* 542 0
= 184 17462
imp 17463 89
all 17464
imp 17465 89
imp 17466 1026
all 17467
all 17468
* 142 0
s 17470
* 17471 5
s 17472
= 695 17473
imp 17474 89
all 17475
imp 17476 89
* 1 17473
+ 17478 127
= 17 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 17477 17484
imp 17485 89
imp 17486 89
imp 17469 17487
imp 17488 89
imp 17489 89
imp 804 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 17498 2163
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
ind 2386
* 5 0
= 1 17505
mul0 1
law 17507
refl 7856
law 17509
subst 17506 7856 0 17508 17510
imp 1379 998
imp 17512 89
imp 17513 89
imp 804 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
+ 51 1225
+ 51 1227
= 17523 17524
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
imp 17522 17532
imp 17533 89
imp 5192 2163
imp 17535 89
imp 17536 89
spec 17537 51 3623
spec 1009 5 3623
mp 17522 3623 17539
= 2154 1204
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
spec 2287 17 3623
spec 17547 51 17548
mp 17531 17540 17549
intro 17550
mp 17534 17538 17551
intro 17552
subst 2185 0 7856 17511 17553
mp 17503 17504 17554
+ 59 5
+ 69 17
= 17557 1
+ 64 5
* 17 6
= 1 17560
= 17560 1
* 17 3749
= 17563 1
+ 5 64
spec 15 5 3623
spec 7339 64 17566
+ 4953 69
= 17568 1
+ 5 59
+ 17 69
= 17571 25
refl 17570
law 17573
subst 17572 59 64 12321 17574
+ 1 69
= 17568 17576
refl 7893
law 17578
subst 17577 4951 5 4959 17579
subst 17569 17570 17565 17575 17580
spec 4971 1 4977
subst 17564 7893 17565 17581 17582
subst 17564 17565 17559 17567 17583
= 17560 70
refl 236
law 17586
subst 17585 208 246 7827 17587
subst 17562 7892 17559 17584 17588
subst 17561 236 17559 17589 17587
= 17557 42
refl 17556
law 17592
subst 17591 59 64 12321 17593
subst 17558 17559 236 17590 17594
* 720 549
= 184 17596
imp 17597 89
all 17598
imp 17599 89
imp 17600 1518
all 17601
all 17602
s 7117
* 17604 5
s 17605
= 695 17606
imp 17607 89
all 17608
imp 17609 89
* 1 17606
+ 17611 127
= 17 17612
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
imp 17610 17617
imp 17618 89
imp 17619 89
imp 17603 17620
imp 17621 89
imp 17622 89
imp 804 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
all 17629
imp 17630 89
imp 17631 1659
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
+ 17596 542
= 184 17637
imp 17638 89
all 17639
imp 17640 89
imp 17641 1518
all 17642
all 17643
+ 7117 142
s 17645
* 17646 5
s 17647
= 695 17648
imp 17649 89
all 17650
imp 17651 89
* 1 17648
+ 17653 127
= 17 17654
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 17652 17659
imp 17660 89
imp 17661 89
imp 17644 17662
imp 17663 89
imp 17664 89
imp 804 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
imp 17673 1659
imp 17674 89
imp 17675 89
all 17676
imp 17677 89
imp 2190 17678
imp 17636 17679
imp 2235 829
all 17681
all 17682
imp 17683 2256
imp 17684 89
imp 17685 89
imp 804 17686
imp 17687 89
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 17694 2641
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 14522 17699
imp 14604 17700
all 17701
imp 1460 2985
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 2267 2985
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 14570 17712
imp 17707 17713
all 17714
all 17715
spec 2343 127 3623
spec 17716 17 17717
spec 17702 59 17718
spec 17680 5 17719
mp 2386 17720 3623
mp 2230 17721 3623
subst 2190 17556 236 17595 17722
intro 17723
gen 17724
mp 17461 17555 17725
intro 17726
gen 17727
gen 17728
gen 17729
mp 2391 17417 17730
intro 17731
+ 720 549
= 184 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 1518
all 17738
all 17739
+ 542 394
s 17741
* 17742 5
s 17743
= 695 17744
imp 17745 89
all 17746
imp 17747 89
* 1 17744
+ 17749 127
= 17 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17748 17755
imp 17756 89
imp 17757 89
imp 17740 17758
imp 17759 89
imp 17760 89
imp 804 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17769 1659
imp 17770 89
imp 17771 89
all 17772
imp 17773 89
imp 8018 1659
imp 17775 89
imp 17776 89
all 17777
+ 753 720
= 184 17779
imp 17780 89
all 17781
imp 17782 89
imp 17783 829
all 17784
all 17785
s 2231
* 17787 5
s 17788
= 695 17789
imp 17790 89
all 17791
imp 17792 89
* 1 17789
+ 17794 127
= 17 17795
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
imp 17793 17800
imp 17801 89
imp 17802 89
imp 17786 17803
imp 17804 89
imp 17805 89
imp 804 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
imp 17814 2641
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
= 5828 17744
imp 17820 89
all 17821
imp 17822 89
+ 17749 1308
= 17 17824
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
imp 17823 17829
imp 17830 89
imp 17831 89
imp 17740 17832
imp 17833 89
imp 17834 89
imp 804 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
+ 378 1648
= 17844 1651
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 17843 17852
imp 17853 89
spec 17817 59 3623
= 1543 17789
imp 17856 89
all 17857
imp 17858 89
+ 17794 1541
= 17 17860
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
imp 17859 17865
imp 17866 89
imp 17867 89
imp 17786 17868
imp 17869 89
imp 17870 89
imp 804 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 8197 17879
imp 5902 2942
all 17881
all 17882
= 11588 5909
imp 17884 89
all 17885
imp 17886 89
+ 5914 11586
= 17 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17887 17893
imp 17894 89
imp 17895 89
imp 17883 17896
imp 17897 89
imp 17898 89
imp 804 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 8737 17907
all 17908
imp 1620 3075
imp 17910 89
imp 17911 89
imp 804 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 11623 916
all 17921
all 17922
= 1543 11633
imp 17924 89
all 17925
imp 17926 89
+ 11638 1541
= 17 17928
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
imp 17927 17933
imp 17934 89
imp 17935 89
imp 17923 17936
imp 17937 89
imp 17938 89
imp 804 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 8774 17947
all 17948
all 17949
imp 8683 17950
imp 1537 3022
all 17952
all 17953
imp 17954 1561
imp 17955 89
imp 17956 89
imp 804 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
imp 3036 17965
all 17966
all 17967
imp 8737 17968
all 17969
spec 1578 142 3623
spec 17970 127 17971
spec 17951 5 17972
mp 17920 17973 3623
spec 17909 17 17974
spec 17880 1 17975
mp 8018 17976 3623
mp 17843 3623 17977
+ 1308 860
= 17979 3088
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
+ 2414 862
= 861 17987
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
= 7611 1651
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
= 8283 2633
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
+ 4924 862
= 17979 18009
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 3095 18016
imp 18008 18017
= 8310 2977
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
+ 1541 2974
+ 4924 2976
= 18026 18027
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 8561 18034
imp 18025 18035
all 18036
+ 542 931
= 18038 11912
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
+ 11586 931
+ 161 933
= 18046 18047
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 8352 18054
imp 18045 18055
all 18056
all 18057
+ 142 3039
= 11385 18059
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
= 11128 11350
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
+ 161 3039
= 11349 18074
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18073 18081
imp 18066 18082
all 18083
all 18084
all 18085
spec 2337 394 3623
spec 18086 5 18087
spec 18058 51 18088
spec 18037 1 18089
spec 18018 51 18090
mp 18001 18091 3623
mp 1658 18092 3623
subst 17994 59 59 14678 18093
subst 17986 2414 51 5654 18094
mp 17851 17978 18095
intro 18096
mp 17854 17855 18097
intro 18098
intro 18099
mp 1658 3623 3623
intro 18101
intro 18102
mp 17775 3623 18103
intro 18104
dne 18105
mp 1658 18100 18106
intro 18107
mp 8018 3623 3623
intro 18109
intro 18110
mp 17775 3623 18111
intro 18112
dne 18113
mp 8018 18108 18114
intro 18115
mp 17776 18116 3623
mp 17819 3623 18117
intro 18118
gen 18119
mp 17778 3623 18120
intro 18121
dne 18122
intro 18123
mp 2179 3623 3623
intro 18125
intro 18126
mp 2226 3623 18127
intro 18128
dne 18129
mp 2179 18124 18130
intro 18131
mp 2226 3623 5257
intro 18133
dne 18134
mp 1460 18132 18135
intro 18136
mp 2227 18137 3623
mp 17774 3623 18138
intro 18139
gen 18140
mp 2229 3623 18141
intro 18142
dne 18143
intro 18144
intro 18145
gen 18146
gen 18147
gen 18148
gen 18149
mp 2344 17732 18150
intro 18151
+ 1308 2169
= 18153 2324
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
+ 1308 2171
= 2323 18161
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
+ 11463 1648
+ 2353 1650
= 18169 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
+ 2353 1648
= 18178 8532
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
= 18169 8532
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
all 18190
imp 18191 89
imp 18185 18192
imp 18177 18193
+ 16541 860
= 18195 8581
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
all 18200
imp 18201 89
= 18195 3088
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 3095 18209
imp 18202 18210
all 18211
= 8327 8590
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 8561 8334
imp 18219 18220
all 18221
all 18222
spec 1223 142 3623
spec 18223 163 18224
spec 18212 69 18225
spec 18194 70 18226
+ 12637 1648
+ 6105 1650
= 18228 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 14465 18236
+ 549 860
= 18238 8581
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
* 549 17
+ 18246 860
+ 378 862
= 18247 18248
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18245 18255
all 18256
+ 161 2974
+ 378 2976
= 18258 18259
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
all 18264
imp 18265 89
imp 18219 18266
all 18267
all 18268
spec 2224 142 3623
spec 18269 127 18270
spec 18257 17 18271
spec 18237 5 18272
mp 2313 18273 3623
mp 18168 18227 18274
+ 2289 1648
+ 2291 1650
= 18276 18277
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 14202 18284
+ 394 860
= 18286 8581
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
+ 2861 860
+ 2291 862
= 18294 18295
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
imp 18293 18302
all 18303
+ 2289 2974
+ 2291 2976
= 18305 18306
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18219 18313
all 18314
all 18315
spec 2303 142 3623
spec 18316 5 18317
spec 18304 1 18318
spec 18285 17 18319
mp 2322 18320 3623
mp 18160 18275 18321
intro 18322
intro 18323
gen 18324
gen 18325
gen 18326
gen 18327
gen 18328
mp 2338 18152 18329
intro 18330
* 542 378
+ 1050 18332
= 18333 2711
imp 18334 89
all 18335
imp 18336 89
spec 13921 69 3623
+ 2289 17009
+ 2291 17019
= 18339 18340
spec 18335 70 3623
= 18333 1
* 17 1193
* 127 14317
= 18345 1
* 17 1195
* 127 13277
= 18348 1
* 1 2861
+ 18350 2291
* 542 163
+ 1600 18352
= 1 18353
= 18353 1
+ 2291 18350
spec 13898 18350 13899
= 18353 13799
= 18352 1
* 394 4941
* 542 3345
= 18361 1
* 1 6105
* 5 11586
= 18364 59
spec 14363 17 14364
refl 18363
law 18367
subst 18365 6105 2861 18366 18368
* 5228 17
* 1361 1
* 5 2171
= 18371 18372
spec 85 394 12908
spec 18373 17 18374
* 1194 17
* 2169 127
= 18377 1461
refl 18376
law 18379
subst 18378 1194 5228 14365 18380
= 1 18377
* 1648 1
* 549 59
= 18383 18384
all 18385
spec 86 394 3623
spec 18386 1 18387
spec 17023 17 18388
subst 18382 18376 18360 18389 18380
subst 18362 18376 18370 18381 18390
subst 18362 18370 18363 18375 18391
subst 18362 18363 18350 18369 18392
= 18352 2171
refl 17019
law 18395
subst 18394 70 4941 12418 18396
subst 18359 18360 18350 18393 18397
refl 18340
law 18399
subst 18358 17019 18350 18398 18400
subst 18355 18356 18351 18357 18401
subst 18354 18340 18351 18402 18400
* 17 14330
+ 1361 142
* 127 18405
= 18406 1
* 17 5228
+ 18408 2291
* 127 1361
+ 18410 1600
= 18411 13877
= 18410 1
* 4941 394
spec 12937 394 12938
* 70 394
* 163 542
= 18417 6659
refl 18416
law 18419
subst 18418 70 4941 12418 18420
= 1 18417
spec 12805 394 12948
subst 18422 18416 18408 18423 18420
subst 18413 18416 18414 18421 18424
subst 18413 18414 18350 18415 18425
refl 18409
law 18427
subst 18412 18408 18350 18426 18428
* 127 14332
+ 18410 268
= 18430 18431
spec 13885 5228 13886
spec 18432 127 18433
subst 18407 18409 18351 18429 18434
= 18348 268
refl 18347
law 18437
subst 18436 1195 14330 14377 18438
subst 18349 18404 18351 18435 18439
subst 18349 18351 18340 18403 18440
= 18345 268
refl 18344
law 18443
subst 18442 1193 1195 3623 18444
subst 18346 18347 18340 18441 18445
* 5 2861
+ 18447 2289
= 1 18345
* 17 14390
+ 14392 394
* 127 18451
= 18452 1
* 17 979
+ 18454 2289
* 127 14392
+ 18456 1050
= 18457 14058
= 18456 1
* 7001 394
spec 14967 394 14968
* 69 394
* 378 542
= 18463 6659
refl 18462
law 18465
subst 18464 69 7001 7004 18466
= 1 18463
spec 14977 394 14978
subst 18468 18462 18454 18469 18466
subst 18459 18462 18460 18467 18470
subst 18459 18460 18447 18461 18471
refl 18455
law 18473
subst 18458 18454 18447 18472 18474
* 127 14393
+ 18456 268
= 18476 18477
spec 13885 979 13886
spec 18478 142 18479
subst 18453 18455 18448 18475 18480
subst 18442 1193 14390 14407 18444
subst 18346 18450 18448 18481 18482
subst 18449 18344 18448 18483 18444
+ 2289 18447
spec 14070 18447 14071
= 18333 14005
= 18332 1
* 394 7001
* 542 2291
= 18490 1
* 5 6105
* 17 11586
= 18493 70
refl 18492
law 18495
subst 18494 6105 2861 18366 18496
* 979 17
* 14392 1
* 17 2171
= 18499 18500
spec 12806 394 12807
spec 18501 17 18502
* 1192 17
* 12637 127
= 18505 1461
refl 18504
law 18507
subst 18506 1192 979 14403 18508
= 1 18505
* 542 70
= 12638 18511
spec 18386 5 18387
spec 18512 17 18513
subst 18510 18504 18489 18514 18508
subst 18491 18504 18498 18509 18515
subst 18491 18498 18492 18503 18516
subst 18491 18492 18447 18497 18517
= 18332 2171
refl 17009
law 18520
subst 18519 69 7001 7004 18521
subst 18488 18489 18447 18518 18522
refl 18339
law 18524
subst 18487 17009 18447 18523 18525
subst 18343 18485 18448 18486 18526
subst 18343 18448 18344 18484 18527
subst 18343 18344 18340 18446 18528
mp 18341 18342 18529
intro 18530
mp 18337 18338 18531
intro 18532
mp 13923 3623 18533
intro 18534
gen 18535
mp 1198 3623 18536
intro 18537
dne 18538
mp 2718 3623 18539
intro 18540
gen 18541
mp 1201 3623 18542
intro 18543
dne 18544
intro 18545
gen 18546
gen 18547
gen 18548
gen 18549
mp 2304 18331 18550
intro 18551
* 17 0
+ 5 18553
+ 5 70
= 18554 18555
imp 18556 89
all 18557
imp 18558 89
spec 2284 0 3623
+ 1 17505
= 18561 18561
spec 18557 0 3623
refl 18561
law 18564
mp 18562 18563 18565
intro 18566
mp 18559 18560 18567
intro 18568
gen 18569
gen 18570
mp 2288 18552 18571
intro 18572
imp 17778 89
imp 8197 2641
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
imp 8197 89
all 18580
imp 8737 89
all 18582
imp 18583 89
spec 1088 142 3623
spec 18584 17 18585
imp 8236 2985
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
spec 18589 1 3623
mp 8197 3623 3623
+ 161 860
= 18594 2633
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
+ 161 862
= 861 18602
imp 18603 89
all 18604
imp 18605 89
imp 18606 89
all 18607
imp 18608 89
+ 1541 2976
= 8554 18610
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
all 18615
imp 18616 89
= 18026 8311
imp 18618 89
all 18619
imp 18620 89
imp 18621 89
all 18622
imp 18623 89
imp 18624 8561
imp 18617 18625
= 11376 8345
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 8352 18633
imp 13844 18634
all 18635
+ 142 3037
+ 127 3039
= 18637 18638
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
= 18637 11350
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 18073 18652
imp 18645 18653
all 18654
all 18655
spec 1223 542 3623
spec 18656 1 18657
spec 18636 70 18658
spec 18626 51 18659
= 18594 3088
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
all 18665
imp 18666 89
= 2975 18610
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18624 18674
spec 8362 70 8363
spec 18675 1 18676
+ 5795 2976
= 2975 18678
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
all 18683
imp 18684 89
+ 6105 2974
= 18686 18027
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18025 18693
= 18038 8353
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
+ 12637 931
+ 378 933
= 18702 18703
imp 18704 89
all 18705
imp 18706 89
imp 18707 89
all 18708
imp 18709 89
imp 18701 18710
all 18711
+ 161 3037
+ 378 3039
= 18713 18714
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
imp 18645 18721
all 18722
all 18723
spec 2224 542 3623
spec 18724 17 18725
spec 18712 51 18726
spec 18694 1 18727
mp 18008 18728 3623
subst 18685 70 70 11374 18729
subst 18624 55 1 4389 18730
mp 18667 18677 18731
mp 18609 18660 18732
= 592 17789
imp 18734 89
all 18735
imp 18736 89
+ 17794 142
= 17 18738
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
imp 18737 18743
imp 18744 89
imp 18745 89
imp 17786 18746
imp 18747 89
imp 18748 89
imp 804 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
all 18755
imp 18756 89
+ 809 753
= 184 18758
imp 18759 89
all 18760
imp 18761 89
imp 18762 2942
all 18763
all 18764
s 17733
* 18766 5
s 18767
= 11465 18768
imp 18769 89
all 18770
imp 18771 89
* 1 18768
+ 18773 11463
= 17 18774
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
imp 18772 18779
imp 18780 89
imp 18781 89
imp 18765 18782
imp 18783 89
imp 18784 89
imp 804 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
= 695 18768
imp 18794 89
all 18795
imp 18796 89
+ 18773 127
= 17 18798
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
imp 18797 18803
imp 18804 89
imp 18805 89
imp 18765 18806
imp 18807 89
imp 18808 89
imp 804 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18817 11501
imp 18793 18818
+ 2926 809
= 184 18820
imp 18821 89
all 18822
imp 18823 89
imp 18824 916
all 18825
all 18826
s 17779
* 18828 5
s 18829
= 592 18830
imp 18831 89
all 18832
imp 18833 89
* 1 18830
+ 18835 142
= 17 18836
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 18834 18841
imp 18842 89
imp 18843 89
imp 18827 18844
imp 18845 89
imp 18846 89
imp 804 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
= 695 18830
imp 18856 89
all 18857
imp 18858 89
+ 18835 127
= 17 18860
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
imp 18859 18865
imp 18866 89
imp 18867 89
imp 18827 18868
imp 18869 89
imp 18870 89
imp 804 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
imp 18879 119
imp 18855 18880
all 18881
imp 8068 1485
imp 18883 89
imp 18884 89
imp 804 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 8079 119
imp 18893 18894
all 18895
all 18896
spec 1501 394 3623
spec 18897 14210 18898
spec 18882 70 18899
spec 18819 5 18900
= 11588 18768
imp 18902 89
all 18903
imp 18904 89
+ 18773 11586
= 17 18906
imp 18907 89
all 18908
imp 18909 89
imp 18910 89
imp 18905 18911
imp 18912 89
imp 18913 89
imp 18765 18914
imp 18915 89
imp 18916 89
imp 804 18917
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 8236 18925
imp 17923 11647
imp 18927 89
imp 18928 89
imp 804 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
imp 8774 18937
all 18938
imp 8672 4024
imp 18940 89
imp 18941 89
imp 804 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 11665 3022
all 18951
all 18952
imp 18953 11686
imp 18954 89
imp 18955 89
imp 804 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 3036 18964
all 18965
all 18966
imp 2973 18967
imp 1537 9008
all 18969
all 18970
imp 18971 1561
imp 18972 89
imp 18973 89
imp 804 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 10950 18982
all 18983
all 18984
imp 8774 18985
all 18986
spec 1578 394 3623
spec 18987 142 18988
spec 18968 17 18989
mp 18950 18990 3623
spec 18939 127 18991
spec 18926 1 18992
mp 8197 18993 3623
mp 17879 18901 18994
mp 18757 18995 3623
subst 11372 70 5 18996 11374
subst 2984 5 70 18997 3623
mp 18601 18733 18998
mp 2640 18593 18999
intro 19000
mp 18576 18592 19001
intro 19002
mp 18591 3623 19003
intro 19004
gen 19005
mp 18581 18586 19006
intro 19007
dne 19008
intro 19009
mp 17770 3623 18103
intro 19011
dne 19012
mp 1658 19010 19013
intro 19014
mp 17769 3623 3623
intro 19016
intro 19017
mp 17770 3623 19018
intro 19019
dne 19020
mp 17769 19015 19021
intro 19022
mp 17771 19023 3623
mp 18579 3623 19024
intro 19025
gen 19026
mp 17773 3623 19027
intro 19028
dne 19029
intro 19030
mp 2179 19031 18130
intro 19032
mp 1460 19033 18135
intro 19034
mp 2227 19035 3623
mp 18574 3623 19036
intro 19037
gen 19038
mp 2229 3623 19039
intro 19040
dne 19041
intro 19042
intro 19043
gen 19044
gen 19045
gen 19046
gen 19047
mp 2278 18573 19048
intro 19049
+ 1541 18332
= 19051 18161
imp 19052 89
all 19053
imp 19054 89
spec 18175 69 3623
+ 161 17009
+ 378 17019
= 19057 19058
spec 19053 70 3623
= 19051 1
* 1193 17
* 14317 127
= 19063 1
* 1195 17
* 13277 127
= 19066 1
+ 1308 18352
= 1 19068
= 19068 1
+ 1 18352
= 19068 19071
refl 19058
law 19073
subst 19072 378 2291 12900 19074
subst 19070 18340 18356 18401 19075
subst 19070 18356 18351 18357 19076
subst 19069 19058 18351 19077 19074
* 14330 17
* 18405 127
= 19080 1
+ 18370 378
* 1361 127
+ 19083 1308
= 19084 1
+ 18350 378
* 5 12216
+ 19087 1308
+ 19087 1
= 19088 19089
refl 19086
law 19091
subst 19090 378 2291 12900 19092
+ 1 1308
= 19084 19094
= 19083 1
subst 19096 18363 18350 18369 18375
refl 19082
law 19098
subst 19095 18370 18350 19097 19099
subst 19085 19086 18351 19093 19100
* 18405 1
+ 18371 1227
= 19102 19103
* 17 549
+ 19105 5
* 19106 1
* 19105 1
+ 19108 59
= 19107 19109
all 19110
spec 80 5228 3623
spec 19111 127 19112
spec 19104 17 19113
subst 19081 19082 18351 19101 19114
= 19066 1461
refl 19065
law 19117
subst 19116 1195 14330 14377 19118
subst 19067 19079 18351 19115 19119
subst 19067 18351 19058 19078 19120
= 19063 1461
refl 19062
law 19123
subst 19122 1193 1195 3623 19124
subst 19064 19065 19058 19121 19125
= 1 19063
* 14390 17
* 18451 127
= 19129 1
+ 18498 161
* 14392 127
+ 19132 1541
= 19133 1
+ 18447 161
* 17 12216
+ 19136 1541
+ 19136 1
= 19137 19138
refl 19135
law 19140
subst 19139 161 2289 12789 19141
+ 1 1541
= 19133 19143
= 19132 1
subst 19145 18492 18447 18497 18503
refl 19131
law 19147
subst 19144 18498 18447 19146 19148
subst 19134 19135 18448 19142 19149
* 18451 1
+ 18499 1194
= 19151 19152
+ 5422 5
* 19154 1
* 5422 1
+ 19156 59
= 19155 19157
all 19158
spec 80 979 3623
spec 19159 142 19160
spec 19153 17 19161
subst 19130 19131 18448 19150 19162
subst 19122 1193 14390 14407 19124
subst 19064 19128 18448 19163 19164
subst 19127 19062 18448 19165 19124
+ 1 18332
= 19051 19167
refl 19057
law 19169
subst 19168 161 2289 12789 19170
subst 19061 18339 18485 18526 19171
subst 19061 18485 18448 18486 19172
subst 19061 18448 19062 19166 19173
subst 19061 19062 19058 19126 19174
mp 19059 19060 19175
intro 19176
mp 19055 19056 19177
intro 19178
mp 18177 3623 19179
intro 19180
gen 19181
mp 1198 3623 19182
intro 19183
dne 19184
mp 18168 3623 19185
intro 19186
gen 19187
mp 1201 3623 19188
intro 19189
dne 19190
intro 19191
gen 19192
gen 19193
gen 19194
gen 19195
mp 2225 19050 19196
intro 19197
imp 14537 89
imp 2185 19199
imp 259 19200
imp 409 19201
all 19202
all 19203
imp 15213 19201
imp 409 14560
all 19206
spec 19207 208 3623
spec 19205 1 19208
mp 15209 19209 15217
gen 19210
intro 19211
all 19205
imp 19203 19213
all 19214
imp 15227 2208
all 19216
ind 19203
mp 19217 19218 15243
imp 2192 89
imp 19220 89
imp 259 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
imp 107 2198
imp 19228 89
imp 19229 89
imp 259 19230
imp 19231 89
spec 14536 1 3623
mp 107 3623 16346
mp 2185 3623 3623
imp 453 14523
imp 19236 89
imp 19237 89
imp 259 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
spec 19241 1 3623
mp 2190 15308 3623
intro 19245
mp 19220 15171 19246
intro 19247
mp 19223 19244 19248
intro 19249
mp 19243 3623 19250
intro 19251
intro 19252
intro 19253
gen 19254
mp 2194 19235 19255
intro 19256
mp 2197 19234 19257
intro 19258
mp 19229 15171 19259
intro 19260
mp 19232 19233 19261
intro 19262
mp 19199 3623 19263
intro 19264
imp 294 14550
imp 19266 89
imp 19267 89
imp 259 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
imp 409 14620
imp 259 19274
all 19275
imp 19276 89
imp 14542 19277
imp 19278 89
imp 19279 89
imp 219 19280
imp 19281 89
imp 19282 89
imp 259 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
imp 14522 19288
imp 259 19289
imp 453 19290
spec 19291 1 3623
mp 409 19292 3623
mp 259 19293 3623
mp 2190 19294 3623
imp 393 19280
imp 19296 89
imp 19297 89
imp 259 19298
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
spec 19301 1 3623
imp 136 123
imp 405 19305
spec 140 1 3623
spec 139 5 19307
spec 19306 17 19308
mp 219 19309 3623
spec 7477 17 7486
mp 7471 19311 7488
mp 770 19312 3623
mp 405 19310 19313
mp 294 3623 19314
mp 14522 3623 3623
mp 14546 19316 3623
intro 19317
mp 14549 19315 19318
intro 19319
mp 19267 15171 19320
intro 19321
mp 19270 19304 19322
intro 19323
intro 19324
mp 14546 3623 3623
intro 19326
intro 19327
mp 14548 3623 19328
intro 19329
dne 19330
mp 14546 19325 19331
intro 19332
intro 19316
intro 19334
mp 14548 3623 19335
intro 19336
dne 19337
mp 14522 19333 19338
intro 19339
mp 14549 3623 3623
intro 19341
intro 19342
mp 14551 3623 19343
intro 19344
dne 19345
mp 14549 19340 19346
intro 19347
mp 14551 3623 15157
intro 19349
dne 19350
mp 219 19348 19351
intro 19352
mp 14552 3623 3623
intro 19354
intro 19355
mp 14554 3623 19356
intro 19357
dne 19358
mp 14552 19353 19359
intro 19360
mp 14554 3623 15173
intro 19362
dne 19363
mp 259 19361 19364
intro 19365
mp 14555 19366 3623
mp 19303 3623 19367
intro 19368
gen 19369
mp 14557 19295 19370
intro 19371
dne 19372
intro 19373
mp 2192 3623 15141
intro 19375
dne 19376
mp 2190 19374 19377
intro 19378
mp 2192 3623 15310
intro 19380
dne 19381
mp 409 19379 19382
intro 19383
mp 19220 3623 3623
intro 19385
intro 19386
mp 19222 3623 19387
intro 19388
dne 19389
mp 19220 19384 19390
intro 19391
mp 19222 3623 15173
intro 19393
dne 19394
mp 259 19392 19395
intro 19396
mp 19223 19397 3623
mp 19273 3623 19398
intro 19399
gen 19400
mp 19225 3623 19401
intro 19402
dne 19403
mp 19199 3623 19404
intro 19405
mp 19227 19265 19406
intro 19407
dne 19408
intro 19409
intro 19410
intro 19411
imp 1276 19290
spec 19413 1 3623
mp 453 19414 15391
intro 19415
gen 19416
mp 19207 19412 19417
intro 19418
gen 19419
intro 19420
gen 19421
mp 19215 19219 19422
mp 19204 19212 19423
gen 19424
gen 19425
mp 2211 19198 19426
intro 19427
imp 219 89
spec 589 1 3623
spec 588 5 19430
mp 19429 19431 3623
mp 201 3623 19432
intro 19433
dne 19434
intro 19435
gen 19436
gen 19437
mp 2153 19428 19438
intro 19439
imp 136 7321
imp 16094 19441
spec 7334 5 7335
spec 19442 5 19443
imp 2142 89
imp 541 8886
imp 1307 19446
all 19447
all 19448
all 19449
imp 2116 1276
imp 2090 19451
all 19452
all 19453
imp 558 1317
imp 541 19455
all 19456
all 19457
imp 2065 16094
imp 453 19459
imp 1967 19460
imp 19458 19461
imp 729 1276
imp 713 19463
all 19464
all 19465
* 313 720
s 19467
= 7 19468
imp 19469 89
all 19470
imp 19471 89
* 1 19468
+ 19473 5
= 753 19474
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
imp 19472 19479
imp 19480 89
imp 762 37
imp 19481 19482
imp 808 19483
imp 10598 19484
all 19485
all 19486
all 19487
imp 1317 8920
imp 19489 89
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
imp 19494 7327
imp 409 19495
imp 19488 19496
imp 19466 19497
all 19498
imp 762 1276
imp 541 19500
all 19501
all 19502
imp 713 1915
imp 1960 19504
all 19505
all 19506
all 19507
* 6 549
s 19509
= 184 19510
imp 19511 89
all 19512
imp 19513 89
* 1 19510
+ 19515 17
= 720 19516
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
imp 19514 19521
imp 19522 89
imp 19523 89
imp 1276 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 19530 2069
imp 409 19531
imp 19508 19532
imp 19503 19533
all 19534
all 19535
= 809 551
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
imp 548 19541
imp 19542 89
imp 19543 1276
imp 541 19544
all 19545
all 19546
= 2926 1743
imp 19548 89
all 19549
imp 19550 89
imp 19551 89
imp 1741 19552
imp 19553 89
= 2926 722
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
imp 719 19559
imp 19560 89
imp 19561 37
imp 19554 19562
imp 713 19563
imp 1960 19564
all 19565
all 19566
all 19567
= 753 2051
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 2049 19573
imp 19574 89
imp 19575 89
imp 1276 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
imp 19582 2069
imp 409 19583
imp 19568 19584
imp 19547 19585
all 19586
all 19587
all 19588
spec 2077 127 3623
spec 19589 17 19590
spec 19536 5 19591
spec 19499 5 19592
spec 19462 1 19593
mp 19454 19594 3623
mp 19450 19595 3623
mp 409 19596 3623
mp 19445 19597 3623
mp 7416 19444 19598
mp 12989 19599 13007
mp 7416 7417 19600
intro 19601
dne 19602
intro 19603
gen 19604
intro 19605
intro 19606
gen 19607
gen 19608
gen 19609
mp 2149 19440 19610
intro 19611
imp 762 355
imp 808 19613
all 19614
all 19615
imp 19616 89
imp 847 19617
imp 19618 89
imp 19619 89
all 19620
imp 19621 89
imp 19622 89
all 19623
imp 1913 355
imp 1617 19625
all 19626
all 19627
imp 19628 89
imp 1635 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
* 183 809
s 19638
= 7 19639
imp 19640 89
all 19641
imp 19642 89
* 1 19639
+ 19644 5
= 2926 19645
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
imp 19643 19650
imp 19651 89
imp 19652 355
imp 713 19653
all 19654
all 19655
imp 19656 89
imp 709 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
all 19665
= 900 722
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
imp 719 19671
imp 19672 89
imp 19673 355
imp 713 19674
all 19675
all 19676
imp 19677 89
imp 709 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
all 19686
all 19687
spec 745 142 3623
spec 19688 127 19689
spec 19666 17 19690
spec 19637 1 19691
= 695 2946
imp 19693 89
all 19694
imp 19695 89
imp 5003 1991
imp 19696 19697
all 19698
all 19699
all 19700
imp 3313 2034
all 19702
all 19703
= 394 348
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
imp 337 19709
imp 19710 89
imp 19711 7126
imp 5003 19712
all 19713
all 19714
= 695 3768
imp 19716 89
all 19717
imp 19718 89
= 542 647
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
imp 646 19724
imp 19725 89
= 542 673
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
imp 671 19731
imp 19732 89
imp 19733 37
imp 19726 19734
imp 5041 19735
imp 19719 19736
all 19737
all 19738
all 19739
imp 19740 11786
imp 19715 19741
imp 355 7151
imp 5041 19743
all 19744
all 19745
= 695 3804
imp 19747 89
all 19748
imp 19749 89
= 184 3804
imp 19751 89
all 19752
imp 19753 89
imp 19754 1991
imp 19750 19755
all 19756
all 19757
all 19758
= 3443 542
imp 19760 89
all 19761
imp 19762 89
imp 19759 19763
imp 19746 19764
all 19765
spec 2042 127 3623
spec 2004 591 19767
spec 19766 5 19768
spec 19742 1 19769
imp 1786 89
imp 1784 7126
imp 7142 19772
imp 19652 7151
imp 3361 19774
all 19775
spec 19776 5 3623
spec 19773 1 19777
mp 808 19778 3623
imp 19652 2116
imp 3361 19780
all 19781
all 19782
* 183 2926
s 19784
= 7 19785
imp 19786 89
all 19787
imp 19788 89
* 1 19785
+ 19790 5
= 900 19791
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 19789 19796
imp 19797 89
imp 19798 558
imp 2925 19799
all 19800
all 19801
imp 654 1784
imp 7142 19803
imp 19802 19804
* 183 900
s 19806
= 7 19807
imp 19808 89
all 19809
imp 19810 89
* 1 19807
+ 19812 5
= 3006 19813
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
imp 19811 19818
imp 19819 89
imp 19820 729
imp 3763 19821
all 19822
all 19823
imp 2116 19652
imp 3361 19825
imp 19824 19826
all 19827
* 183 3006
s 19829
= 7 19830
imp 19831 89
all 19832
imp 19833 89
* 1 19830
+ 19835 5
= 3958 19836
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
imp 19834 19841
imp 19842 89
imp 19843 762
imp 541 19844
all 19845
all 19846
imp 558 19798
imp 770 19848
imp 19847 19849
all 19850
all 19851
* 183 3958
s 19853
= 7 19854
imp 19855 89
all 19856
imp 19857 89
* 1 19854
+ 19859 5
= 4066 19860
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
imp 19858 19865
imp 19866 89
imp 19867 19543
imp 541 19868
all 19869
all 19870
imp 8936 19820
imp 770 19872
imp 19871 19873
all 19874
all 19875
all 19876
* 183 4066
s 19878
= 7 19879
imp 19880 89
all 19881
imp 19882 89
* 1 19879
+ 19884 5
= 4149 19885
imp 19886 89
all 19887
imp 19888 89
imp 19889 89
imp 19883 19890
imp 19891 89
imp 19892 558
imp 541 19893
all 19894
all 19895
imp 777 19843
imp 770 19897
imp 19896 19898
all 19899
all 19900
all 19901
all 19902
= 9360 755
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 752 19908
imp 19909 89
imp 19910 558
imp 541 19911
all 19912
all 19913
= 4066 551
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
imp 548 19919
imp 19920 89
imp 777 19921
imp 770 19922
imp 19914 19923
all 19924
all 19925
all 19926
all 19927
all 19928
spec 786 720 3623
spec 19929 549 19930
spec 19903 127 19931
spec 19877 17 19932
spec 19852 542 19933
spec 19828 5 19934
spec 19805 1 19935
mp 19783 19936 3623
mp 808 19937 3623
mp 355 19938 3623
mp 762 19779 19939
intro 19940
= 25 549
imp 19942 89
all 19943
imp 19944 89
imp 1325 7321
imp 136 19946
spec 225 5 3623
spec 19947 542 19948
spec 15387 542 15388
mp 3313 19950 3623
mp 19945 19949 19951
mp 19771 19952 3623
mp 808 19941 19953
mp 2033 3623 19954
intro 19955
* 3309 127
s 19957
= 3484 19958
imp 19959 89
all 19960
imp 19961 89
* 1 19958
+ 19963 394
= 142 19964
imp 19965 89
all 19966
imp 19967 89
imp 19968 89
imp 19962 19969
imp 19970 89
= 7 19958
imp 19972 89
all 19973
imp 19974 89
+ 19963 5
= 142 19976
imp 19977 89
all 19978
imp 19979 89
imp 19980 89
imp 19975 19981
imp 19982 89
* 2946 142
s 19984
= 184 19985
imp 19986 89
all 19987
imp 19988 89
* 1 19985
+ 19990 17
= 394 19991
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 19989 19996
imp 19997 89
= 7 19985
imp 19999 89
all 20000
imp 20001 89
+ 19990 5
= 394 20003
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
imp 20002 20008
imp 20009 89
imp 20010 119
imp 19998 20011
* 3768 394
s 20013
= 184 20014
imp 20015 89
all 20016
imp 20017 89
* 1 20014
+ 20019 17
= 542 20020
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
imp 20018 20025
imp 20026 89
= 7 20014
imp 20028 89
all 20029
imp 20030 89
+ 20019 5
= 542 20032
imp 20033 89
all 20034
imp 20035 89
imp 20036 89
imp 20031 20037
imp 20038 89
imp 20039 119
imp 20027 20040
all 20041
= 184 1922
imp 20043 89
all 20044
imp 20045 89
+ 1927 17
= 549 20047
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
imp 20046 20052
imp 20053 89
imp 1935 119
imp 20054 20055
all 20056
all 20057
= 720 492
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
imp 490 20063
imp 20064 89
= 720 647
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
imp 646 20070
imp 20071 89
imp 20072 119
imp 20065 20073
all 20074
all 20075
all 20076
spec 660 127 3623
spec 20077 17 20078
spec 20058 542 20079
spec 20042 1 20080
spec 20012 142 20081
subst 2136 5 542 3623 3623
mp 19983 20082 20083
mp 19971 20084 3623
subst 1698 1 142 20085 5198
subst 7126 142 1 20086 3623
mp 2033 3623 20087
intro 20088
mp 19771 19956 20089
intro 20090
dne 20091
intro 20092
intro 20093
gen 20094
gen 20095
mp 19704 19770 20096
= 17 549
imp 20098 89
= 5 549
imp 20100 89
* 591 809
s 20102
= 7 20103
imp 20104 89
all 20105
imp 20106 89
* 1 20103
+ 20108 5
= 2926 20109
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
imp 20107 20114
imp 20115 89
* 313 809
s 20117
= 7 20118
imp 20119 89
all 20120
imp 20121 89
* 1 20118
+ 20123 5
= 2926 20124
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
imp 20122 20129
imp 20130 89
imp 20131 3096
imp 20116 20132
imp 7167 20133
imp 9165 20134
* 593 2926
s 20136
= 7 20137
imp 20138 89
all 20139
imp 20140 89
* 1 20137
+ 20142 5
= 900 20143
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
imp 20141 20148
imp 20149 89
= 142 5
imp 19798 20151
imp 20150 20152
imp 2925 20153
imp 9450 20154
all 20155
= 695 2926
imp 20157 89
all 20158
imp 20159 89
* 313 900
s 20161
= 7 20162
imp 20163 89
all 20164
imp 20165 89
* 1 20162
+ 20167 5
= 3006 20168
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
imp 20166 20173
imp 20174 89
imp 19820 37
imp 20175 20176
imp 3763 20177
imp 20160 20178
all 20179
all 20180
spec 20181 17 3623
spec 20156 5 20182
spec 20135 1 20183
mp 7142 20184 3623
mp 1617 20185 3623
* 591 394
s 20187
= 7 20188
imp 20189 89
all 20190
imp 20191 89
* 1 20188
+ 20193 5
= 542 20194
imp 20195 89
all 20196
imp 20197 89
imp 20198 89
imp 20192 20199
imp 20200 89
imp 20201 20116
imp 9165 20202
imp 19824 20203
imp 3799 19844
all 20205
all 20206
imp 2925 19848
imp 20207 20208
all 20209
imp 19867 1913
imp 541 20211
all 20212
all 20213
imp 729 19820
imp 770 20215
imp 20214 20216
all 20217
all 20218
= 2926 551
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
imp 548 20224
imp 20225 89
imp 19892 20226
imp 541 20227
all 20228
all 20229
= 753 673
imp 20231 89
all 20232
imp 20233 89
imp 20234 89
imp 671 20235
imp 20236 89
imp 20237 19843
imp 770 20238
imp 20230 20239
all 20240
all 20241
all 20242
* 183 4149
s 20244
= 7 20245
imp 20246 89
all 20247
imp 20248 89
* 1 20245
+ 20250 5
= 9360 20251
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
imp 20249 20256
imp 20257 89
imp 20258 558
imp 541 20259
all 20260
all 20261
imp 777 19867
imp 770 20263
imp 20262 20264
all 20265
all 20266
all 20267
all 20268
= 9466 755
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
imp 752 20274
imp 20275 89
imp 20276 558
imp 541 20277
all 20278
all 20279
= 4149 551
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
imp 548 20285
imp 20286 89
imp 777 20287
imp 770 20288
imp 20280 20289
all 20290
all 20291
all 20292
all 20293
all 20294
spec 786 753 3623
spec 20295 720 20296
spec 20269 142 20297
spec 20243 127 20298
spec 20219 549 20299
spec 20210 17 20300
spec 20204 1 20301
mp 19802 20302 3623
mp 7142 20303 3623
mp 654 20304 3623
mp 1784 20186 20305
imp 2103 20131
imp 7167 20307
imp 19824 20308
spec 20210 5 20300
spec 20309 1 20310
mp 19802 20311 3623
mp 1617 20312 3623
mp 777 20313 3623
mp 1913 20306 20314
intro 20315
= 25 720
imp 20317 89
all 20318
imp 20319 89
spec 19947 549 19948
spec 15387 549 15388
mp 5003 20322 3623
mp 20320 20321 20323
mp 20101 20324 3623
mp 1617 20316 20325
mp 37 3623 20326
intro 20327
* 6 809
s 20329
= 3443 20330
imp 20331 89
all 20332
imp 20333 89
* 1 20330
+ 20335 549
= 2926 20336
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
imp 20334 20341
imp 20342 89
imp 20343 89
imp 1985 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
= 3365 1771
imp 20350 89
all 20351
imp 20352 89
+ 1776 542
= 809 20354
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 20353 20359
imp 20360 89
imp 20361 89
imp 7142 20362
imp 20363 89
spec 20347 17 3623
mp 7142 3623 3623
= 3365 19985
imp 20367 89
all 20368
imp 20369 89
+ 19990 542
= 394 20371
imp 20372 89
all 20373
imp 20374 89
imp 20375 89
imp 20370 20376
imp 20377 89
* 3804 542
s 20379
= 184 20380
imp 20381 89
all 20382
imp 20383 89
* 1 20380
+ 20385 17
= 549 20386
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
imp 20384 20391
imp 20392 89
= 7 20380
imp 20394 89
all 20395
imp 20396 89
+ 20385 5
= 549 20398
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
imp 20397 20403
imp 20404 89
imp 20405 119
imp 20393 20406
all 20407
imp 1750 119
imp 9319 20409
all 20410
all 20411
= 753 492
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
imp 490 20417
imp 20418 89
= 753 647
imp 20420 89
all 20421
imp 20422 89
imp 20423 89
imp 646 20424
imp 20425 89
imp 20426 119
imp 20419 20427
all 20428
all 20429
all 20430
spec 660 142 3623
spec 20431 127 20432
spec 20412 549 20433
spec 20408 1 20434
spec 20041 394 20435
subst 2058 5 549 3623 3623
mp 20010 20436 20437
mp 20378 20438 3623
subst 20116 1 394 20439 20305
mp 20361 20366 20440
intro 20441
mp 20364 20365 20442
intro 20443
mp 20349 3623 20444
intro 20445
dne 20446
mp 37 3623 20447
intro 20448
mp 20101 20328 20449
intro 20450
dne 20451
intro 20452
= 128 720
imp 20454 89
all 20455
imp 20456 89
spec 11750 549 11751
= 592 6
imp 20459 89
all 20460
imp 20461 89
imp 20462 665
spec 282 17 3623
spec 20463 549 20464
mp 19696 20465 3623
mp 20457 20458 20466
mp 20099 20467 3623
mp 7142 20453 20468
mp 37 3623 20469
intro 20470
= 3365 1900
imp 20472 89
all 20473
imp 20474 89
+ 1905 542
= 809 20476
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
imp 20475 20481
imp 20482 89
imp 20483 89
imp 1617 20484
imp 20485 89
spec 20347 5 3623
subst 2058 17 549 3623 3623
mp 20010 20436 20488
mp 20378 20489 3623
subst 20131 1 394 20490 20314
mp 20483 9110 20491
intro 20492
mp 20486 20487 20493
intro 20494
mp 20349 3623 20495
intro 20496
dne 20497
intro 20498
mp 1617 20499 20325
mp 37 3623 20500
intro 20501
subst 1125 5 549 3623 5249
subst 3705 549 5 20503 3623
mp 37 3623 20504
intro 20505
mp 20101 20502 20506
intro 20507
dne 20508
mp 37 3623 20509
intro 20510
mp 20099 20471 20511
intro 20512
dne 20513
intro 20514
intro 20515
intro 20516
intro 20517
gen 20518
gen 20519
gen 20520
mp 19701 20097 20521
intro 20522
mp 19616 3623 3623
intro 20524
intro 20525
mp 19618 3623 20526
intro 20527
dne 20528
mp 19616 20523 20529
intro 20530
mp 847 3623 3623
intro 20532
intro 20533
mp 19618 3623 20534
intro 20535
dne 20536
mp 847 20531 20537
intro 20538
mp 19619 20539 3623
mp 16637 3623 20540
intro 20541
gen 20542
mp 19621 3623 20543
intro 20544
dne 20545
mp 2492 3623 20546
intro 20547
gen 20548
mp 19624 19692 20549
intro 20550
dne 20551
intro 20552
intro 20553
intro 20554
intro 20555
gen 20556
gen 20557
gen 20558
gen 20559
gen 20560
mp 2078 19612 20561
intro 20562
imp 541 2010
all 20564
all 20565
imp 1996 13093
imp 20566 20567
all 20568
all 20569
all 20570
imp 2042 20571
all 20572
imp 355 15227
imp 541 20574
all 20575
all 20576
= 128 0
imp 20578 89
all 20579
imp 20580 89
imp 1996 20581
imp 20577 20582
all 20583
all 20584
all 20585
ind 2042
= 7 16270
imp 20588 89
all 20589
imp 20590 89
* 1 16270
+ 20592 5
= 127 20593
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
imp 20591 20598
imp 20599 89
imp 20600 89
all 20601
imp 19711 89
all 20603
imp 20604 89
all 20605
spec 365 5 3623
spec 20606 1 20607
spec 363 0 20608
= 143 0
imp 20610 89
all 20611
imp 20612 89
= 7 16307
imp 20614 89
all 20615
imp 20616 89
* 1 16307
+ 20618 5
= 142 20619
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
imp 20617 20624
imp 20625 89
imp 20626 15227
imp 3471 20627
imp 777 15227
imp 713 20629
all 20630
spec 20631 0 3623
spec 20628 1 20632
mp 389 20633 7091
mp 20600 20634 3623
mp 15227 15235 20635
mp 112 20636 15237
mp 195 15231 20637
intro 20638
dne 20639
mp 20613 3623 20640
intro 20641
gen 20642
mp 20602 20609 20643
intro 20644
dne 20645
mp 20581 3623 20646
intro 20647
spec 112 0 3623
subst 1155 0 17 4897 20649
mp 20581 3623 20650
intro 20651
mp 2842 20648 20652
intro 20653
dne 20654
intro 20655
intro 20656
gen 20657
gen 20658
gen 20659
mp 20586 20587 20660
= 127 208
imp 20662 89
all 20663
spec 213 17 3623
mp 2842 20665 3623
= 143 593
imp 20667 89
all 20668
imp 20669 89
= 8 1042
imp 20671 89
all 20672
imp 20673 89
subst 1936 127 208 3623 10646
= 184 591
imp 20676 89
all 20677
imp 20678 89
imp 20679 2118
imp 2022 20680
all 20681
all 20682
all 20683
imp 777 6265
imp 616 20685
all 20686
all 20687
= 7 809
imp 20689 89
all 20690
imp 20691 89
imp 355 20692
imp 541 20693
all 20694
all 20695
imp 1996 20457
imp 20696 20697
all 20698
all 20699
all 20700
= 7 2926
imp 20702 89
all 20703
imp 20704 89
imp 355 20705
imp 541 20706
all 20707
all 20708
= 128 753
imp 20710 89
all 20711
imp 20712 89
imp 1996 20713
imp 20709 20714
all 20715
all 20716
all 20717
= 542 348
imp 20719 89
all 20720
imp 20721 89
imp 20722 89
imp 337 20723
imp 20724 89
= 7 2946
imp 20726 89
all 20727
imp 20728 89
imp 20725 20729
imp 20679 20730
all 20731
all 20732
= 695 593
imp 20734 89
all 20735
imp 20736 89
= 549 647
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
imp 646 20742
imp 20743 89
= 549 673
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 671 20749
imp 20750 89
imp 20751 37
imp 20744 20752
imp 1886 20753
imp 20737 20754
all 20755
all 20756
all 20757
imp 20758 1046
imp 20733 20759
imp 20718 20760
= 7 900
imp 20762 89
all 20763
imp 20764 89
imp 355 20765
imp 541 20766
all 20767
all 20768
= 128 809
imp 20770 89
all 20771
imp 20772 89
imp 1996 20773
imp 20769 20774
all 20775
all 20776
all 20777
= 7 3768
imp 20779 89
all 20780
imp 20781 89
imp 355 20782
imp 1886 20783
all 20784
all 20785
imp 2018 11073
imp 20786 20787
imp 20778 20788
all 20789
= 7 3006
imp 20791 89
all 20792
imp 20793 89
imp 355 20794
imp 541 20795
all 20796
all 20797
= 128 2926
imp 20799 89
all 20800
imp 20801 89
imp 1996 20802
imp 20798 20803
all 20804
all 20805
all 20806
= 7 3804
imp 20808 89
all 20809
imp 20810 89
imp 355 20811
imp 1886 20812
all 20813
all 20814
imp 2018 19696
imp 20815 20816
imp 20807 20817
all 20818
all 20819
spec 2028 142 3623
spec 20820 1 20821
spec 20790 17 20822
spec 20761 5 20823
mp 20701 20824 3623
imp 2116 20729
imp 770 20826
all 20827
all 20828
subst 20829 127 208 3623 3623
mp 20688 20825 20830
imp 2090 8886
imp 2086 20832
all 20833
all 20834
all 20835
subst 20836 127 208 3623 3623
mp 20684 20831 20837
subst 20674 208 127 20675 20838
mp 20670 3623 20839
intro 20840
gen 20841
mp 20664 20666 20842
intro 20843
dne 20844
mp 13093 3623 20845
intro 20846
= 8 593
imp 20848 89
all 20849
imp 20850 89
spec 112 313 3623
subst 20851 0 17 4897 20852
mp 13093 3623 20853
intro 20854
mp 2842 20847 20855
intro 20856
dne 20857
intro 20858
intro 20859
gen 20860
gen 20861
gen 20862
intro 20863
gen 20864
mp 20573 20661 20865
mp 2043 20563 20866
intro 20867
s 16160
= 7 20869
imp 20870 89
all 20871
imp 20872 89
* 1 20869
+ 20874 5
= 127 20875
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
imp 20873 20880
imp 20881 89
imp 20882 89
all 20883
spec 363 17 20608
= 1 753
= 5 394
imp 20886 20887
imp 20886 89
imp 20889 119
imp 20890 89
imp 20888 20891
imp 20892 89
imp 20893 89
imp 1750 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 355 20899
imp 1617 20900
all 20901
all 20902
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
all 20907
= 1 809
imp 20909 1786
imp 20909 89
imp 20911 119
imp 20912 89
imp 20910 20913
imp 20914 89
imp 20915 89
imp 19481 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 355 20921
imp 541 20922
all 20923
all 20924
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
= 1 2926
imp 20932 1786
imp 20932 89
imp 20934 119
imp 20935 89
imp 20933 20936
imp 20937 89
imp 20938 89
imp 1784 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
imp 355 20944
imp 541 20945
all 20946
all 20947
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
all 20954
imp 20131 1793
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
imp 355 20960
imp 541 20961
all 20962
all 20963
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
all 20970
all 20971
= 900 1777
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
imp 1775 20977
imp 20978 89
imp 20979 1793
imp 20980 89
imp 20981 89
all 20982
imp 20983 89
imp 355 20984
imp 541 20985
all 20986
all 20987
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
all 20992
imp 20993 89
all 20994
all 20995
all 20996
spec 1832 17 3623
spec 20997 5 20998
spec 20972 142 20999
spec 20955 1 21000
spec 20931 127 21001
= 3484 1042
imp 21003 89
all 21004
imp 21005 89
= 3365 3309
imp 21007 89
all 21008
imp 21009 89
imp 1617 1986
all 21011
all 21012
imp 3361 1991
imp 7167 21014
all 21015
all 21016
all 21017
imp 21018 89
imp 21013 21019
imp 21020 89
= 3443 6
imp 21022 89
all 21023
imp 21024 89
imp 11336 21025
spec 190 394 3623
spec 21026 542 21027
imp 19711 20692
imp 3361 21029
all 21030
all 21031
imp 2925 19735
imp 9293 21033
all 21034
all 21035
all 21036
imp 21037 11853
imp 21032 21038
imp 2925 20706
all 21040
all 21041
imp 3763 1991
imp 20160 21043
all 21044
all 21045
all 21046
= 3920 753
imp 21048 89
all 21049
imp 21050 89
imp 21047 21051
imp 21042 21052
all 21053
spec 20777 394 3623
spec 21054 5 21055
spec 21039 1 21056
mp 21013 21057 3623
mp 21018 21058 3623
mp 11849 21028 21059
intro 21060
mp 21018 3623 3623
intro 21062
intro 21063
mp 21020 3623 21064
intro 21065
dne 21066
mp 21018 21061 21067
intro 21068
mp 21013 3623 3623
intro 21070
intro 21071
mp 21020 3623 21072
intro 21073
dne 21074
mp 21013 21069 21075
intro 21076
* 1042 142
s 21078
= 695 21079
imp 21080 89
all 21081
imp 21082 89
* 1 21079
+ 21084 127
= 394 21085
imp 21086 89
all 21087
imp 21088 89
imp 21089 89
imp 21083 21090
imp 21091 89
imp 5041 1962
imp 19719 21093
all 21094
all 21095
all 21096
imp 558 20782
imp 5003 21098
all 21099
all 21100
imp 729 20811
imp 5041 21102
all 21103
all 21104
imp 19754 19483
imp 19750 21106
all 21107
all 21108
all 21109
* 3309 394
s 21111
= 7 21112
imp 21113 89
all 21114
imp 21115 89
* 1 21112
+ 21117 5
= 542 21118
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
imp 21116 21123
imp 21124 89
imp 20909 1844
imp 21126 20913
imp 21127 89
imp 21128 89
imp 19481 21129
imp 21130 89
imp 21131 89
all 21132
imp 21133 89
imp 777 21134
imp 3361 21135
all 21136
all 21137
imp 777 20692
imp 3361 21139
all 21140
all 21141
imp 2925 2118
imp 9293 21143
all 21144
all 21145
all 21146
imp 21147 89
imp 21142 21148
imp 21149 89
imp 21138 21150
imp 21125 21151
imp 21110 21152
imp 21105 21153
imp 19754 1891
all 21155
all 21156
= 695 3886
imp 21158 89
all 21159
imp 21160 89
= 184 3886
imp 21162 89
all 21163
imp 21164 89
imp 21165 1915
imp 21161 21166
all 21167
all 21168
all 21169
* 2946 542
s 21171
= 7 21172
imp 21173 89
all 21174
imp 21175 89
* 1 21172
+ 21177 5
= 549 21178
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
imp 21176 21183
imp 21184 89
imp 2116 1948
imp 2925 21186
all 21187
all 21188
imp 2925 19451
all 21190
all 21191
imp 3763 8886
imp 20160 21193
all 21194
all 21195
all 21196
imp 21197 89
imp 21192 21198
imp 21199 89
imp 21189 21200
imp 21185 21201
imp 21170 21202
imp 21157 21203
all 21204
imp 1913 1890
imp 1886 21206
all 21207
all 21208
imp 19652 37
imp 20131 21210
imp 1046 21211
imp 1898 21212
all 21213
all 21214
all 21215
imp 20131 1943
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
imp 558 21221
imp 541 21222
all 21223
all 21224
imp 21225 1970
imp 1750 21226
imp 21216 21227
imp 21209 21228
all 21229
all 21230
imp 19652 1890
imp 1886 21232
all 21233
all 21234
* 313 2926
s 21236
= 7 21237
imp 21238 89
all 21239
imp 21240 89
* 1 21237
+ 21242 5
= 900 21243
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
imp 21241 21248
imp 21249 89
imp 19798 37
imp 21250 21251
imp 1046 21252
imp 1898 21253
all 21254
all 21255
all 21256
= 720 551
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
imp 548 21262
imp 21263 89
imp 21250 1943
imp 21265 89
imp 21266 89
all 21267
imp 21268 89
imp 21264 21269
imp 541 21270
all 21271
all 21272
imp 21264 1276
imp 541 21274
all 21275
all 21276
= 753 1743
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 1741 21282
imp 21283 89
= 753 722
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
imp 719 21289
imp 21290 89
imp 21291 37
imp 21284 21292
imp 713 21293
imp 1960 21294
all 21295
all 21296
all 21297
imp 21298 89
imp 21277 21299
imp 21300 89
imp 21273 21301
imp 19481 21302
imp 21257 21303
imp 21235 21304
all 21305
all 21306
all 21307
imp 19798 1890
imp 1886 21309
all 21310
all 21311
imp 1046 20177
imp 1898 21313
all 21314
all 21315
all 21316
imp 20175 1943
imp 21318 89
imp 21319 89
all 21320
imp 21321 89
imp 558 21322
imp 541 21323
all 21324
all 21325
imp 21326 1970
imp 1784 21327
imp 21317 21328
imp 21312 21329
all 21330
all 21331
all 21332
all 21333
= 3006 755
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
imp 752 21339
imp 21340 89
imp 21341 1890
imp 1886 21342
all 21343
all 21344
= 3958 1777
imp 21346 89
all 21347
imp 21348 89
imp 21349 89
imp 1775 21350
imp 21351 89
= 3958 1906
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
imp 1904 21357
imp 21358 89
imp 21359 37
imp 21352 21360
imp 1046 21361
imp 1898 21362
all 21363
all 21364
all 21365
= 2926 1928
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
imp 1926 21371
imp 21372 89
imp 21352 1943
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 558 21378
imp 541 21379
all 21380
all 21381
imp 21382 1970
imp 21373 21383
imp 21366 21384
imp 21345 21385
all 21386
all 21387
all 21388
all 21389
all 21390
spec 1980 142 3623
spec 21391 127 21392
spec 21334 5 21393
spec 21308 1 21394
spec 21231 394 21395
spec 21205 542 21396
spec 21154 17 21397
mp 21101 21398 3623
mp 21097 21399 3623
mp 21092 21400 3623
mp 20903 21401 3623
mp 21021 21077 21402
mp 21010 3623 21403
intro 21404
gen 21405
mp 20905 3623 21406
intro 21407
dne 21408
mp 21006 3623 21409
intro 21410
gen 21411
mp 20908 21002 21412
intro 21413
dne 21414
mp 597 3623 21415
intro 21416
gen 21417
mp 20884 20885 21418
intro 21419
dne 21420
intro 21421
intro 21422
intro 21423
gen 21424
gen 21425
gen 21426
gen 21427
mp 2029 20868 21428
intro 21429
imp 20116 1759
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 1750 21435
imp 1960 21436
imp 8479 20887
imp 8479 89
imp 21439 119
imp 21440 89
imp 21438 21441
imp 21442 89
imp 21443 89
imp 21250 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 762 21449
imp 808 21450
all 21451
spec 21452 5 3623
spec 21437 1 21453
mp 541 21454 3623
mp 558 21455 3623
imp 1105 89
= 3475 542
imp 21458 89
all 21459
imp 21460 89
imp 20887 1936
imp 20887 89
imp 21463 1698
imp 21464 89
imp 21462 21465
imp 21466 89
imp 21467 2033
imp 1869 21468
imp 3638 21469
imp 21461 21470
imp 1786 1751
imp 19771 1698
imp 21473 89
imp 21472 21474
imp 21475 89
imp 21476 7126
imp 21463 21477
imp 19945 21478
imp 11849 21479
all 21480
imp 20100 1125
imp 20101 1698
imp 21483 89
imp 21482 21484
imp 21485 89
imp 21486 7151
imp 1843 21487
imp 20320 21488
imp 20457 21489
all 21490
all 21491
spec 1857 142 3623
spec 21492 127 21493
spec 21481 1 21494
spec 21471 5 21495
= 3484 6
imp 21497 89
all 21498
imp 21499 89
imp 21500 6829
spec 282 127 3623
spec 21501 142 21502
* 1042 753
s 21504
= 592 21505
imp 21506 89
all 21507
imp 21508 89
* 1 21505
+ 21510 142
= 809 21511
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
imp 21509 21516
imp 21517 89
= 3443 3309
imp 21519 89
all 21520
imp 21521 89
* 3309 809
s 21523
= 7 21524
imp 21525 89
all 21526
imp 21527 89
* 1 21524
+ 21529 5
= 2926 21530
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
imp 21528 21535
imp 21536 89
imp 21537 2009
imp 21522 21538
imp 19798 6265
imp 5003 21540
all 21541
spec 21542 394 3623
spec 21539 127 21543
spec 107 593 3623
mp 6248 21544 21545
mp 21518 21546 3623
mp 597 21503 21547
mp 8692 21496 21548
= 7 593
imp 21550 89
all 21551
imp 21552 89
spec 281 142 13088
= 592 3309
imp 21555 89
all 21556
imp 21557 89
imp 20116 2009
imp 21558 21559
spec 21542 17 3623
spec 21560 1 21561
imp 11336 7331
imp 7116 21563
spec 15696 394 15697
spec 21564 593 21565
mp 1960 21566 3623
mp 11322 21567 11880
mp 1898 21562 21568
mp 1784 21569 3623
mp 21553 21554 21570
mp 6832 21549 21571
= 17 394
spec 7663 394 7664
mp 1960 21574 3623
= 592 1771
imp 21576 89
all 21577
imp 21578 89
+ 1776 142
= 809 21580
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 21579 21585
imp 21586 89
= 127 542
imp 21537 21588
imp 20116 21589
imp 21522 21590
imp 21558 21591
= 3484 2946
imp 21593 89
all 21594
imp 21595 89
imp 5003 20153
imp 21596 21597
all 21598
imp 5041 20177
imp 19719 21600
all 21601
all 21602
spec 21603 17 3623
spec 21599 394 21604
spec 21592 127 21605
mp 1898 21606 21568
mp 6248 21607 21545
subst 20116 1 127 3623 3623
mp 21587 21608 21609
mp 21518 21610 3623
mp 21573 21575 21611
intro 21612
mp 21457 21572 21613
mp 1942 21614 3623
intro 21615
mp 1942 3623 3623
intro 21617
intro 21618
mp 1944 3623 21619
intro 21620
dne 21621
mp 1942 21616 21622
intro 21623
mp 1784 3623 3623
intro 21625
intro 21626
mp 1944 3623 21627
intro 21628
dne 21629
mp 1784 21624 21630
intro 21631
mp 1945 21632 3623
mp 541 3623 21633
intro 21634
gen 21635
mp 1947 21456 21636
intro 21637
dne 21638
intro 21639
intro 21640
gen 21641
gen 21642
mp 1956 3623 21643
imp 20150 21444
imp 21645 89
imp 21646 89
all 21647
imp 21648 89
imp 9338 21649
imp 7116 21650
imp 20175 1793
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
imp 1913 21656
imp 1617 21657
all 21658
spec 21659 17 3623
spec 21651 1 21660
mp 1960 21661 3623
mp 1750 21662 3623
* 591 2926
s 21664
= 7 21665
imp 21666 89
all 21667
imp 21668 89
* 1 21665
+ 21670 5
= 900 21671
imp 21672 89
all 21673
imp 21674 89
imp 21675 89
imp 21669 21676
imp 21677 89
imp 8479 21573
imp 21439 1324
imp 21680 89
imp 21679 21681
imp 21682 89
imp 21683 89
imp 21678 21684
imp 21685 89
imp 21686 89
all 21687
= 184 19468
imp 21689 89
all 21690
imp 21691 89
+ 19473 17
= 753 21693
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
imp 21692 21698
imp 21699 89
= 592 720
imp 21701 89
all 21702
imp 21703 89
* 591 753
s 21705
= 7 21706
imp 21707 89
all 21708
imp 21709 89
* 1 21706
+ 21711 5
= 809 21712
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
imp 21710 21717
imp 21718 89
* 593 900
s 21720
= 7 21721
imp 21722 89
all 21723
imp 21724 89
* 1 21721
+ 21726 5
= 3006 21727
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
imp 21725 21732
imp 21733 89
imp 21734 1793
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
imp 21719 21739
imp 21704 21740
* 313 3006
s 21742
= 7 21743
imp 21744 89
all 21745
imp 21746 89
* 1 21743
+ 21748 5
= 3958 21749
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
imp 21747 21754
imp 21755 89
= 1 720
imp 21757 20100
imp 21757 89
imp 21759 119
imp 21760 89
imp 21758 21761
imp 21762 89
imp 21763 89
imp 21756 21764
imp 21765 89
imp 21766 89
all 21767
imp 21768 89
imp 19652 21769
imp 3361 21770
all 21771
spec 21772 17 3623
spec 21741 5 21773
mp 10598 21774 3623
mp 21700 21775 3623
= 592 2946
imp 21777 89
all 21778
imp 21779 89
= 3365 3768
imp 21781 89
all 21782
imp 21783 89
= 3484 3768
imp 21785 89
all 21786
imp 21787 89
* 1042 900
s 21789
= 7 21790
imp 21791 89
all 21792
imp 21793 89
* 1 21790
+ 21795 5
= 3006 21796
imp 21797 89
all 21798
imp 21799 89
imp 21800 89
imp 21794 21801
imp 21802 89
imp 21734 9694
imp 21803 21804
imp 21788 21805
imp 21784 21806
= 3443 3804
imp 21808 89
all 21809
imp 21810 89
* 3309 3006
s 21812
= 7 21813
imp 21814 89
all 21815
imp 21816 89
* 1 21813
+ 21818 5
= 3958 21819
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
imp 21817 21824
imp 21825 89
imp 19843 7157
imp 21826 21827
imp 19754 21828
imp 21811 21829
all 21830
* 313 3958
s 21832
= 7 21833
imp 21834 89
all 21835
imp 21836 89
* 1 21833
+ 21838 5
= 4066 21839
imp 21840 89
all 21841
imp 21842 89
imp 21843 89
imp 21837 21844
imp 21845 89
imp 19867 37
imp 21846 21847
imp 21165 21848
imp 21161 21849
all 21850
all 21851
spec 21852 142 3623
spec 21831 127 21853
spec 21807 1 21854
= 3920 2946
imp 21856 89
all 21857
imp 21858 89
= 3484 720
imp 21860 89
all 21861
imp 21862 89
= 3365 753
imp 21864 89
all 21865
imp 21866 89
= 4002 5
imp 21868 89
all 21869
imp 21870 89
imp 21871 11044
imp 21867 21872
= 3443 17
imp 21874 89
all 21875
imp 21876 89
imp 123 11077
imp 21877 21878
all 21879
spec 140 591 3623
spec 21880 549 21881
spec 21873 3309 21882
mp 21863 21883 3623
spec 117 549 3623
mp 21859 21884 21885
mp 21596 21855 21886
= 3484 753
imp 21888 89
all 21889
imp 21890 89
imp 21871 11756
imp 21891 21892
spec 15615 549 15617
spec 21893 3309 21894
mp 21704 21895 3623
mp 21859 21896 21885
mp 21780 21887 21897
imp 1786 21573
imp 19771 37
imp 21900 89
imp 21899 21901
imp 21902 89
= 17 542
imp 21904 89
imp 20098 8479
imp 20099 1125
imp 21907 89
imp 21906 21908
imp 21909 89
imp 20100 8479
imp 21911 21484
imp 21912 89
imp 21913 37
imp 21910 21914
imp 19771 21915
imp 21905 21916
= 127 549
imp 21918 89
= 127 720
imp 21920 1785
imp 21920 89
imp 21922 1105
imp 21923 89
imp 21921 21924
imp 21925 89
= 5 720
imp 21927 1785
imp 21927 89
imp 21929 1698
imp 21930 89
imp 21928 21931
imp 21932 89
imp 21933 1323
imp 21926 21934
imp 20101 21935
imp 21919 21936
all 21937
= 17 720
imp 21939 89
= 17 753
imp 21941 21757
imp 21941 89
imp 21943 1125
imp 21944 89
imp 21942 21945
imp 21946 89
= 5 753
imp 21948 21757
imp 21948 89
imp 21950 1698
imp 21951 89
imp 21949 21952
imp 21953 89
imp 21954 37
imp 21947 21955
imp 21929 21956
imp 21940 21957
all 21958
all 21959
= 17 809
imp 21961 1105
imp 21961 89
imp 21963 1125
imp 21964 89
imp 21962 21965
imp 21966 89
= 5 809
imp 21968 1105
imp 21968 89
imp 21970 1698
imp 21971 89
imp 21969 21972
imp 21973 89
imp 21974 37
imp 21967 21975
imp 1846 21976
imp 1860 21977
all 21978
all 21979
all 21980
spec 1881 542 3623
spec 21981 394 21982
spec 21960 5 21983
spec 21938 1 21984
spec 21917 17 21985
= 142 549
spec 11046 549 11047
mp 21863 21988 3623
* 2946 2926
s 21990
= 3365 21991
imp 21992 89
all 21993
imp 21994 89
* 1 21991
+ 21996 542
= 900 21997
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
imp 21995 22002
imp 22003 89
= 3365 20137
imp 22005 89
all 22006
imp 22007 89
+ 20142 542
= 900 22009
imp 22010 89
all 22011
imp 22012 89
imp 22013 89
imp 22008 22014
imp 22015 89
= 3767 2946
imp 22017 89
all 22018
imp 22019 89
= 3803 3768
imp 22021 89
all 22022
imp 22023 89
* 3768 900
s 22025
= 7 22026
imp 22027 89
all 22028
imp 22029 89
* 1 22026
+ 22031 5
= 3006 22032
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
imp 22030 22037
imp 22038 89
= 394 720
imp 22039 22040
imp 21803 22041
imp 22024 22042
imp 21784 22043
spec 21831 549 21853
spec 22044 394 22045
mp 21596 22046 21886
spec 107 3309 3623
mp 22020 22047 22048
subst 21803 5 394 3623 3623
mp 22016 22049 22050
mp 22004 22051 3623
mp 21987 21989 22052
intro 22053
mp 21463 21986 22054
imp 4267 89
imp 11756 22056
spec 204 127 3623
spec 22057 549 22058
mp 21704 22059 3623
= 3365 21665
imp 22061 89
all 22062
imp 22063 89
+ 21670 542
= 900 22065
imp 22066 89
all 22067
imp 22068 89
imp 22069 89
imp 22064 22070
imp 22071 89
= 142 720
imp 22039 22073
imp 21734 22074
imp 22024 22075
imp 21788 22076
= 3365 3804
imp 22078 89
all 22079
imp 22080 89
* 1042 3006
s 22082
= 7 22083
imp 22084 89
all 22085
imp 22086 89
* 1 22083
+ 22088 5
= 3958 22089
imp 22090 89
all 22091
imp 22092 89
imp 22093 89
imp 22087 22094
imp 22095 89
imp 19843 7132
imp 22096 22097
imp 19754 22098
imp 22081 22099
all 22100
spec 21852 127 3623
spec 22101 549 22102
spec 22077 394 22103
mp 21780 22104 21897
mp 22020 22105 22048
subst 21734 1 394 3623 3623
mp 22072 22106 22107
mp 22004 22108 3623
mp 21918 22060 22109
intro 22110
mp 1754 22055 22111
mp 21903 22112 3623
mp 21683 22113 3623
subst 21803 5 1 22114 3623
mp 20150 21898 22115
mp 21678 22116 3623
intro 22117
mp 21683 3623 3623
intro 22119
intro 22120
mp 21685 3623 22121
intro 22122
dne 22123
mp 21683 22118 22124
intro 22125
mp 21678 3623 3623
intro 22127
intro 22128
mp 21685 3623 22129
intro 22130
dne 22131
mp 21678 22126 22132
intro 22133
mp 21686 22134 3623
mp 1815 3623 22135
intro 22136
gen 22137
mp 21688 21776 22138
intro 22139
dne 22140
intro 22141
mp 1758 3623 3623
intro 22143
intro 22144
mp 21431 3623 22145
intro 22146
dne 22147
mp 1758 22142 22148
intro 22149
mp 20116 3623 3623
intro 22151
intro 22152
mp 21431 3623 22153
intro 22154
dne 22155
mp 20116 22150 22156
intro 22157
mp 21432 22158 3623
mp 3096 3623 22159
intro 22160
gen 22161
mp 21434 21663 22162
intro 22163
dne 22164
intro 22165
intro 22166
intro 22167
intro 22168
gen 22169
gen 22170
gen 22171
mp 1967 21644 22172
intro 22173
intro 22174
intro 22175
intro 22176
intro 22177
gen 22178
gen 22179
gen 22180
gen 22181
gen 22182
gen 22183
gen 22184
mp 1981 21430 22185
intro 22186
mp 1870 3623 3623
intro 22188
intro 22189
mp 1872 3623 22190
intro 22191
dne 22192
mp 1869 22193 3623
mp 1864 3623 3623
intro 22195
intro 22196
mp 1866 3623 22197
intro 22198
dne 22199
mp 1863 22200 3623
subst 1698 1 17 22201 5198
subst 3705 1 5 22194 22202
mp 37 3623 22203
intro 22204
mp 1868 3623 3623
intro 22206
intro 22207
mp 1872 3623 22208
intro 22209
dne 22210
mp 1752 22211 3623
subst 3705 1 127 22212 22202
mp 1859 3623 22213
intro 22214
dne 22215
mp 37 3623 22216
intro 22217
mp 1869 22205 22218
intro 22219
dne 22220
mp 37 3623 22221
intro 22222
mp 1862 3623 3623
intro 22224
intro 22225
mp 1866 3623 22226
intro 22227
dne 22228
mp 1861 22229 3623
subst 1698 1 5 22194 5198
subst 1324 1 127 22230 22231
mp 1844 3623 22232
intro 22233
dne 22234
mp 37 3623 22235
intro 22236
subst 1125 5 142 3623 5249
subst 3705 142 5 22238 3623
mp 37 3623 22239
intro 22240
mp 1869 22237 22241
intro 22242
dne 22243
mp 37 3623 22244
intro 22245
mp 1863 22223 22246
intro 22247
dne 22248
intro 22249
intro 22250
intro 22251
intro 22252
gen 22253
gen 22254
gen 22255
gen 22256
gen 22257
mp 1882 22187 22258
intro 22259
mp 1847 3623 3623
intro 22261
intro 22262
mp 1849 3623 22263
intro 22264
dne 22265
mp 1846 22266 3623
subst 1698 1 5 22267 5198
spec 19947 127 19948
mp 1841 22269 3623
mp 1846 22270 3623
subst 1317 5 1 22268 22271
mp 1276 3623 22272
intro 22273
mp 1845 3623 3623
intro 22275
intro 22276
mp 1849 3623 22277
intro 22278
dne 22279
mp 1844 22280 3623
subst 1698 1 17 22281 5198
mp 1837 11752 3623
subst 1324 127 17 11763 3623
mp 1842 3623 22284
intro 22285
mp 1860 22283 22286
subst 1317 17 1 22282 22287
mp 1276 3623 22288
intro 22289
mp 1846 22274 22290
intro 22291
dne 22292
intro 22293
intro 22294
intro 22295
intro 22296
gen 22297
gen 22298
gen 22299
gen 22300
mp 1858 22260 22301
intro 22302
imp 19481 21444
imp 22304 89
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
imp 409 22311
all 22312
imp 20131 21764
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 355 22318
imp 541 22319
all 22320
all 22321
imp 22322 89
all 22323
imp 22324 89
imp 22325 89
all 22326
imp 22327 89
imp 22313 22328
imp 1785 1752
imp 22330 1790
imp 22331 89
imp 22332 89
imp 1784 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 22338 89
all 22339
imp 22340 89
imp 409 22341
all 22342
imp 20886 1786
imp 22344 20891
imp 22345 89
imp 22346 89
imp 21250 22347
imp 22348 89
imp 22349 89
all 22350
imp 22351 89
imp 355 22352
imp 541 22353
all 22354
all 22355
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
all 22360
imp 22361 89
imp 22343 22362
all 22363
imp 20131 1759
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
imp 409 22372
all 22373
imp 355 21656
imp 541 22375
all 22376
all 22377
imp 22378 89
all 22379
imp 22380 89
imp 22381 89
all 22382
imp 22383 89
imp 22374 22384
all 22385
all 22386
= 900 1743
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
imp 1741 22392
imp 22393 89
imp 22394 1759
imp 22395 89
imp 22396 89
all 22397
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
imp 409 22402
all 22403
imp 21352 1793
imp 22405 89
imp 22406 89
all 22407
imp 22408 89
imp 355 22409
imp 541 22410
all 22411
all 22412
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22404 22419
all 22420
all 22421
all 22422
spec 1813 142 3623
spec 22423 127 22424
spec 22387 17 22425
spec 22364 5 22426
spec 22329 1 22427
imp 558 89
all 22429
imp 729 89
all 22431
imp 22432 89
= 753 348
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
imp 337 22438
imp 22439 89
imp 22440 89
all 22441
imp 22442 89
all 22443
spec 365 394 3623
spec 22444 142 22445
spec 22433 1 22446
imp 9338 21444
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
all 22453
imp 22454 89
imp 21467 89
all 22456
imp 21904 1751
imp 21905 1698
imp 22459 89
imp 22458 22460
imp 22461 89
imp 22462 89
all 22463
imp 22464 89
imp 21918 1125
imp 21919 1698
imp 22467 89
imp 22466 22468
imp 22469 89
imp 22470 89
all 22471
imp 22472 89
all 22473
spec 1827 1 3623
spec 1826 142 22475
spec 22474 127 22476
spec 22465 1 22477
* 593 753
s 22479
= 7 22480
imp 22481 89
all 22482
imp 22483 89
* 1 22480
+ 22485 5
= 809 22486
imp 22487 89
all 22488
imp 22489 89
imp 22490 89
imp 22484 22491
imp 22492 89
imp 22493 1793
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
all 22499
imp 22500 89
spec 22499 1 3623
imp 9319 22456
imp 22503 89
spec 22450 5 3623
mp 9319 3623 3623
mp 21467 22506 3623
intro 22507
mp 22504 22505 22508
intro 22509
mp 22452 22502 22510
intro 22511
mp 22501 3623 22512
intro 22513
gen 22514
mp 22457 22478 22515
intro 22516
dne 22517
mp 22455 3623 22518
intro 22519
gen 22520
mp 22430 22447 22521
intro 22522
dne 22523
intro 22524
gen 22525
mp 1769 22428 22526
gen 22527
gen 22528
gen 22529
gen 22530
gen 22531
mp 1833 22303 22532
intro 22533
imp 3096 1698
= 1 1
imp 10804 22536
imp 22537 89
imp 22535 22538
imp 22539 89
spec 1822 1 3623
dne 7207
intro 22542
mp 22535 3623 22543
intro 5198
mp 22537 22544 22545
intro 22546
mp 22540 22541 22547
intro 22548
mp 1824 3623 22549
intro 22550
= 5 5
imp 3096 22552
imp 10804 119
imp 22554 89
imp 22553 22555
imp 22556 89
spec 1822 5 3623
intro 5249
mp 22553 3623 22559
mp 22554 22560 22543
intro 22561
mp 22557 22558 22562
intro 22563
mp 1824 3623 22564
intro 22565
mp 10804 22551 22566
intro 22567
dne 22568
gen 22569
gen 22570
gen 22571
gen 22572
mp 1828 22534 22573
intro 22574
imp 15213 1767
all 22576
imp 1886 1799
all 22578
all 22579
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 22577 22586
imp 1809 22587
all 22588
imp 1935 1943
imp 22590 89
imp 22591 89
all 22592
imp 22593 89
imp 22594 89
all 22595
imp 22596 89
imp 15227 22597
all 22598
imp 355 22308
imp 978 22600
all 22601
all 22602
imp 22603 89
all 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
imp 22599 22609
ind 1809
= 0 348
imp 22612 89
all 22613
imp 22614 89
imp 22615 89
imp 337 22616
imp 22617 89
imp 22618 1764
imp 978 22619
all 22620
all 22621
imp 22622 89
all 22623
imp 22624 89
spec 22607 0 3623
s 7698
= 7 22627
imp 22628 89
all 22629
imp 22630 89
* 1 22627
+ 22632 5
= 0 22633
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
imp 22631 22638
imp 22639 89
imp 22640 22594
imp 978 22641
all 22642
all 22643
spec 22623 0 3623
= 695 0
imp 22646 89
all 22647
imp 22648 89
imp 112 7321
imp 22649 22650
spec 7334 0 7335
spec 22651 5 22652
mp 978 22653 3623
mp 11032 22654 11034
mp 7416 7417 22655
intro 22656
dne 22657
intro 22658
intro 22659
gen 22660
gen 22661
mp 22644 22645 22662
intro 22663
mp 22625 22626 22664
intro 22665
intro 22666
mp 22610 22611 22667
imp 317 22311
spec 22669 1 3623
spec 15383 6 15384
mp 409 22671 3623
mp 7471 22672 7488
mp 15213 22670 22673
intro 22674
gen 22675
mp 1769 3623 22676
imp 1046 22319
all 22678
all 22679
imp 22680 89
all 22681
imp 22682 89
imp 22683 89
all 22684
imp 22685 89
imp 20886 21927
imp 22687 20891
imp 22688 89
imp 22689 89
imp 21250 22690
imp 22691 89
imp 22692 89
all 22693
imp 22694 89
imp 355 22695
imp 3313 22696
all 22697
all 22698
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
* 593 720
s 22706
= 7 22707
imp 22708 89
all 22709
imp 22710 89
* 1 22707
+ 22712 5
= 753 22713
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 22711 22718
imp 22719 89
imp 22720 21444
imp 22721 89
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
all 22726
= 695 313
imp 22728 89
all 22729
imp 22730 89
imp 1798 89
all 22732
imp 22733 89
imp 1890 22734
spec 22735 17 3623
spec 107 183 3623
mp 22731 22736 22737
imp 20909 21948
imp 22739 20913
imp 22740 89
imp 22741 89
imp 20175 22742
imp 22743 89
imp 22744 89
all 22745
imp 22746 89
imp 355 22747
imp 5003 22748
all 22749
all 22750
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
all 22755
imp 22756 89
imp 558 355
imp 1617 22758
all 22759
all 22760
imp 22761 89
imp 1635 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
all 22768
imp 3361 730
all 22770
all 22771
imp 22772 89
imp 4736 22773
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
imp 713 19613
all 22782
all 22783
imp 22784 89
imp 709 22785
imp 22786 89
imp 22787 89
all 22788
imp 22789 89
imp 22790 89
all 22791
imp 22792 89
all 22793
= 809 722
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
imp 719 22799
imp 22800 89
imp 22801 355
imp 713 22802
all 22803
all 22804
imp 22805 89
imp 709 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
all 22814
all 22815
spec 745 17 3623
spec 22816 5 22817
spec 22794 127 22818
spec 22781 1 22819
imp 20932 21968
imp 22821 20936
imp 22822 89
imp 22823 89
imp 21756 22824
imp 22825 89
imp 22826 89
all 22827
imp 22828 89
imp 355 22829
imp 5041 22830
all 22831
all 22832
imp 22833 89
all 22834
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
= 1 900
= 5 2926
imp 22840 22841
imp 22840 89
imp 22843 119
imp 22844 89
imp 22842 22845
imp 22846 89
imp 22847 89
imp 21846 22848
imp 22849 89
imp 22850 89
all 22851
imp 22852 89
imp 355 22853
imp 19754 22854
all 22855
all 22856
imp 22857 89
all 22858
imp 22859 89
imp 22860 89
all 22861
imp 22862 89
imp 19711 22829
imp 5041 22864
all 22865
all 22866
imp 22867 89
all 22868
imp 22869 89
spec 22861 5 3623
spec 22868 1 3623
* 591 3006
s 22873
= 7 22874
imp 22875 89
all 22876
imp 22877 89
* 1 22874
+ 22879 5
= 3958 22880
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 22878 22885
imp 22886 89
imp 22887 22824
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 1750 22892
imp 7167 22893
imp 762 22853
imp 2925 22895
all 22896
spec 22897 5 3623
spec 22894 1 22898
mp 1617 22899 3623
imp 762 2116
imp 2925 22901
all 22902
all 22903
imp 1913 558
imp 3763 22905
all 22906
all 22907
imp 654 1750
imp 7167 22909
imp 22908 22910
imp 19652 729
imp 3799 22912
all 22913
all 22914
imp 2116 762
imp 2925 22916
imp 22915 22917
all 22918
imp 19798 762
imp 541 22920
all 22921
all 22922
imp 558 1913
imp 770 22924
imp 22923 22925
all 22926
all 22927
imp 19820 19543
imp 541 22929
all 22930
all 22931
imp 8936 19652
imp 770 22933
imp 22932 22934
all 22935
all 22936
all 22937
imp 19843 558
imp 541 22939
all 22940
all 22941
imp 777 19798
imp 770 22943
imp 22942 22944
all 22945
all 22946
all 22947
all 22948
= 4066 755
imp 22950 89
all 22951
imp 22952 89
imp 22953 89
imp 752 22954
imp 22955 89
imp 22956 558
imp 541 22957
all 22958
all 22959
= 3006 551
imp 22961 89
all 22962
imp 22963 89
imp 22964 89
imp 548 22965
imp 22966 89
imp 777 22967
imp 770 22968
imp 22960 22969
all 22970
all 22971
all 22972
all 22973
all 22974
spec 786 542 3623
spec 22975 394 22976
spec 22949 127 22977
spec 22938 17 22978
spec 22928 549 22979
spec 22919 5 22980
spec 22911 1 22981
mp 22904 22982 3623
mp 1617 22983 3623
mp 355 22984 3623
mp 558 22900 22985
intro 22986
mp 1617 22987 20325
mp 22747 3623 22988
intro 22989
imp 20932 21961
imp 20934 1324
imp 22992 89
imp 22991 22993
imp 22994 89
imp 22995 89
imp 19843 22996
imp 22997 89
imp 22998 89
all 22999
imp 23000 89
* 3804 3006
s 23002
= 7 23003
imp 23004 89
all 23005
imp 23006 89
* 1 23003
+ 23008 5
= 3958 23009
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
imp 23007 23014
imp 23015 89
imp 23016 22824
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
* 2946 127
s 23022
= 7 23023
imp 23024 89
all 23025
imp 23026 89
* 1 23023
+ 23028 5
= 142 23029
imp 23030 89
all 23031
imp 23032 89
imp 23033 89
imp 23027 23034
imp 23035 89
= 3484 23023
imp 23037 89
all 23038
imp 23039 89
+ 23028 394
= 142 23041
imp 23042 89
all 23043
imp 23044 89
imp 23045 89
imp 23040 23046
imp 23047 89
* 3768 142
s 23049
= 3365 23050
imp 23051 89
all 23052
imp 23053 89
* 1 23050
+ 23055 542
= 394 23056
imp 23057 89
all 23058
imp 23059 89
imp 23060 89
imp 23054 23061
imp 23062 89
= 7 23050
imp 23064 89
all 23065
imp 23066 89
+ 23055 5
= 394 23068
imp 23069 89
all 23070
imp 23071 89
imp 23072 89
imp 23067 23073
imp 23074 89
imp 23075 6249
imp 23063 23076
* 3804 394
s 23078
= 184 23079
imp 23080 89
all 23081
imp 23082 89
* 1 23079
+ 23084 17
= 542 23085
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
imp 23083 23090
imp 23091 89
= 7 23079
imp 23093 89
all 23094
imp 23095 89
+ 23084 5
= 542 23097
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
imp 23096 23102
imp 23103 89
imp 23104 119
imp 23092 23105
all 23106
spec 20058 549 20079
spec 23107 142 23108
spec 23077 1 23109
mp 23048 23110 3623
subst 2136 5 549 3623 3623
mp 23036 23111 23112
subst 23021 142 1 23113 3623
subst 23001 549 5 20503 23114
mp 22747 3623 23115
intro 23116
mp 20101 22990 23117
intro 23118
dne 23119
intro 23120
intro 23121
gen 23122
gen 23123
mp 22751 22872 23124
intro 23125
mp 22870 22871 23126
intro 23127
intro 23128
mp 22761 3623 3623
intro 23130
intro 23131
mp 22763 3623 23132
intro 23133
dne 23134
mp 22761 23129 23135
intro 23136
mp 1635 3623 3623
intro 23138
intro 23139
mp 22763 3623 23140
intro 23141
dne 23142
mp 1635 23137 23143
intro 23144
mp 22764 23145 3623
mp 22863 3623 23146
intro 23147
gen 23148
mp 22766 3623 23149
intro 23150
dne 23151
mp 22839 3623 23152
intro 23153
gen 23154
mp 22769 22820 23155
intro 23156
dne 23157
mp 22757 3623 23158
intro 23159
gen 23160
mp 22727 22738 23161
intro 23162
dne 23163
mp 22705 3623 23164
intro 23165
gen 23166
mp 1804 3623 23167
intro 23168
dne 23169
mp 22686 3623 23170
intro 23171
gen 23172
mp 1807 22677 23173
intro 23174
dne 23175
intro 23176
intro 23177
gen 23178
mp 22589 22668 23179
gen 23180
gen 23181
gen 23182
gen 23183
mp 1814 22575 23184
intro 23185
spec 1717 1 3623
mp 1696 23187 3623
mp 1705 23188 3623
imp 453 89
imp 1696 23190
imp 23191 89
imp 23192 89
imp 446 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
spec 23196 1 3623
spec 1721 5 15812
mp 298 23200 3623
spec 4872 5 4873
mp 3558 5606 6696
mp 2483 23203 3623
mp 255 23202 23204
mp 11027 23205 11051
intro 23206
mp 1719 23201 23207
mp 206 23208 15252
intro 23209
mp 4871 15251 23210
mp 259 15249 23211
mp 6193 23212 15261
mp 1696 3623 23213
spec 225 1 3623
spec 224 5 23215
spec 1582 1 3623
spec 1581 5 23217
mp 298 23218 3623
mp 1719 23219 23207
mp 219 23216 23220
mp 1706 23221 3623
mp 409 23214 23222
intro 23223
mp 1726 13646 23224
intro 23225
mp 1729 23199 23226
intro 23227
intro 23228
mp 1706 3623 3623
intro 23230
intro 23231
mp 1708 3623 23232
intro 23233
dne 23234
mp 1706 23229 23235
intro 23236
mp 1697 3623 3623
intro 23238
intro 23239
mp 1708 3623 23240
intro 23241
dne 23242
mp 1697 23237 23243
intro 23244
mp 1709 3623 3623
intro 23246
intro 23247
mp 1711 3623 23248
intro 23249
dne 23250
mp 1709 23245 23251
intro 23252
mp 1711 3623 13648
intro 23254
dne 23255
mp 298 23253 23256
intro 23257
mp 1712 23258 3623
mp 23198 3623 23259
intro 23260
gen 23261
mp 1714 23189 23262
intro 23263
dne 23264
intro 23265
intro 23266
gen 23267
mp 1735 23186 23268
intro 23269
spec 1588 1 3623
subst 298 5 0 3623 3623
mp 1587 23271 23272
mp 206 3623 23273
intro 23274
intro 23275
intro 23276
gen 23277
gen 23278
mp 1723 23270 23279
intro 23280
imp 1125 89
imp 23282 89
imp 1697 23283
imp 23284 89
imp 23285 89
imp 446 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
spec 23289 1 3623
mp 1706 23238 3623
intro 23293
mp 1709 13646 23294
intro 23295
mp 1712 23292 23296
intro 23297
mp 23291 3623 23298
intro 23299
dne 23300
intro 23301
intro 23302
gen 23303
mp 1701 7037 23304
intro 23305
mp 1704 3623 23306
intro 23307
dne 23308
intro 23309
intro 23310
gen 23311
mp 1718 23281 23312
intro 23313
imp 874 1262
all 23315
imp 5412 89
all 23317
imp 10807 89
spec 1088 394 3623
spec 23319 5 23320
imp 7981 6967
all 23322
imp 398 8562
all 23324
imp 1682 879
imp 298 23326
all 23327
imp 1684 23328
spec 1151 127 3623
spec 23329 549 23330
= 18686 2977
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
all 23336
imp 23337 89
+ 11586 69
= 23339 1602
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
all 23344
imp 23345 89
imp 23346 1684
spec 1612 1 3623
spec 1611 127 23348
spec 23347 549 23349
subst 8717 5 268 12692 3623
mp 23338 23350 23351
mp 23325 23331 23352
intro 23353
imp 2945 4804
imp 23355 89
imp 23356 89
imp 804 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
imp 23362 89
all 23363
imp 23364 89
= 11588 2948
imp 23366 89
all 23367
imp 23368 89
+ 2953 11586
= 17 23370
imp 23371 89
all 23372
imp 23373 89
imp 23374 89
imp 23369 23375
imp 23376 89
imp 23377 89
imp 2945 23378
imp 23379 89
imp 23380 89
imp 804 23381
imp 23382 89
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
all 23387
imp 23388 89
= 11967 3770
imp 23390 89
all 23391
imp 23392 89
+ 3775 11965
= 17 23394
imp 23395 89
all 23396
imp 23397 89
imp 23398 89
imp 23393 23399
imp 23400 89
imp 23401 89
imp 8698 23402
imp 23403 89
imp 23404 89
imp 804 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
all 23411
imp 23412 89
imp 8709 11992
imp 23413 23414
imp 10865 3941
imp 23416 89
imp 23417 89
imp 804 23418
imp 23419 89
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
imp 10876 119
imp 23426 23427
all 23428
imp 10617 1485
imp 23430 89
imp 23431 89
imp 804 23432
imp 23433 89
imp 23434 89
all 23435
imp 23436 89
imp 23437 89
all 23438
imp 23439 89
imp 10628 119
imp 23440 23441
all 23442
all 23443
spec 1501 542 3623
spec 23444 394 23445
spec 23429 268 23446
spec 23415 5 23447
imp 541 916
all 23449
all 23450
imp 23451 12038
imp 23452 89
imp 23453 89
imp 804 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
all 23460
imp 23461 89
imp 1617 916
all 23463
all 23464
imp 23465 1636
imp 23466 89
imp 23467 89
imp 804 23468
imp 23469 89
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
+ 809 720
= 184 23477
imp 23478 89
all 23479
imp 23480 89
imp 23481 916
all 23482
all 23483
s 1533
* 23485 5
s 23486
= 11629 23487
imp 23488 89
all 23489
imp 23490 89
* 1 23487
+ 23492 11627
= 17 23493
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
imp 23491 23498
imp 23499 89
imp 23500 89
imp 23484 23501
imp 23502 89
imp 23503 89
imp 804 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
all 23510
imp 23511 89
imp 23476 23512
imp 11623 3022
all 23514
all 23515
= 12092 11633
imp 23517 89
all 23518
imp 23519 89
+ 11638 7168
= 17 23521
imp 23522 89
all 23523
imp 23524 89
imp 23525 89
imp 23520 23526
imp 23527 89
imp 23528 89
imp 23516 23529
imp 23530 89
imp 23531 89
imp 804 23532
imp 23533 89
imp 23534 89
all 23535
imp 23536 89
imp 23537 89
all 23538
imp 23539 89
imp 3036 23540
all 23541
imp 8225 3381
imp 23543 89
imp 23544 89
imp 804 23545
imp 23546 89
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
all 23551
imp 23552 89
imp 12090 11686
imp 23554 89
imp 23555 89
imp 804 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
all 23562
imp 23563 89
imp 10950 23564
all 23565
all 23566
imp 8262 23567
imp 1537 9051
all 23569
all 23570
imp 23571 1561
imp 23572 89
imp 23573 89
imp 804 23574
imp 23575 89
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
imp 10846 23582
all 23583
all 23584
imp 3036 23585
all 23586
spec 1578 542 3623
spec 23587 142 23588
spec 23568 127 23589
mp 23553 23590 3623
spec 23542 17 23591
spec 23513 1 23592
mp 5412 23593 3623
subst 23462 148 394 3623 23594
mp 23389 23448 23595
mp 23365 23596 3623
mp 1162 23354 23597
mp 23323 3623 23598
intro 23599
gen 23600
mp 23318 23321 23601
intro 23602
dne 23603
intro 23604
mp 2640 3623 3623
intro 23606
intro 23607
mp 8684 3623 23608
intro 23609
dne 23610
mp 2640 23605 23611
intro 23612
mp 8683 3623 3623
intro 23614
intro 23615
mp 8684 3623 23616
intro 23617
dne 23618
mp 8683 23613 23619
intro 23620
mp 8685 23621 3623
mp 23316 3623 23622
intro 23623
gen 23624
mp 8687 3623 23625
intro 23626
dne 23627
mp 8653 3623 23628
intro 23629
gen 23630
mp 404 3623 23631
intro 23632
dne 23633
intro 23634
intro 23635
intro 23636
gen 23637
gen 23638
gen 23639
gen 23640
gen 23641
mp 1692 23314 23642
intro 23643
+ 51 69
= 23645 13366
imp 23646 89
all 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
spec 1189 51 13374
+ 12564 69
= 23654 13366
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
+ 12564 70
= 23645 23662
imp 23663 89
all 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
+ 51 163
+ 12626 268
= 23670 23671
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
+ 12626 163
= 23679 2279
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
= 23670 2279
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 23686 23693
imp 23678 23694
= 17523 1237
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
= 17523 1228
imp 23703 89
all 23704
imp 23705 89
imp 23706 89
all 23707
imp 23708 89
imp 1235 23709
imp 23702 23710
all 23711
spec 1222 51 13434
spec 23712 2291 23713
spec 23695 0 23714
= 23654 1602
imp 23716 89
all 23717
imp 23718 89
imp 23719 89
all 23720
imp 23721 89
= 1176 23671
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
imp 23686 23729
spec 1246 2291 13447
spec 23730 51 23731
+ 12564 163
+ 51 268
= 23733 23734
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
+ 12626 1225
= 23742 1228
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 23749 23686
imp 7016 23750
imp 1211 1235
imp 2851 23752
all 23753
spec 1256 5 13463
spec 23754 2291 23755
spec 23751 51 23756
mp 298 23757 3623
mp 23741 23758 3623
mp 23722 23732 23759
mp 23669 23715 23760
spec 1259 2291 13483
spec 12435 127 12436
mp 446 23763 3623
mp 6973 23762 23764
mp 23661 23761 23765
mp 23652 23653 23766
mp 1597 7047 23767
intro 23768
intro 23769
gen 23770
intro 23771
gen 23772
gen 23773
gen 23774
mp 1613 23644 23775
intro 23776
spec 1592 1 3623
spec 1591 51 23778
mp 1597 23779 3623
mp 97 23780 12450
intro 23781
gen 23782
mp 1599 23777 23783
intro 23784
imp 207 136
imp 1165 23786
spec 1582 5 3623
spec 23787 1 23788
mp 1188 23789 3623
mp 207 23790 3623
mp 123 7294 23791
mp 1719 23219 3623
mp 219 23792 23793
mp 119 3623 23794
intro 23795
subst 119 0 5 11051 3623
intro 23797
= 48 17
imp 23799 89
all 23800
imp 23801 89
spec 1588 5 3623
subst 446 1 0 3623 3623
mp 23802 23803 23804
mp 1124 23798 23805
subst 1698 1 5 23806 5198
mp 119 3623 23807
intro 23808
mp 207 23796 23809
intro 23810
dne 23811
mp 119 3623 23812
intro 23813
subst 1324 0 1 7669 3623
intro 23815
mp 206 23816 23273
mp 119 3623 23817
intro 23818
mp 1719 23814 23819
intro 23820
dne 23821
intro 23822
intro 23823
gen 23824
gen 23825
mp 1593 23785 23826
intro 23827
spec 49 1 3623
* 0 5
= 1 23830
refl 48
law 23832
subst 23831 48 5 3623 23833
subst 1324 48 0 23829 23834
mp 1124 3623 23835
intro 23836
gen 23837
mp 1586 3623 23838
intro 23839
dne 23840
intro 23841
gen 23842
mp 1589 23828 23843
intro 23844
all 17052
imp 23846 89
= 128 163
imp 23848 89
all 23849
imp 23850 89
= 143 161
imp 23852 89
all 23853
imp 23854 89
= 162 5
imp 23856 89
all 23857
imp 23858 89
imp 23859 665
imp 23855 23860
spec 8822 70 8823
spec 23861 5 23862
= 143 1225
imp 23864 89
all 23865
imp 23866 89
imp 259 23867
spec 289 17 3623
spec 23868 1 23869
mp 259 23870 15255
mp 23851 23863 23871
imp 11501 23859
spec 125 70 3623
spec 23873 5 23874
mp 1185 23875 3623
mp 23847 23872 23876
intro 23877
mul0 17
law 23879
= 163 268
subst 23881 1 0 3623 11374
subst 11501 18553 0 23880 23882
subst 11372 70 5 3623 11374
subst 1324 70 0 23883 23884
mp 1124 3623 23885
intro 23886
mp 207 23878 23887
mp 132 3623 23888
intro 23889
gen 23890
mp 1187 3623 23891
intro 23892
dne 23893
intro 23894
intro 23895
gen 23896
gen 23897
mp 1583 23845 23898
intro 23899
+ 720 1042
= 184 23901
imp 23902 89
all 23903
imp 23904 89
imp 23905 1518
all 23906
all 23907
+ 542 591
s 23909
* 23910 5
s 23911
= 1543 23912
imp 23913 89
all 23914
imp 23915 89
* 1 23912
+ 23917 1541
= 17 23918
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
imp 23916 23923
imp 23924 89
imp 23925 89
imp 23908 23926
imp 23927 89
imp 23928 89
imp 804 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
all 23935
imp 23936 89
imp 5227 23937
all 23938
imp 1574 23939
all 23940
imp 978 1446
all 23942
all 23943
imp 23944 1392
imp 23945 89
imp 23946 89
imp 804 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
+ 549 0
= 184 23956
imp 23957 89
all 23958
imp 23959 89
imp 23960 1446
all 23961
all 23962
+ 394 0
s 23964
* 23965 5
s 23966
= 5828 23967
imp 23968 89
all 23969
imp 23970 89
* 1 23967
+ 23972 1308
= 17 23973
imp 23974 89
all 23975
imp 23976 89
imp 23977 89
imp 23971 23978
imp 23979 89
imp 23980 89
imp 23963 23981
imp 23982 89
imp 23983 89
imp 804 23984
imp 23985 89
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
all 23990
imp 23991 89
imp 23955 23992
all 23993
ind 1574
+ 720 0
= 184 23996
imp 23997 89
all 23998
imp 23999 89
imp 24000 1518
all 24001
all 24002
+ 542 0
s 24004
* 24005 5
s 24006
= 695 24007
imp 24008 89
all 24009
imp 24010 89
* 1 24007
+ 24012 127
= 17 24013
imp 24014 89
all 24015
imp 24016 89
imp 24017 89
imp 24011 24018
imp 24019 89
imp 24020 89
imp 24003 24021
imp 24022 89
imp 24023 89
imp 804 24024
imp 24025 89
imp 24026 89
all 24027
imp 24028 89
imp 24029 89
all 24030
imp 24031 89
imp 978 1518
all 24033
all 24034
imp 24035 1392
imp 24036 89
imp 24037 89
imp 804 24038
imp 24039 89
imp 24040 89
all 24041
imp 24042 89
imp 24043 89
all 24044
imp 24045 89
imp 24046 879
spec 1405 127 3623
spec 24047 1 24048
mp 23955 24049 3623
subst 1698 1 51 24050 5198
subst 13039 51 1 24051 4959
subst 14675 59 5 24052 14678
imp 541 1518
all 24054
all 24055
imp 24056 3733
imp 24057 89
imp 24058 89
imp 804 24059
imp 24060 89
imp 24061 89
all 24062
imp 24063 89
imp 24064 89
all 24065
imp 24066 89
subst 24067 17 5122 7675 3623
subst 24032 5 59 24053 24068
intro 24069
gen 24070
mp 23994 23995 24071
imp 3313 829
all 24073
all 24074
imp 24075 3333
imp 24076 89
imp 24077 89
imp 804 24078
imp 24079 89
imp 24080 89
all 24081
imp 24082 89
imp 24083 89
all 24084
imp 24085 89
imp 1617 2942
all 24087
all 24088
imp 24089 1636
imp 24090 89
imp 24091 89
imp 804 24092
imp 24093 89
imp 24094 89
all 24095
imp 24096 89
imp 24097 89
all 24098
imp 24099 89
= 5 6659
imp 24101 89
imp 24100 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
imp 24086 24107
imp 1046 2942
all 24109
all 24110
imp 24111 1419
imp 24112 89
imp 24113 89
imp 804 24114
imp 24115 89
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
* 1 549
= 5 24123
imp 24124 89
imp 930 24125
imp 24126 89
imp 24127 89
all 24128
imp 24129 89
imp 24122 24130
all 24131
spec 1471 142 3623
spec 24132 5 24133
spec 24108 1 24134
mp 5227 24135 3623
+ 753 3309
= 184 24137
imp 24138 89
all 24139
imp 24140 89
imp 24141 829
all 24142
all 24143
+ 549 593
s 24145
* 24146 5
s 24147
= 11465 24148
imp 24149 89
all 24150
imp 24151 89
* 1 24148
+ 24153 11463
= 17 24154
imp 24155 89
all 24156
imp 24157 89
imp 24158 89
imp 24152 24159
imp 24160 89
imp 24161 89
imp 24144 24162
imp 24163 89
imp 24164 89
imp 804 24165
imp 24166 89
imp 24167 89
all 24168
imp 24169 89
imp 24170 89
all 24171
imp 24172 89
+ 809 2946
= 184 24174
imp 24175 89
all 24176
imp 24177 89
imp 24178 2942
all 24179
all 24180
s 23901
* 24182 5
s 24183
= 695 24184
imp 24185 89
all 24186
imp 24187 89
* 1 24184
+ 24189 127
= 17 24190
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
imp 24188 24195
imp 24196 89
imp 24197 89
imp 24181 24198
imp 24199 89
imp 24200 89
imp 804 24201
imp 24202 89
imp 24203 89
all 24204
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
* 268 394
* 1225 542
= 24211 1
* 127 5228
* 142 1361
= 24214 1227
subst 1125 5 5228 3623 5249
refl 24213
law 24217
subst 24215 5228 5 24216 24218
* 1 1050
= 1 24214
= 24214 1
* 1461 394
spec 12907 394 12909
= 24211 6659
refl 24210
law 24226
subst 24225 268 1461 12914 24227
= 1 24211
spec 12920 394 12921
subst 24229 24210 24213 24230 24227
subst 24222 24210 24223 24228 24231
subst 24222 24223 24220 24224 24232
subst 24221 24213 24220 24233 24218
subst 24212 24223 24220 24224 24228
subst 24212 24220 24213 24234 24235
subst 24212 24213 163 24219 24236
imp 541 2942
all 24238
all 24239
* 11965 753
s 24241
+ 24242 1
= 24243 3719
imp 24244 89
all 24245
imp 24246 89
+ 3724 24241
= 17 24248
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
imp 24247 24253
imp 24254 89
imp 24255 89
imp 24240 24256
imp 24257 89
imp 24258 89
imp 804 24259
imp 24260 89
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
all 24265
imp 24266 89
s 148
+ 142 183
+ 394 127
s 24270
= 24271 1
+ 51 2658
+ 394 313
= 1 24274
= 24274 1
+ 142 3393
+ 394 3472
= 24278 1
+ 51 148
+ 51 24270
= 24281 246
spec 11093 17 11094
refl 24280
law 24284
subst 24282 148 2658 24283 24285
+ 394 246
+ 51 3475
= 24287 24288
+ 542 8
+ 5 3641
= 24290 24291
all 24292
spec 34 142 3623
spec 24293 51 24294
spec 24289 17 24295
subst 24279 24280 24273 24286 24296
= 24274 3475
refl 24269
law 24299
subst 24298 183 3393 5138 24300
subst 24276 24277 24273 24297 24301
subst 24275 24269 24273 24302 24300
+ 2658 51
+ 14288 51
= 24305 1
+ 17 3999
+ 127 246
+ 51 128
= 24308 24309
spec 14339 51 14340
spec 24310 142 24311
+ 17 16600
+ 394 51
+ 127 24314
= 24315 128
spec 11093 51 11094
refl 24313
law 24318
subst 24316 16600 3999 24317 24319
spec 14423 51 14424
subst 24306 24313 24307 24320 24321
subst 24306 24307 24273 24312 24322
s 2658
= 1 24305
+ 2658 0
s 24326
+ 14288 0
s 24328
= 24329 208
add0 2658
law 24331
refl 24327
law 24333
subst 24330 24326 2658 24332 24334
addS 2658 0
law 24336
subst 24306 24327 24324 24335 24337
refl 24304
law 24339
subst 24325 24304 24324 24338 24340
= 24271 208
refl 24268
law 24343
subst 24342 148 2658 24283 24344
subst 24272 24324 24304 24341 24345
subst 24272 24304 24273 24323 24346
subst 24272 24273 24269 24303 24347
+ 753 549
= 184 24349
imp 24350 89
all 24351
imp 24352 89
imp 24353 829
all 24354
all 24355
+ 549 394
s 24357
* 24358 5
s 24359
= 11588 24360
imp 24361 89
all 24362
imp 24363 89
* 1 24360
+ 24365 11586
= 17 24366
imp 24367 89
all 24368
imp 24369 89
imp 24370 89
imp 24364 24371
imp 24372 89
imp 24373 89
imp 24356 24374
imp 24375 89
imp 24376 89
imp 804 24377
imp 24378 89
imp 24379 89
all 24380
imp 24381 89
imp 24382 89
all 24383
imp 24384 89
imp 23481 2942
all 24386
all 24387
= 695 23487
imp 24389 89
all 24390
imp 24391 89
+ 23492 127
= 17 24393
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
imp 24392 24398
imp 24399 89
imp 24400 89
imp 24388 24401
imp 24402 89
imp 24403 89
imp 804 24404
imp 24405 89
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
s 23477
= 184 24413
imp 24414 89
all 24415
imp 24416 89
imp 24417 2942
all 24418
all 24419
* 127 753
s 24421
+ 24422 1
s 23485
* 24424 5
s 24425
= 24423 24426
imp 24427 89
all 24428
imp 24429 89
* 1 24426
+ 24431 24421
= 17 24432
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
imp 24430 24437
imp 24438 89
imp 24439 89
imp 24420 24440
imp 24441 89
imp 24442 89
imp 804 24443
imp 24444 89
imp 24445 89
all 24446
imp 24447 89
imp 24448 89
all 24449
imp 24450 89
imp 24412 24451
imp 1046 916
all 24453
all 24454
* 127 809
s 24456
+ 24457 1
= 24458 1055
imp 24459 89
all 24460
imp 24461 89
+ 1060 24456
= 17 24463
imp 24464 89
all 24465
imp 24466 89
imp 24467 89
imp 24462 24468
imp 24469 89
imp 24470 89
imp 24455 24471
imp 24472 89
imp 24473 89
imp 804 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
all 24480
imp 24481 89
imp 8774 24482
all 24483
spec 1083 394 3623
spec 24484 148 24485
spec 24452 268 24486
imp 24388 23501
imp 24488 89
imp 24489 89
imp 804 24490
imp 24491 89
imp 24492 89
all 24493
imp 24494 89
imp 24495 89
all 24496
imp 24497 89
imp 24100 24498
spec 24499 1 3623
mp 859 24500 3623
mp 24385 24487 24501
subst 24267 24268 24269 24348 24502
subst 24209 24210 163 24237 24503
intro 24504
mp 5229 3623 3623
intro 24506
intro 24507
mp 5231 3623 24508
intro 24509
dne 24510
mp 5229 24505 24511
intro 24512
mp 859 3623 3623
intro 24514
intro 24515
mp 5231 3623 24516
intro 24517
dne 24518
mp 859 24513 24519
intro 24520
mp 5232 24521 3623
mp 24173 3623 24522
intro 24523
gen 24524
mp 5234 24136 24525
intro 24526
dne 24527
intro 24528
gen 24529
intro 24530
gen 24531
mp 23941 24072 24532
intro 24533
gen 24534
gen 24535
gen 24536
mp 1579 23900 24537
intro 24538
= 592 3319
imp 24540 89
all 24541
imp 24542 89
+ 3324 142
= 17 24544
imp 24545 89
all 24546
imp 24547 89
imp 24548 89
imp 24543 24549
imp 24550 89
imp 24551 89
imp 3316 24552
imp 24553 89
imp 24554 89
imp 804 24555
imp 24556 89
imp 24557 89
all 24558
imp 24559 89
imp 24560 89
all 24561
imp 24562 89
imp 3344 119
imp 24563 24564
all 24565
all 24566
imp 1500 24567
all 24568
= 592 791
imp 24570 89
all 24571
imp 24572 89
+ 796 142
= 17 24574
imp 24575 89
all 24576
imp 24577 89
imp 24578 89
imp 24573 24579
imp 24580 89
imp 24581 89
imp 5181 24582
imp 24583 89
imp 24584 89
imp 804 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 5192 119
imp 24593 24594
all 24595
all 24596
ind 1500
imp 23955 879
spec 1405 17 3623
spec 24599 1 24600
mp 5192 24601 3623
subst 1698 1 51 24602 5198
spec 24599 5 24600
mp 24593 24604 3623
subst 1324 51 1 24603 24605
intro 24606
intro 24607
gen 24608
gen 24609
mp 24597 24598 24610
= 17 5205
imp 24612 89
imp 1647 24613
imp 24614 89
imp 24615 89
all 24616
imp 8683 5230
imp 24618 89
imp 24619 89
all 24620
imp 24621 89
imp 5344 24622
imp 5452 1419
imp 24624 89
imp 24625 89
imp 804 24626
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
imp 24631 89
all 24632
imp 24633 89
imp 5412 24102
imp 24635 89
imp 24636 89
all 24637
imp 24638 89
imp 24634 24639
all 24640
spec 1471 127 3623
spec 24641 17 24642
spec 24623 5 24643
mp 24563 24644 3623
= 17 5228
imp 24646 89
imp 8683 24647
imp 24648 89
imp 24649 89
all 24650
imp 2973 24102
imp 24652 89
imp 24653 89
all 24654
imp 24655 89
imp 5384 24656
spec 24132 127 24133
spec 24657 5 24658
mp 5333 24659 3623
= 14392 1
mp 24646 3623 3623
intro 24662
intro 24663
mp 24648 3623 24664
intro 24665
dne 24666
subst 1105 17 5228 24667 4896
= 14392 6659
imp 8672 3521
imp 24670 89
imp 24671 89
imp 804 24672
imp 24673 89
imp 24674 89
all 24675
imp 24676 89
imp 24677 89
all 24678
imp 24679 89
imp 2945 4663
imp 24681 89
imp 24682 89
imp 804 24683
imp 24684 89
imp 24685 89
all 24686
imp 24687 89
imp 24688 89
all 24689
imp 24690 89
imp 2973 1324
imp 24691 24692
imp 8698 4708
imp 24694 89
imp 24695 89
imp 804 24696
imp 24697 89
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
imp 8709 119
imp 24704 24705
all 24706
spec 24707 5 3623
spec 24693 1 24708
= 127 979
imp 24710 89
imp 24680 24711
mp 24680 3623 3623
intro 24713
intro 24714
mp 24712 3623 24715
intro 24716
dne 24717
mp 24680 24709 24718
mp 24648 3623 23616
intro 24720
dne 24721
mp 8683 24719 24722
refl 979
law 24724
subst 24669 5 1 24723 24725
subst 24661 5228 17 24668 24726
mp 24710 3623 3623
intro 24728
intro 24729
mp 24712 3623 24730
intro 24731
dne 24732
subst 4267 979 17 24727 24733
mp 3096 3623 24734
intro 24735
gen 24736
mp 24651 24660 24737
intro 24738
dne 24739
mp 37 3623 24740
intro 24741
gen 24742
mp 24617 24645 24743
intro 24744
dne 24745
intro 24746
intro 24747
gen 24748
gen 24749
intro 24750
gen 24751
mp 24569 24611 24752
gen 24753
mp 1502 24539 24754
intro 24755
imp 24617 89
= 127 5228
imp 24758 89
imp 8683 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
s 15661
= 7 24765
imp 24766 89
all 24767
imp 24768 89
* 1 24765
+ 24770 5
= 127 24771
imp 24772 89
all 24773
imp 24774 89
imp 24775 89
imp 24769 24776
imp 24777 89
imp 24778 89
all 24779
spec 363 127 20608
= 142 6659
imp 24782 89
imp 2973 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
spec 24786 1 3623
= 142 797
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
imp 795 24794
imp 24795 89
= 542 1510
imp 24797 89
all 24798
imp 24799 89
imp 24800 89
imp 1509 24801
imp 24802 89
imp 20725 24803
imp 1617 24804
all 24805
all 24806
= 184 1622
imp 24808 89
all 24809
imp 24810 89
+ 1627 17
= 142 24812
imp 24813 89
all 24814
imp 24815 89
imp 24816 89
imp 24811 24817
imp 24818 89
imp 24819 89
imp 24807 24820
imp 24821 89
imp 24822 89
imp 24796 24823
imp 24824 89
imp 24825 89
all 24826
imp 24827 89
spec 8681 17 3623
= 789 16270
imp 24830 89
all 24831
imp 24832 89
+ 20592 51
= 127 24834
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
imp 24833 24839
imp 24840 89
* 813 142
s 24842
= 1433 24843
imp 24844 89
all 24845
imp 24846 89
* 1 24843
+ 24848 1431
= 394 24849
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
imp 24847 24854
imp 24855 89
imp 777 24856
imp 808 24857
all 24858
all 24859
imp 24860 24779
imp 24861 89
imp 24862 89
imp 24841 24863
imp 24864 89
spec 24826 5 3623
mp 24841 3623 3623
* 2454 394
s 24868
= 1505 24869
imp 24870 89
all 24871
imp 24872 89
* 1 24869
+ 24874 1503
= 542 24875
imp 24876 89
all 24877
imp 24878 89
imp 24879 89
imp 24873 24880
imp 24881 89
imp 2103 24882
imp 19696 24883
* 813 542
s 24885
= 812 24886
imp 24887 89
all 24888
imp 24889 89
* 1 24886
+ 24891 810
= 549 24892
imp 24893 89
all 24894
imp 24895 89
imp 24896 89
imp 24890 24897
imp 24898 89
imp 558 24899
imp 5041 24900
all 24901
spec 24902 5 3623
spec 24884 1 24903
imp 11873 7321
imp 7142 24905
spec 7334 542 7335
spec 24906 1042 24907
mp 808 24908 3623
spec 117 542 3623
mp 11863 24909 24910
mp 3313 24904 24911
mp 777 24912 3623
intro 24913
intro 24914
gen 24915
gen 24916
mp 24860 3623 24917
mp 24778 24918 3623
intro 24919
mp 24862 24867 24920
intro 24921
mp 24865 24866 24922
intro 24923
mp 24828 24829 24924
intro 24925
mp 8683 3623 24926
* 3317 17
s 24928
= 1363 24929
imp 24930 89
all 24931
imp 24932 89
* 1 24929
+ 24934 1361
= 127 24935
imp 24936 89
all 24937
imp 24938 89
imp 24939 89
imp 24933 24940
imp 24941 89
= 592 24929
imp 24943 89
all 24944
imp 24945 89
+ 24934 142
= 127 24947
imp 24948 89
all 24949
imp 24950 89
imp 24951 89
imp 24946 24952
imp 24953 89
* 5007 127
s 24955
= 3484 24956
imp 24957 89
all 24958
imp 24959 89
* 1 24956
+ 24961 394
= 142 24962
imp 24963 89
all 24964
imp 24965 89
imp 24966 89
imp 24960 24967
imp 24968 89
= 7 24956
imp 24970 89
all 24971
imp 24972 89
+ 24961 5
= 142 24974
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
imp 24973 24979
imp 24980 89
imp 24981 4267
imp 24969 24982
* 5045 142
s 24984
= 184 24985
imp 24986 89
all 24987
imp 24988 89
* 1 24985
+ 24990 17
= 394 24991
imp 24992 89
all 24993
imp 24994 89
imp 24995 89
imp 24989 24996
imp 24997 89
= 7 24985
imp 24999 89
all 25000
imp 25001 89
+ 24990 5
= 394 25003
imp 25004 89
all 25005
imp 25006 89
imp 25007 89
imp 25002 25008
imp 25009 89
imp 25010 119
imp 24998 25011
all 25012
= 184 414
imp 25014 89
all 25015
imp 25016 89
+ 2095 17
= 542 25018
imp 25019 89
all 25020
imp 25021 89
imp 25022 89
imp 25017 25023
imp 25024 89
imp 2103 119
imp 25025 25026
all 25027
all 25028
= 549 492
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
imp 490 25034
imp 25035 89
imp 20744 119
imp 25036 25037
all 25038
all 25039
all 25040
spec 660 17 3623
spec 25041 5 25042
spec 25029 591 25043
spec 25013 127 25044
spec 24983 5228 25045
mp 24954 25046 3623
* 1042 127
s 25048
= 7 25049
imp 25050 89
all 25051
imp 25052 89
* 1 25049
+ 25054 5
= 142 25055
imp 25056 89
all 25057
imp 25058 89
imp 25059 89
imp 25053 25060
imp 25061 89
= 1013 24956
imp 25063 89
all 25064
imp 25065 89
+ 24961 1011
= 142 25067
imp 25068 89
all 25069
imp 25070 89
imp 25071 89
imp 25066 25072
imp 25073 89
imp 25062 25074
imp 6248 25075
imp 3313 24857
all 25077
spec 25078 142 3623
spec 25076 1 25079
mp 6228 25080 6686
mp 24778 25081 3623
mp 24942 25047 25082
mp 24758 24927 25083
intro 25084
mp 24761 24789 25085
intro 25086
mp 24788 3623 25087
intro 25088
gen 25089
mp 24780 24781 25090
intro 25091
dne 25092
intro 25093
mp 1418 3623 3623
intro 25095
intro 25096
mp 1420 3623 25097
intro 25098
dne 25099
mp 1418 25094 25100
intro 25101
mp 1049 3623 3623
intro 25103
intro 25104
mp 1420 3623 25105
intro 25106
dne 25107
mp 1049 25102 25108
intro 25109
mp 1421 3623 3623
intro 25111
intro 25112
mp 1423 3623 25113
intro 25114
dne 25115
mp 1421 25110 25116
intro 25117
mp 804 3623 3623
intro 25119
intro 25120
mp 1423 3623 25121
intro 25122
dne 25123
mp 804 25118 25124
intro 25125
mp 1424 25126 3623
mp 24764 3623 25127
intro 25128
gen 25129
mp 1426 3623 25130
intro 25131
dne 25132
mp 24757 3623 25133
intro 25134
gen 25135
mp 1429 3623 25136
intro 25137
dne 25138
intro 25139
gen 25140
gen 25141
gen 25142
mp 1472 24756 25143
intro 25144
= 592 16270
imp 25146 89
all 25147
imp 25148 89
+ 20592 142
= 127 25150
imp 25151 89
all 25152
imp 25153 89
imp 25154 89
imp 25149 25155
imp 25156 89
imp 20600 3705
imp 25157 25158
= 184 16307
imp 25160 89
all 25161
imp 25162 89
+ 20618 17
= 142 25164
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
imp 25163 25169
imp 25170 89
imp 20626 119
imp 25171 25172
all 25173
= 542 492
imp 25175 89
all 25176
imp 25177 89
imp 25178 89
imp 490 25179
imp 25180 89
imp 19726 119
imp 25181 25182
all 25183
all 25184
all 25185
spec 660 5 3623
spec 25186 1 25187
spec 658 0 25188
spec 25174 17 25189
spec 25159 51 25190
mp 1391 25191 3623
mp 804 25192 3623
intro 25193
mp 1391 3623 3623
intro 25195
intro 25196
mp 1393 3623 25197
intro 25198
dne 25199
mp 1391 25194 25200
intro 25201
mp 1379 3623 3623
intro 25203
intro 25204
mp 1393 3623 25205
intro 25206
dne 25207
mp 1379 25202 25208
intro 25209
mp 1394 3623 3623
intro 25211
intro 25212
mp 1396 3623 25213
intro 25214
dne 25215
mp 1394 25210 25216
intro 25217
mp 1396 3623 25121
intro 25219
dne 25220
mp 804 25218 25221
intro 25222
mp 1397 25223 3623
mp 16681 3623 25224
intro 25225
gen 25226
mp 1399 3623 25227
intro 25228
dne 25229
mp 2473 3623 25230
intro 25231
gen 25232
mp 1402 3623 25233
intro 25234
dne 25235
intro 25236
gen 25237
gen 25238
mp 1406 25145 25239
intro 25240
imp 3176 89
all 25242
= 1090 394
imp 25244 89
imp 453 25245
imp 25246 89
imp 25247 89
all 25248
imp 25249 89
imp 255 25250
imp 25251 89
imp 1294 25252
imp 25253 89
imp 25254 89
all 25255
imp 25256 89
spec 1302 17 3623
spec 25257 5 25258
+ 394 1227
= 1226 25260
imp 25261 89
all 25262
imp 25263 89
imp 25264 89
all 25265
imp 25266 89
spec 25265 1 3623
+ 127 18553
= 18555 25269
spec 1351 0 3623
= 1176 1
+ 163 17
= 25273 1
* 127 0
+ 142 25275
= 1 25276
= 25276 1
= 25276 143
refl 25269
law 25280
subst 25279 18553 0 23880 25281
subst 25278 5124 127 16606 25282
subst 25277 25269 127 25283 25281
imp 1104 1844
+ 268 17
= 25286 142
imp 25287 89
all 25288
imp 25289 89
imp 25290 89
imp 770 25291
imp 25292 89
imp 523 25293
imp 25294 89
imp 25285 25295
imp 25296 89
imp 7072 89
imp 2796 1936
+ 1227 5
= 25300 394
imp 25301 89
all 25302
imp 25303 89
imp 25304 89
imp 1276 25305
imp 25306 89
imp 389 25307
imp 25308 89
imp 25299 25309
imp 25310 89
imp 25311 3166
imp 25298 25312
= 14906 542
imp 25314 89
imp 2033 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
imp 3471 25320
imp 25321 89
imp 14905 25322
imp 25323 89
imp 4007 1751
= 13331 542
imp 25326 89
all 25327
imp 25328 89
imp 25329 89
imp 1317 25330
imp 25331 89
imp 3471 25332
imp 25333 89
imp 25325 25334
imp 25335 89
imp 25336 1319
imp 25324 25337
all 25338
= 1277 549
imp 25340 89
imp 1276 25341
imp 25342 89
imp 25343 89
all 25344
imp 25345 89
imp 523 25346
imp 25347 89
imp 1272 25348
imp 25349 89
imp 1104 8479
= 1107 549
imp 25352 89
all 25353
imp 25354 89
imp 25355 89
imp 453 25356
imp 25357 89
imp 523 25358
imp 25359 89
imp 25351 25360
imp 25361 89
= 1090 542
imp 25362 25363
imp 25350 25364
all 25365
all 25366
spec 1347 127 3623
spec 25367 17 25368
spec 25339 1 25369
spec 25313 5 25370
mp 3176 25371 3623
mp 25297 25372 3623
subst 25274 127 25269 25284 25373
+ 4941 5
= 1 25273
= 25273 42
refl 1127
law 25378
subst 25377 70 4941 12418 25379
subst 25376 1127 25375 25380 25379
+ 5 4941
spec 7339 4941 17566
= 1176 25
refl 18555
law 25385
subst 25384 70 4941 12418 25386
subst 25272 25382 25375 25383 25387
subst 25272 25375 1127 25381 25388
subst 25272 1127 25269 25374 25389
mp 25270 25271 25390
intro 25391
mp 1353 25268 25392
intro 25393
mp 25267 3623 25394
intro 25395
gen 25396
mp 25243 25259 25397
intro 25398
dne 25399
intro 25400
gen 25401
gen 25402
gen 25403
mp 1360 25241 25404
intro 25405
imp 2796 1104
= 15883 394
imp 25408 89
imp 1317 25409
imp 25410 89
imp 25411 89
all 25412
imp 25413 89
imp 389 25414
imp 25415 89
imp 25407 25416
imp 25417 89
imp 25311 1281
imp 25418 25419
imp 389 25420
imp 25336 1322
imp 25324 25422
imp 3471 25423
all 25424
imp 25363 89
imp 453 25426
imp 25427 89
imp 25362 25428
imp 25350 25429
imp 523 25430
all 25431
all 25432
spec 1341 127 3623
spec 25433 17 25434
spec 25425 5 25435
spec 25421 1 25436
mp 523 25437 5714
mp 1288 25438 3623
mp 1118 25439 3623
mp 1091 3623 3623
intro 25441
intro 25442
mp 1093 25440 25443
intro 25444
dne 25445
mp 1091 3623 25446
intro 25447
= 475 1
mp 1106 3623 3623
intro 25450
intro 25451
mp 1117 3623 25452
intro 25453
dne 25454
mp 1104 25455 3623
spec 3 1 3623
= 475 13
spec 49 5 3623
= 378 4941
subst 25460 17 0 3623 7011
subst 15948 23830 0 25459 25461
refl 1090
law 25463
subst 25458 69 0 25462 25464
subst 25449 2 1 25457 25465
subst 25449 1 127 25456 25466
mp 1091 3623 25467
intro 25468
mp 2842 25448 25469
intro 25470
dne 25471
intro 25472
intro 25473
gen 25474
gen 25475
gen 25476
gen 25477
mp 1348 25406 25478
intro 25479
mp 523 7060 3623
= 475 142
imp 25482 89
imp 2090 25483
imp 25484 89
= 2798 394
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
imp 2090 25490
imp 25491 89
imp 1307 25487
imp 25493 89
+ 2353 1
= 25495 542
imp 25496 89
imp 2033 25497
imp 25498 89
imp 3705 1843
+ 1192 1
= 25501 542
imp 25502 89
imp 2033 25503
imp 25504 89
imp 20151 1325
imp 25506 89
imp 25505 25507
imp 7103 25508
spec 7138 1 7201
spec 25509 17 25510
mp 7098 25511 3623
mp 25494 25512 3623
mp 1842 3623 3623
intro 25514
intro 25515
mp 25500 25513 25516
intro 25517
dne 25518
subst 25499 5 17 25519 3623
intro 25520
mp 1307 3623 3623
mp 25486 25522 3623
intro 25523
mp 25494 25521 25524
mp 1313 3623 25525
intro 25526
gen 25527
mp 25488 3623 25528
intro 25529
dne 25530
intro 25531
mp 25489 3623 3623
intro 25533
intro 25534
mp 25491 3623 25535
intro 25536
dne 25537
mp 25489 25532 25538
intro 25539
mp 2090 3623 3623
intro 25541
intro 25542
mp 25491 3623 25543
intro 25544
dne 25545
mp 2090 25540 25546
intro 25547
imp 2796 1752
imp 389 25492
imp 25550 89
imp 25549 25551
mp 25550 3623 3623
intro 25553
intro 25554
mp 25552 3623 25555
intro 25556
dne 25557
mp 389 25558 3623
mp 25492 25548 25559
intro 25560
mp 1278 25561 7242
intro 25562
mp 1276 25563 7250
intro 25564
mp 1281 25565 3623
mp 25485 3623 25566
intro 25567
gen 25568
mp 1283 25481 25569
intro 25570
dne 25571
intro 25572
intro 25573
intro 25574
gen 25575
gen 25576
gen 25577
gen 25578
mp 1342 25480 25579
intro 25580
= 394 208
imp 25582 89
all 25583
spec 367 142 3623
= 246 313
imp 25586 89
all 25587
imp 25588 89
= 246 591
imp 25590 89
all 25591
imp 25592 89
imp 7331 259
imp 25593 25594
spec 5603 183 5604
spec 25595 142 25596
spec 5611 17 5612
mp 5704 25598 5709
mp 25589 25597 25599
intro 25522
intro 25601
mp 1312 3623 25602
intro 25603
dne 25604
mp 1307 25600 25605
mp 3471 25585 25606
= 142 17
imp 1323 89
imp 25608 25609
imp 25610 89
* 208 142
+ 25612 127
= 25613 542
imp 25614 89
imp 20462 25615
imp 25616 89
* 208 17
+ 25618 5
= 25619 542
imp 25620 89
imp 188 25621
imp 25622 89
= 128 394
imp 25624 89
all 25625
imp 25626 89
= 8 542
imp 25628 89
all 25629
imp 25630 89
imp 25631 6249
imp 11326 25632
spec 229 142 3623
spec 25633 17 25634
* 6 127
+ 25636 17
= 25637 549
+ 58 142
= 25639 549
imp 25640 393
imp 25638 25641
imp 15766 25642
= 592 313
imp 25644 89
all 25645
imp 25646 89
+ 3125 127
= 25648 720
+ 3127 394
= 25650 720
imp 25651 219
imp 25649 25652
imp 25647 25653
all 25654
= 3484 591
imp 25656 89
all 25657
imp 25658 89
+ 3279 142
= 25660 753
= 617 753
imp 25662 219
imp 25661 25663
imp 25659 25664
all 25665
all 25666
= 599 809
= 602 809
imp 25669 219
imp 25668 25670
imp 597 25671
all 25672
all 25673
all 25674
= 599 2926
= 602 2926
imp 25677 219
imp 25676 25678
imp 597 25679
all 25680
all 25681
all 25682
all 25683
spec 611 542 3623
spec 25684 1 25685
spec 25675 5 25686
spec 25667 127 25687
spec 25655 17 25688
spec 25643 142 25689
mp 188 25690 3623
mp 25620 25691 3623
mp 25614 25692 3623
mp 15925 25635 25693
= 3484 183
imp 25695 89
all 25696
imp 25697 89
+ 2044 142
= 25699 549
+ 58 17
= 25701 549
imp 25702 25631
imp 25700 25703
imp 25698 25704
= 3365 313
imp 25706 89
all 25707
imp 25708 89
+ 3125 394
= 25710 720
+ 3127 127
= 25712 720
imp 25713 219
imp 25711 25714
imp 25709 25715
all 25716
= 3443 591
imp 25718 89
all 25719
imp 25720 89
+ 3279 542
= 25722 753
imp 25723 25663
imp 25721 25724
all 25725
all 25726
spec 25675 127 25686
spec 25727 5 25728
spec 25717 142 25729
spec 25705 17 25730
mp 20462 25731 3623
mp 25614 25732 3623
mp 25620 25733 3623
mp 25627 25694 25734
mp 25608 3623 25735
+ 25612 5
= 25613 25737
= 13890 42
imp 25739 25608
= 11092 13
imp 25741 7132
all 25742
spec 46 127 3623
spec 25743 5 25744
spec 25740 25612 25745
= 25699 1
= 549 1
= 25637 25701
subst 1751 142 17 25735 4376
refl 25619
law 25751
subst 25749 17 142 25750 25752
= 1 25637
subst 25754 25619 542 3623 25752
subst 25748 25619 25737 25753 25755
subst 25747 542 25737 25756 3623
mp 25738 25746 25757
mp 1323 25736 25758
intro 25759
intro 25760
mp 25620 3623 3623
intro 25762
intro 25763
mp 25622 3623 25764
intro 25765
dne 25766
mp 25620 25761 25767
intro 25768
mp 188 3623 3623
intro 25770
intro 25771
mp 25622 3623 25772
intro 25773
dne 25774
mp 188 25769 25775
intro 25776
+ 1461 17
= 25778 549
imp 25779 89
imp 7321 25780
imp 25781 89
subst 25782 394 208 3623 3623
mp 25623 25777 25783
intro 25784
mp 25614 3623 3623
intro 25786
intro 25787
mp 25616 3623 25788
intro 25789
dne 25790
mp 25614 25785 25791
intro 25792
mp 20462 3623 3623
intro 25794
intro 25795
mp 25616 3623 25796
intro 25797
dne 25798
mp 20462 25793 25799
intro 25800
+ 5228 142
= 25802 549
imp 25803 89
imp 11756 25804
imp 25805 89
subst 25806 394 208 3623 3623
mp 25617 25801 25807
mp 25611 3623 25808
intro 25809
gen 25810
mp 25584 25607 25811
intro 25812
dne 25813
intro 25814
intro 25815
gen 25816
gen 25817
gen 25818
gen 25819
gen 25820
gen 25821
mp 1335 25581 25822
intro 25823
= 1090 142
imp 25825 89
imp 453 25826
imp 25827 89
imp 25828 89
all 25829
imp 25830 89
imp 25831 89
all 25832
imp 25833 89
imp 259 25834
spec 1102 5 3623
spec 25835 1 25836
mp 259 25837 15255
imp 25243 89
imp 2796 206
imp 1322 89
all 25841
imp 25842 89
imp 389 25843
imp 25844 89
imp 25840 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
spec 25848 5 3623
imp 1281 25418
imp 1322 25324
all 25853
imp 25428 25350
all 25855
all 25856
spec 1292 127 3623
spec 25857 17 25858
spec 25854 5 25859
spec 25852 1 25860
mp 1094 25861 3623
mp 1288 25851 25862
intro 25863
mp 25850 3623 25864
intro 25865
gen 25866
mp 1096 3623 25867
intro 25868
dne 25869
mp 25839 3623 25870
intro 25871
gen 25872
mp 1099 25838 25873
intro 25874
dne 25875
mp 1301 3623 25876
intro 25877
imp 206 4618
+ 17505 1
= 25880 17
imp 25881 89
imp 409 25882
imp 25883 89
imp 25884 89
all 25885
imp 25886 89
imp 259 25887
imp 25888 89
imp 25879 25889
imp 25890 89
spec 1299 0 3623
mp 25879 3623 4637
mp 259 8867 3623
mp 4870 25894 7669
intro 25895
dne 25896
intro 25897
mp 25888 25893 25898
intro 25899
mp 25891 25892 25900
intro 25901
mp 1301 3623 25902
intro 25903
mp 207 25878 25904
intro 25905
dne 25906
gen 25907
gen 25908
mp 1303 25824 25909
intro 25910
= 246 183
imp 25912 89
all 25913
imp 25914 89
imp 201 259
imp 25915 25916
spec 5603 208 5604
spec 25917 17 25918
spec 5611 1 5612
mp 112 25920 15237
mp 250 25919 25921
mp 1093 3623 13104
intro 25923
dne 25924
mp 453 25922 25925
mp 523 4874 25926
mp 4869 25927 4897
intro 25928
dne 25929
intro 25930
mp 1272 3623 25931
spec 1282 1 3623
mp 1094 25933 3623
intro 25934
intro 25935
mp 1285 25932 25936
intro 25937
intro 25938
gen 25939
gen 25940
gen 25941
gen 25942
mp 1293 25911 25943
intro 25944
imp 527 6967
spec 25946 1 3623
spec 1189 17 13374
= 13399 1349
imp 25949 89
all 25950
imp 25951 89
imp 25952 89
all 25953
imp 25954 89
imp 13413 13406
imp 25955 25956
= 13722 1237
imp 25958 89
all 25959
imp 25960 89
imp 25961 89
all 25962
imp 25963 89
= 13722 1228
imp 25965 89
all 25966
imp 25967 89
imp 25968 89
all 25969
imp 25970 89
imp 1235 25971
imp 25964 25972
all 25973
spec 1222 17 13434
spec 25974 5 25975
spec 25957 0 25976
imp 13413 1356
spec 1246 5 13447
spec 25978 17 25979
= 13277 2315
imp 25981 89
all 25982
imp 25983 89
imp 25984 89
all 25985
imp 25986 89
imp 25987 13413
imp 13453 25988
spec 13462 5 13464
spec 25989 17 25990
mp 527 25991 3623
imp 7645 13349
imp 8539 8580
all 25994
spec 1247 127 3623
spec 25995 17 25996
spec 25993 5 25997
mp 1202 25998 3623
mp 13276 25992 25999
mp 13390 25980 26000
mp 13445 25977 26001
spec 1259 5 13483
mp 298 26003 3623
mp 13373 26002 26004
mp 13383 25948 26005
mp 446 25947 26006
mp 527 26007 3623
intro 26008
intro 26009
gen 26010
intro 26011
intro 26012
gen 26013
gen 26014
gen 26015
mp 1271 25945 26016
intro 26017
= 1226 14130
imp 26019 89
all 26020
imp 26021 89
imp 26022 89
all 26023
imp 26024 89
+ 17 25275
= 26026 1177
imp 26027 89
all 26028
imp 26029 89
spec 26023 0 3623
= 18554 13366
spec 26028 1 3623
= 26026 1
+ 0 163
= 1 26035
= 26035 1
+ 0 4941
spec 3 4941 3623
= 26035 2
refl 13366
law 26041
subst 26040 70 4941 12418 26042
subst 26037 26038 4941 26039 26043
subst 26036 13366 4941 26044 26042
subst 11501 4941 13366 26045 12418
subst 1324 70 13366 26046 23884
= 26026 25
refl 18554
law 26049
subst 26048 18553 0 23880 26050
subst 26034 4624 5 14221 26051
subst 26034 5 13366 26047 26052
mp 26032 26033 26053
intro 26054
mp 26030 26031 26055
intro 26056
mp 26025 3623 26057
intro 26058
gen 26059
mp 1187 3623 26060
intro 26061
dne 26062
intro 26063
gen 26064
gen 26065
mp 1261 26018 26066
intro 26067
+ 142 1650
= 13288 26069
imp 26070 89
all 26071
imp 26072 89
imp 26073 89
all 26074
imp 26075 89
+ 542 860
+ 394 862
= 26077 26078
imp 26079 89
all 26080
imp 26081 89
imp 26082 89
all 26083
imp 26084 89
* 549 378
+ 394 26086
= 26087 26069
imp 26088 89
all 26089
imp 26090 89
spec 26083 69 3623
* 542 69
+ 142 26093
+ 127 18511
= 26094 26095
spec 26089 70 3623
= 26087 1
* 12637 5
+ 142 26099
* 11627 17
+ 394 26101
= 26102 1
+ 127 12638
* 11627 5
+ 142 26105
= 26106 1
* 1 14392
+ 26108 127
* 549 163
+ 142 26110
= 1 26111
= 26111 1
+ 127 26108
spec 13891 26108 13892
= 26111 143
= 26110 1
* 542 4941
* 549 3345
= 26119 1
* 1 12637
* 5 11627
= 26122 59
= 1650 24123
spec 66 542 3623
spec 26124 17 26125
refl 26121
law 26127
subst 26123 12637 14392 26126 26128
* 6659 17
* 1011 1
* 5 1650
= 26131 26132
spec 85 542 12908
spec 26133 17 26134
* 2171 17
* 1648 127
= 26137 1461
spec 26124 1 26125
refl 26136
law 26140
subst 26138 2171 6659 26139 26141
= 1 26137
* 860 1
* 720 59
= 26144 26145
all 26146
spec 86 542 3623
spec 26147 1 26148
spec 18385 17 26149
subst 26143 26136 26118 26150 26141
subst 26120 26136 26130 26142 26151
subst 26120 26130 26121 26135 26152
subst 26120 26121 26108 26129 26153
= 26110 1650
refl 18511
law 26156
subst 26155 70 4941 12418 26157
subst 26117 26118 26108 26154 26158
refl 26095
law 26160
subst 26116 18511 26108 26159 26161
subst 26113 26114 26109 26115 26162
subst 26112 26095 26109 26163 26161
= 26106 143
= 26105 1
* 5422 5
= 26167 1
* 17 6659
* 127 1011
= 26170 1
* 4941 542
spec 12937 542 12938
* 70 542
* 163 549
= 26175 24123
refl 26174
law 26177
subst 26176 70 4941 12418 26178
= 1 26175
spec 12805 542 12948
subst 26180 26174 26169 26181 26178
subst 26171 26174 26172 26179 26182
subst 26171 26172 26108 26173 26183
* 127 1648
= 26185 268
refl 18500
law 26187
subst 26186 2171 6659 26139 26188
* 127 1650
= 19156 26190
spec 12946 542 12947
spec 26191 1 26192
subst 26168 18500 26169 26189 26193
subst 26168 26169 26108 26184 26194
= 26105 64
refl 12638
law 26197
subst 26196 12637 14392 26126 26198
subst 26166 18499 26108 26195 26199
refl 26104
law 26201
subst 26165 12638 26108 26200 26202
subst 26107 26114 26109 26115 26203
subst 26107 26109 26095 26164 26204
+ 142 64
= 13277 26206
= 1 11627
refl 12637
law 26209
subst 26208 12637 394 3623 26210
subst 26207 394 12637 26211 14375
subst 14372 26104 26095 26205 26212
subst 14399 1195 26095 26213 3623
+ 394 4941
= 26102 26215
refl 26100
law 26217
subst 26216 12637 394 3623 26218
subst 26103 1193 26095 26214 26219
* 5 14392
+ 26221 142
= 1 26102
+ 142 26221
spec 11093 26221 11094
= 26102 3475
= 26101 1
* 14392 5
* 5422 17
= 26229 1
* 17 1361
* 127 19105
= 26232 1
* 7001 542
spec 14967 542 14968
* 69 542
* 378 549
= 26237 24123
refl 26236
law 26239
subst 26238 69 7001 7004 26240
= 1 26237
spec 14977 542 14978
subst 26242 26236 26231 26243 26240
subst 26233 26236 26234 26241 26244
subst 26233 26234 26221 26235 26245
* 17 2169
* 127 18246
= 26248 268
spec 26124 5 26125
refl 26247
law 26251
subst 26249 2169 1361 26250 26252
spec 26191 5 26192
subst 26230 26247 26231 26253 26254
subst 26230 26231 26221 26246 26255
= 26101 4941
refl 26099
law 26258
subst 26257 12637 14392 26126 26259
subst 26227 26228 26221 26256 26260
subst 26226 26099 26221 26261 26218
subst 26103 26224 26222 26225 26262
subst 26223 26100 26222 26263 26218
= 26087 3475
= 26086 1
* 542 7001
* 549 2291
= 26268 1
* 5 12637
* 17 11627
= 26271 70
refl 26270
law 26273
subst 26272 12637 14392 26126 26274
* 1361 17
* 17 1650
= 19108 26277
spec 12806 542 12807
spec 26278 17 26279
* 2169 17
* 18246 127
= 26282 1461
refl 26281
law 26284
subst 26283 2169 1361 26250 26285
= 1 26282
* 18246 1
* 549 70
= 26288 26289
spec 26147 5 26148
spec 26290 17 26291
subst 26287 26281 26267 26292 26285
subst 26269 26281 26276 26286 26293
subst 26269 26276 26270 26280 26294
subst 26269 26270 26221 26275 26295
= 26086 1650
refl 26093
law 26298
subst 26297 69 7001 7004 26299
subst 26266 26267 26221 26296 26300
refl 26094
law 26302
subst 26265 26093 26221 26301 26303
subst 26098 26224 26222 26225 26304
subst 26098 26222 26100 26264 26305
subst 26098 26100 26095 26220 26306
mp 26096 26097 26307
intro 26308
mp 26091 26092 26309
intro 26310
mp 26085 3623 26311
intro 26312
gen 26313
mp 1198 3623 26314
intro 26315
dne 26316
mp 26076 3623 26317
intro 26318
gen 26319
mp 1201 3623 26320
intro 26321
dne 26322
mp 13758 3623 26323
intro 26324
gen 26325
mp 1251 3623 26326
intro 26327
dne 26328
intro 26329
intro 26330
gen 26331
gen 26332
gen 26333
gen 26334
mp 1258 26068 26335
intro 26336
spec 13283 1 3623
= 1228 1226
spec 13271 5 3623
+ 142 6105
= 1 26341
refl 1226
law 26343
subst 26342 1226 1228 3623 26344
mp 26339 26340 26345
intro 26346
mp 13273 26338 26347
intro 26348
mp 13285 3623 26349
intro 26350
gen 26351
mp 1231 3623 26352
intro 26353
dne 26354
mp 13276 3623 26355
intro 26356
gen 26357
mp 1234 3623 26358
intro 26359
dne 26360
intro 26361
gen 26362
gen 26363
gen 26364
mp 1248 26337 26365
intro 26366
= 2305 7368
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
all 26372
imp 26373 89
= 13595 26069
imp 26375 89
all 26376
imp 26377 89
imp 26378 89
all 26379
imp 26380 89
= 18238 26078
imp 26382 89
all 26383
imp 26384 89
imp 26385 89
all 26386
imp 26387 89
+ 720 2974
+ 542 2976
= 26389 26390
imp 26391 89
all 26392
imp 26393 89
imp 26394 89
all 26395
imp 26396 89
* 720 148
+ 549 26398
= 26399 26078
imp 26400 89
all 26401
imp 26402 89
spec 26395 150 3623
* 549 150
+ 542 26405
* 549 25
+ 142 26407
= 26406 26408
spec 26401 25 3623
= 26399 1
+ 14478 1648
+ 549 14732
* 720 17
+ 26413 26414
= 26415 1
+ 394 18246
+ 26417 1648
+ 542 7168
+ 26419 26414
= 26420 1
+ 13288 18246
+ 542 26414
+ 26423 7168
= 26424 1
+ 26069 18246
+ 18286 7168
= 26427 1
+ 19105 142
+ 24123 26429
* 720 150
+ 394 26431
= 1 26432
= 26432 1
+ 24123 19105
+ 142 26435
+ 1431 5453
+ 394 26437
= 26438 1
+ 142 19105
+ 24123 26440
+ 394 5453
+ 1431 26442
+ 1431 1
= 26443 26444
spec 11093 19105 11094
refl 26441
law 26447
subst 26445 26440 26429 26446 26448
+ 394 26444
+ 1431 3475
= 26450 26451
spec 24293 24123 24294
spec 26452 19105 26453
subst 26439 26441 26430 26449 26454
= 26432 3475
= 26431 1
* 549 42
* 720 3148
= 26459 1
+ 1650 18246
+ 860 7168
= 26462 1
+ 24123 18246
+ 1431 7168
= 26465 26444
* 1 720
= 862 26467
spec 66 549 3623
spec 26468 17 26469
refl 26464
law 26471
subst 26466 18246 19105 26470 26472
+ 1 7168
= 26462 26474
spec 26468 1 26469
refl 26461
law 26477
subst 26475 1650 24123 26476 26478
subst 26463 26464 26435 26473 26479
* 720 8
+ 860 862
= 26481 26482
* 753 8
+ 2974 2976
= 26484 26485
all 26486
spec 74 549 3623
spec 26487 1 26488
spec 26483 17 26489
subst 26460 26461 26435 26480 26490
= 26431 862
refl 26407
law 26493
subst 26492 25 42 7341 26494
subst 26457 26458 26435 26491 26495
refl 26408
law 26497
subst 26456 26407 26435 26496 26498
subst 26434 26436 26430 26455 26499
subst 26433 26408 26430 26500 26498
+ 24123 142
+ 26502 19105
+ 1431 394
+ 26504 5453
= 26505 1
+ 26504 1
= 26507 26451
* 17 753
+ 26509 5
+ 26510 1
+ 26509 8
= 26511 26512
all 26513
spec 23 24123 3623
spec 26514 142 26515
spec 26508 19105 26516
subst 26506 26441 26430 26449 26517
+ 26502 18246
+ 26504 7168
= 26520 26507
refl 26519
law 26522
subst 26521 18246 19105 26470 26523
= 26427 26474
= 18286 1
+ 142 24123
spec 11093 24123 11094
= 18286 3475
refl 26069
law 26530
subst 26529 1650 24123 26476 26531
subst 26526 26527 26502 26528 26532
refl 26426
law 26534
subst 26525 26069 26502 26533 26535
subst 26428 26519 26503 26524 26536
subst 26428 26503 26430 26518 26537
subst 26428 26430 26408 26501 26538
= 26424 26474
refl 26422
law 26541
subst 26540 13288 26069 3623 26542
subst 26425 26426 26408 26539 26543
+ 19105 394
+ 1011 26545
= 1 26424
+ 1011 394
+ 26548 19105
* 17 720
+ 26550 542
+ 26551 5453
= 26552 1
+ 394 19105
+ 1011 26554
+ 542 5453
+ 26550 26556
+ 26550 1
= 26557 26558
spec 11822 19105 11823
refl 26555
law 26561
subst 26559 26554 26545 26560 26562
+ 26551 1
+ 26550 3641
= 26564 26565
+ 24421 5
+ 26567 1
+ 24421 8
= 26568 26569
all 26570
spec 23 1011 3623
spec 26571 394 26572
spec 26566 19105 26573
subst 26553 26555 26546 26563 26574
+ 26548 18246
+ 26551 7168
= 26577 26564
refl 26576
law 26579
subst 26578 18246 19105 26470 26580
= 26423 1
+ 394 1011
spec 11822 1011 11823
= 26423 3641
spec 26468 5 26469
refl 13288
law 26587
subst 26585 1648 1011 26586 26588
subst 26582 26583 26548 26584 26589
subst 26540 13288 26548 26590 26542
subst 26425 26576 26549 26581 26591
subst 26425 26549 26546 26575 26592
subst 26547 26422 26546 26593 26542
+ 26545 1011
+ 5453 542
+ 26596 26550
= 26597 1
+ 19105 26548
+ 5453 26558
+ 5453 1
+ 26550 26601
= 26600 26602
* 142 753
+ 26604 8
+ 26604 1
+ 5 26606
= 26605 26607
all 26608
spec 34 19105 3623
spec 26609 1011 26610
spec 26603 394 26611
+ 19105 26583
+ 542 26550
+ 5453 26614
= 26615 26601
refl 26613
law 26617
subst 26616 26583 26548 26584 26618
+ 26596 1
+ 5453 3641
= 26620 26621
+ 26604 5
+ 26623 1
= 26624 26605
all 26625
spec 23 19105 3623
spec 26626 394 26627
spec 26622 1011 26628
subst 26598 26613 26599 26619 26629
subst 26598 26599 26546 26612 26630
+ 26545 1648
+ 26596 26414
= 26633 26620
refl 26632
law 26635
subst 26634 1648 1011 26586 26636
+ 1 26414
= 26420 26638
= 26419 1
= 26419 3641
refl 26417
law 26642
subst 26641 18246 19105 26470 26643
subst 26640 26554 26545 26560 26644
refl 26418
law 26646
subst 26639 26417 26545 26645 26647
subst 26421 26632 26595 26637 26648
subst 26421 26595 26546 26631 26649
subst 26421 26546 26422 26594 26650
subst 26421 26422 26408 26544 26651
= 26415 26638
refl 26412
law 26654
subst 26653 14478 26417 3623 26655
subst 26416 26418 26408 26652 26656
+ 5422 542
+ 1011 26658
= 1 26415
+ 26658 1011
* 142 720
+ 26662 549
+ 26663 26550
= 26664 1
+ 1011 542
+ 5422 26666
+ 26662 26558
+ 26662 1
+ 26550 26669
= 26668 26670
* 394 753
+ 26672 8
+ 26672 1
+ 5 26674
= 26673 26675
all 26676
spec 34 5422 3623
spec 26677 1011 26678
spec 26671 542 26679
+ 542 1011
+ 5422 26681
+ 549 26550
+ 26662 26683
= 26684 26669
+ 1 549
= 3838 26686
spec 15 542 3623
spec 26687 1011 26688
refl 26682
law 26690
subst 26685 26681 26666 26689 26691
+ 26663 1
+ 26662 3838
= 26693 26694
+ 26672 5
+ 26696 1
= 26697 26673
all 26698
spec 23 5422 3623
spec 26699 542 26700
spec 26695 1011 26701
subst 26665 26682 26667 26692 26702
subst 26665 26667 26659 26680 26703
+ 26658 1648
+ 26663 26414
= 26706 26693
refl 26705
law 26708
subst 26707 1648 1011 26586 26709
= 26413 1
+ 542 5422
spec 26687 5422 26688
= 26413 3838
spec 26468 127 26469
refl 14478
law 26716
subst 26714 11627 5422 26715 26717
subst 26711 26712 26658 26713 26718
subst 26653 14478 26658 26719 26655
subst 26416 26705 26661 26710 26720
subst 26416 26661 26659 26704 26721
subst 26660 26412 26659 26722 26655
+ 1011 5422
+ 542 26724
+ 26550 26662
+ 549 26726
= 26727 1
+ 1011 26712
+ 549 26662
+ 26550 26730
= 26731 26558
refl 26729
law 26733
subst 26732 26712 26658 26713 26734
+ 549 26558
+ 26550 3838
= 26736 26737
+ 720 8
+ 5 3920
= 26739 26740
all 26741
spec 34 542 3623
spec 26742 1011 26743
spec 26738 5422 26744
subst 26728 26729 26659 26735 26745
= 26399 3838
= 26398 1
* 549 3148
* 720 2658
= 26750 1
+ 1648 11627
+ 26414 14732
= 26753 1
+ 1011 11627
+ 26550 14732
= 26756 26558
refl 26755
law 26758
subst 26757 11627 5422 26715 26759
+ 1 14732
= 26753 26761
refl 26752
law 26763
subst 26762 1648 1011 26586 26764
subst 26754 26755 26724 26760 26765
* 720 25
+ 26414 862
= 26767 26768
spec 26487 5 26488
spec 26769 127 26770
subst 26751 26752 26724 26766 26771
= 26398 862
spec 13891 5 13892
refl 26405
law 26775
subst 26773 150 3148 26774 26776
subst 26748 26749 26724 26772 26777
refl 26406
law 26779
subst 26747 26405 26724 26778 26780
subst 26411 26725 26659 26746 26781
subst 26411 26659 26412 26723 26782
subst 26411 26412 26408 26657 26783
mp 26409 26410 26784
intro 26785
mp 26403 26404 26786
intro 26787
mp 26397 3623 26788
intro 26789
gen 26790
mp 26072 3623 26791
intro 26792
dne 26793
mp 26388 3623 26794
intro 26795
gen 26796
mp 26075 3623 26797
intro 26798
dne 26799
mp 26381 3623 26800
intro 26801
gen 26802
mp 1198 3623 26803
intro 26804
dne 26805
mp 26374 3623 26806
intro 26807
gen 26808
mp 1201 3623 26809
intro 26810
dne 26811
intro 26812
intro 26813
gen 26814
gen 26815
gen 26816
gen 26817
mp 1224 26367 26818
intro 26819
+ 127 161
= 1227 26821
imp 26822 89
all 26823
imp 26824 89
= 1227 161
imp 26826 89
all 26827
imp 26828 89
= 1194 7545
imp 26830 89
all 26831
imp 26832 89
= 1194 142
imp 26834 89
all 26835
imp 26836 89
imp 26833 26837
imp 6596 26838
= 2171 18
imp 26840 89
all 26841
imp 26842 89
= 2171 17
imp 26844 89
all 26845
imp 26846 89
imp 26843 26847
imp 7623 26848
all 26849
spec 1174 127 3623
spec 26850 17 26851
spec 26839 163 26852
= 163 163
spec 26827 5 3623
refl 163
law 26856
mp 26854 26855 26857
intro 26858
mp 26829 26853 26859
= 268 1176
spec 26823 1 3623
= 1 26821
refl 1176
law 26864
subst 26863 1176 1177 3623 26865
+ 0 1225
= 1 26867
= 26867 1
+ 0 1461
spec 3 1461 3623
= 26867 2
refl 1177
law 26873
subst 26872 268 1461 12914 26874
subst 26869 26870 1461 26871 26875
subst 26868 1177 1461 26876 26874
subst 11992 1461 1177 26877 12914
subst 11992 1177 1176 26866 26878
mp 26861 26862 26879
intro 26880
mp 26825 26860 26881
mp 1252 3623 26882
intro 26883
gen 26884
mp 1180 3623 26885
intro 26886
dne 26887
mp 272 3623 26888
intro 26889
gen 26890
mp 1183 3623 26891
intro 26892
dne 26893
intro 26894
gen 26895
gen 26896
mp 1191 26820 26897
intro 26898
= 268 7389
imp 26900 89
all 26901
imp 26902 89
= 1227 18
imp 26904 89
all 26905
imp 26906 89
imp 26907 2699
imp 17002 26908
= 1194 18
imp 26910 89
all 26911
imp 26912 89
imp 26913 6596
imp 6884 26914
all 26915
spec 1169 17 3623
spec 26916 1 26917
spec 26909 5 26918
mp 1165 26919 3623
spec 7339 1 17566
subst 2699 8 13 26921 3623
mp 26903 26920 26922
intro 26923
intro 26924
gen 26925
gen 26926
gen 26927
mp 1175 26899 26928
intro 26929
= 1227 2679
imp 26931 89
all 26932
+ 14210 1
= 26934 142
imp 26935 89
all 26936
imp 26937 89
spec 102 142 3623
subst 7623 0 17 4897 26939
intro 26940
spec 1156 17 3623
+ 0 142
= 7492 26943
imp 26944 89
all 26945
imp 26946 89
+ 0 5
= 14354 26948
imp 26949 89
all 26950
imp 26951 89
imp 26952 20613
+ 505 1
= 26954 18
imp 26955 89
all 26956
imp 26957 89
imp 26958 8819
all 26959
spec 181 17 3623
spec 26960 0 26961
spec 26953 127 26962
= 26934 26943
imp 26964 89
all 26965
imp 26966 89
= 7492 14210
imp 26968 89
all 26969
imp 26970 89
= 7506 2239
imp 26972 89
all 26973
imp 26974 89
+ 2239 1
= 26976 5
imp 26977 89
all 26978
imp 26979 89
imp 26980 7518
imp 26975 26981
+ 0 127
spec 7533 2679 7534
spec 26982 26983 26984
= 2660 2679
= 7491 1
imp 26987 7518
spec 125 2660 3623
spec 26988 2679 26989
= 1 14210
spec 13891 17 13892
refl 2679
law 26993
subst 26991 2679 2660 26992 26994
mp 26986 26990 26995
mp 26971 26985 26996
= 143 26943
imp 26998 89
all 26999
imp 27000 89
= 26976 394
imp 27002 89
all 27003
imp 27004 89
imp 6829 26980
imp 27005 27006
+ 17741 1
= 27008 17
imp 27009 89
all 27010
imp 27011 89
= 27008 5
imp 27013 89
all 27014
imp 27015 89
imp 123 27016
imp 27012 27017
all 27018
spec 140 2679 3623
spec 27019 127 27020
spec 27007 26983 27021
mp 26938 27022 3623
= 127 26983
imp 4267 6829
spec 125 127 3623
spec 27025 26983 27026
= 1 26943
spec 3 127 3623
refl 26983
law 27030
subst 27028 26983 127 27029 27031
mp 27024 27027 27032
mp 27001 27023 27033
mp 26967 26997 27034
mp 26947 26963 27035
mp 20581 26942 27036
mp 1104 26941 27037
intro 27038
= 25501 142
imp 27040 89
all 27041
imp 27042 89
= 26934 1192
imp 27044 89
all 27045
imp 27046 89
= 26976 12637
imp 27048 89
all 27049
imp 27050 89
= 16016 5
imp 27052 89
all 27053
imp 27054 89
imp 27055 26980
imp 27051 27056
spec 27019 1227 27020
spec 27057 127 27058
= 2679 1227
= 14210 1
imp 27061 26980
spec 125 2679 3623
spec 27062 1227 27063
= 1 1192
refl 1227
law 27066
subst 27065 1227 2679 3623 27067
mp 27060 27064 27068
mp 27047 27059 27069
= 14906 142
imp 27071 89
all 27072
imp 27073 89
= 25501 6105
imp 27075 89
all 27076
imp 27077 89
= 16016 11586
imp 27079 89
all 27080
imp 27081 89
+ 11586 1
= 27083 5
imp 27084 89
all 27085
imp 27086 89
imp 27087 27055
imp 27082 27088
+ 11627 1
= 27090 17
imp 27091 89
all 27092
imp 27093 89
= 27090 5
imp 27095 89
all 27096
imp 27097 89
imp 123 27098
imp 27094 27099
all 27100
spec 140 1227 3623
spec 27101 1225 27102
spec 27089 127 27103
imp 11794 89
all 27105
imp 27106 89
= 16016 2169
imp 27108 89
all 27109
imp 27110 89
imp 123 27111
imp 27107 27112
= 3838 549
imp 27114 89
all 27115
imp 27116 89
+ 18246 1
= 27118 1648
imp 27119 89
all 27120
imp 27121 89
imp 123 27122
imp 27117 27123
all 27124
= 3920 127
imp 27126 89
all 27127
imp 27128 89
+ 26414 1
= 27130 163
imp 27131 89
all 27132
imp 27133 89
imp 123 27134
imp 27129 27135
all 27136
all 27137
spec 172 142 3623
spec 27138 142 27139
spec 27125 1 27140
spec 27113 5 27141
spec 107 142 3623
mp 7555 27142 27143
mp 219 27144 4588
mp 27078 27104 27145
= 1225 127
= 6105 1
imp 27148 27087
spec 125 1225 3623
spec 27149 127 27150
mp 27147 27151 3623
mp 27074 27146 27152
mp 27043 27070 27153
mp 26938 27039 27154
mp 17006 3623 27155
intro 27156
= 2171 142
imp 27158 89
all 27159
imp 27160 89
spec 27159 1 3623
= 7359 14210
+ 1 2169
= 27164 13890
= 2169 142
imp 27165 27166
+ 1 18246
= 27168 13
= 18246 5
imp 27169 27170
all 27171
spec 46 1194 3623
spec 27172 127 27173
spec 27167 142 27174
= 2305 1
+ 6105 1194
+ 11586 2169
= 27178 1
* 394 25
* 542 150
= 27181 1
= 27181 2171
refl 27180
law 27184
subst 27183 25 5 3623 27185
subst 27182 1192 14210 3623 27186
= 1 27181
* 542 128
+ 11586 2171
= 27189 27190
* 549 8
+ 1648 1650
= 27192 27193
all 27194
spec 74 394 3623
spec 27195 17 27196
spec 27191 1 27197
subst 27188 27180 27177 27198 27185
subst 27179 27180 14210 27187 27199
= 2305 27164
= 1 11586
refl 6105
law 27203
subst 27202 6105 142 3623 27204
refl 7359
law 27206
subst 27201 142 6105 27205 27207
subst 27176 27177 14210 27200 27208
mp 27163 27175 27209
mp 17003 27162 27210
intro 27211
mp 27161 3623 27212
intro 27213
gen 27214
mp 122 3623 27215
intro 27216
dne 27217
mp 17006 3623 27218
intro 27219
mp 215 27157 27220
intro 27221
dne 27222
mp 17006 3623 27223
intro 27224
gen 27225
mp 26933 3623 27226
intro 27227
dne 27228
mp 17002 3623 27229
intro 27230
gen 27231
mp 271 3623 27232
intro 27233
dne 27234
intro 27235
intro 27236
gen 27237
gen 27238
gen 27239
mp 1170 26930 27240
intro 27241
spec 228 0 4626
mp 1155 27243 3623
mp 112 27244 15237
intro 27245
gen 27246
mp 1157 27242 27247
intro 27248
intro 12457
intro 27250
gen 27251
intro 27252
gen 27253
gen 27254
mp 1152 27249 27255
intro 27256
imp 1118 89
all 27258
imp 27259 89
imp 25311 89
all 27261
imp 27262 89
spec 27261 1 3623
imp 1281 25311
imp 1322 25336
all 27266
imp 25428 25362
all 27268
all 27269
spec 1122 127 3623
spec 27270 17 27271
spec 27267 5 27272
spec 27265 1 27273
mp 1094 27274 3623
mp 1118 27264 27275
intro 27276
mp 27263 3623 27277
intro 27278
gen 27279
mp 1096 3623 27280
intro 27281
dne 27282
mp 27260 3623 27283
intro 27284
gen 27285
mp 1099 25838 27286
intro 27287
dne 27288
mp 1141 3623 27289
intro 27290
imp 206 22552
+ 59 17
= 27293 17
imp 27294 89
all 27295
imp 27296 89
imp 27297 89
imp 201 27298
imp 27299 89
imp 259 27300
imp 27301 89
imp 27292 27302
imp 27303 89
spec 1139 5 3623
mp 27292 3623 22559
mp 27301 27306 25898
intro 27307
mp 27304 27305 27308
intro 27309
mp 1141 3623 27310
intro 27311
mp 207 27291 27312
intro 27313
dne 27314
gen 27315
gen 27316
mp 1143 27257 27317
intro 27318
mp 1106 3623 25931
mp 453 3623 25925
spec 1109 5 3623
mp 1093 3623 25443
intro 27323
dne 27324
mp 1091 27322 27325
intro 27326
mp 1111 27321 27327
intro 27328
intro 27329
mp 1115 27320 27330
intro 27331
intro 27332
gen 27333
gen 27334
gen 27335
gen 27336
mp 1123 27319 27337
intro 27338
mp 259 7693 3623
imp 3172 89
all 27341
imp 27342 89
imp 25250 89
all 27344
imp 27345 89
+ 3127 5
= 27347 142
imp 27348 89
all 27349
imp 27350 89
imp 27351 89
imp 15213 27352
imp 27353 89
imp 27354 89
all 27355
spec 330 1 3623
spec 329 17 27357
+ 3279 1
= 27359 394
imp 27360 89
imp 1890 27361
imp 27362 89
imp 27363 89
all 27364
imp 27365 89
imp 27366 89
all 27367
imp 27368 89
+ 598 1
= 27370 542
imp 27371 89
imp 21553 27372
imp 27373 89
imp 27374 89
all 27375
imp 27376 89
imp 27377 89
all 27378
imp 27379 89
spec 27378 1 3623
imp 616 27349
imp 27382 89
spec 27364 5 3623
mp 616 3623 3623
mp 27348 27385 3623
intro 27386
mp 27383 27384 27387
intro 27388
mp 27366 27381 27389
intro 27390
mp 27380 3623 27391
intro 27392
gen 27393
mp 27350 3623 27394
intro 27395
dne 27396
intro 27397
mp 27351 3623 3623
intro 27399
intro 27400
mp 27353 3623 27401
intro 27402
dne 27403
mp 27351 27398 27404
intro 27405
mp 15213 3623 3623
intro 27407
intro 27408
mp 27353 3623 27409
intro 27410
dne 27411
mp 15213 27406 27412
intro 27413
mp 27354 27414 3623
mp 27369 3623 27415
intro 27416
gen 27417
mp 27356 27358 27418
intro 27419
dne 27420
subst 27346 208 5 7715 27421
mp 27343 3623 27422
intro 27423
gen 27424
mp 211 27340 27425
intro 27426
dne 27427
intro 27428
gen 27429
gen 27430
mp 1103 27339 27431
intro 27432
imp 1430 89
all 27434
imp 27435 89
imp 1087 27436
all 27437
imp 1403 89
all 27439
imp 27440 89
ind 1087
spec 27439 51 3623
spec 1009 1 3623
mp 1009 27443 27444
intro 27445
mp 27441 27442 27446
imp 3344 89
all 27448
imp 27449 89
spec 27448 4941 3623
s 12216
+ 27452 1
= 27453 3319
imp 27454 89
all 27455
imp 27456 89
+ 3324 12216
= 17 27458
imp 27459 89
all 27460
imp 27461 89
imp 27462 89
imp 27457 27463
imp 27464 89
imp 27465 89
imp 3316 27466
imp 27467 89
imp 27468 89
imp 804 27469
imp 27470 89
imp 27471 89
all 27472
imp 27473 89
imp 27474 89
all 27475
imp 27476 89
imp 1460 27477
= 5424 1055
imp 27479 89
all 27480
imp 27481 89
+ 1060 5422
= 17 27483
imp 27484 89
all 27485
imp 27486 89
imp 27487 89
imp 27482 27488
imp 27489 89
imp 27490 89
imp 5216 27491
imp 27492 89
imp 27493 89
imp 804 27494
imp 27495 89
imp 27496 89
all 27497
imp 27498 89
imp 27499 89
all 27500
imp 27501 89
imp 1532 27502
all 27503
spec 1083 17 3623
spec 27504 5 27505
spec 27478 1 27506
mp 1041 27507 3623
mp 1080 27451 27508
intro 27509
mp 27450 3623 27510
intro 27511
gen 27512
mp 1086 3623 27513
intro 27514
dne 27515
intro 27516
gen 27517
mp 27438 27447 27518
gen 27519
mp 1089 27433 27520
intro 27521
s 12589
+ 27523 1
= 27524 5009
imp 27525 89
all 27526
imp 27527 89
+ 5014 12589
= 17 27529
imp 27530 89
all 27531
imp 27532 89
imp 27533 89
imp 27528 27534
imp 27535 89
imp 27536 89
imp 5309 27537
imp 27538 89
imp 27539 89
imp 804 27540
imp 27541 89
imp 27542 89
all 27543
imp 27544 89
imp 27545 89
all 27546
imp 27547 89
imp 2116 355
imp 5003 27549
all 27550
all 27551
imp 27552 89
imp 27536 27553
imp 27554 89
imp 27555 89
all 27556
imp 27557 89
imp 27558 89
all 27559
imp 5041 22758
all 27561
all 27562
imp 27563 89
imp 5060 27564
imp 27565 89
imp 27566 89
all 27567
imp 27568 89
imp 27569 89
all 27570
imp 27571 89
imp 21291 355
imp 713 27573
all 27574
all 27575
imp 27576 89
imp 709 27577
imp 27578 89
imp 27579 89
all 27580
imp 27581 89
imp 27582 89
all 27583
imp 27584 89
all 27585
all 27586
spec 745 5 3623
spec 27587 1 27588
spec 743 313 27589
spec 27572 2289 27590
s 14023
+ 27592 1
= 27593 5047
imp 27594 89
all 27595
imp 27596 89
+ 5052 14023
= 17 27598
imp 27599 89
all 27600
imp 27601 89
imp 27602 89
imp 27597 27603
imp 27604 89
imp 27605 89
imp 5349 27606
imp 27607 89
imp 27608 89
imp 804 27609
imp 27610 89
imp 27611 89
all 27612
imp 27613 89
imp 27614 89
all 27615
imp 27616 89
imp 19754 2942
all 27618
all 27619
* 549 753
s 27621
+ 27622 1
s 2946
* 27624 5
s 27625
= 27623 27626
imp 27627 89
all 27628
imp 27629 89
* 1 27626
+ 27631 27621
= 17 27632
imp 27633 89
all 27634
imp 27635 89
imp 27636 89
imp 27630 27637
imp 27638 89
imp 27639 89
imp 27620 27640
imp 27641 89
imp 27642 89
imp 804 27643
imp 27644 89
imp 27645 89
all 27646
imp 27647 89
imp 27648 89
all 27649
imp 27650 89
= 127 797
imp 27652 89
all 27653
imp 27654 89
imp 27655 89
imp 795 27656
imp 27657 89
= 394 821
imp 27659 89
all 27660
imp 27661 89
imp 27662 89
imp 819 27663
imp 27664 89
imp 19711 27665
imp 5041 27666
all 27667
all 27668
= 127 27598
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
imp 27597 27674
imp 27675 89
imp 27676 89
imp 27669 27677
imp 27678 89
imp 27679 89
imp 27658 27680
imp 27681 89
imp 27682 89
all 27683
imp 27684 89
spec 27649 5 3623
spec 27683 1 3623
= 789 16307
imp 27688 89
all 27689
imp 27690 89
+ 20618 51
= 142 27692
imp 27693 89
all 27694
imp 27695 89
imp 27696 89
imp 27691 27697
imp 27698 89
= 246 1042
imp 27700 89
all 27701
imp 27702 89
= 246 3309
imp 27704 89
all 27705
imp 27706 89
* 51 142
s 27708
= 7 27709
imp 27710 89
all 27711
imp 27712 89
* 1 27709
+ 27714 5
= 394 27715
imp 27716 89
all 27717
imp 27718 89
imp 27719 89
imp 27713 27720
imp 27721 89
imp 27722 20600
imp 27707 27723
spec 27551 0 3623
spec 27724 51 27725
spec 250 394 3623
mp 27703 27726 27727
mp 27699 27728 3623
mp 804 3623 27729
* 813 394
s 27731
= 1505 27732
imp 27733 89
all 27734
imp 27735 89
* 1 27732
+ 27737 1503
= 542 27738
imp 27739 89
all 27740
imp 27741 89
imp 27742 89
imp 27736 27743
imp 27744 89
= 8436 2946
imp 27746 89
all 27747
imp 27748 89
= 2455 3768
imp 27750 89
all 27751
imp 27752 89
* 2454 542
s 27754
= 7 27755
imp 27756 89
all 27757
imp 27758 89
* 1 27755
+ 27760 5
= 549 27761
imp 27762 89
all 27763
imp 27764 89
imp 27765 89
imp 27759 27766
imp 27767 89
* 2454 142
s 27769
= 7 27770
imp 27771 89
all 27772
imp 27773 89
* 1 27770
+ 27775 5
= 394 27776
imp 27777 89
all 27778
imp 27779 89
imp 27780 89
imp 27774 27781
imp 27782 89
imp 27768 27783
imp 27753 27784
imp 729 2116
imp 19754 27786
all 27787
spec 27788 6 3623
spec 27785 26467 27789
= 2455 6
imp 27791 89
all 27792
imp 27793 89
imp 7321 27794
spec 190 6 3623
spec 27795 549 27796
mp 1617 27797 3623
mp 27749 27790 27798
= 812 27755
imp 27800 89
all 27801
imp 27802 89
+ 27760 810
= 549 27804
imp 27805 89
all 27806
imp 27807 89
imp 27808 89
imp 27803 27809
imp 27810 89
imp 1935 27811
imp 7167 27812
* 813 549
s 27814
= 2929 27815
imp 27816 89
all 27817
imp 27818 89
* 1 27815
+ 27820 2927
= 720 27821
imp 27822 89
all 27823
imp 27824 89
imp 27825 89
imp 27819 27826
imp 27827 89
imp 729 27828
imp 2925 27829
all 27830
spec 27831 5 3623
spec 27813 1 27832
mp 1617 27833 3623
all 27788
imp 21165 763
all 27836
all 27837
imp 654 1935
imp 19719 27839
imp 27838 27840
= 184 3967
imp 27842 89
all 27843
imp 27844 89
imp 1913 729
imp 27845 27846
all 27847
all 27848
imp 2116 729
imp 19754 27850
imp 27849 27851
all 27852
imp 19652 762
imp 541 27854
all 27855
all 27856
imp 558 762
imp 770 27858
imp 27857 27859
all 27860
all 27861
imp 19798 19543
imp 541 27863
all 27864
all 27865
imp 8936 1913
imp 770 27867
imp 27866 27868
all 27869
all 27870
all 27871
imp 19820 558
imp 541 27873
all 27874
all 27875
imp 777 19652
imp 770 27877
imp 27876 27878
all 27879
all 27880
all 27881
all 27882
= 3958 755
imp 27884 89
all 27885
imp 27886 89
imp 27887 89
imp 752 27888
imp 27889 89
imp 27890 558
imp 541 27891
all 27892
all 27893
= 900 551
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
imp 548 27899
imp 27900 89
imp 777 27901
imp 770 27902
imp 27894 27903
all 27904
all 27905
all 27906
all 27907
all 27908
spec 786 394 3623
spec 27909 142 27910
spec 27883 127 27911
spec 27872 17 27912
spec 27862 3309 27913
spec 27853 5 27914
spec 27841 1 27915
mp 27835 27916 3623
mp 5003 27917 3623
mp 355 27918 3623
mp 2116 27834 27919
mp 27745 27799 27920
intro 27921
mp 1617 27922 20325
mp 1517 3623 27923
intro 27924
* 17 809
s 27926
+ 27927 1
* 7716 142
s 27929
= 27928 27930
imp 27931 89
all 27932
imp 27933 89
* 1 27930
+ 27935 27926
= 394 27936
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
imp 27934 27941
imp 27942 89
s 3768
* 27944 142
s 27945
= 812 27946
imp 27947 89
all 27948
imp 27949 89
* 1 27946
+ 27951 810
= 394 27952
imp 27953 89
all 27954
imp 27955 89
imp 27956 89
imp 27950 27957
imp 27958 89
= 3443 23023
imp 27960 89
all 27961
imp 27962 89
+ 23028 549
= 142 27964
imp 27965 89
all 27966
imp 27967 89
imp 27968 89
imp 27963 27969
imp 27970 89
= 3767 23050
imp 27972 89
all 27973
imp 27974 89
+ 23055 720
= 394 27976
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
imp 27975 27981
imp 27982 89
imp 23075 25748
imp 27983 27984
spec 23107 542 23108
spec 27985 1 27986
* 2946 394
s 27988
= 3443 27989
imp 27990 89
all 27991
imp 27992 89
* 1 27989
+ 27994 549
= 542 27995
imp 27996 89
all 27997
imp 27998 89
imp 27999 89
imp 27993 28000
imp 28001 89
* 3768 542
s 28003
= 7 28004
imp 28005 89
all 28006
imp 28007 89
* 1 28004
+ 28009 5
= 549 28010
imp 28011 89
all 28012
imp 28013 89
imp 28014 89
imp 28008 28015
imp 28016 89
imp 28017 23075
imp 22024 28018
spec 27788 549 3623
spec 28019 542 28020
mp 22020 28021 22048
mp 28002 28022 3623
mp 27971 27987 28023
mp 23036 28024 23112
subst 27959 542 1 28025 3623
subst 27943 549 5 20503 28026
mp 1517 3623 28027
intro 28028
mp 20101 27925 28029
intro 28030
dne 28031
intro 28032
intro 28033
gen 28034
gen 28035
mp 5309 3623 28036
mp 27536 28037 3623
intro 28038
mp 27539 27730 28039
intro 28040
mp 27542 27687 28041
intro 28042
mp 27685 27686 28043
intro 28044
intro 28045
mp 27552 3623 3623
intro 28047
intro 28048
mp 27554 3623 28049
intro 28050
dne 28051
mp 27552 28046 28052
intro 28053
mp 27536 3623 3623
intro 28055
intro 28056
mp 27554 3623 28057
intro 28058
dne 28059
mp 27536 28054 28060
intro 28061
mp 27555 28062 3623
mp 27651 3623 28063
intro 28064
gen 28065
mp 27557 3623 28066
intro 28067
dne 28068
mp 27617 3623 28069
intro 28070
gen 28071
mp 27560 27591 28072
intro 28073
dne 28074
intro 28075
mp 709 3623 3623
intro 28077
intro 28078
mp 1031 3623 28079
intro 28080
dne 28081
mp 709 28076 28082
intro 28083
mp 1029 3623 3623
intro 28085
intro 28086
mp 1031 3623 28087
intro 28088
dne 28089
mp 1029 28084 28090
intro 28091
mp 1032 3623 3623
intro 28093
intro 28094
mp 1034 3623 28095
intro 28096
dne 28097
mp 1032 28092 28098
intro 28099
mp 1034 3623 25121
intro 28101
dne 28102
mp 804 28100 28103
intro 28104
mp 1035 28105 3623
mp 27548 3623 28106
intro 28107
gen 28108
mp 1037 3623 28109
intro 28110
dne 28111
mp 5306 3623 28112
intro 28113
gen 28114
mp 1040 3623 28115
intro 28116
dne 28117
intro 28118
gen 28119
gen 28120
gen 28121
mp 1084 27522 28122
intro 28123
= 51 797
imp 28125 89
all 28126
imp 28127 89
imp 28128 89
imp 795 28129
imp 28130 89
= 51 348
imp 28132 89
all 28133
imp 28134 89
imp 28135 89
imp 337 28136
imp 28137 89
s 12522
+ 28139 1
= 28140 815
imp 28141 89
all 28142
imp 28143 89
+ 820 12522
= 51 28145
imp 28146 89
all 28147
imp 28148 89
imp 28149 89
imp 28144 28150
imp 28151 89
imp 28138 28152
imp 978 28153
all 28154
all 28155
imp 28131 89
imp 28156 28157
imp 28158 89
imp 28159 89
imp 28131 28160
imp 28161 89
imp 28162 89
all 28163
imp 28164 89
spec 1007 51 3623
s 2414
= 789 28167
imp 28168 89
all 28169
imp 28170 89
* 1 28167
+ 28172 51
= 51 28173
imp 28174 89
all 28175
imp 28176 89
imp 28177 89
imp 28171 28178
imp 28179 89
* 183 51
s 28181
= 7 28182
imp 28183 89
all 28184
imp 28185 89
* 1 28182
+ 28187 5
= 51 28188
imp 28189 89
all 28190
imp 28191 89
imp 28192 89
imp 28186 28193
imp 28194 89
+ 16443 1
* 813 51
s 28197
= 28196 28198
imp 28199 89
all 28200
imp 28201 89
* 1 28198
+ 28203 3345
= 51 28204
imp 28205 89
all 28206
imp 28207 89
imp 28208 89
imp 28202 28209
imp 28210 89
imp 28195 28211
imp 978 28212
all 28213
all 28214
imp 28180 89
imp 28215 28216
imp 28217 89
imp 28218 89
imp 28180 28219
imp 28220 89
spec 28163 51 3623
= 5625 28167
spec 28169 0 3623
= 1 28167
= 28167 1
= 28167 208
refl 28167
law 28228
subst 28227 2414 51 5654 28229
subst 28226 788 4348 4366 28230
subst 28225 28167 4348 28231 28229
subst 5628 4348 28167 28232 5636
mp 28223 28224 28233
intro 28234
mp 28171 3623 28235
* 0 28167
+ 28237 51
= 51 28238
spec 28175 0 3623
= 1 28238
= 28238 1
+ 0 51
spec 3 51 3623
= 28238 7775
= 28237 1
* 0 4348
spec 49 4348 3623
= 28237 48
refl 28237
law 28250
subst 28249 28167 4348 28231 28251
subst 28246 28247 0 28248 28252
refl 28238
law 28254
subst 28245 28237 0 28253 28255
subst 28242 28243 51 28244 28256
subst 28241 28238 51 28257 28255
mp 28239 28240 28258
intro 28259
mp 28177 28236 28260
intro 28261
mp 28180 3623 28262
mp 28215 3623 22662
mp 28180 28264 28262
intro 28265
mp 28218 28263 28266
intro 28267
mp 28221 28222 28268
intro 28269
mp 28165 28166 28270
intro 28271
gen 28272
mp 1010 28124 28273
intro 28274
imp 15213 897
all 28276
imp 1886 960
all 28278
all 28279
imp 28280 89
all 28281
imp 28282 89
imp 28283 89
all 28284
imp 28285 89
imp 28277 28286
imp 970 28287
all 28288
imp 15227 8047
all 28290
imp 978 7996
all 28292
all 28293
imp 28294 89
all 28295
imp 28296 89
imp 28297 89
all 28298
imp 28299 89
imp 28291 28300
ind 970
imp 22618 894
imp 978 28303
all 28304
all 28305
imp 28306 89
all 28307
imp 28308 89
spec 28298 0 3623
imp 22640 8044
imp 978 28311
all 28312
all 28313
spec 28307 0 3623
mp 28314 28315 22662
intro 28316
mp 28309 28310 28317
intro 28318
intro 28319
mp 28301 28302 28320
imp 7995 89
all 28322
imp 28323 89
imp 317 28324
spec 28325 1 3623
mp 15213 28326 22673
intro 28327
gen 28328
mp 899 3623 28329
imp 355 10612
imp 1046 28331
all 28332
all 28333
imp 28334 89
all 28335
imp 28336 89
imp 28337 89
all 28338
imp 28339 89
imp 355 10633
imp 3313 28341
all 28342
all 28343
imp 28344 89
all 28345
imp 28346 89
imp 28347 89
all 28348
imp 28349 89
imp 959 89
all 28351
imp 28352 89
imp 1890 28353
spec 28354 17 3623
mp 22731 28355 22737
imp 355 9094
imp 5003 28357
all 28358
all 28359
imp 28360 89
all 28361
imp 28362 89
imp 28363 89
all 28364
imp 28365 89
imp 355 9260
imp 5041 28367
all 28368
all 28369
imp 28370 89
all 28371
imp 28372 89
imp 28373 89
all 28374
imp 28375 89
imp 355 9419
imp 19754 28377
all 28378
all 28379
imp 28380 89
all 28381
imp 28382 89
imp 28383 89
all 28384
imp 28385 89
imp 19711 9260
imp 5041 28387
all 28388
all 28389
imp 28390 89
all 28391
imp 28392 89
spec 28384 5 3623
spec 28391 1 3623
imp 11281 9255
imp 28396 89
imp 28397 89
all 28398
imp 28399 89
imp 1750 28400
imp 7167 28401
imp 762 9419
imp 2925 28403
all 28404
spec 28405 5 3623
spec 28402 1 28406
mp 1617 28407 3623
mp 558 28408 22985
intro 28409
mp 1617 28410 20325
mp 9094 3623 28411
intro 28412
+ 591 9234
= 9233 28414
imp 28415 89
all 28416
imp 28417 89
imp 28418 89
all 28419
imp 28420 89
imp 9246 9294
all 28422
imp 28423 89
imp 20160 28424
imp 28425 89
imp 28426 89
imp 28421 28427
imp 28428 89
imp 28429 89
imp 10929 28430
imp 28431 89
imp 28432 89
all 28433
imp 28434 89
imp 3962 9217
all 28436
all 28437
imp 28438 11243
imp 28439 89
imp 28440 89
imp 804 28441
imp 28442 89
imp 28443 89
all 28444
imp 28445 89
imp 28446 89
all 28447
imp 28448 89
imp 28449 9255
imp 28450 89
imp 28451 89
all 28452
imp 28453 89
subst 28454 142 1 23113 3623
subst 28435 549 5 20503 28455
mp 9094 3623 28456
intro 28457
mp 20101 28413 28458
intro 28459
dne 28460
intro 28461
intro 28462
gen 28463
gen 28464
mp 28360 28395 28465
intro 28466
mp 28393 28394 28467
intro 28468
intro 28469
mp 22761 28470 23135
intro 28471
mp 1635 28472 23143
intro 28473
mp 22764 28474 3623
mp 28386 3623 28475
intro 28476
gen 28477
mp 22766 3623 28478
intro 28479
dne 28480
mp 28376 3623 28481
intro 28482
gen 28483
mp 22769 22820 28484
intro 28485
dne 28486
mp 28366 3623 28487
intro 28488
gen 28489
mp 8243 28356 28490
intro 28491
dne 28492
mp 28350 3623 28493
intro 28494
gen 28495
mp 965 3623 28496
intro 28497
dne 28498
mp 28340 3623 28499
intro 28500
gen 28501
mp 968 28330 28502
intro 28503
dne 28504
intro 28505
intro 28506
gen 28507
mp 28289 28321 28508
gen 28509
gen 28510
gen 28511
mp 974 28275 28512
intro 28513
imp 1750 89
all 28515
imp 762 89
all 28517
imp 28518 89
= 809 348
imp 28520 89
all 28521
imp 28522 89
imp 28523 89
imp 337 28524
imp 28525 89
imp 28526 89
all 28527
imp 28528 89
all 28529
spec 365 542 3623
spec 28530 394 28531
spec 28519 5 28532
* 591 542
s 28534
= 184 28535
imp 28536 89
all 28537
imp 28538 89
* 1 28535
+ 28540 17
= 549 28541
imp 28542 89
all 28543
imp 28544 89
imp 28545 89
imp 28539 28546
imp 28547 89
= 7 28535
imp 28549 89
all 28550
imp 28551 89
+ 28540 5
= 549 28553
imp 28554 89
all 28555
imp 28556 89
imp 28557 89
imp 28552 28558
imp 28559 89
imp 28560 119
imp 28548 28561
* 593 549
s 28563
= 184 28564
imp 28565 89
all 28566
imp 28567 89
* 1 28564
+ 28569 17
= 720 28570
imp 28571 89
all 28572
imp 28573 89
imp 28574 89
imp 28568 28575
imp 28576 89
= 7 28564
imp 28578 89
all 28579
imp 28580 89
+ 28569 5
= 720 28582
imp 28583 89
all 28584
imp 28585 89
imp 28586 89
imp 28581 28587
imp 28588 89
imp 28589 119
imp 28577 28590
all 28591
imp 19481 119
imp 21700 28593
all 28594
all 28595
= 809 492
imp 28597 89
all 28598
imp 28599 89
imp 28600 89
imp 490 28601
imp 28602 89
= 809 647
imp 28604 89
all 28605
imp 28606 89
imp 28607 89
imp 646 28608
imp 28609 89
imp 28610 119
imp 28603 28611
all 28612
all 28613
all 28614
spec 660 394 3623
spec 28615 142 28616
spec 28596 17 28617
spec 28592 1 28618
spec 28562 5 28619
imp 9338 28560
imp 3059 28621
imp 713 27846
all 28623
spec 28624 17 3623
spec 28622 1 28625
mp 2086 28626 3623
mp 1750 28627 3623
mp 2103 28620 28628
mp 25025 28629 3623
subst 9338 1 5 28630 3623
mp 9319 3623 28631
intro 28632
gen 28633
mp 28516 28533 28634
intro 28635
dne 28636
intro 28637
intro 28638
intro 28639
gen 28640
gen 28641
gen 28642
gen 28643
gen 28644
gen 28645
gen 28646
mp 787 28514 28647
intro 28648
imp 393 298
imp 259 28650
all 28651
= 7557 5
imp 28653 89
all 28654
imp 28655 89
imp 28656 89
imp 28652 28657
imp 28658 89
imp 28659 89
imp 259 28660
imp 28661 89
imp 28662 89
all 28663
+ 542 127
+ 28665 1
= 28666 5
imp 28667 89
all 28668
imp 28669 89
imp 28670 89
imp 301 28671
imp 28672 89
imp 28673 89
imp 259 28674
imp 28675 89
imp 28676 89
all 28677
imp 28678 89
spec 311 128 3623
spec 28679 5 28680
imp 1484 19617
imp 28682 89
imp 28683 89
all 28684
imp 28685 89
imp 28686 89
all 28687
imp 28688 89
imp 729 680
imp 713 28690
all 28691
all 28692
imp 28693 89
all 28694
imp 6832 298
imp 259 28696
all 28697
imp 762 680
imp 808 28699
all 28700
all 28701
imp 28702 89
all 28703
imp 28704 89
imp 11326 28705
imp 28698 28706
imp 259 28707
imp 1913 680
imp 541 28709
all 28710
all 28711
imp 28712 89
all 28713
imp 28714 89
imp 11336 28715
imp 301 28716
imp 259 28717
all 28718
imp 20226 680
imp 541 28720
all 28721
all 28722
imp 28723 89
all 28724
imp 28725 89
imp 11873 28726
imp 301 28727
imp 259 28728
all 28729
all 28730
spec 693 142 3623
spec 28731 127 28732
spec 28719 17 28733
spec 28708 1 28734
mp 259 28735 3623
mp 28652 28736 3623
= 3475 7556
imp 28738 89
all 28739
imp 28740 89
= 3641 28665
imp 28742 89
all 28743
imp 28744 89
imp 28670 11326
imp 28745 28746
spec 11339 7545 11340
spec 28747 1 28748
= 7545 7545
spec 28739 5 3623
mp 28750 28751 11056
intro 28752
mp 28741 28749 28753
mp 28656 28754 3623
mp 6829 28737 28755
imp 3496 19629
imp 28757 89
imp 28758 89
all 28759
imp 28760 89
imp 28761 89
all 28762
imp 28763 89
s 16367
= 592 28765
imp 28766 89
all 28767
imp 28768 89
* 1 28765
+ 28770 142
= 5 28771
imp 28772 89
all 28773
imp 28774 89
imp 28775 89
imp 28769 28776
imp 28777 89
= 142 2109
imp 28779 89
all 28780
imp 28781 89
imp 28782 89
imp 2107 28783
imp 28784 89
= 127 2109
imp 28786 89
all 28787
imp 28788 89
imp 28789 89
imp 2107 28790
imp 28791 89
imp 28785 28792
imp 808 28793
all 28794
all 28795
imp 28796 89
imp 28778 28797
imp 28798 89
imp 28799 89
all 28800
imp 6832 446
imp 259 28802
all 28803
imp 25631 527
imp 259 28805
all 28806
= 184 21079
imp 28808 89
all 28809
imp 28810 89
+ 21084 17
= 5 28812
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
imp 28811 28817
imp 28818 89
= 394 551
imp 28820 89
all 28821
imp 28822 89
imp 28823 89
imp 548 28824
imp 28825 89
imp 28826 565
imp 1617 28827
all 28828
all 28829
imp 28830 89
imp 28819 28831
imp 28832 89
imp 28833 89
all 28834
imp 28835 89
imp 294 28836
imp 28807 28837
imp 523 28838
imp 294 398
imp 259 28840
all 28841
= 5 25018
imp 28843 89
all 28844
imp 28845 89
imp 28846 89
imp 25017 28847
imp 28848 89
= 542 722
imp 28850 89
all 28851
imp 28852 89
imp 28853 89
imp 719 28854
imp 28855 89
= 127 722
imp 28857 89
all 28858
imp 28859 89
imp 28860 89
imp 719 28861
imp 28862 89
imp 28856 28863
imp 541 28864
all 28865
all 28866
imp 28867 89
imp 28849 28868
imp 28869 89
imp 28870 89
all 28871
imp 28872 89
imp 393 28873
imp 28842 28874
imp 389 28875
all 28876
spec 581 1 3623
spec 580 5 28878
spec 28877 127 28879
spec 28839 17 28880
mp 255 28881 3623
mp 28804 28882 3623
= 28666 17
imp 28884 89
all 28885
imp 28886 89
= 128 28665
imp 28888 89
all 28889
imp 28890 89
= 143 5867
imp 28892 89
all 28893
imp 28894 89
+ 5867 1
= 28896 5
imp 28897 89
all 28898
imp 28899 89
imp 28900 665
imp 28895 28901
spec 8822 7556 8823
spec 28902 5 28903
= 7439 7556
spec 28889 394 3623
spec 5116 394 5117
mp 28905 28906 28907
intro 28908
mp 28891 28904 28909
mp 28887 28910 3623
mp 132 28883 28911
imp 3361 19653
all 28913
all 28914
imp 28915 89
imp 3380 28916
imp 28917 89
imp 28918 89
all 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
spec 28922 1 3623
imp 762 28792
imp 808 28926
all 28927
all 28928
imp 28929 89
imp 28778 28930
imp 28931 89
spec 28759 17 3623
mp 28778 3623 3623
= 394 1928
imp 28935 89
all 28936
imp 28937 89
imp 28938 89
imp 1926 28939
imp 28940 89
= 142 1928
imp 28942 89
all 28943
imp 28944 89
imp 28945 89
imp 1926 28946
imp 28947 89
imp 28941 28948
imp 7142 28949
= 394 722
imp 28951 89
all 28952
imp 28953 89
imp 28954 89
imp 719 28955
imp 28956 89
imp 28856 28957
imp 3361 28958
all 28959
spec 28960 5 3623
spec 28950 1 28961
mp 808 28962 3623
imp 1784 28941
imp 7142 28964
imp 19652 28856
imp 3361 28966
all 28967
spec 28968 5 3623
spec 28965 1 28969
mp 808 28970 3623
mp 762 28971 3623
mp 28785 28963 28972
intro 28973
intro 28974
gen 28975
gen 28976
mp 28929 28934 28977
intro 28978
mp 28932 28933 28979
intro 28980
mp 28761 28925 28981
intro 28982
intro 28983
mp 28796 3623 3623
intro 28985
intro 28986
mp 28798 3623 28987
intro 28988
dne 28989
mp 28796 28984 28990
intro 28991
intro 28934
intro 28993
mp 28798 3623 28994
intro 28995
dne 28996
mp 28778 28992 28997
intro 28998
mp 28799 28999 3623
mp 28924 3623 29000
intro 29001
gen 29002
mp 28801 28912 29003
intro 29004
dne 29005
mp 28764 3623 29006
intro 29007
gen 29008
mp 28695 28756 29009
intro 29010
dne 29011
intro 29012
mp 28656 3623 3623
intro 29014
intro 29015
mp 28658 3623 29016
intro 29017
dne 29018
mp 28656 29013 29019
intro 29020
mp 28652 3623 3623
intro 29022
intro 29023
mp 28658 3623 29024
intro 29025
dne 29026
mp 28652 29021 29027
intro 29028
mp 28659 3623 3623
intro 29030
intro 29031
mp 28661 3623 29032
intro 29033
dne 29034
mp 28659 29029 29035
intro 29036
mp 28661 3623 15173
intro 29038
dne 29039
mp 259 29037 29040
intro 29041
mp 28662 29042 3623
mp 28689 3623 29043
intro 29044
gen 29045
mp 28664 28681 29046
intro 29047
dne 29048
gen 29049
gen 29050
gen 29051
gen 29052
mp 746 28649 29053
intro 29054
imp 729 28792
imp 2090 29056
all 29057
all 29058
imp 29059 89
all 29060
imp 29061 89
imp 294 29062
all 29063
spec 29063 5 3623
mp 12989 29065 13007
intro 29066
imp 20679 29056
all 29068
all 29069
imp 29070 89
all 29071
imp 29072 89
imp 453 29073
imp 29063 29074
all 29075
imp 978 681
all 29077
all 29078
imp 29079 89
all 29080
imp 29081 89
imp 11032 29082
ind 29063
imp 2116 22618
imp 978 29085
all 29086
all 29087
spec 29080 0 3623
mp 29088 29089 22662
intro 29090
intro 29091
mp 29083 29084 29092
mp 294 3623 3623
imp 762 565
imp 1886 29095
all 29096
all 29097
imp 29098 89
all 29099
imp 29100 89
imp 1935 89
all 29102
spec 22433 5 22446
imp 1913 28863
imp 1046 29105
all 29106
all 29107
imp 29108 89
all 29109
imp 29110 89
= 184 20188
imp 29112 89
all 29113
imp 29114 89
+ 20193 17
= 5 29116
imp 29117 89
all 29118
imp 29119 89
imp 29120 89
imp 29115 29121
imp 29122 89
imp 28957 28863
imp 713 29124
all 29125
all 29126
imp 29127 89
imp 29123 29128
imp 29129 89
imp 29130 89
all 29131
imp 6832 1682
imp 259 29133
all 29134
* 593 542
s 29136
= 184 29137
imp 29138 89
all 29139
imp 29140 89
* 1 29137
+ 29142 17
= 5 29143
imp 29144 89
all 29145
imp 29146 89
imp 29147 89
imp 29141 29148
imp 29149 89
= 542 755
imp 29151 89
all 29152
imp 29153 89
imp 29154 89
imp 752 29155
imp 29156 89
= 127 755
imp 29158 89
all 29159
imp 29160 89
imp 29161 89
imp 752 29162
imp 29163 89
imp 29157 29164
imp 808 29165
all 29166
all 29167
imp 29168 89
imp 29150 29169
imp 29170 89
imp 29171 89
all 29172
imp 29173 89
imp 6832 29174
imp 29135 29175
imp 3471 29176
imp 294 8030
imp 259 29178
all 29179
= 5 9312
imp 29181 89
all 29182
imp 29183 89
imp 29184 89
imp 9311 29185
imp 29186 89
= 549 1906
imp 29188 89
all 29189
imp 29190 89
imp 29191 89
imp 1904 29192
imp 29193 89
= 127 1906
imp 29195 89
all 29196
imp 29197 89
imp 29198 89
imp 1904 29199
imp 29200 89
imp 29194 29201
imp 541 29202
all 29203
all 29204
imp 29205 89
imp 29187 29206
imp 29207 89
imp 29208 89
all 29209
imp 29210 89
imp 25631 29211
imp 29180 29212
imp 3748 29213
all 29214
imp 21264 565
imp 541 29216
all 29217
all 29218
imp 29219 89
imp 537 29220
imp 29221 89
imp 29222 89
all 29223
imp 29224 89
imp 294 29225
imp 530 29226
imp 523 29227
all 29228
all 29229
spec 581 5 3623
spec 29230 127 29231
spec 29215 17 29232
spec 29177 1 29233
mp 389 29234 3623
= 8 549
imp 29236 89
all 29237
imp 29238 89
imp 29239 1682
imp 259 29240
spec 29241 1 3623
mp 259 29242 3623
= 143 542
imp 29244 89
all 29245
imp 29246 89
imp 6829 123
imp 11815 29248
spec 139 127 19307
spec 29249 394 29250
mp 393 29251 3623
mp 29247 29252 3623
mp 25631 29243 29253
intro 29254
intro 29255
gen 29256
mp 401 29235 29257
= 3838 142
imp 29259 89
all 29260
imp 29261 89
imp 11873 123
imp 20320 29263
spec 139 542 19307
spec 29264 127 29265
= 8 720
imp 29267 89
all 29268
imp 29269 89
imp 9180 29270
= 8 753
imp 29272 89
all 29273
imp 29274 89
imp 762 29275
all 29276
= 8 809
imp 29278 89
all 29279
imp 29280 89
imp 28526 29281
all 29282
all 29283
spec 586 542 3623
spec 29284 394 29285
spec 29277 17 29286
spec 29271 1 29287
mp 1935 29288 3623
mp 29239 29266 29289
mp 29262 29290 3623
mp 393 29258 29291
imp 19652 29164
imp 3313 29293
all 29294
all 29295
imp 29296 89
all 29297
imp 29298 89
spec 29297 1 3623
= 542 19474
imp 29301 89
all 29302
imp 29303 89
imp 29304 89
imp 19472 29305
imp 29306 89
= 142 19474
imp 29308 89
all 29309
imp 29310 89
imp 29311 89
imp 19472 29312
imp 29313 89
imp 29307 29314
imp 10598 29315
= 394 1906
imp 29317 89
all 29318
imp 29319 89
imp 29320 89
imp 1904 29321
imp 29322 89
imp 29194 29323
imp 1617 29324
all 29325
spec 29326 5 3623
spec 29316 1 29327
mp 713 29328 3623
imp 20131 29307
imp 10598 29330
imp 19798 29194
imp 1617 29332
all 29333
spec 29334 5 3623
spec 29331 1 29335
mp 713 29336 3623
mp 1913 29337 3623
mp 28957 29329 29338
intro 29339
spec 19947 394 19948
spec 15387 394 15388
mp 1046 29342 3623
mp 3638 29341 29343
mp 21463 29344 3623
mp 713 29340 29345
mp 28863 3623 29346
intro 29347
* 6 720
s 29349
= 184 29350
imp 29351 89
all 29352
imp 29353 89
* 1 29350
+ 29355 17
= 142 29356
imp 29357 89
all 29358
imp 29359 89
imp 29360 89
imp 29354 29361
imp 29362 89
subst 1125 5 394 3623 5249
= 7 21505
imp 29365 89
all 29366
imp 29367 89
+ 21510 5
= 809 29369
imp 29370 89
all 29371
imp 29372 89
imp 29373 89
imp 29368 29374
imp 29375 89
* 3309 720
s 29377
= 7 29378
imp 29379 89
all 29380
imp 29381 89
* 1 29378
+ 29383 5
= 142 29384
imp 29385 89
all 29386
imp 29387 89
imp 29388 89
imp 29382 29389
imp 29390 89
= 3484 21524
imp 29392 89
all 29393
imp 29394 89
+ 21529 394
= 2926 29396
imp 29397 89
all 29398
imp 29399 89
imp 29400 89
imp 29395 29401
imp 29402 89
imp 21537 4267
imp 29403 29404
= 184 21991
imp 29406 89
all 29407
imp 29408 89
+ 21996 17
= 900 29410
imp 29411 89
all 29412
imp 29413 89
imp 29414 89
imp 29409 29415
imp 29416 89
= 7 21991
imp 29418 89
all 29419
imp 29420 89
+ 21996 5
= 900 29422
imp 29423 89
all 29424
imp 29425 89
imp 29426 89
imp 29421 29427
imp 29428 89
imp 29429 119
imp 29417 29430
all 29431
= 184 20162
imp 29433 89
all 29434
imp 29435 89
+ 20167 17
= 3006 29437
imp 29438 89
all 29439
imp 29440 89
imp 29441 89
imp 29436 29442
imp 29443 89
imp 20175 119
imp 29444 29445
all 29446
all 29447
= 3958 492
imp 29449 89
all 29450
imp 29451 89
imp 29452 89
imp 490 29453
imp 29454 89
= 3958 647
imp 29456 89
all 29457
imp 29458 89
imp 29459 89
imp 646 29460
imp 29461 89
imp 29462 119
imp 29455 29463
all 29464
all 29465
all 29466
spec 660 753 3623
spec 29467 720 29468
spec 29448 394 29469
spec 29432 127 29470
spec 29405 1 29471
mp 21518 29472 3623
mp 29376 29473 3623
subst 29391 127 1 29474 3623
intro 29475
= 184 20330
imp 29477 89
all 29478
imp 29479 89
+ 20335 17
= 2926 29481
imp 29482 89
all 29483
imp 29484 89
imp 29485 89
imp 29480 29486
imp 29487 89
subst 8479 394 5 29364 8481
subst 29488 5 394 29489 3623
mp 29376 29476 29490
subst 29363 394 5 29364 29491
mp 28863 3623 29492
intro 29493
mp 21463 29348 29494
intro 29495
dne 29496
intro 29497
intro 29498
gen 29499
gen 29500
mp 29108 29300 29501
intro 29502
intro 29503
mp 29127 3623 3623
intro 29505
intro 29506
mp 29129 3623 29507
intro 29508
dne 29509
mp 29127 29504 29510
intro 29511
mp 29123 3623 3623
intro 29513
intro 29514
mp 29129 3623 29515
intro 29516
dne 29517
mp 29123 29512 29518
intro 29519
mp 29130 29520 3623
mp 29299 3623 29521
intro 29522
gen 29523
mp 29132 29292 29524
intro 29525
dne 29526
mp 29111 3623 29527
intro 29528
gen 29529
mp 29103 29104 29530
intro 29531
dne 29532
mp 29101 3623 29533
intro 29534
gen 29535
mp 29061 29094 29536
intro 29537
dne 29538
intro 29539
imp 201 123
imp 7471 29541
spec 139 208 19307
spec 29542 17 29543
spec 117 1 3623
mp 117 29544 29545
mp 453 29546 3623
mp 294 29540 29547
intro 29548
intro 29549
gen 29550
mp 29076 29093 29551
mp 29064 29067 29552
intro 29553
intro 29554
intro 29555
gen 29556
gen 29557
gen 29558
gen 29559
mp 694 29055 29560
intro 29561
+ 500 5
= 29563 394
imp 29564 89
all 29565
imp 29566 89
imp 29567 89
imp 646 29568
imp 29569 89
+ 500 17
= 29571 394
imp 29572 89
all 29573
imp 29574 89
imp 29575 89
imp 490 29576
imp 29577 89
= 695 20188
imp 29579 89
all 29580
imp 29581 89
* 20188 1
+ 29583 127
= 29584 542
imp 29585 89
all 29586
imp 29587 89
imp 29588 89
imp 29582 29589
imp 29590 89
+ 29583 5
= 29592 542
imp 29593 89
all 29594
imp 29595 89
imp 29596 89
imp 20192 29597
imp 29598 89
imp 29599 1324
imp 29591 29600
* 29137 1
+ 29602 17
= 29603 549
imp 29604 89
all 29605
imp 29606 89
imp 29607 89
imp 29141 29608
imp 29609 89
= 7 29137
imp 29611 89
all 29612
imp 29613 89
+ 29602 5
= 29615 549
imp 29616 89
all 29617
imp 29618 89
imp 29619 89
imp 29614 29620
imp 29621 89
imp 29622 119
imp 29610 29623
all 29624
= 617 720
imp 29626 89
all 29627
imp 29628 89
imp 29629 89
imp 616 29630
imp 29631 89
= 319 720
imp 29633 89
all 29634
imp 29635 89
imp 29636 89
imp 317 29637
imp 29638 89
imp 29639 119
imp 29632 29640
all 29641
all 29642
spec 636 142 3623
spec 29643 332 29644
spec 29625 5 29645
spec 29601 1 29646
imp 20201 29599
* 544 1
+ 29649 5
= 29650 549
imp 29651 89
all 29652
imp 29653 89
imp 29654 89
imp 548 29655
imp 29656 89
imp 558 29657
all 29658
= 720 348
imp 29660 89
all 29661
imp 29662 89
imp 29663 89
imp 337 29664
imp 29665 89
= 339 720
imp 29667 89
all 29668
imp 29669 89
imp 29670 89
imp 337 29671
imp 29672 89
imp 29666 29673
all 29674
all 29675
spec 641 142 3623
spec 29676 127 29677
spec 29659 17 29678
spec 29648 5 29679
mp 499 29680 3623
mp 29578 29647 29681
spec 29648 1 29679
mp 654 29683 3623
mp 29570 29682 29684
intro 29685
intro 29686
gen 29687
gen 29688
gen 29689
gen 29690
gen 29691
mp 661 29562 29692
intro 29693
mp 337 3623 3623
intro 29695
intro 29696
mp 354 3623 29697
intro 29698
dne 29699
mp 337 3623 29700
mp 352 3623 3623
intro 29702
intro 29703
mp 354 3623 29704
intro 29705
dne 29706
spec 29573 1 3623
* 458 5
+ 29709 17
= 29710 1
subst 1751 142 348 3623 4376
= 29710 42
= 500 491
spec 66 333 3623
spec 29714 1 29715
refl 339
law 29717
subst 29713 338 347 29716 29718
subst 29711 348 142 29712 29719
mp 340 29708 29720
intro 29721
mp 29575 3623 29722
intro 29723
gen 29724
mp 351 29707 29725
intro 29726
dne 29727
mp 343 29701 29728
intro 29729
intro 29730
gen 29731
gen 29732
gen 29733
gen 29734
mp 642 29694 29735
intro 29736
imp 603 89
all 29738
+ 598 17
= 599 29740
= 13890 5115
imp 29742 1815
spec 25743 17 25744
spec 29743 598 29744
+ 15661 142
= 29746 1
+ 5529 127
+ 15661 127
= 29748 29749
= 592 1042
imp 29751 89
all 29752
imp 29753 89
+ 833 127
= 29755 542
+ 5529 142
= 29757 542
imp 29758 219
imp 29756 29759
imp 29754 29760
= 3484 3309
imp 29762 89
all 29763
imp 29764 89
+ 1621 142
= 29766 549
+ 3707 394
= 29768 549
imp 29769 219
imp 29767 29770
imp 29765 29771
all 29772
= 3365 2946
imp 29774 89
all 29775
imp 29776 89
+ 3366 394
= 29778 720
+ 3848 17
= 29780 720
imp 29781 219
imp 29779 29782
imp 29777 29783
all 29784
all 29785
= 592 3768
imp 29787 89
all 29788
imp 29789 89
+ 2947 127
= 29791 753
+ 5571 17
= 29793 753
imp 29794 219
imp 29792 29795
imp 29790 29796
all 29797
all 29798
all 29799
all 25675
spec 611 394 3623
spec 29801 142 29802
spec 29800 17 29803
spec 29786 127 29804
spec 29773 1 29805
spec 29761 5 29806
mp 20737 29807 3623
mp 603 29808 3623
mp 600 29809 3623
mp 123 7294 29810
= 29746 542
= 29748 542
imp 29813 294
imp 29812 29814
imp 21006 29815
+ 1621 394
= 29817 549
+ 3707 142
= 29819 549
imp 29820 219
imp 29818 29821
imp 21010 29822
all 29823
= 3443 2946
imp 29825 89
all 29826
imp 29827 89
+ 3366 542
= 29829 720
imp 29830 29782
imp 29828 29831
all 29832
all 29833
spec 29800 127 29803
spec 29834 17 29835
spec 29824 5 29836
spec 29816 1 29837
mp 597 29838 3623
mp 600 29839 3623
mp 603 29840 3623
mp 219 29811 29841
subst 1125 5 1 29842 5249
subst 1698 1 5 29843 5198
refl 29740
law 29845
subst 29750 5 1 29844 29846
= 1 29755
refl 602
law 29849
subst 29848 602 394 3623 29850
subst 11787 602 29740 29847 29851
subst 29747 394 29740 29852 3623
mp 29741 29745 29853
mp 3096 3623 29854
intro 29855
gen 29856
mp 29739 3623 29857
intro 29858
dne 29859
mp 37 3623 29860
intro 29861
gen 29862
mp 620 3623 29863
intro 29864
dne 29865
intro 29866
mp 628 3623 3623
intro 29868
intro 29869
mp 630 3623 29870
intro 29871
dne 29872
mp 628 29867 29873
intro 29874
mp 317 3623 3623
intro 29876
intro 29877
mp 630 3623 29878
intro 29879
dne 29880
mp 317 29875 29881
intro 29882
mp 631 29883 3623
intro 29884
mp 621 3623 3623
intro 29886
intro 29887
mp 623 3623 29888
intro 29889
dne 29890
mp 621 29885 29891
intro 29892
intro 27385
intro 29894
mp 623 3623 29895
intro 29896
dne 29897
mp 616 29893 29898
intro 29899
mp 624 29900 3623
intro 29901
intro 29902
gen 29903
gen 29904
gen 29905
gen 29906
mp 637 29737 29907
intro 29908
s 29746
+ 29910 1
= 29911 29746
imp 29912 89
all 29913
imp 29914 89
spec 196 599 3623
+ 29755 1
= 29917 29746
imp 29918 89
all 29919
imp 29920 89
= 29911 29755
imp 29922 89
all 29923
imp 29924 89
+ 25048 394
s 29926
+ 29927 1
+ 15674 142
= 29928 29929
imp 29930 89
all 29931
imp 29932 89
+ 29929 1
= 29934 5
imp 29935 89
all 29936
imp 29937 89
= 29928 5
imp 29939 89
all 29940
imp 29941 89
imp 29938 29942
imp 29933 29943
* 3309 142
+ 29945 542
s 29946
+ 29947 1
= 29948 17
imp 29949 89
all 29950
imp 29951 89
= 29948 5
imp 29953 89
all 29954
imp 29955 89
imp 123 29956
imp 29952 29957
all 29958
s 599
spec 140 29960 3623
spec 29959 602 29961
spec 29944 599 29962
+ 15661 593
+ 29964 1
= 29965 29755
imp 29966 89
all 29967
imp 29968 89
= 29911 29964
imp 29970 89
all 29971
imp 29972 89
+ 25048 1042
= 29928 29974
imp 29975 89
all 29976
imp 29977 89
+ 29974 1
= 29979 5
imp 29980 89
all 29981
imp 29982 89
imp 29983 29942
imp 29978 29984
+ 598 591
spec 29959 29986 29961
spec 29985 602 29987
+ 15661 591
+ 29989 1
= 29990 29964
imp 29991 89
all 29992
imp 29993 89
= 29911 29989
imp 29995 89
all 29996
imp 29997 89
+ 25048 593
= 29928 29999
imp 30000 89
all 30001
imp 30002 89
+ 29999 1
= 30004 5
imp 30005 89
all 30006
imp 30007 89
imp 30008 29942
imp 30003 30009
+ 598 313
spec 29959 30011 29961
spec 30010 29986 30012
= 29960 30011
= 29910 1
imp 30015 29942
spec 125 29960 3623
spec 30016 30011 30017
= 1 29989
addS 598 127
law 30020
refl 30011
law 30022
subst 30019 30011 29960 30021 30023
mp 30014 30018 30024
mp 29998 30013 30025
= 15662 15661
imp 30027 89
all 30028
imp 30029 89
+ 25048 1
= 30031 25048
imp 30032 89
all 30033
imp 30034 89
+ 25048 5
= 30004 30036
imp 30037 89
all 30038
imp 30039 89
imp 11756 30040
imp 30035 30041
+ 29945 1
= 30043 29945
imp 30044 89
all 30045
imp 30046 89
+ 29945 17
+ 30048 1
+ 29945 5
= 30049 30050
imp 30051 89
all 30052
imp 30053 89
imp 123 30054
imp 30047 30055
all 30056
+ 27988 1
= 30058 127
imp 30059 89
all 30060
imp 30061 89
+ 27988 17
+ 30063 1
= 30064 150
imp 30065 89
all 30066
imp 30067 89
imp 123 30068
imp 30062 30069
all 30070
all 30071
spec 159 598 3623
spec 30072 598 30073
spec 30057 313 30074
spec 30042 591 30075
spec 107 598 3623
mp 30030 30076 30077
mp 597 30078 3623
mp 29994 30026 30079
mp 29973 29988 30080
+ 833 1
= 30082 29755
imp 30083 89
all 30084
imp 30085 89
= 29965 833
imp 30087 89
all 30088
imp 30089 89
= 29979 15674
imp 30091 89
all 30092
imp 30093 89
= 15675 5
imp 30095 89
all 30096
imp 30097 89
imp 30098 29983
imp 30094 30099
+ 29945 3309
+ 30101 1
= 30102 17
imp 30103 89
all 30104
imp 30105 89
= 30102 5
imp 30107 89
all 30108
imp 30109 89
imp 123 30110
imp 30106 30111
all 30112
spec 140 29986 3623
spec 30113 601 30114
spec 30100 602 30115
* 593 183
+ 30117 1
= 30118 833
imp 30119 89
all 30120
imp 30121 89
= 29965 30117
imp 30123 89
all 30124
imp 30125 89
* 1042 313
= 29979 30127
imp 30128 89
all 30129
imp 30130 89
+ 30127 1
= 30132 5
imp 30133 89
all 30134
imp 30135 89
imp 30136 29983
imp 30131 30137
* 591 6
spec 30113 30139 30114
spec 30138 601 30140
= 29986 30139
= 29964 1
imp 30143 29983
spec 125 29986 3623
spec 30144 30139 30145
= 1 30117
mulS 591 5
law 30148
refl 30139
law 30150
subst 30147 30139 29986 30149 30151
mp 30142 30146 30152
mp 30126 30141 30153
= 30132 1621
imp 30155 89
all 30156
imp 30157 89
imp 7321 30158
imp 6248 30159
= 16656 3366
imp 30161 89
all 30162
imp 30163 89
imp 123 30164
imp 21522 30165
all 30166
= 3767 127
imp 30168 89
all 30169
imp 30170 89
* 2946 17
+ 30172 1
= 30173 163
imp 30174 89
all 30175
imp 30176 89
imp 123 30177
imp 30171 30178
all 30179
all 30180
spec 172 591 3623
spec 30181 591 30182
spec 30167 6 30183
spec 30160 1 30184
mp 6228 30185 6686
mp 201 30186 3623
mp 30122 30154 30187
mp 30090 30116 30188
= 602 602
spec 30084 17 3623
mp 30190 30191 29850
intro 30192
mp 30086 30189 30193
mp 29969 30081 30194
mp 29925 29963 30195
= 602 599
= 29755 1
imp 30198 29938
spec 125 602 3623
spec 30199 599 30200
= 1 29746
refl 599
law 30203
subst 30202 599 394 3623 30204
subst 30198 394 599 30205 3623
mp 30197 30201 30206
mp 29921 30196 30207
mp 29915 29916 30208
intro 30209
mp 201 30210 19432
intro 30211
dne 30212
intro 30213
intro 30214
intro 30215
gen 30216
gen 30217
gen 30218
gen 30219
gen 30220
gen 30221
mp 612 29909 30222
intro 30223
mp 219 23216 4588
imp 1324 136
spec 125 5 3623
spec 30226 1 30227
subst 1698 1 5 3623 5198
mp 119 30228 30229
mp 123 3623 30230
intro 30231
mp 1706 30225 30232
intro 30233
gen 30234
gen 30235
mp 590 30224 30236
intro 30237
+ 5 347
= 30239 142
spec 11813 347 3623
* 5 458
+ 17 30242
= 30243 1
spec 7339 347 17566
subst 30244 348 142 29712 30245
mp 30240 30241 30246
intro 30247
mp 11815 3623 30248
intro 30249
gen 30250
mp 351 29707 30251
intro 30252
dne 30253
intro 30254
gen 30255
gen 30256
gen 30257
gen 30258
mp 587 30238 30259
intro 30260
* 2045 1
* 20188 17
s 30263
= 30262 30264
imp 30265 89
all 30266
imp 30267 89
imp 1276 30268
all 30269
imp 30270 89
all 30271
imp 219 398
imp 259 30273
all 30274
* 8906 1
* 1922 17
s 30277
= 30276 30278
imp 30279 89
all 30280
imp 30281 89
imp 453 30282
all 30283
imp 30284 89
all 30285
imp 30286 89
imp 30275 30287
imp 389 30288
spec 472 17 3623
spec 30289 5 30290
mp 523 30291 3623
mp 530 30292 3623
+ 20193 127
= 5 30294
imp 30295 89
all 30296
imp 30297 89
imp 30298 89
imp 29582 30299
imp 30300 89
imp 729 28863
imp 713 30302
all 30303
all 30304
imp 30305 89
imp 30301 30306
imp 30307 89
imp 30308 89
all 30309
imp 30310 89
s 29709
* 457 394
+ 30313 17
* 30312 30314
+ 394 30315
= 30316 492
imp 30317 89
all 30318
imp 30319 89
imp 30320 89
imp 490 30321
imp 30322 89
* 29137 127
s 30324
* 29136 549
+ 30326 142
* 30325 30327
+ 549 30328
= 30329 551
imp 30330 89
all 30331
imp 30332 89
imp 30333 89
imp 548 30334
imp 30335 89
imp 558 30336
imp 541 30337
all 30338
all 30339
imp 30340 89
imp 30323 30341
imp 30342 89
s 338
* 332 142
+ 30345 5
* 30344 30346
+ 142 30347
spec 30309 30348 3623
= 25 457
imp 30350 89
all 30351
imp 30352 89
spec 11086 332 11087
= 143 457
imp 30355 89
all 30356
imp 30357 89
imp 6829 136
imp 25627 30359
spec 7484 127 7485
spec 30360 332 30361
mp 1841 30362 3623
+ 27708 1
= 30364 457
imp 30365 89
all 30366
imp 30367 89
= 143 27708
imp 30369 89
all 30370
imp 30371 89
= 3475 6639
imp 30373 89
all 30374
imp 30375 89
+ 6639 1
= 30377 5
imp 30378 89
all 30379
imp 30380 89
imp 30381 6829
imp 30376 30382
spec 11776 5795 11777
spec 30383 332 30384
= 127 5795
spec 27025 5795 27026
= 1 27708
spec 56 127 3623
refl 5795
law 30390
subst 30388 5795 127 30389 30391
mp 30386 30387 30392
mp 30372 30385 30393
= 30377 598
imp 30395 89
all 30396
imp 30397 89
imp 6829 30398
imp 25593 30399
= 246 593
imp 30401 89
all 30402
imp 30403 89
+ 4924 1
= 30405 833
imp 30406 89
all 30407
imp 30408 89
imp 123 30409
imp 30404 30410
all 30411
= 30405 163
imp 30413 89
all 30414
imp 30415 89
imp 123 30416
imp 523 30417
all 30418
all 30419
spec 172 51 3623
spec 30420 183 30421
spec 30412 127 30422
spec 30400 127 30423
spec 250 17 3623
mp 25589 30424 30425
spec 107 127 3623
mp 7544 30426 30427
mp 30368 30394 30428
mp 30358 30363 30429
mp 30353 30354 30430
mp 490 3623 30431
* 1 30346
+ 30433 142
* 30434 333
+ 30435 5
= 30348 30436
spec 30318 30434 3623
s 500
* 30439 30314
+ 394 30440
* 1 30314
+ 30442 394
* 30443 458
+ 30444 17
= 30441 30445
s 29583
* 20187 542
+ 30448 5
* 30447 30449
+ 542 30450
* 1 30449
+ 30452 542
* 30453 20188
+ 30454 5
= 30451 30455
all 30456
s 29602
* 29136 17
+ 30459 5
* 30458 30460
+ 17 30461
* 1 30460
+ 30463 17
* 30464 29137
+ 30465 5
= 30462 30466
all 30467
all 30468
spec 485 332 3623
spec 30469 142 30470
spec 30457 5 30471
spec 30446 1 30472
mp 30437 30438 30473
intro 30474
mp 30320 30432 30475
intro 30476
mp 30323 3623 30477
= 29649 30328
imp 30479 89
all 30480
imp 30481 89
* 1737 1
= 30483 5
imp 30484 89
all 30485
imp 30486 89
+ 720 5
= 30488 9312
imp 30489 89
all 30490
imp 30491 89
imp 30492 89
imp 9311 30493
imp 30494 89
imp 30487 30495
imp 9319 30496
+ 30448 127
* 30264 30498
= 184 9325
imp 30500 89
all 30501
imp 30502 89
+ 9330 17
= 753 30504
imp 30505 89
all 30506
imp 30507 89
imp 30508 89
imp 30503 30509
imp 30510 89
* 9325 1
= 30512 5
imp 30513 89
all 30514
imp 30515 89
+ 753 5
= 30517 30504
imp 30518 89
all 30519
imp 30520 89
imp 30521 89
imp 30503 30522
imp 30523 89
imp 30516 30524
imp 30511 30525
all 30526
= 184 1771
imp 30528 89
all 30529
imp 30530 89
+ 1776 17
= 809 30532
imp 30533 89
all 30534
imp 30535 89
imp 30536 89
imp 30531 30537
imp 30538 89
* 1771 1
= 30540 5
imp 30541 89
all 30542
imp 30543 89
+ 809 5
= 30545 30532
imp 30546 89
all 30547
imp 30548 89
imp 30549 89
imp 30531 30550
imp 30551 89
imp 30544 30552
imp 30539 30553
all 30554
all 30555
= 2926 492
imp 30557 89
all 30558
imp 30559 89
imp 30560 89
imp 490 30561
imp 30562 89
+ 2926 5
= 30564 492
imp 30565 89
all 30566
imp 30567 89
imp 30568 89
imp 490 30569
imp 30570 89
imp 504 30571
imp 30563 30572
all 30573
all 30574
all 30575
spec 518 542 3623
spec 30576 394 30577
spec 30556 5 30578
spec 30527 1 30579
spec 30497 30499 30580
mp 558 30581 3623
= 29649 30325
imp 30583 89
all 30584
imp 30585 89
* 1042 549
s 30587
* 30588 142
s 30589
= 30483 30590
imp 30591 89
all 30592
imp 30593 89
* 30590 5
= 30483 30595
imp 30596 89
all 30597
imp 30598 89
imp 30594 30599
= 30512 17
imp 30601 89
all 30602
imp 30603 89
= 30512 69
imp 30605 89
all 30606
imp 30607 89
imp 30604 30608
all 30609
spec 279 2045 3623
spec 30610 30264 30611
spec 30600 30498 30612
* 19510 1
= 30614 30590
imp 30615 89
all 30616
imp 30617 89
imp 2033 30618
spec 30619 5 3623
mp 541 30620 3623
mp 30586 30613 30621
mp 30482 30582 30622
intro 30623
intro 30624
gen 30625
gen 30626
mp 30340 30478 30627
intro 30628
mp 30343 30349 30629
intro 30630
mp 30311 3623 30631
intro 30632
gen 30633
mp 30272 30293 30634
intro 30635
dne 30636
intro 30637
intro 30638
intro 30639
gen 30640
gen 30641
gen 30642
gen 30643
mp 582 30261 30644
intro 30645
mp 490 3623 3623
intro 30647
intro 30648
mp 498 3623 30649
intro 30650
dne 30651
mp 490 3623 30652
mp 496 3623 3623
intro 30654
intro 30655
mp 498 3623 30656
intro 30657
dne 30658
= 7569 30294
imp 30660 89
all 30661
imp 30662 89
= 29583 17
imp 30664 89
all 30665
+ 549 127
+ 29142 142
= 30667 30668
imp 30669 89
all 30670
imp 30671 89
* 8 20188
+ 30673 127
= 7569 30674
spec 30670 8 3623
* 18 29137
+ 30677 142
= 5115 30678
* 5 20188
+ 30680 127
refl 542
law 30682
subst 1785 542 30681 3623 30683
* 17 29137
+ 30685 142
+ 30686 1
= 30687 30678
* 29137 5
= 1 30689
refl 29583
law 30691
subst 30690 29583 17 3623 30692
subst 1105 17 29583 30693 4896
+ 30686 30689
= 30695 1
* 1 12564
* 5 12564
+ 979 127
+ 30698 30699
+ 5 30700
+ 5228 30701
+ 30697 30702
+ 1 30703
= 1 30678
= 30678 1
+ 30698 979
+ 5 30707
+ 5228 30708
+ 30697 30709
+ 1 30710
+ 30711 127
* 5 12626
* 17 12626
+ 30714 14392
+ 17 30715
+ 1361 30716
+ 30713 30717
+ 5 30718
+ 30719 142
= 30720 1
+ 30710 127
+ 1 30722
+ 30718 142
+ 5 30724
= 30725 8
= 30724 1
+ 30709 127
+ 30697 30728
+ 30717 142
+ 30713 30730
+ 30713 1
= 30731 30732
= 30730 1
+ 30708 127
+ 5228 30735
+ 30716 142
+ 1361 30737
= 30738 14332
= 30737 1
+ 30707 127
+ 5 30741
+ 30715 142
+ 17 30743
= 30744 25
+ 30715 1
+ 30714 14393
= 30746 30747
* 127 13818
+ 30749 5
+ 30750 1
+ 30749 8
= 30751 30752
all 30753
spec 23 30698 3623
spec 30754 979 30755
spec 30748 127 30756
refl 30742
law 30758
subst 30745 30741 30700 30757 30759
+ 30716 1
+ 17 30746
= 30761 30762
+ 127 8
= 174 30764
all 30765
spec 23 5 3623
spec 30766 30707 30767
spec 30763 127 30768
subst 30740 30742 30701 30760 30769
refl 30736
law 30771
subst 30739 30735 30701 30770 30772
+ 30717 1
+ 1361 30761
= 30774 30775
+ 19106 1
+ 19105 8
= 30777 30778
all 30779
spec 23 5228 3623
spec 30780 30708 30781
spec 30776 127 30782
subst 30734 30736 30702 30773 30783
refl 30729
law 30785
subst 30733 30728 30702 30784 30786
+ 30718 1
+ 30713 30774
= 30788 30789
* 17 13818
+ 30791 5
+ 30792 1
+ 30791 8
= 30793 30794
all 30795
spec 23 30697 3623
spec 30796 30709 30797
spec 30790 127 30798
subst 30727 30729 30703 30787 30799
refl 30723
law 30801
subst 30726 30722 30703 30800 30802
+ 30719 1
+ 5 30788
= 30804 30805
spec 23 1 3623
spec 22 30710 30807
spec 30806 127 30808
subst 30721 30723 30704 30803 30809
= 30678 13890
= 30677 1
+ 12564 394
+ 51 30813
* 13 30814
+ 12626 542
+ 51 30816
* 7389 30817
= 30818 1
+ 30697 5228
+ 1 30820
+ 30821 30708
+ 30713 1361
+ 5 30823
+ 30824 30716
= 30825 1
+ 30820 30708
+ 1 30827
+ 30823 30716
+ 5 30829
= 30830 8
+ 30823 1
+ 30713 14332
= 30832 30833
spec 30796 5228 30797
spec 30834 30708 30835
refl 30828
law 30837
subst 30831 30827 30710 30836 30838
+ 30824 1
+ 5 30832
= 30840 30841
spec 22 30820 30807
spec 30842 30708 30843
subst 30826 30828 30711 30839 30844
* 1 30814
* 5 30814
+ 30846 30847
* 5 30817
* 17 30817
+ 30849 30850
= 30851 1
+ 30821 30847
+ 30824 30850
= 30854 30840
= 30850 1
* 5 30813
+ 4951 30857
* 17 30816
+ 4953 30859
= 30860 1
+ 5 30857
+ 17 30859
= 30863 25
+ 12626 1
* 17 30865
+ 30714 70
= 30866 30867
spec 4975 12564 4976
spec 30868 394 30869
refl 30862
law 30871
subst 30864 30857 30707 30870 30872
+ 1 30859
= 30860 30874
refl 30858
law 30876
subst 30875 4951 5 4959 30877
subst 30861 30862 30708 30873 30878
spec 4971 30813 4977
subst 30856 30858 30708 30879 30880
refl 30853
law 30882
subst 30855 30847 30708 30881 30883
+ 1 30850
= 30851 30885
= 30849 1
* 1 30813
+ 52 30888
* 5 30816
+ 4951 30890
= 30891 1
+ 1 30888
+ 5 30890
= 30894 8
* 5 30865
+ 30713 59
= 30896 30897
spec 73 12564 7895
spec 30898 394 30899
refl 30893
law 30901
subst 30895 30888 30820 30900 30902
+ 1 30890
= 30891 30904
refl 30889
law 30906
subst 30905 52 1 7888 30907
subst 30892 30893 30821 30903 30908
spec 7894 30813 7896
subst 30887 30889 30821 30909 30910
refl 30848
law 30912
subst 30886 30846 30821 30911 30913
subst 30852 30853 30822 30884 30914
* 7389 1
+ 59 70
= 30916 30917
spec 80 1 3623
spec 79 5 30919
spec 30918 30814 30920
subst 30819 30848 30822 30915 30921
subst 30819 30822 30711 30845 30922
* 13 20188
* 7389 29137
= 30925 30916
= 29137 1
+ 30813 51
+ 30816 51
= 30929 1
+ 12564 4784
+ 12626 246
+ 51 30865
= 30932 30933
+ 13818 8
+ 13818 1
+ 5 30936
= 30935 30937
all 30938
spec 34 12564 3623
spec 30939 51 30940
spec 30934 394 30941
+ 12564 24314
+ 542 51
+ 12626 30944
= 30945 30865
spec 11822 51 11823
refl 30943
law 30948
subst 30946 24314 4784 30947 30949
+ 30816 1
+ 12626 3641
= 30951 30952
+ 13818 5
+ 30954 1
= 30955 30935
all 30956
spec 23 12564 3623
spec 30957 394 30958
spec 30953 51 30959
subst 30930 30943 30931 30950 30960
subst 30930 30931 30814 30942 30961
s 30813
= 1 30929
+ 30813 0
s 30965
+ 30816 0
s 30967
= 30968 208
add0 30813
law 30970
refl 30966
law 30972
subst 30969 30965 30813 30971 30973
addS 30813 0
law 30975
subst 30930 30966 30963 30974 30976
refl 30928
law 30978
subst 30964 30928 30963 30977 30979
= 29137 208
= 29136 1
* 3999 394
* 4784 542
= 30984 1
+ 394 12564
spec 11822 12564 11823
+ 6639 12564
+ 6641 12626
+ 1 12626
= 30989 30990
refl 30988
law 30992
subst 30991 6639 394 6647 30993
* 4784 1
+ 55 1194
= 30995 30996
spec 4403 142 4404
spec 30997 394 30998
subst 30985 30988 30986 30994 30999
subst 30985 30986 30813 30987 31000
= 29136 6659
= 593 1
= 1 24314
= 24314 1
= 23965 208
refl 16603
law 31007
subst 31006 14253 142 11053 31008
addS 142 0
law 31010
subst 31005 16603 591 31009 31011
refl 16600
law 31013
subst 31004 16600 591 31012 31014
subst 31003 16600 3999 24317 31015
refl 20187
law 31017
subst 31002 591 3999 31016 31018
subst 30982 30983 30813 31001 31019
refl 20188
law 31021
subst 30981 20187 30813 31020 31022
subst 30927 30963 30928 30980 31023
subst 30927 30928 30814 30962 31024
refl 30924
law 31026
subst 30926 20188 30814 31025 31027
= 30677 29142
refl 30673
law 31030
subst 31029 8 13 26921 31031
subst 30812 30924 30815 31028 31032
subst 30812 30815 30711 30923 31033
refl 30674
law 31035
subst 30811 30673 30711 31034 31036
subst 30706 30712 30704 30810 31037
subst 30705 30674 30704 31038 31036
+ 30701 30821
+ 14392 142
+ 30714 31041
+ 17 31042
+ 31043 30824
= 31044 1
+ 5228 30700
+ 30697 31046
+ 1 31047
+ 5 31048
+ 1361 31042
+ 30713 31050
+ 5 31051
+ 17 31052
= 31053 1
+ 5 31047
+ 1 31055
+ 17 31051
+ 5 31057
= 31058 8
= 31057 1
+ 5 31046
+ 30697 31061
+ 17 31050
+ 30713 31063
= 31064 30732
+ 17 14332
+ 1361 25
= 31066 31067
+ 5 128
= 30764 31069
all 31070
spec 34 5 3623
spec 31071 5228 31072
spec 31068 30700 31073
refl 31062
law 31075
subst 31065 31061 30702 31074 31076
+ 17 30732
+ 30713 25
= 31078 31079
spec 31071 30697 31072
spec 31080 31046 31081
subst 31060 31062 30703 31077 31082
refl 31056
law 31084
subst 31059 31055 30703 31083 31085
spec 31071 1 31072
spec 32 31047 31087
subst 31054 31056 30704 31086 31088
+ 30700 30821
+ 5 31090
+ 31042 30824
+ 17 31092
= 31093 25
= 31092 1
+ 5228 30699
+ 30697 31096
+ 1 31097
+ 30698 31098
+ 1361 31041
+ 30713 31100
+ 5 31101
+ 30714 31102
= 31103 1
+ 30698 31097
+ 1 31105
+ 30714 31101
+ 5 31107
= 31108 8
= 31107 1
+ 30698 31096
+ 30697 31111
+ 30714 31100
+ 30713 31113
= 31114 30732
+ 30714 14332
+ 30714 1
+ 1361 31117
= 31116 31118
+ 30749 1
+ 5 31120
= 30752 31121
all 31122
spec 34 30698 3623
spec 31123 5228 31124
spec 31119 30699 31125
refl 31112
law 31127
subst 31115 31111 31046 31126 31128
+ 30714 30732
+ 30713 31117
= 31130 31131
spec 31123 30697 31124
spec 31132 31096 31133
subst 31110 31112 31047 31129 31134
refl 31106
law 31136
subst 31109 31105 31047 31135 31137
+ 30714 8
+ 5 31117
= 31139 31140
spec 31123 1 31124
spec 31141 31097 31142
subst 31104 31106 31048 31138 31143
+ 30699 30821
+ 30698 31145
+ 31041 30824
+ 30714 31147
= 31148 31117
= 31147 1
+ 30697 14330
+ 1 31151
+ 979 31152
+ 30713 18405
+ 5 31154
+ 14392 31155
= 31156 1
+ 979 31151
+ 1 31158
+ 14392 31154
+ 5 31160
= 31161 8
= 31160 1
+ 979 14330
+ 30697 31164
+ 14392 18405
+ 30713 31166
= 31167 30732
+ 14392 14332
+ 1361 14393
= 31169 31170
+ 5422 8
+ 5422 1
+ 5 31173
= 31172 31174
all 31175
spec 34 979 3623
spec 31176 5228 31177
spec 31171 127 31178
refl 31165
law 31180
subst 31168 31164 31096 31179 31181
+ 14392 30732
+ 30713 14393
= 31183 31184
spec 31176 30697 31177
spec 31185 14330 31186
subst 31163 31165 31097 31182 31187
refl 31159
law 31189
subst 31162 31158 31097 31188 31190
+ 14392 8
+ 5 14393
= 31192 31193
spec 31176 1 31177
spec 31194 31151 31195
subst 31157 31159 31098 31191 31196
+ 127 30821
+ 979 31198
+ 142 30824
+ 14392 31200
= 31201 14393
= 31200 1
+ 127 30820
+ 1 31204
+ 142 30823
+ 5 31206
= 31207 8
= 31206 1
+ 30697 14343
+ 30713 14345
= 31211 30732
refl 31210
law 31213
subst 31212 14343 14330 14348 31214
+ 142 30732
+ 30713 143
= 31216 31217
+ 394 8
+ 5 3475
= 31219 31220
all 31221
spec 34 127 3623
spec 31222 30697 31223
spec 31218 5228 31224
subst 31209 31210 31151 31215 31225
refl 31205
law 31227
subst 31208 31204 31151 31226 31228
spec 31222 1 31223
spec 14338 30820 31230
subst 31203 31205 31152 31229 31231
refl 31199
law 31233
subst 31202 31198 31152 31232 31234
+ 31041 1
+ 14392 143
= 31236 31237
+ 19154 1
= 31239 31172
all 31240
spec 23 979 3623
spec 31241 127 31242
spec 31238 30821 31243
subst 31150 31199 31153 31235 31244
subst 31150 31153 31098 31197 31245
refl 31146
law 31247
subst 31149 31145 31098 31246 31248
+ 31042 1
+ 30714 31236
= 31250 31251
spec 30754 30699 30755
spec 31252 30821 31253
subst 31095 31146 31099 31249 31254
subst 31095 31099 31048 31144 31255
refl 31091
law 31257
subst 31094 31090 31048 31256 31258
+ 31043 1
+ 17 31250
= 31260 31261
spec 30766 30700 30767
spec 31262 30821 31263
subst 31045 31091 31049 31259 31264
subst 31045 31049 30704 31089 31265
+ 30701 29583
+ 31043 30689
= 31268 31260
= 30689 1
* 30814 1
* 30817 5
= 31272 1
* 30813 1
+ 55 31274
* 30816 5
+ 790 31276
= 31277 1
+ 1 31274
+ 5 31276
= 31280 8
= 31276 1
+ 12838 1194
* 12626 5
+ 31284 2169
= 31285 1
+ 30697 1194
+ 30713 2169
= 31288 30732
refl 31287
law 31290
subst 31289 1194 5228 14365 31291
= 31285 27164
= 31284 1
* 142 5228
* 394 1361
= 31296 1
* 5205 394
* 979 1
* 5 1194
= 31299 31300
spec 85 142 12908
spec 31301 394 31302
* 1227 394
* 1192 542
= 31305 6659
spec 12787 1 12788
refl 31304
law 31308
subst 31306 1227 5205 31307 31309
= 1 31305
spec 17024 1 17025
spec 12823 394 31312
subst 31311 31304 31295 31313 31309
subst 31297 31304 31298 31310 31314
subst 31297 31298 30697 31303 31315
* 394 2169
= 31317 1194
refl 12839
law 31319
subst 31318 1194 5228 14365 31320
* 12626 1
* 394 2171
= 31322 31323
spec 17024 394 17025
spec 31324 1 31325
subst 31294 12839 31295 31321 31326
subst 31294 31295 30697 31316 31327
refl 31283
law 31329
subst 31293 12838 30697 31328 31330
subst 31286 31287 30820 31292 31331
* 30816 1
+ 31322 2171
= 31333 31334
* 30954 1
* 13818 1
+ 31337 59
= 31336 31338
all 31339
spec 80 12564 3623
spec 31340 394 31341
spec 31335 1 31342
subst 31282 31283 30820 31332 31343
refl 31279
law 31345
subst 31281 31274 30820 31344 31346
+ 1 31276
= 31277 31348
refl 31275
law 31350
subst 31349 55 1 4389 31351
subst 31278 31279 30821 31347 31352
* 30817 1
+ 55 31333
= 31354 31355
spec 4403 30813 4404
spec 31356 1 31357
subst 31273 31275 30821 31353 31358
= 30689 64
subst 31360 20188 30814 31025 30692
subst 31270 31271 30821 31359 31361
refl 31267
law 31363
subst 31269 29583 30821 31362 31364
+ 1 30689
= 30695 31366
= 30686 1
= 30686 13890
= 30685 1
= 30685 70
refl 30680
law 31372
subst 31371 20188 30814 31025 31373
subst 31370 30847 30708 30881 31374
refl 30681
law 31376
subst 31369 30680 30708 31375 31377
subst 31368 30735 30701 30770 31378
+ 30681 29583
refl 31380
law 31381
subst 31367 30681 30701 31379 31382
subst 30696 31267 31040 31365 31383
subst 30696 31040 30704 31266 31384
subst 30696 30704 30674 31039 31385
subst 30688 29583 17 30694 31386
subst 30679 30681 542 30684 31387
mp 30675 30676 31388
intro 31389
mp 30672 3623 31390
intro 31391
gen 31392
mp 30666 3623 31393
intro 31394
dne 31395
mp 30663 3623 31396
intro 31397
gen 31398
mp 495 30659 31399
intro 31400
dne 31401
mp 509 30653 31402
intro 31403
intro 31404
intro 31405
gen 31406
gen 31407
gen 31408
gen 31409
gen 31410
mp 519 30646 31411
intro 31412
* 696 1309
+ 127 31414
= 31415 1
* 17 5721
* 1 31417
+ 17 2291
+ 5 31419
+ 31418 31420
+ 12891 31421
+ 15039 31422
+ 64 31423
* 5 1309
+ 31425 127
* 31426 591
+ 31427 17
= 1 31428
= 31428 1
+ 31418 31419
+ 12891 31431
+ 15039 31432
+ 64 31433
+ 31434 5
* 127 5762
* 5 31436
+ 127 1600
+ 31437 31438
+ 12791 31439
+ 14960 31440
+ 7001 31441
+ 31442 17
= 31443 1
+ 31433 5
+ 64 31445
+ 31441 17
+ 7001 31447
+ 7001 1
= 31448 31449
= 31447 1
+ 31432 5
+ 15039 31452
+ 31440 17
+ 14960 31454
+ 14960 1
= 31455 31456
= 31454 1
+ 31431 5
+ 12891 31459
+ 31439 17
+ 12791 31461
+ 12791 1
= 31462 31463
= 31461 1
+ 31419 5
+ 31418 31466
+ 31438 17
+ 31437 31468
+ 31437 1
= 31469 31470
= 31468 1
+ 5 2291
+ 17 31473
+ 127 25
+ 17 128
= 31475 31476
spec 14339 5 14340
spec 31477 2291 31478
+ 2291 5
+ 17 31480
+ 1600 17
+ 127 31482
= 31483 128
spec 13898 5 13899
refl 31481
law 31486
subst 31484 31480 31473 31485 31487
+ 31438 1
+ 127 13799
= 31489 31490
spec 14356 2291 14357
spec 31491 5 31492
subst 31472 31481 31474 31488 31493
subst 31472 31474 31420 31479 31494
refl 31467
law 31496
subst 31471 31466 31420 31495 31497
+ 31439 1
+ 31437 31489
= 31499 31500
* 142 15987
* 17 31502
+ 31503 5
+ 31504 1
+ 31503 8
= 31505 31506
all 31507
spec 23 31418 3623
spec 31508 31419 31509
spec 31501 5 31510
subst 31465 31467 31421 31498 31511
refl 31460
law 31513
subst 31464 31459 31421 31512 31514
+ 31440 1
+ 12791 31499
= 31516 31517
* 17 12564
+ 31519 5
+ 31520 1
+ 31519 8
= 31521 31522
all 31523
spec 23 12891 3623
spec 31524 31431 31525
spec 31518 5 31526
subst 31458 31460 31422 31515 31527
refl 31453
law 31529
subst 31457 31452 31422 31528 31530
+ 31441 1
+ 14960 31516
= 31532 31533
* 17 1050
+ 31535 5
+ 31536 1
+ 31535 8
= 31537 31538
all 31539
spec 23 15039 3623
spec 31540 31432 31541
spec 31534 5 31542
subst 31451 31453 31423 31531 31543
refl 31446
law 31545
subst 31450 31445 31423 31544 31546
+ 31442 1
+ 7001 31532
= 31548 31549
+ 31480 1
+ 2291 8
= 31551 31552
all 31553
spec 23 64 3623
spec 31554 31433 31555
spec 31550 5 31556
subst 31444 31446 31424 31547 31557
= 31428 42
= 31427 1
+ 12891 17
+ 64 31561
* 31562 3472
+ 12791 127
+ 7001 31564
* 31565 3999
= 31566 1
+ 64 15039
+ 31568 31432
+ 7001 14960
+ 31570 1
+ 7001 31456
= 31571 31572
spec 31554 15039 31555
spec 31573 31432 31574
* 64 3472
* 31561 3472
+ 31576 31577
* 7001 3999
* 31564 3999
+ 31579 31580
= 31581 1
+ 31568 31577
+ 31570 31580
= 31584 31571
= 31580 1
+ 12891 31418
+ 31587 31419
+ 12791 31437
+ 31589 1
+ 12791 31470
= 31590 31591
spec 31524 31418 31525
spec 31592 31419 31593
* 12891 3472
* 17 3472
+ 31595 31596
* 12791 3999
* 127 3999
+ 31598 31599
= 31600 1
+ 31587 31596
+ 31589 31599
= 31603 31590
= 31599 1
+ 4953 2291
+ 11358 1600
= 31607 13877
refl 31606
law 31609
subst 31608 4953 17 11360 31610
* 127 246
+ 11358 268
= 31612 31613
spec 13885 51 13886
spec 31614 127 31615
subst 31605 31606 31419 31611 31616
refl 31602
law 31618
subst 31604 31596 31419 31617 31619
+ 1 31599
= 31600 31621
= 31598 1
* 12891 51
* 12891 127
+ 31624 31625
* 12791 51
* 12791 142
+ 31627 31628
= 31629 1
+ 12891 31625
+ 12791 31628
= 31632 31463
= 31628 1
* 2291 127
* 1 31635
* 1600 142
* 5 31637
= 31638 59
spec 12960 127 12961
refl 31636
law 31641
subst 31639 31635 31417 31640 31642
* 12791 1
* 5 12958
= 31644 31645
spec 85 2291 12908
spec 31646 127 31647
subst 31634 31636 31418 31643 31648
refl 31631
law 31650
subst 31633 31625 31418 31649 31651
+ 1 31628
= 31629 31653
spec 53 12891 3623
refl 31626
law 31656
subst 31654 31624 12891 31655 31657
subst 31630 31631 31587 31652 31658
* 12791 246
+ 31627 31644
= 31660 31661
* 31519 8
* 31519 5
* 31519 1
+ 31664 31665
= 31663 31666
all 31667
spec 74 12891 3623
spec 31668 51 31669
spec 31662 127 31670
subst 31623 31626 31587 31659 31671
refl 31597
law 31673
subst 31622 31595 31587 31672 31674
subst 31601 31602 31588 31620 31675
* 31564 1
+ 31644 268
= 31677 31678
* 31520 1
+ 31665 59
= 31680 31681
all 31682
spec 80 12891 3623
spec 31683 17 31684
spec 31679 3472 31685
subst 31586 31597 31588 31676 31686
subst 31586 31588 31432 31594 31687
refl 31583
law 31689
subst 31585 31577 31432 31688 31690
+ 1 31580
= 31581 31692
= 31579 1
* 64 51
+ 31695 15072
* 7001 51
+ 31697 14966
= 31698 1
+ 64 15072
+ 7001 14966
= 31701 31449
refl 31700
law 31703
subst 31702 15072 15039 15077 31704
+ 1 14966
= 31698 31706
spec 53 64 3623
refl 31696
law 31709
subst 31707 31695 64 31708 31710
subst 31699 31700 31568 31705 31711
* 7001 246
+ 31697 15073
= 31713 31714
* 2291 8
* 2291 5
+ 31717 12930
= 31716 31718
all 31719
spec 74 64 3623
spec 31720 51 31721
spec 31715 127 31722
subst 31694 31696 31568 31712 31723
refl 31578
law 31725
subst 31693 31576 31568 31724 31726
subst 31582 31583 31569 31691 31727
* 31565 1
+ 15073 31677
= 31729 31730
* 31480 1
+ 12930 59
= 31732 31733
all 31734
spec 80 64 3623
spec 31735 31561 31736
spec 31731 3472 31737
subst 31567 31578 31569 31728 31738
subst 31567 31569 31434 31575 31739
* 31562 313
* 31565 591
= 31742 31729
refl 31741
law 31744
subst 31743 313 3472 16616 31745
* 1 591
= 31427 31747
= 31426 1
+ 64 12891
+ 31750 17
+ 7001 12791
+ 31752 1
+ 7001 31463
= 31753 31754
spec 31554 12891 31555
spec 31755 17 31756
= 31426 5115
= 31425 1
* 1 31473
* 5 25
+ 7001 59
= 31761 31762
spec 73 5 7895
spec 31763 2291 31764
= 31425 59
= 1309 1
= 1309 42
refl 475
law 31769
subst 31768 378 2291 12900 31770
subst 31767 31480 31473 31485 31771
refl 478
law 31773
subst 31766 475 31473 31772 31774
subst 31759 31760 31750 31765 31775
refl 479
law 31777
subst 31758 478 31750 31776 31778
subst 31749 31751 31562 31757 31779
refl 480
law 31781
subst 31748 479 31562 31780 31782
subst 31560 31741 31563 31746 31783
subst 31560 31563 31434 31740 31784
refl 481
law 31786
subst 31559 480 31434 31785 31787
subst 31430 31435 31424 31558 31788
subst 31429 481 31424 31789 31787
+ 31418 31473
+ 12891 31791
+ 15039 31792
+ 64 31793
+ 17 31794
+ 17 1600
+ 31437 31796
+ 12791 31797
+ 14960 31798
+ 7001 31799
+ 127 31800
= 31801 1
+ 17 31793
+ 64 31803
+ 127 31799
+ 7001 31805
= 31806 31449
= 31805 1
+ 17 31792
+ 15039 31809
+ 127 31798
+ 14960 31811
= 31812 31456
= 31811 1
+ 17 31791
+ 12891 31815
+ 127 31797
+ 12791 31817
= 31818 31463
= 31817 1
+ 31418 31474
+ 127 31796
+ 31437 31822
= 31823 31470
refl 31821
law 31825
subst 31824 31474 31420 31479 31826
+ 127 31470
+ 31437 128
= 31828 31829
spec 14339 31418 14340
spec 31830 31473 31831
subst 31820 31821 31421 31827 31832
refl 31816
law 31834
subst 31819 31815 31421 31833 31835
+ 127 31463
+ 12791 128
= 31837 31838
spec 14339 12891 14340
spec 31839 31791 31840
subst 31814 31816 31422 31836 31841
refl 31810
law 31843
subst 31813 31809 31422 31842 31844
+ 127 31456
+ 14960 128
= 31846 31847
spec 14339 15039 14340
spec 31848 31792 31849
subst 31808 31810 31423 31845 31850
refl 31804
law 31852
subst 31807 31803 31423 31851 31853
+ 127 31449
+ 7001 128
= 31855 31856
spec 14339 64 14340
spec 31857 31793 31858
subst 31802 31804 31424 31854 31859
= 31415 128
= 31414 1
+ 1 1461
+ 51 31863
* 31864 31473
+ 5 12522
+ 51 31866
* 31867 31796
= 31868 1
+ 15039 31587
+ 64 31870
+ 31473 31871
+ 14960 31589
+ 7001 31873
+ 31796 31874
= 31875 1
+ 31418 2291
+ 12891 31877
+ 15039 31878
+ 64 31879
+ 5 31880
+ 31437 1600
+ 12791 31882
+ 14960 31883
+ 7001 31884
+ 17 31885
= 31886 1
+ 5 31879
+ 64 31888
+ 17 31884
+ 7001 31890
= 31891 31449
= 31890 1
+ 5 31878
+ 15039 31894
+ 17 31883
+ 14960 31896
= 31897 31456
= 31896 1
+ 5 31877
+ 12891 31900
+ 17 31882
+ 12791 31902
= 31903 31463
+ 17 31470
+ 31437 25
= 31905 31906
spec 31071 31418 31072
spec 31907 2291 31908
refl 31901
law 31910
subst 31904 31900 31791 31909 31911
+ 17 31463
+ 12791 25
= 31913 31914
spec 31071 12891 31072
spec 31915 31877 31916
subst 31899 31901 31792 31912 31917
refl 31895
law 31919
subst 31898 31894 31792 31918 31920
+ 17 31456
+ 14960 25
= 31922 31923
spec 31071 15039 31072
spec 31924 31878 31925
subst 31893 31895 31793 31921 31926
refl 31889
law 31928
subst 31892 31888 31793 31927 31929
+ 17 31449
+ 7001 25
= 31931 31932
spec 31071 64 31072
spec 31933 31879 31934
subst 31887 31889 31794 31930 31935
+ 2291 31871
+ 5 31937
+ 1600 31874
+ 17 31939
= 31940 25
= 31939 1
+ 2291 31870
+ 64 31943
+ 1600 31873
+ 7001 31945
= 31946 31449
= 31945 1
+ 2291 31587
+ 15039 31949
+ 1600 31589
+ 14960 31951
= 31952 31456
= 31951 1
+ 2291 31418
+ 12891 31955
+ 1600 31437
+ 12791 31957
= 31958 31463
spec 13898 31418 13899
refl 31956
law 31961
subst 31959 31955 31877 31960 31962
+ 1600 31463
+ 12791 13799
= 31964 31965
+ 12564 8
+ 5 13816
= 31967 31968
all 31969
spec 34 2291 3623
spec 31970 12891 31971
spec 31966 31418 31972
subst 31954 31956 31878 31963 31973
refl 31950
law 31975
subst 31953 31949 31878 31974 31976
+ 1600 31456
+ 14960 13799
= 31978 31979
spec 31970 15039 31971
spec 31980 31587 31981
subst 31948 31950 31879 31977 31982
refl 31944
law 31984
subst 31947 31943 31879 31983 31985
+ 1600 31449
+ 7001 13799
= 31987 31988
spec 31970 64 31971
spec 31989 31870 31990
subst 31942 31944 31880 31986 31991
refl 31938
law 31993
subst 31941 31937 31880 31992 31994
+ 31796 1
+ 17 13799
= 31996 31997
spec 30766 2291 30767
spec 31998 31871 31999
subst 31876 31938 31881 31995 32000
subst 31876 31881 31794 31936 32001
* 51 31473
* 31863 31473
+ 32003 32004
* 51 31796
* 31866 31796
+ 32006 32007
= 32008 1
+ 31473 32004
+ 31796 32007
= 32011 31996
= 32007 1
+ 15039 31418
+ 31750 32014
+ 14960 31437
+ 31752 32016
= 32017 1
+ 12891 32014
+ 64 32019
+ 12791 32016
+ 7001 32021
= 32022 31449
+ 12791 31456
+ 14960 31463
= 32024 32025
+ 31519 1
+ 5 32027
= 31522 32028
all 32029
spec 34 12891 3623
spec 32030 15039 32031
spec 32026 31418 32032
refl 32020
law 32034
subst 32023 32019 31870 32033 32035
spec 31755 32014 31756
subst 32018 32020 31871 32036 32037
* 1461 31473
+ 31760 32039
* 5 31796
* 12522 31796
+ 32041 32042
= 32043 1
+ 31750 32039
+ 31752 32042
= 32046 31753
= 32042 1
* 1461 2291
+ 15050 32049
* 12522 17
* 12522 1600
+ 32051 32052
= 32053 1
+ 15039 32049
+ 14960 32052
= 32056 31456
= 32052 1
* 127 2291
* 1 32059
* 142 1600
* 5 32061
= 32062 59
= 32061 1
* 378 127
* 1308 142
= 32066 5205
refl 32065
law 32068
subst 32067 378 2291 12900 32069
= 1 32066
* 142 268
= 12878 32072
spec 12824 17 12825
spec 32073 127 32074
subst 32071 32065 32059 32075 32069
subst 32064 32065 31635 32070 32076
subst 32064 31635 31417 31640 32077
refl 32060
law 32079
subst 32063 32059 31417 32078 32080
spec 12907 2291 12909
subst 32058 32060 31418 32081 32082
refl 32055
law 32084
subst 32057 32049 31418 32083 32085
+ 1 32052
= 32053 32087
= 32051 1
subst 32089 15044 15039 15049 15051
refl 32050
law 32091
subst 32088 15050 15039 32090 32092
subst 32054 32055 32014 32086 32093
* 12522 25
+ 32051 12905
= 32095 32096
* 2861 8
* 2861 5
* 2861 1
+ 32099 32100
= 32098 32101
all 32102
spec 74 1461 3623
spec 32103 5 32104
spec 32097 2291 32105
subst 32048 32050 32014 32094 32106
refl 32045
law 32108
subst 32047 32039 32014 32107 32109
+ 1 32042
= 32043 32111
refl 32040
law 32113
subst 32112 31760 31750 31765 32114
subst 32044 32045 32015 32110 32115
* 31866 1
+ 59 12905
= 32117 32118
spec 79 1461 30919
spec 32119 31473 32120
subst 32013 32040 32015 32116 32121
subst 32013 32015 31871 32038 32122
refl 32010
law 32124
subst 32012 32004 31871 32123 32125
+ 1 32007
= 32008 32127
= 32006 1
* 51 2291
+ 790 32130
* 51 1600
+ 4924 32132
= 32133 1
+ 5 32130
+ 17 32132
= 32136 25
spec 56 2291 3623
refl 32135
law 32139
subst 32137 32130 2291 32138 32140
+ 1 32132
= 32133 32142
refl 32131
law 32144
subst 32143 790 5 4929 32145
subst 32134 32135 31473 32141 32146
* 51 25
+ 4924 55
= 32148 32149
spec 7923 5 7924
spec 32150 2291 32151
subst 32129 32131 31473 32147 32152
refl 32005
law 32154
subst 32128 32003 31473 32153 32155
subst 32009 32010 31872 32126 32156
* 31867 1
+ 55 32117
= 32158 32159
spec 4403 31863 4404
spec 32160 31473 32161
subst 31869 32005 31872 32157 32162
subst 31869 31872 31794 32002 32163
* 31864 475
* 31867 1309
= 32166 32158
refl 32165
law 32168
subst 32167 475 31473 31772 32169
* 1 1309
= 31414 32171
= 696 1
+ 31863 51
+ 31866 51
= 32175 1
+ 51 1461
+ 1 32177
+ 5 246
= 32179 7786
spec 34 1 3623
spec 33 51 32181
spec 32180 1461 32182
+ 1461 51
+ 1 32184
+ 12522 51
+ 5 32186
= 32187 8
+ 12522 1
+ 1 12522
= 32189 32190
spec 15 1461 3623
spec 32191 51 32192
refl 32185
law 32194
subst 32188 32184 32177 32193 32195
+ 31866 1
+ 5 32189
= 32197 32198
spec 22 1461 30807
spec 32199 51 32200
subst 32176 32185 32178 32196 32201
subst 32176 32178 31864 32183 32202
s 31863
= 1 32175
+ 31863 0
s 32206
+ 31866 0
s 32208
= 32209 208
add0 31863
law 32211
refl 32207
law 32213
subst 32210 32206 31863 32212 32214
addS 31863 0
law 32216
subst 32176 32207 32204 32215 32217
refl 32174
law 32219
subst 32205 32174 32204 32218 32220
= 696 208
= 598 1
* 3472 1
* 3999 5
= 32225 1
+ 55 268
+ 790 1225
= 32228 1
+ 1 268
+ 5 1225
= 32231 8
refl 32230
law 32233
subst 32232 268 1461 12914 32234
+ 1 1225
= 32228 32236
refl 32227
law 32238
subst 32237 55 1 4389 32239
subst 32229 32230 31863 32235 32240
spec 16593 1 16594
subst 32226 32227 31863 32241 32242
= 598 64
refl 318
law 32245
subst 32244 313 3472 16616 32246
subst 32223 32224 31863 32243 32247
refl 474
law 32249
subst 32222 318 31863 32248 32250
subst 32173 32204 32174 32221 32251
subst 32173 32174 31864 32203 32252
refl 476
law 32254
subst 32172 474 31864 32253 32255
subst 31862 32165 31865 32170 32256
subst 31862 31865 31794 32164 32257
refl 477
law 32259
subst 31861 476 31794 32258 32260
subst 31416 31795 31424 31860 32261
subst 31416 31424 481 31790 32262
gen 32263
gen 32264
gen 32265
gen 32266
mp 486 31413 32267
intro 32268
imp 453 30268
all 32270
imp 32271 89
all 32272
imp 32273 89
imp 219 32274
all 32275
spec 32275 1 3623
mp 107 32277 16346
intro 32278
imp 317 30268
all 32280
imp 32281 89
all 32282
imp 32283 89
imp 409 32284
imp 32275 32285
all 32286
imp 15227 464
all 32288
imp 32289 89
all 32290
imp 32291 89
imp 112 32292
ind 32275
s 25636
* 32295 1
* 333 0
s 32297
= 32296 32298
imp 32299 89
all 32300
imp 32301 89
imp 15227 32302
all 32303
spec 32290 0 3623
mp 32304 32305 15243
intro 32306
intro 32307
mp 32293 32294 32308
spec 29542 5 29543
mp 117 32310 29545
mp 409 32311 3623
mp 219 3623 32312
* 29137 17
s 32314
= 30276 32315
imp 32316 89
all 32317
imp 32318 89
imp 1890 32319
all 32320
imp 32321 89
all 32322
imp 32323 89
* 414 5
= 32325 30447
imp 32326 89
all 32327
imp 32328 89
imp 32329 89
all 32330
* 544 5
= 32332 30458
imp 32333 89
all 32334
imp 32335 89
imp 32336 89
all 32337
imp 32338 89
imp 1276 32339
imp 7544 32340
imp 29135 32341
imp 3471 32342
imp 25631 8030
imp 259 32344
all 32345
* 715 5
s 30483
= 32347 32348
imp 32349 89
all 32350
imp 32351 89
imp 32352 89
all 32353
imp 32354 89
imp 409 32355
imp 11815 32356
imp 32346 32357
imp 3748 32358
all 32359
imp 393 874
imp 259 32361
all 32362
* 748 5
* 19468 1
s 32365
= 32364 32366
imp 32367 89
all 32368
imp 32369 89
imp 32370 89
all 32371
imp 32372 89
imp 409 32373
imp 405 32374
imp 32363 32375
imp 3835 32376
all 32377
all 32378
spec 430 127 3623
spec 32379 17 32380
spec 32360 17 32381
spec 32343 5 32382
mp 389 32383 3623
mp 401 32384 3623
mp 7540 32385 7583
mp 770 32386 3623
* 30588 17
s 32388
= 30614 32389
imp 32390 89
all 32391
imp 32392 89
imp 21553 32393
all 32394
imp 32395 89
all 32396
imp 32397 89
* 29350 1
* 29378 17
s 32400
= 32399 32401
imp 32402 89
all 32403
imp 32404 89
imp 2009 32405
all 32406
imp 32407 89
all 32408
imp 32409 89
* 142 32389
+ 32411 17
* 30588 32412
s 32413
= 30614 32414
imp 32415 89
all 32416
imp 32417 89
imp 21553 32418
all 32419
* 17 30447
+ 32421 1
spec 32408 32422 3623
* 748 1
= 32424 5
imp 32425 89
all 32426
imp 32427 89
s 30689
* 30325 32429
* 127 32429
+ 32431 5
* 29137 32432
s 32433
= 1 32414
* 30588 1
s 32436
* 142 32437
+ 32438 1
* 30588 32439
s 32440
* 30590 32437
= 32441 32442
* 29378 1
s 32444
* 5 32445
+ 32446 1
* 29378 32447
s 32448
* 29378 5
s 32450
* 32451 32445
= 32449 32452
all 32453
spec 441 29137 3623
spec 32454 127 32455
spec 32443 5 32456
refl 32434
law 32458
subst 32435 32434 32430 32457 32459
* 30590 32389
= 30614 32461
imp 32462 89
all 32463
imp 32464 89
* 29378 394
s 32466
= 32424 32467
imp 32468 89
all 32469
imp 32470 89
* 32467 5
= 32424 32472
imp 32473 89
all 32474
imp 32475 89
imp 32471 32476
= 30540 17
imp 32478 89
all 32479
imp 32480 89
= 30540 69
imp 32482 89
all 32483
imp 32484 89
imp 32481 32485
all 32486
* 208 542
s 32488
spec 279 32489 3623
spec 32487 30325 32490
spec 32477 32429 32491
= 32399 32467
imp 32493 89
all 32494
imp 32495 89
imp 2033 32496
spec 32497 1 3623
spec 224 142 23215
mp 21553 21554 3623
mp 6832 32499 32500
mp 1938 32501 3623
mp 1317 32498 32502
mp 30618 32492 32503
mp 32465 3623 32504
intro 32505
* 29378 127
s 32507
* 32467 32508
= 32399 32509
imp 32510 89
all 32511
imp 32512 89
subst 1698 1 142 3623 5198
* 1042 720
s 32515
* 32516 1
= 32517 5
imp 32518 89
all 32519
imp 32520 89
* 32429 30325
= 1 32461
* 30590 1
* 1 30590
= 32524 32525
spec 66 30325 3623
spec 32526 32429 32527
refl 32430
law 32529
subst 32523 32430 32522 32528 32530
* 28564 1
= 32532 32389
imp 32533 89
all 32534
imp 32535 89
= 32517 32508
imp 32537 89
all 32538
imp 32539 89
* 32508 5
= 32517 32541
imp 32542 89
all 32543
imp 32544 89
imp 32540 32545
* 3309 753
s 32547
* 32548 1
= 32549 17
imp 32550 89
all 32551
imp 32552 89
= 32549 69
imp 32554 89
all 32555
imp 32556 89
imp 32553 32557
all 32558
spec 279 28535 3623
spec 32559 32429 32560
spec 32546 30325 32561
* 28535 17
= 32563 32429
spec 32534 17 3623
mp 32564 32565 3623
intro 32566
mp 32536 32562 32567
subst 32521 32522 32430 32531 32568
subst 32513 142 1 32514 32569
mp 32465 3623 32570
intro 32571
mp 1938 32506 32572
intro 32573
dne 32574
subst 32428 32430 32434 32460 32575
intro 32576
gen 32577
mp 32420 32423 32578
intro 32579
mp 32410 3623 32580
intro 32581
gen 32582
mp 32328 3623 32583
intro 32584
dne 32585
mp 32398 3623 32586
intro 32587
gen 32588
mp 32331 32387 32589
intro 32590
dne 32591
mp 32324 3623 32592
intro 32593
gen 32594
mp 32273 32313 32595
intro 32596
dne 32597
intro 32598
intro 32599
gen 32600
mp 32287 32309 32601
mp 32276 32279 32602
intro 32603
intro 32604
gen 32605
gen 32606
mp 473 32269 32607
intro 32608
* 17 16394
+ 32610 5
* 127 32611
s 32612
= 32613 1
* 5 2519
* 1 32615
+ 4941 7001
+ 32616 32617
+ 51 32618
s 378
* 32620 16394
= 1 32621
= 32621 1
+ 51 7001
+ 51 4941
* 32624 32625
+ 51 2291
* 32627 16428
= 32628 1
+ 32616 7001
+ 32625 32630
* 5 31417
+ 32632 2291
+ 16428 32633
= 32634 1
+ 4941 32630
+ 51 32636
+ 3345 32633
+ 51 32638
= 32639 246
+ 32632 1
+ 3345 32641
+ 32632 6554
= 32642 32643
+ 2289 8
+ 5 16432
= 32645 32646
all 32647
spec 34 4941 3623
spec 32648 32616 32649
spec 32644 7001 32650
refl 32637
law 32652
subst 32640 32636 32618 32651 32653
+ 16428 1
+ 51 6554
= 32655 32656
spec 7788 4941 7789
spec 32657 32630 32658
subst 32635 32637 32619 32654 32659
* 51 32625
* 7001 32625
+ 32661 32662
* 51 16428
* 2291 16428
+ 32664 32665
= 32666 1
+ 32625 32662
+ 16428 32665
= 32669 32655
= 32665 1
+ 7001 32616
+ 2291 1
+ 1 2291
= 32673 32674
spec 15 7001 3623
spec 32675 32616 32676
* 7001 4941
+ 31697 32678
* 2291 51
* 2291 3345
+ 32680 32681
= 32682 1
+ 7001 32678
+ 2291 32681
= 32685 32673
= 32681 1
* 1 2519
* 5 32688
* 5 5721
* 17 32690
= 32691 1
* 64 2519
spec 15075 2519 15076
* 59 2519
* 69 5721
* 1 5721
= 32696 32697
refl 32695
law 32699
subst 32698 59 64 12321 32700
= 1 32696
spec 84 2519 15084
subst 32702 32695 32689 32703 32700
subst 32692 32695 32693 32701 32704
subst 32692 32693 32616 32694 32705
* 17 4941
* 5 32707
* 127 3345
* 17 32709
= 32710 70
= 32709 1
* 4941 17
spec 12937 17 12938
* 70 17
* 163 127
= 32716 1461
refl 32715
law 32718
subst 32717 70 4941 12418 32719
= 1 32716
spec 12805 17 12948
subst 32721 32715 32707 32722 32719
subst 32712 32715 32713 32720 32723
subst 32712 32713 32688 32714 32724
refl 32708
law 32726
subst 32711 32707 32688 32725 32727
spec 14967 4941 14968
subst 32687 32708 32689 32728 32729
subst 32687 32689 32616 32706 32730
refl 32684
law 32732
subst 32686 32678 32616 32731 32733
+ 1 32681
= 32682 32735
spec 53 7001 3623
refl 32679
law 32738
subst 32736 31697 7001 32737 32739
subst 32683 32684 32672 32734 32740
* 2291 246
+ 32680 12930
= 32742 32743
* 1600 8
+ 12793 12958
= 32745 32746
all 32747
spec 74 7001 3623
spec 32748 51 32749
spec 32744 4941 32750
subst 32671 32679 32672 32741 32751
subst 32671 32672 32630 32677 32752
refl 32668
law 32754
subst 32670 32662 32630 32753 32755
+ 1 32665
= 32666 32757
= 32664 1
* 51 4941
+ 2414 32760
* 51 3345
+ 2414 32762
= 32763 1
+ 51 32760
+ 51 32762
= 32766 246
spec 56 4941 3623
refl 32765
law 32769
subst 32767 32760 4941 32768 32770
+ 1 32762
= 32763 32772
refl 32761
law 32774
subst 32773 2414 51 5654 32775
subst 32764 32765 32625 32771 32776
spec 7919 4941 7925
subst 32759 32761 32625 32777 32778
refl 32663
law 32780
subst 32758 32661 32625 32779 32781
subst 32667 32668 32631 32756 32782
* 32627 1
+ 55 12930
= 32784 32785
spec 4403 7001 4404
spec 32786 32625 32787
subst 32629 32663 32631 32783 32788
subst 32629 32631 32619 32660 32789
* 32624 432
* 32627 16394
= 32792 32784
= 16394 1
+ 4941 51
+ 1 3345
= 6554 32796
spec 15 4941 3623
spec 32797 51 32798
s 4941
= 1 16431
= 16431 1
+ 4941 0
s 32803
= 16448 208
add0 4941
law 32806
refl 32804
law 32808
subst 32805 32803 4941 32807 32809
addS 4941 0
law 32811
subst 32802 32804 32800 32810 32812
refl 32795
law 32814
subst 32801 32795 32800 32813 32815
= 16394 208
refl 432
law 32818
subst 32817 70 4941 12418 32819
subst 32794 32800 32795 32816 32820
subst 32794 32795 32625 32799 32821
refl 32791
law 32823
subst 32793 432 32625 32822 32824
* 1 16394
= 32621 32826
= 32620 1
+ 7001 51
spec 32675 51 32676
s 7001
+ 2291 51
= 1 32832
= 32832 1
+ 7001 0
s 32835
+ 2291 0
s 32837
= 32838 208
add0 7001
law 32840
refl 32836
law 32842
subst 32839 32835 7001 32841 32843
addS 7001 0
law 32845
subst 32834 32836 32831 32844 32846
refl 32829
law 32848
subst 32833 32829 32831 32847 32849
= 32620 208
refl 437
law 32852
subst 32851 69 7001 7004 32853
subst 32828 32831 32829 32850 32854
subst 32828 32829 32624 32830 32855
refl 438
law 32857
subst 32827 437 32624 32856 32858
subst 32623 32791 32626 32825 32859
subst 32623 32626 32619 32790 32860
subst 32622 438 32619 32861 32858
+ 32618 51
+ 3345 2291
+ 32632 32864
+ 32865 51
= 32866 1
+ 51 32617
+ 32616 32868
+ 32632 246
+ 51 32641
= 32870 32871
* 17 31436
+ 32873 8
+ 32873 1
+ 5 32875
= 32874 32876
all 32877
spec 34 32616 3623
spec 32878 51 32879
spec 32872 32617 32880
+ 32617 51
+ 32616 32882
+ 32864 51
+ 32632 32884
= 32885 32641
= 32884 1
+ 4941 32624
+ 3345 246
= 32889 32656
spec 32648 51 32649
spec 32890 7001 32891
+ 4941 32829
+ 3345 32832
= 32894 6554
refl 32893
law 32896
subst 32895 32829 32624 32830 32897
+ 32864 1
+ 3345 32673
= 32899 32900
+ 2289 5
+ 32902 1
= 32903 32645
all 32904
spec 23 4941 3623
spec 32905 7001 32906
spec 32901 51 32907
subst 32887 32893 32888 32898 32908
subst 32887 32888 32868 32892 32909
refl 32883
law 32911
subst 32886 32882 32868 32910 32912
+ 32865 1
+ 32632 32899
= 32914 32915
+ 32873 5
+ 32917 1
= 32918 32874
all 32919
spec 23 32616 3623
spec 32920 32617 32921
spec 32916 51 32922
subst 32867 32883 32869 32913 32923
subst 32867 32869 32619 32881 32924
s 32618
= 1 32866
+ 32618 0
s 32928
+ 32865 0
s 32930
= 32931 208
add0 32618
law 32933
refl 32929
law 32935
subst 32932 32928 32618 32934 32936
addS 32618 0
law 32938
subst 32867 32929 32926 32937 32939
refl 32863
law 32941
subst 32927 32863 32926 32940 32942
= 32613 208
= 32612 1
* 1 7001
+ 32946 5
+ 1 32947
* 17 32948
* 5 2291
+ 32950 17
+ 5 32951
* 127 32952
= 32953 1
* 17 32947
+ 70 32955
* 127 32951
+ 163 32957
= 32958 1
+ 4941 32955
+ 3345 32957
= 32961 6554
= 32957 1
* 17 32946
+ 32964 69
* 127 32950
+ 32966 378
= 32967 1
+ 32616 69
+ 32632 378
= 32970 32641
refl 32969
law 32972
subst 32971 69 7001 7004 32973
+ 1 378
= 32967 32975
= 32966 1
* 17 7001
* 1 32978
* 5 32059
= 32980 59
= 32059 1
* 7001 17
spec 14967 17 14968
* 69 17
= 32065 1461
refl 32985
law 32987
subst 32986 69 7001 7004 32988
= 1 32065
spec 14977 17 14978
subst 32990 32985 32978 32991 32988
subst 32982 32985 32983 32989 32992
subst 32982 32983 32615 32984 32993
refl 32979
law 32995
subst 32981 32978 32615 32994 32996
* 4941 7001
spec 12937 7001 12938
* 70 7001
* 163 2291
= 33001 12891
refl 33000
law 33003
subst 33002 70 4941 12418 33004
= 1 33001
spec 12805 7001 12948
subst 33006 33000 32964 33007 33004
subst 32977 33000 32998 33005 33008
subst 32977 32998 32979 32999 33009
subst 32977 32979 32616 32997 33010
refl 32965
law 33012
subst 32976 32964 32616 33011 33013
subst 32968 32969 32630 32974 33014
+ 32950 1
* 127 33016
+ 32966 268
= 33017 33018
spec 13885 32946 13886
spec 33019 5 33020
subst 32963 32965 32630 33015 33021
refl 32960
law 33023
subst 32962 32955 32630 33022 33024
+ 1 32957
= 32958 33026
refl 32956
law 33028
subst 33027 70 4941 12418 33029
subst 32959 32960 32636 33025 33030
spec 4974 32947 13887
subst 32954 32956 32636 33031 33032
subst 32954 32636 32618 32651 33033
= 32612 268
= 32611 1
+ 32947 1
+ 32951 5
= 33038 1
+ 32946 13
+ 32950 8
+ 5 33016
= 33041 33042
* 17 1600
+ 33044 8
+ 33044 1
+ 5 33046
= 33045 33047
all 33048
spec 34 32946 3623
spec 33049 1 33050
spec 33043 5 33051
+ 32946 8
+ 32950 18
= 33054 33016
refl 33053
law 33056
subst 33055 8 13 26921 33057
+ 32951 1
+ 32950 25
= 33059 33060
+ 33044 5
+ 33062 1
= 33063 33045
all 33064
spec 23 32946 3623
spec 33065 5 33066
spec 33061 1 33067
subst 33039 33053 33040 33058 33068
subst 33039 33040 32948 33052 33069
= 32611 13
= 32610 1
* 5 32625
* 17 16428
= 33074 1
+ 5 32946
spec 7339 32946 17566
* 5 4941
+ 4951 33078
* 17 3345
+ 4953 33080
= 33081 1
+ 5 33078
+ 17 33080
= 33084 25
= 33080 1
* 64 17
spec 15075 17 15076
* 59 17
* 69 127
= 33090 1461
refl 33089
law 33092
subst 33091 59 64 12321 33093
= 1 33090
spec 84 17 15084
subst 33095 33089 33078 33096 33093
subst 33086 33089 33087 33094 33097
subst 33086 33087 32946 33088 33098
refl 33083
law 33100
subst 33085 33078 32946 33099 33101
+ 1 33080
= 33081 33103
refl 33079
law 33105
subst 33104 4951 5 4959 33106
subst 33082 33083 33076 33102 33107
spec 4971 4941 4977
subst 33075 33079 33076 33108 33109
subst 33075 33076 32947 33077 33110
= 32610 70
refl 433
law 33113
subst 33112 432 32625 32822 33114
subst 33072 33073 32947 33111 33115
refl 434
law 33117
subst 33071 433 32947 33116 33118
subst 33036 33037 32948 33070 33119
refl 435
law 33121
subst 33035 434 32948 33120 33122
subst 32945 32949 32618 33034 33123
refl 436
law 33125
subst 32944 435 32618 33124 33126
subst 32614 32926 32863 32943 33127
subst 32614 32863 32619 32925 33128
subst 32614 32619 438 32862 33129
gen 33130
gen 33131
gen 33132
mp 442 32609 33133
intro 33134
* 1922 5
* 28535 1
s 33137
= 33136 33138
imp 33139 89
all 33140
imp 33141 89
imp 33142 89
all 33143
imp 33144 89
= 58 394
imp 33146 89
all 33147
spec 29134 208 3623
spec 250 1 3623
mp 250 33149 33150
spec 7388 127 7394
+ 208 5
= 33153 17
spec 451 5 3623
+ 6 17
= 33156 1
+ 51 13
+ 183 5
= 1 33159
= 33159 1
+ 3393 5
= 33162 1
+ 51 18
= 33164 246
refl 7786
law 33166
subst 33165 8 13 26921 33167
+ 3393 1
+ 51 25
= 33169 33170
spec 7788 5 7789
spec 33171 1 33172
subst 33163 7786 33158 33168 33173
= 33159 13
= 183 1
spec 7339 51 17566
= 1 5114
= 5114 1
= 5123 208
refl 7816
law 33181
subst 33180 4624 5 14221 33182
addS 5 0
law 33184
subst 33179 7816 6 33183 33185
refl 7777
law 33187
subst 33178 7777 6 33186 33188
subst 33176 7777 3749 33177 33189
refl 7
law 33191
subst 33175 6 3749 33190 33192
subst 33161 7785 33158 33174 33193
subst 33160 7 33158 33194 33192
+ 246 5
spec 7787 5 7790
= 33156 42
refl 33153
law 33199
subst 33198 208 246 7827 33200
subst 33157 33196 33158 33197 33201
subst 33157 33158 7 33195 33202
subst 33157 7 17 3623 33203
mp 33154 33155 33204
intro 33205
mp 453 33152 33206
mp 1837 33207 3623
mp 1276 33151 33208
* 9167 5
s 32532
= 33210 33211
imp 33212 89
all 33213
imp 33214 89
imp 33215 89
all 33216
imp 33217 89
* 1922 1
* 1921 1921
* 1921 33220
s 33221
= 33219 33222
imp 33223 89
all 33224
= 246 1921
imp 33226 89
all 33227
imp 33228 89
spec 376 410 3623
= 246 598
imp 33231 89
all 33232
imp 33233 89
imp 259 33234
imp 25593 33235
spec 266 183 3623
spec 33236 394 33237
mp 25589 33238 30425
mp 3748 33239 3623
mp 33229 33230 33240
* 22707 5
s 32517
= 33242 33243
imp 33244 89
all 33245
imp 33246 89
imp 33247 89
all 33248
imp 33249 89
* 591 9166
* 16160 33251
+ 33252 5
* 9167 33253
= 33254 33211
imp 33255 89
all 33256
imp 33257 89
* 313 1921
* 3279 33259
+ 33260 1
spec 33248 33261 3623
* 1922 33261
* 28535 33260
s 33264
= 33263 33265
spec 33256 33260 3623
= 33254 1
* 1922 33260
+ 33269 33219
* 9167 33252
+ 33271 33210
= 33272 1
+ 33269 33222
* 9166 9166
* 9166 33275
s 33276
+ 33271 33277
= 33278 1
* 543 33260
s 33280
+ 33269 33281
* 1736 33252
s 33283
+ 33271 33284
= 33285 1
+ 1922 543
* 33287 33260
s 33288
+ 9167 1736
* 33290 33252
s 33291
* 1 33252
s 33293
= 33292 33294
= 1 28564
= 28564 1
+ 313 183
* 33298 542
s 33299
+ 591 313
* 33301 549
s 33302
= 33303 1
+ 1921 543
s 33305
= 1 33290
+ 9167 1
+ 9166 1
s 33309
= 33308 33310
spec 11 1921 3623
spec 33311 543 33312
refl 33287
law 33314
subst 33307 33287 33306 33313 33315
= 33303 208
* 33301 1
+ 601 318
= 33318 33319
+ 593 5
* 33321 1
+ 5529 59
= 33322 33323
all 33324
spec 80 313 3623
spec 33325 183 33326
spec 33320 542 33327
refl 33300
law 33329
subst 33317 33299 33305 33328 33330
subst 33304 33306 33287 33316 33331
s 24123
= 28564 33333
+ 313 17
s 33335
= 1 33301
addS 313 17
law 33338
refl 33298
law 33340
subst 33337 33298 33336 33339 33341
= 593 208
+ 591 127
= 1 33344
refl 33335
law 33346
subst 33345 33335 142 3623 33347
refl 591
law 33349
subst 33343 142 33335 33348 33350
subst 31003 33336 33298 33342 33351
refl 28535
law 33353
subst 33334 591 33298 33352 33354
subst 33297 33300 33287 33332 33355
subst 33296 28535 33287 33356 33354
refl 33289
law 33358
subst 33295 33287 28535 33357 33359
+ 33269 33280
s 33361
+ 33271 33283
s 33363
= 33364 208
= 1 33291
* 33290 1
* 9167 1
* 1736 1
+ 33368 33369
= 33367 33370
+ 22707 5
* 33372 1
* 22707 1
+ 33374 59
= 33373 33375
all 33376
spec 80 1922 3623
spec 33377 543 33378
spec 33371 33260 33379
refl 33288
law 33381
subst 33366 33288 33361 33380 33382
refl 33362
law 33384
subst 33365 33361 33288 33383 33385
addS 33269 33280
law 33387
subst 33286 33362 33289 33386 33388
subst 33286 33289 33265 33360 33389
+ 33271 208
= 33278 33391
= 1 33283
= 33283 1
* 183 3279
* 542 33259
* 33395 33396
* 549 33251
* 1 33398
= 33399 33276
* 313 16160
= 1 33401
= 33401 1
* 313 3125
* 591 16151
= 33405 601
refl 33404
law 33407
subst 33406 3125 542 3623 33408
+ 32950 3345
+ 7001 33410
+ 5 33411
= 1 33405
= 33405 1
+ 5 7001
* 3472 33415
* 3999 31419
= 33417 1
+ 33415 33410
+ 31419 1
+ 17 32673
= 33420 33421
spec 30766 7001 30767
spec 33422 33410 33423
* 51 33415
* 127 33415
+ 33425 33426
* 51 31419
* 142 31419
+ 33428 33429
= 33430 1
+ 33415 33426
+ 31419 33429
= 33433 33420
= 33429 1
+ 3345 32950
spec 16434 32950 16435
* 127 7001
+ 163 33438
* 142 2291
+ 161 33440
= 33441 1
+ 3345 33438
+ 2289 33440
= 33444 16432
= 33440 1
* 5 378
* 17 1308
= 33448 70
refl 33447
law 33450
subst 33449 378 2291 12900 33451
* 3345 17
spec 12802 17 12808
* 163 17
* 161 127
= 33456 1461
refl 33455
law 33458
subst 33457 163 3345 12814 33459
= 1 33456
spec 12820 17 12826
subst 33461 33455 33438 33462 33459
subst 33446 33455 33453 33460 33463
subst 33446 33453 33447 33454 33464
subst 33446 33447 32950 33452 33465
refl 33443
law 33467
subst 33445 33438 32950 33466 33468
+ 1 33440
= 33441 33470
refl 33439
law 33472
subst 33471 163 3345 12814 33473
subst 33442 33443 33436 33469 33474
* 142 25
+ 161 1227
= 33476 33477
* 394 8
+ 1192 1194
= 33479 33480
all 33481
spec 74 127 3623
spec 33482 5 33483
spec 33478 7001 33484
subst 33435 33439 33436 33475 33485
subst 33435 33436 33410 33437 33486
refl 33432
law 33488
subst 33434 33426 33410 33487 33489
+ 1 33429
= 33430 33491
= 33428 1
* 51 7001
+ 790 33494
+ 4924 32130
= 33496 1
+ 5 33494
+ 17 32130
= 33499 25
spec 56 7001 3623
refl 33498
law 33502
subst 33500 33494 7001 33501 33503
+ 1 32130
= 33496 33505
refl 33495
law 33507
subst 33506 790 5 4929 33508
subst 33497 33498 33415 33504 33509
spec 32150 7001 32151
subst 33493 33495 33415 33510 33511
refl 33427
law 33513
subst 33492 33425 33415 33512 33514
subst 33431 33432 33419 33490 33515
spec 16593 33415 16594
subst 33418 33427 33419 33516 33517
subst 33418 33419 33412 33424 33518
* 3472 3125
* 3999 16151
= 33521 16591
= 16151 1
* 3393 5
* 3472 17
= 33525 1
+ 790 69
+ 4924 378
= 33528 1
+ 5 69
+ 17 378
= 33531 25
refl 33530
law 33533
subst 33532 69 7001 7004 33534
= 33528 32975
refl 33527
law 33537
subst 33536 790 5 4929 33538
subst 33529 33530 33415 33535 33539
= 32224 32227
spec 4403 17 4404
spec 33541 5 33542
subst 33526 33527 33415 33540 33543
= 16151 4941
refl 3125
law 33546
subst 33545 183 3393 5138 33547
subst 33523 33524 33415 33544 33548
refl 33520
law 33550
subst 33522 3125 33415 33549 33551
* 1 16151
= 33405 33553
subst 33554 313 3472 16616 33408
subst 33414 33520 33416 33552 33555
subst 33414 33416 33412 33519 33556
subst 33413 33404 33412 33557 33408
* 3393 16570
+ 17 2289
* 3472 33560
= 33561 1
+ 7001 32950
+ 16570 33563
+ 2291 33044
+ 33560 33565
= 33566 1
+ 3345 33563
+ 5 33568
+ 2289 33565
+ 17 33570
= 33571 25
= 33570 1
+ 7001 33436
+ 2289 33044
+ 2291 33575
= 33576 32673
refl 33574
law 33578
subst 33577 33436 33410 33437 33579
+ 2289 32673
+ 2291 16432
= 33581 33582
+ 1050 8
+ 5 14005
= 33584 33585
all 33586
spec 34 3345 3623
spec 33587 7001 33588
spec 33583 32950 33589
subst 33573 33574 33411 33580 33590
refl 33569
law 33592
subst 33572 33568 33411 33591 33593
+ 33560 1
+ 17 16432
= 33595 33596
spec 30766 3345 30767
spec 33597 33563 33598
subst 33567 33569 33412 33594 33599
* 51 16570
* 17 16570
+ 33601 33602
* 51 33560
* 127 33560
+ 33604 33605
= 33606 1
+ 16570 33602
+ 33560 33605
= 33609 33595
= 33605 1
+ 69 33080
* 127 2289
+ 378 33613
= 33614 1
+ 7001 33080
+ 2291 33613
= 33617 32673
= 33613 1
* 7001 127
spec 14967 127 14968
* 378 142
= 33622 5205
refl 33090
law 33624
subst 33623 69 7001 7004 33625
= 1 33622
spec 14977 127 14978
subst 33627 33090 33080 33628 33625
subst 33619 33090 33620 33626 33629
subst 33619 33620 32950 33621 33630
refl 33616
law 33632
subst 33618 33080 32950 33631 33633
+ 1 33613
= 33614 33635
refl 33612
law 33637
subst 33636 69 7001 7004 33638
subst 33615 33616 33563 33634 33639
* 127 25
+ 378 268
= 33641 33642
spec 13885 5 13886
spec 33643 3345 33644
subst 33611 33612 33563 33640 33645
refl 33608
law 33647
subst 33610 33602 33563 33646 33648
+ 1 33605
= 33606 33650
= 33604 1
+ 790 32762
* 51 2289
+ 4924 33654
= 33655 1
+ 5 32762
+ 17 33654
= 33658 25
spec 56 3345 3623
refl 33657
law 33661
subst 33659 32762 3345 33660 33662
+ 1 33654
= 33655 33664
refl 33653
law 33666
subst 33665 790 5 4929 33667
subst 33656 33657 16570 33663 33668
spec 32150 3345 32151
subst 33652 33653 16570 33669 33670
refl 33603
law 33672
subst 33651 33601 16570 33671 33673
subst 33607 33608 33564 33649 33674
spec 33541 16570 33542
subst 33562 33603 33564 33675 33676
subst 33562 33564 33412 33600 33677
* 3393 3279
* 3472 16160
= 33680 32224
refl 33679
law 33682
subst 33681 3279 16570 16620 33683
* 1 16160
= 33401 33685
refl 33395
law 33687
subst 33686 183 3393 5138 33688
subst 33403 33679 33559 33684 33689
subst 33403 33559 33412 33678 33690
subst 33403 33412 33404 33558 33691
subst 33403 33404 1921 33409 33692
subst 33402 33395 1921 33693 33688
* 9166 1
= 33695 33276
= 1 33398
= 33398 1
* 542 313
* 33699 1921
* 549 591
* 33701 9166
* 1 9166
= 33702 33703
spec 26124 313 26125
refl 33700
law 33706
subst 33704 33699 1921 33705 33707
= 1 33702
* 33701 1
* 549 601
= 33710 33711
spec 26147 313 26148
spec 33712 1921 33713
subst 33709 33700 33396 33714 33707
subst 33698 33700 33220 33708 33715
refl 33396
law 33717
subst 33697 33396 33220 33716 33718
refl 33221
law 33720
subst 33696 33220 33396 33719 33721
subst 33400 1921 33395 33694 33722
* 16160 1
* 1736 33724
* 33401 1650
= 33725 33726
* 9324 59
* 598 862
= 33728 33729
all 33730
* 15661 59
* 833 70
= 33732 33733
all 33734
all 33735
spec 384 183 3623
spec 33736 542 33737
spec 33731 3279 33738
spec 33727 33259 33739
subst 33394 33397 33221 33723 33740
refl 33280
law 33742
subst 33393 33280 33221 33741 33743
refl 33274
law 33745
subst 33392 33221 33280 33744 33746
subst 33279 33282 33265 33390 33747
+ 33271 1
= 33272 33749
refl 33270
law 33751
subst 33750 33219 33222 3623 33752
subst 33273 33274 33265 33748 33753
+ 33252 1
* 9167 33755
+ 33271 33368
= 33756 33757
* 22707 8
+ 33242 33374
= 33759 33760
all 33761
spec 74 1922 3623
spec 33762 33260 33763
spec 33758 1 33764
subst 33268 33270 33265 33754 33765
mp 33266 33267 33766
intro 33767
mp 33258 33262 33768
intro 33769
mp 33250 3623 33770
intro 33771
gen 33772
mp 33225 33241 33773
intro 33774
dne 33775
mp 33218 3623 33776
intro 33777
gen 33778
mp 33148 33209 33779
intro 33780
dne 33781
mp 33145 3623 33782
intro 33783
gen 33784
mp 408 3623 33785
intro 33786
dne 33787
intro 33788
intro 33789
intro 33790
intro 33791
gen 33792
gen 33793
gen 33794
gen 33795
mp 431 33135 33796
intro 33797
* 1308 69
= 33799 1
* 127 83
* 127 69
* 142 33802
= 33803 1
* 127 15074
* 161 163
= 1 33806
spec 12820 70 12826
refl 380
law 33809
subst 33807 380 33805 33808 33810
= 33803 1227
= 33802 1
* 17 163
= 1 33814
= 33814 1
= 33814 70
refl 15074
law 33818
subst 33817 70 4941 12418 33819
subst 33816 33078 32946 33099 33820
subst 33815 15074 32946 33821 33819
* 17 64
= 33438 1
* 1 69
= 33447 59
refl 33825
law 33827
subst 33826 69 7001 7004 33828
* 4941 5
spec 12937 5 12938
* 70 5
= 33455 4941
refl 33832
law 33834
subst 33833 70 4941 12418 33835
= 1 33455
spec 12805 5 12948
subst 33837 33832 33823 33838 33835
subst 33824 33832 33830 33836 33839
subst 33824 33830 33825 33831 33840
subst 33824 33825 32946 33829 33841
= 33802 268
refl 83
law 33844
subst 33843 59 64 12321 33845
subst 33813 33823 32946 33842 33846
subst 33813 32946 15074 33822 33847
refl 33801
law 33849
subst 33812 83 15074 33848 33850
subst 33804 33805 380 33811 33851
spec 32073 59 32074
subst 33800 33801 380 33852 33853
gen 33854
gen 33855
gen 33856
gen 33857
mp 385 33798 33858
intro 33859
* 17 2519
s 33861
= 3127 33862
imp 33863 89
all 33864
imp 33865 89
s 59
* 6 33867
= 33868 371
spec 33864 33867 3623
s 64
* 208 33871
* 1 5760
s 33873
= 33872 33874
* 6 5
s 33876
* 7716 33877
= 33878 1
+ 5760 33873
+ 5760 33880
+ 5760 33881
+ 1 33882
+ 1 33883
+ 1 33884
+ 51 33885
+ 51 33886
* 208 7867
s 33888
* 6 2424
s 33890
= 1 33891
= 33891 1
+ 33886 51
+ 369 370
+ 369 33895
+ 369 33896
+ 5 33897
+ 5 33898
+ 5 33899
+ 51 33900
+ 33901 51
= 33902 1
+ 33885 51
+ 51 33904
+ 33900 51
+ 51 33906
= 33907 246
= 33906 1
+ 51 33884
+ 1 33910
spec 32180 33884 32182
+ 33884 51
+ 1 33913
+ 33899 51
+ 5 33915
= 33916 8
= 33915 1
+ 51 33883
+ 1 33919
spec 32180 33883 32182
+ 33883 51
+ 1 33922
+ 33898 51
+ 5 33924
= 33925 8
= 33924 1
+ 51 33882
+ 1 33928
spec 32180 33882 32182
+ 33882 51
+ 1 33931
+ 33897 51
+ 5 33933
= 33934 8
= 33933 1
+ 51 33881
+ 5760 33937
+ 369 246
= 33939 16928
spec 16919 51 16920
spec 33940 33881 33941
+ 33881 51
+ 5760 33943
+ 33896 51
+ 369 33945
= 33946 2430
= 33945 1
+ 51 33880
+ 5760 33949
spec 33940 33880 33941
+ 33880 51
+ 5760 33952
+ 33895 51
+ 369 33954
= 33955 2430
= 33954 1
+ 51 33873
+ 5760 33958
spec 33940 33873 33941
+ 33873 51
+ 5760 33961
+ 370 51
+ 369 33963
= 33964 2430
+ 370 1
+ 1 370
= 33966 33967
spec 15 33873 3623
spec 33968 51 33969
refl 33962
law 33971
subst 33965 33961 33958 33970 33972
+ 33895 1
+ 369 33966
= 33974 33975
+ 2519 5
+ 33977 1
= 33978 16916
all 33979
spec 23 5760 3623
spec 33980 33873 33981
spec 33976 51 33982
subst 33957 33962 33959 33973 33983
subst 33957 33959 33949 33960 33984
refl 33953
law 33986
subst 33956 33952 33949 33985 33987
+ 33896 1
+ 369 33974
= 33989 33990
spec 33980 33880 33981
spec 33991 51 33992
subst 33948 33953 33950 33988 33993
subst 33948 33950 33937 33951 33994
refl 33944
law 33996
subst 33947 33943 33937 33995 33997
+ 33897 1
+ 369 33989
= 33999 34000
spec 33980 33881 33981
spec 34001 51 34002
subst 33936 33944 33938 33998 34003
subst 33936 33938 33928 33942 34004
refl 33932
law 34006
subst 33935 33931 33928 34005 34007
+ 33898 1
+ 5 33999
= 34009 34010
spec 22 33882 30807
spec 34011 51 34012
subst 33927 33932 33929 34008 34013
subst 33927 33929 33919 33930 34014
refl 33923
law 34016
subst 33926 33922 33919 34015 34017
+ 33899 1
+ 5 34009
= 34019 34020
spec 22 33883 30807
spec 34021 51 34022
subst 33918 33923 33920 34018 34023
subst 33918 33920 33910 33921 34024
refl 33914
law 34026
subst 33917 33913 33910 34025 34027
+ 33900 1
+ 5 34019
= 34029 34030
spec 22 33884 30807
spec 34031 51 34032
subst 33909 33914 33911 34028 34033
subst 33909 33911 33886 33912 34034
refl 33905
law 34036
subst 33908 33904 33886 34035 34037
+ 33901 1
+ 51 34029
= 34039 34040
spec 7788 33885 7789
spec 34041 51 34042
subst 33903 33905 33887 34038 34043
s 33886
= 1 33902
+ 33886 0
s 34047
+ 33901 0
s 34049
= 34050 208
add0 33886
law 34052
refl 34048
law 34054
subst 34051 34047 33886 34053 34055
addS 33886 0
law 34057
subst 33903 34048 34045 34056 34058
refl 33894
law 34060
subst 34046 33894 34045 34059 34061
= 33891 208
= 33890 1
* 246 7722
* 3749 7848
= 34066 1
+ 1 33881
+ 7722 34068
+ 5 33896
+ 7848 34070
= 34071 1
+ 7721 34068
+ 51 34073
+ 7847 34070
+ 51 34075
= 34076 246
= 34075 1
+ 7720 34068
+ 1 34079
+ 7846 34070
+ 5 34081
= 34082 8
= 34081 1
+ 5760 34068
+ 1 34085
+ 369 34070
+ 5 34087
= 34088 8
spec 16915 33881 16921
refl 34086
law 34091
subst 34089 34085 33883 34090 34092
+ 7846 1
= 34094 16914
spec 22 5760 30807
spec 34095 34068 34096
subst 34084 34086 33884 34093 34097
refl 34080
law 34099
subst 34083 34079 33884 34098 34100
+ 7847 1
+ 5 34094
= 34102 34103
spec 22 7720 30807
spec 34104 34068 34105
subst 34078 34080 33885 34101 34106
refl 34074
law 34108
subst 34077 34073 33885 34107 34109
+ 51 34102
= 7850 34111
spec 7788 7721 7789
spec 34112 34068 34113
subst 34072 34074 33886 34110 34114
* 51 7722
* 1 7722
+ 34116 34117
* 51 7848
* 5 7848
+ 34119 34120
= 34121 1
+ 7722 34117
+ 7848 34120
= 34124 7850
= 34120 1
* 1 7721
+ 52 34127
* 5 7847
+ 4951 34129
= 34130 1
+ 1 34127
+ 5 34129
= 34133 8
= 34129 1
* 1 7720
+ 5760 34136
* 5 7846
+ 369 34138
= 34139 2430
* 5 8
+ 369 59
= 34141 34142
spec 73 1 7895
spec 34143 5760 34144
refl 34137
law 34146
subst 34140 34136 33880 34145 34147
spec 34143 7720 34144
subst 34135 34137 33881 34148 34149
refl 34132
law 34151
subst 34134 34127 33881 34150 34152
+ 1 34129
= 34130 34154
refl 34128
law 34156
subst 34155 52 1 7888 34157
subst 34131 34132 34068 34153 34158
spec 7894 7721 7896
subst 34126 34128 34068 34159 34160
refl 34123
law 34162
subst 34125 34117 34068 34161 34163
+ 1 34120
= 34121 34165
= 34119 1
* 51 7721
+ 2414 34168
* 51 7847
+ 2414 34170
= 34171 1
+ 51 34168
+ 51 34170
= 34174 246
= 34170 1
* 51 7720
+ 55 34177
* 51 7846
+ 790 34179
= 34180 1
+ 1 34177
+ 5 34179
= 34183 8
= 34179 1
* 51 5760
+ 55 34186
* 51 369
+ 790 34188
= 34189 1
+ 1 34186
+ 5 34188
= 34192 8
spec 56 5760 3623
refl 34191
law 34195
subst 34193 34186 5760 34194 34196
+ 1 34188
= 34189 34198
refl 34187
law 34200
subst 34199 55 1 4389 34201
subst 34190 34191 7720 34197 34202
spec 7923 1 7924
spec 7922 5760 34204
subst 34185 34187 7720 34203 34205
refl 34182
law 34207
subst 34184 34177 7720 34206 34208
+ 1 34179
= 34180 34210
refl 34178
law 34212
subst 34211 55 1 4389 34213
subst 34181 34182 7721 34209 34214
spec 7922 7720 34204
subst 34176 34178 7721 34215 34216
refl 34173
law 34218
subst 34175 34168 7721 34217 34219
+ 1 34170
= 34171 34221
refl 34169
law 34223
subst 34222 2414 51 5654 34224
subst 34172 34173 7722 34220 34225
spec 7919 7721 7925
subst 34167 34169 7722 34226 34227
refl 34118
law 34229
subst 34166 34116 7722 34228 34230
subst 34122 34123 34069 34164 34231
spec 4402 7722 7752
subst 34067 34118 34069 34232 34233
subst 34067 34069 33886 34115 34234
* 246 7867
* 3749 2424
= 34237 4400
refl 34236
law 34239
subst 34238 7867 7722 7947 34240
* 1 2424
= 33890 34242
refl 33888
law 34244
subst 34243 208 246 7827 34245
subst 34064 34236 34065 34241 34246
subst 34064 34065 33886 34235 34247
refl 33889
law 34249
subst 34063 33888 33886 34248 34250
subst 33893 34045 33894 34062 34251
subst 33893 33894 33887 34044 34252
subst 33892 33889 33887 34253 34250
+ 51 7720
* 7731 34255
+ 51 7846
* 7733 34257
= 34258 1
+ 1 34068
+ 51 34260
+ 34255 34261
+ 5 34070
+ 51 34263
+ 34257 34264
= 34265 1
+ 7720 34261
+ 51 34267
+ 7846 34264
+ 51 34269
= 34270 246
= 34269 1
+ 5760 34261
+ 1 34273
+ 369 34264
+ 5 34275
= 34276 8
= 34275 1
+ 5760 34260
+ 51 34279
+ 369 34263
+ 51 34281
= 34282 246
= 34281 1
spec 16915 34068 16921
subst 34284 34086 33884 34093 34285
refl 34280
law 34287
subst 34283 34279 33884 34286 34288
spec 33940 34260 33941
subst 34278 34280 33910 34289 34290
refl 34274
law 34292
subst 34277 34273 33910 34291 34293
spec 34095 34261 34096
subst 34272 34274 33911 34294 34295
subst 34272 33911 33886 33912 34296
refl 34268
law 34298
subst 34271 34267 33886 34297 34299
+ 34257 1
+ 51 34094
= 34301 34302
spec 7788 7720 7789
spec 34303 34261 34304
subst 34266 34268 33887 34300 34305
* 51 34255
* 246 34255
+ 34307 34308
* 51 34257
* 3749 34257
+ 34310 34311
= 34312 1
+ 34255 34308
+ 34257 34311
= 34315 34301
= 34311 1
+ 1 33880
+ 34255 34318
+ 5 33895
+ 34257 34320
= 34321 1
+ 7720 34318
+ 51 34323
+ 7846 34320
+ 51 34325
= 34326 246
= 34325 1
+ 5760 34318
+ 1 34329
+ 369 34320
+ 5 34331
= 34332 8
spec 16915 33880 16921
refl 34330
law 34335
subst 34333 34329 34068 34334 34336
spec 34095 34318 34096
subst 34328 34330 34260 34337 34338
refl 34324
law 34340
subst 34327 34323 34260 34339 34341
spec 34303 34318 34304
subst 34322 34324 34261 34342 34343
* 1 34255
+ 34307 34345
* 5 34257
+ 34310 34347
= 34348 1
+ 34255 34345
+ 34257 34347
= 34351 34301
= 34347 1
+ 52 34136
+ 4951 34138
= 34355 1
+ 1 34136
+ 5 34138
= 34358 8
refl 34357
law 34360
subst 34359 34136 33880 34145 34361
+ 1 34138
= 34355 34363
refl 34354
law 34365
subst 34364 52 1 7888 34366
subst 34356 34357 34318 34362 34367
spec 7894 7720 7896
subst 34353 34354 34318 34368 34369
refl 34350
law 34371
subst 34352 34345 34318 34370 34372
+ 1 34347
= 34348 34374
= 34310 1
+ 2414 34177
+ 2414 34179
= 34378 1
+ 51 34177
+ 51 34179
= 34381 246
refl 34380
law 34383
subst 34382 34177 7720 34206 34384
= 34378 34210
refl 34377
law 34387
subst 34386 2414 51 5654 34388
subst 34379 34380 34255 34385 34389
spec 7919 7720 7925
subst 34376 34377 34255 34390 34391
refl 34346
law 34393
subst 34375 34307 34255 34392 34394
subst 34349 34350 34319 34373 34395
spec 4402 34255 7752
subst 34317 34346 34319 34396 34397
subst 34317 34319 34261 34344 34398
refl 34314
law 34400
subst 34316 34308 34261 34399 34401
+ 1 34311
= 34312 34403
refl 34309
law 34405
subst 34404 34307 34255 34392 34406
subst 34313 34314 34262 34402 34407
spec 7766 34255 7767
subst 34259 34309 34262 34408 34409
subst 34259 34262 33887 34306 34410
* 208 1
s 34412
* 7731 34413
* 7733 33877
= 34415 7764
= 33877 1
+ 7720 51
+ 7846 51
= 34419 1
+ 1 16891
spec 32180 5760 32182
+ 1 16936
+ 5 16938
= 34424 8
refl 34423
law 34426
subst 34425 16936 16891 16937 34427
spec 34095 51 34096
subst 34420 34423 34421 34428 34429
subst 34420 34421 34255 34422 34430
s 7720
= 1 34419
+ 7720 0
s 34434
+ 7846 0
s 34436
= 34437 208
add0 7720
law 34439
refl 34435
law 34441
subst 34438 34434 7720 34440 34442
addS 7720 0
law 34444
subst 34420 34435 34432 34443 34445
refl 34418
law 34447
subst 34433 34418 34432 34446 34448
= 33877 208
= 33876 1
= 33876 64
refl 34412
law 34453
subst 34452 208 246 7827 34454
subst 34451 7736 7720 7754 34455
refl 34413
law 34457
subst 34450 34412 7720 34456 34458
subst 34417 34432 34418 34449 34459
subst 34417 34418 34255 34431 34460
refl 34414
law 34462
subst 34416 34413 34255 34461 34463
* 1 33877
= 33878 34465
* 7723 34413
refl 34467
law 34468
subst 34466 7723 7731 7832 34469
subst 33879 34414 34256 34464 34470
subst 33879 34256 33887 34411 34471
subst 33879 33887 33889 34254 34472
subst 33875 208 5 7715 34473
mp 33869 33870 34474
intro 34475
mp 33866 3623 34476
intro 34477
gen 34478
mp 211 27340 34479
intro 34480
dne 34481
intro 34482
gen 34483
mp 377 33860 34484
intro 34485
mp 207 8247 25896
intro 34487
gen 34488
mp 368 34486 34489
intro 34490
imp 346 89
all 34492
= 29563 17
imp 34494 89
all 34495
imp 34496 89
imp 34497 89
imp 646 34498
imp 34499 89
imp 34500 89
all 34501
imp 34502 89
spec 330 7712 3623
spec 34503 17 34504
imp 654 89
all 34506
imp 34507 89
spec 34506 1 3623
imp 29570 654
* 411 1
+ 34511 5
= 34512 542
imp 34513 89
all 34514
imp 34515 89
imp 34516 89
imp 2107 34517
imp 34518 89
imp 34519 2116
all 34520
= 339 549
imp 34522 89
all 34523
imp 34524 89
imp 34525 89
imp 337 34526
imp 34527 89
= 549 348
imp 34529 89
all 34530
imp 34531 89
imp 34532 89
imp 337 34533
imp 34534 89
imp 34528 34535
all 34536
all 34537
spec 359 127 3623
spec 34538 17 34539
spec 34521 5 34540
spec 34510 1 34541
mp 346 34542 3623
mp 355 34509 34543
intro 34544
mp 34508 3623 34545
intro 34546
gen 34547
mp 34493 34505 34548
intro 34549
dne 34550
gen 34551
gen 34552
gen 34553
mp 366 34491 34554
intro 34555
mp 345 3623 29697
intro 34557
dne 34558
mp 337 3623 34559
mp 343 3623 3623
intro 34561
intro 34562
mp 345 3623 34563
intro 34564
dne 34565
spec 494 1 3623
= 1 29710
subst 34568 339 142 3623 29718
subst 6249 339 348 29719 34569
mp 349 34567 34570
intro 34571
mp 496 3623 34572
intro 34573
gen 34574
mp 342 34566 34575
intro 34576
dne 34577
mp 352 34560 34578
intro 34579
intro 34580
gen 34581
gen 34582
gen 34583
gen 34584
mp 360 34556 34585
intro 34586
= 319 183
imp 34588 89
all 34589
imp 34590 89
imp 34591 89
imp 317 34592
imp 34593 89
imp 34594 89
all 34595
imp 34596 89
imp 329 34597
all 34598
= 27347 0
imp 34600 89
all 34601
imp 34602 89
imp 34603 89
imp 15213 34604
imp 34605 89
imp 34606 89
all 34607
imp 34608 89
ind 329
+ 58 0
= 34611 0
imp 34612 89
all 34613
imp 34614 89
imp 34615 89
imp 250 34616
imp 34617 89
spec 34607 0 3623
mp 250 3623 33150
+ 7710 0
= 34621 0
spec 34613 0 3623
+ 7705 0
= 34624 1
mul0 208
law 34626
add0 7710
law 34628
subst 34625 7710 0 34627 34629
mp 34622 34623 34630
intro 34631
mp 34615 34620 34632
intro 34633
mp 34618 34619 34634
intro 34635
mp 34609 34610 34636
+ 601 5
= 34638 313
imp 34639 89
all 34640
imp 34641 89
imp 34642 89
imp 1890 34643
imp 34644 89
imp 34645 89
all 34646
imp 34647 89
mp 323 3623 3623
intro 34649
intro 34650
mp 325 3623 34651
intro 34652
dne 34653
+ 5529 5
= 34655 591
imp 34656 89
all 34657
imp 34658 89
imp 34659 89
imp 21553 34660
imp 34661 89
imp 34662 89
all 34663
imp 34664 89
= 6 313
imp 34666 89
= 8436 591
imp 34668 89
all 34669
imp 34670 89
+ 601 183
= 34672 313
imp 34673 89
all 34674
imp 34675 89
imp 34676 89
imp 34671 34677
imp 34678 89
spec 34663 6 3623
imp 33176 89
imp 34681 16821
imp 7321 34682
spec 225 6 3623
spec 34683 313 34684
mp 20679 34685 3623
mp 34667 34686 3623
mp 34671 3623 34687
+ 318 6
= 34689 183
spec 34674 1 3623
+ 598 183
= 34692 1
s 319
s 29740
= 34695 208
refl 34694
law 34697
subst 34696 319 17 3623 34698
addS 318 5
law 34700
subst 34693 34694 183 34699 34701
mp 34690 34691 34702
intro 34703
mp 34676 34688 34704
intro 34705
mp 34679 34680 34706
intro 34707
mp 34665 3623 34708
intro 34709
+ 601 0
= 34711 313
imp 34712 89
all 34713
imp 34714 89
imp 34715 89
imp 25593 34716
imp 34717 89
spec 34663 0 3623
mp 25593 3623 8514
* 313 208
+ 34721 0
= 34722 183
spec 34713 208 3623
+ 30139 0
= 34725 1
+ 318 313
= 29986 1
+ 64 1
+ 64 183
= 34729 34730
subst 3293 6 313 3623 5597
refl 313
law 34733
subst 3663 313 6 34732 34734
+ 58 6
refl 34736
law 34737
subst 34731 6 313 34735 34738
subst 34728 34689 183 34702 34739
mulS 313 1
law 34741
add0 34721
law 34743
subst 34726 34721 34727 34742 34744
subst 34726 34727 183 34740 34745
mp 34723 34724 34746
intro 34747
mp 34715 34720 34748
intro 34749
mp 34718 34719 34750
intro 34751
mp 34665 3623 34752
intro 34753
mp 34667 34710 34754
intro 34755
dne 34756
mp 34665 3623 34757
intro 34758
gen 34759
mp 322 34654 34760
intro 34761
dne 34762
intro 34763
mp 325 3623 29878
intro 34765
dne 34766
mp 317 34764 34767
mp 34648 3623 34768
intro 34769
gen 34770
mp 328 3623 34771
intro 34772
dne 34773
intro 34774
gen 34775
mp 34599 34637 34776
gen 34777
mp 331 34587 34778
intro 34779
imp 16826 298
imp 259 34781
all 34782
imp 34783 302
imp 34784 89
imp 34785 89
imp 259 34786
imp 34787 89
imp 34788 89
all 34789
imp 34790 89
imp 310 34791
all 34792
imp 1155 298
imp 259 34794
all 34795
imp 34796 215
imp 34797 89
imp 34798 89
imp 259 34799
imp 34800 89
imp 34801 89
all 34802
imp 34803 89
ind 310
imp 1155 8295
imp 259 34806
all 34807
imp 117 89
imp 34808 34809
imp 34810 89
imp 34811 89
imp 250 34812
imp 34813 89
spec 34802 208 3623
= 246 0
imp 34816 89
all 34817
imp 34818 89
spec 196 0 3623
spec 5603 1 5604
spec 5602 0 34821
mp 259 34822 3623
mp 1155 34823 3623
mp 34819 34820 34824
intro 34825
dne 34826
intro 34827
intro 34828
gen 34829
mp 34808 3623 34830
mp 117 34831 29545
intro 34832
mp 34811 34620 34833
intro 34834
mp 34814 34815 34835
intro 34836
mp 34804 34805 34837
= 8 591
imp 34839 89
all 34840
imp 34841 89
imp 34842 298
imp 259 34843
all 34844
imp 34845 15939
imp 34846 89
imp 34847 89
imp 259 34848
imp 34849 89
imp 34850 89
all 34851
imp 34852 89
* 5 183
= 246 34854
imp 34855 89
all 34856
imp 34857 89
* 17 313
= 59 34859
imp 34860 89
all 34861
imp 34862 89
imp 16826 34863
imp 259 34864
all 34865
= 128 34854
imp 34867 89
all 34868
imp 34869 89
imp 34870 89
imp 34866 34871
imp 34872 89
imp 34873 89
imp 34858 34874
imp 34875 89
spec 34851 7941 3623
spec 265 6 5251
mp 259 34878 3623
spec 250 5 3623
mp 25915 34879 34880
mp 34858 3623 34881
imp 3293 89
spec 7021 183 7023
imp 393 446
imp 259 34885
spec 34886 1 3623
mp 259 34887 3623
spec 281 17 13088
spec 224 183 23215
mp 16826 34890 3623
mp 34883 34891 3623
mp 317 34889 34892
mp 294 34888 34893
mp 298 34884 34894
mp 34863 3623 34895
intro 34896
= 64 34854
spec 34861 5 3623
= 4941 34859
subst 1698 1 183 3623 5198
* 1 313
= 318 34902
spec 66 183 3623
spec 34903 5 34904
subst 34900 183 1 34901 34905
mp 34898 34899 34906
intro 34907
mp 34863 3623 34908
intro 34909
mp 34883 34897 34910
intro 34911
dne 34912
intro 34913
intro 34914
gen 34915
mp 34866 3623 34916
= 8 34854
imp 34918 89
all 34919
imp 34920 89
spec 8822 1 8823
spec 7483 7941 34922
mp 136 34923 3623
spec 289 1 3623
spec 288 6 34925
mp 25915 34926 34880
mp 34921 34924 34927
mp 34870 34917 34928
intro 34929
mp 34873 34882 34930
intro 34931
mp 34876 34877 34932
intro 34933
intro 34934
mp 136 3623 3623
intro 34936
intro 34937
mp 303 3623 34938
intro 34939
dne 34940
mp 136 34935 34941
intro 34942
mp 301 3623 3623
intro 34944
intro 34945
mp 303 3623 34946
intro 34947
dne 34948
mp 301 34943 34949
intro 34950
mp 304 3623 3623
intro 34952
intro 34953
mp 306 3623 34954
intro 34955
dne 34956
mp 304 34951 34957
intro 34958
mp 306 3623 15173
intro 34960
dne 34961
mp 259 34959 34962
intro 34963
mp 307 34964 3623
mp 34853 3623 34965
intro 34966
gen 34967
mp 309 3623 34968
intro 34969
dne 34970
intro 34971
gen 34972
mp 34793 34838 34973
gen 34974
mp 312 34780 34975
intro 34976
+ 4953 1
= 34978 69
imp 34979 89
all 34980
imp 34981 89
= 25 4953
imp 34983 89
all 34984
imp 34985 89
= 128 11358
imp 34987 89
all 34988
imp 34989 89
+ 11358 1
= 34991 5
imp 34992 89
all 34993
imp 34994 89
imp 34995 136
imp 34990 34996
spec 7484 4951 7485
spec 34997 59 34998
= 5 4951
spec 30226 4951 30227
= 1 4953
refl 4951
law 35003
subst 35002 4951 5 4959 35004
mp 35000 35001 35005
mp 34986 34999 35006
= 34991 163
imp 35008 89
all 35009
imp 35010 89
imp 259 35011
imp 7540 35012
= 162 1225
imp 35014 89
all 35015
imp 35016 89
imp 123 35017
imp 7544 35018
all 35019
spec 15933 5 15934
spec 35020 51 35021
spec 35013 1 35022
mp 12989 35023 13007
mp 259 35024 3623
mp 34982 35007 35025
intro 35026
gen 35027
gen 35028
mp 290 34977 35029
intro 35030
+ 5114 1
= 35032 7777
imp 35033 89
all 35034
imp 35035 89
= 14354 18
imp 35037 89
all 35038
imp 35039 89
imp 35040 7481
all 35041
spec 181 5 3623
spec 35042 1 35043
spec 179 51 35044
= 184 7777
imp 35046 89
all 35047
imp 35048 89
= 35032 183
imp 35050 89
all 35051
imp 35052 89
+ 5119 1
= 35054 313
imp 35055 89
all 35056
imp 35057 89
= 35054 5
imp 35059 89
all 35060
imp 35061 89
imp 7321 35062
imp 35058 35063
+ 16600 1
= 35065 17
imp 35066 89
all 35067
imp 35068 89
= 35065 5
imp 35070 89
all 35071
imp 35072 89
imp 123 35073
imp 35069 35074
all 35075
spec 140 7777 3623
spec 35076 6 35077
spec 35064 7775 35078
= 7777 6
imp 33179 35062
spec 125 7777 3623
spec 35081 6 35082
subst 3293 6 3749 33190 5597
subst 33179 3749 6 35084 33177
mp 35080 35083 35085
mp 35053 35079 35086
= 7 7777
imp 35088 89
all 35089
imp 35090 89
spec 15768 7775 15769
mp 188 35092 3623
= 208 7775
spec 16286 7775 16287
subst 7813 7775 246 7781 7825
subst 7812 246 7775 35096 7827
mp 35094 35095 35097
mp 35091 35093 35098
mp 35049 35087 35099
mp 35036 35045 35100
intro 35101
gen 35102
gen 35103
mp 283 35031 35104
intro 35105
= 1227 378
imp 35107 89
all 35108
imp 35109 89
= 15041 69
spec 35108 64 3623
subst 15054 268 17 3623 15056
subst 15043 15052 69 35113 15060
mp 35111 35112 35114
intro 35115
mp 35110 3623 35116
intro 35117
gen 35118
mp 271 3623 35119
intro 35120
dne 35121
intro 35122
gen 35123
gen 35124
gen 35125
mp 280 35106 35126
intro 35127
+ 2414 1
= 35129 69
imp 35130 89
all 35131
imp 35132 89
= 35129 5
imp 35134 89
all 35135
imp 35136 89
imp 35137 259
imp 2418 35138
spec 5603 2414 5604
spec 35139 59 35140
= 51 2414
imp 6192 259
spec 125 51 3623
spec 35143 2414 35144
mp 35142 35145 16991
mp 2418 35141 35146
= 35129 163
imp 35148 89
all 35149
imp 35150 89
imp 259 35151
imp 523 35152
= 30405 1225
imp 35154 89
all 35155
imp 35156 89
imp 123 35157
imp 389 35158
all 35159
spec 30420 5 30421
spec 35160 51 35161
spec 35153 1 35162
mp 255 35163 3623
mp 259 35164 3623
mp 35133 35147 35165
intro 35166
intro 35167
gen 35168
gen 35169
mp 267 35128 35170
intro 35171
gen 25921
mp 251 35172 35173
intro 35174
= 236 235
= 235 12768
imp 35177 1859
imp 1837 35178
= 12768 236
imp 35180 1323
imp 7481 35181
all 35182
spec 241 5 3623
spec 35183 17 35184
spec 35179 1 35185
mp 405 35186 15943
* 127 6
= 1 35188
refl 235
law 35190
subst 35189 235 236 3623 35191
mp 35176 35187 35192
subst 1125 5 17 35193 5249
mp 37 3623 35194
intro 35195
= 12768 235
imp 35197 3096
imp 147 35198
* 142 208
= 35200 236
imp 35201 20151
imp 8819 35202
all 35203
spec 241 17 3623
spec 35204 5 35205
spec 35199 1 35206
mp 132 35207 3623
mp 237 35208 3623
mp 37 3623 35209
intro 35210
mp 15938 35196 35211
intro 35212
dne 35213
intro 35214
gen 35215
gen 35216
gen 35217
mp 245 35175 35218
intro 35219
= 7941 0
= 142 143
= 1 14253
refl 5124
law 35224
subst 35223 5124 127 16606 35225
subst 35222 0 1 7669 35226
subst 4267 128 17 3623 35227
intro 35228
= 34729 0
= 31449 0
imp 35231 206
spec 233 64 3623
spec 35232 1 35233
+ 7001 5
= 35235 1
= 1 34854
mulS 1 5
law 35238
refl 7941
law 35240
subst 35237 7941 34729 35239 35241
subst 35236 7941 0 3623 35242
mp 35230 35234 35243
mp 206 35229 35244
intro 35245
+ 35188 7941
+ 35188 0
= 35247 35248
+ 1 34854
= 35250 4417
= 34854 0
imp 35251 35252
+ 1 34859
= 35254 13
= 34859 5
imp 35255 35256
all 35257
spec 46 7941 3623
spec 35258 0 35259
spec 35253 35188 35260
* 142 183
+ 35262 34854
= 35263 1
* 128 6
* 7545 183
= 35266 1
* 127 183
= 35268 1
+ 35262 0
= 1 35270
add0 35188
law 35272
refl 35248
law 35274
subst 35271 35248 35188 35273 35275
= 1 35262
refl 35188
law 35278
subst 35277 35188 17560 3623 35279
subst 35269 35188 35248 35276 35280
* 1 183
= 35266 35282
refl 35265
law 35284
subst 35283 128 17 3623 35285
subst 35267 17560 35248 35281 35286
+ 3345 127
+ 64 35288
+ 1 35289
= 1 35266
* 5115 3749
* 7295 3393
= 35293 1
+ 1 64
+ 35295 35288
+ 33415 1
+ 5 31449
= 35297 35298
spec 22 64 30807
spec 35299 35288 35300
* 1 3749
* 127 3749
+ 35302 35303
* 5 3393
* 142 3393
+ 35305 35306
= 35307 1
+ 35295 35303
+ 33415 35306
= 35310 35297
= 35306 1
+ 127 3345
spec 13891 3345 13892
+ 11358 163
+ 11108 161
= 35316 1
+ 127 163
+ 142 161
= 35319 143
refl 35318
law 35321
subst 35320 163 3345 12814 35322
= 35316 16585
refl 35315
law 35325
subst 35324 11358 127 11895 35326
subst 35317 35318 35313 35323 35327
* 142 246
+ 11108 1227
= 35329 35330
spec 33482 51 33483
spec 35331 5 35332
subst 35312 35315 35313 35328 35333
subst 35312 35313 35288 35314 35334
refl 35309
law 35336
subst 35311 35303 35288 35335 35337
+ 1 35306
= 35307 35339
= 35305 1
+ 52 64
+ 4951 7001
+ 1 7001
= 35343 35344
refl 35342
law 35346
subst 35345 52 1 7888 35347
spec 7894 5 7896
subst 35341 35342 35295 35348 35349
refl 35304
law 35351
subst 35340 35302 35295 35350 35352
subst 35308 35309 35296 35338 35353
* 7295 1
+ 59 1227
= 35355 35356
spec 79 127 30919
spec 35357 3749 35358
subst 35294 35304 35296 35354 35359
subst 35294 35296 35290 35301 35360
* 5115 6
* 7295 183
= 35363 35355
refl 35362
law 35365
subst 35364 6 3749 33190 35366
subst 35283 128 5115 13893 35285
subst 35267 35362 35292 35367 35368
subst 35267 35292 35290 35361 35369
subst 35291 35265 35290 35370 35285
+ 35288 35295
+ 2289 142
+ 35373 33415
= 35374 1
+ 64 127
+ 1 35376
+ 3345 35377
+ 7001 142
+ 5 35379
+ 2289 35380
= 35381 1
+ 3345 35376
+ 1 35383
+ 2289 35379
+ 5 35385
= 35386 8
+ 2289 31449
+ 7001 16432
= 35388 35389
spec 33587 64 33588
spec 35390 127 35391
refl 35384
law 35393
subst 35387 35383 35289 35392 35394
spec 33587 1 33588
spec 32647 35376 35396
subst 35382 35384 35290 35395 35397
+ 127 35295
+ 3345 35399
+ 142 33415
+ 2289 35401
= 35402 16432
= 35401 1
+ 127 64
+ 1 35405
+ 142 7001
+ 5 35407
= 35408 8
spec 13891 64 13892
refl 35406
law 35411
subst 35409 35405 35376 35410 35412
spec 14338 64 31230
subst 35404 35406 35377 35413 35414
refl 35400
law 35416
subst 35403 35399 35377 35415 35417
+ 35373 1
+ 2289 143
= 35419 35420
+ 1050 5
+ 35422 1
= 35423 33584
all 35424
spec 23 3345 3623
spec 35425 127 35426
spec 35421 35295 35427
subst 35375 35400 35378 35418 35428
subst 35375 35378 35290 35398 35429
+ 35288 7941
+ 35373 34854
= 35432 35419
= 34854 1
= 34854 59
subst 35435 6 3749 33190 35241
subst 35434 35302 35295 35350 35436
refl 35431
law 35438
subst 35433 7941 35295 35437 35439
= 35263 35250
= 35262 1
= 35262 1227
subst 35443 6 3749 33190 35279
subst 35442 35303 35288 35335 35444
refl 35247
law 35446
subst 35441 35188 35288 35445 35447
subst 35264 35431 35372 35440 35448
subst 35264 35372 35290 35430 35449
subst 35264 35290 35265 35371 35450
subst 35264 35265 35248 35287 35451
mp 35249 35261 35452
mp 35221 35246 35453
mp 3096 3623 35454
intro 35455
gen 35456
mp 131 3623 35457
intro 35458
dne 35459
intro 35460
intro 35461
gen 35462
gen 35463
gen 35464
mp 242 35220 35465
intro 35466
+ 5 208
= 35468 0
= 208 0
imp 35469 35470
imp 232 35471
all 35472
= 4417 0
imp 35474 4618
ind 232
mp 35475 35476 4637
= 9 0
nz 8
law 35479
s 18
= 35481 1
+ 17 6
= 1 35483
addS 5 1
law 35485
refl 35468
law 35487
subst 35484 35468 9 35486 35488
subst 35482 35468 0 3623 35489
mp 35478 35480 35490
intro 35491
dne 35492
intro 35493
intro 35494
gen 35495
mp 35473 35477 35496
gen 35497
mp 234 35467 35498
intro 35499
spec 7334 1 7335
spec 7391 5 35501
spec 19947 1 19948
mp 123 35503 3623
mp 202 35504 3623
mp 201 35502 35505
mp 219 35506 3623
mp 7416 7417 35507
intro 35508
dne 35509
intro 35510
intro 35511
gen 35512
gen 35513
mp 230 35500 35514
intro 35515
spec 2490 1 3623
+ 591 5
= 35518 1
= 1 148
refl 150
law 35521
subst 35520 150 17 3623 35522
subst 1105 17 150 35523 4896
= 35518 143
+ 51 5115
+ 127 208
+ 142 6
= 1 35528
= 35528 1
+ 142 3749
= 35531 1
+ 51 7545
= 35533 246
refl 24309
law 35535
subst 35534 128 5115 13893 35536
+ 142 246
+ 51 143
= 35538 35539
spec 31222 51 31223
spec 35540 1 35541
subst 35532 24309 35526 35537 35542
= 35528 143
refl 35527
law 35545
subst 35544 208 246 7827 35546
subst 35530 24308 35526 35543 35547
subst 35529 35527 35526 35548 35546
+ 3472 1
+ 3999 5
= 35551 1
+ 3999 1
= 35553 35539
spec 7788 127 7789
spec 35554 1 35555
subst 35552 24309 35526 35537 35556
= 35518 13
refl 695
law 35559
subst 35558 313 3472 16616 35560
subst 35519 35550 35526 35557 35561
subst 35519 35526 35527 35549 35562
subst 35525 208 5 7715 35563
subst 35519 150 17 35524 35564
mp 2066 35517 35565
intro 35566
mp 2492 3623 35567
intro 35568
gen 35569
mp 211 8248 35570
intro 35571
dne 35572
mp 2069 3623 35573
intro 35574
= 127 128
subst 35576 0 1 7669 7675
subst 3705 25 5 3623 35577
mp 37 3623 35578
intro 35579
dne 35580
mp 2069 3623 35581
intro 35582
mp 207 35575 35583
intro 35584
dne 35585
mp 2069 3623 35586
intro 35587
gen 35588
mp 122 3623 35589
intro 35590
dne 35591
intro 35592
intro 35593
gen 35594
gen 35595
mp 226 35516 35596
intro 35597
= 8 183
imp 35599 89
all 35600
imp 35601 89
imp 2150 35602
all 35603
imp 221 35604
all 35605
imp 112 89
imp 35607 1155
all 35608
ind 221
mp 112 3623 15237
intro 35611
dne 35612
intro 35613
gen 35614
mp 35609 35610 35615
spec 190 1 3623
spec 189 17 35617
spec 15940 1 3623
imp 665 20462
spec 190 17 3623
spec 35620 1 35621
mp 136 35622 3623
subst 7331 208 5 7715 35623
mp 2069 3623 35624
intro 35625
mp 302 35619 35626
mp 294 35618 35627
subst 34842 208 5 7715 35628
mp 13016 3623 35629
intro 35630
gen 35631
mp 211 8248 35632
intro 35633
dne 35634
mp 35602 3623 35635
intro 35636
spec 112 6 3623
subst 16826 0 1 7669 35638
mp 35602 3623 35639
intro 35640
mp 207 35637 35641
intro 35642
dne 35643
intro 35644
gen 35645
intro 35646
gen 35647
mp 35606 35616 35648
mp 222 35598 35649
intro 35650
imp 35470 89
= 6 208
imp 35653 89
all 35654
imp 35655 89
imp 35652 35656
imp 213 35657
all 35658
imp 4618 89
= 0 208
imp 35661 89
all 35662
imp 35663 89
imp 35660 35664
ind 213
mp 4618 3623 4636
intro 35667
dne 35668
intro 35669
mp 35665 35666 35670
= 208 208
spec 35654 1 3623
refl 208
law 35674
mp 35672 35673 35675
intro 35676
intro 35677
intro 35678
gen 35679
mp 35659 35671 35680
mp 214 35651 35681
intro 35682
mp 201 35502 3623
spec 125 1 3623
spec 124 5 35685
subst 1125 5 1 3623 5249
mp 1698 35686 35687
mp 219 35684 35688
mp 7416 7417 35689
intro 35690
intro 35691
gen 35692
gen 35693
mp 205 35683 35694
intro 35695
nz 1
law 35697
= 35468 4624
+ 1 6
= 35700 4417
= 6 0
imp 35701 35702
+ 1 183
= 35704 13
= 183 5
imp 35705 35706
all 35707
spec 46 208 3623
spec 35708 0 35709
spec 35703 5 35710
= 35483 1
subst 33161 5 4624 14224 3623
+ 17 3749
= 35714 1
+ 17 246
= 35716 33170
spec 31071 51 31072
spec 35717 1 35718
subst 35715 7786 33158 33168 35719
= 35483 25
subst 35721 208 246 7827 35488
subst 35712 32179 33158 35720 35722
subst 35712 33158 7 33195 35723
subst 35712 7 4624 35713 35724
mp 35699 35711 35725
mp 35470 35698 35726
mp 89 3623 35727
intro 35728
gen 35729
mp 194 3623 35730
intro 35731
dne 35732
intro 35733
gen 35734
mp 197 35696 35735
intro 35736
spec 15764 1 3623
+ 313 5
= 35739 208
subst 1125 5 25 7649 5249
= 35739 1
+ 51 42
s 25
s 150
= 1 35745
= 35745 1
+ 42 51
+ 3148 51
= 35749 1
+ 1 3393
spec 32180 17 32182
+ 1 5114
+ 5 5119
= 35754 8
refl 35753
law 35756
subst 35755 5114 3393 5118 35757
= 7418 31069
spec 22 17 30807
spec 35759 51 35760
subst 35750 35753 35751 35758 35761
subst 35750 35751 35743 35752 35762
s 42
= 1 35749
+ 42 0
s 35766
+ 3148 0
s 35768
= 35769 208
add0 42
law 35771
refl 35767
law 35773
subst 35770 35766 42 35772 35774
addS 42 0
law 35776
subst 35750 35767 35764 35775 35777
refl 35748
law 35779
subst 35765 35748 35764 35778 35780
= 35745 208
refl 35744
law 35783
subst 35782 25 42 7341 35784
subst 35747 35764 35748 35781 35785
subst 35747 35748 35743 35763 35786
subst 35746 35744 35743 35787 35784
+ 3472 5
= 35789 1
+ 51 150
= 35791 246
refl 33170
law 35793
subst 35792 25 42 7341 35794
= 35550 24309
spec 7788 17 7789
spec 35796 1 35797
subst 35790 33170 35743 35795 35798
= 35739 13
refl 184
law 35801
subst 35800 183 3393 5138 35802
subst 35742 33169 35743 35799 35803
subst 35742 35743 35744 35788 35804
subst 35740 25 5 35741 35805
mp 185 35738 35806
intro 35807
mp 15766 3623 35808
intro 35809
gen 35810
mp 122 3623 35811
intro 35812
dne 35813
intro 35814
gen 35815
gen 35816
mp 191 35737 35817
intro 35818
spec 145 1 3623
+ 128 5
= 35821 18
= 14354 128
= 7545 127
imp 35823 35824
= 7557 8
= 7556 5
imp 35826 35827
all 35828
spec 40 128 3623
spec 35829 17 35830
spec 35825 5 35831
+ 7545 17
= 35833 1
+ 1 3148
+ 148 5
= 1 35836
= 35836 1
+ 2658 5
= 35839 1
+ 5 5115
spec 32 127 31087
+ 17 7545
= 35843 25
refl 31069
law 35845
subst 35844 128 5115 13893 35846
+ 17 143
= 7427 35848
spec 30766 127 30767
spec 35849 1 35850
subst 35840 31069 35841 35847 35851
subst 35840 35841 35835 35842 35852
= 35836 13
refl 174
law 35855
subst 35854 150 3148 26774 35856
subst 35838 7418 35835 35853 35857
subst 35837 174 35835 35858 35856
+ 5115 5
+ 7295 17
= 35861 1
+ 1 150
+ 5 148
= 35864 8
refl 35863
law 35866
subst 35865 150 3148 26774 35867
+ 7295 1
= 35869 14337
spec 22 127 30807
spec 35870 5 35871
subst 35862 35863 35835 35868 35872
= 35833 42
refl 35821
law 35875
subst 35874 128 5115 13893 35876
subst 35834 35860 35835 35873 35877
subst 35834 35835 174 35859 35878
subst 35834 174 18 3623 35879
mp 35822 35832 35880
mp 129 35820 35881
intro 35882
mp 147 3623 35883
intro 35884
gen 35885
mp 177 3623 35886
intro 35887
dne 35888
intro 35889
gen 35890
gen 35891
gen 35892
mp 182 35819 35893
intro 35894
= 7104 161
imp 35896 89
all 35897
imp 35898 89
= 16526 1541
imp 35900 89
all 35901
imp 35902 89
+ 3345 1227
+ 1541 35904
= 35905 161
spec 35901 35904 3623
+ 2289 64
+ 11463 35908
= 35909 1461
subst 11793 505 142 3623 11799
subst 1751 142 505 35911 4376
* 7569 5
+ 2289 35913
+ 11463 35914
* 7569 1
= 35915 35916
= 1 7545
refl 128
law 35919
subst 35918 128 17 3623 35920
subst 1105 17 128 35921 4896
= 35915 1
+ 3345 1050
+ 5228 35924
+ 64 35925
* 505 128
* 7569 7545
= 1 35928
= 35928 1
* 7302 5115
* 11819 7295
= 35932 1
+ 64 3345
+ 5228 1050
+ 35934 35935
+ 7001 2289
+ 1361 5280
+ 35937 35938
= 35939 1
+ 3345 35935
+ 64 35941
+ 2289 35938
+ 7001 35943
= 35944 31449
+ 2289 14332
+ 1361 16432
= 35946 35947
spec 33587 5228 33588
spec 35948 1050 35949
refl 35942
law 35951
subst 35945 35941 35925 35950 35952
+ 35937 1
= 35954 35389
spec 31554 3345 31555
spec 35955 35935 35956
subst 35940 35942 35926 35953 35957
* 5 5115
* 394 5115
+ 35959 35960
* 17 7295
* 542 7295
+ 35962 35963
= 35964 1
+ 35934 35960
+ 35937 35963
= 35967 35954
= 35963 1
+ 1194 1541
+ 2169 11463
= 35971 1
+ 5228 1541
+ 1361 11463
= 35974 14332
spec 14363 127 14364
refl 35973
law 35977
subst 35975 1541 1050 35976 35978
+ 1 11463
= 35971 35980
refl 35970
law 35982
subst 35981 1194 5228 14365 35983
subst 35972 35973 35935 35979 35984
* 542 8
+ 2169 2171
= 35986 35987
spec 27195 1 27196
spec 35988 127 35989
subst 35969 35970 35935 35985 35990
refl 35966
law 35992
subst 35968 35960 35935 35991 35993
+ 1 35963
= 35964 35995
= 35962 1
+ 59 3345
+ 69 2289
= 35999 16433
refl 35998
law 36001
subst 36000 59 64 12321 36002
spec 4975 1 4976
spec 72 127 36004
subst 35997 35998 35934 36003 36005
refl 35961
law 36007
subst 35996 35959 35934 36006 36008
subst 35965 35966 35936 35994 36009
* 11819 1
+ 70 2171
= 36011 36012
* 150 1
+ 268 59
= 36014 36015
all 36016
spec 80 5 3623
spec 36017 394 36018
spec 36013 5115 36019
subst 35933 35961 35936 36010 36020
subst 35933 35936 35926 35958 36021
* 7302 128
* 11819 7545
= 36024 36011
refl 36023
law 36026
subst 36025 128 5115 13893 36027
* 1 7545
= 35928 36029
refl 35927
law 36031
subst 36030 505 7302 11824 36032
subst 35930 36023 35931 36028 36033
subst 35930 35931 35926 36022 36034
subst 35929 35927 35926 36035 36032
+ 5228 3345
+ 64 36037
+ 1050 36038
+ 1361 2289
+ 7001 36040
+ 5280 36041
= 36042 1
+ 1050 36037
+ 64 36044
+ 5280 36040
+ 7001 36046
= 36047 31449
= 36046 1
+ 1050 3345
+ 5228 36050
+ 5280 2289
+ 1361 36052
= 36053 14332
+ 1 5280
= 14021 36055
spec 15 1050 3623
spec 36056 3345 36057
refl 36051
law 36059
subst 36054 36050 35924 36058 36060
+ 5280 14332
+ 1361 14021
= 36062 36063
+ 12589 8
+ 12589 1
+ 5 36066
= 36065 36067
all 36068
spec 34 1050 3623
spec 36069 5228 36070
spec 36064 3345 36071
subst 36049 36051 35925 36061 36072
refl 36045
law 36074
subst 36048 36044 35925 36073 36075
+ 5280 31449
+ 7001 14021
= 36077 36078
spec 36069 64 36070
spec 36079 36037 36080
subst 36043 36045 35926 36076 36081
* 505 1
+ 3345 36083
+ 1050 36084
+ 5280 35914
= 36086 14021
= 35914 1
+ 64 5228
+ 3345 36089
+ 7001 1361
+ 2289 36091
= 36092 1
+ 3345 5228
+ 64 36094
+ 2289 1361
+ 7001 36096
= 36097 31449
spec 16434 5228 16435
refl 36095
law 36100
subst 36098 36094 36037 36099 36101
spec 35390 5228 35391
subst 36093 36095 36038 36102 36103
= 35914 16432
= 35913 1
* 7302 1
* 11819 5
= 36108 1
+ 59 1194
+ 69 2169
= 36111 1
+ 64 1194
+ 7001 2169
= 36114 31449
refl 36113
law 36116
subst 36115 1194 5228 14365 36117
= 36111 27164
refl 36110
law 36120
subst 36119 59 64 12321 36121
subst 36112 36113 36089 36118 36122
spec 36013 1 36019
subst 36109 36110 36089 36123 36124
= 35913 64
refl 36083
law 36127
subst 36126 505 7302 11824 36128
subst 36106 36107 36089 36125 36129
refl 36084
law 36131
subst 36105 36083 36089 36130 36132
subst 36088 36090 36038 36104 36133
refl 36085
law 36135
subst 36087 36084 36038 36134 36136
+ 1 35914
= 35915 36138
+ 1541 36084
refl 36140
law 36141
subst 36139 1541 1050 35976 36142
subst 35923 36085 36039 36137 36143
subst 35923 36039 35926 36082 36144
subst 35923 35926 35927 36036 36145
subst 35917 128 17 35922 36146
subst 35910 505 142 35912 36147
mp 35906 35907 36148
intro 36149
mp 35903 3623 36150
intro 36151
gen 36152
mp 131 3623 36153
intro 36154
dne 36155
mp 35899 3623 36156
intro 36157
gen 36158
mp 146 3623 36159
intro 36160
dne 36161
intro 36162
intro 36163
gen 36164
gen 36165
gen 36166
gen 36167
mp 173 35895 36168
intro 36169
+ 24270 1
= 36171 148
imp 36172 89
all 36173
imp 36174 89
+ 1544 1
= 36176 24270
imp 36177 89
all 36178
imp 36179 89
+ 24270 8
= 36181 148
spec 36178 8 3623
+ 1544 18
= 36184 5115
= 36184 7570
= 36184 1
+ 5 14288
+ 1 36188
+ 505 128
+ 7569 7545
= 1 36191
= 36191 1
+ 7302 5115
+ 11819 7295
= 36195 1
+ 1 14288
+ 5 36197
spec 32 14288 31087
+ 394 5115
+ 5 36200
+ 542 7295
+ 17 36202
= 36203 25
= 36202 1
+ 1 24270
+ 5 1544
= 36207 8
spec 11822 127 11823
refl 36206
law 36210
subst 36208 24270 14288 36209 36211
+ 549 8
+ 5 3838
= 36213 36214
all 36215
spec 34 394 3623
spec 36216 1 36217
spec 24292 127 36218
subst 36205 36206 36197 36212 36219
refl 36201
law 36221
subst 36204 36200 36197 36220 36222
+ 11819 1
+ 17 3641
= 36224 36225
spec 30766 394 30767
spec 36226 5115 36227
subst 36196 36201 36198 36223 36228
subst 36196 36198 36189 36199 36229
+ 7302 128
+ 11819 7545
= 36232 36224
refl 36231
law 36234
subst 36233 128 5115 13893 36235
+ 1 7545
= 36191 36237
refl 36190
law 36239
subst 36238 505 7302 11824 36240
subst 36193 36231 36194 36236 36241
subst 36193 36194 36189 36230 36242
subst 36192 36190 36189 36243 36240
+ 14288 13
+ 14298 7389
= 36246 1
+ 1 7302
+ 127 36248
+ 5 11819
+ 142 36250
= 36251 1
+ 127 7302
+ 1 36253
+ 142 11819
+ 5 36255
= 36256 8
+ 142 25
= 36258 35848
spec 31222 5 31223
spec 36259 394 36260
refl 36254
law 36262
subst 36257 36253 36188 36261 36263
spec 14338 7302 31230
subst 36252 36254 36189 36264 36265
+ 394 13
+ 127 36267
+ 542 7389
+ 142 36269
= 36270 143
= 36269 1
+ 1 505
+ 5 7569
= 36274 8
refl 36273
law 36276
subst 36275 505 7302 11824 36277
spec 24292 5 36218
subst 36272 36273 36248 36278 36279
refl 36268
law 36281
subst 36271 36267 36248 36280 36282
+ 14298 1
+ 142 3641
= 36284 36285
= 26954 31219
all 36287
spec 23 127 3623
spec 36288 394 36289
spec 36286 13 36290
subst 36247 36268 36249 36283 36291
subst 36247 36249 36189 36266 36292
+ 14288 8
+ 14298 18
= 36295 36284
refl 36294
law 36297
subst 36296 8 13 26921 36298
+ 1 18
= 36184 36300
refl 36181
law 36302
subst 36301 24270 14288 36209 36303
subst 36187 36294 36245 36299 36304
subst 36187 36245 36189 36293 36305
subst 36187 36189 36190 36244 36306
subst 36186 128 17 35922 36307
subst 36185 505 142 35912 36308
mp 36182 36183 36309
intro 36310
mp 36180 3623 36311
intro 36312
gen 36313
mp 131 3623 36314
intro 36315
dne 36316
mp 36175 3623 36317
intro 36318
gen 36319
mp 146 3623 36320
intro 36321
dne 36322
intro 36323
intro 36324
gen 36325
gen 36326
gen 36327
gen 36328
mp 160 36170 36329
intro 36330
= 14336 17
spec 15923 8 3623
+ 394 18
= 36334 1
= 36334 13
subst 11050 7545 127 3623 11056
subst 1936 127 7545 36337 10646
+ 1 7295
+ 7556 5
= 1 36340
= 36340 1
+ 7439 5
= 36343 1
+ 5 13890
spec 32 142 31087
+ 17 505
= 36347 25
refl 14337
law 36349
subst 36348 143 13890 14065 36350
+ 17 3475
= 7440 36352
spec 30766 142 30767
spec 36353 1 36354
subst 36344 14337 36345 36351 36355
subst 36344 36345 36339 36346 36356
= 36340 13
refl 14354
law 36359
subst 36358 7545 7295 11095 36360
subst 36342 35869 36339 36357 36361
subst 36341 14354 36339 36362 36360
+ 142 13
+ 394 7389
= 36365 1
+ 5 7556
= 36367 8
refl 36237
law 36369
subst 36368 7545 7295 11095 36370
spec 24293 1 24294
spec 31221 5 36372
subst 36366 36237 36339 36371 36373
= 36334 3475
refl 14336
law 36376
subst 36375 8 13 26921 36377
subst 36335 36364 36339 36374 36378
subst 36335 36339 14354 36363 36379
subst 36336 7545 127 36338 36380
subst 36335 128 17 35922 36381
mp 36332 36333 36382
intro 36383
mp 15925 3623 36384
intro 36385
gen 36386
mp 131 3623 36387
intro 36388
dne 36389
mp 7481 3623 36390
intro 36391
gen 36392
mp 131 3623 36393
intro 36394
dne 36395
intro 36396
intro 36397
gen 36398
gen 36399
gen 36400
mp 141 36331 36401
intro 36402
spec 121 0 3623
= 5122 1
subst 36405 5 1 3623 14221
mp 4625 36404 36406
intro 36407
intro 36408
gen 36409
gen 36410
mp 126 36403 36411
intro 36412
= 7775 208
spec 115 51 3623
= 1 6
subst 36416 208 246 7827 35675
subst 7814 246 208 36417 7781
mp 36414 36415 36418
intro 36419
gen 36420
mp 118 36413 36421
intro 36422
spec 110 1 3623
mp 3 36424 25457
intro 36425
gen 36426
mp 113 36423 36427
intro 36428
= 4417 1
spec 105 0 3623
mp 36430 36431 4631
intro 36432
gen 36433
mp 108 36429 36434
intro 36435
= 7856 0
spec 100 0 3623
mp 36437 36438 17508
intro 36439
gen 36440
mp 103 36436 36441
intro 36442
spec 95 1 3623
mp 56 36444 4389
intro 36445
gen 36446
mp 98 36443 36447
intro 36448
spec 90 51 3623
mp 53 36450 7888
intro 36451
gen 36452
mp 93 36449 36453
intro 36454
* 69 208
* 17 236
= 36456 36457
imp 84 36458
all 36459
* 59 0
* 5 7856
= 36461 36462
ind 84
* 69 0
= 36465 1
= 18553 70
refl 17505
law 36468
subst 36467 0 7856 17511 36469
= 1 18553
mul0 5
law 36472
subst 36471 17505 0 36473 36469
subst 4870 17505 36462 36470 36474
mul0 59
law 36476
subst 36466 0 36462 36475 36477
mp 36463 36464 36478
* 378 6
= 36480 1
+ 82 69
* 378 5
+ 36483 378
= 36484 1
+ 83 69
+ 33802 378
= 36487 1
* 17 17556
* 127 17557
= 36490 268
mulS 5 1
law 36492
subst 17561 236 17556 36493 17587
refl 36489
law 36495
subst 36491 17556 236 36494 36496
= 1 36490
* 127 1090
+ 33802 268
= 36499 36500
spec 13885 59 13886
spec 36501 5 36502
subst 36498 36489 36486 36503 36496
subst 36488 36489 36457 36497 36504
= 36484 32975
refl 36482
law 36507
subst 36506 82 83 3623 36508
subst 36485 36486 36457 36505 36509
mulS 69 1
law 36511
subst 36481 36482 36457 36510 36512
intro 36513
gen 36514
mp 36460 36479 36515
gen 36516
gen 36517
mp 87 36455 36518
intro 36519
* 2679 5
= 36521 1
* 1 18
* 5 2679
= 36524 1
+ 4941 64
+ 3345 7001
= 36527 1
+ 70 64
+ 163 7001
= 36530 3165
spec 66 1 3623
spec 65 5 36532
refl 36529
law 36534
subst 36531 64 59 36533 36535
= 36527 35344
spec 65 17 36532
refl 36526
law 36539
subst 36537 4941 70 36538 36540
subst 36528 36529 77 36536 36541
* 5 128
+ 3345 59
= 36543 36544
spec 73 17 7895
spec 36545 5 36546
subst 36525 36526 77 36542 36547
* 2679 1
* 1 2679
= 36549 36550
spec 66 18 3623
spec 36551 1 36552
subst 36522 36523 77 36548 36553
gen 36554
gen 36555
gen 36556
mp 81 36520 36557
intro 36558
* 17 35468
+ 69 235
= 36560 36561
imp 72 36562
all 36563
* 5 4417
+ 59 17505
= 36565 36566
ind 72
* 17 4624
= 36569 1
= 69 1
+ 59 0
+ 69 0
= 36573 1090
refl 36572
law 36575
subst 36574 0 17505 36474 36576
= 1 36573
add0 59
law 36579
subst 36578 36572 59 36580 36576
subst 36571 36572 36566 36577 36581
= 36569 70
refl 36565
law 36584
subst 36583 4417 1 4631 36585
subst 36570 59 36566 36582 36586
mp 36567 36568 36587
* 127 35483
= 36589 1
* 17 9
* 127 35481
= 36592 1
+ 68 17
* 127 18
+ 36595 127
= 36596 1
+ 71 17
+ 378 163
+ 36599 127
= 36600 1
+ 70 17
+ 69 36602
+ 163 127
+ 378 36604
= 36605 1277
mulS 17 1
law 36607
subst 35189 235 36602 36608 35191
refl 36603
law 36610
subst 36606 36602 235 36609 36611
+ 36599 1
+ 378 3165
= 36613 36614
+ 7094 1
+ 1308 8
= 36616 36617
all 36618
spec 23 69 3623
spec 36619 70 36620
spec 36615 17 36621
subst 36601 36603 36561 36612 36622
= 36596 5115
refl 36594
law 36625
subst 36624 68 71 3623 36626
subst 36597 36598 36561 36623 36627
mulS 17 8
law 36629
subst 36593 36594 36561 36628 36630
= 36589 268
refl 36560
law 36633
subst 36632 35468 9 35486 36634
subst 36590 36591 36561 36631 36635
intro 36636
gen 36637
mp 36564 36588 36638
gen 36639
gen 36640
mp 75 36559 36641
intro 36642
= 236 7712
imp 65 36644
all 36645
= 7856 48
ind 65
= 17505 1
subst 23831 48 0 23829 23833
subst 36649 0 48 36650 17508
mp 36647 36648 36651
* 6 17
= 1 36653
spec 62 1 3623
spec 61 5 36655
refl 7712
law 36657
subst 36654 7712 17559 36656 36658
subst 17591 59 64 3623 17593
subst 17558 17559 7712 36659 36660
subst 17562 17556 7712 36661 36493
intro 36662
gen 36663
mp 36646 36652 36664
gen 36665
mp 67 36643 36666
intro 36667
* 6 208
+ 236 208
= 36669 36670
imp 61 36671
all 36672
+ 7856 0
= 7710 36674
ind 61
= 7705 1
+ 17505 0
= 1 36678
add0 7856
law 36680
refl 36674
law 36682
subst 36679 36674 7856 36681 36683
subst 4870 7856 36674 36684 17511
subst 36677 0 36674 36685 34627
mp 36675 36676 36686
* 183 6
= 36688 1
+ 3125 183
= 36690 1
+ 60 6
+ 69 5
+ 36693 183
= 36694 1
+ 60 5
s 36696
+ 36693 17
s 36698
= 36699 1
+ 17556 1
s 36701
+ 17557 5
s 36703
= 36704 1
+ 17556 208
+ 17557 6
= 36707 35700
refl 36706
law 36709
subst 36708 17556 236 36494 36710
= 1 36707
addS 17556 1
law 36713
subst 36712 36706 36702 36714 36710
subst 36705 36706 36670 36711 36715
= 36699 208
+ 36693 1
+ 1090 5
= 36718 36719
+ 475 1
+ 1277 5
= 36721 36722
all 36723
spec 29 59 3623
spec 36724 1 36725
spec 36720 5 36726
refl 36697
law 36728
subst 36717 36696 36701 36727 36729
subst 36700 36702 36670 36716 36730
addS 60 5
law 36732
subst 36695 36697 36670 36731 36733
= 36690 35704
subst 36735 58 60 3623 34738
subst 36691 36692 36670 36734 36736
mulS 6 1
law 36738
subst 36689 34736 36670 36737 36739
intro 36740
gen 36741
mp 36673 36687 36742
gen 36743
mp 63 36668 36744
intro 36745
* 51 208
= 36747 208
imp 56 36748
all 36749
* 51 0
= 36751 0
ind 56
mul0 51
law 36754
mp 36752 36753 36755
* 51 6
= 36757 1
+ 55 51
+ 790 51
= 36760 1
+ 55 0
s 36762
+ 790 0
s 36764
= 36765 1
subst 16291 55 1 3623 16293
= 36765 208
add0 55
law 36769
refl 36763
law 36771
subst 36768 36762 55 36770 36772
subst 36766 16282 208 36767 36773
addS 55 0
law 36775
subst 36761 36763 208 36774 36776
mulS 51 1
law 36778
subst 36758 36759 208 36777 36779
intro 36780
gen 36781
mp 36750 36756 36782
mp 57 36746 36783
intro 36784
= 4951 1
+ 7856 1
+ 17505 5
= 36788 1
= 36788 13
refl 36787
law 36791
subst 36790 7856 0 17508 36792
subst 36789 2 1 25457 36793
mulS 1 0
law 36795
subst 36786 36787 1 36794 36796
gen 36797
mp 54 36785 36798
intro 36799
* 0 208
= 36801 0
imp 49 36802
all 36803
= 2408 0
ind 49
mp 36805 36806 16977
* 0 6
= 36808 1
+ 48 0
+ 23830 0
= 36811 1
add0 48
law 36813
subst 36812 48 0 3623 36814
mulS 0 1
law 36816
subst 36809 36810 0 36815 36817
intro 36818
gen 36819
mp 36804 36807 36820
mp 50 36800 36821
intro 36822
= 128 25
imp 36824 3096
= 143 8
imp 36826 20151
all 36827
spec 40 17 3623
spec 36828 5 36829
spec 36825 1 36830
= 3148 1
spec 14 5 7780
subst 36832 13 8 36833 3623
subst 7656 42 8 36834 7341
mp 36 36831 36835
intro 36836
gen 36837
gen 36838
gen 36839
mp 47 36823 36840
intro 36841
+ 17 208
= 36843 35468
imp 36844 37
imp 38 36845
all 36846
= 4624 4417
imp 36848 119
ind 38
subst 36405 4417 1 4631 3623
subst 1324 4624 1 36851 14224
intro 36852
mp 36849 36850 36853
= 35744 9
inj 25 8
law 36856
+ 127 6
= 36858 1
subst 36859 35468 9 35486 3623
= 1 36858
addS 17 1
law 36862
refl 36843
law 36864
subst 36861 36843 35744 36863 36865
subst 35747 36843 9 36860 36866
mp 36855 36857 36867
mp 36 3623 36868
intro 36869
intro 36870
gen 36871
mp 36847 36854 36872
gen 36873
gen 36874
mp 41 36842 36875
intro 36876
+ 127 18
= 36878 1
+ 2679 5
= 36880 1
+ 7389 1
= 3138 31476
spec 30766 17 30767
spec 36883 1 36884
= 36880 13
refl 19
law 36887
subst 36886 18 7389 7399 36888
subst 36881 36882 31 36885 36889
= 1 36880
+ 2679 1
= 36892 31475
spec 14356 5 14357
spec 36893 1 36894
subst 36891 19 20 36895 36888
subst 36879 19 31 36890 36896
gen 36897
gen 36898
gen 36899
mp 35 36877 36900
intro 36901
+ 17 13
+ 150 17
= 1 36904
spec 14356 1 14357
spec 30765 5 36906
refl 26
law 36908
subst 36905 26 36903 36907 36909
= 36878 128
refl 20
law 36912
subst 36911 8 13 26921 36913
subst 36879 36903 26 36910 36914
subst 36881 20 26 36915 36895
gen 36916
gen 36917
gen 36918
mp 30 36902 36919
intro 36920
+ 18 208
+ 17 35468
= 36922 36923
imp 21 36924
all 36925
+ 8 0
+ 5 4417
= 36927 36928
ind 21
+ 18 0
= 36931 1
= 18 25
= 1 4624
refl 4417
law 36935
subst 36934 4417 1 4631 36936
subst 36933 1 4417 36937 14226
add0 8
law 36939
subst 36932 8 36928 36938 36940
mp 36929 36930 36941
+ 2679 6
= 36943 1
s 19
s 36880
= 36946 1
s 20
s 36878
= 36949 1
+ 17 9
+ 127 35481
= 36952 128
refl 36951
law 36954
subst 36953 9 35468 35489 36955
= 1 36952
addS 17 8
law 36958
subst 36957 36951 36948 36959 36955
subst 36950 36951 36923 36956 36960
= 36946 208
refl 36945
law 36963
subst 36962 19 20 3623 36964
subst 36947 36948 36923 36961 36965
addS 18 1
law 36967
subst 36944 36945 36923 36966 36968
intro 36969
gen 36970
mp 36926 36942 36971
gen 36972
gen 36973
mp 24 36921 36974
intro 36975
= 35468 33153
imp 14 36977
all 36978
= 4417 2
ind 14
= 1 26948
refl 2
law 36983
subst 36982 2 1 25457 36984
subst 4625 1 2 36985 4631
mp 36980 36981 36986
s 13
= 1 33156
spec 11 1 3623
spec 10 5 36990
subst 36989 33153 36988 36991 33200
= 35481 208
refl 9
law 36994
subst 36993 8 13 3623 36995
subst 35482 36988 33153 36992 36996
subst 35712 9 33153 36997 35486
intro 36998
gen 36999
mp 36979 36987 37000
gen 37001
mp 16 36976 37002
intro 37003
+ 6 208
s 35468
= 37005 37006
imp 10 37007
all 37008
+ 208 0
= 37010 7815
ind 10
+ 6 0
= 37013 1
subst 35653 1 4417 36937 35675
add0 208
law 37016
subst 37014 208 7815 37015 37017
mp 37011 37012 37018
+ 183 6
= 37020 1
s 7
s 33159
= 37023 1
s 9
s 35481
= 37026 208
refl 37025
law 37028
subst 37027 9 35468 35489 37029
= 37023 208
refl 37022
law 37032
subst 37031 7 9 3623 37033
subst 37024 37025 37006 37030 37034
addS 6 1
law 37036
subst 37021 37022 37006 37035 37037
intro 37038
gen 37039
mp 37009 37019 37040
gen 37041
mp 12 37004 37042
intro 37043
+ 0 208
= 37045 208
imp 3 37046
all 37047
= 16972 0
ind 3
mp 37049 37050 16974
+ 0 6
= 37052 1
s 2
s 26948
= 37055 208
refl 37054
law 37057
subst 37056 2 1 3623 37058
addS 0 1
law 37060
subst 37053 37054 208 37059 37061
intro 37062
gen 37063
mp 37048 37051 37064
mp 4 37044 37065"
run_cmd PepinPA.PeanisMeta.Checked.install ``target ``certificate `PepinReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PepinPA.Peanis.Derives .pa [] target :=
  (PepinPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PepinPA.Peanis.Env) : PepinPA.Peanis.Holds ρ target :=
  PepinPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ PepinPA.Peanis.Derives .pa [] .bot := PepinPA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + ((Nat.succ n4) * n6)) = (n4 + ((Nat.succ n4) * n7))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ n4)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (Nat.succ n4)) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = (Nat.succ n4))))) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ n2) * n5)) = (n2 + ((Nat.succ n2) * n6))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ n2)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ n2)) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ n2))))) → False)) → False))))))))))) → False)) → False) :=
  PepinPA.Peanis.export_negative verified PepinPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n1)))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + ((Nat.succ n4) * n6)) = (n4 + ((Nat.succ n4) * n7))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ n4))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (Nat.succ n4))) → (((n6 = (Nat.succ 0)) → False) → (n6 = (Nat.succ n4)))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n2))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((Nat.succ n2) * n5)) = (n2 + ((Nat.succ n2) * n6))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ n2))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ n2))) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ n2))))))))))))))))) :=
  PepinPA.Peanis.export_correct verified PepinPA.Peanis.emptyEnv em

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
end PepinReplay
