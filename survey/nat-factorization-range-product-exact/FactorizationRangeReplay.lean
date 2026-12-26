-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FactorizationRangeReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FactorizationRangeKernel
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

end FactorizationRangeKernel



namespace FactorizationRangeKernel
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

end FactorizationRangeKernel



namespace FactorizationRangeKernel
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

end FactorizationRangeKernel



namespace FactorizationRangeKernel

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

end FactorizationRangeKernel



namespace FactorizationRangeKernel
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

end FactorizationRangeKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FactorizationRangeKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FactorizationRangeKernel.Term.var
  | "z" => some ``FactorizationRangeKernel.Term.zero
  | "s" => some ``FactorizationRangeKernel.Term.succ
  | "+" => some ``FactorizationRangeKernel.Term.add
  | "*" => some ``FactorizationRangeKernel.Term.mul
  | "bot" => some ``FactorizationRangeKernel.Form.bot
  | "=" => some ``FactorizationRangeKernel.Form.eq
  | "in" => some ``FactorizationRangeKernel.Form.mem
  | "imp" => some ``FactorizationRangeKernel.Form.imp
  | "all" => some ``FactorizationRangeKernel.Form.allN
  | "allS" => some ``FactorizationRangeKernel.Form.allS
  | "refl" => some ``FactorizationRangeKernel.Law.refl
  | "inj" => some ``FactorizationRangeKernel.Law.injective
  | "nz" => some ``FactorizationRangeKernel.Law.nonzero
  | "add0" => some ``FactorizationRangeKernel.Law.addZero
  | "addS" => some ``FactorizationRangeKernel.Law.addSucc
  | "mul0" => some ``FactorizationRangeKernel.Law.mulZero
  | "mulS" => some ``FactorizationRangeKernel.Law.mulSucc
  | "?" => some ``FactorizationRangeKernel.Proof.hole
  | "hyp" => some ``FactorizationRangeKernel.Proof.hyp
  | "law" => some ``FactorizationRangeKernel.Proof.law
  | "intro" => some ``FactorizationRangeKernel.Proof.intro
  | "mp" => some ``FactorizationRangeKernel.Proof.app
  | "dne" => some ``FactorizationRangeKernel.Proof.dne
  | "gen" => some ``FactorizationRangeKernel.Proof.genN
  | "genS" => some ``FactorizationRangeKernel.Proof.genS
  | "spec" => some ``FactorizationRangeKernel.Proof.specN
  | "specS" => some ``FactorizationRangeKernel.Proof.specS
  | "subst" => some ``FactorizationRangeKernel.Proof.subst
  | "ind" => some ``FactorizationRangeKernel.Proof.ind
  | "comp" => some ``FactorizationRangeKernel.Proof.comp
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

end FactorizationRangeKernel.Export



namespace FactorizationRangeMeta.Direct
open FactorizationRangeKernel Lean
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
  | term (t : FactorizationRangeKernel.Term)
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

def termM : FactorizationRangeKernel.Term → M Expr
  | .var n => do aM ``FactorizationRangeKernel.Term.var #[← natM n]
  | .zero => cM ``FactorizationRangeKernel.Term.zero
  | .succ x => do aM ``FactorizationRangeKernel.Term.succ #[← termM x]
  | .add x y => do aM ``FactorizationRangeKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FactorizationRangeKernel.Term.mul #[← termM x,← termM y]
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

end FactorizationRangeMeta.Direct

open FactorizationRangeKernel Lean
namespace FactorizationRangeMeta.Checked
open FactorizationRangeMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FactorizationRangeKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FactorizationRangeKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FactorizationRangeKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FactorizationRangeMeta.Checked

namespace FactorizationRangeMeta.Checked
open FactorizationRangeKernel Lean Direct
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
end FactorizationRangeMeta.Checked



namespace FactorizationRangeReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FactorizationRangeKernel.Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
s 3
+ 9 1
= 10 0
imp 11 5
all 12
imp 13 5
v n1
z
= 15 16
imp 14 17
v n6
+ 19 0
v n7
= 20 21
s 16
s 23
+ 24 1
* 23 15
s 26
= 25 27
imp 28 5
all 29
imp 30 5
v n2
* 1 27
+ 33 23
= 32 34
imp 35 5
all 36
imp 37 5
imp 38 5
imp 31 39
imp 40 5
s 32
+ 42 1
v n12
= 43 44
imp 45 5
all 46
imp 47 5
s 15
+ 49 1
* 42 0
s 51
= 50 52
imp 53 5
all 54
imp 55 5
* 1 52
+ 57 15
= 3 58
imp 59 5
all 60
imp 61 5
imp 62 5
imp 56 63
imp 64 5
* 42 15
s 66
+ 67 1
s 42
* 69 0
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 66
= 3 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 1
v n10
s 92
* 93 15
s 94
= 91 95
imp 96 5
all 97
imp 98 5
* 1 95
+ 100 89
= 32 101
imp 102 5
all 103
imp 104 5
imp 105 5
imp 99 106
imp 107 5
imp 108 5
imp 88 109
imp 110 5
imp 111 5
imp 41 112
imp 113 5
imp 114 5
all 115
imp 116 5
imp 117 5
all 118
imp 119 5
v n11
= 43 121
imp 122 5
all 123
imp 124 5
imp 125 85
all 126
all 127
v n9
s 129
* 130 15
s 131
= 10 132
imp 133 5
all 134
imp 135 5
* 1 132
+ 137 3
= 32 138
imp 139 5
all 140
imp 141 5
imp 142 5
imp 136 143
imp 144 5
imp 145 5
imp 128 146
imp 147 5
imp 148 5
imp 41 149
imp 150 5
imp 151 5
all 152
imp 153 5
imp 154 5
all 155
imp 156 5
v n8
= 43 158
imp 159 5
all 160
imp 161 5
imp 162 85
all 163
all 164
s 0
+ 166 1
s 19
* 168 15
s 169
= 167 170
imp 171 5
all 172
imp 173 5
* 1 170
+ 175 0
= 32 176
imp 177 5
all 178
imp 179 5
imp 180 5
imp 174 181
imp 182 5
imp 183 5
imp 165 184
imp 185 5
imp 186 5
imp 41 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 192 5
all 193
imp 194 5
* 15 1
* 196 89
= 197 32
imp 198 5
imp 195 199
imp 200 5
imp 201 5
imp 157 202
imp 203 5
imp 204 5
imp 120 205
imp 206 5
imp 207 5
imp 22 208
imp 209 5
imp 210 5
all 211
imp 212 5
imp 213 5
all 214
imp 215 5
imp 216 5
all 217
imp 218 5
imp 219 5
all 220
imp 221 5
imp 8 222
imp 223 5
imp 18 224
imp 225 5
s 168
* 227 15
s 228
= 167 229
imp 230 5
all 231
imp 232 5
* 1 229
+ 234 0
= 32 235
imp 236 5
all 237
imp 238 5
imp 239 5
imp 233 240
imp 241 5
s 158
= 43 243
imp 244 5
all 245
imp 246 5
= 25 3
imp 248 5
all 249
imp 250 5
= 196 89
imp 252 5
all 253
imp 254 5
= 1 23
imp 256 5
= 1 3
imp 257 258
imp 255 259
all 260
imp 261 5
imp 251 262
imp 263 5
+ 89 1
= 265 23
imp 266 5
all 267
imp 268 5
= 32 16
imp 269 270
= 158 16
imp 272 270
* 15 92
s 274
+ 275 1
= 276 71
imp 277 5
all 278
imp 279 5
+ 76 274
= 3 281
imp 282 5
all 283
imp 284 5
imp 285 5
imp 280 286
imp 287 5
imp 65 288
imp 162 289
all 290
all 291
imp 292 184
imp 293 5
imp 294 5
imp 41 295
imp 296 5
imp 297 5
all 298
imp 299 5
imp 300 5
all 301
imp 302 5
* 1 15
= 304 129
imp 305 5
imp 303 306
imp 307 5
imp 308 5
all 309
imp 310 5
= 25 89
imp 312 5
all 313
imp 314 5
imp 272 5
* 89 1
= 317 15
imp 318 5
all 319
imp 320 5
imp 321 5
imp 316 322
imp 315 323
imp 324 5
imp 311 325
imp 326 5
imp 327 5
imp 273 328
imp 329 5
imp 330 5
imp 271 331
imp 332 5
imp 333 5
all 334
imp 335 5
imp 264 336
imp 264 5
imp 338 17
imp 339 5
imp 337 340
imp 341 5
= 43 19
imp 343 5
all 344
imp 345 5
* 15 158
s 347
+ 348 1
= 349 71
imp 350 5
all 351
imp 352 5
+ 76 347
= 3 354
imp 355 5
all 356
imp 357 5
imp 358 5
imp 353 359
imp 360 5
imp 65 361
imp 346 362
all 363
all 364
* 9 15
s 366
= 167 367
imp 368 5
all 369
imp 370 5
* 1 367
+ 372 0
= 32 373
imp 374 5
all 375
imp 376 5
imp 377 5
imp 371 378
imp 379 5
imp 380 5
imp 365 381
imp 382 5
imp 383 5
imp 41 384
imp 385 5
imp 386 5
all 387
imp 388 5
imp 389 5
all 390
imp 391 5
* 0 15
s 393
+ 394 1
s 9
* 396 89
s 397
= 395 398
imp 399 5
all 400
imp 401 5
* 1 398
+ 403 393
= 19 404
imp 405 5
all 406
imp 407 5
imp 408 5
imp 402 409
imp 410 5
imp 411 5
imp 392 412
imp 413 5
imp 414 5
imp 342 415
imp 416 5
imp 417 5
all 418
imp 419 5
imp 420 5
all 421
imp 422 5
imp 65 423
imp 247 424
all 425
all 426
imp 427 5
imp 242 428
imp 429 5
imp 430 5
imp 41 431
imp 432 5
imp 433 5
all 434
imp 435 5
imp 436 5
all 437
imp 438 5
= 1 15
imp 439 440
imp 226 441
imp 8 442
all 443
all 444
all 445
all 446
imp 270 5
= 167 32
imp 449 5
all 450
imp 451 5
= 129 16
imp 453 270
= 304 92
imp 455 5
imp 303 456
imp 457 5
imp 458 5
all 459
imp 460 5
imp 453 5
imp 462 322
imp 315 463
imp 464 5
imp 461 465
imp 466 5
imp 467 5
imp 454 468
imp 469 5
imp 470 5
imp 271 471
imp 472 5
imp 473 5
all 474
imp 475 5
imp 264 476
imp 477 340
imp 478 5
imp 479 415
imp 480 5
imp 481 5
all 482
imp 483 5
imp 484 5
all 485
imp 486 5
imp 65 487
imp 346 488
all 489
all 490
imp 491 5
imp 380 492
imp 493 5
imp 494 5
imp 41 495
imp 496 5
imp 497 5
all 498
imp 499 5
imp 500 5
all 501
imp 502 5
= 1 32
imp 503 504
imp 452 505
imp 448 506
all 507
all 508
all 509
imp 510 5
imp 447 511
imp 512 5"
noncomputable def certificate : FactorizationRangeKernel.Proof :=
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
= 7 17
imp 252 89
all 253
imp 254 89
imp 215 255
all 256
all 257
s 142
+ 259 1
v n5
s 261
= 260 262
imp 263 89
all 264
imp 265 89
* 259 5
+ 267 127
= 268 261
* 259 1
+ 270 17
= 271 261
imp 272 219
imp 269 273
imp 266 274
all 275
all 276
all 277
all 278
all 279
all 280
s 127
= 184 282
imp 283 89
all 284
imp 285 89
* 282 1
+ 287 17
= 288 142
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
= 7 282
imp 296 89
all 297
imp 298 89
+ 287 5
= 300 142
imp 301 89
all 302
imp 303 89
imp 304 89
imp 299 305
imp 306 89
imp 307 119
imp 295 308
all 309
all 310
all 311
all 312
* 183 127
s 314
= 7 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 5
= 142 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
* 315 1
+ 329 5
= 330 142
imp 331 89
all 332
imp 333 89
imp 334 89
imp 319 335
imp 336 89
imp 328 337
all 338
all 339
all 340
all 341
* 282 142
s 343
= 184 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 17
= 261 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 7 344
imp 358 89
all 359
imp 360 89
+ 349 5
= 261 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
imp 369 119
imp 357 370
all 371
all 372
all 373
all 374
all 375
s 51
+ 377 1
* 51 5
s 379
= 378 380
imp 381 89
all 382
imp 383 89
* 1 380
+ 385 51
= 17 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
= 184 0
imp 394 89
all 395
imp 396 89
* 5 261
s 398
+ 399 1
s 183
* 401 127
s 402
= 400 403
imp 404 89
all 405
imp 406 89
* 1 403
+ 408 398
= 142 409
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
imp 328 416
imp 397 417
all 418
all 419
imp 393 89
imp 420 421
imp 422 89
imp 423 89
imp 393 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
all 432
= 246 17
imp 434 89
all 435
imp 436 89
= 246 5
imp 438 89
all 439
imp 440 89
= 246 69
imp 442 89
all 443
imp 444 89
imp 441 445
imp 437 446
all 447
all 448
* 127 1
= 450 17
imp 451 89
all 452
imp 453 89
= 450 69
imp 455 89
all 456
imp 457 89
imp 454 458
all 459
all 460
all 461
imp 188 123
all 463
all 464
= 25 69
imp 466 89
all 467
imp 468 89
imp 441 469
all 470
all 471
= 8 127
imp 473 89
all 474
imp 475 89
= 59 17
imp 477 89
all 478
imp 479 89
imp 476 480
imp 441 481
all 482
imp 136 89
imp 483 484
imp 485 89
imp 486 89
imp 441 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
= 300 17
imp 495 89
all 496
imp 497 89
imp 498 89
imp 299 499
imp 500 89
imp 501 89
all 502
imp 503 89
all 504
all 505
imp 337 328
all 507
all 508
all 509
all 510
imp 328 89
all 512
imp 513 89
all 514
all 515
all 516
imp 441 212
all 518
* 5 5
* 5 520
s 521
= 58 522
imp 523 89
all 524
imp 525 89
imp 441 526
all 527
* 127 17
* 529 59
* 163 70
= 530 531
all 532
all 533
all 534
all 535
= 246 142
imp 537 89
all 538
imp 539 89
= 8 142
imp 541 89
all 542
imp 543 89
= 59 261
imp 545 89
all 546
imp 547 89
imp 544 548
imp 441 549
all 550
= 25 127
imp 552 89
all 553
imp 554 89
* 183 261
s 556
* 557 5
* 282 261
s 559
* 560 1
s 561
= 558 562
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 255 569
imp 555 570
imp 551 571
imp 540 572
all 573
all 574
all 575
all 576
s 70
* 5 578
+ 579 1
* 17 580
s 581
s 69
* 583 578
= 582 584
all 585
all 586
all 587
= 59 127
imp 589 89
all 590
imp 591 89
imp 219 592
imp 441 593
all 594
= 7 127
imp 596 89
all 597
imp 598 89
* 6 142
s 600
* 601 1
* 344 17
s 603
= 602 604
imp 605 89
all 606
imp 607 89
imp 599 608
all 609
imp 610 89
all 611
imp 612 89
imp 595 613
imp 437 614
all 615
all 616
s 287
+ 529 5
* 618 619
+ 17 620
* 1 619
+ 622 17
* 623 282
+ 624 5
= 621 625
all 626
all 627
all 628
all 629
* 344 1
= 631 5
imp 632 89
all 633
imp 634 89
+ 261 5
= 636 350
imp 637 89
all 638
imp 639 89
imp 640 89
imp 348 641
imp 642 89
imp 635 643
imp 357 644
all 645
all 646
all 647
all 648
all 649
= 246 127
imp 651 89
all 652
imp 653 89
= 59 142
imp 655 89
all 656
imp 657 89
imp 476 658
imp 441 659
all 660
= 5 350
imp 662 89
all 663
imp 664 89
imp 665 89
imp 348 666
imp 667 89
= 184 261
imp 669 89
all 670
imp 671 89
v n6
* 183 673
s 674
= 7 675
imp 676 89
all 677
imp 678 89
v n7
* 1 675
+ 681 5
= 680 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 679 687
imp 688 89
= 127 682
imp 690 89
all 691
imp 692 89
imp 693 89
imp 679 694
imp 695 89
imp 689 696
imp 672 697
all 698
all 699
imp 700 89
imp 668 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 476 706
imp 661 707
imp 654 708
all 709
all 710
all 711
all 712
imp 328 544
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 689 737
imp 672 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 483 745
imp 441 746
all 747
all 748
all 749
all 750
+ 282 1
s 267
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 673
imp 767 89
all 768
imp 769 89
* 183 680
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 328
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 689
imp 672 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 261 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 689
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 680
s 845
+ 846 1
= 847 403
imp 848 89
all 849
imp 850 89
+ 408 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 328 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 393 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 673
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 261
s 884
+ 885 1
s 259
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 393 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
= 450 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 454 932
all 933
all 934
all 935
* 5 673
s 937
+ 938 1
= 939 403
imp 940 89
all 941
imp 942 89
+ 408 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 328 951
imp 397 952
all 953
all 954
= 752 380
imp 956 89
all 957
imp 958 89
+ 385 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 955 968
imp 969 89
imp 970 89
imp 393 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
= 752 889
imp 984 89
all 985
imp 986 89
+ 894 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 883 996
imp 997 89
imp 998 89
imp 393 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 680
imp 1008 89
all 1009
imp 1010 89
* 5 777
s 1012
+ 1013 1
= 1014 403
imp 1015 89
all 1016
imp 1017 89
+ 408 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 328 1026
imp 1011 1027
all 1028
all 1029
* 262 5
s 1031
= 752 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 89
imp 1030 1046
imp 1047 89
imp 1048 89
imp 393 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
* 1 127
= 5 1058
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1007 1065
all 1066
all 1067
all 1068
= 260 1032
imp 1070 89
all 1071
imp 1072 89
+ 1037 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1030 1082
imp 1083 89
imp 1084 89
imp 393 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1057 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
* 5 810
s 1100
+ 1101 1
= 1102 403
imp 1103 89
all 1104
imp 1105 89
+ 408 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 328 1114
imp 770 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 393 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 777 673
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 261 127
s 1138
+ 1139 1
+ 673 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 393 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 875 1172
all 1173
all 1174
all 1175
= 184 777
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 876 5
s 1184
= 260 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 393 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1011 1115
all 1211
all 1212
imp 1213 1046
imp 1214 89
imp 1215 89
imp 393 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 927
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 529 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 378 261
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 403
imp 1253 89
all 1254
imp 1255 89
+ 408 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 328 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 393 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 261 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 810
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 680
* 1296 5
s 1297
= 752 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 393 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 658
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 261 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 752 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 393 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 378 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 658
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 378 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 673 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 403
imp 1515 89
all 1516
imp 1517 89
+ 408 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 328 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 393 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1058 261
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 378 673
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 673 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 393 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 261
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 927 89
imp 1444 89
all 1620
imp 1621 89
imp 1622 206
all 1623
imp 1619 1624
all 1625
all 1626
imp 207 123
imp 927 1628
all 1629
all 1630
= 48 5
imp 1632 89
all 1633
imp 1634 89
imp 1635 206
all 1636
imp 480 119
imp 927 1638
all 1639
all 1640
= 59 51
imp 1642 89
all 1643
imp 1644 89
imp 1645 980
all 1646
= 25 51
imp 1648 89
all 1649
imp 1650 89
imp 1651 1624
all 1652
all 1653
= 51 0
imp 1655 1415
= 64 51
imp 1657 89
imp 1057 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1655 89
imp 1664 1482
imp 1480 1665
imp 1666 89
imp 1663 1667
imp 1668 89
imp 1669 89
imp 1656 1670
imp 1671 89
imp 1672 89
imp 1467 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 206
all 1679
all 1680
= 378 17
imp 1682 89
all 1683
imp 1684 89
imp 980 89
= 1 17
imp 1686 1687
imp 592 1688
all 1689
imp 1690 89
imp 1685 1691
imp 1692 89
imp 1693 1678
imp 1693 89
imp 1695 206
imp 1696 89
imp 1694 1697
imp 1698 89
imp 1699 206
all 1700
all 1701
imp 875 441
all 1703
all 1704
imp 441 1705
all 1706
= 1 127
imp 1686 1708
imp 658 1709
all 1710
imp 1711 89
imp 1480 1712
imp 1713 89
imp 1414 1233
imp 1509 1233
imp 1183 1367
imp 1717 89
imp 1718 89
imp 393 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 1588
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1553 1433
imp 1427 1733
imp 1734 89
imp 1732 1735
imp 1736 89
imp 1737 89
imp 1716 1738
imp 1739 89
imp 1740 89
imp 1715 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1714 1746
imp 1714 89
imp 1748 1415
imp 1749 89
imp 1747 1750
imp 1751 89
imp 1752 1703
all 1753
all 1754
all 1755
all 1756
= 260 127
imp 1758 89
all 1759
imp 1760 89
s 161
+ 1762 1
= 1763 163
imp 1764 89
all 1765
imp 1766 89
imp 123 1767
imp 437 1768
imp 1761 1769
all 1770
all 1771
all 1772
all 1773
imp 1622 89
all 1775
imp 1776 89
all 1777
all 1778
imp 1350 1415
= 64 142
imp 1781 89
imp 1057 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1387 1482
imp 1480 1788
imp 1789 89
imp 1787 1790
imp 1791 89
imp 1792 89
imp 1780 1793
imp 1794 89
imp 1795 89
imp 1467 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1693 1801
imp 1802 1697
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
all 1807
all 1808
imp 1609 89
all 1810
imp 1811 89
imp 1812 1687
all 1813
imp 1444 1814
all 1815
all 1816
all 1817
all 1818
imp 231 89
all 1820
imp 1821 89
imp 1822 206
all 1823
imp 480 480
imp 102 1825
all 1826
imp 1827 89
imp 92 1828
imp 1829 89
imp 1830 89
imp 102 1831
imp 1832 89
all 1833
+ 69 1
= 1835 127
imp 1836 89
imp 599 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 441 1845
all 1846
all 1847
imp 1233 1708
+ 450 5
= 1850 142
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 599 1855
imp 1856 89
imp 654 1857
imp 1858 89
imp 1849 1859
imp 1860 89
imp 1839 1861
all 1862
all 1863
all 1864
all 1865
imp 1415 1687
+ 70 5
= 1868 127
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 255 1873
imp 1874 89
imp 437 1875
imp 1876 89
imp 1867 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
all 1882
all 1883
imp 592 480
imp 658 1885
all 1886
imp 1887 89
imp 480 1888
imp 1889 89
imp 1890 89
imp 592 1891
imp 1892 89
imp 658 480
imp 592 1894
all 1895
imp 1896 89
imp 592 1897
imp 1898 89
imp 1899 89
imp 480 1900
imp 1901 89
imp 1893 1902
all 1903
all 1904
all 1905
= 450 18
imp 1907 89
all 1908
imp 1909 89
imp 1910 931
imp 454 1911
all 1912
all 1913
all 1914
imp 1910 454
imp 931 1916
all 1917
all 1918
all 1919
+ 17 163
+ 0 450
= 1921 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 927
all 1930
all 1931
* 261 5
+ 142 1933
+ 127 1283
= 1934 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
+ 127 1933
+ 17 1283
= 1943 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
= 1934 1944
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1951 1958
imp 1942 1959
all 1960
all 1961
all 1962
all 1963
* 142 5
+ 127 1965
+ 17 1428
= 1966 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
+ 17 1965
+ 127 1428
= 1975 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1974 1983
all 1984
all 1985
all 1986
= 1428 127
imp 1988 89
all 1989
imp 1990 89
imp 1974 1951
imp 1991 1992
all 1993
all 1994
all 1995
all 1996
imp 927 1929
all 1998
all 1999
imp 548 480
imp 658 2001
all 2002
imp 2003 89
imp 658 2004
imp 2005 89
imp 2006 89
imp 592 2007
imp 2008 89
imp 592 2001
all 2010
imp 2011 89
imp 658 2012
imp 2013 89
imp 2014 89
imp 480 2015
imp 2016 89
imp 2009 2017
imp 1942 2018
all 2019
all 2020
all 2021
all 2022
= 7 142
imp 2024 89
all 2025
imp 2026 89
+ 529 1
= 2028 142
imp 2029 89
imp 2027 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 654 2035
imp 2036 89
imp 1417 2037
imp 2038 89
imp 1839 2039
all 2040
all 2041
all 2042
all 2043
imp 1415 206
imp 437 1842
imp 2046 89
imp 2045 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
all 2052
all 2053
= 752 261
imp 2055 89
all 2056
imp 2057 89
* 142 127
+ 2059 17
= 2060 261
imp 2061 89
imp 2058 2062
imp 2063 89
= 7 261
imp 2065 89
all 2066
imp 2067 89
+ 1965 1
= 2069 261
imp 2070 89
imp 2068 2071
imp 2072 89
= 17 1
imp 2074 89
imp 1610 2075
imp 2076 89
imp 2073 2077
imp 2064 2078
all 2079
all 2080
all 2081
all 2082
all 2083
all 2084
imp 1861 1839
imp 2039 2086
imp 654 2087
all 2088
all 2089
all 2090
all 2091
imp 1861 1836
imp 2039 2093
all 2094
all 2095
all 2096
all 2097
+ 142 450
= 1921 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 1879 2106
all 2107
all 2108
all 2109
= 5 17
imp 1350 2111
= 184 142
imp 2113 89
all 2114
imp 2115 89
+ 1428 17
= 2117 127
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2116 2122
imp 2123 89
imp 540 2124
imp 2125 89
imp 2112 2126
imp 2127 89
imp 548 1894
all 2129
imp 2130 89
imp 592 2131
imp 2132 89
imp 2133 89
imp 658 2134
imp 2135 89
imp 2017 2136
imp 2128 2137
all 2138
all 2139
all 2140
all 2141
imp 1893 89
all 2143
imp 2144 89
imp 555 2145
all 2146
all 2147
all 2148
all 2145
all 2150
imp 927 1239
all 2152
all 2153
all 2154
= 450 261
imp 2156 89
all 2157
imp 2158 89
= 450 142
imp 2160 89
all 2161
imp 2162 89
= 59 673
imp 2164 89
all 2165
imp 2166 89
imp 548 658
imp 2167 2168
all 2169
imp 2170 89
imp 2163 2171
imp 2172 89
imp 2173 89
imp 2159 2174
imp 2175 89
* 17 261
= 59 2177
imp 2178 89
all 2179
imp 2180 89
* 17 142
= 59 2182
imp 2183 89
all 2184
imp 2185 89
* 17 127
= 59 2187
imp 2188 89
all 2189
imp 2190 89
imp 2186 2191
imp 2181 2192
imp 2176 2193
all 2194
all 2195
all 2196
all 2197
all 2198
imp 119 927
all 2200
all 2201
imp 480 980
imp 592 2203
all 2204
= 55 17
imp 2206 89
all 2207
imp 2208 89
imp 480 1645
imp 592 2210
all 2211
imp 2212 89
imp 97 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
imp 2205 2218
all 2219
all 2220
imp 592 980
imp 480 2222
all 2223
= 59 529
imp 2225 89
all 2226
imp 2227 89
imp 2228 592
imp 592 2228
imp 2230 89
imp 2229 2231
imp 2232 89
imp 2224 2233
all 2234
all 2235
all 2236
imp 658 980
imp 480 2238
all 2239
imp 2228 480
imp 480 2228
imp 2242 89
imp 2241 2243
imp 2244 89
imp 2240 2245
all 2246
all 2247
all 2248
imp 454 89
imp 458 89
imp 1482 2251
imp 2250 2252
imp 1714 2253
all 2254
all 2255
all 2256
= 378 680
imp 2258 89
all 2259
imp 2260 89
= 59 777
imp 2262 89
all 2263
imp 2264 89
= 1 680
imp 1686 2266
imp 2265 2267
all 2268
imp 2269 89
imp 2261 2270
imp 2271 89
= 261 0
imp 2273 89
+ 680 1
= 2275 51
imp 2276 89
all 2277
imp 2278 89
imp 2279 1350
imp 2273 1350
v n12
* 5 2282
s 2283
+ 2284 1
= 2285 403
imp 2286 89
all 2287
imp 2288 89
+ 408 2283
= 142 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
imp 328 2297
imp 1292 2298
all 2299
all 2300
imp 2301 1312
imp 2302 89
imp 2303 89
imp 393 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 1379 673
imp 2313 89
imp 2312 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
* 680 1
= 2320 17
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2274 2325
imp 2261 2326
imp 2327 89
imp 2319 2328
imp 2329 89
imp 2330 89
imp 2281 2331
imp 2332 89
imp 2333 89
imp 2280 2334
imp 2335 89
imp 2279 1233
imp 1180 2298
all 2338
all 2339
imp 2340 1367
imp 2341 89
imp 2342 89
imp 393 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 1588
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
= 2320 5
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 1553 2361
imp 2261 2362
imp 2363 89
imp 2356 2364
imp 2365 89
imp 2366 89
imp 1716 2367
imp 2368 89
imp 2369 89
imp 2337 2370
imp 2371 89
+ 127 17
= 2373 0
imp 2279 2374
* 261 142
= 2376 0
imp 2377 2374
+ 810 777
= 184 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 2298
all 2384
all 2385
+ 680 673
s 2387
* 2388 5
s 2389
= 752 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 127
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
imp 2403 89
imp 2386 2404
imp 2405 89
imp 2406 89
imp 393 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
* 1 69
* 673 261
= 2416 2417
imp 2418 89
imp 2415 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2377 89
= 2320 69
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2425 2430
imp 2261 2431
imp 2432 89
imp 2424 2433
imp 2434 89
imp 2435 89
imp 2378 2436
imp 2437 89
imp 2438 89
imp 2375 2439
imp 2440 89
imp 2372 2441
imp 2336 2442
imp 1553 2443
imp 2274 2444
imp 2272 2445
all 2446
all 2447
all 2448
all 2449
all 2450
all 2451
all 2452
imp 1415 89
imp 2377 1350
= 64 2417
imp 2456 89
imp 2312 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2425 2361
imp 2261 2463
imp 2464 89
imp 2462 2465
imp 2466 89
imp 2467 89
imp 2455 2468
imp 2469 89
imp 2470 89
imp 2280 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2273 1233
= 64 673
imp 2478 89
imp 2351 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2274 2361
imp 2261 2485
imp 2486 89
imp 2484 2487
imp 2488 89
imp 2489 89
imp 2477 2490
imp 2491 89
imp 2492 89
imp 2337 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2279 1415
imp 1011 2298
all 2500
all 2501
imp 2502 1046
imp 2503 89
imp 2504 89
imp 393 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 1588
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 2364
imp 2519 89
imp 2520 89
imp 1572 2521
imp 2522 89
imp 2523 89
imp 2499 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
= 17 8
imp 2529 2530
imp 2498 2531
imp 2476 2532
all 2533
all 2534
all 2535
imp 207 2536
imp 2454 2537
imp 1714 2538
all 2539
all 2540
all 2541
= 59 680
imp 2543 89
all 2544
imp 2545 89
= 1 673
imp 1686 2547
imp 2546 2548
all 2549
imp 2550 89
imp 1552 2551
imp 2552 89
imp 2553 2476
imp 2553 89
imp 2555 1233
imp 2556 89
imp 2554 2557
imp 2558 89
imp 2553 2498
imp 2555 1415
imp 2561 89
imp 2560 2562
imp 2563 89
imp 2553 2529
imp 2555 206
imp 2566 89
imp 2565 2567
imp 2568 89
imp 2569 2530
imp 2564 2570
imp 2559 2571
all 2572
all 2573
all 2574
imp 207 2575
imp 2454 2576
all 2577
all 2578
all 2579
= 378 5
imp 2581 89
all 2582
imp 2583 89
= 1 5
imp 1686 2585
imp 480 2586
all 2587
imp 2588 89
imp 2584 2589
imp 2590 89
imp 2591 89
imp 1804 206
all 2593
imp 2592 2594
all 2595
all 2596
imp 480 89
imp 2598 2594
all 2599
all 2600
imp 1645 89
imp 2591 2602
all 2603
imp 875 1433
all 2605
all 2606
imp 1619 2607
imp 1693 2608
all 2609
all 2610
imp 927 119
imp 2200 89
imp 2612 2613
imp 2614 89
imp 2591 2615
imp 1693 2616
all 2617
all 2618
= 1 142
imp 1686 2620
imp 548 2621
all 2622
imp 2623 89
imp 1427 2624
imp 2625 89
= 127 142
imp 2627 89
= 1 261
imp 1686 2629
imp 2167 2630
all 2631
imp 2632 89
imp 1248 2633
imp 2634 89
= 673 0
imp 2636 1350
= 64 680
imp 2638 89
imp 1541 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2636 89
imp 2645 1598
imp 1552 2646
imp 2647 89
imp 2644 2648
imp 2649 89
imp 2650 89
imp 2637 2651
imp 2652 89
imp 2653 89
imp 1508 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2635 2659
imp 2635 89
imp 2661 1233
imp 2662 89
imp 2660 2663
imp 2664 89
imp 1213 1082
imp 2666 89
imp 2667 89
imp 393 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 1348 1415
imp 1279 1418
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 1234 1288
imp 1248 2683
imp 2684 89
imp 2682 2685
imp 2686 89
imp 2687 89
imp 1417 2688
imp 2689 89
imp 2690 89
imp 2677 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2626 2696
imp 2626 89
imp 2698 206
imp 2699 89
imp 2697 2700
imp 2701 89
imp 2702 206
imp 2676 2703
imp 2665 2704
imp 2628 2705
imp 2626 2706
all 2707
all 2708
all 2709
all 2710
all 2711
all 2712
imp 206 1415
= 52 5
imp 2715 89
imp 1057 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
= 450 51
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 207 2726
imp 1480 2727
imp 2728 89
imp 2721 2729
imp 2730 89
imp 2731 89
imp 2714 2732
imp 2733 89
imp 2734 89
imp 1467 2735
imp 2736 89
imp 875 2737
imp 1480 2738
all 2739
all 2740
all 2741
imp 2696 1687
imp 1093 2743
all 2744
all 2745
imp 1685 2746
all 2747
all 2748
imp 1804 1801
imp 1693 2750
all 2751
all 2752
all 2753
imp 2702 1687
imp 1093 2755
all 2756
all 2757
imp 1693 2758
all 2759
all 2760
imp 1348 1350
imp 1323 2479
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2274 1288
imp 1248 2768
imp 2769 89
imp 2767 2770
imp 2771 89
imp 2772 89
imp 2281 2773
imp 2774 89
imp 2775 89
imp 2762 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2626 2781
imp 2698 1233
imp 2783 89
imp 2782 2784
imp 2785 89
imp 2786 2756
imp 2626 2787
all 2788
all 2789
all 2790
all 2791
all 2792
imp 1378 1782
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 1387 1288
imp 1248 2799
imp 2800 89
imp 2798 2801
imp 2802 89
imp 2803 89
imp 1351 2804
imp 2805 89
imp 2806 89
imp 1349 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 1279 1782
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 2801
imp 2818 89
imp 2819 89
imp 1780 2820
imp 2821 89
imp 2822 89
imp 2677 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 119
imp 2812 2829
all 2830
all 2831
all 2832
all 2833
imp 1224 1588
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 1735
imp 2840 89
imp 2841 89
imp 1572 2842
imp 2843 89
imp 2844 89
imp 1416 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 1714 2850
imp 1748 206
imp 2852 89
imp 2851 2853
imp 2854 89
imp 2855 119
imp 1752 2856
all 2857
all 2858
all 2859
all 2860
= 810 0
imp 2862 1233
= 64 1249
imp 2864 89
imp 1378 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2862 89
imp 2871 1288
imp 1248 2872
imp 2873 89
imp 2870 2874
imp 2875 89
imp 2876 89
imp 2863 2877
imp 2878 89
imp 2879 89
imp 1349 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2626 2885
imp 2698 1415
imp 2887 89
imp 2886 2888
imp 2889 89
imp 770 1027
all 2891
all 2892
imp 2893 864
imp 2894 89
imp 2895 89
imp 393 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
s 163
+ 2905 1
* 887 261
s 2907
= 2906 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 163
= 673 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2921 89
imp 2904 2922
imp 2923 89
imp 2924 89
imp 2890 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 328 2933
imp 770 2934
all 2935
all 2936
imp 2937 89
imp 766 2938
imp 2939 89
imp 2940 89
imp 393 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2636 1233
imp 1727 2639
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2645 1433
imp 1427 2956
imp 2957 89
imp 2955 2958
imp 2959 89
imp 2960 89
imp 2950 2961
imp 2962 89
imp 2963 89
imp 1715 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 1714 2969
imp 2970 1750
imp 2971 89
imp 2058 2585
= 1344 127
imp 2974 89
all 2975
imp 2976 89
imp 2977 206
imp 2978 89
imp 2973 2979
imp 2980 89
imp 2855 2981
imp 2972 2982
imp 1714 2983
all 2984
all 2985
all 2986
imp 2987 89
imp 207 2988
imp 2989 89
imp 2949 2990
all 2991
all 2992
all 2993
imp 2585 89
imp 2995 89
imp 1686 2996
imp 2997 89
imp 2998 89
imp 480 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2592 3004
imp 2584 3005
all 3006
imp 207 2454
imp 927 3008
all 3009
all 3010
imp 255 89
imp 2584 3012
imp 3013 89
imp 3014 89
imp 480 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 2592 3020
imp 2584 3021
all 3022
* 0 0
+ 3024 1
= 3025 0
imp 3026 89
all 3027
imp 3028 89
* 51 51
= 246 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
imp 201 89
imp 3038 219
all 3039
all 3040
s 520
+ 3042 1
* 6 6
= 3043 3044
imp 3045 89
all 3046
imp 3047 89
all 3048
+ 520 1
= 3050 520
imp 3051 89
all 3052
imp 3053 89
imp 3048 89
imp 3054 3055
imp 3056 89
all 3057
= 3050 17
imp 3059 89
all 3060
imp 3061 89
= 184 3044
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3062 3067
imp 3068 89
= 3050 282
imp 3070 89
all 3071
imp 3072 89
s 282
+ 3074 1
= 3075 3044
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3069 3085
all 3086
all 3087
imp 3069 89
all 3089
imp 3090 89
all 3091
= 5 51
imp 3093 89
imp 202 2592
imp 3094 3095
imp 927 3096
all 3097
all 3098
imp 201 2592
imp 1685 3100
imp 927 3101
all 3102
all 3103
= 7 520
imp 3105 89
all 3106
imp 3107 89
imp 2584 3108
all 3109
imp 3069 255
imp 1685 3111
all 3112
all 3113
all 3111
imp 2584 3115
all 3116
* 17 17
+ 3118 1
= 3119 127
imp 3120 89
all 3121
imp 3122 89
= 3050 127
imp 3124 89
all 3125
imp 3126 89
= 752 3044
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3127 3132
imp 3133 89
imp 3134 123
imp 3123 3135
all 3136
all 3137
all 3138
all 3135
imp 3140 2598
imp 2584 3141
all 3142
imp 3143 89
imp 2584 3144
imp 3145 89
imp 2591 3146
imp 3146 2591
imp 3148 89
imp 3147 3149
imp 3150 89
all 3151
imp 592 89
imp 219 3153
imp 2584 3154
all 3155
imp 3156 1693
imp 3066 3157
imp 1685 3158
all 3159
all 3160
= 378 377
imp 3162 89
all 3163
imp 3164 89
= 59 377
imp 3166 89
all 3167
imp 3168 89
= 1 377
imp 1686 3170
imp 3169 3171
all 3172
imp 3173 89
imp 3165 3174
imp 3175 89
imp 2591 2598
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 1686 3181
all 3182
imp 1804 441
all 3184
imp 3185 480
all 3186
all 3187
imp 1057 480
all 3189
imp 2696 136
all 3191
imp 3190 3192
imp 3192 3190
imp 3194 89
imp 3193 3195
imp 3196 89
imp 207 3197
imp 1480 3198
all 3199
all 3200
all 3201
imp 2702 136
all 3203
imp 3190 3204
imp 3204 3190
imp 3206 89
imp 3205 3207
imp 3208 89
imp 207 3209
imp 1714 3210
all 3211
all 3212
all 3213
= 184 51
imp 3215 89
all 3216
imp 3217 89
imp 3218 417
all 3219
all 3220
* 377 5
s 3222
= 752 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 127
= 17 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3236 89
imp 3221 3237
imp 3238 89
imp 3239 89
imp 393 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
all 3248
imp 1714 1622
imp 3250 2853
imp 3251 89
imp 3252 441
all 3253
imp 927 3254
imp 3254 927
imp 3256 89
imp 3255 3257
imp 3258 89
imp 207 3259
imp 1693 3260
all 3261
all 3262
imp 480 3185
imp 2454 3264
imp 2591 3265
all 3266
all 3267
imp 1727 2479
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 2274 1433
imp 1427 3274
imp 3275 89
imp 3273 3276
imp 3277 89
imp 3278 89
imp 2477 3279
imp 3280 89
imp 3281 89
imp 1715 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 1714 3287
imp 3288 1750
imp 3289 89
imp 3290 2856
imp 1714 3291
all 3292
all 3293
all 3294
imp 3295 119
imp 207 3296
imp 2454 3297
all 3298
all 3299
imp 2273 1415
imp 1057 2479
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 2274 1482
imp 1480 3307
imp 3308 89
imp 3306 3309
imp 3310 89
imp 3311 89
imp 3301 3312
imp 3313 89
imp 3314 89
imp 1467 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 1693 3320
imp 3321 1697
imp 3322 89
imp 3323 206
imp 1329 3324
imp 1693 3325
all 3326
all 3327
imp 2949 1687
imp 3328 3329
imp 1234 3330
all 3331
all 3332
all 3333
* 183 5
s 3335
+ 3336 1
= 3337 403
imp 3338 89
all 3339
imp 3340 89
+ 408 3335
= 142 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 328 3349
imp 397 3350
all 3351
all 3352
imp 3353 421
imp 3354 89
imp 3355 89
imp 393 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 770 3350
all 3365
all 3366
imp 3367 864
imp 3368 89
imp 3369 89
imp 393 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 880 3350
all 3379
all 3380
* 259 127
s 3382
+ 3383 1
= 3384 889
imp 3385 89
all 3386
imp 3387 89
+ 894 3382
= 17 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 3396 89
imp 3381 3397
imp 3398 89
imp 3399 89
imp 393 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3378 3408
all 3409
all 3410
imp 3378 89
all 3412
imp 3413 89
all 3414
imp 3353 968
imp 3416 89
imp 3417 89
imp 393 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 980
all 3427
imp 3381 996
imp 3429 89
imp 3430 89
imp 393 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 1011 3350
all 3440
all 3441
imp 3442 1046
imp 3443 89
imp 3444 89
imp 393 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
* 183 1
= 5 3454
imp 3455 89
imp 3453 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3439 3461
all 3462
all 3463
imp 3378 441
all 3465
all 3466
imp 3442 1082
imp 3468 89
imp 3469 89
imp 393 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3453 119
imp 3478 3479
all 3480
all 3481
all 3482
+ 1296 1
= 3484 673
imp 3485 89
all 3486
imp 3487 89
imp 3488 1509
= 1503 680
imp 3490 89
all 3491
imp 3492 89
+ 810 127
= 3494 1249
v n15
= 184 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 3350
all 3501
all 3502
+ 262 1
v n13
s 3505
* 3506 5
s 3507
= 3504 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 261
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 89
imp 3503 3522
imp 3523 89
imp 3524 89
imp 393 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
v n14
= 184 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 3350
all 3539
all 3540
s 2282
* 3542 5
s 3543
= 260 3544
imp 3545 89
all 3546
imp 3547 89
* 1 3544
+ 3549 142
= 17 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3548 3555
imp 3556 89
imp 3557 89
imp 3541 3558
imp 3559 89
imp 3560 89
imp 393 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 1180 3350
all 3570
all 3571
imp 3572 1367
imp 3573 89
imp 3574 89
imp 393 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
* 59 777
= 3584 17
imp 3585 89
imp 3583 3586
imp 3587 89
imp 3588 89
imp 3569 3589
imp 3590 89
imp 3591 89
imp 3533 3592
imp 3593 89
imp 3594 89
imp 3495 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3493 3609
imp 3610 89
imp 3489 3611
imp 3612 89
+ 261 127
= 3614 673
= 184 1511
imp 3616 89
all 3617
imp 3618 89
imp 3619 3350
all 3620
all 3621
s 810
* 3623 5
s 3624
= 3504 3625
imp 3626 89
all 3627
imp 3628 89
* 1 3625
+ 3630 261
= 17 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3629 3636
imp 3637 89
imp 3638 89
imp 3622 3639
imp 3640 89
imp 3641 89
imp 393 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
= 184 1249
imp 3651 89
all 3652
imp 3653 89
imp 3654 3350
all 3655
all 3656
s 777
* 3658 5
s 3659
= 260 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 142
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
imp 3673 89
imp 3657 3674
imp 3675 89
imp 3676 89
imp 393 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
* 59 142
= 3686 17
imp 3583 3687
imp 3685 3688
imp 3650 3689
imp 3615 3690
imp 3613 3691
all 3692
all 3693
all 3694
all 3695
all 3696
all 3697
all 3698
= 752 17
imp 3700 89
all 3701
imp 3702 89
imp 3703 206
imp 3687 89
imp 3583 3705
imp 3706 89
imp 3707 89
imp 3685 3708
imp 3709 89
imp 3710 89
imp 3650 3711
imp 3712 89
imp 3713 89
imp 3615 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 555 3728
imp 3729 89
imp 3704 3730
imp 3731 89
imp 3732 441
imp 555 3733
all 3734
all 3735
all 3736
imp 931 132
imp 3378 3738
all 3739
all 3740
imp 2591 3741
all 3742
imp 3378 927
imp 437 3744
all 3745
all 3746
imp 1134 3350
all 3748
all 3749
= 752 1144
imp 3751 89
all 3752
imp 3753 89
+ 1149 127
= 17 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
imp 3762 89
imp 3750 3763
imp 3764 89
imp 3765 89
imp 393 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 931
all 3775
all 3776
imp 3378 3777
all 3778
all 3779
imp 3572 1199
imp 3781 89
imp 3782 89
imp 393 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3453 927
imp 3791 3792
all 3793
all 3794
imp 123 3795
all 3796
all 3797
imp 3378 931
all 3799
imp 123 3800
imp 437 3801
all 3802
all 3803
all 3792
imp 3805 219
imp 219 3805
imp 3807 89
imp 3806 3808
imp 3809 89
imp 2591 3810
all 3811
all 3812
imp 1493 89
all 3814
imp 3815 89
imp 3816 206
all 3817
all 3818
imp 1693 3816
imp 3820 1697
imp 3821 89
imp 3822 206
all 3823
all 3824
imp 3732 206
imp 3703 3826
all 3827
all 3828
all 3829
imp 1761 1415
= 128 142
imp 3832 89
all 3833
imp 3834 89
+ 673 127
= 3836 680
= 184 2282
imp 3838 89
all 3839
imp 3840 89
imp 3841 3350
all 3842
all 3843
s 1249
* 3845 5
s 3846
= 3504 3847
imp 3848 89
all 3849
imp 3850 89
* 1 3847
+ 3852 261
= 17 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3851 3858
imp 3859 89
imp 3860 89
imp 3844 3861
imp 3862 89
imp 3863 89
imp 393 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
= 260 3625
imp 3873 89
all 3874
imp 3875 89
+ 3630 142
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 89
imp 3622 3885
imp 3886 89
imp 3887 89
imp 393 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
* 59 261
= 3897 17
imp 3898 89
imp 3583 3899
imp 3900 89
imp 3901 89
imp 3896 3902
imp 3903 89
imp 3904 89
imp 3872 3905
imp 3906 89
imp 3907 89
imp 3837 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3835 3922
imp 3923 89
imp 3831 3924
imp 3925 89
imp 1586 1418
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 1234 1598
imp 1552 3932
imp 3933 89
imp 3931 3934
imp 3935 89
imp 3936 89
imp 1417 3937
imp 3938 89
imp 3939 89
imp 1571 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 2635 3945
imp 2661 206
imp 3947 89
imp 3946 3948
imp 3949 89
imp 3950 206
imp 3926 3951
all 3952
all 3953
imp 827 3954
all 3955
all 3956
all 3957
s 876
* 3959 5
s 3960
= 752 3961
imp 3962 89
all 3963
imp 3964 89
* 1 3961
+ 3966 127
= 17 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3965 3972
imp 3973 89
= 184 3658
imp 3975 89
all 3976
imp 3977 89
= 777 0
imp 3979 1233
= 64 810
imp 3981 89
imp 1378 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3979 89
imp 3988 1288
imp 1248 3989
imp 3990 89
imp 3987 3991
imp 3992 89
imp 3993 89
imp 3980 3994
imp 3995 89
imp 3996 89
imp 1349 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 2626 4002
imp 4003 2888
imp 4004 89
imp 4005 2925
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 328 4013
imp 3978 4014
all 4015
all 4016
imp 4017 89
imp 3974 4018
imp 4019 89
imp 4020 89
imp 393 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 2585
imp 3926 4030
imp 3835 4031
all 4032
all 4033
all 4034
all 4035
imp 201 2594
all 4037
all 4038
imp 3703 3329
imp 1234 4040
all 4041
all 4042
all 4043
hyp
mp 4036 4045 4045
mp 4044 4046 4045
intro 4047
intro 4048
= 1344 17
imp 4050 89
all 4051
imp 4052 89
imp 2636 1415
imp 1057 2639
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 2645 1482
imp 1480 4060
imp 4061 89
imp 4059 4062
imp 4063 89
imp 4064 89
imp 4054 4065
imp 4066 89
imp 4067 89
imp 1467 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 1693 4073
imp 4074 1697
imp 4075 89
imp 4076 206
imp 4053 4077
imp 1693 4078
all 4079
all 4080
= 1249 0
imp 4082 1233
= 64 1511
imp 4084 89
imp 1378 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4082 89
imp 4091 1288
imp 1248 4092
imp 4093 89
imp 4090 4094
imp 4095 89
imp 4096 89
imp 4083 4097
imp 4098 89
imp 4099 89
imp 1349 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 2626 4105
imp 4106 2888
imp 4107 89
imp 4108 2925
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 328 4116
imp 1011 4117
all 4118
all 4119
imp 4120 89
imp 1045 4121
imp 4122 89
imp 4123 89
imp 393 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 1708
imp 4081 4133
imp 1387 4134
= 680 0
imp 4136 1415
= 64 777
imp 4138 89
imp 1057 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4136 89
imp 4145 1482
imp 1480 4146
imp 4147 89
imp 4144 4148
imp 4149 89
imp 4150 89
imp 4137 4151
imp 4152 89
imp 4153 89
imp 1467 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 1693 4159
imp 4160 1697
imp 4161 89
imp 4162 206
imp 1329 4163
imp 1693 4164
all 4165
all 4166
= 1511 0
imp 4168 1233
= 64 2282
imp 4170 89
imp 1378 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4168 89
imp 4177 1288
imp 1248 4178
imp 4179 89
imp 4176 4180
imp 4181 89
imp 4182 89
imp 4169 4183
imp 4184 89
imp 4185 89
imp 1349 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 2626 4191
imp 4192 2888
imp 4193 89
imp 4194 2925
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 328 4202
imp 770 4203
all 4204
all 4205
imp 4206 89
imp 766 4207
imp 4208 89
imp 4209 89
imp 393 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 2620
imp 4167 4219
imp 1553 4220
all 4221
spec 3333 17 4045
spec 4222 5 4223
spec 4135 1 4224
mp 1234 4225 4045
imp 1224 2639
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 2958
imp 4232 89
imp 4233 89
imp 4054 4234
imp 4235 89
imp 4236 89
imp 1416 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 1714 4242
imp 4243 2853
imp 4244 89
imp 4245 206
= 3504 17
imp 4247 89
all 4248
imp 4249 89
+ 876 1
= 4251 5
imp 4252 89
all 4253
imp 4254 89
all 4163
imp 4255 4256
spec 4038 142 4045
spec 4257 5 4258
= 3504 142
imp 4260 89
all 4261
imp 4262 89
= 4251 261
imp 4264 89
all 4265
imp 4266 89
= 1344 5
imp 4268 89
all 4269
imp 4270 89
imp 4271 4255
imp 4267 4272
= 3484 17
imp 4274 89
all 4275
imp 4276 89
= 3484 5
imp 4278 89
all 4279
imp 4280 89
imp 123 4281
imp 4277 4282
all 4283
spec 140 259 4045
spec 4284 127 4285
spec 4273 5 4286
mp 4263 4287 4045
mp 1329 4288 4045
mp 4250 4259 4289
spec 4246 1 4290
mp 3323 4291 4045
intro 4292
intro 4293
intro 4294
gen 4295
gen 4296
mp 3328 4226 4297
mp 2949 4298 4045
intro 4299
intro 4300
intro 4301
gen 4302
gen 4303
gen 4304
mp 4044 4049 4305
intro 4306
imp 2855 206
= 70 127
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 658 89
all 3324
imp 4314 4315
spec 2600 17 4045
spec 4316 5 4317
= 752 127
imp 4319 89
all 4320
imp 4321 89
spec 196 17 4045
= 260 5
imp 4324 89
all 4325
imp 4326 89
imp 136 4327
imp 1761 4328
= 3504 5
imp 4330 89
all 4331
imp 4332 89
imp 123 4333
imp 4250 4334
all 4335
spec 140 183 4045
spec 4336 5 4337
spec 4329 17 4338
mp 3703 4339 4045
imp 207 136
imp 931 4341
spec 1630 5 4045
spec 4342 17 4343
mp 4312 4344 4045
mp 1234 4345 4045
mp 555 4340 4346
mp 4322 4323 4347
intro 4348
mp 4313 4318 4349
spec 4308 1 4350
mp 1804 4351 4045
mp 206 4045 4352
intro 4353
imp 1224 1471
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 1481 1433
imp 1427 4360
imp 4361 89
imp 4359 4362
imp 4363 89
imp 4364 89
imp 1469 4365
imp 4366 89
imp 4367 89
imp 1416 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 1714 4373
imp 4374 2853
imp 4375 89
imp 4376 206
spec 3824 5 4045
spec 4377 1 4378
imp 1415 1233
= 64 17
imp 4381 89
imp 1727 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 2454 1433
imp 1427 4388
imp 4389 89
imp 4387 4390
imp 4391 89
imp 4392 89
imp 4380 4393
imp 4394 89
imp 4395 89
imp 1715 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 1714 4401
imp 4402 1750
imp 4403 89
subst 4404 17 0 4045 4045
mp 3822 4379 4405
mp 206 4045 4406
intro 4407
mp 1234 4354 4408
intro 4409
dne 4410
intro 4411
gen 4412
intro 4413
gen 4414
gen 4415
mp 4039 4307 4416
intro 4417
= 4251 17
imp 4419 89
all 4420
imp 4421 89
imp 1057 1588
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 1553 1482
imp 1480 4428
imp 4429 89
imp 4427 4430
imp 4431 89
imp 4432 89
imp 1572 4433
imp 4434 89
imp 4435 89
imp 1467 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 1693 4441
imp 4442 1697
imp 4443 89
imp 4444 206
imp 4422 4445
imp 1693 4446
all 4447
all 4448
imp 4277 3324
imp 1693 4450
all 4451
all 4452
s 1296
* 4454 5
s 4455
= 752 4456
imp 4457 89
all 4458
imp 4459 89
* 1 4456
+ 4461 127
= 17 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4460 4467
imp 4468 89
= 184 3623
imp 4470 89
all 4471
imp 4472 89
imp 4473 2934
all 4474
all 4475
imp 4476 89
imp 4469 4477
imp 4478 89
imp 4479 89
imp 393 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 1687
imp 4453 4489
imp 1234 4490
imp 1329 4077
imp 1693 4492
all 4493
all 4494
imp 770 4117
all 4496
all 4497
imp 4498 89
imp 766 4499
imp 4500 89
imp 4501 89
imp 393 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 1708
imp 4495 4511
imp 1387 4512
all 4513
spec 3333 5 4045
spec 4514 282 4515
spec 4491 1 4516
= 0 5
= 0 1
imp 4519 89
imp 441 4520
spec 204 0 4045
spec 4521 5 4522
= 143 261
imp 4524 89
all 4525
imp 4526 89
imp 4263 206
+ 680 127
= 4529 777
= 184 3505
imp 4531 89
all 4532
imp 4533 89
imp 4534 3350
all 4535
all 4536
s 1511
* 4538 5
s 4539
= 3504 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 261
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
imp 4553 89
imp 4537 4554
imp 4555 89
imp 4556 89
imp 393 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
= 260 3847
imp 4566 89
all 4567
imp 4568 89
+ 3852 142
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 89
imp 3844 4578
imp 4579 89
imp 4580 89
imp 393 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 3708
imp 4590 89
imp 4591 89
imp 4565 4592
imp 4593 89
imp 4594 89
imp 4530 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4527 4609
imp 4610 89
imp 4528 4611
imp 4612 89
imp 4613 441
imp 4527 4614
= 25 673
imp 4616 89
all 4617
imp 4618 89
imp 4422 206
= 3614 810
= 3504 3544
imp 4622 89
all 4623
imp 4624 89
+ 3549 261
= 17 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4625 4631
imp 4632 89
imp 4633 89
imp 3541 4634
imp 4635 89
imp 4636 89
imp 393 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 3711
imp 4646 89
imp 4647 89
imp 4621 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4619 4662
imp 4663 89
imp 4620 4664
imp 4665 89
imp 4666 441
imp 4619 4667
all 4668
spec 3736 127 4045
spec 4669 17 4670
spec 4615 5 4671
mp 3835 4672 4045
mp 3926 4673 4045
mp 437 4523 4674
refl 5
law 4676
subst 1687 5 0 4045 4677
mp 4518 4675 4678
intro 4679
mp 2454 4517 4680
imp 4267 1350
= 1344 673
imp 4683 89
all 4684
imp 4685 89
+ 777 127
= 4687 810
= 260 4540
imp 4689 89
all 4690
imp 4691 89
+ 4545 142
= 17 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4692 4698
imp 4699 89
imp 4700 89
imp 4537 4701
imp 4702 89
imp 4703 89
imp 393 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
* 59 680
= 4713 17
imp 4714 89
imp 3583 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 89
imp 4645 4721
imp 4722 89
imp 4723 89
imp 4688 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4686 4738
imp 4739 89
imp 4682 4740
imp 4741 89
imp 1224 2479
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 3276
imp 4748 89
imp 4749 89
imp 3301 4750
imp 4751 89
imp 4752 89
imp 1416 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 1714 4758
imp 4759 2853
imp 4760 89
imp 4761 206
imp 3613 4762
+ 3658 1
= 4764 680
imp 4765 89
all 4766
imp 4767 89
imp 4768 1415
= 2275 777
imp 4770 89
all 4771
imp 4772 89
+ 1249 127
= 4774 1511
v n16
= 184 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 3350
all 4781
all 4782
s 3534
* 4784 5
s 4785
= 3504 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 261
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4799 89
imp 4783 4800
imp 4801 89
imp 4802 89
imp 393 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
= 260 3508
imp 4812 89
all 4813
imp 4814 89
+ 3513 142
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 89
imp 3503 4824
imp 4825 89
imp 4826 89
imp 393 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 3902
imp 4836 89
imp 4837 89
imp 4811 4838
imp 4839 89
imp 4840 89
imp 4775 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4773 4855
imp 4856 89
imp 4769 4857
imp 4858 89
imp 4859 2703
all 4860
= 3484 127
imp 4862 89
all 4863
imp 4864 89
+ 3623 1
= 4866 127
imp 4867 89
all 4868
imp 4869 89
imp 4870 1415
= 128 810
imp 4872 89
all 4873
imp 4874 89
= 3836 2282
v n17
= 184 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 3350
all 4882
all 4883
s 3496
* 4885 5
s 4886
= 3504 4887
imp 4888 89
all 4889
imp 4890 89
* 1 4887
+ 4892 261
= 17 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
imp 4900 89
imp 4884 4901
imp 4902 89
imp 4903 89
imp 393 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 3905
imp 4913 89
imp 4914 89
imp 4876 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4875 4929
imp 4930 89
imp 4871 4931
imp 4932 89
imp 4933 3951
all 4934
all 4935
imp 4865 4936
imp 2513 1418
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 1234 2361
imp 2261 4943
imp 4944 89
imp 4942 4945
imp 4946 89
imp 4947 89
imp 1417 4948
imp 4949 89
imp 4950 89
imp 2499 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 2553 4956
imp 4957 2567
imp 4958 89
imp 4959 206
imp 3926 4960
all 4961
all 4962
imp 2116 4963
all 4964
spec 3957 5 4045
spec 4965 261 4966
spec 4937 142 4967
mp 4422 4968 4045
spec 4861 127 4969
spec 4763 1 4970
mp 4742 4971 4045
mp 4444 4972 4045
intro 4973
intro 4974
intro 4975
gen 4976
gen 4977
mp 4449 4681 4978
mp 4029 4979 4045
intro 4980
intro 4981
intro 4982
gen 4983
gen 4984
gen 4985
gen 4986
mp 4036 4418 4987
intro 4988
mp 3947 4045 4045
intro 4990
intro 4991
mp 3949 4045 4992
intro 4993
dne 4994
mp 2661 4995 4045
mp 206 4045 4996
intro 4997
imp 1761 89
imp 4333 89
= 8 261
imp 5001 89
all 5002
imp 5003 89
imp 5000 5004
spec 3040 127 4045
spec 5005 17 5006
mp 4999 5007 4045
= 752 3660
imp 5009 89
all 5010
imp 5011 89
+ 3665 127
= 17 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 5020 89
imp 3657 5021
imp 5022 89
imp 5023 89
imp 393 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
spec 3414 142 4045
imp 3583 89
all 5036
spec 3414 17 4045
= 378 810
imp 5039 89
all 5040
imp 5041 89
= 59 1249
imp 5043 89
all 5044
imp 5045 89
= 1 810
imp 1686 5047
imp 5046 5048
all 5049
imp 5050 89
imp 5042 5051
imp 5052 89
+ 1249 1
= 5054 51
imp 5055 89
all 5056
imp 5057 89
imp 5058 2273
imp 2636 2273
* 5 3496
s 5061
+ 5062 1
= 5063 403
imp 5064 89
all 5065
imp 5066 89
+ 408 5061
= 142 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5067 5073
imp 5074 89
imp 328 5075
imp 3619 5076
all 5077
all 5078
= 752 3625
imp 5080 89
all 5081
imp 5082 89
+ 3630 127
= 17 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5083 5089
imp 5090 89
imp 5091 89
imp 5079 5092
imp 5093 89
imp 5094 89
imp 393 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 2639
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
= 378 1249
imp 5109 89
all 5110
imp 5111 89
* 1249 1
= 5113 5
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 2645 5118
imp 5112 5119
imp 5120 89
imp 5108 5121
imp 5122 89
imp 5123 89
imp 5060 5124
imp 5125 89
imp 5126 89
imp 5059 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5053 5132
imp 5053 89
imp 5134 1509
imp 5135 89
imp 5133 5136
imp 5137 89
= 59 1511
imp 5139 89
all 5140
imp 5141 89
= 1 1249
imp 1686 5143
imp 5142 5144
all 5145
imp 5146 89
imp 5112 5147
imp 5148 89
+ 1511 1
= 5150 51
imp 5151 89
all 5152
imp 5153 89
imp 5154 1415
* 5 4776
s 5156
+ 5157 1
= 5158 403
imp 5159 89
all 5160
imp 5161 89
+ 408 5156
= 142 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5162 5168
imp 5169 89
imp 328 5170
imp 1011 5171
all 5172
all 5173
imp 5174 1046
imp 5175 89
imp 5176 89
imp 393 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 4139
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
= 378 1511
imp 5191 89
all 5192
imp 5193 89
* 1511 1
= 5195 5
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 4145 5200
imp 5194 5201
imp 5202 89
imp 5190 5203
imp 5204 89
imp 5205 89
imp 4137 5206
imp 5207 89
imp 5208 89
imp 5155 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5149 5214
imp 5149 89
imp 5216 206
imp 5217 89
imp 5215 5218
imp 5219 89
imp 5220 206
* 810 1
= 5222 673
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 2546 89
imp 3979 1415
imp 1057 3982
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 3988 1482
imp 1480 5235
imp 5236 89
imp 5234 5237
imp 5238 89
imp 5239 89
imp 5229 5240
imp 5241 89
imp 5242 89
imp 1467 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 1693 5248
imp 5249 1697
imp 5250 89
imp 5251 206
all 5252
imp 5228 5253
spec 2600 261 4045
spec 5254 777 5255
= 5222 127
imp 5257 89
all 5258
imp 5259 89
= 4764 777
imp 5261 89
all 5262
imp 5263 89
spec 196 680 4045
+ 810 1
= 5266 777
imp 5267 89
all 5268
imp 5269 89
= 4764 810
imp 5271 89
all 5272
imp 5273 89
= 4866 1249
imp 5275 89
all 5276
imp 5277 89
= 5054 5
imp 5279 89
all 5280
imp 5281 89
= 4866 5
imp 5283 89
all 5284
imp 5285 89
imp 5282 5286
imp 5278 5287
+ 3845 1
= 5289 17
imp 5290 89
all 5291
imp 5292 89
= 5289 5
imp 5294 89
all 5295
imp 5296 89
imp 123 5297
imp 5293 5298
all 5299
spec 140 1296 4045
spec 5300 777 5301
spec 5288 680 5302
mp 5274 5303 4045
= 752 4540
imp 5305 89
all 5306
imp 5307 89
+ 4545 127
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 89
imp 4537 5317
imp 5318 89
imp 5319 89
imp 393 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 5117
all 5329
imp 5330 5270
imp 5270 5330
imp 5332 89
imp 5331 5333
= 752 3544
imp 5335 89
all 5336
imp 5337 89
+ 3549 127
= 17 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5338 5344
imp 5345 89
imp 5346 89
imp 3541 5347
imp 5348 89
imp 5349 89
imp 393 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 927
all 5359
= 8 810
imp 5361 89
all 5362
imp 5363 89
imp 5360 5364
imp 5364 5360
imp 5366 89
imp 5365 5367
imp 5368 89
imp 2591 5369
spec 3812 680 4045
spec 5370 777 5371
mp 5053 5372 4045
mp 5331 4045 4045
intro 5374
intro 5375
mp 5334 5373 5376
intro 5377
dne 5378
= 4251 4540
imp 5380 89
all 5381
imp 5382 89
+ 4545 673
= 17 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
imp 5391 89
imp 4537 5392
imp 5393 89
imp 5394 89
imp 393 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
= 3484 3544
imp 5404 89
all 5405
imp 5406 89
+ 3549 680
= 17 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 5415 89
imp 3541 5416
imp 5417 89
imp 5418 89
imp 393 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
= 142 1
imp 5358 5428
imp 5427 5429
= 752 3508
imp 5431 89
all 5432
imp 5433 89
+ 3513 127
= 17 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 5442 89
imp 3503 5443
imp 5444 89
imp 5445 89
imp 393 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 119
imp 4835 5455
all 5456
spec 3482 777 4045
spec 5457 127 5458
spec 5430 1 5459
mp 5403 5460 4045
mp 5328 5461 4045
subst 5199 127 1 5462 4045
intro 5463
gen 5464
mp 5330 5379 5465
mp 5270 5304 5466
mp 5264 5265 5467
intro 5468
= 5113 680
imp 5470 89
all 5471
imp 5472 89
imp 2360 5117
imp 5473 5474
= 5195 17
imp 5476 89
all 5477
imp 5478 89
imp 927 5199
imp 5479 5480
all 5481
spec 935 777 4045
spec 5482 261 5483
spec 5475 17 5484
mp 5226 5485 4045
* 261 59
= 5487 17
spec 1556 59 4045
* 673 69
= 5490 1
imp 4768 2273
* 59 810
= 5493 17
imp 5494 89
imp 3583 5495
imp 5496 89
imp 5497 89
imp 4835 5498
imp 5499 89
imp 5500 89
imp 4811 5501
imp 5502 89
imp 5503 89
imp 4775 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 4773 5518
imp 5519 89
imp 5492 5520
imp 5521 89
= 4866 777
imp 5523 89
all 5524
imp 5525 89
imp 5526 2636
+ 777 1
= 5528 810
imp 5529 89
all 5530
imp 5531 89
+ 1511 127
= 5533 2282
= 260 4786
imp 5535 89
all 5536
imp 5537 89
+ 4791 142
= 17 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5538 5544
imp 5545 89
imp 5546 89
imp 4783 5547
imp 5548 89
imp 5549 89
imp 393 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
* 59 1249
= 5559 17
imp 5560 89
imp 3583 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
imp 5566 89
imp 4912 5567
imp 5568 89
imp 5569 89
imp 5534 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5532 5584
imp 5585 89
imp 5527 5586
imp 5587 89
+ 680 142
= 5589 777
imp 1292 3350
all 5591
all 5592
imp 5593 1312
imp 5594 89
imp 5595 89
imp 393 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
* 70 673
= 5605 127
imp 5604 5606
imp 3872 5607
imp 5403 5608
imp 5590 5609
imp 5588 5610
= 5289 810
imp 5612 89
all 5613
imp 5614 89
imp 5615 4136
= 5266 1249
imp 5617 89
all 5618
imp 5619 89
+ 2282 127
= 5621 3505
v n18
= 184 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 3350
all 5628
all 5629
s 4776
* 5631 5
s 5632
= 3504 5633
imp 5634 89
all 5635
imp 5636 89
* 1 5633
+ 5638 261
= 17 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5637 5644
imp 5645 89
imp 5646 89
imp 5630 5647
imp 5648 89
imp 5649 89
imp 393 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
= 260 4887
imp 5659 89
all 5660
imp 5661 89
+ 4892 142
= 17 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5662 5668
imp 5669 89
imp 5670 89
imp 4884 5671
imp 5672 89
imp 5673 89
imp 393 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
* 59 1511
= 5683 17
imp 5684 89
imp 3583 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
imp 5658 5691
imp 5692 89
imp 5693 89
imp 5622 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5620 5708
imp 5709 89
imp 5616 5710
imp 5711 89
+ 777 261
= 5713 810
= 4713 142
imp 5032 5715
imp 4712 5716
imp 5427 5717
imp 5714 5718
imp 5712 5719
all 5720
+ 4538 1
= 5722 1249
imp 5723 89
all 5724
imp 5725 89
imp 5726 3979
= 5054 1511
imp 5728 89
all 5729
imp 5730 89
+ 3505 127
= 5732 3534
v n19
= 184 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 3350
all 5739
all 5740
s 4877
* 5742 5
s 5743
= 3504 5744
imp 5745 89
all 5746
imp 5747 89
* 1 5744
+ 5749 261
= 17 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5748 5755
imp 5756 89
imp 5757 89
imp 5741 5758
imp 5759 89
imp 5760 89
imp 393 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
= 260 5633
imp 5770 89
all 5771
imp 5772 89
+ 5638 142
= 17 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5773 5779
imp 5780 89
imp 5781 89
imp 5630 5782
imp 5783 89
imp 5784 89
imp 393 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
* 59 2282
= 5794 17
imp 5795 89
imp 3583 5796
imp 5797 89
imp 5798 89
imp 5793 5799
imp 5800 89
imp 5801 89
imp 5769 5802
imp 5803 89
imp 5804 89
imp 5733 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5731 5819
imp 5820 89
imp 5727 5821
imp 5822 89
+ 810 673
= 5824 1249
imp 3622 5092
imp 5826 89
imp 5827 89
imp 393 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 3585
imp 3569 5837
imp 3533 5838
imp 5825 5839
imp 5823 5840
all 5841
all 5842
+ 3542 1
= 5844 1511
imp 5845 89
all 5846
imp 5847 89
imp 5848 2862
= 5150 2282
imp 5850 89
all 5851
imp 5852 89
+ 3534 127
= 5854 3496
v n20
= 184 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 3350
all 5861
all 5862
s 5623
* 5864 5
s 5865
= 3504 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 261
= 17 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
imp 5879 89
imp 5863 5880
imp 5881 89
imp 5882 89
imp 393 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
= 260 5744
imp 5892 89
all 5893
imp 5894 89
+ 5749 142
= 17 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
imp 5903 89
imp 5741 5904
imp 5905 89
imp 5906 89
imp 393 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
* 59 3505
= 5916 17
imp 5917 89
imp 3583 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
imp 5923 89
imp 5891 5924
imp 5925 89
imp 5926 89
imp 5855 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5853 5941
imp 5942 89
imp 5849 5943
imp 5944 89
imp 3583 5494
imp 4835 5946
imp 4811 5947
imp 4775 5948
imp 5945 5949
all 5950
all 5951
all 5952
+ 3506 1
= 5954 2282
imp 5955 89
all 5956
imp 5957 89
imp 5958 1509
+ 2282 1
= 5960 3505
imp 5961 89
all 5962
imp 5963 89
+ 3496 127
= 5965 4776
v n21
= 184 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 3350
all 5972
all 5973
s 5734
* 5975 5
s 5976
= 3504 5977
imp 5978 89
all 5979
imp 5980 89
* 1 5977
+ 5982 261
= 17 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5981 5988
imp 5989 89
imp 5990 89
imp 5974 5991
imp 5992 89
imp 5993 89
imp 393 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
= 260 5866
imp 6003 89
all 6004
imp 6005 89
+ 5871 142
= 17 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6006 6012
imp 6013 89
imp 6014 89
imp 5863 6015
imp 6016 89
imp 6017 89
imp 393 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 3589
imp 6027 89
imp 6028 89
imp 6002 6029
imp 6030 89
imp 6031 89
imp 5966 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 5964 6046
imp 6047 89
imp 5959 6048
imp 6049 89
imp 5558 3688
imp 4912 6051
imp 5534 6052
imp 6050 6053
all 6054
all 6055
all 6056
all 6057
+ 4784 1
= 6059 673
imp 6060 89
all 6061
imp 6062 89
imp 6063 1509
= 1503 3534
imp 6065 89
all 6066
imp 6067 89
= 3494 4877
v n22
= 184 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 3350
all 6075
all 6076
s 5856
* 6078 5
s 6079
= 3504 6080
imp 6081 89
all 6082
imp 6083 89
* 1 6080
+ 6085 261
= 17 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6084 6091
imp 6092 89
imp 6093 89
imp 6077 6094
imp 6095 89
imp 6096 89
imp 393 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 3592
imp 6106 89
imp 6107 89
imp 6069 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6068 6122
imp 6123 89
imp 6064 6124
imp 6125 89
= 3614 3505
imp 5658 3689
imp 6127 6128
imp 6126 6129
all 6130
all 6131
all 6132
all 6133
all 6134
spec 3698 680 4045
spec 6135 673 6136
spec 6058 261 6137
spec 5953 127 6138
spec 5843 17 6139
spec 5721 5 6140
spec 5611 1 6141
mp 5522 6142 4045
mp 3837 6143 4045
mp 3872 6144 4045
mp 3896 6145 4045
mp 3583 6146 4045
* 1 398
* 69 673
= 1 6149
= 6149 1
* 64 261
* 5 17
* 6153 1
* 5 70
= 6154 6155
spec 86 1 4045
spec 85 5 6157
spec 6156 261 6158
* 1 673
= 6149 6160
= 70 1379
spec 66 5 4045
spec 6162 1 6163
refl 3897
law 6165
subst 6161 59 64 6164 6166
subst 6151 6152 6148 6159 6167
subst 6150 3897 6148 6168 6166
* 261 64
* 673 6153
= 6171 1
* 1 1933
* 673 17
* 5 6174
= 6175 59
= 1554 6160
spec 66 261 4045
spec 6177 5 6178
refl 6173
law 6180
subst 6176 1933 398 6179 6181
* 1 261
* 6183 5
* 937 1
* 5 1554
= 6185 6186
spec 85 261 6157
spec 6187 5 6188
* 1283 5
* 673 5
* 6191 17
= 6192 1379
spec 6177 1 6178
refl 6190
law 6195
subst 6193 1283 6183 6194 6196
= 1 6192
* 6191 1
* 673 59
= 6199 6200
* 680 5
* 6202 1
* 680 59
= 6203 6204
all 6205
spec 86 261 4045
spec 6206 1 6207
spec 6201 5 6208
subst 6198 6190 6170 6209 6196
subst 6172 6190 6184 6197 6210
subst 6172 6184 6173 6189 6211
subst 6172 6173 6148 6182 6212
= 5490 1554
refl 5487
law 6215
subst 6214 59 64 6164 6216
subst 5491 6170 6148 6213 6217
subst 5491 6148 3897 6169 6218
subst 5491 3897 17 6147 6219
mp 5488 5489 6220
intro 6221
mp 1558 5486 6222
mp 5260 5469 6223
intro 6224
mp 5227 5256 6225
spec 5221 142 6226
mp 5138 6227 4045
mp 1509 4045 6228
intro 6229
gen 6230
mp 5037 5038 6231
intro 6232
dne 6233
mp 1350 4045 6234
intro 6235
gen 6236
mp 5034 5035 6237
intro 6238
dne 6239
mp 1233 4045 6240
intro 6241
gen 6242
mp 5034 5035 6243
intro 6244
dne 6245
mp 1415 4045 6246
intro 6247
gen 6248
mp 3834 5008 6249
intro 6250
dne 6251
mp 206 4045 6252
intro 6253
imp 1586 1471
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 1481 1598
imp 1552 6260
imp 6261 89
imp 6259 6262
imp 6263 89
imp 6264 89
imp 1469 6265
imp 6266 89
imp 6267 89
imp 1571 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 2635 6273
imp 6274 3948
imp 6275 89
imp 2513 1471
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 1481 2361
imp 2261 6282
imp 6283 89
imp 6281 6284
imp 6285 89
imp 6286 89
imp 1469 6287
imp 6288 89
imp 6289 89
imp 2499 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 2553 6295
imp 6296 2567
imp 6297 89
imp 6298 206
spec 3824 142 4045
spec 6299 1 6300
imp 2351 4382
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 2454 2361
imp 2261 6307
imp 6308 89
imp 6306 6309
imp 6310 89
imp 6311 89
imp 4380 6312
imp 6313 89
imp 6314 89
imp 2337 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 2553 6320
imp 6321 2562
imp 6322 89
imp 4613 206
imp 4263 6324
imp 4666 206
imp 4422 6326
all 6327
spec 3829 127 4045
spec 6328 17 6329
spec 6325 5 6330
mp 1761 6331 4045
mp 3926 6332 4045
subst 6323 5 0 6333 4045
mp 6276 6301 6334
mp 206 4045 6335
intro 6336
mp 4999 6254 6337
intro 6338
dne 6339
mp 206 4045 6340
intro 6341
mp 2661 4998 6342
intro 6343
dne 6344
intro 6345
intro 6346
gen 6347
gen 6348
intro 6349
gen 6350
gen 6351
gen 6352
mp 3958 4989 6353
intro 6354
mp 3704 4045 4045
intro 6356
intro 6357
mp 3731 4045 6358
intro 6359
dne 6360
mp 3703 6361 4045
intro 6362
intro 6363
gen 6364
gen 6365
gen 6366
mp 3830 6355 6367
intro 6368
mp 1696 4045 4045
intro 6370
intro 6371
mp 3821 4045 6372
intro 6373
dne 6374
mp 1695 6375 4045
mp 206 4045 6376
intro 6377
imp 4373 206
spec 3818 5 4045
spec 6379 1 6380
mp 3820 4045 4045
intro 6382
intro 6383
mp 3821 4045 6384
intro 6385
dne 6386
mp 1693 6387 4045
mp 3816 6381 6388
mp 206 4045 6389
intro 6390
mp 1695 6378 6391
intro 6392
dne 6393
intro 6394
gen 6395
gen 6396
mp 3825 6369 6397
intro 6398
imp 1468 1233
imp 1727 1471
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 4362
imp 6406 89
imp 6407 89
imp 6400 6408
imp 6409 89
imp 6410 89
imp 1715 6411
imp 6412 89
imp 6413 1233
imp 1279 1471
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 1481 1288
imp 1248 6420
imp 6421 89
imp 6419 6422
imp 6423 89
imp 6424 89
imp 1469 6425
imp 6426 89
imp 6427 89
imp 2677 6428
imp 6429 89
imp 6430 1415
all 6431
spec 1496 17 4045
spec 6432 5 6433
spec 6414 1 6434
mp 1493 6435 4045
mp 1415 4045 6436
intro 6437
gen 6438
mp 3815 4045 6439
intro 6440
dne 6441
intro 6442
gen 6443
gen 6444
mp 3819 6399 6445
intro 6446
imp 3453 89
all 6448
spec 3414 5 4045
imp 931 3835
imp 3583 6451
imp 1432 1329
imp 3378 6453
all 6454
spec 3742 5 4045
mp 1693 6456 4045
spec 6455 17 6457
spec 6452 1 6458
mp 3453 6459 4045
imp 3583 931
spec 6461 1 4045
mp 3453 6462 4045
mp 927 6460 6463
mp 555 4045 6464
intro 6465
gen 6466
mp 6449 6450 6467
intro 6468
dne 6469
intro 6470
mp 3806 4045 6471
imp 3378 1432
all 6473
imp 136 6474
imp 654 6475
spec 3803 5 4045
spec 6476 17 6477
= 246 377
imp 6479 89
all 6480
imp 6481 89
imp 2584 441
imp 6482 6483
imp 123 441
imp 437 6485
all 6486
spec 140 51 4045
spec 6487 377 6488
spec 6484 5 6489
spec 117 51 4045
mp 6482 6490 6491
mp 1685 4045 4045
intro 6493
intro 6494
mp 1692 4045 6495
intro 6496
dne 6497
mp 1685 6492 6498
mp 437 6478 6499
mp 555 6500 4045
spec 6461 1 6501
mp 3453 6502 4045
intro 6503
gen 6504
intro 6505
mp 3807 6472 6506
intro 6507
intro 6508
gen 6509
gen 6510
mp 3813 6447 6511
intro 6512
= 1428 17
imp 6514 89
all 6515
imp 6516 89
imp 927 1287
imp 1391 6518
= 1554 17
imp 6520 89
all 6521
imp 6522 89
imp 927 1597
imp 6523 6524
all 6525
spec 935 127 4045
spec 6526 1 6527
spec 6519 5 6528
= 246 261
imp 6530 89
all 6531
imp 6532 89
imp 5604 1287
imp 6533 6534
spec 3746 127 4045
spec 6535 1 6536
mp 540 6537 4045
mp 3583 6538 4045
mp 1432 6529 6539
= 260 1298
imp 6541 89
all 6542
imp 6543 89
+ 1303 142
= 17 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6544 6550
imp 6551 89
imp 6552 89
imp 5593 6553
imp 6554 89
imp 6555 89
imp 393 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 3583 927
imp 6564 6565
imp 5604 927
imp 3685 6567
all 6568
imp 3896 3792
all 6570
all 6571
imp 4271 6572
spec 3797 127 4045
spec 6573 17 6574
mp 147 6575 4045
spec 6569 1 6576
spec 6566 5 6577
mp 3583 6578 4045
mp 3478 6579 4045
mp 480 6540 6580
mp 6517 4045 6581
intro 6582
gen 6583
mp 5037 5038 6584
intro 6585
dne 6586
intro 6587
gen 6588
intro 6589
intro 6590
gen 6591
gen 6592
mp 3804 6513 6593
intro 6594
+ 810 261
= 184 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 3350
all 6601
all 6602
s 4529
* 6604 5
s 6605
= 260 6606
imp 6607 89
all 6608
imp 6609 89
* 1 6606
+ 6611 142
= 17 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6610 6617
imp 6618 89
imp 6619 89
imp 6603 6620
imp 6621 89
imp 6622 89
imp 393 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
+ 1249 673
= 184 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 3350
all 6637
all 6638
+ 777 142
s 6640
* 6641 5
s 6642
= 752 6643
imp 6644 89
all 6645
imp 6646 89
* 1 6643
+ 6648 127
= 17 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6647 6654
imp 6655 89
imp 6656 89
imp 6639 6657
imp 6658 89
imp 6659 89
imp 393 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 1432
+ 1511 673
= 184 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 3350
all 6675
all 6676
+ 810 142
s 6678
* 6679 5
s 6680
= 752 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 127
= 17 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
imp 6694 89
imp 6677 6695
imp 6696 89
imp 6697 89
imp 393 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 1287
all 6707
= 3504 1298
imp 6709 89
all 6710
imp 6711 89
+ 1303 261
= 17 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6712 6718
imp 6719 89
imp 6720 89
imp 5593 6721
imp 6722 89
imp 6723 89
imp 393 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
+ 2282 673
= 184 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 3350
all 6738
all 6739
+ 1249 142
s 6741
* 6742 5
s 6743
= 752 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 127
= 17 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
imp 6757 89
imp 6740 6758
imp 6759 89
imp 6760 89
imp 393 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 931
all 6770
all 6771
imp 5032 6772
spec 3779 142 4045
spec 6773 17 6774
mp 6732 6775 4045
spec 6708 1 6776
spec 6669 5 6777
imp 672 3350
all 6779
all 6780
* 282 5
s 6782
= 3504 6783
imp 6784 89
all 6785
imp 6786 89
* 1 6783
+ 6788 261
= 17 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6787 6794
imp 6795 89
imp 6796 89
imp 6781 6797
imp 6798 89
imp 6799 89
imp 393 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
= 1 636
refl 143
law 6810
subst 6809 143 127 4045 6811
subst 6808 127 143 6812 4045
mp 6631 6778 6813
mp 454 4045 6814
intro 6815
gen 6816
mp 146 4045 6817
intro 6818
dne 6819
intro 6820
intro 6821
gen 6822
gen 6823
intro 6824
gen 6825
gen 6826
mp 3798 6595 6827
intro 6828
+ 777 876
= 184 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 3350
all 6835
all 6836
+ 673 259
s 6838
* 6839 5
s 6840
= 752 6841
imp 6842 89
all 6843
imp 6844 89
* 1 6841
+ 6846 127
= 17 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6845 6852
imp 6853 89
imp 6854 89
imp 6837 6855
imp 6856 89
imp 6857 89
imp 393 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 931
all 6867
imp 3776 6868
all 6869
+ 680 0
= 184 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 3350
all 6876
all 6877
+ 261 0
s 6879
* 6880 5
s 6881
= 752 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 127
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
imp 6895 89
imp 6878 6896
imp 6897 89
imp 6898 89
imp 393 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 927
all 6908
ind 3776
imp 2074 931
spec 2201 5 4045
spec 6911 1 6912
= 3504 1185
imp 6914 89
all 6915
imp 6916 89
+ 1190 261
= 17 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 6925 89
imp 3572 6926
imp 6927 89
imp 6928 89
imp 393 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 3583 2074
imp 6937 6938
imp 5604 119
imp 6564 6940
all 6941
spec 3482 17 4045
spec 6942 5 6943
spec 6939 1 6944
mp 3478 6945 4045
= 260 6783
imp 6947 89
all 6948
imp 6949 89
+ 6788 142
= 17 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6950 6956
imp 6957 89
imp 6958 89
imp 6781 6959
imp 6960 89
imp 6961 89
imp 393 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
+ 17 0
add0 17
law 6972
subst 6970 6971 17 6973 4045
mp 3453 6946 6974
mp 119 6913 6975
intro 6976
gen 6977
mp 6909 6910 6978
+ 810 680
= 184 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 3350
all 6985
all 6986
+ 680 261
s 6988
* 6989 5
s 6990
= 752 6991
imp 6992 89
all 6993
imp 6994 89
* 1 6991
+ 6996 127
= 17 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6995 7002
imp 7003 89
imp 7004 89
imp 6987 7005
imp 7006 89
imp 7007 89
imp 393 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
s 148
* 7017 1
= 5 7018
imp 7019 89
imp 7016 7020
imp 7021 89
imp 7022 89
all 7023
s 1130
= 184 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 3350
all 7030
all 7031
s 1142
* 7033 5
s 7034
= 752 7035
imp 7036 89
all 7037
imp 7038 89
* 1 7035
+ 7040 127
= 17 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
imp 7048 89
imp 7032 7049
imp 7050 89
imp 7051 89
imp 393 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
s 6980
= 184 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 3350
all 7066
all 7067
s 6989
* 7069 5
s 7070
= 752 7071
imp 7072 89
all 7073
imp 7074 89
* 1 7071
+ 7076 127
= 17 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7075 7082
imp 7083 89
imp 7084 89
imp 7068 7085
imp 7086 89
imp 7087 89
imp 393 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
+ 1249 777
= 184 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 3350
all 7102
all 7103
* 7025 5
s 7105
= 752 7106
imp 7107 89
all 7108
imp 7109 89
* 1 7106
+ 7111 127
= 17 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7110 7117
imp 7118 89
imp 7119 89
imp 7104 7120
imp 7121 89
imp 7122 89
imp 393 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
s 3614
* 7132 1
= 5 7133
imp 7134 89
imp 7131 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7096 7140
spec 3463 150 4045
spec 7141 1 7142
+ 127 6
s 150
+ 142 183
= 7146 1
+ 5 127
+ 51 7148
= 1 7017
= 7017 1
+ 7148 51
+ 17 142
+ 7153 51
= 7154 1
+ 51 127
+ 5 7156
+ 17 246
+ 51 25
= 7158 7159
+ 127 8
+ 5 128
= 7161 7162
all 7163
spec 34 5 4045
spec 7164 51 7165
spec 7160 127 7166
+ 127 51
+ 5 7168
+ 142 51
+ 17 7170
= 7171 25
+ 1 142
= 143 7173
spec 15 127 4045
spec 7174 51 7175
refl 7169
law 7177
subst 7172 7168 7156 7176 7178
+ 7153 1
+ 17 143
= 7180 7181
= 174 7161
all 7183
spec 23 5 4045
spec 7184 127 7185
spec 7182 51 7186
subst 7155 7169 7157 7179 7187
subst 7155 7157 7149 7167 7188
s 7148
= 1 7154
+ 7148 0
s 7192
+ 7153 0
s 7194
= 7195 208
add0 7148
law 7197
refl 7193
law 7199
subst 7196 7192 7148 7198 7200
addS 7148 0
law 7202
subst 7155 7193 7190 7201 7203
refl 7152
law 7205
subst 7191 7152 7190 7204 7206
= 7017 208
spec 7174 5 7175
refl 7145
law 7210
subst 7208 150 7148 7209 7211
subst 7151 7190 7152 7207 7212
subst 7151 7152 7149 7189 7213
subst 7150 7145 7149 7214 7211
+ 51 5
+ 127 7216
+ 51 17
+ 142 7218
= 7219 1
+ 51 150
+ 51 148
= 7222 246
refl 7221
law 7224
subst 7223 150 7148 7209 7225
+ 142 246
+ 51 143
= 7227 7228
+ 261 8
+ 5 1344
= 7230 7231
all 7232
spec 34 127 4045
spec 7233 51 7234
spec 7229 5 7235
subst 7220 7221 7149 7226 7236
= 7146 143
= 183 1
+ 5 51
= 25 42
spec 15 5 4045
spec 7241 51 7242
+ 17 51
= 1 7244
= 7244 1
+ 5 0
s 7247
s 6971
= 7249 208
add0 5
law 7251
refl 7248
law 7253
subst 7250 7247 5 7252 7254
addS 5 0
law 7256
subst 7246 7248 6 7255 7257
refl 7240
law 7259
subst 7245 7240 6 7258 7260
subst 7239 7240 7216 7243 7261
refl 7144
law 7263
subst 7238 6 7216 7262 7264
subst 7147 7217 7149 7237 7265
subst 7147 7149 7145 7215 7266
subst 6970 7144 7145 7267 4045
mp 7060 7143 7268
subst 1687 5 7018 4045 4677
* 1 7017
* 5 7132
= 7272 1
* 1 142
+ 1379 7274
+ 1 7275
* 7132 5
= 1 7277
= 7277 1
+ 51 7153
* 7280 1
+ 127 261
+ 51 7282
* 7283 5
= 7284 1
* 7153 1
+ 55 7286
* 7282 5
+ 379 7288
= 7289 1
+ 1 7286
+ 5 7288
= 7292 8
= 7288 1
+ 70 1428
+ 163 1933
= 7296 1
+ 1379 1428
* 5 127
+ 7299 1933
+ 7299 1
= 7300 7301
= 1283 6183
spec 66 142 4045
spec 7303 1 7304
refl 7298
law 7306
subst 7302 1428 7274 7305 7307
+ 1 1933
= 7296 7309
= 450 1058
spec 66 17 4045
spec 7311 1 7312
refl 7295
law 7314
subst 7310 70 1379 7313 7315
subst 7297 7298 7275 7308 7316
* 7282 1
+ 450 1283
= 7318 7319
+ 142 5
* 7321 1
+ 1428 59
= 7322 7323
all 7324
spec 80 17 4045
spec 7325 142 7326
spec 7320 1 7327
subst 7294 7295 7275 7317 7328
refl 7291
law 7330
subst 7293 7286 7275 7329 7331
+ 1 7288
= 7289 7333
spec 56 1 4045
refl 7287
law 7336
subst 7334 55 1 7335 7337
subst 7290 7291 7276 7332 7338
* 7283 1
+ 55 7318
= 7340 7341
* 7216 1
+ 55 59
= 7343 7344
all 7345
spec 80 51 4045
spec 7346 7153 7347
spec 7342 1 7348
subst 7285 7287 7276 7339 7349
= 7277 64
= 7132 1
+ 7282 51
= 7353 1
+ 51 142
+ 17 7355
+ 127 246
+ 51 128
= 7357 7358
+ 142 8
+ 5 143
= 7360 7361
all 7362
spec 34 17 4045
spec 7363 51 7364
spec 7359 142 7365
+ 261 51
+ 127 7367
= 7368 128
+ 1 261
= 1344 7370
spec 15 142 4045
spec 7371 51 7372
refl 7171
law 7374
subst 7369 7170 7355 7373 7375
+ 7282 1
+ 127 1344
= 7377 7378
+ 7321 1
= 7380 7360
all 7381
spec 23 17 4045
spec 7382 142 7383
spec 7379 51 7384
subst 7354 7171 7356 7376 7385
subst 7354 7356 7280 7366 7386
s 7153
= 1 7353
+ 7282 0
s 7390
= 7391 208
add0 7153
law 7393
refl 7195
law 7395
subst 7392 7194 7153 7394 7396
addS 7153 0
law 7398
subst 7354 7195 7388 7397 7399
refl 7154
law 7401
subst 7389 7154 7388 7400 7402
= 7132 208
spec 7371 17 7372
refl 7017
law 7406
subst 7404 148 7153 7405 7407
subst 7352 7388 7154 7403 7408
subst 7352 7154 7280 7387 7409
refl 7018
law 7411
subst 7351 7017 7280 7410 7412
subst 7279 7281 7276 7350 7413
subst 7278 7018 7276 7414 7412
* 1 7280
* 5 7283
= 7417 1
* 1 7153
+ 52 7419
* 5 51
* 5 7282
+ 7421 7422
= 7423 1
+ 1 7419
+ 5 7422
= 7426 8
* 5 128
+ 7299 59
= 7428 7429
spec 74 1 4045
spec 73 17 7431
spec 7430 142 7432
refl 7425
law 7434
subst 7427 7419 7275 7433 7435
+ 1 7422
= 7423 7437
spec 53 1 4045
refl 7420
law 7440
subst 7438 52 1 7439 7441
subst 7424 7425 7276 7436 7442
* 5 246
+ 7421 59
= 7444 7445
spec 73 51 7431
spec 7446 7153 7447
subst 7418 7420 7276 7443 7448
= 7272 59
refl 7271
law 7451
subst 7450 7017 7280 7410 7452
subst 7273 7416 7276 7449 7453
subst 7273 7276 7018 7415 7454
= 1283 69
imp 7456 89
all 7457
imp 7458 89
imp 1391 7459
= 1554 69
imp 7461 89
all 7462
imp 7463 89
imp 6523 7464
all 7465
spec 461 127 4045
spec 7466 1 7467
spec 7460 7017 7468
imp 7131 1287
spec 7470 1 4045
mp 7016 7471 4045
mp 1432 7469 7472
subst 1287 7271 7018 7455 7473
subst 1287 7018 5 7270 7474
intro 7475
mp 7019 4045 4045
intro 7477
intro 7478
mp 7021 4045 7479
intro 7480
dne 7481
mp 7019 7476 7482
intro 7483
mp 7016 4045 4045
intro 7485
intro 7486
mp 7021 4045 7487
intro 7488
dne 7489
mp 7016 7484 7490
intro 7491
mp 7022 7492 4045
mp 6517 4045 7493
intro 7494
gen 7495
mp 7024 7269 7496
intro 7497
dne 7498
intro 7499
gen 7500
intro 7501
gen 7502
mp 6870 6979 7503
intro 7504
gen 7505
gen 7506
mp 3780 6829 7507
intro 7508
= 17 208
imp 7510 89
all 7511
spec 518 5 4045
mp 437 7513 4045
= 17 58
imp 7515 89
imp 3378 7516
imp 7517 89
imp 7518 89
all 7519
= 184 262
imp 7521 89
all 7522
imp 7523 89
imp 7524 3350
all 7525
all 7526
* 3074 5
s 7528
= 260 7529
imp 7530 89
all 7531
imp 7532 89
* 1 7529
+ 7534 142
= 17 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7533 7540
imp 7541 89
imp 7542 89
imp 7527 7543
imp 7544 89
imp 7545 89
imp 393 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
spec 3463 1 4045
spec 3462 5 7555
subst 6808 17 208 4045 4045
mp 7554 7556 7557
spec 1989 1 4045
= 1965 1
refl 17
law 7561
subst 1708 17 58 4045 7562
= 1965 64
refl 450
law 7565
subst 7564 127 6 4045 7566
subst 7560 58 17 7563 7567
mp 451 7559 7568
intro 7569
intro 7570
mp 7515 4045 4045
intro 7572
intro 7573
mp 7517 4045 7574
intro 7575
dne 7576
mp 7515 7571 7577
intro 7578
mp 3378 4045 4045
intro 7580
intro 7581
mp 7517 4045 7582
intro 7583
dne 7584
mp 3378 7579 7585
intro 7586
mp 7518 7587 4045
mp 1991 4045 7588
intro 7589
gen 7590
mp 7520 7558 7591
intro 7592
dne 7593
mp 454 4045 7594
intro 7595
gen 7596
mp 7512 7514 7597
intro 7598
dne 7599
intro 7600
intro 7601
gen 7602
gen 7603
mp 3747 7509 7604
intro 7605
= 128 183
imp 7607 89
all 7608
imp 7609 89
imp 931 7610
imp 3439 7611
all 7612
imp 3740 7613
all 7614
= 25 0
imp 7616 89
all 7617
imp 7618 89
imp 927 7619
imp 3426 7620
all 7621
ind 3740
= 70 51
imp 7624 89
all 7625
imp 7626 89
spec 2603 5 4045
mp 1693 7628 4045
spec 3427 1 4045
mp 3426 7630 4045
subst 931 1 51 7631 4045
mp 7627 7629 7632
intro 7633
dne 7634
intro 7635
intro 7636
gen 7637
mp 7622 7623 7638
= 184 1296
imp 7640 89
all 7641
imp 7642 89
imp 7643 3350
all 7644
all 7645
s 262
* 7647 5
s 7648
= 752 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 127
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
imp 7662 89
imp 7646 7663
imp 7664 89
imp 7665 89
imp 393 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
= 5 287
imp 7675 89
imp 3583 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7674 7681
spec 3463 5 4045
spec 7682 1 7683
mp 3439 7684 4045
= 143 282
imp 7686 89
all 7687
imp 7688 89
= 1428 282
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
= 128 282
imp 7695 89
all 7696
imp 7697 89
= 1344 142
imp 7699 89
all 7700
imp 7701 89
imp 722 4271
imp 7702 7703
= 1503 17
imp 7705 89
all 7706
imp 7707 89
= 1503 5
imp 7709 89
all 7710
imp 7711 89
imp 123 7712
imp 7708 7713
all 7714
spec 140 127 4045
spec 7715 17 7716
spec 7704 183 7717
imp 1287 7702
imp 3583 7719
spec 7720 1 4045
mp 3453 7721 4045
= 1428 6782
imp 7723 89
all 7724
imp 7725 89
imp 7726 1432
imp 1432 7726
imp 7728 89
imp 7727 7729
= 59 259
imp 7731 89
all 7732
imp 7733 89
imp 7734 980
imp 548 7735
all 7736
= 59 262
imp 7738 89
all 7739
imp 7740 89
imp 7741 980
imp 480 7742
all 7743
* 259 17
= 59 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 480
imp 480 7749
imp 7751 89
imp 7750 7752
imp 7753 89
imp 7744 7754
= 59 876
imp 7756 89
all 7757
imp 7758 89
imp 7759 980
imp 480 7760
all 7761
* 262 17
= 59 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 480
imp 480 7767
imp 7769 89
imp 7768 7770
imp 7771 89
imp 7762 7772
all 7773
spec 2248 183 4045
spec 7774 1 7775
spec 7755 127 7776
= 1283 259
imp 7778 89
all 7779
imp 7780 89
mp 2632 4045 4045
intro 7782
intro 7783
mp 2634 4045 7784
intro 7785
dne 7786
spec 2631 1 7787
mp 548 7788 4045
mp 1686 7789 4045
subst 7741 1 142 7790 4045
mp 7781 4045 7791
intro 7792
dne 7793
intro 7794
intro 7795
gen 7796
mp 7737 7777 7797
mp 7727 4045 4045
intro 7799
intro 7800
mp 7730 7798 7801
intro 7802
dne 7803
subst 1287 5 3454 4045 4045
mp 7726 7804 7805
mp 1432 7722 7806
mp 147 7718 7807
spec 117 17 4045
mp 7698 7808 7809
mp 7689 4045 7810
intro 7811
= 183 0
imp 7813 89
imp 207 4271
imp 1287 7815
spec 1630 127 4045
spec 7816 183 7817
mp 7693 7818 4045
nz 17
law 7820
mp 7814 7819 7821
mp 7689 4045 7822
intro 7823
mp 7694 7812 7824
intro 7825
dne 7826
intro 7827
mp 3455 4045 4045
intro 7829
intro 7830
mp 3457 4045 7831
intro 7832
dne 7833
mp 3455 7828 7834
intro 7835
mp 3453 4045 4045
intro 7837
intro 7838
mp 3457 4045 7839
intro 7840
dne 7841
mp 3453 7836 7842
intro 7843
mp 3458 7844 4045
mp 7689 4045 7845
intro 7846
gen 7847
mp 3460 7685 7848
intro 7849
dne 7850
intro 7851
intro 7852
gen 7853
intro 7854
gen 7855
mp 7615 7639 7856
intro 7857
gen 7858
mp 3743 7606 7859
intro 7860
imp 5604 89
all 7862
spec 3414 127 4045
= 0 142
imp 7865 89
= 2 261
imp 7867 89
all 7868
imp 7869 89
imp 4520 441
imp 112 7871
spec 225 0 4045
spec 7872 142 7873
spec 112 142 4045
mp 7870 7874 7875
= 0 17
spec 4521 17 4522
= 752 3847
imp 7879 89
all 7880
imp 7881 89
+ 3852 127
= 17 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7882 7888
imp 7889 89
imp 7890 89
imp 3844 7891
imp 7892 89
imp 7893 89
imp 393 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 441
spec 3466 673 4045
spec 7903 17 7904
mp 3650 7905 4045
mp 654 7878 7906
subst 1708 17 0 4045 7562
mp 7877 7907 7908
intro 7909
= 127 1
= 82 0
refl 142
law 7913
subst 2629 142 0 4045 7914
* 69 0
= 7916 1
* 64 0
mul0 64
law 7919
* 1 0
= 7916 7921
* 59 0
refl 7923
law 7924
subst 7922 59 64 6164 7925
subst 7917 7918 0 7920 7926
subst 7912 0 142 7915 7927
* 69 261
= 1 7929
= 1141 680
= 4251 3847
imp 7932 89
all 7933
imp 7934 89
+ 3852 673
= 17 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7935 7941
imp 7942 89
imp 7943 89
imp 3844 7944
imp 7945 89
imp 7946 89
imp 393 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
* 70 261
= 7956 127
imp 5604 7957
imp 3650 7958
imp 7955 7959
imp 7931 7960
imp 5522 7961
= 6988 777
= 3484 4540
imp 7964 89
all 7965
imp 7966 89
+ 4545 680
= 17 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7967 7973
imp 7974 89
imp 7975 89
imp 4537 7976
imp 7977 89
imp 7978 89
imp 393 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
* 59 673
= 7988 142
imp 5032 7989
imp 4589 7990
imp 7987 7991
imp 7963 7992
imp 5588 7993
all 7994
= 1130 810
imp 5836 4714
imp 4712 7997
imp 4645 7998
imp 7996 7999
imp 5712 8000
all 8001
all 8002
imp 3583 3585
imp 3569 8004
imp 3533 8005
imp 3495 8006
imp 5823 8007
all 8008
all 8009
all 8010
imp 5848 1509
imp 5915 3589
imp 8013 89
imp 8014 89
imp 5891 8015
imp 8016 89
imp 8017 89
imp 5855 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 5853 8032
imp 8033 89
imp 8012 8034
imp 8035 89
imp 4835 3688
imp 4811 8037
imp 4775 8038
imp 8036 8039
all 8040
all 8041
all 8042
all 8043
= 5954 673
imp 8045 89
all 8046
imp 8047 89
imp 8048 1509
= 1503 3505
imp 8050 89
all 8051
imp 8052 89
= 3494 4776
imp 6002 3592
imp 8055 89
imp 8056 89
imp 8054 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8053 8071
imp 8072 89
imp 8049 8073
imp 8074 89
= 3614 2282
imp 4912 3689
imp 8076 8077
imp 8075 8078
all 8079
all 8080
all 8081
all 8082
all 8083
spec 3698 673 4045
spec 8084 261 8085
spec 8044 142 8086
spec 8011 127 8087
spec 8003 17 8088
spec 7995 5 8089
spec 7962 1 8090
mp 3613 8091 4045
mp 3615 8092 4045
mp 3650 8093 4045
mp 3685 8094 4045
mp 3583 8095 4045
refl 3686
law 8097
subst 7930 3686 17 8096 8098
subst 7911 3686 0 7928 8099
mp 1233 7910 8100
intro 8101
refl 0
law 8103
subst 206 0 142 4045 8104
mp 1509 8102 8105
intro 8106
mp 7866 7876 8107
mp 6533 4045 8108
intro 8109
gen 8110
mp 5037 5038 8111
intro 8112
dne 8113
mp 540 4045 8114
intro 8115
gen 8116
mp 7863 7864 8117
intro 8118
dne 8119
mp 654 4045 8120
intro 8121
gen 8122
mp 7863 7864 8123
intro 8124
dne 8125
mp 437 4045 8126
intro 8127
gen 8128
mp 554 4045 8129
intro 8130
dne 8131
intro 8132
intro 8133
gen 8134
gen 8135
gen 8136
mp 3737 7861 8137
intro 8138
mp 3610 4045 4045
intro 8140
intro 8141
mp 3612 4045 8142
intro 8143
dne 8144
spec 3491 127 4045
mp 3615 8146 4045
intro 8147
mp 3493 8145 8148
= 7929 127
* 529 673
= 8151 142
* 2059 680
= 8153 261
* 2376 777
= 8155 673
* 2417 810
= 8157 1
= 4866 3508
imp 8159 89
all 8160
imp 8161 89
+ 3513 810
= 17 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 8162 8168
imp 8169 89
imp 8170 89
imp 3503 8171
imp 8172 89
imp 8173 89
imp 393 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
= 5289 4786
imp 8183 89
all 8184
imp 8185 89
+ 4791 1249
= 17 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8186 8192
imp 8193 89
imp 8194 89
imp 4783 8195
imp 8196 89
imp 8197 89
imp 393 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
= 752 4786
imp 8207 89
all 8208
imp 8209 89
+ 4791 127
= 17 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8210 8216
imp 8217 89
imp 8218 89
imp 4783 8219
imp 8220 89
imp 8221 89
imp 393 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
= 680 1
imp 8230 8231
imp 8206 8232
= 752 4887
imp 8234 89
all 8235
imp 8236 89
+ 4892 127
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8237 8243
imp 8244 89
imp 8245 89
imp 4884 8246
imp 8247 89
imp 8248 89
imp 393 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 119
imp 5682 8258
all 8259
spec 3482 1249 4045
spec 8260 673 8261
spec 8233 17 8262
mp 8182 8263 4045
mp 3533 8264 4045
refl 673
law 8266
subst 2266 673 17 8265 8267
* 6183 810
= 8269 127
= 4764 3544
imp 8271 89
all 8272
imp 8273 89
+ 3549 777
= 17 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 89
imp 3541 8283
imp 8284 89
imp 8285 89
imp 393 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
= 673 1
imp 5454 8295
imp 8182 8296
imp 8230 119
imp 5558 8298
all 8299
spec 3482 810 4045
spec 8300 261 8301
spec 8297 5 8302
mp 8294 8303 4045
mp 3569 8304 4045
refl 261
law 8306
subst 2547 261 5 8305 8307
* 70 810
= 8309 127
= 3484 3847
imp 8311 89
all 8312
imp 8313 89
+ 3852 680
= 17 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8314 8320
imp 8321 89
imp 8322 89
imp 3844 8323
imp 8324 89
imp 8325 89
imp 393 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
= 4764 4540
imp 8335 89
all 8336
imp 8337 89
+ 4545 777
= 17 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
imp 8346 89
imp 4537 8347
imp 8348 89
imp 8349 89
imp 393 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
= 261 1
imp 5328 8359
imp 8358 8360
imp 5358 119
imp 3569 8362
all 8363
spec 3482 680 4045
spec 8364 142 8365
spec 8361 1 8366
mp 8334 8367 4045
= 3494 6980
+ 1 777
= 7173 8370
= 142 777
imp 8371 8372
= 7370 13
= 261 5
imp 8374 8375
all 8376
spec 46 127 4045
spec 8377 680 8378
spec 8373 810 8379
= 6741 1
= 1 7097
refl 6980
law 8383
subst 8382 6980 1249 4045 8384
subst 8381 1249 6980 8385 4045
mp 8369 8380 8386
subst 6970 127 680 8387 4045
mp 7902 8368 8388
subst 2629 142 1 8389 7914
subst 8310 1 142 8390 4045
subst 8270 5 261 8308 8391
subst 8158 17 673 8268 8392
intro 8393
mp 3585 4045 4045
intro 8395
intro 8396
mp 3587 4045 8397
intro 8398
dne 8399
mp 3585 8394 8400
intro 8401
mp 3583 4045 4045
intro 8403
intro 8404
mp 3587 4045 8405
intro 8406
dne 8407
mp 3583 8402 8408
intro 8409
mp 3588 4045 4045
intro 8411
intro 8412
mp 3590 4045 8413
intro 8414
dne 8415
mp 3588 8410 8416
intro 8417
mp 3569 4045 4045
intro 8419
intro 8420
mp 3590 4045 8421
intro 8422
dne 8423
mp 3569 8418 8424
intro 8425
mp 3591 4045 4045
intro 8427
intro 8428
mp 3593 4045 8429
intro 8430
dne 8431
mp 3591 8426 8432
intro 8433
mp 3533 4045 4045
intro 8435
intro 8436
mp 3593 4045 8437
intro 8438
dne 8439
mp 3533 8434 8440
intro 8441
mp 3594 4045 4045
intro 8443
intro 8444
mp 3596 4045 8445
intro 8446
dne 8447
mp 3594 8442 8448
intro 8449
mp 3495 4045 4045
intro 8451
intro 8452
mp 3596 4045 8453
intro 8454
dne 8455
mp 3495 8450 8456
intro 8457
mp 3597 8458 4045
mp 8156 4045 8459
intro 8460
gen 8461
mp 3599 4045 8462
intro 8463
dne 8464
mp 8154 4045 8465
intro 8466
gen 8467
mp 3602 4045 8468
intro 8469
dne 8470
mp 8152 4045 8471
intro 8472
gen 8473
mp 3605 4045 8474
intro 8475
dne 8476
mp 8150 4045 8477
intro 8478
gen 8479
mp 3608 8149 8480
intro 8481
dne 8482
intro 8483
intro 8484
intro 8485
intro 8486
intro 8487
gen 8488
gen 8489
gen 8490
gen 8491
gen 8492
gen 8493
gen 8494
mp 3699 8139 8495
intro 8496
= 260 7649
imp 8498 89
all 8499
imp 8500 89
+ 7654 142
= 17 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8501 8507
imp 8508 89
imp 8509 89
imp 7646 8510
imp 8511 89
imp 8512 89
imp 393 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 7674 119
imp 8521 8522
all 8523
all 8524
imp 3482 8525
all 8526
= 260 380
imp 8528 89
all 8529
imp 8530 89
+ 385 142
= 17 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 8531 8537
imp 8538 89
imp 8539 89
imp 3353 8540
imp 8541 89
imp 8542 89
imp 393 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 3426 119
imp 8551 8552
all 8553
all 8554
ind 3482
refl 1
law 8557
subst 2585 1 51 7631 8558
spec 3427 5 4045
mp 8551 8560 4045
subst 2074 51 1 8559 8561
intro 8562
intro 8563
gen 8564
gen 8565
mp 8555 8556 8566
= 17 287
imp 8568 89
imp 3583 8569
imp 8570 89
imp 8571 89
all 8572
imp 3978 3350
all 8574
all 8575
imp 3974 89
imp 8576 8577
imp 8578 89
imp 8579 89
imp 393 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
= 5 270
imp 8589 89
imp 5604 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8588 8595
spec 3463 17 4045
spec 8596 5 8597
mp 8521 8598 4045
= 17 270
imp 8600 89
imp 5604 8601
imp 8602 89
imp 8603 89
all 8604
= 260 3961
imp 8606 89
all 8607
imp 8608 89
+ 3966 142
= 17 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8609 8615
imp 8616 89
imp 8617 89
imp 8576 8618
imp 8619 89
imp 8620 89
imp 393 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 4473 3350
all 8630
all 8631
imp 4469 89
imp 8632 8633
imp 8634 89
imp 8635 89
imp 393 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
* 262 1
= 5 8645
imp 8646 89
imp 5032 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8644 8652
spec 3463 127 4045
spec 8653 5 8654
mp 8629 8655 4045
= 127 17
= 7763 1
mp 8600 4045 4045
intro 8659
intro 8660
mp 8602 4045 8661
intro 8662
dne 8663
subst 1708 17 270 8664 7562
= 7763 8645
= 3504 3660
imp 8667 89
all 8668
imp 8669 89
+ 3665 261
= 17 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8670 8676
imp 8677 89
imp 8678 89
imp 3657 8679
imp 8680 89
imp 8681 89
imp 393 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 5032 2074
imp 8690 8691
imp 5836 119
imp 3896 8693
all 8694
spec 8695 5 4045
spec 8692 1 8696
= 127 267
imp 8698 89
imp 6564 8699
mp 6564 4045 4045
intro 8701
intro 8702
mp 8700 4045 8703
intro 8704
dne 8705
mp 6564 8697 8706
mp 5604 4045 4045
intro 8708
intro 8709
mp 8602 4045 8710
intro 8711
dne 8712
mp 5604 8707 8713
refl 267
law 8715
subst 8666 5 1 8714 8716
subst 8658 270 17 8665 8717
mp 8698 4045 4045
intro 8719
intro 8720
mp 8700 4045 8721
intro 8722
dne 8723
subst 5428 267 17 8718 8724
mp 8657 4045 8725
intro 8726
gen 8727
mp 8605 8656 8728
intro 8729
dne 8730
mp 37 4045 8731
intro 8732
gen 8733
mp 8573 8599 8734
intro 8735
dne 8736
intro 8737
intro 8738
gen 8739
gen 8740
intro 8741
gen 8742
mp 8527 8567 8743
mp 3483 8497 8744
intro 8745
imp 3439 441
all 8747
imp 3466 8748
all 8749
imp 3426 441
all 8751
ind 3466
spec 250 0 4045
subst 441 51 1 8559 8754
intro 8755
gen 8756
mp 8752 8753 8757
subst 1687 5 3454 4045 4677
= 246 282
imp 8760 89
all 8761
imp 8762 89
= 246 259
imp 8764 89
all 8765
imp 8766 89
= 246 267
imp 8768 89
all 8769
imp 8770 89
imp 441 8771
imp 8767 8772
spec 448 183 4045
spec 8773 1 8774
spec 250 17 4045
mp 8763 8775 8776
imp 3583 441
spec 8778 1 4045
mp 3453 8779 4045
mp 441 8777 8780
subst 441 3454 5 8759 8781
intro 8782
mp 3455 8783 7834
intro 8784
mp 3453 8785 7842
intro 8786
mp 3458 8787 4045
mp 437 4045 8788
intro 8789
gen 8790
mp 3460 7685 8791
intro 8792
dne 8793
intro 8794
gen 8795
intro 8796
gen 8797
mp 8750 8758 8798
mp 3467 8746 8799
intro 8800
imp 8573 89
= 127 270
imp 8803 89
imp 5604 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
s 7763
= 7 8810
imp 8811 89
all 8812
imp 8813 89
* 1 8810
+ 8815 5
= 127 8816
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 8814 8821
imp 8822 89
imp 8823 89
all 8824
= 261 321
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 319 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
all 8835
spec 516 5 4045
spec 8836 1 8837
spec 514 127 8838
= 142 8645
imp 8840 89
imp 5032 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
spec 8844 1 4045
= 142 386
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 384 8852
imp 8853 89
= 673 321
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 319 8859
imp 8860 89
= 673 3342
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 3341 8866
imp 8867 89
imp 8861 8868
imp 1180 8869
all 8870
all 8871
= 184 1185
imp 8873 89
all 8874
imp 8875 89
+ 1190 17
= 142 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 89
imp 8872 8885
imp 8886 89
imp 8887 89
imp 8854 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
spec 5602 17 4045
* 51 17
s 8895
= 378 8896
imp 8897 89
all 8898
imp 8899 89
* 1 8896
+ 8901 51
= 127 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8900 8907
imp 8908 89
* 401 142
s 8910
= 3337 8911
imp 8912 89
all 8913
imp 8914 89
* 1 8911
+ 8916 3335
= 261 8917
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 8915 8922
imp 8923 89
imp 834 8924
imp 1011 8925
all 8926
all 8927
imp 8928 8824
imp 8929 89
imp 8930 89
imp 8909 8931
imp 8932 89
spec 8891 5 4045
mp 8909 4045 4045
= 752 3658
imp 8936 89
all 8937
imp 8938 89
= 7 560
imp 8940 89
all 8941
imp 8942 89
* 1 560
+ 8944 5
= 673 8945
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 8943 8950
imp 8951 89
+ 6783 1
* 3074 261
s 8954
= 8953 8955
imp 8956 89
all 8957
imp 8958 89
* 1 8955
+ 8960 6782
= 673 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8959 8966
imp 8967 89
imp 8952 8968
imp 8939 8969
* 401 673
s 8971
= 3337 8972
imp 8973 89
all 8974
imp 8975 89
* 1 8972
+ 8977 3335
= 680 8978
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
imp 8976 8983
imp 8984 89
imp 689 8985
imp 4473 8986
all 8987
spec 8988 5 4045
spec 8970 1 8989
= 2275 1296
imp 8991 89
all 8992
imp 8993 89
= 752 777
imp 8995 89
all 8996
imp 8997 89
= 5528 5
imp 8999 89
all 9000
imp 9001 89
= 752 5
imp 9003 89
all 9004
imp 9005 89
imp 9002 9006
imp 8998 9007
= 260 17
imp 9009 89
all 9010
imp 9011 89
imp 123 4327
imp 9012 9013
all 9014
spec 140 6 4045
spec 9015 673 9016
spec 9008 876 9017
mp 1011 9018 4045
spec 117 673 4045
mp 8994 9019 9020
mp 7643 8990 9021
mp 834 9022 4045
intro 9023
intro 9024
gen 9025
gen 9026
mp 8928 4045 9027
mp 8823 9028 4045
intro 9029
mp 8930 8935 9030
intro 9031
mp 8933 8934 9032
intro 9033
mp 8893 8894 9034
intro 9035
mp 5604 4045 9036
+ 1032 1
* 7647 17
s 9039
= 9038 9040
imp 9041 89
all 9042
imp 9043 89
* 1 9040
+ 9045 1031
= 127 9046
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 9044 9051
imp 9052 89
= 260 9040
imp 9054 89
all 9055
imp 9056 89
+ 9045 142
= 127 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9057 9063
imp 9064 89
* 3959 127
s 9066
= 3504 9067
imp 9068 89
all 9069
imp 9070 89
* 1 9067
+ 9072 261
= 142 9073
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 9071 9078
imp 9079 89
= 7 9067
imp 9081 89
all 9082
imp 9083 89
+ 9072 5
= 142 9085
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
imp 9084 9090
imp 9091 89
imp 9092 5428
imp 9080 9093
* 4454 142
s 9095
= 184 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 17
= 261 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
= 7 9096
imp 9110 89
all 9111
imp 9112 89
+ 9101 5
= 261 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9113 9119
imp 9120 89
imp 9121 119
imp 9109 9122
all 9123
= 184 560
imp 9125 89
all 9126
imp 9127 89
+ 8944 17
= 673 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 9128 9134
imp 9135 89
imp 8952 119
imp 9136 9137
all 9138
all 9139
= 680 350
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 348 9145
imp 9146 89
= 680 362
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 361 9152
imp 9153 89
imp 9154 119
imp 9147 9155
all 9156
all 9157
all 9158
spec 375 17 4045
spec 9159 5 9160
spec 9140 259 9161
spec 9124 127 9162
spec 9094 270 9163
mp 9065 9164 4045
= 3504 262
imp 9166 89
all 9167
imp 9168 89
= 4251 876
imp 9170 89
all 9171
imp 9172 89
* 876 127
s 9174
= 7 9175
imp 9176 89
all 9177
imp 9178 89
* 1 9175
+ 9180 5
= 142 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 9179 9186
imp 9187 89
+ 1185 1
= 9189 9067
imp 9190 89
all 9191
imp 9192 89
+ 9072 1184
= 142 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 9188 9201
imp 9173 9202
imp 7643 8925
all 9204
spec 9205 142 4045
spec 9203 1 9206
spec 107 259 4045
mp 9169 9207 9208
mp 8823 9209 4045
mp 9053 9165 9210
mp 8803 9037 9211
intro 9212
mp 8806 8847 9213
intro 9214
mp 8846 4045 9215
intro 9216
gen 9217
mp 8825 8839 9218
intro 9219
dne 9220
intro 9221
mp 995 4045 4045
intro 9223
intro 9224
mp 3429 4045 9225
intro 9226
dne 9227
mp 995 9222 9228
intro 9229
mp 3381 4045 4045
intro 9231
intro 9232
mp 3429 4045 9233
intro 9234
dne 9235
mp 3381 9230 9236
intro 9237
mp 3430 4045 4045
intro 9239
intro 9240
mp 3432 4045 9241
intro 9242
dne 9243
mp 3430 9238 9244
intro 9245
mp 393 4045 4045
intro 9247
intro 9248
mp 3432 4045 9249
intro 9250
dne 9251
mp 393 9246 9252
intro 9253
mp 3433 9254 4045
mp 8809 4045 9255
intro 9256
gen 9257
mp 3435 4045 9258
intro 9259
dne 9260
mp 8802 4045 9261
intro 9262
gen 9263
mp 3438 4045 9264
intro 9265
dne 9266
intro 9267
gen 9268
gen 9269
mp 3464 8801 9270
intro 9271
= 17 51
= 260 8896
imp 9274 89
all 9275
imp 9276 89
+ 8901 142
= 127 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 9277 9283
imp 9284 89
= 7 8896
imp 9286 89
all 9287
imp 9288 89
+ 8901 5
= 127 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9289 9295
imp 9296 89
imp 9297 7911
imp 9285 9298
* 51 127
s 9300
= 184 9301
imp 9302 89
all 9303
imp 9304 89
* 1 9301
+ 9306 17
= 142 9307
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 9305 9312
imp 9313 89
= 7 9301
imp 9315 89
all 9316
imp 9317 89
+ 9306 5
= 142 9319
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9318 9324
imp 9325 89
imp 9326 119
imp 9314 9327
all 9328
= 673 350
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 348 9334
imp 9335 89
= 673 362
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 361 9341
imp 9342 89
imp 9343 119
imp 9336 9344
all 9345
all 9346
all 9347
spec 375 5 4045
spec 9348 1 9349
spec 373 0 9350
spec 9329 17 9351
spec 9299 51 9352
mp 967 9353 4045
mp 393 9354 4045
intro 9355
mp 967 4045 4045
intro 9357
intro 9358
mp 3416 4045 9359
intro 9360
dne 9361
mp 967 9356 9362
intro 9363
mp 3353 4045 4045
intro 9365
intro 9366
mp 3416 4045 9367
intro 9368
dne 9369
mp 3353 9364 9370
intro 9371
mp 3417 4045 4045
intro 9373
intro 9374
mp 3419 4045 9375
intro 9376
dne 9377
mp 3417 9372 9378
intro 9379
mp 3419 4045 9249
intro 9381
dne 9382
mp 393 9380 9383
intro 9384
mp 3420 9385 4045
mp 9273 4045 9386
intro 9387
gen 9388
mp 3422 4045 9389
intro 9390
dne 9391
mp 3093 4045 9392
intro 9393
gen 9394
mp 3425 4045 9395
intro 9396
dne 9397
intro 9398
gen 9399
mp 3428 9272 9400
intro 9401
imp 3439 89
all 9403
imp 9404 89
imp 3414 9405
all 9406
imp 3426 89
all 9408
imp 9409 89
ind 3414
spec 9408 51 4045
mp 3364 9412 4045
intro 9413
mp 9410 9411 9414
imp 7674 89
all 9416
imp 9417 89
spec 9416 58 4045
* 262 127
s 9420
+ 9421 1
= 9422 7649
imp 9423 89
all 9424
imp 9425 89
+ 7654 9420
= 17 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9426 9432
imp 9433 89
imp 9434 89
imp 7646 9435
imp 9436 89
imp 9437 89
imp 393 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 3453 9446
spec 3410 5 4045
spec 9447 1 9448
mp 3378 9449 4045
mp 3408 9419 9450
intro 9451
mp 9418 4045 9452
intro 9453
gen 9454
mp 3413 4045 9455
intro 9456
dne 9457
intro 9458
gen 9459
mp 9407 9415 9460
mp 3415 9402 9461
intro 9462
* 262 142
s 9464
+ 9465 1
= 9466 7649
imp 9467 89
all 9468
imp 9469 89
+ 7654 9464
= 17 9471
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 9470 9476
imp 9477 89
imp 9478 89
imp 7646 9479
imp 9480 89
imp 9481 89
imp 393 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
* 876 261
s 9491
+ 9492 1
= 9493 3961
imp 9494 89
all 9495
imp 9496 89
+ 3966 9491
= 17 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9497 9503
imp 9504 89
imp 9505 89
imp 8576 9506
imp 9507 89
imp 9508 89
imp 393 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
= 7 557
imp 9518 89
all 9519
imp 9520 89
* 1 557
+ 9522 5
= 673 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 9521 9528
imp 9529 89
imp 9530 328
imp 3978 9531
all 9532
all 9533
imp 9534 89
imp 9505 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 689 328
imp 4473 9543
all 9544
all 9545
imp 9546 89
imp 4469 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
* 282 17
= 810 779
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 776 9561
imp 9562 89
imp 9563 328
imp 770 9564
all 9565
all 9566
imp 9567 89
imp 766 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
all 9576
all 9577
spec 802 5 4045
spec 9578 1 9579
spec 800 282 9580
spec 9555 9556 9581
* 1296 673
s 9583
+ 9584 1
= 9585 4456
imp 9586 89
all 9587
imp 9588 89
+ 4461 9583
= 17 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 89
imp 8632 9598
imp 9599 89
imp 9600 89
imp 393 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
= 184 3845
imp 9610 89
all 9611
imp 9612 89
imp 9613 3350
all 9614
all 9615
* 3658 680
s 9617
+ 9618 1
s 3658
* 9620 5
s 9621
= 9619 9622
imp 9623 89
all 9624
imp 9625 89
* 1 9622
+ 9627 9617
= 17 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9626 9633
imp 9634 89
imp 9635 89
imp 9616 9636
imp 9637 89
imp 9638 89
imp 393 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
= 127 386
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 384 9652
imp 9653 89
= 261 3342
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 3341 9659
imp 9660 89
imp 8832 9661
imp 4473 9662
all 9663
all 9664
= 127 9590
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9589 9670
imp 9671 89
imp 9672 89
imp 9665 9673
imp 9674 89
imp 9675 89
imp 9654 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
spec 9645 5 4045
spec 9679 1 4045
= 378 9301
imp 9684 89
all 9685
imp 9686 89
+ 9306 51
= 142 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9687 9693
imp 9694 89
= 246 876
imp 9696 89
all 9697
imp 9698 89
= 246 1296
imp 9700 89
all 9701
imp 9702 89
* 51 142
s 9704
= 7 9705
imp 9706 89
all 9707
imp 9708 89
* 1 9705
+ 9710 5
= 261 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9709 9716
imp 9717 89
imp 9718 9297
imp 9703 9719
spec 9533 0 4045
spec 9720 51 9721
spec 250 261 4045
mp 9699 9722 9723
mp 9695 9724 4045
mp 393 4045 9725
= 5 680
imp 9727 89
* 401 261
s 9729
= 3337 9730
imp 9731 89
all 9732
imp 9733 89
* 1 9730
+ 9735 3335
= 673 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 9734 9741
imp 9742 89
+ 401 1
= 9744 3658
imp 9745 89
all 9746
imp 9747 89
= 3075 3623
imp 9749 89
all 9750
imp 9751 89
* 3074 673
s 9753
= 7 9754
imp 9755 89
all 9756
imp 9757 89
* 1 9754
+ 9759 5
= 680 9760
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 9758 9765
imp 9766 89
* 3074 142
s 9768
= 7 9769
imp 9770 89
all 9771
imp 9772 89
* 1 9769
+ 9774 5
= 261 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 9773 9780
imp 9781 89
imp 9767 9782
imp 9752 9783
imp 786 9530
imp 9613 9785
all 9786
spec 9787 6 4045
spec 9784 58 9788
= 3075 6
imp 9790 89
all 9791
imp 9792 89
imp 9006 9793
spec 190 6 4045
spec 9794 680 9795
mp 1180 9796 4045
mp 9748 9789 9797
= 752 810
imp 9799 89
all 9800
imp 9801 89
* 282 673
s 9803
= 7 9804
imp 9805 89
all 9806
imp 9807 89
* 1 9804
+ 9809 5
= 680 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 9808 9815
imp 9816 89
= 8953 9754
imp 9818 89
all 9819
imp 9820 89
+ 9759 6782
= 680 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9828 89
imp 9817 9829
imp 9802 9830
* 401 680
s 9832
= 3337 9833
imp 9834 89
all 9835
imp 9836 89
* 1 9833
+ 9838 3335
= 777 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9837 9844
imp 9845 89
imp 786 9846
imp 3654 9847
all 9848
spec 9849 5 4045
spec 9831 1 9850
mp 1180 9851 4045
all 9787
= 184 4538
imp 9854 89
all 9855
imp 9856 89
imp 9857 820
all 9858
all 9859
= 752 3623
imp 9861 89
all 9862
imp 9863 89
imp 369 9817
imp 9864 9865
imp 9860 9866
= 184 3542
imp 9868 89
all 9869
imp 9870 89
* 183 810
s 9872
= 7 9873
imp 9874 89
all 9875
imp 9876 89
* 1 9873
+ 9878 5
= 1249 9879
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
imp 9877 9884
imp 9885 89
imp 9886 786
imp 9871 9887
all 9888
all 9889
imp 9530 786
imp 9613 9891
imp 9890 9892
all 9893
* 183 1249
s 9895
= 7 9896
imp 9897 89
all 9898
imp 9899 89
* 1 9896
+ 9901 5
= 1511 9902
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 9900 9907
imp 9908 89
imp 9909 819
imp 672 9910
all 9911
all 9912
imp 689 819
imp 827 9914
imp 9913 9915
all 9916
all 9917
* 183 1511
s 9919
= 7 9920
imp 9921 89
all 9922
imp 9923 89
* 1 9920
+ 9925 5
= 2282 9926
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 9924 9931
imp 9932 89
= 1249 682
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 679 9938
imp 9939 89
imp 9933 9940
imp 672 9941
all 9942
all 9943
= 777 730
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 728 9949
imp 9950 89
imp 9951 9886
imp 827 9952
imp 9944 9953
all 9954
all 9955
all 9956
* 183 2282
s 9958
= 7 9959
imp 9960 89
all 9961
imp 9962 89
* 1 9959
+ 9964 5
= 3505 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
imp 9963 9970
imp 9971 89
imp 9972 689
imp 672 9973
all 9974
all 9975
imp 834 9909
imp 827 9977
imp 9976 9978
all 9979
all 9980
all 9981
all 9982
= 3534 812
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 809 9988
imp 9989 89
imp 9990 689
imp 672 9991
all 9992
all 9993
= 2282 682
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 679 9999
imp 10000 89
imp 834 10001
imp 827 10002
imp 9994 10003
all 10004
all 10005
all 10006
all 10007
all 10008
spec 843 261 4045
spec 10009 142 10010
spec 9983 127 10011
spec 9957 17 10012
spec 9918 1296 10013
spec 9894 5 10014
spec 9867 1 10015
mp 9853 10016 4045
mp 3978 10017 4045
mp 328 10018 4045
mp 9530 9852 10019
mp 9743 9798 10020
intro 10021
= 25 777
imp 10023 89
all 10024
imp 10025 89
imp 2075 9006
imp 136 10027
spec 225 5 4045
spec 10028 680 10029
= 752 6
imp 10031 89
all 10032
imp 10033 89
imp 10034 136
spec 464 5 4045
spec 10035 680 10036
mp 3978 10037 4045
mp 10026 10030 10038
mp 9728 10039 4045
mp 1180 10022 10040
mp 3349 4045 10041
intro 10042
* 6 17
s 10044
+ 10045 1
s 6
* 10047 142
s 10048
= 10046 10049
imp 10050 89
all 10051
imp 10052 89
* 1 10049
+ 10054 10044
= 261 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 10053 10060
imp 10061 89
subst 1687 5 680 4045 4677
+ 3625 1
s 3623
* 10065 142
s 10066
= 10064 10067
imp 10068 89
all 10069
imp 10070 89
* 1 10067
+ 10072 3624
= 261 10073
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10071 10078
imp 10079 89
* 3658 127
s 10081
= 7 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 5
= 142 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
= 3484 10082
imp 10096 89
all 10097
imp 10098 89
+ 10087 680
= 142 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10099 10105
imp 10106 89
* 3623 142
s 10108
= 4764 10109
imp 10110 89
all 10111
imp 10112 89
* 1 10109
+ 10114 777
= 261 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10113 10120
imp 10121 89
= 7 10109
imp 10123 89
all 10124
imp 10125 89
+ 10114 5
= 261 10127
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
imp 10126 10132
imp 10133 89
imp 10134 8231
imp 10122 10135
* 3845 261
s 10137
= 184 10138
imp 10139 89
all 10140
imp 10141 89
* 1 10138
+ 10143 17
= 673 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10142 10149
imp 10150 89
= 7 10138
imp 10152 89
all 10153
imp 10154 89
+ 10143 5
= 673 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10155 10161
imp 10162 89
imp 10163 119
imp 10151 10164
all 10165
= 184 9804
imp 10167 89
all 10168
imp 10169 89
+ 9809 17
= 680 10171
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 10170 10176
imp 10177 89
imp 9817 119
imp 10178 10179
all 10180
all 10181
= 777 350
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 348 10187
imp 10188 89
= 777 362
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 361 10194
imp 10195 89
imp 10196 119
imp 10189 10197
all 10198
all 10199
all 10200
spec 375 127 4045
spec 10201 17 10202
spec 10182 680 10203
spec 10166 673 10204
spec 10136 1 10205
* 3658 261
s 10207
= 3484 10208
imp 10209 89
all 10210
imp 10211 89
* 1 10208
+ 10213 680
= 673 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
imp 10212 10219
imp 10220 89
= 4764 3658
imp 10222 89
all 10223
imp 10224 89
= 4866 3623
imp 10226 89
all 10227
imp 10228 89
* 3623 673
s 10230
= 7 10231
imp 10232 89
all 10233
imp 10234 89
* 1 10231
+ 10236 5
= 680 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10235 10242
imp 10243 89
imp 10244 10134
imp 10229 10245
spec 9787 680 4045
spec 10246 673 10247
spec 107 1296 4045
mp 10225 10248 10249
mp 10221 10250 4045
mp 10107 10206 10251
= 184 601
imp 10253 89
all 10254
imp 10255 89
* 1 601
+ 10257 17
= 261 10258
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 10256 10263
imp 10264 89
subst 10265 5 680 4045 4045
mp 10095 10252 10266
subst 10080 673 1 10267 4045
subst 10062 680 5 10063 10268
mp 3349 4045 10269
intro 10270
mp 9728 10043 10271
intro 10272
dne 10273
intro 10274
intro 10275
gen 10276
gen 10277
mp 8576 4045 10278
mp 9505 10279 4045
intro 10280
mp 9508 9726 10281
intro 10282
mp 9511 9683 10283
intro 10284
mp 9681 9682 10285
intro 10286
intro 10287
mp 9534 4045 4045
intro 10289
intro 10290
mp 9536 4045 10291
intro 10292
dne 10293
mp 9534 10288 10294
intro 10295
mp 9505 4045 4045
intro 10297
intro 10298
mp 9536 4045 10299
intro 10300
dne 10301
mp 9505 10296 10302
intro 10303
mp 9537 10304 4045
mp 9647 4045 10305
intro 10306
gen 10307
mp 9539 4045 10308
intro 10309
dne 10310
mp 9609 4045 10311
intro 10312
gen 10313
mp 9542 9582 10314
intro 10315
dne 10316
intro 10317
mp 766 4045 4045
intro 10319
intro 10320
mp 3368 4045 10321
intro 10322
dne 10323
mp 766 10318 10324
intro 10325
mp 3367 4045 4045
intro 10327
intro 10328
mp 3368 4045 10329
intro 10330
dne 10331
mp 3367 10326 10332
intro 10333
mp 3369 4045 4045
intro 10335
intro 10336
mp 3371 4045 10337
intro 10338
dne 10339
mp 3369 10334 10340
intro 10341
mp 3371 4045 9249
intro 10343
dne 10344
mp 393 10342 10345
intro 10346
mp 3372 10347 4045
mp 9517 4045 10348
intro 10349
gen 10350
mp 3374 4045 10351
intro 10352
dne 10353
mp 9490 4045 10354
intro 10355
gen 10356
mp 3377 4045 10357
intro 10358
dne 10359
intro 10360
gen 10361
gen 10362
mp 3411 9463 10363
intro 10364
= 51 386
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 384 10370
imp 10371 89
= 51 321
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 319 10377
imp 10378 89
= 51 3342
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 3341 10384
imp 10385 89
imp 10379 10386
imp 397 10387
all 10388
all 10389
imp 10372 89
imp 10390 10391
imp 10392 89
imp 10393 89
imp 10372 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
spec 3362 51 4045
s 3030
= 378 10401
imp 10402 89
all 10403
imp 10404 89
* 1 10401
+ 10406 51
= 51 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10405 10412
imp 10413 89
* 183 51
s 10415
= 7 10416
imp 10417 89
all 10418
imp 10419 89
* 1 10416
+ 10421 5
= 51 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10420 10427
imp 10428 89
* 401 51
s 10430
= 3337 10431
imp 10432 89
all 10433
imp 10434 89
* 1 10431
+ 10436 3335
= 51 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10435 10442
imp 10443 89
imp 10429 10444
imp 397 10445
all 10446
all 10447
imp 10414 89
imp 10448 10449
imp 10450 89
imp 10451 89
imp 10414 10452
imp 10453 89
spec 10397 51 4045
+ 377 0
= 10456 10401
spec 10403 0 4045
= 10456 1
+ 51 51
= 1 10401
= 10401 1
= 1 10460
= 10460 1
+ 51 0
s 10465
= 10466 208
add0 51
law 10468
refl 10466
law 10470
subst 10467 10465 51 10469 10471
addS 51 0
law 10473
subst 10464 10466 377 10472 10474
refl 10460
law 10476
subst 10463 10460 377 10475 10477
= 10401 208
spec 56 51 4045
refl 10401
law 10481
subst 10479 3030 51 10480 10482
subst 10462 377 10460 10478 10483
subst 10461 10401 10460 10484 10482
+ 10460 0
add0 10460
law 10487
+ 1 0
= 10456 10489
refl 10456
law 10491
subst 10490 377 10460 10478 10492
subst 10459 10486 10460 10488 10493
subst 10459 10460 10401 10485 10494
mp 10457 10458 10495
intro 10496
mp 10405 4045 10497
* 0 10401
+ 10499 51
= 51 10500
spec 10409 0 4045
= 1 10500
= 10500 1
+ 0 51
spec 3 51 4045
+ 1 51
= 10500 10507
= 10499 1
* 0 10460
spec 49 10460 4045
= 10499 48
refl 10499
law 10513
subst 10512 10401 10460 10484 10514
subst 10509 10510 0 10511 10515
refl 10500
law 10517
subst 10508 10499 0 10516 10518
subst 10504 10505 51 10506 10519
subst 10503 10500 51 10520 10518
mp 10501 10502 10521
intro 10522
mp 10411 10498 10523
intro 10524
mp 10414 4045 10525
= 184 17
imp 10527 89
all 10528
imp 10529 89
spec 196 5 4045
= 2 17
imp 10532 89
all 10533
imp 10534 89
= 752 0
imp 10536 89
all 10537
imp 10538 89
imp 112 9006
imp 10539 10540
spec 9015 0 9016
spec 10541 5 10542
mp 397 10543 4045
spec 112 5 4045
mp 10535 10544 10545
mp 10530 10531 10546
intro 10547
dne 10548
intro 10549
intro 10550
gen 10551
gen 10552
mp 10448 4045 10553
mp 10414 10554 10525
intro 10555
mp 10451 10526 10556
intro 10557
mp 10454 10455 10558
intro 10559
mp 10399 10400 10560
intro 10561
mp 3364 10365 10562
intro 10563
imp 2972 2856
imp 1714 10565
all 10566
all 10567
all 10568
imp 4136 1233
imp 1727 4139
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 4145 1433
imp 1427 10576
imp 10577 89
imp 10575 10578
imp 10579 89
imp 10580 89
imp 10570 10581
imp 10582 89
imp 10583 89
imp 1715 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 1714 10589
imp 10590 1750
imp 10591 89
imp 10592 2856
imp 1714 10593
all 10594
all 10595
all 10596
imp 10597 7911
imp 207 10598
imp 1387 10599
spec 3299 17 4045
spec 10600 1 10601
mp 1234 10602 4045
mp 207 10603 4045
imp 2058 89
imp 4136 1350
imp 1323 4139
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 4145 1288
imp 1248 10612
imp 10613 89
imp 10611 10614
imp 10615 89
imp 10616 89
imp 10606 10617
imp 10618 89
imp 10619 89
imp 2762 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 2626 10625
imp 10626 2784
imp 10627 89
imp 1279 2479
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 2770
imp 10634 89
imp 10635 89
imp 3301 10636
imp 10637 89
imp 10638 89
imp 2677 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 2626 10644
imp 10645 2700
imp 10646 89
= 260 673
imp 10648 89
all 10649
imp 10650 89
imp 10651 1687
= 1503 142
imp 10653 89
all 10654
imp 10655 89
imp 10656 206
imp 10657 89
imp 10652 10658
imp 10659 89
imp 10647 10660
imp 10628 10661
imp 2626 10662
imp 1507 1233
imp 1180 1527
all 10665
all 10666
imp 10667 1367
imp 10668 89
imp 10669 89
imp 393 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 3982
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 3988 1598
imp 1552 10684
imp 10685 89
imp 10683 10686
imp 10687 89
imp 10688 89
imp 3980 10689
imp 10690 89
imp 10691 89
imp 10664 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 2635 10697
imp 2661 1415
imp 10699 89
imp 10698 10700
imp 10701 89
imp 1586 2639
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 2648
imp 10708 89
imp 10709 89
imp 4054 10710
imp 10711 89
imp 10712 89
imp 1571 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 2635 10718
imp 10719 3948
imp 10720 89
= 3504 680
imp 10722 89
all 10723
imp 10724 89
imp 10725 2585
= 2275 261
imp 10727 89
all 10728
imp 10729 89
imp 10730 206
imp 10731 89
imp 10726 10732
imp 10733 89
imp 10721 10734
imp 10702 10735
imp 2635 10736
all 10737
imp 1727 2865
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 2871 1433
imp 1427 10744
imp 10745 89
imp 10743 10746
imp 10747 89
imp 10748 89
imp 2863 10749
imp 10750 89
imp 10751 89
imp 1715 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 1714 10757
imp 10758 1750
imp 10759 89
imp 1224 4139
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 10578
imp 10766 89
imp 10767 89
imp 4137 10768
imp 10769 89
imp 10770 89
imp 1416 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 1714 10776
imp 10777 2853
imp 10778 89
imp 8998 2585
= 5528 127
imp 10781 89
all 10782
imp 10783 89
imp 10784 206
imp 10785 89
imp 10780 10786
imp 10787 89
imp 10779 10788
imp 10760 10789
imp 1714 10790
all 10791
all 10792
spec 10793 17 4045
spec 10738 5 10794
spec 10663 1 10795
mp 1714 10796 4045
mp 2972 10797 4045
mp 2855 10798 4045
mp 2978 4045 4045
intro 10800
intro 10801
mp 2980 10799 10802
intro 10803
dne 10804
imp 4327 89
imp 10806 544
spec 3040 17 4045
spec 10807 142 10808
mp 10605 10809 4045
mp 2977 10805 10810
subst 2585 1 0 10811 8558
imp 1279 4139
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 10614
imp 10818 89
imp 10819 89
imp 4137 10820
imp 10821 89
imp 10822 89
imp 2677 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 2626 10828
imp 10829 2700
imp 10830 89
imp 10831 206
imp 10656 10832
imp 2626 10833
= 2275 17
imp 10835 89
all 10836
imp 10837 89
imp 10838 5252
imp 1693 10839
all 10840
spec 10841 17 4045
spec 10834 5 10842
mp 1714 10843 4045
mp 2977 10844 10810
mp 2972 10845 4045
subst 2074 0 1 10812 10846
mp 119 4045 10847
intro 10848
mp 2973 4045 4045
intro 10850
intro 10851
mp 2980 10799 10852
intro 10853
dne 10854
mp 2058 10855 4045
subst 2585 1 5 10856 8558
mp 119 4045 10857
intro 10858
mp 10605 10849 10859
intro 10860
dne 10861
intro 10862
intro 10863
intro 10864
gen 10865
gen 10866
gen 10867
mp 10569 10604 10868
intro 10869
mp 2987 4045 4045
intro 10871
intro 10872
mp 2989 4045 10873
intro 10874
dne 10875
mp 2987 10870 10876
intro 10877
mp 207 4045 4045
intro 10879
intro 10880
mp 2989 4045 10881
intro 10882
dne 10883
mp 207 10878 10884
intro 10885
= 752 673
imp 10887 89
all 10888
imp 10889 89
imp 10890 2585
= 1503 127
imp 10892 89
all 10893
imp 10894 89
imp 10895 206
imp 10896 89
imp 10891 10897
imp 10898 89
imp 2855 10899
imp 10592 10900
imp 1714 10901
all 10902
all 10903
all 10904
imp 10905 89
imp 207 10906
imp 10907 89
imp 4132 10908
imp 1727 3982
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 3988 1433
imp 1427 10915
imp 10916 89
imp 10914 10917
imp 10918 89
imp 10919 89
imp 3980 10920
imp 10921 89
imp 10922 89
imp 1715 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 1714 10928
imp 10929 1750
imp 10930 89
imp 10931 2982
imp 1714 10932
all 10933
all 10934
all 10935
imp 10936 89
imp 207 10937
imp 10938 89
imp 4218 10939
all 10940
spec 2993 17 4045
spec 10941 5 10942
spec 10909 1 10943
mp 2949 10944 4045
mp 2990 10886 10945
subst 1708 17 1 10946 7562
intro 10947
intro 10948
intro 10949
gen 10950
gen 10951
gen 10952
mp 3334 10564 10953
intro 10954
imp 255 3299
all 10956
all 10957
= 7 6
imp 10959 89
all 10960
imp 10961 89
= 7 183
imp 10963 89
all 10964
imp 10965 89
imp 10966 3299
spec 10957 208 4045
spec 10967 1 10968
spec 107 208 4045
mp 10962 10969 10970
gen 10971
intro 10972
all 10967
imp 10957 10974
all 10975
= 7 0
imp 10977 89
all 10978
imp 10979 89
imp 10980 3299
all 10981
ind 10957
spec 196 1 4045
imp 112 201
imp 397 10985
imp 123 9006
imp 3703 10987
all 10988
spec 140 208 4045
spec 10989 0 10990
spec 10986 1 10991
mp 10980 10992 4045
spec 112 1 4045
mp 112 10993 10994
mp 195 10984 10995
intro 10996
dne 10997
intro 10998
gen 10999
mp 10982 10983 11000
imp 2591 3153
imp 11002 89
imp 11003 89
all 11004
spec 3182 5 4045
mp 3094 11006 4045
= 142 127
= 529 1
= 529 450
imp 10569 2074
imp 207 11011
imp 1234 11012
= 7 673
imp 11014 89
all 11015
imp 11016 89
imp 11017 3299
spec 11018 5 4045
+ 8896 1
= 11020 261
imp 11021 89
all 11022
imp 11023 89
= 184 8896
imp 11025 89
all 11026
imp 11027 89
= 752 9301
imp 11029 89
all 11030
imp 11031 89
+ 9301 1
= 11033 5
imp 11034 89
all 11035
imp 11036 89
imp 11037 9006
imp 11032 11038
spec 9015 380 9016
spec 11039 142 11040
= 6 380
imp 7239 9006
spec 125 6 4045
spec 11043 380 11044
= 1 8896
= 8896 1
= 8896 208
spec 56 5 4045
refl 380
law 11050
subst 11048 379 5 11049 11051
subst 11047 6 7240 7261 11052
subst 11047 7240 7216 7243 11053
subst 11046 380 7216 11054 11051
subst 7239 7216 380 11055 7262
mp 11042 11045 11056
mp 11028 11041 11057
= 2028 261
imp 11059 89
all 11060
imp 11061 89
= 11020 529
imp 11063 89
all 11064
imp 11065 89
= 11033 2059
imp 11067 89
all 11068
imp 11069 89
+ 2059 1
= 11071 5
imp 11072 89
all 11073
imp 11074 89
imp 11075 11037
imp 11070 11076
+ 9705 1
= 11078 17
imp 11079 89
all 11080
imp 11081 89
= 11078 5
imp 11083 89
all 11084
imp 11085 89
imp 123 11086
imp 11082 11087
all 11088
spec 140 380 4045
spec 11089 69 11090
spec 11077 142 11091
= 25 17
imp 11093 89
all 11094
imp 11095 89
= 11033 1965
imp 11097 89
all 11098
imp 11099 89
imp 136 11100
imp 654 11101
imp 1427 11102
= 11020 1933
imp 11104 89
all 11105
imp 11106 89
imp 123 11107
imp 437 11108
imp 1248 11109
all 11110
= 11020 163
imp 11112 89
all 11113
imp 11114 89
imp 123 11115
imp 437 11116
imp 1480 11117
all 11118
all 11119
spec 1773 51 4045
spec 11120 17 11121
spec 11111 5 11122
spec 11103 5 11123
mp 1480 4045 4045
intro 11125
intro 11126
mp 1713 4045 11127
intro 11128
dne 11129
mp 1480 11124 11130
imp 4518 89
spec 7872 5 7873
mp 10535 11133 10545
= 450 0
mul0 17
law 11136
subst 11135 0 5 4678 11137
= 1 529
refl 69
law 11140
subst 11139 69 142 4045 11141
subst 8359 69 0 11138 11142
mp 1509 4045 11143
intro 11144
subst 206 0 5 4045 8104
mp 1415 11145 11146
intro 11147
mp 11132 11134 11148
mp 437 11131 11149
spec 107 5 4045
mp 11096 11150 11151
mp 11066 11092 11152
= 69 142
imp 11009 11075
spec 125 69 4045
spec 11155 142 11156
mp 11154 11157 4045
mp 11062 11153 11158
mp 11024 11058 11159
mp 672 11019 11160
spec 11013 1 11161
mp 2454 11162 11145
subst 2585 1 0 4045 8558
subst 11135 0 1 11164 11137
= 1 163
refl 70
law 11167
subst 11166 70 127 4045 11168
subst 5428 70 0 11165 11169
mp 1350 4045 11170
intro 11171
mp 207 11163 11172
imp 10831 89
all 11174
imp 5251 89
all 11176
imp 11177 89
spec 1808 261 4045
spec 11178 17 11179
imp 4082 1415
imp 1586 4085
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 4091 1598
imp 1552 11187
imp 11188 89
imp 11186 11189
imp 11190 89
imp 11191 89
imp 11181 11192
imp 11193 89
imp 11194 89
imp 1571 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 2635 11200
imp 11201 3948
imp 11202 89
imp 11203 89
all 11204
imp 4168 1415
imp 1057 4171
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 4177 1482
imp 1480 11212
imp 11213 89
imp 11211 11214
imp 11215 89
imp 11216 89
imp 11206 11217
imp 11218 89
imp 11219 89
imp 1467 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 1693 11225
imp 11226 1697
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
spec 1808 777 4045
spec 11231 127 11232
imp 2513 4085
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 4091 2361
imp 2261 11239
imp 11240 89
imp 11238 11241
imp 11242 89
imp 11243 89
imp 11181 11244
imp 11245 89
imp 11246 89
imp 2499 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 2553 11252
imp 11253 2567
imp 11254 89
imp 11255 89
all 11256
spec 11231 142 11232
+ 17 127
= 7153 11259
= 7370 7173
= 261 142
imp 11261 11262
+ 1 673
= 11264 13
= 673 5
imp 11265 11266
all 11267
spec 46 142 4045
spec 11268 127 11269
spec 11263 17 11270
= 7282 1
imp 2279 1509
imp 4136 1509
imp 3654 2298
all 11275
all 11276
imp 11277 5021
imp 11278 89
imp 11279 89
imp 393 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 4139
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 4145 2361
imp 2261 11294
imp 11295 89
imp 11293 11296
imp 11297 89
imp 11298 89
imp 11274 11299
imp 11300 89
imp 11301 89
imp 11273 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 2553 11307
imp 2555 1350
imp 11309 89
imp 11308 11310
imp 11311 89
imp 2862 1350
imp 2312 2865
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 2871 2361
imp 2261 11319
imp 11320 89
imp 11318 11321
imp 11322 89
imp 11323 89
imp 11313 11324
imp 11325 89
imp 11326 89
imp 2280 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 2553 11332
imp 11333 2557
imp 11334 89
* 810 680
= 11336 0
imp 11337 1415
* 1249 777
= 64 11339
imp 11340 89
imp 2513 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11337 89
imp 11347 2361
imp 2261 11348
imp 11349 89
imp 11346 11350
imp 11351 89
imp 11352 89
imp 11338 11353
imp 11354 89
imp 11355 89
imp 2499 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 2553 11361
imp 11362 2567
imp 11363 89
= 5528 51
imp 11365 89
all 11366
imp 11367 89
imp 11368 1233
= 11339 0
imp 11370 1233
* 5 3505
s 11372
+ 11373 1
= 11374 403
imp 11375 89
all 11376
imp 11377 89
+ 408 11372
= 142 11379
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 11378 11384
imp 11385 89
imp 328 11386
imp 1180 11387
all 11388
all 11389
imp 11390 1367
imp 11391 89
imp 11392 89
imp 393 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
* 1511 810
= 64 11402
imp 11403 89
imp 11401 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
= 378 777
imp 11410 89
all 11411
imp 11412 89
imp 11370 89
* 777 1
= 11415 5
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 11414 11420
imp 11413 11421
imp 11422 89
imp 11409 11423
imp 11424 89
imp 11425 89
imp 11371 11426
imp 11427 89
imp 11428 89
imp 11369 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 2272 11434
imp 2272 89
imp 11436 1415
imp 11437 89
imp 11435 11438
imp 11439 89
imp 11368 1509
imp 4082 1509
imp 3654 11387
all 11443
all 11444
imp 11445 5021
imp 11446 89
imp 11447 89
imp 393 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11456 4085
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 4091 11420
imp 11413 11462
imp 11463 89
imp 11461 11464
imp 11465 89
imp 11466 89
imp 11442 11467
imp 11468 89
imp 11469 89
imp 11441 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 2272 11475
imp 11436 1350
imp 11477 89
imp 11476 11478
imp 11479 89
imp 11368 1415
imp 1011 11387
all 11482
all 11483
imp 11484 1046
imp 11485 89
imp 11486 89
imp 393 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 3982
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 3988 11420
imp 11413 11501
imp 11502 89
imp 11500 11503
imp 11504 89
imp 11505 89
imp 5229 11506
imp 11507 89
imp 11508 89
imp 11481 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 2272 11514
imp 11436 206
imp 11516 89
imp 11515 11517
imp 11518 89
= 5 128
imp 11519 11520
imp 11480 11521
imp 11440 11522
= 59 810
imp 11524 89
all 11525
imp 11526 89
= 1 777
imp 1686 11528
imp 11527 11529
all 11530
imp 11531 89
imp 11413 11532
imp 11533 89
= 5266 51
imp 11535 89
all 11536
imp 11537 89
imp 11538 1350
= 11402 0
imp 11540 1350
* 5 3534
s 11542
+ 11543 1
= 11544 403
imp 11545 89
all 11546
imp 11547 89
+ 408 11542
= 142 11549
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
imp 11548 11554
imp 11555 89
imp 328 11556
imp 1292 11557
all 11558
all 11559
imp 11560 1312
imp 11561 89
imp 11562 89
imp 393 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
* 2282 1249
= 64 11572
imp 11573 89
imp 11571 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11540 89
= 5222 5
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11580 11585
imp 5042 11586
imp 11587 89
imp 11579 11588
imp 11589 89
imp 11590 89
imp 11541 11591
imp 11592 89
imp 11593 89
imp 11539 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 11534 11599
imp 11534 89
imp 11601 1233
imp 11602 89
imp 11600 11603
imp 11604 89
imp 11538 1233
imp 1180 11557
all 11607
all 11608
imp 11609 1367
imp 11610 89
imp 11611 89
imp 393 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 4171
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 4177 11585
imp 5042 11626
imp 11627 89
imp 11625 11628
imp 11629 89
imp 11630 89
imp 4169 11631
imp 11632 89
imp 11633 89
imp 11606 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11534 11639
imp 11601 1415
imp 11641 89
imp 11640 11642
imp 11643 89
imp 11538 1415
imp 2862 1415
imp 1011 11557
all 11647
all 11648
imp 11649 1046
imp 11650 89
imp 11651 89
imp 393 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 11660 2865
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 2871 11585
imp 5042 11666
imp 11667 89
imp 11665 11668
imp 11669 89
imp 11670 89
imp 11646 11671
imp 11672 89
imp 11673 89
imp 11645 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11534 11679
imp 11601 206
imp 11681 89
imp 11680 11682
imp 11683 89
imp 11684 2530
imp 11644 11685
imp 11605 11686
all 11687
imp 5058 1350
= 11572 0
imp 11690 1350
imp 1292 5076
all 11692
all 11693
imp 11694 1312
imp 11695 89
imp 11696 89
imp 393 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
* 3505 1511
= 64 11706
imp 11707 89
imp 11705 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11690 89
imp 11714 5118
imp 5112 11715
imp 11716 89
imp 11713 11717
imp 11718 89
imp 11719 89
imp 11691 11720
imp 11721 89
imp 11722 89
imp 11689 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 5053 11728
imp 5134 1233
imp 11730 89
imp 11729 11731
imp 11732 89
imp 5058 1233
= 2282 0
imp 11735 1233
imp 1180 5076
all 11737
all 11738
imp 11739 1367
imp 11740 89
imp 11741 89
imp 393 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
= 64 3505
imp 11751 89
imp 11750 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11735 89
imp 11758 5118
imp 5112 11759
imp 11760 89
imp 11757 11761
imp 11762 89
imp 11763 89
imp 11736 11764
imp 11765 89
imp 11766 89
imp 11734 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 5053 11772
imp 5134 1415
imp 11774 89
imp 11773 11775
imp 11776 89
imp 5058 1415
imp 1011 5076
all 11779
all 11780
imp 11781 1046
imp 11782 89
imp 11783 89
imp 393 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 4085
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
imp 4091 5118
imp 5112 11798
imp 11799 89
imp 11797 11800
imp 11801 89
imp 11802 89
imp 11181 11803
imp 11804 89
imp 11805 89
imp 11778 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 5053 11811
imp 5134 206
imp 11813 89
imp 11812 11814
imp 11815 89
imp 11816 2530
imp 11777 11817
imp 11733 11818
all 11819
all 11820
imp 5154 1350
* 3505 142
= 11823 0
imp 11824 1350
imp 1292 5171
all 11826
all 11827
imp 11828 1312
imp 11829 89
imp 11830 89
imp 393 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
* 3534 261
= 64 11840
imp 11841 89
imp 11839 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 11824 89
imp 11848 5200
imp 5194 11849
imp 11850 89
imp 11847 11851
imp 11852 89
imp 11853 89
imp 11825 11854
imp 11855 89
imp 11856 89
imp 11822 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 5149 11862
imp 5216 1233
imp 11864 89
imp 11863 11865
imp 11866 89
imp 5154 1233
= 3505 0
imp 11869 1233
imp 1180 5171
all 11871
all 11872
imp 11873 1367
imp 11874 89
imp 11875 89
imp 393 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
= 64 3534
imp 11885 89
imp 11884 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11869 89
imp 11892 5200
imp 5194 11893
imp 11894 89
imp 11891 11895
imp 11896 89
imp 11897 89
imp 11870 11898
imp 11899 89
imp 11900 89
imp 11868 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 5149 11906
imp 5216 1415
imp 11908 89
imp 11907 11909
imp 11910 89
imp 5185 1588
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 1553 5200
imp 5194 11917
imp 11918 89
imp 11916 11919
imp 11920 89
imp 11921 89
imp 1572 11922
imp 11923 89
imp 11924 89
imp 5155 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 5149 11930
imp 11931 5218
imp 11932 89
imp 11933 2530
imp 11911 11934
imp 11867 11935
all 11936
all 11937
all 11938
imp 207 11939
imp 2871 11940
= 59 2282
imp 11942 89
all 11943
imp 11944 89
= 1 1511
imp 1686 11946
imp 11945 11947
all 11948
imp 11949 89
imp 5194 11950
imp 11951 89
= 5960 51
imp 11953 89
all 11954
imp 11955 89
imp 11956 1350
* 5 4877
s 11958
+ 11959 1
= 11960 403
imp 11961 89
all 11962
imp 11963 89
+ 408 11958
= 142 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11964 11970
imp 11971 89
imp 328 11972
imp 1292 11973
all 11974
all 11975
imp 11976 1312
imp 11977 89
imp 11978 89
imp 393 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 2457
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
= 378 2282
imp 11993 89
all 11994
imp 11995 89
* 2282 1
= 11997 5
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 2425 12002
imp 11996 12003
imp 12004 89
imp 11992 12005
imp 12006 89
imp 12007 89
imp 2455 12008
imp 12009 89
imp 12010 89
imp 11957 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 11952 12016
imp 11952 89
imp 12018 1233
imp 12019 89
imp 12017 12020
imp 12021 89
imp 11956 1233
imp 1180 11973
all 12024
all 12025
imp 12026 1367
imp 12027 89
imp 12028 89
imp 393 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 2479
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 2274 12002
imp 11996 12043
imp 12044 89
imp 12042 12045
imp 12046 89
imp 12047 89
imp 2477 12048
imp 12049 89
imp 12050 89
imp 12023 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 11952 12056
imp 12018 1415
imp 12058 89
imp 12057 12059
imp 12060 89
imp 11956 1415
imp 1011 11973
all 12063
all 12064
imp 12065 1046
imp 12066 89
imp 12067 89
imp 393 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 1588
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 1553 12002
imp 11996 12082
imp 12083 89
imp 12081 12084
imp 12085 89
imp 12086 89
imp 1572 12087
imp 12088 89
imp 12089 89
imp 12062 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 11952 12095
imp 12018 206
imp 12097 89
imp 12096 12098
imp 12099 89
imp 12100 2530
imp 12061 12101
imp 12022 12102
all 12103
all 12104
all 12105
imp 207 12106
imp 2454 12107
all 12108
spec 2579 261 4045
spec 12109 777 12110
spec 11941 673 12111
= 0 777
= 246 810
imp 12114 89
all 12115
imp 12116 89
spec 4521 777 4522
spec 6484 777 6489
mp 6482 12119 6491
mp 5042 4045 4045
intro 12121
intro 12122
mp 5052 4045 12123
intro 12124
dne 12125
mp 5042 12120 12126
mp 12117 12118 12127
refl 777
law 12129
subst 5047 777 0 4045 12130
mp 12113 12128 12131
intro 12132
mp 3988 12112 12133
= 1249 1
* 777 673
= 5222 0
subst 2266 673 0 4045 8267
mul0 777
law 12139
subst 12137 0 673 12138 12140
= 1 11336
refl 12136
law 12143
subst 12142 12136 810 4045 12144
subst 12135 12136 0 12141 12145
mp 2862 4045 12146
intro 12147
mp 2645 12134 12148
spec 11821 1 12149
spec 11688 17 12150
spec 11523 127 12151
imp 11401 4382
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 2454 11420
imp 11413 12158
imp 12159 89
imp 12157 12160
imp 12161 89
imp 12162 89
imp 4380 12163
imp 12164 89
imp 12165 89
imp 11369 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 2272 12171
imp 12172 11438
imp 12173 89
subst 12174 810 12136 12145 4045
mp 11364 12152 12175
mp 11335 12176 4045
mp 11312 12177 4045
imp 2351 4171
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 4177 2361
imp 2261 12184
imp 12185 89
imp 12183 12186
imp 12187 89
imp 12188 89
imp 4169 12189
imp 12190 89
imp 12191 89
imp 2337 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 2553 12197
imp 12198 2562
imp 12199 89
imp 11368 1350
imp 11735 1350
imp 1292 11387
all 12203
all 12204
imp 12205 1312
imp 12206 89
imp 12207 89
imp 393 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 11752
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 11758 11420
imp 11413 12222
imp 12223 89
imp 12221 12224
imp 12225 89
imp 12226 89
imp 12202 12227
imp 12228 89
imp 12229 89
imp 12201 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 2272 12235
imp 11436 1233
imp 12237 89
imp 12236 12238
imp 12239 89
imp 11495 4171
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 4177 11420
imp 11413 12246
imp 12247 89
imp 12245 12248
imp 12249 89
imp 12250 89
imp 11206 12251
imp 12252 89
imp 12253 89
imp 11481 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 2272 12259
imp 12260 11517
imp 12261 89
imp 12262 2074
imp 12240 12263
imp 2272 12264
imp 11620 11886
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 11892 11585
imp 5042 12271
imp 12272 89
imp 12270 12273
imp 12274 89
imp 12275 89
imp 11870 12276
imp 12277 89
imp 12278 89
imp 11606 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 11534 12284
imp 12285 11642
imp 12286 89
imp 11735 1415
imp 11660 11752
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 11758 11585
imp 5042 12294
imp 12295 89
imp 12293 12296
imp 12297 89
imp 12298 89
imp 12288 12299
imp 12300 89
imp 12301 89
imp 11645 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 11534 12307
imp 12308 11682
imp 12309 89
imp 12310 119
imp 12287 12311
imp 11534 12312
all 12313
= 3534 0
imp 12315 1233
= 64 3496
imp 12317 89
imp 1727 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12315 89
imp 12324 1433
imp 1427 12325
imp 12326 89
imp 12323 12327
imp 12328 89
imp 12329 89
imp 12316 12330
imp 12331 89
imp 12332 89
imp 1715 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 1714 12338
imp 12339 1750
imp 12340 89
imp 11869 1415
imp 1224 11886
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 11892 1433
imp 1427 12348
imp 12349 89
imp 12347 12350
imp 12351 89
imp 12352 89
imp 12342 12353
imp 12354 89
imp 12355 89
imp 1416 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 1714 12361
imp 12362 2853
imp 12363 89
imp 12364 119
imp 12341 12365
imp 1714 12366
all 12367
all 12368
spec 12369 261 4045
spec 12314 5 12370
spec 12265 1 12371
mp 2553 12372 4045
mp 12200 12373 4045
mp 11255 12374 4045
subst 2074 1 11259 12178 12375
imp 2279 2273
imp 3979 2273
imp 3619 2298
all 12379
all 12380
imp 12381 5092
imp 12382 89
imp 12383 89
imp 393 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 3982
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 3988 2361
imp 2261 12398
imp 12399 89
imp 12397 12400
imp 12401 89
imp 12402 89
imp 12378 12403
imp 12404 89
imp 12405 89
imp 12377 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 2553 12411
imp 2555 1509
imp 12413 89
imp 12412 12414
imp 12415 89
* 810 777
= 12417 0
imp 12418 1233
* 1249 810
= 64 12420
imp 12421 89
imp 2351 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12418 89
imp 12428 2361
imp 2261 12429
imp 12430 89
imp 12427 12431
imp 12432 89
imp 12433 89
imp 12419 12434
imp 12435 89
imp 12436 89
imp 2337 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 2553 12442
imp 12443 2562
imp 12444 89
= 12420 0
imp 12446 1350
* 1511 1249
= 64 12448
imp 12449 89
imp 12216 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12446 89
imp 12456 11420
imp 11413 12457
imp 12458 89
imp 12455 12459
imp 12460 89
imp 12461 89
imp 12447 12462
imp 12463 89
imp 12464 89
imp 12201 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 2272 12470
imp 12471 12238
imp 12472 89
imp 11495 2865
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 2871 11420
imp 11413 12479
imp 12480 89
imp 12478 12481
imp 12482 89
imp 12483 89
imp 11646 12484
imp 12485 89
imp 12486 89
imp 11481 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 2272 12492
imp 12493 11517
imp 12494 89
= 17 128
imp 12495 12496
imp 11480 12497
imp 12473 12498
imp 11538 1509
= 12448 0
imp 12501 1509
imp 3654 11557
all 12503
all 12504
imp 12505 5021
imp 12506 89
imp 12507 89
imp 393 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
* 2282 1511
= 64 12517
imp 12518 89
imp 12516 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12501 89
imp 12525 11585
imp 5042 12526
imp 12527 89
imp 12524 12528
imp 12529 89
imp 12530 89
imp 12502 12531
imp 12532 89
imp 12533 89
imp 12500 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 11534 12539
imp 11601 1350
imp 12541 89
imp 12540 12542
imp 12543 89
imp 11660 4085
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 4091 11585
imp 5042 12550
imp 12551 89
imp 12549 12552
imp 12553 89
imp 12554 89
imp 11181 12555
imp 12556 89
imp 12557 89
imp 11645 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 11534 12563
imp 12564 11682
imp 12565 89
= 127 8
imp 12566 12567
imp 11644 12568
imp 12544 12569
all 12570
= 12517 0
imp 12572 1350
* 3505 2282
= 64 12574
imp 12575 89
imp 11705 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12572 89
imp 12582 5118
imp 5112 12583
imp 12584 89
imp 12581 12585
imp 12586 89
imp 12587 89
imp 12573 12588
imp 12589 89
imp 12590 89
imp 11689 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 5053 12596
imp 12597 11731
imp 12598 89
imp 11792 4171
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 4177 5118
imp 5112 12605
imp 12606 89
imp 12604 12607
imp 12608 89
imp 12609 89
imp 11206 12610
imp 12611 89
imp 12612 89
imp 11778 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 5053 12618
imp 12619 11814
imp 12620 89
imp 12621 2530
imp 11777 12622
imp 12599 12623
all 12624
all 12625
spec 11941 680 12111
mp 3988 12627 12133
= 1511 1
* 777 680
refl 680
law 12631
subst 11528 680 0 4045 12632
subst 12137 0 680 12633 12140
= 1 12417
refl 12630
law 12636
subst 12635 12630 1249 4045 12637
subst 12629 12630 0 12634 12638
mp 4082 4045 12639
intro 12640
mp 4145 12628 12641
spec 12626 5 12642
spec 12571 17 12643
spec 12499 142 12644
imp 1415 1350
imp 12216 4382
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 12160
imp 12652 89
imp 12653 89
imp 12646 12654
imp 12655 89
imp 12656 89
imp 12201 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 2272 12662
imp 12663 12238
imp 12664 89
subst 12665 1249 12630 12638 4045
mp 12445 12645 12666
mp 11335 12667 4045
mp 12416 12668 4045
subst 1687 5 7153 12669 4677
subst 11272 5 11259 12376 12670
mp 11260 11271 12671
mp 11008 4045 12672
intro 12673
gen 12674
mp 11257 11258 12675
intro 12676
dne 12677
mp 8657 4045 12678
intro 12679
gen 12680
mp 11205 11233 12681
intro 12682
dne 12683
mp 37 4045 12684
intro 12685
gen 12686
mp 11175 11180 12687
intro 12688
dne 12689
intro 12690
intro 12691
intro 12692
gen 12693
gen 12694
gen 12695
mp 3295 11173 12696
subst 11010 5 1 12697 11141
subst 11009 70 127 4045 12698
subst 8359 69 127 12699 11142
mp 11008 4045 12700
intro 12701
gen 12702
mp 4311 4045 12703
intro 12704
dne 12705
mp 8657 4045 12706
intro 12707
gen 12708
mp 591 4045 12709
intro 12710
dne 12711
intro 12712
imp 4444 89
all 12714
imp 3323 89
all 12716
imp 12717 89
spec 1808 17 4045
spec 12718 1 12719
imp 2855 89
all 12721
spec 12718 5 12719
imp 10647 441
all 12724
imp 4076 441
all 12726
imp 12727 548
spec 3187 127 4045
spec 12728 17 12729
imp 1378 2479
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 2770
imp 12736 89
imp 12737 89
imp 2477 12738
imp 12739 89
imp 12740 89
imp 1349 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 2626 12746
imp 12747 2888
imp 12748 89
imp 10721 2074
imp 2665 12750
imp 2351 4139
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 11296
imp 12757 89
imp 12758 89
imp 10570 12759
imp 12760 89
imp 12761 89
imp 2337 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 2553 12767
imp 12768 2562
imp 12769 89
imp 2513 4139
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 11296
imp 12776 89
imp 12777 89
imp 4137 12778
imp 12779 89
imp 12780 89
imp 2499 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 2553 12786
imp 12787 2567
imp 12788 89
imp 12789 119
imp 12770 12790
all 12791
imp 1224 3982
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 10917
imp 12798 89
imp 12799 89
imp 5229 12800
imp 12801 89
imp 12802 89
imp 1416 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 1714 12808
imp 12809 2853
imp 12810 89
imp 12811 119
imp 10931 12812
all 12813
all 12814
spec 2860 142 4045
spec 12815 127 12816
spec 12792 5 12817
spec 12751 1 12818
mp 12749 12819 4045
mp 10647 12820 4045
imp 1323 2639
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 2645 1288
imp 1248 12827
imp 12828 89
imp 12826 12829
imp 12830 89
imp 12831 89
imp 2637 12832
imp 12833 89
imp 12834 89
imp 2762 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 2626 12840
imp 12841 2784
imp 12842 89
imp 1507 1509
imp 3654 1527
all 12845
all 12846
imp 12847 5021
imp 12848 89
imp 12849 89
imp 393 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 4139
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 4145 1598
imp 1552 12864
imp 12865 89
imp 12863 12866
imp 12867 89
imp 12868 89
imp 11274 12869
imp 12870 89
imp 12871 89
imp 12844 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 2635 12877
imp 2661 1350
imp 12879 89
imp 12878 12880
imp 12881 89
imp 10721 7911
imp 12882 12883
imp 2635 12884
imp 2351 3982
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12890 12400
imp 12891 89
imp 12892 89
imp 3980 12893
imp 12894 89
imp 12895 89
imp 2337 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 2553 12901
imp 12902 2562
imp 12903 89
imp 12904 12790
imp 2553 12905
all 12906
imp 10760 12812
imp 1714 12908
all 12909
all 12910
spec 12911 127 4045
spec 12907 17 12912
spec 12885 5 12913
mp 2626 12914 4045
mp 12843 12915 4045
mp 12749 12916 4045
imp 1586 4139
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 12866
imp 12923 89
imp 12924 89
imp 4137 12925
imp 12926 89
imp 12927 89
imp 1571 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 2635 12933
imp 12934 3948
imp 12935 89
imp 12936 441
= 1428 673
imp 12938 89
all 12939
imp 12940 89
imp 5251 441
all 12942
imp 2546 12943
imp 2645 12944
imp 2591 12945
spec 3267 261 4045
spec 12946 127 12947
mp 2626 12948 4045
mp 2274 12949 4045
mp 12941 12950 4045
spec 12937 17 12951
mp 12843 12952 4045
subst 441 17 5 12917 12953
subst 441 5 1 12821 12954
intro 12955
gen 12956
mp 12725 12730 12957
mp 2163 4045 12958
intro 12959
gen 12960
mp 12722 12723 12961
intro 12962
dne 12963
mp 4312 4045 12964
intro 12965
gen 12966
mp 12715 12720 12967
intro 12968
dne 12969
mp 480 12713 12970
intro 12971
mp 592 4045 4045
intro 12973
intro 12974
mp 11002 4045 12975
intro 12976
dne 12977
mp 592 12972 12978
intro 12979
mp 2591 4045 4045
intro 12981
intro 12982
mp 11002 4045 12983
intro 12984
dne 12985
mp 2591 12980 12986
intro 12987
mp 11003 12988 4045
mp 37 4045 12989
intro 12990
gen 12991
mp 11005 11007 12992
intro 12993
dne 12994
mp 119 4045 12995
intro 12996
spec 3182 1 4045
mp 1686 12998 4045
spec 4521 1 4522
imp 548 12727
imp 1553 13001
imp 2591 13002
spec 3267 127 4045
spec 13003 17 13004
mp 1714 13005 4045
mp 1387 13006 4045
mp 2163 13007 4045
spec 12724 1 13008
mp 2855 13009 4045
mp 441 13000 13010
imp 10647 2074
imp 12843 13012
imp 2626 13013
imp 10678 4139
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 12866
imp 13020 89
imp 13021 89
imp 10570 13022
imp 13023 89
imp 13024 89
imp 10664 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 2635 13030
imp 13031 10700
imp 13032 89
imp 10721 119
imp 13033 13034
imp 2635 13035
all 13036
imp 10779 119
imp 10931 13038
imp 1714 13039
all 13040
all 13041
spec 13042 17 4045
spec 13037 5 13043
spec 13014 1 13044
mp 1714 13045 4045
mp 3290 13046 4045
mp 2855 13047 4045
imp 1655 1233
imp 1727 1658
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 1664 1433
imp 1427 13055
imp 13056 89
imp 13054 13057
imp 13058 89
imp 13059 89
imp 13049 13060
imp 13061 89
imp 13062 89
imp 1715 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 1714 13068
imp 13069 1750
imp 13070 89
imp 1279 1658
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 1664 1288
imp 1248 13077
imp 13078 89
imp 13076 13079
imp 13080 89
imp 13081 89
imp 1656 13082
imp 13083 89
imp 13084 89
imp 2677 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 2626 13090
imp 13091 2700
imp 13092 89
imp 13093 206
spec 1701 17 4045
spec 13094 5 13095
imp 1323 4382
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 2454 1288
imp 1248 13102
imp 13103 89
imp 13101 13104
imp 13105 89
imp 13106 89
imp 12646 13107
imp 13108 89
imp 13109 89
imp 2762 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 2626 13115
imp 13116 2784
imp 13117 89
subst 13118 142 51 4045 4045
mp 13071 13096 13119
subst 1687 5 0 13120 4677
subst 4519 5 1 13048 13121
mp 4519 13011 13122
mp 89 4045 13123
intro 13124
gen 13125
mp 12722 12723 13126
intro 13127
dne 13128
mp 89 4045 13129
intro 13130
gen 13131
mp 12715 12720 13132
intro 13133
dne 13134
intro 13135
mp 480 4045 4045
intro 13137
intro 13138
mp 3177 4045 13139
intro 13140
dne 13141
mp 480 13136 13142
intro 13143
mp 3177 4045 12983
intro 13145
dne 13146
mp 2591 13144 13147
intro 13148
mp 3178 13149 4045
mp 89 4045 13150
intro 13151
gen 13152
mp 3180 12999 13153
intro 13154
dne 13155
intro 13156
dne 13157
subst 2585 1 51 13158 8558
subst 2074 51 1 13159 4045
mp 119 4045 13160
intro 13161
mp 3094 12997 13162
intro 13163
dne 13164
intro 13165
intro 13166
intro 13167
gen 13168
intro 13169
imp 2027 3299
spec 13171 1 4045
imp 136 201
imp 827 13173
spec 10989 5 10990
spec 13174 17 13175
mp 255 13176 4045
spec 10035 17 10036
mp 286 13178 4045
mp 555 13177 13179
mp 599 13172 13180
intro 13181
gen 13182
mp 10957 13170 13183
intro 13184
gen 13185
intro 13186
gen 13187
mp 10976 11001 13188
mp 10958 10973 13189
mp 3300 10955 13190
intro 13191
imp 3186 89
imp 3264 13193
spec 3262 1 4045
spec 3261 5 13195
mp 2591 13196 4045
mp 2454 13197 4045
mp 3264 4045 4045
intro 13199
intro 13200
mp 13194 13198 13201
intro 13202
dne 13203
mp 480 13204 4045
intro 13205
intro 13206
intro 13207
gen 13208
gen 13209
mp 3268 13192 13210
intro 13211
imp 3218 860
all 13213
all 13214
imp 13215 3237
imp 13216 89
imp 13217 89
imp 393 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 480
all 13227
imp 13228 3254
imp 3254 13228
imp 13230 89
imp 13229 13231
imp 3218 1027
all 13233
all 13234
imp 13235 3237
imp 13236 89
imp 13237 89
imp 393 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 480
all 13247
imp 2702 441
all 13249
imp 13248 13250
imp 13250 13248
imp 13252 89
imp 13251 13253
imp 13254 89
imp 207 13255
imp 1714 13256
imp 1224 480
all 13258
imp 3950 136
all 13260
imp 13259 13261
imp 13261 13259
imp 13263 89
imp 13262 13264
imp 13265 89
imp 207 13266
imp 2626 13267
all 13268
spec 3213 5 4045
spec 13269 51 13270
spec 13257 1 13271
mp 1693 13272 4045
mp 207 13273 4045
mp 13229 4045 4045
intro 13275
intro 13276
mp 13232 13274 13277
intro 13278
dne 13279
= 3504 3223
imp 13281 89
all 13282
imp 13283 89
+ 3228 261
= 17 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13284 13290
imp 13291 89
imp 13292 89
imp 13215 13293
imp 13294 89
imp 13295 89
imp 393 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
= 260 3223
imp 13305 89
all 13306
imp 13307 89
+ 3228 142
= 17 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 13308 13314
imp 13315 89
imp 13316 89
imp 13235 13317
imp 13318 89
imp 13319 89
imp 393 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 13246 119
imp 13328 13329
imp 3218 1115
all 13331
all 13332
imp 13333 13317
imp 13334 89
imp 13335 89
imp 393 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13333 3237
imp 13345 89
imp 13346 89
imp 393 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13355 119
imp 13344 13356
all 13357
imp 1268 1082
imp 13359 89
imp 13360 89
imp 393 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 1279 119
imp 13369 13370
all 13371
all 13372
spec 1098 17 4045
spec 13373 51 13374
spec 13358 1 13375
spec 13330 17 13376
mp 13226 13377 4045
spec 3248 17 4045
mp 13304 13378 13379
subst 2585 1 17 13380 8558
subst 592 17 1 13381 4045
intro 13382
gen 13383
mp 13228 13280 13384
intro 13385
mp 3255 4045 13386
imp 3218 952
all 13388
all 13389
imp 13390 13317
imp 13391 89
imp 13392 89
imp 393 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
mp 13230 4045 4045
intro 13402
intro 13403
mp 13232 13274 13404
intro 13405
dne 13406
mp 3254 13407 4045
spec 13227 5 13408
spec 3248 5 4045
mp 13401 13409 13410
intro 13411
mp 3256 13387 13412
intro 13413
intro 13414
intro 13415
gen 13416
gen 13417
mp 3263 13212 13418
intro 13419
imp 13390 3237
imp 13421 89
imp 13422 89
imp 393 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
* 127 142
s 13432
+ 13433 1
= 13434 3223
imp 13435 89
all 13436
imp 13437 89
+ 3228 13432
= 17 13439
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 13438 13444
imp 13445 89
imp 13446 89
imp 13390 13447
imp 13448 89
imp 13449 89
imp 393 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 979 13458
spec 917 1 4045
spec 916 0 13460
spec 13459 51 13461
spec 432 1 4045
mp 432 13462 13463
subst 13431 55 1 7335 13464
gen 13465
mp 3249 13420 13466
intro 13467
imp 1586 1782
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 1387 1598
imp 1552 13474
imp 13475 89
imp 13473 13476
imp 13477 89
imp 13478 89
imp 1780 13479
imp 13480 89
imp 13481 89
imp 1571 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 722
spec 13488 1 4045
mp 2697 4045 4045
intro 13490
intro 13491
mp 2701 4045 13492
intro 13493
dne 13494
mp 2626 13495 4045
mp 2696 13489 13496
intro 13497
gen 13498
intro 13499
imp 1727 480
all 13501
imp 3945 722
all 13503
imp 13502 13504
imp 13504 13502
imp 13506 89
imp 13505 13507
imp 13508 89
imp 207 13509
imp 1427 13510
imp 1279 480
all 13512
imp 4956 136
all 13514
imp 13513 13515
imp 13515 13513
imp 13517 89
imp 13516 13518
imp 13519 89
imp 207 13520
imp 1248 13521
all 13522
spec 3201 17 4045
spec 13523 5 13524
spec 13511 1 13525
mp 1480 13526 11130
mp 207 13527 4045
mp 3193 4045 4045
intro 13529
intro 13530
mp 3196 13528 13531
intro 13532
dne 13533
mp 3190 13534 4045
mp 3192 13500 13535
intro 13536
mp 3205 4045 13537
mp 3194 4045 4045
intro 13539
intro 13540
mp 3196 13528 13541
intro 13542
dne 13543
imp 2635 13487
imp 13545 3948
imp 13546 89
imp 13547 89
all 13548
imp 12715 89
spec 1808 5 4045
spec 13550 127 13551
imp 10678 1782
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 13557 13476
imp 13558 89
imp 13559 89
imp 1351 13560
imp 13561 89
imp 13562 89
imp 10664 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 2372 89
all 13569
imp 13570 89
imp 2529 119
imp 13571 13572
imp 11401 2479
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 2274 11420
imp 11413 13579
imp 13580 89
imp 13578 13581
imp 13582 89
imp 13583 89
imp 2477 13584
imp 13585 89
imp 13586 89
imp 11369 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 11495 2479
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 13581
imp 13598 89
imp 13599 89
imp 3301 13600
imp 13601 89
imp 13602 89
imp 11481 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 119
imp 13592 13609
all 13610
imp 11620 1782
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 1387 11585
imp 5042 13617
imp 13618 89
imp 13616 13619
imp 13620 89
imp 13621 89
imp 1351 13622
imp 13623 89
imp 13624 89
imp 11606 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 11660 1782
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 13619
imp 13636 89
imp 13637 89
imp 1780 13638
imp 13639 89
imp 13640 89
imp 11645 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 13646 119
imp 13630 13647
all 13648
all 13649
spec 2833 142 4045
spec 13650 17 13651
spec 13611 1 13652
spec 13573 5 13653
mp 13545 4045 4045
intro 13655
intro 13656
mp 13546 4045 13657
intro 13658
dne 13659
mp 2635 13660 4045
mp 13487 13654 13661
mp 13568 13662 4045
imp 2569 4271
spec 13664 1 4045
mp 13547 13665 4045
subst 4271 1 5 13663 13666
mp 1329 4045 13667
intro 13668
gen 13669
mp 13549 13552 13670
intro 13671
dne 13672
intro 13673
gen 13674
mp 3192 13544 13675
intro 13676
mp 3206 13538 13677
intro 13678
intro 13679
intro 13680
gen 13681
gen 13682
gen 13683
mp 3214 13468 13684
intro 13685
imp 10678 1781
all 13687
imp 12858 548
all 13689
imp 13690 2977
imp 2977 13690
imp 13692 89
imp 13691 13693
imp 13694 89
imp 1598 13695
imp 13688 13696
imp 1387 13697
imp 1552 13698
imp 2513 1587
all 13700
imp 12392 2167
all 13702
imp 13703 7708
imp 7708 13703
imp 13705 89
imp 13704 13706
imp 13707 89
imp 2361 13708
imp 13701 13709
imp 1553 13710
imp 2261 13711
all 13712
imp 11495 1280
all 13714
imp 3841 11387
all 13716
all 13717
imp 13718 7891
imp 13719 89
imp 13720 89
imp 393 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 658
all 13730
imp 13731 10838
imp 10838 13731
imp 13733 89
imp 13732 13734
imp 13735 89
imp 11420 13736
imp 13715 13737
imp 1234 13738
imp 11413 13739
all 13740
all 13741
imp 11660 1280
all 13743
imp 11571 658
all 13745
imp 13746 1329
imp 1329 13746
imp 13748 89
imp 13747 13749
imp 13750 89
imp 11585 13751
imp 13744 13752
imp 1234 13753
imp 5042 13754
all 13755
all 13756
all 13757
spec 1342 142 4045
spec 13758 127 13759
spec 13742 17 13760
spec 13713 5 13761
spec 13699 1 13762
mp 1248 13763 4045
mp 1234 13764 4045
imp 13565 13688
imp 2526 13701
all 13767
imp 11495 1418
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 1234 11420
imp 11413 13774
imp 13775 89
imp 13773 13776
imp 13777 89
imp 13778 89
imp 1417 13779
imp 13780 89
imp 13781 89
imp 11481 13782
imp 13783 89
imp 13784 13715
all 13785
all 13786
spec 1449 142 4045
spec 13787 17 13788
spec 13768 5 13789
spec 13766 1 13790
mp 2693 13791 4045
mp 1282 13765 13792
imp 13565 13475
imp 2526 2363
all 13795
imp 13784 13775
all 13797
all 13798
spec 1454 142 4045
spec 13799 17 13800
spec 13796 5 13801
spec 13794 1 13802
mp 2693 13803 4045
mp 1248 13804 4045
mp 1234 13805 4045
mp 1288 13793 13806
mp 1330 4045 4045
intro 13808
intro 13809
mp 1333 13807 13810
intro 13811
dne 13812
mp 1325 13813 4045
mp 1329 4045 13814
intro 13815
gen 13816
mp 2695 4045 13817
intro 13818
dne 13819
intro 13820
gen 13821
intro 13822
mp 3193 4045 13823
imp 2696 89
all 13825
imp 3945 89
all 13827
imp 13828 89
spec 1778 17 4045
spec 13829 1 13830
imp 1727 592
all 13832
mp 1331 4045 4045
intro 13834
intro 13835
mp 1333 13807 13836
intro 13837
dne 13838
imp 2529 4271
spec 13840 5 4045
spec 13566 1 4045
mp 2693 13842 4045
intro 13843
mp 13568 13841 13844
mp 1329 13839 13845
mp 1325 4045 13846
intro 13847
gen 13848
mp 2695 4045 13849
intro 13850
dne 13851
mp 13833 4045 13852
intro 13853
gen 13854
mp 13826 13831 13855
intro 13856
dne 13857
intro 13858
mp 3194 13824 13859
intro 13860
intro 13861
intro 13862
gen 13863
gen 13864
gen 13865
mp 3202 13686 13866
intro 13867
spec 13550 1 13551
imp 2855 441
spec 13870 1 4045
mp 1804 13871 4045
mp 441 13000 13872
mp 4313 4318 4045
spec 4308 1 13874
mp 1804 13875 4045
subst 2585 1 0 13876 8558
mp 4519 13873 13877
mp 89 4045 13878
intro 13879
gen 13880
mp 1806 13869 13881
intro 13882
dne 13883
intro 13884
dne 13885
intro 13886
gen 13887
gen 13888
mp 3188 13868 13889
intro 13890
imp 255 3182
all 13892
all 13893
imp 10966 3182
spec 13893 208 4045
spec 13895 1 13896
mp 10962 13897 10970
gen 13898
intro 13899
all 13895
imp 13893 13901
all 13902
imp 10980 3182
all 13904
ind 13893
mp 13905 13906 11000
spec 3022 1 4045
= 51 1
imp 13909 89
imp 13910 2584
imp 441 13911
spec 225 51 4045
spec 13912 1 13913
spec 7872 1 7873
mp 112 13915 10994
subst 206 0 1 4045 8104
mp 206 4045 13917
intro 13918
mp 4520 13916 13919
mp 441 13914 13920
refl 51
law 13922
subst 980 51 1 4045 13923
mp 980 4045 13924
intro 13925
mp 13910 13921 13926
mp 2584 13908 13927
mp 2592 13928 4045
imp 11005 89
imp 599 3182
spec 13931 1 4045
mp 255 13932 4045
imp 2584 13910
spec 204 51 4045
spec 13934 1 13935
mp 2584 13936 4045
subst 2585 1 51 4045 8558
mp 13909 13937 13938
intro 13939
mp 1686 13933 13940
imp 2591 4314
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
spec 13944 1 4045
imp 931 927
imp 4312 13948
spec 935 1 4045
spec 934 5 13950
spec 13949 17 13951
mp 480 13952 4045
mp 4312 13953 4045
mp 592 12981 13954
intro 13955
mp 11003 13947 13956
intro 13957
intro 13958
mp 480 13959 13142
intro 13960
mp 2591 13961 13147
intro 13962
mp 3178 13963 4045
mp 13946 4045 13964
intro 13965
gen 13966
mp 3180 13941 13967
intro 13968
dne 13969
intro 13970
mp 255 4045 4045
intro 13972
intro 13973
mp 3013 4045 13974
intro 13975
dne 13976
mp 255 13971 13977
intro 13978
mp 2584 4045 4045
intro 13980
intro 13981
mp 3013 4045 13982
intro 13983
dne 13984
mp 2584 13979 13985
intro 13986
mp 3014 4045 4045
intro 13988
intro 13989
mp 3016 4045 13990
intro 13991
dne 13992
mp 3014 13987 13993
intro 13994
mp 3016 4045 13139
intro 13996
dne 13997
mp 480 13995 13998
intro 13999
mp 3017 14000 4045
mp 13930 4045 14001
intro 14002
gen 14003
mp 3019 13929 14004
intro 14005
dne 14006
mp 3181 4045 14007
intro 14008
imp 92 89
imp 2591 14010
imp 14011 89
spec 3179 1 4045
spec 92 1 4045
mp 92 12981 14014
intro 14015
mp 14012 14013 14016
intro 14017
mp 3181 4045 14018
intro 14019
mp 2592 14009 14020
intro 14021
dne 14022
mp 3181 4045 14023
intro 14024
* 377 1
= 14026 5
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 3176 14031
imp 14032 89
spec 3179 377 4045
mp 3176 4045 4045
spec 102 377 4045
subst 14030 0 1 11164 14036
mp 14030 14035 14037
intro 14038
mp 14033 14034 14039
intro 14040
mp 3181 4045 14041
intro 14042
mp 207 14025 14043
intro 14044
dne 14045
intro 14046
intro 14047
imp 2027 3182
spec 14049 1 4045
mp 599 14050 13180
intro 14051
gen 14052
mp 13893 14048 14053
intro 14054
gen 14055
intro 14056
gen 14057
mp 13903 13907 14058
mp 13894 13900 14059
mp 3183 13891 14060
intro 14061
= 8 51
imp 14063 89
all 14064
imp 14065 89
imp 3169 89
imp 14066 14067
imp 2584 14068
all 14069
s 377
+ 14071 1
* 377 377
= 14072 14073
imp 14074 89
all 14075
imp 14076 89
= 14072 3044
imp 14078 89
all 14079
imp 14080 89
imp 219 14067
imp 2584 14082
all 14083
imp 14084 3176
imp 14081 14085
imp 3165 14086
spec 3160 377 4045
spec 14087 51 14088
= 10456 377
spec 3163 0 4045
refl 377
law 14092
subst 3170 377 10460 10478 14093
subst 10459 10460 377 14094 10494
mp 14090 14091 14095
intro 14096
mp 3165 14089 14097
+ 14071 51
= 14099 14073
spec 14075 51 4045
= 14099 1
+ 51 10460
+ 51 14103
= 1 14073
= 14073 1
* 10460 10460
= 14107 1
+ 10460 10460
+ 10460 1
+ 51 246
= 14110 14111
+ 7216 1
+ 51 8
= 14113 14114
all 14115
spec 23 51 4045
spec 14116 51 14117
spec 14112 10460 14118
* 51 10460
+ 14120 14120
= 14121 1
+ 10460 14120
= 14123 14110
= 14120 1
+ 3030 3030
= 14126 1
+ 51 3030
= 14128 246
refl 14128
law 14130
subst 14129 3030 51 10480 14131
+ 1 3030
= 14126 14133
refl 14126
law 14135
subst 14134 3030 51 10480 14136
subst 14127 14128 10460 14132 14137
* 51 246
+ 3030 55
= 14139 14140
* 51 8
+ 379 55
= 14142 14143
all 14144
spec 74 51 4045
spec 14145 51 14146
spec 14141 51 14147
subst 14125 14126 10460 14138 14148
refl 14123
law 14150
subst 14124 14120 10460 14149 14151
+ 1 14120
= 14121 14153
refl 14121
law 14155
subst 14154 14120 10460 14149 14156
subst 14122 14123 14109 14152 14157
* 10460 1
+ 55 55
= 14159 14160
spec 7346 51 7347
spec 14161 10460 14162
subst 14108 14121 14109 14158 14163
subst 14108 14109 14104 14119 14164
* 10460 377
= 14166 14159
refl 14166
law 14168
subst 14167 377 10460 10478 14169
* 1 377
= 14073 14171
refl 14073
law 14173
subst 14172 377 10460 10478 14174
subst 14106 14166 14107 14170 14175
subst 14106 14107 14104 14165 14176
subst 14105 14073 14104 14177 14174
+ 14103 51
= 14179 1
+ 10460 51
+ 51 14181
= 14182 246
spec 14112 51 14118
refl 14182
law 14185
subst 14183 14181 14103 14184 14186
+ 14103 1
+ 51 14110
= 14188 14189
spec 14116 10460 14117
spec 14190 51 14191
subst 14180 14182 14104 14187 14192
= 14099 10507
= 14071 1
s 10460
= 1 14181
= 14181 1
s 10486
= 14199 208
refl 14199
law 14201
subst 14200 10486 10460 10488 14202
addS 10460 0
law 14204
subst 14198 14199 14196 14203 14205
refl 14181
law 14207
subst 14197 14181 14196 14206 14208
= 14071 208
refl 14071
law 14211
subst 14210 377 10460 10478 14212
subst 14195 14196 14181 14209 14213
subst 14195 14181 14103 14184 14214
refl 14099
law 14216
subst 14194 14071 14103 14215 14217
subst 14102 14179 14104 14193 14218
subst 14102 14104 14073 14178 14219
mp 14100 14101 14220
intro 14221
mp 14077 14098 14222
= 378 51
imp 14224 89
all 14225
imp 14226 89
spec 196 51 4045
imp 123 2584
imp 1685 14229
all 14230
spec 140 377 4045
spec 14231 1 14232
spec 14230 51 14233
mp 2584 14234 4045
mp 14066 14235 4045
mp 14227 14228 14236
intro 14237
intro 14238
intro 14239
gen 14240
mp 14070 14223 14241
mp 3176 14062 14242
intro 14243
= 3050 142
imp 14245 89
all 14246
imp 14247 89
= 260 3044
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 14248 14253
imp 14254 89
imp 14255 123
all 14256
imp 14257 3153
imp 2584 14258
all 14259
imp 14260 89
imp 1685 14261
imp 14262 89
imp 1693 14263
imp 14263 1693
imp 14265 89
imp 14264 14266
spec 3151 5 4045
mp 14265 4045 4045
intro 14269
intro 14270
mp 14267 14268 14271
intro 14272
dne 14273
imp 476 4314
imp 2584 14275
spec 14276 1 4045
mp 2584 14277 4045
imp 9006 89
imp 14279 476
spec 3040 5 4045
spec 14280 1 14281
imp 14255 89
all 14283
spec 3091 17 4045
= 260 142
imp 14286 89
all 14287
imp 14288 89
spec 196 127 4045
* 282 282
+ 14291 1
= 14292 142
imp 14293 89
all 14294
imp 14295 89
= 260 14291
imp 14297 89
all 14298
imp 14299 89
* 259 259
= 3504 14301
imp 14302 89
all 14303
imp 14304 89
+ 14301 1
= 14306 5
imp 14307 89
all 14308
imp 14309 89
imp 14310 4333
imp 14305 14311
imp 123 4255
imp 4422 14313
all 14314
* 183 183
spec 140 282 4045
spec 14315 14316 14317
spec 14312 127 14318
mp 14300 14319 4045
= 14292 520
imp 14321 89
all 14322
imp 14323 89
= 14306 3118
imp 14325 89
all 14326
imp 14327 89
= 3119 5
imp 14329 89
all 14330
imp 14331 89
imp 14332 14310
imp 14328 14333
* 262 262
+ 14335 1
= 14336 17
imp 14337 89
all 14338
imp 14339 89
= 14336 5
imp 14341 89
all 14342
imp 14343 89
imp 123 14344
imp 14340 14345
all 14346
* 1 1
spec 140 14316 4045
spec 14347 14348 14349
spec 14334 127 14350
= 14306 69
imp 14352 89
all 14353
imp 14354 89
imp 4327 14355
imp 9012 14356
= 3504 127
imp 14358 89
all 14359
imp 14360 89
+ 7763 1
= 14362 163
imp 14363 89
all 14364
imp 14365 89
imp 123 14366
imp 14361 14367
all 14368
= 4251 127
imp 14370 89
all 14371
imp 14372 89
* 876 17
+ 14374 1
= 14375 163
imp 14376 89
all 14377
imp 14378 89
imp 123 14379
imp 14373 14380
all 14381
all 14382
spec 172 183 4045
spec 14383 1 14384
spec 14369 183 14385
spec 14357 1 14386
spec 4329 1 4338
mp 3703 14388 4045
= 3050 261
imp 14390 89
all 14391
imp 14392 89
= 3504 3044
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 14393 14398
imp 14399 89
imp 14400 136
spec 14401 1 4045
mp 14255 14402 4045
mp 123 14389 14403
mp 9006 14387 14404
mp 9006 14405 14404
mp 14324 14351 14406
mp 14248 4045 4045
intro 14408
intro 14409
mp 14254 4045 14410
intro 14411
dne 14412
mp 14248 14407 14413
mp 14296 14320 14414
mp 14289 14290 14415
mp 89 4045 14416
intro 14417
gen 14418
mp 14284 14285 14419
intro 14420
dne 14421
intro 14422
mp 3038 14282 14423
mp 219 14278 14424
mp 592 14425 4045
intro 14426
intro 14427
intro 14428
gen 14429
mp 14260 6493 14430
intro 14431
mp 14263 14274 14432
intro 14433
intro 14434
intro 14435
gen 14436
gen 14437
mp 3161 14244 14438
intro 14439
mp 2590 4045 13982
intro 14441
dne 14442
mp 2584 4045 14443
imp 3134 89
all 14445
spec 3091 5 4045
imp 9006 2592
imp 1480 14448
imp 931 14449
spec 3103 5 4045
spec 14450 17 14451
mp 4312 14452 4045
mp 1685 14453 4045
= 752 183
imp 14455 89
all 14456
imp 14457 89
imp 201 9006
imp 14458 14459
spec 9015 208 9016
spec 14460 17 14461
imp 136 10034
spec 190 5 4045
spec 14463 1 14464
imp 14255 136
spec 14466 1 4045
mp 3134 14467 4045
mp 123 14465 14468
mp 188 14462 14469
imp 14255 2027
spec 3116 17 4045
mp 1480 14472 11130
spec 14471 1 14473
mp 3134 14474 4045
mp 599 14470 14475
mp 827 14454 14476
mp 1714 14477 4045
mp 89 4045 14478
intro 14479
gen 14480
mp 14446 14447 14481
intro 14482
dne 14483
intro 14484
intro 14485
intro 14486
gen 14487
mp 3143 14444 14488
intro 14489
intro 14490
mp 3147 4045 14491
mp 2584 13908 4045
mp 2592 14493 4045
imp 14400 123
all 14495
imp 14496 4314
imp 2584 14497
spec 14498 1 4045
spec 3010 1 4045
spec 3009 17 14500
spec 590 5 4045
= 6153 1
= 1 69
refl 59
law 14505
subst 14504 59 64 6164 14506
subst 14503 59 17 4045 14507
mp 4381 14502 14508
intro 14509
mp 592 14501 14510
spec 6484 17 6489
mp 6482 14512 6491
mp 1480 14513 4045
mp 654 7878 14514
mp 7877 14515 7908
intro 14516
mp 1234 14511 14517
mp 206 14518 13917
intro 14519
mp 4520 13916 14520
mp 441 13914 14521
imp 9006 2075
spec 204 5 4045
spec 14523 17 14524
mp 827 14525 4045
= 70 17
spec 53 5 4045
subst 14527 51 1 13938 14528
subst 14504 59 5 14529 14506
subst 2074 59 17 4045 14530
mp 2111 14526 14531
intro 14532
mp 980 14533 13924
intro 14534
mp 13910 14522 14535
mp 2584 14499 14536
= 3119 142
imp 14538 89
all 14539
imp 14540 89
* 127 127
+ 14542 1
= 14543 261
imp 14544 89
all 14545
imp 14546 89
imp 14547 14401
= 3119 673
imp 14549 89
all 14550
imp 14551 89
= 3050 673
imp 14553 89
all 14554
imp 14555 89
= 4251 3044
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 14556 14561
imp 14562 89
imp 14563 123
imp 14552 14564
all 14565
spec 3138 127 4045
spec 14566 5 14567
spec 14548 1 14568
all 2030
imp 14570 89
= 3119 529
imp 14572 89
all 14573
imp 14574 89
= 14543 2059
imp 14576 89
all 14577
imp 14578 89
= 14543 5
imp 14580 89
all 14581
imp 14582 89
imp 11075 14583
imp 14579 14584
* 142 142
+ 14586 1
= 14587 17
imp 14588 89
all 14589
imp 14590 89
= 14587 5
imp 14592 89
all 14593
imp 14594 89
imp 123 14595
imp 14591 14596
all 14597
spec 140 520 4045
spec 14598 69 14599
spec 14585 127 14600
= 14543 1965
imp 14602 89
all 14603
imp 14604 89
imp 136 14605
imp 3835 14606
= 162 1933
imp 14608 89
all 14609
imp 14610 89
imp 123 14611
imp 4527 14612
all 14613
* 261 17
+ 14615 1
= 14616 163
imp 14617 89
all 14618
imp 14619 89
imp 123 14620
imp 2977 14621
all 14622
all 14623
spec 172 5 4045
spec 14624 17 14625
spec 14614 5 14626
spec 14607 5 14627
imp 132 89
imp 722 89
imp 14630 544
spec 221 17 4045
spec 14631 5 14632
mp 14629 14633 4045
mp 555 14628 14634
mp 11096 14635 11151
mp 14575 14601 14636
= 69 127
spec 11155 127 11156
mp 14638 14639 4045
mp 14571 14637 14640
mp 14541 14569 14641
mp 14255 14642 4045
intro 14643
gen 14644
mp 14257 14537 14645
mp 592 14646 14510
mp 89 4045 14647
intro 14648
all 14466
spec 14498 5 4045
mp 1685 14651 4045
= 14543 142
imp 14653 89
all 14654
imp 14655 89
= 14587 261
imp 14657 89
all 14658
imp 14659 89
imp 14400 722
imp 14660 14661
spec 14566 17 14567
spec 14662 1 14663
= 14543 529
imp 14665 89
all 14666
imp 14667 89
= 14587 2059
imp 14669 89
all 14670
imp 14671 89
imp 11075 14595
imp 14672 14673
* 261 261
+ 14675 1
= 14676 17
imp 14677 89
all 14678
imp 14679 89
= 14676 5
imp 14681 89
all 14682
imp 14683 89
imp 123 14684
imp 14680 14685
all 14686
spec 140 3118 4045
spec 14687 69 14688
spec 14674 127 14689
= 128 127
imp 14691 89
all 14692
imp 14693 89
= 143 142
imp 14695 89
all 14696
imp 14697 89
= 14587 1965
imp 14699 89
all 14700
imp 14701 89
imp 722 14702
imp 14698 14703
= 1344 261
imp 14705 89
all 14706
imp 14707 89
= 14616 1933
imp 14709 89
all 14710
imp 14711 89
imp 123 14712
imp 14708 14713
all 14714
+ 6174 1
= 14716 163
imp 14717 89
all 14718
imp 14719 89
imp 123 14720
imp 10895 14721
all 14722
all 14723
spec 172 17 4045
spec 14724 17 14725
spec 14715 17 14726
spec 14704 5 14727
spec 107 17 4045
mp 14694 14728 14729
mp 132 14730 4045
mp 14668 14690 14731
mp 14571 14732 14640
mp 14656 14664 14733
mp 14255 14734 4045
intro 14735
gen 14736
mp 14650 14652 14737
mp 4312 14738 4045
mp 89 4045 14739
intro 14740
mp 215 14649 14741
intro 14742
dne 14743
mp 89 4045 14744
intro 14745
gen 14746
mp 479 4045 14747
intro 14748
dne 14749
intro 14750
mp 255 14751 13977
intro 14752
mp 2584 14753 13985
intro 14754
mp 3014 14755 13993
intro 14756
mp 480 14757 13998
intro 14758
mp 3017 14759 4045
mp 89 4045 14760
intro 14761
gen 14762
mp 3019 14494 14763
intro 14764
dne 14765
intro 14766
dne 14767
intro 14768
mp 3143 4045 4045
intro 14770
intro 14771
mp 3145 4045 14772
intro 14773
dne 14774
mp 3143 14769 14775
intro 14776
mp 3145 4045 13982
intro 14778
dne 14779
mp 2584 14777 14780
intro 14781
mp 3146 14782 4045
intro 14783
mp 3148 14492 14784
intro 14785
gen 14786
mp 3152 14440 14787
intro 14788
spec 3040 1 4045
spec 3039 5 14790
+ 3044 1
= 14792 127
imp 14793 89
all 14794
imp 14795 89
= 260 14316
imp 14797 89
all 14798
imp 14799 89
+ 14316 1
= 14801 5
imp 14802 89
all 14803
imp 14804 89
imp 14805 4327
imp 14800 14806
* 208 208
spec 4336 14808 4337
spec 14807 17 14809
mp 3131 4045 4045
intro 14811
intro 14812
mp 3133 4045 14813
intro 14814
dne 14815
mp 3131 14810 14816
= 14792 3118
imp 14818 89
all 14819
imp 14820 89
= 14801 14542
imp 14822 89
all 14823
imp 14824 89
imp 14583 14805
imp 14825 14826
= 14292 17
imp 14828 89
all 14829
imp 14830 89
= 14292 5
imp 14832 89
all 14833
imp 14834 89
imp 123 14835
imp 14831 14836
all 14837
spec 140 14808 4045
spec 14838 520 14839
spec 14827 17 14840
= 14801 163
imp 14842 89
all 14843
imp 14844 89
imp 201 14845
imp 827 14846
= 752 142
imp 14848 89
all 14849
imp 14850 89
+ 9556 1
= 14852 1965
imp 14853 89
all 14854
imp 14855 89
imp 123 14856
imp 14851 14857
all 14858
+ 7745 1
= 14860 163
imp 14861 89
all 14862
imp 14863 89
imp 123 14864
imp 1761 14865
all 14866
all 14867
spec 172 208 4045
spec 14868 5 14869
spec 14859 208 14870
spec 14847 5 14871
mp 255 14872 4045
mp 255 14873 4045
mp 14821 14841 14874
mp 3123 14875 4045
mp 14796 14817 14876
mp 4322 4323 14877
intro 14878
mp 3012 14791 14879
intro 14880
intro 14881
gen 14882
gen 14883
gen 14884
mp 3139 14789 14885
intro 14886
imp 3134 599
imp 1480 14888
spec 3113 5 4045
spec 14889 1 14890
mp 1685 14891 4045
mp 3069 14892 4045
intro 14893
gen 14894
intro 14895
gen 14896
mp 3117 14887 14897
intro 14898
imp 484 599
spec 257 5 4045
spec 14900 1 14901
= 3119 17
imp 14903 89
all 14904
imp 14905 89
= 184 3118
imp 14907 89
all 14908
imp 14909 89
= 752 14542
imp 14911 89
all 14912
imp 14913 89
imp 14583 9006
imp 14914 14915
spec 9015 520 9016
spec 14916 5 14917
spec 3109 5 4045
mp 1685 14919 4045
mp 14910 14918 14920
= 3119 520
imp 14922 89
all 14923
imp 14924 89
= 14543 3118
imp 14926 89
all 14927
imp 14928 89
imp 14332 14583
imp 14929 14930
spec 14598 14348 14599
spec 14931 5 14932
= 14543 69
imp 14934 89
all 14935
imp 14936 89
imp 136 14937
imp 132 14938
spec 14624 1 14625
spec 170 5 14940
spec 14939 1 14941
mp 123 14942 4045
mp 123 14943 4045
mp 14925 14933 14944
mp 3062 4045 4045
intro 14946
intro 14947
mp 3068 4045 14948
intro 14949
dne 14950
mp 3062 14945 14951
mp 14906 14921 14952
mp 10530 10531 14953
intro 14954
mp 215 14902 14955
intro 14956
intro 14957
gen 14958
gen 14959
mp 3114 14899 14960
intro 14961
+ 380 1
= 14963 520
imp 14964 89
all 14965
imp 14966 89
= 7 380
imp 14968 89
all 14969
imp 14970 89
= 11020 5
imp 14972 89
all 14973
imp 14974 89
imp 14975 201
imp 11028 14976
s 55
spec 10989 14978 10990
spec 14977 14348 14979
= 208 14978
= 6 1
imp 14982 201
spec 125 208 4045
spec 14983 14978 14984
= 1 380
= 380 1
spec 15 1 4045
spec 14 51 14988
= 1 7240
= 7240 1
s 10489
= 7248 208
add0 1
law 14994
refl 14992
law 14996
subst 14993 10489 1 14995 14997
addS 1 0
law 14999
subst 14991 14992 208 14998 15000
refl 10507
law 15002
subst 14990 10507 208 15001 15003
= 380 208
refl 14978
law 15006
subst 15005 55 1 7335 15007
subst 14987 208 10507 15004 15008
subst 14987 10507 246 14989 15009
subst 14986 14978 246 15010 15007
subst 14982 10507 246 14989 15004
subst 14982 246 14978 15011 15012
mp 14981 14985 15013
mp 14971 14980 15014
= 11020 3118
imp 15016 89
all 15017
imp 15018 89
imp 14332 14975
imp 15019 15020
= 11033 17
imp 15022 89
all 15023
imp 15024 89
imp 123 11037
imp 15025 15026
all 15027
spec 140 14978 4045
spec 15028 14348 15029
spec 15021 14348 15030
= 11020 69
imp 15032 89
all 15033
imp 15034 89
imp 123 15035
imp 437 15036
imp 1685 15037
spec 11120 1 11121
spec 11119 1 15039
spec 15038 1 15040
mp 2584 15041 4045
spec 6484 1 6489
mp 6482 15043 6491
mp 2584 15044 4045
mp 441 15042 15045
spec 107 1 4045
mp 107 15046 15047
mp 14967 15031 15048
= 14348 14348
= 520 1
imp 15051 14332
spec 125 14348 4045
spec 15052 14348 15053
refl 14348
law 15055
mp 15050 15054 15056
mp 3054 15049 15057
mp 14967 15015 15058
intro 15059
gen 15060
mp 3110 14962 15061
intro 15062
imp 9273 89
imp 2075 2592
imp 15064 15065
imp 931 15066
spec 3098 5 4045
spec 15067 1 15068
mp 927 15069 4045
= 51 5
spec 13934 5 13935
mp 1685 15072 4045
subst 1687 5 51 4045 4677
mp 15071 15073 15074
intro 15075
mp 3094 15070 15076
spec 14523 1 14524
mp 201 15078 4045
mp 202 15077 15079
intro 15080
intro 15081
intro 15082
gen 15083
gen 15084
mp 3104 15063 15085
intro 15086
mp 2588 4045 4045
intro 15088
intro 15089
mp 2590 4045 15090
intro 15091
dne 15092
spec 2587 5 15093
mp 927 15094 4045
mp 3094 15095 4045
mp 119 4045 15096
intro 15097
intro 15098
intro 15099
intro 15100
gen 15101
gen 15102
mp 3099 15087 15103
intro 15104
= 3050 183
imp 15106 89
all 15107
imp 15108 89
= 9744 3044
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 15109 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 3091 15119
all 15120
= 3050 0
imp 15122 89
all 15123
imp 15124 89
= 246 3044
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 15125 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
ind 3091
spec 15133 0 4045
mp 3037 15137 4045
intro 15138
mp 15135 15136 15139
= 3050 259
imp 15141 89
all 15142
imp 15143 89
+ 887 1
= 15145 3044
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 15144 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 3134 15155
spec 3087 5 4045
spec 15156 1 15157
mp 3069 15158 4045
mp 3085 4045 15159
intro 15160
gen 15161
mp 3090 4045 15162
intro 15163
dne 15164
intro 15165
gen 15166
mp 15121 15140 15167
mp 3092 15105 15168
intro 15169
= 14792 183
imp 15171 89
all 15172
imp 15173 89
* 10047 10047
= 9744 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15174 15180
imp 15181 89
spec 3083 208 4045
* 401 401
= 7 15184
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
imp 14805 15189
imp 15190 89
= 8 14316
imp 15192 89
all 15193
imp 15194 89
= 3044 1
imp 15195 15196
imp 14805 15197
spec 229 14808 4045
spec 15198 6 15199
= 3075 5
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
= 8 282
imp 15206 89
all 15207
imp 15208 89
imp 15205 15209
spec 3040 6 4045
spec 15210 14808 15211
mp 15114 15212 4045
mp 15174 15200 15213
mp 3066 4045 4045
intro 15215
intro 15216
mp 3068 4045 15217
intro 15218
dne 15219
mp 3066 15214 15220
spec 3057 208 4045
subst 15191 14808 6 15221 15222
mp 15182 15183 15223
intro 15224
mp 3085 4045 15225
intro 15226
spec 3083 1 4045
= 25 183
imp 15229 89
all 15230
imp 15231 89
imp 136 14332
imp 3123 15233
= 14543 17
imp 15235 89
all 15236
imp 15237 89
imp 123 14583
imp 15238 15239
all 15240
spec 140 14348 4045
spec 15241 5 15242
spec 15234 6 15243
mp 3062 15244 14951
spec 117 5 4045
mp 15232 15245 15246
mp 15109 4045 15247
mp 15113 15248 4045
intro 15249
mp 15116 15228 15250
intro 15251
mp 3085 4045 15252
intro 15253
mp 15114 15227 15254
intro 15255
dne 15256
intro 15257
gen 15258
gen 15259
mp 3088 15170 15260
intro 15261
spec 107 14348 4045
mp 3054 4045 15263
spec 3048 1 4045
mp 3048 15264 15265
intro 15266
gen 15267
mp 3058 15262 15268
intro 15269
s 14348
+ 1 1
+ 15271 15272
= 15273 14808
spec 3046 15272 4045
+ 5 5
+ 3042 15276
= 15277 1
+ 1 14348
+ 1 15279
+ 51 15280
= 1 3044
* 246 246
* 7216 7216
= 15284 1
+ 246 15279
spec 14116 1 14117
spec 14115 15279 15287
* 1 246
+ 14139 15289
* 51 7216
* 5 7216
+ 15291 15292
= 15293 1
+ 246 15289
+ 7216 15292
= 15296 14113
= 15292 1
+ 52 14348
+ 7421 520
+ 1 520
= 15300 15301
refl 15299
law 15303
subst 15302 52 1 7439 15304
spec 7446 1 7447
subst 15298 15299 15279 15305 15306
refl 15295
law 15308
subst 15297 15289 15279 15307 15309
+ 1 15292
= 15293 15311
= 15291 1
+ 3030 379
= 15314 1
+ 51 55
+ 51 379
= 15317 246
refl 15316
law 15319
subst 15318 55 1 7335 15320
+ 1 379
= 15314 15322
refl 14140
law 15324
subst 15323 3030 51 10480 15325
subst 15315 15316 246 15321 15326
spec 14141 1 14147
subst 15313 14140 246 15327 15328
refl 15290
law 15330
subst 15312 14139 246 15329 15331
subst 15294 15295 15286 15310 15332
spec 7346 1 7347
spec 7345 246 15334
subst 15285 15290 15286 15333 15335
subst 15285 15286 15281 15288 15336
* 246 208
* 7216 6
= 15339 7343
refl 15338
law 15341
subst 15340 208 246 15012 15342
* 1 6
= 3044 15344
refl 14808
law 15346
subst 15345 208 246 15012 15347
subst 15196 15338 15283 15343 15348
subst 15196 15283 15281 15337 15349
subst 15282 14808 15281 15350 15347
+ 51 14348
+ 15352 15272
+ 51 520
+ 15354 15276
= 15355 1
+ 14348 15272
+ 51 15357
+ 520 15276
+ 51 15359
= 15360 246
= 15359 1
+ 14348 1
+ 1 15363
+ 520 5
+ 5 15365
= 15366 8
= 3050 15301
spec 15 14348 4045
spec 15368 1 15369
refl 15364
law 15371
subst 15367 15363 15279 15370 15372
+ 520 8
+ 5 3050
= 15374 15375
+ 3118 8
+ 5 3119
= 15377 15378
all 15379
spec 34 14348 4045
spec 15380 1 15381
spec 15376 1 15382
subst 15362 15364 15280 15373 15383
refl 15358
law 15385
subst 15361 15357 15280 15384 15386
+ 15354 1
+ 51 3050
= 15388 15389
spec 14116 14348 14117
spec 15390 15272 15391
subst 15356 15358 15281 15387 15392
+ 1 15276
= 15277 15394
= 3042 1
+ 14348 51
spec 15368 51 15369
+ 520 51
= 1 15399
= 15399 1
+ 14348 0
s 15402
+ 520 0
s 15404
= 15405 208
add0 14348
law 15407
refl 15403
law 15409
subst 15406 15402 14348 15408 15410
addS 14348 0
law 15412
subst 15401 15403 15271 15411 15413
refl 15397
law 15415
subst 15400 15397 15271 15414 15416
subst 15396 15397 15352 15398 15417
refl 15273
law 15419
subst 15395 15271 15352 15418 15420
subst 15278 15353 15281 15393 15421
subst 15278 15281 14808 15351 15422
mp 15274 15275 15423
intro 15424
gen 15425
mp 3049 15270 15426
intro 15427
imp 219 89
spec 257 1 4045
spec 256 5 15430
mp 15429 15431 4045
mp 201 4045 15432
intro 15433
dne 15434
intro 15435
gen 15436
gen 15437
mp 3041 15428 15438
intro 15439
+ 3024 0
= 15441 0
spec 3027 0 4045
= 15441 1
+ 0 0
add0 0
law 15446
= 15441 10489
mul0 0
law 15449
refl 15441
law 15451
subst 15448 3024 0 15450 15452
subst 15444 15445 0 15447 15453
mp 15442 15443 15454
intro 15455
mp 3029 4045 15456
= 10465 3030
spec 3032 0 4045
= 10465 1
= 1 3030
refl 3030
law 15462
subst 15461 3030 51 10480 15463
subst 15460 51 3030 15464 10469
mp 15458 15459 15465
intro 15466
mp 3034 15457 15467
intro 15468
mp 3037 15440 15469
intro 15470
spec 3006 1 4045
mp 2584 15472 4045
mp 2592 15473 4045
imp 599 89
imp 2584 15475
imp 15476 89
imp 15477 89
imp 592 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
spec 15481 1 4045
spec 3009 5 14500
mp 480 15485 4045
mp 1685 6492 4045
mp 437 4523 15487
mp 4518 15488 4678
intro 15489
mp 2454 15486 15490
mp 206 15491 13917
intro 15492
mp 4520 13916 15493
mp 441 13914 15494
mp 13910 15495 13926
mp 2584 4045 15496
spec 225 1 4045
spec 224 5 15498
spec 1630 1 4045
spec 1629 5 15500
mp 480 15501 4045
mp 2454 15502 15490
mp 219 15499 15503
mp 2995 15504 4045
mp 255 15497 15505
intro 15506
mp 3014 13137 15507
intro 15508
mp 3017 15484 15509
intro 15510
intro 15511
mp 2995 4045 4045
intro 15513
intro 15514
mp 2997 4045 15515
intro 15516
dne 15517
mp 2995 15512 15518
intro 15519
mp 1686 4045 4045
intro 15521
intro 15522
mp 2997 4045 15523
intro 15524
dne 15525
mp 1686 15520 15526
intro 15527
mp 2998 4045 4045
intro 15529
intro 15530
mp 3000 4045 15531
intro 15532
dne 15533
mp 2998 15528 15534
intro 15535
mp 3000 4045 13139
intro 15537
dne 15538
mp 480 15536 15539
intro 15540
mp 3001 15541 4045
mp 15483 4045 15542
intro 15543
gen 15544
mp 3003 15474 15545
intro 15546
dne 15547
intro 15548
intro 15549
gen 15550
mp 3023 15471 15551
intro 15552
spec 1636 1 4045
subst 480 5 0 4045 4045
mp 1635 15554 15555
mp 206 4045 15556
intro 15557
intro 15558
intro 15559
gen 15560
gen 15561
mp 3011 15553 15562
intro 15563
imp 1687 89
imp 15565 89
imp 1686 15566
imp 15567 89
imp 15568 89
imp 592 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
spec 15572 1 4045
mp 2995 15521 4045
intro 15576
mp 2998 13137 15577
intro 15578
mp 3001 15575 15579
intro 15580
mp 15574 4045 15581
intro 15582
dne 15583
intro 15584
intro 15585
gen 15586
mp 2588 13980 15587
intro 15588
mp 2591 4045 15589
intro 15590
dne 15591
intro 15592
intro 15593
gen 15594
mp 3007 15564 15595
intro 15596
imp 4761 10899
imp 10592 15598
imp 1714 15599
all 15600
all 15601
all 15602
imp 15603 89
imp 2454 15604
imp 15605 89
= 752 680
imp 15607 89
all 15608
imp 15609 89
imp 15610 2585
= 2275 127
imp 15612 89
all 15613
imp 15614 89
imp 15615 206
imp 15616 89
imp 15611 15617
imp 15618 89
imp 4245 15619
imp 10931 15620
imp 1714 15621
all 15622
all 15623
all 15624
imp 15625 89
imp 1234 15626
imp 15627 89
imp 1727 4085
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 4091 1433
imp 1427 15634
imp 15635 89
imp 15633 15636
imp 15637 89
imp 15638 89
imp 4083 15639
imp 15640 89
imp 15641 89
imp 1715 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 1714 15647
imp 15648 1750
imp 15649 89
imp 15650 2982
imp 1714 15651
all 15652
all 15653
all 15654
imp 15655 89
imp 207 15656
imp 15657 89
imp 328 15658
all 15659
imp 5004 15660
all 15661
imp 2855 10788
imp 10760 15663
imp 1714 15664
all 15665
all 15666
all 15667
imp 15668 89
imp 207 15669
imp 15670 89
imp 8823 15671
spec 15661 127 4045
spec 107 127 4045
mp 14698 15673 15674
spec 15672 17 15675
mp 766 15676 4045
intro 15677
= 7 403
imp 15679 89
all 15680
imp 15681 89
+ 408 5
= 142 15683
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 15682 15688
imp 15689 89
= 752 262
imp 15691 89
all 15692
imp 15693 89
imp 15694 2585
imp 14361 206
imp 15696 89
imp 15695 15697
imp 15698 89
imp 2855 15699
imp 15650 15700
imp 1714 15701
all 15702
all 15703
all 15704
imp 15705 89
imp 207 15706
imp 15707 89
imp 15690 15708
all 15709
imp 2068 15710
imp 15661 15711
all 15712
= 2 142
imp 15714 89
all 15715
imp 15716 89
imp 10539 2585
= 2 127
imp 15719 89
all 15720
imp 15721 89
imp 15722 206
imp 15723 89
imp 15718 15724
imp 15725 89
imp 2855 15726
imp 10760 15727
imp 1714 15728
all 15729
all 15730
all 15731
imp 15732 89
imp 207 15733
imp 15734 89
imp 9297 15735
all 15736
imp 15717 15737
ind 15661
= 0 51
= 246 51
imp 15741 89
all 15742
imp 15743 89
spec 4521 51 4522
mp 15744 15745 8754
subst 980 51 0 4045 13923
mp 15740 15746 15747
intro 15748
= 184 9705
imp 15750 89
all 15751
imp 15752 89
+ 9710 17
= 261 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15753 15759
imp 15760 89
imp 9718 119
imp 15761 15762
all 15763
spec 9140 0 9161
spec 15764 1 15765
spec 9328 51 15766
mp 9297 15767 4045
mp 8909 15768 4045
subst 2585 1 51 15769 8558
subst 13909 1 0 4045 15770
mp 1655 15749 15771
intro 15772
mp 207 4045 15773
= 260 0
imp 15775 89
all 15776
imp 15777 89
imp 112 4327
imp 15778 15779
spec 4336 0 4337
spec 15780 17 15781
mp 10539 15782 4045
spec 112 17 4045
mp 15722 15783 15784
mp 4322 4323 15785
intro 15786
dne 15787
intro 15788
mp 15718 4045 15789
imp 1224 1658
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 13057
imp 15796 89
imp 15797 89
imp 1656 15798
imp 15799 89
imp 15800 89
imp 1416 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 1714 15806
imp 15807 2853
imp 15808 89
spec 13094 1 13095
imp 1378 4382
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 13104
imp 15816 89
imp 15817 89
imp 4380 15818
imp 15819 89
imp 15820 89
imp 1349 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
imp 2626 15826
imp 15827 2888
imp 15828 89
* 51 261
s 15830
= 378 15831
imp 15832 89
all 15833
imp 15834 89
* 1 15831
+ 15836 51
= 673 15837
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15835 15842
imp 15843 89
= 260 15831
imp 15845 89
all 15846
imp 15847 89
+ 15836 142
= 673 15849
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15848 15854
imp 15855 89
* 51 673
s 15857
= 3504 15858
imp 15859 89
all 15860
imp 15861 89
* 1 15858
+ 15863 261
= 680 15864
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15862 15869
imp 15870 89
= 7 15858
imp 15872 89
all 15873
imp 15874 89
+ 15863 5
= 680 15876
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 15875 15881
imp 15882 89
imp 15883 5428
imp 15871 15884
* 51 680
s 15886
= 184 15887
imp 15888 89
all 15889
imp 15890 89
* 1 15887
+ 15892 17
= 777 15893
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
imp 15891 15898
imp 15899 89
= 7 15887
imp 15901 89
all 15902
imp 15903 89
+ 15892 5
= 777 15905
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 15904 15910
imp 15911 89
imp 15912 119
imp 15900 15913
all 15914
* 282 777
s 15916
= 184 15917
imp 15918 89
all 15919
imp 15920 89
* 1 15917
+ 15922 17
= 810 15923
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 15921 15928
imp 15929 89
= 7 15917
imp 15931 89
all 15932
imp 15933 89
+ 15922 5
= 810 15935
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
imp 15934 15940
imp 15941 89
imp 15942 119
imp 15930 15943
all 15944
all 15945
= 1249 350
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 348 15951
imp 15952 89
= 1249 362
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
imp 361 15958
imp 15959 89
imp 15960 119
imp 15953 15961
all 15962
all 15963
all 15964
spec 375 261 4045
spec 15965 142 15966
spec 15946 0 15967
spec 15915 127 15968
spec 15885 51 15969
mp 15856 15970 4045
mp 15844 15971 4045
subst 15829 127 51 15972 4045
mp 15809 15810 15973
intro 15974
mp 15723 15790 15975
intro 15976
intro 15977
intro 15978
intro 15979
gen 15980
gen 15981
gen 15982
mp 15732 15774 15983
intro 15984
intro 15985
gen 15986
intro 15987
mp 15738 15739 15988
imp 369 89
all 15990
imp 9530 89
all 15992
imp 15993 89
= 680 321
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 319 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
all 16004
spec 516 127 4045
spec 16005 17 16006
spec 15994 5 16007
imp 1727 4171
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 4177 1433
imp 1427 16014
imp 16015 89
imp 16013 16016
imp 16017 89
imp 16018 89
imp 4169 16019
imp 16020 89
imp 16021 89
imp 1715 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 1714 16027
imp 16028 1750
imp 16029 89
= 752 876
imp 16031 89
all 16032
imp 16033 89
imp 16034 2585
imp 14373 206
imp 16036 89
imp 16035 16037
imp 16038 89
imp 4761 16039
imp 16030 16040
imp 1714 16041
all 16042
all 16043
all 16044
imp 16045 89
imp 2454 16046
imp 16047 89
imp 10678 4085
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16053 11189
imp 16054 89
imp 16055 89
imp 4083 16056
imp 16057 89
imp 16058 89
imp 10664 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 2635 16064
imp 16065 10700
imp 16066 89
* 7647 673
s 16068
= 2906 16069
imp 16070 89
all 16071
imp 16072 89
* 1 16069
+ 16074 163
= 680 16075
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
imp 16073 16080
imp 16081 89
imp 16082 89
imp 1129 16083
imp 16084 89
imp 16085 89
imp 16067 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
all 16092
= 260 777
imp 16094 89
all 16095
imp 16096 89
* 259 261
s 16098
= 7 16099
imp 16100 89
all 16101
imp 16102 89
* 1 16099
+ 16104 5
= 673 16105
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
imp 16103 16110
imp 16111 89
imp 770 1265
all 16113
all 16114
imp 16115 864
imp 16116 89
imp 16117 89
imp 393 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
* 3959 680
s 16127
= 2906 16128
imp 16129 89
all 16130
imp 16131 89
* 1 16128
+ 16133 163
= 777 16134
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 16132 16139
imp 16140 89
imp 16141 89
imp 16126 16142
imp 16143 89
imp 16144 89
imp 12200 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16112 16153
imp 16097 16154
imp 1378 11752
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 11758 1288
imp 1248 16161
imp 16162 89
imp 16160 16163
imp 16164 89
imp 16165 89
imp 11736 16166
imp 16167 89
imp 16168 89
imp 1349 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
imp 2626 16174
imp 16175 2888
imp 16176 89
* 887 777
s 16178
= 2906 16179
imp 16180 89
all 16181
imp 16182 89
* 1 16179
+ 16184 163
= 810 16185
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
imp 16183 16190
imp 16191 89
imp 16192 89
imp 2904 16193
imp 16194 89
imp 16195 89
imp 16177 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 689 16204
imp 1292 16205
all 16206
spec 16207 17 4045
spec 16155 1 16208
mp 15610 16209 4045
mp 369 16210 4045
imp 1727 11752
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 11758 1433
imp 1427 16217
imp 16218 89
imp 16216 16219
imp 16220 89
imp 16221 89
imp 11736 16222
imp 16223 89
imp 16224 89
imp 1715 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 1714 16230
imp 16231 1750
imp 16232 89
= 752 1296
imp 16234 89
all 16235
imp 16236 89
imp 16237 2585
imp 4865 206
imp 16239 89
imp 16238 16240
imp 16241 89
imp 4245 16242
imp 16233 16243
imp 1714 16244
all 16245
all 16246
all 16247
imp 16248 89
imp 1234 16249
imp 16250 89
imp 1727 11886
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 16256 12350
imp 16257 89
imp 16258 89
imp 11870 16259
imp 16260 89
imp 16261 89
imp 1715 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 1714 16267
imp 16268 1750
imp 16269 89
imp 8939 2585
= 4764 127
imp 16272 89
all 16273
imp 16274 89
imp 16275 206
imp 16276 89
imp 16271 16277
imp 16278 89
imp 10779 16279
imp 16270 16280
imp 1714 16281
all 16282
all 16283
all 16284
imp 16285 89
imp 1387 16286
imp 16287 89
imp 4245 10788
imp 16270 16289
imp 1714 16290
all 16291
all 16292
all 16293
imp 16294 89
imp 1234 16295
imp 16296 89
= 0 127
spec 4521 127 4522
= 260 16069
imp 16300 89
all 16301
imp 16302 89
+ 16074 142
= 680 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16303 16309
imp 16310 89
= 3504 16128
imp 16312 89
all 16313
imp 16314 89
+ 16133 261
= 777 16316
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
imp 16315 16321
imp 16322 89
= 7 16128
imp 16324 89
all 16325
imp 16326 89
+ 16133 5
= 777 16328
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
imp 16327 16333
imp 16334 89
imp 16335 5428
imp 16323 16336
* 4454 777
s 16338
= 184 16339
imp 16340 89
all 16341
imp 16342 89
* 1 16339
+ 16344 17
= 810 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 16343 16350
imp 16351 89
= 7 16339
imp 16353 89
all 16354
imp 16355 89
+ 16344 5
= 810 16357
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
imp 16356 16362
imp 16363 89
imp 16364 119
imp 16352 16365
all 16366
* 282 810
s 16368
= 184 16369
imp 16370 89
all 16371
imp 16372 89
* 1 16369
+ 16374 17
= 1249 16375
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
imp 16373 16380
imp 16381 89
= 7 16369
imp 16383 89
all 16384
imp 16385 89
+ 16374 5
= 1249 16387
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
imp 16386 16392
imp 16393 89
imp 16394 119
imp 16382 16395
all 16396
all 16397
= 1511 350
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 348 16403
imp 16404 89
= 1511 362
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
imp 361 16410
imp 16411 89
imp 16412 119
imp 16405 16413
all 16414
all 16415
all 16416
spec 375 673 4045
spec 16417 261 16418
spec 16398 259 16419
spec 16367 127 16420
spec 16337 70 16421
mp 16311 16422 4045
mp 16082 16423 4045
refl 127
law 16425
subst 2620 127 70 16424 16426
= 246 1965
imp 16428 89
all 16429
imp 16430 89
imp 441 16431
imp 540 16432
spec 448 17 4045
spec 16433 1 16434
imp 7877 89
spec 7872 17 7873
mp 15722 16437 15784
mp 1234 4045 4045
intro 16439
intro 16440
mp 16296 4045 16441
intro 16442
dne 16443
subst 206 0 17 4045 8104
mp 1233 16444 16445
intro 16446
mp 16436 16438 16447
mp 654 16435 16448
imp 4168 1350
imp 2312 4171
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 16455 12186
imp 16456 89
imp 16457 89
imp 16450 16458
imp 16459 89
imp 16460 89
imp 2280 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 2553 16466
imp 16467 2557
imp 16468 89
imp 1279 441
imp 16469 16470
imp 11401 11752
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 16476 12224
imp 16477 89
imp 16478 89
imp 11736 16479
imp 16480 89
imp 16481 89
imp 11369 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 2272 16487
imp 16488 11438
imp 16489 89
imp 770 1527
all 16491
all 16492
imp 16493 864
imp 16494 89
imp 16495 89
imp 393 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 16504 441
imp 16490 16505
all 16506
imp 16270 1703
all 16508
all 16509
spec 1756 810 4045
spec 16510 142 16511
spec 16507 5 16512
spec 16471 1 16513
mp 16067 16514 4045
mp 1129 16515 4045
mp 441 16449 16516
subst 441 70 127 16427 16517
mp 540 16299 16518
subst 2620 127 0 4045 16426
mp 16298 16519 16520
intro 16521
mp 1387 4045 16522
= 260 3623
imp 16524 89
all 16525
imp 16526 89
imp 16527 2111
= 4866 142
imp 16529 89
all 16530
imp 16531 89
imp 16532 1415
imp 16533 89
imp 16528 16534
imp 16535 89
imp 10721 89
all 16537
imp 4162 89
all 16539
imp 16540 89
spec 1808 142 4045
spec 16541 127 16542
= 3504 3845
imp 16544 89
all 16545
imp 16546 89
= 17 127
imp 16547 16548
= 5289 261
imp 16550 89
all 16551
imp 16552 89
imp 16553 1233
imp 16554 89
imp 16549 16555
imp 16556 89
= 142 810
imp 16558 89
= 13 142
= 3504 1249
imp 16561 89
all 16562
imp 16563 89
= 5 127
imp 16564 16565
= 5054 261
imp 16567 89
all 16568
imp 16569 89
imp 16570 1415
imp 16571 89
imp 16566 16572
= 3496 0
imp 16574 1509
= 64 4776
imp 16576 89
imp 12858 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16574 89
imp 16583 1598
imp 1552 16584
imp 16585 89
imp 16582 16586
imp 16587 89
imp 16588 89
imp 16575 16589
imp 16590 89
imp 16591 89
imp 12844 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 2635 16597
imp 16598 12880
imp 16599 89
= 4776 0
imp 16601 2273
= 64 4877
imp 16603 89
imp 12392 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 16601 89
imp 16610 2361
imp 2261 16611
imp 16612 89
imp 16609 16613
imp 16614 89
imp 16615 89
imp 16602 16616
imp 16617 89
imp 16618 89
imp 12377 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 2553 16624
imp 16625 12414
imp 16626 89
imp 2513 2865
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
imp 16632 11321
imp 16633 89
imp 16634 89
imp 11646 16635
imp 16636 89
imp 16637 89
imp 2499 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 2553 16643
imp 16644 2567
imp 16645 89
= 4251 1511
imp 16647 89
all 16648
imp 16649 89
imp 16650 2620
= 5150 673
imp 16652 89
all 16653
imp 16654 89
imp 16655 206
imp 16656 89
imp 16651 16657
imp 16658 89
imp 16646 16659
imp 16627 16660
imp 2553 16661
= 4877 0
imp 16663 1233
= 64 5623
imp 16665 89
imp 11401 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16663 89
imp 16672 11420
imp 11413 16673
imp 16674 89
imp 16671 16675
imp 16676 89
imp 16677 89
imp 16664 16678
imp 16679 89
imp 16680 89
imp 11369 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 2272 16686
imp 16687 11438
imp 16688 89
imp 11495 4085
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 16694 11464
imp 16695 89
imp 16696 89
imp 11181 16697
imp 16698 89
imp 16699 89
imp 11481 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 2272 16705
imp 16706 11517
imp 16707 89
= 3484 2282
imp 16709 89
all 16710
imp 16711 89
imp 16712 2585
= 5960 680
imp 16714 89
all 16715
imp 16716 89
imp 16717 206
imp 16718 89
imp 16713 16719
imp 16720 89
imp 16708 16721
imp 16689 16722
imp 2272 16723
all 16724
= 5623 0
imp 16726 1233
= 64 5734
imp 16728 89
imp 1727 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 16726 89
imp 16735 1433
imp 1427 16736
imp 16737 89
imp 16734 16738
imp 16739 89
imp 16740 89
imp 16727 16741
imp 16742 89
imp 16743 89
imp 1715 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 1714 16749
imp 16750 1750
imp 16751 89
imp 1224 4171
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
imp 16757 16016
imp 16758 89
imp 16759 89
imp 11206 16760
imp 16761 89
imp 16762 89
imp 1416 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
imp 1714 16768
imp 16769 2853
imp 16770 89
= 752 3505
imp 16772 89
all 16773
imp 16774 89
imp 16775 2585
+ 3505 1
= 16777 127
imp 16778 89
all 16779
imp 16780 89
imp 16781 206
imp 16782 89
imp 16776 16783
imp 16784 89
imp 16771 16785
imp 16752 16786
imp 1714 16787
all 16788
all 16789
all 16790
imp 16791 89
imp 4145 16792
mp 16791 4045 4045
intro 16794
intro 16795
mp 16793 4045 16796
intro 16797
dne 16798
spec 16790 142 16799
spec 16725 127 16800
spec 16662 5 16801
mp 2635 16802 4045
mp 16600 16803 4045
mp 10702 16804 4045
mp 16566 4045 4045
intro 16806
intro 16807
mp 16573 16805 16808
intro 16809
dne 16810
= 1344 1249
imp 16812 89
all 16813
imp 16814 89
imp 8359 89
imp 16816 4255
imp 7712 16817
spec 225 142 4045
spec 16818 810 16819
= 4251 6
imp 16821 89
all 16822
imp 16823 89
imp 16824 7712
spec 464 142 4045
spec 16825 810 16826
mp 16547 16827 4045
mp 16815 16820 16828
mp 16559 16829 4045
mp 16564 16811 16830
subst 1687 5 127 16831 4677
imp 3619 11557
all 16833
all 16834
= 4764 3625
imp 16836 89
all 16837
imp 16838 89
+ 3630 777
= 17 16840
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
imp 16839 16845
imp 16846 89
imp 16847 89
imp 16835 16848
imp 16849 89
imp 16850 89
imp 393 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 5154 4136
imp 16574 4136
imp 4534 5171
all 16862
all 16863
imp 16864 5317
imp 16865 89
imp 16866 89
imp 393 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 16577
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16583 5200
imp 5194 16881
imp 16882 89
imp 16880 16883
imp 16884 89
imp 16885 89
imp 16861 16886
imp 16887 89
imp 16888 89
imp 16860 16889
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
imp 5149 16894
imp 5216 2636
imp 16896 89
imp 16895 16897
imp 16898 89
= 261 1249
imp 16900 89
imp 11956 3979
imp 16601 3979
imp 3538 11973
all 16904
all 16905
imp 16906 5347
imp 16907 89
imp 16908 89
imp 393 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 16604
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16610 12002
imp 11996 16923
imp 16924 89
imp 16922 16925
imp 16926 89
imp 16927 89
imp 16903 16928
imp 16929 89
imp 16930 89
imp 16902 16931
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
imp 11952 16936
imp 12018 4136
imp 16938 89
imp 16937 16939
imp 16940 89
imp 3841 5076
all 16942
all 16943
= 4866 3847
imp 16945 89
all 16946
imp 16947 89
+ 3852 810
= 17 16949
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 16948 16954
imp 16955 89
imp 16956 89
imp 16944 16957
imp 16958 89
imp 16959 89
imp 393 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 12789 206
imp 16968 16969
imp 16941 16970
imp 16901 16971
imp 2553 16972
= 673 1511
imp 16974 89
= 59 3505
imp 16976 89
all 16977
imp 16978 89
= 1 2282
imp 1686 16980
imp 16979 16981
all 16982
imp 16983 89
imp 11996 16984
imp 16985 89
= 16777 51
imp 16987 89
all 16988
imp 16989 89
imp 16990 2862
imp 16663 2862
* 5 5623
s 16993
+ 16994 1
= 16995 403
imp 16996 89
all 16997
imp 16998 89
+ 408 16993
= 142 17000
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 16999 17005
imp 17006 89
imp 328 17007
imp 3500 17008
all 17009
all 17010
imp 17011 5443
imp 17012 89
imp 17013 89
imp 393 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17022 16666
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
= 378 3505
imp 17028 89
all 17029
imp 17030 89
* 3505 1
= 17032 5
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 16672 17037
imp 17031 17038
imp 17039 89
imp 17027 17040
imp 17041 89
imp 17042 89
imp 16992 17043
imp 17044 89
imp 17045 89
imp 16991 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 16986 17051
imp 16986 89
imp 17053 3979
imp 17054 89
imp 17052 17055
imp 17056 89
imp 16864 4701
imp 17058 89
imp 17059 89
imp 393 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 13784 89
all 17069
imp 17070 89
imp 2272 17071
imp 17072 11517
imp 17073 89
imp 17074 206
imp 17068 17075
imp 17057 17076
imp 16975 17077
imp 2272 17078
all 17079
= 680 2282
imp 17081 89
= 59 3534
imp 17083 89
all 17084
imp 17085 89
= 1 3505
imp 1686 17087
imp 17086 17088
all 17089
imp 17090 89
imp 17031 17091
imp 17092 89
+ 3534 1
= 17094 51
imp 17095 89
all 17096
imp 17097 89
imp 17098 1350
imp 16726 1350
* 5 5734
s 17101
+ 17102 1
= 17103 403
imp 17104 89
all 17105
imp 17106 89
+ 408 17101
= 142 17108
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 17107 17113
imp 17114 89
imp 328 17115
imp 1292 17116
all 17117
all 17118
imp 17119 1312
imp 17120 89
imp 17121 89
imp 393 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 16729
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
= 378 3534
imp 17136 89
all 17137
imp 17138 89
* 3534 1
= 17140 5
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 16735 17145
imp 17139 17146
imp 17147 89
imp 17135 17148
imp 17149 89
imp 17150 89
imp 17100 17151
imp 17152 89
imp 17153 89
imp 17099 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17093 17159
imp 17093 89
imp 17161 1233
imp 17162 89
imp 17160 17163
imp 17164 89
imp 12065 1082
imp 17166 89
imp 17167 89
imp 393 17168
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
imp 11660 1418
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 1234 11585
imp 5042 17182
imp 17183 89
imp 17181 17184
imp 17185 89
imp 17186 89
imp 1417 17187
imp 17188 89
imp 17189 89
imp 11645 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 11534 17195
imp 17196 11682
imp 17197 89
imp 17198 206
imp 17176 17199
imp 17165 17200
imp 17082 17201
imp 11534 17202
all 17203
all 17204
= 127 3505
imp 17206 89
= 59 3496
imp 17208 89
all 17209
imp 17210 89
= 1 3534
imp 1686 17212
imp 17211 17213
all 17214
imp 17215 89
imp 17139 17216
imp 17217 89
+ 3496 1
= 17219 51
imp 17220 89
all 17221
imp 17222 89
imp 17223 1350
= 5734 0
imp 17225 1350
* 5 5856
s 17227
+ 17228 1
= 17229 403
imp 17230 89
all 17231
imp 17232 89
+ 408 17227
= 142 17234
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 17233 17239
imp 17240 89
imp 328 17241
imp 1292 17242
all 17243
all 17244
imp 17245 1312
imp 17246 89
imp 17247 89
imp 393 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
= 64 5856
imp 17257 89
imp 17256 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
= 378 3496
imp 17264 89
all 17265
imp 17266 89
imp 17225 89
* 3496 1
= 17269 5
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 17268 17274
imp 17267 17275
imp 17276 89
imp 17263 17277
imp 17278 89
imp 17279 89
imp 17226 17280
imp 17281 89
imp 17282 89
imp 17224 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17218 17288
imp 17218 89
imp 17290 1233
imp 17291 89
imp 17289 17292
imp 17293 89
imp 1011 17008
all 17295
all 17296
imp 17297 1082
imp 17298 89
imp 17299 89
imp 393 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 17308 2703
imp 17294 17309
imp 17207 17310
imp 2626 17311
all 17312
all 17313
all 17314
= 5856 0
imp 17316 1350
= 64 5967
imp 17318 89
imp 1541 17319
imp 17320 89
imp 17321 89
all 17322
imp 17323 89
imp 17316 89
imp 17325 1598
imp 1552 17326
imp 17327 89
imp 17324 17328
imp 17329 89
imp 17330 89
imp 17317 17331
imp 17332 89
imp 17333 89
imp 1508 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
imp 2635 17339
imp 17340 2663
imp 17341 89
imp 17342 2704
imp 2628 17343
imp 2626 17344
all 17345
all 17346
all 17347
all 17348
spec 2712 3534 4045
spec 17349 810 17350
spec 17315 142 17351
spec 17205 673 17352
spec 17080 261 17353
spec 16973 1 17354
mp 2635 17355 4045
mp 16559 17356 4045
mp 16899 17357 4045
mp 16859 17358 4045
mp 10721 17359 4045
subst 2585 1 0 17360 8558
add0 127
law 17362
subst 14695 0 1 17361 17363
subst 16560 127 5 16832 17364
= 12136 0
imp 17366 1350
= 64 11336
imp 17368 89
imp 1541 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17366 89
imp 17375 1598
imp 1552 17376
imp 17377 89
imp 17374 17378
imp 17379 89
imp 17380 89
imp 17367 17381
imp 17382 89
imp 17383 89
imp 1508 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 2635 17389
imp 17390 2663
imp 17391 89
imp 11337 1509
imp 11288 11341
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 11350
imp 17399 89
imp 17400 89
imp 17393 17401
imp 17402 89
imp 17403 89
imp 11273 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 2553 17409
imp 17410 11310
imp 17411 89
= 127 25
imp 12789 17413
imp 11335 17414
imp 17412 17415
imp 11368 2273
imp 11370 2273
imp 3619 11387
all 17419
all 17420
imp 17421 5092
imp 17422 89
imp 17423 89
imp 393 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17432 11404
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 11423
imp 17438 89
imp 17439 89
imp 17418 17440
imp 17441 89
imp 17442 89
imp 17417 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 2272 17448
imp 11436 1509
imp 17450 89
imp 17449 17451
imp 17452 89
imp 11401 4085
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 11464
imp 17459 89
imp 17460 89
imp 4083 17461
imp 17462 89
imp 17463 89
imp 11369 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 2272 17469
imp 17470 11438
imp 17471 89
= 142 8
imp 11519 17473
imp 17472 17474
imp 17453 17475
all 17476
all 11688
* 2282 142
= 17479 0
imp 17480 1350
* 3505 261
= 64 17482
imp 17483 89
imp 11705 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
imp 17480 89
imp 17490 5118
imp 5112 17491
imp 17492 89
imp 17489 17493
imp 17494 89
imp 17495 89
imp 17481 17496
imp 17497 89
imp 17498 89
imp 11689 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 5053 17504
imp 17505 11731
imp 17506 89
imp 11792 1588
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 1553 5118
imp 5112 17513
imp 17514 89
imp 17512 17515
imp 17516 89
imp 17517 89
imp 1572 17518
imp 17519 89
imp 17520 89
imp 11778 17521
imp 17522 89
imp 17523 89
all 17524
imp 17525 89
imp 5053 17526
imp 17527 11814
imp 17528 89
imp 17529 2530
imp 11777 17530
imp 17507 17531
all 17532
all 17533
all 17534
imp 207 17535
imp 3988 17536
imp 11839 2457
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 2425 5200
imp 5194 17543
imp 17544 89
imp 17542 17545
imp 17546 89
imp 17547 89
imp 2455 17548
imp 17549 89
imp 17550 89
imp 11822 17551
imp 17552 89
imp 17553 89
all 17554
imp 17555 89
imp 5149 17556
imp 17557 11865
imp 17558 89
imp 11884 2479
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 2274 5200
imp 5194 17565
imp 17566 89
imp 17564 17567
imp 17568 89
imp 17569 89
imp 2477 17570
imp 17571 89
imp 17572 89
imp 11868 17573
imp 17574 89
imp 17575 89
all 17576
imp 17577 89
imp 5149 17578
imp 17579 11909
imp 17580 89
imp 17581 11934
imp 17559 17582
all 17583
all 17584
all 17585
imp 207 17586
imp 2454 17587
all 17588
spec 2579 142 4045
spec 17589 680 17590
spec 17537 261 17591
mp 4145 4045 4045
intro 17593
intro 17594
mp 16793 4045 17595
intro 17596
dne 17597
mp 4145 17592 17598
= 0 261
= 246 673
imp 17601 89
all 17602
imp 17603 89
spec 4521 261 4522
imp 16944 7891
imp 17606 89
imp 17607 89
imp 393 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
imp 17616 441
imp 16941 17617
imp 16990 1233
imp 1180 17008
all 17620
all 17621
imp 17622 1367
imp 17623 89
imp 17624 89
imp 393 17625
imp 17626 89
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 17633 16666
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
imp 17638 17040
imp 17639 89
imp 17640 89
imp 16664 17641
imp 17642 89
imp 17643 89
imp 17619 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 16986 17649
imp 17053 1415
imp 17651 89
imp 17650 17652
imp 17653 89
imp 770 5171
all 17655
all 17656
imp 17657 864
imp 17658 89
imp 17659 89
imp 393 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 441
imp 17654 17669
all 17670
imp 16752 1703
all 17672
all 17673
spec 1756 3534 4045
spec 17674 810 17675
spec 17671 673 17676
spec 17618 261 17677
mp 16899 17678 4045
mp 16859 17679 4045
mp 17604 17605 17680
subst 2547 261 0 4045 8307
mp 17600 17681 17682
intro 17683
mp 2274 17599 17684
spec 17478 17 17685
spec 17477 5 17686
spec 17416 1 17687
imp 1415 1509
imp 11288 4382
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 17694 6309
imp 17695 89
imp 17696 89
imp 17689 17697
imp 17698 89
imp 17699 89
imp 11273 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 2553 17705
imp 17706 11310
imp 17707 89
* 680 261
s 12136
+ 17710 1
s 3845
* 17712 1511
s 17713
= 17711 17714
imp 17715 89
all 17716
imp 17717 89
* 1 17714
+ 17719 12136
= 2282 17720
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 17718 17725
imp 17726 89
= 4866 17714
imp 17728 89
all 17729
imp 17730 89
+ 17719 810
= 2282 17732
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
imp 17731 17737
imp 17738 89
s 4538
* 17740 2282
s 17741
= 5289 17742
imp 17743 89
all 17744
imp 17745 89
* 1 17742
+ 17747 1249
= 3505 17748
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
imp 17746 17753
imp 17754 89
= 7 17742
imp 17756 89
all 17757
imp 17758 89
+ 17747 5
= 3505 17760
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
imp 17759 17765
imp 17766 89
= 810 1
imp 17767 17768
imp 17755 17769
s 3542
* 17771 3505
s 17772
= 184 17773
imp 17774 89
all 17775
imp 17776 89
* 1 17773
+ 17778 17
= 3534 17779
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
imp 17777 17784
imp 17785 89
= 7 17773
imp 17787 89
all 17788
imp 17789 89
+ 17778 5
= 3534 17791
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
imp 17790 17796
imp 17797 89
imp 17798 119
imp 17786 17799
all 17800
* 282 3534
s 17802
= 184 17803
imp 17804 89
all 17805
imp 17806 89
* 1 17803
+ 17808 17
= 3496 17809
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
imp 17807 17814
imp 17815 89
= 7 17803
imp 17817 89
all 17818
imp 17819 89
+ 17808 5
= 3496 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17820 17826
imp 17827 89
imp 17828 119
imp 17816 17829
all 17830
all 17831
= 4776 350
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 348 17837
imp 17838 89
= 4776 362
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
imp 361 17844
imp 17845 89
imp 17846 119
imp 17839 17847
all 17848
all 17849
all 17850
spec 375 1511 4045
spec 17851 1249 17852
spec 17832 3623 17853
spec 17801 777 17854
spec 17770 17709 17855
mp 17739 17856 4045
mp 17727 17857 4045
subst 17708 777 17709 17858 4045
mp 17392 17688 17859
mp 10702 17860 4045
mp 10721 17861 4045
subst 7911 8 127 17365 17862
mp 16548 4045 17863
intro 17864
mp 16571 4045 4045
intro 17866
intro 17867
mp 16573 16805 17868
intro 17869
dne 17870
= 810 142
= 5150 5
imp 17873 89
all 17874
imp 17875 89
imp 12135 17876
spec 125 810 4045
spec 17877 142 17878
subst 2629 142 810 4045 7914
mp 17872 17879 17880
mp 16570 17871 17881
subst 1687 5 0 17882 4677
imp 5185 2639
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 2645 5200
imp 5194 17889
imp 17890 89
imp 17888 17891
imp 17892 89
imp 17893 89
imp 4054 17894
imp 17895 89
imp 17896 89
imp 5155 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 5149 17902
imp 17903 5218
imp 17904 89
imp 12076 4139
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 4145 12002
imp 11996 17911
imp 17912 89
imp 17910 17913
imp 17914 89
imp 17915 89
imp 4137 17916
imp 17917 89
imp 17918 89
imp 12062 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 11952 17924
imp 17925 12098
imp 17926 89
imp 17927 2266
imp 16968 17928
imp 16941 17929
imp 11952 17930
imp 16990 1415
imp 17297 1046
imp 17933 89
imp 17934 89
imp 393 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17943 1418
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 1234 17037
imp 17031 17949
imp 17950 89
imp 17948 17951
imp 17952 89
imp 17953 89
imp 1417 17954
imp 17955 89
imp 17956 89
imp 17932 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 16986 17962
imp 17053 206
imp 17964 89
imp 17963 17965
imp 17966 89
imp 17967 11528
imp 17068 17968
imp 17057 17969
imp 16986 17970
all 17971
imp 17098 1415
imp 1011 17116
all 17974
all 17975
imp 17976 1046
imp 17977 89
imp 17978 89
imp 393 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 1418
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 1234 17145
imp 17139 17993
imp 17994 89
imp 17992 17995
imp 17996 89
imp 17997 89
imp 1417 17998
imp 17999 89
imp 18000 89
imp 17973 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 17093 18006
imp 17161 206
imp 18008 89
imp 18007 18009
imp 18010 89
imp 18011 1687
imp 17176 18012
imp 17165 18013
imp 17093 18014
all 18015
all 18016
imp 1323 17258
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 17268 1288
imp 1248 18023
imp 18024 89
imp 18022 18025
imp 18026 89
imp 18027 89
imp 17226 18028
imp 18029 89
imp 18030 89
imp 2762 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 2626 18036
imp 18037 2784
imp 18038 89
imp 18039 2756
imp 2626 18040
all 18041
all 18042
all 18043
spec 2792 3534 4045
spec 18044 810 18045
spec 18017 673 18046
spec 17972 261 18047
spec 17931 1 18048
subst 2591 142 810 4045 4045
mp 5149 18049 18050
mp 16899 18051 4045
mp 16859 18052 4045
imp 1651 1233
imp 1180 860
all 18055
all 18056
imp 18057 1367
imp 18058 89
imp 18059 89
imp 393 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
imp 18068 4139
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 4145 1619
imp 1685 18074
imp 18075 89
imp 18073 18076
imp 18077 89
imp 18078 89
imp 10570 18079
imp 18080 89
imp 18081 89
imp 18054 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 2591 18087
imp 2592 1415
imp 18089 89
imp 18088 18090
imp 18091 89
subst 18092 142 810 4045 4045
mp 17905 18053 18093
subst 2585 1 673 18094 8558
imp 5154 1509
imp 3654 5171
all 18097
all 18098
imp 18099 5021
imp 18100 89
imp 18101 89
imp 393 18102
imp 18103 89
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 16577
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
imp 18115 16883
imp 18116 89
imp 18117 89
imp 16575 18118
imp 18119 89
imp 18120 89
imp 18096 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 5149 18126
imp 5216 1350
imp 18128 89
imp 18127 18129
imp 18130 89
imp 16601 1415
imp 12076 16604
imp 18133 89
imp 18134 89
all 18135
imp 18136 89
imp 18137 16925
imp 18138 89
imp 18139 89
imp 18132 18140
imp 18141 89
imp 18142 89
imp 12062 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 11952 18148
imp 18149 12098
imp 18150 89
imp 18151 8231
imp 16941 18152
imp 16663 1415
imp 17943 16666
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 18159 17040
imp 18160 89
imp 18161 89
imp 18154 18162
imp 18163 89
imp 18164 89
imp 17932 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 16986 18170
imp 18171 17965
imp 18172 89
imp 18173 119
imp 17654 18174
all 18175
imp 16726 1415
imp 1224 16729
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
imp 18182 16738
imp 18183 89
imp 18184 89
imp 18177 18185
imp 18186 89
imp 18187 89
imp 1416 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 1714 18193
imp 18194 2853
imp 18195 89
imp 18196 119
imp 16752 18197
all 18198
all 18199
spec 2860 3534 4045
spec 18200 810 18201
spec 18176 673 18202
spec 18153 127 18203
mp 16899 18204 4045
imp 1651 2273
imp 3619 860
all 18207
all 18208
imp 18209 5092
imp 18210 89
imp 18211 89
imp 393 18212
imp 18213 89
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 16604
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 16610 1619
imp 1685 18226
imp 18227 89
imp 18225 18228
imp 18229 89
imp 18230 89
imp 16602 18231
imp 18232 89
imp 18233 89
imp 18206 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 2591 18239
imp 2592 1509
imp 18241 89
imp 18240 18242
imp 18243 89
subst 18244 142 810 4045 4045
mp 18131 18205 18245
subst 2266 673 127 18246 8267
spec 3 127 4045
subst 15714 127 673 18247 18248
subst 15714 673 1 18095 18249
subst 16560 0 5 17883 18250
subst 7911 8 127 18251 17862
mp 16548 4045 18252
intro 18253
mp 16559 17865 18254
intro 18255
dne 18256
intro 18257
mp 16549 4045 18258
= 13 0
= 5054 3845
imp 18261 89
all 18262
imp 18263 89
= 5150 4538
imp 18265 89
all 18266
imp 18267 89
= 5722 5
imp 18269 89
all 18270
imp 18271 89
imp 18272 17876
imp 18268 18273
= 5960 17
imp 18275 89
all 18276
imp 18277 89
= 5960 5
imp 18279 89
all 18280
imp 18281 89
imp 123 18282
imp 18278 18283
all 18284
spec 140 810 4045
spec 18285 3623 18286
spec 18274 142 18287
spec 117 810 4045
mp 18264 18288 18289
mp 16553 18290 4045
mp 16570 17871 18291
subst 1687 5 0 18292 4677
= 2 0
= 5289 1249
imp 18295 89
all 18296
imp 18297 89
spec 196 810 4045
= 5722 673
imp 18300 89
all 18301
imp 18302 89
imp 7712 18272
imp 18303 18304
= 5844 17
imp 18306 89
all 18307
imp 18308 89
= 5844 5
imp 18310 89
all 18311
imp 18312 89
imp 123 18313
imp 18309 18314
all 18315
spec 140 3623 4045
spec 18316 142 18317
spec 18305 810 18318
mp 16553 18319 4045
imp 8359 7712
spec 125 142 4045
spec 18321 810 18322
mp 16558 18323 4045
mp 16815 18320 18324
mp 18298 18299 18325
intro 18326
mp 16559 17356 18327
mp 16899 18328 4045
mp 16859 18329 4045
mp 10721 18330 4045
subst 2585 1 0 18331 8558
subst 18294 0 1 18332 15447
subst 18260 0 5 18293 18333
subst 7911 8 0 18334 17862
intro 18335
mp 16554 18259 18336
intro 18337
mp 16557 4045 18338
intro 18339
gen 18340
mp 16538 16543 18341
intro 18342
dne 18343
mp 16536 4045 18344
intro 18345
gen 18346
mp 11175 11180 18347
intro 18348
dne 18349
intro 18350
intro 18351
intro 18352
gen 18353
gen 18354
gen 18355
mp 16285 16523 18356
intro 18357
intro 18358
* 262 673
s 18360
= 752 18361
imp 18362 89
all 18363
imp 18364 89
* 1 18361
+ 18366 127
= 680 18367
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
imp 18365 18372
imp 18373 89
* 876 680
s 18375
= 7 18376
imp 18377 89
all 18378
imp 18379 89
* 1 18376
+ 18381 5
= 777 18382
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
imp 18380 18387
imp 18388 89
imp 9802 2585
= 5266 127
imp 18391 89
all 18392
imp 18393 89
imp 18394 206
imp 18395 89
imp 18390 18396
imp 18397 89
imp 2855 18398
imp 12341 18399
imp 1714 18400
all 18401
all 18402
all 18403
imp 18404 89
imp 207 18405
imp 18406 89
imp 18389 18407
= 1344 810
imp 18409 89
all 18410
imp 18411 89
= 3504 810
imp 18413 89
all 18414
imp 18415 89
= 1344 262
imp 18417 89
all 18418
imp 18419 89
= 1503 876
imp 18421 89
all 18422
imp 18423 89
imp 4255 7712
imp 18424 18425
= 2275 5
imp 18427 89
all 18428
imp 18429 89
imp 123 18430
imp 10838 18431
all 18432
spec 140 142 4045
spec 18433 259 18434
spec 18426 777 18435
spec 117 142 4045
mp 18420 18436 18437
mp 18416 18438 4045
mp 18412 4045 18439
spec 18408 17 18440
mp 18374 18441 4045
mp 16297 18359 18442
intro 18443
mp 16082 4045 4045
intro 18445
intro 18446
mp 16084 4045 18447
intro 18448
dne 18449
mp 16082 18444 18450
intro 18451
mp 1129 4045 4045
intro 18453
intro 18454
mp 16084 4045 18455
intro 18456
dne 18457
mp 1129 18452 18458
intro 18459
mp 16085 4045 4045
intro 18461
intro 18462
mp 16087 4045 18463
intro 18464
dne 18465
mp 16085 18460 18466
intro 18467
mp 16067 4045 4045
intro 18469
intro 18470
mp 16087 4045 18471
intro 18472
dne 18473
mp 16067 18468 18474
intro 18475
mp 16088 18476 4045
mp 16288 4045 18477
intro 18478
gen 18479
mp 16090 4045 18480
intro 18481
dne 18482
mp 16251 4045 18483
intro 18484
gen 18485
mp 16093 16211 18486
intro 18487
dne 18488
mp 16048 4045 18489
intro 18490
gen 18491
mp 15991 16008 18492
intro 18493
dne 18494
intro 18495
gen 18496
intro 18497
intro 18498
gen 18499
mp 15713 15989 18500
mp 15662 15678 18501
intro 18502
mp 2937 4045 4045
intro 18504
intro 18505
mp 2939 4045 18506
intro 18507
dne 18508
mp 2937 18503 18509
intro 18510
mp 2939 4045 10321
intro 18512
dne 18513
mp 766 18511 18514
intro 18515
mp 2940 4045 4045
intro 18517
intro 18518
mp 2942 4045 18519
intro 18520
dne 18521
mp 2940 18516 18522
intro 18523
mp 2942 4045 9249
intro 18525
dne 18526
mp 393 18524 18527
intro 18528
mp 2943 18529 4045
mp 15628 4045 18530
intro 18531
gen 18532
mp 2945 4045 18533
intro 18534
dne 18535
mp 15606 4045 18536
intro 18537
gen 18538
mp 2948 4045 18539
intro 18540
dne 18541
intro 18542
gen 18543
gen 18544
gen 18545
mp 2994 15597 18546
intro 18547
mp 2852 4045 4045
intro 18549
intro 18550
mp 2854 4045 18551
intro 18552
dne 18553
mp 1748 18554 4045
subst 2585 1 0 18555 8558
mp 1749 4045 4045
intro 18557
intro 18558
mp 1751 4045 18559
intro 18560
dne 18561
mp 1748 18562 4045
subst 2074 0 1 18556 18563
mp 119 4045 18564
intro 18565
imp 10644 2074
imp 2781 18567
imp 10678 2639
imp 18569 89
imp 18570 89
all 18571
imp 18572 89
imp 18573 2648
imp 18574 89
imp 18575 89
imp 2950 18576
imp 18577 89
imp 18578 89
imp 10664 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 10718 119
imp 18584 18585
all 18586
imp 2351 1782
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 1387 2361
imp 2261 18593
imp 18594 89
imp 18592 18595
imp 18596 89
imp 18597 89
imp 1351 18598
imp 18599 89
imp 18600 89
imp 2337 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 2513 1782
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
imp 18611 18595
imp 18612 89
imp 18613 89
imp 1780 18614
imp 18615 89
imp 18616 89
imp 2499 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18622 119
imp 18606 18623
all 18624
all 18625
spec 2833 17 4045
spec 18626 127 18627
spec 18587 5 18628
spec 18568 1 18629
mp 1747 4045 4045
intro 18631
intro 18632
mp 1751 4045 18633
intro 18634
dne 18635
mp 1714 18636 4045
mp 1746 18630 18637
mp 2851 4045 4045
intro 18639
intro 18640
mp 2854 4045 18641
intro 18642
dne 18643
mp 1714 18644 4045
mp 2850 18638 18645
mp 119 4045 18646
intro 18647
mp 1748 18566 18648
intro 18649
dne 18650
intro 18651
intro 18652
gen 18653
gen 18654
gen 18655
gen 18656
mp 2861 18548 18657
intro 18658
imp 10678 1588
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 18664 1601
imp 18665 89
imp 18666 89
imp 1716 18667
imp 18668 89
imp 18669 89
imp 10664 18670
imp 18671 89
imp 18672 89
all 18673
= 1379 261
imp 18675 89
imp 1541 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 6523 89
imp 1553 18682
imp 1552 18683
imp 18684 89
imp 18681 18685
imp 18686 89
imp 18687 89
imp 1510 18688
imp 18689 89
imp 18690 89
imp 1508 18691
imp 18692 89
imp 2273 1509
= 1058 673
imp 18695 89
imp 11288 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
= 2320 127
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
imp 2274 18706
imp 2261 18707
imp 18708 89
imp 18701 18709
imp 18710 89
imp 18711 89
imp 18694 18712
imp 18713 89
imp 18714 89
imp 11273 18715
imp 18716 89
imp 2312 2479
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
imp 18722 2487
imp 18723 89
imp 18724 89
imp 2281 18725
imp 18726 89
imp 18727 89
imp 2280 18728
imp 18729 89
imp 18730 11008
imp 18717 18731
= 7274 680
imp 18733 89
imp 17432 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
= 11415 142
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
imp 2645 18744
imp 11413 18745
imp 18746 89
imp 18739 18747
imp 18748 89
imp 18749 89
imp 5060 18750
imp 18751 89
imp 18752 89
imp 17417 18753
imp 18754 89
imp 11495 2639
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 2645 11420
imp 11413 18761
imp 18762 89
imp 18760 18763
imp 18764 89
imp 18765 89
imp 4054 18766
imp 18767 89
imp 18768 89
imp 11481 18769
imp 18770 89
imp 18771 8375
imp 18755 18772
all 18773
imp 11538 2636
imp 4136 2636
imp 3841 11557
all 18777
all 18778
imp 18779 7891
imp 18780 89
imp 18781 89
imp 393 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
= 1058 777
imp 18791 89
imp 18790 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 5260 89
imp 4145 18798
imp 5042 18799
imp 18800 89
imp 18797 18801
imp 18802 89
imp 18803 89
imp 18776 18804
imp 18805 89
imp 18806 89
imp 18775 18807
imp 18808 89
imp 11660 4139
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
imp 4145 11585
imp 5042 18815
imp 18816 89
imp 18814 18817
imp 18818 89
imp 18819 89
imp 4137 18820
imp 18821 89
imp 18822 89
imp 11645 18823
imp 18824 89
imp 18825 11266
imp 18809 18826
all 18827
all 18828
imp 3979 1350
= 1058 810
imp 18831 89
imp 11705 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
= 5113 127
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
imp 3988 18842
imp 5112 18843
imp 18844 89
imp 18837 18845
imp 18846 89
imp 18847 89
imp 18830 18848
imp 18849 89
imp 18850 89
imp 11689 18851
imp 18852 89
imp 11792 3982
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 3988 5118
imp 5112 18859
imp 18860 89
imp 18858 18861
imp 18862 89
imp 18863 89
imp 5229 18864
imp 18865 89
imp 18866 89
imp 11778 18867
imp 18868 89
imp 18869 1610
imp 18853 18870
all 18871
all 18872
all 18873
imp 11839 1543
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
= 5195 127
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
imp 1553 18884
imp 5194 18885
imp 18886 89
imp 18879 18887
imp 18888 89
imp 18889 89
imp 1510 18890
imp 18891 89
imp 18892 89
imp 11822 18893
imp 18894 89
imp 11927 1610
imp 18895 18896
all 18897
all 18898
all 18899
all 18900
spec 1617 261 4045
spec 18901 142 18902
spec 18874 127 18903
spec 18829 5 18904
spec 18774 17 18905
spec 18732 1 18906
mp 18693 18907 4045
mp 18672 18908 4045
mp 8657 4045 18909
intro 18910
gen 18911
mp 18674 4045 18912
intro 18913
dne 18914
mp 37 4045 18915
intro 18916
gen 18917
mp 2811 4045 18918
intro 18919
dne 18920
intro 18921
intro 18922
gen 18923
gen 18924
gen 18925
gen 18926
mp 2834 18659 18927
intro 18928
imp 1183 6926
imp 18930 89
imp 18931 89
imp 393 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 13547 1708
imp 18940 18941
imp 1295 6553
imp 18943 89
imp 18944 89
imp 393 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 4959 2620
imp 18953 18954
all 18955
imp 1575 1082
imp 18957 89
imp 18958 89
imp 393 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 17074 1687
imp 18967 18968
all 18969
all 18970
imp 2635 18971
spec 2760 127 4045
spec 18972 17 18973
mp 2626 18974 4045
spec 18956 5 18975
spec 18942 1 18976
mp 1093 18977 4045
mp 2702 18978 4045
intro 18979
intro 18980
intro 18981
intro 18982
gen 18983
gen 18984
gen 18985
gen 18986
gen 18987
mp 2793 18929 18988
intro 18989
imp 13487 1708
imp 18940 18991
imp 4956 2620
imp 18953 18993
all 18994
imp 17071 1687
imp 18967 18996
all 18997
all 18998
imp 1248 18999
spec 2748 127 4045
spec 19000 17 19001
mp 1427 4045 4045
intro 19003
intro 19004
mp 2625 4045 19005
intro 19006
dne 19007
mp 1427 19002 19008
spec 18995 5 19009
spec 18992 1 19010
mp 1093 19011 4045
imp 13547 13487
imp 2635 19013
imp 4444 4441
imp 1693 19015
all 19016
spec 2753 5 4045
spec 19017 127 19018
spec 19014 1 19019
mp 2626 19020 4045
mp 2702 19021 4045
mp 2696 19012 19022
intro 19023
intro 19024
gen 19025
gen 19026
intro 19027
gen 19028
gen 19029
mp 2761 18990 19030
intro 19031
mp 1802 4045 4045
intro 19033
intro 19034
mp 1803 4045 19035
intro 19036
dne 19037
mp 1693 19038 4045
intro 19039
intro 19040
gen 19041
gen 19042
gen 19043
mp 2754 19032 19044
intro 19045
= 52 17
imp 19047 89
imp 1727 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
= 1428 51
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
imp 2454 19058
imp 1427 19059
imp 19060 89
imp 19053 19061
imp 19062 89
imp 19063 89
imp 4380 19064
imp 19065 89
imp 19066 89
imp 1715 19067
imp 19068 89
imp 1233 1350
imp 1323 1418
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 2685
imp 19076 89
imp 19077 89
imp 19070 19078
imp 19079 89
imp 19080 89
imp 2762 19081
imp 19082 89
imp 2529 2620
all 19084
imp 19083 19085
imp 13608 1687
all 19087
imp 13484 19088
all 19089
imp 11660 1588
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 1553 11585
imp 5042 19096
imp 19097 89
imp 19095 19098
imp 19099 89
imp 19100 89
imp 1572 19101
imp 19102 89
imp 19103 89
imp 11645 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 1687
all 19110
imp 4953 19111
all 19112
all 19113
spec 1818 127 4045
spec 19114 5 19115
spec 19090 17 19116
spec 19086 51 19117
imp 206 1350
imp 1323 2716
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
= 1283 51
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 207 19129
imp 1248 19130
imp 19131 89
imp 19124 19132
imp 19133 89
imp 19134 89
imp 19119 19135
imp 19136 89
imp 19137 89
imp 2762 19138
imp 19139 89
imp 1727 19140
imp 1248 19141
imp 1586 2716
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
= 1554 51
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
imp 207 19152
imp 1552 19153
imp 19154 89
imp 19147 19155
imp 19156 89
imp 19157 89
imp 2714 19158
imp 19159 89
imp 19160 89
imp 1571 19161
imp 19162 89
imp 16126 19163
imp 1552 19164
all 19165
spec 2741 127 4045
spec 19166 17 19167
spec 19142 5 19168
mp 1427 19169 4045
mp 1093 19170 4045
mp 19069 19118 19171
spec 18991 1 19172
mp 2696 19173 4045
intro 19174
intro 19175
gen 19176
gen 19177
intro 19178
gen 19179
gen 19180
mp 2749 19046 19181
intro 19182
imp 722 2584
imp 1427 19184
spec 14231 17 14232
spec 19185 51 19186
mp 1480 19187 4045
mp 1466 19188 4045
mp 14227 14228 19189
intro 19190
dne 19191
intro 19192
mp 1467 4045 19193
imp 1057 441
imp 1129 441
all 19196
spec 1706 17 4045
mp 654 19198 14514
spec 19197 5 19199
spec 19195 1 19200
mp 875 19201 4045
mp 441 13000 19202
mp 4519 19203 11164
intro 19204
mp 206 19205 4045
intro 19206
dne 19207
intro 19208
mp 2714 4045 19209
imp 53 89
imp 875 19211
imp 19212 89
spec 2719 1 4045
mp 875 4045 4045
mp 53 19215 7439
intro 19216
mp 19213 19214 19217
intro 19218
mp 2721 4045 19219
= 51 17
spec 13934 17 13935
mp 1480 19222 4045
subst 1708 17 51 4045 7562
mp 19221 19223 19224
intro 19225
spec 1646 17 4045
mp 2725 19227 4045
mp 9273 19226 19228
intro 19229
intro 19230
intro 19231
mp 2728 19220 19232
intro 19233
mp 2731 19210 19234
intro 19235
mp 2734 19194 19236
intro 19237
intro 19238
intro 19239
gen 19240
gen 19241
gen 19242
mp 2742 19183 19243
intro 19244
imp 1586 1658
imp 19246 89
imp 19247 89
all 19248
imp 19249 89
imp 1664 1598
imp 1552 19251
imp 19252 89
imp 19250 19253
imp 19254 89
imp 19255 89
imp 1656 19256
imp 19257 89
imp 19258 89
imp 1571 19259
imp 19260 89
imp 19261 89
all 19262
imp 19263 89
imp 2635 19264
imp 19265 3948
imp 19266 89
imp 19267 206
spec 1701 127 4045
spec 19268 1 19269
imp 10678 4382
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
imp 2454 1598
imp 1552 19276
imp 19277 89
imp 19275 19278
imp 19279 89
imp 19280 89
imp 4380 19281
imp 19282 89
imp 19283 89
imp 10664 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 2635 19289
imp 19290 10700
imp 19291 89
imp 397 1115
all 19293
all 19294
imp 19295 8540
imp 19296 89
imp 19297 89
imp 393 19298
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
imp 19303 89
all 19304
imp 19305 89
imp 397 1265
all 19307
all 19308
imp 19309 968
imp 19310 89
imp 19311 89
imp 393 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19320 980
spec 982 142 4045
spec 19321 5 19322
imp 672 1265
all 19324
all 19325
imp 19326 6797
imp 19327 89
imp 19328 89
imp 393 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
imp 2592 5253
spec 2596 261 4045
spec 19338 142 19339
mp 2661 19340 4045
spec 16969 17 19341
mp 2665 19342 4045
subst 19337 17 0 19343 4045
mp 19306 19323 19344
subst 19292 5 51 19345 4045
mp 13093 19270 19346
mp 206 4045 19347
intro 19348
imp 13547 206
imp 6517 89
all 4445
imp 3153 19352
spec 2600 5 4045
spec 19353 127 19354
imp 1378 1288
imp 16504 1598
all 19357
= 1428 261
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
imp 875 2361
all 19364
all 19365
imp 1288 19366
imp 2635 19367
spec 2610 127 4045
spec 19368 142 19369
mp 2626 19370 4045
imp 19362 2627
imp 2627 19362
imp 19373 89
imp 19372 19374
imp 1287 5428
imp 5428 1287
imp 19377 89
imp 19376 19378
imp 19379 89
imp 2591 19380
imp 2635 19381
spec 2618 127 4045
spec 19382 142 19383
mp 2626 19384 4045
mp 2635 19385 4045
mp 19372 4045 4045
intro 19387
intro 19388
mp 19375 19386 19389
intro 19390
dne 19391
mp 19362 19392 4045
mp 2627 4045 19393
intro 19394
mp 19363 19371 19395
spec 19358 17 19396
spec 19356 5 19397
mp 2676 19398 4045
mp 19351 19355 19399
spec 19350 1 19400
mp 2702 19401 4045
mp 206 4045 19402
intro 19403
mp 2661 19349 19404
intro 19405
dne 19406
intro 19407
intro 19408
intro 19409
intro 19410
intro 19411
gen 19412
gen 19413
gen 19414
gen 19415
gen 19416
gen 19417
mp 2713 19245 19418
intro 19419
mp 1685 15072 6498
mp 15071 19421 15074
intro 19422
mp 3094 15095 19423
intro 19424
mp 2612 4045 19425
spec 92 5 4045
subst 931 5 1 4045 19427
intro 19428
mp 2200 19426 19429
intro 19430
intro 19431
intro 19432
gen 19433
gen 19434
mp 2619 19420 19435
intro 19436
imp 1007 1433
all 19438
imp 2606 19439
all 19440
imp 979 1482
all 19442
ind 2606
spec 2603 17 4045
mp 1714 19445 4045
imp 397 860
all 19447
all 19448
imp 19449 968
imp 19450 89
imp 19451 89
imp 393 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 19460 980
spec 982 5 4045
spec 19461 1 19462
mp 979 19463 4045
subst 1432 1 51 19464 4045
mp 2725 19446 19465
intro 19466
intro 19467
gen 19468
mp 19443 19444 19469
imp 7643 1027
all 19471
all 19472
imp 19473 7663
imp 19474 89
imp 19475 89
imp 393 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
= 5 7274
imp 19485 89
imp 1727 19486
imp 19487 89
imp 19488 89
all 19489
imp 19490 89
imp 19484 19491
imp 880 1115
all 19493
all 19494
imp 19495 996
imp 19496 89
imp 19497 89
imp 393 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
= 5 6183
imp 19507 89
imp 1279 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19506 19513
all 19514
spec 1068 17 4045
spec 19515 5 19516
spec 19492 1 19517
mp 1007 19518 4045
* 5 142
= 1283 19520
imp 19521 89
all 19522
imp 19523 89
= 1283 142
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
imp 7464 89
imp 1598 19530
imp 18682 19531
imp 2553 19532
imp 2361 2430
imp 2325 19534
imp 2272 19535
all 19536
spec 2256 142 4045
spec 19537 1 19538
spec 19533 127 19539
mp 2635 19540 4045
imp 1727 1598
spec 19542 1 4045
mp 1057 19543 4045
mp 1288 19541 19544
mp 19529 19545 4045
subst 1597 5 1058 4045 4045
mp 19524 19546 19547
intro 19548
intro 19549
mp 1059 4045 4045
intro 19551
intro 19552
mp 1061 4045 19553
intro 19554
dne 19555
mp 1059 19550 19556
intro 19557
mp 1057 4045 4045
intro 19559
intro 19560
mp 1061 4045 19561
intro 19562
dne 19563
mp 1057 19558 19564
intro 19565
mp 1062 19566 4045
mp 1392 4045 19567
intro 19568
gen 19569
mp 1064 19519 19570
intro 19571
dne 19572
intro 19573
gen 19574
intro 19575
gen 19576
mp 19441 19470 19577
intro 19578
intro 19579
gen 19580
gen 19581
mp 2611 19437 19582
intro 19583
mp 2584 13936 14443
mp 13909 19585 13938
intro 19586
spec 1646 1 4045
mp 1645 19588 4045
mp 980 19587 19589
intro 19590
intro 19591
gen 19592
mp 2604 19584 19593
intro 19594
mp 1803 4045 6372
intro 19596
dne 19597
mp 1695 19598 4045
mp 206 4045 19599
intro 19600
imp 2850 206
imp 2696 206
all 19603
imp 1482 19604
spec 1626 5 4045
spec 19605 17 19606
mp 4313 19607 4045
spec 19602 1 19608
mp 1801 19609 19039
mp 206 4045 19610
intro 19611
mp 1695 19601 19612
intro 19613
dne 19614
intro 19615
gen 19616
intro 19617
gen 19618
gen 19619
mp 2601 19595 19620
intro 19621
intro 19599
gen 19623
intro 19624
gen 19625
gen 19626
mp 2597 19622 19627
intro 19628
= 1 18
mp 2561 4045 4045
intro 19631
intro 19632
mp 2563 4045 19633
intro 19634
dne 19635
mp 2555 19636 4045
subst 1687 5 0 19637 4677
mp 2566 4045 4045
intro 19639
intro 19640
mp 2568 4045 19641
intro 19642
dne 19643
mp 2555 19644 4045
subst 2585 1 0 19645 8558
subst 18294 0 1 19646 15447
subst 18260 0 5 19638 19647
refl 8
law 19649
subst 19630 8 0 19648 19650
mp 2556 4045 4045
intro 19652
intro 19653
mp 2558 4045 19654
intro 19655
dne 19656
mp 2555 19657 4045
subst 7911 0 8 19651 19658
mp 2530 4045 19659
intro 19660
= 2417 0
imp 19662 1509
* 680 673
= 64 19664
imp 19665 89
imp 11456 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 19662 89
imp 19672 11420
imp 11413 19673
imp 19674 89
imp 19671 19675
imp 19676 89
imp 19677 89
imp 19663 19678
imp 19679 89
imp 19680 89
imp 11441 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
imp 12216 2639
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19691 18763
imp 19692 89
imp 19693 89
imp 2637 19694
imp 19695 89
imp 19696 89
imp 12201 19697
imp 19698 89
imp 19699 89
all 19700
imp 19701 89
imp 13608 17413
imp 19702 19703
imp 19686 19704
imp 11538 2273
= 19664 0
imp 19707 2273
imp 16835 5092
imp 19709 89
imp 19710 89
imp 393 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
= 64 12630
imp 19720 89
imp 19719 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 19707 89
imp 19727 11585
imp 5042 19728
imp 19729 89
imp 19726 19730
imp 19731 89
imp 19732 89
imp 19708 19733
imp 19734 89
imp 19735 89
imp 19706 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 11620 4139
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
imp 19746 18817
imp 19747 89
imp 19748 89
imp 10570 19749
imp 19750 89
imp 19751 89
imp 11606 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 11660 2639
imp 19758 89
imp 19759 89
all 19760
imp 19761 89
imp 2645 11585
imp 5042 19763
imp 19764 89
imp 19762 19765
imp 19766 89
imp 19767 89
imp 4054 19768
imp 19769 89
imp 19770 89
imp 11645 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
imp 19776 17473
imp 19757 19777
imp 19741 19778
all 19779
= 12630 0
imp 19781 1350
= 64 12417
imp 19783 89
imp 11705 19784
imp 19785 89
imp 19786 89
all 19787
imp 19788 89
imp 19781 89
imp 19790 5118
imp 5112 19791
imp 19792 89
imp 19789 19793
imp 19794 89
imp 19795 89
imp 19782 19796
imp 19797 89
imp 19798 89
imp 11689 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 11750 3982
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 18861
imp 19810 89
imp 19811 89
imp 3980 19812
imp 19813 89
imp 19814 89
imp 11734 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 11792 4139
imp 19821 89
imp 19822 89
all 19823
imp 19824 89
imp 4145 5118
imp 5112 19826
imp 19827 89
imp 19825 19828
imp 19829 89
imp 19830 89
imp 4137 19831
imp 19832 89
imp 19833 89
imp 11778 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19839 2530
imp 19820 19840
imp 19804 19841
all 19842
all 19843
* 810 142
= 19845 0
imp 19846 1350
* 1249 261
= 64 19848
imp 19849 89
imp 11839 19850
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
imp 19846 89
imp 19856 5200
imp 5194 19857
imp 19858 89
imp 19855 19859
imp 19860 89
imp 19861 89
imp 19847 19862
imp 19863 89
imp 19864 89
imp 11822 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
imp 11884 2865
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 2871 5200
imp 5194 19876
imp 19877 89
imp 19875 19878
imp 19879 89
imp 19880 89
imp 2863 19881
imp 19882 89
imp 19883 89
imp 11868 19884
imp 19885 89
imp 19886 89
all 19887
imp 19888 89
imp 11930 2530
imp 19889 19890
imp 19870 19891
all 19892
all 19893
all 19894
imp 207 19895
imp 2274 19896
imp 2272 19897
imp 12095 2530
imp 12056 19899
imp 12016 19900
all 19901
all 19902
all 19903
imp 207 19904
imp 2454 19905
imp 11534 19906
all 19907
spec 2541 261 4045
spec 19908 142 19909
spec 19898 127 19910
mp 2553 19911 4045
mp 1553 19912 4045
mp 1387 19913 4045
spec 19844 17 19914
spec 19780 5 19915
spec 19705 1 19916
mp 2554 4045 4045
intro 19918
intro 19919
mp 2558 4045 19920
intro 19921
dne 19922
mp 2553 19923 4045
mp 2476 19917 19924
mp 2560 4045 4045
intro 19926
intro 19927
mp 2563 4045 19928
intro 19929
dne 19930
mp 2553 19931 4045
mp 2498 19925 19932
mp 2565 4045 4045
intro 19934
intro 19935
mp 2568 4045 19936
intro 19937
dne 19938
mp 2553 19939 4045
mp 2529 19933 19940
mp 2530 4045 19941
intro 19942
mp 2555 19661 19943
intro 19944
dne 19945
intro 19946
intro 19947
intro 19948
gen 19949
gen 19950
gen 19951
intro 19952
intro 19953
gen 19954
gen 19955
gen 19956
mp 2580 19629 19957
intro 19958
= 127 18
= 142 2373
imp 19781 1415
imp 11792 19784
imp 19963 89
imp 19964 89
all 19965
imp 19966 89
imp 19967 19793
imp 19968 89
imp 19969 89
imp 19962 19970
imp 19971 89
imp 19972 89
imp 11778 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
+ 142 127
= 1 19979
imp 19978 19980
imp 11368 2374
imp 19662 2374
imp 2383 11387
all 19984
all 19985
imp 19986 2404
imp 19987 89
imp 19988 89
imp 393 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
= 2416 19664
imp 19998 89
imp 19997 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
= 11415 69
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
imp 19672 20009
imp 11413 20010
imp 20011 89
imp 20004 20012
imp 20013 89
imp 20014 89
imp 19983 20015
imp 20016 89
imp 20017 89
imp 19982 20018
imp 20019 89
= 19979 0
imp 11538 20021
imp 19707 20021
+ 1249 810
= 184 20024
imp 20025 89
all 20026
imp 20027 89
imp 20028 11557
all 20029
all 20030
+ 777 680
s 20032
* 20033 5
s 20034
= 752 20035
imp 20036 89
all 20037
imp 20038 89
* 1 20035
+ 20040 127
= 17 20041
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
imp 20039 20046
imp 20047 89
imp 20048 89
imp 20031 20049
imp 20050 89
imp 20051 89
imp 393 20052
imp 20053 89
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
all 20058
imp 20059 89
imp 20060 19721
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 20065 19730
imp 20066 89
imp 20067 89
imp 20023 20068
imp 20069 89
imp 20070 89
imp 20022 20071
imp 20072 89
imp 12418 1415
imp 5185 12422
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
imp 12428 5200
imp 5194 20080
imp 20081 89
imp 20079 20082
imp 20083 89
imp 20084 89
imp 20074 20085
imp 20086 89
imp 20087 89
imp 5155 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
+ 261 142
= 1 20094
imp 20093 20095
all 20096
imp 20073 20097
imp 12446 1415
imp 12076 12450
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 12456 12002
imp 11996 20105
imp 20106 89
imp 20104 20107
imp 20108 89
imp 20109 89
imp 20099 20110
imp 20111 89
imp 20112 89
imp 12062 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 20118 1687
all 20119
imp 19975 20120
all 20121
imp 5185 1418
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
imp 1234 5200
imp 5194 20128
imp 20129 89
imp 20127 20130
imp 20131 89
imp 20132 89
imp 1417 20133
imp 20134 89
imp 20135 89
imp 5155 20136
imp 20137 89
imp 17943 1588
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
imp 1553 17037
imp 17031 20144
imp 20145 89
imp 20143 20146
imp 20147 89
imp 20148 89
imp 1572 20149
imp 20150 89
imp 20151 89
imp 17932 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20157 1687
all 20158
imp 20138 20159
all 20160
all 20161
spec 1818 680 4045
spec 20162 2417 20163
spec 20122 2373 20164
spec 20098 59 20165
= 1379 680
imp 20167 89
imp 12216 20168
imp 20169 89
imp 20170 89
all 20171
imp 20172 89
= 11415 17
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
imp 2645 20178
imp 11413 20179
imp 20180 89
imp 20173 20181
imp 20182 89
imp 20183 89
imp 2637 20184
imp 20185 89
imp 20186 89
imp 12201 20187
imp 20188 89
imp 12516 18792
imp 20190 89
imp 20191 89
all 20192
imp 20193 89
imp 20194 18801
imp 20195 89
imp 20196 89
imp 11274 20197
imp 20198 89
imp 20199 89
imp 12500 20200
imp 20201 89
imp 11571 2639
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
imp 20207 19765
imp 20208 89
imp 20209 89
imp 2637 20210
imp 20211 89
imp 20212 89
imp 11539 20213
imp 20214 89
* 1 163
= 20216 12630
imp 20217 89
imp 20060 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
= 5222 163
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
imp 19727 20228
imp 5042 20229
imp 20230 89
imp 20223 20231
imp 20232 89
imp 20233 89
imp 20023 20234
imp 20235 89
imp 20236 89
imp 20022 20237
imp 20238 89
imp 20215 20239
imp 20202 20240
imp 2645 20241
imp 4145 20242
imp 5053 20243
= 1379 810
imp 20245 89
imp 5103 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
= 5113 17
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
imp 3988 20256
imp 5112 20257
imp 20258 89
imp 20251 20259
imp 20260 89
imp 20261 89
imp 12378 20262
imp 20263 89
imp 20264 89
imp 5059 20265
imp 20266 89
imp 5058 1509
imp 3654 5076
all 20269
all 20270
imp 20271 5021
imp 20272 89
imp 20273 89
imp 393 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 20282 4139
imp 20283 89
imp 20284 89
all 20285
imp 20286 89
imp 20287 19828
imp 20288 89
imp 20289 89
imp 11274 20290
imp 20291 89
imp 20292 89
imp 20268 20293
imp 20294 89
= 20094 0
imp 5058 20296
imp 19781 20296
+ 1511 1249
= 184 20299
imp 20300 89
all 20301
imp 20302 89
imp 20303 5076
all 20304
all 20305
s 2379
* 20307 5
s 20308
= 752 20309
imp 20310 89
all 20311
imp 20312 89
* 1 20309
+ 20314 127
= 17 20315
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
imp 20313 20320
imp 20321 89
imp 20322 89
imp 20306 20323
imp 20324 89
imp 20325 89
imp 393 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 20331 89
all 20332
imp 20333 89
= 2416 12417
imp 20335 89
imp 20334 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
= 5113 69
imp 20342 89
all 20343
imp 20344 89
imp 20345 89
imp 19790 20346
imp 5112 20347
imp 20348 89
imp 20341 20349
imp 20350 89
imp 20351 89
imp 20298 20352
imp 20353 89
imp 20354 89
imp 20297 20355
imp 20356 89
imp 20295 20357
imp 20267 20358
imp 4145 20359
imp 3988 20360
imp 5149 20361
all 20362
imp 5154 2636
imp 2862 2636
imp 3841 5171
all 20366
all 20367
imp 20368 7891
imp 20369 89
imp 20370 89
imp 393 20371
imp 20372 89
imp 20373 89
all 20374
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
= 1379 1249
imp 20380 89
imp 20379 20381
imp 20382 89
imp 20383 89
all 20384
imp 20385 89
imp 5479 89
imp 2871 20387
imp 5194 20388
imp 20389 89
imp 20386 20390
imp 20391 89
imp 20392 89
imp 20365 20393
imp 20394 89
imp 20395 89
imp 20364 20396
imp 20397 89
imp 11884 3982
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
imp 3988 5200
imp 5194 20404
imp 20405 89
imp 20403 20406
imp 20407 89
imp 20408 89
imp 3980 20409
imp 20410 89
imp 20411 89
imp 11868 20412
imp 20413 89
+ 673 17
= 20415 0
imp 5154 20416
imp 12418 20416
+ 2282 777
= 184 20419
imp 20420 89
all 20421
imp 20422 89
imp 20423 5171
all 20424
all 20425
s 6632
* 20427 5
s 20428
= 752 20429
imp 20430 89
all 20431
imp 20432 89
* 1 20429
+ 20434 127
= 17 20435
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
imp 20433 20440
imp 20441 89
imp 20442 89
imp 20426 20443
imp 20444 89
imp 20445 89
imp 393 20446
imp 20447 89
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
all 20452
imp 20453 89
= 2416 12420
imp 20455 89
imp 20454 20456
imp 20457 89
imp 20458 89
all 20459
imp 20460 89
= 5195 69
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
imp 12428 20466
imp 5194 20467
imp 20468 89
imp 20461 20469
imp 20470 89
imp 20471 89
imp 20418 20472
imp 20473 89
imp 20474 89
imp 20417 20475
imp 20476 89
imp 20414 20477
imp 20398 20478
imp 3988 20479
imp 2871 20480
imp 11952 20481
all 20482
all 20483
imp 4082 1350
= 1379 1511
imp 20486 89
imp 11987 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
= 11997 17
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
imp 4091 20497
imp 11996 20498
imp 20499 89
imp 20492 20500
imp 20501 89
imp 20502 89
imp 20485 20503
imp 20504 89
imp 20505 89
imp 11957 20506
imp 20507 89
imp 12037 2865
imp 20509 89
imp 20510 89
all 20511
imp 20512 89
imp 2871 12002
imp 11996 20514
imp 20515 89
imp 20513 20516
imp 20517 89
imp 20518 89
imp 2863 20519
imp 20520 89
imp 20521 89
imp 12023 20522
imp 20523 89
imp 11956 2374
imp 12446 2374
imp 2383 11973
all 20527
all 20528
imp 20529 2404
imp 20530 89
imp 20531 89
imp 393 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20537 89
all 20538
imp 20539 89
= 2416 12448
imp 20541 89
imp 20540 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
= 11997 69
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
imp 12456 20552
imp 11996 20553
imp 20554 89
imp 20547 20555
imp 20556 89
imp 20557 89
imp 20526 20558
imp 20559 89
imp 20560 89
imp 20525 20561
imp 20562 89
imp 20524 20563
imp 20508 20564
imp 2871 20565
imp 4091 20566
imp 16986 20567
all 20568
all 20569
all 20570
imp 16990 1350
imp 1292 17008
all 20573
all 20574
imp 20575 1312
imp 20576 89
imp 20577 89
imp 393 20578
imp 20579 89
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
all 20584
imp 20585 89
= 1379 2282
imp 20587 89
imp 20586 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
= 17032 17
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
imp 4177 20598
imp 17031 20599
imp 20600 89
imp 20593 20601
imp 20602 89
imp 20603 89
imp 16450 20604
imp 20605 89
imp 20606 89
imp 20572 20607
imp 20608 89
imp 17633 1588
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
imp 20614 20146
imp 20615 89
imp 20616 89
imp 1716 20617
imp 20618 89
imp 20619 89
imp 17619 20620
imp 20621 89
imp 16990 2374
* 1511 142
= 20624 0
imp 20625 2374
imp 2383 17008
all 20627
all 20628
imp 20629 2404
imp 20630 89
imp 20631 89
imp 393 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
all 20638
imp 20639 89
* 2282 261
= 2416 20641
imp 20642 89
imp 20640 20643
imp 20644 89
imp 20645 89
all 20646
imp 20647 89
imp 20625 89
= 17032 69
imp 20650 89
all 20651
imp 20652 89
imp 20653 89
imp 20649 20654
imp 17031 20655
imp 20656 89
imp 20648 20657
imp 20658 89
imp 20659 89
imp 20626 20660
imp 20661 89
imp 20662 89
imp 20623 20663
imp 20664 89
imp 20622 20665
imp 20609 20666
imp 1553 20667
imp 4177 20668
imp 17093 20669
all 20670
all 20671
all 20672
all 20673
imp 17130 2314
imp 20675 89
imp 20676 89
all 20677
imp 20678 89
= 17140 17
imp 20680 89
all 20681
imp 20682 89
imp 20683 89
imp 2274 20684
imp 17139 20685
imp 20686 89
imp 20679 20687
imp 20688 89
imp 20689 89
imp 2281 20690
imp 20691 89
imp 20692 89
imp 17099 20693
imp 20694 89
imp 17098 1233
imp 1180 17116
all 20697
all 20698
imp 20699 1367
imp 20700 89
imp 20701 89
imp 393 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
all 20708
imp 20709 89
imp 20710 1588
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
imp 1553 17145
imp 17139 20716
imp 20717 89
imp 20715 20718
imp 20719 89
imp 20720 89
imp 1716 20721
imp 20722 89
imp 20723 89
imp 20696 20724
imp 20725 89
imp 17098 2374
imp 2383 17116
all 20728
all 20729
imp 20730 2404
imp 20731 89
imp 20732 89
imp 393 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
all 20739
imp 20740 89
imp 20741 2419
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
= 17140 69
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
imp 2425 20751
imp 17139 20752
imp 20753 89
imp 20746 20754
imp 20755 89
imp 20756 89
imp 2378 20757
imp 20758 89
imp 20759 89
imp 20727 20760
imp 20761 89
imp 20726 20762
imp 20695 20763
imp 1553 20764
imp 2274 20765
imp 17218 20766
all 20767
all 20768
all 20769
all 20770
all 20771
spec 2452 680 4045
spec 20772 673 20773
spec 20674 261 20774
spec 20571 127 20775
spec 20484 17 20776
spec 20363 5 20777
spec 20244 1 20778
mp 11534 20779 4045
mp 2645 20780 4045
mp 2274 20781 4045
mp 20189 20782 4045
mp 13589 20783 4045
mp 20020 20166 20784
spec 19981 142 20785
mp 19741 20786 4045
mp 19961 4045 20787
intro 20788
gen 20789
mp 13591 4045 20790
intro 20791
dne 20792
mp 19960 4045 20793
intro 20794
gen 20795
mp 2497 4045 20796
intro 20797
dne 20798
intro 20799
intro 20800
intro 20801
gen 20802
gen 20803
gen 20804
intro 20805
intro 20806
intro 20807
gen 20808
gen 20809
gen 20810
mp 2542 19959 20811
intro 20812
imp 11368 20021
imp 19662 20021
imp 20028 11387
all 20816
all 20817
imp 20818 20049
imp 20819 89
imp 20820 89
imp 393 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
* 1 529
= 20830 19664
imp 20831 89
imp 20829 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
= 11415 529
imp 20838 89
all 20839
imp 20840 89
imp 20841 89
imp 19672 20842
imp 11413 20843
imp 20844 89
imp 20837 20845
imp 20846 89
imp 20847 89
imp 20815 20848
imp 20849 89
imp 20850 89
imp 20814 20851
imp 20852 89
imp 12216 2314
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
imp 2274 20178
imp 11413 20859
imp 20860 89
imp 20858 20861
imp 20862 89
imp 20863 89
imp 2281 20864
imp 20865 89
imp 20866 89
imp 12201 20867
imp 20868 89
imp 11538 20296
imp 19707 20296
imp 20303 11557
all 20872
all 20873
imp 20874 20323
imp 20875 89
imp 20876 89
imp 393 20877
imp 20878 89
imp 20879 89
all 20880
imp 20881 89
imp 20882 89
all 20883
imp 20884 89
* 1 2059
= 20886 12630
imp 20887 89
imp 20885 20888
imp 20889 89
imp 20890 89
all 20891
imp 20892 89
= 5222 2059
imp 20894 89
all 20895
imp 20896 89
imp 20897 89
imp 19727 20898
imp 5042 20899
imp 20900 89
imp 20893 20901
imp 20902 89
imp 20903 89
imp 20871 20904
imp 20905 89
imp 20906 89
imp 20870 20907
imp 20908 89
imp 5282 2584
imp 5112 20910
spec 14231 777 14232
spec 20911 51 20912
mp 5042 20913 12126
mp 11538 20914 4045
mp 14227 14228 20915
intro 20916
dne 20917
intro 20918
mp 20870 4045 20919
= 0 19664
= 246 12630
imp 20922 89
all 20923
imp 20924 89
spec 4521 19664 4522
= 246 680
imp 20927 89
all 20928
imp 20929 89
= 246 777
imp 20931 89
all 20932
imp 20933 89
* 810 5
= 246 20935
imp 20936 89
all 20937
imp 20938 89
imp 441 20939
imp 12117 20940
spec 448 680 4045
spec 20941 673 20942
= 0 680
imp 20944 89
= 2 777
imp 20946 89
all 20947
imp 20948 89
spec 7872 680 7873
spec 112 680 4045
mp 20949 20950 20951
subst 206 0 680 4045 8104
mp 4136 4045 20953
intro 20954
mp 20945 20952 20955
mp 20934 20943 20956
= 0 673
imp 20958 89
= 2 680
imp 20960 89
all 20961
imp 20962 89
spec 7872 673 7873
spec 112 673 4045
mp 20963 20964 20965
subst 206 0 673 4045 8104
mp 2636 4045 20967
intro 20968
mp 20959 20966 20969
mp 20930 20957 20970
mp 20925 20926 20971
= 1 12630
refl 19664
law 20974
subst 20973 19664 0 4045 20975
mp 20921 20972 20976
intro 20977
mp 19707 20978 4045
intro 20979
dne 20980
intro 20981
mp 20871 4045 20982
s 2059
+ 20984 1
= 20985 20035
imp 20986 89
all 20987
imp 20988 89
+ 20040 2059
= 17 20990
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
imp 20989 20995
imp 20996 89
imp 20997 89
imp 20818 20998
imp 20999 89
imp 21000 89
imp 393 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
* 59 529
= 21010 19664
imp 21011 89
imp 21009 21012
imp 21013 89
spec 20891 59 4045
= 1140 20309
imp 21016 89
all 21017
imp 21018 89
+ 20314 1138
= 17 21020
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
imp 21019 21025
imp 21026 89
imp 21027 89
imp 20874 21028
imp 21029 89
imp 21030 89
imp 393 21031
imp 21032 89
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
all 21037
imp 21038 89
imp 12516 21039
imp 770 5076
all 21041
all 21042
imp 21043 864
imp 21044 89
imp 21045 89
imp 393 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
imp 6737 5076
all 21055
all 21056
* 673 127
s 21058
+ 21059 1
= 21060 6744
imp 21061 89
all 21062
imp 21063 89
+ 6749 21058
= 17 21065
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
imp 21064 21070
imp 21071 89
imp 21072 89
imp 21057 21073
imp 21074 89
imp 21075 89
imp 393 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 21054 21084
all 21085
imp 11445 3674
imp 21087 89
imp 21088 89
imp 393 21089
imp 21090 89
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
+ 3505 673
= 184 21098
imp 21099 89
all 21100
imp 21101 89
imp 21102 5171
all 21103
all 21104
+ 1511 142
s 21106
* 21107 5
s 21108
= 1140 21109
imp 21110 89
all 21111
imp 21112 89
* 1 21109
+ 21114 1138
= 17 21115
imp 21116 89
all 21117
imp 21118 89
imp 21119 89
imp 21113 21120
imp 21121 89
imp 21122 89
imp 21105 21123
imp 21124 89
imp 21125 89
imp 393 21126
imp 21127 89
imp 21128 89
all 21129
imp 21130 89
imp 21131 89
all 21132
imp 21133 89
imp 17668 21134
all 21135
all 21136
imp 19719 21137
imp 770 11973
all 21139
all 21140
imp 21141 864
imp 21142 89
imp 21143 89
imp 393 21144
imp 21145 89
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
all 21150
imp 21151 89
imp 1134 11973
all 21153
all 21154
imp 21155 1158
imp 21156 89
imp 21157 89
imp 393 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
imp 21152 21166
all 21167
all 21168
imp 21054 21169
all 21170
spec 1175 777 4045
spec 21171 261 21172
spec 21138 5 21173
mp 21097 21174 4045
spec 21086 142 21175
spec 21040 1 21176
mp 12216 21177 4045
mp 21009 4045 21178
* 69 2059
= 21180 1
* 7299 1379
* 2182 7299
= 21183 1
* 680 1379
* 777 7299
= 21186 11415
refl 21185
law 21188
subst 21187 1379 673 4045 21189
* 1 7299
= 21183 21191
refl 21182
law 21193
subst 21192 7299 680 4045 21194
subst 21184 21185 19664 21190 21195
* 5 2187
* 1 21197
= 1 21183
* 1 2187
* 5 21200
* 5 13432
* 17 21202
= 21203 1
* 64 2187
spec 6156 2187 6158
* 59 2187
* 69 13432
* 1 13432
= 21208 21209
refl 21207
law 21211
subst 21210 59 64 6164 21212
= 1 21208
* 163 1
* 127 59
= 21215 21216
all 21217
spec 86 5 4045
spec 21218 1 21219
spec 84 2187 21220
subst 21214 21207 21201 21221 21212
subst 21204 21207 21205 21213 21222
subst 21204 21205 21198 21206 21223
* 127 1379
* 5 21225
* 142 7299
* 17 21227
= 21228 70
= 21227 1
* 5 2059
= 21231 59
= 1428 7274
spec 66 127 4045
spec 21233 17 21234
refl 20830
law 21236
subst 21232 529 2187 21235 21237
* 1058 17
* 19520 1
* 5 1428
= 21240 21241
spec 85 127 6157
spec 21242 17 21243
* 450 17
* 1965 127
= 21246 1058
spec 21233 1 21234
refl 21245
law 21249
subst 21247 450 1058 21248 21250
= 1 21246
* 1965 1
* 142 59
= 21253 21254
* 1933 1
= 21256 5487
all 21257
spec 86 127 4045
spec 21258 1 21259
spec 21255 17 21260
subst 21252 21245 21225 21261 21250
subst 21230 21245 21239 21251 21262
subst 21230 21239 20830 21244 21263
subst 21230 20830 21200 21238 21264
refl 21226
law 21266
subst 21229 21225 21200 21265 21267
* 2182 1
* 17 1428
= 21269 21270
spec 21218 127 21219
spec 21271 1379 21272
subst 21184 21226 21201 21268 21273
subst 21184 21201 21198 21224 21274
subst 21199 21182 21198 21275 21194
* 64 529
* 6153 2059
= 21278 6154
refl 21277
law 21280
subst 21279 529 2187 21235 21281
= 21180 20886
refl 21010
law 21284
subst 21283 59 64 6164 21285
subst 21181 21277 21205 21282 21286
subst 21181 21205 21198 21206 21287
subst 21181 21198 21182 21276 21288
subst 21181 21182 19664 21196 21289
mp 21011 21179 21290
intro 21291
mp 21014 21015 21292
intro 21293
mp 20893 4045 21294
= 5222 142
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
= 5113 261
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
= 5113 1933
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
imp 5118 21310
imp 21305 21311
imp 5149 21312
imp 5200 20466
imp 20387 21314
imp 11952 21315
all 21316
spec 2256 777 4045
spec 21317 127 21318
spec 21313 17 21319
mp 5053 21320 4045
imp 4136 2273
= 7274 777
imp 21323 89
imp 19719 21324
imp 21325 89
imp 21326 89
all 21327
imp 21328 89
imp 4145 21300
imp 5042 21330
imp 21331 89
imp 21329 21332
imp 21333 89
imp 21334 89
imp 21322 21335
imp 21336 89
imp 21337 89
imp 19706 21338
imp 21339 89
imp 5058 2636
imp 3979 2636
imp 17616 3982
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21347 18861
imp 21348 89
imp 21349 89
imp 21342 21350
imp 21351 89
imp 21352 89
imp 21341 21353
imp 21354 89
imp 21355 18860
imp 5185 2865
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 21361 19878
imp 21362 89
imp 21363 89
imp 11646 21364
imp 21365 89
imp 21366 89
imp 5155 21367
imp 21368 89
imp 21369 19877
all 21370
imp 12076 1418
imp 21372 89
imp 21373 89
all 21374
imp 21375 89
imp 1234 12002
imp 11996 21377
imp 21378 89
imp 21376 21379
imp 21380 89
imp 21381 89
imp 1417 21382
imp 21383 89
imp 21384 89
imp 12062 21385
imp 21386 89
imp 21387 21378
all 21388
all 21389
spec 1454 777 4045
spec 21390 680 21391
spec 21371 261 21392
spec 21356 127 21393
mp 21340 21394 4045
mp 5042 21395 12126
mp 4145 21396 4045
mp 21300 21321 21397
imp 2636 1509
= 1058 680
imp 21400 89
imp 12516 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 2645 18798
imp 5042 21407
imp 21408 89
imp 21406 21409
imp 21410 89
imp 21411 89
imp 21399 21412
imp 21413 89
imp 21414 89
imp 12500 21415
imp 21416 89
imp 5103 4139
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 21422 19828
imp 21423 89
imp 21424 89
imp 21322 21425
imp 21426 89
imp 21427 89
imp 5059 21428
imp 21429 89
imp 21430 19827
imp 5185 3982
imp 21432 89
imp 21433 89
all 21434
imp 21435 89
imp 21436 20406
imp 21437 89
imp 21438 89
imp 5229 21439
imp 21440 89
imp 21441 89
imp 5155 21442
imp 21443 89
imp 21444 20405
all 21445
spec 21390 673 21391
spec 21446 142 21447
spec 21431 17 21448
mp 21417 21449 4045
mp 5042 21450 12126
mp 2645 21451 4045
mp 18798 21398 21452
intro 21453
intro 21454
mp 20900 21295 21455
intro 21456
mp 20903 20983 21457
intro 21458
mp 20906 20920 21459
intro 21460
intro 21461
mp 2313 4045 4045
intro 21463
intro 21464
mp 20854 4045 21465
intro 21466
dne 21467
mp 2313 21462 21468
intro 21469
mp 12216 4045 4045
intro 21471
intro 21472
mp 20854 4045 21473
intro 21474
dne 21475
mp 12216 21470 21476
intro 21477
mp 20855 21478 4045
mp 20909 4045 21479
intro 21480
gen 21481
mp 20857 4045 21482
intro 21483
dne 21484
intro 21485
mp 20860 4045 4045
intro 21487
intro 21488
mp 20862 4045 21489
intro 21490
dne 21491
mp 20860 21486 21492
intro 21493
mp 20858 4045 4045
intro 21495
intro 21496
mp 20862 4045 21497
intro 21498
dne 21499
mp 20858 21494 21500
intro 21501
mp 20863 4045 4045
intro 21503
intro 21504
mp 20865 4045 21505
intro 21506
dne 21507
mp 20863 21502 21508
intro 21509
mp 2281 4045 4045
intro 21511
intro 21512
mp 20865 4045 21513
intro 21514
dne 21515
mp 2281 21510 21516
intro 21517
mp 20866 4045 4045
intro 21519
intro 21520
mp 20868 4045 21521
intro 21522
dne 21523
mp 20866 21518 21524
intro 21525
mp 12201 4045 4045
intro 21527
intro 21528
mp 20868 4045 21529
intro 21530
dne 21531
mp 12201 21526 21532
intro 21533
mp 20869 21534 4045
intro 21535
mp 2315 4045 21465
intro 21537
dne 21538
mp 2313 21536 21539
intro 21540
mp 2312 4045 4045
intro 21542
intro 21543
mp 2315 4045 21544
intro 21545
dne 21546
mp 2312 21541 21547
intro 21548
mp 2316 21549 4045
mp 20853 4045 21550
intro 21551
gen 21552
mp 2318 4045 21553
intro 21554
dne 21555
intro 21556
mp 2327 4045 4045
intro 21558
intro 21559
mp 2329 4045 21560
intro 21561
dne 21562
mp 2327 21557 21563
intro 21564
mp 2319 4045 4045
intro 21566
intro 21567
mp 2329 4045 21568
intro 21569
dne 21570
mp 2319 21565 21571
intro 21572
mp 2330 4045 4045
intro 21574
intro 21575
mp 2332 4045 21576
intro 21577
dne 21578
mp 2330 21573 21579
intro 21580
mp 2332 4045 21513
intro 21582
dne 21583
mp 2281 21581 21584
intro 21585
mp 2333 4045 4045
intro 21587
intro 21588
mp 2335 4045 21589
intro 21590
dne 21591
mp 2333 21586 21592
intro 21593
mp 2280 4045 4045
intro 21595
intro 21596
mp 2335 4045 21597
intro 21598
dne 21599
mp 2280 21594 21600
intro 21601
mp 2336 21602 4045
intro 21603
intro 21604
intro 21605
intro 21606
intro 21607
gen 21608
gen 21609
gen 21610
gen 21611
gen 21612
gen 21613
gen 21614
mp 2453 20813 21615
intro 21616
imp 458 931
imp 931 458
imp 21619 89
imp 21618 21620
imp 658 2222
all 21622
imp 548 980
imp 480 21624
all 21625
= 59 161
imp 21627 89
all 21628
imp 21629 89
imp 21630 480
imp 480 21630
imp 21632 89
imp 21631 21633
imp 21634 89
imp 21626 21635
all 21636
spec 2248 5 4045
spec 21637 1 21638
spec 2246 17 21639
mp 2623 4045 4045
intro 21641
intro 21642
mp 2625 4045 21643
intro 21644
dne 21645
spec 2622 1 21646
mp 658 21647 4045
mp 1686 21648 4045
subst 658 1 127 21649 4045
mp 1991 4045 21650
intro 21651
dne 21652
intro 21653
intro 21654
gen 21655
mp 21623 21640 21656
mp 21618 4045 4045
intro 21658
intro 21659
mp 21621 21657 21660
intro 21661
dne 21662
mp 458 21663 4045
mp 931 4045 21664
intro 21665
intro 21666
intro 21667
intro 21668
gen 21669
gen 21670
gen 21671
mp 2257 21617 21672
intro 21673
imp 2191 480
imp 480 2191
imp 21676 89
imp 21675 21677
= 59 13432
imp 21679 89
all 21680
imp 21681 89
imp 21682 592
imp 592 21682
imp 21684 89
imp 21683 21685
imp 21686 89
imp 21626 21687
imp 21630 658
imp 658 21630
imp 21690 89
imp 21689 21691
imp 21692 89
imp 2224 21693
all 21694
spec 2236 5 4045
spec 21695 17 21696
spec 21688 1 21697
mp 2240 21698 4045
mp 21675 4045 4045
intro 21700
intro 21701
mp 21678 21699 21702
intro 21703
dne 21704
spec 7311 5 7312
subst 927 69 6153 21706 4045
mp 2191 21705 21707
intro 21708
mp 2241 4045 21709
subst 11139 69 6153 21706 11141
= 70 163
imp 21712 89
all 21713
imp 21714 89
imp 4312 21715
spec 461 1 4045
spec 460 5 21717
spec 21716 17 21718
mp 480 21719 4045
subst 927 6153 69 21711 21720
intro 21721
mp 2242 21710 21722
intro 21723
intro 21724
gen 21725
gen 21726
gen 21727
mp 2249 21674 21728
intro 21729
* 17 51
spec 53 17 4045
= 59 163
imp 21733 89
all 21734
imp 21735 89
imp 592 1645
imp 480 21737
all 21738
imp 21739 89
imp 2209 21740
imp 21741 89
imp 21742 89
imp 97 21743
imp 21744 89
= 55 127
imp 21746 89
all 21747
imp 21748 89
imp 658 1645
imp 592 21750
all 21751
imp 21752 89
imp 21749 21753
imp 21754 89
imp 21755 89
imp 2209 21756
imp 21757 89
= 59 2059
imp 21759 89
all 21760
imp 21761 89
* 142 51
= 59 21763
imp 21764 89
all 21765
imp 21766 89
imp 21762 21767
imp 21630 21768
imp 21758 21769
= 55 142
imp 21771 89
all 21772
imp 21773 89
imp 548 1645
imp 658 21775
all 21776
imp 21777 89
imp 21774 21778
imp 21779 89
imp 21780 89
imp 21749 21781
imp 21782 89
= 59 21731
imp 21784 89
all 21785
imp 21786 89
imp 2186 21787
imp 2191 21788
imp 21783 21789
all 21790
imp 2167 658
imp 548 21792
all 21793
imp 21794 89
imp 2159 21795
imp 21796 89
imp 21797 89
imp 2163 21798
imp 21799 89
imp 2181 2191
imp 2186 21801
imp 21800 21802
all 21803
all 21804
spec 2198 1 4045
spec 2197 5 21806
spec 21805 51 21807
spec 21791 17 21808
spec 21770 1 21809
spec 2220 1 4045
spec 2219 5 21811
mp 2224 21812 4045
mp 21745 21810 21813
= 1379 70
spec 21734 17 4045
subst 11166 70 1379 7313 11168
mp 21815 21816 21817
intro 21818
mp 21736 21814 21819
mp 2228 21820 4045
subst 927 21731 17 21732 21821
intro 21822
mp 2229 4045 21823
= 70 142
imp 21825 89
all 21826
imp 21827 89
= 70 1965
imp 21829 89
all 21830
imp 21831 89
imp 21828 21832
spec 460 17 21717
spec 21833 5 21834
mp 592 21835 4045
intro 21836
mp 2230 21824 21837
intro 21838
intro 21839
gen 21840
gen 21841
gen 21842
mp 2237 21730 21843
intro 21844
spec 97 5 4045
mp 2209 4045 21846
spec 97 1 4045
mp 97 4045 21848
spec 2201 1 4045
spec 2200 51 21850
spec 21622 1 4045
mp 592 21852 4045
mp 480 21853 4045
mp 980 21851 21854
intro 21855
intro 21856
gen 21857
mp 2212 21849 21858
intro 21859
mp 2215 21847 21860
intro 21861
intro 21862
gen 21863
gen 21864
mp 2221 21845 21865
intro 21866
gen 19429
gen 21868
mp 2202 21867 21869
intro 21870
* 127 673
= 59 21872
imp 21873 89
all 21874
imp 21875 89
= 59 884
imp 21877 89
all 21878
imp 21879 89
* 142 680
= 59 21881
imp 21882 89
all 21883
imp 21884 89
* 142 673
= 59 21886
imp 21887 89
all 21888
imp 21889 89
imp 21890 480
imp 21885 21891
all 21892
imp 21893 89
imp 21880 21894
imp 21895 89
imp 21896 89
imp 21876 21897
imp 21898 89
imp 21899 89
all 21900
* 261 777
= 59 21902
imp 21903 89
all 21904
imp 21905 89
imp 21906 1885
all 21907
imp 21908 89
imp 480 21909
imp 21910 89
imp 21911 89
imp 21885 21912
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
spec 2150 19520 4045
spec 21917 7299 21918
= 70 13432
imp 21920 89
all 21921
imp 21922 89
= 450 884
imp 21924 89
all 21925
imp 21926 89
= 450 21872
imp 21928 89
all 21929
imp 21930 89
mp 21896 4045 4045
intro 21932
intro 21933
mp 21898 4045 21934
intro 21935
dne 21936
mp 21893 4045 4045
intro 21938
intro 21939
mp 21895 21937 21940
intro 21941
dne 21942
spec 21892 17 21943
= 2177 2177
spec 21929 261 4045
refl 2177
law 21947
mp 21945 21946 21948
intro 21949
mp 21931 21944 21950
= 2182 2182
spec 21925 142 4045
refl 2182
law 21954
mp 21952 21953 21955
intro 21956
mp 21927 21951 21957
* 142 261
= 450 21959
imp 21960 89
all 21961
imp 21962 89
= 70 21959
imp 21964 89
all 21965
imp 21966 89
imp 931 1432
imp 1991 21968
all 6519
spec 935 17 4045
spec 21970 5 21971
spec 21969 13432 21972
= 450 21886
imp 21974 89
all 21975
imp 21976 89
= 450 21881
imp 21978 89
all 21979
imp 21980 89
* 261 680
= 59 21982
imp 21983 89
all 21984
imp 21985 89
imp 21986 592
imp 21906 21987
= 70 21886
imp 21989 89
all 21990
imp 21991 89
all 21988
imp 21993 89
imp 21992 21994
= 70 21881
imp 21996 89
all 21997
imp 21998 89
imp 21995 89
imp 22000 89
imp 21999 22001
mp 22000 4045 4045
intro 22003
intro 22004
mp 22002 4045 22005
intro 22006
dne 22007
mp 21993 4045 4045
intro 22009
intro 22010
mp 21995 22008 22011
intro 22012
dne 22013
spec 21988 17 22014
mp 21981 22015 4045
mp 21977 22016 4045
mp 454 21973 22017
* 261 673
= 59 22019
imp 22020 89
all 22021
imp 22022 89
* 14615 1
= 22024 1933
imp 22025 89
all 22026
imp 22027 89
imp 927 22028
* 6174 1
= 22030 6191
imp 22031 89
all 22032
imp 22033 89
imp 927 22034
all 22035
spec 2154 127 4045
spec 22036 1 22037
spec 22029 142 22038
imp 2546 2167
imp 2265 22040
= 1283 673
imp 22042 89
all 22043
imp 22044 89
all 22041
imp 22046 89
imp 22045 22047
= 1283 680
imp 22049 89
all 22050
imp 22051 89
imp 22048 89
imp 22053 89
imp 22052 22054
mp 22053 4045 4045
intro 22056
intro 22057
mp 22055 4045 22058
intro 22059
dne 22060
mp 22046 4045 4045
intro 22062
intro 22063
mp 22048 22061 22064
intro 22065
dne 22066
spec 22041 1 22067
= 21253 21881
imp 22069 89
all 22070
imp 22071 89
imp 22028 927
imp 1553 22073
imp 22034 927
imp 2274 22075
all 22076
spec 1243 127 4045
spec 22077 1 22078
spec 22074 673 22079
mp 1387 22080 4045
= 1 1965
subst 22082 450 5 4045 7566
mp 21999 4045 4045
intro 22084
intro 22085
mp 22002 4045 22086
intro 22087
dne 22088
subst 21906 5 450 22083 22089
mp 22072 22081 22090
mp 2546 22068 22091
= 21253 21886
imp 22093 89
all 22094
imp 22095 89
spec 22074 261 22079
mp 1387 22097 4045
mp 21992 4045 4045
intro 22099
intro 22100
mp 21995 22008 22101
intro 22102
dne 22103
subst 21986 5 450 22083 22104
mp 22096 22098 22105
mp 2167 22092 22106
mp 548 22039 22107
subst 22023 450 5 4045 22108
mp 21967 22018 22109
mp 21963 4045 22110
intro 22111
gen 22112
mp 930 21958 22113
intro 22114
dne 22115
mp 21923 4045 22116
intro 22117
gen 22118
mp 21901 21919 22119
intro 22120
dne 22121
mp 2191 4045 22122
intro 22123
= 1 2187
= 1058 0
spec 49 17 4045
subst 22126 0 5 4678 22127
refl 6153
law 22129
subst 22125 6153 0 22128 22130
spec 102 1 4045
subst 927 0 6153 22131 22132
mp 2191 4045 22133
intro 22134
mp 2454 22124 22135
intro 22136
dne 22137
intro 22138
intro 22139
intro 22140
gen 22141
gen 22142
gen 22143
gen 22144
gen 22145
mp 2199 21871 22146
intro 22147
* 2059 1
= 22149 161
imp 22150 89
all 22151
imp 22152 89
spec 22151 1 4045
* 2059 5
= 22155 1
* 127 70
* 142 163
= 22158 1428
refl 22157
law 22160
subst 22159 70 5 4045 22161
= 1 22158
= 22158 1
subst 22159 70 1379 7313 22161
subst 22164 21225 21200 21265 22165
subst 22163 22157 21200 22166 22161
* 2187 1
* 13432 5
= 22169 1
* 17 1058
* 127 19520
= 22172 1
* 1379 127
* 7299 1
* 5 450
= 22175 22176
spec 85 17 6157
spec 22177 127 22178
* 70 127
* 163 142
= 22181 7274
refl 22180
law 22183
subst 22182 70 1379 7313 22184
= 1 22181
all 21255
spec 86 17 4045
spec 22187 1 22188
spec 21217 127 22189
subst 22186 22180 22171 22190 22184
subst 22173 22180 22174 22185 22191
subst 22173 22174 21200 22179 22192
* 17 450
* 127 1965
= 22195 450
refl 22194
law 22197
subst 22196 450 1058 21248 22198
* 13432 1
* 127 1428
= 22200 22201
spec 22187 127 22188
spec 22202 1 22203
subst 22170 22194 22171 22199 22204
subst 22170 22171 21200 22193 22205
= 22155 64
refl 1235
law 22208
subst 22207 529 2187 21235 22209
subst 22156 22168 21200 22206 22210
subst 22156 21200 22157 22167 22211
subst 22156 22157 163 22162 22212
mp 1236 22154 22213
intro 22214
mp 22153 4045 22215
intro 22216
gen 22217
mp 926 4045 22218
intro 22219
dne 22220
intro 22221
gen 22222
gen 22223
gen 22224
mp 2155 22148 22225
intro 22226
imp 548 1885
all 22228
imp 22229 89
imp 480 22230
imp 22231 89
imp 22232 89
imp 658 22233
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
imp 14694 22238
= 25 142
imp 22240 89
all 22241
imp 22242 89
imp 22243 2145
all 22244
spec 2148 5 4045
spec 22245 5 22246
spec 22239 1 22247
mp 11096 22248 11151
gen 22249
gen 22250
mp 2151 22227 22251
intro 22252
= 25 282
imp 22254 89
all 22255
imp 22256 89
imp 22257 2145
all 22258
all 22259
imp 2148 22260
all 22261
imp 7619 2145
all 22263
all 22264
ind 2148
imp 592 1825
all 22267
imp 22268 89
imp 92 22269
imp 22270 89
imp 22271 89
imp 480 22272
imp 22273 89
spec 2143 1 4045
imp 14527 89
all 22276
imp 22277 89
imp 592 592
imp 480 22279
all 22280
imp 22281 89
imp 22278 22282
imp 22283 89
imp 22284 89
imp 927 22285
imp 22286 89
spec 1823 5 4045
mp 7619 22288 4045
subst 1687 5 0 22289 4677
spec 1833 1 4045
subst 22287 0 5 22290 22291
mp 22274 22275 22292
intro 22293
intro 22294
gen 22295
gen 22296
mp 22265 22266 22297
imp 1233 2585
= 1850 17
imp 22300 89
all 22301
imp 22302 89
imp 22303 89
imp 599 22304
imp 22305 89
imp 654 22306
imp 22307 89
imp 22299 22308
imp 22309 89
imp 22310 89
all 22311
spec 1883 1 4045
spec 1882 5 22313
imp 2136 89
all 22315
imp 22316 89
imp 2017 89
all 22318
= 25 261
imp 22320 89
all 22321
imp 22322 89
imp 22323 2145
imp 4619 2145
all 22325
spec 22326 1 4045
spec 22324 17 22327
= 7 259
imp 22329 89
all 22330
imp 22331 89
spec 464 1 4045
spec 463 127 22333
= 128 259
imp 22335 89
all 22336
imp 22337 89
imp 722 201
imp 2116 22339
spec 10989 17 10990
spec 22340 282 22341
mp 22307 4045 4045
intro 22343
intro 22344
mp 22309 4045 22345
intro 22346
dne 22347
mp 1233 4045 16445
intro 22349
mp 16436 16438 22350
mp 654 22348 22351
mp 599 4045 4045
intro 22353
intro 22354
mp 22305 22352 22355
intro 22356
dne 22357
mp 599 22342 22358
mp 22338 22359 4045
mp 22332 22334 22360
mp 544 22328 22361
imp 2167 2001
all 22363
imp 22364 89
imp 658 22365
imp 22366 89
imp 22367 89
imp 548 22368
imp 22369 89
imp 22370 89
all 22371
imp 22372 89
spec 22371 1 4045
imp 1509 16548
+ 1283 127
= 22376 142
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
imp 2058 22381
imp 22382 89
imp 6533 22383
imp 22384 89
imp 22375 22385
imp 22386 89
imp 2167 480
imp 658 22388
all 22389
imp 22390 89
imp 548 22391
imp 22392 89
imp 22393 89
imp 592 22394
imp 22395 89
imp 22396 22370
imp 22387 22397
= 5 142
imp 2273 22399
+ 1554 17
= 22401 261
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
imp 770 22406
imp 22407 89
imp 17604 22408
imp 22409 89
imp 22400 22410
imp 22411 89
imp 2546 480
imp 592 22413
all 22414
imp 22415 89
imp 2167 22416
imp 22417 89
imp 22418 89
imp 480 22419
imp 22420 89
imp 2546 22388
all 22422
imp 22423 89
imp 548 22424
imp 22425 89
imp 22426 89
imp 2167 22427
imp 22428 89
imp 22421 22429
imp 22412 22430
all 22431
imp 2636 2111
+ 2320 17
= 22434 127
imp 22435 89
all 22436
imp 22437 89
imp 22438 89
imp 1011 22439
imp 22440 89
imp 20930 22441
imp 22442 89
imp 22433 22443
imp 22444 89
imp 2265 480
imp 592 22446
all 22447
imp 22448 89
imp 2546 22449
imp 22450 89
imp 22451 89
imp 480 22452
imp 22453 89
imp 2265 1894
all 22455
imp 22456 89
imp 592 22457
imp 22458 89
imp 22459 89
imp 2546 22460
imp 22461 89
imp 22454 22462
imp 22445 22463
all 22464
all 22465
spec 2141 127 4045
spec 22466 17 22467
spec 22432 5 22468
spec 22398 1 22469
mp 2128 22470 4045
mp 2017 22471 4045
mp 2136 22374 22472
intro 22473
mp 22373 4045 22474
intro 22475
gen 22476
mp 22319 22362 22477
intro 22478
dne 22479
mp 22317 4045 22480
intro 22481
gen 22482
mp 22312 22314 22483
intro 22484
dne 22485
mp 2145 4045 22486
intro 22487
subst 22287 0 5 4678 22291
mp 22274 22275 22489
intro 22490
mp 2145 4045 22491
intro 22492
mp 2454 22488 22493
intro 22494
dne 22495
intro 22496
gen 22497
gen 22498
intro 22499
gen 22500
mp 22262 22298 22501
mp 2149 22253 22502
intro 22503
imp 548 22388
all 22505
imp 22506 89
imp 548 22507
imp 22508 89
imp 22509 89
imp 658 22510
imp 22511 89
imp 22512 22370
imp 2167 1885
all 22514
imp 22515 89
imp 480 22516
imp 22517 89
imp 22518 89
imp 548 22519
imp 22520 89
imp 592 22388
all 22522
imp 22523 89
imp 548 22524
imp 22525 89
imp 22526 89
imp 480 22527
imp 22528 89
imp 22521 22529
all 22530
spec 1905 17 4045
spec 22531 127 22532
spec 22513 1 22533
+ 142 1283
= 1943 22535
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
+ 142 6191
+ 261 1554
= 22543 22544
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 22396 22512
imp 22551 22552
+ 261 6202
+ 127 2320
= 22554 22555
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 548 22413
all 22563
imp 22564 89
imp 2167 22565
imp 22566 89
imp 22567 89
imp 658 22568
imp 22569 89
imp 22570 22421
imp 22562 22571
all 22572
* 777 5
+ 142 22574
+ 127 11415
= 22575 22576
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 658 22446
all 22584
imp 22585 89
imp 2546 22586
imp 22587 89
imp 22588 89
imp 592 22589
imp 22590 89
imp 22591 22454
imp 22583 22592
all 22593
all 22594
spec 2022 127 4045
spec 22595 5 22596
spec 22573 17 22597
spec 22553 1 22598
imp 1509 1708
+ 1283 5
= 22601 142
imp 22602 89
all 22603
imp 22604 89
imp 22605 89
imp 2068 22606
imp 22607 89
imp 6533 22608
imp 22609 89
imp 22600 22610
imp 22611 89
+ 17 6191
= 22613 22544
imp 22614 89
all 22615
imp 22616 89
imp 22617 89
all 22618
imp 22619 89
imp 22612 22620
imp 1415 2620
= 1868 261
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
imp 255 22627
imp 22628 89
imp 437 22629
imp 22630 89
imp 22622 22631
imp 22632 89
+ 673 450
= 1921 22634
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
all 22639
imp 22640 89
imp 22633 22641
all 22642
spec 2109 17 4045
spec 22643 127 22644
spec 22621 5 22645
mp 2128 22646 4045
mp 22542 22599 22647
mp 2017 22648 4045
mp 2009 22534 22649
intro 22650
intro 22651
gen 22652
gen 22653
gen 22654
gen 22655
mp 2142 22504 22656
intro 22657
imp 1233 206
+ 163 1
= 22660 142
imp 22661 89
imp 2027 22662
imp 22663 89
imp 22664 89
all 22665
imp 22666 89
imp 654 22667
imp 22668 89
imp 22659 22669
imp 22670 89
imp 22671 89
all 22672
= 1835 261
imp 22674 89
imp 599 22675
imp 22676 89
imp 22677 89
all 22678
imp 22679 89
imp 437 22680
imp 22681 89
imp 2045 22682
imp 22683 89
imp 22684 89
all 22685
imp 22686 89
spec 2053 17 4045
spec 22687 5 22688
+ 261 1428
= 1966 22690
imp 22691 89
all 22692
imp 22693 89
imp 22694 89
all 22695
imp 22696 89
spec 22695 1 4045
+ 5 70
* 17 0
+ 127 22700
= 22699 22701
spec 2101 0 4045
= 1921 1
+ 163 17
= 22705 1
* 127 0
+ 142 22707
= 1 22708
= 22708 1
+ 127 0
= 22708 143
refl 22701
law 22713
subst 22712 22700 0 11137 22714
subst 22710 22711 127 17363 22715
subst 22709 22701 127 22716 22714
imp 1233 16565
+ 450 17
= 22719 142
imp 22720 89
all 22721
imp 22722 89
imp 22723 89
imp 827 22724
imp 22725 89
imp 654 22726
imp 22727 89
imp 22718 22728
imp 22729 89
= 162 261
imp 22731 89
imp 2068 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 540 22737
imp 22738 89
imp 1780 22739
imp 22740 89
imp 1350 2620
+ 1428 5
= 22743 261
imp 22744 89
all 22745
imp 22746 89
imp 22747 89
imp 2027 22748
imp 22749 89
imp 540 22750
imp 22751 89
imp 22742 22752
imp 22753 89
imp 22754 22661
imp 22741 22755
= 14616 673
imp 22757 89
imp 11017 22758
imp 22759 89
imp 22760 89
all 22761
imp 22762 89
imp 6533 22763
imp 22764 89
imp 1572 22765
imp 22766 89
imp 1509 2629
= 22601 673
imp 22769 89
all 22770
imp 22771 89
imp 22772 89
imp 2068 22773
imp 22774 89
imp 6533 22775
imp 22776 89
imp 22768 22777
imp 22778 89
imp 22779 2070
imp 22767 22780
all 22781
= 2028 680
imp 22783 89
imp 2027 22784
imp 22785 89
imp 22786 89
all 22787
imp 22788 89
imp 654 22789
imp 22790 89
imp 1417 22791
imp 22792 89
imp 1233 2547
= 1850 680
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
imp 599 22799
imp 22800 89
imp 654 22801
imp 22802 89
imp 22794 22803
imp 22804 89
= 1835 673
imp 22805 22806
imp 22793 22807
all 22808
all 22809
spec 2097 127 4045
spec 22810 17 22811
spec 22782 1 22812
spec 22756 5 22813
mp 22671 22814 4045
mp 22730 22815 4045
subst 22706 127 22701 22717 22816
+ 1379 5
= 1 22705
= 22705 42
refl 1868
law 22821
subst 22820 70 1379 7313 22822
subst 22819 1868 22818 22823 22822
+ 5 1379
spec 7241 1379 7242
= 1921 25
refl 22699
law 22828
subst 22827 70 1379 7313 22829
subst 22704 22825 22818 22826 22830
subst 22704 22818 1868 22824 22831
subst 22704 1868 22701 22817 22832
mp 22702 22703 22833
intro 22834
mp 2103 22698 22835
intro 22836
mp 22697 4045 22837
intro 22838
gen 22839
mp 22673 22689 22840
intro 22841
dne 22842
intro 22843
gen 22844
gen 22845
gen 22846
mp 2110 22658 22847
intro 22848
= 11071 261
imp 22850 89
imp 2068 22851
imp 22852 89
imp 22853 89
all 22854
imp 22855 89
imp 540 22856
imp 22857 89
imp 1351 22858
imp 22859 89
imp 22754 2032
imp 22860 22861
imp 540 22862
imp 22779 2073
imp 22767 22864
imp 6533 22865
all 22866
imp 22806 89
imp 599 22868
imp 22869 89
imp 22805 22870
imp 22793 22871
imp 654 22872
all 22873
all 22874
spec 2091 127 4045
spec 22875 17 22876
spec 22867 5 22877
spec 22863 1 22878
mp 654 22879 22351
mp 2039 22880 4045
mp 1861 22881 4045
mp 1836 4045 4045
intro 22883
intro 22884
mp 1838 22882 22885
intro 22886
dne 22887
mp 1836 4045 22888
intro 22889
= 619 1
mp 1849 4045 4045
intro 22892
intro 22893
mp 1860 4045 22894
intro 22895
dne 22896
mp 1233 22897 4045
spec 3 1 4045
= 619 13
* 0 5
spec 49 5 4045
= 529 1379
subst 22903 17 0 4045 11141
subst 11009 22901 0 22902 22904
refl 1835
law 22906
subst 22900 69 0 22905 22907
subst 22891 2 1 22899 22908
subst 22891 1 127 22898 22909
mp 1836 4045 22910
intro 22911
mp 1234 22890 22912
intro 22913
dne 22914
intro 22915
intro 22916
gen 22917
gen 22918
gen 22919
gen 22920
mp 2098 22849 22921
intro 22922
mp 2036 4045 4045
intro 22924
intro 22925
mp 2038 4045 22926
intro 22927
dne 22928
mp 654 22929 4045
= 619 142
imp 22931 89
imp 2116 22932
imp 22933 89
= 2117 261
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
imp 2116 22939
imp 22940 89
imp 2058 22936
imp 22942 89
+ 2376 1
= 22944 673
imp 22945 89
imp 11017 22946
imp 22947 89
imp 2111 89
imp 7911 22949
+ 2059 5
= 22951 261
imp 22952 89
imp 672 22953
imp 22954 89
+ 2376 17
= 22956 673
imp 22957 89
imp 10890 22958
imp 22959 89
+ 1933 1
= 22961 673
imp 22962 89
imp 11017 22963
imp 22964 89
= 142 5
imp 22966 2075
imp 22967 89
imp 22965 22968
imp 22960 22969
= 260 680
imp 22971 89
all 22972
imp 22973 89
+ 2417 127
= 22975 680
imp 22976 89
imp 22974 22977
imp 22978 89
= 7 680
imp 22980 89
all 22981
imp 22982 89
+ 6191 1
= 22984 680
imp 22985 89
imp 22983 22986
imp 22987 89
imp 7911 89
imp 8375 22989
imp 22990 89
imp 22988 22991
imp 22979 22992
all 22993
+ 19664 17
= 22995 777
imp 22996 89
imp 8998 22997
imp 22998 89
= 7 777
imp 23000 89
all 23001
imp 23002 89
+ 6202 1
= 23004 777
imp 23005 89
imp 23003 23006
imp 23007 89
imp 11266 2075
imp 23009 89
imp 23008 23010
imp 22999 23011
all 23012
all 23013
* 777 127
+ 23015 17
= 23016 810
imp 23017 89
imp 9802 23018
imp 23019 89
= 7 810
imp 23021 89
all 23022
imp 23023 89
+ 22574 1
= 23025 810
imp 23026 89
imp 23024 23027
imp 23028 89
imp 23029 2077
imp 23020 23030
all 23031
all 23032
all 23033
= 2060 1249
imp 23035 89
imp 2058 23036
imp 23037 89
= 2069 1249
imp 23039 89
imp 2068 23040
imp 23041 89
imp 23042 2077
imp 23038 23043
all 23044
all 23045
all 23046
all 23047
spec 2084 261 4045
spec 23048 142 23049
spec 23034 127 23050
spec 23014 5 23051
spec 22994 1 23052
spec 22970 17 23053
mp 22955 23054 4045
mp 22943 23055 4045
mp 2111 4045 4045
intro 23057
intro 23058
mp 22950 23056 23059
intro 23060
dne 23061
subst 22948 5 17 23062 4045
intro 23063
mp 2058 4045 4045
mp 22935 23065 4045
intro 23066
mp 22943 23064 23067
mp 2064 4045 23068
intro 23069
gen 23070
mp 22937 4045 23071
intro 23072
dne 23073
intro 23074
mp 22938 4045 4045
intro 23076
intro 23077
mp 22940 4045 23078
intro 23079
dne 23080
mp 22938 23075 23081
intro 23082
mp 2116 4045 4045
intro 23084
intro 23085
mp 22940 4045 23086
intro 23087
dne 23088
mp 2116 23083 23089
intro 23090
imp 1350 22399
imp 540 22941
imp 23093 89
imp 23092 23094
mp 23093 4045 4045
intro 23096
intro 23097
mp 23095 4045 23098
intro 23099
dne 23100
mp 540 23101 4045
mp 22941 23091 23102
intro 23103
mp 2029 4045 4045
intro 23105
intro 23106
mp 2031 4045 23107
intro 23108
dne 23109
mp 2029 23104 23110
intro 23111
mp 2027 4045 4045
intro 23113
intro 23114
mp 2031 4045 23115
intro 23116
dne 23117
mp 2027 23112 23118
intro 23119
mp 2032 23120 4045
mp 22934 4045 23121
intro 23122
gen 23123
mp 2034 22930 23124
intro 23125
dne 23126
intro 23127
intro 23128
intro 23129
gen 23130
gen 23131
gen 23132
gen 23133
mp 2092 22923 23134
intro 23135
= 261 208
imp 23137 89
all 23138
spec 518 142 4045
imp 4327 441
imp 8767 23141
spec 6487 183 6488
spec 23142 142 23143
imp 112 250
spec 190 0 4045
spec 23145 17 23146
mp 15722 23147 15784
mp 8763 23144 23148
intro 23065
intro 23150
mp 2063 4045 23151
intro 23152
dne 23153
mp 2058 23149 23154
mp 6533 23140 23155
= 142 17
imp 1610 89
imp 23157 23158
imp 23159 89
= 260 6
imp 23161 89
all 23162
imp 23163 89
* 208 142
+ 23165 127
= 23166 673
imp 23167 89
imp 23164 23168
imp 23169 89
* 208 17
+ 23171 5
= 23172 673
imp 23173 89
imp 188 23174
imp 23175 89
= 128 261
imp 23177 89
all 23178
imp 23179 89
= 8 673
imp 23181 89
all 23182
imp 23183 89
imp 23184 8359
imp 7712 23185
spec 229 142 4045
spec 23186 17 23187
* 6 127
+ 23189 17
= 23190 680
+ 58 142
= 23192 680
imp 23193 544
imp 23191 23194
imp 14458 23195
= 260 282
imp 23197 89
all 23198
imp 23199 89
+ 3335 127
= 23201 777
+ 3454 261
= 23203 777
imp 23204 219
imp 23202 23205
imp 23200 23206
all 23207
= 3504 259
imp 23209 89
all 23210
imp 23211 89
+ 6782 142
= 23213 810
= 288 810
imp 23215 219
imp 23214 23216
imp 23212 23217
all 23218
all 23219
= 268 1249
= 271 1249
imp 23222 219
imp 23221 23223
imp 266 23224
all 23225
all 23226
all 23227
= 268 1511
= 271 1511
imp 23230 219
imp 23229 23231
imp 266 23232
all 23233
all 23234
all 23235
all 23236
spec 280 673 4045
spec 23237 1 23238
spec 23228 5 23239
spec 23220 127 23240
spec 23208 17 23241
spec 23196 142 23242
mp 188 23243 4045
mp 23173 23244 4045
mp 23167 23245 4045
mp 2977 23188 23246
= 3504 183
imp 23248 89
all 23249
imp 23250 89
* 6 261
+ 23252 142
= 23253 680
+ 58 17
= 23255 680
imp 23256 23184
imp 23254 23257
imp 23251 23258
= 4251 282
imp 23260 89
all 23261
imp 23262 89
+ 3335 261
= 23264 777
+ 3454 127
= 23266 777
imp 23267 219
imp 23265 23268
imp 23263 23269
all 23270
= 3484 259
imp 23272 89
all 23273
imp 23274 89
+ 6782 673
= 23276 810
imp 23277 23216
imp 23275 23278
all 23279
all 23280
spec 23228 127 23239
spec 23281 5 23282
spec 23271 142 23283
spec 23259 17 23284
mp 23164 23285 4045
mp 23167 23286 4045
mp 23173 23287 4045
mp 23180 23247 23288
mp 23157 4045 23289
+ 23165 5
= 23166 23291
= 7173 42
imp 23293 23157
spec 8377 5 8378
spec 23294 23165 23295
= 23253 1
= 23190 23255
subst 2629 142 17 23289 7914
refl 23172
law 23300
subst 23298 17 142 23299 23301
= 1 23190
subst 23303 23172 673 4045 23301
subst 8231 23172 23291 23302 23304
subst 23297 673 23291 23305 4045
mp 23292 23296 23306
mp 1610 23290 23307
intro 23308
intro 23309
mp 23173 4045 4045
intro 23311
intro 23312
mp 23175 4045 23313
intro 23314
dne 23315
mp 23173 23310 23316
intro 23317
mp 188 4045 4045
intro 23319
intro 23320
mp 23175 4045 23321
intro 23322
dne 23323
mp 188 23318 23324
intro 23325
+ 1058 17
= 23327 680
imp 23328 89
imp 9006 23329
imp 23330 89
subst 23331 261 208 4045 4045
mp 23176 23326 23332
intro 23333
mp 23167 4045 4045
intro 23335
intro 23336
mp 23169 4045 23337
intro 23338
dne 23339
mp 23167 23334 23340
intro 23341
mp 23164 4045 4045
intro 23343
intro 23344
mp 23169 4045 23345
intro 23346
dne 23347
mp 23164 23342 23348
intro 23349
+ 6183 142
= 23351 680
imp 23352 89
imp 4333 23353
imp 23354 89
subst 23355 261 208 4045 4045
mp 23170 23350 23356
mp 23160 4045 23357
intro 23358
gen 23359
mp 23139 23156 23360
intro 23361
dne 23362
intro 23363
intro 23364
gen 23365
gen 23366
gen 23367
gen 23368
gen 23369
gen 23370
mp 2085 23136 23371
intro 23372
= 1835 142
imp 23374 89
imp 599 23375
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
all 23381
imp 23382 89
imp 441 23383
spec 1847 5 4045
spec 23384 1 23385
mp 441 23386 13920
imp 22673 89
imp 1350 206
imp 2073 89
all 23390
imp 23391 89
imp 540 23392
imp 23393 89
imp 23389 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
spec 23397 5 4045
imp 2032 22860
imp 2073 22767
all 23402
imp 22870 22793
all 23404
all 23405
spec 2043 127 4045
spec 23406 17 23407
spec 23403 5 23408
spec 23401 1 23409
mp 1839 23410 4045
mp 2039 23400 23411
intro 23412
mp 23399 4045 23413
intro 23414
gen 23415
mp 1841 4045 23416
intro 23417
dne 23418
mp 23388 4045 23419
intro 23420
gen 23421
mp 1844 23387 23422
intro 23423
dne 23424
mp 2052 4045 23425
intro 23426
imp 206 1468
* 5 0
+ 23429 1
= 23430 17
imp 23431 89
imp 255 23432
imp 23433 89
imp 23434 89
all 23435
imp 23436 89
imp 441 23437
imp 23438 89
imp 23428 23439
imp 23440 89
spec 2050 0 4045
intro 8104
mp 23428 4045 23443
mp 441 13000 4045
mp 4519 23445 11164
intro 23446
dne 23447
intro 23448
mp 23438 23444 23449
intro 23450
mp 23441 23442 23451
intro 23452
mp 2052 4045 23453
intro 23454
mp 207 23427 23455
intro 23456
dne 23457
gen 23458
gen 23459
mp 2054 23373 23460
intro 23461
= 246 183
imp 23463 89
all 23464
imp 23465 89
imp 201 441
imp 23466 23467
spec 6487 208 6488
spec 23468 17 23469
spec 23145 1 23146
mp 112 23471 10994
mp 250 23470 23472
mp 1838 4045 22355
intro 23474
dne 23475
mp 599 23473 23476
mp 654 7878 23477
mp 7877 23478 7908
intro 23479
dne 23480
intro 23481
mp 1417 4045 23482
spec 2033 1 4045
mp 1839 23484 4045
intro 23485
intro 23486
mp 2036 23483 23487
intro 23488
intro 23489
gen 23490
gen 23491
gen 23492
gen 23493
mp 2044 23462 23494
intro 23495
+ 127 69
+ 0 70
= 23497 23498
imp 23499 89
all 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
spec 1931 1 4045
spec 1930 5 23506
+ 142 69
= 23508 23498
imp 23509 89
all 23510
imp 23511 89
imp 23512 89
all 23513
imp 23514 89
+ 142 70
= 23497 23516
imp 23517 89
all 23518
imp 23519 89
imp 23520 89
all 23521
imp 23522 89
+ 142 163
+ 261 450
= 23524 23525
imp 23526 89
all 23527
imp 23528 89
imp 23529 89
all 23530
imp 23531 89
+ 261 163
+ 17 450
= 23533 23534
imp 23535 89
all 23536
imp 23537 89
imp 23538 89
all 23539
imp 23540 89
= 23524 23534
imp 23542 89
all 23543
imp 23544 89
imp 23545 89
all 23546
imp 23547 89
imp 23541 23548
imp 23532 23549
+ 261 1965
= 23551 1976
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
= 23551 1967
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
all 23563
imp 23564 89
imp 1974 23565
imp 23558 23566
all 23567
spec 1963 1 4045
spec 1962 5 23569
spec 23568 17 23570
spec 23550 0 23571
+ 127 70
= 23508 23573
imp 23574 89
all 23575
imp 23576 89
imp 23577 89
all 23578
imp 23579 89
= 1921 23525
imp 23581 89
all 23582
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 23541 23587
spec 1986 1 4045
spec 1985 17 23589
spec 23588 5 23590
= 70 261
imp 23592 89
all 23593
imp 23594 89
+ 261 6191
+ 17 1554
= 23596 23597
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 23604 23541
imp 23595 23605
= 450 673
imp 23607 89
all 23608
imp 23609 89
+ 127 6202
+ 17 2320
= 23611 23612
imp 23613 89
all 23614
imp 23615 89
imp 23616 89
all 23617
imp 23618 89
imp 23619 1974
imp 23610 23620
all 23621
spec 1996 1 4045
spec 1995 127 23623
spec 23622 17 23624
spec 23606 5 23625
mp 2006 4045 4045
intro 23627
intro 23628
mp 2008 4045 23629
intro 23630
dne 23631
mp 658 4045 4045
intro 23633
intro 23634
mp 2005 23632 23635
intro 23636
dne 23637
mp 658 23626 23638
mp 1942 23639 4045
mp 23580 23591 23640
mp 23523 23572 23641
spec 1999 1 4045
spec 1998 17 23643
mp 2008 4045 12975
intro 23645
dne 23646
mp 592 23644 23647
mp 23515 23642 23648
mp 23505 23507 23649
mp 480 4045 23650
mp 658 4045 23638
imp 2167 592
imp 548 23653
all 23654
imp 23655 89
imp 23595 23656
imp 23657 89
imp 23658 89
imp 21828 23659
mp 23658 4045 4045
intro 23661
intro 23662
mp 23660 4045 23663
intro 23664
dne 23665
mp 23655 4045 4045
intro 23667
intro 23668
mp 23657 23666 23669
intro 23670
dne 23671
spec 23654 1 23672
+ 261 69
= 23674 23498
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
all 23679
imp 23680 89
spec 1930 127 23506
= 23674 23516
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
+ 673 163
= 23690 23525
imp 23691 89
all 23692
imp 23693 89
imp 23694 89
all 23695
imp 23696 89
= 23690 23534
imp 23698 89
all 23699
imp 23700 89
imp 23701 89
all 23702
imp 23703 89
imp 23541 23704
imp 23697 23705
+ 680 1965
= 23707 1976
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
all 23712
imp 23713 89
= 23707 1967
imp 23715 89
all 23716
imp 23717 89
imp 23718 89
all 23719
imp 23720 89
imp 1974 23721
imp 23714 23722
all 23723
spec 1962 127 23569
spec 23724 17 23725
spec 23706 0 23726
+ 261 70
= 23508 23728
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
all 23733
imp 23734 89
spec 23588 127 23590
= 70 673
imp 23737 89
all 23738
imp 23739 89
= 22554 23612
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
imp 23747 23541
imp 23740 23748
= 450 680
imp 23750 89
all 23751
imp 23752 89
+ 127 22574
+ 17 11415
= 23754 23755
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
imp 23762 1974
imp 23753 23763
all 23764
spec 1995 142 23623
spec 23765 17 23766
spec 23749 127 23767
mp 548 23768 4045
+ 142 1554
= 23596 23770
imp 23771 89
all 23772
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
+ 673 6202
= 23778 23612
imp 23779 89
all 23780
imp 23781 89
imp 23782 89
all 23783
imp 23784 89
+ 17 6202
+ 673 2320
= 23786 23787
imp 23788 89
all 23789
imp 23790 89
imp 23791 89
all 23792
imp 23793 89
imp 23785 23794
+ 17 22574
= 23796 22576
imp 23797 89
all 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 23762 23803
all 23804
spec 1986 142 4045
spec 23805 127 23806
spec 23795 17 23807
mp 23777 23808 4045
mp 22551 23769 23809
mp 23735 23736 23810
mp 23689 23727 23811
mp 592 23644 4045
mp 23515 23812 23813
mp 23681 23682 23814
mp 658 23673 23815
mp 548 23816 4045
intro 23817
intro 23818
gen 23819
mp 2011 23652 23820
intro 23821
mp 2014 23651 23822
intro 23823
intro 23824
intro 23825
gen 23826
gen 23827
gen 23828
gen 23829
mp 2023 23496 23830
intro 23831
+ 0 1428
= 1966 23833
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
all 23838
imp 23839 89
+ 17 22707
= 23841 1922
imp 23842 89
all 23843
imp 23844 89
spec 23838 0 4045
+ 5 22700
= 23847 23498
spec 23843 1 4045
= 23841 1
= 163 1
+ 0 163
= 1 23852
= 23852 1
+ 0 1379
spec 3 1379 4045
= 23852 2
refl 23498
law 23858
subst 23857 70 1379 7313 23859
subst 23854 23855 1379 23856 23860
subst 23853 23498 1379 23861 23859
subst 23851 1379 23498 23862 7313
subst 11166 70 5 4045 11168
subst 2074 70 23498 23863 23864
= 23841 25
refl 23847
law 23867
subst 23866 22700 0 11137 23868
subst 23850 7247 5 7252 23869
subst 23850 5 23498 23865 23870
mp 23848 23849 23871
intro 23872
mp 23845 23846 23873
intro 23874
mp 23840 4045 23875
intro 23876
gen 23877
mp 926 4045 23878
intro 23879
dne 23880
intro 23881
gen 23882
gen 23883
mp 2000 23832 23884
intro 23885
+ 127 1554
= 22543 23887
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
all 23892
imp 23893 89
+ 142 2320
= 22554 23895
imp 23896 89
all 23897
imp 23898 89
imp 23899 89
all 23900
imp 23901 89
+ 673 22574
+ 261 11415
= 23903 23904
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
all 23909
imp 23910 89
* 680 529
+ 261 23912
= 23913 23895
imp 23914 89
all 23915
imp 23916 89
spec 23909 69 4045
+ 142 5490
* 673 70
+ 127 23920
= 23919 23921
spec 23915 70 4045
= 23913 1
* 6174 5
+ 142 23925
* 680 127
* 23927 17
+ 261 23928
= 23929 1
+ 261 6174
= 23931 1
= 22543 1
+ 127 22030
* 23927 5
+ 142 23935
= 23936 1
* 17 673
* 1 23938
+ 23939 127
* 680 163
+ 142 23941
= 1 23942
= 23942 1
+ 127 23939
spec 7174 23939 7175
= 23942 143
= 23941 1
* 673 1379
* 680 7299
= 23950 1
* 1 6174
* 5 23927
= 23953 59
* 1 680
= 2320 23955
spec 66 673 4045
spec 23956 17 23957
refl 23952
law 23959
subst 23954 6174 23938 23958 23960
* 6160 17
* 845 1
* 5 2320
= 23963 23964
spec 85 673 6157
spec 23965 17 23966
* 1554 17
* 6202 127
= 23969 1058
spec 23956 1 23957
refl 23968
law 23972
subst 23970 1554 6160 23971 23973
= 1 23969
* 22574 1
* 777 59
= 23976 23977
all 23978
spec 86 673 4045
spec 23979 1 23980
spec 6205 17 23981
subst 23975 23968 23949 23982 23973
subst 23951 23968 23962 23974 23983
subst 23951 23962 23952 23967 23984
subst 23951 23952 23939 23961 23985
= 23941 2320
refl 23920
law 23988
subst 23987 70 1379 7313 23989
subst 23948 23949 23939 23986 23990
refl 23921
law 23992
subst 23947 23920 23939 23991 23993
subst 23944 23945 23940 23946 23994
subst 23943 23921 23940 23995 23993
= 23936 143
= 23935 1
* 23938 1
* 127 680
* 24000 5
= 24001 1
* 17 6160
* 127 845
= 24004 1
* 1379 673
spec 22177 673 22178
* 163 680
= 24008 23955
refl 5605
law 24010
subst 24009 70 1379 7313 24011
= 1 24008
spec 21217 673 22189
subst 24013 5605 24003 24014 24011
subst 24005 5605 24006 24012 24015
subst 24005 24006 23939 24007 24016
* 17 1554
* 127 6202
= 24019 450
refl 24018
law 24021
subst 24020 1554 6160 23971 24022
* 24000 1
* 127 2320
= 24024 24025
spec 22187 673 22188
spec 24026 1 24027
subst 24002 24018 24003 24023 24028
subst 24002 24003 23939 24017 24029
= 23935 64
refl 22030
law 24032
subst 24031 6174 23938 23958 24033
subst 23998 23999 23939 24030 24034
refl 23934
law 24036
subst 23997 22030 23939 24035 24037
subst 23937 23945 23940 23946 24038
subst 23937 23940 23921 23996 24039
+ 142 64
= 22543 24041
= 1 23927
refl 6174
law 24044
subst 24043 6174 261 4045 24045
refl 1935
law 24047
subst 24042 261 6174 24046 24048
subst 23933 23934 23921 24040 24049
subst 23932 1935 23921 24050 4045
+ 261 1379
= 23929 24052
refl 23926
law 24054
subst 24053 6174 261 4045 24055
subst 23930 1934 23921 24051 24056
* 5 23938
+ 24058 142
= 1 23929
+ 142 24058
spec 7371 24058 7372
= 23929 1344
= 23928 1
* 23938 5
* 24000 17
= 24066 1
* 17 937
* 17 680
* 127 24069
= 24070 1
* 6153 673
= 22168 22194
spec 21218 17 21219
spec 24073 673 24074
* 529 680
= 24076 23955
refl 6149
law 24078
subst 24077 69 6153 21706 24079
= 1 24076
= 1235 22157
spec 22187 5 22188
spec 24082 673 24083
subst 24081 6149 24068 24084 24079
subst 24071 6149 24072 24080 24085
subst 24071 24072 24058 24075 24086
* 17 6191
* 680 17
* 127 24089
= 24090 450
spec 23956 5 23957
refl 24088
law 24093
subst 24091 6191 937 24092 24094
spec 24026 5 24027
subst 24067 24088 24068 24095 24096
subst 24067 24068 24058 24087 24097
= 23928 1379
refl 23925
law 24100
subst 24099 6174 23938 23958 24101
subst 24064 24065 24058 24098 24102
subst 24063 23925 24058 24103 24055
subst 23930 24061 24059 24062 24104
subst 24060 23926 24059 24105 24055
= 23913 1344
= 23912 1
* 680 2187
= 24109 1
* 17 23927
= 24111 70
refl 6175
law 24113
subst 24112 6174 23938 23958 24114
* 937 17
* 24069 1
* 17 2320
= 24117 24118
spec 21218 673 21219
spec 24119 17 24120
* 24089 127
= 24122 1058
refl 6192
law 24124
subst 24123 6191 937 24092 24125
= 1 24122
* 24089 1
* 680 70
= 24128 24129
spec 23979 5 23980
spec 24130 17 24131
subst 24127 6192 6171 24132 24125
subst 24110 6192 24116 24126 24133
subst 24110 24116 6175 24121 24134
subst 24110 6175 24058 24115 24135
= 23912 2320
refl 5490
law 24138
subst 24137 69 6153 21706 24139
subst 24108 6171 24058 24136 24140
refl 23919
law 24142
subst 24107 5490 24058 24141 24143
subst 23924 24061 24059 24062 24144
subst 23924 24059 23926 24106 24145
subst 23924 23926 23921 24057 24146
mp 23922 23923 24147
intro 24148
mp 23917 23918 24149
intro 24150
mp 23911 4045 24151
intro 24152
gen 24153
mp 1938 4045 24154
intro 24155
dne 24156
mp 23902 4045 24157
intro 24158
gen 24159
mp 1941 4045 24160
intro 24161
dne 24162
mp 23894 4045 24163
intro 24164
gen 24165
mp 1990 4045 24166
intro 24167
dne 24168
intro 24169
intro 24170
gen 24171
gen 24172
gen 24173
gen 24174
mp 1997 23886 24175
intro 24176
spec 22549 1 4045
= 1967 1966
spec 22537 5 4045
+ 142 14615
= 1 24181
refl 1966
law 24183
subst 24182 1966 1967 4045 24184
mp 24179 24180 24185
intro 24186
mp 22539 24178 24187
intro 24188
mp 22551 4045 24189
intro 24190
gen 24191
mp 1970 4045 24192
intro 24193
dne 24194
mp 22542 4045 24195
intro 24196
gen 24197
mp 1973 4045 24198
intro 24199
dne 24200
intro 24201
gen 24202
gen 24203
gen 24204
mp 1987 24177 24205
intro 24206
= 23596 23887
imp 24208 89
all 24209
imp 24210 89
imp 24211 89
all 24212
imp 24213 89
= 23778 23895
imp 24215 89
all 24216
imp 24217 89
imp 24218 89
all 24219
imp 24220 89
+ 680 22574
= 24222 23904
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
+ 777 20935
+ 673 5222
= 24230 24231
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
all 24236
imp 24237 89
* 777 148
+ 680 24239
= 24240 23904
imp 24241 89
all 24242
imp 24243 89
spec 24236 150 4045
* 680 150
+ 673 24246
* 680 25
+ 142 24248
= 24247 24249
spec 24242 25 4045
= 24240 1
+ 673 23927
+ 24253 6202
* 777 142
+ 680 24255
* 777 17
+ 24256 24257
= 24258 1
+ 261 24089
+ 24260 6202
+ 673 23015
+ 24262 24257
= 24263 1
+ 22554 24089
+ 673 24257
+ 24266 23015
= 24267 1
+ 23895 24089
+ 261 22574
+ 24270 23015
= 24271 1
+ 24069 142
+ 23955 24273
* 777 150
+ 261 24275
= 1 24276
= 24276 1
+ 23955 24069
+ 142 24279
* 127 777
+ 1012 24281
+ 261 24282
= 24283 1
+ 142 24069
+ 23955 24285
+ 261 24281
+ 1012 24287
+ 1012 1
= 24288 24289
spec 7371 24069 7372
refl 24286
law 24292
subst 24290 24285 24273 24291 24293
+ 261 24289
+ 1012 1344
= 24295 24296
+ 673 8
+ 5 1503
= 24298 24299
all 24300
spec 34 142 4045
spec 24301 23955 24302
spec 24297 24069 24303
subst 24284 24286 24274 24294 24304
= 24276 1344
= 24275 1
* 680 42
* 777 7148
= 24309 1
+ 2320 24089
+ 22574 23015
= 24312 1
+ 23955 24089
+ 1012 23015
= 24315 24289
* 1 777
= 11415 24317
spec 66 680 4045
spec 24318 17 24319
refl 24314
law 24321
subst 24316 24089 24069 24320 24322
+ 1 23015
= 24312 24324
spec 24318 1 24319
refl 24311
law 24327
subst 24325 2320 23955 24326 24328
subst 24313 24314 24279 24323 24329
* 777 8
+ 22574 11415
= 24331 24332
* 810 8
+ 20935 5222
= 24334 24335
all 24336
spec 74 680 4045
spec 24337 1 24338
spec 24333 17 24339
subst 24310 24311 24279 24330 24340
= 24275 11415
+ 1 127
= 128 24343
spec 15 17 4045
spec 24344 1 24345
refl 24248
law 24347
subst 24342 25 42 24346 24348
subst 24307 24308 24279 24341 24349
refl 24249
law 24351
subst 24306 24248 24279 24350 24352
subst 24278 24280 24274 24305 24353
subst 24277 24249 24274 24354 24352
+ 23955 142
+ 24356 24069
+ 1012 261
+ 24358 24281
= 24359 1
+ 24358 1
= 24361 24296
* 17 810
+ 24363 5
+ 24364 1
+ 24363 8
= 24365 24366
all 24367
spec 23 23955 4045
spec 24368 142 24369
spec 24362 24069 24370
subst 24360 24286 24274 24294 24371
+ 24356 24089
+ 24358 23015
= 24374 24361
refl 24373
law 24376
subst 24375 24089 24069 24320 24377
= 24271 24324
= 24270 1
+ 142 23955
spec 7371 23955 7372
= 24270 1344
refl 23895
law 24384
subst 24383 2320 23955 24326 24385
subst 24380 24381 24356 24382 24386
refl 24269
law 24388
subst 24379 23895 24356 24387 24389
subst 24272 24373 24357 24378 24390
subst 24272 24357 24274 24372 24391
subst 24272 24274 24249 24355 24392
= 24267 24324
refl 24265
law 24395
subst 24394 22554 23895 4045 24396
subst 24268 24269 24249 24393 24397
+ 24069 261
+ 845 24399
= 1 24267
+ 845 261
+ 24402 24069
* 17 777
+ 24404 673
+ 24405 24281
= 24406 1
+ 261 24069
+ 845 24408
+ 673 24281
+ 24404 24410
+ 24404 1
= 24411 24412
= 1503 11264
spec 15 261 4045
spec 24414 24069 24415
refl 24409
law 24417
subst 24413 24408 24399 24416 24418
+ 24405 1
+ 24404 1503
= 24420 24421
* 127 810
+ 24423 5
+ 24424 1
+ 24423 8
= 24425 24426
all 24427
spec 23 845 4045
spec 24428 261 24429
spec 24422 24069 24430
subst 24407 24409 24400 24419 24431
+ 24402 24089
+ 24405 23015
= 24434 24420
refl 24433
law 24436
subst 24435 24089 24069 24320 24437
= 24266 1
+ 261 845
spec 24414 845 24415
= 24266 1503
spec 24318 5 24319
refl 22554
law 24444
subst 24442 6202 845 24443 24445
subst 24439 24440 24402 24441 24446
subst 24394 22554 24402 24447 24396
subst 24268 24433 24403 24438 24448
subst 24268 24403 24400 24432 24449
subst 24401 24265 24400 24450 24396
+ 24399 845
+ 24281 673
+ 24453 24404
= 24454 1
+ 24069 24402
+ 24281 24412
+ 24281 1
+ 24404 24458
= 24457 24459
* 142 810
+ 24461 8
+ 24461 1
+ 5 24463
= 24462 24464
all 24465
spec 34 24069 4045
spec 24466 845 24467
spec 24460 261 24468
+ 24069 24440
+ 673 24404
+ 24281 24471
= 24472 24458
refl 24470
law 24474
subst 24473 24440 24402 24441 24475
+ 24453 1
+ 24281 1503
= 24477 24478
+ 24461 5
+ 24480 1
= 24481 24462
all 24482
spec 23 24069 4045
spec 24483 261 24484
spec 24479 845 24485
subst 24455 24470 24456 24476 24486
subst 24455 24456 24400 24469 24487
+ 24399 6202
+ 24453 24257
= 24490 24477
refl 24489
law 24492
subst 24491 6202 845 24443 24493
+ 1 24257
= 24263 24495
= 24262 1
= 24262 1503
refl 24260
law 24499
subst 24498 24089 24069 24320 24500
subst 24497 24408 24399 24416 24501
refl 24261
law 24503
subst 24496 24260 24399 24502 24504
subst 24264 24489 24452 24494 24505
subst 24264 24452 24400 24488 24506
subst 24264 24400 24265 24451 24507
subst 24264 24265 24249 24398 24508
= 24258 24495
refl 24254
law 24511
subst 24510 24253 24260 4045 24512
subst 24259 24261 24249 24509 24513
+ 24000 673
+ 845 24515
= 1 24258
+ 24515 845
* 142 777
+ 24519 680
+ 24520 24404
= 24521 1
+ 845 673
+ 24000 24523
+ 24519 24412
+ 24519 1
+ 24404 24526
= 24525 24527
* 261 810
+ 24529 8
+ 24529 1
+ 5 24531
= 24530 24532
all 24533
spec 34 24000 4045
spec 24534 845 24535
spec 24528 673 24536
+ 673 845
+ 24000 24538
+ 680 24404
+ 24519 24540
= 24541 24526
+ 1 680
= 2275 24543
spec 15 673 4045
spec 24544 845 24545
refl 24539
law 24547
subst 24542 24538 24523 24546 24548
+ 24520 1
+ 24519 2275
= 24550 24551
+ 24529 5
+ 24553 1
= 24554 24530
all 24555
spec 23 24000 4045
spec 24556 673 24557
spec 24552 845 24558
subst 24522 24539 24524 24549 24559
subst 24522 24524 24516 24537 24560
+ 24515 6202
+ 24520 24257
= 24563 24550
refl 24562
law 24565
subst 24564 6202 845 24443 24566
= 24256 1
+ 673 24000
spec 24544 24000 24545
= 24256 2275
spec 24318 127 24319
refl 24253
law 24573
subst 24571 23927 24000 24572 24574
subst 24568 24569 24515 24570 24575
subst 24510 24253 24515 24576 24512
subst 24259 24562 24518 24567 24577
subst 24259 24518 24516 24561 24578
subst 24517 24254 24516 24579 24512
+ 845 24000
+ 673 24581
+ 24404 24519
+ 680 24583
= 24584 1
+ 845 24569
+ 680 24519
+ 24404 24587
= 24588 24412
refl 24586
law 24590
subst 24589 24569 24515 24570 24591
+ 680 24412
+ 24404 2275
= 24593 24594
+ 777 8
+ 5 5528
= 24596 24597
all 24598
spec 34 673 4045
spec 24599 845 24600
spec 24595 24000 24601
subst 24585 24586 24516 24592 24602
= 24240 2275
= 24239 1
* 680 7148
* 777 7153
= 24607 1
+ 6202 23927
+ 24257 24255
= 24610 1
+ 845 23927
+ 24404 24255
= 24613 24412
refl 24612
law 24615
subst 24614 23927 24000 24572 24616
+ 1 24255
= 24610 24618
refl 24609
law 24620
subst 24619 6202 845 24443 24621
subst 24611 24612 24581 24617 24622
* 777 25
+ 24257 11415
= 24624 24625
spec 24337 5 24338
spec 24626 127 24627
subst 24608 24609 24581 24623 24628
= 24239 11415
refl 24246
law 24631
subst 24630 150 7148 7209 24632
subst 24605 24606 24581 24629 24633
refl 24247
law 24635
subst 24604 24246 24581 24634 24636
subst 24252 24582 24516 24603 24637
subst 24252 24516 24254 24580 24638
subst 24252 24254 24249 24514 24639
mp 24250 24251 24640
intro 24641
mp 24244 24245 24642
intro 24643
mp 24238 4045 24644
intro 24645
gen 24646
mp 23898 4045 24647
intro 24648
dne 24649
mp 24229 4045 24650
intro 24651
gen 24652
mp 23901 4045 24653
intro 24654
dne 24655
mp 24221 4045 24656
intro 24657
gen 24658
mp 1938 4045 24659
intro 24660
dne 24661
mp 24214 4045 24662
intro 24663
gen 24664
mp 1941 4045 24665
intro 24666
dne 24667
intro 24668
intro 24669
gen 24670
gen 24671
gen 24672
gen 24673
mp 1964 24207 24674
intro 24675
+ 127 161
= 1428 24677
imp 24678 89
all 24679
imp 24680 89
= 1428 161
imp 24682 89
all 24683
imp 24684 89
= 1283 7321
imp 24686 89
all 24687
imp 24688 89
imp 24689 19528
imp 1287 24690
= 1554 18
imp 24692 89
all 24693
imp 24694 89
imp 24695 6523
imp 1597 24696
all 24697
spec 1919 127 4045
spec 24698 17 24699
spec 24691 163 24700
= 163 163
spec 24683 5 4045
refl 163
law 24704
mp 24702 24703 24705
intro 24706
mp 24685 24701 24707
= 450 1921
spec 24679 1 4045
= 1 24677
refl 1921
law 24712
subst 24711 1921 1922 4045 24713
+ 0 1965
= 1 24715
= 24715 1
+ 0 1058
spec 3 1058 4045
= 24715 2
refl 1922
law 24721
subst 24720 450 1058 21248 24722
subst 24717 24718 1058 24719 24723
subst 24716 1922 1058 24724 24722
subst 7560 1058 1922 24725 21248
subst 7560 1922 1921 24714 24726
mp 24709 24710 24727
intro 24728
mp 24681 24708 24729
mp 1991 4045 24730
intro 24731
gen 24732
mp 1925 4045 24733
intro 24734
dne 24735
mp 454 4045 24736
intro 24737
gen 24738
mp 1928 4045 24739
intro 24740
dne 24741
intro 24742
gen 24743
gen 24744
mp 1932 24676 24745
intro 24746
+ 5 17
= 450 24748
imp 24749 89
all 24750
imp 24751 89
= 1428 18
imp 24753 89
all 24754
imp 24755 89
imp 24756 1432
imp 6517 24757
= 1283 18
imp 24759 89
all 24760
imp 24761 89
imp 24762 1287
imp 1391 24763
all 24764
spec 1914 17 4045
spec 24765 1 24766
spec 24758 5 24767
mp 931 24768 4045
spec 7241 1 7242
subst 1432 8 13 24770 4045
mp 24752 24769 24771
intro 24772
intro 24773
gen 24774
gen 24775
gen 24776
mp 1920 24747 24777
intro 24778
= 1428 2373
imp 24780 89
all 24781
= 1283 127
imp 24783 89
all 24784
imp 24785 89
+ 19979 1
= 24787 142
imp 24788 89
all 24789
imp 24790 89
spec 102 142 4045
subst 1597 0 17 7908 24792
intro 24793
= 128 0
imp 24795 89
all 24796
imp 24797 89
spec 1823 17 4045
+ 127 142
+ 24800 1
+ 0 142
= 24801 24802
imp 24803 89
all 24804
imp 24805 89
+ 0 5
= 7380 24807
imp 24808 89
all 24809
imp 24810 89
= 143 0
imp 24812 89
all 24813
imp 24814 89
imp 24811 24815
+ 636 1
= 24817 18
imp 24818 89
all 24819
imp 24820 89
imp 24821 4053
all 24822
spec 181 17 4045
spec 24823 0 24824
spec 24816 127 24825
= 24787 24802
imp 24827 89
all 24828
imp 24829 89
= 24801 19979
imp 24831 89
all 24832
imp 24833 89
+ 142 261
+ 24835 1
= 24836 20094
imp 24837 89
all 24838
imp 24839 89
+ 20094 1
= 24841 5
imp 24842 89
all 24843
imp 24844 89
= 24836 5
imp 24846 89
all 24847
imp 24848 89
imp 24845 24849
imp 24840 24850
+ 0 127
+ 261 673
+ 24853 1
= 24854 17
imp 24855 89
all 24856
imp 24857 89
= 24854 5
imp 24859 89
all 24860
imp 24861 89
imp 123 24862
imp 24858 24863
all 24864
spec 140 11259 4045
spec 24865 2373 24866
spec 24851 24852 24867
= 11259 2373
= 24800 1
imp 24870 24849
spec 125 11259 4045
spec 24871 2373 24872
spec 7174 17 7175
refl 2373
law 24875
subst 19980 2373 11259 24874 24876
mp 24869 24873 24877
mp 24834 24868 24878
= 143 24802
imp 24880 89
all 24881
imp 24882 89
= 24841 261
imp 24884 89
all 24885
imp 24886 89
imp 4271 24845
imp 24887 24888
+ 673 261
+ 24890 1
= 24891 17
imp 24892 89
all 24893
imp 24894 89
= 24891 5
imp 24896 89
all 24897
imp 24898 89
imp 123 24899
imp 24895 24900
all 24901
spec 140 2373 4045
spec 24902 127 24903
spec 24889 24852 24904
mp 24791 24905 4045
= 127 24852
imp 5428 4271
spec 125 127 4045
spec 24908 24852 24909
= 1 24802
refl 24852
law 24912
subst 24911 24852 127 18248 24913
mp 24907 24910 24914
mp 24883 24906 24915
mp 24830 24879 24916
mp 24806 24826 24917
mp 24798 24799 24918
mp 1233 24794 24919
intro 24920
= 22961 142
imp 24922 89
all 24923
imp 24924 89
= 24787 1933
imp 24926 89
all 24927
imp 24928 89
= 24841 6174
imp 24930 89
all 24931
imp 24932 89
= 14716 5
imp 24934 89
all 24935
imp 24936 89
imp 24937 24845
imp 24933 24938
spec 24902 1428 24903
spec 24939 127 24940
= 2373 1428
= 19979 1
imp 24943 24845
spec 125 2373 4045
spec 24944 1428 24945
= 1 1933
refl 1428
law 24948
subst 24947 1428 2373 4045 24949
mp 24942 24946 24950
mp 24929 24941 24951
= 14616 142
imp 24953 89
all 24954
imp 24955 89
= 22961 14615
imp 24957 89
all 24958
imp 24959 89
= 14716 21058
imp 24961 89
all 24962
imp 24963 89
+ 21058 1
= 24965 5
imp 24966 89
all 24967
imp 24968 89
imp 24969 24937
imp 24964 24970
+ 23927 1
= 24972 17
imp 24973 89
all 24974
imp 24975 89
= 24972 5
imp 24977 89
all 24978
imp 24979 89
imp 123 24980
imp 24976 24981
all 24982
spec 140 1428 4045
spec 24983 1965 24984
spec 24971 127 24985
= 1503 673
imp 24987 89
all 24988
imp 24989 89
= 14716 6191
imp 24991 89
all 24992
imp 24993 89
imp 123 24994
imp 24990 24995
= 2275 680
imp 24997 89
all 24998
imp 24999 89
+ 24089 1
= 25001 6202
imp 25002 89
all 25003
imp 25004 89
imp 123 25005
imp 25000 25006
all 25007
+ 24257 1
= 25009 163
imp 25010 89
all 25011
imp 25012 89
imp 123 25013
imp 10784 25014
all 25015
all 25016
spec 172 142 4045
spec 25017 142 25018
spec 25008 1 25019
spec 24996 5 25020
spec 107 142 4045
mp 14708 25021 25022
imp 484 476
spec 221 5 4045
spec 25024 1 25025
mp 215 25026 4045
mp 219 25023 25027
mp 24960 24986 25028
= 1965 127
= 14615 1
imp 25031 24969
spec 125 1965 4045
spec 25032 127 25033
mp 25030 25034 4045
mp 24956 25029 25035
mp 24925 24952 25036
mp 24791 24921 25037
mp 24786 4045 25038
intro 25039
= 1554 142
imp 25041 89
all 25042
imp 25043 89
spec 25042 1 4045
= 22535 19979
+ 1 6191
= 25047 7173
= 6191 142
imp 25048 25049
+ 1 24089
= 25051 13
= 24089 5
imp 25052 25053
all 25054
spec 46 1283 4045
spec 25055 127 25056
spec 25050 142 25057
= 23596 1
+ 14615 1283
+ 21058 6191
= 25061 1
* 261 25
* 673 150
= 25064 1
= 25064 1554
refl 25063
law 25067
subst 25066 25 5 4045 25068
subst 25065 1933 19979 4045 25069
= 1 25064
* 673 128
+ 21058 1554
= 25072 25073
* 680 8
+ 6202 2320
= 25075 25076
all 25077
spec 74 261 4045
spec 25078 17 25079
spec 25074 1 25080
subst 25071 25063 25060 25081 25068
subst 25062 25063 19979 25070 25082
= 23596 25047
= 1 21058
refl 14615
law 25086
subst 25085 14615 142 4045 25087
refl 22535
law 25089
subst 25084 142 14615 25088 25090
subst 25059 25060 19979 25083 25091
mp 25046 25058 25092
mp 24783 25045 25093
intro 25094
mp 25044 4045 25095
intro 25096
gen 25097
mp 122 4045 25098
intro 25099
dne 25100
mp 24786 4045 25101
intro 25102
mp 215 25040 25103
intro 25104
dne 25105
mp 24786 4045 25106
intro 25107
gen 25108
mp 24782 4045 25109
intro 25110
dne 25111
mp 6517 4045 25112
intro 25113
gen 25114
mp 453 4045 25115
intro 25116
dne 25117
intro 25118
intro 25119
gen 25120
gen 25121
gen 25122
mp 1915 24779 25123
intro 25124
mp 1890 4045 4045
intro 25126
intro 25127
mp 1892 4045 25128
intro 25129
dne 25130
mp 1889 25131 13139
intro 25132
dne 25133
mp 480 4045 25134
mp 1892 4045 12975
intro 25136
dne 25137
mp 592 4045 25138
imp 658 592
imp 548 25140
all 25141
imp 25142 89
imp 4312 25143
imp 25144 89
imp 25145 89
imp 21828 25146
mp 25145 4045 4045
intro 25148
intro 25149
mp 25147 4045 25150
intro 25151
dne 25152
mp 25142 4045 4045
intro 25154
intro 25155
mp 25144 25153 25156
intro 25157
dne 25158
spec 25141 1 25159
mp 658 25160 4045
mp 592 25161 4045
intro 25162
intro 25163
gen 25164
mp 1896 25139 25165
intro 25166
mp 1899 25135 25167
intro 25168
intro 25169
gen 25170
gen 25171
gen 25172
mp 1906 25125 25173
intro 25174
imp 1861 89
all 25176
imp 25177 89
imp 22754 89
all 25179
imp 25180 89
spec 25179 1 4045
imp 2032 22754
imp 2073 22779
all 25184
imp 22870 22805
all 25186
all 25187
spec 1865 127 4045
spec 25188 17 25189
spec 25185 5 25190
spec 25183 1 25191
mp 1839 25192 4045
mp 1861 25182 25193
intro 25194
mp 25181 4045 25195
intro 25196
gen 25197
mp 1841 4045 25198
intro 25199
dne 25200
mp 25178 4045 25201
intro 25202
gen 25203
mp 1844 23387 25204
intro 25205
dne 25206
mp 1882 4045 25207
intro 25208
= 5 5
imp 206 25210
+ 59 17
= 25212 17
imp 25213 89
all 25214
imp 25215 89
imp 25216 89
imp 201 25217
imp 25218 89
imp 441 25219
imp 25220 89
imp 25211 25221
imp 25222 89
spec 1880 5 4045
intro 4677
mp 25211 4045 25225
mp 25220 25226 23449
intro 25227
mp 25223 25224 25228
intro 25229
mp 1882 4045 25230
intro 25231
mp 207 25209 25232
intro 25233
dne 25234
gen 25235
gen 25236
mp 1884 25175 25237
intro 25238
mp 1849 4045 23482
mp 599 4045 23476
spec 1852 5 4045
mp 1838 4045 22885
intro 25243
dne 25244
mp 1836 25242 25245
intro 25246
mp 1854 25241 25247
intro 25248
intro 25249
mp 1858 25240 25250
intro 25251
intro 25252
gen 25253
gen 25254
gen 25255
gen 25256
mp 1866 25239 25257
intro 25258
spec 518 1 4045
mp 441 25260 4045
imp 22667 89
all 25262
imp 25263 89
imp 22680 89
all 25265
imp 25266 89
subst 1687 5 208 4045 4677
+ 3454 5
= 25269 142
imp 25270 89
all 25271
imp 25272 89
imp 25273 89
imp 10966 25274
imp 25275 89
imp 25276 89
all 25277
spec 505 1 4045
spec 504 17 25279
+ 6782 1
= 25281 261
imp 25282 89
imp 22332 25283
imp 25284 89
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
= 7 262
imp 25292 89
all 25293
imp 25294 89
+ 267 1
= 25296 673
imp 25297 89
imp 25295 25298
imp 25299 89
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
all 25304
imp 25305 89
spec 25304 1 4045
imp 286 25271
imp 25308 89
spec 25286 5 4045
mp 286 4045 4045
mp 25270 25311 4045
intro 25312
mp 25309 25310 25313
intro 25314
mp 25288 25307 25315
intro 25316
mp 25306 4045 25317
intro 25318
gen 25319
mp 25272 4045 25320
intro 25321
dne 25322
intro 25323
mp 25273 4045 4045
intro 25325
intro 25326
mp 25275 4045 25327
intro 25328
dne 25329
mp 25273 25324 25330
intro 25331
mp 10966 4045 4045
intro 25333
intro 25334
mp 25275 4045 25335
intro 25336
dne 25337
mp 10966 25332 25338
intro 25339
mp 25276 25340 4045
mp 25291 4045 25341
intro 25342
gen 25343
mp 25278 25280 25344
intro 25345
dne 25346
subst 25267 208 5 25268 25347
mp 25264 4045 25348
intro 25349
gen 25350
mp 211 25261 25351
intro 25352
dne 25353
intro 25354
gen 25355
gen 25356
mp 1848 25259 25357
intro 25358
mp 102 4045 22132
mp 92 4045 14014
intro 4045
intro 25362
gen 25363
mp 1827 25361 25364
intro 25365
mp 1830 25360 25366
intro 25367
gen 25368
mp 1834 25359 25369
intro 25370
spec 229 1 4045
spec 228 0 25372
mp 1822 25373 4045
mp 112 25374 10994
intro 25375
gen 25376
mp 1824 25371 25377
intro 25378
imp 2351 2314
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
imp 25384 2328
imp 25385 89
imp 25386 89
imp 2477 25387
imp 25388 89
imp 25389 89
imp 2337 25390
imp 25391 89
imp 11288 2479
imp 25393 89
imp 25394 89
all 25395
imp 25396 89
imp 25397 2487
imp 25398 89
imp 25399 89
imp 18694 25400
imp 25401 89
imp 25402 89
imp 11273 25403
imp 25404 89
= 17 142
imp 25405 25406
imp 25392 25407
imp 12216 21401
imp 25409 89
imp 25410 89
all 25411
imp 25412 89
= 11415 127
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
imp 2645 25418
imp 11413 25419
imp 25420 89
imp 25413 25421
imp 25422 89
imp 25423 89
imp 2637 25424
imp 25425 89
imp 25426 89
imp 12201 25427
imp 25428 89
imp 18771 1610
imp 25429 25430
all 25431
imp 18825 22966
imp 20202 25433
all 25434
all 25435
spec 18874 5 18903
spec 25436 1 25437
spec 25432 127 25438
spec 25408 17 25439
mp 1609 25440 4045
mp 1570 25441 4045
mp 16565 4045 25442
intro 25443
gen 25444
mp 1811 4045 25445
intro 25446
dne 25447
intro 25448
gen 25449
intro 25450
gen 25451
gen 25452
gen 25453
gen 25454
mp 1819 25379 25455
intro 25456
imp 1651 1468
imp 1233 1468
imp 19460 1418
imp 25460 89
imp 25461 89
all 25462
imp 25463 89
imp 1234 1619
imp 1685 25465
imp 25466 89
imp 25464 25467
imp 25468 89
imp 25469 89
imp 25459 25470
imp 25471 89
imp 25472 89
imp 25458 25473
imp 25474 89
imp 25475 89
all 25476
imp 25477 89
imp 2591 25478
imp 2592 1468
imp 25480 89
imp 25479 25481
imp 25482 89
spec 1805 0 4045
dne 12982
intro 25485
mp 25479 4045 25486
mp 25480 25487 23443
intro 25488
mp 25483 25484 25489
intro 25490
mp 1807 4045 25491
intro 25492
imp 1801 89
all 25494
spec 1778 1 4045
spec 1777 5 25496
imp 12722 89
spec 12721 1 4045
mp 1802 4045 25362
mp 1693 4045 4045
intro 25501
dne 25502
intro 25503
mp 1696 25500 25504
intro 25505
mp 1804 25499 25506
intro 25507
mp 25498 4045 25508
intro 25509
gen 25510
mp 25495 25497 25511
intro 25512
dne 25513
mp 1807 4045 25514
intro 25515
mp 2592 25493 25516
intro 25517
dne 25518
gen 25519
gen 25520
mp 1809 25457 25521
intro 25522
imp 13826 89
spec 1778 5 4045
spec 25524 1 25525
imp 2828 89
all 25527
imp 25528 89
imp 1812 89
all 25530
imp 25531 89
spec 25530 5 4045
spec 2810 1 4045
mp 1444 25534 4045
intro 25535
mp 2812 25533 25536
intro 25537
mp 25532 4045 25538
intro 25539
gen 25540
mp 1621 4045 25541
intro 25542
dne 25543
mp 25529 4045 25544
intro 25545
gen 25546
mp 1776 25526 25547
intro 25548
dne 25549
gen 25550
gen 25551
mp 1779 25523 25552
intro 25553
imp 255 25524
all 25555
all 25556
imp 10966 25524
imp 255 13829
all 25559
spec 25560 208 4045
spec 25558 1 25561
mp 10962 25562 10970
gen 25563
intro 25564
all 25558
imp 25556 25566
all 25567
imp 10980 1777
all 25569
ind 25556
mp 25570 25571 11000
imp 1466 89
imp 1414 1468
imp 1415 1468
imp 19295 968
imp 25576 89
imp 25577 89
imp 393 25578
imp 25579 89
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
all 25584
imp 25585 89
imp 25586 4382
imp 25587 89
imp 25588 89
all 25589
imp 25590 89
imp 25591 4390
imp 25592 89
imp 25593 89
imp 25575 25594
imp 25595 89
imp 25596 89
imp 25574 25597
imp 25598 89
imp 25599 89
all 25600
imp 25601 89
spec 13825 0 4045
imp 1466 1468
imp 397 1027
all 25605
all 25606
imp 25607 968
imp 25608 89
imp 25609 89
imp 393 25610
imp 25611 89
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
all 25616
imp 25617 89
= 64 5
imp 25619 89
imp 25618 25620
imp 25621 89
imp 25622 89
all 25623
imp 25624 89
imp 207 1482
imp 1480 25626
imp 25627 89
imp 25625 25628
imp 25629 89
imp 25630 89
imp 23428 25631
imp 25632 89
imp 25633 89
imp 25604 25634
imp 25635 89
spec 25600 1 4045
mp 25604 4045 23443
imp 19449 421
imp 25639 89
imp 25640 89
imp 393 25641
imp 25642 89
imp 25643 89
all 25644
imp 25645 89
imp 25646 89
all 25647
imp 25648 89
imp 56 89
imp 25649 25650
imp 25651 89
spec 25623 51 4045
spec 432 17 4045
mp 25649 4045 25654
mp 56 25655 7335
intro 25656
mp 25652 25653 25657
intro 25658
mp 25625 4045 25659
mp 25627 25660 25363
intro 25661
mp 25630 23444 25662
intro 25663
mp 25633 25638 25664
intro 25665
mp 25636 25637 25666
intro 25667
mp 25602 25603 25668
intro 25669
mp 25524 4045 25670
intro 25671
imp 13487 89
all 25673
imp 25674 89
imp 4956 89
all 25676
imp 25677 89
imp 599 25678
spec 25679 1 4045
= 14963 17
imp 25681 89
all 25682
imp 25683 89
spec 14977 5 14979
mp 14971 25685 15014
= 2069 17
imp 25687 89
all 25688
imp 25689 89
= 14963 1965
imp 25691 89
all 25692
imp 25693 89
= 11020 14615
imp 25695 89
all 25696
imp 25697 89
= 14616 5
imp 25699 89
all 25700
imp 25701 89
imp 25702 14975
imp 25698 25703
spec 15028 450 15029
spec 25704 5 25705
= 11020 6191
imp 25707 89
all 25708
imp 25709 89
imp 123 25710
imp 437 25711
imp 1552 25712
all 25713
spec 11120 127 11121
spec 25714 1 25715
spec 11110 1 25716
imp 1414 89
imp 4271 89
imp 25719 2068
spec 257 127 4045
spec 25720 51 25721
mp 25718 25722 4045
mp 1427 25717 25723
= 1428 0
mul0 127
law 25726
subst 25725 0 1 11164 25727
subst 2074 450 0 25728 22083
mp 1415 4045 25729
intro 25730
mp 206 25731 13917
intro 25732
mp 4520 13916 25733
mp 441 25724 25734
mp 107 25735 15047
mp 25694 25706 25736
imp 7560 25702
spec 125 450 4045
spec 25738 5 25739
mp 928 25740 4045
mp 25690 25737 25741
mp 25684 25686 25742
mp 255 25680 25743
imp 2529 89
all 25745
imp 25746 89
imp 13608 89
all 25748
imp 25749 89
imp 19776 89
all 25751
imp 25752 89
= 282 0
imp 11368 25754
imp 2273 25754
imp 4473 11387
all 25757
all 25758
imp 25759 8633
imp 25760 89
imp 25761 89
imp 393 25762
imp 25763 89
imp 25764 89
all 25765
imp 25766 89
imp 25767 89
all 25768
imp 25769 89
imp 25770 2479
imp 25771 89
imp 25772 89
all 25773
imp 25774 89
imp 25775 13581
imp 25776 89
imp 25777 89
imp 25756 25778
imp 25779 89
imp 25780 89
imp 25755 25781
imp 25782 89
imp 25783 89
all 25784
imp 25785 89
spec 25751 183 4045
imp 2279 7813
imp 1509 7813
imp 3978 2298
all 25790
all 25791
imp 25792 8577
imp 25793 89
imp 25794 89
imp 393 25795
imp 25796 89
imp 25797 89
all 25798
imp 25799 89
imp 25800 89
all 25801
imp 25802 89
imp 25803 18676
imp 25804 89
imp 25805 89
all 25806
imp 25807 89
imp 1553 2325
imp 2261 25809
imp 25810 89
imp 25808 25811
imp 25812 89
imp 25813 89
imp 25789 25814
imp 25815 89
imp 25816 89
imp 25788 25817
imp 25818 89
spec 25784 5 4045
mp 2279 4045 4045
intro 25821
dne 25822
intro 25823
mp 25788 4045 25824
mp 1509 4045 4045
intro 25826
dne 25827
intro 25828
mp 25789 4045 25829
imp 7643 1527
all 25831
all 25832
s 24423
+ 25834 1
= 25835 7649
imp 25836 89
all 25837
imp 25838 89
+ 7654 24423
= 17 25840
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
imp 25839 25845
imp 25846 89
imp 25847 89
imp 25833 25848
imp 25849 89
imp 25850 89
imp 393 25851
imp 25852 89
imp 25853 89
all 25854
imp 25855 89
imp 25856 89
all 25857
imp 25858 89
* 6160 5
= 25860 142
imp 25861 89
imp 25859 25862
imp 25863 89
spec 25806 6160 4045
* 127 1249
s 25866
+ 25867 1
= 25868 3961
imp 25869 89
all 25870
imp 25871 89
+ 3966 25866
= 17 25873
imp 25874 89
all 25875
imp 25876 89
imp 25877 89
imp 25872 25878
imp 25879 89
imp 25880 89
imp 25792 25881
imp 25882 89
imp 25883 89
imp 393 25884
imp 25885 89
imp 25886 89
all 25887
imp 25888 89
imp 25889 89
all 25890
imp 25891 89
imp 2351 25892
imp 770 11387
all 25894
all 25895
imp 25896 864
imp 25897 89
imp 25898 89
imp 393 25899
imp 25900 89
imp 25901 89
all 25902
imp 25903 89
imp 25904 89
all 25905
imp 25906 89
imp 880 11387
all 25908
all 25909
* 127 1511
s 25911
+ 25912 1
= 25913 889
imp 25914 89
all 25915
imp 25916 89
+ 894 25911
= 17 25918
imp 25919 89
all 25920
imp 25921 89
imp 25922 89
imp 25917 25923
imp 25924 89
imp 25925 89
imp 25910 25926
imp 25927 89
imp 25928 89
imp 393 25929
imp 25930 89
imp 25931 89
all 25932
imp 25933 89
imp 25934 89
all 25935
imp 25936 89
imp 25907 25937
all 25938
spec 917 673 4045
spec 25939 17 25940
spec 25893 1 25941
mp 1586 25942 4045
mp 25859 4045 25943
* 845 17
= 25945 1
* 673 64
* 680 6153
= 25948 1
= 25948 2320
refl 25947
law 25951
subst 25950 64 127 4045 25952
subst 25949 21058 142 4045 25953
* 1 937
= 1 25948
* 1 6191
* 5 24089
= 25958 59
refl 25957
law 25960
subst 25959 6191 937 24092 25961
spec 23965 5 23966
* 1554 5
* 6202 17
= 25965 1379
refl 25964
law 25967
subst 25966 1554 6160 23971 25968
= 1 25965
spec 6205 5 23981
subst 25970 25964 25947 25971 25968
subst 25949 25964 25860 25969 25972
subst 25949 25860 25957 25963 25973
subst 25949 25957 25955 25962 25974
subst 25956 25947 25955 25975 25952
subst 25946 25957 25955 25962 25963
subst 25946 25955 25947 25976 25977
subst 25946 25947 142 25954 25978
mp 25861 25944 25979
intro 25980
mp 25864 25865 25981
intro 25982
mp 25808 4045 25983
mp 2261 4045 4045
= 2320 0
mul0 673
law 25987
subst 25986 0 127 16520 25988
* 680 142
= 1 25990
refl 21058
law 25992
subst 25991 21058 142 4045 25993
subst 8359 21058 0 25989 25994
mp 1509 4045 25995
intro 25996
mp 1387 25985 25997
intro 25998
intro 25999
mp 25810 25984 26000
intro 26001
mp 25813 25830 26002
intro 26003
mp 25816 25825 26004
intro 26005
mp 25819 25820 26006
intro 26007
mp 25786 25787 26008
intro 26009
intro 26010
mp 1280 4045 4045
intro 26012
intro 26013
mp 3927 4045 26014
intro 26015
dne 26016
mp 1280 26011 26017
intro 26018
mp 1586 4045 4045
intro 26020
intro 26021
mp 3927 4045 26022
intro 26023
dne 26024
mp 1586 26019 26025
intro 26026
mp 3928 26027 4045
mp 25753 4045 26028
intro 26029
gen 26030
mp 3930 4045 26031
intro 26032
dne 26033
intro 26034
mp 3933 4045 4045
intro 26036
intro 26037
mp 3935 4045 26038
intro 26039
dne 26040
mp 3933 26035 26041
intro 26042
mp 3931 4045 4045
intro 26044
intro 26045
mp 3935 4045 26046
intro 26047
dne 26048
mp 3931 26043 26049
intro 26050
mp 3936 4045 4045
intro 26052
intro 26053
mp 3938 4045 26054
intro 26055
dne 26056
mp 3936 26051 26057
intro 26058
mp 1417 4045 4045
intro 26060
intro 26061
mp 3938 4045 26062
intro 26063
dne 26064
mp 1417 26059 26065
intro 26066
mp 3939 4045 4045
intro 26068
intro 26069
mp 3941 4045 26070
intro 26071
dne 26072
mp 3939 26067 26073
intro 26074
mp 1571 4045 4045
intro 26076
intro 26077
mp 3941 4045 26078
intro 26079
dne 26080
mp 1571 26075 26081
intro 26082
mp 3942 26083 4045
mp 25750 4045 26084
intro 26085
gen 26086
mp 3944 4045 26087
intro 26088
dne 26089
mp 25747 4045 26090
intro 26091
gen 26092
mp 13828 25744 26093
intro 26094
dne 26095
mp 25675 4045 26096
intro 26097
gen 26098
mp 930 4045 26099
intro 26100
dne 26101
mp 25524 4045 26102
intro 26103
mp 1482 25672 26104
intro 26105
dne 26106
mp 25524 4045 26107
intro 26108
mp 206 4045 4045
intro 26110
dne 26111
intro 26112
intro 26113
mp 25627 25660 26114
intro 26115
mp 25630 23444 26116
intro 26117
mp 25633 25638 26118
intro 26119
mp 25636 25637 26120
intro 26121
mp 25602 25603 26122
intro 26123
mp 25524 4045 26124
intro 26125
mp 207 26109 26126
intro 26127
dne 26128
mp 25524 4045 26129
intro 26130
intro 19193
mp 25627 25660 26132
intro 26133
mp 25630 23444 26134
intro 26135
mp 25633 25638 26136
intro 26137
mp 25636 25637 26138
intro 26139
mp 25602 25603 26140
intro 26141
mp 25524 4045 26142
intro 26143
mp 25573 26131 26144
intro 26145
dne 26146
intro 26147
imp 2027 25678
spec 26149 1 4045
mp 599 26150 13180
intro 26151
gen 26152
mp 25560 26148 26153
intro 26154
gen 26155
intro 26156
gen 26157
mp 25568 25572 26158
mp 25557 25565 26159
gen 26160
mp 1779 25554 26161
intro 26162
= 1763 7745
imp 26164 89
all 26165
imp 26166 89
= 1140 9420
imp 26168 89
all 26169
imp 26170 89
+ 9420 1
= 26172 5
imp 26173 89
all 26174
imp 26175 89
= 1140 5
imp 26177 89
all 26178
imp 26179 89
imp 26176 26180
imp 26171 26181
* 673 142
s 26183
+ 26184 1
= 26185 17
imp 26186 89
all 26187
imp 26188 89
= 26185 5
imp 26190 89
all 26191
imp 26192 89
imp 123 26193
imp 26189 26194
all 26195
spec 140 2905 4045
spec 26196 6782 26197
spec 26182 70 26198
+ 161 51
+ 26200 1
= 26201 7745
imp 26202 89
all 26203
imp 26204 89
= 1763 26200
imp 26206 89
all 26207
imp 26208 89
+ 1138 51
= 1140 26210
imp 26211 89
all 26212
imp 26213 89
+ 26210 1
= 26215 5
imp 26216 89
all 26217
imp 26218 89
imp 26219 26180
imp 26214 26220
+ 163 51
spec 26196 26222 26197
spec 26221 6782 26223
= 2905 26222
= 1762 1
imp 26226 26180
spec 125 2905 4045
spec 26227 26222 26228
+ 51 7299
= 1 26200
= 26200 1
+ 7299 51
+ 2182 1
+ 1 2182
= 26234 26235
spec 15 7299 4045
spec 26236 51 26237
= 26200 10507
spec 21233 5 21234
refl 26222
law 26241
subst 26239 163 7299 26240 26242
subst 26232 26233 26230 26238 26243
subst 26231 26222 26230 26244 26242
s 7299
+ 2182 51
= 1 26247
= 26247 1
+ 7299 0
s 26250
+ 2182 0
s 26252
= 26253 208
add0 7299
law 26255
refl 26251
law 26257
subst 26254 26250 7299 26256 26258
addS 7299 0
law 26260
subst 26249 26251 26246 26259 26261
refl 26233
law 26263
subst 26248 26233 26246 26262 26264
= 1762 208
refl 2905
law 26267
subst 26266 163 7299 26240 26268
subst 26226 26246 26233 26265 26269
subst 26226 26233 26230 26238 26270
subst 26226 26230 26222 26245 26271
mp 26225 26229 26272
mp 26209 26224 26273
+ 161 17
+ 26275 1
= 26276 7745
imp 26277 89
all 26278
imp 26279 89
= 26201 26275
imp 26281 89
all 26282
imp 26283 89
+ 1138 127
= 26215 26285
imp 26286 89
all 26287
imp 26288 89
+ 26285 1
= 26290 5
imp 26291 89
all 26292
imp 26293 89
imp 26294 26219
imp 26289 26295
+ 26183 51
+ 26297 1
= 26298 17
imp 26299 89
all 26300
imp 26301 89
= 26298 5
imp 26303 89
all 26304
imp 26305 89
imp 123 26306
imp 26302 26307
all 26308
+ 163 5
spec 140 26222 4045
spec 26309 26310 26311
spec 26296 6782 26312
= 162 161
imp 26314 89
all 26315
imp 26316 89
+ 1138 1
= 26318 1138
imp 26319 89
all 26320
imp 26321 89
+ 1138 5
= 26215 26323
imp 26324 89
all 26325
imp 26326 89
imp 441 26327
imp 26322 26328
+ 26183 1
= 26330 26183
imp 26331 89
all 26332
imp 26333 89
+ 26183 17
+ 26335 1
+ 26183 5
= 26336 26337
imp 26338 89
all 26339
imp 26340 89
imp 123 26341
imp 26334 26342
all 26343
+ 17709 1
= 26345 127
imp 26346 89
all 26347
imp 26348 89
+ 17709 17
+ 26350 1
= 26351 150
imp 26352 89
all 26353
imp 26354 89
imp 123 26355
imp 26349 26356
all 26357
all 26358
spec 159 163 4045
spec 26359 163 26360
spec 26344 51 26361
spec 26329 5 26362
spec 107 163 4045
mp 26317 26363 26364
mp 437 26365 4045
mp 26284 26313 26366
= 26310 6782
= 26275 1
imp 26369 26294
spec 125 26310 4045
spec 26370 6782 26371
+ 5 7299
= 1 7745
= 7745 1
* 7156 5
* 7355 17
= 26377 1
+ 379 163
+ 8895 161
= 26380 1
+ 5 163
+ 17 161
= 26383 25
refl 26382
law 26385
subst 26384 163 7299 26240 26386
+ 1 161
= 26380 26388
refl 26379
law 26390
subst 26389 379 5 11049 26391
subst 26381 26382 26373 26387 26392
* 7355 1
+ 55 1428
= 26394 26395
spec 7346 127 7347
spec 26396 5 26397
subst 26378 26379 26373 26393 26398
= 7745 1379
= 259 1
= 1 7170
= 7170 1
s 22711
+ 142 0
s 26405
= 26406 208
refl 26404
law 26408
subst 26407 22711 127 17363 26409
addS 127 0
law 26411
subst 26403 26404 282 26410 26412
refl 7168
law 26414
subst 26402 7168 282 26413 26415
subst 26401 7168 7156 7176 26416
refl 6782
law 26418
subst 26400 282 7156 26417 26419
subst 26375 26376 26373 26399 26420
subst 26374 6782 26373 26421 26419
+ 7299 5
spec 26236 5 26237
= 26275 42
refl 26310
law 26426
subst 26425 163 7299 26240 26427
subst 26369 26423 26373 26424 26428
subst 26369 26373 6782 26422 26429
mp 26368 26372 26430
mp 26280 26367 26431
mp 26205 26274 26432
mp 26167 26199 26433
= 26172 1965
imp 26435 89
all 26436
imp 26437 89
imp 136 26438
imp 4263 26439
= 14375 1933
imp 26441 89
all 26442
imp 26443 89
imp 123 26444
imp 4267 26445
all 26446
* 1296 17
+ 26448 1
= 26449 163
imp 26450 89
all 26451
imp 26452 89
imp 123 26453
imp 4865 26454
all 26455
all 26456
spec 172 282 4045
spec 26457 17 26458
spec 26447 5 26459
spec 26440 1 26460
mp 1761 26461 4045
mp 123 26462 4045
mp 14864 26434 26463
intro 26464
intro 26465
intro 26466
gen 26467
gen 26468
gen 26469
gen 26470
mp 1774 26163 26471
intro 26472
imp 25618 980
spec 982 17 4045
spec 26474 1 26475
imp 672 1027
all 26477
all 26478
imp 26479 6959
imp 26480 89
imp 26481 89
imp 393 26482
imp 26483 89
imp 26484 89
all 26485
imp 26486 89
imp 26487 89
all 26488
imp 26489 89
subst 26490 5 0 18563 4045
mp 19460 26476 26491
subst 2585 1 51 26492 8558
subst 441 51 1 26493 8754
mp 441 4045 26494
intro 26495
mp 1480 14513 11130
mp 654 19198 26497
spec 19197 5 26498
spec 19195 1 26499
mp 875 26500 4045
mp 441 4045 26501
intro 26502
mp 1748 26496 26503
intro 26504
dne 26505
intro 26506
intro 26507
gen 26508
gen 26509
gen 26510
gen 26511
mp 1757 26473 26512
intro 26513
imp 1007 441
all 26515
imp 1704 26516
all 26517
imp 979 441
all 26519
ind 1704
subst 2585 1 51 19464 8558
spec 107 51 4045
subst 441 51 1 26522 26523
intro 26524
gen 26525
mp 26520 26521 26526
subst 1687 5 1058 19556 4677
spec 448 1 4045
spec 447 127 26529
imp 1727 441
spec 26531 1 4045
mp 1057 26532 19564
mp 441 26530 26533
mp 540 26534 4045
subst 441 1058 5 26528 26535
mp 437 4045 26536
intro 26537
gen 26538
mp 1064 19519 26539
intro 26540
dne 26541
intro 26542
gen 26543
intro 26544
gen 26545
mp 26518 26527 26546
intro 26547
gen 26548
mp 1707 26514 26549
intro 26550
mp 1698 4045 6372
intro 26552
dne 26553
mp 1695 26554 4045
mp 206 4045 26555
intro 26556
imp 15806 206
spec 1680 5 4045
spec 26558 1 26559
mp 1694 4045 4045
intro 26561
intro 26562
mp 1698 4045 26563
intro 26564
dne 26565
mp 1693 26566 4045
mp 1678 26560 26567
mp 206 4045 26568
intro 26569
mp 1695 26557 26570
intro 26571
dne 26572
intro 26573
gen 26574
gen 26575
mp 1702 26551 26576
intro 26577
imp 14066 89
spec 1626 1 4045
spec 1625 51 26580
spec 125 1 4045
spec 124 51 26582
mp 980 26583 19589
mp 14066 4045 26584
intro 26585
mp 2602 26581 26586
mp 1680 4045 26587
intro 26588
spec 1653 1 4045
spec 1652 51 26590
mp 14066 26591 4045
mp 1680 4045 26592
intro 26593
mp 26579 26589 26594
intro 26595
dne 26596
gen 26597
mp 1681 26578 26598
intro 26599
imp 2809 1349
imp 1609 1571
all 26602
imp 4953 2499
all 26604
all 26605
spec 1501 127 4045
spec 26606 17 26607
spec 26603 5 26608
spec 26601 1 26609
mp 1444 26610 4045
mp 1414 26611 4045
mp 1415 4045 26612
intro 26613
gen 26614
mp 1621 4045 26615
intro 26616
dne 26617
intro 26618
gen 26619
intro 26620
gen 26621
gen 26622
mp 1654 26600 26623
intro 26624
spec 1640 1 4045
spec 1639 51 26626
mp 1645 26627 4045
mp 97 26628 21848
intro 26629
gen 26630
mp 1647 26625 26631
intro 26632
imp 476 2074
imp 136 26634
spec 229 5 4045
spec 26635 1 26636
spec 4342 1 4343
mp 927 26638 4045
mp 207 26639 4045
mp 123 26637 26640
mp 2454 15502 4045
mp 219 26641 26642
mp 119 4045 26643
intro 26644
subst 119 0 5 4678 4045
intro 26646
= 48 17
imp 26648 89
all 26649
imp 26650 89
spec 1636 5 4045
subst 592 1 0 4045 4045
mp 26651 26652 26653
mp 1415 26647 26654
subst 2585 1 5 26655 8558
mp 119 4045 26656
intro 26657
mp 207 26645 26658
intro 26659
dne 26660
mp 119 4045 26661
intro 26662
subst 2074 0 1 11164 4045
intro 26664
mp 206 26665 15556
mp 119 4045 26666
intro 26667
mp 2454 26663 26668
intro 26669
dne 26670
intro 26671
intro 26672
gen 26673
gen 26674
mp 1641 26633 26675
intro 26676
spec 49 1 4045
= 1 22901
refl 48
law 26680
subst 26679 48 5 4045 26681
subst 2074 48 0 26678 26682
mp 1415 4045 26683
intro 26684
gen 26685
mp 1634 4045 26686
intro 26687
dne 26688
intro 26689
gen 26690
mp 1637 26677 26691
intro 26692
= 22660 17
imp 26694 89
all 26695
imp 26696 89
= 128 163
imp 26698 89
all 26699
imp 26700 89
= 143 161
imp 26702 89
all 26703
imp 26704 89
= 162 5
imp 26706 89
all 26707
imp 26708 89
imp 26709 722
imp 26705 26710
imp 123 4271
imp 4053 26712
all 26713
spec 140 17 4045
spec 26714 70 26715
spec 26711 5 26716
= 143 1965
imp 26718 89
all 26719
imp 26720 89
imp 441 26721
spec 471 17 4045
spec 26722 1 26723
mp 441 26724 13920
mp 26701 26717 26725
imp 23851 26709
spec 125 70 4045
spec 26727 5 26728
mp 924 26729 4045
mp 26697 26726 26730
intro 26731
= 163 450
subst 26733 1 0 4045 11168
subst 23851 22700 0 11137 26734
subst 2074 70 0 26735 23864
mp 1415 4045 26736
intro 26737
mp 207 26732 26738
mp 132 4045 26739
intro 26740
gen 26741
mp 926 4045 26742
intro 26743
dne 26744
intro 26745
intro 26746
gen 26747
gen 26748
mp 1631 26693 26749
intro 26750
= 1058 127
imp 26752 89
imp 25586 26753
imp 26754 89
imp 26755 89
all 26756
imp 26757 89
imp 1991 89
imp 1234 26759
imp 1427 26760
imp 26761 89
imp 26758 26762
imp 26763 89
imp 26764 89
imp 25459 26765
imp 26766 89
imp 26767 89
imp 25574 26768
imp 26769 89
imp 1348 1468
imp 1350 1468
imp 19320 1782
imp 26773 89
imp 26774 89
all 26775
imp 26776 89
imp 26777 2801
imp 26778 89
imp 26779 89
imp 26772 26780
imp 26781 89
imp 26782 89
imp 26771 26783
imp 26784 89
imp 26785 1233
imp 1403 26786
imp 2513 2479
imp 26788 89
imp 26789 89
all 26790
imp 26791 89
imp 26792 2487
imp 26793 89
imp 26794 89
imp 3301 26795
imp 26796 89
imp 26797 89
imp 2499 26798
imp 26799 89
imp 26800 22966
imp 18717 26801
all 26802
all 26803
all 25432
all 26805
imp 11571 1543
imp 26807 89
imp 26808 89
all 26809
imp 26810 89
imp 1553 18798
imp 5042 26812
imp 26813 89
imp 26811 26814
imp 26815 89
imp 26816 89
imp 1510 26817
imp 26818 89
imp 26819 89
imp 11539 26820
imp 26821 89
imp 19106 1610
imp 26822 26823
all 26824
all 26825
all 26826
all 26827
spec 1617 127 4045
spec 26828 17 26829
spec 26806 5 26830
spec 26804 1 26831
spec 1613 0 26832
spec 26787 17 26833
mp 1444 26834 4045
mp 25574 4045 23443
mp 25459 4045 23443
imp 25607 421
imp 26838 89
imp 26839 89
imp 393 26840
imp 26841 89
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
all 26846
imp 26847 89
= 8895 17
imp 26849 89
imp 26848 26850
imp 26851 89
spec 26756 51 4045
spec 432 127 4045
mp 26848 4045 26854
spec 56 17 4045
mp 26849 26855 26856
intro 26857
mp 26852 26853 26858
intro 26859
mp 26758 4045 26860
mp 26761 26861 25363
intro 26862
mp 26764 26837 26863
intro 26864
mp 26767 26836 26865
intro 26866
mp 26770 26835 26867
mp 1415 4045 26868
intro 26869
gen 26870
mp 1621 4045 26871
intro 26872
dne 26873
intro 26874
gen 26875
intro 26876
gen 26877
gen 26878
mp 1627 26751 26879
intro 26880
imp 1507 89
imp 5004 5428
imp 4271 26883
spec 229 127 4045
spec 26884 5 26885
imp 1541 2167
all 26887
imp 26888 1329
imp 1329 26888
imp 26890 89
imp 26889 26891
imp 1586 1587
all 26893
imp 2351 2478
all 26895
imp 11288 2546
all 26897
imp 26898 2977
imp 2977 26898
imp 26900 89
imp 26899 26901
imp 26902 89
imp 2361 26903
imp 26896 26904
imp 2274 26905
imp 2261 26906
imp 11495 2638
all 26908
imp 17432 2265
all 26910
imp 26911 7708
imp 7708 26911
imp 26913 89
imp 26912 26914
imp 26915 89
imp 11420 26916
imp 26909 26917
imp 2645 26918
imp 11413 26919
all 26920
imp 18790 658
all 26922
imp 26923 10838
imp 10838 26923
imp 26925 89
imp 26924 26926
imp 26927 89
imp 11585 26928
imp 13744 26929
imp 1234 26930
imp 5042 26931
all 26932
all 26933
imp 11792 1280
all 26935
imp 11705 658
all 26937
imp 26938 1329
imp 1329 26938
imp 26940 89
imp 26939 26941
imp 26942 89
imp 5118 26943
imp 26936 26944
imp 1234 26945
imp 5112 26946
all 26947
all 26948
all 26949
spec 1342 261 4045
spec 26950 127 26951
spec 26934 142 26952
spec 26921 5 26953
spec 26907 1 26954
imp 18430 89
imp 26956 22983
spec 257 261 4045
spec 26957 51 26958
mp 26882 26959 4045
mp 1552 26955 26960
mp 1553 26961 4045
imp 2495 26896
imp 18771 26909
all 26964
imp 17192 13744
all 26966
all 26967
spec 1449 261 4045
spec 26968 142 26969
spec 26965 5 26970
spec 26963 1 26971
mp 1609 26972 4045
mp 26894 26962 26973
imp 2495 2486
imp 18771 18762
all 26976
imp 17192 17183
all 26978
all 26979
spec 1454 261 4045
spec 26980 142 26981
spec 26977 5 26982
spec 26975 1 26983
mp 1609 26984 4045
mp 1552 26985 26960
mp 1553 26986 4045
mp 1598 26974 26987
mp 26889 4045 4045
intro 26989
intro 26990
mp 26892 26988 26991
intro 26992
dne 26993
imp 25405 26898
imp 11495 2265
all 26996
imp 18771 26997
all 26998
imp 11660 658
all 27000
imp 17192 27001
all 27002
all 27003
spec 1461 261 4045
spec 27004 142 27005
spec 26999 127 27006
spec 26995 17 27007
mp 1570 27008 4045
mp 26888 26994 27009
mp 1329 26886 27010
imp 1586 2167
all 27012
imp 27013 22243
imp 22243 27013
imp 27015 89
imp 27014 27016
imp 1541 1542
all 27018
imp 11288 2478
all 27020
imp 2351 2546
all 27022
imp 27023 23180
imp 23180 27023
imp 27025 89
imp 27024 27026
imp 27027 89
imp 2361 27028
imp 27021 27029
imp 2274 27030
imp 2261 27031
imp 12216 2265
all 27033
imp 27034 1329
imp 1329 27034
imp 27036 89
imp 27035 27037
imp 27038 89
imp 11420 27039
imp 26909 27040
imp 2645 27041
imp 11413 27042
all 27043
imp 12516 658
all 27045
imp 27046 4053
imp 4053 27046
imp 27048 89
imp 27047 27049
imp 27050 89
imp 11585 27051
imp 13744 27052
imp 1234 27053
imp 5042 27054
all 27055
all 27056
spec 26950 5 26951
spec 27057 142 27058
spec 27044 127 27059
spec 27032 17 27060
mp 1552 27061 26960
mp 1553 27062 4045
imp 25405 27021
spec 26965 127 26970
spec 27064 17 27065
mp 1570 27066 4045
mp 27019 27063 27067
imp 25405 2486
spec 26977 127 26982
spec 27069 17 27070
mp 1570 27071 4045
mp 1552 27072 26960
mp 1553 27073 4045
mp 1559 27068 27074
mp 27014 4045 4045
intro 27076
intro 27077
mp 27017 27075 27078
intro 27079
dne 27080
imp 2495 27023
spec 26999 5 27006
spec 27082 1 27083
mp 1609 27084 4045
mp 27013 27081 27085
mp 22243 27011 27086
mp 1610 4045 27087
intro 27088
imp 2351 1471
imp 27090 89
imp 27091 89
all 27092
imp 27093 89
imp 27094 6284
imp 27095 89
imp 27096 89
imp 6400 27097
imp 27098 89
imp 27099 89
imp 2337 27100
imp 27101 89
imp 27102 1233
imp 11495 1471
imp 27104 89
imp 27105 89
all 27106
imp 27107 89
imp 1481 11420
imp 11413 27109
imp 27110 89
imp 27108 27111
imp 27112 89
imp 27113 89
imp 1469 27114
imp 27115 89
imp 27116 89
imp 11481 27117
imp 27118 89
imp 27119 1415
all 27120
spec 1496 261 4045
spec 27121 5 27122
spec 27103 1 27123
imp 206 1233
= 1379 5
imp 27126 89
imp 2351 27127
imp 27128 89
imp 27129 89
all 27130
imp 27131 89
imp 207 2325
imp 2261 27133
imp 27134 89
imp 27132 27135
imp 27136 89
imp 27137 89
imp 27125 27138
imp 27139 89
imp 27140 89
imp 2337 27141
imp 27142 89
subst 27143 142 0 4045 4045
mp 6270 27124 27144
subst 1687 5 0 27145 4677
imp 1468 1350
imp 22126 89
imp 1541 27148
imp 27149 89
imp 27150 89
all 27151
imp 27152 89
imp 1481 1559
imp 1552 27154
imp 27155 89
imp 27153 27156
imp 27157 89
imp 27158 89
imp 27147 27159
imp 27160 89
imp 27161 89
imp 1508 27162
imp 27163 89
imp 1468 1509
imp 11288 1471
imp 27166 89
imp 27167 89
all 27168
imp 27169 89
imp 27170 6284
imp 27171 89
imp 27172 89
imp 27165 27173
imp 27174 89
imp 27175 89
imp 11273 27176
imp 27177 89
imp 27178 1509
spec 27121 127 27122
spec 27179 17 27180
imp 206 1509
= 7274 5
imp 27183 89
imp 11288 27184
imp 27185 89
imp 27186 89
all 27187
imp 27188 89
= 2320 142
imp 27190 89
all 27191
imp 27192 89
imp 27193 89
imp 207 27194
imp 2261 27195
imp 27196 89
imp 27189 27197
imp 27198 89
imp 27199 89
imp 27182 27200
imp 27201 89
imp 27202 89
imp 11273 27203
imp 27204 89
subst 27205 142 0 4045 4045
mp 27164 27181 27206
subst 5428 0 5 27146 27207
mp 1610 4045 27208
intro 27209
mp 1553 27089 27210
intro 27211
dne 27212
mp 1610 4045 27213
intro 27214
imp 2495 2337
imp 18771 11481
all 27217
imp 17192 11645
all 27219
all 27220
spec 1501 261 4045
spec 27221 142 27222
spec 27218 5 27223
spec 27216 1 27224
mp 1609 27225 4045
mp 1507 27226 4045
subst 1687 5 0 27227 4677
imp 25405 11273
spec 27218 127 27223
spec 27229 17 27230
mp 1570 27231 4045
mp 1507 27232 4045
subst 5428 0 5 27228 27233
mp 1610 4045 27234
intro 27235
mp 26882 27215 27236
intro 27237
dne 27238
intro 27239
intro 27240
gen 27241
gen 27242
gen 27243
gen 27244
gen 27245
gen 27246
mp 1618 26881 27247
intro 27248
mp 1414 4045 4045
intro 27250
mp 1435 4045 4045
intro 27252
intro 27253
mp 1437 4045 27254
intro 27255
dne 27256
mp 1435 27251 27257
intro 27258
mp 1423 4045 4045
intro 27260
intro 27261
mp 1437 4045 27262
intro 27263
dne 27264
mp 1423 27259 27265
intro 27266
mp 1438 4045 4045
intro 27268
intro 27269
mp 1440 4045 27270
intro 27271
dne 27272
mp 1438 27267 27273
intro 27274
mp 1440 4045 26062
intro 27276
dne 27277
mp 1417 27275 27278
intro 27279
mp 1441 4045 4045
intro 27281
intro 27282
mp 1443 4045 27283
intro 27284
dne 27285
mp 1441 27280 27286
intro 27287
mp 1416 4045 4045
intro 27289
intro 27290
mp 1443 4045 27291
intro 27292
dne 27293
mp 1416 27288 27294
intro 27295
mp 1444 27296 4045
intro 27297
intro 27298
gen 27299
gen 27300
gen 27301
gen 27302
mp 1502 27249 27303
intro 27304
mp 1468 4045 8104
intro 27306
mp 1484 4045 4045
intro 27308
intro 27309
mp 1486 4045 27310
intro 27311
dne 27312
mp 1484 27307 27313
intro 27314
mp 1476 4045 4045
intro 27316
intro 27317
mp 1486 4045 27318
intro 27319
dne 27320
mp 1476 27315 27321
intro 27322
mp 1487 4045 4045
intro 27324
intro 27325
mp 1489 4045 27326
intro 27327
dne 27328
mp 1487 27323 27329
intro 27330
mp 1469 4045 4045
intro 27332
intro 27333
mp 1489 4045 27334
intro 27335
dne 27336
mp 1469 27331 27337
intro 27338
mp 1490 4045 4045
intro 27340
intro 27341
mp 1492 4045 27342
intro 27343
dne 27344
mp 1490 27339 27345
intro 27346
mp 1467 4045 4045
intro 27348
intro 27349
mp 1492 4045 27350
intro 27351
dne 27352
mp 1467 27347 27353
intro 27354
mp 1493 27355 4045
intro 27356
gen 27357
gen 27358
gen 27359
mp 1497 27305 27360
intro 27361
spec 656 5 4045
imp 1378 1380
imp 1570 27364
imp 11288 2314
imp 27366 89
imp 27367 89
all 27368
imp 27369 89
imp 27370 2328
imp 27371 89
imp 27372 89
imp 18694 27373
imp 27374 89
imp 27375 89
imp 11273 27376
imp 27377 89
imp 1541 1587
imp 27378 27379
all 27380
imp 11401 20168
imp 27382 89
imp 27383 89
all 27384
imp 27385 89
imp 27386 20181
imp 27387 89
imp 27388 89
imp 2950 27389
imp 27390 89
imp 27391 89
imp 11369 27392
imp 27393 89
imp 2513 2478
imp 27394 27395
all 27396
all 27397
imp 11620 1381
imp 27399 89
imp 27400 89
all 27401
imp 27402 89
= 5222 17
imp 27404 89
all 27405
imp 27406 89
imp 27407 89
imp 1387 27408
imp 5042 27409
imp 27410 89
imp 27403 27411
imp 27412 89
imp 27413 89
imp 1351 27414
imp 27415 89
imp 27416 89
imp 11606 27417
imp 27418 89
imp 27419 13714
all 27420
all 27421
all 27422
spec 1409 142 4045
spec 27423 127 27424
spec 27398 17 27425
spec 27381 5 27426
spec 27365 1 27427
mp 1403 27428 4045
mp 1224 27429 4045
mp 1280 27363 27430
intro 27431
intro 27432
gen 27433
intro 27434
gen 27435
gen 27436
gen 27437
gen 27438
mp 1462 27362 27439
intro 27440
mp 1234 19003 4045
intro 27442
mp 1435 27443 27257
intro 27444
mp 1423 27445 27265
intro 27446
mp 1438 27447 27273
intro 27448
mp 1417 27449 27278
intro 27450
mp 1441 27451 27286
intro 27452
mp 1416 27453 27294
intro 27454
mp 1444 27455 4045
intro 27456
intro 27457
intro 27458
gen 27459
gen 27460
gen 27461
gen 27462
mp 1455 27441 27463
intro 27464
intro 27430
gen 27466
intro 27467
gen 27468
gen 27469
gen 27470
gen 27471
mp 1450 27465 27472
intro 27473
= 6153 142
imp 1354 1199
imp 27476 89
imp 27477 89
imp 393 27478
imp 27479 89
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
all 27484
imp 27485 89
imp 1530 6553
imp 27487 89
imp 27488 89
imp 393 27489
imp 27490 89
imp 27491 89
all 27492
imp 27493 89
imp 27494 89
all 27495
imp 27496 89
imp 1541 119
imp 27497 27498
imp 11277 3674
imp 27500 89
imp 27501 89
imp 393 27502
imp 27503 89
imp 27504 89
all 27505
imp 27506 89
imp 27507 89
all 27508
imp 27509 89
imp 11288 119
imp 27510 27511
all 27512
imp 11484 1082
imp 27514 89
imp 27515 89
imp 393 27516
imp 27517 89
imp 27518 89
all 27519
imp 27520 89
imp 27521 89
all 27522
imp 27523 89
imp 11495 119
imp 27524 27525
all 27526
all 27527
spec 1098 261 4045
spec 27528 127 27529
spec 27513 1 27530
spec 27499 5 27531
mp 1378 27532 4045
mp 27486 27533 4045
subst 1542 1 5 27534 4045
intro 27535
mp 1380 4045 4045
intro 27537
intro 27538
mp 1382 4045 27539
intro 27540
dne 27541
mp 1380 27536 27542
intro 27543
mp 1378 4045 4045
intro 27545
intro 27546
mp 1382 4045 27547
intro 27548
dne 27549
mp 1378 27544 27550
intro 27551
mp 1383 27552 4045
mp 27475 4045 27553
intro 27554
gen 27555
mp 1385 4045 27556
intro 27557
dne 27558
intro 27559
mp 1394 4045 4045
intro 27561
intro 27562
mp 1396 4045 27563
intro 27564
dne 27565
mp 1394 27560 27566
intro 27567
mp 1386 4045 4045
intro 27569
intro 27570
mp 1396 4045 27571
intro 27572
dne 27573
mp 1386 27568 27574
intro 27575
mp 1397 4045 4045
intro 27577
intro 27578
mp 1399 4045 27579
intro 27580
dne 27581
mp 1397 27576 27582
intro 27583
mp 1351 4045 4045
intro 27585
intro 27586
mp 1399 4045 27587
intro 27588
dne 27589
mp 1351 27584 27590
intro 27591
mp 1400 4045 4045
intro 27593
intro 27594
mp 1402 4045 27595
intro 27596
dne 27597
mp 1400 27592 27598
intro 27599
mp 1349 4045 4045
intro 27601
intro 27602
mp 1402 4045 27603
intro 27604
dne 27605
mp 1349 27600 27606
intro 27607
mp 1403 27608 4045
intro 27609
intro 27610
gen 27611
gen 27612
gen 27613
gen 27614
gen 27615
mp 1410 27474 27616
intro 27617
imp 1279 89
all 27619
imp 16504 89
all 27621
imp 27622 89
spec 922 142 4045
spec 27623 5 27624
imp 12858 89
all 27626
imp 770 2298
all 27628
all 27629
imp 27630 864
imp 27631 89
imp 27632 89
imp 393 27633
imp 27634 89
imp 27635 89
all 27636
imp 27637 89
imp 27638 89
all 27639
imp 27640 89
imp 27641 89
all 27642
imp 27643 89
spec 922 261 4045
spec 27644 142 27645
= 24117 261
imp 27647 89
all 27648
imp 27649 89
= 24117 2187
imp 27651 89
all 27652
imp 27653 89
* 24281 1
= 27655 163
imp 27656 89
all 27657
imp 27658 89
imp 27659 11419
imp 1234 27660
* 161 1
= 27662 1965
imp 27663 89
all 27664
imp 27665 89
imp 27666 927
imp 1387 27667
all 27668
spec 1243 5 4045
spec 27669 673 27670
spec 27661 17 27671
subst 22125 6153 142 4045 22130
subst 8359 6153 0 22128 27673
mp 1509 4045 27674
intro 27675
mp 2454 27672 27676
= 27655 5
imp 27678 89
all 27679
imp 27680 89
subst 27681 142 6153 27673 4045
mp 27654 27677 27682
mp 18705 4045 27683
intro 27684
= 24117 5
imp 27686 89
all 27687
imp 27688 89
= 27655 17
imp 27690 89
all 27691
imp 27692 89
imp 927 27681
imp 27693 27694
* 24461 1
= 27696 17
imp 27697 89
all 27698
imp 27699 89
= 27696 5
imp 27701 89
all 27702
imp 27703 89
imp 927 27704
imp 27700 27705
all 27706
spec 935 937 4045
spec 27707 1 27708
spec 27695 142 27709
imp 3978 1527
all 27711
all 27712
s 24461
+ 27714 1
= 27715 3961
imp 27716 89
all 27717
imp 27718 89
+ 3966 24461
= 17 27720
imp 27721 89
all 27722
imp 27723 89
imp 27724 89
imp 27719 27725
imp 27726 89
imp 27727 89
imp 27713 27728
imp 27729 89
imp 27730 89
imp 393 27731
imp 27732 89
imp 27733 89
all 27734
imp 27735 89
imp 27736 89
all 27737
imp 27738 89
imp 4473 2298
all 27740
all 27741
* 261 1249
s 27743
+ 27744 1
= 27745 4456
imp 27746 89
all 27747
imp 27748 89
+ 4461 27743
= 17 27750
imp 27751 89
all 27752
imp 27753 89
imp 27754 89
imp 27749 27755
imp 27756 89
imp 27757 89
imp 27742 27758
imp 27759 89
imp 27760 89
imp 393 27761
imp 27762 89
imp 27763 89
all 27764
imp 27765 89
imp 27766 89
all 27767
imp 27768 89
imp 12392 27681
imp 27769 27770
imp 10725 27771
= 4251 777
imp 27773 89
all 27774
imp 27775 89
imp 9613 11387
all 27777
all 27778
= 260 9622
imp 27780 89
all 27781
imp 27782 89
+ 9627 142
= 17 27784
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
imp 27783 27789
imp 27790 89
imp 27791 89
imp 27779 27792
imp 27793 89
imp 27794 89
imp 393 27795
imp 27796 89
imp 27797 89
all 27798
imp 27799 89
imp 27800 89
all 27801
imp 27802 89
imp 13729 927
imp 27803 27804
imp 27776 27805
all 27806
imp 9857 11557
all 27808
all 27809
* 10065 5
s 27811
= 260 27812
imp 27813 89
all 27814
imp 27815 89
* 1 27812
+ 27817 142
= 17 27818
imp 27819 89
all 27820
imp 27821 89
imp 27822 89
imp 27816 27823
imp 27824 89
imp 27825 89
imp 27810 27826
imp 27827 89
imp 27828 89
imp 393 27829
imp 27830 89
imp 27831 89
all 27832
imp 27833 89
imp 27834 89
all 27835
imp 27836 89
imp 11660 927
imp 27837 27838
imp 4865 27839
all 27840
all 27841
imp 11739 1199
imp 27843 89
imp 27844 89
imp 393 27845
imp 27846 89
imp 27847 89
all 27848
imp 27849 89
imp 27850 89
all 27851
imp 27852 89
imp 11792 927
imp 27853 27854
imp 147 27855
all 27856
all 27857
all 27858
spec 1231 673 4045
spec 27859 282 27860
spec 27842 261 27861
spec 27807 937 27862
spec 27772 1 27863
imp 10656 89
spec 26957 127 26958
mp 27865 27866 4045
mp 10651 27864 27867
imp 10667 1199
imp 27869 89
imp 27870 89
imp 393 27871
imp 27872 89
imp 27873 89
all 27874
imp 27875 89
imp 27876 89
all 27877
imp 27878 89
= 25868 4456
imp 27880 89
all 27881
imp 27882 89
+ 4461 25866
= 17 27884
imp 27885 89
all 27886
imp 27887 89
imp 27888 89
imp 27883 27889
imp 27890 89
imp 27891 89
imp 27742 27892
imp 27893 89
imp 27894 89
imp 393 27895
imp 27896 89
imp 27897 89
all 27898
imp 27899 89
imp 27900 89
all 27901
imp 27902 89
imp 2312 27903
spec 25939 127 25940
spec 27904 5 27905
mp 27879 27906 4045
mp 27739 27868 27907
mp 12858 27908 4045
mp 27689 27710 27909
spec 13702 1 4045
mp 12858 27911 4045
mp 548 27910 27912
mp 27650 27685 27913
intro 27914
imp 2312 1542
spec 27916 5 4045
mp 27879 27917 4045
mp 27475 27915 27918
mp 89 4045 27919
intro 27920
gen 27921
mp 27627 27646 27922
intro 27923
dne 27924
mp 89 4045 27925
intro 27926
gen 27927
mp 27620 27625 27928
intro 27929
dne 27930
intro 27931
dne 27932
intro 27933
mp 1330 4045 27934
imp 10678 89
all 27936
spec 27644 17 27645
imp 927 1432
imp 6517 27939
all 27940
spec 935 5 4045
spec 27941 1 27942
spec 933 142 27943
imp 12847 3674
imp 27945 89
imp 27946 89
imp 393 27947
imp 27948 89
imp 27949 89
all 27950
imp 27951 89
imp 27952 89
all 27953
imp 27954 89
imp 12381 3639
imp 27956 89
imp 27957 89
imp 393 27958
imp 27959 89
imp 27960 89
all 27961
imp 27962 89
imp 27963 89
all 27964
imp 27965 89
imp 2312 931
imp 27966 27967
imp 10730 27968
= 5528 673
imp 27970 89
all 27971
imp 27972 89
imp 13718 4578
imp 27974 89
imp 27975 89
imp 393 27976
imp 27977 89
imp 27978 89
all 27979
imp 27980 89
imp 27981 89
all 27982
imp 27983 89
imp 11456 927
imp 27984 27985
imp 27973 27986
all 27987
imp 4534 11557
all 27989
all 27990
imp 27991 4701
imp 27992 89
imp 27993 89
imp 393 27994
imp 27995 89
imp 27996 89
all 27997
imp 27998 89
imp 27999 89
all 28000
imp 28001 89
imp 28002 27838
imp 18394 28003
all 28004
all 28005
spec 27859 261 27860
spec 28006 127 28007
spec 27988 5 28008
spec 27969 1 28009
mp 10656 28010 4045
mp 27955 28011 4045
mp 10678 28012 4045
mp 927 27944 28013
spec 546 17 4045
spec 27916 1 4045
mp 10678 28016 4045
mp 1380 28015 28017
intro 28018
mp 548 28014 28019
mp 23595 4045 28020
intro 28021
gen 28022
mp 27937 27938 28023
intro 28024
dne 28025
intro 28026
gen 28027
intro 28028
mp 1331 27935 28029
intro 28030
intro 28031
intro 28032
intro 28033
intro 28034
gen 28035
gen 28036
gen 28037
gen 28038
gen 28039
mp 1343 27618 28040
intro 28041
spec 452 1 4045
= 142 208
imp 28044 89
all 28045
spec 213 127 4045
mp 1387 28047 4045
= 163 17
* 163 208
= 28050 235
* 161 208
* 127 208
= 28052 28053
= 161 127
imp 28054 28055
* 1138 208
= 28057 236
= 1138 5
imp 28058 28059
all 28060
spec 244 163 4045
spec 28061 17 28062
spec 28056 1 28063
= 27662 450
* 161 261
= 28066 1
* 2376 17
= 28068 1
spec 7303 17 7304
subst 28069 161 2182 28070 4045
= 1 28068
* 21959 17
= 28073 1
* 142 2177
= 28075 1
* 7299 142
spec 21271 142 21272
= 28066 6183
refl 22181
law 28080
subst 28079 163 7299 26240 28081
= 1 28066
* 142 70
= 27662 28084
spec 21258 5 21259
spec 28085 142 28086
subst 28083 22181 22172 28087 28081
subst 28076 22181 28077 28082 28088
subst 28076 28077 21202 28078 28089
* 142 14615
= 28091 1428
spec 7303 5 7304
refl 22195
law 28094
subst 28092 1965 19520 28093 28095
* 21959 1
* 142 1283
= 28097 28098
spec 21258 142 21259
spec 28099 5 28100
subst 28074 22195 22172 28096 28101
subst 28074 22172 21202 28090 28102
= 28068 1379
spec 7303 127 7304
refl 22155
law 28106
subst 28104 2059 13432 28105 28107
subst 28069 22169 21202 28103 28108
subst 28072 22155 21202 28109 28107
subst 28067 28077 21202 28078 28082
subst 28067 21202 22155 28110 28111
subst 28067 22155 2182 28071 28112
subst 28065 142 208 4045 28113
mp 28051 28064 28114
mp 28049 4045 28115
intro 28116
gen 28117
mp 28046 28048 28118
intro 28119
dne 28120
mp 924 28043 28121
intro 28122
mp 454 4045 28123
intro 28124
gen 28125
mp 1238 4045 28126
intro 28127
dne 28128
intro 28129
intro 28130
gen 28131
gen 28132
gen 28133
mp 1244 28042 28134
intro 28135
spec 27644 1 27645
imp 1530 6721
imp 28138 89
imp 28139 89
imp 393 28140
imp 28141 89
imp 28142 89
all 28143
imp 28144 89
imp 28145 89
all 28146
imp 28147 89
= 21060 1298
imp 28149 89
all 28150
imp 28151 89
+ 1303 21058
= 17 28153
imp 28154 89
all 28155
imp 28156 89
imp 28157 89
imp 28152 28158
imp 28159 89
imp 28160 89
imp 1530 28161
imp 28162 89
imp 28163 89
imp 393 28164
imp 28165 89
imp 28166 89
all 28167
imp 28168 89
imp 28169 89
all 28170
imp 28171 89
s 25990
+ 28173 1
= 28174 3660
imp 28175 89
all 28176
imp 28177 89
+ 3665 25990
= 17 28179
imp 28180 89
all 28181
imp 28182 89
imp 28183 89
imp 28178 28184
imp 28185 89
imp 28186 89
imp 11277 28187
imp 28188 89
imp 28189 89
imp 393 28190
imp 28191 89
imp 28192 89
all 28193
imp 28194 89
imp 28195 89
all 28196
imp 28197 89
imp 11288 7560
imp 28198 28199
imp 17421 3885
imp 28201 89
imp 28202 89
imp 393 28203
imp 28204 89
imp 28205 89
all 28206
imp 28207 89
imp 28208 89
all 28209
imp 28210 89
imp 17432 119
imp 28211 28212
all 28213
imp 11649 1082
imp 28215 89
imp 28216 89
imp 393 28217
imp 28218 89
imp 28219 89
all 28220
imp 28221 89
imp 28222 89
all 28223
imp 28224 89
imp 11660 119
imp 28225 28226
all 28227
all 28228
spec 1098 673 4045
spec 28229 142 28230
spec 28214 450 28231
spec 28200 17 28232
imp 672 2298
all 28234
all 28235
= 28174 6783
imp 28237 89
all 28238
imp 28239 89
+ 6788 25990
= 17 28241
imp 28242 89
all 28243
imp 28244 89
imp 28245 89
imp 28240 28246
imp 28247 89
imp 28248 89
imp 28236 28249
imp 28250 89
imp 28251 89
imp 393 28252
imp 28253 89
imp 28254 89
all 28255
imp 28256 89
imp 28257 89
all 28258
imp 28259 89
+ 1511 680
= 184 28261
imp 28262 89
all 28263
imp 28264 89
imp 28265 2298
all 28266
all 28267
s 23927
+ 28269 1
s 6596
* 28271 5
s 28272
= 28270 28273
imp 28274 89
all 28275
imp 28276 89
* 1 28273
+ 28278 23927
= 17 28279
imp 28280 89
all 28281
imp 28282 89
imp 28283 89
imp 28277 28284
imp 28285 89
imp 28286 89
imp 28268 28287
imp 28288 89
imp 28289 89
imp 393 28290
imp 28291 89
imp 28292 89
all 28293
imp 28294 89
imp 28295 89
all 28296
imp 28297 89
imp 2513 28298
imp 6737 11387
all 28300
all 28301
s 23015
+ 28303 1
= 28304 6744
imp 28305 89
all 28306
imp 28307 89
+ 6749 23015
= 17 28309
imp 28310 89
all 28311
imp 28312 89
imp 28313 89
imp 28308 28314
imp 28315 89
imp 28316 89
imp 28302 28317
imp 28318 89
imp 28319 89
imp 393 28320
imp 28321 89
imp 28322 89
all 28323
imp 28324 89
imp 28325 89
all 28326
imp 28327 89
imp 25907 28328
all 28329
= 4251 3660
imp 28331 89
all 28332
imp 28333 89
+ 3665 673
= 17 28335
imp 28336 89
all 28337
imp 28338 89
imp 28339 89
imp 28334 28340
imp 28341 89
imp 28342 89
imp 12847 28343
imp 28344 89
imp 28345 89
imp 393 28346
imp 28347 89
imp 28348 89
all 28349
imp 28350 89
imp 28351 89
all 28352
imp 28353 89
imp 770 11557
all 28355
all 28356
imp 28357 864
imp 28358 89
imp 28359 89
imp 393 28360
imp 28361 89
imp 28362 89
all 28363
imp 28364 89
imp 28365 89
all 28366
imp 28367 89
imp 21102 11557
all 28369
all 28370
imp 28371 21123
imp 28372 89
imp 28373 89
imp 393 28374
imp 28375 89
imp 28376 89
all 28377
imp 28378 89
imp 28379 89
all 28380
imp 28381 89
imp 28368 28382
all 28383
all 28384
imp 12392 28385
imp 1134 5076
all 28387
all 28388
imp 28389 1158
imp 28390 89
imp 28391 89
imp 393 28392
imp 28393 89
imp 28394 89
all 28395
imp 28396 89
imp 28397 89
all 28398
imp 28399 89
imp 21054 28400
all 28401
all 28402
imp 25907 28403
all 28404
spec 1175 673 4045
spec 28405 261 28406
spec 28386 127 28407
mp 28354 28408 4045
spec 28330 5 28409
spec 28299 1 28410
mp 16504 28411 4045
subst 28260 636 142 4045 28412
mp 28172 28233 28413
mp 28148 28414 4045
= 450 450
= 1428 1965
imp 28417 89
spec 28418 1 4045
mp 28416 28419 7566
intro 28420
subst 1287 450 17 28415 28421
mp 1991 4045 28422
intro 28423
gen 28424
mp 27622 28137 28425
intro 28426
dne 28427
mp 454 4045 28428
intro 28429
gen 28430
mp 146 4045 28431
intro 28432
dne 28433
intro 28434
intro 28435
intro 28436
gen 28437
gen 28438
gen 28439
gen 28440
gen 28441
mp 1232 28136 28442
intro 28443
imp 6834 1115
all 28445
all 28446
= 1140 6841
imp 28448 89
all 28449
imp 28450 89
+ 6846 1138
= 17 28452
imp 28453 89
all 28454
imp 28455 89
imp 28456 89
imp 28451 28457
imp 28458 89
imp 28459 89
imp 28447 28460
imp 28461 89
imp 28462 89
imp 393 28463
imp 28464 89
imp 28465 89
all 28466
imp 28467 89
imp 28468 89
all 28469
imp 28470 89
imp 19506 28471
all 28472
imp 1171 28473
all 28474
imp 6875 1027
all 28476
all 28477
= 20985 6882
imp 28479 89
all 28480
imp 28481 89
+ 6887 2059
= 17 28483
imp 28484 89
all 28485
imp 28486 89
imp 28487 89
imp 28482 28488
imp 28489 89
imp 28490 89
imp 28478 28491
imp 28492 89
imp 28493 89
imp 393 28494
imp 28495 89
imp 28496 89
all 28497
imp 28498 89
imp 28499 89
all 28500
imp 28501 89
imp 25618 28502
all 28503
ind 1171
+ 777 0
= 184 28506
imp 28507 89
all 28508
imp 28509 89
imp 28510 1115
all 28511
all 28512
+ 673 0
s 28514
* 28515 5
s 28516
= 752 28517
imp 28518 89
all 28519
imp 28520 89
* 1 28517
+ 28522 127
= 17 28523
imp 28524 89
all 28525
imp 28526 89
imp 28527 89
imp 28521 28528
imp 28529 89
imp 28530 89
imp 28513 28531
imp 28532 89
imp 28533 89
imp 393 28534
imp 28535 89
imp 28536 89
all 28537
imp 28538 89
imp 28539 89
all 28540
imp 28541 89
imp 25586 980
spec 982 127 4045
spec 28543 1 28544
mp 25618 28545 4045
subst 2585 1 51 28546 8558
subst 14527 51 1 28547 14528
subst 14504 59 5 28548 14506
imp 672 1115
all 28550
all 28551
imp 28552 6797
imp 28553 89
imp 28554 89
imp 393 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
imp 28560 89
all 28561
imp 28562 89
= 1 22711
refl 6971
law 28565
subst 28564 6971 17 6973 28566
subst 28563 17 6971 28567 4045
subst 28542 5 59 28549 28568
intro 28569
gen 28570
mp 28504 28505 28571
imp 7643 1265
all 28573
all 28574
imp 28575 7663
imp 28576 89
imp 28577 89
imp 393 28578
imp 28579 89
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
all 28584
imp 28585 89
= 5 6160
imp 28587 89
imp 10678 28588
imp 28589 89
imp 28590 89
all 28591
imp 28592 89
imp 28586 28593
imp 880 1527
all 28595
all 28596
imp 28597 996
imp 28598 89
imp 28599 89
imp 393 28600
imp 28601 89
imp 28602 89
all 28603
imp 28604 89
imp 28605 89
all 28606
imp 28607 89
= 5 23955
imp 28609 89
imp 2513 28610
imp 28611 89
imp 28612 89
all 28613
imp 28614 89
imp 28608 28615
all 28616
spec 1068 142 4045
spec 28617 5 28618
spec 28594 1 28619
mp 19506 28620 4045
+ 810 1296
= 184 28622
imp 28623 89
all 28624
imp 28625 89
imp 28626 1265
all 28627
all 28628
+ 680 262
s 28630
* 28631 5
s 28632
= 26185 28633
imp 28634 89
all 28635
imp 28636 89
* 1 28633
+ 28638 26183
= 17 28639
imp 28640 89
all 28641
imp 28642 89
imp 28643 89
imp 28637 28644
imp 28645 89
imp 28646 89
imp 28629 28647
imp 28648 89
imp 28649 89
imp 393 28650
imp 28651 89
imp 28652 89
all 28653
imp 28654 89
imp 28655 89
all 28656
imp 28657 89
+ 1249 3658
= 184 28659
imp 28660 89
all 28661
imp 28662 89
imp 28663 1527
all 28664
all 28665
s 6830
* 28667 5
s 28668
= 752 28669
imp 28670 89
all 28671
imp 28672 89
* 1 28669
+ 28674 127
= 17 28675
imp 28676 89
all 28677
imp 28678 89
imp 28679 89
imp 28673 28680
imp 28681 89
imp 28682 89
imp 28666 28683
imp 28684 89
imp 28685 89
imp 393 28686
imp 28687 89
imp 28688 89
all 28689
imp 28690 89
imp 28691 89
all 28692
imp 28693 89
* 450 261
* 1965 673
= 28696 1
* 127 6183
* 142 937
= 28699 1428
subst 1687 5 6183 4045 4677
refl 28698
law 28702
subst 28700 6183 5 28701 28703
* 1 884
= 1 28699
= 28699 1
* 1058 261
spec 21242 261 21243
= 28696 6160
refl 28695
law 28711
subst 28710 450 1058 21248 28712
= 1 28696
spec 21255 261 21260
subst 28714 28695 28698 28715 28712
subst 28707 28695 28708 28713 28716
subst 28707 28708 28705 28709 28717
subst 28706 28698 28705 28718 28703
subst 28697 28708 28705 28709 28713
subst 28697 28705 28698 28719 28720
subst 28697 28698 163 28704 28721
imp 672 1527
all 28723
all 28724
* 25990 810
s 28726
+ 28727 1
= 28728 6783
imp 28729 89
all 28730
imp 28731 89
+ 6788 28726
= 17 28733
imp 28734 89
all 28735
imp 28736 89
imp 28737 89
imp 28732 28738
imp 28739 89
imp 28740 89
imp 28725 28741
imp 28742 89
imp 28743 89
imp 393 28744
imp 28745 89
imp 28746 89
all 28747
imp 28748 89
imp 28749 89
all 28750
imp 28751 89
+ 261 282
= 1 28753
= 28753 1
+ 261 7156
= 28756 1
+ 51 3614
= 28758 246
refl 7222
law 28760
subst 28759 148 7153 7405 28761
+ 261 246
+ 51 1344
= 28763 28764
spec 24301 51 24302
spec 28765 17 28766
subst 28757 7222 7280 28762 28767
= 28753 1344
= 282 1
spec 24344 51 24345
= 1 7168
= 7168 1
= 26404 208
refl 7249
law 28775
subst 28774 6971 17 6973 28776
addS 17 0
law 28778
subst 28773 7249 183 28777 28779
refl 7244
law 28781
subst 28772 7244 183 28780 28782
subst 28770 7244 7218 28771 28783
refl 7146
law 28785
subst 28769 183 7218 28784 28786
subst 28755 7219 7280 28768 28787
subst 28754 7146 7280 28788 28786
subst 7352 7280 7146 28789 7410
imp 6984 1265
all 28791
all 28792
= 21060 6991
imp 28794 89
all 28795
imp 28796 89
+ 6996 21058
= 17 28798
imp 28799 89
all 28800
imp 28801 89
imp 28802 89
imp 28797 28803
imp 28804 89
imp 28805 89
imp 28793 28806
imp 28807 89
imp 28808 89
imp 393 28809
imp 28810 89
imp 28811 89
all 28812
imp 28813 89
imp 28814 89
all 28815
imp 28816 89
imp 7101 1527
all 28818
all 28819
imp 28820 7120
imp 28821 89
imp 28822 89
imp 393 28823
imp 28824 89
imp 28825 89
all 28826
imp 28827 89
imp 28828 89
all 28829
imp 28830 89
s 7097
= 184 28832
imp 28833 89
all 28834
imp 28835 89
imp 28836 1527
all 28837
all 28838
s 7025
* 28840 5
s 28841
= 25835 28842
imp 28843 89
all 28844
imp 28845 89
* 1 28842
+ 28847 24423
= 17 28848
imp 28849 89
all 28850
imp 28851 89
imp 28852 89
imp 28846 28853
imp 28854 89
imp 28855 89
imp 28839 28856
imp 28857 89
imp 28858 89
imp 393 28859
imp 28860 89
imp 28861 89
all 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
imp 28831 28867
imp 880 2298
all 28869
all 28870
= 25868 889
imp 28872 89
all 28873
imp 28874 89
+ 894 25866
= 17 28876
imp 28877 89
all 28878
imp 28879 89
imp 28880 89
imp 28875 28881
imp 28882 89
imp 28883 89
imp 28871 28884
imp 28885 89
imp 28886 89
imp 393 28887
imp 28888 89
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
all 28893
imp 28894 89
imp 27641 28895
all 28896
spec 917 261 4045
spec 28897 148 28898
spec 28868 450 28899
= 28270 7106
imp 28901 89
all 28902
imp 28903 89
+ 7111 23927
= 17 28905
imp 28906 89
all 28907
imp 28908 89
imp 28909 89
imp 28904 28910
imp 28911 89
imp 28912 89
imp 28820 28913
imp 28914 89
imp 28915 89
imp 393 28916
imp 28917 89
imp 28918 89
all 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 10678 28924
spec 28925 1 4045
mp 1279 28926 4045
mp 28817 28900 28927
subst 28752 7017 7146 28790 28928
subst 28694 28695 163 28722 28929
intro 28930
mp 19507 4045 4045
intro 28932
intro 28933
mp 19509 4045 28934
intro 28935
dne 28936
mp 19507 28931 28937
intro 28938
mp 1279 4045 4045
intro 28940
intro 28941
mp 19509 4045 28942
intro 28943
dne 28944
mp 1279 28939 28945
intro 28946
mp 19510 28947 4045
mp 28658 4045 28948
intro 28949
gen 28950
mp 19512 28621 28951
intro 28952
dne 28953
intro 28954
gen 28955
intro 28956
gen 28957
mp 28475 28572 28958
intro 28959
gen 28960
gen 28961
gen 28962
mp 1176 28444 28963
intro 28964
imp 19473 8510
imp 28966 89
imp 28967 89
imp 393 28968
imp 28969 89
imp 28970 89
all 28971
imp 28972 89
imp 28973 89
all 28974
imp 28975 89
imp 19484 119
imp 28976 28977
all 28978
all 28979
imp 1097 28980
all 28981
imp 19449 8540
imp 28983 89
imp 28984 89
imp 393 28985
imp 28986 89
imp 28987 89
all 28988
imp 28989 89
imp 28990 89
all 28991
imp 28992 89
imp 19460 119
imp 28993 28994
all 28995
all 28996
ind 1097
mp 19460 26476 4045
subst 2585 1 51 28999 8558
spec 26474 5 26475
mp 28993 29001 4045
subst 2074 51 1 29000 29002
intro 29003
intro 29004
gen 29005
gen 29006
mp 28997 28998 29007
= 17 7274
imp 29009 89
imp 1727 29010
imp 29011 89
imp 29012 89
all 29013
imp 3978 1115
all 29015
all 29016
imp 29017 8577
imp 29018 89
imp 29019 89
imp 393 29020
imp 29021 89
imp 29022 89
all 29023
imp 29024 89
imp 29025 89
all 29026
imp 29027 89
imp 1323 19508
imp 29029 89
imp 29030 89
all 29031
imp 29032 89
imp 29028 29033
imp 880 1265
all 29035
all 29036
imp 29037 996
imp 29038 89
imp 29039 89
imp 393 29040
imp 29041 89
imp 29042 89
all 29043
imp 29044 89
imp 29045 89
all 29046
imp 29047 89
imp 1586 28588
imp 29049 89
imp 29050 89
all 29051
imp 29052 89
imp 29048 29053
all 29054
spec 1068 127 4045
spec 29055 17 29056
spec 29034 5 29057
mp 28976 29058 4045
= 17 6183
imp 29060 89
imp 1323 29061
imp 29062 89
imp 29063 89
all 29064
imp 29017 8618
imp 29066 89
imp 29067 89
imp 393 29068
imp 29069 89
imp 29070 89
all 29071
imp 29072 89
imp 29073 89
all 29074
imp 29075 89
imp 4473 1265
all 29077
all 29078
imp 29079 8633
imp 29080 89
imp 29081 89
imp 393 29082
imp 29083 89
imp 29084 89
all 29085
imp 29086 89
imp 29087 89
all 29088
imp 29089 89
imp 12858 28588
imp 29091 89
imp 29092 89
all 29093
imp 29094 89
imp 29090 29095
spec 28617 127 28618
spec 29096 5 29097
mp 29076 29098 4045
= 23938 1
mp 29060 4045 4045
intro 29101
intro 29102
mp 29062 4045 29103
intro 29104
dne 29105
subst 1708 17 6183 29106 7562
= 23938 6160
imp 12847 8679
imp 29109 89
imp 29110 89
imp 393 29111
imp 29112 89
imp 29113 89
all 29114
imp 29115 89
imp 29116 89
all 29117
imp 29118 89
imp 12858 2074
imp 29119 29120
imp 12381 3885
imp 29122 89
imp 29123 89
imp 393 29124
imp 29125 89
imp 29126 89
all 29127
imp 29128 89
imp 29129 89
all 29130
imp 29131 89
imp 12392 119
imp 29132 29133
all 29134
spec 29135 5 4045
spec 29121 1 29136
= 127 398
imp 29138 89
imp 18953 29139
mp 18953 4045 4045
intro 29141
intro 29142
mp 29140 4045 29143
intro 29144
dne 29145
mp 18953 29137 29146
mp 1323 4045 4045
intro 29148
intro 29149
mp 29062 4045 29150
intro 29151
dne 29152
mp 1323 29147 29153
refl 398
law 29155
subst 29108 5 1 29154 29156
subst 29100 6183 17 29107 29157
mp 29138 4045 4045
intro 29159
intro 29160
mp 29140 4045 29161
intro 29162
dne 29163
subst 5428 398 17 29158 29164
mp 8657 4045 29165
intro 29166
gen 29167
mp 29065 29099 29168
intro 29169
dne 29170
mp 37 4045 29171
intro 29172
gen 29173
mp 29014 29059 29174
intro 29175
dne 29176
intro 29177
intro 29178
gen 29179
gen 29180
intro 29181
gen 29182
mp 28982 29008 29183
gen 29184
mp 1099 28965 29185
intro 29186
imp 29014 89
= 127 6183
imp 29189 89
imp 1323 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
= 142 6160
imp 29196 89
imp 12858 29197
imp 29198 89
imp 29199 89
all 29200
imp 29201 89
spec 29200 1 4045
= 673 1107
imp 29204 89
all 29205
imp 29206 89
imp 29207 89
imp 1106 29208
imp 29209 89
imp 8861 29210
imp 1180 29211
all 29212
all 29213
imp 29214 8885
imp 29215 89
imp 29216 89
imp 8854 29217
imp 29218 89
imp 29219 89
all 29220
imp 29221 89
spec 1321 17 4045
= 1014 8911
imp 29224 89
all 29225
imp 29226 89
+ 8916 1012
= 261 29228
imp 29229 89
all 29230
imp 29231 89
imp 29232 89
imp 29227 29233
imp 29234 89
imp 834 29235
imp 1011 29236
all 29237
all 29238
imp 29239 8824
imp 29240 89
imp 29241 89
imp 8909 29242
imp 29243 89
spec 29220 5 4045
= 1102 8955
imp 29246 89
all 29247
imp 29248 89
+ 8960 1100
= 673 29250
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
imp 29249 29255
imp 29256 89
imp 8952 29257
imp 8939 29258
= 1252 8972
imp 29260 89
all 29261
imp 29262 89
+ 8977 1250
= 680 29264
imp 29265 89
all 29266
imp 29267 89
imp 29268 89
imp 29263 29269
imp 29270 89
imp 689 29271
imp 4473 29272
all 29273
spec 29274 5 4045
spec 29259 1 29275
mp 7643 29276 9021
mp 834 29277 4045
intro 29278
intro 29279
gen 29280
gen 29281
mp 29239 4045 29282
mp 8823 29283 4045
intro 29284
mp 29241 8935 29285
intro 29286
mp 29244 29245 29287
intro 29288
mp 29222 29223 29289
intro 29290
mp 1323 4045 29291
= 939 9040
imp 29293 89
all 29294
imp 29295 89
+ 9045 937
= 127 29297
imp 29298 89
all 29299
imp 29300 89
imp 29301 89
imp 29296 29302
imp 29303 89
spec 9094 6183 9163
mp 9065 29305 4045
= 847 9067
imp 29307 89
all 29308
imp 29309 89
+ 9072 845
= 142 29311
imp 29312 89
all 29313
imp 29314 89
imp 29315 89
imp 29310 29316
imp 29317 89
imp 9188 29318
imp 9173 29319
imp 7643 29236
all 29321
spec 29322 142 4045
spec 29320 1 29323
mp 9169 29324 9208
mp 8823 29325 4045
mp 29304 29306 29326
mp 29189 29292 29327
intro 29328
mp 29192 29203 29329
intro 29330
mp 29202 4045 29331
intro 29332
gen 29333
mp 8825 8839 29334
intro 29335
dne 29336
intro 29337
mp 997 4045 9225
intro 29339
dne 29340
mp 995 29338 29341
intro 29342
mp 883 4045 4045
intro 29344
intro 29345
mp 997 4045 29346
intro 29347
dne 29348
mp 883 29343 29349
intro 29350
mp 998 4045 4045
intro 29352
intro 29353
mp 1000 4045 29354
intro 29355
dne 29356
mp 998 29351 29357
intro 29358
mp 1000 4045 9249
intro 29360
dne 29361
mp 393 29359 29362
intro 29363
mp 1001 29364 4045
mp 29195 4045 29365
intro 29366
gen 29367
mp 1003 4045 29368
intro 29369
dne 29370
mp 29188 4045 29371
intro 29372
gen 29373
mp 1006 4045 29374
intro 29375
dne 29376
intro 29377
gen 29378
gen 29379
gen 29380
mp 1069 29187 29381
intro 29382
mp 969 4045 9359
intro 29384
dne 29385
mp 967 9356 29386
intro 29387
mp 955 4045 4045
intro 29389
intro 29390
mp 969 4045 29391
intro 29392
dne 29393
mp 955 29388 29394
intro 29395
mp 970 4045 4045
intro 29397
intro 29398
mp 972 4045 29399
intro 29400
dne 29401
mp 970 29396 29402
intro 29403
mp 972 4045 9249
intro 29405
dne 29406
mp 393 29404 29407
intro 29408
mp 973 29409 4045
mp 9273 4045 29410
intro 29411
gen 29412
mp 975 4045 29413
intro 29414
dne 29415
mp 3093 4045 29416
intro 29417
gen 29418
mp 978 4045 29419
intro 29420
dne 29421
intro 29422
gen 29423
gen 29424
mp 983 29383 29425
intro 29426
= 21254 17
spec 24784 59 4045
* 261 69
= 29430 1
* 14615 5
= 29432 1
= 29432 64
refl 21253
law 29435
subst 29434 1965 127 4045 29436
subst 29433 450 17 4045 29437
= 1 29432
* 261 70
= 22024 29440
all 6201
spec 86 142 4045
spec 29442 5 29443
spec 29441 1 29444
subst 29439 21253 21254 29445 29436
subst 29431 21253 17 29438 29446
mp 29428 29429 29447
intro 29448
mp 24786 4045 29449
intro 29450
gen 29451
mp 453 4045 29452
intro 29453
dne 29454
mp 6517 4045 29455
intro 29456
gen 29457
mp 453 4045 29458
intro 29459
dne 29460
intro 29461
intro 29462
gen 29463
gen 29464
gen 29465
mp 936 29427 29466
intro 29467
imp 1007 89
all 29469
imp 29470 89
imp 921 29471
all 29472
imp 979 89
all 29474
imp 29475 89
ind 921
spec 29474 51 4045
mp 432 29478 13463
intro 29479
mp 29476 29477 29480
imp 19484 89
all 29482
imp 29483 89
spec 29482 1379 4045
s 21872
+ 29486 1
= 29487 7649
imp 29488 89
all 29489
imp 29490 89
+ 7654 21872
= 17 29492
imp 29493 89
all 29494
imp 29495 89
imp 29496 89
imp 29491 29497
imp 29498 89
imp 29499 89
imp 19473 29500
imp 29501 89
imp 29502 89
imp 393 29503
imp 29504 89
imp 29505 89
all 29506
imp 29507 89
imp 29508 89
all 29509
imp 29510 89
imp 1057 29511
s 24000
+ 29513 1
= 29514 889
imp 29515 89
all 29516
imp 29517 89
+ 894 24000
= 17 29519
imp 29520 89
all 29521
imp 29522 89
imp 29523 89
imp 29518 29524
imp 29525 89
imp 29526 89
imp 19495 29527
imp 29528 89
imp 29529 89
imp 393 29530
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
imp 29535 89
all 29536
imp 29537 89
imp 1129 29538
all 29539
spec 917 17 4045
spec 29540 5 29541
spec 29512 1 29542
mp 875 29543 4045
mp 914 29485 29544
intro 29545
mp 29484 4045 29546
intro 29547
gen 29548
mp 920 4045 29549
intro 29550
dne 29551
intro 29552
gen 29553
mp 29473 29481 29554
gen 29555
mp 923 29468 29556
intro 29557
s 21886
+ 29559 1
= 29560 7649
imp 29561 89
all 29562
imp 29563 89
+ 7654 21886
= 17 29565
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
imp 29564 29570
imp 29571 89
imp 29572 89
imp 19473 29573
imp 29574 89
imp 29575 89
imp 393 29576
imp 29577 89
imp 29578 89
all 29579
imp 29580 89
imp 29581 89
all 29582
imp 29583 89
s 21982
+ 29585 1
= 29586 3961
imp 29587 89
all 29588
imp 29589 89
+ 3966 21982
= 17 29591
imp 29592 89
all 29593
imp 29594 89
imp 29595 89
imp 29590 29596
imp 29597 89
imp 29598 89
imp 29017 29599
imp 29600 89
imp 29601 89
imp 393 29602
imp 29603 89
imp 29604 89
all 29605
imp 29606 89
imp 29607 89
all 29608
imp 29609 89
imp 29598 9535
imp 29611 89
imp 29612 89
all 29613
imp 29614 89
imp 29615 89
all 29616
spec 9555 2182 9581
* 673 777
s 29619
+ 29620 1
= 29621 4456
imp 29622 89
all 29623
imp 29624 89
+ 4461 29619
= 17 29626
imp 29627 89
all 29628
imp 29629 89
imp 29630 89
imp 29625 29631
imp 29632 89
imp 29633 89
imp 29079 29634
imp 29635 89
imp 29636 89
imp 393 29637
imp 29638 89
imp 29639 89
all 29640
imp 29641 89
imp 29642 89
all 29643
imp 29644 89
imp 9613 1527
all 29646
all 29647
* 680 810
s 29649
+ 29650 1
= 29651 9622
imp 29652 89
all 29653
imp 29654 89
+ 9627 29649
= 17 29656
imp 29657 89
all 29658
imp 29659 89
imp 29660 89
imp 29655 29661
imp 29662 89
imp 29663 89
imp 29648 29664
imp 29665 89
imp 29666 89
imp 393 29667
imp 29668 89
imp 29669 89
all 29670
imp 29671 89
imp 29672 89
all 29673
imp 29674 89
= 261 1257
imp 29676 89
all 29677
imp 29678 89
imp 29679 89
imp 1256 29680
imp 29681 89
imp 8832 29682
imp 4473 29683
all 29684
all 29685
= 127 29626
imp 29687 89
all 29688
imp 29689 89
imp 29690 89
imp 29625 29691
imp 29692 89
imp 29693 89
imp 29686 29694
imp 29695 89
imp 29696 89
imp 9654 29697
imp 29698 89
imp 29699 89
all 29700
imp 29701 89
spec 29673 5 4045
spec 29700 1 4045
= 1102 9730
imp 29705 89
all 29706
imp 29707 89
+ 9735 1100
= 673 29709
imp 29710 89
all 29711
imp 29712 89
imp 29713 89
imp 29708 29714
imp 29715 89
spec 9784 24317 9788
mp 9748 29717 9797
= 1252 9754
imp 29719 89
all 29720
imp 29721 89
+ 9759 1250
= 680 29723
imp 29724 89
all 29725
imp 29726 89
imp 29727 89
imp 29722 29728
imp 29729 89
imp 9817 29730
imp 9802 29731
= 1514 9833
imp 29733 89
all 29734
imp 29735 89
+ 9838 1512
= 777 29737
imp 29738 89
all 29739
imp 29740 89
imp 29741 89
imp 29736 29742
imp 29743 89
imp 786 29744
imp 3654 29745
all 29746
spec 29747 5 4045
spec 29732 1 29748
mp 1180 29749 4045
mp 9530 29750 10019
mp 29716 29718 29751
intro 29752
mp 1180 29753 10040
mp 1114 4045 29754
intro 29755
* 17 1249
s 29757
+ 29758 1
= 29759 10049
imp 29760 89
all 29761
imp 29762 89
+ 10054 29757
= 261 29764
imp 29765 89
all 29766
imp 29767 89
imp 29768 89
imp 29763 29769
imp 29770 89
= 1252 10067
imp 29772 89
all 29773
imp 29774 89
+ 10072 1250
= 261 29776
imp 29777 89
all 29778
imp 29779 89
imp 29780 89
imp 29775 29781
imp 29782 89
subst 29783 673 1 10267 4045
subst 29771 680 5 10063 29784
mp 1114 4045 29785
intro 29786
mp 9728 29756 29787
intro 29788
dne 29789
intro 29790
intro 29791
gen 29792
gen 29793
mp 29017 4045 29794
mp 29598 29795 4045
intro 29796
mp 29601 9726 29797
intro 29798
mp 29604 29704 29799
intro 29800
mp 29702 29703 29801
intro 29802
intro 29803
mp 29611 4045 10291
intro 29805
dne 29806
mp 9534 29804 29807
intro 29808
mp 29598 4045 4045
intro 29810
intro 29811
mp 29611 4045 29812
intro 29813
dne 29814
mp 29598 29809 29815
intro 29816
mp 29612 29817 4045
mp 29675 4045 29818
intro 29819
gen 29820
mp 29614 4045 29821
intro 29822
dne 29823
mp 29645 4045 29824
intro 29825
gen 29826
mp 29617 29618 29827
intro 29828
dne 29829
intro 29830
mp 865 4045 10321
intro 29832
dne 29833
mp 766 29831 29834
intro 29835
mp 863 4045 4045
intro 29837
intro 29838
mp 865 4045 29839
intro 29840
dne 29841
mp 863 29836 29842
intro 29843
mp 866 4045 4045
intro 29845
intro 29846
mp 868 4045 29847
intro 29848
dne 29849
mp 866 29844 29850
intro 29851
mp 868 4045 9249
intro 29853
dne 29854
mp 393 29852 29855
intro 29856
mp 869 29857 4045
mp 29610 4045 29858
intro 29859
gen 29860
mp 871 4045 29861
intro 29862
dne 29863
mp 29584 4045 29864
intro 29865
gen 29866
mp 874 4045 29867
intro 29868
dne 29869
intro 29870
gen 29871
gen 29872
gen 29873
mp 918 29558 29874
intro 29875
* 282 680
s 29877
= 7 29878
imp 29879 89
all 29880
imp 29881 89
* 1 29878
+ 29883 5
= 777 29884
imp 29885 89
all 29886
imp 29887 89
imp 29888 89
imp 29882 29889
imp 29890 89
imp 29891 89
all 29892
imp 819 89
all 29894
imp 29895 89
= 1249 321
imp 29897 89
all 29898
imp 29899 89
imp 29900 89
imp 319 29901
imp 29902 89
imp 29903 89
all 29904
imp 29905 89
all 29906
spec 516 673 4045
spec 29907 261 29908
spec 29896 5 29909
= 184 29878
imp 29911 89
all 29912
imp 29913 89
+ 29883 17
= 777 29915
imp 29916 89
all 29917
imp 29918 89
imp 29919 89
imp 29914 29920
imp 29921 89
* 259 777
s 29923
= 7 29924
imp 29925 89
all 29926
imp 29927 89
* 1 29924
+ 29929 5
= 810 29930
imp 29931 89
all 29932
imp 29933 89
imp 29934 89
imp 29928 29935
imp 29936 89
* 259 673
s 29938
= 184 29939
imp 29940 89
all 29941
imp 29942 89
* 1 29939
+ 29944 17
= 680 29945
imp 29946 89
all 29947
imp 29948 89
imp 29949 89
imp 29943 29950
imp 29951 89
= 7 29939
imp 29953 89
all 29954
imp 29955 89
+ 29944 5
= 680 29957
imp 29958 89
all 29959
imp 29960 89
imp 29961 89
imp 29956 29962
imp 29963 89
imp 29964 119
imp 29952 29965
* 262 680
s 29967
= 184 29968
imp 29969 89
all 29970
imp 29971 89
* 1 29968
+ 29973 17
= 777 29974
imp 29975 89
all 29976
imp 29977 89
imp 29978 89
imp 29972 29979
imp 29980 89
= 7 29968
imp 29982 89
all 29983
imp 29984 89
+ 29973 5
= 777 29986
imp 29987 89
all 29988
imp 29989 89
imp 29990 89
imp 29985 29991
imp 29992 89
imp 29993 119
imp 29981 29994
all 29995
spec 15946 17 15967
spec 29996 1 29997
spec 29966 5 29998
= 260 261
imp 30000 89
all 30001
imp 30002 89
imp 29937 29964
imp 30003 30004
imp 770 9887
all 30006
spec 30007 17 4045
spec 30005 1 30008
mp 14851 30009 4045
mp 29891 30010 4045
mp 8952 29999 30011
mp 9136 30012 4045
subst 29937 1 5 30013 4045
mp 29922 4045 30014
intro 30015
gen 30016
mp 29893 29910 30017
intro 30018
dne 30019
intro 30020
intro 30021
intro 30022
gen 30023
gen 30024
gen 30025
gen 30026
gen 30027
gen 30028
gen 30029
mp 844 29876 30030
intro 30031
imp 544 480
imp 441 30033
all 30034
+ 261 17
+ 30036 1
= 30037 5
imp 30038 89
all 30039
imp 30040 89
imp 30041 89
imp 30035 30042
imp 30043 89
imp 30044 89
imp 441 30045
imp 30046 89
imp 30047 89
all 30048
+ 3836 1
= 30050 5
imp 30051 89
all 30052
imp 30053 89
imp 30054 89
imp 483 30055
imp 30056 89
imp 30057 89
imp 441 30058
imp 30059 89
imp 30060 89
all 30061
imp 30062 89
spec 493 128 4045
spec 30063 5 30064
imp 819 328
imp 1011 30066
all 30067
all 30068
imp 30069 89
imp 1081 30070
imp 30071 89
imp 30072 89
all 30073
imp 30074 89
imp 30075 89
all 30076
imp 30077 89
imp 786 737
imp 770 30079
all 30080
all 30081
imp 30082 89
all 30083
imp 5004 480
imp 441 30085
all 30086
imp 819 737
imp 1011 30088
all 30089
all 30090
imp 30091 89
all 30092
imp 30093 89
imp 7712 30094
imp 30087 30095
imp 441 30096
imp 9886 737
imp 672 30098
all 30099
all 30100
imp 30101 89
all 30102
imp 30103 89
imp 18430 30104
imp 483 30105
imp 441 30106
all 30107
= 1511 682
imp 30109 89
all 30110
imp 30111 89
imp 30112 89
imp 679 30113
imp 30114 89
imp 30115 737
imp 672 30116
all 30117
all 30118
imp 30119 89
all 30120
imp 30121 89
imp 9002 30122
imp 483 30123
imp 441 30124
all 30125
all 30126
spec 750 142 4045
spec 30127 127 30128
spec 30108 17 30129
spec 30097 1 30130
mp 441 30131 4045
mp 30035 30132 4045
= 1344 30036
imp 30134 89
all 30135
imp 30136 89
= 1503 3836
imp 30138 89
all 30139
imp 30140 89
imp 30054 7712
imp 30141 30142
spec 18433 7321 18434
spec 30143 1 30144
= 7321 7321
spec 30135 5 4045
refl 7321
law 30148
mp 30146 30147 30149
intro 30150
mp 30137 30145 30151
mp 30041 30152 4045
mp 4271 30133 30153
imp 9886 328
imp 1180 30155
all 30156
all 30157
imp 30158 89
imp 6925 30159
imp 30160 89
imp 30161 89
all 30162
imp 30163 89
imp 30164 89
all 30165
imp 30166 89
= 260 9421
imp 30168 89
all 30169
imp 30170 89
* 1 9421
+ 30172 142
= 5 30173
imp 30174 89
all 30175
imp 30176 89
imp 30177 89
imp 30171 30178
imp 30179 89
= 142 9523
imp 30181 89
all 30182
imp 30183 89
imp 30184 89
imp 9521 30185
imp 30186 89
= 127 9523
imp 30188 89
all 30189
imp 30190 89
imp 30191 89
imp 9521 30192
imp 30193 89
imp 30187 30194
imp 1011 30195
all 30196
all 30197
imp 30198 89
imp 30180 30199
imp 30200 89
imp 30201 89
all 30202
imp 5004 592
imp 441 30204
all 30205
imp 23184 658
imp 441 30207
all 30208
* 876 142
s 30210
= 184 30211
imp 30212 89
all 30213
imp 30214 89
* 1 30211
+ 30216 17
= 5 30217
imp 30218 89
all 30219
imp 30220 89
imp 30221 89
imp 30215 30222
imp 30223 89
= 261 682
imp 30225 89
all 30226
imp 30227 89
imp 30228 89
imp 679 30229
imp 30230 89
imp 30231 696
imp 1180 30232
all 30233
all 30234
imp 30235 89
imp 30224 30236
imp 30237 89
imp 30238 89
all 30239
imp 30240 89
imp 476 30241
imp 30209 30242
imp 654 30243
imp 476 548
imp 441 30245
all 30246
= 5 9129
imp 30248 89
all 30249
imp 30250 89
imp 30251 89
imp 9128 30252
imp 30253 89
= 673 779
imp 30255 89
all 30256
imp 30257 89
imp 30258 89
imp 776 30259
imp 30260 89
= 127 779
imp 30262 89
all 30263
imp 30264 89
imp 30265 89
imp 776 30266
imp 30267 89
imp 30261 30268
imp 672 30269
all 30270
all 30271
imp 30272 89
imp 30254 30273
imp 30274 89
imp 30275 89
all 30276
imp 30277 89
imp 544 30278
imp 30247 30279
imp 540 30280
all 30281
spec 712 1 4045
spec 711 5 30283
spec 30282 127 30284
spec 30244 17 30285
mp 437 30286 4045
mp 30206 30287 4045
= 30050 17
imp 30289 89
all 30290
imp 30291 89
= 128 3836
imp 30293 89
all 30294
imp 30295 89
= 143 5589
imp 30297 89
all 30298
imp 30299 89
+ 5589 1
= 30301 5
imp 30302 89
all 30303
imp 30304 89
imp 30305 722
imp 30300 30306
spec 26714 30036 26715
spec 30307 5 30308
+ 17 261
= 30310 30036
spec 30294 261 4045
spec 24344 261 24345
mp 30311 30312 30313
intro 30314
mp 30296 30309 30315
mp 30292 30316 4045
mp 132 30288 30317
= 4251 1298
imp 30319 89
all 30320
imp 30321 89
+ 1303 673
= 17 30323
imp 30324 89
all 30325
imp 30326 89
imp 30327 89
imp 30322 30328
imp 30329 89
imp 9909 328
imp 1292 30331
all 30332
all 30333
imp 30334 89
imp 30330 30335
imp 30336 89
imp 30337 89
all 30338
imp 30339 89
imp 30340 89
all 30341
imp 30342 89
spec 30341 1 4045
imp 819 30194
imp 1011 30345
all 30346
all 30347
imp 30348 89
imp 30180 30349
imp 30350 89
spec 30162 17 4045
mp 30180 4045 4045
= 261 9810
imp 30354 89
all 30355
imp 30356 89
imp 30357 89
imp 9808 30358
imp 30359 89
= 142 9810
imp 30361 89
all 30362
imp 30363 89
imp 30364 89
imp 9808 30365
imp 30366 89
imp 30360 30367
imp 8998 30368
= 261 779
imp 30370 89
all 30371
imp 30372 89
imp 30373 89
imp 776 30374
imp 30375 89
imp 30261 30376
imp 1292 30377
all 30378
spec 30379 5 4045
spec 30369 1 30380
mp 1011 30381 4045
imp 16394 30360
imp 8998 30383
imp 9909 30261
imp 1292 30385
all 30386
spec 30387 5 4045
spec 30384 1 30388
mp 1011 30389 4045
mp 819 30390 4045
mp 30187 30382 30391
intro 30392
intro 30393
gen 30394
gen 30395
mp 30348 30353 30396
intro 30397
mp 30351 30352 30398
intro 30399
mp 30164 30344 30400
intro 30401
intro 30402
mp 30198 4045 4045
intro 30404
intro 30405
mp 30200 4045 30406
intro 30407
dne 30408
mp 30198 30403 30409
intro 30410
intro 30353
intro 30412
mp 30200 4045 30413
intro 30414
dne 30415
mp 30180 30411 30416
intro 30417
mp 30201 30418 4045
mp 30343 4045 30419
intro 30420
gen 30421
mp 30203 30318 30422
intro 30423
dne 30424
mp 30167 4045 30425
intro 30426
gen 30427
mp 30084 30154 30428
intro 30429
dne 30430
intro 30431
mp 30041 4045 4045
intro 30433
intro 30434
mp 30043 4045 30435
intro 30436
dne 30437
mp 30041 30432 30438
intro 30439
mp 30035 4045 4045
intro 30441
intro 30442
mp 30043 4045 30443
intro 30444
dne 30445
mp 30035 30440 30446
intro 30447
mp 30044 4045 4045
intro 30449
intro 30450
mp 30046 4045 30451
intro 30452
dne 30453
mp 30044 30448 30454
intro 30455
mp 441 4045 4045
intro 30457
intro 30458
mp 30046 4045 30459
intro 30460
dne 30461
mp 441 30456 30462
intro 30463
mp 30047 30464 4045
mp 30078 4045 30465
intro 30466
gen 30467
mp 30049 30065 30468
intro 30469
dne 30470
gen 30471
gen 30472
gen 30473
gen 30474
mp 803 30032 30475
intro 30476
imp 786 30194
imp 2116 30478
all 30479
all 30480
imp 30481 89
all 30482
imp 30483 89
imp 476 30484
all 30485
spec 30485 5 4045
mp 11096 30487 11151
intro 30488
= 184 259
imp 30490 89
all 30491
imp 30492 89
imp 30493 30478
all 30494
all 30495
imp 30496 89
all 30497
imp 30498 89
imp 599 30499
imp 30485 30500
all 30501
imp 397 738
all 30503
all 30504
imp 30505 89
all 30506
imp 30507 89
imp 10535 30508
ind 30485
= 0 321
imp 30511 89
all 30512
imp 30513 89
imp 30514 89
imp 319 30515
imp 30516 89
imp 9530 30517
imp 397 30518
all 30519
all 30520
spec 30506 0 4045
mp 30521 30522 10553
intro 30523
intro 30524
mp 30509 30510 30525
mp 476 4045 4045
imp 819 696
imp 7524 30528
all 30529
all 30530
imp 30531 89
all 30532
imp 30533 89
imp 9817 89
all 30535
imp 786 89
all 30537
imp 30538 89
= 810 321
imp 30540 89
all 30541
imp 30542 89
imp 30543 89
imp 319 30544
imp 30545 89
imp 30546 89
all 30547
imp 30548 89
all 30549
spec 516 261 4045
spec 30550 142 30551
spec 30539 5 30552
imp 9886 30268
imp 880 30554
all 30555
all 30556
imp 30557 89
all 30558
imp 30559 89
= 184 16099
imp 30561 89
all 30562
imp 30563 89
+ 16104 17
= 5 30565
imp 30566 89
all 30567
imp 30568 89
imp 30569 89
imp 30564 30570
imp 30571 89
imp 30376 30268
imp 770 30573
all 30574
all 30575
imp 30576 89
imp 30572 30577
imp 30578 89
imp 30579 89
all 30580
imp 5004 2167
imp 441 30582
all 30583
= 184 18361
imp 30585 89
all 30586
imp 30587 89
+ 18366 17
= 5 30589
imp 30590 89
all 30591
imp 30592 89
imp 30593 89
imp 30588 30594
imp 30595 89
= 673 812
imp 30597 89
all 30598
imp 30599 89
imp 30600 89
imp 809 30601
imp 30602 89
= 127 812
imp 30604 89
all 30605
imp 30606 89
imp 30607 89
imp 809 30608
imp 30609 89
imp 30603 30610
imp 1011 30611
all 30612
all 30613
imp 30614 89
imp 30596 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
imp 5004 30620
imp 30584 30621
imp 6533 30622
imp 476 2546
imp 441 30624
all 30625
= 5 29915
imp 30627 89
all 30628
imp 30629 89
imp 30630 89
imp 29914 30631
imp 30632 89
= 680 9879
imp 30634 89
all 30635
imp 30636 89
imp 30637 89
imp 9877 30638
imp 30639 89
= 127 9879
imp 30641 89
all 30642
imp 30643 89
imp 30644 89
imp 9877 30645
imp 30646 89
imp 30640 30647
imp 672 30648
all 30649
all 30650
imp 30651 89
imp 30633 30652
imp 30653 89
imp 30654 89
all 30655
imp 30656 89
imp 23184 30657
imp 30626 30658
imp 17604 30659
all 30660
= 777 682
imp 30662 89
all 30663
imp 30664 89
imp 30665 89
imp 679 30666
imp 30667 89
imp 30668 696
imp 672 30669
all 30670
all 30671
imp 30672 89
imp 668 30673
imp 30674 89
imp 30675 89
all 30676
imp 30677 89
imp 476 30678
imp 661 30679
imp 654 30680
all 30681
all 30682
spec 712 5 4045
spec 30683 127 30684
spec 30661 17 30685
spec 30623 1 30686
mp 540 30687 4045
= 8 680
imp 30689 89
all 30690
imp 30691 89
imp 30692 2167
imp 441 30693
spec 30694 1 4045
mp 441 30695 4045
= 143 673
imp 30697 89
all 30698
imp 30699 89
imp 4271 123
imp 22323 30701
spec 140 1 4045
spec 139 127 30703
spec 30702 261 30704
mp 544 30705 4045
mp 30700 30706 4045
mp 23184 30696 30707
intro 30708
intro 30709
gen 30710
mp 551 30688 30711
= 2275 142
imp 30713 89
all 30714
imp 30715 89
imp 9002 123
imp 10026 30717
spec 139 673 30703
spec 30718 127 30719
* 259 680
s 30721
= 7 30722
imp 30723 89
all 30724
imp 30725 89
* 1 30722
+ 30727 5
= 777 30728
imp 30729 89
all 30730
imp 30731 89
imp 30732 89
imp 30726 30733
imp 30734 89
= 8 777
imp 30736 89
all 30737
imp 30738 89
imp 30735 30739
imp 819 5364
all 30741
= 8 1249
imp 30743 89
all 30744
imp 30745 89
imp 29903 30746
all 30747
all 30748
spec 717 673 4045
spec 30749 261 30750
spec 30742 17 30751
spec 30740 1 30752
mp 9817 30753 4045
mp 30692 30720 30754
mp 30716 30755 4045
mp 544 30712 30756
imp 9909 30610
imp 7643 30758
all 30759
all 30760
imp 30761 89
all 30762
imp 30763 89
spec 30762 1 4045
= 5 261
imp 30766 89
= 673 15935
imp 30768 89
all 30769
imp 30770 89
imp 30771 89
imp 15934 30772
imp 30773 89
= 142 15935
imp 30775 89
all 30776
imp 30777 89
imp 30778 89
imp 15934 30779
imp 30780 89
imp 30774 30781
imp 15610 30782
= 261 9879
imp 30784 89
all 30785
imp 30786 89
imp 30787 89
imp 9877 30788
imp 30789 89
imp 30640 30790
imp 1180 30791
all 30792
spec 30793 5 4045
spec 30783 1 30794
mp 770 30795 4045
* 282 1249
s 30797
= 7 30798
imp 30799 89
all 30800
imp 30801 89
* 1 30798
+ 30803 5
= 1511 30804
imp 30805 89
all 30806
imp 30807 89
imp 30808 89
imp 30802 30809
imp 30810 89
imp 30811 30774
imp 15610 30812
imp 9933 30640
imp 1180 30814
all 30815
spec 30816 5 4045
spec 30813 1 30817
mp 770 30818 4045
mp 9886 30819 4045
mp 30376 30796 30820
intro 30821
spec 10028 261 10029
spec 10035 261 10036
mp 880 30824 4045
mp 4619 30823 30825
mp 30767 30826 4045
mp 770 30822 30827
mp 30268 4045 30828
intro 30829
* 6 777
s 30831
= 184 30832
imp 30833 89
all 30834
imp 30835 89
* 1 30832
+ 30837 17
= 142 30838
imp 30839 89
all 30840
imp 30841 89
imp 30842 89
imp 30836 30843
imp 30844 89
subst 1687 5 261 4045 4677
* 876 810
s 30847
= 7 30848
imp 30849 89
all 30850
imp 30851 89
* 1 30848
+ 30853 5
= 1249 30854
imp 30855 89
all 30856
imp 30857 89
imp 30858 89
imp 30852 30859
imp 30860 89
* 1296 777
s 30862
= 7 30863
imp 30864 89
all 30865
imp 30866 89
* 1 30863
+ 30868 5
= 142 30869
imp 30870 89
all 30871
imp 30872 89
imp 30873 89
imp 30867 30874
imp 30875 89
= 260 30848
imp 30877 89
all 30878
imp 30879 89
+ 30853 142
= 1249 30881
imp 30882 89
all 30883
imp 30884 89
imp 30885 89
imp 30880 30886
imp 30887 89
* 1296 1249
s 30889
= 3504 30890
imp 30891 89
all 30892
imp 30893 89
* 1 30890
+ 30895 261
= 1511 30896
imp 30897 89
all 30898
imp 30899 89
imp 30900 89
imp 30894 30901
imp 30902 89
= 7 30890
imp 30904 89
all 30905
imp 30906 89
+ 30895 5
= 1511 30908
imp 30909 89
all 30910
imp 30911 89
imp 30912 89
imp 30907 30913
imp 30914 89
imp 30915 5428
imp 30903 30916
* 3658 1511
s 30918
= 184 30919
imp 30920 89
all 30921
imp 30922 89
* 1 30919
+ 30924 17
= 2282 30925
imp 30926 89
all 30927
imp 30928 89
imp 30929 89
imp 30923 30930
imp 30931 89
= 7 30919
imp 30933 89
all 30934
imp 30935 89
+ 30924 5
= 2282 30937
imp 30938 89
all 30939
imp 30940 89
imp 30941 89
imp 30936 30942
imp 30943 89
imp 30944 119
imp 30932 30945
all 30946
* 282 2282
s 30948
= 184 30949
imp 30950 89
all 30951
imp 30952 89
* 1 30949
+ 30954 17
= 3505 30955
imp 30956 89
all 30957
imp 30958 89
imp 30959 89
imp 30953 30960
imp 30961 89
= 7 30949
imp 30963 89
all 30964
imp 30965 89
+ 30954 5
= 3505 30967
imp 30968 89
all 30969
imp 30970 89
imp 30971 89
imp 30966 30972
imp 30973 89
imp 30974 119
imp 30962 30975
all 30976
all 30977
= 3534 350
imp 30979 89
all 30980
imp 30981 89
imp 30982 89
imp 348 30983
imp 30984 89
= 3534 362
imp 30986 89
all 30987
imp 30988 89
imp 30989 89
imp 361 30990
imp 30991 89
imp 30992 119
imp 30985 30993
all 30994
all 30995
all 30996
spec 375 810 4045
spec 30997 777 30998
spec 30978 261 30999
spec 30947 127 31000
spec 30917 1 31001
mp 30888 31002 4045
mp 30861 31003 4045
subst 30876 127 1 31004 4045
intro 31005
* 6 1249
s 31007
= 184 31008
imp 31009 89
all 31010
imp 31011 89
* 1 31008
+ 31013 17
= 1511 31014
imp 31015 89
all 31016
imp 31017 89
imp 31018 89
imp 31012 31019
imp 31020 89
subst 2547 261 5 30846 8307
subst 31021 5 261 31022 4045
mp 30861 31006 31023
subst 30845 261 5 30846 31024
mp 30268 4045 31025
intro 31026
mp 30767 30830 31027
intro 31028
dne 31029
intro 31030
intro 31031
gen 31032
gen 31033
mp 30557 30765 31034
intro 31035
intro 31036
mp 30576 4045 4045
intro 31038
intro 31039
mp 30578 4045 31040
intro 31041
dne 31042
mp 30576 31037 31043
intro 31044
mp 30572 4045 4045
intro 31046
intro 31047
mp 30578 4045 31048
intro 31049
dne 31050
mp 30572 31045 31051
intro 31052
mp 30579 31053 4045
mp 30764 4045 31054
intro 31055
gen 31056
mp 30581 30757 31057
intro 31058
dne 31059
mp 30560 4045 31060
intro 31061
gen 31062
mp 30536 30553 31063
intro 31064
dne 31065
mp 30534 4045 31066
intro 31067
gen 31068
mp 30483 30527 31069
intro 31070
dne 31071
intro 31072
imp 201 123
imp 15232 31074
spec 139 208 30703
spec 31075 17 31076
spec 117 1 4045
mp 117 31077 31078
mp 599 31079 4045
mp 476 31073 31080
intro 31081
intro 31082
gen 31083
mp 30502 30526 31084
mp 30486 30489 31085
intro 31086
intro 31087
intro 31088
gen 31089
gen 31090
gen 31091
gen 31092
mp 751 30477 31093
intro 31094
mp 325 4045 4045
intro 31096
intro 31097
mp 327 4045 31098
intro 31099
dne 31100
+ 5 320
= 31102 142
spec 22321 320 4045
* 5 344
+ 17 31105
= 31106 1
subst 2629 142 321 4045 7914
spec 7241 320 7242
subst 31107 321 142 31108 31109
mp 31103 31104 31110
intro 31111
mp 22323 4045 31112
intro 31113
gen 31114
mp 324 31101 31115
intro 31116
dne 31117
intro 31118
gen 31119
gen 31120
gen 31121
gen 31122
mp 718 31095 31123
intro 31124
s 23252
* 31126 1
* 16099 17
s 31128
= 31127 31129
imp 31130 89
all 31131
imp 31132 89
imp 2027 31133
all 31134
imp 31135 89
all 31136
imp 219 548
imp 441 31138
all 31139
* 6 673
s 31141
* 31142 1
* 9804 17
s 31144
= 31143 31145
imp 31146 89
all 31147
imp 31148 89
imp 599 31149
all 31150
imp 31151 89
all 31152
imp 31153 89
imp 31140 31154
imp 540 31155
spec 616 17 4045
spec 31156 5 31157
mp 654 31158 4045
mp 661 31159 4045
= 752 16099
imp 31161 89
all 31162
imp 31163 89
+ 16104 127
= 5 31165
imp 31166 89
all 31167
imp 31168 89
imp 31169 89
imp 31164 31170
imp 31171 89
imp 786 30268
imp 770 31173
all 31174
all 31175
imp 31176 89
imp 31172 31177
imp 31178 89
imp 31179 89
all 31180
imp 31181 89
* 344 5
s 31183
* 343 261
+ 31185 17
* 31184 31186
+ 261 31187
= 31188 350
imp 31189 89
all 31190
imp 31191 89
imp 31192 89
imp 348 31193
imp 31194 89
* 18361 127
s 31196
* 18360 680
+ 31198 142
* 31197 31199
+ 680 31200
= 31201 682
imp 31202 89
all 31203
imp 31204 89
imp 31205 89
imp 679 31206
imp 31207 89
imp 689 31208
imp 672 31209
all 31210
all 31211
imp 31212 89
imp 31195 31213
imp 31214 89
s 329
* 314 142
+ 31217 5
* 31216 31218
+ 142 31219
spec 31180 31220 4045
= 25 343
imp 31222 89
all 31223
imp 31224 89
spec 14463 314 14464
= 143 343
imp 31227 89
all 31228
imp 31229 89
imp 4271 136
imp 23180 31231
imp 123 722
imp 1329 31233
all 31234
spec 140 5 4045
spec 31235 127 31236
spec 31232 314 31237
mp 22243 31238 4045
+ 9704 1
= 31240 343
imp 31241 89
all 31242
imp 31243 89
= 143 9704
imp 31245 89
all 31246
imp 31247 89
= 1344 15830
imp 31249 89
all 31250
imp 31251 89
+ 15830 1
= 31253 5
imp 31254 89
all 31255
imp 31256 89
imp 31257 4271
imp 31252 31258
spec 7715 9300 7716
spec 31259 314 31260
= 127 9300
spec 24908 9300 24909
= 1 9704
spec 56 127 4045
refl 9300
law 31266
subst 31264 9300 127 31265 31267
mp 31262 31263 31268
mp 31248 31261 31269
= 31253 267
imp 31271 89
all 31272
imp 31273 89
imp 4271 31274
imp 8767 31275
= 246 262
imp 31277 89
all 31278
imp 31279 89
+ 8895 1
= 31281 1031
imp 31282 89
all 31283
imp 31284 89
imp 123 31285
imp 31280 31286
all 31287
= 31281 163
imp 31289 89
all 31290
imp 31291 89
imp 123 31292
imp 654 31293
all 31294
all 31295
spec 172 51 4045
spec 31296 183 31297
spec 31288 127 31298
spec 31276 127 31299
mp 8763 31300 8776
mp 14698 31301 15674
mp 31244 31270 31302
mp 31230 31239 31303
mp 31225 31226 31304
mp 348 4045 31305
* 1 31218
+ 31307 142
* 31308 315
+ 31309 5
= 31220 31310
spec 31190 31308 4045
s 631
* 31313 31186
+ 261 31314
* 1 31186
+ 31316 261
* 31317 344
+ 31318 17
= 31315 31319
* 16099 1
s 31321
* 16098 673
+ 31323 5
* 31322 31324
+ 673 31325
* 1 31324
+ 31327 673
* 31328 16099
+ 31329 5
= 31326 31330
all 31331
* 18361 1
s 31333
* 18360 17
+ 31335 5
* 31334 31336
+ 17 31337
* 1 31336
+ 31339 17
* 31340 18361
+ 31341 5
= 31338 31342
all 31343
all 31344
spec 629 314 4045
spec 31345 142 31346
spec 31332 5 31347
spec 31320 1 31348
mp 31311 31312 31349
intro 31350
mp 31192 31306 31351
intro 31352
mp 31195 4045 31353
* 675 1
= 31355 31200
imp 31356 89
all 31357
imp 31358 89
* 29878 1
= 31360 5
imp 31361 89
all 31362
imp 31363 89
+ 777 5
= 31365 29915
imp 31366 89
all 31367
imp 31368 89
imp 31369 89
imp 29914 31370
imp 31371 89
imp 31364 31372
imp 29922 31373
+ 31323 127
* 31129 31375
= 184 29924
imp 31377 89
all 31378
imp 31379 89
+ 29929 17
= 810 31381
imp 31382 89
all 31383
imp 31384 89
imp 31385 89
imp 31380 31386
imp 31387 89
* 29924 1
= 31389 5
imp 31390 89
all 31391
imp 31392 89
+ 810 5
= 31394 31381
imp 31395 89
all 31396
imp 31397 89
imp 31398 89
imp 31380 31399
imp 31400 89
imp 31393 31401
imp 31388 31402
all 31403
* 16369 1
= 31405 5
imp 31406 89
all 31407
imp 31408 89
+ 1249 5
= 31410 16375
imp 31411 89
all 31412
imp 31413 89
imp 31414 89
imp 16373 31415
imp 31416 89
imp 31409 31417
imp 16382 31418
all 31419
all 31420
+ 1511 5
= 31422 350
imp 31423 89
all 31424
imp 31425 89
imp 31426 89
imp 348 31427
imp 31428 89
imp 635 31429
imp 16405 31430
all 31431
all 31432
all 31433
spec 649 673 4045
spec 31434 261 31435
spec 31421 5 31436
spec 31404 1 31437
spec 31374 31376 31438
mp 689 31439 4045
= 31355 31197
imp 31441 89
all 31442
imp 31443 89
* 18376 142
s 31445
= 31360 31446
imp 31447 89
all 31448
imp 31449 89
* 31446 5
= 31360 31451
imp 31452 89
all 31453
imp 31454 89
imp 31450 31455
= 31389 17
imp 31457 89
all 31458
imp 31459 89
= 31389 69
imp 31461 89
all 31462
imp 31463 89
imp 31460 31464
all 31465
spec 461 31126 4045
spec 31466 31129 31467
spec 31456 31375 31468
* 6 680
s 31470
* 31471 1
= 31472 31446
imp 31473 89
all 31474
imp 31475 89
imp 11017 31476
spec 31477 5 4045
mp 672 31478 4045
mp 31444 31469 31479
mp 31359 31440 31480
intro 31481
intro 31482
gen 31483
gen 31484
mp 31212 31354 31485
intro 31486
mp 31215 31221 31487
intro 31488
mp 31182 4045 31489
intro 31490
gen 31491
mp 31137 31160 31492
intro 31493
dne 31494
intro 31495
intro 31496
intro 31497
gen 31498
gen 31499
gen 31500
gen 31501
mp 713 31125 31502
intro 31503
mp 348 4045 4045
intro 31505
intro 31506
mp 356 4045 31507
intro 31508
dne 31509
mp 348 4045 31510
mp 354 4045 4045
intro 31512
intro 31513
mp 356 4045 31514
intro 31515
dne 31516
= 20415 31165
imp 31518 89
all 31519
imp 31520 89
= 31321 17
imp 31522 89
all 31523
+ 18366 142
= 4529 31525
imp 31526 89
all 31527
imp 31528 89
* 8 16099
+ 31530 127
= 20415 31531
spec 31527 8 4045
* 18 18361
+ 31534 142
= 24343 31535
* 5 16099
+ 31537 127
subst 2266 673 31538 4045 8267
* 17 18361
+ 31540 142
+ 31541 1
= 31542 31535
* 18361 5
= 1 31544
refl 31321
law 31546
subst 31545 31321 17 4045 31547
subst 1708 17 31321 31548 7562
+ 31541 31544
= 31550 1
* 1 21959
* 5 21959
+ 398 127
+ 31553 31554
+ 5 31555
+ 6183 31556
+ 31552 31557
+ 1 31558
= 1 31535
= 31535 1
+ 31553 398
+ 5 31562
+ 6183 31563
+ 31552 31564
+ 1 31565
+ 31566 127
* 5 22019
* 17 22019
+ 31569 23938
+ 17 31570
+ 937 31571
+ 31568 31572
+ 5 31573
+ 31574 142
= 31575 1
+ 31565 127
+ 1 31577
+ 31573 142
+ 5 31579
= 31580 8
= 31579 1
+ 31564 127
+ 31552 31583
+ 31572 142
+ 31568 31585
+ 31568 1
= 31586 31587
= 31585 1
+ 31563 127
+ 6183 31590
+ 31571 142
+ 937 31592
+ 937 1
= 31593 31594
= 31592 1
+ 31562 127
+ 5 31597
+ 31570 142
+ 17 31599
= 31600 25
+ 31570 1
+ 23938 1
+ 31569 31603
= 31602 31604
* 673 680
* 127 31606
+ 31607 5
+ 31608 1
+ 31607 8
= 31609 31610
all 31611
spec 23 31553 4045
spec 31612 398 31613
spec 31605 127 31614
refl 31598
law 31616
subst 31601 31597 31555 31615 31617
+ 31571 1
+ 17 31602
= 31619 31620
spec 7184 31562 7185
spec 31621 127 31622
subst 31596 31598 31556 31618 31623
refl 31591
law 31625
subst 31595 31590 31556 31624 31626
+ 31572 1
+ 937 31619
= 31628 31629
+ 24069 5
+ 31631 1
+ 24069 8
= 31632 31633
all 31634
spec 23 6183 4045
spec 31635 31563 31636
spec 31630 127 31637
subst 31589 31591 31557 31627 31638
refl 31584
law 31640
subst 31588 31583 31557 31639 31641
+ 31573 1
+ 31568 31628
= 31643 31644
* 17 31606
+ 31646 5
+ 31647 1
+ 31646 8
= 31648 31649
all 31650
spec 23 31552 4045
spec 31651 31564 31652
spec 31645 127 31653
subst 31582 31584 31558 31642 31654
refl 31578
law 31656
subst 31581 31577 31558 31655 31657
+ 31574 1
+ 5 31643
= 31659 31660
spec 23 1 4045
spec 22 31565 31662
spec 31661 127 31663
subst 31576 31578 31559 31658 31664
= 31535 7173
= 31534 1
+ 21959 261
+ 51 31668
* 13 31669
+ 22019 673
+ 51 31671
* 24748 31672
= 31673 1
+ 31552 6183
+ 1 31675
+ 31676 31563
+ 31568 937
+ 5 31678
+ 31679 31571
= 31680 1
+ 31675 31563
+ 1 31682
+ 31678 31571
+ 5 31684
= 31685 8
+ 31678 1
+ 31568 31594
= 31687 31688
spec 31651 6183 31652
spec 31689 31563 31690
refl 31683
law 31692
subst 31686 31682 31565 31691 31693
+ 31679 1
+ 5 31687
= 31695 31696
spec 22 31675 31662
spec 31697 31563 31698
subst 31681 31683 31566 31694 31699
* 1 31669
* 5 31669
+ 31701 31702
* 5 31672
* 17 31672
+ 31704 31705
= 31706 1
+ 31676 31702
+ 31679 31705
= 31709 31695
= 31705 1
* 5 31668
+ 7421 31712
* 17 31671
+ 21731 31714
= 31715 1
+ 5 31712
+ 17 31714
= 31718 25
+ 22019 1
* 17 31720
+ 31569 70
= 31721 31722
* 127 8
+ 163 450
= 31724 31725
all 31726
spec 74 5 4045
spec 31727 21959 31728
spec 31723 261 31729
refl 31717
law 31731
subst 31719 31712 31562 31730 31732
+ 1 31714
= 31715 31734
refl 31713
law 31736
subst 31735 7421 5 14528 31737
subst 31716 31717 31563 31733 31738
* 17 246
+ 21731 70
= 31740 31741
spec 31727 51 31728
spec 31742 31668 31743
subst 31711 31713 31563 31739 31744
refl 31708
law 31746
subst 31710 31702 31563 31745 31747
+ 1 31705
= 31706 31749
= 31704 1
* 1 31668
+ 52 31752
* 5 31671
+ 7421 31754
= 31755 1
+ 1 31752
+ 5 31754
= 31758 8
* 5 31720
+ 31568 59
= 31760 31761
spec 73 21959 7431
spec 31762 261 31763
refl 31757
law 31765
subst 31759 31752 31675 31764 31766
+ 1 31754
= 31755 31768
refl 31753
law 31770
subst 31769 52 1 7439 31771
subst 31756 31757 31676 31767 31772
spec 7446 31668 7447
subst 31751 31753 31676 31773 31774
refl 31703
law 31776
subst 31750 31701 31676 31775 31777
subst 31707 31708 31677 31748 31778
* 24748 1
+ 59 70
= 31780 31781
spec 80 1 4045
spec 79 5 31783
spec 31782 31669 31784
subst 31674 31703 31677 31779 31785
subst 31674 31677 31566 31700 31786
* 13 16099
* 24748 18361
= 31789 31780
= 18361 1
+ 31668 51
+ 31671 51
= 31793 1
+ 51 261
+ 21959 31795
+ 22019 246
+ 51 31720
= 31797 31798
+ 31606 8
+ 31606 1
+ 5 31801
= 31800 31802
all 31803
spec 34 21959 4045
spec 31804 51 31805
spec 31799 261 31806
+ 21959 7367
+ 673 51
+ 22019 31809
= 31810 31720
spec 24414 51 24415
refl 31808
law 31813
subst 31811 7367 31795 31812 31814
+ 31671 1
+ 22019 1503
= 31816 31817
+ 31606 5
+ 31819 1
= 31820 31800
all 31821
spec 23 21959 4045
spec 31822 261 31823
spec 31818 51 31824
subst 31794 31808 31796 31815 31825
subst 31794 31796 31669 31807 31826
s 31668
= 1 31793
+ 31668 0
s 31830
+ 31671 0
s 31832
= 31833 208
add0 31668
law 31835
refl 31831
law 31837
subst 31834 31830 31668 31836 31838
addS 31668 0
law 31840
subst 31794 31831 31828 31839 31841
refl 31792
law 31843
subst 31829 31792 31828 31842 31844
= 18361 208
= 18360 1
* 7355 261
* 31795 673
= 31849 1
+ 261 21959
spec 24414 21959 24415
+ 15830 21959
+ 15857 22019
+ 1 22019
= 31854 31855
spec 56 261 4045
refl 31853
law 31858
subst 31856 15830 261 31857 31859
* 31795 1
+ 55 1283
= 31861 31862
spec 7346 142 7347
spec 31863 261 31864
subst 31850 31853 31851 31860 31865
subst 31850 31851 31668 31852 31866
= 18360 6160
= 262 1
= 1 7367
= 7367 1
= 6880 208
add0 142
law 31873
refl 26406
law 31875
subst 31872 26405 142 31874 31876
addS 142 0
law 31878
subst 31871 26406 259 31877 31879
refl 7170
law 31881
subst 31870 7170 259 31880 31882
subst 31869 7170 7355 7373 31883
refl 16098
law 31885
subst 31868 259 7355 31884 31886
subst 31847 31848 31668 31867 31887
refl 16099
law 31889
subst 31846 16098 31668 31888 31890
subst 31791 31828 31792 31845 31891
subst 31791 31792 31669 31827 31892
refl 31788
law 31894
subst 31790 16099 31669 31893 31895
= 31534 18366
refl 31530
law 31898
subst 31897 8 13 24770 31899
subst 31667 31788 31670 31896 31900
subst 31667 31670 31566 31787 31901
refl 31531
law 31903
subst 31666 31530 31566 31902 31904
subst 31561 31567 31559 31665 31905
subst 31560 31531 31559 31906 31904
+ 31556 31676
+ 23938 142
+ 31569 31909
+ 17 31910
+ 31911 31679
= 31912 1
+ 6183 31555
+ 31552 31914
+ 1 31915
+ 5 31916
+ 937 31910
+ 31568 31918
+ 5 31919
+ 17 31920
= 31921 1
+ 5 31915
+ 1 31923
+ 17 31919
+ 5 31925
= 31926 8
= 31925 1
+ 5 31914
+ 31552 31929
+ 17 31918
+ 31568 31931
= 31932 31587
+ 17 31594
+ 937 25
= 31934 31935
spec 7164 6183 7165
spec 31936 31555 31937
refl 31930
law 31939
subst 31933 31929 31557 31938 31940
+ 17 31587
+ 31568 25
= 31942 31943
spec 7164 31552 7165
spec 31944 31914 31945
subst 31928 31930 31558 31941 31946
refl 31924
law 31948
subst 31927 31923 31558 31947 31949
spec 7164 1 7165
spec 32 31915 31951
subst 31922 31924 31559 31950 31952
+ 31555 31676
+ 5 31954
+ 31910 31679
+ 17 31956
= 31957 25
= 31956 1
+ 6183 31554
+ 31552 31960
+ 1 31961
+ 31553 31962
+ 937 31909
+ 31568 31964
+ 5 31965
+ 31569 31966
= 31967 1
+ 31553 31961
+ 1 31969
+ 31569 31965
+ 5 31971
= 31972 8
= 31971 1
+ 31553 31960
+ 31552 31975
+ 31569 31964
+ 31568 31977
= 31978 31587
+ 31569 31594
+ 31569 1
+ 937 31981
= 31980 31982
+ 31607 1
+ 5 31984
= 31610 31985
all 31986
spec 34 31553 4045
spec 31987 6183 31988
spec 31983 31554 31989
refl 31976
law 31991
subst 31979 31975 31914 31990 31992
+ 31569 31587
+ 31568 31981
= 31994 31995
spec 31987 31552 31988
spec 31996 31960 31997
subst 31974 31976 31915 31993 31998
refl 31970
law 32000
subst 31973 31969 31915 31999 32001
+ 31569 8
+ 5 31981
= 32003 32004
spec 31987 1 31988
spec 32005 31961 32006
subst 31968 31970 31916 32002 32007
+ 31554 31676
+ 31553 32009
+ 31909 31679
+ 31569 32011
= 32012 31981
= 32011 1
+ 6183 127
+ 31552 32015
+ 1 32016
+ 398 32017
+ 937 142
+ 31568 32019
+ 5 32020
+ 23938 32021
= 32022 1
+ 398 32016
+ 1 32024
+ 23938 32020
+ 5 32026
= 32027 8
= 32026 1
+ 398 32015
+ 31552 32030
+ 23938 32019
+ 31568 32032
= 32033 31587
+ 23938 31594
+ 937 31603
= 32035 32036
+ 24000 8
+ 24000 1
+ 5 32039
= 32038 32040
all 32041
spec 34 398 4045
spec 32042 6183 32043
spec 32037 127 32044
refl 32031
law 32046
subst 32034 32030 31960 32045 32047
+ 23938 31587
+ 31568 31603
= 32049 32050
spec 32042 31552 32043
spec 32051 32015 32052
subst 32029 32031 31961 32048 32053
refl 32025
law 32055
subst 32028 32024 31961 32054 32056
+ 23938 8
+ 5 31603
= 32058 32059
spec 32042 1 32043
spec 32060 32016 32061
subst 32023 32025 31962 32057 32062
+ 127 31676
+ 398 32064
+ 142 31679
+ 23938 32066
= 32067 31603
= 32066 1
+ 127 31675
+ 1 32070
+ 142 31678
+ 5 32072
= 32073 8
= 32072 1
+ 127 6183
+ 31552 32076
+ 142 937
+ 31568 32078
= 32079 31587
spec 7174 6183 7175
refl 32077
law 32082
subst 32080 32076 32015 32081 32083
+ 142 31587
+ 31568 143
= 32085 32086
spec 7233 31552 7234
spec 32087 6183 32088
subst 32075 32077 32016 32084 32089
refl 32071
law 32091
subst 32074 32070 32016 32090 32092
spec 7233 1 7234
spec 7362 31675 32094
subst 32069 32071 32017 32093 32095
refl 32065
law 32097
subst 32068 32064 32017 32096 32098
+ 31909 1
+ 23938 143
= 32100 32101
+ 24000 5
+ 32103 1
= 32104 32038
all 32105
spec 23 398 4045
spec 32106 127 32107
spec 32102 31676 32108
subst 32014 32065 32018 32099 32109
subst 32014 32018 31962 32063 32110
refl 32010
law 32112
subst 32013 32009 31962 32111 32113
+ 31910 1
+ 31569 32100
= 32115 32116
spec 31612 31554 31613
spec 32117 31676 32118
subst 31959 32010 31963 32114 32119
subst 31959 31963 31916 32008 32120
refl 31955
law 32122
subst 31958 31954 31916 32121 32123
+ 31911 1
+ 17 32115
= 32125 32126
spec 7184 31555 7185
spec 32127 31676 32128
subst 31913 31955 31917 32124 32129
subst 31913 31917 31559 31953 32130
+ 31556 31321
+ 31911 31544
= 32133 32125
= 31544 1
* 31669 1
* 31672 5
= 32137 1
* 31668 1
+ 55 32139
* 31671 5
+ 379 32141
= 32142 1
+ 1 32139
+ 5 32141
= 32145 8
= 32141 1
+ 28097 1283
* 22019 5
+ 32149 6191
= 32150 1
+ 31552 1283
+ 31568 6191
= 32153 31587
refl 32152
law 32155
subst 32154 1283 6183 6194 32156
= 32150 25047
= 32149 1
* 142 6183
* 261 937
= 32161 1
* 7274 261
* 398 1
* 5 1283
= 32164 32165
spec 85 142 6157
spec 32166 261 32167
* 1428 261
* 1933 673
= 32170 6160
refl 32169
law 32172
subst 32171 1428 7274 7305 32173
= 1 32170
spec 29442 1 29443
spec 21257 261 32176
subst 32175 32169 32160 32177 32173
subst 32162 32169 32163 32174 32178
subst 32162 32163 31552 32168 32179
* 261 6191
= 32181 1283
refl 28098
law 32183
subst 32182 1283 6183 6194 32184
* 22019 1
* 261 1554
= 32186 32187
spec 29442 261 29443
spec 32188 1 32189
subst 32159 28098 32160 32185 32190
subst 32159 32160 31552 32180 32191
refl 32148
law 32193
subst 32158 28097 31552 32192 32194
subst 32151 32152 31675 32157 32195
* 31671 1
+ 32186 1554
= 32197 32198
* 31819 1
* 31606 1
+ 32201 59
= 32200 32202
all 32203
spec 80 21959 4045
spec 32204 261 32205
spec 32199 1 32206
subst 32147 32148 31675 32196 32207
refl 32144
law 32209
subst 32146 32139 31675 32208 32210
+ 1 32141
= 32142 32212
refl 32140
law 32214
subst 32213 55 1 7335 32215
subst 32143 32144 31676 32211 32216
* 31672 1
+ 55 32197
= 32218 32219
spec 7346 31668 7347
spec 32220 1 32221
subst 32138 32140 31676 32217 32222
= 31544 64
subst 32224 16099 31669 31893 31547
subst 32135 32136 31676 32223 32225
refl 32132
law 32227
subst 32134 31321 31676 32226 32228
+ 1 31544
= 31550 32230
= 31541 1
= 31541 7173
= 31540 1
= 31540 70
refl 31537
law 32236
subst 32235 16099 31669 31893 32237
subst 32234 31702 31563 31745 32238
refl 31538
law 32240
subst 32233 31537 31563 32239 32241
subst 32232 31590 31556 31624 32242
+ 31538 31321
refl 32244
law 32245
subst 32231 31538 31556 32243 32246
subst 31551 32132 31908 32229 32247
subst 31551 31908 31559 32131 32248
subst 31551 31559 31531 31907 32249
subst 31543 31321 17 31549 32250
subst 31536 31538 673 31539 32251
mp 31532 31533 32252
intro 32253
mp 31529 4045 32254
intro 32255
gen 32256
mp 31524 4045 32257
intro 32258
dne 32259
mp 31521 4045 32260
intro 32261
gen 32262
mp 353 31517 32263
intro 32264
dne 32265
mp 640 31511 32266
intro 32267
intro 32268
intro 32269
gen 32270
gen 32271
gen 32272
gen 32273
gen 32274
mp 650 31504 32275
intro 32276
* 753 2060
+ 127 32278
= 32279 1
* 17 14542
* 1 32281
+ 17 2187
+ 5 32283
+ 32282 32284
+ 21200 32285
+ 21191 32286
+ 64 32287
* 5 2060
+ 32289 127
* 32290 259
+ 32291 17
= 1 32292
= 32292 1
+ 32282 32283
+ 21200 32295
+ 21191 32296
+ 64 32297
+ 32298 5
* 5 2182
* 127 14586
* 5 32301
+ 127 13432
+ 32302 32303
+ 21202 32304
+ 32300 32305
+ 6153 32306
+ 32307 17
= 32308 1
+ 32297 5
+ 64 32310
+ 32306 17
+ 6153 32312
+ 6153 1
= 32313 32314
= 32312 1
+ 32296 5
+ 21191 32317
+ 32305 17
+ 32300 32319
+ 32300 1
= 32320 32321
= 32319 1
+ 32295 5
+ 21200 32324
+ 32304 17
+ 21202 32326
+ 21202 1
= 32327 32328
= 32326 1
+ 32283 5
+ 32282 32331
+ 32303 17
+ 32302 32333
+ 32302 1
= 32334 32335
= 32333 1
+ 5 2187
+ 17 32338
+ 127 25
+ 17 128
= 32340 32341
spec 7363 5 7364
spec 32342 2187 32343
+ 2187 5
+ 17 32345
+ 13432 17
+ 127 32347
= 32348 128
+ 13432 1
+ 1 13432
= 32350 32351
spec 15 2187 4045
spec 32352 5 32353
refl 32346
law 32355
subst 32349 32345 32338 32354 32356
+ 32303 1
+ 127 32350
= 32358 32359
spec 7382 2187 7383
spec 32360 5 32361
subst 32337 32346 32339 32357 32362
subst 32337 32339 32284 32344 32363
refl 32332
law 32365
subst 32336 32331 32284 32364 32366
+ 32304 1
+ 32302 32358
= 32368 32369
* 142 14675
* 17 32371
+ 32372 5
+ 32373 1
+ 32372 8
= 32374 32375
all 32376
spec 23 32282 4045
spec 32377 32283 32378
spec 32370 5 32379
subst 32330 32332 32285 32367 32380
refl 32325
law 32382
subst 32329 32324 32285 32381 32383
+ 32305 1
+ 21202 32368
= 32385 32386
* 17 21959
+ 32388 5
+ 32389 1
+ 32388 8
= 32390 32391
all 32392
spec 23 21200 4045
spec 32393 32295 32394
spec 32387 5 32395
subst 32323 32325 32286 32384 32396
refl 32318
law 32398
subst 32322 32317 32286 32397 32399
+ 32306 1
+ 32300 32385
= 32401 32402
* 17 884
+ 32404 5
+ 32405 1
+ 32404 8
= 32406 32407
all 32408
spec 23 21191 4045
spec 32409 32296 32410
spec 32403 5 32411
subst 32316 32318 32287 32400 32412
refl 32311
law 32414
subst 32315 32310 32287 32413 32415
+ 32307 1
+ 6153 32401
= 32417 32418
+ 32345 1
+ 2187 8
= 32420 32421
all 32422
spec 23 64 4045
spec 32423 32297 32424
spec 32419 5 32425
subst 32309 32311 32288 32416 32426
= 32292 42
= 32291 1
+ 21200 17
+ 64 32430
* 32431 7156
+ 21202 127
+ 6153 32433
* 32434 7355
= 32435 1
+ 64 21191
+ 32437 32296
+ 6153 32300
+ 32439 1
+ 6153 32321
= 32440 32441
spec 32423 21191 32424
spec 32442 32296 32443
* 64 7156
* 32430 7156
+ 32445 32446
* 6153 7355
* 32433 7355
+ 32448 32449
= 32450 1
+ 32437 32446
+ 32439 32449
= 32453 32440
= 32449 1
+ 21200 32282
+ 32456 32283
+ 21202 32302
+ 32458 1
+ 21202 32335
= 32459 32460
spec 32393 32282 32394
spec 32461 32283 32462
* 21200 7156
* 17 7156
+ 32464 32465
* 21202 7355
* 127 7355
+ 32467 32468
= 32469 1
+ 32456 32465
+ 32458 32468
= 32472 32459
= 32468 1
+ 21731 2187
* 127 51
+ 32476 13432
= 32477 32351
refl 32475
law 32479
subst 32478 21731 17 21732 32480
* 127 246
+ 32476 450
= 32482 32483
* 142 8
+ 1965 1428
= 32485 32486
all 32487
spec 74 17 4045
spec 32488 51 32489
spec 32484 127 32490
subst 32474 32475 32283 32481 32491
refl 32471
law 32493
subst 32473 32465 32283 32492 32494
+ 1 32468
= 32469 32496
= 32467 1
* 21200 51
* 21200 127
+ 32499 32500
* 21202 51
* 21202 142
+ 32502 32503
= 32504 1
+ 21200 32500
+ 21202 32503
= 32507 32328
= 32503 1
* 2187 127
* 1 32510
* 13432 142
* 5 32512
= 32513 59
spec 22202 127 22203
refl 32511
law 32516
subst 32514 32510 32281 32515 32517
* 21202 1
* 5 22200
= 32519 32520
spec 85 2187 6157
spec 32521 127 32522
subst 32509 32511 32282 32518 32523
refl 32506
law 32525
subst 32508 32500 32282 32524 32526
+ 1 32503
= 32504 32528
spec 53 21200 4045
refl 32501
law 32531
subst 32529 32499 21200 32530 32532
subst 32505 32506 32456 32527 32533
* 21202 246
+ 32502 32519
= 32535 32536
* 32388 8
* 32388 5
* 32388 1
+ 32539 32540
= 32538 32541
all 32542
spec 74 21200 4045
spec 32543 51 32544
spec 32537 127 32545
subst 32498 32501 32456 32534 32546
refl 32466
law 32548
subst 32497 32464 32456 32547 32549
subst 32470 32471 32457 32495 32550
* 32433 1
+ 32519 450
= 32552 32553
* 32389 1
+ 32540 59
= 32555 32556
all 32557
spec 80 21200 4045
spec 32558 17 32559
spec 32554 7156 32560
subst 32455 32466 32457 32551 32561
subst 32455 32457 32296 32463 32562
refl 32452
law 32564
subst 32454 32446 32296 32563 32565
+ 1 32449
= 32450 32567
= 32448 1
* 64 51
* 64 127
+ 32570 32571
* 6153 51
* 6153 142
+ 32573 32574
= 32575 1
+ 64 32571
+ 6153 32574
= 32578 32314
spec 6156 127 6158
refl 32577
law 32581
subst 32579 32571 21191 32580 32582
+ 1 32574
= 32575 32584
spec 53 64 4045
refl 32572
law 32587
subst 32585 32570 64 32586 32588
subst 32576 32577 32437 32583 32589
* 6153 246
+ 32573 6154
= 32591 32592
* 2187 8
* 2187 5
+ 32595 22168
= 32594 32596
all 32597
spec 74 64 4045
spec 32598 51 32599
spec 32593 127 32600
subst 32569 32572 32437 32590 32601
refl 32447
law 32603
subst 32568 32445 32437 32602 32604
subst 32451 32452 32438 32566 32605
* 32434 1
+ 6154 32552
= 32607 32608
* 32345 1
+ 22168 59
= 32610 32611
all 32612
spec 80 64 4045
spec 32613 32430 32614
spec 32609 7156 32615
subst 32436 32447 32438 32606 32616
subst 32436 32438 32298 32444 32617
* 32431 282
* 32434 259
= 32620 32607
refl 32619
law 32622
subst 32621 282 7156 26417 32623
* 1 259
= 32291 32625
= 32290 1
+ 64 21200
+ 32628 17
+ 6153 21202
+ 32630 1
+ 6153 32328
= 32631 32632
spec 32423 21200 32424
spec 32633 17 32634
= 32290 24343
= 32289 1
* 1 32338
* 5 25
+ 6153 59
= 32639 32640
spec 73 5 7431
spec 32641 2187 32642
= 32289 59
= 2060 1
= 2060 42
refl 619
law 32647
subst 32646 529 2187 21235 32648
subst 32645 32345 32338 32354 32649
refl 622
law 32651
subst 32644 619 32338 32650 32652
subst 32637 32638 32628 32643 32653
refl 623
law 32655
subst 32636 622 32628 32654 32656
subst 32627 32629 32431 32635 32657
refl 624
law 32659
subst 32626 623 32431 32658 32660
subst 32429 32619 32432 32624 32661
subst 32429 32432 32298 32618 32662
refl 625
law 32664
subst 32428 624 32298 32663 32665
subst 32294 32299 32288 32427 32666
subst 32293 625 32288 32667 32665
+ 32282 32338
+ 21200 32669
+ 21191 32670
+ 64 32671
+ 17 32672
+ 17 13432
+ 32302 32674
+ 21202 32675
+ 32300 32676
+ 6153 32677
+ 127 32678
= 32679 1
+ 17 32671
+ 64 32681
+ 127 32677
+ 6153 32683
= 32684 32314
= 32683 1
+ 17 32670
+ 21191 32687
+ 127 32676
+ 32300 32689
= 32690 32321
= 32689 1
+ 17 32669
+ 21200 32693
+ 127 32675
+ 21202 32695
= 32696 32328
= 32695 1
+ 32282 32339
+ 127 32674
+ 32302 32700
= 32701 32335
refl 32699
law 32703
subst 32702 32339 32284 32344 32704
+ 127 32335
+ 32302 128
= 32706 32707
spec 7363 32282 7364
spec 32708 32338 32709
subst 32698 32699 32285 32705 32710
refl 32694
law 32712
subst 32697 32693 32285 32711 32713
+ 127 32328
+ 21202 128
= 32715 32716
spec 7363 21200 7364
spec 32717 32669 32718
subst 32692 32694 32286 32714 32719
refl 32688
law 32721
subst 32691 32687 32286 32720 32722
+ 127 32321
+ 32300 128
= 32724 32725
spec 7363 21191 7364
spec 32726 32670 32727
subst 32686 32688 32287 32723 32728
refl 32682
law 32730
subst 32685 32681 32287 32729 32731
+ 127 32314
+ 6153 128
= 32733 32734
spec 7363 64 7364
spec 32735 32671 32736
subst 32680 32682 32288 32732 32737
= 32279 128
= 32278 1
+ 1 1058
+ 51 32741
* 32742 32338
+ 5 19520
+ 51 32744
* 32745 32674
= 32746 1
+ 21191 32456
+ 64 32748
+ 32338 32749
+ 32300 32458
+ 6153 32751
+ 32674 32752
= 32753 1
+ 32282 2187
+ 21200 32755
+ 21191 32756
+ 64 32757
+ 5 32758
+ 32302 13432
+ 21202 32760
+ 32300 32761
+ 6153 32762
+ 17 32763
= 32764 1
+ 5 32757
+ 64 32766
+ 17 32762
+ 6153 32768
= 32769 32314
= 32768 1
+ 5 32756
+ 21191 32772
+ 17 32761
+ 32300 32774
= 32775 32321
= 32774 1
+ 5 32755
+ 21200 32778
+ 17 32760
+ 21202 32780
= 32781 32328
+ 17 32335
+ 32302 25
= 32783 32784
spec 7164 32282 7165
spec 32785 2187 32786
refl 32779
law 32788
subst 32782 32778 32669 32787 32789
+ 17 32328
+ 21202 25
= 32791 32792
spec 7164 21200 7165
spec 32793 32755 32794
subst 32777 32779 32670 32790 32795
refl 32773
law 32797
subst 32776 32772 32670 32796 32798
+ 17 32321
+ 32300 25
= 32800 32801
spec 7164 21191 7165
spec 32802 32756 32803
subst 32771 32773 32671 32799 32804
refl 32767
law 32806
subst 32770 32766 32671 32805 32807
+ 17 32314
+ 6153 25
= 32809 32810
spec 7164 64 7165
spec 32811 32757 32812
subst 32765 32767 32672 32808 32813
+ 2187 32749
+ 5 32815
+ 13432 32752
+ 17 32817
= 32818 25
= 32817 1
+ 2187 32748
+ 64 32821
+ 13432 32751
+ 6153 32823
= 32824 32314
= 32823 1
+ 2187 32456
+ 21191 32827
+ 13432 32458
+ 32300 32829
= 32830 32321
= 32829 1
+ 2187 32282
+ 21200 32833
+ 13432 32302
+ 21202 32835
= 32836 32328
spec 32352 32282 32353
refl 32834
law 32839
subst 32837 32833 32755 32838 32840
+ 13432 32328
+ 21202 32350
= 32842 32843
+ 21959 8
+ 21959 1
+ 5 32846
= 32845 32847
all 32848
spec 34 2187 4045
spec 32849 21200 32850
spec 32844 32282 32851
subst 32832 32834 32756 32841 32852
refl 32828
law 32854
subst 32831 32827 32756 32853 32855
+ 13432 32321
+ 32300 32350
= 32857 32858
spec 32849 21191 32850
spec 32859 32456 32860
subst 32826 32828 32757 32856 32861
refl 32822
law 32863
subst 32825 32821 32757 32862 32864
+ 13432 32314
+ 6153 32350
= 32866 32867
spec 32849 64 32850
spec 32868 32748 32869
subst 32820 32822 32758 32865 32870
refl 32816
law 32872
subst 32819 32815 32758 32871 32873
+ 32674 1
+ 17 32350
= 32875 32876
spec 7184 2187 7185
spec 32877 32749 32878
subst 32754 32816 32759 32874 32879
subst 32754 32759 32672 32814 32880
* 51 32338
* 32741 32338
+ 32882 32883
* 51 32674
* 32744 32674
+ 32885 32886
= 32887 1
+ 32338 32883
+ 32674 32886
= 32890 32875
= 32886 1
+ 21191 32282
+ 32628 32893
+ 32300 32302
+ 32630 32895
= 32896 1
+ 21200 32893
+ 64 32898
+ 21202 32895
+ 6153 32900
= 32901 32314
+ 21202 32321
+ 32300 32328
= 32903 32904
+ 32388 1
+ 5 32906
= 32391 32907
all 32908
spec 34 21200 4045
spec 32909 21191 32910
spec 32905 32282 32911
refl 32899
law 32913
subst 32902 32898 32748 32912 32914
spec 32633 32893 32634
subst 32897 32899 32749 32915 32916
* 1058 32338
+ 32638 32918
* 5 32674
* 19520 32674
+ 32920 32921
= 32922 1
+ 32628 32918
+ 32630 32921
= 32925 32631
= 32921 1
* 1058 5
* 1058 2187
+ 32928 32929
* 19520 17
* 19520 13432
+ 32931 32932
= 32933 1
+ 21191 32929
+ 32300 32932
= 32936 32321
= 32932 1
* 127 2187
* 1 32939
* 142 13432
* 5 32941
= 32942 59
= 32941 1
* 529 127
* 2059 142
= 32946 7274
refl 32945
law 32948
subst 32947 529 2187 21235 32949
= 1 32946
* 142 450
= 22149 32952
spec 21258 17 21259
spec 32953 127 32954
subst 32951 32945 32939 32955 32949
subst 32944 32945 32510 32950 32956
subst 32944 32510 32281 32515 32957
refl 32940
law 32959
subst 32943 32939 32281 32958 32960
spec 21242 2187 21243
subst 32938 32940 32282 32961 32962
refl 32935
law 32964
subst 32937 32929 32282 32963 32965
+ 1 32932
= 32933 32967
= 32931 1
* 5 161
= 32970 59
refl 20216
law 32972
subst 32971 163 7299 26240 32973
spec 21242 5 21243
subst 32969 20216 21191 32974 32975
refl 32930
law 32977
subst 32968 32928 21191 32976 32978
subst 32934 32935 32893 32966 32979
* 19520 25
+ 32931 21240
= 32981 32982
* 2177 8
* 2177 5
* 2177 1
+ 32985 32986
= 32984 32987
all 32988
spec 74 1058 4045
spec 32989 5 32990
spec 32983 2187 32991
subst 32927 32930 32893 32980 32992
refl 32924
law 32994
subst 32926 32918 32893 32993 32995
+ 1 32921
= 32922 32997
refl 32919
law 32999
subst 32998 32638 32628 32643 33000
subst 32923 32924 32894 32996 33001
* 32744 1
+ 59 21240
= 33003 33004
spec 79 1058 31783
spec 33005 32338 33006
subst 32892 32919 32894 33002 33007
subst 32892 32894 32749 32917 33008
refl 32889
law 33010
subst 32891 32883 32749 33009 33011
+ 1 32886
= 32887 33013
= 32885 1
* 51 2187
+ 379 33016
* 51 13432
+ 8895 33018
= 33019 1
+ 5 33016
+ 17 33018
= 33022 25
spec 56 2187 4045
refl 33021
law 33025
subst 33023 33016 2187 33024 33026
+ 1 33018
= 33019 33028
refl 33017
law 33030
subst 33029 379 5 11049 33031
subst 33020 33021 32338 33027 33032
* 51 25
+ 8895 55
= 33034 33035
spec 14145 5 14146
spec 33036 2187 33037
subst 33015 33017 32338 33033 33038
refl 32884
law 33040
subst 33014 32882 32338 33039 33041
subst 32888 32889 32750 33012 33042
* 32745 1
+ 55 33003
= 33044 33045
spec 7346 32741 7347
spec 33046 32338 33047
subst 32747 32884 32750 33043 33048
subst 32747 32750 32672 32881 33049
* 32742 619
* 32745 2060
= 33052 33044
refl 33051
law 33054
subst 33053 619 32338 32650 33055
* 1 2060
= 32278 33057
= 753 1
+ 32741 51
+ 32744 51
= 33061 1
+ 51 1058
+ 1 33063
+ 5 246
= 33065 14114
spec 34 1 4045
spec 33 51 33067
spec 33066 1058 33068
+ 1058 51
+ 1 33070
+ 19520 51
+ 5 33072
= 33073 8
+ 19520 1
+ 1 19520
= 33075 33076
spec 15 1058 4045
spec 33077 51 33078
refl 33071
law 33080
subst 33074 33070 33063 33079 33081
+ 32744 1
+ 5 33075
= 33083 33084
spec 22 1058 31662
spec 33085 51 33086
subst 33062 33071 33064 33082 33087
subst 33062 33064 32742 33069 33088
s 32741
= 1 33061
+ 32741 0
s 33092
+ 32744 0
s 33094
= 33095 208
add0 32741
law 33097
refl 33093
law 33099
subst 33096 33092 32741 33098 33100
addS 32741 0
law 33102
subst 33062 33093 33090 33101 33103
refl 33060
law 33105
subst 33091 33060 33090 33104 33106
= 753 208
= 267 1
* 7156 1
* 7355 5
= 33111 1
+ 55 450
+ 379 1965
= 33114 1
+ 1 450
+ 5 1965
= 33117 8
refl 33116
law 33119
subst 33118 450 1058 21248 33120
+ 1 1965
= 33114 33122
refl 33113
law 33124
subst 33123 55 1 7335 33125
subst 33115 33116 32741 33121 33126
spec 26396 1 26397
subst 33112 33113 32741 33127 33128
= 267 64
refl 287
law 33131
subst 33130 282 7156 26417 33132
subst 33109 33110 32741 33129 33133
refl 618
law 33135
subst 33108 287 32741 33134 33136
subst 33059 33090 33060 33107 33137
subst 33059 33060 32742 33089 33138
refl 620
law 33140
subst 33058 618 32742 33139 33141
subst 32740 33051 32743 33056 33142
subst 32740 32743 32672 33050 33143
refl 621
law 33145
subst 32739 620 32672 33144 33146
subst 32280 32673 32288 32738 33147
subst 32280 32288 625 32668 33148
gen 33149
gen 33150
gen 33151
gen 33152
mp 630 32277 33153
intro 33154
imp 599 31133
all 33156
imp 33157 89
all 33158
imp 33159 89
imp 219 33160
all 33161
spec 33161 1 4045
mp 107 33163 15047
intro 33164
imp 299 31133
all 33166
imp 33167 89
all 33168
imp 33169 89
imp 255 33170
imp 33161 33171
all 33172
imp 10980 608
all 33174
imp 33175 89
all 33176
imp 33177 89
imp 112 33178
ind 33161
s 23189
* 33181 1
* 315 0
s 33183
= 33182 33184
imp 33185 89
all 33186
imp 33187 89
imp 10980 33188
all 33189
spec 33176 0 4045
mp 33190 33191 11000
intro 33192
intro 33193
mp 33179 33180 33194
spec 31075 5 31076
mp 117 33196 31078
mp 255 33197 4045
mp 219 4045 33198
* 18361 17
s 33200
= 31143 33201
imp 33202 89
all 33203
imp 33204 89
imp 22332 33205
all 33206
imp 33207 89
all 33208
imp 33209 89
* 560 5
= 33211 31322
imp 33212 89
all 33213
imp 33214 89
imp 33215 89
all 33216
* 675 5
= 33218 31334
imp 33219 89
all 33220
imp 33221 89
imp 33222 89
all 33223
imp 33224 89
imp 2027 33225
imp 14698 33226
imp 30584 33227
imp 6533 33228
imp 23184 2546
imp 441 33230
all 33231
* 772 5
s 31360
= 33233 33234
imp 33235 89
all 33236
imp 33237 89
imp 33238 89
all 33239
imp 33240 89
imp 255 33241
imp 22323 33242
imp 33232 33243
imp 17604 33244
all 33245
imp 544 2265
imp 441 33247
all 33248
* 805 5
* 15917 1
s 33251
= 33250 33252
imp 33253 89
all 33254
imp 33255 89
imp 33256 89
all 33257
imp 33258 89
imp 255 33259
imp 555 33260
imp 33249 33261
imp 20930 33262
all 33263
all 33264
spec 576 127 4045
spec 33265 17 33266
spec 33246 17 33267
spec 33229 5 33268
mp 540 33269 4045
mp 551 33270 4045
mp 14694 33271 14729
mp 827 33272 4045
* 18376 17
s 33274
= 31472 33275
imp 33276 89
all 33277
imp 33278 89
imp 25295 33279
all 33280
imp 33281 89
all 33282
imp 33283 89
= 7 876
imp 33285 89
all 33286
imp 33287 89
* 30832 1
* 30863 17
s 33290
= 33289 33291
imp 33292 89
all 33293
imp 33294 89
imp 33288 33295
all 33296
imp 33297 89
all 33298
imp 33299 89
* 142 33275
+ 33301 17
* 18376 33302
s 33303
= 31472 33304
imp 33305 89
all 33306
imp 33307 89
imp 25295 33308
all 33309
* 17 31322
+ 33311 1
spec 33298 33312 4045
* 805 1
= 33314 5
imp 33315 89
all 33316
imp 33317 89
s 31544
* 31197 33319
* 127 33319
+ 33321 5
* 18361 33322
s 33323
= 1 33304
* 18376 1
s 33326
* 142 33327
+ 33328 1
* 18376 33329
s 33330
* 31446 33327
= 33331 33332
* 30863 1
s 33334
* 5 33335
+ 33336 1
* 30863 33337
s 33338
* 30863 5
s 33340
* 33341 33335
= 33339 33342
all 33343
spec 587 18361 4045
spec 33344 127 33345
spec 33333 5 33346
refl 33324
law 33348
subst 33325 33324 33320 33347 33349
imp 2620 89
* 31446 33275
= 31472 33352
imp 33353 89
all 33354
imp 33355 89
* 30863 261
s 33357
= 33314 33358
imp 33359 89
all 33360
imp 33361 89
* 33358 5
= 33314 33363
imp 33364 89
all 33365
imp 33366 89
imp 33362 33367
= 31405 17
imp 33369 89
all 33370
imp 33371 89
= 31405 69
imp 33373 89
all 33374
imp 33375 89
imp 33372 33376
all 33377
* 208 673
s 33379
spec 461 33380 4045
spec 33378 31197 33381
spec 33368 33319 33382
= 33289 33358
imp 33384 89
all 33385
imp 33386 89
imp 11017 33387
spec 33388 1 4045
spec 224 142 15498
spec 463 142 22333
mp 25295 33391 4045
mp 5004 33390 33392
mp 33351 33393 4045
mp 2068 33389 33394
mp 31476 33383 33395
mp 33356 4045 33396
intro 33397
* 30863 127
s 33399
* 33358 33400
= 33289 33401
imp 33402 89
all 33403
imp 33404 89
subst 2585 1 142 4045 8558
* 876 777
s 33407
* 33408 1
= 33409 5
imp 33410 89
all 33411
imp 33412 89
* 33319 31197
= 1 33352
* 31446 1
* 1 31446
= 33416 33417
spec 66 31197 4045
spec 33418 33319 33419
refl 33320
law 33421
subst 33415 33320 33414 33420 33422
* 29968 1
= 33424 33275
imp 33425 89
all 33426
imp 33427 89
= 33409 33400
imp 33429 89
all 33430
imp 33431 89
* 33400 5
= 33409 33433
imp 33434 89
all 33435
imp 33436 89
imp 33432 33437
* 1296 810
s 33439
* 33440 1
= 33441 17
imp 33442 89
all 33443
imp 33444 89
= 33441 69
imp 33446 89
all 33447
imp 33448 89
imp 33445 33449
all 33450
spec 461 29939 4045
spec 33451 33319 33452
spec 33438 31197 33453
* 29939 17
= 33455 33319
spec 33426 17 4045
mp 33456 33457 4045
intro 33458
mp 33428 33454 33459
subst 33413 33414 33320 33423 33460
subst 33405 142 1 33406 33461
mp 33356 4045 33462
intro 33463
mp 33351 33398 33464
intro 33465
dne 33466
subst 33318 33320 33324 33350 33467
intro 33468
gen 33469
mp 33310 33313 33470
intro 33471
mp 33300 4045 33472
intro 33473
gen 33474
mp 33214 4045 33475
intro 33476
dne 33477
mp 33284 4045 33478
intro 33479
gen 33480
mp 33217 33273 33481
intro 33482
dne 33483
mp 33210 4045 33484
intro 33485
gen 33486
mp 33159 33199 33487
intro 33488
dne 33489
intro 33490
intro 33491
gen 33492
mp 33173 33195 33493
mp 33162 33165 33494
intro 33495
intro 33496
gen 33497
gen 33498
mp 617 33155 33499
intro 33500
* 17 2905
+ 33502 5
* 127 33503
s 33504
= 33505 1
* 5 3118
* 1 33507
+ 1379 6153
+ 33508 33509
+ 51 33510
s 529
* 33512 2905
= 1 33513
= 33513 1
+ 51 6153
+ 51 1379
* 33516 33517
+ 51 2187
* 33519 26230
= 33520 1
+ 33508 6153
+ 33517 33522
* 5 32281
+ 33524 2187
+ 26230 33525
= 33526 1
+ 1379 33522
+ 51 33528
+ 7299 33525
+ 51 33530
= 33531 246
+ 33524 1
+ 7299 33533
+ 33524 7301
= 33534 33535
+ 2182 8
+ 5 26234
= 33537 33538
all 33539
spec 34 1379 4045
spec 33540 33508 33541
spec 33536 6153 33542
refl 33529
law 33544
subst 33532 33528 33510 33543 33545
+ 26230 1
+ 51 7301
= 33547 33548
spec 14116 1379 14117
spec 33549 33522 33550
subst 33527 33529 33511 33546 33551
* 51 33517
* 6153 33517
+ 33553 33554
* 51 26230
* 2187 26230
+ 33556 33557
= 33558 1
+ 33517 33554
+ 26230 33557
= 33561 33547
= 33557 1
+ 6153 33508
+ 2187 1
+ 1 2187
= 33565 33566
spec 15 6153 4045
spec 33567 33508 33568
* 6153 1379
+ 32573 33570
* 2187 51
* 2187 7299
+ 33572 33573
= 33574 1
+ 6153 33570
+ 2187 33573
= 33577 33565
= 33573 1
* 1 3118
* 5 33580
* 5 14542
* 17 33582
= 33583 1
* 64 3118
spec 6156 3118 6158
* 59 3118
* 69 14542
* 1 14542
= 33588 33589
refl 33587
law 33591
subst 33590 59 64 6164 33592
= 1 33588
spec 84 3118 21220
subst 33594 33587 33581 33595 33592
subst 33584 33587 33585 33593 33596
subst 33584 33585 33508 33586 33597
* 17 1379
* 5 33599
* 127 7299
* 17 33601
= 33602 70
= 33601 1
* 1379 17
spec 22177 17 22178
* 70 17
* 163 127
= 33608 1058
refl 33607
law 33610
subst 33609 70 1379 7313 33611
= 1 33608
spec 21217 17 22189
subst 33613 33607 33599 33614 33611
subst 33604 33607 33605 33612 33615
subst 33604 33605 33580 33606 33616
refl 33600
law 33618
subst 33603 33599 33580 33617 33619
spec 24073 1379 24074
subst 33579 33600 33581 33620 33621
subst 33579 33581 33508 33598 33622
refl 33576
law 33624
subst 33578 33570 33508 33623 33625
+ 1 33573
= 33574 33627
spec 53 6153 4045
refl 33571
law 33630
subst 33628 32573 6153 33629 33631
subst 33575 33576 33564 33626 33632
* 2187 246
+ 33572 22168
= 33634 33635
* 13432 8
+ 22169 22200
= 33637 33638
all 33639
spec 74 6153 4045
spec 33640 51 33641
spec 33636 1379 33642
subst 33563 33571 33564 33633 33643
subst 33563 33564 33522 33569 33644
refl 33560
law 33646
subst 33562 33554 33522 33645 33647
+ 1 33557
= 33558 33649
= 33556 1
* 51 1379
+ 3030 33652
* 51 7299
+ 3030 33654
= 33655 1
+ 51 33652
+ 51 33654
= 33658 246
spec 56 1379 4045
refl 33657
law 33661
subst 33659 33652 1379 33660 33662
+ 1 33654
= 33655 33664
refl 33653
law 33666
subst 33665 3030 51 10480 33667
subst 33656 33657 33517 33663 33668
spec 14141 1379 14147
subst 33651 33653 33517 33669 33670
refl 33555
law 33672
subst 33650 33553 33517 33671 33673
subst 33559 33560 33523 33648 33674
* 33519 1
+ 55 22168
= 33676 33677
spec 7346 6153 7347
spec 33678 33517 33679
subst 33521 33555 33523 33675 33680
subst 33521 33523 33511 33552 33681
* 33516 578
* 33519 2905
= 33684 33676
= 2905 1
+ 1379 51
+ 1 7299
= 7301 33688
spec 15 1379 4045
spec 33689 51 33690
s 1379
= 1 26233
= 26233 1
+ 1379 0
s 33695
= 26251 208
add0 1379
law 33698
refl 33696
law 33700
subst 33697 33695 1379 33699 33701
addS 1379 0
law 33703
subst 33694 33696 33692 33702 33704
refl 33687
law 33706
subst 33693 33687 33692 33705 33707
= 2905 208
refl 578
law 33710
subst 33709 70 1379 7313 33711
subst 33686 33692 33687 33708 33712
subst 33686 33687 33517 33691 33713
refl 33683
law 33715
subst 33685 578 33517 33714 33716
* 1 2905
= 33513 33718
= 33512 1
+ 6153 51
spec 33567 51 33568
s 6153
+ 2187 51
= 1 33724
= 33724 1
+ 6153 0
s 33727
+ 2187 0
s 33729
= 33730 208
add0 6153
law 33732
refl 33728
law 33734
subst 33731 33727 6153 33733 33735
addS 6153 0
law 33737
subst 33726 33728 33723 33736 33738
refl 33721
law 33740
subst 33725 33721 33723 33739 33741
= 33512 208
refl 583
law 33744
subst 33743 69 6153 21706 33745
subst 33720 33723 33721 33742 33746
subst 33720 33721 33516 33722 33747
refl 584
law 33749
subst 33719 583 33516 33748 33750
subst 33515 33683 33518 33717 33751
subst 33515 33518 33511 33682 33752
subst 33514 584 33511 33753 33750
+ 33510 51
+ 7299 2187
+ 33524 33756
+ 33757 51
= 33758 1
+ 51 33509
+ 33508 33760
+ 33524 246
+ 51 33533
= 33762 33763
* 17 32301
+ 33765 8
+ 33765 1
+ 5 33767
= 33766 33768
all 33769
spec 34 33508 4045
spec 33770 51 33771
spec 33764 33509 33772
+ 33509 51
+ 33508 33774
+ 33756 51
+ 33524 33776
= 33777 33533
= 33776 1
+ 1379 33516
+ 7299 246
= 33781 33548
spec 33540 51 33541
spec 33782 6153 33783
+ 1379 33721
+ 7299 33724
= 33786 7301
refl 33785
law 33788
subst 33787 33721 33516 33722 33789
+ 33756 1
+ 7299 33565
= 33791 33792
+ 2182 5
+ 33794 1
= 33795 33537
all 33796
spec 23 1379 4045
spec 33797 6153 33798
spec 33793 51 33799
subst 33779 33785 33780 33790 33800
subst 33779 33780 33760 33784 33801
refl 33775
law 33803
subst 33778 33774 33760 33802 33804
+ 33757 1
+ 33524 33791
= 33806 33807
+ 33765 5
+ 33809 1
= 33810 33766
all 33811
spec 23 33508 4045
spec 33812 33509 33813
spec 33808 51 33814
subst 33759 33775 33761 33805 33815
subst 33759 33761 33511 33773 33816
s 33510
= 1 33758
+ 33510 0
s 33820
+ 33757 0
s 33822
= 33823 208
add0 33510
law 33825
refl 33821
law 33827
subst 33824 33820 33510 33826 33828
addS 33510 0
law 33830
subst 33759 33821 33818 33829 33831
refl 33755
law 33833
subst 33819 33755 33818 33832 33834
= 33505 208
= 33504 1
* 1 6153
+ 33838 5
+ 1 33839
* 17 33840
+ 21197 17
+ 5 33842
* 127 33843
= 33844 1
* 17 33839
+ 70 33846
* 127 33842
+ 163 33848
= 33849 1
+ 1379 33846
+ 7299 33848
= 33852 7301
= 33848 1
* 17 33838
+ 33855 69
* 127 21197
+ 33857 529
= 33858 1
+ 33508 69
+ 33524 529
= 33861 33533
refl 33860
law 33863
subst 33862 69 6153 21706 33864
+ 1 529
= 33858 33866
= 33857 1
* 17 6153
* 1 33869
* 5 32939
= 33871 59
= 32939 1
* 6153 17
spec 24073 17 24074
* 69 17
= 32945 1058
refl 33876
law 33878
subst 33877 69 6153 21706 33879
= 1 32945
spec 24082 17 24083
subst 33881 33876 33869 33882 33879
subst 33873 33876 33874 33880 33883
subst 33873 33874 33507 33875 33884
refl 33870
law 33886
subst 33872 33869 33507 33885 33887
* 1379 6153
spec 22177 6153 22178
* 70 6153
* 163 2187
= 33892 21200
refl 33891
law 33894
subst 33893 70 1379 7313 33895
= 1 33892
spec 21217 6153 22189
subst 33897 33891 33855 33898 33895
subst 33868 33891 33889 33896 33899
subst 33868 33889 33870 33890 33900
subst 33868 33870 33508 33888 33901
refl 33856
law 33903
subst 33867 33855 33508 33902 33904
subst 33859 33860 33522 33865 33905
+ 21197 1
* 127 33907
+ 33857 450
= 33908 33909
spec 32488 33838 32489
spec 33910 5 33911
subst 33854 33856 33522 33906 33912
refl 33851
law 33914
subst 33853 33846 33522 33913 33915
+ 1 33848
= 33849 33917
refl 33847
law 33919
subst 33918 70 1379 7313 33920
subst 33850 33851 33528 33916 33921
spec 32488 1 32489
spec 31726 33839 33923
subst 33845 33847 33528 33922 33924
subst 33845 33528 33510 33543 33925
= 33504 450
= 33503 1
+ 33839 1
+ 33842 5
= 33930 1
+ 33838 13
+ 21197 8
+ 5 33907
= 33933 33934
* 17 13432
+ 33936 8
+ 33936 1
+ 5 33938
= 33937 33939
all 33940
spec 34 33838 4045
spec 33941 1 33942
spec 33935 5 33943
+ 33838 8
+ 21197 18
= 33946 33907
refl 33945
law 33948
subst 33947 8 13 24770 33949
+ 33842 1
+ 21197 25
= 33951 33952
+ 33936 5
+ 33954 1
= 33955 33937
all 33956
spec 23 33838 4045
spec 33957 5 33958
spec 33953 1 33959
subst 33931 33945 33932 33950 33960
subst 33931 33932 33840 33944 33961
= 33503 13
= 33502 1
* 5 33517
* 17 26230
= 33966 1
+ 5 33838
spec 7241 33838 7242
* 5 1379
+ 7421 33970
* 17 7299
+ 21731 33972
= 33973 1
+ 5 33970
+ 17 33972
= 33976 25
= 33972 1
* 64 17
spec 6156 17 6158
* 59 17
* 69 127
= 33982 1058
refl 33981
law 33984
subst 33983 59 64 6164 33985
= 1 33982
spec 84 17 21220
subst 33987 33981 33970 33988 33985
subst 33978 33981 33979 33986 33989
subst 33978 33979 33838 33980 33990
refl 33975
law 33992
subst 33977 33970 33838 33991 33993
+ 1 33972
= 33973 33995
refl 33971
law 33997
subst 33996 7421 5 14528 33998
subst 33974 33975 33968 33994 33999
spec 31742 1379 31743
subst 33967 33971 33968 34000 34001
subst 33967 33968 33839 33969 34002
= 33502 70
refl 579
law 34005
subst 34004 578 33517 33714 34006
subst 33964 33965 33839 34003 34007
refl 580
law 34009
subst 33963 579 33839 34008 34010
subst 33928 33929 33840 33962 34011
refl 581
law 34013
subst 33927 580 33840 34012 34014
subst 33837 33841 33510 33926 34015
refl 582
law 34017
subst 33836 581 33510 34016 34018
subst 33506 33818 33755 33835 34019
subst 33506 33755 33511 33817 34020
subst 33506 33511 584 33754 34021
gen 34022
gen 34023
gen 34024
mp 588 33501 34025
intro 34026
* 9804 5
* 29939 1
s 34029
= 34028 34030
imp 34031 89
all 34032
imp 34033 89
imp 34034 89
all 34035
imp 34036 89
= 58 261
imp 34038 89
all 34039
spec 30583 208 4045
spec 250 1 4045
mp 250 34041 34042
spec 22340 127 22341
+ 208 5
= 34045 17
spec 597 5 4045
+ 6 17
= 34048 1
+ 51 13
+ 183 5
= 1 34051
= 34051 1
+ 7218 5
= 34054 1
+ 51 18
= 34056 246
refl 14114
law 34058
subst 34057 8 13 24770 34059
+ 7218 1
= 34061 7159
spec 14116 5 14117
spec 34062 1 34063
subst 34055 14114 34050 34060 34064
= 34051 13
refl 7
law 34067
subst 34066 6 7216 7262 34068
subst 34053 14113 34050 34065 34069
subst 34052 7 34050 34070 34068
+ 246 5
spec 14115 5 15287
= 34048 42
refl 34045
law 34075
subst 34074 208 246 15012 34076
subst 34049 34072 34050 34073 34077
subst 34049 34050 7 34071 34078
subst 34049 7 17 4045 34079
mp 34046 34047 34080
intro 34081
mp 599 34044 34082
mp 3835 34083 4045
mp 2027 34043 34084
* 30722 5
s 33424
= 34086 34087
imp 34088 89
all 34089
imp 34090 89
imp 34091 89
all 34092
imp 34093 89
* 9804 1
* 9803 9803
* 9803 34096
s 34097
= 34095 34098
imp 34099 89
all 34100
= 246 9803
imp 34102 89
all 34103
imp 34104 89
spec 527 556 4045
spec 8773 261 8774
mp 8763 34107 8776
mp 17604 34108 4045
mp 34105 34106 34109
* 262 777
s 34111
* 34112 5
s 33409
= 34113 34114
imp 34115 89
all 34116
imp 34117 89
imp 34118 89
all 34119
imp 34120 89
* 259 30721
* 7745 34122
+ 34123 5
* 30722 34124
= 34125 34087
imp 34126 89
all 34127
imp 34128 89
* 282 9803
* 6782 34130
+ 34131 1
spec 34119 34132 4045
* 9804 34132
* 29939 34131
s 34135
= 34134 34136
spec 34127 34131 4045
= 34125 1
* 9804 34131
+ 34140 34095
* 30722 34123
+ 34142 34086
= 34143 1
+ 34140 34098
* 30721 30721
* 30721 34146
s 34147
+ 34142 34148
= 34149 1
* 674 34131
s 34151
+ 34140 34152
* 29877 34123
s 34154
+ 34142 34155
= 34156 1
+ 9804 674
* 34158 34131
s 34159
+ 30722 29877
* 34161 34123
s 34162
* 1 34123
s 34164
= 34163 34165
= 1 29968
= 29968 1
+ 282 183
* 34169 673
s 34170
+ 259 282
* 34172 680
s 34173
= 34174 1
+ 9803 674
s 34176
= 1 34161
+ 30722 1
+ 30721 1
s 34180
= 34179 34181
spec 11 9803 4045
spec 34182 674 34183
refl 34158
law 34185
subst 34178 34158 34177 34184 34186
= 34174 208
* 34172 1
+ 270 287
= 34189 34190
+ 262 5
* 34192 1
+ 8645 59
= 34193 34194
all 34195
spec 80 282 4045
spec 34196 183 34197
spec 34191 673 34198
refl 34171
law 34200
subst 34188 34170 34176 34199 34201
subst 34175 34177 34158 34187 34202
s 23955
= 29968 34204
+ 282 17
s 34206
= 1 34172
addS 282 17
law 34209
refl 34169
law 34211
subst 34208 34169 34207 34210 34212
= 262 208
+ 259 127
= 1 34215
refl 34206
law 34217
subst 34216 34206 142 4045 34218
refl 259
law 34220
subst 34214 142 34206 34219 34221
subst 31869 34207 34169 34213 34222
refl 29939
law 34224
subst 34205 259 34169 34223 34225
subst 34168 34171 34158 34203 34226
subst 34167 29939 34158 34227 34225
refl 34160
law 34229
subst 34166 34158 29939 34228 34230
+ 34140 34151
s 34232
+ 34142 34154
s 34234
= 34235 208
= 1 34162
* 34161 1
* 30722 1
* 29877 1
+ 34239 34240
= 34238 34241
+ 34112 5
* 34243 1
* 34112 1
+ 34245 59
= 34244 34246
all 34247
spec 80 9804 4045
spec 34248 674 34249
spec 34242 34131 34250
refl 34159
law 34252
subst 34237 34159 34232 34251 34253
refl 34233
law 34255
subst 34236 34232 34159 34254 34256
addS 34140 34151
law 34258
subst 34157 34233 34160 34257 34259
subst 34157 34160 34136 34231 34260
+ 34142 208
= 34149 34262
= 1 34154
= 34154 1
* 183 6782
* 673 34130
* 34266 34267
* 680 34122
* 1 34269
= 34270 34147
* 282 7745
= 1 34272
= 34272 1
* 282 3335
* 259 9556
= 34276 270
refl 34275
law 34278
subst 34277 3335 673 4045 34279
+ 21197 7299
+ 6153 34281
+ 5 34282
= 1 34276
= 34276 1
+ 5 6153
* 7156 34286
* 7355 32283
= 34288 1
+ 34286 34281
+ 32283 1
+ 17 33565
= 34291 34292
spec 7184 6153 7185
spec 34293 34281 34294
* 51 34286
* 127 34286
+ 34296 34297
* 51 32283
* 142 32283
+ 34299 34300
= 34301 1
+ 34286 34297
+ 32283 34300
= 34304 34291
= 34300 1
+ 7299 21197
spec 26236 21197 26237
* 127 6153
+ 163 34309
* 142 2187
+ 161 34311
= 34312 1
+ 7299 34309
+ 2182 34311
= 34315 26234
= 34311 1
* 5 529
* 17 2059
= 34319 70
refl 34318
law 34321
subst 34320 529 2187 21235 34322
* 7299 17
spec 21271 17 21272
* 163 17
* 161 127
= 34327 1058
refl 34326
law 34329
subst 34328 163 7299 26240 34330
= 1 34327
spec 28085 17 28086
subst 34332 34326 34309 34333 34330
subst 34317 34326 34324 34331 34334
subst 34317 34324 34318 34325 34335
subst 34317 34318 21197 34323 34336
refl 34314
law 34338
subst 34316 34309 21197 34337 34339
+ 1 34311
= 34312 34341
refl 34310
law 34343
subst 34342 163 7299 26240 34344
subst 34313 34314 34307 34340 34345
* 142 25
+ 161 1428
= 34347 34348
* 261 8
+ 1933 1283
= 34350 34351
all 34352
spec 74 127 4045
spec 34353 5 34354
spec 34349 6153 34355
subst 34306 34310 34307 34346 34356
subst 34306 34307 34281 34308 34357
refl 34303
law 34359
subst 34305 34297 34281 34358 34360
+ 1 34300
= 34301 34362
= 34299 1
* 51 6153
+ 379 34365
+ 8895 33016
= 34367 1
+ 5 34365
+ 17 33016
= 34370 25
spec 56 6153 4045
refl 34369
law 34373
subst 34371 34365 6153 34372 34374
+ 1 33016
= 34367 34376
refl 34366
law 34378
subst 34377 379 5 11049 34379
subst 34368 34369 34286 34375 34380
spec 33036 6153 33037
subst 34364 34366 34286 34381 34382
refl 34298
law 34384
subst 34363 34296 34286 34383 34385
subst 34302 34303 34290 34361 34386
spec 26396 34286 26397
subst 34289 34298 34290 34387 34388
subst 34289 34290 34283 34295 34389
* 7156 3335
* 7355 9556
= 34392 26394
= 9556 1
* 7218 5
* 7156 17
= 34396 1
+ 379 69
+ 8895 529
= 34399 1
+ 5 69
+ 17 529
= 34402 25
refl 34401
law 34404
subst 34403 69 6153 21706 34405
= 34399 33866
refl 34398
law 34408
subst 34407 379 5 11049 34409
subst 34400 34401 34286 34406 34410
= 33110 33113
spec 7346 17 7347
spec 34412 5 34413
subst 34397 34398 34286 34411 34414
= 9556 1379
refl 3335
law 34417
subst 34416 183 7218 28784 34418
subst 34394 34395 34286 34415 34419
refl 34391
law 34421
subst 34393 3335 34286 34420 34422
* 1 9556
= 34276 34424
subst 34425 282 7156 26417 34279
subst 34285 34391 34287 34423 34426
subst 34285 34287 34283 34390 34427
subst 34284 34275 34283 34428 34279
* 7218 26373
+ 17 2182
* 7156 34431
= 34432 1
+ 6153 21197
+ 26373 34434
+ 2187 33936
+ 34431 34436
= 34437 1
+ 7299 34434
+ 5 34439
+ 2182 34436
+ 17 34441
= 34442 25
= 34441 1
+ 6153 34307
+ 2182 33936
+ 2187 34446
= 34447 33565
refl 34445
law 34449
subst 34448 34307 34281 34308 34450
+ 2182 33565
+ 2187 26234
= 34452 34453
+ 884 8
+ 884 1
+ 5 34456
= 34455 34457
all 34458
spec 34 7299 4045
spec 34459 6153 34460
spec 34454 21197 34461
subst 34444 34445 34282 34451 34462
refl 34440
law 34464
subst 34443 34439 34282 34463 34465
+ 34431 1
+ 17 26234
= 34467 34468
spec 7184 7299 7185
spec 34469 34434 34470
subst 34438 34440 34283 34466 34471
* 51 26373
* 17 26373
+ 34473 34474
* 51 34431
* 127 34431
+ 34476 34477
= 34478 1
+ 26373 34474
+ 34431 34477
= 34481 34467
= 34477 1
+ 69 33972
* 127 2182
+ 529 34485
= 34486 1
+ 6153 33972
+ 2187 34485
= 34489 33565
= 34485 1
* 6153 127
spec 24073 127 24074
* 529 142
= 34494 7274
refl 33982
law 34496
subst 34495 69 6153 21706 34497
= 1 34494
spec 24082 127 24083
subst 34499 33982 33972 34500 34497
subst 34491 33982 34492 34498 34501
subst 34491 34492 21197 34493 34502
refl 34488
law 34504
subst 34490 33972 21197 34503 34505
+ 1 34485
= 34486 34507
refl 34484
law 34509
subst 34508 69 6153 21706 34510
subst 34487 34488 34434 34506 34511
* 127 25
+ 529 450
= 34513 34514
spec 32488 5 32489
spec 34515 7299 34516
subst 34483 34484 34434 34512 34517
refl 34480
law 34519
subst 34482 34474 34434 34518 34520
+ 1 34477
= 34478 34522
= 34476 1
+ 379 33654
* 51 2182
+ 8895 34526
= 34527 1
+ 5 33654
+ 17 34526
= 34530 25
spec 56 7299 4045
refl 34529
law 34533
subst 34531 33654 7299 34532 34534
+ 1 34526
= 34527 34536
refl 34525
law 34538
subst 34537 379 5 11049 34539
subst 34528 34529 26373 34535 34540
spec 33036 7299 33037
subst 34524 34525 26373 34541 34542
refl 34475
law 34544
subst 34523 34473 26373 34543 34545
subst 34479 34480 34435 34521 34546
spec 34412 26373 34413
subst 34433 34475 34435 34547 34548
subst 34433 34435 34283 34472 34549
* 7218 6782
* 7156 7745
= 34552 33110
refl 34551
law 34554
subst 34553 6782 26373 26421 34555
* 1 7745
= 34272 34557
refl 34266
law 34559
subst 34558 183 7218 28784 34560
subst 34274 34551 34430 34556 34561
subst 34274 34430 34283 34550 34562
subst 34274 34283 34275 34429 34563
subst 34274 34275 9803 34280 34564
subst 34273 34266 9803 34565 34560
* 30721 1
= 34567 34147
= 1 34269
= 34269 1
* 673 282
* 34571 9803
* 680 259
* 34573 30721
* 1 30721
= 34574 34575
spec 23956 282 23957
refl 34572
law 34578
subst 34576 34571 9803 34577 34579
= 1 34574
* 34573 1
* 680 270
= 34582 34583
spec 23979 282 23980
spec 34584 9803 34585
subst 34581 34572 34267 34586 34579
subst 34570 34572 34096 34580 34587
refl 34267
law 34589
subst 34569 34267 34096 34588 34590
refl 34097
law 34592
subst 34568 34096 34267 34591 34593
subst 34271 9803 34266 34566 34594
* 7745 1
* 29877 34596
* 34272 2320
= 34597 34598
* 29923 59
* 267 11415
= 34600 34601
all 34602
* 7763 59
* 1031 70
= 34604 34605
all 34606
all 34607
spec 535 183 4045
spec 34608 673 34609
spec 34603 6782 34610
spec 34599 34130 34611
subst 34265 34268 34097 34595 34612
refl 34151
law 34614
subst 34264 34151 34097 34613 34615
refl 34145
law 34617
subst 34263 34097 34151 34616 34618
subst 34150 34153 34136 34261 34619
+ 34142 1
= 34143 34621
refl 34141
law 34623
subst 34622 34095 34098 4045 34624
subst 34144 34145 34136 34620 34625
+ 34123 1
* 30722 34627
+ 34142 34239
= 34628 34629
* 34112 8
+ 34113 34245
= 34631 34632
all 34633
spec 74 9804 4045
spec 34634 34131 34635
spec 34630 1 34636
subst 34139 34141 34136 34626 34637
mp 34137 34138 34638
intro 34639
mp 34129 34133 34640
intro 34641
mp 34121 4045 34642
intro 34643
gen 34644
mp 34101 34110 34645
intro 34646
dne 34647
mp 34094 4045 34648
intro 34649
gen 34650
mp 34040 34085 34651
intro 34652
dne 34653
mp 34037 4045 34654
intro 34655
gen 34656
mp 254 4045 34657
intro 34658
dne 34659
intro 34660
intro 34661
intro 34662
intro 34663
gen 34664
gen 34665
gen 34666
gen 34667
mp 577 34027 34668
intro 34669
* 2059 69
= 34671 1
* 127 83
* 127 69
* 142 34674
= 34675 1
* 127 6155
* 161 163
= 1 34678
spec 28085 70 28086
refl 531
law 34681
subst 34679 531 34677 34680 34682
= 34675 1428
= 34674 1
* 17 163
= 1 34686
= 34686 1
= 34686 70
refl 6155
law 34690
subst 34689 70 1379 7313 34691
subst 34688 33970 33838 33991 34692
subst 34687 6155 33838 34693 34691
* 17 64
= 34309 1
= 34318 59
refl 2416
law 34698
subst 34697 69 6153 21706 34699
* 1379 5
spec 22177 5 22178
* 70 5
= 34326 1379
refl 34703
law 34705
subst 34704 70 1379 7313 34706
= 1 34326
spec 21217 5 22189
subst 34708 34703 34695 34709 34706
subst 34696 34703 34701 34707 34710
subst 34696 34701 2416 34702 34711
subst 34696 2416 33838 34700 34712
= 34674 450
refl 83
law 34715
subst 34714 59 64 6164 34716
subst 34685 34695 33838 34713 34717
subst 34685 33838 6155 34694 34718
refl 34673
law 34720
subst 34684 83 6155 34719 34721
subst 34676 34677 531 34683 34722
spec 32953 59 32954
subst 34672 34673 531 34723 34724
gen 34725
gen 34726
gen 34727
gen 34728
mp 536 34670 34729
intro 34730
* 17 3118
s 34732
= 3454 34733
imp 34734 89
all 34735
imp 34736 89
s 59
* 6 34738
= 34739 522
spec 34735 34738 4045
s 64
* 208 34742
* 1 14348
s 34744
= 34743 34745
* 6 5
s 34747
* 10047 34748
= 34749 1
+ 14348 34744
+ 14348 34751
+ 14348 34752
+ 1 34753
+ 1 34754
+ 1 34755
+ 51 34756
+ 51 34757
* 208 14808
s 34759
* 6 3044
s 34761
= 1 34762
= 34762 1
+ 34757 51
+ 520 521
+ 520 34766
+ 520 34767
+ 5 34768
+ 5 34769
+ 5 34770
+ 51 34771
+ 34772 51
= 34773 1
+ 34756 51
+ 51 34775
+ 34771 51
+ 51 34777
= 34778 246
= 34777 1
+ 51 34755
+ 1 34781
spec 33066 34755 33068
+ 34755 51
+ 1 34784
+ 34770 51
+ 5 34786
= 34787 8
= 34786 1
+ 51 34754
+ 1 34790
spec 33066 34754 33068
+ 34754 51
+ 1 34793
+ 34769 51
+ 5 34795
= 34796 8
= 34795 1
+ 51 34753
+ 1 34799
spec 33066 34753 33068
+ 34753 51
+ 1 34802
+ 34768 51
+ 5 34804
= 34805 8
= 34804 1
+ 51 34752
+ 14348 34808
+ 520 246
= 34810 15389
spec 15380 51 15381
spec 34811 34752 34812
+ 34752 51
+ 14348 34814
+ 34767 51
+ 520 34816
= 34817 3050
= 34816 1
+ 51 34751
+ 14348 34820
spec 34811 34751 34812
+ 34751 51
+ 14348 34823
+ 34766 51
+ 520 34825
= 34826 3050
= 34825 1
+ 51 34744
+ 14348 34829
spec 34811 34744 34812
+ 34744 51
+ 14348 34832
+ 521 51
+ 520 34834
= 34835 3050
+ 521 1
+ 1 521
= 34837 34838
spec 15 34744 4045
spec 34839 51 34840
refl 34833
law 34842
subst 34836 34832 34829 34841 34843
+ 34766 1
+ 520 34837
= 34845 34846
+ 3118 5
+ 34848 1
= 34849 15377
all 34850
spec 23 14348 4045
spec 34851 34744 34852
spec 34847 51 34853
subst 34828 34833 34830 34844 34854
subst 34828 34830 34820 34831 34855
refl 34824
law 34857
subst 34827 34823 34820 34856 34858
+ 34767 1
+ 520 34845
= 34860 34861
spec 34851 34751 34852
spec 34862 51 34863
subst 34819 34824 34821 34859 34864
subst 34819 34821 34808 34822 34865
refl 34815
law 34867
subst 34818 34814 34808 34866 34868
+ 34768 1
+ 520 34860
= 34870 34871
spec 34851 34752 34852
spec 34872 51 34873
subst 34807 34815 34809 34869 34874
subst 34807 34809 34799 34813 34875
refl 34803
law 34877
subst 34806 34802 34799 34876 34878
+ 34769 1
+ 5 34870
= 34880 34881
spec 22 34753 31662
spec 34882 51 34883
subst 34798 34803 34800 34879 34884
subst 34798 34800 34790 34801 34885
refl 34794
law 34887
subst 34797 34793 34790 34886 34888
+ 34770 1
+ 5 34880
= 34890 34891
spec 22 34754 31662
spec 34892 51 34893
subst 34789 34794 34791 34889 34894
subst 34789 34791 34781 34792 34895
refl 34785
law 34897
subst 34788 34784 34781 34896 34898
+ 34771 1
+ 5 34890
= 34900 34901
spec 22 34755 31662
spec 34902 51 34903
subst 34780 34785 34782 34899 34904
subst 34780 34782 34757 34783 34905
refl 34776
law 34907
subst 34779 34775 34757 34906 34908
+ 34772 1
+ 51 34900
= 34910 34911
spec 14116 34756 14117
spec 34912 51 34913
subst 34774 34776 34758 34909 34914
s 34757
= 1 34773
+ 34757 0
s 34918
+ 34772 0
s 34920
= 34921 208
add0 34757
law 34923
refl 34919
law 34925
subst 34922 34918 34757 34924 34926
addS 34757 0
law 34928
subst 34774 34919 34916 34927 34929
refl 34765
law 34931
subst 34917 34765 34916 34930 34932
= 34762 208
= 34761 1
* 246 15281
+ 5 520
+ 5 34937
+ 51 34938
* 7216 34939
= 34940 1
+ 1 34752
+ 15281 34942
+ 5 34767
+ 34939 34944
= 34945 1
+ 15280 34942
+ 51 34947
+ 34938 34944
+ 51 34949
= 34950 246
= 34949 1
+ 15279 34942
+ 1 34953
+ 34937 34944
+ 5 34955
= 34956 8
= 34955 1
+ 14348 34942
+ 1 34959
+ 520 34944
+ 5 34961
= 34962 8
spec 15376 34752 15382
refl 34960
law 34965
subst 34963 34959 34754 34964 34966
+ 34937 1
= 34968 15375
spec 22 14348 31662
spec 34969 34942 34970
subst 34958 34960 34755 34967 34971
refl 34954
law 34973
subst 34957 34953 34755 34972 34974
+ 34938 1
+ 5 34968
= 34976 34977
spec 22 15279 31662
spec 34978 34942 34979
subst 34952 34954 34756 34975 34980
refl 34948
law 34982
subst 34951 34947 34756 34981 34983
+ 34939 1
+ 51 34976
= 34985 34986
spec 14116 15280 14117
spec 34987 34942 34988
subst 34946 34948 34757 34984 34989
* 51 15281
* 1 15281
+ 34991 34992
* 51 34939
* 5 34939
+ 34994 34995
= 34996 1
+ 15281 34992
+ 34939 34995
= 34999 34985
= 34995 1
* 1 15280
+ 52 35002
* 5 34938
+ 7421 35004
= 35005 1
+ 1 35002
+ 5 35004
= 35008 8
= 35004 1
* 1 15279
+ 14348 35011
* 5 34937
+ 520 35013
= 35014 3050
* 5 8
+ 520 59
= 35016 35017
spec 73 1 7431
spec 35018 14348 35019
refl 35012
law 35021
subst 35015 35011 34751 35020 35022
spec 35018 15279 35019
subst 35010 35012 34752 35023 35024
refl 35007
law 35026
subst 35009 35002 34752 35025 35027
+ 1 35004
= 35005 35029
refl 35003
law 35031
subst 35030 52 1 7439 35032
subst 35006 35007 34942 35028 35033
spec 7446 15280 7447
subst 35001 35003 34942 35034 35035
refl 34998
law 35037
subst 35000 34992 34942 35036 35038
+ 1 34995
= 34996 35040
= 34994 1
* 51 15280
+ 3030 35043
* 51 34938
+ 3030 35045
= 35046 1
+ 51 35043
+ 51 35045
= 35049 246
= 35045 1
* 51 15279
+ 55 35052
* 51 34937
+ 379 35054
= 35055 1
+ 1 35052
+ 5 35054
= 35058 8
= 35054 1
* 51 14348
+ 55 35061
* 51 520
+ 379 35063
= 35064 1
+ 1 35061
+ 5 35063
= 35067 8
spec 56 14348 4045
refl 35066
law 35070
subst 35068 35061 14348 35069 35071
+ 1 35063
= 35064 35073
refl 35062
law 35075
subst 35074 55 1 7335 35076
subst 35065 35066 15279 35072 35077
spec 14145 1 14146
spec 14144 14348 35079
subst 35060 35062 15279 35078 35080
refl 35057
law 35082
subst 35059 35052 15279 35081 35083
+ 1 35054
= 35055 35085
refl 35053
law 35087
subst 35086 55 1 7335 35088
subst 35056 35057 15280 35084 35089
spec 14144 15279 35079
subst 35051 35053 15280 35090 35091
refl 35048
law 35093
subst 35050 35043 15280 35092 35094
+ 1 35045
= 35046 35096
refl 35044
law 35098
subst 35097 3030 51 10480 35099
subst 35047 35048 15281 35095 35100
spec 14141 15280 14147
subst 35042 35044 15281 35101 35102
refl 34993
law 35104
subst 35041 34991 15281 35103 35105
subst 34997 34998 34943 35039 35106
spec 7345 15281 15334
subst 34941 34993 34943 35107 35108
subst 34941 34943 34757 34990 35109
* 246 14808
* 7216 3044
= 35112 7343
refl 35111
law 35114
subst 35113 14808 15281 15350 35115
* 1 3044
= 34761 35117
refl 34759
law 35119
subst 35118 208 246 15012 35120
subst 34935 35111 34936 35116 35121
subst 34935 34936 34757 35110 35122
refl 34760
law 35124
subst 34934 34759 34757 35123 35125
subst 34764 34916 34765 34933 35126
subst 34764 34765 34758 34915 35127
subst 34763 34760 34758 35128 35125
+ 51 15279
* 14111 35130
+ 51 7216
+ 51 34937
* 35132 35133
= 35134 1
+ 1 34942
+ 51 35136
+ 35130 35137
+ 5 34944
+ 51 35139
+ 35133 35140
= 35141 1
+ 15279 35137
+ 51 35143
+ 34937 35140
+ 51 35145
= 35146 246
= 35145 1
+ 14348 35137
+ 1 35149
+ 520 35140
+ 5 35151
= 35152 8
= 35151 1
+ 14348 35136
+ 51 35155
+ 520 35139
+ 51 35157
= 35158 246
= 35157 1
spec 15376 34942 15382
subst 35160 34960 34755 34967 35161
refl 35156
law 35163
subst 35159 35155 34755 35162 35164
spec 34811 35136 34812
subst 35154 35156 34781 35165 35166
refl 35150
law 35168
subst 35153 35149 34781 35167 35169
spec 34969 35137 34970
subst 35148 35150 34782 35170 35171
subst 35148 34782 34757 34783 35172
refl 35144
law 35174
subst 35147 35143 34757 35173 35175
+ 35133 1
+ 51 34968
= 35177 35178
spec 14116 15279 14117
spec 35179 35137 35180
subst 35142 35144 34758 35176 35181
* 51 35130
* 246 35130
+ 35183 35184
* 51 35133
* 7216 35133
+ 35186 35187
= 35188 1
+ 35130 35184
+ 35133 35187
= 35191 35177
= 35187 1
+ 1 34751
+ 35130 35194
+ 5 34766
+ 35133 35196
= 35197 1
+ 15279 35194
+ 51 35199
+ 34937 35196
+ 51 35201
= 35202 246
= 35201 1
+ 14348 35194
+ 1 35205
+ 520 35196
+ 5 35207
= 35208 8
spec 15376 34751 15382
refl 35206
law 35211
subst 35209 35205 34942 35210 35212
spec 34969 35194 34970
subst 35204 35206 35136 35213 35214
refl 35200
law 35216
subst 35203 35199 35136 35215 35217
spec 35179 35194 35180
subst 35198 35200 35137 35218 35219
* 1 35130
+ 35183 35221
* 5 35133
+ 35186 35223
= 35224 1
+ 35130 35221
+ 35133 35223
= 35227 35177
= 35223 1
+ 52 35011
+ 7421 35013
= 35231 1
+ 1 35011
+ 5 35013
= 35234 8
refl 35233
law 35236
subst 35235 35011 34751 35020 35237
+ 1 35013
= 35231 35239
refl 35230
law 35241
subst 35240 52 1 7439 35242
subst 35232 35233 35194 35238 35243
spec 7446 15279 7447
subst 35229 35230 35194 35244 35245
refl 35226
law 35247
subst 35228 35221 35194 35246 35248
+ 1 35223
= 35224 35250
= 35186 1
+ 3030 35052
+ 3030 35054
= 35254 1
+ 51 35052
+ 51 35054
= 35257 246
refl 35256
law 35259
subst 35258 35052 15279 35081 35260
= 35254 35085
refl 35253
law 35263
subst 35262 3030 51 10480 35264
subst 35255 35256 35130 35261 35265
spec 14141 15279 14147
subst 35252 35253 35130 35266 35267
refl 35222
law 35269
subst 35251 35183 35130 35268 35270
subst 35225 35226 35195 35249 35271
spec 7345 35130 15334
subst 35193 35222 35195 35272 35273
subst 35193 35195 35137 35220 35274
refl 35190
law 35276
subst 35192 35184 35137 35275 35277
+ 1 35187
= 35188 35279
refl 35185
law 35281
subst 35280 35183 35130 35268 35282
subst 35189 35190 35138 35278 35283
* 35132 1
+ 55 7343
= 35285 35286
spec 7346 246 7347
spec 35287 35130 35288
subst 35135 35185 35138 35284 35289
subst 35135 35138 34758 35182 35290
* 208 1
s 35292
* 14111 35293
* 35132 34748
= 35295 35285
= 34748 1
+ 15279 51
+ 34937 51
= 35299 1
+ 1 15352
spec 33066 14348 33068
+ 1 15397
+ 5 15399
= 35304 8
refl 35303
law 35306
subst 35305 15397 15352 15398 35307
spec 34969 51 34970
subst 35300 35303 35301 35308 35309
subst 35300 35301 35130 35302 35310
s 15279
= 1 35299
+ 15279 0
s 35314
+ 34937 0
s 35316
= 35317 208
add0 15279
law 35319
refl 35315
law 35321
subst 35318 35314 15279 35320 35322
addS 15279 0
law 35324
subst 35300 35315 35312 35323 35325
refl 35298
law 35327
subst 35313 35298 35312 35326 35328
= 34748 208
= 34747 1
* 246 1
* 7216 5
= 35333 1
+ 55 14348
+ 379 520
= 35336 15301
refl 35335
law 35338
subst 35337 55 1 7335 35339
spec 7345 1 15334
subst 35334 35335 15279 35340 35341
= 34747 64
refl 35292
law 35344
subst 35343 208 246 15012 35345
subst 35331 35332 15279 35342 35346
refl 35293
law 35348
subst 35330 35292 15279 35347 35349
subst 35297 35312 35298 35329 35350
subst 35297 35298 35130 35311 35351
refl 35294
law 35353
subst 35296 35293 35130 35352 35354
* 1 34748
= 34749 35356
s 208
= 10047 1
+ 246 51
+ 7216 51
= 35361 1
+ 51 10507
+ 51 7240
= 35364 246
refl 35363
law 35366
subst 35365 10507 246 14989 35367
spec 14115 51 15287
subst 35362 35363 14111 35368 35369
s 246
= 1 35361
+ 246 0
s 35373
+ 7216 0
s 35375
= 35376 208
add0 246
law 35378
refl 35374
law 35380
subst 35377 35373 246 35379 35381
addS 246 0
law 35383
subst 35362 35374 35371 35382 35384
refl 35360
law 35386
subst 35372 35360 35371 35385 35387
= 10047 208
refl 35358
law 35390
subst 35389 208 246 15012 35391
subst 35359 35371 35360 35388 35392
subst 35359 35360 14111 35370 35393
* 35358 35293
refl 35395
law 35396
subst 35357 35358 14111 35394 35397
subst 34750 35294 35131 35355 35398
subst 34750 35131 34758 35291 35399
subst 34750 34758 34760 35129 35400
subst 34746 208 5 25268 35401
mp 34740 34741 35402
intro 35403
mp 34737 4045 35404
intro 35405
gen 35406
mp 211 25261 35407
intro 35408
dne 35409
intro 35410
gen 35411
mp 528 34731 35412
intro 35413
spec 213 1 4045
mp 207 35415 23447
intro 35416
gen 35417
mp 519 35414 35418
intro 35419
imp 337 89
all 35421
+ 631 5
= 35423 17
imp 35424 89
all 35425
imp 35426 89
imp 35427 89
imp 361 35428
imp 35429 89
imp 35430 89
all 35431
imp 35432 89
* 208 5
spec 505 35434 4045
spec 35433 17 35435
imp 15991 89
spec 15990 1 4045
= 35423 261
imp 35439 89
all 35440
imp 35441 89
imp 35442 89
imp 361 35443
imp 35444 89
imp 35445 369
* 557 1
+ 35447 5
= 35448 673
imp 35449 89
all 35450
imp 35451 89
imp 35452 89
imp 9521 35453
imp 35454 89
imp 35455 9530
all 35456
= 330 680
imp 35458 89
all 35459
imp 35460 89
imp 35461 89
imp 319 35462
imp 35463 89
imp 35464 16001
all 35465
all 35466
spec 510 127 4045
spec 35467 17 35468
spec 35457 5 35469
spec 35446 1 35470
mp 337 35471 4045
mp 328 35438 35472
intro 35473
mp 35437 4045 35474
intro 35475
gen 35476
mp 35422 35436 35477
intro 35478
dne 35479
gen 35480
gen 35481
gen 35482
mp 517 35420 35483
intro 35484
mp 319 4045 4045
intro 35486
intro 35487
mp 336 4045 35488
intro 35489
dne 35490
mp 319 4045 35491
mp 334 4045 4045
intro 35493
intro 35494
mp 336 4045 35495
intro 35496
dne 35497
spec 352 1 4045
+ 31183 17
= 35500 42
= 631 349
spec 66 315 4045
spec 35502 1 35503
refl 330
law 35505
subst 35501 329 320 35504 35506
= 1 35500
subst 35508 330 142 4045 35506
subst 8359 330 321 35507 35509
mp 322 35499 35510
intro 35511
mp 354 4045 35512
intro 35513
gen 35514
mp 333 35498 35515
intro 35516
dne 35517
mp 325 35492 35518
intro 35519
intro 35520
gen 35521
gen 35522
gen 35523
gen 35524
mp 511 35485 35525
intro 35526
= 300 183
imp 35528 89
all 35529
imp 35530 89
imp 35531 89
imp 299 35532
imp 35533 89
imp 35534 89
all 35535
imp 35536 89
imp 504 35537
all 35538
= 25269 0
imp 35540 89
all 35541
imp 35542 89
imp 35543 89
imp 10966 35544
imp 35545 89
imp 35546 89
all 35547
imp 35548 89
ind 504
+ 58 0
= 35551 0
imp 35552 89
all 35553
imp 35554 89
imp 35555 89
imp 250 35556
imp 35557 89
spec 35547 0 4045
mp 250 4045 34042
* 208 0
+ 35561 0
= 35562 0
spec 35553 0 4045
* 6 0
+ 35565 0
= 35566 1
mul0 208
law 35568
add0 35561
law 35570
subst 35567 35561 0 35569 35571
mp 35563 35564 35572
intro 35573
mp 35555 35560 35574
intro 35575
mp 35558 35559 35576
intro 35577
mp 35549 35550 35578
+ 270 5
= 35580 282
imp 35581 89
all 35582
imp 35583 89
imp 35584 89
imp 22332 35585
imp 35586 89
imp 35587 89
all 35588
imp 35589 89
mp 498 4045 4045
intro 35591
intro 35592
mp 500 4045 35593
intro 35594
dne 35595
+ 8645 5
= 35597 259
imp 35598 89
all 35599
imp 35600 89
imp 35601 89
imp 25295 35602
imp 35603 89
imp 35604 89
all 35605
imp 35606 89
= 6 282
imp 35608 89
= 9744 259
imp 35610 89
all 35611
imp 35612 89
+ 270 183
= 35614 282
imp 35615 89
all 35616
imp 35617 89
imp 35618 89
imp 35613 35619
imp 35620 89
spec 35605 6 4045
imp 7239 89
imp 35623 15204
imp 9006 35624
spec 225 6 4045
spec 35625 282 35626
mp 30493 35627 4045
mp 35609 35628 4045
mp 35613 4045 35629
+ 287 6
= 35631 183
spec 35616 1 4045
+ 267 183
= 35634 1
s 300
+ 267 17
s 35637
= 35638 208
refl 35636
law 35640
subst 35639 300 17 4045 35641
addS 287 5
law 35643
subst 35635 35636 183 35642 35644
mp 35632 35633 35645
intro 35646
mp 35618 35630 35647
intro 35648
mp 35621 35622 35649
intro 35650
mp 35607 4045 35651
intro 35652
+ 270 0
= 35654 282
imp 35655 89
all 35656
imp 35657 89
imp 35658 89
imp 8767 35659
imp 35660 89
spec 35605 0 4045
spec 250 127 4045
mp 8767 4045 35663
* 282 208
+ 35665 0
= 35666 183
spec 35656 208 4045
* 259 6
+ 35669 0
= 35670 1
+ 287 282
+ 267 259
= 35673 1
+ 64 1
+ 64 183
= 35675 35676
= 1 259
= 1 183
refl 6
law 35680
subst 35679 6 282 4045 35681
refl 282
law 35683
subst 35678 282 6 35682 35684
+ 58 6
refl 35686
law 35687
subst 35677 6 282 35685 35688
subst 35674 35631 183 35645 35689
mulS 282 1
law 35691
add0 35665
law 35693
subst 35671 35665 35672 35692 35694
subst 35671 35672 183 35690 35695
mp 35667 35668 35696
intro 35697
mp 35658 35664 35698
intro 35699
mp 35661 35662 35700
intro 35701
mp 35607 4045 35702
intro 35703
mp 35609 35653 35704
intro 35705
dne 35706
mp 35607 4045 35707
intro 35708
gen 35709
mp 497 35596 35710
intro 35711
dne 35712
intro 35713
mp 299 4045 4045
intro 35715
intro 35716
mp 500 4045 35717
intro 35718
dne 35719
mp 299 35714 35720
mp 35590 4045 35721
intro 35722
gen 35723
mp 503 4045 35724
intro 35725
dne 35726
intro 35727
gen 35728
mp 35539 35579 35729
gen 35730
mp 506 35527 35731
intro 35732
imp 15209 480
imp 441 35734
all 35735
imp 35736 484
imp 35737 89
imp 35738 89
imp 441 35739
imp 35740 89
imp 35741 89
all 35742
imp 35743 89
imp 492 35744
all 35745
imp 1822 480
imp 441 35747
all 35748
imp 35749 215
imp 35750 89
imp 35751 89
imp 441 35752
imp 35753 89
imp 35754 89
all 35755
imp 35756 89
ind 492
= 59 183
imp 35759 89
all 35760
imp 35761 89
imp 1822 35762
imp 441 35763
all 35764
imp 117 89
imp 35765 35766
imp 35767 89
imp 35768 89
imp 250 35769
imp 35770 89
spec 35755 208 4045
= 246 0
imp 35773 89
all 35774
imp 35775 89
spec 196 0 4045
spec 6487 1 6488
spec 6486 0 35778
mp 441 35779 4045
mp 1822 35780 4045
mp 35776 35777 35781
intro 35782
dne 35783
intro 35784
intro 35785
gen 35786
mp 35765 4045 35787
mp 117 35788 31078
intro 35789
mp 35768 35560 35790
intro 35791
mp 35771 35772 35792
intro 35793
mp 35757 35758 35794
= 8 259
imp 35796 89
all 35797
imp 35798 89
imp 35799 480
imp 441 35800
all 35801
imp 35802 14630
imp 35803 89
imp 35804 89
imp 441 35805
imp 35806 89
imp 35807 89
all 35808
imp 35809 89
* 5 183
= 246 35811
imp 35812 89
all 35813
imp 35814 89
* 17 282
= 59 35816
imp 35817 89
all 35818
imp 35819 89
imp 15209 35820
imp 441 35821
all 35822
= 128 35811
imp 35824 89
all 35825
imp 35826 89
imp 35827 89
imp 35823 35828
imp 35829 89
imp 35830 89
imp 35815 35831
imp 35832 89
spec 35808 15344 4045
spec 447 6 26529
mp 441 35835 4045
spec 250 5 4045
mp 23466 35836 35837
mp 35815 4045 35838
imp 35679 89
spec 21716 183 21718
imp 544 592
imp 441 35842
spec 35843 1 4045
mp 441 35844 4045
spec 463 17 22333
spec 224 183 15498
mp 15209 35847 4045
mp 35840 35848 4045
mp 299 35846 35849
mp 476 35845 35850
mp 480 35841 35851
mp 35820 4045 35852
intro 35853
= 64 35811
spec 35818 5 4045
= 1379 35816
subst 2585 1 183 4045 8558
* 1 282
= 287 35859
spec 66 183 4045
spec 35860 5 35861
subst 35857 183 1 35858 35862
mp 35855 35856 35863
intro 35864
mp 35820 4045 35865
intro 35866
mp 35840 35854 35867
intro 35868
dne 35869
intro 35870
intro 35871
gen 35872
mp 35823 4045 35873
= 8 35811
imp 35875 89
all 35876
imp 35877 89
spec 26714 1 26715
spec 31234 15344 35879
mp 136 35880 4045
spec 471 1 4045
spec 470 6 35882
mp 23466 35883 35837
mp 35878 35881 35884
mp 35827 35874 35885
intro 35886
mp 35830 35839 35887
intro 35888
mp 35833 35834 35889
intro 35890
intro 35891
mp 136 4045 4045
intro 35893
intro 35894
mp 485 4045 35895
intro 35896
dne 35897
mp 136 35892 35898
intro 35899
mp 483 4045 4045
intro 35901
intro 35902
mp 485 4045 35903
intro 35904
dne 35905
mp 483 35900 35906
intro 35907
mp 486 4045 4045
intro 35909
intro 35910
mp 488 4045 35911
intro 35912
dne 35913
mp 486 35908 35914
intro 35915
mp 488 4045 30459
intro 35917
dne 35918
mp 441 35916 35919
intro 35920
mp 489 35921 4045
mp 35810 4045 35922
intro 35923
gen 35924
mp 491 4045 35925
intro 35926
dne 35927
intro 35928
gen 35929
mp 35746 35795 35930
gen 35931
mp 494 35733 35932
intro 35933
+ 21731 1
= 35935 69
imp 35936 89
all 35937
imp 35938 89
= 25 21731
imp 35940 89
all 35941
imp 35942 89
= 128 32476
imp 35944 89
all 35945
imp 35946 89
+ 32476 1
= 35948 5
imp 35949 89
all 35950
imp 35951 89
imp 35952 136
imp 35947 35953
spec 31235 7421 31236
spec 35954 59 35955
= 5 7421
imp 2074 136
spec 125 5 4045
spec 35958 7421 35959
= 1 21731
refl 7421
law 35962
subst 35961 7421 5 14528 35963
mp 35957 35960 35964
mp 35943 35956 35965
= 35948 163
imp 35967 89
all 35968
imp 35969 89
imp 441 35970
imp 14694 35971
= 162 1965
imp 35973 89
all 35974
imp 35975 89
imp 123 35976
imp 14698 35977
all 35978
spec 14624 5 14625
spec 35979 51 35980
spec 35972 1 35981
mp 11096 35982 11151
mp 441 35983 4045
mp 35939 35966 35984
intro 35985
gen 35986
gen 35987
mp 472 35934 35988
intro 35989
+ 7244 1
= 35991 7240
imp 35992 89
all 35993
imp 35994 89
= 7380 18
imp 35996 89
all 35997
imp 35998 89
imp 35999 1329
all 36000
spec 181 5 4045
spec 36001 1 36002
spec 179 51 36003
= 184 7240
imp 36005 89
all 36006
imp 36007 89
= 35991 183
imp 36009 89
all 36010
imp 36011 89
+ 7168 1
= 36013 282
imp 36014 89
all 36015
imp 36016 89
= 36013 5
imp 36018 89
all 36019
imp 36020 89
imp 9006 36021
imp 36017 36022
+ 7170 1
= 36024 17
imp 36025 89
all 36026
imp 36027 89
= 36024 5
imp 36029 89
all 36030
imp 36031 89
imp 123 36032
imp 36028 36033
all 36034
spec 140 7240 4045
spec 36035 6 36036
spec 36023 10507 36037
= 7240 6
imp 7246 36021
spec 125 7240 4045
spec 36040 6 36041
subst 35679 6 7216 7262 35681
subst 7246 7216 6 36043 7243
mp 36039 36042 36044
mp 36012 36038 36045
= 7 7240
imp 36047 89
all 36048
imp 36049 89
spec 14460 10507 14461
mp 188 36051 4045
= 208 10507
spec 14983 10507 14984
subst 14990 10507 246 14989 15003
subst 14982 246 10507 36055 15012
mp 36053 36054 36056
mp 36050 36052 36057
mp 36008 36046 36058
mp 35995 36004 36059
intro 36060
gen 36061
gen 36062
mp 465 35990 36063
intro 36064
= 1428 529
imp 36066 89
all 36067
imp 36068 89
* 127 64
= 36070 69
spec 36067 64 4045
* 142 6153
= 36073 1
* 450 5
* 1965 17
= 36076 1379
refl 36075
law 36078
subst 36077 450 17 4045 36079
= 1 36076
spec 21255 5 21260
subst 36081 36075 36070 36082 36079
subst 36074 36075 69 36080 36083
mp 36071 36072 36084
intro 36085
mp 36069 4045 36086
intro 36087
gen 36088
mp 453 4045 36089
intro 36090
dne 36091
intro 36092
gen 36093
gen 36094
gen 36095
mp 462 36065 36096
intro 36097
+ 3030 1
= 36099 69
imp 36100 89
all 36101
imp 36102 89
= 36099 5
imp 36104 89
all 36105
imp 36106 89
imp 36107 441
imp 3034 36108
spec 6487 3030 6488
spec 36109 59 36110
= 51 3030
imp 13909 441
spec 125 51 4045
spec 36113 3030 36114
mp 36112 36115 15464
mp 3034 36111 36116
= 36099 163
imp 36118 89
all 36119
imp 36120 89
imp 441 36121
imp 654 36122
= 31281 1965
imp 36124 89
all 36125
imp 36126 89
imp 123 36127
imp 540 36128
all 36129
spec 31296 5 31297
spec 36130 51 36131
spec 36123 1 36132
mp 437 36133 4045
mp 441 36134 4045
mp 36103 36117 36135
intro 36136
intro 36137
gen 36138
gen 36139
mp 449 36098 36140
intro 36141
s 19520
+ 36143 1
= 36144 403
imp 36145 89
all 36146
imp 36147 89
+ 408 19520
= 51 36149
imp 36150 89
all 36151
imp 36152 89
imp 36153 89
imp 36148 36154
imp 36155 89
imp 10379 36156
imp 397 36157
all 36158
all 36159
imp 36160 10391
imp 36161 89
imp 36162 89
imp 10372 36163
imp 36164 89
imp 36165 89
all 36166
imp 36167 89
spec 430 51 4045
+ 26246 1
= 36170 10431
imp 36171 89
all 36172
imp 36173 89
+ 10436 7299
= 51 36175
imp 36176 89
all 36177
imp 36178 89
imp 36179 89
imp 36174 36180
imp 36181 89
imp 10429 36182
imp 397 36183
all 36184
all 36185
imp 36186 10449
imp 36187 89
imp 36188 89
imp 10414 36189
imp 36190 89
spec 36166 51 4045
mp 36186 4045 10553
mp 10414 36193 10525
intro 36194
mp 36188 10526 36195
intro 36196
mp 36191 36192 36197
intro 36198
mp 36168 36169 36199
intro 36200
gen 36201
mp 433 36142 36202
intro 36203
+ 631 17
= 36205 261
imp 36206 89
all 36207
imp 36208 89
imp 36209 89
imp 348 36210
imp 36211 89
+ 31321 127
= 36213 673
imp 36214 89
all 36215
imp 36216 89
imp 36217 89
imp 31164 36218
imp 36219 89
+ 31321 5
= 36221 673
imp 36222 89
all 36223
imp 36224 89
imp 36225 89
imp 16103 36226
imp 36227 89
imp 36228 2074
imp 36220 36229
+ 31333 17
= 36231 680
imp 36232 89
all 36233
imp 36234 89
imp 36235 89
imp 30588 36236
imp 36237 89
= 7 18361
imp 36239 89
all 36240
imp 36241 89
+ 31333 5
= 36243 680
imp 36244 89
all 36245
imp 36246 89
imp 36247 89
imp 36242 36248
imp 36249 89
imp 36250 119
imp 36238 36251
all 36252
= 288 777
imp 36254 89
all 36255
imp 36256 89
imp 36257 89
imp 286 36258
imp 36259 89
= 300 777
imp 36261 89
all 36262
imp 36263 89
imp 36264 89
imp 299 36265
imp 36266 89
imp 36267 119
imp 36260 36268
all 36269
all 36270
spec 312 142 4045
spec 36271 314 36272
spec 36253 5 36273
spec 36230 1 36274
imp 16112 36228
+ 31355 5
= 36277 680
imp 36278 89
all 36279
imp 36280 89
imp 36281 89
imp 679 36282
imp 36283 89
imp 689 36284
all 36285
= 777 321
imp 36287 89
all 36288
imp 36289 89
imp 36290 89
imp 319 36291
imp 36292 89
= 330 777
imp 36294 89
all 36295
imp 36296 89
imp 36297 89
imp 319 36298
imp 36299 89
imp 36293 36300
all 36301
all 36302
spec 341 142 4045
spec 36303 127 36304
spec 36286 17 36305
spec 36276 5 36306
mp 357 36307 4045
mp 36212 36275 36308
spec 36276 1 36306
mp 369 36310 4045
mp 35445 36309 36311
intro 36312
intro 36313
gen 36314
gen 36315
gen 36316
gen 36317
gen 36318
mp 376 36204 36319
intro 36320
mp 327 4045 35488
intro 36322
dne 36323
mp 319 4045 36324
spec 36207 1 4045
= 35500 1
subst 36327 321 142 31108 35507
mp 331 36326 36328
intro 36329
mp 36209 4045 36330
intro 36331
gen 36332
mp 324 31101 36333
intro 36334
dne 36335
mp 334 36325 36336
intro 36337
intro 36338
gen 36339
gen 36340
gen 36341
gen 36342
mp 342 36321 36343
intro 36344
imp 272 89
all 36346
= 268 35637
= 7173 24343
imp 36349 11008
spec 8377 17 8378
spec 36350 267 36351
+ 7763 142
= 36353 1
+ 8645 127
+ 7763 127
= 36355 36356
= 260 876
imp 36358 89
all 36359
imp 36360 89
+ 1031 127
= 36362 673
+ 8645 142
= 36364 673
imp 36365 219
imp 36363 36366
imp 36361 36367
= 3504 1296
imp 36369 89
all 36370
imp 36371 89
+ 1184 142
= 36373 680
* 876 1
+ 36375 261
= 36376 680
imp 36377 219
imp 36374 36378
imp 36372 36379
all 36380
= 4251 3658
imp 36382 89
all 36383
imp 36384 89
+ 1297 261
= 36386 777
* 1296 1
+ 36388 17
= 36389 777
imp 36390 219
imp 36387 36391
imp 36385 36392
all 36393
all 36394
+ 3659 127
= 36396 810
* 3658 1
+ 36398 17
= 36399 810
imp 36400 219
imp 36397 36401
imp 16527 36402
all 36403
all 36404
all 36405
all 23228
spec 280 261 4045
spec 36407 142 36408
spec 36406 17 36409
spec 36395 127 36410
spec 36381 1 36411
spec 36368 5 36412
mp 15694 36413 4045
mp 272 36414 4045
mp 269 36415 4045
mp 123 26637 36416
= 3504 876
imp 36418 89
all 36419
imp 36420 89
= 36353 673
= 36355 673
imp 36423 476
imp 36422 36424
imp 36421 36425
= 4251 1296
imp 36427 89
all 36428
imp 36429 89
+ 1184 261
= 36431 680
+ 36375 142
= 36433 680
imp 36434 219
imp 36432 36435
imp 36430 36436
all 36437
= 3484 3658
imp 36439 89
all 36440
imp 36441 89
+ 1297 673
= 36443 777
imp 36444 36391
imp 36442 36445
all 36446
all 36447
spec 36406 127 36409
spec 36448 17 36449
spec 36438 5 36450
spec 36426 1 36451
mp 266 36452 4045
mp 269 36453 4045
mp 272 36454 4045
mp 219 36417 36455
subst 1687 5 1 36456 4677
subst 2585 1 5 36457 8558
refl 35637
law 36459
subst 36357 5 1 36458 36460
= 1 36362
refl 271
law 36463
subst 36462 271 261 4045 36464
subst 8295 271 35637 36461 36465
subst 36354 261 35637 36466 4045
mp 36348 36352 36467
mp 8657 4045 36468
intro 36469
gen 36470
mp 36347 4045 36471
intro 36472
dne 36473
mp 37 4045 36474
intro 36475
gen 36476
mp 291 4045 36477
intro 36478
dne 36479
intro 36480
mp 304 4045 4045
intro 36482
intro 36483
mp 306 4045 36484
intro 36485
dne 36486
mp 304 36481 36487
intro 36488
mp 306 4045 35717
intro 36490
dne 36491
mp 299 36489 36492
intro 36493
mp 307 36494 4045
intro 36495
mp 292 4045 4045
intro 36497
intro 36498
mp 294 4045 36499
intro 36500
dne 36501
mp 292 36496 36502
intro 36503
intro 25311
intro 36505
mp 294 4045 36506
intro 36507
dne 36508
mp 286 36504 36509
intro 36510
mp 295 36511 4045
intro 36512
intro 36513
gen 36514
gen 36515
gen 36516
gen 36517
mp 313 36345 36518
intro 36519
s 36353
+ 36521 1
= 36522 36353
imp 36523 89
all 36524
imp 36525 89
spec 196 268 4045
+ 36362 1
= 36528 36353
imp 36529 89
all 36530
imp 36531 89
= 36522 36362
imp 36533 89
all 36534
imp 36535 89
+ 9174 261
s 36537
+ 36538 1
+ 14374 142
= 36539 36540
imp 36541 89
all 36542
imp 36543 89
+ 36540 1
= 36545 5
imp 36546 89
all 36547
imp 36548 89
= 36539 5
imp 36550 89
all 36551
imp 36552 89
imp 36549 36553
imp 36544 36554
* 1296 142
+ 36556 673
s 36557
+ 36558 1
= 36559 17
imp 36560 89
all 36561
imp 36562 89
= 36559 5
imp 36564 89
all 36565
imp 36566 89
imp 123 36567
imp 36563 36568
all 36569
s 268
spec 140 36571 4045
spec 36570 271 36572
spec 36555 268 36573
+ 7763 262
+ 36575 1
= 36576 36362
imp 36577 89
all 36578
imp 36579 89
= 36522 36575
imp 36581 89
all 36582
imp 36583 89
+ 9174 876
= 36539 36585
imp 36586 89
all 36587
imp 36588 89
+ 36585 1
= 36590 5
imp 36591 89
all 36592
imp 36593 89
imp 36594 36553
imp 36589 36595
spec 36570 35673 36572
spec 36596 271 36597
+ 7763 259
+ 36599 1
= 36600 36575
imp 36601 89
all 36602
imp 36603 89
= 36522 36599
imp 36605 89
all 36606
imp 36607 89
+ 9174 262
= 36539 36609
imp 36610 89
all 36611
imp 36612 89
+ 36609 1
= 36614 5
imp 36615 89
all 36616
imp 36617 89
imp 36618 36553
imp 36613 36619
+ 267 282
spec 36570 36621 36572
spec 36620 35673 36622
= 36571 36621
= 36521 1
imp 36625 36553
spec 125 36571 4045
spec 36626 36621 36627
= 1 36599
addS 267 127
law 36630
refl 36621
law 36632
subst 36629 36621 36571 36631 36633
mp 36624 36628 36634
mp 36608 36623 36635
= 14362 7763
imp 36637 89
all 36638
imp 36639 89
+ 9174 1
= 36641 9174
imp 36642 89
all 36643
imp 36644 89
+ 9174 5
= 36614 36646
imp 36647 89
all 36648
imp 36649 89
imp 4333 36650
imp 36645 36651
+ 36556 1
= 36653 36556
imp 36654 89
all 36655
imp 36656 89
+ 36556 17
+ 36658 1
+ 36556 5
= 36659 36660
imp 36661 89
all 36662
imp 36663 89
imp 123 36664
imp 36657 36665
all 36666
+ 10207 1
= 36668 127
imp 36669 89
all 36670
imp 36671 89
+ 10207 17
+ 36673 1
= 36674 150
imp 36675 89
all 36676
imp 36677 89
imp 123 36678
imp 36672 36679
all 36680
all 36681
spec 159 267 4045
spec 36682 267 36683
spec 36667 282 36684
spec 36652 259 36685
spec 107 267 4045
mp 36640 36686 36687
mp 266 36688 4045
mp 36604 36636 36689
mp 36584 36598 36690
+ 1031 1
= 36692 36362
imp 36693 89
all 36694
imp 36695 89
= 36576 1031
imp 36697 89
all 36698
imp 36699 89
= 36590 14374
imp 36701 89
all 36702
imp 36703 89
= 14375 5
imp 36705 89
all 36706
imp 36707 89
imp 36708 36594
imp 36704 36709
+ 36556 1296
+ 36711 1
= 36712 17
imp 36713 89
all 36714
imp 36715 89
= 36712 5
imp 36717 89
all 36718
imp 36719 89
imp 123 36720
imp 36716 36721
all 36722
spec 140 35673 4045
spec 36723 270 36724
spec 36710 271 36725
* 262 183
+ 36727 1
= 36728 1031
imp 36729 89
all 36730
imp 36731 89
= 36576 36727
imp 36733 89
all 36734
imp 36735 89
* 876 282
= 36590 36737
imp 36738 89
all 36739
imp 36740 89
+ 36737 1
= 36742 5
imp 36743 89
all 36744
imp 36745 89
imp 36746 36594
imp 36741 36747
spec 36723 35669 36724
spec 36748 270 36749
= 35673 35669
= 36575 1
imp 36752 36594
spec 125 35673 4045
spec 36753 35669 36754
= 1 36727
mulS 259 5
law 36757
refl 35669
law 36759
subst 36756 35669 35673 36758 36760
mp 36751 36755 36761
mp 36736 36750 36762
= 36742 1184
imp 36764 89
all 36765
imp 36766 89
imp 9006 36767
imp 9173 36768
= 3484 1296
imp 36770 89
all 36771
imp 36772 89
= 26449 1297
imp 36774 89
all 36775
imp 36776 89
imp 123 36777
imp 36773 36778
all 36779
* 3658 17
+ 36781 1
= 36782 163
imp 36783 89
all 36784
imp 36785 89
imp 123 36786
imp 16275 36787
all 36788
all 36789
spec 172 259 4045
spec 36790 259 36791
spec 36780 6 36792
spec 36769 1 36793
mp 9169 36794 9208
mp 201 36795 4045
mp 36732 36763 36796
mp 36700 36726 36797
= 271 271
spec 36694 17 4045
mp 36799 36800 36464
intro 36801
mp 36696 36798 36802
mp 36580 36691 36803
mp 36536 36574 36804
= 271 268
= 36362 1
imp 36807 36549
spec 125 271 4045
spec 36808 268 36809
= 1 36353
refl 268
law 36812
subst 36811 268 261 4045 36813
subst 36807 261 268 36814 4045
mp 36806 36810 36815
mp 36532 36805 36816
mp 36526 36527 36817
intro 36818
mp 201 36819 15432
intro 36820
dne 36821
intro 36822
intro 36823
intro 36824
gen 36825
gen 36826
gen 36827
gen 36828
gen 36829
gen 36830
mp 281 36520 36831
intro 36832
mp 219 15499 25027
spec 35958 1 35959
subst 2585 1 5 4045 8558
mp 119 36835 36836
mp 123 4045 36837
intro 36838
mp 2995 36834 36839
intro 36840
gen 36841
gen 36842
mp 258 36833 36843
intro 36844
gen 23472
mp 251 36845 36846
intro 36847
= 236 235
= 235 28053
imp 36850 16548
imp 3835 36851
= 28053 236
imp 36853 1610
imp 1329 36854
all 36855
spec 241 5 4045
spec 36856 17 36857
spec 36852 1 36858
mp 555 36859 14634
* 127 6
= 1 36861
refl 235
law 36863
subst 36862 235 236 4045 36864
mp 36849 36860 36865
subst 1687 5 17 36866 4677
mp 37 4045 36867
intro 36868
= 28053 235
imp 36870 8657
imp 147 36871
* 142 208
= 36873 236
imp 36874 22966
imp 4053 36875
all 36876
spec 241 17 4045
spec 36877 5 36878
spec 36872 1 36879
mp 132 36880 4045
mp 237 36881 4045
mp 37 4045 36882
intro 36883
mp 14629 36869 36884
intro 36885
dne 36886
intro 36887
gen 36888
gen 36889
gen 36890
mp 245 36848 36891
intro 36892
= 15344 0
= 142 143
= 1 26405
refl 22711
law 36897
subst 36896 22711 127 17363 36898
subst 36895 0 1 11164 36899
subst 5428 128 17 4045 36900
intro 36901
= 35675 0
= 32314 0
imp 36904 206
spec 233 64 4045
spec 36905 1 36906
+ 6153 5
= 36908 1
= 1 35811
mulS 1 5
law 36911
refl 15344
law 36913
subst 36910 15344 35675 36912 36914
subst 36909 15344 0 4045 36915
mp 36903 36907 36916
mp 206 36902 36917
intro 36918
+ 36861 15344
+ 36861 0
= 36920 36921
+ 1 35811
= 36923 10489
= 35811 0
imp 36924 36925
+ 1 35816
= 36927 13
= 35816 5
imp 36928 36929
all 36930
spec 46 15344 4045
spec 36931 0 36932
spec 36926 36861 36933
* 142 183
+ 36935 35811
= 36936 1
* 128 6
* 7321 183
= 36939 1
* 17 6
* 127 183
= 36942 1
+ 36935 0
= 1 36944
add0 36861
law 36946
refl 36921
law 36948
subst 36945 36921 36861 36947 36949
= 1 36935
refl 36861
law 36952
subst 36951 36861 36941 4045 36953
subst 36943 36861 36921 36950 36954
* 1 183
= 36939 36956
refl 36938
law 36958
subst 36957 128 17 4045 36959
subst 36940 36941 36921 36955 36960
+ 7299 127
+ 64 36962
+ 1 36963
= 1 36939
* 24343 7216
+ 5 142
* 36967 7218
= 36968 1
+ 1 64
+ 36970 36962
+ 34286 1
+ 5 32314
= 36972 36973
spec 22 64 31662
spec 36974 36962 36975
* 1 7216
* 127 7216
+ 36977 36978
* 5 7218
* 142 7218
+ 36980 36981
= 36982 1
+ 36970 36978
+ 34286 36981
= 36985 36972
= 36981 1
+ 127 7299
spec 7174 7299 7175
+ 32476 163
+ 21763 161
= 36991 1
+ 127 163
+ 142 161
= 36994 143
refl 36993
law 36996
subst 36995 163 7299 26240 36997
= 36991 26388
spec 53 127 4045
refl 36990
law 37001
subst 36999 32476 127 37000 37002
subst 36992 36993 36988 36998 37003
* 142 246
+ 21763 1428
= 37005 37006
spec 34353 51 34354
spec 37007 5 37008
subst 36987 36990 36988 37004 37009
subst 36987 36988 36962 36989 37010
refl 36984
law 37012
subst 36986 36978 36962 37011 37013
+ 1 36981
= 36982 37015
= 36980 1
+ 52 64
+ 7421 6153
+ 1 6153
= 37019 37020
refl 37018
law 37022
subst 37021 52 1 7439 37023
spec 7446 5 7447
subst 37017 37018 36970 37024 37025
refl 36979
law 37027
subst 37016 36977 36970 37026 37028
subst 36983 36984 36971 37014 37029
* 36967 1
+ 59 1428
= 37031 37032
spec 79 127 31783
spec 37033 7216 37034
subst 36969 36979 36971 37030 37035
subst 36969 36971 36964 36976 37036
* 24343 6
* 36967 183
= 37039 37031
refl 37038
law 37041
subst 37040 6 7216 7262 37042
spec 7174 1 7175
subst 36957 128 24343 37044 36959
subst 36940 37038 36966 37043 37045
subst 36940 36966 36964 37037 37046
subst 36965 36938 36964 37047 36959
+ 36962 36970
+ 2182 142
+ 37050 34286
= 37051 1
+ 64 127
+ 1 37053
+ 7299 37054
+ 6153 142
+ 5 37056
+ 2182 37057
= 37058 1
+ 7299 37053
+ 1 37060
+ 2182 37056
+ 5 37062
= 37063 8
+ 2182 32314
+ 6153 26234
= 37065 37066
spec 34459 64 34460
spec 37067 127 37068
refl 37061
law 37070
subst 37064 37060 36963 37069 37071
spec 34459 1 34460
spec 33539 37053 37073
subst 37059 37061 36964 37072 37074
+ 127 36970
+ 7299 37076
+ 142 34286
+ 2182 37078
= 37079 26234
= 37078 1
+ 127 64
+ 1 37082
+ 142 6153
+ 5 37084
= 37085 8
spec 7174 64 7175
refl 37083
law 37088
subst 37086 37082 37053 37087 37089
spec 7362 64 32094
subst 37081 37083 37054 37090 37091
refl 37077
law 37093
subst 37080 37076 37054 37092 37094
+ 37050 1
+ 2182 143
= 37096 37097
+ 884 5
+ 37099 1
= 37100 34455
all 37101
spec 23 7299 4045
spec 37102 127 37103
spec 37098 36970 37104
subst 37052 37077 37055 37095 37105
subst 37052 37055 36964 37075 37106
+ 36962 15344
+ 37050 35811
= 37109 37096
= 35811 1
= 35811 59
subst 37112 6 7216 7262 36914
subst 37111 36977 36970 37026 37113
refl 37108
law 37115
subst 37110 15344 36970 37114 37116
= 36936 36923
= 36935 1
= 36935 1428
subst 37120 6 7216 7262 36953
subst 37119 36978 36962 37011 37121
refl 36920
law 37123
subst 37118 36861 36962 37122 37124
subst 36937 37108 37049 37117 37125
subst 36937 37049 36964 37107 37126
subst 36937 36964 36938 37048 37127
subst 36937 36938 36921 36961 37128
mp 36922 36934 37129
mp 36894 36919 37130
mp 8657 4045 37131
intro 37132
gen 37133
mp 131 4045 37134
intro 37135
dne 37136
intro 37137
intro 37138
gen 37139
gen 37140
gen 37141
mp 242 36893 37142
intro 37143
+ 5 208
= 37145 0
= 208 0
imp 37146 37147
imp 232 37148
all 37149
= 10489 0
imp 37151 1468
ind 232
mp 37152 37153 23443
= 9 0
nz 8
law 37156
s 18
= 37158 1
+ 17 6
= 1 37160
addS 5 1
law 37162
refl 37145
law 37164
subst 37161 37145 9 37163 37165
subst 37159 37145 0 4045 37166
mp 37155 37157 37167
intro 37168
dne 37169
intro 37170
intro 37171
gen 37172
mp 37150 37154 37173
gen 37174
mp 234 37144 37175
intro 37176
spec 9015 1 9016
spec 10988 5 37178
spec 10028 1 10029
mp 123 37180 4045
mp 202 37181 4045
mp 201 37179 37182
mp 219 37183 4045
mp 10530 10531 37184
intro 37185
dne 37186
intro 37187
intro 37188
gen 37189
gen 37190
mp 230 37177 37191
intro 37192
mp 207 35415 4045
spec 1759 1 4045
+ 259 5
= 37196 1
= 1 148
refl 150
law 37199
subst 37198 150 17 4045 37200
subst 1708 17 150 37201 7562
= 37196 143
+ 51 24343
+ 127 208
+ 142 6
= 1 37206
= 37206 1
+ 142 7216
= 37209 1
+ 51 7321
= 37211 246
refl 7358
law 37213
subst 37212 128 24343 37044 37214
spec 7229 1 7235
subst 37210 7358 37204 37215 37216
= 37206 143
refl 37205
law 37219
subst 37218 208 246 15012 37220
subst 37208 7357 37204 37217 37221
subst 37207 37205 37204 37222 37220
+ 7156 1
+ 7355 5
= 37225 1
+ 7355 1
= 37227 7228
spec 14116 127 14117
spec 37228 1 37229
subst 37226 7358 37204 37215 37230
= 37196 13
refl 752
law 37233
subst 37232 282 7156 26417 37234
subst 37197 37224 37204 37231 37235
subst 37197 37204 37205 37223 37236
subst 37203 208 5 25268 37237
subst 37197 150 17 37202 37238
mp 3700 37195 37239
intro 37240
mp 1761 4045 37241
intro 37242
gen 37243
mp 211 37194 37244
intro 37245
dne 37246
mp 3703 4045 37247
intro 37248
= 127 128
subst 37250 0 1 11164 28567
subst 7911 25 5 4045 37251
mp 37 4045 37252
intro 37253
dne 37254
mp 3703 4045 37255
intro 37256
mp 207 37249 37257
intro 37258
dne 37259
mp 3703 4045 37260
intro 37261
gen 37262
mp 122 4045 37263
intro 37264
dne 37265
intro 37266
intro 37267
gen 37268
gen 37269
mp 226 37193 37270
intro 37271
= 8 183
imp 37273 89
all 37274
imp 37275 89
imp 3038 37276
all 37277
imp 221 37278
all 37279
imp 112 89
imp 37281 1822
all 37282
ind 221
mp 112 4045 10994
intro 37285
dne 37286
intro 37287
gen 37288
mp 37283 37284 37289
spec 190 1 4045
spec 189 17 37291
spec 14631 1 4045
imp 722 23164
spec 190 17 4045
spec 37294 1 37295
mp 136 37296 4045
subst 4327 208 5 25268 37297
mp 3703 4045 37298
intro 37299
mp 484 37293 37300
mp 476 37292 37301
subst 35799 208 5 25268 37302
mp 22257 4045 37303
intro 37304
gen 37305
mp 211 37194 37306
intro 37307
dne 37308
mp 37276 4045 37309
intro 37310
spec 112 6 4045
subst 15209 0 1 11164 37312
mp 37276 4045 37313
intro 37314
mp 207 37311 37315
intro 37316
dne 37317
intro 37318
gen 37319
intro 37320
gen 37321
mp 37280 37290 37322
mp 222 37272 37323
intro 37324
imp 37147 89
= 6 208
imp 37327 89
all 37328
imp 37329 89
imp 37326 37330
imp 213 37331
all 37332
= 0 208
imp 37334 89
all 37335
imp 37336 89
imp 1481 37337
ind 213
dne 27307
intro 37340
mp 37338 37339 37341
= 208 208
spec 37328 1 4045
refl 208
law 37345
mp 37343 37344 37346
intro 37347
intro 37348
intro 37349
gen 37350
mp 37333 37342 37351
mp 214 37325 37352
intro 37353
mp 201 37179 4045
spec 124 5 26582
subst 1687 5 1 4045 4677
mp 2585 37356 37357
mp 219 37355 37358
mp 10530 10531 37359
intro 37360
intro 37361
gen 37362
gen 37363
mp 205 37354 37364
intro 37365
nz 1
law 37367
= 37145 7247
+ 1 6
= 37370 10489
= 6 0
imp 37371 37372
+ 1 183
= 37374 13
= 183 5
imp 37375 37376
all 37377
spec 46 208 4045
spec 37378 0 37379
spec 37373 5 37380
= 37160 1
= 1 6971
refl 7247
law 37384
subst 37383 7247 5 7252 37385
subst 34053 5 7247 37386 4045
+ 17 7216
= 37388 1
spec 7160 1 7166
subst 37389 14114 34050 34060 37390
= 37160 25
subst 37392 208 246 15012 37165
subst 37382 33065 34050 37391 37393
subst 37382 34050 7 34071 37394
subst 37382 7 7247 37387 37395
mp 37369 37381 37396
mp 37147 37368 37397
mp 89 4045 37398
intro 37399
gen 37400
mp 194 4045 37401
intro 37402
dne 37403
intro 37404
gen 37405
mp 197 37366 37406
intro 37407
spec 14456 1 4045
+ 282 5
= 37410 208
= 1 150
refl 25
law 37413
subst 37412 25 5 4045 37414
subst 1687 5 25 37415 4677
= 37410 1
+ 51 42
s 25
= 1 7145
= 7145 1
+ 42 51
= 7152 1
+ 1 7218
spec 33066 17 33068
+ 1 7244
= 7169 8
refl 37426
law 37428
subst 37427 7244 7218 28771 37429
+ 7148 1
= 37431 7162
spec 22 17 31662
spec 37432 51 37433
subst 37423 37426 37424 37430 37434
subst 37423 37424 37418 37425 37435
s 42
= 1 7152
+ 42 0
s 37439
= 7193 208
add0 42
law 37442
refl 37440
law 37444
subst 37441 37439 42 37443 37445
addS 42 0
law 37447
subst 37423 37440 37437 37446 37448
refl 37422
law 37450
subst 37438 37422 37437 37449 37451
= 7145 208
refl 37419
law 37454
subst 37453 25 42 24346 37455
subst 37421 37437 37422 37452 37456
subst 37421 37422 37418 37436 37457
subst 37420 37419 37418 37458 37455
+ 7156 5
= 37460 1
= 7221 246
refl 7159
law 37463
subst 37462 25 42 24346 37464
= 37224 7358
spec 14116 17 14117
spec 37466 1 37467
subst 37461 7159 37418 37465 37468
= 37410 13
refl 184
law 37471
subst 37470 183 7218 28784 37472
subst 37417 34061 37418 37469 37473
subst 37417 37418 37419 37459 37474
subst 37411 25 5 37416 37475
mp 185 37409 37476
intro 37477
mp 14458 4045 37478
intro 37479
gen 37480
mp 122 4045 37481
intro 37482
dne 37483
intro 37484
gen 37485
gen 37486
mp 191 37408 37487
intro 37488
spec 145 1 4045
+ 128 5
= 37491 18
= 7380 128
= 7321 127
imp 37493 37494
= 30037 8
= 30036 5
imp 37496 37497
all 37498
spec 40 128 4045
spec 37499 17 37500
spec 37495 5 37501
+ 7321 17
= 37503 1
+ 1 7148
+ 148 5
= 1 37506
= 37506 1
+ 7153 5
= 37509 1
+ 5 24343
spec 32 127 31951
+ 17 7321
= 37513 25
refl 7162
law 37515
subst 37514 128 24343 37044 37516
spec 7182 1 7186
subst 37510 7162 37511 37517 37518
subst 37510 37511 37505 37512 37519
= 37506 13
refl 174
law 37522
subst 37521 150 7148 7209 37523
subst 37508 37431 37505 37520 37524
subst 37507 174 37505 37525 37523
+ 24343 5
+ 36967 17
= 37528 1
+ 1 150
+ 5 148
= 37531 8
refl 37530
law 37533
subst 37532 150 7148 7209 37534
+ 36967 1
= 37536 7361
spec 22 127 31662
spec 37537 5 37538
subst 37529 37530 37505 37535 37539
= 37503 42
refl 37491
law 37542
subst 37541 128 24343 37044 37543
subst 37504 37527 37505 37540 37544
subst 37504 37505 174 37526 37545
subst 37504 174 18 4045 37546
mp 37492 37502 37547
mp 129 37490 37548
intro 37549
mp 147 4045 37550
intro 37551
gen 37552
mp 177 4045 37553
intro 37554
dne 37555
intro 37556
gen 37557
gen 37558
gen 37559
mp 182 37489 37560
intro 37561
= 26318 161
imp 37563 89
all 37564
imp 37565 89
= 26330 1138
imp 37567 89
all 37568
imp 37569 89
+ 7299 1428
+ 1138 37571
= 37572 161
spec 37568 37571 4045
+ 2182 64
+ 26183 37575
= 37576 1058
= 1 20415
refl 636
law 37579
subst 37578 636 142 4045 37580
subst 2629 142 636 37581 7914
* 20415 5
+ 2182 37583
+ 26183 37584
* 20415 1
= 37585 37586
= 1 7321
refl 128
law 37589
subst 37588 128 17 4045 37590
subst 1708 17 128 37591 7562
= 37585 1
+ 7299 884
+ 6183 37594
+ 64 37595
* 636 128
* 20415 7321
= 1 37598
= 37598 1
+ 5 261
* 37601 24343
+ 17 673
* 37603 36967
= 37604 1
+ 64 7299
+ 6183 884
+ 37606 37607
+ 6153 2182
+ 937 21886
+ 37609 37610
= 37611 1
+ 7299 37607
+ 64 37613
+ 2182 37610
+ 6153 37615
= 37616 32314
+ 2182 31594
+ 937 26234
= 37618 37619
spec 34459 6183 34460
spec 37620 884 37621
refl 37614
law 37623
subst 37617 37613 37595 37622 37624
+ 37609 1
= 37626 37066
spec 32423 7299 32424
spec 37627 37607 37628
subst 37612 37614 37596 37625 37629
* 5 24343
* 261 24343
+ 37631 37632
* 17 36967
* 673 36967
+ 37634 37635
= 37636 1
+ 37606 37632
+ 37609 37635
= 37639 37626
= 37635 1
+ 1283 1138
+ 6191 26183
= 37643 1
+ 6183 1138
+ 937 26183
= 37646 31594
spec 6177 127 6178
refl 37645
law 37649
subst 37647 1138 884 37648 37650
+ 1 26183
= 37643 37652
refl 37642
law 37654
subst 37653 1283 6183 6194 37655
subst 37644 37645 37607 37651 37656
* 673 8
+ 6191 1554
= 37658 37659
spec 25078 1 25079
spec 37660 127 37661
subst 37641 37642 37607 37657 37662
refl 37638
law 37664
subst 37640 37632 37607 37663 37665
+ 1 37635
= 37636 37667
= 37634 1
+ 59 7299
+ 69 2182
= 37671 26235
refl 37670
law 37673
subst 37672 59 64 6164 37674
spec 31727 1 31728
spec 72 127 37676
subst 37669 37670 37606 37675 37677
refl 37633
law 37679
subst 37668 37631 37606 37678 37680
subst 37637 37638 37608 37666 37681
* 37603 1
+ 70 1554
= 37683 37684
* 150 1
+ 450 59
= 37686 37687
all 37688
spec 80 5 4045
spec 37689 261 37690
spec 37685 24343 37691
subst 37605 37633 37608 37682 37692
subst 37605 37608 37596 37630 37693
* 37601 128
* 37603 7321
= 37696 37683
refl 37695
law 37698
subst 37697 128 24343 37044 37699
* 1 7321
= 37598 37701
spec 24414 5 24415
refl 37597
law 37704
subst 37702 636 37601 37703 37705
subst 37600 37695 37602 37700 37706
subst 37600 37602 37596 37694 37707
subst 37599 37597 37596 37708 37705
+ 6183 7299
+ 64 37710
+ 884 37711
+ 937 2182
+ 6153 37713
+ 21886 37714
= 37715 1
+ 884 37710
+ 64 37717
+ 21886 37713
+ 6153 37719
= 37720 32314
= 37719 1
+ 884 7299
+ 6183 37723
+ 21886 2182
+ 937 37725
= 37726 31594
+ 21886 1
+ 1 21886
= 37728 37729
spec 15 884 4045
spec 37730 7299 37731
refl 37724
law 37733
subst 37727 37723 37594 37732 37734
+ 21886 31594
+ 937 37728
= 37736 37737
+ 21982 8
+ 21982 1
+ 5 37740
= 37739 37741
all 37742
spec 34 884 4045
spec 37743 6183 37744
spec 37738 7299 37745
subst 37722 37724 37595 37735 37746
refl 37718
law 37748
subst 37721 37717 37595 37747 37749
+ 21886 32314
+ 6153 37728
= 37751 37752
spec 37743 64 37744
spec 37753 37710 37754
subst 37716 37718 37596 37750 37755
* 636 1
+ 7299 37757
+ 884 37758
+ 21886 37584
= 37760 37728
= 37584 1
+ 64 6183
+ 7299 37763
+ 6153 937
+ 2182 37765
= 37766 1
+ 7299 6183
+ 64 37768
+ 2182 937
+ 6153 37770
= 37771 32314
spec 26236 6183 26237
refl 37769
law 37774
subst 37772 37768 37710 37773 37775
spec 37067 6183 37068
subst 37767 37769 37711 37776 37777
= 37584 26234
= 37583 1
* 37601 1
* 37603 5
= 37782 1
+ 59 1283
+ 69 6191
= 37785 1
+ 64 1283
+ 6153 6191
= 37788 32314
refl 37787
law 37790
subst 37789 1283 6183 6194 37791
= 37785 25047
refl 37784
law 37794
subst 37793 59 64 6164 37795
subst 37786 37787 37763 37792 37796
spec 37685 1 37691
subst 37783 37784 37763 37797 37798
= 37583 64
refl 37757
law 37801
subst 37800 636 37601 37703 37802
subst 37780 37781 37763 37799 37803
refl 37758
law 37805
subst 37779 37757 37763 37804 37806
subst 37762 37764 37711 37778 37807
refl 37759
law 37809
subst 37761 37758 37711 37808 37810
+ 1 37584
= 37585 37812
+ 1138 37758
refl 37814
law 37815
subst 37813 1138 884 37648 37816
subst 37593 37759 37712 37811 37817
subst 37593 37712 37596 37756 37818
subst 37593 37596 37597 37709 37819
subst 37587 128 17 37592 37820
subst 37577 636 142 37582 37821
mp 37573 37574 37822
intro 37823
mp 37570 4045 37824
intro 37825
gen 37826
mp 131 4045 37827
intro 37828
dne 37829
mp 37566 4045 37830
intro 37831
gen 37832
mp 146 4045 37833
intro 37834
dne 37835
intro 37836
intro 37837
gen 37838
gen 37839
gen 37840
gen 37841
mp 173 37562 37842
intro 37843
+ 3614 1
= 37845 148
imp 37846 89
all 37847
imp 37848 89
+ 1141 1
= 37850 3614
imp 37851 89
all 37852
imp 37853 89
+ 3614 8
= 37855 148
spec 37852 8 4045
+ 1141 18
= 37858 24343
+ 20415 1
= 37858 37860
= 37858 1
+ 5 7282
+ 1 37863
+ 636 128
+ 20415 7321
= 1 37866
= 37866 1
+ 37601 24343
+ 37603 36967
= 37870 1
+ 1 7282
+ 5 37872
spec 32 7282 31951
+ 261 24343
+ 5 37875
+ 673 36967
+ 17 37877
= 37878 25
= 37877 1
+ 1 3614
+ 5 1141
= 37882 8
spec 24414 127 24415
refl 37881
law 37885
subst 37883 3614 7282 37884 37886
+ 680 8
+ 5 2275
= 37888 37889
all 37890
spec 34 261 4045
spec 37891 1 37892
spec 24300 127 37893
subst 37880 37881 37872 37887 37894
refl 37876
law 37896
subst 37879 37875 37872 37895 37897
+ 37603 1
+ 17 1503
= 37899 37900
spec 7184 261 7185
spec 37901 24343 37902
subst 37871 37876 37873 37898 37903
subst 37871 37873 37864 37874 37904
+ 37601 128
+ 37603 7321
= 37907 37899
refl 37906
law 37909
subst 37908 128 24343 37044 37910
+ 1 7321
= 37866 37912
refl 37865
law 37914
subst 37913 636 37601 37703 37915
subst 37868 37906 37869 37911 37916
subst 37868 37869 37864 37905 37917
subst 37867 37865 37864 37918 37915
+ 7282 13
+ 142 673
+ 37921 24748
= 37922 1
+ 1 37601
+ 127 37924
+ 5 37603
+ 142 37926
= 37927 1
+ 127 37601
+ 1 37929
+ 142 37603
+ 5 37931
= 37932 8
+ 142 25
= 37934 7181
spec 7233 5 7234
spec 37935 261 37936
refl 37930
law 37938
subst 37933 37929 37863 37937 37939
spec 7362 37601 32094
subst 37928 37930 37864 37940 37941
+ 261 13
+ 127 37943
+ 673 24748
+ 142 37945
= 37946 143
= 37945 1
+ 1 636
+ 5 20415
= 37950 8
refl 37949
law 37952
subst 37951 636 37601 37703 37953
spec 24300 5 37893
subst 37948 37949 37924 37954 37955
refl 37944
law 37957
subst 37947 37943 37924 37956 37958
+ 37921 1
+ 142 1503
= 37960 37961
= 24817 7230
all 37963
spec 23 127 4045
spec 37964 261 37965
spec 37962 13 37966
subst 37923 37944 37925 37959 37967
subst 37923 37925 37864 37942 37968
+ 7282 8
+ 37921 18
= 37971 37960
refl 37970
law 37973
subst 37972 8 13 24770 37974
+ 1 18
= 37858 37976
refl 37855
law 37978
subst 37977 3614 7282 37884 37979
subst 37862 37970 37920 37975 37980
subst 37862 37920 37864 37969 37981
subst 37862 37864 37865 37919 37982
subst 37861 128 17 37592 37983
subst 37859 636 142 37582 37984
mp 37856 37857 37985
intro 37986
mp 37854 4045 37987
intro 37988
gen 37989
mp 131 4045 37990
intro 37991
dne 37992
mp 37849 4045 37993
intro 37994
gen 37995
mp 146 4045 37996
intro 37997
dne 37998
intro 37999
intro 38000
gen 38001
gen 38002
gen 38003
gen 38004
mp 160 37844 38005
intro 38006
= 7360 17
spec 2975 8 4045
+ 261 18
= 38010 1
= 38010 13
= 1 30036
subst 38013 7321 127 4045 30149
subst 2620 127 7321 38014 16426
+ 1 36967
+ 30036 5
= 1 38017
= 38017 1
+ 30310 5
= 38020 1
+ 5 7173
spec 32 142 31951
+ 17 636
= 38024 25
spec 7371 1 7372
refl 7361
law 38027
subst 38025 143 7173 38026 38028
+ 30310 1
+ 17 1344
= 38030 38031
spec 7184 142 7185
spec 38032 1 38033
subst 38021 7361 38022 38029 38034
subst 38021 38022 38016 38023 38035
= 38017 13
spec 7371 5 7372
refl 7380
law 38039
subst 38037 7321 36967 38038 38040
subst 38019 37536 38016 38036 38041
subst 38018 7380 38016 38042 38040
+ 142 13
+ 261 24748
= 38045 1
+ 5 30036
= 38047 8
refl 37912
law 38049
subst 38048 7321 36967 38038 38050
spec 24301 1 24302
spec 7232 5 38052
subst 38046 37912 38016 38051 38053
= 38010 1344
refl 7360
law 38056
subst 38055 8 13 24770 38057
subst 38011 38044 38016 38054 38058
subst 38011 38016 7380 38043 38059
subst 38012 7321 127 38015 38060
subst 38011 128 17 37592 38061
mp 38008 38009 38062
intro 38063
mp 2977 4045 38064
intro 38065
gen 38066
mp 131 4045 38067
intro 38068
dne 38069
mp 1329 4045 38070
intro 38071
gen 38072
mp 131 4045 38073
intro 38074
dne 38075
intro 38076
intro 38077
gen 38078
gen 38079
gen 38080
mp 141 38007 38081
intro 38082
= 7247 1
spec 121 0 4045
= 6971 1
subst 38086 5 1 4045 7252
mp 38084 38085 38087
intro 38088
intro 38089
gen 38090
gen 38091
mp 126 38083 38092
intro 38093
= 10507 208
spec 115 51 4045
= 1 6
subst 38097 208 246 15012 37346
subst 14991 246 208 38098 14989
mp 38095 38096 38099
intro 38100
gen 38101
mp 118 38094 38102
intro 38103
spec 110 1 4045
mp 3 38105 22899
intro 38106
gen 38107
mp 113 38104 38108
intro 38109
= 10489 1
spec 105 0 4045
mp 38111 38112 14995
intro 38113
gen 38114
mp 108 38110 38115
intro 38116
= 7921 0
spec 100 0 4045
mul0 1
law 38120
mp 38118 38119 38121
intro 38122
gen 38123
mp 103 38117 38124
intro 38125
spec 95 1 4045
mp 56 38127 7335
intro 38128
gen 38129
mp 98 38126 38130
intro 38131
spec 90 51 4045
mp 53 38133 7439
intro 38134
gen 38135
mp 93 38132 38136
intro 38137
* 69 208
* 17 236
= 38139 38140
imp 84 38141
all 38142
* 5 7921
= 7923 38144
ind 84
= 22700 70
= 1 23429
refl 7921
law 38149
subst 38148 7921 0 38121 38150
refl 23429
law 38152
subst 38147 0 7921 38151 38153
= 1 22700
mul0 5
law 38156
subst 38155 23429 0 38157 38153
subst 4519 23429 38144 38154 38158
mul0 59
law 38160
subst 7917 0 38144 38159 38161
mp 38145 38146 38162
* 529 6
= 38164 1
+ 82 69
* 529 5
+ 38167 529
= 38168 1
+ 83 69
+ 34674 529
= 38171 1
+ 59 5
* 17 38173
+ 69 17
* 127 38175
= 38176 450
= 1 36941
mulS 5 1
law 38179
refl 236
law 38181
subst 38178 236 38173 38180 38182
refl 38174
law 38184
subst 38177 38173 236 38183 38185
= 1 38176
* 127 1835
+ 34674 450
= 38188 38189
spec 32488 59 32489
spec 38190 5 38191
subst 38187 38174 38170 38192 38185
subst 38172 38174 38140 38186 38193
= 38168 33866
refl 38166
law 38196
subst 38195 82 83 4045 38197
subst 38169 38170 38140 38194 38198
mulS 69 1
law 38200
subst 38165 38166 38140 38199 38201
intro 38202
gen 38203
mp 38143 38163 38204
gen 38205
gen 38206
mp 87 38138 38207
intro 38208
* 2373 5
= 38210 1
* 1 18
* 5 2373
= 38213 1
+ 1379 64
+ 7299 6153
= 38216 1
+ 70 64
+ 163 6153
= 38219 22660
spec 66 1 4045
spec 65 5 38221
refl 38218
law 38223
subst 38220 64 59 38222 38224
= 38216 37020
spec 65 17 38221
refl 38215
law 38228
subst 38226 1379 70 38227 38229
subst 38217 38218 77 38225 38230
spec 7430 5 7432
subst 38214 38215 77 38231 38232
* 2373 1
* 1 2373
= 38234 38235
spec 66 18 4045
spec 38236 1 38237
subst 38211 38212 77 38233 38238
gen 38239
gen 38240
gen 38241
mp 81 38209 38242
intro 38243
* 17 37145
+ 69 235
= 38245 38246
imp 72 38247
all 38248
* 5 10489
+ 59 23429
= 38250 38251
ind 72
* 17 7247
= 38254 1
= 69 1
+ 59 0
+ 69 0
= 38258 1835
refl 38257
law 38260
subst 38259 0 23429 38158 38261
= 1 38258
add0 59
law 38264
subst 38263 38257 59 38265 38261
subst 38256 38257 38251 38262 38266
= 38254 70
refl 38250
law 38269
subst 38268 10489 1 14995 38270
subst 38255 59 38251 38267 38271
mp 38252 38253 38272
* 127 37160
= 38274 1
* 17 9
* 127 37158
= 38277 1
+ 68 17
* 127 18
+ 38280 127
= 38281 1
+ 71 17
+ 529 163
+ 38284 127
= 38285 1
+ 70 17
+ 69 38287
+ 163 127
+ 529 38289
= 38290 2028
mulS 17 1
law 38292
subst 36862 235 38287 38293 36864
refl 38288
law 38295
subst 38291 38287 235 38294 38296
+ 38284 1
+ 529 22660
= 38298 38299
+ 22951 1
+ 2059 8
= 38301 38302
all 38303
spec 23 69 4045
spec 38304 70 38305
spec 38300 17 38306
subst 38286 38288 38246 38297 38307
= 38281 24343
refl 38279
law 38310
subst 38309 68 71 4045 38311
subst 38282 38283 38246 38308 38312
mulS 17 8
law 38314
subst 38278 38279 38246 38313 38315
= 38274 450
refl 38245
law 38318
subst 38317 37145 9 37163 38319
subst 38275 38276 38246 38316 38320
intro 38321
gen 38322
mp 38249 38273 38323
gen 38324
gen 38325
mp 75 38244 38326
intro 38327
= 236 35434
imp 65 38329
all 38330
= 7921 48
ind 65
= 23429 1
subst 26679 48 0 26678 26681
subst 38334 0 48 38335 38121
mp 38332 38333 38336
= 36941 1
= 38175 1
+ 64 5
= 1 10044
spec 62 1 4045
spec 61 5 38342
refl 35434
law 38344
subst 38341 35434 38340 38343 38345
= 38175 42
refl 38173
law 38348
subst 38347 59 64 4045 38349
subst 38339 38340 35434 38346 38350
subst 38338 38173 35434 38351 38180
intro 38352
gen 38353
mp 38331 38337 38354
gen 38355
mp 67 38328 38356
intro 38357
* 6 208
+ 236 208
= 38359 38360
imp 61 38361
all 38362
+ 7921 0
= 35561 38364
ind 61
= 35565 1
+ 23429 0
= 1 38368
add0 7921
law 38370
refl 38364
law 38372
subst 38369 38364 7921 38371 38373
subst 4519 7921 38364 38374 38151
subst 38367 0 38364 38375 35569
mp 38365 38366 38376
* 183 6
= 38378 1
+ 3335 183
= 38380 1
+ 60 6
+ 69 5
+ 38383 183
= 38384 1
+ 60 5
s 38386
+ 38383 17
s 38388
= 38389 1
+ 38173 1
s 38391
+ 38175 5
s 38393
= 38394 1
+ 38173 208
+ 38175 6
= 38397 37370
refl 38396
law 38399
subst 38398 38173 236 38183 38400
= 1 38397
addS 38173 1
law 38403
subst 38402 38396 38392 38404 38400
subst 38395 38396 38360 38401 38405
= 38389 208
+ 38383 1
+ 1835 5
= 38408 38409
+ 619 1
+ 2028 5
= 38411 38412
all 38413
spec 29 59 4045
spec 38414 1 38415
spec 38410 5 38416
refl 38387
law 38418
subst 38407 38386 38391 38417 38419
subst 38390 38392 38360 38406 38420
addS 60 5
law 38422
subst 38385 38387 38360 38421 38423
= 38380 37374
subst 38425 58 60 4045 35688
subst 38381 38382 38360 38424 38426
mulS 6 1
law 38428
subst 38379 35686 38360 38427 38429
intro 38430
gen 38431
mp 38363 38377 38432
gen 38433
mp 63 38358 38434
intro 38435
* 51 208
= 38437 208
imp 56 38438
all 38439
* 51 0
= 38441 0
ind 56
mul0 51
law 38444
mp 38442 38443 38445
* 51 6
= 38447 1
+ 55 51
+ 379 51
= 38450 1
+ 55 0
s 38452
+ 379 0
s 38454
= 38455 1
subst 15005 55 1 4045 15007
= 38455 208
add0 55
law 38459
refl 38453
law 38461
subst 38458 38452 55 38460 38462
subst 38456 14978 208 38457 38463
addS 55 0
law 38465
subst 38451 38453 208 38464 38466
mulS 51 1
law 38468
subst 38448 38449 208 38467 38469
intro 38470
gen 38471
mp 38440 38446 38472
mp 57 38436 38473
intro 38474
= 7421 1
+ 7921 1
+ 23429 5
= 38478 1
= 38478 13
refl 38477
law 38481
subst 38480 7921 0 38121 38482
subst 38479 2 1 22899 38483
mulS 1 0
law 38485
subst 38476 38477 1 38484 38486
gen 38487
mp 54 38475 38488
intro 38489
* 0 208
= 38491 0
imp 49 38492
all 38493
= 3024 0
ind 49
mp 38495 38496 15450
* 0 6
= 38498 1
+ 48 0
+ 22901 0
= 38501 1
add0 48
law 38503
subst 38502 48 0 4045 38504
mulS 0 1
law 38506
subst 38499 38500 0 38505 38507
intro 38508
gen 38509
mp 38494 38497 38510
mp 50 38490 38511
intro 38512
= 128 25
imp 38514 8657
= 143 8
imp 38516 22966
all 38517
spec 40 17 4045
spec 38518 5 38519
spec 38515 1 38520
= 150 1
= 7148 1
spec 14 5 14988
subst 38523 13 8 38524 4045
subst 38522 42 8 38525 24346
mp 36 38521 38526
intro 38527
gen 38528
gen 38529
gen 38530
mp 47 38513 38531
intro 38532
+ 17 208
= 38534 37145
imp 38535 37
imp 38 38536
all 38537
= 7247 10489
imp 38539 119
ind 38
subst 38086 10489 1 14995 4045
subst 2074 7247 1 38542 37386
intro 38543
mp 38540 38541 38544
= 37419 9
inj 25 8
law 38547
= 7144 1
subst 38549 37145 9 37163 4045
= 1 7144
addS 17 1
law 38552
refl 38534
law 38554
subst 38551 38534 37419 38553 38555
subst 37421 38534 9 38550 38556
mp 38546 38548 38557
mp 36 4045 38558
intro 38559
intro 38560
gen 38561
mp 38538 38545 38562
gen 38563
gen 38564
mp 41 38533 38565
intro 38566
+ 127 18
= 38568 1
+ 2373 5
= 38570 1
+ 24748 1
+ 11259 1
= 38573 32341
spec 7184 17 7185
spec 38574 1 38575
= 38570 13
spec 24344 5 24345
refl 19
law 38579
subst 38577 18 24748 38578 38580
subst 38571 38572 31 38576 38581
= 1 38570
+ 2373 1
= 38584 32340
spec 7382 5 7383
spec 38585 1 38586
subst 38583 19 20 38587 38580
subst 38569 19 31 38582 38588
gen 38589
gen 38590
gen 38591
mp 35 38567 38592
intro 38593
+ 17 13
+ 150 17
= 1 38596
spec 7382 1 7383
spec 7183 5 38598
refl 26
law 38600
subst 38597 26 38595 38599 38601
= 38568 128
refl 20
law 38604
subst 38603 8 13 24770 38605
subst 38569 38595 26 38602 38606
subst 38571 20 26 38607 38587
gen 38608
gen 38609
gen 38610
mp 30 38594 38611
intro 38612
+ 18 208
+ 17 37145
= 38614 38615
imp 21 38616
all 38617
+ 8 0
+ 5 10489
= 38619 38620
ind 21
+ 18 0
= 38623 1
= 18 25
= 1 7247
refl 10489
law 38627
subst 38626 10489 1 14995 38628
subst 38625 1 10489 38629 19650
add0 8
law 38631
subst 38624 8 38620 38630 38632
mp 38621 38622 38633
+ 2373 6
= 38635 1
s 19
s 38570
= 38638 1
s 20
s 38568
= 38641 1
+ 17 9
+ 127 37158
= 38644 128
refl 38643
law 38646
subst 38645 9 37145 37166 38647
= 1 38644
addS 17 8
law 38650
subst 38649 38643 38640 38651 38647
subst 38642 38643 38615 38648 38652
= 38638 208
refl 38637
law 38655
subst 38654 19 20 4045 38656
subst 38639 38640 38615 38653 38657
addS 18 1
law 38659
subst 38636 38637 38615 38658 38660
intro 38661
gen 38662
mp 38618 38634 38663
gen 38664
gen 38665
mp 24 38613 38666
intro 38667
= 37145 34045
imp 14 38669
all 38670
= 10489 2
ind 14
= 1 24807
refl 2
law 38675
subst 38674 2 1 22899 38676
subst 38084 1 2 38677 14995
mp 38672 38673 38678
s 13
= 1 34048
spec 11 1 4045
spec 10 5 38682
subst 38681 34045 38680 38683 34076
= 37158 208
refl 9
law 38686
subst 38685 8 13 4045 38687
subst 37159 38680 34045 38684 38688
subst 37382 9 34045 38689 37163
intro 38690
gen 38691
mp 38671 38679 38692
gen 38693
mp 16 38668 38694
intro 38695
+ 6 208
s 37145
= 38697 38698
imp 10 38699
all 38700
+ 208 0
= 38702 14992
ind 10
+ 6 0
= 38705 1
subst 37327 1 10489 38629 37346
add0 208
law 38708
subst 38706 208 14992 38707 38709
mp 38703 38704 38710
+ 183 6
= 38712 1
s 7
s 34051
= 38715 1
s 9
s 37158
= 38718 208
refl 38717
law 38720
subst 38719 9 37145 37166 38721
= 38715 208
refl 38714
law 38724
subst 38723 7 9 4045 38725
subst 38716 38717 38698 38722 38726
addS 6 1
law 38728
subst 38713 38714 38698 38727 38729
intro 38730
gen 38731
mp 38701 38711 38732
gen 38733
mp 12 38696 38734
intro 38735
+ 0 208
= 38737 208
imp 3 38738
all 38739
= 15445 0
ind 3
mp 38741 38742 15447
+ 0 6
= 38744 1
s 2
s 24807
= 38747 208
refl 38746
law 38749
subst 38748 2 1 4045 38750
addS 0 1
law 38752
subst 38745 38746 208 38751 38753
intro 38754
gen 38755
mp 38740 38743 38756
mp 4 38736 38757"
run_cmd FactorizationRangeMeta.Checked.install ``target ``certificate `FactorizationRangeReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FactorizationRangeKernel.Derives .pa [] target :=
  (FactorizationRangeKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FactorizationRangeKernel.Env) : FactorizationRangeKernel.Holds ρ target :=
  FactorizationRangeKernel.accept_sound verified ρ
theorem paConsistent : ¬ FactorizationRangeKernel.Derives .pa [] .bot := FactorizationRangeKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6)))) → False)) → False) → ((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n6 + n11) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n2 = 0) → (n8 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n2) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n6) → False)) → False) → (((n2 = 0) → False) → (((∀ n11 : Nat, (((n6 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6)))) → False)) → False) → False) → (n8 = 0)) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n6)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n7 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n2)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n5 + n10) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n0 = 0) → (n7 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n0) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n5) → False)) → False) → (((n0 = 0) → False) → (((∀ n10 : Nat, (((n5 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5)))) → False)) → False) → False) → (n7 = 0)) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n5)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n6 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n9 : Nat, ((n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n0))))))) → False)) → False) :=
  FactorizationRangeKernel.export_negative verified FactorizationRangeKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n0)) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n6)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6))))) → (∃ n10 : Nat, (((∃ n11 : Nat, ((n6 + n11) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n2 = 0) → (n8 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ ((n11 * n10) = n2))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n6)) → (((n2 = 0) → False) → ((∃ n11 : Nat, ((n6 * n11) = n10)) → False)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n6)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6))))) → False) → (n8 = 0))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n6)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n6))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n7 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n9))))))))))))))))) → (n3 = n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (∃ n7 : Nat, (∃ n8 : Nat, (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n5)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n5)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n5 + n10) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n0 = 0) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ ((n10 * n9) = n0))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n5)) → (((n0 = 0) → False) → ((∃ n10 : Nat, ((n5 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n5)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n5)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5))))) → False) → (n7 = 0))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n5)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n5))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n6 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n9 : Nat, (n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n8))))))))))))))))) → (n2 = n0)))))))) :=
  FactorizationRangeKernel.export_correct verified FactorizationRangeKernel.emptyEnv em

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
end FactorizationRangeReplay
