-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact LLCastsReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace LLCastsKernel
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

end LLCastsKernel



namespace LLCastsKernel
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

end LLCastsKernel



namespace LLCastsKernel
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

end LLCastsKernel



namespace LLCastsKernel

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

end LLCastsKernel



namespace LLCastsKernel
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

end LLCastsKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace LLCastsKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``LLCastsKernel.Term.var
  | "z" => some ``LLCastsKernel.Term.zero
  | "s" => some ``LLCastsKernel.Term.succ
  | "+" => some ``LLCastsKernel.Term.add
  | "*" => some ``LLCastsKernel.Term.mul
  | "bot" => some ``LLCastsKernel.Form.bot
  | "=" => some ``LLCastsKernel.Form.eq
  | "in" => some ``LLCastsKernel.Form.mem
  | "imp" => some ``LLCastsKernel.Form.imp
  | "all" => some ``LLCastsKernel.Form.allN
  | "allS" => some ``LLCastsKernel.Form.allS
  | "refl" => some ``LLCastsKernel.Law.refl
  | "inj" => some ``LLCastsKernel.Law.injective
  | "nz" => some ``LLCastsKernel.Law.nonzero
  | "add0" => some ``LLCastsKernel.Law.addZero
  | "addS" => some ``LLCastsKernel.Law.addSucc
  | "mul0" => some ``LLCastsKernel.Law.mulZero
  | "mulS" => some ``LLCastsKernel.Law.mulSucc
  | "?" => some ``LLCastsKernel.Proof.hole
  | "hyp" => some ``LLCastsKernel.Proof.hyp
  | "law" => some ``LLCastsKernel.Proof.law
  | "intro" => some ``LLCastsKernel.Proof.intro
  | "mp" => some ``LLCastsKernel.Proof.app
  | "dne" => some ``LLCastsKernel.Proof.dne
  | "gen" => some ``LLCastsKernel.Proof.genN
  | "genS" => some ``LLCastsKernel.Proof.genS
  | "spec" => some ``LLCastsKernel.Proof.specN
  | "specS" => some ``LLCastsKernel.Proof.specS
  | "subst" => some ``LLCastsKernel.Proof.subst
  | "ind" => some ``LLCastsKernel.Proof.ind
  | "comp" => some ``LLCastsKernel.Proof.comp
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

end LLCastsKernel.Export



namespace LLCastsMeta.Direct
open LLCastsKernel Lean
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
  | term (t : LLCastsKernel.Term)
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

def termM : LLCastsKernel.Term → M Expr
  | .var n => do aM ``LLCastsKernel.Term.var #[← natM n]
  | .zero => cM ``LLCastsKernel.Term.zero
  | .succ x => do aM ``LLCastsKernel.Term.succ #[← termM x]
  | .add x y => do aM ``LLCastsKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``LLCastsKernel.Term.mul #[← termM x,← termM y]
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

end LLCastsMeta.Direct

open LLCastsKernel Lean
namespace LLCastsMeta.Checked
open LLCastsMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (LLCastsKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : LLCastsKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : LLCastsKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end LLCastsMeta.Checked

namespace LLCastsMeta.Checked
open LLCastsKernel Lean Direct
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
end LLCastsMeta.Checked



namespace LLCastsReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : LLCastsKernel.Form :=
  peanis_table% "v n3
v n1
* 0 1
v n2
v n0
* 3 4
+ 2 5
* 3 1
* 0 4
+ 7 8
z
* 10 10
s 10
s 12
s 13
* 14 10
+ 11 15
* 16 10
+ 15 11
* 18 10
+ 17 19
+ 9 20
+ 6 21
+ 19 17
+ 6 23
+ 9 24
= 22 25
* 3 10
* 0 10
+ 27 28
* 10 1
* 10 4
+ 30 31
+ 29 32
+ 10 33
+ 28 27
+ 35 32
+ 10 36
= 34 37
bot
imp 38 39
imp 26 40
imp 41 39
all 42
all 43
all 44
all 45
= 3 10
= 1 0
imp 47 48
+ 12 4
= 50 0
imp 51 39
all 52
imp 53 39
s 3
+ 55 4
= 56 0
imp 57 39
all 58
imp 59 39
+ 8 3
v n4
= 61 62
imp 63 39
all 64
imp 65 39
imp 66 39
imp 60 67
imp 68 39
imp 54 69
imp 70 39
imp 49 71
imp 72 39
= 4 0
imp 47 74
s 1
+ 76 4
= 77 0
imp 78 39
all 79
imp 80 39
+ 8 1
= 82 62
imp 83 39
all 84
imp 85 39
imp 86 39
imp 81 87
imp 88 39
imp 54 89
imp 90 39
imp 75 91
imp 92 39
= 1 4
imp 93 94
imp 73 95
all 96
all 97
all 98
all 99
imp 100 39
imp 46 101
imp 102 39"
noncomputable def certificate : LLCastsKernel.Proof :=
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
+ 130 63
* 94 1
+ 62 190
* 0 0
s 0
s 193
s 194
* 195 0
+ 192 196
* 197 0
+ 196 192
* 199 0
+ 198 200
+ 191 201
+ 189 202
+ 200 198
+ 189 204
+ 191 205
= 203 206
* 17 0
* 94 0
+ 208 209
* 0 5
+ 211 48
+ 210 212
+ 0 213
+ 209 208
+ 215 212
+ 0 216
= 214 217
imp 218 76
imp 207 219
imp 220 76
all 221
all 222
all 223
all 224
+ 193 1
= 226 5
imp 227 76
all 228
imp 229 76
imp 230 170
all 231
= 7 17
imp 233 76
all 234
imp 235 76
imp 173 236
all 237
all 238
s 109
+ 240 1
v n5
s 242
= 241 243
imp 244 76
all 245
imp 246 76
* 240 5
+ 248 94
= 249 242
* 240 1
+ 251 17
= 252 242
imp 253 177
imp 250 254
imp 247 255
all 256
all 257
all 258
all 259
all 260
all 261
s 94
+ 263 1
= 264 242
imp 265 76
all 266
imp 267 76
* 109 94
+ 269 17
= 270 242
imp 271 76
imp 268 272
imp 273 76
= 7 242
imp 275 76
all 276
imp 277 76
* 109 5
+ 279 1
= 280 242
imp 281 76
imp 278 282
imp 283 76
= 94 5
= 17 1
imp 286 76
imp 285 287
imp 288 76
imp 284 289
imp 274 290
all 291
all 292
all 293
all 294
all 295
all 296
= 17 0
= 5 94
imp 298 299
= 226 94
imp 301 76
all 302
imp 303 76
= 142 94
imp 305 76
all 306
imp 307 76
+ 190 17
= 309 109
imp 310 76
all 311
imp 312 76
imp 313 76
imp 308 314
imp 315 76
imp 304 316
imp 317 76
imp 300 318
imp 319 76
= 1 94
imp 298 321
= 7 94
imp 323 76
all 324
imp 325 76
+ 190 5
= 327 109
imp 328 76
all 329
imp 330 76
imp 331 76
imp 326 332
imp 333 76
imp 304 334
imp 335 76
imp 322 336
imp 337 76
imp 338 86
imp 320 339
all 340
all 341
all 342
all 343
hyp
mp 225 345 345
mp 344 346 345
intro 347
intro 348
imp 298 76
= 264 109
imp 351 76
all 352
imp 353 76
imp 354 311
imp 355 76
= 142 109
imp 357 76
all 358
imp 359 76
* 109 1
+ 361 17
= 362 242
imp 363 76
all 364
imp 365 76
imp 366 76
imp 360 367
imp 368 76
= 94 17
imp 268 364
imp 371 76
imp 370 76
imp 86 373
= 241 242
imp 375 76
all 376
imp 377 76
+ 279 94
= 379 242
imp 380 76
imp 378 381
imp 382 76
+ 243 1
v n6
= 384 385
imp 386 76
all 387
imp 388 76
* 242 17
+ 390 109
= 391 385
imp 392 76
imp 389 393
imp 394 76
= 7 385
imp 396 76
all 397
imp 398 76
* 242 5
+ 400 1
= 401 385
imp 402 76
imp 399 403
imp 404 76
= 109 1
imp 406 76
imp 37 407
imp 408 76
imp 405 409
imp 395 410
s 385
+ 412 1
v n7
= 413 414
imp 415 76
all 416
imp 417 76
* 385 94
+ 419 242
= 420 414
imp 421 76
imp 418 422
imp 423 76
= 7 414
imp 425 76
all 426
imp 427 76
* 385 5
+ 429 1
= 430 414
imp 431 76
imp 428 432
imp 433 76
= 242 1
imp 435 76
imp 285 436
imp 437 76
imp 434 438
imp 424 439
all 440
v n8
= 264 442
imp 443 76
all 444
imp 445 76
* 414 109
+ 447 17
= 448 442
imp 449 76
imp 446 450
imp 451 76
= 7 442
imp 453 76
all 454
imp 455 76
* 414 5
+ 457 1
= 458 442
imp 459 76
imp 456 460
imp 461 76
= 109 5
imp 463 287
imp 464 76
imp 462 465
imp 452 466
all 467
all 468
v n9
= 264 470
imp 471 76
all 472
imp 473 76
* 442 94
+ 475 17
= 476 470
imp 477 76
imp 474 478
imp 479 76
= 7 470
imp 481 76
all 482
imp 483 76
* 442 5
+ 485 1
= 486 470
imp 487 76
imp 484 488
imp 489 76
imp 490 289
imp 480 491
all 492
all 493
all 494
v n10
= 270 496
imp 497 76
imp 268 498
imp 499 76
= 280 496
imp 501 76
imp 278 502
imp 503 76
imp 504 289
imp 500 505
all 506
all 507
all 508
all 509
spec 296 242 345
spec 510 109 511
spec 495 5 512
spec 469 94 513
spec 441 1 514
spec 411 17 515
mp 383 516 345
mp 372 517 345
mp 370 345 345
intro 519
intro 520
mp 374 518 521
intro 522
dne 523
intro 524
mp 268 345 345
mp 363 526 345
intro 527
mp 372 525 528
mp 370 345 529
intro 530
gen 531
mp 365 345 532
intro 533
dne 534
intro 535
mp 366 345 345
intro 537
intro 538
mp 368 345 539
intro 540
dne 541
mp 366 536 542
intro 543
mp 360 345 345
intro 545
intro 546
mp 368 345 547
intro 548
dne 549
mp 360 544 550
intro 551
= 226 109
imp 553 76
all 554
imp 555 76
= 94 0
= 5 109
imp 557 558
imp 556 369
imp 560 76
imp 559 561
mp 560 345 345
intro 563
intro 564
mp 562 345 565
intro 566
dne 567
= 0 94
imp 569 76
= 2 109
imp 571 76
all 572
imp 573 76
= 0 1
imp 575 76
imp 576 230
imp 84 577
spec 183 0 345
spec 578 94 579
spec 84 94 345
mp 574 580 581
refl 0
law 583
subst 164 0 94 345 584
mp 557 345 585
intro 586
mp 570 582 587
mp 556 568 588
mp 369 552 589
intro 590
mp 354 345 345
mp 310 592 345
intro 593
mp 356 591 594
mp 37 345 595
intro 596
gen 597
mp 312 345 598
intro 599
dne 600
intro 601
mp 313 345 345
intro 603
intro 604
mp 315 345 605
intro 606
dne 607
mp 313 602 608
intro 609
mp 308 345 345
intro 611
intro 612
mp 315 345 613
intro 614
dne 615
mp 308 610 616
intro 617
mp 317 345 345
intro 619
intro 620
mp 319 345 621
intro 622
dne 623
= 0 17
imp 625 76
= 2 94
imp 627 76
all 628
imp 629 76
spec 578 17 579
spec 84 17 345
mp 630 631 632
subst 164 0 17 345 584
mp 298 345 634
intro 635
mp 626 633 636
mp 304 624 637
mp 316 618 638
mp 86 345 639
intro 640
= 1 5
mp 322 345 345
intro 643
intro 644
mp 337 345 645
intro 646
dne 647
mp 298 648 345
refl 1
law 650
subst 642 1 94 649 651
mp 300 345 345
intro 653
intro 654
mp 319 345 655
intro 656
dne 657
mp 298 658 345
subst 286 94 1 652 659
mp 86 345 660
intro 661
mp 350 641 662
intro 663
dne 664
intro 665
intro 666
gen 667
gen 668
gen 669
gen 670
mp 344 349 671
intro 672
= 242 166
imp 674 76
all 675
= 226 242
imp 677 76
all 678
imp 679 76
spec 231 109 345
= 226 263
imp 682 76
all 683
imp 684 76
= 226 240
imp 686 76
all 687
imp 688 76
= 241 5
imp 690 76
all 691
imp 692 76
imp 693 230
imp 689 694
= 226 17
imp 696 76
all 697
imp 698 76
imp 90 230
imp 699 700
all 701
spec 107 193 345
spec 702 141 703
spec 695 109 704
= 226 6
imp 706 76
all 707
imp 708 76
imp 84 709
spec 148 0 345
spec 710 17 711
mp 630 712 632
mp 685 705 713
intro 526
intro 715
mp 273 345 716
intro 717
dne 718
mp 268 714 719
mp 680 681 720
= 109 17
imp 285 76
imp 722 723
imp 724 76
= 241 6
imp 726 76
all 727
imp 728 76
* 166 109
+ 730 94
= 731 385
imp 732 76
imp 729 733
imp 734 76
* 166 17
+ 736 5
= 737 385
imp 738 76
imp 146 739
imp 740 76
= 95 242
imp 742 76
all 743
imp 744 76
+ 242 1
= 746 94
imp 747 76
all 748
imp 749 76
+ 385 1
= 751 5
imp 752 76
all 753
imp 754 76
= 8 385
imp 756 76
all 757
imp 758 76
imp 759 435
imp 755 760
spec 187 109 345
spec 761 17 762
= 264 141
imp 764 76
all 765
imp 766 76
* 6 94
+ 768 17
= 769 414
+ 51 109
= 771 414
= 8 109
imp 773 76
all 774
imp 775 76
imp 772 776
imp 770 777
imp 767 778
= 241 263
imp 780 76
all 781
imp 782 76
* 141 5
+ 784 94
= 785 442
* 141 1
+ 787 242
= 788 442
imp 789 177
imp 786 790
imp 783 791
all 792
= 384 240
imp 794 76
all 795
imp 796 76
* 263 5
+ 798 109
= 799 470
* 263 1
+ 801 17
= 802 470
imp 803 177
imp 800 804
imp 797 805
all 806
all 807
= 249 496
= 252 496
imp 810 177
imp 809 811
imp 247 812
all 813
all 814
all 815
v n11
= 249 817
= 252 817
imp 819 177
imp 818 820
imp 247 821
all 822
all 823
all 824
all 825
spec 261 385 345
spec 826 1 827
spec 816 5 828
spec 808 94 829
spec 793 17 830
spec 779 109 831
mp 146 832 345
mp 738 833 345
mp 732 834 345
mp 750 763 835
= 384 141
imp 837 76
all 838
imp 839 76
* 6 242
+ 841 109
= 842 414
+ 51 17
= 844 414
imp 845 759
imp 843 846
imp 840 847
= 413 263
imp 849 76
all 850
imp 851 76
+ 784 242
= 853 442
+ 787 94
= 855 442
imp 856 177
imp 854 857
imp 852 858
all 859
s 414
+ 861 1
= 862 240
imp 863 76
all 864
imp 865 76
+ 798 385
= 867 470
imp 868 804
imp 866 869
all 870
all 871
spec 816 94 828
spec 872 5 873
spec 860 109 874
spec 848 17 875
mp 729 876 345
mp 732 877 345
mp 738 878 345
mp 745 836 879
mp 722 345 880
+ 730 5
= 731 882
+ 1 109
= 884 42
imp 885 722
+ 1 242
= 887 13
= 242 5
imp 888 889
all 890
spec 46 94 345
spec 891 5 892
spec 886 730 893
= 842 1
= 414 1
= 769 844
= 1 242
refl 109
law 899
subst 898 109 17 880 900
refl 737
law 902
subst 897 17 109 901 903
= 1 769
subst 905 737 385 345 903
subst 896 737 882 904 906
subst 895 385 882 907 345
mp 883 894 908
mp 285 881 909
intro 910
intro 911
mp 738 345 345
intro 913
intro 914
mp 740 345 915
intro 916
dne 917
mp 738 912 918
intro 919
mp 146 345 345
intro 921
intro 922
mp 740 345 923
intro 924
dne 925
mp 146 920 926
intro 927
= 264 5
imp 929 76
all 930
imp 931 76
* 1 94
+ 933 17
= 934 414
imp 935 76
imp 932 936
imp 937 76
subst 938 242 166 345 345
mp 741 928 939
intro 940
mp 732 345 345
intro 942
intro 943
mp 734 345 944
intro 945
dne 946
mp 732 941 947
intro 948
mp 729 345 345
intro 950
intro 951
mp 734 345 952
intro 953
dne 954
mp 729 949 955
intro 956
= 384 5
imp 958 76
all 959
imp 960 76
* 1 242
+ 962 109
= 963 414
imp 964 76
imp 961 965
imp 966 76
subst 967 242 166 345 345
mp 735 957 968
mp 725 345 969
intro 970
gen 971
mp 676 721 972
intro 973
dne 974
intro 975
intro 976
gen 977
gen 978
gen 979
gen 980
gen 981
gen 982
mp 297 673 983
intro 984
* 243 17
+ 986 109
s 987
+ 988 1
= 989 987
imp 990 76
all 991
imp 992 76
spec 154 249 345
* 243 5
+ 995 94
+ 996 1
= 997 987
imp 998 76
all 999
imp 1000 76
= 989 996
imp 1002 76
all 1003
imp 1004 76
* 412 94
+ 1006 242
s 1007
+ 1008 1
* 412 17
+ 1010 109
= 1009 1011
imp 1012 76
all 1013
imp 1014 76
+ 1011 1
= 1016 5
imp 1017 76
all 1018
imp 1019 76
= 1009 5
imp 1021 76
all 1022
imp 1023 76
imp 1020 1024
imp 1015 1025
* 861 109
+ 1027 385
s 1028
+ 1029 1
= 1030 17
imp 1031 76
all 1032
imp 1033 76
= 1030 5
imp 1035 76
all 1036
imp 1037 76
imp 90 1038
imp 1034 1039
all 1040
s 249
spec 107 1042 345
spec 1041 252 1043
spec 1026 249 1044
+ 986 243
+ 1046 1
= 1047 996
imp 1048 76
all 1049
imp 1050 76
= 989 1046
imp 1052 76
all 1053
imp 1054 76
+ 1006 412
= 1009 1056
imp 1057 76
all 1058
imp 1059 76
+ 1056 1
= 1061 5
imp 1062 76
all 1063
imp 1064 76
imp 1065 1024
imp 1060 1066
+ 248 240
spec 1041 1068 1043
spec 1067 252 1069
+ 986 240
+ 1071 1
= 1072 1046
imp 1073 76
all 1074
imp 1075 76
= 989 1071
imp 1077 76
all 1078
imp 1079 76
+ 1006 243
= 1009 1081
imp 1082 76
all 1083
imp 1084 76
+ 1081 1
= 1086 5
imp 1087 76
all 1088
imp 1089 76
imp 1090 1024
imp 1085 1091
+ 248 263
spec 1041 1093 1043
spec 1092 1068 1094
= 1042 1093
= 988 1
imp 1097 1024
spec 92 1042 345
spec 1098 1093 1099
= 1 1071
addS 248 94
law 1102
refl 1093
law 1104
subst 1101 1093 1042 1103 1105
mp 1096 1100 1106
mp 1080 1095 1107
+ 986 1
= 1109 986
imp 1110 76
all 1111
imp 1112 76
+ 1006 1
= 1114 1006
imp 1115 76
all 1116
imp 1117 76
+ 1006 5
= 1086 1119
imp 1120 76
all 1121
imp 1122 76
imp 961 1123
imp 1118 1124
+ 1027 1
= 1126 1027
imp 1127 76
all 1128
imp 1129 76
+ 1027 17
+ 1131 1
+ 1027 5
= 1132 1133
imp 1134 76
all 1135
imp 1136 76
imp 90 1137
imp 1130 1138
all 1139
s 442
* 1141 242
+ 1142 1
= 1143 94
imp 1144 76
all 1145
imp 1146 76
+ 1142 17
+ 1148 1
= 1149 117
imp 1150 76
all 1151
imp 1152 76
imp 90 1153
imp 1147 1154
all 1155
all 1156
spec 126 248 345
spec 1157 248 1158
spec 1140 263 1159
spec 1125 240 1160
spec 79 248 345
mp 1113 1161 1162
mp 247 1163 345
mp 1076 1108 1164
mp 1055 1070 1165
+ 995 1
= 1167 996
imp 1168 76
all 1169
imp 1170 76
= 1047 995
imp 1172 76
all 1173
imp 1174 76
= 1061 1010
imp 1176 76
all 1177
imp 1178 76
+ 1010 1
= 1180 5
imp 1181 76
all 1182
imp 1183 76
imp 1184 1065
imp 1179 1185
+ 1027 861
+ 1187 1
= 1188 17
imp 1189 76
all 1190
imp 1191 76
= 1188 5
imp 1193 76
all 1194
imp 1195 76
imp 90 1196
imp 1192 1197
all 1198
spec 107 1068 345
spec 1199 251 1200
spec 1186 252 1201
* 243 141
+ 1203 1
= 1204 995
imp 1205 76
all 1206
imp 1207 76
= 1047 1203
imp 1209 76
all 1210
imp 1211 76
* 412 263
= 1061 1213
imp 1214 76
all 1215
imp 1216 76
+ 1213 1
= 1218 5
imp 1219 76
all 1220
imp 1221 76
imp 1222 1065
imp 1217 1223
* 240 6
spec 1199 1225 1200
spec 1224 251 1226
= 1068 1225
= 1046 1
imp 1229 1065
spec 92 1068 345
spec 1230 1225 1231
= 1 1203
mulS 240 5
law 1234
refl 1225
law 1236
subst 1233 1225 1068 1235 1237
mp 1228 1232 1238
mp 1212 1227 1239
= 384 243
imp 1241 76
all 1242
imp 1243 76
= 413 412
imp 1245 76
all 1246
imp 1247 76
* 412 5
= 1218 1249
imp 1250 76
all 1251
imp 1252 76
imp 932 1253
imp 1248 1254
= 862 861
imp 1256 76
all 1257
imp 1258 76
* 861 17
+ 1260 1
* 861 5
= 1261 1262
imp 1263 76
all 1264
imp 1265 76
imp 90 1266
imp 1259 1267
all 1268
+ 1141 1
= 1270 94
imp 1271 76
all 1272
imp 1273 76
* 1141 17
+ 1275 1
= 1276 130
imp 1277 76
all 1278
imp 1279 76
imp 90 1280
imp 1274 1281
all 1282
all 1283
spec 139 240 345
spec 1284 240 1285
spec 1269 6 1286
spec 1255 1 1287
spec 79 240 345
mp 1244 1288 1289
mp 159 1290 345
mp 1208 1240 1291
mp 1175 1202 1292
= 252 252
spec 1169 17 345
refl 252
law 1296
mp 1294 1295 1297
intro 1298
mp 1171 1293 1299
mp 1051 1166 1300
mp 1005 1045 1301
= 252 249
= 996 1
imp 1304 1020
spec 92 252 345
spec 1305 249 1306
= 1 987
refl 249
law 1309
subst 1308 249 242 345 1310
subst 1304 242 249 1311 345
mp 1303 1307 1312
mp 1001 1302 1313
mp 993 994 1314
intro 1315
imp 177 76
spec 238 1 345
spec 237 5 1318
mp 1317 1319 345
mp 159 1316 1320
intro 1321
dne 1322
intro 1323
intro 1324
intro 1325
gen 1326
gen 1327
gen 1328
gen 1329
gen 1330
gen 1331
mp 262 985 1332
intro 1333
imp 642 76
spec 183 1 345
spec 182 5 1336
imp 103 76
= 8 94
imp 1339 76
all 1340
imp 1341 76
imp 1338 1342
spec 179 5 345
spec 1343 1 1344
mp 173 1345 345
mp 177 1337 1346
imp 286 103
spec 92 5 345
spec 1348 1 1349
subst 642 1 5 345 651
mp 86 1350 1351
mp 90 345 1352
intro 1353
mp 1335 1347 1354
intro 1355
gen 1356
gen 1357
mp 239 1334 1358
intro 1359
spec 171 1 345
imp 230 576
spec 162 0 345
spec 1362 1 1363
mp 230 1364 345
subst 642 1 0 345 651
mp 575 1365 1366
intro 1367
mp 165 1361 1368
intro 1369
gen 1370
mp 232 1360 1371
intro 1372
+ 128 130
* 94 17
+ 1375 279
+ 1376 201
+ 1374 1377
= 1378 1
* 1 17
* 5 17
* 5 94
+ 1381 1382
+ 933 1383
+ 1380 1384
+ 1374 204
+ 1376 1386
= 1 1387
= 1387 1
+ 933 1381
+ 1380 1382
+ 1390 1391
* 5 109
* 17 94
+ 1393 1394
* 17 109
+ 1382 1396
+ 1395 1397
= 1398 1
+ 1380 1383
+ 933 1400
+ 1382 1
+ 1393 1402
+ 1393 1
+ 1382 1404
= 1403 1405
* 17 242
+ 1407 8
+ 1407 1
+ 5 1409
= 1408 1410
all 1411
spec 34 933 345
spec 1412 1380 1413
spec 1406 1383 1414
+ 1381 1391
+ 933 1416
+ 1394 1397
+ 1393 1418
= 1419 1404
+ 1394 1402
+ 1394 1
+ 1382 1422
= 1421 1423
* 94 109
+ 1425 8
+ 1425 1
+ 5 1427
= 1426 1428
all 1429
spec 34 1381 345
spec 1430 1380 1431
spec 1424 1382 1432
refl 1417
law 1434
subst 1420 1416 1400 1433 1435
+ 1395 1
+ 1393 1422
= 1437 1438
+ 1407 5
+ 1440 1
= 1441 1408
all 1442
spec 23 933 345
spec 1443 1381 1444
spec 1439 1391 1445
subst 1399 1417 1401 1436 1446
subst 1399 1401 1385 1415 1447
+ 1390 205
+ 1395 1386
= 1450 1437
= 1386 1
+ 1391 0
add0 1391
law 1454
+ 1391 204
+ 1397 204
+ 1397 1
= 1457 1458
= 204 1
+ 0 0
add0 0
law 1462
+ 0 198
= 1464 2
= 198 1
mul0 0
law 1467
* 1 0
= 198 1469
= 197 1
+ 0 196
= 1472 2
= 196 1
+ 193 193
+ 193 1475
* 1476 0
mul0 1476
law 1478
= 196 1469
= 195 1
+ 1475 193
+ 1475 1
+ 193 226
= 1483 1484
+ 193 5
+ 1486 1
+ 193 8
= 1487 1488
all 1489
spec 23 193 345
spec 1490 193 1491
spec 1485 193 1492
s 1475
= 1 1482
= 1482 1
+ 1475 0
s 1497
= 1498 166
add0 1475
law 1500
refl 1498
law 1502
subst 1499 1497 1475 1501 1503
addS 1475 0
law 1505
subst 1496 1498 1494 1504 1506
refl 1482
law 1508
subst 1495 1482 1494 1507 1509
= 195 166
= 1 1475
= 1475 1
+ 193 0
s 1514
= 1515 166
add0 193
law 1517
refl 1515
law 1519
subst 1516 1514 193 1518 1520
addS 193 0
law 1522
subst 1513 1515 194 1521 1523
refl 1475
law 1525
subst 1512 1475 194 1524 1526
refl 195
law 1528
subst 1511 194 1475 1527 1529
subst 1481 1494 1482 1510 1530
subst 1481 1482 1476 1493 1531
refl 196
law 1533
subst 1480 195 1476 1532 1534
subst 1474 1477 0 1479 1535
refl 1472
law 1537
subst 1473 196 0 1536 1538
+ 1 196
= 197 1540
refl 197
law 1542
subst 1541 192 0 1468 1543
subst 1471 1472 1461 1539 1544
subst 1471 1461 0 1463 1545
refl 198
law 1547
subst 1470 197 0 1546 1548
subst 1466 192 0 1468 1549
refl 1464
law 1551
subst 1465 198 0 1550 1552
+ 1 198
= 204 1554
= 200 1
= 200 1469
= 199 1
+ 0 192
= 1559 2
refl 1559
law 1561
subst 1560 192 0 1468 1562
+ 1 192
= 199 1564
refl 199
law 1566
subst 1565 196 0 1536 1567
subst 1558 1559 1461 1563 1568
subst 1558 1461 0 1463 1569
refl 200
law 1571
subst 1557 199 0 1570 1572
subst 1556 192 0 1468 1573
refl 204
law 1575
subst 1555 200 0 1574 1576
subst 1460 1464 1461 1553 1577
subst 1460 1461 0 1463 1578
refl 1456
law 1580
subst 1459 204 0 1579 1581
+ 1 204
= 1386 1583
= 1374 1
+ 1382 1380
+ 1396 1
+ 1 1396
= 1587 1588
spec 15 1382 345
spec 1589 1380 1590
+ 1382 63
+ 1396 130
= 1593 1587
= 190 933
spec 59 17 345
spec 1595 1 1596
refl 1592
law 1598
subst 1594 63 1380 1597 1599
+ 1 130
= 1374 1601
* 1 109
= 361 1603
spec 59 94 345
spec 1604 5 1605
refl 189
law 1607
subst 1602 130 1382 1606 1608
subst 1585 1592 1586 1600 1609
subst 1585 1586 1391 1591 1610
refl 205
law 1612
subst 1584 189 1391 1611 1613
subst 1452 1456 1453 1582 1614
subst 1452 1453 1391 1455 1615
refl 1449
law 1617
subst 1451 205 1391 1616 1618
+ 1 1386
= 1387 1620
= 1376 1
+ 1381 933
+ 1 1394
= 1422 1624
spec 15 1381 345
spec 1625 933 1626
+ 1381 190
+ 1394 279
= 1629 1422
spec 1604 1 1605
refl 1628
law 1632
subst 1630 190 933 1631 1633
+ 1 279
= 1376 1635
spec 1595 5 1596
refl 191
law 1638
subst 1636 62 1381 1637 1639
subst 1622 1628 1623 1634 1640
subst 1622 1623 1390 1627 1641
refl 206
law 1643
subst 1621 191 1390 1642 1644
subst 1389 1449 1392 1619 1645
subst 1389 1392 1385 1448 1646
subst 1388 206 1385 1647 1644
+ 1391 1390
+ 1397 1395
= 1650 1
+ 1382 1390
+ 1380 1652
+ 1396 1395
+ 1382 1654
= 1655 1402
= 1654 1
+ 1382 1381
+ 933 1658
+ 1396 1394
+ 1393 1660
= 1661 1404
spec 1589 1381 1590
refl 1659
law 1664
subst 1662 1658 1383 1663 1665
+ 1396 1404
+ 1393 1587
= 1667 1668
* 94 242
+ 1670 8
+ 1670 1
+ 5 1672
= 1671 1673
all 1674
spec 34 1382 345
spec 1675 933 1676
spec 1669 1381 1677
subst 1657 1659 1384 1666 1678
refl 1653
law 1680
subst 1656 1652 1384 1679 1681
+ 1382 1587
= 1458 1683
+ 1396 5
+ 1685 1
+ 1396 8
= 1686 1687
all 1688
spec 23 1380 345
spec 1689 1382 1690
spec 1684 1390 1691
subst 1651 1653 1385 1682 1692
+ 1391 202
+ 1397 1377
= 1695 1458
= 1377 1
+ 1390 0
add0 1390
law 1699
+ 1390 201
+ 1395 201
= 1702 1437
= 201 1
+ 0 200
= 1705 2
refl 1705
law 1707
subst 1706 200 0 1574 1708
+ 1 200
= 201 1710
refl 201
law 1712
subst 1711 198 0 1550 1713
subst 1704 1705 1461 1709 1714
subst 1704 1461 0 1463 1715
refl 1701
law 1717
subst 1703 201 0 1716 1718
+ 1 201
= 1377 1720
refl 202
law 1722
subst 1721 191 1390 1642 1723
subst 1697 1701 1698 1719 1724
subst 1697 1698 1390 1700 1725
refl 1694
law 1727
subst 1696 202 1390 1726 1728
+ 1 1377
= 1378 1730
refl 203
law 1732
subst 1731 189 1391 1611 1733
subst 1379 1694 1649 1729 1734
subst 1379 1649 1385 1693 1735
subst 1379 1385 206 1648 1736
mp 207 345 1737
* 109 0
+ 209 1739
* 0 17
+ 1741 211
+ 1740 1742
+ 0 1743
= 1744 1
+ 1739 209
+ 1746 1742
+ 0 1747
= 1 1748
= 1748 1
= 1748 2
= 1747 1
+ 0 212
+ 0 1742
= 1754 2
= 1742 1
+ 0 48
+ 0 211
= 1758 2
spec 49 1 345
refl 1757
law 1761
subst 1759 48 0 1760 1762
+ 1 211
= 1742 1764
spec 49 5 345
refl 212
law 1767
subst 1765 211 0 1766 1768
subst 1756 1757 1461 1763 1769
subst 1756 1461 0 1463 1770
refl 1753
law 1772
subst 1755 212 0 1771 1773
+ 1 1742
= 1747 1775
= 1746 1
+ 0 208
+ 0 209
= 1779 2
mul0 17
law 1781
refl 1778
law 1783
subst 1780 208 0 1782 1784
+ 1 209
= 1746 1786
mul0 94
law 1788
refl 215
law 1790
subst 1787 209 0 1789 1791
subst 1777 1778 1461 1785 1792
subst 1777 1461 0 1463 1793
refl 216
law 1795
subst 1776 215 0 1794 1796
subst 1752 1753 1461 1774 1797
subst 1752 1461 0 1463 1798
refl 217
law 1800
subst 1751 216 0 1799 1801
subst 1750 1461 0 1463 1802
subst 1749 217 0 1803 1801
= 1744 2
= 1743 1
= 1743 1775
= 1740 1
+ 0 1739
= 1809 2
refl 1779
law 1811
subst 1810 209 0 1789 1812
+ 1 1739
= 1740 1814
refl 210
law 1816
subst 1815 208 0 1782 1817
subst 1808 1779 1461 1813 1818
subst 1808 1461 0 1463 1819
refl 213
law 1821
subst 1807 210 0 1820 1822
subst 1806 1753 1461 1774 1823
subst 1806 1461 0 1463 1824
refl 214
law 1826
subst 1805 213 0 1825 1827
subst 1745 1461 0 1463 1828
subst 1745 0 217 1804 1829
mp 218 1738 1830
intro 1831
gen 1832
gen 1833
gen 1834
gen 1835
mp 225 1373 1836
intro 1837
= 142 17
imp 1839 76
all 1840
imp 1841 76
spec 154 5 345
= 264 17
imp 1844 76
all 1845
imp 1846 76
imp 90 932
imp 1847 1848
= 241 17
imp 1850 76
all 1851
imp 1852 76
imp 90 693
imp 1853 1854
all 1855
spec 107 6 345
spec 1856 1 1857
spec 1849 5 1858
imp 287 932
imp 103 1860
spec 183 5 345
spec 1861 1 1862
mp 90 1863 345
mp 160 1864 345
mp 159 1859 1865
mp 177 1866 345
mp 1842 1843 1867
intro 1868
dne 1869
intro 1870
intro 1871
gen 1872
gen 1873
mp 188 1838 1874
intro 1875
mp 165 1361 345
= 241 94
imp 1878 76
all 1879
imp 1880 76
spec 1879 1 345
+ 240 5
= 1883 1
= 1 115
refl 117
law 1886
subst 1885 117 17 345 1887
refl 17
law 1889
subst 321 17 117 1888 1890
= 1883 110
= 1 17
refl 5
law 1894
subst 1893 5 166 345 1895
+ 1 94
+ 193 1897
+ 94 166
+ 109 6
= 1 1900
= 1900 1
+ 94 226
+ 109 1486
= 1904 1
+ 193 95
+ 109 5
+ 193 1907
= 1908 226
= 110 884
spec 15 94 345
spec 1910 1 1911
refl 1906
law 1913
subst 1909 95 1897 1912 1914
+ 109 226
+ 193 110
= 1916 1917
+ 242 8
+ 5 746
= 1919 1920
all 1921
spec 34 94 345
spec 1922 193 1923
spec 1918 1 1924
subst 1905 1906 1898 1915 1925
= 1900 110
= 6 1
+ 1 193
spec 15 1 345
spec 14 193 1930
+ 5 193
= 1 1932
= 1932 1
+ 1 0
s 1935
+ 5 0
s 1937
= 1938 166
add0 1
law 1940
refl 1936
law 1942
subst 1939 1935 1 1941 1943
addS 1 0
law 1945
subst 1934 1936 166 1944 1946
refl 1929
law 1948
subst 1933 1929 166 1947 1949
subst 1928 1929 226 1931 1950
refl 1899
law 1952
subst 1927 166 226 1951 1953
subst 1902 1903 1898 1926 1954
subst 1901 1899 1898 1955 1953
+ 193 94
+ 1957 1
+ 193 109
+ 1959 5
= 1960 1
+ 1959 1
= 1962 1917
spec 1490 94 1491
spec 1963 1 1964
subst 1961 1906 1898 1915 1965
= 1883 13
= 240 1
+ 94 193
spec 1910 193 1911
+ 109 193
= 1 1971
= 1971 1
+ 94 0
s 1974
+ 109 0
s 1976
= 1977 166
add0 94
law 1979
refl 1975
law 1981
subst 1978 1974 94 1980 1982
addS 94 0
law 1984
subst 1973 1975 263 1983 1985
refl 1969
law 1987
subst 1972 1969 263 1986 1988
subst 1968 1969 1957 1970 1989
refl 264
law 1991
subst 1967 263 1957 1990 1992
subst 1884 1958 1898 1966 1993
subst 1884 1898 1899 1956 1994
subst 1892 166 5 1896 1995
subst 1884 117 17 1891 1996
mp 1844 1882 1997
intro 1998
mp 1881 345 1999
intro 2000
gen 2001
mp 169 1877 2002
intro 2003
dne 2004
mp 1847 345 2005
intro 2006
= 94 1
= 94 95
= 1 1974
+ 17 0
add0 17
law 2012
refl 2011
law 2014
subst 2010 2011 17 2013 2015
subst 2009 0 1 1366 2016
subst 2008 25 5 345 2017
mp 37 345 2018
intro 2019
dne 2020
mp 1847 345 2021
intro 2022
mp 165 2007 2023
intro 2024
dne 2025
mp 1847 345 2026
intro 2027
gen 2028
mp 89 345 2029
intro 2030
dne 2031
intro 2032
intro 2033
gen 2034
gen 2035
mp 184 1876 2036
intro 2037
imp 159 76
= 8 141
imp 2040 76
all 2041
imp 2042 76
imp 2039 2043
all 2044
imp 179 2045
all 2046
imp 84 76
= 8 0
imp 2049 76
all 2050
imp 2051 76
imp 2048 2052
all 2053
ind 179
spec 84 1 345
mp 84 345 2056
intro 2057
dne 2058
intro 2059
gen 2060
mp 2054 2055 2061
= 25 263
imp 2063 76
all 2064
imp 2065 76
= 8 240
imp 2067 76
all 2068
imp 2069 76
spec 148 1 345
spec 147 17 2071
= 110 5
imp 2073 76
all 2074
imp 2075 76
imp 2076 76
imp 2077 776
spec 2078 1 345
imp 2076 729
spec 148 17 345
spec 2080 1 2081
mp 103 2082 345
subst 693 166 5 1896 2083
mp 1847 345 2084
intro 2085
mp 1338 2079 2086
mp 1342 2072 2087
subst 2070 166 5 1896 2088
mp 2066 345 2089
intro 2090
gen 2091
mp 169 1877 2092
intro 2093
dne 2094
mp 2043 345 2095
intro 2096
= 8 263
imp 2098 76
all 2099
imp 2100 76
spec 84 6 345
subst 2101 0 1 1366 2102
mp 2043 345 2103
intro 2104
mp 165 2097 2105
intro 2106
dne 2107
intro 2108
gen 2109
intro 2110
gen 2111
mp 2047 2062 2112
mp 180 2038 2113
intro 2114
= 166 0
imp 2116 76
= 6 166
imp 2118 76
all 2119
imp 2120 76
imp 2117 2121
imp 171 2122
all 2123
= 0 0
imp 2125 76
= 0 166
imp 2127 76
all 2128
imp 2129 76
imp 2126 2130
ind 171
mp 2125 345 584
intro 2133
dne 2134
intro 2135
mp 2131 2132 2136
= 166 166
spec 2119 1 345
refl 166
law 2140
mp 2138 2139 2141
intro 2142
intro 2143
intro 2144
gen 2145
mp 2124 2137 2146
mp 172 2115 2147
intro 2148
mp 159 1859 345
spec 92 1 345
spec 91 5 2151
subst 1893 5 1 345 1895
mp 642 2152 2153
mp 177 2150 2154
mp 1842 1843 2155
intro 2156
intro 2157
gen 2158
gen 2159
mp 163 2149 2160
intro 2161
nz 1
law 2163
+ 5 166
= 2165 1937
+ 1 6
= 2167 1935
= 6 0
imp 2168 2169
+ 1 141
= 2171 13
= 141 5
imp 2172 2173
all 2174
spec 46 166 345
spec 2175 0 2176
spec 2170 5 2177
+ 17 6
= 2179 1
+ 141 5
= 2181 1
= 1 2011
add0 5
law 2184
refl 1937
law 2186
subst 2183 1937 5 2185 2187
subst 2182 5 1937 2188 345
+ 193 13
= 1 2181
+ 193 17
+ 2192 5
= 2193 1
+ 193 18
= 2195 226
= 25 42
spec 15 5 345
spec 2197 1 2198
refl 1488
law 2200
subst 2196 8 13 2199 2201
+ 2192 1
+ 193 25
= 2203 2204
spec 1490 5 1491
spec 2205 1 2206
subst 2194 1488 2190 2202 2207
= 2181 13
= 141 1
spec 2197 193 2198
+ 17 193
= 1 2212
= 2212 1
s 2011
= 2215 166
refl 1938
law 2217
subst 2216 1937 5 2185 2218
addS 5 0
law 2220
subst 2214 1938 6 2219 2221
refl 1932
law 2223
subst 2213 1932 6 2222 2224
subst 2210 1932 1486 2211 2225
refl 7
law 2227
subst 2209 6 1486 2226 2228
subst 2182 1487 2190 2208 2229
subst 2191 7 2190 2230 2228
+ 5 226
+ 17 1486
= 2233 1
+ 17 226
= 2235 2204
+ 94 8
+ 5 95
= 2237 2238
all 2239
spec 34 5 345
spec 2240 193 2241
spec 2236 1 2242
subst 2234 1488 2190 2202 2243
= 2179 25
refl 2165
law 2246
subst 2245 166 226 1951 2247
subst 2180 2232 2190 2244 2248
subst 2180 2190 7 2231 2249
subst 2180 7 1937 2189 2250
mp 2166 2178 2251
mp 2116 2164 2252
mp 76 345 2253
intro 2254
gen 2255
mp 152 345 2256
intro 2257
dne 2258
intro 2259
gen 2260
mp 155 2162 2261
intro 2262
spec 765 1 345
+ 263 5
= 2265 166
= 1 117
refl 25
law 2268
subst 2267 25 5 345 2269
subst 1893 5 25 2270 1895
= 2265 1
+ 193 42
s 25
s 117
= 1 2275
= 2275 1
+ 42 193
+ 5 94
+ 2279 193
= 2280 1
+ 1 2192
= 2232 1488
spec 34 1 345
spec 33 193 2284
spec 2283 17 2285
+ 1 2212
+ 5 1969
= 2288 8
= 95 1897
spec 15 17 345
spec 2290 193 2291
refl 2287
law 2293
subst 2289 2212 2192 2292 2294
+ 2279 1
= 2296 2238
spec 23 1 345
spec 22 17 2298
spec 2297 193 2299
subst 2281 2287 2282 2295 2300
subst 2281 2282 2273 2286 2301
s 42
= 1 2280
+ 42 0
s 2305
+ 2279 0
s 2307
= 2308 166
add0 42
law 2310
refl 2306
law 2312
subst 2309 2305 42 2311 2313
addS 42 0
law 2315
subst 2281 2306 2303 2314 2316
refl 2278
law 2318
subst 2304 2278 2303 2317 2319
= 2275 166
spec 2290 1 2291
refl 2274
law 2323
subst 2321 25 42 2322 2324
subst 2277 2303 2278 2320 2325
subst 2277 2278 2273 2302 2326
subst 2276 2274 2273 2327 2324
+ 1957 5
= 2329 1
+ 193 117
= 2331 226
refl 2204
law 2333
subst 2332 25 42 2322 2334
= 1958 1906
spec 1490 17 1491
spec 2336 1 2337
subst 2330 2204 2273 2335 2338
= 2265 13
= 263 1
= 1 1969
= 1969 1
= 1975 166
refl 2215
law 2345
subst 2344 2011 17 2013 2346
addS 17 0
law 2348
subst 2343 2215 141 2347 2349
refl 2212
law 2351
subst 2342 2212 141 2350 2352
subst 2341 2212 2192 2292 2353
refl 142
law 2355
subst 2340 141 2192 2354 2356
subst 2272 2203 2273 2339 2357
subst 2272 2273 2274 2328 2358
subst 2266 25 5 2271 2359
mp 143 2264 2360
intro 2361
mp 767 345 2362
intro 2363
gen 2364
mp 89 345 2365
intro 2366
dne 2367
intro 2368
gen 2369
gen 2370
mp 149 2263 2371
intro 2372
* 242 94
+ 2374 1
= 2375 128
imp 2376 76
all 2377
imp 2378 76
* 385 109
+ 2380 1
= 2381 2374
imp 2382 76
all 2383
imp 2384 76
+ 1382 361
+ 2374 2386
= 2387 128
spec 2383 2386 345
+ 1396 57
+ 2380 2390
= 2391 933
+ 242 5
+ 385 17
= 1 2394
refl 2393
law 2396
subst 2395 2393 109 345 2397
subst 898 109 2393 2398 900
* 2394 5
+ 1396 2400
+ 2380 2401
* 2394 1
= 2402 2403
= 1 1907
refl 95
law 2406
subst 2405 95 17 345 2407
subst 321 17 95 2408 1890
= 2402 1
+ 1382 1670
+ 962 2411
+ 57 2412
* 2393 95
* 2394 1907
= 1 2415
= 2415 1
+ 5 242
* 2418 1897
+ 17 385
+ 5 109
* 2420 2421
= 2422 1
+ 57 1382
+ 962 1670
+ 2424 2425
+ 1381 1396
* 5 385
* 109 385
+ 2428 2429
+ 2427 2430
= 2431 1
+ 1382 2425
+ 57 2433
+ 1396 2430
+ 1381 2435
+ 1381 1
= 2436 2437
+ 2428 1
+ 1396 2439
+ 2428 1587
= 2440 2441
spec 1675 962 1676
spec 2442 1670 2443
refl 2434
law 2445
subst 2438 2433 2412 2444 2446
+ 2427 1
+ 1381 1587
= 2448 2449
+ 1394 5
+ 2451 1
+ 1394 8
= 2452 2453
all 2454
spec 23 57 345
spec 2455 1382 2456
spec 2450 2425 2457
subst 2432 2434 2413 2447 2458
* 5 1897
* 242 1897
+ 2460 2461
* 17 2421
* 385 2421
+ 2463 2464
= 2465 1
+ 2424 2461
+ 2427 2464
= 2468 2448
= 2464 1
* 242 1
+ 2471 2374
+ 429 2380
= 2473 1
+ 962 2374
+ 2428 2380
= 2476 2439
* 385 1
* 1 385
= 2478 2479
spec 59 242 345
spec 2480 94 2481
refl 2475
law 2483
subst 2477 2374 1670 2482 2484
+ 1 2380
= 2473 2486
spec 2480 1 2481
refl 2472
law 2489
subst 2487 2471 962 2488 2490
subst 2474 2475 2425 2485 2491
* 385 8
+ 429 2478
= 2493 2494
* 414 8
* 414 1
+ 457 2497
= 2496 2498
all 2499
spec 67 242 345
spec 2500 1 2501
spec 2495 94 2502
subst 2470 2472 2425 2492 2503
refl 2467
law 2505
subst 2469 2461 2425 2504 2506
+ 1 2464
= 2465 2508
= 2463 1
+ 52 1382
+ 62 1396
= 2512 1588
= 63 1380
spec 59 5 345
spec 2514 1 2515
refl 2511
law 2517
subst 2513 52 57 2516 2518
* 94 8
+ 130 190
= 2520 2521
all 2522
spec 67 5 345
spec 2523 1 2524
spec 65 94 2525
subst 2510 2511 2424 2519 2526
refl 2462
law 2528
subst 2509 2460 2424 2527 2529
subst 2466 2467 2426 2507 2530
* 2420 1
+ 63 2478
= 2532 2533
* 117 1
+ 190 52
= 2535 2536
all 2537
spec 73 5 345
spec 2538 242 2539
spec 2534 1897 2540
subst 2423 2462 2426 2531 2541
subst 2423 2426 2413 2459 2542
* 2418 95
* 2420 1907
= 2545 2532
refl 2544
law 2547
subst 2546 95 1897 1912 2548
* 1 1907
= 2415 2550
+ 1 385
= 751 2552
spec 15 242 345
spec 2553 5 2554
refl 2414
law 2556
subst 2551 2393 2418 2555 2557
subst 2417 2544 2419 2549 2558
subst 2417 2419 2413 2543 2559
subst 2416 2414 2413 2560 2557
+ 962 1382
+ 57 2562
+ 1670 2563
+ 2428 1396
+ 1381 2565
+ 2429 2566
= 2567 1
+ 1670 2562
+ 57 2569
+ 2429 2565
+ 1381 2571
= 2572 2437
= 2571 1
+ 1670 1382
+ 962 2575
+ 2429 1396
+ 2428 2577
= 2578 2439
+ 2429 1
+ 1 2429
= 2580 2581
spec 15 1670 345
spec 2582 1382 2583
refl 2576
law 2585
subst 2579 2575 2411 2584 2586
+ 2429 2439
+ 2428 2580
= 2588 2589
* 242 414
+ 2591 8
+ 2591 1
+ 5 2593
= 2592 2594
all 2595
spec 34 1670 345
spec 2596 962 2597
spec 2590 1382 2598
subst 2574 2576 2412 2587 2599
refl 2570
law 2601
subst 2573 2569 2412 2600 2602
+ 2429 2437
+ 1381 2580
= 2604 2605
spec 2596 57 2597
spec 2606 2562 2607
subst 2568 2570 2413 2603 2608
* 2393 1
+ 1382 2610
+ 1670 2611
+ 2429 2401
= 2613 2580
= 2401 1
+ 57 962
+ 1382 2616
+ 1381 2428
+ 1396 2618
= 2619 1
+ 1382 962
+ 57 2621
+ 1396 2428
+ 1381 2623
= 2624 2437
spec 1589 962 1590
refl 2622
law 2627
subst 2625 2621 2562 2626 2628
+ 1396 2437
= 2630 2449
spec 1675 57 1676
spec 2631 962 2632
subst 2620 2622 2563 2629 2633
= 2401 1587
= 2400 1
* 2418 1
* 2420 5
= 2638 1
+ 52 2471
+ 62 429
= 2641 1
+ 57 2471
+ 1381 429
= 2644 2437
refl 2643
law 2646
subst 2645 2471 962 2488 2647
+ 1 429
= 2641 2649
refl 2640
law 2651
subst 2650 52 57 2516 2652
subst 2642 2643 2616 2648 2653
spec 2534 1 2540
subst 2639 2640 2616 2654 2655
= 2400 57
refl 2610
law 2658
subst 2657 2393 2418 2555 2659
subst 2636 2637 2616 2656 2660
refl 2611
law 2662
subst 2635 2610 2616 2661 2663
subst 2615 2617 2563 2634 2664
refl 2612
law 2666
subst 2614 2611 2563 2665 2667
+ 1 2401
= 2402 2669
+ 2374 2611
refl 2671
law 2672
subst 2670 2374 1670 2482 2673
subst 2410 2612 2564 2668 2674
subst 2410 2564 2413 2609 2675
subst 2410 2413 2414 2561 2676
subst 2404 95 17 2409 2677
subst 2392 2393 109 2399 2678
mp 2388 2389 2679
intro 2680
mp 2385 345 2681
intro 2682
gen 2683
mp 98 345 2684
intro 2685
dne 2686
mp 2379 345 2687
intro 2688
gen 2689
mp 113 345 2690
intro 2691
dne 2692
intro 2693
intro 2694
gen 2695
gen 2696
gen 2697
gen 2698
mp 140 2373 2699
intro 2700
+ 242 94
+ 2702 1
= 2703 115
imp 2704 76
all 2705
imp 2706 76
+ 385 109
+ 2708 1
= 2709 2702
imp 2710 76
all 2711
imp 2712 76
+ 2702 8
= 2714 115
spec 2711 8 345
+ 2708 18
= 2717 1897
+ 2394 1
= 2717 2719
= 2717 1
+ 94 242
+ 5 2722
+ 1 2723
+ 2393 95
+ 2394 1907
= 1 2726
= 2726 1
+ 2418 1897
+ 2420 2421
= 2730 1
+ 1 2722
+ 5 2732
spec 2240 1 2241
spec 32 2722 2734
+ 242 1897
+ 5 2736
+ 385 2421
+ 17 2738
= 2739 25
= 2738 1
+ 1 2702
+ 5 2708
= 2743 8
spec 2553 94 2554
refl 2742
law 2746
subst 2744 2702 2722 2745 2747
+ 385 8
+ 5 751
= 2749 2750
+ 414 8
+ 414 1
+ 5 2753
= 2752 2754
all 2755
spec 34 242 345
spec 2756 1 2757
spec 2751 94 2758
subst 2741 2742 2732 2748 2759
refl 2737
law 2761
subst 2740 2736 2732 2760 2762
+ 2420 1
+ 17 751
= 2764 2765
+ 117 1
= 2767 2237
all 2768
spec 23 5 345
spec 2769 242 2770
spec 2766 1897 2771
subst 2731 2737 2733 2763 2772
subst 2731 2733 2724 2735 2773
+ 2418 95
+ 2420 1907
= 2776 2764
refl 2775
law 2778
subst 2777 95 1897 1912 2779
+ 1 1907
= 2726 2781
refl 2725
law 2783
subst 2782 2393 2418 2555 2784
subst 2728 2775 2729 2780 2785
subst 2728 2729 2724 2774 2786
subst 2727 2725 2724 2787 2784
+ 2722 13
+ 109 385
+ 5 17
+ 2790 2791
= 2792 1
+ 1 2418
+ 94 2794
+ 5 2420
+ 109 2796
= 2797 1
+ 94 2418
+ 1 2799
+ 109 2420
+ 5 2801
= 2802 8
+ 109 25
+ 17 110
= 2804 2805
spec 1922 5 1923
spec 2806 242 2807
refl 2800
law 2809
subst 2803 2799 2723 2808 2810
+ 109 8
+ 5 110
= 2812 2813
spec 1922 1 1923
spec 2814 2418 2815
subst 2798 2800 2724 2811 2816
+ 242 13
+ 94 2818
+ 385 2791
+ 109 2820
= 2821 110
= 2820 1
+ 1 2393
+ 5 2394
= 2825 8
refl 2824
law 2827
subst 2826 2393 2418 2555 2828
spec 2751 5 2758
subst 2823 2824 2794 2829 2830
refl 2819
law 2832
subst 2822 2818 2794 2831 2833
+ 2790 1
+ 109 751
= 2835 2836
+ 2393 1
= 2838 1919
all 2839
spec 23 94 345
spec 2840 242 2841
spec 2837 13 2842
subst 2793 2819 2795 2834 2843
subst 2793 2795 2724 2817 2844
+ 2722 8
+ 2790 18
= 2847 2835
refl 2846
law 2849
subst 2848 8 13 2199 2850
+ 1 18
= 2717 2852
refl 2714
law 2854
subst 2853 2702 2722 2745 2855
subst 2721 2846 2789 2851 2856
subst 2721 2789 2724 2845 2857
subst 2721 2724 2725 2788 2858
subst 2720 95 17 2409 2859
subst 2718 2393 109 2399 2860
mp 2715 2716 2861
intro 2862
mp 2713 345 2863
intro 2864
gen 2865
mp 98 345 2866
intro 2867
dne 2868
mp 2707 345 2869
intro 2870
gen 2871
mp 113 345 2872
intro 2873
dne 2874
intro 2875
intro 2876
gen 2877
gen 2878
gen 2879
gen 2880
mp 127 2701 2881
intro 2882
= 110 17
imp 2884 76
all 2885
imp 2886 76
= 2812 17
spec 748 8 345
+ 242 18
= 2890 1
= 2890 13
= 1 109
+ 242 17
= 1 2894
refl 1907
law 2896
subst 2895 1907 94 345 2897
refl 94
law 2899
subst 2893 94 1907 2898 2900
+ 1 2421
+ 1907 1
+ 2894 5
= 1 2904
= 2904 1
+ 2421 1
+ 17 242
+ 2908 5
= 2909 1
+ 5 884
spec 32 109 2734
+ 17 2393
= 2913 25
= 746 887
spec 15 109 345
spec 2915 1 2916
refl 2813
law 2918
subst 2914 110 884 2917 2919
+ 2908 1
+ 17 746
= 2921 2922
spec 2769 109 2770
spec 2923 1 2924
subst 2910 2813 2911 2920 2925
subst 2910 2911 2902 2912 2926
= 2904 13
spec 2915 5 2916
refl 2903
law 2930
subst 2928 1907 2421 2929 2931
subst 2906 2907 2902 2927 2932
subst 2905 2903 2902 2933 2931
+ 109 13
+ 242 2791
= 2936 1
+ 5 2894
= 2938 8
refl 2781
law 2940
subst 2939 1907 2421 2929 2941
all 2751
spec 34 109 345
spec 2943 1 2944
spec 1921 5 2945
subst 2937 2781 2902 2942 2946
= 2890 746
refl 2812
law 2949
subst 2948 8 13 2199 2950
subst 2891 2935 2902 2947 2951
subst 2891 2902 2903 2934 2952
subst 2892 1907 94 2901 2953
subst 2891 95 17 2409 2954
mp 2888 2889 2955
intro 2956
mp 750 345 2957
intro 2958
gen 2959
mp 98 345 2960
intro 2961
dne 2962
mp 2887 345 2963
intro 2964
gen 2965
mp 98 345 2966
intro 2967
dne 2968
intro 2969
intro 2970
gen 2971
gen 2972
gen 2973
mp 108 2883 2974
intro 2975
= 1937 1
spec 88 0 345
= 2011 1
subst 2979 5 1 345 2185
mp 2977 2978 2980
intro 2981
intro 2982
gen 2983
gen 2984
mp 93 2976 2985
intro 2986
spec 82 1 345
spec 3 1 345
mp 3 2988 2989
intro 2990
gen 2991
mp 85 2987 2992
intro 2993
= 1935 1
spec 77 0 345
mp 2995 2996 1941
intro 2997
gen 2998
mp 80 2994 2999
intro 3000
+ 94 17
* 3002 5
= 3003 1
* 1 18
* 5 3002
= 3006 1
+ 1380 57
= 1658 1
+ 63 57
+ 130 1381
+ 130 1
= 3011 3012
spec 59 1 345
spec 58 5 3014
refl 3010
law 3016
subst 3013 57 52 3015 3017
+ 1 1381
= 1658 3019
spec 58 17 3014
refl 3008
law 3022
subst 3020 1380 63 3021 3023
subst 3009 3010 70 3018 3024
* 5 95
+ 1382 52
= 3026 3027
spec 67 1 345
spec 66 17 3029
spec 3028 5 3030
subst 3007 3008 70 3025 3031
* 3002 1
* 1 3002
= 3033 3034
spec 59 18 345
spec 3035 1 3036
subst 3004 3005 70 3032 3037
gen 3038
gen 3039
gen 3040
mp 74 3001 3041
intro 3042
* 17 2165
* 17 166
+ 62 3045
= 3044 3046
imp 65 3047
all 3048
* 5 1935
* 5 0
+ 52 3051
= 3050 3052
ind 65
* 17 1937
= 3055 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 3059 3060
= 1 208
mul0 5
law 3063
refl 3051
law 3065
subst 3062 3051 0 3064 3066
refl 3058
law 3068
subst 3061 0 3051 3067 3069
= 1 3059
add0 52
law 3072
subst 3071 3058 52 3073 3069
subst 3057 3058 3052 3070 3074
= 3055 63
refl 3050
law 3077
subst 3076 1935 1 1941 3078
subst 3056 52 3052 3075 3079
mp 3053 3054 3080
* 94 2179
= 3082 1
* 17 9
s 18
* 94 3085
= 3086 1
+ 61 17
* 94 18
+ 3089 94
= 3090 1
+ 64 17
+ 1375 130
+ 3093 94
= 3094 1
+ 63 17
+ 62 3096
+ 130 94
+ 1375 3098
+ 1375 1
= 3099 3100
* 94 6
= 1 3102
mulS 17 1
law 3104
refl 3045
law 3106
subst 3103 3045 3096 3105 3107
refl 3097
law 3109
subst 3101 3096 3045 3108 3110
+ 3093 1
+ 1375 3012
= 3112 3113
+ 269 5
+ 3115 1
+ 269 8
= 3116 3117
all 3118
spec 23 62 345
spec 3119 63 3120
spec 3114 17 3121
subst 3095 3097 3046 3111 3122
= 3090 1897
refl 3088
law 3125
subst 3124 61 64 345 3126
subst 3091 3092 3046 3123 3127
mulS 17 8
law 3129
subst 3087 3088 3046 3128 3130
= 3082 190
addS 5 1
law 3133
refl 3044
law 3135
subst 3132 2165 9 3134 3136
subst 3083 3084 3046 3131 3137
intro 3138
gen 3139
mp 3049 3081 3140
gen 3141
gen 3142
mp 68 3043 3143
intro 3144
* 5 166
* 166 5
= 3146 3147
imp 58 3148
all 3149
= 1469 48
ind 58
= 3051 1
= 1 211
refl 48
law 3155
subst 3154 48 0 1760 3156
mul0 1
law 3158
subst 3153 0 48 3157 3159
mp 3151 3152 3160
* 17 6
= 3162 1
+ 52 5
+ 62 17
= 3165 1
+ 57 5
* 6 17
= 1 3168
spec 55 1 345
spec 54 5 3170
refl 3147
law 3172
subst 3169 3147 3167 3171 3173
= 3165 42
refl 3164
law 3176
subst 3175 52 57 345 3177
subst 3166 3167 3147 3174 3178
mulS 5 1
law 3180
subst 3163 3164 3147 3179 3181
intro 3182
gen 3183
mp 3150 3161 3184
gen 3185
mp 60 3145 3186
intro 3187
* 6 166
+ 3146 166
= 3189 3190
imp 54 3191
all 3192
* 166 0
+ 1469 0
= 3194 3195
ind 54
* 6 0
= 3198 1
+ 3051 0
= 1 3200
add0 1469
law 3202
refl 3195
law 3204
subst 3201 3195 1469 3203 3205
= 1 3051
refl 1469
law 3208
subst 3207 1469 0 3159 3209
subst 575 1469 3195 3206 3210
mul0 166
law 3212
subst 3199 0 3195 3211 3213
mp 3196 3197 3214
* 141 6
= 3216 1
+ 51 6
+ 784 141
= 3219 1
+ 53 6
+ 62 5
+ 3222 141
= 3223 1
+ 53 5
s 3225
+ 3222 17
s 3227
= 3228 1
+ 3164 1
s 3230
+ 3165 5
s 3232
= 3233 1
+ 3164 166
+ 3165 6
= 3236 2167
= 1 3162
refl 3146
law 3239
subst 3238 3146 3164 3181 3240
refl 3235
law 3242
subst 3237 3164 3146 3241 3243
= 1 3236
addS 3164 1
law 3246
subst 3245 3235 3231 3247 3243
subst 3234 3235 3190 3244 3248
= 3228 166
+ 3222 1
+ 3060 5
= 3251 3252
+ 1375 5
+ 3254 1
+ 3100 5
= 3255 3256
all 3257
spec 29 52 345
spec 3258 1 3259
spec 3253 5 3260
refl 3226
law 3262
subst 3250 3225 3230 3261 3263
subst 3229 3231 3190 3249 3264
addS 53 5
law 3266
subst 3224 3226 3190 3265 3267
= 3219 2171
refl 3218
law 3270
subst 3269 51 53 345 3271
subst 3220 3221 3190 3268 3272
mulS 6 1
law 3274
subst 3217 3218 3190 3273 3275
intro 3276
gen 3277
mp 3193 3215 3278
gen 3279
mp 56 3188 3280
intro 3281
* 0 166
= 3283 0
imp 49 3284
all 3285
= 192 0
ind 49
mp 3287 3288 1468
* 0 6
= 3290 1
+ 48 0
+ 211 0
= 3293 1
add0 48
law 3295
subst 3294 48 0 345 3296
mulS 0 1
law 3298
subst 3291 3292 0 3297 3299
intro 3300
gen 3301
mp 3286 3289 3302
mp 50 3282 3303
intro 3304
= 95 25
imp 3306 370
= 110 8
imp 3308 463
all 3309
spec 40 17 345
spec 3310 5 3311
spec 3307 1 3312
= 117 1
= 2279 1
spec 14 5 1930
subst 3315 13 8 3316 345
subst 3314 42 8 3317 2322
mp 36 3313 3318
intro 3319
gen 3320
gen 3321
gen 3322
mp 47 3305 3323
intro 3324
+ 17 166
= 3326 2165
imp 3327 37
imp 38 3328
all 3329
= 1937 1935
imp 3331 86
ind 38
subst 2979 1935 1 1941 345
subst 286 1937 1 3334 2188
intro 3335
mp 3332 3333 3336
= 2274 9
inj 25 8
law 3339
+ 94 6
= 3341 1
subst 3342 2165 9 3134 345
= 1 3341
addS 17 1
law 3345
refl 3326
law 3347
subst 3344 3326 2274 3346 3348
subst 2277 3326 9 3343 3349
mp 3338 3340 3350
mp 36 345 3351
intro 3352
intro 3353
gen 3354
mp 3330 3337 3355
gen 3356
gen 3357
mp 41 3325 3358
intro 3359
+ 94 18
= 3361 1
+ 3002 5
= 3363 1
+ 2791 1
+ 17 94
+ 3366 1
+ 17 95
= 3367 3368
spec 2769 17 2770
spec 3369 1 3370
= 3363 13
spec 2290 5 2291
refl 19
law 3374
subst 3372 18 2791 3373 3375
subst 3364 3365 31 3371 3376
= 1 3363
+ 3002 1
+ 94 25
= 3379 3380
= 2903 2812
all 3382
spec 23 17 345
spec 3383 5 3384
spec 3381 1 3385
subst 3378 19 20 3386 3375
subst 3362 19 31 3377 3387
gen 3388
gen 3389
gen 3390
mp 35 3360 3391
intro 3392
+ 17 13
+ 117 17
= 1 3395
spec 3383 1 3384
spec 2768 5 3397
refl 26
law 3399
subst 3396 26 3394 3398 3400
= 3361 95
refl 20
law 3403
subst 3402 8 13 2199 3404
subst 3362 3394 26 3401 3405
subst 3364 20 26 3406 3386
gen 3407
gen 3408
gen 3409
mp 30 3393 3410
intro 3411
+ 18 166
+ 17 2165
= 3413 3414
imp 21 3415
all 3416
+ 8 0
+ 5 1935
= 3418 3419
ind 21
+ 18 0
= 3422 1
= 18 25
= 1 1937
refl 1935
law 3426
subst 3425 1935 1 1941 3427
refl 8
law 3429
subst 3424 1 1935 3428 3430
add0 8
law 3432
subst 3423 8 3419 3431 3433
mp 3420 3421 3434
+ 3002 6
= 3436 1
s 19
s 3363
= 3439 1
s 20
s 3361
= 3442 1
+ 17 9
+ 94 3085
= 3445 95
= 1 2179
subst 3447 2165 9 3134 2247
refl 3444
law 3449
subst 3446 9 2165 3448 3450
= 1 3445
addS 17 8
law 3453
subst 3452 3444 3441 3454 3450
subst 3443 3444 3414 3451 3455
= 3439 166
refl 3438
law 3458
subst 3457 19 20 345 3459
subst 3440 3441 3414 3456 3460
addS 18 1
law 3462
subst 3437 3438 3414 3461 3463
intro 3464
gen 3465
mp 3417 3435 3466
gen 3467
gen 3468
mp 24 3412 3469
intro 3470
+ 166 5
= 2165 3472
imp 14 3473
all 3474
= 1935 2
ind 14
+ 0 5
= 1 3478
refl 2
law 3480
subst 3479 2 1 2989 3481
subst 2977 1 2 3482 1941
mp 3476 3477 3483
= 3085 1
s 13
+ 6 17
= 1 3487
spec 11 1 345
spec 10 5 3489
refl 3472
law 3491
subst 3488 3472 3486 3490 3492
= 3085 166
refl 9
law 3495
subst 3494 8 13 345 3496
subst 3485 3486 3472 3493 3497
subst 2180 9 3472 3498 3134
intro 3499
gen 3500
mp 3475 3484 3501
gen 3502
mp 16 3471 3503
intro 3504
+ 6 166
s 2165
= 3506 3507
imp 10 3508
all 3509
+ 166 0
= 3511 1936
ind 10
+ 6 0
= 3514 1
subst 2118 1 1935 3428 2141
add0 166
law 3517
subst 3515 166 1936 3516 3518
mp 3512 3513 3519
+ 141 6
= 3521 1
s 7
s 2181
= 3524 1
s 9
s 3085
= 3527 166
refl 3526
law 3529
subst 3528 9 2165 3448 3530
= 3524 166
refl 3523
law 3533
subst 3532 7 9 345 3534
subst 3525 3526 3507 3531 3535
addS 6 1
law 3537
subst 3522 3523 3507 3536 3538
intro 3539
gen 3540
mp 3510 3520 3541
gen 3542
mp 12 3505 3543
intro 3544
+ 0 166
= 3546 166
imp 3 3547
all 3548
= 1461 0
ind 3
mp 3550 3551 1463
+ 0 6
= 3553 1
s 2
s 3478
= 3556 166
refl 3555
law 3558
subst 3557 2 1 345 3559
addS 0 1
law 3561
subst 3554 3555 166 3560 3562
intro 3563
gen 3564
mp 3549 3552 3565
mp 4 3545 3566"
run_cmd LLCastsMeta.Checked.install ``target ``certificate `LLCastsReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ LLCastsKernel.Derives .pa [] target :=
  (LLCastsKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : LLCastsKernel.Env) : LLCastsKernel.Holds ρ target :=
  LLCastsKernel.accept_sound verified ρ
theorem paConsistent : ¬ LLCastsKernel.Derives .pa [] .bot := LLCastsKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 * n2) + (n1 * n3)) + (((n1 * n2) + (n0 * n3)) + ((((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0)))) = (((n1 * n2) + (n0 * n3)) + (((n0 * n2) + (n1 * n3)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + (((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) * 0))))) → (((0 + (((n1 * 0) + (n0 * 0)) + ((0 * n2) + (0 * n3)))) = (0 + (((n0 * 0) + (n1 * 0)) + ((0 * n2) + (0 * n3))))) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → False)) → False) :=
  LLCastsKernel.export_negative verified LLCastsKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n2) + (n1 * n3)) + (((n1 * n2) + (n0 * n3)) + ((((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0)))) = (((n1 * n2) + (n0 * n3)) + (((n0 * n2) + (n1 * n3)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + (((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) * 0))))) ∧ ((0 + (((n1 * 0) + (n0 * 0)) + ((0 * n2) + (0 * n3)))) = (0 + (((n0 * 0) + (n1 * 0)) + ((0 * n2) + (0 * n3)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n0))))) → (n2 = n3)))))))) :=
  LLCastsKernel.export_correct verified LLCastsKernel.emptyEnv em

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
end LLCastsReplay
