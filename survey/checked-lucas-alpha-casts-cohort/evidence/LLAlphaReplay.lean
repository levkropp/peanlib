-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact LLAlphaReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace LLAlphaKernel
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

end LLAlphaKernel



namespace LLAlphaKernel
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

end LLAlphaKernel



namespace LLAlphaKernel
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

end LLAlphaKernel



namespace LLAlphaKernel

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

end LLAlphaKernel



namespace LLAlphaKernel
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

end LLAlphaKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace LLAlphaKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``LLAlphaKernel.Term.var
  | "z" => some ``LLAlphaKernel.Term.zero
  | "s" => some ``LLAlphaKernel.Term.succ
  | "+" => some ``LLAlphaKernel.Term.add
  | "*" => some ``LLAlphaKernel.Term.mul
  | "bot" => some ``LLAlphaKernel.Form.bot
  | "=" => some ``LLAlphaKernel.Form.eq
  | "in" => some ``LLAlphaKernel.Form.mem
  | "imp" => some ``LLAlphaKernel.Form.imp
  | "all" => some ``LLAlphaKernel.Form.allN
  | "allS" => some ``LLAlphaKernel.Form.allS
  | "refl" => some ``LLAlphaKernel.Law.refl
  | "inj" => some ``LLAlphaKernel.Law.injective
  | "nz" => some ``LLAlphaKernel.Law.nonzero
  | "add0" => some ``LLAlphaKernel.Law.addZero
  | "addS" => some ``LLAlphaKernel.Law.addSucc
  | "mul0" => some ``LLAlphaKernel.Law.mulZero
  | "mulS" => some ``LLAlphaKernel.Law.mulSucc
  | "?" => some ``LLAlphaKernel.Proof.hole
  | "hyp" => some ``LLAlphaKernel.Proof.hyp
  | "law" => some ``LLAlphaKernel.Proof.law
  | "intro" => some ``LLAlphaKernel.Proof.intro
  | "mp" => some ``LLAlphaKernel.Proof.app
  | "dne" => some ``LLAlphaKernel.Proof.dne
  | "gen" => some ``LLAlphaKernel.Proof.genN
  | "genS" => some ``LLAlphaKernel.Proof.genS
  | "spec" => some ``LLAlphaKernel.Proof.specN
  | "specS" => some ``LLAlphaKernel.Proof.specS
  | "subst" => some ``LLAlphaKernel.Proof.subst
  | "ind" => some ``LLAlphaKernel.Proof.ind
  | "comp" => some ``LLAlphaKernel.Proof.comp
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

end LLAlphaKernel.Export



namespace LLAlphaMeta.Direct
open LLAlphaKernel Lean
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
  | term (t : LLAlphaKernel.Term)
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

def termM : LLAlphaKernel.Term → M Expr
  | .var n => do aM ``LLAlphaKernel.Term.var #[← natM n]
  | .zero => cM ``LLAlphaKernel.Term.zero
  | .succ x => do aM ``LLAlphaKernel.Term.succ #[← termM x]
  | .add x y => do aM ``LLAlphaKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``LLAlphaKernel.Term.mul #[← termM x,← termM y]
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

end LLAlphaMeta.Direct

open LLAlphaKernel Lean
namespace LLAlphaMeta.Checked
open LLAlphaMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (LLAlphaKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : LLAlphaKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : LLAlphaKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end LLAlphaMeta.Checked

namespace LLAlphaMeta.Checked
open LLAlphaKernel Lean Direct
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
end LLAlphaMeta.Checked



namespace LLAlphaReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : LLAlphaKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
= 4 26
imp 41 9
all 42
imp 43 9
+ 32 1
= 31 45
imp 46 9
all 47
imp 48 9
imp 49 9
imp 44 50
imp 51 9
s 31
+ 53 3
v n10
= 54 55
imp 56 9
all 57
imp 58 9
s 24
+ 60 3
* 53 5
s 62
= 61 63
imp 64 9
all 65
imp 66 9
* 3 63
+ 68 24
= 13 69
imp 70 9
all 71
imp 72 9
imp 73 9
imp 67 74
imp 75 9
s 2
* 24 77
s 78
+ 79 3
s 53
* 81 5
s 82
= 80 83
imp 84 9
all 85
imp 86 9
* 3 83
+ 88 78
= 13 89
imp 90 9
all 91
imp 92 9
imp 93 9
imp 87 94
imp 95 9
imp 76 96
imp 59 97
all 98
all 99
v n7
s 101
+ 102 3
v n8
s 104
* 105 24
s 106
= 103 107
imp 108 9
all 109
imp 110 9
* 3 107
+ 112 101
= 31 113
imp 114 9
all 115
imp 116 9
imp 117 9
imp 111 118
imp 119 9
imp 120 9
imp 100 121
imp 122 9
imp 123 9
imp 52 124
imp 125 9
imp 126 9
all 127
imp 128 9
imp 129 9
all 130
imp 131 9
v n5
s 133
+ 134 3
v n11
* 2 136
s 137
= 135 138
imp 139 9
all 140
imp 141 9
s 13
+ 143 3
v n14
* 134 145
s 146
= 144 147
imp 148 9
all 149
imp 150 9
v n15
* 3 147
+ 153 13
= 152 154
imp 155 9
all 156
imp 157 9
imp 158 9
imp 151 159
imp 160 9
s 5
+ 162 3
v n12
* 134 164
s 165
= 163 166
imp 167 9
all 168
imp 169 9
v n13
* 3 166
+ 172 5
= 171 173
imp 174 9
all 175
imp 176 9
imp 177 9
imp 170 178
imp 179 9
s 134
* 181 145
s 182
= 54 183
imp 184 9
all 185
imp 186 9
* 3 183
+ 188 31
= 152 189
imp 190 9
all 191
imp 192 9
imp 193 9
imp 187 194
imp 195 9
* 181 164
s 197
= 61 198
imp 199 9
all 200
imp 201 9
* 3 198
+ 203 24
= 171 204
imp 205 9
all 206
imp 207 9
imp 208 9
imp 202 209
imp 210 9
* 77 31
= 24 212
= 3 5
imp 214 9
imp 213 215
imp 216 9
imp 211 217
imp 196 218
imp 180 219
imp 161 220
imp 142 221
all 222
all 223
all 224
all 225
all 226
v n6
* 2 228
s 229
v n9
* 230 231
s 232
= 144 233
imp 234 9
all 235
imp 236 9
* 3 233
+ 238 13
= 55 239
imp 240 9
all 241
imp 242 9
imp 243 9
imp 237 244
imp 245 9
* 230 101
s 247
= 163 248
imp 249 9
all 250
imp 251 9
* 3 248
+ 253 5
= 104 254
imp 255 9
all 256
imp 257 9
imp 258 9
imp 252 259
imp 260 9
s 230
* 262 231
s 263
= 54 264
imp 265 9
all 266
imp 267 9
* 3 264
+ 269 31
= 55 270
imp 271 9
all 272
imp 273 9
imp 274 9
imp 268 275
imp 276 9
* 262 101
s 278
= 61 279
imp 280 9
all 281
imp 282 9
* 3 279
+ 284 24
= 104 285
imp 286 9
all 287
imp 288 9
imp 289 9
imp 283 290
imp 291 9
= 5 13
= 31 0
= 24 0
= 3 13
imp 296 9
imp 295 297
imp 298 9
imp 299 9
imp 294 300
imp 301 9
imp 302 9
imp 293 303
imp 304 9
imp 292 305
imp 277 306
imp 261 307
imp 246 308
imp 227 309
imp 132 310
all 311
all 312
all 313
all 314
all 315
all 316
imp 40 317
imp 22 318
all 319
all 320
all 321
all 322"
noncomputable def certificate : LLAlphaKernel.Proof :=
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 1 0
imp 168 83
s 1
= 5 170
imp 171 83
all 172
imp 173 83
imp 169 174
all 175
imp 102 83
= 8 17
imp 178 83
all 179
imp 180 83
imp 177 181
all 182
all 183
imp 98 83
= 154 5
imp 186 83
all 187
imp 188 83
imp 185 189
imp 102 190
all 191
all 192
imp 181 98
imp 102 194
all 195
all 196
= 7 17
imp 198 83
all 199
imp 200 83
imp 177 201
all 202
all 203
s 121
+ 205 1
v n5
s 207
= 206 208
imp 209 83
all 210
imp 211 83
* 205 5
+ 213 106
= 214 207
* 205 1
+ 216 17
= 217 207
imp 218 181
imp 215 219
imp 212 220
all 221
all 222
all 223
all 224
all 225
all 226
s 106
= 154 228
imp 229 83
all 230
imp 231 83
* 228 1
+ 233 17
= 234 121
imp 235 83
all 236
imp 237 83
imp 238 83
imp 232 239
imp 240 83
= 7 228
imp 242 83
all 243
imp 244 83
+ 233 5
= 246 121
imp 247 83
all 248
imp 249 83
imp 250 83
imp 245 251
imp 252 83
imp 253 98
imp 241 254
all 255
all 256
all 257
all 258
* 153 106
s 260
= 7 261
imp 262 83
all 263
imp 264 83
* 1 261
+ 266 5
= 121 267
imp 268 83
all 269
imp 270 83
imp 271 83
imp 265 272
imp 273 83
* 261 1
+ 275 5
= 276 121
imp 277 83
all 278
imp 279 83
imp 280 83
imp 265 281
imp 282 83
imp 274 283
all 284
all 285
all 286
all 287
* 228 121
s 289
= 154 290
imp 291 83
all 292
imp 293 83
* 1 290
+ 295 17
= 207 296
imp 297 83
all 298
imp 299 83
imp 300 83
imp 294 301
imp 302 83
= 7 290
imp 304 83
all 305
imp 306 83
+ 295 5
= 207 308
imp 309 83
all 310
imp 311 83
imp 312 83
imp 307 313
imp 314 83
imp 315 98
imp 303 316
all 317
all 318
all 319
all 320
all 321
s 51
+ 323 1
* 51 5
s 325
= 324 326
imp 327 83
all 328
imp 329 83
* 1 326
+ 331 51
= 17 332
imp 333 83
all 334
imp 335 83
imp 336 83
imp 330 337
imp 338 83
= 154 0
imp 340 83
all 341
imp 342 83
v n6
* 5 344
s 345
+ 346 1
s 153
* 348 106
s 349
= 347 350
imp 351 83
all 352
imp 353 83
* 1 350
+ 355 345
= 121 356
imp 357 83
all 358
imp 359 83
imp 360 83
imp 354 361
imp 362 83
imp 274 363
imp 343 364
all 365
all 366
+ 228 1
= 368 326
imp 369 83
all 370
imp 371 83
+ 331 106
= 17 373
imp 374 83
all 375
imp 376 83
imp 377 83
imp 372 378
imp 379 83
imp 380 83
imp 367 381
imp 382 83
imp 383 83
imp 339 384
imp 385 83
imp 386 83
all 387
imp 388 83
imp 389 83
all 390
imp 391 83
= 1 51
imp 392 393
all 394
all 395
+ 51 1
= 397 6
imp 398 83
all 399
imp 400 83
all 401
= 246 17
imp 403 83
all 404
imp 405 83
imp 406 83
imp 245 407
imp 408 83
imp 409 83
all 410
imp 411 83
all 412
all 413
imp 283 274
all 415
all 416
all 417
all 418
imp 274 83
all 420
imp 421 83
all 422
all 423
all 424
s 344
= 154 426
imp 427 83
all 428
imp 429 83
v n7
* 5 431
s 432
+ 433 1
= 434 350
imp 435 83
all 436
imp 437 83
+ 355 432
= 121 439
imp 440 83
all 441
imp 442 83
imp 443 83
imp 438 444
imp 445 83
imp 274 446
imp 430 447
all 448
all 449
s 205
* 451 5
s 452
= 368 453
imp 454 83
all 455
imp 456 83
* 1 453
+ 458 106
= 17 459
imp 460 83
all 461
imp 462 83
imp 463 83
imp 457 464
imp 465 83
imp 466 83
imp 450 467
imp 468 83
imp 469 83
imp 339 470
imp 471 83
imp 472 83
all 473
imp 474 83
imp 475 83
all 476
imp 477 83
= 154 431
imp 479 83
all 480
imp 481 83
v n8
* 5 483
s 484
+ 485 1
= 486 350
imp 487 83
all 488
imp 489 83
+ 355 484
= 121 491
imp 492 83
all 493
imp 494 83
imp 495 83
imp 490 496
imp 497 83
imp 274 498
imp 482 499
all 500
all 501
* 208 5
s 503
= 368 504
imp 505 83
all 506
imp 507 83
* 1 504
+ 509 106
= 17 510
imp 511 83
all 512
imp 513 83
imp 514 83
imp 508 515
imp 516 83
imp 517 83
imp 502 518
imp 519 83
imp 520 83
imp 339 521
imp 522 83
imp 523 83
all 524
imp 525 83
imp 526 83
all 527
imp 528 83
* 1 106
= 5 530
imp 531 83
imp 529 532
imp 533 83
imp 534 83
all 535
imp 536 83
imp 478 537
all 538
all 539
all 540
v n10
= 154 542
imp 543 83
all 544
imp 545 83
s 323
* 5 547
s 548
+ 549 1
= 550 350
imp 551 83
all 552
imp 553 83
+ 355 548
= 121 555
imp 556 83
all 557
imp 558 83
imp 559 83
imp 554 560
imp 561 83
imp 274 562
imp 546 563
all 564
all 565
s 431
+ 567 1
s 483
* 569 5
s 570
= 568 571
imp 572 83
all 573
imp 574 83
* 1 571
+ 576 431
= 17 577
imp 578 83
all 579
imp 580 83
imp 581 83
imp 575 582
imp 583 83
imp 584 83
imp 566 585
imp 586 83
imp 587 83
imp 339 588
imp 589 83
imp 590 83
all 591
imp 592 83
imp 593 83
all 594
imp 595 83
+ 208 1
v n11
* 323 598
s 599
= 597 600
imp 601 83
all 602
imp 603 83
v n14
* 208 605
s 606
= 206 607
imp 608 83
all 609
imp 610 83
v n15
* 1 607
+ 613 121
= 612 614
imp 615 83
all 616
imp 617 83
imp 618 83
imp 611 619
imp 620 83
v n12
* 208 622
s 623
= 368 624
imp 625 83
all 626
imp 627 83
v n13
* 1 624
+ 630 106
= 629 631
imp 632 83
all 633
imp 634 83
imp 635 83
imp 628 636
imp 637 83
s 208
* 639 605
s 640
= 154 641
imp 642 83
all 643
imp 644 83
* 1 641
+ 646 17
= 612 647
imp 648 83
all 649
imp 650 83
imp 651 83
imp 645 652
imp 653 83
* 639 622
s 655
= 7 656
imp 657 83
all 658
imp 659 83
* 1 656
+ 661 5
= 629 662
imp 663 83
all 664
imp 665 83
imp 666 83
imp 660 667
imp 668 83
* 547 17
= 5 670
= 1 106
imp 672 83
imp 671 673
imp 674 83
imp 669 675
imp 654 676
imp 638 677
imp 621 678
imp 604 679
all 680
all 681
all 682
all 683
all 684
* 323 344
s 686
v n9
* 687 688
s 689
= 206 690
imp 691 83
all 692
imp 693 83
* 1 690
+ 695 121
= 542 696
imp 697 83
all 698
imp 699 83
imp 700 83
imp 694 701
imp 702 83
* 687 431
s 704
= 368 705
imp 706 83
all 707
imp 708 83
* 1 705
+ 710 106
= 483 711
imp 712 83
all 713
imp 714 83
imp 715 83
imp 709 716
imp 717 83
s 687
* 719 688
s 720
= 154 721
imp 722 83
all 723
imp 724 83
* 1 721
+ 726 17
= 542 727
imp 728 83
all 729
imp 730 83
imp 731 83
imp 725 732
imp 733 83
* 719 431
s 735
= 7 736
imp 737 83
all 738
imp 739 83
* 1 736
+ 741 5
= 483 742
imp 743 83
all 744
imp 745 83
imp 746 83
imp 740 747
imp 748 83
= 106 121
= 17 0
= 5 0
= 1 121
imp 753 83
imp 752 754
imp 755 83
imp 756 83
imp 751 757
imp 758 83
imp 759 83
imp 750 760
imp 761 83
imp 749 762
imp 734 763
imp 718 764
imp 703 765
imp 685 766
imp 596 767
all 768
all 769
all 770
all 771
all 772
s 542
= 154 774
imp 775 83
all 776
imp 777 83
imp 778 563
all 779
all 780
s 569
* 782 5
s 783
= 568 784
imp 785 83
all 786
imp 787 83
* 1 784
+ 789 431
= 17 790
imp 791 83
all 792
imp 793 83
imp 794 83
imp 788 795
imp 796 83
imp 797 83
imp 781 798
imp 799 83
imp 800 83
imp 339 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 806 83
all 807
imp 808 83
s 598
* 323 810
s 811
= 597 812
imp 813 83
all 814
imp 815 83
imp 816 679
all 817
all 818
all 819
all 820
all 821
* 323 426
s 823
* 824 688
s 825
= 206 826
imp 827 83
all 828
imp 829 83
* 1 826
+ 831 121
= 542 832
imp 833 83
all 834
imp 835 83
imp 836 83
imp 830 837
imp 838 83
* 824 431
s 840
= 368 841
imp 842 83
all 843
imp 844 83
* 1 841
+ 846 106
= 483 847
imp 848 83
all 849
imp 850 83
imp 851 83
imp 845 852
imp 853 83
s 824
* 855 688
s 856
= 154 857
imp 858 83
all 859
imp 860 83
* 1 857
+ 862 17
= 542 863
imp 864 83
all 865
imp 866 83
imp 867 83
imp 861 868
imp 869 83
* 855 431
s 871
= 7 872
imp 873 83
all 874
imp 875 83
* 1 872
+ 877 5
= 483 878
imp 879 83
all 880
imp 881 83
imp 882 83
imp 876 883
imp 884 83
imp 885 762
imp 870 886
imp 854 887
imp 839 888
imp 822 889
imp 809 890
all 891
all 892
all 893
all 894
all 895
imp 773 896
all 897
imp 343 563
all 899
all 900
= 568 326
imp 902 83
all 903
imp 904 83
+ 331 431
= 17 906
imp 907 83
all 908
imp 909 83
imp 910 83
imp 905 911
imp 912 83
imp 913 83
imp 901 914
imp 915 83
imp 916 83
imp 339 917
imp 918 83
imp 919 83
all 920
imp 921 83
imp 922 83
all 923
imp 924 83
* 323 0
s 926
= 597 927
imp 928 83
all 929
imp 930 83
* 208 629
s 932
= 206 933
imp 934 83
all 935
imp 936 83
* 1 933
+ 938 121
= 605 939
imp 940 83
all 941
imp 942 83
imp 943 83
imp 937 944
imp 945 83
* 208 598
s 947
= 368 948
imp 949 83
all 950
imp 951 83
* 1 948
+ 953 106
= 622 954
imp 955 83
all 956
imp 957 83
imp 958 83
imp 952 959
imp 960 83
* 639 629
s 962
= 154 963
imp 964 83
all 965
imp 966 83
* 1 963
+ 968 17
= 605 969
imp 970 83
all 971
imp 972 83
imp 973 83
imp 967 974
imp 975 83
* 639 598
s 977
= 7 978
imp 979 83
all 980
imp 981 83
* 1 978
+ 983 5
= 622 984
imp 985 83
all 986
imp 987 83
imp 988 83
imp 982 989
imp 990 83
imp 991 675
imp 976 992
imp 961 993
imp 946 994
imp 931 995
all 996
all 997
all 998
all 999
all 1000
* 927 483
s 1002
= 206 1003
imp 1004 83
all 1005
imp 1006 83
* 1 1003
+ 1008 121
= 688 1009
imp 1010 83
all 1011
imp 1012 83
imp 1013 83
imp 1007 1014
imp 1015 83
* 927 344
s 1017
= 368 1018
imp 1019 83
all 1020
imp 1021 83
* 1 1018
+ 1023 106
= 431 1024
imp 1025 83
all 1026
imp 1027 83
imp 1028 83
imp 1022 1029
imp 1030 83
s 927
* 1032 483
s 1033
= 154 1034
imp 1035 83
all 1036
imp 1037 83
* 1 1034
+ 1039 17
= 688 1040
imp 1041 83
all 1042
imp 1043 83
imp 1044 83
imp 1038 1045
imp 1046 83
* 1032 344
s 1048
= 7 1049
imp 1050 83
all 1051
imp 1052 83
* 1 1049
+ 1054 5
= 431 1055
imp 1056 83
all 1057
imp 1058 83
imp 1059 83
imp 1053 1060
imp 1061 83
imp 1062 762
imp 1047 1063
imp 1031 1064
imp 1016 1065
imp 1001 1066
imp 925 1067
all 1068
all 1069
all 1070
all 1071
all 1072
ind 773
= 106 51
= 121 51
hyp
= 121 1
= 1 207
refl 121
law 1080
subst 1079 121 51 1077 1081
subst 1078 51 121 1082 1077
mp 750 1077 1083
mp 751 1077 1077
= 17 1
* 547 106
= 1087 1
* 547 0
= 1089 1
+ 51 51
+ 51 1091
* 1092 0
mul0 1092
law 1094
* 1 0
= 1089 1096
= 547 1
+ 1091 51
+ 1091 1
+ 51 397
= 1100 1101
+ 51 5
+ 1103 1
+ 51 8
= 1104 1105
all 1106
spec 23 51 1077
spec 1107 51 1108
spec 1102 51 1109
s 1091
= 1 1099
= 1099 1
+ 1091 0
s 1114
= 1115 170
add0 1091
law 1117
refl 1115
law 1119
subst 1116 1114 1091 1118 1120
addS 1091 0
law 1122
subst 1113 1115 1111 1121 1123
refl 1099
law 1125
subst 1112 1099 1111 1124 1126
= 547 170
= 1 1091
= 1091 1
+ 51 0
s 1131
= 1132 170
add0 51
law 1134
refl 1132
law 1136
subst 1133 1131 51 1135 1137
addS 51 0
law 1139
subst 1130 1132 323 1138 1140
refl 1091
law 1142
subst 1129 1091 323 1141 1143
refl 547
law 1145
subst 1128 323 1091 1144 1146
subst 1098 1111 1099 1127 1147
subst 1098 1099 1092 1110 1148
refl 1089
law 1150
subst 1097 547 1092 1149 1151
subst 1090 1093 0 1095 1152
* 547 1
= 1087 1154
refl 670
law 1156
subst 1155 17 0 1077 1157
subst 1088 1089 0 1153 1158
subst 1086 670 0 1159 1077
mp 752 1077 1160
subst 98 106 121 1083 1077
mp 753 1161 1162
intro 1163
mp 756 1085 1164
intro 1165
mp 759 1084 1166
intro 1167
intro 1168
mp 672 1077 1077
intro 1170
intro 1171
mp 674 1077 1172
intro 1173
dne 1174
mp 672 1169 1175
intro 1176
mp 671 1077 1077
intro 1178
intro 1179
mp 674 1077 1180
intro 1181
dne 1182
mp 671 1177 1183
intro 1184
= 7 687
imp 1186 83
all 1187
imp 1188 83
* 1 687
+ 1190 5
= 431 1191
imp 1192 83
all 1193
imp 1194 83
imp 1195 83
imp 1189 1196
imp 1197 83
* 323 483
s 1199
= 154 1200
imp 1201 83
all 1202
imp 1203 83
* 1 1200
+ 1205 17
= 688 1206
imp 1207 83
all 1208
imp 1209 83
imp 1210 83
imp 1204 1211
imp 1212 83
* 51 344
s 1214
= 368 1215
imp 1216 83
all 1217
imp 1218 83
* 1 1215
+ 1220 106
= 431 1221
imp 1222 83
all 1223
imp 1224 83
imp 1225 83
imp 1219 1226
imp 1227 83
* 51 483
s 1229
= 206 1230
imp 1231 83
all 1232
imp 1233 83
* 1 1230
+ 1235 121
= 688 1236
imp 1237 83
all 1238
imp 1239 83
imp 1240 83
imp 1234 1241
imp 1242 83
= 397 927
imp 1244 83
all 1245
imp 1246 83
* 51 688
s 1248
= 597 1249
imp 1250 83
all 1251
imp 1252 83
* 1 1249
+ 1254 207
= 542 1255
imp 1256 83
all 1257
imp 1258 83
imp 1259 83
imp 1253 1260
imp 1261 83
* 51 431
s 1263
= 206 1264
imp 1265 83
all 1266
imp 1267 83
* 1 1264
+ 1269 121
= 483 1270
imp 1271 83
all 1272
imp 1273 83
imp 1274 83
imp 1268 1275
imp 1276 83
* 323 688
s 1278
= 368 1279
imp 1280 83
all 1281
imp 1282 83
* 1 1279
+ 1284 106
= 542 1285
imp 1286 83
all 1287
imp 1288 83
imp 1289 83
imp 1283 1290
imp 1291 83
* 323 431
s 1293
= 7 1294
imp 1295 83
all 1296
imp 1297 83
* 1 1294
+ 1299 5
= 483 1300
imp 1301 83
all 1302
imp 1303 83
imp 1304 83
imp 1298 1305
imp 1306 83
= 17 1087
imp 1308 754
imp 1309 83
imp 1307 1310
imp 1292 1311
imp 1277 1312
imp 1262 1313
imp 1247 1314
+ 426 1
* 51 542
s 1317
= 1316 1318
imp 1319 83
all 1320
imp 1321 83
* 1 1318
+ 1323 344
= 598 1324
imp 1325 83
all 1326
imp 1327 83
imp 1328 83
imp 1322 1329
imp 1330 83
= 597 1230
imp 1332 83
all 1333
imp 1334 83
+ 1235 207
= 688 1336
imp 1337 83
all 1338
imp 1339 83
imp 1340 83
imp 1335 1341
imp 1342 83
* 323 542
s 1344
= 154 1345
imp 1346 83
all 1347
imp 1348 83
* 1 1345
+ 1350 17
= 598 1351
imp 1352 83
all 1353
imp 1354 83
imp 1355 83
imp 1349 1356
imp 1357 83
= 7 1200
imp 1359 83
all 1360
imp 1361 83
+ 1205 5
= 688 1363
imp 1364 83
all 1365
imp 1366 83
imp 1367 83
imp 1362 1368
imp 1369 83
* 547 121
= 5 1371
imp 1079 83
imp 1372 1373
imp 1374 83
imp 1370 1375
imp 1358 1376
imp 1343 1377
imp 1331 1378
imp 1247 1379
all 1380
* 51 598
s 1382
= 568 1383
imp 1384 83
all 1385
imp 1386 83
* 1 1383
+ 1388 431
= 622 1389
imp 1390 83
all 1391
imp 1392 83
imp 1393 83
imp 1387 1394
imp 1395 83
= 368 1249
imp 1397 83
all 1398
imp 1399 83
+ 1254 106
= 542 1401
imp 1402 83
all 1403
imp 1404 83
imp 1405 83
imp 1400 1406
imp 1407 83
= 154 600
imp 1409 83
all 1410
imp 1411 83
* 1 600
+ 1413 17
= 622 1414
imp 1415 83
all 1416
imp 1417 83
imp 1418 83
imp 1412 1419
imp 1420 83
= 7 1279
imp 1422 83
all 1423
imp 1424 83
+ 1284 5
= 542 1426
imp 1427 83
all 1428
imp 1429 83
imp 1430 83
imp 1425 1431
imp 1432 83
= 1 344
imp 1434 83
imp 671 1435
imp 1436 83
imp 1433 1437
imp 1421 1438
imp 1408 1439
imp 1396 1440
imp 1247 1441
all 1442
all 1443
* 51 622
s 1445
= 206 1446
imp 1447 83
all 1448
imp 1449 83
* 1 1446
+ 1451 121
= 629 1452
imp 1453 83
all 1454
imp 1455 83
imp 1456 83
imp 1450 1457
imp 1458 83
= 368 1318
imp 1460 83
all 1461
imp 1462 83
+ 1323 106
= 598 1464
imp 1465 83
all 1466
imp 1467 83
imp 1468 83
imp 1463 1469
imp 1470 83
* 323 622
s 1472
= 154 1473
imp 1474 83
all 1475
imp 1476 83
* 1 1473
+ 1478 17
= 629 1479
imp 1480 83
all 1481
imp 1482 83
imp 1483 83
imp 1477 1484
imp 1485 83
= 7 1345
imp 1487 83
all 1488
imp 1489 83
+ 1350 5
= 598 1491
imp 1492 83
all 1493
imp 1494 83
imp 1495 83
imp 1490 1496
imp 1497 83
imp 1498 675
imp 1486 1499
imp 1471 1500
imp 1459 1501
imp 1247 1502
all 1503
all 1504
all 1505
spec 1000 0 1077
spec 1506 106 1507
spec 1444 17 1508
spec 1381 5 1509
spec 1315 1 1510
= 397 5
imp 1512 83
all 1513
imp 1514 83
= 1 927
= 927 170
= 926 1
* 1091 0
mul0 1091
law 1520
= 926 1096
refl 926
law 1523
subst 1522 323 1091 1144 1524
subst 1518 1519 0 1521 1525
refl 927
law 1527
subst 1517 926 0 1526 1528
subst 1516 927 51 1529 1528
spec 86 51 1077
subst 1515 51 927 1530 1531
mp 1247 1511 1532
* 6 688
s 1534
= 597 1535
imp 1536 83
all 1537
imp 1538 83
* 1 1535
+ 1540 207
= 542 1541
imp 1542 83
all 1543
imp 1544 83
imp 1545 83
imp 1539 1546
imp 1547 83
subst 1548 926 0 1526 1077
mp 1243 1533 1549
* 6 431
s 1551
= 206 1552
imp 1553 83
all 1554
imp 1555 83
* 1 1552
+ 1557 121
= 483 1558
imp 1559 83
all 1560
imp 1561 83
imp 1562 83
imp 1556 1563
imp 1564 83
subst 1565 926 0 1526 1077
mp 1228 1550 1566
= 368 1535
imp 1568 83
all 1569
imp 1570 83
+ 1540 106
= 542 1572
imp 1573 83
all 1574
imp 1575 83
imp 1576 83
imp 1571 1577
imp 1578 83
subst 1579 927 51 1529 1077
mp 1213 1567 1580
= 154 1552
imp 1582 83
all 1583
imp 1584 83
+ 1557 17
= 483 1586
imp 1587 83
all 1588
imp 1589 83
imp 1590 83
imp 1585 1591
imp 1592 83
subst 1593 927 51 1529 1077
mp 1198 1581 1594
mp 675 1185 1595
intro 1596
imp 901 381
imp 1598 83
imp 1599 83
imp 339 1600
imp 1601 83
imp 1602 83
all 1603
imp 1604 83
imp 1605 83
all 1606
imp 1607 83
imp 1608 393
spec 395 547 1077
spec 1609 121 1610
mp 925 1611 1077
mp 1076 1597 1612
intro 1613
= 397 1215
imp 1615 83
all 1616
imp 1617 83
+ 1220 0
= 431 1619
imp 1620 83
all 1621
imp 1622 83
imp 1623 83
imp 1618 1624
imp 1625 83
= 7 1264
imp 1627 83
all 1628
imp 1629 83
+ 1269 5
= 483 1631
imp 1632 83
all 1633
imp 1634 83
imp 1635 83
imp 1630 1636
imp 1637 83
= 106 1
imp 1638 1639
imp 1277 1640
= 154 1230
imp 1642 83
all 1643
imp 1644 83
+ 1235 17
= 688 1646
imp 1647 83
all 1648
imp 1649 83
imp 1650 83
imp 1645 1651
imp 1652 83
= 7 1230
imp 1654 83
all 1655
imp 1656 83
+ 1235 5
= 688 1658
imp 1659 83
all 1660
imp 1661 83
imp 1662 83
imp 1657 1663
imp 1664 83
imp 1665 98
imp 1653 1666
all 1667
* 228 688
s 1669
= 154 1670
imp 1671 83
all 1672
imp 1673 83
* 1 1670
+ 1675 17
= 542 1676
imp 1677 83
all 1678
imp 1679 83
imp 1680 83
imp 1674 1681
imp 1682 83
= 7 1670
imp 1684 83
all 1685
imp 1686 83
+ 1675 5
= 542 1688
imp 1689 83
all 1690
imp 1691 83
imp 1692 83
imp 1687 1693
imp 1694 83
imp 1695 98
imp 1683 1696
all 1697
all 1698
= 598 296
imp 1700 83
all 1701
imp 1702 83
imp 1703 83
imp 294 1704
imp 1705 83
= 598 308
imp 1707 83
all 1708
imp 1709 83
imp 1710 83
imp 307 1711
imp 1712 83
imp 1713 98
imp 1706 1714
all 1715
all 1716
all 1717
spec 321 344 1077
spec 1718 207 1719
spec 1699 0 1720
spec 1668 17 1721
spec 1641 0 1722
mp 1228 1723 1566
mp 1626 1724 1077
mp 751 1614 1725
intro 1726
= 324 1230
imp 1728 83
all 1729
imp 1730 83
+ 1235 51
= 688 1732
imp 1733 83
all 1734
imp 1735 83
imp 1736 83
imp 1731 1737
imp 1738 83
= 7 1249
imp 1740 83
all 1741
imp 1742 83
+ 1254 5
= 542 1744
imp 1745 83
all 1746
imp 1747 83
imp 1748 83
imp 1743 1749
imp 1750 83
imp 1751 1078
imp 1262 1752
= 154 1318
imp 1754 83
all 1755
imp 1756 83
+ 1323 17
= 598 1758
imp 1759 83
all 1760
imp 1761 83
imp 1762 83
imp 1757 1763
imp 1764 83
= 7 1318
imp 1766 83
all 1767
imp 1768 83
+ 1323 5
= 598 1770
imp 1771 83
all 1772
imp 1773 83
imp 1774 83
imp 1769 1775
imp 1776 83
imp 1777 98
imp 1765 1778
all 1779
* 228 598
s 1781
= 154 1782
imp 1783 83
all 1784
imp 1785 83
* 1 1782
+ 1787 17
= 622 1788
imp 1789 83
all 1790
imp 1791 83
imp 1792 83
imp 1786 1793
imp 1794 83
= 7 1782
imp 1796 83
all 1797
imp 1798 83
+ 1787 5
= 622 1800
imp 1801 83
all 1802
imp 1803 83
imp 1804 83
imp 1799 1805
imp 1806 83
imp 1807 98
imp 1795 1808
all 1809
all 1810
= 629 296
imp 1812 83
all 1813
imp 1814 83
imp 1815 83
imp 294 1816
imp 1817 83
= 629 308
imp 1819 83
all 1820
imp 1821 83
imp 1822 83
imp 307 1823
imp 1824 83
imp 1825 98
imp 1818 1826
all 1827
all 1828
all 1829
spec 321 483 1077
spec 1830 431 1831
spec 1811 0 1832
spec 1780 106 1833
spec 1753 51 1834
mp 1243 1835 1549
mp 1739 1836 1077
mp 1075 1727 1837
intro 1838
intro 1839
intro 1840
intro 1841
intro 1842
intro 1843
gen 1844
gen 1845
gen 1846
gen 1847
gen 1848
mp 1073 1074 1849
= 154 598
imp 1851 83
all 1852
imp 1853 83
imp 1854 563
all 1855
all 1856
s 688
* 1858 5
s 1859
= 368 1860
imp 1861 83
all 1862
imp 1863 83
* 1 1860
+ 1865 106
= 17 1866
imp 1867 83
all 1868
imp 1869 83
imp 1870 83
imp 1864 1871
imp 1872 83
imp 1873 83
imp 1857 1874
imp 1875 83
imp 1876 83
imp 339 1877
imp 1878 83
imp 1879 83
all 1880
imp 1881 83
imp 1882 83
all 1883
imp 1884 83
* 1 547
= 207 1886
imp 1887 83
imp 1885 1888
imp 1889 83
imp 1890 83
all 1891
= 154 810
imp 1893 83
all 1894
imp 1895 83
imp 1896 563
all 1897
all 1898
s 1858
* 1900 5
s 1901
= 368 1902
imp 1903 83
all 1904
imp 1905 83
* 1 1902
+ 1907 106
= 17 1908
imp 1909 83
all 1910
imp 1911 83
imp 1912 83
imp 1906 1913
imp 1914 83
imp 1915 83
imp 1899 1916
imp 1917 83
imp 1918 83
imp 339 1919
imp 1920 83
imp 1921 83
all 1922
imp 1923 83
imp 1924 83
all 1925
imp 1926 83
= 154 622
imp 1928 83
all 1929
imp 1930 83
imp 1931 563
all 1932
all 1933
* 774 5
s 1935
= 368 1936
imp 1937 83
all 1938
imp 1939 83
* 1 1936
+ 1941 106
= 17 1942
imp 1943 83
all 1944
imp 1945 83
imp 1946 83
imp 1940 1947
imp 1948 83
imp 1949 83
imp 1934 1950
imp 1951 83
imp 1952 83
imp 339 1953
imp 1954 83
imp 1955 83
all 1956
imp 1957 83
imp 1958 83
all 1959
imp 1960 83
= 5 1886
imp 1962 83
imp 1961 1963
imp 1964 83
imp 1965 83
all 1966
imp 1967 83
imp 1927 1968
imp 430 563
all 1970
all 1971
imp 1972 467
imp 1973 83
imp 1974 83
imp 339 1975
imp 1976 83
imp 1977 83
all 1978
imp 1979 83
imp 1980 83
all 1981
imp 1982 83
imp 482 563
all 1984
all 1985
imp 1986 518
imp 1987 83
imp 1988 83
imp 339 1989
imp 1990 83
imp 1991 83
all 1992
imp 1993 83
imp 1994 83
all 1995
imp 1996 83
imp 1997 1963
imp 1998 83
imp 1999 83
all 2000
imp 2001 83
imp 1983 2002
all 2003
spec 540 547 1077
spec 2004 207 2005
spec 1969 121 2006
mp 809 2007 1077
= 121 207
= 106 0
= 5 207
imp 2011 83
imp 751 2012
imp 2013 83
imp 2014 83
imp 2010 2015
imp 2016 83
imp 2017 83
imp 2009 2018
imp 2019 83
* 1200 598
s 2021
= 7 2022
imp 2023 83
all 2024
imp 2025 83
* 1 2022
+ 2027 5
= 622 2028
imp 2029 83
all 2030
imp 2031 83
imp 2032 83
imp 2026 2033
imp 2034 83
imp 2035 83
all 2036
* 153 622
s 2038
= 7 2039
imp 2040 83
all 2041
imp 2042 83
* 1 2039
+ 2044 5
= 629 2045
imp 2046 83
all 2047
imp 2048 83
imp 2049 83
imp 2043 2050
imp 2051 83
imp 2052 83
all 2053
imp 2054 83
= 605 267
imp 2056 83
all 2057
imp 2058 83
imp 2059 83
imp 265 2060
imp 2061 83
imp 2062 83
all 2063
imp 2064 83
all 2065
spec 424 542 1077
spec 2066 688 2067
spec 2055 686 2068
= 207 344
= 121 0
= 17 344
imp 2072 83
imp 2010 2073
imp 2074 83
imp 2075 83
imp 2071 2076
imp 2077 83
imp 2078 83
imp 2070 2079
imp 2080 83
* 1279 542
s 2082
= 7 2083
imp 2084 83
all 2085
imp 2086 83
* 1 2083
+ 2088 5
= 598 2089
imp 2090 83
all 2091
imp 2092 83
imp 2093 83
imp 2087 2094
imp 2095 83
imp 2096 83
all 2097
* 153 598
s 2099
= 7 2100
imp 2101 83
all 2102
imp 2103 83
* 1 2100
+ 2105 5
= 622 2106
imp 2107 83
all 2108
imp 2109 83
imp 2110 83
imp 2104 2111
imp 2112 83
imp 2113 83
all 2114
imp 2115 83
= 629 267
imp 2117 83
all 2118
imp 2119 83
imp 2120 83
imp 265 2121
imp 2122 83
imp 2123 83
all 2124
imp 2125 83
all 2126
spec 424 688 1077
spec 2127 483 2128
spec 2116 1293 2129
= 344 431
= 207 0
= 106 431
imp 2133 83
imp 2071 2134
imp 2135 83
imp 2136 83
imp 2132 2137
imp 2138 83
imp 2139 83
imp 2131 2140
imp 2141 83
s 1345
* 2143 629
s 2144
= 7 2145
imp 2146 83
all 2147
imp 2148 83
* 1 2145
+ 2150 5
= 605 2151
imp 2152 83
all 2153
imp 2154 83
imp 2155 83
imp 2149 2156
imp 2157 83
imp 2158 83
all 2159
* 153 605
s 2161
= 7 2162
imp 2163 83
all 2164
imp 2165 83
* 1 2162
+ 2167 5
= 612 2168
imp 2169 83
all 2170
imp 2171 83
imp 2172 83
imp 2166 2173
imp 2174 83
imp 2175 83
all 2176
imp 2177 83
v n16
= 2179 267
imp 2180 83
all 2181
imp 2182 83
imp 2183 83
imp 265 2184
imp 2185 83
imp 2186 83
all 2187
imp 2188 83
all 2189
spec 424 622 1077
spec 2190 598 2191
spec 2178 1200 2192
= 431 483
= 344 0
= 121 483
imp 2196 83
imp 2132 2197
imp 2198 83
imp 2199 83
imp 2195 2200
imp 2201 83
imp 2202 83
imp 2194 2203
imp 2204 83
s 600
* 2206 622
s 2207
= 7 2208
imp 2209 83
all 2210
imp 2211 83
* 1 2208
+ 2213 5
= 629 2214
imp 2215 83
all 2216
imp 2217 83
imp 2218 83
imp 2212 2219
imp 2220 83
imp 2221 83
all 2222
* 153 629
s 2224
= 7 2225
imp 2226 83
all 2227
imp 2228 83
* 1 2225
+ 2230 5
= 605 2231
imp 2232 83
all 2233
imp 2234 83
imp 2235 83
imp 2229 2236
imp 2237 83
imp 2238 83
all 2239
imp 2240 83
= 612 267
imp 2242 83
all 2243
imp 2244 83
imp 2245 83
imp 265 2246
imp 2247 83
imp 2248 83
all 2249
imp 2250 83
all 2251
spec 424 598 1077
spec 2252 542 2253
spec 2241 1279 2254
= 483 688
= 431 0
= 207 688
imp 2258 83
imp 2195 2259
imp 2260 83
imp 2261 83
imp 2257 2262
imp 2263 83
imp 2264 83
imp 2256 2265
imp 2266 83
= 483 1154
= 431 5
imp 2269 83
imp 2268 2270
imp 2271 83
* 547 431
= 344 2273
= 207 483
imp 2275 83
imp 2274 2276
imp 2277 83
= 688 1
* 547 5
= 2280 1
* 547 207
= 2282 1
* 121 547
= 1 542
refl 688
law 2286
subst 2285 688 2284 1077 2287
+ 121 121
+ 121 2289
* 207 547
= 1 2291
= 2291 1
* 121 1092
* 207 1092
= 2295 1
* 121 51
* 121 1091
+ 2297 2298
* 207 51
* 207 1091
+ 2300 2301
= 2302 1
+ 121 2298
+ 207 2301
+ 207 1
= 2305 2306
= 2301 1
+ 2297 2297
+ 2300 2300
= 2310 1
+ 121 2297
+ 207 2300
= 2313 2306
spec 53 121 1077
refl 2312
law 2316
subst 2314 2297 121 2315 2317
+ 1 2300
= 2310 2319
refl 2309
law 2321
subst 2320 2297 121 2315 2322
subst 2311 2312 2289 2318 2323
* 207 397
* 207 1
+ 2300 2326
= 2325 2327
* 344 8
* 344 5
* 344 1
+ 2330 2331
= 2329 2332
all 2333
spec 74 121 1077
spec 2334 51 2335
spec 2328 51 2336
subst 2308 2309 2289 2324 2337
refl 2304
law 2339
subst 2307 2298 2289 2338 2340
+ 1 2301
= 2302 2342
refl 2299
law 2344
subst 2343 2297 121 2315 2345
subst 2303 2304 2290 2341 2346
spec 2328 1091 2336
subst 2296 2299 2290 2347 2348
= 2291 2326
refl 2284
law 2351
subst 2350 547 1092 1149 2352
subst 2293 2294 2290 2349 2353
subst 2292 2284 2290 2354 2352
* 1092 121
* 1092 207
= 2357 1
* 51 121
* 1091 121
+ 2359 2360
* 51 207
* 1091 207
+ 2362 2363
= 2364 1
+ 121 2360
+ 207 2363
= 2367 2306
= 2363 1
+ 2359 2359
+ 2362 2362
= 2371 1
+ 121 2359
+ 207 2362
= 2374 2306
spec 56 121 1077
refl 2373
law 2377
subst 2375 2359 121 2376 2378
+ 1 2362
= 2371 2380
refl 2370
law 2382
subst 2381 2359 121 2376 2383
subst 2372 2373 2289 2379 2384
* 1091 1
+ 55 55
= 2386 2387
* 1103 1
+ 55 59
= 2389 2390
all 2391
spec 80 51 1077
spec 2392 51 2393
spec 2388 121 2394
subst 2369 2370 2289 2385 2395
refl 2366
law 2397
subst 2368 2360 2289 2396 2398
+ 1 2363
= 2364 2400
refl 2361
law 2402
subst 2401 2359 121 2376 2403
subst 2365 2366 2290 2399 2404
* 1092 1
+ 55 2386
= 2406 2407
spec 2392 1091 2393
spec 2408 121 2409
subst 2358 2361 2290 2405 2410
* 1 207
= 2282 2412
refl 1371
law 2414
subst 2413 547 1092 1149 2415
subst 2283 2356 2290 2411 2416
subst 2283 2290 2284 2355 2417
subst 2283 2284 688 2288 2418
= 2280 1154
refl 1154
law 2421
subst 2420 1 121 1077 2422
subst 2281 1371 688 2419 2423
subst 2279 1154 688 2424 1077
mp 2256 1077 2425
= 483 1
subst 2427 5 0 1077 1077
mp 2257 1077 2428
= 431 1
* 547 483
= 2431 1
= 2431 1154
refl 2273
law 2434
subst 2433 431 0 2428 2435
subst 2432 1089 0 1153 2436
subst 2430 2273 0 2437 1077
mp 2195 1077 2438
= 344 1
subst 2440 483 688 2425 1077
mp 2258 2439 2441
intro 2442
mp 2261 2429 2443
intro 2444
mp 2264 2426 2445
intro 2446
intro 2447
mp 2275 1077 1077
intro 2449
intro 2450
mp 2277 1077 2451
intro 2452
dne 2453
mp 2275 2448 2454
intro 2455
mp 2274 1077 1077
intro 2457
intro 2458
mp 2277 1077 2459
intro 2460
dne 2461
mp 2274 2456 2462
intro 2463
s 812
* 2465 622
s 2466
= 1316 2467
imp 2468 83
all 2469
imp 2470 83
* 1 2467
+ 2472 344
= 629 2473
imp 2474 83
all 2475
imp 2476 83
imp 2477 83
imp 2471 2478
imp 2479 83
* 2465 605
s 2481
= 568 2482
imp 2483 83
all 2484
imp 2485 83
* 1 2482
+ 2487 431
= 612 2488
imp 2489 83
all 2490
imp 2491 83
imp 2492 83
imp 2486 2493
imp 2494 83
+ 569 1
* 812 622
s 2497
= 2496 2498
imp 2499 83
all 2500
imp 2501 83
* 1 2498
+ 2503 483
= 629 2504
imp 2505 83
all 2506
imp 2507 83
imp 2508 83
imp 2502 2509
imp 2510 83
+ 1858 1
* 812 605
s 2513
= 2512 2514
imp 2515 83
all 2516
imp 2517 83
* 1 2514
+ 2519 688
= 612 2520
imp 2521 83
all 2522
imp 2523 83
imp 2524 83
imp 2518 2525
imp 2526 83
+ 812 1
= 2528 812
imp 2529 83
all 2530
imp 2531 83
s 622
* 323 2533
s 2534
+ 2535 1
= 2536 2535
imp 2537 83
all 2538
imp 2539 83
+ 774 1
* 2535 612
s 2542
= 2541 2543
imp 2544 83
all 2545
imp 2546 83
* 1 2543
+ 2548 542
= 2179 2549
imp 2550 83
all 2551
imp 2552 83
imp 2553 83
imp 2547 2554
imp 2555 83
* 2535 629
s 2557
= 2512 2558
imp 2559 83
all 2560
imp 2561 83
* 1 2558
+ 2563 688
= 605 2564
imp 2565 83
all 2566
imp 2567 83
imp 2568 83
imp 2562 2569
imp 2570 83
s 2535
* 2572 612
s 2573
= 2496 2574
imp 2575 83
all 2576
imp 2577 83
* 1 2574
+ 2579 483
= 2179 2580
imp 2581 83
all 2582
imp 2583 83
imp 2584 83
imp 2578 2585
imp 2586 83
* 2572 629
s 2588
= 7 2589
imp 2590 83
all 2591
imp 2592 83
* 1 2589
+ 2594 5
= 605 2595
imp 2596 83
all 2597
imp 2598 83
imp 2599 83
imp 2593 2600
imp 2601 83
= 431 2431
= 1 688
imp 2604 83
imp 2603 2605
imp 2606 83
imp 2602 2607
imp 2587 2608
imp 2571 2609
imp 2556 2610
imp 2540 2611
s 629
* 323 2613
s 2614
+ 2615 1
= 2616 2615
imp 2617 83
all 2618
imp 2619 83
+ 810 1
* 2615 2179
s 2622
= 2621 2623
imp 2624 83
all 2625
imp 2626 83
v n17
* 1 2623
+ 2629 598
= 2628 2630
imp 2631 83
all 2632
imp 2633 83
imp 2634 83
imp 2627 2635
imp 2636 83
* 2615 605
s 2638
= 2541 2639
imp 2640 83
all 2641
imp 2642 83
* 1 2639
+ 2644 542
= 612 2645
imp 2646 83
all 2647
imp 2648 83
imp 2649 83
imp 2643 2650
imp 2651 83
s 2615
* 2653 2179
s 2654
= 154 2655
imp 2656 83
all 2657
imp 2658 83
* 1 2655
+ 2660 17
= 2628 2661
imp 2662 83
all 2663
imp 2664 83
imp 2665 83
imp 2659 2666
imp 2667 83
* 2653 605
s 2669
= 7 2670
imp 2671 83
all 2672
imp 2673 83
* 1 2670
+ 2675 5
= 612 2676
imp 2677 83
all 2678
imp 2679 83
imp 2680 83
imp 2674 2681
imp 2682 83
* 547 688
= 5 2684
imp 2285 83
imp 2685 2686
imp 2687 83
imp 2683 2688
imp 2668 2689
imp 2652 2690
imp 2637 2691
imp 2620 2692
all 2693
s 605
* 323 2695
s 2696
+ 2697 1
= 2698 2697
imp 2699 83
all 2700
imp 2701 83
+ 2533 1
* 2697 2628
s 2704
= 2703 2705
imp 2706 83
all 2707
imp 2708 83
v n18
* 1 2705
+ 2711 622
= 2710 2712
imp 2713 83
all 2714
imp 2715 83
imp 2716 83
imp 2709 2717
imp 2718 83
* 2697 612
s 2720
= 368 2721
imp 2722 83
all 2723
imp 2724 83
* 1 2721
+ 2726 106
= 2179 2727
imp 2728 83
all 2729
imp 2730 83
imp 2731 83
imp 2725 2732
imp 2733 83
s 2697
* 2735 2628
s 2736
= 154 2737
imp 2738 83
all 2739
imp 2740 83
* 1 2737
+ 2742 17
= 2710 2743
imp 2744 83
all 2745
imp 2746 83
imp 2747 83
imp 2741 2748
imp 2749 83
* 2735 612
s 2751
= 7 2752
imp 2753 83
all 2754
imp 2755 83
* 1 2752
+ 2757 5
= 2179 2758
imp 2759 83
all 2760
imp 2761 83
imp 2762 83
imp 2756 2763
imp 2764 83
= 1 598
imp 2766 83
imp 671 2767
imp 2768 83
imp 2765 2769
imp 2750 2770
imp 2734 2771
imp 2719 2772
imp 2702 2773
all 2774
all 2775
s 612
* 323 2777
s 2778
+ 2779 1
= 2780 2779
imp 2781 83
all 2782
imp 2783 83
* 2779 2710
s 2785
= 206 2786
imp 2787 83
all 2788
imp 2789 83
v n19
* 1 2786
+ 2792 121
= 2791 2793
imp 2794 83
all 2795
imp 2796 83
imp 2797 83
imp 2790 2798
imp 2799 83
* 2779 2179
s 2801
= 368 2802
imp 2803 83
all 2804
imp 2805 83
* 1 2802
+ 2807 106
= 2628 2808
imp 2809 83
all 2810
imp 2811 83
imp 2812 83
imp 2806 2813
imp 2814 83
s 2779
* 2816 2710
s 2817
= 154 2818
imp 2819 83
all 2820
imp 2821 83
* 1 2818
+ 2823 17
= 2791 2824
imp 2825 83
all 2826
imp 2827 83
imp 2828 83
imp 2822 2829
imp 2830 83
* 2816 2179
s 2832
= 7 2833
imp 2834 83
all 2835
imp 2836 83
* 1 2833
+ 2838 5
= 2628 2839
imp 2840 83
all 2841
imp 2842 83
imp 2843 83
imp 2837 2844
imp 2845 83
imp 2846 675
imp 2831 2847
imp 2815 2848
imp 2800 2849
imp 2784 2850
all 2851
all 2852
all 2853
s 2179
* 323 2855
s 2856
= 597 2857
imp 2858 83
all 2859
imp 2860 83
* 208 2791
s 2862
= 206 2863
imp 2864 83
all 2865
imp 2866 83
v n20
* 1 2863
+ 2869 121
= 2868 2870
imp 2871 83
all 2872
imp 2873 83
imp 2874 83
imp 2867 2875
imp 2876 83
* 208 2628
s 2878
= 368 2879
imp 2880 83
all 2881
imp 2882 83
* 1 2879
+ 2884 106
= 2710 2885
imp 2886 83
all 2887
imp 2888 83
imp 2889 83
imp 2883 2890
imp 2891 83
* 639 2791
s 2893
= 154 2894
imp 2895 83
all 2896
imp 2897 83
* 1 2894
+ 2899 17
= 2868 2900
imp 2901 83
all 2902
imp 2903 83
imp 2904 83
imp 2898 2905
imp 2906 83
* 639 2628
s 2908
= 7 2909
imp 2910 83
all 2911
imp 2912 83
* 1 2909
+ 2914 5
= 2710 2915
imp 2916 83
all 2917
imp 2918 83
imp 2919 83
imp 2913 2920
imp 2921 83
imp 2922 675
imp 2907 2923
imp 2892 2924
imp 2877 2925
imp 2861 2926
all 2927
all 2928
all 2929
all 2930
* 323 774
spec 2931 2932 1077
spec 2854 483 2933
spec 2776 431 2934
spec 2694 344 2935
spec 2612 207 2936
s 2932
+ 2938 0
= 2939 2938
spec 2530 0 1077
+ 812 0
= 2942 1
+ 542 542
+ 51 2944
+ 51 2945
+ 51 2946
= 1 812
= 812 1
+ 2946 51
+ 598 598
+ 51 2951
+ 51 2952
+ 2953 51
= 2954 1
+ 2945 51
+ 51 2956
+ 2952 51
+ 51 2958
= 2959 397
= 2958 1
+ 2944 51
+ 51 2962
+ 2951 51
+ 51 2964
= 2965 397
= 2964 1
+ 51 542
+ 542 2968
+ 598 397
+ 598 1
+ 51 2971
= 2970 2972
+ 622 8
+ 622 1
+ 5 2975
= 2974 2976
all 2977
spec 34 542 1077
spec 2978 51 2979
spec 2973 542 2980
+ 542 51
+ 542 2982
+ 598 51
+ 598 2984
= 2985 2971
+ 1 598
= 2971 2987
spec 15 542 1077
spec 2988 51 2989
refl 2983
law 2991
subst 2986 2982 2968 2990 2992
+ 2951 1
+ 598 2971
= 2994 2995
+ 622 5
+ 2997 1
= 2998 2974
all 2999
spec 23 542 1077
spec 3000 542 3001
spec 2996 51 3002
subst 2967 2983 2969 2993 3003
subst 2967 2969 2945 2981 3004
refl 2963
law 3006
subst 2966 2962 2945 3005 3007
+ 2952 1
+ 51 2994
= 3009 3010
spec 1107 2944 1108
spec 3011 51 3012
subst 2961 2963 2946 3008 3013
refl 2957
law 3015
subst 2960 2956 2946 3014 3016
+ 2953 1
+ 51 3009
= 3018 3019
spec 1107 2945 1108
spec 3020 51 3021
subst 2955 2957 2947 3017 3022
s 2946
= 1 2954
+ 2946 0
s 3026
+ 2953 0
s 3028
= 3029 170
add0 2946
law 3031
refl 3027
law 3033
subst 3030 3026 2946 3032 3034
addS 2946 0
law 3036
subst 2955 3027 3024 3035 3037
refl 2950
law 3039
subst 3025 2950 3024 3038 3040
= 812 170
= 811 1
* 1091 2968
+ 51 598
* 1091 3045
= 3046 1
+ 2968 2968
+ 3045 3045
= 3049 1
+ 51 2969
+ 598 3045
+ 51 3052
= 3053 397
refl 3051
law 3055
subst 3054 2969 2945 2981 3056
+ 3045 1
= 3058 2972
spec 1107 542 1108
spec 3059 2968 3060
subst 3050 3051 2946 3057 3061
* 51 2968
+ 3063 3063
* 51 3045
+ 3065 3065
= 3066 1
+ 2968 3063
+ 3045 3065
= 3069 3058
= 3065 1
* 51 51
+ 3072 1317
+ 3072 1382
= 3074 1
+ 51 1317
+ 51 1382
= 3077 397
spec 56 542 1077
refl 3076
law 3080
subst 3078 1317 542 3079 3081
+ 1 1382
= 3074 3083
spec 56 51 1077
refl 3073
law 3086
subst 3084 3072 51 3085 3087
subst 3075 3076 2968 3082 3088
* 51 397
+ 3072 55
= 3090 3091
* 51 8
+ 325 55
= 3093 3094
all 3095
spec 74 51 1077
spec 3096 51 3097
spec 3092 542 3098
subst 3071 3073 2968 3089 3099
refl 3068
law 3101
subst 3070 3063 2968 3100 3102
+ 1 3065
= 3066 3104
refl 3064
law 3106
subst 3105 3063 2968 3100 3107
subst 3067 3068 3048 3103 3108
spec 2388 2968 2394
subst 3047 3064 3048 3109 3110
subst 3047 3048 2946 3062 3111
* 1091 774
* 1091 810
= 3114 2386
= 810 1
= 1 2984
= 2984 1
+ 542 0
s 3119
+ 598 0
s 3121
= 3122 170
add0 542
law 3124
refl 3120
law 3126
subst 3123 3119 542 3125 3127
addS 542 0
law 3129
subst 3118 3120 774 3128 3130
refl 2982
law 3132
subst 3117 2982 774 3131 3133
subst 3116 2982 2968 2990 3134
refl 3113
law 3136
subst 3115 774 2968 3135 3137
* 1 810
= 811 3139
refl 2932
law 3141
subst 3140 323 1091 1144 3142
subst 3043 3113 3044 3138 3143
subst 3043 3044 2946 3112 3144
refl 2938
law 3146
subst 3042 2932 2946 3145 3147
subst 2949 3024 2950 3041 3148
subst 2949 2950 2947 3023 3149
subst 2948 2938 2947 3150 3147
+ 2947 0
add0 2947
law 3153
+ 1 0
= 2942 3155
refl 2939
law 3157
subst 3156 2938 2947 3150 3158
subst 2943 3152 2947 3154 3159
subst 2943 2947 2938 3151 3160
mp 2940 2941 3161
intro 3162
mp 2532 2937 3163
mp 2527 3164 1077
mp 2511 3165 1077
mp 2495 3166 1077
mp 2480 3167 1077
mp 2278 2464 3168
intro 3169
mp 2269 1077 1077
intro 3171
intro 3172
mp 2271 1077 3173
intro 3174
dne 3175
mp 2269 3170 3176
intro 3177
mp 2268 1077 1077
intro 3179
intro 3180
mp 2271 1077 3181
intro 3182
dne 3183
mp 2268 3178 3184
intro 3185
s 2206
* 3187 622
s 3188
= 2496 3189
imp 3190 83
all 3191
imp 3192 83
* 1 3189
+ 3194 483
= 629 3195
imp 3196 83
all 3197
imp 3198 83
imp 3199 83
imp 3193 3200
imp 3201 83
* 3187 605
s 3203
= 2512 3204
imp 3205 83
all 3206
imp 3207 83
* 1 3204
+ 3209 688
= 612 3210
imp 3211 83
all 3212
imp 3213 83
imp 3214 83
imp 3208 3215
imp 3216 83
* 2206 605
s 3218
= 154 3219
imp 3220 83
all 3221
imp 3222 83
* 1 3219
+ 3224 17
= 612 3225
imp 3226 83
all 3227
imp 3228 83
imp 3229 83
imp 3223 3230
imp 3231 83
+ 2206 1
= 3233 812
imp 3234 83
all 3235
imp 3236 83
s 1473
+ 3238 1
= 3239 2535
imp 3240 83
all 3241
imp 3242 83
* 3238 612
s 3244
= 368 3245
imp 3246 83
all 3247
imp 3248 83
* 1 3245
+ 3250 106
= 2179 3251
imp 3252 83
all 3253
imp 3254 83
imp 3255 83
imp 3249 3256
imp 3257 83
* 3238 629
s 3259
= 154 3260
imp 3261 83
all 3262
imp 3263 83
* 1 3260
+ 3265 17
= 605 3266
imp 3267 83
all 3268
imp 3269 83
imp 3270 83
imp 3264 3271
imp 3272 83
s 3238
* 3274 612
s 3275
= 2541 3276
imp 3277 83
all 3278
imp 3279 83
* 1 3276
+ 3281 542
= 2179 3282
imp 3283 83
all 3284
imp 3285 83
imp 3286 83
imp 3280 3287
imp 3288 83
* 3274 629
s 3290
= 7 3291
imp 3292 83
all 3293
imp 3294 83
* 1 3291
+ 3296 5
= 605 3297
imp 3298 83
all 3299
imp 3300 83
imp 3301 83
imp 3295 3302
imp 3303 83
= 688 2280
= 1 17
imp 3306 83
imp 3305 3307
imp 3308 83
imp 3304 3309
imp 3289 3310
imp 3273 3311
imp 3258 3312
imp 3243 3313
* 323 629
s 3315
s 3316
+ 3317 1
= 3318 2615
imp 3319 83
all 3320
imp 3321 83
* 3317 2179
s 3323
= 206 3324
imp 3325 83
all 3326
imp 3327 83
* 1 3324
+ 3329 121
= 2628 3330
imp 3331 83
all 3332
imp 3333 83
imp 3334 83
imp 3328 3335
imp 3336 83
* 3317 605
s 3338
= 368 3339
imp 3340 83
all 3341
imp 3342 83
* 1 3339
+ 3344 106
= 612 3345
imp 3346 83
all 3347
imp 3348 83
imp 3349 83
imp 3343 3350
imp 3351 83
s 3317
* 3353 2179
s 3354
= 154 3355
imp 3356 83
all 3357
imp 3358 83
* 1 3355
+ 3360 17
= 2628 3361
imp 3362 83
all 3363
imp 3364 83
imp 3365 83
imp 3359 3366
imp 3367 83
* 3353 605
s 3369
= 7 3370
imp 3371 83
all 3372
imp 3373 83
* 1 3370
+ 3375 5
= 612 3376
imp 3377 83
all 3378
imp 3379 83
imp 3380 83
imp 3374 3381
imp 3382 83
imp 3383 675
imp 3368 3384
imp 3352 3385
imp 3337 3386
imp 3322 3387
all 3388
* 323 605
s 3390
s 3391
+ 3392 1
= 3393 2697
imp 3394 83
all 3395
imp 3396 83
* 3392 2628
s 3398
= 597 3399
imp 3400 83
all 3401
imp 3402 83
* 1 3399
+ 3404 207
= 2710 3405
imp 3406 83
all 3407
imp 3408 83
imp 3409 83
imp 3403 3410
imp 3411 83
* 3392 612
s 3413
= 368 3414
imp 3415 83
all 3416
imp 3417 83
* 1 3414
+ 3419 106
= 2179 3420
imp 3421 83
all 3422
imp 3423 83
imp 3424 83
imp 3418 3425
imp 3426 83
s 3392
* 3428 2628
s 3429
= 154 3430
imp 3431 83
all 3432
imp 3433 83
* 1 3430
+ 3435 17
= 2710 3436
imp 3437 83
all 3438
imp 3439 83
imp 3440 83
imp 3434 3441
imp 3442 83
* 3428 612
s 3444
= 7 3445
imp 3446 83
all 3447
imp 3448 83
* 1 3445
+ 3450 5
= 2179 3451
imp 3452 83
all 3453
imp 3454 83
imp 3455 83
imp 3449 3456
imp 3457 83
imp 671 754
imp 3459 83
imp 3458 3460
imp 3443 3461
imp 3427 3462
imp 3412 3463
imp 3397 3464
all 3465
all 3466
* 323 612
s 3468
s 3469
+ 3470 1
= 3471 2779
imp 3472 83
all 3473
imp 3474 83
* 3470 2710
s 3476
= 206 3477
imp 3478 83
all 3479
imp 3480 83
* 1 3477
+ 3482 121
= 2791 3483
imp 3484 83
all 3485
imp 3486 83
imp 3487 83
imp 3481 3488
imp 3489 83
* 3470 2179
s 3491
= 368 3492
imp 3493 83
all 3494
imp 3495 83
* 1 3492
+ 3497 106
= 2628 3498
imp 3499 83
all 3500
imp 3501 83
imp 3502 83
imp 3496 3503
imp 3504 83
s 3470
* 3506 2710
s 3507
= 154 3508
imp 3509 83
all 3510
imp 3511 83
* 1 3508
+ 3513 17
= 2791 3514
imp 3515 83
all 3516
imp 3517 83
imp 3518 83
imp 3512 3519
imp 3520 83
* 3506 2179
s 3522
= 7 3523
imp 3524 83
all 3525
imp 3526 83
* 1 3523
+ 3528 5
= 2628 3529
imp 3530 83
all 3531
imp 3532 83
imp 3533 83
imp 3527 3534
imp 3535 83
imp 3536 675
imp 3521 3537
imp 3505 3538
imp 3490 3539
imp 3475 3540
all 3541
all 3542
all 3543
spec 2931 1345 1077
spec 3544 5 3545
spec 3467 1 3546
spec 3389 483 3547
spec 3314 431 3548
+ 2143 51
= 3550 2938
spec 3235 51 1077
+ 2206 51
= 3553 1
+ 1 51
= 3553 3555
= 2206 1
s 2945
= 1 2958
+ 2945 0
s 3560
+ 2952 0
s 3562
= 3563 170
add0 2945
law 3565
refl 3561
law 3567
subst 3564 3560 2945 3566 3568
addS 2945 0
law 3570
subst 2961 3561 3558 3569 3571
refl 2956
law 3573
subst 3559 2956 3558 3572 3574
= 2206 170
= 600 1
s 2944
= 1 2964
+ 2944 0
s 3580
+ 2951 0
s 3582
= 3583 170
add0 2944
law 3585
refl 3581
law 3587
subst 3584 3580 2944 3586 3588
addS 2944 0
law 3590
subst 2967 3581 3578 3589 3591
refl 2962
law 3593
subst 3579 2962 3578 3592 3594
= 600 170
= 599 1
* 1091 542
* 1091 598
= 3599 1
+ 1317 1317
+ 1382 1382
= 3602 1
+ 542 1317
+ 598 1382
= 3605 2971
refl 3604
law 3607
subst 3606 1317 542 3079 3608
= 3602 3083
refl 3601
law 3611
subst 3610 1317 542 3079 3612
subst 3603 3604 2944 3609 3613
spec 2388 542 2394
subst 3600 3601 2944 3614 3615
* 1 598
= 599 3617
refl 1344
law 3619
subst 3618 323 1091 1144 3620
subst 3597 3598 2944 3616 3621
refl 1345
law 3623
subst 3596 1344 2944 3622 3624
subst 3577 3578 2962 3595 3625
subst 3577 2962 2945 3005 3626
refl 2143
law 3628
subst 3576 1345 2945 3627 3629
subst 3557 3558 2956 3575 3630
subst 3557 2956 2946 3014 3631
refl 3550
law 3633
subst 3556 2143 2946 3632 3634
subst 3554 2950 2947 3023 3635
subst 3554 2947 2938 3151 3636
mp 3551 3552 3637
intro 3638
mp 3237 3549 3639
mp 3232 3640 1077
mp 2221 3641 1077
* 6 612
s 3643
= 2541 3644
imp 3645 83
all 3646
imp 3647 83
* 1 3644
+ 3649 542
= 2179 3650
imp 3651 83
all 3652
imp 3653 83
imp 3654 83
imp 3648 3655
imp 3656 83
= 1 2206
subst 3658 2143 2946 3632 3629
subst 3043 2946 2143 3659 3145
subst 3657 2932 2143 3660 1077
mp 3217 3642 3661
* 6 629
s 3663
= 2512 3664
imp 3665 83
all 3666
imp 3667 83
* 1 3664
+ 3669 688
= 605 3670
imp 3671 83
all 3672
imp 3673 83
imp 3674 83
imp 3668 3675
imp 3676 83
subst 3677 2932 2143 3660 1077
mp 3202 3662 3678
mp 2272 3186 3679
intro 3680
mp 753 1077 1077
intro 3682
intro 3683
mp 755 1077 3684
intro 3685
dne 3686
mp 753 3681 3687
intro 3688
mp 752 1077 1077
intro 3690
intro 3691
mp 755 1077 3692
intro 3693
dne 3694
mp 752 3689 3695
intro 3696
mp 756 1077 1077
intro 3698
intro 3699
mp 758 1077 3700
intro 3701
dne 3702
mp 756 3697 3703
intro 3704
intro 1085
intro 3706
mp 758 1077 3707
intro 3708
dne 3709
mp 751 3705 3710
intro 3711
mp 759 1077 1077
intro 3713
intro 3714
mp 761 1077 3715
intro 3716
dne 3717
mp 759 3712 3718
intro 3719
mp 750 1077 1077
intro 3721
intro 3722
mp 761 1077 3723
intro 3724
dne 3725
mp 750 3720 3726
intro 3727
* 600 622
s 3729
= 368 3730
imp 3731 83
all 3732
imp 3733 83
* 1 3730
+ 3735 106
= 629 3736
imp 3737 83
all 3738
imp 3739 83
imp 3740 83
imp 3734 3741
imp 3742 83
* 600 605
s 3744
= 206 3745
imp 3746 83
all 3747
imp 3748 83
* 1 3745
+ 3750 121
= 612 3751
imp 3752 83
all 3753
imp 3754 83
imp 3755 83
imp 3749 3756
imp 3757 83
* 323 2179
s 3759
= 597 3760
imp 3761 83
all 3762
imp 3763 83
imp 3764 2926
all 3765
all 3766
all 3767
all 3768
all 3769
= 154 612
imp 3771 83
all 3772
imp 3773 83
imp 3774 563
all 3775
all 3776
* 2613 5
s 3778
= 568 3779
imp 3780 83
all 3781
imp 3782 83
* 1 3779
+ 3784 431
= 17 3785
imp 3786 83
all 3787
imp 3788 83
imp 3789 83
imp 3783 3790
imp 3791 83
imp 3792 83
imp 3777 3793
imp 3794 83
imp 3795 83
imp 339 3796
imp 3797 83
imp 3798 83
all 3799
imp 3800 83
imp 3801 83
all 3802
imp 3803 83
= 154 2179
imp 3805 83
all 3806
imp 3807 83
imp 3808 563
all 3809
all 3810
* 2695 5
s 3812
= 2496 3813
imp 3814 83
all 3815
imp 3816 83
* 1 3813
+ 3818 483
= 17 3819
imp 3820 83
all 3821
imp 3822 83
imp 3823 83
imp 3817 3824
imp 3825 83
imp 3826 83
imp 3811 3827
imp 3828 83
imp 3829 83
imp 339 3830
imp 3831 83
imp 3832 83
all 3833
imp 3834 83
imp 3835 83
all 3836
imp 3837 83
* 323 2628
s 3839
= 597 3840
imp 3841 83
all 3842
imp 3843 83
* 208 2868
s 3845
= 206 3846
imp 3847 83
all 3848
imp 3849 83
v n21
* 1 3846
+ 3852 121
= 3851 3853
imp 3854 83
all 3855
imp 3856 83
imp 3857 83
imp 3850 3858
imp 3859 83
* 208 2710
s 3861
= 368 3862
imp 3863 83
all 3864
imp 3865 83
* 1 3862
+ 3867 106
= 2791 3868
imp 3869 83
all 3870
imp 3871 83
imp 3872 83
imp 3866 3873
imp 3874 83
* 639 2868
s 3876
= 154 3877
imp 3878 83
all 3879
imp 3880 83
* 1 3877
+ 3882 17
= 3851 3883
imp 3884 83
all 3885
imp 3886 83
imp 3887 83
imp 3881 3888
imp 3889 83
* 639 2710
s 3891
= 7 3892
imp 3893 83
all 3894
imp 3895 83
* 1 3892
+ 3897 5
= 2791 3898
imp 3899 83
all 3900
imp 3901 83
imp 3902 83
imp 3896 3903
imp 3904 83
imp 3905 675
imp 3890 3906
imp 3875 3907
imp 3860 3908
imp 3844 3909
all 3910
all 3911
all 3912
all 3913
all 3914
* 1473 612
s 3916
= 597 3917
imp 3918 83
all 3919
imp 3920 83
* 1 3917
+ 3922 207
= 2179 3923
imp 3924 83
all 3925
imp 3926 83
imp 3927 83
imp 3921 3928
imp 3929 83
* 1473 629
s 3931
= 206 3932
imp 3933 83
all 3934
imp 3935 83
* 1 3932
+ 3937 121
= 605 3938
imp 3939 83
all 3940
imp 3941 83
imp 3942 83
imp 3936 3943
imp 3944 83
= 7 3260
imp 3946 83
all 3947
imp 3948 83
+ 3265 5
= 605 3950
imp 3951 83
all 3952
imp 3953 83
imp 3954 83
imp 3949 3955
imp 3956 83
imp 751 1373
imp 3958 83
imp 3959 83
imp 2010 3960
imp 3961 83
imp 3962 83
imp 2009 3963
imp 3964 83
imp 3957 3965
imp 3258 3966
imp 3945 3967
imp 3930 3968
imp 3915 3969
imp 3838 3970
= 154 2628
imp 3972 83
all 3973
imp 3974 83
imp 3975 563
all 3976
all 3977
* 2777 5
s 3979
= 2512 3980
imp 3981 83
all 3982
imp 3983 83
* 1 3980
+ 3985 688
= 17 3986
imp 3987 83
all 3988
imp 3989 83
imp 3990 83
imp 3984 3991
imp 3992 83
imp 3993 83
imp 3978 3994
imp 3995 83
imp 3996 83
imp 339 3997
imp 3998 83
imp 3999 83
all 4000
imp 4001 83
imp 4002 83
all 4003
imp 4004 83
* 323 2710
s 4006
= 597 4007
imp 4008 83
all 4009
imp 4010 83
* 208 3851
s 4012
= 206 4013
imp 4014 83
all 4015
imp 4016 83
v n22
* 1 4013
+ 4019 121
= 4018 4020
imp 4021 83
all 4022
imp 4023 83
imp 4024 83
imp 4017 4025
imp 4026 83
= 368 2863
imp 4028 83
all 4029
imp 4030 83
+ 2869 106
= 2868 4032
imp 4033 83
all 4034
imp 4035 83
imp 4036 83
imp 4031 4037
imp 4038 83
* 639 3851
s 4040
= 154 4041
imp 4042 83
all 4043
imp 4044 83
* 1 4041
+ 4046 17
= 4018 4047
imp 4048 83
all 4049
imp 4050 83
imp 4051 83
imp 4045 4052
imp 4053 83
= 7 2894
imp 4055 83
all 4056
imp 4057 83
+ 2899 5
= 2868 4059
imp 4060 83
all 4061
imp 4062 83
imp 4063 83
imp 4058 4064
imp 4065 83
imp 4066 675
imp 4054 4067
imp 4039 4068
imp 4027 4069
imp 4011 4070
all 4071
all 4072
all 4073
all 4074
all 4075
* 3316 2179
s 4077
= 1316 4078
imp 4079 83
all 4080
imp 4081 83
* 1 4078
+ 4083 344
= 2628 4084
imp 4085 83
all 4086
imp 4087 83
imp 4088 83
imp 4082 4089
imp 4090 83
* 3316 605
s 4092
= 597 4093
imp 4094 83
all 4095
imp 4096 83
* 1 4093
+ 4098 207
= 612 4099
imp 4100 83
all 4101
imp 4102 83
imp 4103 83
imp 4097 4104
imp 4105 83
= 154 3324
imp 4107 83
all 4108
imp 4109 83
+ 3329 17
= 2628 4111
imp 4112 83
all 4113
imp 4114 83
imp 4115 83
imp 4110 4116
imp 4117 83
= 7 3339
imp 4119 83
all 4120
imp 4121 83
+ 3344 5
= 612 4123
imp 4124 83
all 4125
imp 4126 83
imp 4127 83
imp 4122 4128
imp 4129 83
imp 752 1435
imp 4131 83
imp 4132 83
imp 2071 4133
imp 4134 83
imp 4135 83
imp 2070 4136
imp 4137 83
imp 4130 4138
imp 4118 4139
imp 4106 4140
imp 4091 4141
imp 4076 4142
imp 4005 4143
all 4144
= 154 2710
imp 4146 83
all 4147
imp 4148 83
imp 4149 563
all 4150
all 4151
* 2855 5
s 4153
= 2541 4154
imp 4155 83
all 4156
imp 4157 83
* 1 4154
+ 4159 542
= 17 4160
imp 4161 83
all 4162
imp 4163 83
imp 4164 83
imp 4158 4165
imp 4166 83
imp 4167 83
imp 4152 4168
imp 4169 83
imp 4170 83
imp 339 4171
imp 4172 83
imp 4173 83
all 4174
imp 4175 83
imp 4176 83
all 4177
imp 4178 83
* 323 2791
s 4180
= 597 4181
imp 4182 83
all 4183
imp 4184 83
* 208 4018
s 4186
= 206 4187
imp 4188 83
all 4189
imp 4190 83
v n23
* 1 4187
+ 4193 121
= 4192 4194
imp 4195 83
all 4196
imp 4197 83
imp 4198 83
imp 4191 4199
imp 4200 83
= 368 3846
imp 4202 83
all 4203
imp 4204 83
+ 3852 106
= 3851 4206
imp 4207 83
all 4208
imp 4209 83
imp 4210 83
imp 4205 4211
imp 4212 83
* 639 4018
s 4214
= 154 4215
imp 4216 83
all 4217
imp 4218 83
* 1 4215
+ 4220 17
= 4192 4221
imp 4222 83
all 4223
imp 4224 83
imp 4225 83
imp 4219 4226
imp 4227 83
= 7 3877
imp 4229 83
all 4230
imp 4231 83
+ 3882 5
= 3851 4233
imp 4234 83
all 4235
imp 4236 83
imp 4237 83
imp 4232 4238
imp 4239 83
imp 4240 675
imp 4228 4241
imp 4213 4242
imp 4201 4243
imp 4185 4244
all 4245
all 4246
all 4247
all 4248
all 4249
* 3391 2628
s 4251
= 568 4252
imp 4253 83
all 4254
imp 4255 83
* 1 4252
+ 4257 431
= 2710 4258
imp 4259 83
all 4260
imp 4261 83
imp 4262 83
imp 4256 4263
imp 4264 83
* 3391 612
s 4266
= 368 4267
imp 4268 83
all 4269
imp 4270 83
* 1 4267
+ 4272 106
= 2179 4273
imp 4274 83
all 4275
imp 4276 83
imp 4277 83
imp 4271 4278
imp 4279 83
= 154 3399
imp 4281 83
all 4282
imp 4283 83
+ 3404 17
= 2710 4285
imp 4286 83
all 4287
imp 4288 83
imp 4289 83
imp 4284 4290
imp 4291 83
= 7 3414
imp 4293 83
all 4294
imp 4295 83
+ 3419 5
= 2179 4297
imp 4298 83
all 4299
imp 4300 83
imp 4301 83
imp 4296 4302
imp 4303 83
= 1 431
imp 4305 83
imp 752 4306
imp 4307 83
imp 4308 83
imp 751 4309
imp 4310 83
imp 4311 83
imp 2131 4312
imp 4313 83
imp 4304 4314
imp 4292 4315
imp 4280 4316
imp 4265 4317
imp 4250 4318
imp 4179 4319
all 4320
all 4321
= 154 2791
imp 4323 83
all 4324
imp 4325 83
imp 4326 563
all 4327
all 4328
s 2628
* 4330 5
s 4331
= 2621 4332
imp 4333 83
all 4334
imp 4335 83
* 1 4332
+ 4337 598
= 17 4338
imp 4339 83
all 4340
imp 4341 83
imp 4342 83
imp 4336 4343
imp 4344 83
imp 4345 83
imp 4329 4346
imp 4347 83
imp 4348 83
imp 339 4349
imp 4350 83
imp 4351 83
all 4352
imp 4353 83
imp 4354 83
all 4355
imp 4356 83
* 323 2868
s 4358
= 597 4359
imp 4360 83
all 4361
imp 4362 83
* 208 4192
s 4364
= 206 4365
imp 4366 83
all 4367
imp 4368 83
v n24
* 1 4365
+ 4371 121
= 4370 4372
imp 4373 83
all 4374
imp 4375 83
imp 4376 83
imp 4369 4377
imp 4378 83
= 368 4013
imp 4380 83
all 4381
imp 4382 83
+ 4019 106
= 4018 4384
imp 4385 83
all 4386
imp 4387 83
imp 4388 83
imp 4383 4389
imp 4390 83
* 639 4192
s 4392
= 154 4393
imp 4394 83
all 4395
imp 4396 83
* 1 4393
+ 4398 17
= 4370 4399
imp 4400 83
all 4401
imp 4402 83
imp 4403 83
imp 4397 4404
imp 4405 83
= 7 4041
imp 4407 83
all 4408
imp 4409 83
+ 4046 5
= 4018 4411
imp 4412 83
all 4413
imp 4414 83
imp 4415 83
imp 4410 4416
imp 4417 83
imp 4418 675
imp 4406 4419
imp 4391 4420
imp 4379 4421
imp 4363 4422
all 4423
all 4424
all 4425
all 4426
all 4427
* 3469 2710
s 4429
= 206 4430
imp 4431 83
all 4432
imp 4433 83
* 1 4430
+ 4435 121
= 2791 4436
imp 4437 83
all 4438
imp 4439 83
imp 4440 83
imp 4434 4441
imp 4442 83
* 3469 2179
s 4444
= 368 4445
imp 4446 83
all 4447
imp 4448 83
* 1 4445
+ 4450 106
= 2628 4451
imp 4452 83
all 4453
imp 4454 83
imp 4455 83
imp 4449 4456
imp 4457 83
= 154 3477
imp 4459 83
all 4460
imp 4461 83
+ 3482 17
= 2791 4463
imp 4464 83
all 4465
imp 4466 83
imp 4467 83
imp 4462 4468
imp 4469 83
= 7 3492
imp 4471 83
all 4472
imp 4473 83
+ 3497 5
= 2628 4475
imp 4476 83
all 4477
imp 4478 83
imp 4479 83
imp 4474 4480
imp 4481 83
= 106 483
= 1 483
imp 4484 83
imp 752 4485
imp 4486 83
imp 4487 83
imp 751 4488
imp 4489 83
imp 4490 83
imp 4483 4491
imp 4492 83
imp 4482 4493
imp 4470 4494
imp 4458 4495
imp 4443 4496
imp 4428 4497
imp 4357 4498
all 4499
all 4500
all 4501
= 154 2868
imp 4503 83
all 4504
imp 4505 83
imp 4506 563
all 4507
all 4508
s 2710
* 4510 5
s 4511
= 568 4512
imp 4513 83
all 4514
imp 4515 83
* 1 4512
+ 4517 431
= 17 4518
imp 4519 83
all 4520
imp 4521 83
imp 4522 83
imp 4516 4523
imp 4524 83
imp 4525 83
imp 4509 4526
imp 4527 83
imp 4528 83
imp 339 4529
imp 4530 83
imp 4531 83
all 4532
imp 4533 83
imp 4534 83
all 4535
imp 4536 83
* 323 3851
s 4538
= 597 4539
imp 4540 83
all 4541
imp 4542 83
* 208 4370
s 4544
= 206 4545
imp 4546 83
all 4547
imp 4548 83
v n25
* 1 4545
+ 4551 121
= 4550 4552
imp 4553 83
all 4554
imp 4555 83
imp 4556 83
imp 4549 4557
imp 4558 83
= 368 4187
imp 4560 83
all 4561
imp 4562 83
+ 4193 106
= 4192 4564
imp 4565 83
all 4566
imp 4567 83
imp 4568 83
imp 4563 4569
imp 4570 83
* 639 4370
s 4572
= 154 4573
imp 4574 83
all 4575
imp 4576 83
* 1 4573
+ 4578 17
= 4550 4579
imp 4580 83
all 4581
imp 4582 83
imp 4583 83
imp 4577 4584
imp 4585 83
= 7 4215
imp 4587 83
all 4588
imp 4589 83
+ 4220 5
= 4192 4591
imp 4592 83
all 4593
imp 4594 83
imp 4595 83
imp 4590 4596
imp 4597 83
imp 4598 675
imp 4586 4599
imp 4571 4600
imp 4559 4601
imp 4543 4602
all 4603
all 4604
all 4605
all 4606
all 4607
* 3760 2791
s 4609
= 206 4610
imp 4611 83
all 4612
imp 4613 83
* 1 4610
+ 4615 121
= 2868 4616
imp 4617 83
all 4618
imp 4619 83
imp 4620 83
imp 4614 4621
imp 4622 83
* 3760 2628
s 4624
= 368 4625
imp 4626 83
all 4627
imp 4628 83
* 1 4625
+ 4630 106
= 2710 4631
imp 4632 83
all 4633
imp 4634 83
imp 4635 83
imp 4629 4636
imp 4637 83
s 3760
* 4639 2791
s 4640
= 154 4641
imp 4642 83
all 4643
imp 4644 83
* 1 4641
+ 4646 17
= 2868 4647
imp 4648 83
all 4649
imp 4650 83
imp 4651 83
imp 4645 4652
imp 4653 83
* 4639 2628
s 4655
= 7 4656
imp 4657 83
all 4658
imp 4659 83
* 1 4656
+ 4661 5
= 2710 4662
imp 4663 83
all 4664
imp 4665 83
imp 4666 83
imp 4660 4667
imp 4668 83
imp 4669 762
imp 4654 4670
imp 4638 4671
imp 4623 4672
imp 4608 4673
imp 4537 4674
all 4675
all 4676
all 4677
all 4678
spec 4679 121 1077
spec 4502 106 4680
spec 4322 17 4681
spec 4145 5 4682
spec 3971 1 4683
mp 3804 4684 1077
* 323 4330
s 4686
= 1316 4687
imp 4688 83
all 4689
imp 4690 83
* 426 2868
s 4692
= 597 4693
imp 4694 83
all 4695
imp 4696 83
* 1 4693
+ 4698 207
= 3851 4699
imp 4700 83
all 4701
imp 4702 83
imp 4703 83
imp 4697 4704
imp 4705 83
* 426 2710
s 4707
= 206 4708
imp 4709 83
all 4710
imp 4711 83
* 1 4708
+ 4713 121
= 2791 4714
imp 4715 83
all 4716
imp 4717 83
imp 4718 83
imp 4712 4719
imp 4720 83
s 426
* 4722 2868
s 4723
= 368 4724
imp 4725 83
all 4726
imp 4727 83
* 1 4724
+ 4729 106
= 3851 4730
imp 4731 83
all 4732
imp 4733 83
imp 4734 83
imp 4728 4735
imp 4736 83
* 4722 2710
s 4738
= 7 4739
imp 4740 83
all 4741
imp 4742 83
* 1 4739
+ 4744 5
= 2791 4745
imp 4746 83
all 4747
imp 4748 83
imp 4749 83
imp 4743 4750
imp 4751 83
imp 4752 1310
imp 4737 4753
imp 4721 4754
imp 4706 4755
imp 4691 4756
* 323 4510
s 4758
= 568 4759
imp 4760 83
all 4761
imp 4762 83
* 567 3851
s 4764
= 1316 4765
imp 4766 83
all 4767
imp 4768 83
* 1 4765
+ 4770 344
= 4018 4771
imp 4772 83
all 4773
imp 4774 83
imp 4775 83
imp 4769 4776
imp 4777 83
* 567 2791
s 4779
= 597 4780
imp 4781 83
all 4782
imp 4783 83
* 1 4780
+ 4785 207
= 2868 4786
imp 4787 83
all 4788
imp 4789 83
imp 4790 83
imp 4784 4791
imp 4792 83
s 567
* 4794 3851
s 4795
= 154 4796
imp 4797 83
all 4798
imp 4799 83
* 1 4796
+ 4801 17
= 4018 4802
imp 4803 83
all 4804
imp 4805 83
imp 4806 83
imp 4800 4807
imp 4808 83
* 4794 2791
s 4810
= 7 4811
imp 4812 83
all 4813
imp 4814 83
* 1 4811
+ 4816 5
= 2868 4817
imp 4818 83
all 4819
imp 4820 83
imp 4821 83
imp 4815 4822
imp 4823 83
imp 4824 1375
imp 4809 4825
imp 4793 4826
imp 4778 4827
imp 4763 4828
all 4829
s 2791
* 323 4831
s 4832
= 2496 4833
imp 4834 83
all 4835
imp 4836 83
* 569 4018
s 4838
= 568 4839
imp 4840 83
all 4841
imp 4842 83
* 1 4839
+ 4844 431
= 4192 4845
imp 4846 83
all 4847
imp 4848 83
imp 4849 83
imp 4843 4850
imp 4851 83
* 569 2868
s 4853
= 368 4854
imp 4855 83
all 4856
imp 4857 83
* 1 4854
+ 4859 106
= 3851 4860
imp 4861 83
all 4862
imp 4863 83
imp 4864 83
imp 4858 4865
imp 4866 83
* 782 4018
s 4868
= 154 4869
imp 4870 83
all 4871
imp 4872 83
* 1 4869
+ 4874 17
= 4192 4875
imp 4876 83
all 4877
imp 4878 83
imp 4879 83
imp 4873 4880
imp 4881 83
* 782 2868
s 4883
= 7 4884
imp 4885 83
all 4886
imp 4887 83
* 1 4884
+ 4889 5
= 3851 4890
imp 4891 83
all 4892
imp 4893 83
imp 4894 83
imp 4888 4895
imp 4896 83
imp 4897 1437
imp 4882 4898
imp 4867 4899
imp 4852 4900
imp 4837 4901
all 4902
all 4903
s 2868
* 323 4905
s 4906
= 2512 4907
imp 4908 83
all 4909
imp 4910 83
* 1858 4192
s 4912
= 206 4913
imp 4914 83
all 4915
imp 4916 83
* 1 4913
+ 4918 121
= 4370 4919
imp 4920 83
all 4921
imp 4922 83
imp 4923 83
imp 4917 4924
imp 4925 83
* 1858 3851
s 4927
= 368 4928
imp 4929 83
all 4930
imp 4931 83
* 1 4928
+ 4933 106
= 4018 4934
imp 4935 83
all 4936
imp 4937 83
imp 4938 83
imp 4932 4939
imp 4940 83
* 1900 4192
s 4942
= 154 4943
imp 4944 83
all 4945
imp 4946 83
* 1 4943
+ 4948 17
= 4370 4949
imp 4950 83
all 4951
imp 4952 83
imp 4953 83
imp 4947 4954
imp 4955 83
* 1900 3851
s 4957
= 7 4958
imp 4959 83
all 4960
imp 4961 83
* 1 4958
+ 4963 5
= 4018 4964
imp 4965 83
all 4966
imp 4967 83
imp 4968 83
imp 4962 4969
imp 4970 83
imp 4971 675
imp 4956 4972
imp 4941 4973
imp 4926 4974
imp 4911 4975
all 4976
all 4977
all 4978
s 3851
* 323 4980
s 4981
= 597 4982
imp 4983 83
all 4984
imp 4985 83
imp 4986 4602
all 4987
all 4988
all 4989
all 4990
spec 4991 121 1077
spec 4979 106 4992
spec 4904 17 4993
spec 4830 5 4994
spec 4757 1 4995
+ 3760 1
= 4997 2857
imp 4998 83
all 4999
imp 5000 83
= 1316 3840
imp 5002 83
all 5003
imp 5004 83
+ 3840 1
= 5006 5
imp 5007 83
all 5008
imp 5009 83
= 1316 5
imp 5011 83
all 5012
imp 5013 83
imp 5010 5014
imp 5005 5015
= 568 17
imp 5017 83
all 5018
imp 5019 83
= 568 5
imp 5021 83
all 5022
imp 5023 83
imp 102 5024
imp 5020 5025
all 5026
spec 119 205 1077
spec 5027 3469 5028
spec 5016 2779 5029
mp 3764 5030 1077
+ 3469 323
= 5032 2779
spec 4999 323 1077
+ 3760 323
= 5035 1
+ 612 612
+ 51 5037
+ 51 5038
+ 51 5039
= 1 2857
= 2857 1
+ 5039 51
+ 2179 2179
+ 51 5044
+ 51 5045
+ 5046 51
= 5047 1
+ 5038 51
+ 51 5049
+ 5045 51
+ 51 5051
= 5052 397
= 5051 1
+ 5037 51
+ 51 5055
+ 5044 51
+ 51 5057
= 5058 397
= 5057 1
+ 51 612
+ 612 5061
+ 2179 397
+ 2179 1
+ 51 5064
= 5063 5065
+ 2628 8
+ 2628 1
+ 5 5068
= 5067 5069
all 5070
spec 34 612 1077
spec 5071 51 5072
spec 5066 612 5073
+ 612 51
+ 612 5075
+ 2179 51
+ 2179 5077
= 5078 5064
+ 1 2179
= 5064 5080
spec 15 612 1077
spec 5081 51 5082
refl 5076
law 5084
subst 5079 5075 5061 5083 5085
+ 5044 1
+ 2179 5064
= 5087 5088
+ 2628 5
+ 5090 1
= 5091 5067
all 5092
spec 23 612 1077
spec 5093 612 5094
spec 5089 51 5095
subst 5060 5076 5062 5086 5096
subst 5060 5062 5038 5074 5097
refl 5056
law 5099
subst 5059 5055 5038 5098 5100
+ 5045 1
+ 51 5087
= 5102 5103
spec 1107 5037 1108
spec 5104 51 5105
subst 5054 5056 5039 5101 5106
refl 5050
law 5108
subst 5053 5049 5039 5107 5109
+ 5046 1
+ 51 5102
= 5111 5112
spec 1107 5038 1108
spec 5113 51 5114
subst 5048 5050 5040 5110 5115
s 5039
= 1 5047
+ 5039 0
s 5119
+ 5046 0
s 5121
= 5122 170
add0 5039
law 5124
refl 5120
law 5126
subst 5123 5119 5039 5125 5127
addS 5039 0
law 5129
subst 5048 5120 5117 5128 5130
refl 5043
law 5132
subst 5118 5043 5117 5131 5133
= 2857 170
= 2856 1
* 1091 5061
+ 51 2179
* 1091 5138
= 5139 1
+ 5061 5061
+ 5138 5138
= 5142 1
+ 51 5062
+ 2179 5138
+ 51 5145
= 5146 397
refl 5144
law 5148
subst 5147 5062 5038 5074 5149
+ 5138 1
= 5151 5065
spec 1107 612 1108
spec 5152 5061 5153
subst 5143 5144 5039 5150 5154
* 51 5061
+ 5156 5156
* 51 5138
+ 5158 5158
= 5159 1
+ 5061 5156
+ 5138 5158
= 5162 5151
= 5158 1
* 51 612
+ 3072 5165
* 51 2179
+ 3072 5167
= 5168 1
+ 51 5165
+ 51 5167
= 5171 397
spec 56 612 1077
refl 5170
law 5174
subst 5172 5165 612 5173 5175
+ 1 5167
= 5168 5177
refl 5166
law 5179
subst 5178 3072 51 3085 5180
subst 5169 5170 5061 5176 5181
spec 3092 612 3098
subst 5164 5166 5061 5182 5183
refl 5161
law 5185
subst 5163 5156 5061 5184 5186
+ 1 5158
= 5159 5188
refl 5157
law 5190
subst 5189 5156 5061 5184 5191
subst 5160 5161 5141 5187 5192
spec 2388 5061 2394
subst 5140 5157 5141 5193 5194
subst 5140 5141 5039 5155 5195
* 1091 2777
* 1091 2855
= 5198 2386
= 2855 1
= 1 5077
= 5077 1
+ 612 0
s 5203
+ 2179 0
s 5205
= 5206 170
add0 612
law 5208
refl 5204
law 5210
subst 5207 5203 612 5209 5211
addS 612 0
law 5213
subst 5202 5204 2777 5212 5214
refl 5075
law 5216
subst 5201 5075 2777 5215 5217
subst 5200 5075 5061 5083 5218
refl 5197
law 5220
subst 5199 2777 5061 5219 5221
* 1 2855
= 2856 5223
refl 2778
law 5225
subst 5224 323 1091 1144 5226
subst 5136 5197 5137 5222 5227
subst 5136 5137 5039 5196 5228
refl 2779
law 5230
subst 5135 2778 5039 5229 5231
subst 5042 5117 5043 5134 5232
subst 5042 5043 5040 5116 5233
subst 5041 2779 5040 5234 5231
+ 5038 1091
+ 5045 1091
= 5237 1
+ 5037 1091
+ 51 5239
+ 5044 1091
+ 51 5241
= 5242 397
= 5241 1
+ 51 5061
+ 612 5245
+ 51 5138
+ 2179 5247
= 5248 1
spec 5066 5061 5073
subst 5249 5144 5039 5150 5250
+ 612 1091
+ 612 5252
+ 2179 1091
+ 2179 5254
= 5255 5064
= 5254 1
+ 51 5075
+ 51 5077
= 5259 397
refl 5258
law 5261
subst 5260 5075 5061 5083 5262
spec 5066 51 5073
subst 5257 5258 5245 5263 5264
refl 5253
law 5266
subst 5256 5252 5245 5265 5267
spec 5089 1091 5095
subst 5244 5253 5246 5268 5269
subst 5244 5246 5039 5251 5270
refl 5240
law 5272
subst 5243 5239 5039 5271 5273
spec 5104 1091 5105
subst 5238 5240 5040 5274 5275
+ 5038 323
+ 5045 323
= 5278 5102
refl 5277
law 5280
subst 5279 323 1091 1144 5281
+ 1 323
= 5035 5283
= 3760 1
s 5037
= 1 5057
+ 5037 0
s 5288
+ 5044 0
s 5290
= 5291 170
add0 5037
law 5293
refl 5289
law 5295
subst 5292 5288 5037 5294 5296
addS 5037 0
law 5298
subst 5060 5289 5286 5297 5299
refl 5055
law 5301
subst 5287 5055 5286 5300 5302
= 3760 170
= 3759 1
* 1091 612
* 1091 2179
= 5307 1
+ 5165 5165
+ 5167 5167
= 5310 1
+ 612 5165
+ 2179 5167
= 5313 5064
refl 5312
law 5315
subst 5314 5165 612 5173 5316
= 5310 5177
refl 5309
law 5319
subst 5318 5165 612 5173 5320
subst 5311 5312 5037 5317 5321
spec 2388 612 2394
subst 5308 5309 5037 5322 5323
* 1 2179
= 3759 5325
refl 3468
law 5327
subst 5326 323 1091 1144 5328
subst 5305 5306 5037 5324 5329
refl 3469
law 5331
subst 5304 3468 5037 5330 5332
subst 5285 5286 5055 5303 5333
subst 5285 5055 5038 5098 5334
refl 5032
law 5336
subst 5284 3469 5038 5335 5337
subst 5036 5277 5236 5282 5338
subst 5036 5236 5040 5276 5339
subst 5036 5040 2779 5235 5340
mp 5033 5034 5341
intro 5342
mp 5001 5031 5343
mp 2861 4996 5344
mp 2877 5345 1077
mp 2892 5346 1077
mp 2907 5347 1077
mp 2922 5348 1077
intro 5349
intro 5350
intro 5351
intro 5352
intro 5353
gen 5354
gen 5355
gen 5356
gen 5357
gen 5358
mp 3770 4685 5359
mp 3758 5360 1077
mp 3743 5361 1077
mp 3232 5362 1077
mp 2221 5363 1077
mp 762 3728 5364
mp 2267 1077 5365
intro 5366
gen 5367
mp 2223 2255 5368
intro 5369
dne 5370
mp 2205 1077 5371
intro 5372
gen 5373
mp 2160 2193 5374
intro 5375
dne 5376
mp 2142 1077 5377
intro 5378
gen 5379
mp 2098 2130 5380
intro 5381
dne 5382
mp 2081 1077 5383
intro 5384
gen 5385
mp 2037 2069 5386
intro 5387
dne 5388
intro 5389
mp 1887 1077 1077
intro 5391
intro 5392
mp 1889 1077 5393
intro 5394
dne 5395
mp 1887 5390 5396
intro 5397
mp 1885 1077 1077
intro 5399
intro 5400
mp 1889 1077 5401
intro 5402
dne 5403
mp 1885 5398 5404
intro 5405
mp 1890 5406 1077
mp 2020 1077 5407
intro 5408
gen 5409
mp 1892 2008 5410
intro 5411
dne 5412
intro 5413
intro 5414
intro 5415
intro 5416
intro 5417
intro 5418
gen 5419
gen 5420
gen 5421
gen 5422
gen 5423
intro 5424
gen 5425
mp 898 1850 5426
intro 5427
intro 5428
gen 5429
gen 5430
gen 5431
gen 5432
intro 5433
= 154 483
imp 5435 83
all 5436
imp 5437 83
* 5 688
s 5439
+ 5440 1
= 5441 350
imp 5442 83
all 5443
imp 5444 83
+ 355 5439
= 121 5446
imp 5447 83
all 5448
imp 5449 83
imp 5450 83
imp 5445 5451
imp 5452 83
imp 274 5453
imp 5438 5454
all 5455
all 5456
* 426 5
s 5458
= 368 5459
imp 5460 83
all 5461
imp 5462 83
* 1 5459
+ 5464 106
= 17 5465
imp 5466 83
all 5467
imp 5468 83
imp 5469 83
imp 5463 5470
imp 5471 83
imp 5472 83
imp 5457 5473
imp 5474 83
imp 5475 83
imp 339 5476
imp 5477 83
imp 5478 83
all 5479
imp 5480 83
imp 5481 83
all 5482
imp 5483 83
* 1 121
= 17 5485
imp 5486 83
imp 5484 5487
imp 5488 83
imp 5489 83
all 5490
imp 5491 83
= 154 688
imp 5493 83
all 5494
imp 5495 83
* 5 542
s 5497
+ 5498 1
= 5499 350
imp 5500 83
all 5501
imp 5502 83
+ 355 5497
= 121 5504
imp 5505 83
all 5506
imp 5507 83
imp 5508 83
imp 5503 5509
imp 5510 83
imp 274 5511
imp 5496 5512
all 5513
all 5514
* 567 5
s 5516
= 368 5517
imp 5518 83
all 5519
imp 5520 83
* 1 5517
+ 5522 106
= 17 5523
imp 5524 83
all 5525
imp 5526 83
imp 5527 83
imp 5521 5528
imp 5529 83
imp 5530 83
imp 5515 5531
imp 5532 83
imp 5533 83
imp 339 5534
imp 5535 83
imp 5536 83
all 5537
imp 5538 83
imp 5539 83
all 5540
imp 5541 83
= 106 2412
imp 5543 83
imp 5542 5544
imp 5545 83
imp 5546 83
all 5547
imp 5548 83
* 208 17
s 5550
= 7 5551
imp 5552 83
all 5553
imp 5554 83
* 1 5551
+ 5556 5
= 106 5557
imp 5558 83
all 5559
imp 5560 83
imp 5561 83
imp 5555 5562
imp 5563 83
imp 5564 83
all 5565
= 207 267
imp 5567 83
all 5568
imp 5569 83
imp 5570 83
imp 265 5571
imp 5572 83
imp 5573 83
all 5574
imp 5575 83
all 5576
spec 424 5 1077
spec 5577 1 5578
spec 422 106 5579
* 5 598
s 5581
+ 5582 1
= 5583 350
imp 5584 83
all 5585
imp 5586 83
+ 355 5581
= 121 5588
imp 5589 83
all 5590
imp 5591 83
imp 5592 83
imp 5587 5593
imp 5594 83
imp 274 5595
imp 546 5596
all 5597
all 5598
= 368 571
imp 5600 83
all 5601
imp 5602 83
+ 576 106
= 17 5604
imp 5605 83
all 5606
imp 5607 83
imp 5608 83
imp 5603 5609
imp 5610 83
imp 5611 83
imp 5599 5612
imp 5613 83
imp 5614 83
imp 339 5615
imp 5616 83
imp 5617 83
all 5618
imp 5619 83
imp 5620 83
all 5621
imp 5622 83
* 1 344
= 121 5624
imp 5625 83
imp 5623 5626
imp 5627 83
imp 5628 83
all 5629
imp 5630 83
spec 5629 1 1077
= 121 332
imp 5633 83
all 5634
imp 5635 83
imp 5636 83
imp 330 5637
imp 5638 83
= 344 267
imp 5640 83
all 5641
imp 5642 83
imp 5643 83
imp 265 5644
imp 5645 83
= 344 5446
imp 5647 83
all 5648
imp 5649 83
imp 5650 83
imp 5445 5651
imp 5652 83
imp 5646 5653
imp 5438 5654
all 5655
all 5656
= 154 5459
imp 5658 83
all 5659
imp 5660 83
+ 5464 17
= 121 5662
imp 5663 83
all 5664
imp 5665 83
imp 5666 83
imp 5661 5667
imp 5668 83
imp 5669 83
imp 5657 5670
imp 5671 83
imp 5672 83
imp 5639 5673
imp 5674 83
imp 5675 83
all 5676
imp 5677 83
spec 5540 17 1077
* 51 17
s 5680
= 324 5681
imp 5682 83
all 5683
imp 5684 83
* 1 5681
+ 5686 51
= 106 5687
imp 5688 83
all 5689
imp 5690 83
imp 5691 83
imp 5685 5692
imp 5693 83
* 153 121
s 5695
= 7 5696
imp 5697 83
all 5698
imp 5699 83
* 1 5696
+ 5701 5
= 207 5702
imp 5703 83
all 5704
imp 5705 83
imp 5706 83
imp 5700 5707
imp 5708 83
* 348 121
s 5710
= 486 5711
imp 5712 83
all 5713
imp 5714 83
* 1 5711
+ 5716 484
= 207 5717
imp 5718 83
all 5719
imp 5720 83
imp 5721 83
imp 5715 5722
imp 5723 83
imp 5709 5724
imp 482 5725
all 5726
all 5727
imp 5728 5565
imp 5729 83
imp 5730 83
imp 5694 5731
imp 5732 83
spec 5676 5 1077
mp 5694 1077 1077
= 154 567
imp 5736 83
all 5737
imp 5738 83
= 368 569
imp 5740 83
all 5741
imp 5742 83
* 228 207
s 5744
= 7 5745
imp 5746 83
all 5747
imp 5748 83
* 1 5745
+ 5750 5
= 344 5751
imp 5752 83
all 5753
imp 5754 83
imp 5755 83
imp 5749 5756
imp 5757 83
s 228
* 5759 207
s 5760
= 5441 5761
imp 5762 83
all 5763
imp 5764 83
* 1 5761
+ 5766 5439
= 344 5767
imp 5768 83
all 5769
imp 5770 83
imp 5771 83
imp 5765 5772
imp 5773 83
imp 5758 5774
imp 5743 5775
= 154 1858
imp 5777 83
all 5778
imp 5779 83
* 153 344
s 5781
= 7 5782
imp 5783 83
all 5784
imp 5785 83
* 1 5782
+ 5787 5
= 431 5788
imp 5789 83
all 5790
imp 5791 83
imp 5792 83
imp 5786 5793
imp 5794 83
* 348 344
s 5796
= 5499 5797
imp 5798 83
all 5799
imp 5800 83
* 1 5797
+ 5802 5497
= 431 5803
imp 5804 83
all 5805
imp 5806 83
imp 5807 83
imp 5801 5808
imp 5809 83
imp 5795 5810
imp 5780 5811
all 5812
spec 5813 5 1077
spec 5776 1 5814
+ 431 1
= 5816 567
imp 5817 83
all 5818
imp 5819 83
= 368 483
imp 5821 83
all 5822
imp 5823 83
+ 483 1
= 5825 5
imp 5826 83
all 5827
imp 5828 83
= 368 5
imp 5830 83
all 5831
imp 5832 83
imp 5829 5833
imp 5824 5834
= 206 17
imp 5836 83
all 5837
imp 5838 83
= 206 5
imp 5840 83
all 5841
imp 5842 83
imp 102 5843
imp 5839 5844
all 5845
spec 119 6 1077
spec 5846 344 5847
spec 5835 426 5848
mp 482 5849 1077
spec 96 344 1077
mp 5820 5850 5851
mp 5739 5815 5852
mp 5709 5853 1077
intro 5854
intro 5855
gen 5856
gen 5857
mp 5728 1077 5858
mp 5564 5859 1077
intro 5860
mp 5730 5735 5861
intro 5862
mp 5733 5734 5863
intro 5864
mp 5678 5679 5865
intro 5866
mp 5542 1077 5867
* 639 17
s 5869
= 347 5870
imp 5871 83
all 5872
imp 5873 83
* 1 5870
+ 5875 345
= 106 5876
imp 5877 83
all 5878
imp 5879 83
imp 5880 83
imp 5874 5881
imp 5882 83
= 206 5870
imp 5884 83
all 5885
imp 5886 83
+ 5875 121
= 106 5888
imp 5889 83
all 5890
imp 5891 83
imp 5892 83
imp 5887 5893
imp 5894 83
* 4722 106
s 5896
= 597 5897
imp 5898 83
all 5899
imp 5900 83
* 1 5897
+ 5902 207
= 121 5903
imp 5904 83
all 5905
imp 5906 83
imp 5907 83
imp 5901 5908
imp 5909 83
= 7 5897
imp 5911 83
all 5912
imp 5913 83
+ 5902 5
= 121 5915
imp 5916 83
all 5917
imp 5918 83
imp 5919 83
imp 5914 5920
imp 5921 83
imp 5922 1078
imp 5910 5923
* 4794 121
s 5925
= 154 5926
imp 5927 83
all 5928
imp 5929 83
* 1 5926
+ 5931 17
= 207 5932
imp 5933 83
all 5934
imp 5935 83
imp 5936 83
imp 5930 5937
imp 5938 83
= 7 5926
imp 5940 83
all 5941
imp 5942 83
+ 5931 5
= 207 5944
imp 5945 83
all 5946
imp 5947 83
imp 5948 83
imp 5943 5949
imp 5950 83
imp 5951 98
imp 5939 5952
all 5953
= 154 5745
imp 5955 83
all 5956
imp 5957 83
+ 5750 17
= 344 5959
imp 5960 83
all 5961
imp 5962 83
imp 5963 83
imp 5958 5964
imp 5965 83
imp 5758 98
imp 5966 5967
all 5968
all 5969
= 431 296
imp 5971 83
all 5972
imp 5973 83
imp 5974 83
imp 294 5975
imp 5976 83
= 431 308
imp 5978 83
all 5979
imp 5980 83
imp 5981 83
imp 307 5982
imp 5983 83
imp 5984 98
imp 5977 5985
all 5986
all 5987
all 5988
spec 321 17 1077
spec 5989 5 5990
spec 5970 205 5991
spec 5954 106 5992
spec 5924 2412 5993
mp 5895 5994 1077
= 597 208
imp 5996 83
all 5997
imp 5998 83
= 1316 426
imp 6000 83
all 6001
imp 6002 83
* 426 106
s 6004
= 7 6005
imp 6006 83
all 6007
imp 6008 83
* 1 6005
+ 6010 5
= 121 6011
imp 6012 83
all 6013
imp 6014 83
imp 6015 83
imp 6009 6016
imp 6017 83
= 434 5897
imp 6019 83
all 6020
imp 6021 83
+ 5902 432
= 121 6023
imp 6024 83
all 6025
imp 6026 83
imp 6027 83
imp 6022 6028
imp 6029 83
imp 6018 6030
imp 6003 6031
imp 5739 5725
all 6033
spec 6034 121 1077
spec 6032 1 6035
spec 86 205 1077
mp 5999 6036 6037
mp 5564 6038 1077
mp 5883 5995 6039
mp 5543 5868 6040
intro 6041
mp 5546 5632 6042
intro 6043
mp 5631 1077 6044
intro 6045
gen 6046
mp 5566 5580 6047
intro 6048
dne 6049
intro 6050
mp 466 1077 1077
intro 6052
intro 6053
mp 468 1077 6054
intro 6055
dne 6056
mp 466 6051 6057
intro 6058
mp 450 1077 1077
intro 6060
intro 6061
mp 468 1077 6062
intro 6063
dne 6064
mp 450 6059 6065
intro 6066
mp 469 1077 1077
intro 6068
intro 6069
mp 471 1077 6070
intro 6071
dne 6072
mp 469 6067 6073
intro 6074
mp 339 1077 1077
intro 6076
intro 6077
mp 471 1077 6078
intro 6079
dne 6080
mp 339 6075 6081
intro 6082
mp 472 6083 1077
mp 5549 1077 6084
intro 6085
gen 6086
mp 474 1077 6087
intro 6088
dne 6089
mp 5492 1077 6090
intro 6091
gen 6092
mp 477 1077 6093
intro 6094
dne 6095
intro 6096
gen 6097
gen 6098
gen 6099
mp 541 5434 6100
intro 6101
imp 283 83
all 6103
* 290 1
+ 6105 5
= 6106 17
imp 6107 83
all 6108
imp 6109 83
imp 6110 83
imp 307 6111
imp 6112 83
imp 6113 83
all 6114
imp 6115 83
* 170 5
spec 413 6117 1077
spec 6116 17 6118
imp 315 83
all 6120
imp 6121 83
spec 6120 1 1077
= 6106 207
imp 6124 83
all 6125
imp 6126 83
imp 6127 83
imp 307 6128
imp 6129 83
imp 6130 315
* 153 207
s 6132
= 7 6133
imp 6134 83
all 6135
imp 6136 83
* 6133 1
+ 6138 5
= 6139 344
imp 6140 83
all 6141
imp 6142 83
imp 6143 83
imp 6137 6144
imp 6145 83
* 1 6133
+ 6147 5
= 344 6148
imp 6149 83
all 6150
imp 6151 83
imp 6152 83
imp 6137 6153
imp 6154 83
imp 6146 6155
all 6156
= 276 431
imp 6158 83
all 6159
imp 6160 83
imp 6161 83
imp 265 6162
imp 6163 83
= 431 267
imp 6165 83
all 6166
imp 6167 83
imp 6168 83
imp 265 6169
imp 6170 83
imp 6164 6171
all 6172
all 6173
spec 418 106 1077
spec 6174 17 6175
spec 6157 5 6176
spec 6131 1 6177
mp 283 6178 1077
mp 274 6123 6179
intro 6180
mp 6122 1077 6181
intro 6182
gen 6183
mp 6104 6119 6184
intro 6185
dne 6186
gen 6187
gen 6188
gen 6189
mp 425 6102 6190
intro 6191
mp 265 1077 1077
intro 6193
intro 6194
mp 282 1077 6195
intro 6196
dne 6197
mp 265 1077 6198
mp 280 1077 1077
intro 6200
intro 6201
mp 282 1077 6202
intro 6203
dne 6204
spec 298 1 1077
= 207 1
* 290 5
+ 6208 17
= 6209 42
= 6105 295
spec 66 261 1077
spec 6211 1 6212
refl 276
law 6214
subst 6210 275 266 6213 6215
= 1 6209
subst 6217 276 121 1077 6215
subst 6207 276 267 6216 6218
mp 268 6206 6219
intro 6220
mp 300 1077 6221
intro 6222
gen 6223
mp 279 6205 6224
intro 6225
dne 6226
mp 271 6199 6227
intro 6228
intro 6229
gen 6230
gen 6231
gen 6232
gen 6233
mp 419 6192 6234
intro 6235
= 246 153
imp 6237 83
all 6238
imp 6239 83
imp 6240 83
imp 245 6241
imp 6242 83
imp 6243 83
all 6244
imp 6245 83
imp 412 6246
all 6247
= 7 153
imp 6249 83
all 6250
imp 6251 83
* 153 1
+ 6253 5
= 6254 0
imp 6255 83
all 6256
imp 6257 83
imp 6258 83
imp 6252 6259
imp 6260 83
imp 6261 83
all 6262
imp 6263 83
ind 412
+ 58 0
= 6266 0
imp 6267 83
all 6268
imp 6269 83
imp 6270 83
imp 401 6271
imp 6272 83
spec 6262 0 1077
spec 401 1 1077
mp 401 1077 6275
* 170 0
+ 6277 0
= 6278 0
spec 6268 0 1077
* 6 0
+ 6281 0
= 6282 1
mul0 170
law 6284
add0 6277
law 6286
subst 6283 6277 0 6285 6287
mp 6279 6280 6288
intro 6289
mp 6270 6276 6290
intro 6291
mp 6273 6274 6292
intro 6293
mp 6264 6265 6294
= 7 205
imp 6296 83
all 6297
imp 6298 83
+ 216 5
= 6300 228
imp 6301 83
all 6302
imp 6303 83
imp 6304 83
imp 6299 6305
imp 6306 83
imp 6307 83
all 6308
imp 6309 83
mp 406 1077 1077
intro 6311
intro 6312
mp 408 1077 6313
intro 6314
dne 6315
= 7 208
imp 6317 83
all 6318
imp 6319 83
* 208 1
+ 6321 5
= 6322 205
imp 6323 83
all 6324
imp 6325 83
imp 6326 83
imp 6320 6327
imp 6328 83
imp 6329 83
all 6330
imp 6331 83
= 6 228
imp 6333 83
+ 348 1
= 6335 205
imp 6336 83
all 6337
imp 6338 83
+ 216 153
= 6340 228
imp 6341 83
all 6342
imp 6343 83
imp 6344 83
imp 6339 6345
imp 6346 83
spec 6330 6 1077
= 154 205
imp 6349 83
all 6350
imp 6351 83
= 153 1
imp 6353 83
+ 5759 1
= 6355 5
imp 6356 83
all 6357
imp 6358 83
imp 6354 6359
imp 5833 6360
spec 192 6 1077
spec 6361 228 6362
mp 6352 6363 1077
mp 6334 6364 1077
mp 6339 1077 6365
+ 233 6
= 6367 153
spec 6342 1 1077
+ 213 153
= 6370 1
s 246
+ 213 17
s 6373
= 6374 170
refl 6372
law 6376
subst 6375 246 17 1077 6377
addS 233 5
law 6379
subst 6371 6372 153 6378 6380
mp 6368 6369 6381
intro 6382
mp 6344 6366 6383
intro 6384
mp 6347 6348 6385
intro 6386
mp 6332 1077 6387
intro 6388
= 397 205
imp 6390 83
all 6391
imp 6392 83
+ 216 0
= 6394 228
imp 6395 83
all 6396
imp 6397 83
imp 6398 83
imp 6393 6399
imp 6400 83
spec 6330 0 1077
spec 401 106 1077
mp 6393 1077 6403
* 228 170
+ 6405 0
= 6406 153
spec 6396 170 1077
* 205 6
+ 6409 0
= 6410 1
+ 233 228
+ 213 205
= 6413 1
+ 64 1
+ 64 153
= 6415 6416
= 1 205
= 1 153
refl 6
law 6420
subst 6419 6 228 1077 6421
refl 228
law 6423
subst 6418 228 6 6422 6424
+ 58 6
refl 6426
law 6427
subst 6417 6 228 6425 6428
subst 6414 6367 153 6381 6429
mulS 228 1
law 6431
add0 6405
law 6433
subst 6411 6405 6412 6432 6434
subst 6411 6412 153 6430 6435
mp 6407 6408 6436
intro 6437
mp 6398 6404 6438
intro 6439
mp 6401 6402 6440
intro 6441
mp 6332 1077 6442
intro 6443
mp 6334 6389 6444
intro 6445
dne 6446
mp 6332 1077 6447
intro 6448
gen 6449
mp 405 6316 6450
intro 6451
dne 6452
intro 6453
mp 245 1077 1077
intro 6455
intro 6456
mp 408 1077 6457
intro 6458
dne 6459
mp 245 6454 6460
mp 6310 1077 6461
intro 6462
gen 6463
mp 411 1077 6464
intro 6465
dne 6466
intro 6467
gen 6468
mp 6248 6295 6469
gen 6470
mp 414 6236 6471
intro 6472
imp 91 401
spec 160 0 1077
spec 6474 1 6475
spec 91 1 1077
mp 91 6476 6477
gen 6478
mp 402 6473 6479
intro 6480
= 5 51
= 17 51
= 206 5681
imp 6484 83
all 6485
imp 6486 83
+ 5686 121
= 106 6488
imp 6489 83
all 6490
imp 6491 83
imp 6492 83
imp 6487 6493
imp 6494 83
= 7 5681
imp 6496 83
all 6497
imp 6498 83
+ 5686 5
= 106 6500
imp 6501 83
all 6502
imp 6503 83
imp 6504 83
imp 6499 6505
imp 6506 83
imp 6507 1639
imp 6495 6508
* 51 106
s 6510
= 154 6511
imp 6512 83
all 6513
imp 6514 83
* 1 6511
+ 6516 17
= 121 6517
imp 6518 83
all 6519
imp 6520 83
imp 6521 83
imp 6515 6522
imp 6523 83
= 7 6511
imp 6525 83
all 6526
imp 6527 83
+ 6516 5
= 121 6529
imp 6530 83
all 6531
imp 6532 83
imp 6533 83
imp 6528 6534
imp 6535 83
imp 6536 98
imp 6524 6537
all 6538
= 344 296
imp 6540 83
all 6541
imp 6542 83
imp 6543 83
imp 294 6544
imp 6545 83
= 344 308
imp 6547 83
all 6548
imp 6549 83
imp 6550 83
imp 307 6551
imp 6552 83
imp 6553 98
imp 6546 6554
all 6555
all 6556
all 6557
spec 321 5 1077
spec 6558 1 6559
spec 319 0 6560
spec 6539 17 6561
spec 6509 51 6562
mp 380 6563 1077
mp 339 6564 1077
intro 6565
mp 380 1077 1077
intro 6567
intro 6568
mp 382 1077 6569
intro 6570
dne 6571
mp 380 6566 6572
intro 6573
mp 367 1077 1077
intro 6575
intro 6576
mp 382 1077 6577
intro 6578
dne 6579
mp 367 6574 6580
intro 6581
mp 383 1077 1077
intro 6583
intro 6584
mp 385 1077 6585
intro 6586
dne 6587
mp 383 6582 6588
intro 6589
mp 385 1077 6078
intro 6591
dne 6592
mp 339 6590 6593
intro 6594
mp 386 6595 1077
mp 6483 1077 6596
intro 6597
gen 6598
mp 388 1077 6599
intro 6600
dne 6601
mp 6482 1077 6602
intro 6603
gen 6604
mp 391 1077 6605
intro 6606
dne 6607
intro 6608
gen 6609
gen 6610
mp 396 6481 6611
intro 6612
+ 6105 17
= 6614 207
imp 6615 83
all 6616
imp 6617 83
imp 6618 83
imp 294 6619
imp 6620 83
* 205 207
s 6622
= 368 6623
imp 6624 83
all 6625
imp 6626 83
* 6623 1
+ 6628 106
= 6629 344
imp 6630 83
all 6631
imp 6632 83
imp 6633 83
imp 6627 6634
imp 6635 83
= 7 6623
imp 6637 83
all 6638
imp 6639 83
+ 6628 5
= 6641 344
imp 6642 83
all 6643
imp 6644 83
imp 6645 83
imp 6640 6646
imp 6647 83
imp 6648 1086
imp 6636 6649
* 208 344
s 6651
= 154 6652
imp 6653 83
all 6654
imp 6655 83
* 6652 1
+ 6657 17
= 6658 431
imp 6659 83
all 6660
imp 6661 83
imp 6662 83
imp 6656 6663
imp 6664 83
= 7 6652
imp 6666 83
all 6667
imp 6668 83
+ 6657 5
= 6670 431
imp 6671 83
all 6672
imp 6673 83
imp 6674 83
imp 6669 6675
imp 6676 83
imp 6677 98
imp 6665 6678
all 6679
= 234 483
imp 6681 83
all 6682
imp 6683 83
imp 6684 83
imp 232 6685
imp 6686 83
= 246 483
imp 6688 83
all 6689
imp 6690 83
imp 6691 83
imp 245 6692
imp 6693 83
imp 6694 98
imp 6687 6695
all 6696
all 6697
spec 258 121 1077
spec 6698 260 6699
spec 6680 5 6700
spec 6650 1 6701
* 1 6623
+ 6703 5
= 344 6704
imp 6705 83
all 6706
imp 6707 83
imp 6708 83
imp 6640 6709
imp 6710 83
imp 6711 6648
* 5782 1
+ 6713 5
= 6714 431
imp 6715 83
all 6716
imp 6717 83
imp 6718 83
imp 5786 6719
imp 6720 83
imp 5795 6721
all 6722
= 483 267
imp 6724 83
all 6725
imp 6726 83
imp 6727 83
imp 265 6728
imp 6729 83
= 276 483
imp 6731 83
all 6732
imp 6733 83
imp 6734 83
imp 265 6735
imp 6736 83
imp 6730 6737
all 6738
all 6739
spec 287 121 1077
spec 6740 106 6741
spec 6723 17 6742
spec 6712 5 6743
mp 303 6744 1077
mp 6621 6702 6745
spec 6712 1 6743
mp 315 6747 1077
mp 6130 6746 6748
intro 6749
intro 6750
gen 6751
gen 6752
gen 6753
gen 6754
gen 6755
mp 322 6613 6756
intro 6757
mp 273 1077 6195
intro 6759
dne 6760
mp 265 1077 6761
mp 271 1077 1077
intro 6763
intro 6764
mp 273 1077 6765
intro 6766
dne 6767
spec 6616 1 1077
= 6209 1
subst 1079 121 267 1077 1081
subst 6770 267 121 6771 6216
mp 277 6769 6772
intro 6773
mp 6618 1077 6774
intro 6775
gen 6776
mp 270 6768 6777
intro 6778
dne 6779
mp 280 6762 6780
intro 6781
intro 6782
gen 6783
gen 6784
gen 6785
gen 6786
mp 288 6758 6787
intro 6788
imp 218 83
all 6790
= 106 17
= 214 6373
+ 1 121
+ 1 106
= 6794 6795
= 121 106
imp 6796 6797
+ 1 207
= 6799 13
= 207 5
imp 6800 6801
all 6802
spec 46 106 1077
spec 6803 17 6804
spec 6798 213 6805
+ 5550 121
= 6807 1
+ 6321 106
+ 5550 106
= 6809 6810
= 1 5
= 8 106
imp 6813 83
all 6814
imp 6815 83
imp 6816 1086
imp 115 6817
spec 196 5 1077
spec 6818 1 6819
= 368 208
imp 6821 83
all 6822
imp 6823 83
= 206 426
imp 6825 83
all 6826
imp 6827 83
+ 503 106
= 6829 344
+ 6321 121
= 6831 344
imp 6832 181
imp 6830 6833
imp 6828 6834
= 597 567
imp 6836 83
all 6837
imp 6838 83
+ 5458 121
= 6840 431
* 426 1
+ 6842 207
= 6843 431
imp 6844 181
imp 6841 6845
imp 6839 6846
all 6847
= 1316 569
imp 6849 83
all 6850
imp 6851 83
+ 5516 207
= 6853 483
* 567 1
+ 6855 17
= 6856 483
imp 6857 181
imp 6854 6858
imp 6852 6859
all 6860
all 6861
= 206 1858
imp 6863 83
all 6864
imp 6865 83
+ 570 106
= 6867 688
* 569 1
+ 6869 17
= 6870 688
imp 6871 181
imp 6868 6872
imp 6866 6873
all 6874
all 6875
all 6876
= 214 542
= 217 542
imp 6879 181
imp 6878 6880
imp 212 6881
all 6882
all 6883
all 6884
all 6885
spec 226 207 1077
spec 6886 121 6887
spec 6877 17 6888
spec 6862 106 6889
spec 6848 1 6890
spec 6835 5 6891
mp 6824 6892 1077
mp 218 6893 1077
mp 215 6894 1077
mp 102 6820 6895
= 597 426
imp 6897 83
all 6898
imp 6899 83
= 6807 344
= 6809 344
imp 6902 6816
imp 6901 6903
imp 6900 6904
= 1316 567
imp 6906 83
all 6907
imp 6908 83
+ 5458 207
= 6910 431
+ 6842 121
= 6912 431
imp 6913 181
imp 6911 6914
imp 6909 6915
all 6916
= 568 569
imp 6918 83
all 6919
imp 6920 83
+ 5516 344
= 6922 483
imp 6923 6858
imp 6921 6924
all 6925
all 6926
spec 6877 106 6888
spec 6927 17 6928
spec 6917 5 6929
spec 6905 1 6930
mp 212 6931 1077
mp 215 6932 1077
mp 218 6933 1077
mp 181 6896 6934
refl 5
law 6936
subst 3306 5 1 6935 6937
refl 1
law 6939
subst 6812 1 5 6938 6940
refl 6373
law 6942
subst 6811 5 1 6941 6943
= 1 6829
refl 217
law 6946
subst 6945 217 207 1077 6947
subst 2440 217 6373 6944 6948
subst 6808 207 6373 6949 1077
mp 6793 6806 6950
mp 6792 1077 6951
intro 6952
gen 6953
mp 6791 1077 6954
intro 6955
dne 6956
mp 37 1077 6957
intro 6958
gen 6959
mp 237 1077 6960
intro 6961
dne 6962
intro 6963
mp 250 1077 1077
intro 6965
intro 6966
mp 252 1077 6967
intro 6968
dne 6969
mp 250 6964 6970
intro 6971
mp 252 1077 6457
intro 6973
dne 6974
mp 245 6972 6975
intro 6976
mp 253 6977 1077
intro 6978
mp 238 1077 1077
intro 6980
intro 6981
mp 240 1077 6982
intro 6983
dne 6984
mp 238 6979 6985
intro 6986
mp 232 1077 1077
intro 6988
intro 6989
mp 240 1077 6990
intro 6991
dne 6992
mp 232 6987 6993
intro 6994
mp 241 6995 1077
intro 6996
intro 6997
gen 6998
gen 6999
gen 7000
gen 7001
mp 259 6789 7002
intro 7003
s 6807
+ 7005 1
= 7006 6807
imp 7007 83
all 7008
imp 7009 83
spec 166 214 1077
+ 6829 1
= 7012 6807
imp 7013 83
all 7014
imp 7015 83
= 7006 6829
imp 7017 83
all 7018
imp 7019 83
+ 6004 207
s 7021
+ 7022 1
* 426 17
+ 7024 121
= 7023 7025
imp 7026 83
all 7027
imp 7028 83
+ 7025 1
= 7030 5
imp 7031 83
all 7032
imp 7033 83
= 7023 5
imp 7035 83
all 7036
imp 7037 83
imp 7034 7038
imp 7029 7039
* 567 121
+ 7041 344
s 7042
+ 7043 1
= 7044 17
imp 7045 83
all 7046
imp 7047 83
= 7044 5
imp 7049 83
all 7050
imp 7051 83
imp 102 7052
imp 7048 7053
all 7054
s 214
spec 119 7056 1077
spec 7055 217 7057
spec 7040 214 7058
+ 5550 208
+ 7060 1
= 7061 6829
imp 7062 83
all 7063
imp 7064 83
= 7006 7060
imp 7066 83
all 7067
imp 7068 83
+ 6004 426
= 7023 7070
imp 7071 83
all 7072
imp 7073 83
+ 7070 1
= 7075 5
imp 7076 83
all 7077
imp 7078 83
imp 7079 7038
imp 7074 7080
spec 7055 6413 7057
spec 7081 217 7082
+ 5550 205
+ 7084 1
= 7085 7060
imp 7086 83
all 7087
imp 7088 83
= 7006 7084
imp 7090 83
all 7091
imp 7092 83
+ 6004 208
= 7023 7094
imp 7095 83
all 7096
imp 7097 83
+ 7094 1
= 7099 5
imp 7100 83
all 7101
imp 7102 83
imp 7103 7038
imp 7098 7104
+ 213 228
spec 7055 7106 7057
spec 7105 6413 7107
= 7056 7106
= 7005 1
imp 7110 7038
spec 104 7056 1077
spec 7111 7106 7112
= 1 7084
addS 213 106
law 7115
refl 7106
law 7117
subst 7114 7106 7056 7116 7118
mp 7109 7113 7119
mp 7093 7108 7120
+ 5550 1
= 7122 5550
imp 7123 83
all 7124
imp 7125 83
+ 6004 1
= 7127 6004
imp 7128 83
all 7129
imp 7130 83
= 597 5
imp 7132 83
all 7133
imp 7134 83
+ 6004 5
= 7099 7136
imp 7137 83
all 7138
imp 7139 83
imp 7135 7140
imp 7131 7141
+ 7041 1
= 7143 7041
imp 7144 83
all 7145
imp 7146 83
+ 7041 17
+ 7148 1
+ 7041 5
= 7149 7150
imp 7151 83
all 7152
imp 7153 83
imp 102 7154
imp 7147 7155
all 7156
* 569 207
+ 7158 1
= 7159 106
imp 7160 83
all 7161
imp 7162 83
+ 7158 17
+ 7164 1
= 7165 129
imp 7166 83
all 7167
imp 7168 83
imp 102 7169
imp 7163 7170
all 7171
all 7172
spec 138 213 1077
spec 7173 213 7174
spec 7157 228 7175
spec 7142 205 7176
spec 86 213 1077
mp 7126 7177 7178
mp 212 7179 1077
mp 7089 7121 7180
mp 7069 7083 7181
+ 503 1
= 7183 6829
imp 7184 83
all 7185
imp 7186 83
= 7061 503
imp 7188 83
all 7189
imp 7190 83
= 7075 7024
imp 7192 83
all 7193
imp 7194 83
+ 7024 1
= 7196 5
imp 7197 83
all 7198
imp 7199 83
imp 7200 7079
imp 7195 7201
+ 7041 567
+ 7203 1
= 7204 17
imp 7205 83
all 7206
imp 7207 83
= 7204 5
imp 7209 83
all 7210
imp 7211 83
imp 102 7212
imp 7208 7213
all 7214
spec 119 6413 1077
spec 7215 216 7216
spec 7202 217 7217
* 208 153
+ 7219 1
= 7220 503
imp 7221 83
all 7222
imp 7223 83
= 7061 7219
imp 7225 83
all 7226
imp 7227 83
* 426 228
= 7075 7229
imp 7230 83
all 7231
imp 7232 83
+ 7229 1
= 7234 5
imp 7235 83
all 7236
imp 7237 83
imp 7238 7079
imp 7233 7239
spec 7215 6409 7216
spec 7240 216 7241
= 6413 6409
= 7060 1
imp 7244 7079
spec 104 6413 1077
spec 7245 6409 7246
= 1 7219
mulS 205 5
law 7249
refl 6409
law 7251
subst 7248 6409 6413 7250 7252
mp 7243 7247 7253
mp 7228 7242 7254
= 7234 5458
imp 7256 83
all 7257
imp 7258 83
imp 5833 7259
imp 6003 7260
= 568 567
imp 7262 83
all 7263
imp 7264 83
* 567 17
+ 7266 1
= 7267 5516
imp 7268 83
all 7269
imp 7270 83
imp 102 7271
imp 7265 7272
all 7273
= 2496 106
imp 7275 83
all 7276
imp 7277 83
* 569 17
+ 7279 1
= 7280 142
imp 7281 83
all 7282
imp 7283 83
imp 102 7284
imp 7278 7285
all 7286
all 7287
spec 151 205 1077
spec 7288 205 7289
spec 7274 6 7290
spec 7261 1 7291
mp 5999 7292 6037
mp 189 7293 1077
mp 7224 7255 7294
mp 7191 7218 7295
= 217 217
spec 7185 17 1077
mp 7297 7298 6947
intro 7299
mp 7187 7296 7300
mp 7065 7182 7301
mp 7020 7059 7302
= 217 214
= 6829 1
imp 7305 7034
spec 104 217 1077
spec 7306 214 7307
= 1 6807
refl 214
law 7310
subst 7309 214 207 1077 7311
subst 7305 207 214 7312 1077
mp 7304 7308 7313
mp 7016 7303 7314
mp 7010 7011 7315
intro 7316
imp 181 83
spec 203 1 1077
spec 202 5 7319
mp 7318 7320 1077
mp 189 7317 7321
intro 7322
dne 7323
intro 7324
intro 7325
intro 7326
gen 7327
gen 7328
gen 7329
gen 7330
gen 7331
gen 7332
mp 227 7004 7333
intro 7334
imp 6812 83
spec 192 1 1077
spec 191 5 7337
imp 115 83
imp 7339 6816
spec 183 5 1077
spec 7340 1 7341
mp 177 7342 1077
mp 181 7338 7343
imp 1086 115
spec 104 5 1077
spec 7345 1 7346
subst 6812 1 5 1077 6940
mp 98 7347 7348
mp 102 1077 7349
intro 7350
mp 7336 7344 7351
intro 7352
gen 7353
gen 7354
mp 204 7335 7355
intro 7356
= 154 17
imp 7358 83
all 7359
imp 7360 83
spec 166 5 1077
= 368 17
imp 7363 83
all 7364
imp 7365 83
imp 102 5833
imp 7366 7367
spec 5846 1 5847
spec 7368 5 7369
imp 1086 83
imp 7371 5833
imp 115 7372
spec 192 5 1077
spec 7373 1 7374
mp 102 7375 1077
mp 185 7376 1077
mp 189 7370 7377
mp 181 7378 1077
mp 7361 7362 7379
intro 7380
dne 7381
intro 7382
intro 7383
gen 7384
gen 7385
mp 197 7357 7386
intro 7387
spec 175 1 1077
mp 169 7389 1077
= 206 106
imp 7391 83
all 7392
imp 7393 83
spec 7392 1 1077
+ 205 5
= 7396 1
= 1 127
refl 129
law 7399
subst 7398 129 17 1077 7400
refl 17
law 7402
subst 672 17 129 7401 7403
= 7396 122
subst 3306 5 170 1077 6937
+ 51 6795
+ 106 170
+ 121 6
= 1 7409
= 7409 1
+ 106 397
+ 121 1103
= 7413 1
+ 51 107
+ 121 5
+ 51 7416
= 7417 397
= 122 6794
spec 15 106 1077
spec 7419 1 7420
refl 7415
law 7422
subst 7418 107 6795 7421 7423
+ 121 397
+ 51 122
= 7425 7426
+ 207 8
+ 5 2306
= 7428 7429
all 7430
spec 34 106 1077
spec 7431 51 7432
spec 7427 1 7433
subst 7414 7415 7407 7424 7434
= 7409 122
= 6 1
spec 15 1 1077
spec 14 51 7438
+ 5 51
= 1 7440
= 7440 1
s 3155
+ 5 0
s 7444
= 7445 170
add0 1
law 7447
refl 7443
law 7449
subst 7446 3155 1 7448 7450
addS 1 0
law 7452
subst 7442 7443 170 7451 7453
refl 3555
law 7455
subst 7441 3555 170 7454 7456
subst 7437 3555 397 7439 7457
refl 7408
law 7459
subst 7436 170 397 7458 7460
subst 7411 7412 7407 7435 7461
subst 7410 7408 7407 7462 7460
+ 51 106
+ 7464 1
+ 51 121
+ 7466 5
= 7467 1
+ 7466 1
= 7469 7426
spec 1107 106 1108
spec 7470 1 7471
subst 7468 7415 7407 7424 7472
= 7396 13
= 205 1
+ 106 51
spec 7419 51 7420
+ 121 51
= 1 7478
= 7478 1
+ 106 0
s 7481
+ 121 0
s 7483
= 7484 170
add0 106
law 7486
refl 7482
law 7488
subst 7485 7481 106 7487 7489
addS 106 0
law 7491
subst 7480 7482 228 7490 7492
refl 7476
law 7494
subst 7479 7476 228 7493 7495
subst 7475 7476 7464 7477 7496
refl 368
law 7498
subst 7474 228 7464 7497 7499
subst 7397 7465 7407 7473 7500
subst 7397 7407 7408 7463 7501
subst 7405 170 5 7406 7502
subst 7397 129 17 7404 7503
mp 7363 7395 7504
intro 7505
mp 7394 1077 7506
intro 7507
gen 7508
mp 173 7390 7509
intro 7510
dne 7511
mp 7366 1077 7512
intro 7513
= 106 107
subst 6812 1 0 1077 6940
= 1 7481
+ 17 0
add0 17
law 7519
refl 7518
law 7521
subst 7517 7518 17 7520 7522
subst 7515 0 1 7516 7523
subst 1639 25 5 1077 7524
mp 37 1077 7525
intro 7526
dne 7527
mp 7366 1077 7528
intro 7529
mp 169 7514 7530
intro 7531
dne 7532
mp 7366 1077 7533
intro 7534
gen 7535
mp 101 1077 7536
intro 7537
dne 7538
intro 7539
intro 7540
gen 7541
gen 7542
mp 193 7388 7543
intro 7544
imp 189 83
= 8 153
imp 7547 83
all 7548
imp 7549 83
imp 7546 7550
all 7551
imp 183 7552
all 7553
imp 91 83
= 8 0
imp 7556 83
all 7557
imp 7558 83
imp 7555 7559
all 7560
ind 183
mp 91 1077 6477
intro 7563
dne 7564
intro 7565
gen 7566
mp 7561 7562 7567
= 25 228
imp 7569 83
all 7570
imp 7571 83
= 8 205
imp 7573 83
all 7574
imp 7575 83
spec 160 1 1077
spec 159 17 7577
= 122 5
imp 7579 83
all 7580
imp 7581 83
imp 7582 83
= 8 121
imp 7584 83
all 7585
imp 7586 83
imp 7583 7587
spec 7588 1 1077
= 206 6
imp 7590 83
all 7591
imp 7592 83
imp 7582 7593
spec 160 17 1077
spec 7594 1 7595
mp 115 7596 1077
subst 5843 170 5 7406 7597
mp 7366 1077 7598
intro 7599
mp 7339 7589 7600
mp 6816 7578 7601
subst 7576 170 5 7406 7602
mp 7572 1077 7603
intro 7604
gen 7605
mp 173 7390 7606
intro 7607
dne 7608
mp 7550 1077 7609
intro 7610
= 8 228
imp 7612 83
all 7613
imp 7614 83
spec 91 6 1077
subst 7615 0 1 7516 7616
mp 7550 1077 7617
intro 7618
mp 169 7611 7619
intro 7620
dne 7621
intro 7622
gen 7623
intro 7624
gen 7625
mp 7554 7568 7626
mp 184 7545 7627
intro 7628
= 170 0
imp 7630 83
= 6 170
imp 7632 83
all 7633
imp 7634 83
imp 7631 7635
imp 175 7636
all 7637
= 0 0
imp 7639 83
= 0 170
imp 7641 83
all 7642
imp 7643 83
imp 7640 7644
ind 175
refl 0
law 7647
mp 7639 1077 7648
intro 7649
dne 7650
intro 7651
mp 7645 7646 7652
= 170 170
spec 7633 1 1077
refl 170
law 7656
mp 7654 7655 7657
intro 7658
intro 7659
intro 7660
gen 7661
mp 7638 7653 7662
mp 176 7629 7663
intro 7664
nz 1
law 7666
+ 5 170
= 7668 7444
+ 1 6
= 7670 3155
= 6 0
imp 7671 7672
+ 1 153
= 7674 13
= 153 5
imp 7675 7676
all 7677
spec 46 170 1077
spec 7678 0 7679
spec 7673 5 7680
+ 17 6
= 7682 1
+ 153 5
= 7684 1
= 1 7518
add0 5
law 7687
refl 7444
law 7689
subst 7686 7444 5 7688 7690
subst 7685 5 7444 7691 1077
+ 51 13
= 1 7684
+ 51 17
+ 7695 5
= 7696 1
+ 51 18
= 7698 397
= 25 42
spec 15 5 1077
spec 7700 1 7701
refl 1105
law 7703
subst 7699 8 13 7702 7704
+ 7695 1
+ 51 25
= 7706 7707
spec 1107 5 1108
spec 7708 1 7709
subst 7697 1105 7693 7705 7710
= 7684 13
spec 7700 51 7701
+ 17 51
= 1 7714
= 7714 1
s 7518
= 7717 170
refl 7445
law 7719
subst 7718 7444 5 7688 7720
addS 5 0
law 7722
subst 7716 7445 6 7721 7723
refl 7440
law 7725
subst 7715 7440 6 7724 7726
subst 6353 7440 1103 7713 7727
refl 7
law 7729
subst 7712 6 1103 7728 7730
subst 7685 1104 7693 7711 7731
subst 7694 7 7693 7732 7730
+ 5 397
+ 17 1103
= 7735 1
+ 17 397
= 7737 7707
+ 106 8
+ 5 107
= 7739 7740
all 7741
spec 34 5 1077
spec 7742 51 7743
spec 7738 1 7744
subst 7736 1105 7693 7705 7745
= 7682 25
refl 7668
law 7748
subst 7747 170 397 7458 7749
subst 7683 7734 7693 7746 7750
subst 7683 7693 7 7733 7751
subst 7683 7 7444 7692 7752
mp 7669 7681 7753
mp 7630 7667 7754
mp 83 1077 7755
intro 7756
gen 7757
mp 164 1077 7758
intro 7759
dne 7760
intro 7761
gen 7762
mp 167 7665 7763
intro 7764
= 368 153
imp 7766 83
all 7767
imp 7768 83
spec 7767 1 1077
+ 228 5
= 7771 170
= 1 129
refl 25
law 7774
subst 7773 25 5 1077 7775
subst 3306 5 25 7776 6937
= 7771 1
+ 51 42
s 25
s 129
= 1 7781
= 7781 1
+ 42 51
+ 5 106
+ 7785 51
= 7786 1
+ 1 7695
= 7734 1105
spec 34 1 1077
spec 33 51 7790
spec 7789 17 7791
+ 1 7714
+ 5 7476
= 7794 8
= 107 6795
spec 15 17 1077
spec 7796 51 7797
refl 7793
law 7799
subst 7795 7714 7695 7798 7800
+ 7785 1
= 7802 7740
spec 23 1 1077
spec 22 17 7804
spec 7803 51 7805
subst 7787 7793 7788 7801 7806
subst 7787 7788 7779 7792 7807
s 42
= 1 7786
+ 42 0
s 7811
+ 7785 0
s 7813
= 7814 170
add0 42
law 7816
refl 7812
law 7818
subst 7815 7811 42 7817 7819
addS 42 0
law 7821
subst 7787 7812 7809 7820 7822
refl 7784
law 7824
subst 7810 7784 7809 7823 7825
= 7781 170
spec 7796 1 7797
refl 7780
law 7829
subst 7827 25 42 7828 7830
subst 7783 7809 7784 7826 7831
subst 7783 7784 7779 7808 7832
subst 7782 7780 7779 7833 7830
+ 7464 5
= 7835 1
+ 51 129
= 7837 397
refl 7707
law 7839
subst 7838 25 42 7828 7840
= 7465 7415
spec 1107 17 1108
spec 7842 1 7843
subst 7836 7707 7779 7841 7844
= 7771 13
= 228 1
= 1 7476
= 7476 1
= 7482 170
refl 7717
law 7851
subst 7850 7518 17 7520 7852
addS 17 0
law 7854
subst 7849 7717 153 7853 7855
refl 7714
law 7857
subst 7848 7714 153 7856 7858
subst 7847 7714 7695 7798 7859
refl 154
law 7861
subst 7846 153 7695 7860 7862
subst 7778 7706 7779 7845 7863
subst 7778 7779 7780 7834 7864
subst 7772 25 5 7777 7865
mp 155 7770 7866
intro 7867
mp 7769 1077 7868
intro 7869
gen 7870
mp 101 1077 7871
intro 7872
dne 7873
intro 7874
gen 7875
gen 7876
mp 161 7765 7877
intro 7878
* 207 106
+ 7880 1
= 7881 140
imp 7882 83
all 7883
imp 7884 83
* 344 121
+ 7886 1
= 7887 7880
imp 7888 83
all 7889
imp 7890 83
* 5 106
* 121 1
+ 7892 7893
+ 7880 7894
= 7895 140
spec 7889 7894 1077
* 17 121
+ 7898 64
+ 7886 7899
= 7900 530
+ 207 5
+ 344 17
= 1 7903
refl 7902
law 7905
subst 7904 7902 121 1077 7906
subst 1079 121 7902 7907 1081
* 7903 5
+ 7898 7909
+ 7886 7910
* 7903 1
= 7911 7912
= 1 7416
refl 107
law 7915
subst 7914 107 17 1077 7916
subst 672 17 107 7917 7403
= 7911 1
* 106 207
+ 7892 7920
+ 2412 7921
+ 64 7922
* 7902 107
* 7903 7416
= 1 7925
= 7925 1
+ 5 207
* 7928 6795
+ 17 344
+ 5 121
* 7930 7931
= 7932 1
+ 64 7892
+ 2412 7920
+ 7934 7935
* 5 17
+ 7937 7898
* 121 344
+ 345 7939
+ 7938 7940
= 7941 1
+ 7892 7935
+ 64 7943
+ 7898 7940
+ 7937 7945
+ 7937 1
= 7946 7947
+ 345 1
+ 7898 7949
+ 7898 1
+ 345 7951
= 7950 7952
+ 7920 8
+ 7920 1
+ 5 7955
= 7954 7956
all 7957
spec 34 7892 1077
spec 7958 2412 7959
spec 7953 7920 7960
refl 7944
law 7962
subst 7948 7943 7922 7961 7963
+ 7938 1
+ 7937 7951
= 7965 7966
* 17 106
+ 7968 5
+ 7969 1
+ 7968 8
= 7970 7971
all 7972
spec 23 64 1077
spec 7973 7892 7974
spec 7967 7935 7975
subst 7942 7944 7923 7964 7976
* 5 6795
* 207 6795
+ 7978 7979
* 17 7931
* 344 7931
+ 7981 7982
= 7983 1
+ 7934 7979
+ 7938 7982
= 7986 7965
= 7982 1
+ 2326 7880
+ 2330 7886
= 7990 1
+ 2412 7880
+ 345 7886
= 7993 7949
= 2331 5624
spec 66 207 1077
spec 7995 106 7996
refl 7992
law 7998
subst 7994 7880 7920 7997 7999
+ 1 7886
= 7990 8001
spec 7995 1 7996
refl 7989
law 8004
subst 8002 2326 2412 8003 8005
subst 7991 7992 7935 8000 8006
* 431 8
* 431 5
* 431 1
+ 8009 8010
= 8008 8011
all 8012
spec 74 207 1077
spec 8013 1 8014
spec 2333 106 8015
subst 7988 7989 7935 8007 8016
refl 7985
law 8018
subst 7987 7979 7935 8017 8019
+ 1 7982
= 7983 8021
= 7981 1
+ 59 7892
+ 69 7898
+ 1 7898
= 8025 8026
* 1 17
= 70 8028
spec 66 5 1077
spec 8029 1 8030
refl 8024
law 8032
subst 8027 59 64 8031 8033
* 106 8
* 106 1
+ 142 8036
= 8035 8037
all 8038
spec 74 5 1077
spec 8039 1 8040
spec 72 106 8041
subst 8023 8024 7934 8034 8042
refl 7980
law 8044
subst 8022 7978 7934 8043 8045
subst 7984 7985 7936 8020 8046
* 7930 1
+ 70 2331
= 8048 8049
* 129 1
+ 8036 59
= 8051 8052
all 8053
spec 80 5 1077
spec 8054 207 8055
spec 8050 6795 8056
subst 7933 7980 7936 8047 8057
subst 7933 7936 7923 7977 8058
* 7928 107
* 7930 7416
= 8061 8048
refl 8060
law 8063
subst 8062 107 6795 7421 8064
* 1 7416
= 7925 8066
+ 344 1
+ 1 344
= 8068 8069
spec 15 207 1077
spec 8070 5 8071
refl 7924
law 8073
subst 8067 7902 7928 8072 8074
subst 7927 8060 7929 8065 8075
subst 7927 7929 7923 8059 8076
subst 7926 7924 7923 8077 8074
+ 2412 7892
+ 64 8079
+ 7920 8080
+ 345 7898
+ 7937 8082
+ 7939 8083
= 8084 1
+ 7920 8079
+ 64 8086
+ 7939 8082
+ 7937 8088
= 8089 7947
= 8088 1
+ 7920 7892
+ 2412 8092
+ 7939 7898
+ 345 8094
= 8095 7949
+ 7939 1
+ 1 7939
= 8097 8098
spec 15 7920 1077
spec 8099 7892 8100
refl 8093
law 8102
subst 8096 8092 7921 8101 8103
+ 7939 7949
+ 345 8097
= 8105 8106
* 207 431
+ 8108 8
+ 8108 1
+ 5 8110
= 8109 8111
all 8112
spec 34 7920 1077
spec 8113 2412 8114
spec 8107 7892 8115
subst 8091 8093 7922 8104 8116
refl 8087
law 8118
subst 8090 8086 7922 8117 8119
+ 7939 7947
+ 7937 8097
= 8121 8122
spec 8113 64 8114
spec 8123 8079 8124
subst 8085 8087 7923 8120 8125
* 7902 1
+ 7892 8127
+ 7920 8128
+ 7939 7910
= 8130 8097
= 7910 1
+ 64 2412
+ 7892 8133
+ 7937 345
+ 7898 8135
= 8136 1
+ 7892 2412
+ 64 8138
+ 7898 345
+ 7937 8140
= 8141 7947
= 7951 8026
spec 15 7892 1077
spec 8143 2412 8144
refl 8139
law 8146
subst 8142 8138 8079 8145 8147
+ 7898 7947
= 8149 7966
spec 7958 64 7959
spec 8150 2412 8151
subst 8137 8139 8080 8148 8152
= 7910 7951
= 7909 1
* 7928 1
* 7930 5
= 8157 1
+ 59 2326
+ 69 2330
= 8160 1
+ 64 2326
+ 7937 2330
= 8163 7947
refl 8162
law 8165
subst 8164 2326 2412 8003 8166
+ 1 2330
= 8160 8168
refl 8159
law 8170
subst 8169 59 64 8031 8171
subst 8161 8162 8133 8167 8172
spec 8050 1 8056
subst 8158 8159 8133 8173 8174
= 7909 64
refl 8127
law 8177
subst 8176 7902 7928 8072 8178
subst 8155 8156 8133 8175 8179
refl 8128
law 8181
subst 8154 8127 8133 8180 8182
subst 8132 8134 8080 8153 8183
refl 8129
law 8185
subst 8131 8128 8080 8184 8186
+ 1 7910
= 7911 8188
+ 7880 8128
refl 8190
law 8191
subst 8189 7880 7920 7997 8192
subst 7919 8129 8081 8187 8193
subst 7919 8081 7923 8126 8194
subst 7919 7923 7924 8078 8195
subst 7913 107 17 7918 8196
subst 7901 7902 121 7908 8197
mp 7896 7897 8198
intro 8199
mp 7891 1077 8200
intro 8201
gen 8202
mp 110 1077 8203
intro 8204
dne 8205
mp 7885 1077 8206
intro 8207
gen 8208
mp 125 1077 8209
intro 8210
dne 8211
intro 8212
intro 8213
gen 8214
gen 8215
gen 8216
gen 8217
mp 152 7879 8218
intro 8219
+ 207 106
+ 8221 1
= 8222 127
imp 8223 83
all 8224
imp 8225 83
+ 344 121
+ 8227 1
= 8228 8221
imp 8229 83
all 8230
imp 8231 83
+ 8221 8
= 8233 127
spec 8230 8 1077
+ 8227 18
= 8236 6795
+ 7903 1
= 8236 8238
= 8236 1
+ 106 207
+ 5 8241
+ 1 8242
+ 7902 107
+ 7903 7416
= 1 8245
= 8245 1
+ 7928 6795
+ 7930 7931
= 8249 1
+ 1 8241
+ 5 8251
spec 7742 1 7743
spec 32 8241 8253
+ 207 6795
+ 5 8255
+ 344 7931
+ 17 8257
= 8258 25
= 8257 1
+ 1 8221
+ 5 8227
= 8262 8
spec 8070 106 8071
refl 8261
law 8265
subst 8263 8221 8241 8264 8266
+ 344 8
+ 5 8068
= 8268 8269
+ 431 8
+ 5 5816
= 8271 8272
all 8273
spec 34 207 1077
spec 8274 1 8275
spec 8270 106 8276
subst 8260 8261 8251 8267 8277
refl 8256
law 8279
subst 8259 8255 8251 8278 8280
+ 7930 1
+ 17 8068
= 8282 8283
+ 129 1
= 8285 7739
all 8286
spec 23 5 1077
spec 8287 207 8288
spec 8284 6795 8289
subst 8250 8256 8252 8281 8290
subst 8250 8252 8243 8254 8291
+ 7928 107
+ 7930 7416
= 8294 8282
refl 8293
law 8296
subst 8295 107 6795 7421 8297
+ 1 7416
= 8245 8299
refl 8244
law 8301
subst 8300 7902 7928 8072 8302
subst 8247 8293 8248 8298 8303
subst 8247 8248 8243 8292 8304
subst 8246 8244 8243 8305 8302
+ 8241 13
+ 121 344
+ 5 17
+ 8308 8309
= 8310 1
+ 1 7928
+ 106 8312
+ 5 7930
+ 121 8314
= 8315 1
+ 106 7928
+ 1 8317
+ 121 7930
+ 5 8319
= 8320 8
+ 121 25
+ 17 122
= 8322 8323
spec 7431 5 7432
spec 8324 207 8325
refl 8318
law 8327
subst 8321 8317 8242 8326 8328
+ 121 8
+ 5 122
= 8330 8331
spec 7431 1 7432
spec 8332 7928 8333
subst 8316 8318 8243 8329 8334
+ 207 13
+ 106 8336
+ 344 8309
+ 121 8338
= 8339 122
= 8338 1
+ 1 7902
+ 5 7903
= 8343 8
refl 8342
law 8345
subst 8344 7902 7928 8072 8346
spec 8270 5 8276
subst 8341 8342 8312 8347 8348
refl 8337
law 8350
subst 8340 8336 8312 8349 8351
+ 8308 1
+ 121 8068
= 8353 8354
+ 7902 1
= 8356 7428
all 8357
spec 23 106 1077
spec 8358 207 8359
spec 8355 13 8360
subst 8311 8337 8313 8352 8361
subst 8311 8313 8243 8335 8362
+ 8241 8
+ 8308 18
= 8365 8353
refl 8364
law 8367
subst 8366 8 13 7702 8368
+ 1 18
= 8236 8370
refl 8233
law 8372
subst 8371 8221 8241 8264 8373
subst 8240 8364 8307 8369 8374
subst 8240 8307 8243 8363 8375
subst 8240 8243 8244 8306 8376
subst 8239 107 17 7918 8377
subst 8237 7902 121 7908 8378
mp 8234 8235 8379
intro 8380
mp 8232 1077 8381
intro 8382
gen 8383
mp 110 1077 8384
intro 8385
dne 8386
mp 8226 1077 8387
intro 8388
gen 8389
mp 125 1077 8390
intro 8391
dne 8392
intro 8393
intro 8394
gen 8395
gen 8396
gen 8397
gen 8398
mp 139 8220 8399
intro 8400
= 122 17
imp 8402 83
all 8403
imp 8404 83
= 2306 106
imp 8406 83
all 8407
imp 8408 83
= 8330 17
spec 8407 8 1077
+ 207 18
= 8412 1
= 8412 13
+ 207 17
= 1 8415
refl 7416
law 8417
subst 8416 7416 106 1077 8418
refl 106
law 8420
subst 753 106 7416 8419 8421
+ 1 7931
+ 7416 1
+ 8415 5
= 1 8425
= 8425 1
+ 7931 1
+ 17 207
+ 8429 5
= 8430 1
+ 5 6794
spec 32 121 8253
+ 17 7902
= 8434 25
= 2306 6799
spec 15 121 1077
spec 8436 1 8437
refl 8331
law 8439
subst 8435 122 6794 8438 8440
+ 8429 1
+ 17 2306
= 8442 8443
spec 8287 121 8288
spec 8444 1 8445
subst 8431 8331 8432 8441 8446
subst 8431 8432 8423 8433 8447
= 8425 13
spec 8436 5 8437
refl 8424
law 8451
subst 8449 7416 7931 8450 8452
subst 8427 8428 8423 8448 8453
subst 8426 8424 8423 8454 8452
+ 121 13
+ 207 8309
= 8457 1
+ 5 8415
= 8459 8
refl 8299
law 8461
subst 8460 7416 7931 8450 8462
all 8270
spec 34 121 1077
spec 8464 1 8465
spec 7430 5 8466
subst 8458 8299 8423 8463 8467
= 8412 2306
refl 8330
law 8470
subst 8469 8 13 7702 8471
subst 8413 8456 8423 8468 8472
subst 8413 8423 8424 8455 8473
subst 8414 7416 106 8422 8474
subst 8413 107 17 7918 8475
mp 8410 8411 8476
intro 8477
mp 8409 1077 8478
intro 8479
gen 8480
mp 110 1077 8481
intro 8482
dne 8483
mp 8405 1077 8484
intro 8485
gen 8486
mp 110 1077 8487
intro 8488
dne 8489
intro 8490
intro 8491
gen 8492
gen 8493
gen 8494
mp 120 8401 8495
intro 8496
= 7444 1
spec 100 0 1077
= 7518 1
subst 8500 5 1 1077 7688
mp 8498 8499 8501
intro 8502
intro 8503
gen 8504
gen 8505
mp 105 8497 8506
intro 8507
= 3555 170
spec 94 51 1077
= 1 6
subst 8511 170 397 7458 7657
subst 7442 397 170 8512 7439
mp 8509 8510 8513
intro 8514
gen 8515
mp 97 8508 8516
intro 8517
spec 89 1 1077
spec 3 1 1077
mp 3 8519 8520
intro 8521
gen 8522
mp 92 8518 8523
intro 8524
= 3155 1
spec 84 0 1077
mp 8526 8527 7448
intro 8528
gen 8529
mp 87 8525 8530
intro 8531
+ 106 17
* 8533 5
= 8534 1
* 1 18
* 5 8533
= 8537 1
+ 8028 64
+ 7892 7937
= 8540 1
+ 70 64
+ 142 7937
+ 142 1
= 8543 8544
spec 66 1 1077
spec 65 5 8546
refl 8542
law 8548
subst 8545 64 59 8547 8549
+ 1 7937
= 8540 8551
spec 65 17 8546
refl 8539
law 8554
subst 8552 8028 70 8553 8555
subst 8541 8542 77 8550 8556
* 5 107
+ 7892 59
= 8558 8559
spec 74 1 1077
spec 73 17 8561
spec 8560 5 8562
subst 8538 8539 77 8557 8563
* 8533 1
* 1 8533
= 8565 8566
spec 66 18 1077
spec 8567 1 8568
subst 8535 8536 77 8564 8569
gen 8570
gen 8571
gen 8572
mp 81 8532 8573
intro 8574
* 17 7668
* 17 170
+ 69 8577
= 8576 8578
imp 72 8579
all 8580
* 5 3155
* 5 0
+ 59 8583
= 8582 8584
ind 72
* 17 7444
= 8587 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 8591 8592
* 17 0
= 1 8594
mul0 5
law 8596
refl 8583
law 8598
subst 8595 8583 0 8597 8599
refl 8590
law 8601
subst 8593 0 8583 8600 8602
= 1 8591
add0 59
law 8605
subst 8604 8590 59 8606 8602
subst 8589 8590 8584 8603 8607
= 8587 70
refl 8582
law 8610
subst 8609 3155 1 7448 8611
subst 8588 59 8584 8608 8612
mp 8585 8586 8613
* 106 7682
= 8615 1
* 17 9
s 18
* 106 8618
= 8619 1
+ 68 17
* 106 18
+ 8622 106
= 8623 1
+ 71 17
* 106 17
+ 8626 142
+ 8627 106
= 8628 1
+ 70 17
+ 69 8630
+ 142 106
+ 8626 8632
+ 8626 1
= 8633 8634
* 106 6
= 1 8636
mulS 17 1
law 8638
refl 8577
law 8640
subst 8637 8577 8630 8639 8641
refl 8631
law 8643
subst 8635 8630 8577 8642 8644
+ 8627 1
+ 8626 8544
= 8646 8647
* 121 106
+ 8649 5
+ 8650 1
+ 8649 8
= 8651 8652
all 8653
spec 23 69 1077
spec 8654 70 8655
spec 8648 17 8656
subst 8629 8631 8578 8645 8657
= 8623 6795
refl 8621
law 8660
subst 8659 68 71 1077 8661
subst 8624 8625 8578 8658 8662
mulS 17 8
law 8664
subst 8620 8621 8578 8663 8665
= 8615 8036
addS 5 1
law 8668
refl 8576
law 8670
subst 8667 7668 9 8669 8671
subst 8616 8617 8578 8666 8672
intro 8673
gen 8674
mp 8581 8614 8675
gen 8676
gen 8677
mp 75 8575 8678
intro 8679
* 5 170
= 8681 6117
imp 65 8682
all 8683
= 1096 48
ind 65
= 8583 1
* 0 5
= 1 8688
spec 49 1 1077
refl 48
law 8691
subst 8689 48 0 8690 8692
mul0 1
law 8694
subst 8687 0 48 8693 8695
mp 8685 8686 8696
* 17 6
= 8698 1
+ 59 5
+ 69 17
= 8701 1
+ 64 5
* 6 17
= 1 8704
spec 62 1 1077
spec 61 5 8706
refl 6117
law 8708
subst 8705 6117 8703 8707 8709
= 8701 42
refl 8700
law 8712
subst 8711 59 64 1077 8713
subst 8702 8703 6117 8710 8714
mulS 5 1
law 8716
subst 8699 8700 6117 8715 8717
intro 8718
gen 8719
mp 8684 8697 8720
gen 8721
mp 67 8680 8722
intro 8723
* 6 170
+ 8681 170
= 8725 8726
imp 61 8727
all 8728
+ 1096 0
= 6277 8730
ind 61
= 6281 1
= 0 1
+ 8583 0
= 1 8735
add0 1096
law 8737
refl 8730
law 8739
subst 8736 8730 1096 8738 8740
= 1 8583
refl 1096
law 8743
subst 8742 1096 0 8695 8744
subst 8734 1096 8730 8741 8745
subst 8733 0 8730 8746 6285
mp 8731 8732 8747
* 153 6
= 8749 1
* 153 5
+ 8751 153
= 8752 1
+ 60 6
+ 69 5
+ 8755 153
= 8756 1
+ 60 5
s 8758
+ 8755 17
s 8760
= 8761 1
+ 8700 1
s 8763
+ 8701 5
s 8765
= 8766 1
+ 8700 170
+ 8701 6
= 8769 7670
= 1 8698
refl 8681
law 8772
subst 8771 8681 8700 8717 8773
refl 8768
law 8775
subst 8770 8700 8681 8774 8776
= 1 8769
addS 8700 1
law 8779
subst 8778 8768 8764 8780 8776
subst 8767 8768 8726 8777 8781
= 8761 170
+ 8755 1
+ 8592 5
= 8784 8785
+ 8626 5
+ 8787 1
+ 8634 5
= 8788 8789
all 8790
spec 29 59 1077
spec 8791 1 8792
spec 8786 5 8793
refl 8759
law 8795
subst 8783 8758 8763 8794 8796
subst 8762 8764 8726 8782 8797
addS 60 5
law 8799
subst 8757 8759 8726 8798 8800
= 8752 7674
subst 8802 58 60 1077 6428
subst 8753 8754 8726 8801 8803
mulS 6 1
law 8805
subst 8750 6426 8726 8804 8806
intro 8807
gen 8808
mp 8729 8748 8809
gen 8810
mp 63 8724 8811
intro 8812
* 51 170
= 8814 170
imp 56 8815
all 8816
* 51 0
= 8818 0
ind 56
mul0 51
law 8821
mp 8819 8820 8822
* 51 6
= 8824 1
+ 55 51
+ 325 51
= 8827 1
+ 55 0
s 8829
+ 325 0
s 8831
= 8832 1
s 55
= 326 170
refl 8834
law 8836
subst 8835 55 1 1077 8837
= 8832 170
add0 55
law 8840
refl 8830
law 8842
subst 8839 8829 55 8841 8843
subst 8833 8834 170 8838 8844
addS 55 0
law 8846
subst 8828 8830 170 8845 8847
mulS 51 1
law 8849
subst 8825 8826 170 8848 8850
intro 8851
gen 8852
mp 8817 8823 8853
mp 57 8813 8854
intro 8855
* 5 51
= 8857 1
+ 1096 1
+ 8583 5
= 8860 1
= 8860 13
refl 8859
law 8863
subst 8862 1096 0 8695 8864
subst 8861 2 1 8520 8865
mulS 1 0
law 8867
subst 8858 8859 1 8866 8868
gen 8869
mp 54 8856 8870
intro 8871
* 0 170
= 8873 0
imp 49 8874
all 8875
* 0 0
= 8877 0
ind 49
mul0 0
law 8880
mp 8878 8879 8881
* 0 6
= 8883 1
+ 48 0
+ 8688 0
= 8886 1
add0 48
law 8888
subst 8887 48 0 1077 8889
mulS 0 1
law 8891
subst 8884 8885 0 8890 8892
intro 8893
gen 8894
mp 8876 8882 8895
mp 50 8872 8896
intro 8897
= 107 25
imp 8899 6792
= 122 8
= 121 5
imp 8901 8902
all 8903
spec 40 17 1077
spec 8904 5 8905
spec 8900 1 8906
= 129 1
= 7785 1
spec 14 5 7438
subst 8909 13 8 8910 1077
subst 8908 42 8 8911 7828
mp 36 8907 8912
intro 8913
gen 8914
gen 8915
gen 8916
mp 47 8898 8917
intro 8918
+ 17 170
= 8920 7668
imp 8921 37
imp 38 8922
all 8923
= 7444 3155
imp 8925 98
ind 38
subst 8500 3155 1 7448 1077
subst 1086 7444 1 8928 7691
intro 8929
mp 8926 8927 8930
= 7780 9
inj 25 8
law 8933
+ 106 6
= 8935 1
subst 8936 7668 9 8669 1077
= 1 8935
addS 17 1
law 8939
refl 8920
law 8941
subst 8938 8920 7780 8940 8942
subst 7783 8920 9 8937 8943
mp 8932 8934 8944
mp 36 1077 8945
intro 8946
intro 8947
gen 8948
mp 8924 8931 8949
gen 8950
gen 8951
mp 41 8919 8952
intro 8953
+ 106 18
= 8955 1
+ 8533 5
= 8957 1
+ 8309 1
+ 17 106
+ 8960 1
+ 17 107
= 8961 8962
spec 8287 17 8288
spec 8963 1 8964
= 8957 13
spec 7796 5 7797
refl 19
law 8968
subst 8966 18 8309 8967 8969
subst 8958 8959 31 8965 8970
= 1 8957
+ 8533 1
+ 106 25
= 8973 8974
= 8424 8330
all 8976
spec 23 17 1077
spec 8977 5 8978
spec 8975 1 8979
subst 8972 19 20 8980 8969
subst 8956 19 31 8971 8981
gen 8982
gen 8983
gen 8984
mp 35 8954 8985
intro 8986
+ 17 13
+ 129 17
= 1 8989
spec 8977 1 8978
spec 8286 5 8991
refl 26
law 8993
subst 8990 26 8988 8992 8994
= 8955 107
refl 20
law 8997
subst 8996 8 13 7702 8998
subst 8956 8988 26 8995 8999
subst 8958 20 26 9000 8980
gen 9001
gen 9002
gen 9003
mp 30 8987 9004
intro 9005
+ 18 170
+ 17 7668
= 9007 9008
imp 21 9009
all 9010
+ 8 0
+ 5 3155
= 9012 9013
ind 21
+ 18 0
= 9016 1
= 18 25
= 1 7444
refl 3155
law 9020
subst 9019 3155 1 7448 9021
refl 8
law 9023
subst 9018 1 3155 9022 9024
add0 8
law 9026
subst 9017 8 9013 9025 9027
mp 9014 9015 9028
+ 8533 6
= 9030 1
s 19
s 8957
= 9033 1
s 20
s 8955
= 9036 1
+ 17 9
+ 106 8618
= 9039 107
= 1 7682
subst 9041 7668 9 8669 7749
refl 9038
law 9043
subst 9040 9 7668 9042 9044
= 1 9039
addS 17 8
law 9047
subst 9046 9038 9035 9048 9044
subst 9037 9038 9008 9045 9049
= 9033 170
refl 9032
law 9052
subst 9051 19 20 1077 9053
subst 9034 9035 9008 9050 9054
addS 18 1
law 9056
subst 9031 9032 9008 9055 9057
intro 9058
gen 9059
mp 9011 9029 9060
gen 9061
gen 9062
mp 24 9006 9063
intro 9064
+ 170 5
= 7668 9066
imp 14 9067
all 9068
= 3155 2
ind 14
+ 0 5
= 1 9072
refl 2
law 9074
subst 9073 2 1 8520 9075
subst 8498 1 2 9076 7448
mp 9070 9071 9077
= 8618 1
s 13
+ 6 17
= 1 9081
spec 11 1 1077
spec 10 5 9083
refl 9066
law 9085
subst 9082 9066 9080 9084 9086
= 8618 170
refl 9
law 9089
subst 9088 8 13 1077 9090
subst 9079 9080 9066 9087 9091
subst 7683 9 9066 9092 8669
intro 9093
gen 9094
mp 9069 9078 9095
gen 9096
mp 16 9065 9097
intro 9098
+ 6 170
s 7668
= 9100 9101
imp 10 9102
all 9103
+ 170 0
= 9105 7443
ind 10
+ 6 0
= 9108 1
subst 7632 1 3155 9022 7657
add0 170
law 9111
subst 9109 170 7443 9110 9112
mp 9106 9107 9113
+ 153 6
= 9115 1
s 7
s 7684
= 9118 1
s 9
s 8618
= 9121 170
refl 9120
law 9123
subst 9122 9 7668 9042 9124
= 9118 170
refl 9117
law 9127
subst 9126 7 9 1077 9128
subst 9119 9120 9101 9125 9129
addS 6 1
law 9131
subst 9116 9117 9101 9130 9132
intro 9133
gen 9134
mp 9104 9114 9135
gen 9136
mp 12 9099 9137
intro 9138
+ 0 170
= 9140 170
imp 3 9141
all 9142
+ 0 0
= 9144 0
ind 3
add0 0
law 9147
mp 9145 9146 9148
+ 0 6
= 9150 1
s 2
s 9072
= 9153 170
refl 9152
law 9155
subst 9154 2 1 1077 9156
addS 0 1
law 9158
subst 9151 9152 170 9157 9159
intro 9160
gen 9161
mp 9143 9149 9162
mp 4 9139 9163"
run_cmd LLAlphaMeta.Checked.install ``target ``certificate `LLAlphaReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ LLAlphaKernel.Derives .pa [] target :=
  (LLAlphaKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : LLAlphaKernel.Env) : LLAlphaKernel.Holds ρ target :=
  LLAlphaKernel.accept_sound verified ρ
theorem paConsistent : ¬ LLAlphaKernel.Derives .pa [] .bot := LLAlphaKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n14)) → False)) → False) → False)) → False) → (((n13 = ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) → ((n14 = n11) → False)) → False))))))))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n3))) + n9)) → False)) → False) → False)) → False) → (((n6 = n5) → ((((n7 = 0) → ((((n8 = 0) → ((n9 = n5) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))) :=
  LLAlphaKernel.export_negative verified LLAlphaKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n5)))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n14)))) → ((n13 = ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) ∧ (n14 = n11)))))))))))) → (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n1))) + n6)))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n3))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n3))) + n9)))) → ((n6 = n5) ∧ ((n7 = 0) ∧ ((n8 = 0) ∧ (n9 = n5)))))))))))))))))))))) :=
  LLAlphaKernel.export_correct verified LLAlphaKernel.emptyEnv em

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
end LLAlphaReplay
