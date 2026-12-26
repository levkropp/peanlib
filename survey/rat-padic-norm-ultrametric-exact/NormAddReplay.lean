-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact NormAddReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace NormAddKernel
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

end NormAddKernel



namespace NormAddKernel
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

end NormAddKernel



namespace NormAddKernel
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

end NormAddKernel



namespace NormAddKernel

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

end NormAddKernel



namespace NormAddKernel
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

end NormAddKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace NormAddKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``NormAddKernel.Term.var
  | "z" => some ``NormAddKernel.Term.zero
  | "s" => some ``NormAddKernel.Term.succ
  | "+" => some ``NormAddKernel.Term.add
  | "*" => some ``NormAddKernel.Term.mul
  | "bot" => some ``NormAddKernel.Form.bot
  | "=" => some ``NormAddKernel.Form.eq
  | "in" => some ``NormAddKernel.Form.mem
  | "imp" => some ``NormAddKernel.Form.imp
  | "all" => some ``NormAddKernel.Form.allN
  | "allS" => some ``NormAddKernel.Form.allS
  | "refl" => some ``NormAddKernel.Law.refl
  | "inj" => some ``NormAddKernel.Law.injective
  | "nz" => some ``NormAddKernel.Law.nonzero
  | "add0" => some ``NormAddKernel.Law.addZero
  | "addS" => some ``NormAddKernel.Law.addSucc
  | "mul0" => some ``NormAddKernel.Law.mulZero
  | "mulS" => some ``NormAddKernel.Law.mulSucc
  | "?" => some ``NormAddKernel.Proof.hole
  | "hyp" => some ``NormAddKernel.Proof.hyp
  | "law" => some ``NormAddKernel.Proof.law
  | "intro" => some ``NormAddKernel.Proof.intro
  | "mp" => some ``NormAddKernel.Proof.app
  | "dne" => some ``NormAddKernel.Proof.dne
  | "gen" => some ``NormAddKernel.Proof.genN
  | "genS" => some ``NormAddKernel.Proof.genS
  | "spec" => some ``NormAddKernel.Proof.specN
  | "specS" => some ``NormAddKernel.Proof.specS
  | "subst" => some ``NormAddKernel.Proof.subst
  | "ind" => some ``NormAddKernel.Proof.ind
  | "comp" => some ``NormAddKernel.Proof.comp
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

end NormAddKernel.Export



namespace NormAddMeta.Direct
open NormAddKernel Lean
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
  | term (t : NormAddKernel.Term)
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

def termM : NormAddKernel.Term → M Expr
  | .var n => do aM ``NormAddKernel.Term.var #[← natM n]
  | .zero => cM ``NormAddKernel.Term.zero
  | .succ x => do aM ``NormAddKernel.Term.succ #[← termM x]
  | .add x y => do aM ``NormAddKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``NormAddKernel.Term.mul #[← termM x,← termM y]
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

end NormAddMeta.Direct

open NormAddKernel Lean
namespace NormAddMeta.Checked
open NormAddMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (NormAddKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : NormAddKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : NormAddKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end NormAddMeta.Checked

namespace NormAddMeta.Checked
open NormAddKernel Lean Direct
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
end NormAddMeta.Checked



namespace NormAddReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : NormAddKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n3
= 27 0
imp 28 7
v n2
= 30 0
imp 31 7
= 11 0
imp 33 7
v n7
+ 35 3
= 36 1
imp 37 7
all 38
imp 39 7
imp 40 33
= 5 0
imp 42 33
* 1 11
s 44
= 4 45
imp 46 7
all 47
imp 48 7
* 3 45
+ 50 1
= 30 51
imp 52 7
all 53
imp 54 7
imp 55 7
imp 49 56
imp 57 7
s 30
+ 59 3
= 60 35
imp 61 7
all 62
imp 63 7
s 11
+ 65 3
* 59 27
s 67
= 66 68
imp 69 7
all 70
imp 71 7
v n4
* 3 68
+ 74 11
= 73 75
imp 76 7
all 77
imp 78 7
imp 79 7
imp 72 80
imp 81 7
v n12
* 11 83
s 84
+ 85 3
s 59
* 87 27
s 88
= 86 89
imp 90 7
all 91
imp 92 7
* 3 89
+ 94 84
= 73 95
imp 96 7
all 97
imp 98 7
imp 99 7
imp 93 100
imp 101 7
imp 82 102
imp 64 103
all 104
all 105
s 27
+ 107 3
s 5
* 109 11
s 110
= 108 111
imp 112 7
all 113
imp 114 7
* 3 111
+ 116 27
= 30 117
imp 118 7
all 119
imp 120 7
imp 121 7
imp 115 122
imp 123 7
imp 124 7
imp 106 125
imp 126 7
imp 127 7
imp 58 128
imp 129 7
imp 130 7
all 131
imp 132 7
imp 133 7
all 134
imp 135 7
* 3 11
= 137 13
imp 138 7
imp 136 139
imp 140 7
imp 141 7
all 142
imp 143 7
= 4 35
imp 145 7
all 146
imp 147 7
imp 42 7
* 35 3
= 150 11
imp 151 7
all 152
imp 153 7
imp 154 7
imp 149 155
imp 148 156
imp 157 7
imp 144 158
imp 159 7
imp 160 7
imp 43 161
imp 162 7
imp 163 7
imp 41 164
imp 165 7
imp 166 7
all 167
imp 168 7
+ 30 3
= 170 11
imp 171 7
all 172
imp 173 7
imp 169 174
all 175
= 73 0
imp 177 33
= 137 5
imp 179 7
imp 136 180
imp 181 7
imp 182 7
all 183
imp 184 7
imp 177 7
imp 186 155
imp 148 187
imp 188 7
imp 185 189
imp 190 7
imp 191 7
imp 178 192
imp 193 7
imp 194 7
imp 41 195
imp 196 7
imp 197 7
all 198
imp 199 7
imp 200 174
all 201
+ 27 30
= 203 11
imp 28 33
= 137 73
imp 206 7
imp 136 207
imp 208 7
imp 209 7
all 210
imp 211 7
imp 29 155
imp 148 213
imp 214 7
imp 212 215
imp 216 7
imp 217 7
imp 205 218
imp 219 7
imp 220 7
imp 41 221
imp 222 7
imp 223 7
all 224
imp 225 7
imp 226 174
all 227
imp 204 228
+ 27 11
= 230 30
imp 231 228
+ 30 11
= 233 27
imp 234 228
imp 235 7
imp 232 236
imp 237 7
imp 238 7
imp 229 239
imp 240 7
imp 202 241
imp 176 242
imp 34 243
imp 32 244
imp 29 245
imp 26 246
all 247
all 248
all 249
all 250
all 251"
noncomputable def certificate : NormAddKernel.Proof :=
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
= 70 5
imp 914 89
all 915
imp 916 89
= 331 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 335 922
all 923
all 924
all 925
* 5 589
s 927
+ 928 1
= 929 278
imp 930 89
all 931
imp 932 89
+ 283 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 271 941
imp 256 942
all 943
all 944
= 742 239
imp 946 89
all 947
imp 948 89
+ 244 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 252 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 742 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 252 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 596
imp 998 89
all 999
imp 1000 89
* 5 767
s 1002
+ 1003 1
= 1004 278
imp 1005 89
all 1006
imp 1007 89
+ 283 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 271 1016
imp 1001 1017
all 1018
all 1019
* 640 5
s 1021
= 742 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 252 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 639 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 252 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 278
imp 1093 89
all 1094
imp 1095 89
+ 283 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 271 1104
imp 760 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 252 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 767 589
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 272 117
s 1128
+ 1129 1
+ 589 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 252 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 767
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 639 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 252 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 252 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 426 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 917
imp 1224 1230
all 1231
all 1232
all 1233
= 237 272
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 278
imp 1243 89
all 1244
imp 1245 89
+ 283 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 271 1254
imp 1001 1255
all 1256
all 1257
imp 1258 1036
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 272 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 596
* 1286 5
s 1287
= 742 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 252 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 574
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 272 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 742 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 237 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
= 639 117
imp 1446 89
all 1447
imp 1448 89
s 151
+ 1450 1
= 1451 153
imp 1452 89
all 1453
imp 1454 89
imp 113 1455
imp 318 1456
imp 1449 1457
all 1458
all 1459
all 1460
all 1461
imp 1434 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
= 237 117
imp 1471 89
all 1472
imp 1473 89
imp 1047 361
all 1475
imp 1338 1405
imp 1269 1408
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1224 1278
imp 1238 1483
imp 1484 89
imp 1482 1485
imp 1486 89
imp 1487 89
imp 1407 1488
imp 1489 89
imp 1490 89
imp 1477 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 126
all 1497
imp 1476 1498
imp 1498 1476
imp 1500 89
imp 1499 1501
imp 1502 89
imp 197 1503
imp 1474 1504
all 1505
all 1506
all 1507
imp 970 89
= 1 117
imp 1509 1510
imp 574 1511
all 1512
imp 1513 89
imp 1474 1514
imp 1515 89
imp 1405 89
imp 760 1017
all 1518
all 1519
imp 1520 854
imp 1521 89
imp 1522 89
imp 252 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 493
all 1532
imp 1340 1405
= 64 132
imp 1535 89
imp 1269 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1377 1278
imp 1238 1542
imp 1543 89
imp 1541 1544
imp 1545 89
imp 1546 89
imp 1534 1547
imp 1548 89
imp 1549 89
imp 1477 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 113
all 1556
imp 1533 1557
imp 1557 1533
imp 1559 89
imp 1558 1560
imp 1561 89
imp 1517 1562
imp 1516 1563
all 1564
all 1565
all 1566
= 331 18
imp 1568 89
all 1569
imp 1570 89
imp 921 1571
imp 335 1572
all 1573
all 1574
all 1575
imp 221 89
all 1577
imp 1578 89
imp 1579 196
all 1580
imp 1571 921
imp 335 1582
all 1583
all 1584
all 1585
= 140 17
+ 596 1
= 1588 51
imp 1589 89
all 1590
imp 1591 89
imp 1592 1405
v n12
* 5 1594
s 1595
+ 1596 1
= 1597 278
imp 1598 89
all 1599
imp 1600 89
+ 283 1595
= 132 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1601 1607
imp 1608 89
imp 271 1609
imp 1001 1610
all 1611
all 1612
imp 1613 1036
imp 1614 89
imp 1615 89
imp 252 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 1536
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
= 237 596
imp 1630 89
all 1631
imp 1632 89
* 596 1
= 1634 5
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1377 1639
imp 1633 1640
imp 1641 89
imp 1629 1642
imp 1643 89
imp 1644 89
imp 1534 1645
imp 1646 89
imp 1647 89
imp 1593 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 113
all 1654
imp 1587 1655
= 18 117
imp 1657 1655
imp 1658 89
imp 1656 1659
imp 1660 89
+ 117 17
= 1662 5
imp 1663 1655
hyp
imp 760 1255
all 1666
all 1667
imp 1668 854
imp 1669 89
imp 1670 89
imp 252 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 493
all 1680
imp 1681 1655
imp 1655 1681
imp 1683 89
imp 1682 1684
= 59 589
imp 1686 89
all 1687
imp 1688 89
= 1 272
imp 1509 1690
imp 1689 1691
all 1692
imp 1693 89
imp 1238 1694
imp 1695 89
= 237 589
imp 1697 89
all 1698
imp 1699 89
= 59 596
imp 1701 89
all 1702
imp 1703 89
= 1 589
imp 1509 1705
imp 1704 1706
all 1707
imp 1708 89
imp 1700 1709
imp 1710 89
v n11
* 5 1712
s 1713
+ 1714 1
= 1715 278
imp 1716 89
all 1717
imp 1718 89
+ 283 1713
= 132 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 271 1727
imp 760 1728
all 1729
all 1730
imp 1731 854
imp 1732 89
imp 1733 89
imp 252 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 574
all 1743
+ 767 1
= 1745 51
imp 1746 89
all 1747
imp 1748 89
imp 1749 1405
= 132 0
imp 1751 1405
v n13
* 5 1753
s 1754
+ 1755 1
= 1756 278
imp 1757 89
all 1758
imp 1759 89
+ 283 1754
= 132 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1760 1766
imp 1767 89
imp 271 1768
imp 1001 1769
all 1770
all 1771
imp 1772 1036
imp 1773 89
imp 1774 89
imp 252 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
= 64 272
imp 1784 89
imp 1783 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
= 237 767
imp 1791 89
all 1792
imp 1793 89
imp 1751 89
* 767 1
= 1796 5
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1794 1802
imp 1803 89
imp 1790 1804
imp 1805 89
imp 1806 89
imp 1752 1807
imp 1808 89
imp 1809 89
imp 1750 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 113
all 1816
imp 1744 1817
imp 1817 1744
imp 1819 89
imp 1818 1820
imp 1821 89
imp 1224 1822
imp 1711 1823
= 59 767
imp 1825 89
all 1826
imp 1827 89
= 1 596
imp 1509 1829
imp 1828 1830
all 1831
imp 1832 89
imp 1633 1833
imp 1834 89
imp 760 1610
all 1836
all 1837
imp 1838 854
imp 1839 89
imp 1840 89
imp 252 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 493
all 1850
+ 800 1
= 1852 51
imp 1853 89
all 1854
imp 1855 89
imp 1856 1405
v n14
* 5 1858
s 1859
+ 1860 1
= 1861 278
imp 1862 89
all 1863
imp 1864 89
+ 283 1859
= 132 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
imp 271 1873
imp 1001 1874
all 1875
all 1876
imp 1877 1036
imp 1878 89
imp 1879 89
imp 252 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 1536
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
= 237 800
imp 1894 89
all 1895
imp 1896 89
* 800 1
= 1898 5
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1377 1903
imp 1897 1904
imp 1905 89
imp 1893 1906
imp 1907 89
imp 1908 89
imp 1534 1909
imp 1910 89
imp 1911 89
imp 1857 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 113
all 1918
imp 1851 1919
imp 1919 1851
imp 1921 89
imp 1920 1922
imp 1923 89
imp 1517 1924
imp 1835 1925
all 1926
spec 1566 132 1665
spec 1927 5 1928
spec 1824 1 1929
mp 1696 1930 1665
mp 1517 1931 1665
mp 1682 1665 1665
intro 1933
intro 1934
mp 1685 1932 1935
intro 1936
dne 1937
+ 132 117
= 70 589
imp 1940 89
all 1941
imp 1942 89
+ 589 5
= 70 1944
imp 1945 89
all 1946
imp 1947 89
imp 917 1948
imp 1943 1949
spec 1575 1 1665
spec 1574 132 1951
spec 1950 117 1952
imp 1001 1728
all 1954
all 1955
imp 1956 1036
imp 1957 89
imp 1958 89
imp 252 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 1689
= 589 0
imp 1969 1405
= 64 596
imp 1971 89
imp 1783 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1969 89
imp 1978 1801
imp 1794 1979
imp 1980 89
imp 1977 1981
imp 1982 89
imp 1983 89
imp 1970 1984
imp 1985 89
imp 1986 89
imp 1750 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 126
all 1993
all 1968
imp 1995 1994
imp 1994 1995
imp 1997 89
imp 1996 1998
= 272 0
imp 2000 89
imp 1849 1704
all 2002
= 596 0
imp 2004 1405
= 64 767
imp 2006 89
imp 1888 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2004 89
imp 2013 1903
imp 1897 2014
imp 2015 89
imp 2012 2016
imp 2017 89
imp 2018 89
imp 2005 2019
imp 2020 89
imp 2021 89
imp 1857 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 113
all 2028
imp 2003 2029
imp 2029 2003
imp 2031 89
imp 2030 2032
imp 2033 89
imp 2001 2034
imp 1835 2035
= 59 800
imp 2037 89
all 2038
imp 2039 89
= 1 767
imp 1509 2041
imp 2040 2042
all 2043
imp 2044 89
imp 1794 2045
imp 2046 89
imp 760 1769
all 2048
all 2049
imp 2050 854
imp 2051 89
imp 2052 89
imp 252 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 493
all 2062
+ 1239 1
= 2064 51
imp 2065 89
all 2066
imp 2067 89
imp 2068 1405
v n15
* 5 2070
s 2071
+ 2072 1
= 2073 278
imp 2074 89
all 2075
imp 2076 89
+ 283 2071
= 132 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2077 2083
imp 2084 89
imp 271 2085
imp 1001 2086
all 2087
all 2088
imp 2089 1036
imp 2090 89
imp 2091 89
imp 252 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 1536
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
= 237 1239
imp 2106 89
all 2107
imp 2108 89
* 1239 1
= 2110 5
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 1377 2115
imp 2109 2116
imp 2117 89
imp 2105 2118
imp 2119 89
imp 2120 89
imp 1534 2121
imp 2122 89
imp 2123 89
imp 2069 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 113
all 2130
imp 2063 2131
imp 2131 2063
imp 2133 89
imp 2132 2134
imp 2135 89
imp 1517 2136
imp 2047 2137
all 2138
spec 1566 272 1665
spec 2139 132 2140
spec 2036 5 2141
mp 1711 2142 1665
mp 1795 2143 1665
mp 1997 1665 1665
intro 2145
intro 2146
mp 1999 2144 2147
intro 2148
dne 2149
mp 1994 2150 1665
spec 1968 1 2151
mp 1679 2152 1665
mp 445 1953 2153
imp 1967 445
imp 2000 1405
= 64 589
imp 2157 89
imp 1783 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2001 1801
imp 1794 2164
imp 2165 89
imp 2163 2166
imp 2167 89
imp 2168 89
imp 2156 2169
imp 2170 89
imp 2171 89
imp 1750 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 126
all 2178
all 2155
imp 2180 2179
imp 2179 2180
imp 2182 89
imp 2181 2183
imp 1849 1689
all 2185
imp 1888 1972
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 1978 1903
imp 1897 2192
imp 2193 89
imp 2191 2194
imp 2195 89
imp 2196 89
imp 1970 2197
imp 2198 89
imp 2199 89
imp 1857 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 113
all 2206
imp 2186 2207
imp 2207 2186
imp 2209 89
imp 2208 2210
imp 2211 89
imp 1795 2212
imp 1835 2213
spec 2139 117 2140
spec 2214 5 2215
mp 1711 2216 1665
mp 1377 2217 1665
mp 2182 1665 1665
intro 2219
intro 2220
mp 2184 2218 2221
intro 2222
dne 2223
mp 2179 2224 1665
spec 2155 1 2225
mp 1679 2226 1665
mp 574 2154 2227
subst 917 1939 17 1665 2228
intro 2229
gen 2230
mp 1681 1938 2231
intro 2232
mp 1664 1665 2233
+ 272 117
= 59 2235
imp 2236 89
all 2237
imp 2238 89
imp 1948 917
imp 1943 2240
spec 1585 1 1665
spec 1584 132 2242
spec 2241 17 2243
mp 445 2244 2153
= 1 2235
refl 138
law 2247
subst 2246 138 117 1665 2248
subst 917 117 138 2249 2227
mp 2239 2245 2250
intro 2251
gen 2252
mp 1681 1938 2253
intro 2254
mp 1656 1665 2255
= 59 1939
imp 2257 89
all 2258
imp 2259 89
= 70 272
imp 2261 89
all 2262
imp 2263 89
= 70 552
imp 2265 89
all 2266
imp 2267 89
imp 2268 917
imp 2264 2269
spec 1584 117 2242
spec 2270 17 2271
mp 574 2272 2227
= 1 1939
refl 1662
law 2275
subst 2274 1662 132 1665 2276
subst 917 132 1662 2277 2153
mp 2260 2273 2278
intro 2279
gen 2280
mp 1681 1938 2281
intro 2282
mp 1658 2256 2283
intro 2284
mp 1661 2234 2285
intro 2286
intro 2287
intro 2288
intro 2289
intro 2290
intro 2291
intro 2292
gen 2293
gen 2294
gen 2295
gen 2296
gen 2297
intro 2298
= 1418 17
imp 2300 89
all 2301
imp 2302 89
= 1418 1662
imp 2304 89
all 2305
= 1273 117
imp 2307 89
all 2308
imp 2309 89
+ 1939 1
= 2311 132
imp 2312 89
all 2313
imp 2314 89
* 589 1
= 2316 5
imp 2317 89
all 2318
imp 2319 89
refl 17
law 2321
subst 1510 17 0 1665 2322
spec 92 132 1665
subst 2320 0 17 2323 2324
intro 2325
= 118 0
imp 2327 89
all 2328
imp 2329 89
spec 1580 17 1665
+ 117 132
+ 2332 1
+ 0 132
= 2333 2334
imp 2335 89
all 2336
imp 2337 89
+ 132 5
+ 2339 1
+ 0 5
= 2340 2341
imp 2342 89
all 2343
imp 2344 89
= 133 0
imp 2346 89
all 2347
imp 2348 89
imp 2345 2349
+ 552 1
= 2351 18
imp 2352 89
all 2353
imp 2354 89
= 1334 17
imp 2356 89
all 2357
imp 2358 89
imp 2355 2359
all 2360
spec 171 17 1665
spec 2361 0 2362
spec 2350 117 2363
= 2311 2334
imp 2365 89
all 2366
imp 2367 89
= 2333 1939
imp 2369 89
all 2370
imp 2371 89
+ 132 272
+ 2373 1
+ 272 132
= 2374 2375
imp 2376 89
all 2377
imp 2378 89
+ 2375 1
= 2380 5
imp 2381 89
all 2382
imp 2383 89
= 2374 5
imp 2385 89
all 2386
imp 2387 89
imp 2384 2388
imp 2379 2389
+ 0 117
+ 272 589
+ 2392 1
= 2393 17
imp 2394 89
all 2395
imp 2396 89
= 2393 5
imp 2398 89
all 2399
imp 2400 89
imp 113 2401
imp 2397 2402
all 2403
+ 17 117
spec 130 2405 1665
spec 2404 1662 2406
spec 2390 2391 2407
= 2405 1662
= 2332 1
imp 2410 2388
spec 115 2405 1665
spec 2411 1662 2412
+ 1 132
= 133 2414
spec 15 117 1665
spec 2415 17 2416
subst 2274 1662 2405 2417 2276
mp 2409 2413 2418
mp 2372 2408 2419
= 133 2334
imp 2421 89
all 2422
imp 2423 89
= 2380 272
imp 2425 89
all 2426
imp 2427 89
= 1334 5
imp 2429 89
all 2430
imp 2431 89
imp 2432 2384
imp 2428 2433
+ 589 272
+ 2435 1
= 2436 17
imp 2437 89
all 2438
imp 2439 89
= 2436 5
imp 2441 89
all 2442
imp 2443 89
imp 113 2444
imp 2440 2445
all 2446
spec 130 1662 1665
spec 2447 117 2448
spec 2434 2391 2449
mp 2315 2450 1665
= 117 2391
= 132 1
imp 2453 2432
spec 115 117 1665
spec 2454 2391 2455
= 1 2334
spec 3 117 1665
refl 2391
law 2459
subst 2457 2391 117 2458 2460
mp 2452 2456 2461
mp 2424 2451 2462
mp 2368 2420 2463
mp 2338 2364 2464
mp 2330 2331 2465
mp 1223 2326 2466
intro 2467
* 272 5
+ 2469 1
= 2470 132
imp 2471 89
all 2472
imp 2473 89
= 2311 2469
imp 2475 89
all 2476
imp 2477 89
* 589 17
= 2380 2479
imp 2480 89
all 2481
imp 2482 89
+ 2479 1
= 2484 5
imp 2485 89
all 2486
imp 2487 89
imp 2488 2384
imp 2483 2489
spec 2447 1418 2448
spec 2490 117 2491
= 1662 1418
= 1939 1
imp 2494 2384
spec 115 1662 1665
spec 2495 1418 2496
= 1 2469
refl 1418
law 2499
subst 2498 1418 1662 1665 2500
mp 2493 2497 2501
mp 2478 2492 2502
* 272 17
+ 2504 1
= 2505 132
imp 2506 89
all 2507
imp 2508 89
= 2470 2504
imp 2510 89
all 2511
imp 2512 89
* 589 117
= 2484 2514
imp 2515 89
all 2516
imp 2517 89
+ 2514 1
= 2519 5
imp 2520 89
all 2521
imp 2522 89
imp 2523 2488
imp 2518 2524
* 596 117
+ 2526 1
= 2527 17
imp 2528 89
all 2529
imp 2530 89
= 2527 5
imp 2532 89
all 2533
imp 2534 89
imp 113 2535
imp 2531 2536
all 2537
* 132 5
spec 130 1418 1665
spec 2538 2539 2540
spec 2525 117 2541
= 1334 272
imp 2543 89
all 2544
imp 2545 89
+ 589 1
= 2547 589
imp 2548 89
all 2549
imp 2550 89
* 589 5
= 2484 2552
imp 2553 89
all 2554
imp 2555 89
imp 113 2556
imp 2551 2557
= 1588 596
imp 2559 89
all 2560
imp 2561 89
* 596 17
+ 2563 1
* 596 5
= 2564 2565
imp 2566 89
all 2567
imp 2568 89
imp 113 2569
imp 2562 2570
all 2571
= 1745 117
imp 2573 89
all 2574
imp 2575 89
* 767 17
+ 2577 1
= 2578 153
imp 2579 89
all 2580
imp 2581 89
imp 113 2582
imp 2576 2583
all 2584
all 2585
spec 162 132 1665
spec 2586 132 2587
spec 2572 1 2588
spec 2558 5 2589
spec 97 132 1665
mp 2546 2590 2591
imp 365 357
spec 211 5 1665
spec 2593 1 2594
mp 205 2595 1665
mp 209 2592 2596
mp 2513 2542 2597
= 2539 117
= 2504 1
imp 2600 2523
spec 115 2539 1665
spec 2601 117 2602
mp 2599 2603 1665
mp 2509 2598 2604
mp 2474 2503 2605
mp 2315 2468 2606
mp 2310 1665 2607
intro 2608
= 2316 132
imp 2610 89
all 2611
imp 2612 89
spec 2611 1 1665
+ 132 1273
= 2615 1939
+ 1 2552
= 2617 2414
= 2552 132
imp 2618 2619
+ 1 2563
= 2621 13
= 2563 5
imp 2622 2623
all 2624
spec 46 1273 1665
spec 2625 117 2626
spec 2620 132 2627
+ 272 2552
= 2629 1
+ 2504 1273
+ 2514 2552
= 2632 1
* 272 25
* 589 140
= 2635 1
= 2635 2316
refl 2634
law 2638
subst 2637 25 5 1665 2639
subst 2636 2469 1939 1665 2640
= 1 2635
* 589 118
+ 2514 2316
= 2643 2644
* 596 8
+ 2565 1634
= 2646 2647
all 2648
spec 74 272 1665
spec 2649 17 2650
spec 2645 1 2651
subst 2642 2634 2631 2652 2639
subst 2633 2634 1939 2641 2653
= 2629 2617
= 1 2514
refl 2504
law 2657
subst 2656 2504 132 1665 2658
refl 2615
law 2660
subst 2655 132 2504 2659 2661
subst 2630 2631 1939 2654 2662
mp 2616 2628 2663
mp 2307 2614 2664
intro 2665
mp 2613 1665 2666
intro 2667
gen 2668
mp 112 1665 2669
intro 2670
dne 2671
mp 2310 1665 2672
intro 2673
mp 205 2609 2674
intro 2675
dne 2676
mp 2310 1665 2677
intro 2678
gen 2679
mp 2306 1665 2680
intro 2681
dne 2682
mp 2303 1665 2683
intro 2684
gen 2685
mp 334 1665 2686
intro 2687
dne 2688
intro 2689
intro 2690
gen 2691
gen 2692
gen 2693
mp 1586 2299 2694
intro 2695
spec 219 1 1665
spec 218 0 2697
mp 1579 2698 1665
spec 102 1 1665
mp 102 2699 2700
intro 2701
gen 2702
mp 1581 2696 2703
intro 2704
imp 2306 89
= 1273 1939
imp 2707 89
all 2708
imp 2709 89
* 132 8
= 2711 1662
spec 2708 8 1665
* 272 18
= 2714 1
+ 2539 1418
+ 2504 2469
= 2717 1
+ 117 1418
+ 132 2469
= 2720 133
refl 2719
law 2722
subst 2721 1418 17 1665 2723
+ 1 2469
= 2717 2725
refl 2716
law 2727
subst 2726 2539 117 1665 2728
subst 2718 2719 1662 2724 2729
= 2634 2631
* 589 8
+ 2552 2316
= 2732 2733
all 2734
spec 74 132 1665
spec 2735 5 2736
spec 2731 1 2737
subst 2715 2716 1662 2730 2738
mp 2712 2713 2739
intro 2740
mp 2710 1665 2741
intro 2742
gen 2743
mp 2302 1665 2744
intro 2745
dne 2746
mp 2706 1665 2747
intro 2748
gen 2749
mp 334 1665 2750
intro 2751
dne 2752
intro 2753
intro 2754
gen 2755
gen 2756
gen 2757
mp 1576 2705 2758
intro 2759
imp 1214 361
all 2761
= 2547 51
imp 2763 89
all 2764
imp 2765 89
imp 2766 1405
imp 1967 1408
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2320 89
imp 1224 2773
imp 1700 2774
imp 2775 89
imp 2772 2776
imp 2777 89
imp 2778 89
imp 1407 2779
imp 2780 89
imp 2781 89
imp 2767 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 126
all 2788
imp 2762 2789
imp 2789 2762
imp 2791 89
imp 2790 2792
imp 2793 89
imp 197 2794
imp 1417 2795
imp 1269 361
all 2797
imp 1624 1408
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 1224 1639
imp 1633 2804
imp 2805 89
imp 2803 2806
imp 2807 89
imp 2808 89
imp 1407 2809
imp 2810 89
imp 2811 89
imp 1593 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 126
all 2818
imp 2798 2819
imp 2819 2798
imp 2821 89
imp 2820 2822
imp 2823 89
imp 197 2824
imp 1238 2825
all 2826
spec 1507 17 1665
spec 2827 1 2828
spec 2796 5 2829
mp 1474 1665 1665
intro 2831
intro 2832
mp 1515 1665 2833
intro 2834
dne 2835
mp 1474 2830 2836
mp 1517 2837 1665
intro 2838
intro 2839
gen 2840
gen 2841
gen 2842
mp 1567 2760 2843
intro 2844
imp 1170 1728
all 2846
all 2847
imp 2848 1357
imp 2849 89
imp 2850 89
imp 252 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 1535
all 2860
= 174 1239
imp 2862 89
all 2863
imp 2864 89
imp 2865 1728
all 2866
all 2867
s 767
* 2869 5
s 2870
= 742 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 117
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
imp 2884 89
imp 2868 2885
imp 2886 89
imp 2887 89
imp 252 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 445
all 2897
= 1334 117
imp 2899 89
all 2900
imp 2901 89
imp 2898 2902
imp 2902 2898
imp 2904 89
imp 2903 2905
imp 2906 89
imp 2773 2907
imp 2861 2908
imp 1377 2909
imp 1700 2910
imp 1624 1784
all 2912
= 174 1712
imp 2914 89
all 2915
imp 2916 89
imp 2917 1610
all 2918
all 2919
s 800
* 2921 5
s 2922
= 742 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 117
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 2920 2937
imp 2938 89
imp 2939 89
imp 252 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 1689
all 2949
= 2547 17
imp 2951 89
all 2952
imp 2953 89
imp 2950 2954
imp 2954 2950
imp 2956 89
imp 2955 2957
imp 2958 89
imp 1639 2959
imp 2913 2960
imp 1795 2961
imp 1633 2962
all 2963
imp 1783 1270
all 2965
= 174 1594
imp 2967 89
all 2968
imp 2969 89
imp 2970 1769
all 2971
all 2972
s 1239
* 2974 5
s 2975
= 742 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 117
= 17 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2989 89
imp 2973 2990
imp 2991 89
imp 2992 89
imp 252 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 574
all 3002
= 1588 17
imp 3004 89
all 3005
imp 3006 89
imp 3003 3007
imp 3007 3003
imp 3009 89
imp 3008 3010
imp 3011 89
imp 1801 3012
imp 2966 3013
imp 1224 3014
imp 1794 3015
all 3016
all 3017
imp 1888 1270
all 3019
imp 1282 1874
all 3021
all 3022
imp 3023 1302
imp 3024 89
imp 3025 89
imp 252 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 574
all 3035
imp 3036 1319
imp 1319 3036
imp 3038 89
imp 3037 3039
imp 3040 89
imp 1903 3041
imp 3020 3042
imp 1224 3043
imp 1897 3044
all 3045
all 3046
all 3047
spec 1332 132 1665
spec 3048 117 3049
spec 3018 17 3050
spec 2964 5 3051
spec 2911 1 3052
mp 1238 3053 1665
mp 1224 3054 1665
imp 2766 1223
imp 2859 1536
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 1377 2773
imp 1700 3062
imp 3063 89
imp 3061 3064
imp 3065 89
imp 3066 89
imp 1341 3067
imp 3068 89
imp 3069 89
imp 3056 3070
imp 3071 89
imp 3072 2861
imp 1624 1785
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 1795 1639
imp 1633 3079
imp 3080 89
imp 3078 3081
imp 3082 89
imp 3083 89
imp 1752 3084
imp 3085 89
imp 3086 89
imp 1593 3087
imp 3088 89
imp 3089 2913
all 3090
imp 1783 1408
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 1224 1801
imp 1794 3097
imp 3098 89
imp 3096 3099
imp 3100 89
imp 3101 89
imp 1407 3102
imp 3103 89
imp 3104 89
imp 1750 3105
imp 3106 89
imp 3107 2966
all 3108
all 3109
spec 1439 132 1665
spec 3110 17 3111
spec 3091 5 3112
spec 3073 1 3113
mp 1493 3114 1665
mp 1272 3055 3115
imp 3072 3063
imp 3089 3080
all 3118
imp 3107 3098
all 3120
all 3121
spec 1444 132 1665
spec 3122 17 3123
spec 3119 5 3124
spec 3117 1 3125
mp 1493 3126 1665
mp 1238 3127 1665
mp 1224 3128 1665
mp 1278 3116 3129
mp 1320 1665 1665
intro 3131
intro 3132
mp 1323 3130 3133
intro 3134
dne 3135
mp 1315 3136 1665
mp 1319 1665 3137
intro 3138
gen 3139
mp 1495 1665 3140
intro 3141
dne 3142
intro 3143
gen 3144
intro 3145
mp 1499 1665 3146
imp 1496 89
all 3148
imp 2787 89
all 3150
imp 3151 89
spec 1469 17 1665
spec 3152 1 3153
imp 1173 1357
imp 3155 89
imp 3156 89
imp 252 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 493
all 3166
mp 1321 1665 1665
intro 3168
intro 3169
mp 1323 3130 3170
intro 3171
dne 3172
imp 3072 89
all 3174
imp 3175 89
imp 3089 89
all 3177
imp 3178 89
imp 3179 2432
spec 3180 5 1665
spec 3174 1 1665
mp 1493 3182 1665
intro 3183
mp 3176 3181 3184
mp 1319 3173 3185
mp 1315 1665 3186
intro 3187
gen 3188
mp 1495 1665 3189
intro 3190
dne 3191
mp 3167 1665 3192
intro 3193
gen 3194
mp 3149 3154 3195
intro 3196
dne 3197
intro 3198
mp 1500 3147 3199
intro 3200
intro 3201
intro 3202
gen 3203
gen 3204
gen 3205
mp 1508 2845 3206
intro 3207
imp 3149 89
imp 456 3209
all 3210
all 3211
= 7 6
imp 3213 89
all 3214
imp 3215 89
= 7 173
imp 3217 89
all 3218
imp 3219 89
imp 3220 3209
imp 456 3152
all 3222
spec 3223 198 1665
spec 3221 1 3224
spec 97 198 1665
mp 3216 3225 3226
gen 3227
intro 3228
all 3221
imp 3211 3230
all 3231
= 7 0
imp 3233 89
all 3234
imp 3235 89
imp 3236 1468
all 3237
ind 3211
spec 186 1 1665
imp 102 191
imp 256 3241
= 742 17
imp 3243 89
all 3244
imp 3245 89
= 742 5
imp 3247 89
all 3248
imp 3249 89
imp 113 3250
imp 3246 3251
all 3252
spec 130 198 1665
spec 3253 0 3254
spec 3242 1 3255
mp 3236 3256 1665
mp 102 3257 2700
mp 185 3240 3258
intro 3259
dne 3260
intro 3261
gen 3262
mp 3238 3239 3263
= 118 51
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 921 89
= 0 0
imp 1404 3271
imp 1405 3271
imp 256 1105
all 3274
all 3275
imp 3276 958
imp 3277 89
imp 3278 89
imp 252 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
= 64 17
imp 3288 89
imp 3287 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 1517 1423
imp 1417 3295
imp 3296 89
imp 3294 3297
imp 3298 89
imp 3299 89
imp 3273 3300
imp 3301 89
imp 3302 89
imp 3272 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
spec 3148 0 1665
imp 3268 3271
imp 196 3271
imp 256 1017
all 3312
all 3313
imp 3314 958
imp 3315 89
imp 3316 89
imp 252 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
= 64 5
imp 3326 89
imp 3325 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 197 3270
imp 1474 3333
imp 3334 89
imp 3332 3335
imp 3336 89
imp 3337 89
imp 3311 3338
imp 3339 89
imp 3340 89
imp 3310 3341
imp 3342 89
spec 3306 1 1665
refl 0
law 3345
intro 3346
mp 3310 1665 3347
mp 3311 1665 3347
imp 256 850
all 3350
all 3351
imp 3352 296
imp 3353 89
imp 3354 89
imp 252 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 56 89
imp 3363 3364
imp 3365 89
spec 3330 51 1665
spec 307 17 1665
mp 3363 1665 3368
spec 56 1 1665
mp 56 3369 3370
intro 3371
mp 3366 3367 3372
intro 3373
mp 3332 1665 3374
intro 1665
intro 3376
mp 3334 3375 3377
intro 3378
mp 3337 3349 3379
intro 3380
mp 3340 3348 3381
intro 3382
mp 3343 3344 3383
intro 3384
mp 3308 3309 3385
intro 3386
mp 3209 1665 3387
intro 3388
imp 1967 1536
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 3064
imp 3395 89
imp 3396 89
imp 1534 3397
imp 3398 89
imp 3399 89
imp 2767 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 2817 89
all 3409
imp 3410 89
imp 500 3411
spec 3412 1 1665
+ 239 1
= 3414 17
imp 3415 89
all 3416
imp 3417 89
= 7 239
imp 3419 89
all 3420
imp 3421 89
* 51 17
s 3423
= 174 3424
imp 3425 89
all 3426
imp 3427 89
+ 3424 1
= 3429 5
imp 3430 89
all 3431
imp 3432 89
imp 3433 191
imp 3428 3434
s 55
spec 3253 3436 3254
spec 3435 5 3437
= 198 3436
= 6 1
imp 3440 191
spec 115 198 1665
spec 3441 3436 3442
= 1 239
= 239 1
+ 1 51
spec 15 1 1665
spec 14 51 3447
+ 5 51
= 1 3449
= 3449 1
+ 1 0
s 3452
+ 5 0
s 3454
= 3455 198
add0 1
law 3457
refl 3453
law 3459
subst 3456 3452 1 3458 3460
addS 1 0
law 3462
subst 3451 3453 198 3461 3463
refl 3446
law 3465
subst 3450 3446 198 3464 3466
= 239 198
refl 3436
law 3469
subst 3468 55 1 3370 3470
subst 3445 198 3446 3467 3471
subst 3445 3446 309 3448 3472
subst 3444 3436 309 3473 3470
subst 3440 3446 309 3448 3467
subst 3440 309 3436 3474 3475
mp 3439 3443 3476
mp 3422 3438 3477
+ 2539 1
= 3479 17
imp 3480 89
all 3481
imp 3482 89
= 3414 2539
imp 3484 89
all 3485
imp 3486 89
= 3429 2504
imp 3488 89
all 3489
imp 3490 89
= 2505 5
imp 3492 89
all 3493
imp 3494 89
imp 3495 3433
imp 3491 3496
* 51 117
s 3498
+ 3499 1
= 3500 17
imp 3501 89
all 3502
imp 3503 89
= 3500 5
imp 3505 89
all 3506
imp 3507 89
imp 113 3508
imp 3504 3509
all 3510
spec 130 3436 1665
spec 3511 331 3512
spec 3497 5 3513
= 3429 2469
imp 3515 89
all 3516
imp 3517 89
imp 113 3518
imp 318 3519
imp 1238 3520
= 3429 2552
imp 3522 89
all 3523
imp 3524 89
imp 113 3525
imp 318 3526
imp 1700 3527
all 3528
= 3429 153
imp 3530 89
all 3531
imp 3532 89
imp 113 3533
imp 318 3534
imp 1474 3535
all 3536
all 3537
spec 1461 51 1665
spec 3538 117 3539
spec 3529 1 3540
spec 3521 1 3541
imp 1404 89
imp 2432 89
= 7 272
imp 3545 89
all 3546
imp 3547 89
imp 3544 3548
spec 636 117 1665
spec 3549 51 3550
mp 3543 3551 1665
mp 1417 3542 3552
= 0 1
imp 3554 89
imp 3555 322
imp 102 3556
spec 215 0 1665
spec 3557 1 3558
mp 102 3559 2700
= 17 1
= 1418 0
= 1 5
refl 1
law 3564
subst 3563 1 0 1665 3565
mul0 117
law 3567
subst 3562 0 1 3566 3568
= 1 2539
refl 331
law 3571
subst 3570 331 5 1665 3572
subst 3561 331 0 3569 3573
mp 1405 1665 3574
intro 3575
subst 196 0 1 1665 3346
mp 196 3576 3577
intro 3578
mp 3555 3560 3579
mp 322 3553 3580
spec 97 1 1665
mp 97 3581 3582
mp 3487 3514 3583
= 2539 1
imp 3585 3495
spec 115 331 1665
spec 3586 5 3587
mp 918 3588 1665
mp 3483 3584 3589
mp 3418 3478 3590
mp 456 3413 3591
imp 3179 89
all 3593
imp 3594 89
imp 2177 89
all 3596
imp 3597 89
imp 2205 89
all 3599
imp 3600 89
= 376 0
imp 1749 3602
imp 2000 3602
= 174 2921
imp 3605 89
all 3606
imp 3607 89
imp 3608 1769
all 3609
all 3610
s 1286
* 3612 5
s 3613
= 742 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 117
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
imp 3627 89
imp 3611 3628
imp 3629 89
imp 3630 89
imp 252 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 2158
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 2166
imp 3645 89
imp 3646 89
imp 3604 3647
imp 3648 89
imp 3649 89
imp 3603 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
spec 3599 173 1665
= 173 0
imp 1592 3657
imp 1751 3657
= 174 2869
imp 3660 89
all 3661
imp 3662 89
imp 3663 1610
all 3664
all 3665
s 866
* 3667 5
s 3668
= 742 3669
imp 3670 89
all 3671
imp 3672 89
* 1 3669
+ 3674 117
= 17 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3673 3680
imp 3681 89
imp 3682 89
imp 3666 3683
imp 3684 89
imp 3685 89
imp 252 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
= 1369 272
imp 3695 89
imp 3694 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
= 1634 17
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 1795 3706
imp 1633 3707
imp 3708 89
imp 3701 3709
imp 3710 89
imp 3711 89
imp 3659 3712
imp 3713 89
imp 3714 89
imp 3658 3715
imp 3716 89
spec 3653 5 1665
mp 1592 1665 1665
intro 3719
dne 3720
intro 3721
mp 3658 1665 3722
mp 1751 1665 1665
intro 3724
dne 3725
intro 3726
mp 3659 1665 3727
= 174 1286
imp 3729 89
all 3730
imp 3731 89
imp 3732 1728
all 3733
all 3734
* 117 800
s 3736
+ 3737 1
s 640
* 3739 5
s 3740
= 3738 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 3736
= 17 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
imp 3754 89
imp 3735 3755
imp 3756 89
imp 3757 89
imp 252 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
* 1 589
* 3767 5
= 3768 132
imp 3769 89
imp 3766 3770
imp 3771 89
spec 3699 3767 1665
imp 1170 1610
all 3774
all 3775
imp 3776 1357
imp 3777 89
imp 3778 89
imp 252 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
* 117 1239
s 3788
+ 3789 1
= 3790 3669
imp 3791 89
all 3792
imp 3793 89
+ 3674 3788
= 17 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3794 3800
imp 3801 89
imp 3802 89
imp 3666 3803
imp 3804 89
imp 3805 89
imp 252 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3787 3814
imp 870 1769
all 3816
all 3817
* 117 1712
s 3819
+ 3820 1
= 3821 879
imp 3822 89
all 3823
imp 3824 89
+ 884 3819
= 17 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3825 3831
imp 3832 89
imp 3833 89
imp 3818 3834
imp 3835 89
imp 3836 89
imp 252 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 2061 3845
all 3846
spec 907 589 1665
spec 3847 17 3848
spec 3815 1 3849
mp 1967 3850 1665
mp 3766 1665 3851
* 835 17
= 3853 1
* 589 64
* 5 17
* 596 3856
= 3857 1
= 3857 1634
refl 3855
law 3860
subst 3859 64 117 1665 3861
subst 3858 2514 132 1665 3862
* 1 927
= 1 3857
* 1 2552
* 5 2563
= 3867 59
* 1 596
= 1634 3869
spec 66 589 1665
spec 3870 5 3871
refl 3866
law 3873
subst 3868 2552 927 3872 3874
* 835 1
* 5 1634
= 3876 3877
spec 86 1 1665
spec 85 589 3879
spec 3878 5 3880
* 2316 5
* 2565 17
= 3883 1369
spec 3870 1 3871
refl 3882
law 3886
subst 3884 2316 3767 3885 3887
= 1 3883
* 2565 1
* 596 59
= 3890 3891
* 767 5
* 3893 1
* 767 59
= 3894 3895
all 3896
spec 86 589 1665
spec 3897 1 3898
spec 3892 5 3899
subst 3889 3882 3855 3900 3887
subst 3858 3882 3768 3888 3901
subst 3858 3768 3866 3881 3902
subst 3858 3866 3864 3875 3903
subst 3865 3855 3864 3904 3861
subst 3854 3866 3864 3875 3881
subst 3854 3864 3855 3905 3906
subst 3854 3855 132 3863 3907
mp 3769 3852 3908
intro 3909
mp 3772 3773 3910
intro 3911
mp 3701 1665 3912
mp 1633 1665 1665
= 272 1
= 1634 0
= 1 132
refl 117
law 3918
subst 3917 117 0 1665 3919
mul0 589
law 3921
subst 3916 0 117 3920 3922
* 596 132
= 1 3924
refl 2514
law 3926
subst 3925 2514 132 1665 3927
subst 3915 2514 0 3923 3928
mp 1751 1665 3929
intro 3930
mp 1377 3914 3931
intro 3932
intro 3933
mp 3708 3913 3934
intro 3935
mp 3711 3728 3936
intro 3937
mp 3714 3723 3938
intro 3939
mp 3717 3718 3940
intro 3941
mp 3655 3656 3942
intro 3943
intro 3944
mp 1270 1665 1665
intro 3946
intro 3947
mp 2768 1665 3948
intro 3949
dne 3950
mp 1270 3945 3951
intro 3952
mp 1967 1665 1665
intro 3954
intro 3955
mp 2768 1665 3956
intro 3957
dne 3958
mp 1967 3953 3959
intro 3960
mp 2769 3961 1665
mp 3601 1665 3962
intro 3963
gen 3964
mp 2771 1665 3965
intro 3966
dne 3967
intro 3968
mp 2775 1665 1665
intro 3970
intro 3971
mp 2777 1665 3972
intro 3973
dne 3974
mp 2775 3969 3975
intro 3976
mp 2772 1665 1665
intro 3978
intro 3979
mp 2777 1665 3980
intro 3981
dne 3982
mp 2772 3977 3983
intro 3984
mp 2778 1665 1665
intro 3986
intro 3987
mp 2780 1665 3988
intro 3989
dne 3990
mp 2778 3985 3991
intro 3992
mp 1407 1665 1665
intro 3994
intro 3995
mp 2780 1665 3996
intro 3997
dne 3998
mp 1407 3993 3999
intro 4000
mp 2781 1665 1665
intro 4002
intro 4003
mp 2783 1665 4004
intro 4005
dne 4006
mp 2781 4001 4007
intro 4008
mp 2767 1665 1665
intro 4010
intro 4011
mp 2783 1665 4012
intro 4013
dne 4014
mp 2767 4009 4015
intro 4016
mp 2784 4017 1665
mp 3598 1665 4018
intro 4019
gen 4020
mp 2786 1665 4021
intro 4022
dne 4023
mp 3595 1665 4024
intro 4025
gen 4026
mp 3151 3592 4027
intro 4028
dne 4029
mp 3408 1665 4030
intro 4031
gen 4032
mp 920 1665 4033
intro 4034
dne 4035
mp 3209 1665 4036
intro 4037
mp 3270 3389 4038
intro 4039
dne 4040
mp 3209 1665 4041
intro 4042
mp 196 1665 1665
intro 4044
dne 4045
intro 4046
intro 4047
mp 3334 3375 4048
intro 4049
mp 3337 3349 4050
intro 4051
mp 3340 3348 4052
intro 4053
mp 3343 3344 4054
intro 4055
mp 3308 3309 4056
intro 4057
mp 3209 1665 4058
intro 4059
mp 197 4043 4060
intro 4061
dne 4062
mp 3209 1665 4063
intro 4064
= 237 51
imp 4066 89
all 4067
imp 4068 89
spec 186 51 1665
= 237 5
imp 4071 89
all 4072
imp 4073 89
imp 712 4074
imp 1417 4075
= 237 17
imp 4077 89
all 4078
imp 4079 89
imp 113 4074
imp 4080 4081
all 4082
spec 130 236 1665
spec 4083 17 4084
spec 4076 51 4085
mp 1474 4086 1665
mp 3268 4087 1665
mp 4069 4070 4088
intro 4089
dne 4090
intro 4091
intro 4092
mp 3334 3375 4093
intro 4094
mp 3337 3349 4095
intro 4096
mp 3340 3348 4097
intro 4098
mp 3343 3344 4099
intro 4100
mp 3308 3309 4101
intro 4102
mp 3209 1665 4103
intro 4104
mp 3269 4065 4105
intro 4106
dne 4107
intro 4108
= 7 132
imp 4110 89
all 4111
imp 4112 89
imp 4113 3411
spec 4114 1 1665
imp 126 191
imp 817 4116
spec 3253 5 3254
spec 4117 17 4118
mp 456 4119 1665
= 742 6
imp 4121 89
all 4122
imp 4123 89
imp 4124 126
spec 345 5 1665
spec 4125 17 4126
mp 663 4127 1665
mp 452 4120 4128
mp 500 4115 4129
intro 4130
gen 4131
mp 3223 4109 4132
intro 4133
gen 4134
intro 4135
gen 4136
mp 3232 3264 4137
mp 3212 3229 4138
gen 4139
mp 1470 3208 4140
intro 4141
* 638 17
+ 4143 1
= 4144 153
imp 4145 89
all 4146
imp 4147 89
= 1451 4143
imp 4149 89
all 4150
imp 4151 89
* 640 117
= 1130 4153
imp 4154 89
all 4155
imp 4156 89
+ 4153 1
= 4158 5
imp 4159 89
all 4160
imp 4161 89
= 1130 5
imp 4163 89
all 4164
imp 4165 89
imp 4162 4166
imp 4157 4167
* 589 132
s 4169
+ 4170 1
= 4171 17
imp 4172 89
all 4173
imp 4174 89
= 4171 5
imp 4176 89
all 4177
imp 4178 89
imp 113 4179
imp 4175 4180
all 4181
* 376 5
s 153
spec 130 4184 1665
spec 4182 4183 4185
spec 4168 70 4186
+ 151 51
+ 4188 1
= 4189 4143
imp 4190 89
all 4191
imp 4192 89
= 1451 4188
imp 4194 89
all 4195
imp 4196 89
+ 1128 51
= 1130 4198
imp 4199 89
all 4200
imp 4201 89
+ 4198 1
= 4203 5
imp 4204 89
all 4205
imp 4206 89
imp 4207 4166
imp 4202 4208
+ 153 51
spec 4182 4210 4185
spec 4209 4183 4211
= 4184 4210
= 1450 1
imp 4214 4166
spec 115 4184 1665
spec 4215 4210 4216
* 5 117
+ 51 4218
= 1 4188
= 4188 1
+ 4218 51
* 17 132
+ 4223 1
+ 1 4223
= 4224 4225
spec 15 4218 1665
spec 4226 51 4227
= 4188 3446
* 1 132
= 1418 4230
spec 66 117 1665
spec 4231 5 4232
refl 4210
law 4234
subst 4229 153 4218 4233 4235
subst 4221 4222 4219 4228 4236
subst 4220 4210 4219 4237 4235
s 4218
+ 4223 51
= 1 4240
= 4240 1
+ 4218 0
s 4243
+ 4223 0
s 4245
= 4246 198
add0 4218
law 4248
refl 4244
law 4250
subst 4247 4243 4218 4249 4251
addS 4218 0
law 4253
subst 4242 4244 4239 4252 4254
refl 4222
law 4256
subst 4241 4222 4239 4255 4257
= 1450 198
refl 4184
law 4260
subst 4259 153 4218 4233 4261
subst 4214 4239 4222 4258 4262
subst 4214 4222 4219 4228 4263
subst 4214 4219 4210 4238 4264
mp 4213 4217 4265
mp 4197 4212 4266
+ 151 17
+ 4268 1
= 4269 4143
imp 4270 89
all 4271
imp 4272 89
= 4189 4268
imp 4274 89
all 4275
imp 4276 89
+ 1128 117
= 4203 4278
imp 4279 89
all 4280
imp 4281 89
+ 4278 1
= 4283 5
imp 4284 89
all 4285
imp 4286 89
imp 4287 4207
imp 4282 4288
+ 4169 51
+ 4290 1
= 4291 17
imp 4292 89
all 4293
imp 4294 89
= 4291 5
imp 4296 89
all 4297
imp 4298 89
imp 113 4299
imp 4295 4300
all 4301
+ 153 5
spec 130 4210 1665
spec 4302 4303 4304
spec 4289 4183 4305
= 152 151
imp 4307 89
all 4308
imp 4309 89
+ 1128 1
= 4311 1128
imp 4312 89
all 4313
imp 4314 89
+ 1128 5
= 4203 4316
imp 4317 89
all 4318
imp 4319 89
imp 322 4320
imp 4315 4321
+ 4169 1
= 4323 4169
imp 4324 89
all 4325
imp 4326 89
+ 4169 17
+ 4328 1
+ 4169 5
= 4329 4330
imp 4331 89
all 4332
imp 4333 89
imp 113 4334
imp 4327 4335
all 4336
* 596 272
+ 4338 1
= 4339 117
imp 4340 89
all 4341
imp 4342 89
+ 4338 17
+ 4344 1
= 4345 140
imp 4346 89
all 4347
imp 4348 89
imp 113 4349
imp 4343 4350
all 4351
all 4352
spec 149 153 1665
spec 4353 153 4354
spec 4337 51 4355
spec 4322 5 4356
spec 97 153 1665
mp 4310 4357 4358
mp 318 4359 1665
mp 4277 4306 4360
= 4303 4183
= 4268 1
imp 4363 4287
spec 115 4303 1665
spec 4364 4183 4365
+ 5 4218
= 1 4143
= 4143 1
+ 51 117
* 4370 5
+ 51 132
* 4372 17
= 4373 1
+ 238 153
+ 3423 151
= 4376 1
+ 5 153
+ 17 151
= 4379 25
refl 4378
law 4381
subst 4380 153 4218 4233 4382
+ 1 151
= 4376 4384
spec 56 5 1665
refl 4375
law 4387
subst 4385 238 5 4386 4388
subst 4377 4378 4367 4383 4389
* 4372 1
+ 55 1418
= 4391 4392
+ 51 5
* 4394 1
+ 55 59
= 4395 4396
all 4397
spec 80 51 1665
spec 4398 117 4399
spec 4393 5 4400
subst 4374 4375 4367 4390 4401
= 4143 1369
= 638 1
+ 117 51
spec 2415 51 2416
+ 132 51
= 1 4407
= 4407 1
+ 117 0
s 4410
+ 132 0
s 4412
= 4413 198
add0 117
law 4415
refl 4411
law 4417
subst 4414 4410 117 4416 4418
addS 117 0
law 4420
subst 4409 4411 376 4419 4421
refl 4405
law 4423
subst 4408 4405 376 4422 4424
subst 4404 4405 4370 4406 4425
refl 4183
law 4427
subst 4403 376 4370 4426 4428
subst 4369 4371 4367 4402 4429
subst 4368 4183 4367 4430 4428
+ 4218 5
spec 4226 5 4227
= 4268 42
refl 4303
law 4435
subst 4434 153 4218 4233 4436
subst 4363 4432 4367 4433 4437
subst 4363 4367 4183 4431 4438
mp 4362 4366 4439
mp 4273 4361 4440
mp 4193 4267 4441
mp 4152 4187 4442
+ 640 1
= 4444 132
imp 4445 89
all 4446
imp 4447 89
= 4158 2539
imp 4449 89
all 4450
imp 4451 89
imp 126 4452
imp 4448 4453
+ 866 1
= 4455 272
imp 4456 89
all 4457
imp 4458 89
* 866 17
+ 4460 1
= 4461 2469
imp 4462 89
all 4463
imp 4464 89
imp 113 4465
imp 4459 4466
all 4467
+ 1286 1
= 4469 117
imp 4470 89
all 4471
imp 4472 89
* 1286 17
+ 4474 1
= 4475 153
imp 4476 89
all 4477
imp 4478 89
imp 113 4479
imp 4473 4480
all 4481
all 4482
spec 162 376 1665
spec 4483 17 4484
spec 4468 5 4485
spec 4454 1 4486
mp 1449 4487 1665
mp 113 4488 1665
mp 4148 4443 4489
intro 4490
intro 4491
intro 4492
gen 4493
gen 4494
gen 4495
gen 4496
mp 1462 4142 4497
intro 4498
mp 1417 1665 1665
mp 1224 4500 1665
intro 4501
mp 1425 1665 1665
intro 4503
intro 4504
mp 1427 1665 4505
intro 4506
dne 4507
mp 1425 4502 4508
intro 4509
mp 1413 1665 1665
intro 4511
intro 4512
mp 1427 1665 4513
intro 4514
dne 4515
mp 1413 4510 4516
intro 4517
mp 1428 1665 1665
intro 4519
intro 4520
mp 1430 1665 4521
intro 4522
dne 4523
mp 1428 4518 4524
intro 4525
mp 1430 1665 3996
intro 4527
dne 4528
mp 1407 4526 4529
intro 4530
mp 1431 1665 1665
intro 4532
intro 4533
mp 1433 1665 4534
intro 4535
dne 4536
mp 1431 4531 4537
intro 4538
mp 1406 1665 1665
intro 4540
intro 4541
mp 1433 1665 4542
intro 4543
dne 4544
mp 1406 4539 4545
intro 4546
mp 1434 4547 1665
intro 4548
intro 4549
intro 4550
gen 4551
gen 4552
gen 4553
gen 4554
mp 1445 4499 4555
intro 4556
imp 2766 1340
imp 1751 1340
imp 1282 1728
all 4560
all 4561
imp 4562 1302
imp 4563 89
imp 4564 89
imp 252 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
= 1048 272
imp 4574 89
imp 4573 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 2316 117
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 1795 4585
imp 1700 4586
imp 4587 89
imp 4580 4588
imp 4589 89
imp 4590 89
imp 4559 4591
imp 4592 89
imp 4593 89
imp 4558 4594
imp 4595 89
imp 1368 1370
imp 4596 4597
imp 1592 1751
imp 2000 1751
imp 2865 1610
all 4601
all 4602
imp 4603 2885
imp 4604 89
imp 4605 89
imp 252 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
= 1369 589
imp 4615 89
imp 4614 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 2001 3706
imp 1633 4622
imp 4623 89
imp 4621 4624
imp 4625 89
imp 4626 89
imp 4600 4627
imp 4628 89
imp 4629 89
imp 4599 4630
imp 4631 89
imp 4573 1784
imp 4632 4633
all 4634
imp 1749 1223
imp 1969 1223
imp 1170 1769
all 4638
all 4639
imp 4640 1357
imp 4641 89
imp 4642 89
imp 252 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
= 1369 596
imp 4652 89
imp 4651 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
= 1796 17
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 1978 4663
imp 1794 4664
imp 4665 89
imp 4658 4666
imp 4667 89
imp 4668 89
imp 4637 4669
imp 4670 89
imp 4671 89
imp 4636 4672
imp 4673 89
imp 1624 2157
imp 4674 4675
all 4676
all 4677
imp 1856 1223
imp 1170 1874
all 4680
all 4681
imp 4682 1357
imp 4683 89
imp 4684 89
imp 252 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 1371
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
= 1898 17
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 1377 4703
imp 1897 4704
imp 4705 89
imp 4698 4706
imp 4707 89
imp 4708 89
imp 1341 4709
imp 4710 89
imp 4711 89
imp 4679 4712
imp 4713 89
imp 4714 2965
all 4715
all 4716
all 4717
spec 1399 132 1665
spec 4718 117 4719
spec 4678 17 4720
spec 4635 5 4721
spec 4598 1 4722
mp 1393 4723 1665
mp 1214 4724 1665
intro 4725
gen 4726
intro 4727
gen 4728
gen 4729
gen 4730
gen 4731
mp 1440 4557 4732
intro 4733
= 3856 132
imp 1344 1189
imp 4736 89
imp 4737 89
imp 252 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
= 639 1288
imp 4747 89
all 4748
imp 4749 89
+ 1293 132
= 17 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4750 4756
imp 4757 89
imp 4758 89
imp 4562 4759
imp 4760 89
imp 4761 89
imp 252 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4573 109
imp 4770 4771
= 639 2871
imp 4773 89
all 4774
imp 4775 89
+ 2876 132
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
imp 4603 4785
imp 4786 89
imp 4787 89
imp 252 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4614 109
imp 4796 4797
all 4798
imp 1772 1072
imp 4800 89
imp 4801 89
imp 252 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 1783 109
imp 4810 4811
all 4812
all 4813
spec 1088 272 1665
spec 4814 117 4815
spec 4799 1 4816
spec 4772 5 4817
mp 1368 4818 1665
mp 4746 4819 1665
subst 4574 1 5 4820 1665
intro 4821
mp 1370 1665 1665
intro 4823
intro 4824
mp 1372 1665 4825
intro 4826
dne 4827
mp 1370 4822 4828
intro 4829
mp 1368 1665 1665
intro 4831
intro 4832
mp 1372 1665 4833
intro 4834
dne 4835
mp 1368 4830 4836
intro 4837
mp 1373 4838 1665
mp 4735 1665 4839
intro 4840
gen 4841
mp 1375 1665 4842
intro 4843
dne 4844
intro 4845
mp 1384 1665 1665
intro 4847
intro 4848
mp 1386 1665 4849
intro 4850
dne 4851
mp 1384 4846 4852
intro 4853
mp 1376 1665 1665
intro 4855
intro 4856
mp 1386 1665 4857
intro 4858
dne 4859
mp 1376 4854 4860
intro 4861
mp 1387 1665 1665
intro 4863
intro 4864
mp 1389 1665 4865
intro 4866
dne 4867
mp 1387 4862 4868
intro 4869
mp 1341 1665 1665
intro 4871
intro 4872
mp 1389 1665 4873
intro 4874
dne 4875
mp 1341 4870 4876
intro 4877
mp 1390 1665 1665
intro 4879
intro 4880
mp 1392 1665 4881
intro 4882
dne 4883
mp 1390 4878 4884
intro 4885
mp 1339 1665 1665
intro 4887
intro 4888
mp 1392 1665 4889
intro 4890
dne 4891
mp 1339 4886 4892
intro 4893
mp 1393 4894 1665
intro 4895
intro 4896
gen 4897
gen 4898
gen 4899
gen 4900
gen 4901
mp 1400 4734 4902
intro 4903
imp 1269 89
all 4905
imp 1742 89
all 4907
imp 4908 89
spec 912 132 1665
spec 4909 5 4910
imp 2896 89
all 4912
imp 1849 89
all 4914
imp 4915 89
spec 912 272 1665
spec 4916 132 4917
* 17 596
* 4919 1
= 4920 272
imp 4921 89
all 4922
imp 4923 89
= 1634 117
imp 4925 89
all 4926
imp 4927 89
* 17 117
= 4920 4929
imp 4930 89
all 4931
imp 4932 89
* 117 767
* 4934 1
= 4935 153
imp 4936 89
all 4937
imp 4938 89
imp 4939 1800
imp 1224 4940
* 151 1
= 4942 2539
imp 4943 89
all 4944
imp 4945 89
imp 4946 917
imp 1377 4947
all 4948
spec 1233 5 1665
spec 4949 589 4950
spec 4941 17 4951
= 1048 0
= 1 17
refl 5
law 4955
subst 4954 5 0 1665 4956
spec 49 17 1665
subst 4953 0 5 4957 4958
= 1 4929
refl 3856
law 4961
subst 4960 3856 132 1665 4962
subst 3915 3856 0 4959 4963
mp 1751 1665 4964
intro 4965
mp 1517 4952 4966
= 4935 5
imp 4968 89
all 4969
imp 4970 89
subst 4971 132 3856 4963 1665
mp 4933 4967 4972
mp 4928 1665 4973
intro 4974
= 4920 5
imp 4976 89
all 4977
imp 4978 89
= 4935 17
imp 4980 89
all 4981
imp 4982 89
imp 917 4971
imp 4983 4984
* 132 800
* 4986 1
= 4987 17
imp 4988 89
all 4989
imp 4990 89
= 4987 5
imp 4992 89
all 4993
imp 4994 89
imp 917 4995
imp 4991 4996
all 4997
spec 925 927 1665
spec 4998 1 4999
spec 4985 132 5000
imp 3663 1728
all 5002
all 5003
s 4986
+ 5005 1
= 5006 3669
imp 5007 89
all 5008
imp 5009 89
+ 3674 4986
= 17 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5010 5016
imp 5017 89
imp 5018 89
imp 5004 5019
imp 5020 89
imp 5021 89
imp 252 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
= 639 589
imp 5031 89
all 5032
imp 5033 89
= 4444 596
imp 5035 89
all 5036
imp 5037 89
imp 3608 1610
all 5039
all 5040
* 272 1239
s 5042
+ 5043 1
= 5044 3614
imp 5045 89
all 5046
imp 5047 89
+ 3619 5042
= 17 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5048 5054
imp 5055 89
imp 5056 89
imp 5041 5057
imp 5058 89
imp 5059 89
imp 252 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 2948 4971
imp 5068 5069
imp 5038 5070
= 4455 767
imp 5072 89
all 5073
imp 5074 89
= 174 2974
imp 5076 89
all 5077
imp 5078 89
imp 5079 1769
all 5080
all 5081
s 2869
* 5083 5
s 5084
= 639 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 132
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
imp 5098 89
imp 5082 5099
imp 5100 89
imp 5101 89
imp 252 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 3001 917
imp 5110 5111
imp 5075 5112
all 5113
s 1712
= 174 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 1874
all 5120
all 5121
s 2921
* 5123 5
s 5124
= 639 5125
imp 5126 89
all 5127
imp 5128 89
* 1 5125
+ 5130 132
= 17 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5129 5136
imp 5137 89
imp 5138 89
imp 5122 5139
imp 5140 89
imp 5141 89
imp 252 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 1888 917
imp 5150 5151
imp 4473 5152
all 5153
all 5154
imp 1170 2086
all 5156
all 5157
imp 5158 1189
imp 5159 89
imp 5160 89
imp 252 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 2100 917
imp 5169 5170
imp 137 5171
all 5172
all 5173
all 5174
spec 1221 589 1665
spec 5175 376 5176
spec 5155 272 5177
spec 5114 927 5178
spec 5071 1 5179
= 2547 132
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
= 1588 5
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
= 7 596
imp 5191 89
all 5192
imp 5193 89
imp 5190 5194
spec 636 272 1665
spec 5195 117 5196
mp 5185 5197 1665
mp 5034 5180 5198
imp 2848 1189
imp 5200 89
imp 5201 89
imp 252 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 1282 1610
all 5211
all 5212
imp 5213 1302
imp 5214 89
imp 5215 89
imp 252 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
= 3790 3614
imp 5225 89
all 5226
imp 5227 89
+ 3619 3788
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
imp 5236 89
imp 5041 5237
imp 5238 89
imp 5239 89
imp 252 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5224 5248
spec 3847 117 3848
spec 5249 5 5250
mp 5210 5251 1665
mp 5030 5199 5252
mp 2896 5253 1665
mp 4979 5001 5254
spec 2949 1 1665
mp 2896 5256 1665
mp 445 5255 5257
mp 4924 4975 5258
intro 5259
imp 5224 4574
spec 5261 5 1665
mp 5210 5262 1665
mp 4735 5260 5263
mp 89 1665 5264
intro 5265
gen 5266
mp 4913 4918 5267
intro 5268
dne 5269
mp 89 1665 5270
intro 5271
gen 5272
mp 4906 4911 5273
intro 5274
dne 5275
intro 5276
dne 5277
intro 5278
mp 1320 1665 5279
imp 2859 89
all 5281
spec 4916 17 4917
imp 917 1422
imp 2303 5284
all 5285
spec 925 5 1665
spec 5286 1 5287
spec 923 132 5288
imp 2868 4785
imp 5290 89
imp 5291 89
imp 252 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
= 1588 272
imp 5301 89
all 5302
imp 5303 89
= 4444 2923
imp 5305 89
all 5306
imp 5307 89
+ 2928 272
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 89
imp 2920 5317
imp 5318 89
imp 5319 89
imp 252 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5224 921
imp 5328 5329
imp 5304 5330
= 1745 589
imp 5332 89
all 5333
imp 5334 89
= 639 2976
imp 5336 89
all 5337
imp 5338 89
+ 2981 132
= 17 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5339 5345
imp 5346 89
imp 5347 89
imp 2973 5348
imp 5349 89
imp 5350 89
imp 252 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 2865 1769
all 5360
all 5361
imp 5362 2885
imp 5363 89
imp 5364 89
imp 252 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 917
imp 5359 5374
imp 5335 5375
all 5376
= 1852 117
imp 5378 89
all 5379
imp 5380 89
= 174 1753
imp 5382 89
all 5383
imp 5384 89
imp 5385 1874
all 5386
all 5387
* 5115 5
s 5389
= 639 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 132
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
imp 5403 89
imp 5388 5404
imp 5405 89
imp 5406 89
imp 252 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 5151
imp 5381 5416
all 5417
all 5418
spec 5175 272 5176
spec 5419 117 5420
spec 5377 5 5421
spec 5331 1 5422
mp 5184 5423 1665
mp 5300 5424 1665
mp 2859 5425 1665
mp 917 5289 5426
spec 443 17 1665
spec 5261 1 1665
mp 2859 5429 1665
mp 1370 5428 5430
intro 5431
mp 445 5427 5432
mp 2264 1665 5433
intro 5434
gen 5435
mp 5282 5283 5436
intro 5437
dne 5438
intro 5439
gen 5440
intro 5441
mp 1321 5280 5442
intro 5443
intro 5444
intro 5445
intro 5446
intro 5447
gen 5448
gen 5449
gen 5450
gen 5451
gen 5452
mp 1333 4904 5453
intro 5454
spec 333 1 1665
= 132 198
imp 5457 89
all 5458
spec 203 117 1665
mp 1377 5460 1665
= 153 17
* 153 198
= 5463 225
* 151 198
* 117 198
= 5465 5466
= 151 117
imp 5467 5468
* 1128 198
= 5470 226
= 1128 5
imp 5471 5472
all 5473
spec 234 153 1665
spec 5474 17 5475
spec 5469 1 5476
= 4942 331
* 151 272
= 5479 1
* 132 117
* 5481 5
* 272 132
* 5483 17
= 5484 1
* 1 272
= 1273 5486
spec 66 132 1665
spec 5487 17 5488
subst 5485 151 4223 5489 1665
* 117 132
* 5 5491
= 1 5484
* 5491 5
* 132 272
* 5495 17
= 5496 1
* 5 132
* 117 5498
* 17 272
* 132 5500
= 5501 1
* 4218 132
* 4223 1
* 17 1418
= 5504 5505
* 153 1
* 117 59
= 5507 5508
all 5509
spec 86 5 1665
spec 5510 117 5511
spec 5506 132 5512
* 153 132
= 5479 5486
refl 5514
law 5516
subst 5515 153 4218 4233 5517
= 1 5479
* 132 70
= 4942 5520
* 2469 1
* 272 59
= 5522 5523
all 5524
spec 86 117 1665
spec 5525 5 5526
spec 5521 132 5527
subst 5519 5514 5499 5528 5517
subst 5502 5514 5503 5518 5529
subst 5502 5503 5492 5513 5530
* 117 2539
* 132 2504
= 5533 1418
spec 5487 5 5488
refl 5532
law 5536
subst 5534 2539 5498 5535 5537
* 5495 1
* 132 1273
= 5539 5540
spec 5525 132 5526
spec 5541 5 5542
subst 5497 5532 5499 5538 5543
subst 5497 5499 5492 5531 5544
= 5484 1369
spec 5487 117 5488
refl 5482
law 5548
subst 5546 5481 5491 5547 5549
subst 5485 5494 5492 5545 5550
subst 5493 5482 5492 5551 5549
subst 5480 5503 5492 5513 5518
subst 5480 5492 5482 5552 5553
subst 5480 5482 4223 5490 5554
subst 5478 132 198 1665 5555
mp 5464 5477 5556
mp 5462 1665 5557
intro 5558
gen 5559
mp 5459 5461 5560
intro 5561
dne 5562
mp 914 5456 5563
intro 5564
mp 335 1665 5565
intro 5566
gen 5567
mp 1228 1665 5568
intro 5569
dne 5570
intro 5571
intro 5572
gen 5573
gen 5574
gen 5575
mp 1234 5455 5576
intro 5577
spec 4916 1 4917
= 1418 117
imp 5580 89
all 5581
imp 5582 89
= 4444 1288
imp 5584 89
all 5585
imp 5586 89
+ 1293 272
= 17 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5587 5593
imp 5594 89
imp 5595 89
imp 4562 5596
imp 5597 89
imp 5598 89
imp 252 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
s 2514
+ 5608 1
= 5609 1288
imp 5610 89
all 5611
imp 5612 89
+ 1293 2514
= 17 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5613 5619
imp 5620 89
imp 5621 89
imp 4562 5622
imp 5623 89
imp 5624 89
imp 252 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
s 3924
+ 5634 1
= 5635 2871
imp 5636 89
all 5637
imp 5638 89
+ 2876 3924
= 17 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5639 5645
imp 5646 89
imp 5647 89
imp 4603 5648
imp 5649 89
imp 5650 89
imp 252 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 4614 3585
imp 5659 5660
imp 2917 1769
all 5662
all 5663
= 639 2923
imp 5665 89
all 5666
imp 5667 89
+ 2928 132
= 17 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5668 5674
imp 5675 89
imp 5676 89
imp 5664 5677
imp 5678 89
imp 5679 89
imp 252 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5664 2937
imp 5689 89
imp 5690 89
imp 252 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 109
imp 5688 5700
all 5701
imp 1877 1072
imp 5703 89
imp 5704 89
imp 252 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 1888 109
imp 5713 5714
all 5715
all 5716
spec 1088 589 1665
spec 5717 132 5718
spec 5702 331 5719
spec 5661 17 5720
imp 588 1610
all 5722
all 5723
s 4183
= 5635 5725
imp 5726 89
all 5727
imp 5728 89
* 1 5725
+ 5730 3924
= 17 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5729 5736
imp 5737 89
imp 5738 89
imp 5724 5739
imp 5740 89
imp 5741 89
imp 252 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
+ 1712 596
= 174 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 1610
all 5756
all 5757
s 2526
+ 5759 1
+ 800 272
s 5761
* 5762 5
s 5763
= 5760 5764
imp 5765 89
all 5766
imp 5767 89
* 1 5764
+ 5769 2526
= 17 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5768 5775
imp 5776 89
imp 5777 89
imp 5758 5778
imp 5779 89
imp 5780 89
imp 252 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 1624 5789
+ 1594 589
= 174 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 1769
all 5796
all 5797
* 767 117
s 5799
+ 5800 1
+ 1239 132
s 5802
* 5803 5
s 5804
= 5801 5805
imp 5806 89
all 5807
imp 5808 89
* 1 5805
+ 5810 5799
= 17 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5809 5816
imp 5817 89
imp 5818 89
imp 5798 5819
imp 5820 89
imp 5821 89
imp 252 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 2061 5830
all 5831
= 4455 2871
imp 5833 89
all 5834
imp 5835 89
+ 2876 589
= 17 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5836 5842
imp 5843 89
imp 5844 89
imp 2868 5845
imp 5846 89
imp 5847 89
imp 252 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 760 1874
all 5857
all 5858
imp 5859 854
imp 5860 89
imp 5861 89
imp 252 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
+ 1753 589
= 174 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 1874
all 5876
all 5877
+ 1712 132
s 5879
* 5880 5
s 5881
= 1130 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 1128
= 17 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
imp 5895 89
imp 5878 5896
imp 5897 89
imp 5898 89
imp 252 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5870 5907
all 5908
all 5909
imp 2948 5910
imp 760 2086
all 5912
all 5913
imp 5914 854
imp 5915 89
imp 5916 89
imp 252 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 1124 2086
all 5926
all 5927
imp 5928 1148
imp 5929 89
imp 5930 89
imp 252 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5925 5939
all 5940
all 5941
imp 2061 5942
all 5943
spec 1165 589 1665
spec 5944 272 5945
spec 5911 117 5946
mp 5856 5947 1665
spec 5832 5 5948
spec 5790 1 5949
mp 1742 5950 1665
subst 5750 552 132 1665 5951
mp 5633 5721 5952
mp 5607 5953 1665
= 331 331
= 1418 2539
imp 5956 89
spec 5957 1 1665
mp 5955 5958 3572
intro 5959
subst 1277 331 17 5954 5960
mp 5583 1665 5961
intro 5962
gen 5963
mp 4908 5579 5964
intro 5965
dne 5966
mp 335 1665 5967
intro 5968
gen 5969
mp 136 1665 5970
intro 5971
dne 5972
intro 5973
intro 5974
intro 5975
gen 5976
gen 5977
gen 5978
gen 5979
gen 5980
mp 1222 5578 5981
intro 5982
imp 870 1105
all 5984
all 5985
imp 5986 986
imp 5987 89
imp 5988 89
imp 252 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
+ 767 866
= 174 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 1105
all 6003
all 6004
+ 589 638
s 6006
* 6007 5
s 6008
= 1130 6009
imp 6010 89
all 6011
imp 6012 89
* 1 6009
+ 6014 1128
= 17 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6013 6020
imp 6021 89
imp 6022 89
imp 6005 6023
imp 6024 89
imp 6025 89
imp 252 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 5997 6034
all 6035
imp 1161 6036
all 6037
+ 596 0
= 174 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 1017
all 6044
all 6045
s 5481
+ 6047 1
+ 272 0
s 6049
* 6050 5
s 6051
= 6048 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 5481
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
imp 6065 89
imp 6046 6066
imp 6067 89
imp 6068 89
imp 252 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 3325 6077
all 6078
ind 1161
+ 767 0
= 174 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 1105
all 6086
all 6087
+ 589 0
s 6089
* 6090 5
s 6091
= 742 6092
imp 6093 89
all 6094
imp 6095 89
* 1 6092
+ 6097 117
= 17 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6096 6103
imp 6104 89
imp 6105 89
imp 6088 6106
imp 6107 89
imp 6108 89
imp 252 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
= 1 69
= 70 17
imp 3287 970
spec 972 117 1665
spec 6120 1 6121
mp 3325 6122 1665
subst 3563 1 51 6123 3565
spec 53 5 1665
subst 6119 51 1 6124 6125
refl 59
law 6127
subst 6118 59 5 6126 6128
imp 588 1105
all 6130
all 6131
= 4444 5725
imp 6133 89
all 6134
imp 6135 89
+ 5730 272
= 17 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6136 6142
imp 6143 89
imp 6144 89
imp 6132 6145
imp 6146 89
imp 6147 89
imp 252 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
+ 17 0
= 1 4410
add0 17
law 6159
refl 6157
law 6161
subst 6158 6157 17 6160 6162
subst 6156 17 6157 6163 1665
subst 6117 5 59 6129 6164
intro 6165
gen 6166
mp 6079 6080 6167
= 5 5486
imp 6169 89
imp 1269 6170
imp 6171 89
imp 6172 89
all 6173
imp 3732 1255
all 6175
all 6176
= 742 3741
imp 6178 89
all 6179
imp 6180 89
+ 3746 117
= 17 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6181 6187
imp 6188 89
imp 6189 89
imp 6177 6190
imp 6191 89
imp 6192 89
imp 252 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
= 5 3767
imp 6202 89
imp 2859 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6201 6208
imp 870 1728
all 6210
all 6211
imp 6212 986
imp 6213 89
imp 6214 89
imp 252 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
= 5 3869
imp 6224 89
imp 1624 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6223 6230
all 6231
spec 1058 132 1665
spec 6232 5 6233
spec 6209 1 6234
mp 5997 6235 1665
+ 800 1286
= 174 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 1255
all 6242
all 6243
+ 596 640
s 6245
* 6246 5
s 6247
= 4171 6248
imp 6249 89
all 6250
imp 6251 89
* 1 6248
+ 6253 4169
= 17 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6252 6259
imp 6260 89
imp 6261 89
imp 6244 6262
imp 6263 89
imp 6264 89
imp 252 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
+ 1239 2869
= 174 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 1728
all 6279
all 6280
s 5998
* 6282 5
s 6283
= 742 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 117
= 17 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
imp 6297 89
imp 6281 6298
imp 6299 89
imp 6300 89
imp 252 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
* 331 272
* 2539 589
= 6311 1
* 117 5486
* 132 927
= 6314 1418
subst 4954 5 5486 1665 4956
refl 6313
law 6317
subst 6315 5486 5 6316 6318
* 1 874
= 1 6314
= 6314 1
* 1048 272
* 5498 1
* 5 1418
= 6324 6325
spec 85 117 3879
spec 6326 272 6327
= 6311 3767
spec 4231 1 4232
refl 6310
law 6331
subst 6329 331 1048 6330 6332
= 1 6311
* 2539 1
* 132 59
= 6335 6336
spec 5525 1 5526
spec 6337 272 6338
subst 6334 6310 6313 6339 6332
subst 6322 6310 6323 6333 6340
subst 6322 6323 6320 6328 6341
subst 6321 6313 6320 6342 6318
subst 6312 6323 6320 6328 6333
subst 6312 6320 6313 6343 6344
subst 6312 6313 153 6319 6345
imp 588 1728
all 6347
all 6348
* 3924 800
s 6350
+ 6351 1
= 6352 5725
imp 6353 89
all 6354
imp 6355 89
+ 5730 6350
= 17 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
imp 6364 89
imp 6349 6365
imp 6366 89
imp 6367 89
imp 252 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
s 138
+ 132 173
s 2235
= 6379 1
+ 17 132
+ 51 6381
+ 272 376
= 1 6383
= 6383 1
+ 51 17
+ 132 6386
+ 272 4370
= 6388 1
+ 51 138
+ 51 2235
= 6391 309
+ 1 272
= 1334 6393
spec 15 132 1665
spec 6394 17 6395
refl 6390
law 6397
subst 6392 138 6381 6396 6398
+ 272 309
+ 51 1334
= 6400 6401
+ 589 8
+ 5 2547
= 6403 6404
all 6405
spec 34 132 1665
spec 6406 51 6407
spec 6402 17 6408
subst 6389 6390 6382 6399 6409
= 6383 1334
= 376 1
+ 17 51
+ 1 117
= 118 6414
spec 15 17 1665
spec 6415 51 6416
= 1 4405
= 4405 1
s 6157
= 4411 198
refl 6420
law 6422
subst 6421 6157 17 6160 6423
addS 17 0
law 6425
subst 6419 6420 173 6424 6426
refl 6413
law 6428
subst 6418 6413 173 6427 6429
subst 6412 6413 6386 6417 6430
refl 6378
law 6432
subst 6411 173 6386 6431 6433
subst 6385 6387 6382 6410 6434
subst 6384 6378 6382 6435 6433
+ 6381 51
+ 117 272
+ 6438 51
= 6439 1
+ 17 4372
+ 117 309
+ 51 118
= 6442 6443
+ 132 8
+ 5 133
= 6445 6446
all 6447
spec 34 17 1665
spec 6448 51 6449
spec 6444 132 6450
+ 17 4407
+ 272 51
+ 117 6453
= 6454 118
spec 6394 51 6395
refl 6452
law 6457
subst 6455 4407 4372 6456 6458
+ 6438 1
+ 117 1334
= 6460 6461
= 2340 6445
all 6463
spec 23 17 1665
spec 6464 132 6465
spec 6462 51 6466
subst 6440 6452 6441 6459 6467
subst 6440 6441 6382 6451 6468
s 6381
= 1 6439
+ 6381 0
s 6472
+ 6438 0
s 6474
= 6475 198
add0 6381
law 6477
refl 6473
law 6479
subst 6476 6472 6381 6478 6480
addS 6381 0
law 6482
subst 6440 6473 6470 6481 6483
refl 6437
law 6485
subst 6471 6437 6470 6484 6486
= 6379 198
refl 6377
law 6489
subst 6488 138 6381 6396 6490
subst 6380 6470 6437 6487 6491
subst 6380 6437 6382 6469 6492
subst 6380 6382 6378 6436 6493
+ 800 596
= 174 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 1255
all 6500
all 6501
+ 596 272
s 6503
* 6504 5
s 6505
= 5609 6506
imp 6507 89
all 6508
imp 6509 89
* 1 6506
+ 6511 2514
= 17 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6510 6517
imp 6518 89
imp 6519 89
imp 6502 6520
imp 6521 89
imp 6522 89
imp 252 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
+ 1239 767
= 174 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 1728
all 6537
all 6538
s 1120
* 6540 5
s 6541
= 742 6542
imp 6543 89
all 6544
imp 6545 89
* 1 6542
+ 6547 117
= 17 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6546 6553
imp 6554 89
imp 6555 89
imp 6539 6556
imp 6557 89
imp 6558 89
imp 252 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
s 6532
= 174 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 1728
all 6573
all 6574
s 6540
* 6576 5
s 6577
= 3738 6578
imp 6579 89
all 6580
imp 6581 89
* 1 6578
+ 6583 3736
= 17 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6582 6589
imp 6590 89
imp 6591 89
imp 6575 6592
imp 6593 89
imp 6594 89
imp 252 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6567 6603
imp 870 1610
all 6605
all 6606
= 3790 879
imp 6608 89
all 6609
imp 6610 89
+ 884 3788
= 17 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6611 6617
imp 6618 89
imp 6619 89
imp 6607 6620
imp 6621 89
imp 6622 89
imp 252 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 1849 6631
all 6632
spec 907 272 1665
spec 6633 138 6634
spec 6604 331 6635
= 5760 6542
imp 6637 89
all 6638
imp 6639 89
+ 6547 2526
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6648 89
imp 6539 6649
imp 6650 89
imp 6651 89
imp 252 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 2859 6660
spec 6661 1 1665
mp 1269 6662 1665
mp 6531 6636 6663
subst 6376 6377 6378 6494 6664
subst 6309 6310 153 6346 6665
intro 6666
mp 6169 1665 1665
intro 6668
intro 6669
mp 6171 1665 6670
intro 6671
dne 6672
mp 6169 6667 6673
intro 6674
mp 1269 1665 1665
intro 6676
intro 6677
mp 6171 1665 6678
intro 6679
dne 6680
mp 1269 6675 6681
intro 6682
mp 6172 6683 1665
mp 6273 1665 6684
intro 6685
gen 6686
mp 6174 6236 6687
intro 6688
dne 6689
intro 6690
gen 6691
intro 6692
gen 6693
mp 6038 6168 6694
intro 6695
gen 6696
gen 6697
gen 6698
mp 1166 5983 6699
intro 6700
imp 3732 1017
all 6702
all 6703
= 639 3741
imp 6705 89
all 6706
imp 6707 89
+ 3746 132
= 17 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6708 6714
imp 6715 89
imp 6716 89
imp 6704 6717
imp 6718 89
imp 6719 89
imp 252 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6704 6190
imp 6729 89
imp 6730 89
imp 252 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 109
imp 6728 6740
all 6741
all 6742
imp 1087 6743
all 6744
= 639 239
imp 6746 89
all 6747
imp 6748 89
+ 244 132
= 17 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
imp 6757 89
imp 3352 6758
imp 6759 89
imp 6760 89
imp 252 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 3352 958
imp 6770 89
imp 6771 89
imp 252 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 109
imp 6769 6781
all 6782
all 6783
ind 1087
imp 3325 970
spec 972 17 1665
spec 6786 1 6787
mp 6780 6788 1665
subst 3563 1 51 6789 3565
spec 6786 5 6787
mp 6769 6791 1665
subst 3561 51 1 6790 6792
intro 6793
intro 6794
gen 6795
gen 6796
mp 6784 6785 6797
= 17 4230
imp 6799 89
imp 3165 6800
imp 6801 89
imp 6802 89
all 6803
imp 3663 1105
all 6805
all 6806
imp 6807 3683
imp 6808 89
imp 6809 89
imp 252 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 1313 6170
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6818 6823
imp 870 1255
all 6825
all 6826
imp 6827 986
imp 6828 89
imp 6829 89
imp 252 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 1967 6203
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6838 6843
all 6844
spec 1058 117 1665
spec 6845 17 6846
spec 6824 5 6847
mp 6728 6848 1665
= 17 5486
imp 6850 89
imp 1313 6851
imp 6852 89
imp 6853 89
all 6854
= 639 3669
imp 6856 89
all 6857
imp 6858 89
+ 3674 132
= 17 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6859 6865
imp 6866 89
imp 6867 89
imp 6807 6868
imp 6869 89
imp 6870 89
imp 252 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 3608 1255
all 6880
all 6881
imp 6882 3628
imp 6883 89
imp 6884 89
imp 252 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 2896 6203
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6893 6898
spec 6232 117 6233
spec 6899 5 6900
mp 6879 6901 1665
= 117 17
* 17 589
= 6904 1
mp 6850 1665 1665
intro 6906
intro 6907
mp 6852 1665 6908
intro 6909
dne 6910
subst 1510 17 5486 6911 2322
= 6904 3767
imp 1285 4759
imp 6914 89
imp 6915 89
imp 252 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
= 4444 2871
imp 6925 89
all 6926
imp 6927 89
+ 2876 272
= 17 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6928 6934
imp 6935 89
imp 6936 89
imp 2868 6937
imp 6938 89
imp 6939 89
imp 252 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 2896 3561
imp 6948 6949
imp 2920 5677
imp 6951 89
imp 6952 89
imp 252 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 2948 109
imp 6961 6962
all 6963
spec 6964 5 1665
spec 6950 1 6965
= 117 273
imp 6967 89
imp 6924 6968
mp 6924 1665 1665
intro 6970
intro 6971
mp 6969 1665 6972
intro 6973
dne 6974
mp 6924 6966 6975
mp 1313 1665 1665
intro 6977
intro 6978
mp 6852 1665 6979
intro 6980
dne 6981
mp 1313 6976 6982
refl 273
law 6984
subst 6913 5 1 6983 6985
subst 6905 5486 17 6912 6986
mp 6967 1665 1665
intro 6988
intro 6989
mp 6969 1665 6990
intro 6991
dne 6992
subst 2453 273 17 6987 6993
mp 6903 1665 6994
intro 6995
gen 6996
mp 6855 6902 6997
intro 6998
dne 6999
mp 37 1665 7000
intro 7001
gen 7002
mp 6804 6849 7003
intro 7004
dne 7005
intro 7006
intro 7007
gen 7008
gen 7009
intro 7010
gen 7011
mp 6745 6798 7012
gen 7013
mp 1089 6701 7014
intro 7015
imp 6804 89
= 117 5486
imp 7018 89
imp 1313 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
* 640 17
s 7025
= 7 7026
imp 7027 89
all 7028
imp 7029 89
* 1 7026
+ 7031 5
= 117 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7030 7037
imp 7038 89
imp 7039 89
all 7040
= 272 264
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 262 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
all 7051
spec 413 5 1665
spec 7052 1 7053
spec 411 117 7054
= 132 3767
imp 7056 89
imp 2896 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
spec 7060 1 1665
= 132 245
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 243 7068
imp 7069 89
= 589 264
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 262 7075
imp 7076 89
= 589 1097
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 1096 7082
imp 7083 89
imp 7077 7084
imp 1170 7085
all 7086
all 7087
= 174 1175
imp 7089 89
all 7090
imp 7091 89
+ 1180 17
= 132 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7092 7098
imp 7099 89
imp 7100 89
imp 7088 7101
imp 7102 89
imp 7103 89
imp 7070 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
spec 1311 17 1665
= 237 3424
imp 7111 89
all 7112
imp 7113 89
* 1 3424
+ 7115 51
= 117 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7114 7121
imp 7122 89
* 276 132
s 7124
= 1004 7125
imp 7126 89
all 7127
imp 7128 89
* 1 7125
+ 7130 1002
= 272 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7129 7136
imp 7137 89
imp 824 7138
imp 1001 7139
all 7140
all 7141
imp 7142 7040
imp 7143 89
imp 7144 89
imp 7123 7145
imp 7146 89
spec 7107 5 1665
mp 7123 1665 1665
= 742 2869
imp 7150 89
all 7151
imp 7152 89
= 7 461
imp 7154 89
all 7155
imp 7156 89
* 1 461
+ 7158 5
= 589 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7157 7164
imp 7165 89
s 376
* 7167 272
s 7168
= 1092 7169
imp 7170 89
all 7171
imp 7172 89
* 1 7169
+ 7174 1090
= 589 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7173 7180
imp 7181 89
imp 7166 7182
imp 7153 7183
* 276 589
s 7185
= 1242 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 1240
= 596 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
imp 605 7199
imp 3608 7200
all 7201
spec 7202 5 1665
spec 7184 1 7203
= 1588 1286
imp 7205 89
all 7206
imp 7207 89
= 742 767
imp 7209 89
all 7210
imp 7211 89
= 1745 5
imp 7213 89
all 7214
imp 7215 89
imp 7216 3250
imp 7212 7217
= 639 17
imp 7219 89
all 7220
imp 7221 89
= 639 5
imp 7223 89
all 7224
imp 7225 89
imp 113 7226
imp 7222 7227
all 7228
spec 130 6 1665
spec 7229 589 7230
spec 7218 866 7231
mp 1001 7232 1665
spec 107 589 1665
mp 7208 7233 7234
mp 3732 7204 7235
mp 824 7236 1665
intro 7237
intro 7238
gen 7239
gen 7240
mp 7142 1665 7241
mp 7039 7242 1665
intro 7243
mp 7144 7149 7244
intro 7245
mp 7147 7148 7246
intro 7247
mp 7109 7110 7248
intro 7249
mp 1313 1665 7250
* 3739 17
s 7252
= 929 7253
imp 7254 89
all 7255
imp 7256 89
* 1 7253
+ 7258 927
= 117 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
= 639 7253
imp 7267 89
all 7268
imp 7269 89
+ 7258 132
= 117 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7270 7276
imp 7277 89
* 3667 117
s 7279
= 4444 7280
imp 7281 89
all 7282
imp 7283 89
* 1 7280
+ 7285 272
= 132 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7284 7291
imp 7292 89
= 7 7280
imp 7294 89
all 7295
imp 7296 89
+ 7285 5
= 132 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7297 7303
imp 7304 89
imp 7305 2453
imp 7293 7306
* 3612 132
s 7308
= 174 7309
imp 7310 89
all 7311
imp 7312 89
* 1 7309
+ 7314 17
= 272 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7313 7320
imp 7321 89
= 7 7309
imp 7323 89
all 7324
imp 7325 89
+ 7314 5
= 272 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 7334 109
imp 7322 7335
all 7336
= 174 461
imp 7338 89
all 7339
imp 7340 89
+ 7158 17
= 589 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7341 7347
imp 7348 89
imp 7166 109
imp 7349 7350
all 7351
all 7352
= 596 539
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 537 7358
imp 7359 89
= 596 694
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 693 7365
imp 7366 89
imp 7367 109
imp 7360 7368
all 7369
all 7370
all 7371
spec 707 17 1665
spec 7372 5 7373
spec 7353 638 7374
spec 7337 117 7375
spec 7307 5486 7376
mp 7278 7377 1665
= 4444 640
imp 7379 89
all 7380
imp 7381 89
= 4455 866
imp 7383 89
all 7384
imp 7385 89
* 866 117
s 7387
= 7 7388
imp 7389 89
all 7390
imp 7391 89
* 1 7388
+ 7393 5
= 132 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 7392 7399
imp 7400 89
= 837 7280
imp 7402 89
all 7403
imp 7404 89
+ 7285 835
= 132 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 7405 7411
imp 7412 89
imp 7401 7413
imp 7386 7414
imp 3732 7139
all 7416
spec 7417 132 1665
spec 7415 1 7418
spec 97 638 1665
mp 7382 7419 7420
mp 7039 7421 1665
mp 7266 7378 7422
mp 7018 7251 7423
intro 7424
mp 7021 7063 7425
intro 7426
mp 7062 1665 7427
intro 7428
gen 7429
mp 7041 7055 7430
intro 7431
dne 7432
intro 7433
mp 985 1665 1665
intro 7435
intro 7436
mp 987 1665 7437
intro 7438
dne 7439
mp 985 7434 7440
intro 7441
mp 873 1665 1665
intro 7443
intro 7444
mp 987 1665 7445
intro 7446
dne 7447
mp 873 7442 7448
intro 7449
mp 988 1665 1665
intro 7451
intro 7452
mp 990 1665 7453
intro 7454
dne 7455
mp 988 7450 7456
intro 7457
mp 252 1665 1665
intro 7459
intro 7460
mp 990 1665 7461
intro 7462
dne 7463
mp 252 7458 7464
intro 7465
mp 991 7466 1665
mp 7024 1665 7467
intro 7468
gen 7469
mp 993 1665 7470
intro 7471
dne 7472
mp 7017 1665 7473
intro 7474
gen 7475
mp 996 1665 7476
intro 7477
dne 7478
intro 7479
gen 7480
gen 7481
gen 7482
mp 1059 7016 7483
intro 7484
= 5 51
= 17 51
= 639 3424
imp 7488 89
all 7489
imp 7490 89
+ 7115 132
= 117 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 7491 7497
imp 7498 89
= 7 3424
imp 7500 89
all 7501
imp 7502 89
+ 7115 5
= 117 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
= 117 1
imp 7511 7512
imp 7499 7513
= 174 3499
imp 7515 89
all 7516
imp 7517 89
* 1 3499
+ 7519 17
= 132 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7518 7525
imp 7526 89
= 7 3499
imp 7528 89
all 7529
imp 7530 89
+ 7519 5
= 132 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7531 7537
imp 7538 89
imp 7539 109
imp 7527 7540
all 7541
= 589 539
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 537 7547
imp 7548 89
= 589 694
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 693 7554
imp 7555 89
imp 7556 109
imp 7549 7557
all 7558
all 7559
all 7560
spec 707 5 1665
spec 7561 1 7562
spec 705 0 7563
spec 7542 17 7564
spec 7514 51 7565
mp 957 7566 1665
mp 252 7567 1665
intro 7568
mp 957 1665 1665
intro 7570
intro 7571
mp 959 1665 7572
intro 7573
dne 7574
mp 957 7569 7575
intro 7576
mp 945 1665 1665
intro 7578
intro 7579
mp 959 1665 7580
intro 7581
dne 7582
mp 945 7577 7583
intro 7584
mp 960 1665 1665
intro 7586
intro 7587
mp 962 1665 7588
intro 7589
dne 7590
mp 960 7585 7591
intro 7592
mp 962 1665 7461
intro 7594
dne 7595
mp 252 7593 7596
intro 7597
mp 963 7598 1665
mp 7487 1665 7599
intro 7600
gen 7601
mp 965 1665 7602
intro 7603
dne 7604
mp 7486 1665 7605
intro 7606
gen 7607
mp 968 1665 7608
intro 7609
dne 7610
intro 7611
gen 7612
gen 7613
mp 973 7485 7614
intro 7615
= 6336 17
spec 2308 59 1665
* 272 69
= 7619 1
* 2504 5
= 7621 1
= 7621 64
refl 6335
law 7624
subst 7623 2539 117 1665 7625
subst 7622 331 17 1665 7626
= 1 7621
* 2504 1
* 272 70
= 7629 7630
* 2552 1
* 589 59
= 7632 7633
all 7634
spec 86 132 1665
spec 7635 5 7636
spec 7631 1 7637
subst 7628 6335 6336 7638 7625
subst 7620 6335 17 7627 7639
mp 7617 7618 7640
intro 7641
mp 2310 1665 7642
intro 7643
gen 7644
mp 334 1665 7645
intro 7646
dne 7647
mp 2303 1665 7648
intro 7649
gen 7650
mp 334 1665 7651
intro 7652
dne 7653
intro 7654
intro 7655
gen 7656
gen 7657
gen 7658
mp 926 7616 7659
intro 7660
imp 997 89
all 7662
imp 7663 89
imp 911 7664
all 7665
imp 969 89
all 7667
imp 7668 89
ind 911
spec 7667 51 1665
spec 307 1 1665
mp 307 7671 7672
intro 7673
mp 7669 7670 7674
imp 6739 89
all 7676
imp 7677 89
spec 7676 1369 1665
* 117 589
s 7680
+ 7681 1
= 7682 3741
imp 7683 89
all 7684
imp 7685 89
+ 3746 7680
= 17 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7694 89
imp 6704 7695
imp 7696 89
imp 7697 89
imp 252 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 1047 7706
* 117 596
s 7708
+ 7709 1
= 7710 879
imp 7711 89
all 7712
imp 7713 89
+ 884 7708
= 17 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7714 7720
imp 7721 89
imp 7722 89
imp 5986 7723
imp 7724 89
imp 7725 89
imp 252 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 1119 7734
all 7735
spec 907 17 1665
spec 7736 5 7737
spec 7707 1 7738
mp 865 7739 1665
mp 904 7679 7740
intro 7741
mp 7678 1665 7742
intro 7743
gen 7744
mp 910 1665 7745
intro 7746
dne 7747
intro 7748
gen 7749
mp 7666 7675 7750
gen 7751
mp 913 7661 7752
intro 7753
* 132 589
s 7755
+ 7756 1
= 7757 3741
imp 7758 89
all 7759
imp 7760 89
+ 3746 7755
= 17 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7761 7767
imp 7768 89
imp 7769 89
imp 6704 7770
imp 7771 89
imp 7772 89
imp 252 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
* 272 596
s 7782
+ 7783 1
= 7784 3669
imp 7785 89
all 7786
imp 7787 89
+ 3674 7782
= 17 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7788 7794
imp 7795 89
imp 7796 89
imp 6807 7797
imp 7798 89
imp 7799 89
imp 252 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
= 7 458
imp 7809 89
all 7810
imp 7811 89
* 1 458
+ 7813 5
= 589 7814
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7812 7819
imp 7820 89
imp 7821 271
imp 3663 7822
all 7823
all 7824
imp 7825 89
imp 7796 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 605 271
imp 3608 7834
all 7835
all 7836
imp 7837 89
imp 3627 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
= 800 769
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 766 7851
imp 7852 89
imp 7853 271
imp 760 7854
all 7855
all 7856
imp 7857 89
imp 756 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
all 7866
all 7867
spec 792 5 1665
spec 7868 1 7869
spec 790 376 7870
spec 7846 4223 7871
* 589 767
s 7873
+ 7874 1
= 7875 3614
imp 7876 89
all 7877
imp 7878 89
+ 3619 7873
= 17 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7879 7885
imp 7886 89
imp 7887 89
imp 6882 7888
imp 7889 89
imp 7890 89
imp 252 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 5079 1728
all 7900
all 7901
* 596 800
s 7903
+ 7904 1
= 7905 5085
imp 7906 89
all 7907
imp 7908 89
+ 5090 7903
= 17 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7909 7915
imp 7916 89
imp 7917 89
imp 7902 7918
imp 7919 89
imp 7920 89
imp 252 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
= 117 245
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 243 7934
imp 7935 89
= 272 1247
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 1246 7941
imp 7942 89
imp 7048 7943
imp 3608 7944
all 7945
all 7946
= 117 7880
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7879 7952
imp 7953 89
imp 7954 89
imp 7947 7955
imp 7956 89
imp 7957 89
imp 7936 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
spec 7927 5 1665
spec 7961 1 1665
= 237 3499
imp 7966 89
all 7967
imp 7968 89
+ 7519 51
= 132 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7969 7975
imp 7976 89
= 309 866
imp 7978 89
all 7979
imp 7980 89
= 309 1286
imp 7982 89
all 7983
imp 7984 89
* 51 132
s 7986
= 7 7987
imp 7988 89
all 7989
imp 7990 89
* 1 7987
+ 7992 5
= 272 7993
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7991 7998
imp 7999 89
imp 8000 7511
imp 7985 8001
spec 7824 0 1665
spec 8002 51 8003
spec 313 272 1665
mp 7981 8004 8005
mp 7977 8006 1665
mp 252 1665 8007
= 5 596
imp 8009 89
* 276 272
s 8011
= 1092 8012
imp 8013 89
all 8014
imp 8015 89
* 1 8012
+ 8017 1090
= 589 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8016 8023
imp 8024 89
+ 276 1
= 8026 2869
imp 8027 89
all 8028
imp 8029 89
+ 7167 1
= 8031 2921
imp 8032 89
all 8033
imp 8034 89
* 7167 589
s 8036
= 7 8037
imp 8038 89
all 8039
imp 8040 89
* 1 8037
+ 8042 5
= 596 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8041 8048
imp 8049 89
* 7167 132
s 8051
= 7 8052
imp 8053 89
all 8054
imp 8055 89
* 1 8052
+ 8057 5
= 272 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8056 8063
imp 8064 89
imp 8050 8065
imp 8035 8066
* 1 767
imp 776 7821
imp 5079 8069
all 8070
spec 8071 6 1665
spec 8067 8068 8072
= 8031 6
imp 8074 89
all 8075
imp 8076 89
imp 3250 8077
spec 180 6 1665
spec 8078 596 8079
mp 1170 8080 1665
mp 8030 8073 8081
= 742 800
imp 8083 89
all 8084
imp 8085 89
* 376 589
s 8087
= 7 8088
imp 8089 89
all 8090
imp 8091 89
* 1 8088
+ 8093 5
= 596 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8092 8099
imp 8100 89
= 1242 8037
imp 8102 89
all 8103
imp 8104 89
+ 8042 1240
= 596 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8105 8111
imp 8112 89
imp 8101 8113
imp 8086 8114
* 276 596
s 8116
= 1715 8117
imp 8118 89
all 8119
imp 8120 89
* 1 8117
+ 8122 1713
= 767 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
imp 776 8130
imp 2865 8131
all 8132
spec 8133 5 1665
spec 8115 1 8134
mp 1170 8135 1665
all 8071
imp 5119 810
all 8138
all 8139
= 742 2921
imp 8141 89
all 8142
imp 8143 89
imp 701 8101
imp 8144 8145
imp 8140 8146
s 1594
= 174 8148
imp 8149 89
all 8150
imp 8151 89
* 173 800
s 8153
= 7 8154
imp 8155 89
all 8156
imp 8157 89
* 1 8154
+ 8159 5
= 1239 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8158 8165
imp 8166 89
imp 8167 776
imp 8152 8168
all 8169
all 8170
imp 7821 776
imp 5079 8172
imp 8171 8173
all 8174
* 173 1239
s 8176
= 7 8177
imp 8178 89
all 8179
imp 8180 89
* 1 8177
+ 8182 5
= 1712 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8181 8188
imp 8189 89
imp 8190 809
imp 588 8191
all 8192
all 8193
imp 605 809
imp 817 8195
imp 8194 8196
all 8197
all 8198
* 173 1712
s 8200
= 7 8201
imp 8202 89
all 8203
imp 8204 89
* 1 8201
+ 8206 5
= 1594 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8205 8212
imp 8213 89
= 1239 598
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 595 8219
imp 8220 89
imp 8214 8221
imp 588 8222
all 8223
all 8224
= 767 720
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 718 8230
imp 8231 89
imp 8232 8167
imp 817 8233
imp 8225 8234
all 8235
all 8236
all 8237
* 173 1594
s 8239
= 7 8240
imp 8241 89
all 8242
imp 8243 89
* 1 8240
+ 8245 5
= 1753 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8244 8251
imp 8252 89
imp 8253 605
imp 588 8254
all 8255
all 8256
imp 824 8190
imp 817 8258
imp 8257 8259
all 8260
all 8261
all 8262
all 8263
= 1858 802
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 799 8269
imp 8270 89
imp 8271 605
imp 588 8272
all 8273
all 8274
= 1594 598
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 595 8280
imp 8281 89
imp 824 8282
imp 817 8283
imp 8275 8284
all 8285
all 8286
all 8287
all 8288
all 8289
spec 833 272 1665
spec 8290 132 8291
spec 8264 117 8292
spec 8238 17 8293
spec 8199 1286 8294
spec 8175 5 8295
spec 8147 1 8296
mp 8137 8297 1665
mp 3663 8298 1665
mp 271 8299 1665
mp 7821 8136 8300
mp 8025 8082 8301
intro 8302
= 25 767
imp 8304 89
all 8305
imp 8306 89
imp 3561 89
imp 8308 3250
imp 126 8309
spec 215 5 1665
spec 8310 596 8311
spec 4125 596 4126
mp 3663 8313 1665
mp 8307 8312 8314
mp 8010 8315 1665
mp 1170 8303 8316
mp 1104 1665 8317
intro 8318
* 17 1239
s 8320
+ 8321 1
s 6
* 8323 132
s 8324
= 8322 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 8320
= 272 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
subst 4954 5 596 1665 4956
* 5123 132
s 8340
= 1242 8341
imp 8342 89
all 8343
imp 8344 89
* 1 8341
+ 8346 1240
= 272 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
* 2869 117
s 8355
= 7 8356
imp 8357 89
all 8358
imp 8359 89
* 1 8356
+ 8361 5
= 132 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
= 4469 8356
imp 8370 89
all 8371
imp 8372 89
+ 8361 596
= 132 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8373 8379
imp 8380 89
+ 2869 1
* 2921 132
s 8383
= 8382 8384
imp 8385 89
all 8386
imp 8387 89
* 1 8384
+ 8389 767
= 272 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 8388 8395
imp 8396 89
= 7 8384
imp 8398 89
all 8399
imp 8400 89
+ 8389 5
= 272 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8401 8407
imp 8408 89
= 596 1
imp 8409 8410
imp 8397 8411
* 2974 272
s 8413
= 174 8414
imp 8415 89
all 8416
imp 8417 89
* 1 8414
+ 8419 17
= 589 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8418 8425
imp 8426 89
= 7 8414
imp 8428 89
all 8429
imp 8430 89
+ 8419 5
= 589 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8431 8437
imp 8438 89
imp 8439 109
imp 8427 8440
all 8441
= 174 8088
imp 8443 89
all 8444
imp 8445 89
+ 8093 17
= 596 8447
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 8446 8452
imp 8453 89
imp 8101 109
imp 8454 8455
all 8456
all 8457
= 767 539
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 537 8463
imp 8464 89
= 767 694
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 693 8470
imp 8471 89
imp 8472 109
imp 8465 8473
all 8474
all 8475
all 8476
spec 707 117 1665
spec 8477 17 8478
spec 8458 596 8479
spec 8442 589 8480
spec 8412 1 8481
* 2869 272
s 8483
= 4469 8484
imp 8485 89
all 8486
imp 8487 89
* 1 8484
+ 8489 596
= 589 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8488 8495
imp 8496 89
= 8382 2869
imp 8498 89
all 8499
imp 8500 89
+ 2921 1
= 8502 2921
imp 8503 89
all 8504
imp 8505 89
* 2921 589
s 8507
= 7 8508
imp 8509 89
all 8510
imp 8511 89
* 1 8508
+ 8513 5
= 596 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8512 8519
imp 8520 89
imp 8521 8409
imp 8506 8522
spec 8071 596 1665
spec 8523 589 8524
spec 97 1286 1665
mp 8501 8525 8526
mp 8497 8527 1665
mp 8381 8482 8528
= 174 502
imp 8530 89
all 8531
imp 8532 89
* 1 502
+ 8534 17
= 272 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8533 8540
imp 8541 89
subst 8542 5 596 1665 1665
mp 8369 8529 8543
subst 8354 589 1 8544 1665
subst 8338 596 5 8339 8545
mp 1104 1665 8546
intro 8547
mp 8010 8319 8548
intro 8549
dne 8550
intro 8551
intro 8552
gen 8553
gen 8554
mp 6807 1665 8555
mp 7796 8556 1665
intro 8557
mp 7799 8008 8558
intro 8559
mp 7802 7965 8560
intro 8561
mp 7963 7964 8562
intro 8563
intro 8564
mp 7825 1665 1665
intro 8566
intro 8567
mp 7827 1665 8568
intro 8569
dne 8570
mp 7825 8565 8571
intro 8572
mp 7796 1665 1665
intro 8574
intro 8575
mp 7827 1665 8576
intro 8577
dne 8578
mp 7796 8573 8579
intro 8580
mp 7828 8581 1665
mp 7929 1665 8582
intro 8583
gen 8584
mp 7830 1665 8585
intro 8586
dne 8587
mp 7899 1665 8588
intro 8589
gen 8590
mp 7833 7872 8591
intro 8592
dne 8593
intro 8594
mp 756 1665 1665
intro 8596
intro 8597
mp 855 1665 8598
intro 8599
dne 8600
mp 756 8595 8601
intro 8602
mp 853 1665 1665
intro 8604
intro 8605
mp 855 1665 8606
intro 8607
dne 8608
mp 853 8603 8609
intro 8610
mp 856 1665 1665
intro 8612
intro 8613
mp 858 1665 8614
intro 8615
dne 8616
mp 856 8611 8617
intro 8618
mp 858 1665 7461
intro 8620
dne 8621
mp 252 8619 8622
intro 8623
mp 859 8624 1665
mp 7808 1665 8625
intro 8626
gen 8627
mp 861 1665 8628
intro 8629
dne 8630
mp 7781 1665 8631
intro 8632
gen 8633
mp 864 1665 8634
intro 8635
dne 8636
intro 8637
gen 8638
gen 8639
gen 8640
mp 908 7754 8641
intro 8642
* 376 596
s 8644
= 7 8645
imp 8646 89
all 8647
imp 8648 89
* 1 8645
+ 8650 5
= 767 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8649 8656
imp 8657 89
imp 8658 89
all 8659
imp 809 89
all 8661
imp 8662 89
= 1239 264
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 262 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
all 8673
spec 413 589 1665
spec 8674 272 8675
spec 8663 5 8676
= 174 8645
imp 8678 89
all 8679
imp 8680 89
+ 8650 17
= 767 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 8681 8687
imp 8688 89
* 638 767
s 8690
= 7 8691
imp 8692 89
all 8693
imp 8694 89
* 1 8691
+ 8696 5
= 800 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8695 8702
imp 8703 89
* 638 589
s 8705
= 174 8706
imp 8707 89
all 8708
imp 8709 89
* 1 8706
+ 8711 17
= 596 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
= 7 8706
imp 8720 89
all 8721
imp 8722 89
+ 8711 5
= 596 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8723 8729
imp 8730 89
imp 8731 109
imp 8719 8732
* 640 596
s 8734
= 174 8735
imp 8736 89
all 8737
imp 8738 89
* 1 8735
+ 8740 17
= 767 8741
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 8739 8746
imp 8747 89
= 7 8735
imp 8749 89
all 8750
imp 8751 89
+ 8740 5
= 767 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8752 8758
imp 8759 89
imp 8760 109
imp 8748 8761
all 8762
* 376 767
s 8764
= 174 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 17
= 800 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
= 7 8765
imp 8779 89
all 8780
imp 8781 89
+ 8770 5
= 800 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8782 8788
imp 8789 89
imp 8790 109
imp 8778 8791
all 8792
all 8793
= 1239 539
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 537 8799
imp 8800 89
= 1239 694
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 693 8806
imp 8807 89
imp 8808 109
imp 8801 8809
all 8810
all 8811
all 8812
spec 707 272 1665
spec 8813 132 8814
spec 8794 17 8815
spec 8763 1 8816
spec 8733 5 8817
= 742 132
imp 8819 89
all 8820
imp 8821 89
= 639 272
imp 8823 89
all 8824
imp 8825 89
imp 8704 8731
imp 8826 8827
imp 760 8168
all 8829
spec 8830 17 1665
spec 8828 1 8831
mp 8822 8832 1665
mp 8658 8833 1665
mp 7166 8818 8834
mp 7349 8835 1665
subst 8704 1 5 8836 1665
mp 8689 1665 8837
intro 8838
gen 8839
mp 8660 8677 8840
intro 8841
dne 8842
intro 8843
intro 8844
intro 8845
gen 8846
gen 8847
gen 8848
gen 8849
gen 8850
gen 8851
gen 8852
mp 834 8643 8853
intro 8854
imp 441 361
imp 322 8856
all 8857
+ 272 17
+ 8859 1
= 8860 5
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8858 8865
imp 8866 89
imp 8867 89
imp 322 8868
imp 8869 89
imp 8870 89
all 8871
+ 589 117
+ 8873 1
= 8874 5
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 364 8879
imp 8880 89
imp 8881 89
imp 322 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
spec 374 118 1665
spec 8887 5 8888
imp 809 271
imp 1001 8890
all 8891
all 8892
imp 8893 89
imp 1071 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 776 727
imp 760 8903
all 8904
all 8905
imp 8906 89
all 8907
= 8 272
imp 8909 89
all 8910
imp 8911 89
imp 8912 361
imp 322 8913
all 8914
= 2547 5
imp 8916 89
all 8917
imp 8918 89
imp 809 727
imp 1001 8920
all 8921
all 8922
imp 8923 89
all 8924
imp 8925 89
imp 8919 8926
imp 8915 8927
imp 322 8928
imp 8167 727
imp 588 8930
all 8931
all 8932
imp 8933 89
all 8934
imp 8935 89
imp 5189 8936
imp 364 8937
imp 322 8938
all 8939
= 1712 598
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 595 8945
imp 8946 89
imp 8947 727
imp 588 8948
all 8949
all 8950
imp 8951 89
all 8952
imp 8953 89
imp 7216 8954
imp 364 8955
imp 322 8956
all 8957
all 8958
spec 740 132 1665
spec 8959 117 8960
spec 8940 17 8961
spec 8929 1 8962
mp 322 8963 1665
mp 8858 8964 1665
= 1334 8859
imp 8966 89
all 8967
imp 8968 89
= 2547 8873
imp 8970 89
all 8971
imp 8972 89
imp 8878 8919
imp 8973 8974
imp 113 5189
imp 3007 8976
all 8977
spec 130 132 1665
spec 8978 2339 8979
spec 8975 1 8980
= 2339 2339
spec 8967 5 1665
refl 2339
law 8984
mp 8982 8983 8985
intro 8986
mp 8969 8981 8987
mp 8864 8988 1665
mp 2432 8965 8989
= 4444 1175
imp 8991 89
all 8992
imp 8993 89
+ 1180 272
= 17 8995
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 8994 9000
imp 9001 89
imp 8167 271
imp 1170 9003
all 9004
all 9005
imp 9006 89
imp 9002 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
s 4153
= 639 9016
imp 9017 89
all 9018
imp 9019 89
* 1 9016
+ 9021 132
= 5 9022
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 9020 9027
imp 9028 89
= 132 7814
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 7812 9034
imp 9035 89
= 117 7814
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 7812 9041
imp 9042 89
imp 9036 9043
imp 1001 9044
all 9045
all 9046
imp 9047 89
imp 9029 9048
imp 9049 89
imp 9050 89
all 9051
imp 8912 493
imp 322 9053
all 9054
= 8 589
imp 9056 89
all 9057
imp 9058 89
imp 9059 574
imp 322 9060
all 9061
* 866 132
s 9063
= 174 9064
imp 9065 89
all 9066
imp 9067 89
* 1 9064
+ 9069 17
= 5 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9068 9075
imp 9076 89
= 272 598
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 595 9082
imp 9083 89
imp 9084 612
imp 1170 9085
all 9086
all 9087
imp 9088 89
imp 9077 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 357 9094
imp 9062 9095
imp 570 9096
imp 357 445
imp 322 9098
all 9099
= 5 7342
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 7341 9105
imp 9106 89
= 589 769
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 766 9112
imp 9113 89
= 117 769
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 766 9119
imp 9120 89
imp 9114 9121
imp 588 9122
all 9123
all 9124
imp 9125 89
imp 9107 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 441 9131
imp 9100 9132
imp 437 9133
all 9134
spec 628 1 1665
spec 627 5 9136
spec 9135 117 9137
spec 9097 17 9138
mp 318 9139 1665
mp 9055 9140 1665
= 8874 17
imp 9142 89
all 9143
imp 9144 89
= 118 8873
imp 9146 89
all 9147
imp 9148 89
+ 596 132
= 133 9150
imp 9151 89
all 9152
imp 9153 89
+ 9150 1
= 9155 5
imp 9156 89
all 9157
imp 9158 89
imp 9159 712
imp 9154 9160
imp 113 2432
imp 2359 9162
all 9163
spec 130 17 1665
spec 9164 8859 9165
spec 9161 5 9166
+ 17 272
= 9168 8859
spec 9147 272 1665
spec 6415 272 6416
mp 9169 9170 9171
intro 9172
mp 9149 9167 9173
mp 9145 9174 1665
mp 122 9141 9175
= 4455 1288
imp 9177 89
all 9178
imp 9179 89
+ 1293 589
= 17 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 9180 9186
imp 9187 89
imp 8190 271
imp 1282 9189
all 9190
all 9191
imp 9192 89
imp 9188 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
spec 9199 1 1665
imp 809 9043
imp 1001 9203
all 9204
all 9205
imp 9206 89
imp 9029 9207
imp 9208 89
spec 9010 17 1665
mp 9029 1665 1665
= 272 8094
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 8092 9216
imp 9217 89
= 132 8094
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 8092 9223
imp 9224 89
imp 9218 9225
imp 7212 9226
= 272 769
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 766 9232
imp 9233 89
imp 9114 9234
imp 1282 9235
all 9236
spec 9237 5 1665
spec 9227 1 9238
mp 1001 9239 1665
* 376 800
s 9241
= 7 9242
imp 9243 89
all 9244
imp 9245 89
* 1 9242
+ 9247 5
= 1239 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9246 9253
imp 9254 89
imp 9255 9218
imp 7212 9256
imp 8190 9114
imp 1282 9258
all 9259
spec 9260 5 1665
spec 9257 1 9261
mp 1001 9262 1665
mp 809 9263 1665
mp 9036 9240 9264
intro 9265
intro 9266
gen 9267
gen 9268
mp 9206 9211 9269
intro 9270
mp 9209 9210 9271
intro 9272
mp 9012 9202 9273
intro 9274
intro 9275
mp 9047 1665 1665
intro 9277
intro 9278
mp 9049 1665 9279
intro 9280
dne 9281
mp 9047 9276 9282
intro 9283
intro 9211
intro 9285
mp 9049 1665 9286
intro 9287
dne 9288
mp 9029 9284 9289
intro 9290
mp 9050 9291 1665
mp 9201 1665 9292
intro 9293
gen 9294
mp 9052 9176 9295
intro 9296
dne 9297
mp 9015 1665 9298
intro 9299
gen 9300
mp 8908 8990 9301
intro 9302
dne 9303
intro 9304
mp 8864 1665 1665
intro 9306
intro 9307
mp 8866 1665 9308
intro 9309
dne 9310
mp 8864 9305 9311
intro 9312
mp 8858 1665 1665
intro 9314
intro 9315
mp 8866 1665 9316
intro 9317
dne 9318
mp 8858 9313 9319
intro 9320
mp 8867 1665 1665
intro 9322
intro 9323
mp 8869 1665 9324
intro 9325
dne 9326
mp 8867 9321 9327
intro 9328
mp 322 1665 1665
intro 9330
intro 9331
mp 8869 1665 9332
intro 9333
dne 9334
mp 322 9329 9335
intro 9336
mp 8870 9337 1665
mp 8902 1665 9338
intro 9339
gen 9340
mp 8872 8889 9341
intro 9342
dne 9343
gen 9344
gen 9345
gen 9346
gen 9347
mp 793 8855 9348
intro 9349
= 174 132
imp 9351 89
all 9352
imp 9353 89
imp 776 9043
imp 9354 9355
all 9356
all 9357
imp 9358 89
all 9359
imp 9360 89
imp 357 9361
all 9362
= 25 17
imp 9364 89
all 9365
imp 9366 89
spec 9362 5 1665
spec 97 5 1665
mp 9367 9368 9369
intro 9370
= 174 638
imp 9372 89
all 9373
imp 9374 89
imp 9375 9355
all 9376
all 9377
imp 9378 89
all 9379
imp 9380 89
imp 500 9381
imp 9362 9382
all 9383
= 2 17
imp 9385 89
all 9386
imp 9387 89
imp 256 728
all 9389
all 9390
imp 9391 89
all 9392
imp 9393 89
imp 9388 9394
ind 9362
= 0 264
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 262 9401
imp 9402 89
imp 7821 9403
imp 256 9404
all 9405
all 9406
spec 9392 0 1665
= 174 17
imp 9409 89
all 9410
imp 9411 89
spec 186 5 1665
= 742 0
imp 9414 89
all 9415
imp 9416 89
imp 102 3250
imp 9417 9418
spec 7229 0 7230
spec 9419 5 9420
mp 256 9421 1665
spec 102 5 1665
mp 9388 9422 9423
mp 9412 9413 9424
intro 9425
dne 9426
intro 9427
intro 9428
gen 9429
gen 9430
mp 9407 9408 9431
intro 9432
intro 9433
mp 9395 9396 9434
mp 357 1665 1665
= 174 640
imp 9437 89
all 9438
imp 9439 89
imp 809 612
imp 9440 9441
all 9442
all 9443
imp 9444 89
all 9445
imp 9446 89
imp 8101 89
all 9448
imp 776 89
all 9450
imp 9451 89
= 800 264
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 262 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
all 9462
spec 413 272 1665
spec 9463 132 9464
spec 9452 5 9465
imp 8167 9121
imp 870 9467
all 9468
all 9469
imp 9470 89
all 9471
imp 9472 89
* 638 272
s 9474
= 174 9475
imp 9476 89
all 9477
imp 9478 89
* 1 9475
+ 9480 17
= 5 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9479 9486
imp 9487 89
imp 9234 9121
imp 760 9489
all 9490
all 9491
imp 9492 89
imp 9488 9493
imp 9494 89
imp 9495 89
all 9496
= 309 272
imp 9498 89
all 9499
imp 9500 89
imp 8912 1689
imp 322 9502
all 9503
* 640 589
s 9505
= 174 9506
imp 9507 89
all 9508
imp 9509 89
* 1 9506
+ 9511 17
= 5 9512
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 9510 9517
imp 9518 89
= 589 802
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 799 9524
imp 9525 89
= 117 802
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 799 9531
imp 9532 89
imp 9526 9533
imp 1001 9534
all 9535
all 9536
imp 9537 89
imp 9519 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 8912 9543
imp 9504 9544
imp 9501 9545
= 309 589
imp 9547 89
all 9548
imp 9549 89
imp 357 1704
imp 322 9551
all 9552
= 5 8682
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 8681 9558
imp 9559 89
= 596 8160
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 8158 9565
imp 9566 89
= 117 8160
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 8158 9572
imp 9573 89
imp 9567 9574
imp 588 9575
all 9576
all 9577
imp 9578 89
imp 9560 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9059 9584
imp 9553 9585
imp 9550 9586
all 9587
= 767 598
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 595 9593
imp 9594 89
imp 9595 612
imp 588 9596
all 9597
all 9598
imp 9599 89
imp 584 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 357 9605
imp 577 9606
imp 570 9607
all 9608
all 9609
spec 628 5 1665
spec 9610 117 9611
spec 9588 17 9612
spec 9546 1 9613
mp 437 9614 1665
= 8 596
imp 9616 89
all 9617
imp 9618 89
imp 9619 1689
imp 322 9620
spec 9621 1 1665
mp 322 9622 1665
= 133 589
imp 9624 89
all 9625
imp 9626 89
= 25 272
imp 9628 89
all 9629
imp 9630 89
imp 2432 113
imp 9631 9632
spec 130 1 1665
spec 129 117 9634
spec 9633 272 9635
mp 441 9636 1665
mp 9627 9637 1665
mp 9059 9623 9638
intro 9639
intro 9640
gen 9641
mp 448 9615 9642
= 1588 132
imp 9644 89
all 9645
imp 9646 89
imp 7216 113
imp 8307 9648
spec 129 589 9634
spec 9649 117 9650
* 638 596
s 9652
= 7 9653
imp 9654 89
all 9655
imp 9656 89
* 1 9653
+ 9658 5
= 767 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9657 9664
imp 9665 89
= 8 767
imp 9667 89
all 9668
imp 9669 89
imp 9666 9670
= 8 800
imp 9672 89
all 9673
imp 9674 89
imp 809 9675
all 9676
= 8 1239
imp 9678 89
all 9679
imp 9680 89
imp 8670 9681
all 9682
all 9683
spec 633 589 1665
spec 9684 272 9685
spec 9677 17 9686
spec 9671 1 9687
mp 8101 9688 1665
mp 9619 9651 9689
mp 9647 9690 1665
mp 441 9643 9691
imp 8190 9533
imp 3732 9693
all 9694
all 9695
imp 9696 89
all 9697
imp 9698 89
spec 9697 1 1665
= 5 272
imp 9701 89
= 742 596
imp 9703 89
all 9704
imp 9705 89
= 589 8783
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
imp 8782 9711
imp 9712 89
= 132 8783
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 8782 9718
imp 9719 89
imp 9713 9720
imp 9706 9721
= 272 8160
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 8158 9727
imp 9728 89
imp 9567 9729
imp 1170 9730
all 9731
spec 9732 5 1665
spec 9722 1 9733
mp 760 9734 1665
* 376 1239
s 9736
= 7 9737
imp 9738 89
all 9739
imp 9740 89
* 1 9737
+ 9742 5
= 1712 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9741 9748
imp 9749 89
imp 9750 9713
imp 9706 9751
imp 8214 9567
imp 1170 9753
all 9754
spec 9755 5 1665
spec 9752 1 9756
mp 760 9757 1665
mp 8167 9758 1665
mp 9234 9735 9759
intro 9760
= 25 589
imp 9762 89
all 9763
imp 9764 89
spec 8310 272 8311
spec 4125 272 4126
mp 870 9767 1665
mp 9765 9766 9768
mp 9702 9769 1665
mp 760 9761 9770
mp 9121 1665 9771
intro 9772
* 6 767
s 9774
= 174 9775
imp 9776 89
all 9777
imp 9778 89
* 1 9775
+ 9780 17
= 132 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9779 9786
imp 9787 89
subst 4954 5 272 1665 4956
* 866 800
s 9790
= 7 9791
imp 9792 89
all 9793
imp 9794 89
* 1 9791
+ 9796 5
= 1239 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 9795 9802
imp 9803 89
* 1286 767
s 9805
= 7 9806
imp 9807 89
all 9808
imp 9809 89
* 1 9806
+ 9811 5
= 132 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9810 9817
imp 9818 89
= 639 9791
imp 9820 89
all 9821
imp 9822 89
+ 9796 132
= 1239 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9823 9829
imp 9830 89
* 1286 1239
s 9832
= 4444 9833
imp 9834 89
all 9835
imp 9836 89
* 1 9833
+ 9838 272
= 1712 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9837 9844
imp 9845 89
= 7 9833
imp 9847 89
all 9848
imp 9849 89
+ 9838 5
= 1712 9851
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
imp 9850 9856
imp 9857 89
imp 9858 2453
imp 9846 9859
* 2869 1712
s 9861
= 174 9862
imp 9863 89
all 9864
imp 9865 89
* 1 9862
+ 9867 17
= 1594 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 9866 9873
imp 9874 89
= 7 9862
imp 9876 89
all 9877
imp 9878 89
+ 9867 5
= 1594 9880
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 9879 9885
imp 9886 89
imp 9887 109
imp 9875 9888
all 9889
* 376 1594
s 9891
= 174 9892
imp 9893 89
all 9894
imp 9895 89
* 1 9892
+ 9897 17
= 1753 9898
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 9896 9903
imp 9904 89
= 7 9892
imp 9906 89
all 9907
imp 9908 89
+ 9897 5
= 1753 9910
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9909 9915
imp 9916 89
imp 9917 109
imp 9905 9918
all 9919
all 9920
= 1858 539
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 537 9926
imp 9927 89
= 1858 694
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 693 9933
imp 9934 89
imp 9935 109
imp 9928 9936
all 9937
all 9938
all 9939
spec 707 800 1665
spec 9940 767 9941
spec 9921 272 9942
spec 9890 117 9943
spec 9860 1 9944
mp 9831 9945 1665
mp 9804 9946 1665
subst 9819 117 1 9947 1665
intro 9948
* 6 1239
s 9950
= 174 9951
imp 9952 89
all 9953
imp 9954 89
* 1 9951
+ 9956 17
= 1712 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9955 9962
imp 9963 89
refl 272
law 9965
subst 1705 272 5 9789 9966
subst 9964 5 272 9967 1665
mp 9804 9949 9968
subst 9788 272 5 9789 9969
mp 9121 1665 9970
intro 9971
mp 9702 9773 9972
intro 9973
dne 9974
intro 9975
intro 9976
gen 9977
gen 9978
mp 9470 9700 9979
intro 9980
intro 9981
mp 9492 1665 1665
intro 9983
intro 9984
mp 9494 1665 9985
intro 9986
dne 9987
mp 9492 9982 9988
intro 9989
mp 9488 1665 1665
intro 9991
intro 9992
mp 9494 1665 9993
intro 9994
dne 9995
mp 9488 9990 9996
intro 9997
mp 9495 9998 1665
mp 9699 1665 9999
intro 10000
gen 10001
mp 9497 9692 10002
intro 10003
dne 10004
mp 9473 1665 10005
intro 10006
gen 10007
mp 9449 9466 10008
intro 10009
dne 10010
mp 9447 1665 10011
intro 10012
gen 10013
mp 9360 9436 10014
intro 10015
dne 10016
intro 10017
= 25 173
imp 10019 89
all 10020
imp 10021 89
imp 191 113
imp 10022 10023
spec 129 198 9634
spec 10024 17 10025
spec 107 1 1665
mp 107 10026 10027
mp 500 10028 1665
mp 357 10018 10029
intro 10030
intro 10031
gen 10032
mp 9384 9435 10033
mp 9363 9371 10034
intro 10035
intro 10036
intro 10037
gen 10038
gen 10039
gen 10040
gen 10041
mp 741 9350 10042
intro 10043
+ 547 5
= 10045 272
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 693 10050
imp 10051 89
+ 547 17
= 10053 272
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 537 10058
imp 10059 89
= 742 9475
imp 10061 89
all 10062
imp 10063 89
* 9475 1
+ 10065 117
= 10066 589
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 10064 10071
imp 10072 89
= 7 9475
imp 10074 89
all 10075
imp 10076 89
+ 10065 5
= 10078 589
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10077 10083
imp 10084 89
imp 10085 3561
imp 10073 10086
* 9506 1
+ 10088 17
= 10089 596
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 9510 10094
imp 10095 89
= 7 9506
imp 10097 89
all 10098
imp 10099 89
+ 10088 5
= 10101 596
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10100 10106
imp 10107 89
imp 10108 109
imp 10096 10109
all 10110
= 664 767
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 663 10116
imp 10117 89
= 382 767
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 380 10123
imp 10124 89
imp 10125 109
imp 10118 10126
all 10127
all 10128
spec 683 132 1665
spec 10129 257 10130
spec 10111 5 10131
spec 10087 1 10132
+ 9480 5
= 589 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10077 10139
imp 10140 89
imp 10141 10085
* 591 1
+ 10143 5
= 10144 596
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 595 10149
imp 10150 89
imp 605 10151
all 10152
= 767 264
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 262 10158
imp 10159 89
= 396 767
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 262 10165
imp 10166 89
imp 10160 10167
all 10168
all 10169
spec 688 132 1665
spec 10170 117 10171
spec 10153 17 10172
spec 10142 5 10173
mp 546 10174 1665
mp 10060 10133 10175
spec 10142 1 10173
mp 701 10177 1665
mp 10052 10176 10178
intro 10179
intro 10180
gen 10181
gen 10182
gen 10183
gen 10184
gen 10185
mp 708 10044 10186
intro 10187
mp 262 1665 1665
intro 10189
intro 10190
mp 270 1665 10191
intro 10192
dne 10193
mp 262 1665 10194
mp 268 1665 1665
intro 10196
intro 10197
mp 270 1665 10198
intro 10199
dne 10200
spec 10055 1 1665
* 505 5
+ 10203 17
= 10204 1
refl 132
law 10206
subst 1690 132 264 1665 10207
= 10204 42
= 547 538
spec 66 258 1665
spec 10210 1 10211
refl 396
law 10213
subst 10209 395 263 10212 10214
subst 10205 264 132 10208 10215
mp 397 10202 10216
intro 10217
mp 10057 1665 10218
intro 10219
gen 10220
mp 267 10201 10221
intro 10222
dne 10223
mp 400 10195 10224
intro 10225
intro 10226
gen 10227
gen 10228
gen 10229
gen 10230
mp 689 10188 10231
intro 10232
imp 650 89
all 10234
+ 645 17
= 646 10236
= 2414 6414
= 132 117
imp 10238 10239
= 6393 13
= 272 5
imp 10241 10242
all 10243
spec 46 117 1665
spec 10244 17 10245
spec 10240 645 10246
+ 7025 132
= 10248 1
= 589 1
* 640 1
+ 10251 117
+ 7025 117
= 10252 10253
imp 357 3561
imp 126 10255
spec 219 5 1665
spec 10256 1 10257
= 742 640
imp 10259 89
all 10260
imp 10261 89
= 639 866
imp 10263 89
all 10264
imp 10265 89
+ 1021 117
= 10267 589
+ 10251 132
= 10269 589
imp 10270 209
imp 10268 10271
imp 10266 10272
= 4444 1286
imp 10274 89
all 10275
imp 10276 89
+ 1174 132
= 10278 596
* 866 1
+ 10280 272
= 10281 596
imp 10282 209
imp 10279 10283
imp 10277 10284
all 10285
= 4455 2869
imp 10287 89
all 10288
imp 10289 89
+ 1287 272
= 10291 767
* 1286 1
+ 10293 17
= 10294 767
imp 10295 209
imp 10292 10296
imp 10290 10297
all 10298
all 10299
= 639 2921
imp 10301 89
all 10302
imp 10303 89
+ 2870 117
= 10305 800
* 2869 1
+ 10307 17
= 10308 800
imp 10309 209
imp 10306 10310
imp 10304 10311
all 10312
all 10313
all 10314
= 646 1239
= 649 1239
imp 10317 209
imp 10316 10318
imp 644 10319
all 10320
all 10321
all 10322
all 10323
spec 658 272 1665
spec 10324 132 10325
spec 10315 17 10326
spec 10300 117 10327
spec 10286 1 10328
spec 10273 5 10329
mp 10262 10330 1665
mp 650 10331 1665
mp 647 10332 1665
mp 113 10258 10333
= 4444 866
imp 10335 89
all 10336
imp 10337 89
= 10248 589
= 10252 589
imp 10340 357
imp 10339 10341
imp 10338 10342
= 4455 1286
imp 10344 89
all 10345
imp 10346 89
+ 1174 272
= 10348 596
+ 10280 132
= 10350 596
imp 10351 209
imp 10349 10352
imp 10347 10353
all 10354
= 4469 2869
imp 10356 89
all 10357
imp 10358 89
+ 1287 589
= 10360 767
imp 10361 10296
imp 10359 10362
all 10363
all 10364
spec 10315 117 10326
spec 10365 17 10366
spec 10355 5 10367
spec 10343 1 10368
mp 644 10369 1665
mp 647 10370 1665
mp 650 10371 1665
mp 209 10334 10372
subst 4954 5 1 10373 4956
subst 3563 1 5 10374 3565
refl 10236
law 10376
subst 10254 5 1 10375 10377
= 1 10267
refl 649
law 10380
subst 10379 649 272 1665 10381
subst 10250 649 10236 10378 10382
subst 10249 272 10236 10383 1665
mp 10237 10247 10384
mp 6903 1665 10385
intro 10386
gen 10387
mp 10235 1665 10388
intro 10389
dne 10390
mp 37 1665 10391
intro 10392
gen 10393
mp 667 1665 10394
intro 10395
dne 10396
intro 10397
mp 675 1665 1665
intro 10399
intro 10400
mp 677 1665 10401
intro 10402
dne 10403
mp 675 10398 10404
intro 10405
mp 380 1665 1665
intro 10407
intro 10408
mp 677 1665 10409
intro 10410
dne 10411
mp 380 10406 10412
intro 10413
mp 678 10414 1665
intro 10415
mp 668 1665 1665
intro 10417
intro 10418
mp 670 1665 10419
intro 10420
dne 10421
mp 668 10416 10422
intro 10423
mp 663 1665 1665
intro 10425
intro 10426
mp 670 1665 10427
intro 10428
dne 10429
mp 663 10424 10430
intro 10431
mp 671 10432 1665
intro 10433
intro 10434
gen 10435
gen 10436
gen 10437
gen 10438
mp 684 10233 10439
intro 10440
s 10248
+ 10442 1
= 10443 10248
imp 10444 89
all 10445
imp 10446 89
spec 186 646 1665
+ 10267 1
= 10449 10248
imp 10450 89
all 10451
imp 10452 89
= 10443 10267
imp 10454 89
all 10455
imp 10456 89
+ 7387 272
s 10458
+ 10459 1
+ 4460 132
= 10460 10461
imp 10462 89
all 10463
imp 10464 89
+ 10461 1
= 10466 5
imp 10467 89
all 10468
imp 10469 89
= 10460 5
imp 10471 89
all 10472
imp 10473 89
imp 10470 10474
imp 10465 10475
* 1286 132
+ 10477 589
s 10478
+ 10479 1
= 10480 17
imp 10481 89
all 10482
imp 10483 89
= 10480 5
imp 10485 89
all 10486
imp 10487 89
imp 113 10488
imp 10484 10489
all 10490
s 646
spec 130 10492 1665
spec 10491 649 10493
spec 10476 646 10494
+ 7025 640
+ 10496 1
= 10497 10267
imp 10498 89
all 10499
imp 10500 89
= 10443 10496
imp 10502 89
all 10503
imp 10504 89
+ 7387 866
= 10460 10506
imp 10507 89
all 10508
imp 10509 89
+ 10506 1
= 10511 5
imp 10512 89
all 10513
imp 10514 89
imp 10515 10474
imp 10510 10516
+ 645 638
spec 10491 10518 10493
spec 10517 649 10519
+ 7025 638
+ 10521 1
= 10522 10496
imp 10523 89
all 10524
imp 10525 89
= 10443 10521
imp 10527 89
all 10528
imp 10529 89
+ 7387 640
= 10460 10531
imp 10532 89
all 10533
imp 10534 89
+ 10531 1
= 10536 5
imp 10537 89
all 10538
imp 10539 89
imp 10540 10474
imp 10535 10541
+ 645 376
spec 10491 10543 10493
spec 10542 10518 10544
= 10492 10543
= 10442 1
imp 10547 10474
spec 115 10492 1665
spec 10548 10543 10549
= 1 10521
addS 645 117
law 10552
refl 10543
law 10554
subst 10551 10543 10492 10553 10555
mp 10546 10550 10556
mp 10530 10545 10557
+ 7025 1
= 10559 7025
imp 10560 89
all 10561
imp 10562 89
+ 7387 1
= 10564 7387
imp 10565 89
all 10566
imp 10567 89
= 4444 5
imp 10569 89
all 10570
imp 10571 89
+ 7387 5
= 10536 10573
imp 10574 89
all 10575
imp 10576 89
imp 10572 10577
imp 10568 10578
+ 10477 1
= 10580 10477
imp 10581 89
all 10582
imp 10583 89
+ 10477 17
+ 10585 1
+ 10477 5
= 10586 10587
imp 10588 89
all 10589
imp 10590 89
imp 113 10591
imp 10584 10592
all 10593
+ 8483 1
= 10595 117
imp 10596 89
all 10597
imp 10598 89
+ 8483 17
+ 10600 1
= 10601 140
imp 10602 89
all 10603
imp 10604 89
imp 113 10605
imp 10599 10606
all 10607
all 10608
spec 149 645 1665
spec 10609 645 10610
spec 10594 376 10611
spec 10579 638 10612
spec 97 645 1665
mp 10563 10613 10614
mp 644 10615 1665
mp 10526 10558 10616
mp 10505 10520 10617
+ 1021 1
= 10619 10267
imp 10620 89
all 10621
imp 10622 89
= 10497 1021
imp 10624 89
all 10625
imp 10626 89
= 10511 4460
imp 10628 89
all 10629
imp 10630 89
= 4461 5
imp 10632 89
all 10633
imp 10634 89
imp 10635 10515
imp 10631 10636
+ 10477 1286
+ 10638 1
= 10639 17
imp 10640 89
all 10641
imp 10642 89
= 10639 5
imp 10644 89
all 10645
imp 10646 89
imp 113 10647
imp 10643 10648
all 10649
spec 130 10518 1665
spec 10650 648 10651
spec 10637 649 10652
* 640 173
+ 10654 1
= 10655 1021
imp 10656 89
all 10657
imp 10658 89
= 10497 10654
imp 10660 89
all 10661
imp 10662 89
* 866 376
= 10511 10664
imp 10665 89
all 10666
imp 10667 89
+ 10664 1
= 10669 5
imp 10670 89
all 10671
imp 10672 89
imp 10673 10515
imp 10668 10674
* 638 6
spec 10650 10676 10651
spec 10675 648 10677
= 10518 10676
= 10496 1
imp 10680 10515
spec 115 10518 1665
spec 10681 10676 10682
= 1 10654
mulS 638 5
law 10685
refl 10676
law 10687
subst 10684 10676 10518 10686 10688
mp 10679 10683 10689
mp 10663 10678 10690
= 10669 1174
imp 10692 89
all 10693
imp 10694 89
imp 3250 10695
imp 7386 10696
= 4469 1286
imp 10698 89
all 10699
imp 10700 89
= 4475 1287
imp 10702 89
all 10703
imp 10704 89
imp 113 10705
imp 10701 10706
all 10707
= 8382 117
imp 10709 89
all 10710
imp 10711 89
* 2869 17
+ 10713 1
= 10714 153
imp 10715 89
all 10716
imp 10717 89
imp 113 10718
imp 10712 10719
all 10720
all 10721
spec 162 638 1665
spec 10722 638 10723
spec 10708 6 10724
spec 10697 1 10725
mp 7382 10726 7420
mp 191 10727 1665
mp 10659 10691 10728
mp 10627 10653 10729
= 649 649
spec 10621 17 1665
mp 10731 10732 10381
intro 10733
mp 10623 10730 10734
mp 10501 10618 10735
mp 10457 10495 10736
= 649 646
= 10267 1
imp 10739 10470
spec 115 649 1665
spec 10740 646 10741
= 1 10248
refl 646
law 10744
subst 10743 646 272 1665 10745
subst 10739 272 646 10746 1665
mp 10738 10742 10747
mp 10453 10737 10748
mp 10447 10448 10749
intro 10750
imp 209 89
spec 636 1 1665
spec 635 5 10753
mp 10752 10754 1665
mp 191 10751 10755
intro 10756
dne 10757
intro 10758
intro 10759
intro 10760
gen 10761
gen 10762
gen 10763
gen 10764
gen 10765
gen 10766
mp 659 10441 10767
intro 10768
imp 3563 89
spec 215 1 1665
spec 214 5 10771
mp 209 10772 2596
imp 3561 126
spec 115 5 1665
spec 10774 1 10775
subst 3563 1 5 1665 3565
mp 109 10776 10777
mp 113 1665 10778
intro 10779
mp 10770 10773 10780
intro 10781
gen 10782
gen 10783
mp 637 10769 10784
intro 10785
+ 5 263
= 10787 132
spec 9629 263 1665
* 5 505
+ 17 10790
= 10791 1
= 25 42
spec 15 5 1665
spec 10793 263 10794
subst 10792 264 132 10208 10795
mp 10788 10789 10796
intro 10797
mp 9631 1665 10798
intro 10799
gen 10800
mp 267 10201 10801
intro 10802
dne 10803
intro 10804
gen 10805
gen 10806
gen 10807
gen 10808
mp 634 10786 10809
intro 10810
* 6 272
s 10812
* 10813 1
* 9475 17
s 10815
= 10814 10816
imp 10817 89
all 10818
imp 10819 89
imp 4113 10820
all 10821
imp 10822 89
all 10823
imp 209 445
imp 322 10825
all 10826
* 6 589
s 10828
* 10829 1
* 8088 17
s 10831
= 10830 10832
imp 10833 89
all 10834
imp 10835 89
imp 500 10836
all 10837
imp 10838 89
all 10839
imp 10840 89
imp 10827 10841
imp 437 10842
spec 519 17 1665
spec 10843 5 10844
mp 570 10845 1665
mp 577 10846 1665
+ 9480 117
= 5 10848
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10064 10853
imp 10854 89
imp 776 9121
imp 760 10856
all 10857
all 10858
imp 10859 89
imp 10855 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
s 10203
* 504 272
+ 10867 17
* 10866 10868
+ 272 10869
= 10870 539
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 537 10875
imp 10876 89
* 9506 117
s 10878
* 9505 596
+ 10880 132
* 10879 10881
+ 596 10882
= 10883 598
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 595 10888
imp 10889 89
imp 605 10890
imp 588 10891
all 10892
all 10893
imp 10894 89
imp 10877 10895
imp 10896 89
s 395
* 257 132
+ 10899 5
* 10898 10900
+ 132 10901
spec 10863 10902 1665
= 25 504
imp 10904 89
all 10905
imp 10906 89
imp 126 4124
spec 180 5 1665
spec 10908 257 10909
= 133 504
imp 10911 89
all 10912
imp 10913 89
= 25 132
imp 10915 89
all 10916
imp 10917 89
= 118 272
imp 10919 89
all 10920
imp 10921 89
imp 2432 126
imp 10922 10923
imp 113 712
imp 1319 10925
all 10926
spec 130 5 1665
spec 10927 117 10928
spec 10924 257 10929
mp 10918 10930 1665
+ 7986 1
= 10932 504
imp 10933 89
all 10934
imp 10935 89
= 133 7986
imp 10937 89
all 10938
imp 10939 89
* 51 272
= 1334 10941
imp 10942 89
all 10943
imp 10944 89
+ 10941 1
= 10946 5
imp 10947 89
all 10948
imp 10949 89
imp 10950 2432
imp 10945 10951
imp 113 8919
imp 2954 10953
all 10954
spec 130 117 1665
spec 10955 3498 10956
spec 10952 257 10957
= 117 3498
spec 2454 3498 2455
= 1 7986
spec 56 117 1665
refl 3498
law 10963
subst 10961 3498 117 10962 10964
mp 10959 10960 10965
mp 10940 10958 10966
= 133 132
imp 10968 89
all 10969
imp 10970 89
= 309 376
imp 10972 89
all 10973
imp 10974 89
= 309 638
imp 10976 89
all 10977
imp 10978 89
= 10946 645
imp 10980 89
all 10981
imp 10982 89
imp 2432 10983
imp 10979 10984
= 309 640
imp 10986 89
all 10987
imp 10988 89
+ 3423 1
= 10990 1021
imp 10991 89
all 10992
imp 10993 89
imp 113 10994
imp 10989 10995
all 10996
= 10990 153
imp 10998 89
all 10999
imp 11000 89
imp 113 11001
imp 570 11002
all 11003
all 11004
spec 162 51 1665
spec 11005 173 11006
spec 10997 117 11007
spec 10985 117 11008
spec 313 17 1665
mp 10975 11009 11010
spec 97 117 1665
mp 10971 11011 11012
mp 10936 10967 11013
mp 10914 10931 11014
mp 10907 10910 11015
mp 537 1665 11016
* 1 10900
+ 11018 132
* 11019 258
+ 11020 5
= 10902 11021
spec 10872 11019 1665
s 547
* 11024 10868
+ 272 11025
* 1 10868
+ 11027 272
* 11028 505
+ 11029 17
= 11026 11030
s 10065
* 9474 589
+ 11033 5
* 11032 11034
+ 589 11035
* 1 11034
+ 11037 589
* 11038 9475
+ 11039 5
= 11036 11040
all 11041
s 10088
* 9505 17
+ 11044 5
* 11043 11045
+ 17 11046
* 1 11045
+ 11048 17
* 11049 9506
+ 11050 5
= 11047 11051
all 11052
all 11053
spec 532 257 1665
spec 11054 132 11055
spec 11042 5 11056
spec 11031 1 11057
mp 11022 11023 11058
intro 11059
mp 10874 11017 11060
intro 11061
mp 10877 1665 11062
= 10143 10882
imp 11064 89
all 11065
imp 11066 89
* 8645 1
= 11068 5
imp 11069 89
all 11070
imp 11071 89
+ 767 5
= 11073 8682
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 8681 11078
imp 11079 89
imp 11072 11080
imp 8689 11081
+ 11033 117
* 10816 11083
= 174 8691
imp 11085 89
all 11086
imp 11087 89
+ 8696 17
= 800 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 11088 11094
imp 11095 89
* 8691 1
= 11097 5
imp 11098 89
all 11099
imp 11100 89
+ 800 5
= 11102 11089
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11088 11107
imp 11108 89
imp 11101 11109
imp 11096 11110
all 11111
= 174 9242
imp 11113 89
all 11114
imp 11115 89
+ 9247 17
= 1239 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11116 11122
imp 11123 89
* 9242 1
= 11125 5
imp 11126 89
all 11127
imp 11128 89
+ 1239 5
= 11130 11117
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 11116 11135
imp 11136 89
imp 11129 11137
imp 11124 11138
all 11139
all 11140
= 1712 539
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 537 11146
imp 11147 89
+ 1712 5
= 11149 539
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 537 11154
imp 11155 89
imp 551 11156
imp 11148 11157
all 11158
all 11159
all 11160
spec 565 589 1665
spec 11161 272 11162
spec 11141 5 11163
spec 11112 1 11164
spec 11082 11084 11165
mp 605 11166 1665
= 10143 10879
imp 11168 89
all 11169
imp 11170 89
* 866 596
s 11172
* 11173 132
s 11174
= 11068 11175
imp 11176 89
all 11177
imp 11178 89
* 11175 5
= 11068 11180
imp 11181 89
all 11182
imp 11183 89
imp 11179 11184
= 11097 17
imp 11186 89
all 11187
imp 11188 89
= 11097 69
imp 11190 89
all 11191
imp 11192 89
imp 11189 11193
all 11194
spec 342 10813 1665
spec 11195 10816 11196
spec 11185 11083 11197
= 7 589
imp 11199 89
all 11200
imp 11201 89
* 6 596
s 11203
* 11204 1
= 11205 11175
imp 11206 89
all 11207
imp 11208 89
imp 11202 11209
spec 11210 5 1665
mp 588 11211 1665
mp 11171 11198 11212
mp 11067 11167 11213
intro 11214
intro 11215
gen 11216
gen 11217
mp 10894 11063 11218
intro 11219
mp 10897 10903 11220
intro 11221
mp 10865 1665 11222
intro 11223
gen 11224
mp 10824 10847 11225
intro 11226
dne 11227
intro 11228
intro 11229
intro 11230
gen 11231
gen 11232
gen 11233
gen 11234
mp 629 10811 11235
intro 11236
mp 537 1665 1665
intro 11238
intro 11239
mp 545 1665 11240
intro 11241
dne 11242
mp 537 1665 11243
mp 543 1665 1665
intro 11245
intro 11246
mp 545 1665 11247
intro 11248
dne 11249
+ 589 17
= 11251 10848
imp 11252 89
all 11253
imp 11254 89
= 10065 17
imp 11256 89
all 11257
+ 596 117
+ 9511 132
= 11259 11260
imp 11261 89
all 11262
imp 11263 89
* 8 9475
+ 11265 117
= 11251 11266
spec 11262 8 1665
* 18 9506
+ 11269 132
= 6414 11270
* 5 9475
+ 11272 117
refl 589
law 11274
subst 1829 589 11273 1665 11275
* 17 9506
+ 11277 132
+ 11278 1
= 11279 11270
* 9506 5
= 1 11281
refl 10065
law 11283
subst 11282 10065 17 1665 11284
subst 1510 17 10065 11285 2322
+ 11278 11281
= 11287 1
* 1 5495
* 5 5495
+ 273 117
+ 11290 11291
+ 5 11292
+ 5486 11293
+ 11289 11294
+ 1 11295
= 1 11270
= 11270 1
+ 11290 273
+ 5 11299
+ 5486 11300
+ 11289 11301
+ 1 11302
+ 11303 117
* 272 589
* 5 11305
* 17 11305
+ 11307 6904
+ 17 11308
+ 927 11309
+ 11306 11310
+ 5 11311
+ 11312 132
= 11313 1
+ 11302 117
+ 1 11315
+ 11311 132
+ 5 11317
= 11318 8
= 11317 1
+ 11301 117
+ 11289 11321
+ 11310 132
+ 11306 11323
+ 11306 1
= 11324 11325
= 11323 1
+ 11300 117
+ 5486 11328
+ 11309 132
+ 927 11330
+ 927 1
= 11331 11332
= 11330 1
+ 11299 117
+ 5 11335
+ 11308 132
+ 17 11337
= 11338 25
+ 11308 1
+ 6904 1
+ 11307 11341
= 11340 11342
* 589 596
* 117 11344
+ 11345 5
+ 11346 1
+ 11345 8
= 11347 11348
all 11349
spec 23 11290 1665
spec 11350 273 11351
spec 11343 117 11352
refl 11336
law 11354
subst 11339 11335 11292 11353 11355
+ 11309 1
+ 17 11340
= 11357 11358
+ 117 8
= 164 11360
all 11361
spec 23 5 1665
spec 11362 11299 11363
spec 11359 117 11364
subst 11334 11336 11293 11356 11365
refl 11329
law 11367
subst 11333 11328 11293 11366 11368
+ 11310 1
+ 927 11357
= 11370 11371
+ 4919 5
+ 11373 1
+ 4919 8
= 11374 11375
all 11376
spec 23 5486 1665
spec 11377 11300 11378
spec 11372 117 11379
subst 11327 11329 11294 11369 11380
refl 11322
law 11382
subst 11326 11321 11294 11381 11383
+ 11311 1
+ 11306 11370
= 11385 11386
* 17 11344
+ 11388 5
+ 11389 1
+ 11388 8
= 11390 11391
all 11392
spec 23 11289 1665
spec 11393 11301 11394
spec 11387 117 11395
subst 11320 11322 11295 11384 11396
refl 11316
law 11398
subst 11319 11315 11295 11397 11399
+ 11312 1
+ 5 11385
= 11401 11402
spec 23 1 1665
spec 22 11302 11404
spec 11403 117 11405
subst 11314 11316 11296 11400 11406
= 11270 2414
= 11269 1
+ 5495 272
+ 51 11410
* 13 11411
+ 5 17
+ 11305 589
+ 51 11414
* 11413 11415
= 11416 1
+ 11289 5486
+ 1 11418
+ 11419 11300
+ 11306 927
+ 5 11421
+ 11422 11309
= 11423 1
+ 11418 11300
+ 1 11425
+ 11421 11309
+ 5 11427
= 11428 8
+ 11421 1
+ 11306 11332
= 11430 11431
spec 11393 5486 11394
spec 11432 11300 11433
refl 11426
law 11435
subst 11429 11425 11302 11434 11436
+ 11422 1
+ 5 11430
= 11438 11439
spec 22 11418 11404
spec 11440 11300 11441
subst 11424 11426 11303 11437 11442
* 1 11411
* 5 11411
+ 11444 11445
* 5 11415
* 17 11415
+ 11447 11448
= 11449 1
+ 11419 11445
+ 11422 11448
= 11452 11438
= 11448 1
* 5 51
* 5 11410
+ 11455 11456
* 17 51
* 17 11414
+ 11458 11459
= 11460 1
+ 5 11456
+ 17 11459
= 11463 25
+ 11305 1
* 17 11465
+ 11307 70
= 11466 11467
* 117 8
+ 153 331
= 11469 11470
all 11471
spec 74 5 1665
spec 11472 5495 11473
spec 11468 272 11474
refl 11462
law 11476
subst 11464 11456 11299 11475 11477
+ 1 11459
= 11460 11479
refl 11457
law 11481
subst 11480 11455 5 6125 11482
subst 11461 11462 11300 11478 11483
* 17 309
+ 11458 70
= 11485 11486
spec 11472 51 11473
spec 11487 11410 11488
subst 11454 11457 11300 11484 11489
refl 11451
law 11491
subst 11453 11445 11300 11490 11492
+ 1 11448
= 11449 11494
= 11447 1
* 1 11410
+ 52 11497
* 5 11414
+ 11455 11499
= 11500 1
+ 1 11497
+ 5 11499
= 11503 8
* 5 11465
+ 11306 59
= 11505 11506
spec 74 1 1665
spec 73 5495 11508
spec 11507 272 11509
refl 11502
law 11511
subst 11504 11497 11418 11510 11512
+ 1 11499
= 11500 11514
spec 53 1 1665
refl 11498
law 11517
subst 11515 52 1 11516 11518
subst 11501 11502 11419 11513 11519
* 5 309
+ 11455 59
= 11521 11522
spec 73 51 11508
spec 11523 11410 11524
subst 11496 11498 11419 11520 11525
refl 11446
law 11527
subst 11495 11444 11419 11526 11528
subst 11450 11451 11420 11493 11529
* 11413 1
+ 59 70
= 11531 11532
spec 80 1 1665
spec 79 5 11534
spec 11533 11411 11535
subst 11417 11446 11420 11530 11536
subst 11417 11420 11303 11443 11537
* 13 9475
* 11413 9506
= 11540 11531
= 9506 1
+ 11410 51
+ 11414 51
= 11544 1
+ 51 272
+ 5495 11546
+ 11305 309
+ 51 11465
= 11548 11549
+ 11344 8
+ 11344 1
+ 5 11552
= 11551 11553
all 11554
spec 34 5495 1665
spec 11555 51 11556
spec 11550 272 11557
+ 5495 6453
+ 589 51
+ 11305 11560
= 11561 11465
+ 1 589
= 2547 11563
spec 15 272 1665
spec 11564 51 11565
refl 11559
law 11567
subst 11562 6453 11546 11566 11568
+ 11414 1
+ 11305 2547
= 11570 11571
+ 11344 5
+ 11573 1
= 11574 11551
all 11575
spec 23 5495 1665
spec 11576 272 11577
spec 11572 51 11578
subst 11545 11559 11547 11569 11579
subst 11545 11547 11411 11558 11580
s 11410
= 1 11544
+ 11410 0
s 11584
+ 11414 0
s 11586
= 11587 198
add0 11410
law 11589
refl 11585
law 11591
subst 11588 11584 11410 11590 11592
addS 11410 0
law 11594
subst 11545 11585 11582 11593 11595
refl 11543
law 11597
subst 11583 11543 11582 11596 11598
= 9506 198
= 9505 1
* 4372 272
* 11546 589
= 11603 1
+ 272 5495
spec 11564 5495 11565
+ 10941 5495
* 51 589
+ 11608 11305
+ 1 11305
= 11609 11610
spec 56 272 1665
refl 11607
law 11613
subst 11611 10941 272 11612 11614
* 11546 1
+ 55 1273
= 11616 11617
spec 4398 132 4399
spec 11618 272 11619
subst 11604 11607 11605 11615 11620
subst 11604 11605 11410 11606 11621
= 9505 3767
= 640 1
= 1 6453
= 6453 1
= 6050 198
add0 132
law 11628
refl 4413
law 11630
subst 11627 4412 132 11629 11631
addS 132 0
law 11633
subst 11626 4413 638 11632 11634
refl 4407
law 11636
subst 11625 4407 638 11635 11637
subst 11624 4407 4372 6456 11638
refl 9474
law 11640
subst 11623 638 4372 11639 11641
subst 11601 11602 11410 11622 11642
refl 9475
law 11644
subst 11600 9474 11410 11643 11645
subst 11542 11582 11543 11599 11646
subst 11542 11543 11411 11581 11647
refl 11539
law 11649
subst 11541 9475 11411 11648 11650
= 11269 9511
spec 10793 1 10794
refl 11265
law 11654
subst 11652 8 13 11653 11655
subst 11409 11539 11412 11651 11656
subst 11409 11412 11303 11538 11657
refl 11266
law 11659
subst 11408 11265 11303 11658 11660
subst 11298 11304 11296 11407 11661
subst 11297 11266 11296 11662 11660
+ 11293 11419
+ 6904 132
+ 11307 11665
+ 17 11666
+ 11667 11422
= 11668 1
+ 5486 11292
+ 11289 11670
+ 1 11671
+ 5 11672
+ 927 11666
+ 11306 11674
+ 5 11675
+ 17 11676
= 11677 1
+ 5 11671
+ 1 11679
+ 17 11675
+ 5 11681
= 11682 8
= 11681 1
+ 5 11670
+ 11289 11685
+ 17 11674
+ 11306 11687
= 11688 11325
+ 17 11332
+ 927 25
= 11690 11691
+ 5 118
= 11360 11693
all 11694
spec 34 5 1665
spec 11695 5486 11696
spec 11692 11292 11697
refl 11686
law 11699
subst 11689 11685 11294 11698 11700
+ 17 11325
+ 11306 25
= 11702 11703
spec 11695 11289 11696
spec 11704 11670 11705
subst 11684 11686 11295 11701 11706
refl 11680
law 11708
subst 11683 11679 11295 11707 11709
spec 11695 1 11696
spec 32 11671 11711
subst 11678 11680 11296 11710 11712
+ 11292 11419
+ 5 11714
+ 11666 11422
+ 17 11716
= 11717 25
= 11716 1
+ 5486 11291
+ 11289 11720
+ 1 11721
+ 11290 11722
+ 927 11665
+ 11306 11724
+ 5 11725
+ 11307 11726
= 11727 1
+ 11290 11721
+ 1 11729
+ 11307 11725
+ 5 11731
= 11732 8
= 11731 1
+ 11290 11720
+ 11289 11735
+ 11307 11724
+ 11306 11737
= 11738 11325
+ 11307 11332
+ 11307 1
+ 927 11741
= 11740 11742
+ 11345 1
+ 5 11744
= 11348 11745
all 11746
spec 34 11290 1665
spec 11747 5486 11748
spec 11743 11291 11749
refl 11736
law 11751
subst 11739 11735 11670 11750 11752
+ 11307 11325
+ 11306 11741
= 11754 11755
spec 11747 11289 11748
spec 11756 11720 11757
subst 11734 11736 11671 11753 11758
refl 11730
law 11760
subst 11733 11729 11671 11759 11761
+ 11307 8
+ 5 11741
= 11763 11764
spec 11747 1 11748
spec 11765 11721 11766
subst 11728 11730 11672 11762 11767
+ 11291 11419
+ 11290 11769
+ 11665 11422
+ 11307 11771
= 11772 11741
= 11771 1
+ 5486 117
+ 11289 11775
+ 1 11776
+ 273 11777
+ 927 132
+ 11306 11779
+ 5 11780
+ 6904 11781
= 11782 1
+ 273 11776
+ 1 11784
+ 6904 11780
+ 5 11786
= 11787 8
= 11786 1
+ 273 11775
+ 11289 11790
+ 6904 11779
+ 11306 11792
= 11793 11325
+ 6904 11332
+ 927 11341
= 11795 11796
+ 7708 8
+ 7708 1
+ 5 11799
= 11798 11800
all 11801
spec 34 273 1665
spec 11802 5486 11803
spec 11797 117 11804
refl 11791
law 11806
subst 11794 11790 11720 11805 11807
+ 6904 11325
+ 11306 11341
= 11809 11810
spec 11802 11289 11803
spec 11811 11775 11812
subst 11789 11791 11721 11808 11813
refl 11785
law 11815
subst 11788 11784 11721 11814 11816
+ 6904 8
+ 5 11341
= 11818 11819
spec 11802 1 11803
spec 11820 11776 11821
subst 11783 11785 11722 11817 11822
+ 117 11419
+ 273 11824
+ 132 11422
+ 6904 11826
= 11827 11341
= 11826 1
+ 117 11418
+ 1 11830
+ 132 11421
+ 5 11832
= 11833 8
= 11832 1
+ 117 5486
+ 11289 11836
+ 132 927
+ 11306 11838
= 11839 11325
spec 2415 5486 2416
refl 11837
law 11842
subst 11840 11836 11775 11841 11843
+ 132 11325
+ 11306 133
= 11845 11846
+ 272 8
+ 5 1334
= 11848 11849
all 11850
spec 34 117 1665
spec 11851 11289 11852
spec 11847 5486 11853
subst 11835 11837 11776 11844 11854
refl 11831
law 11856
subst 11834 11830 11776 11855 11857
spec 11851 1 11852
spec 6447 11418 11859
subst 11829 11831 11777 11858 11860
refl 11825
law 11862
subst 11828 11824 11777 11861 11863
+ 11665 1
+ 6904 133
= 11865 11866
+ 7708 5
+ 11868 1
= 11869 11798
all 11870
spec 23 273 1665
spec 11871 117 11872
spec 11867 11419 11873
subst 11774 11825 11778 11864 11874
subst 11774 11778 11722 11823 11875
refl 11770
law 11877
subst 11773 11769 11722 11876 11878
+ 11666 1
+ 11307 11865
= 11880 11881
spec 11350 11291 11351
spec 11882 11419 11883
subst 11719 11770 11723 11879 11884
subst 11719 11723 11672 11768 11885
refl 11715
law 11887
subst 11718 11714 11672 11886 11888
+ 11667 1
+ 17 11880
= 11890 11891
spec 11362 11292 11363
spec 11892 11419 11893
subst 11669 11715 11673 11889 11894
subst 11669 11673 11296 11713 11895
+ 11293 10065
+ 11667 11281
= 11898 11890
= 11281 1
* 11411 1
* 11415 5
= 11902 1
* 11410 1
+ 55 11904
* 11414 5
+ 238 11906
= 11907 1
+ 1 11904
+ 5 11906
= 11910 8
= 11906 1
+ 5539 1273
* 11305 5
+ 11914 2552
= 11915 1
+ 11289 1273
+ 11306 2552
= 11918 11325
= 2316 3767
spec 66 272 1665
spec 11920 1 11921
refl 11917
law 11923
subst 11919 1273 5486 11922 11924
= 11915 2617
= 11914 1
* 132 5486
* 272 927
= 11929 1
* 4230 272
* 273 1
* 5 1273
= 11932 11933
spec 85 132 3879
spec 11934 272 11935
* 1418 272
* 2469 589
= 11938 3767
spec 5487 1 5488
refl 11937
law 11941
subst 11939 1418 4230 11940 11942
= 1 11938
spec 7635 1 7636
spec 5524 272 11945
subst 11944 11937 11928 11946 11942
subst 11930 11937 11931 11943 11947
subst 11930 11931 11289 11936 11948
* 272 2552
= 11950 1273
refl 5540
law 11952
subst 11951 1273 5486 11922 11953
* 11305 1
* 272 2316
= 11955 11956
spec 7635 272 7636
spec 11957 1 11958
subst 11927 5540 11928 11954 11959
subst 11927 11928 11289 11949 11960
refl 11913
law 11962
subst 11926 5539 11289 11961 11963
subst 11916 11917 11418 11925 11964
* 11414 1
+ 11955 2316
= 11966 11967
* 11573 1
* 11344 1
+ 11970 59
= 11969 11971
all 11972
spec 80 5495 1665
spec 11973 272 11974
spec 11968 1 11975
subst 11912 11913 11418 11965 11976
refl 11909
law 11978
subst 11911 11904 11418 11977 11979
+ 1 11906
= 11907 11981
refl 11905
law 11983
subst 11982 55 1 3370 11984
subst 11908 11909 11419 11980 11985
* 11415 1
+ 55 11966
= 11987 11988
spec 4398 11410 4399
spec 11989 1 11990
subst 11903 11905 11419 11986 11991
= 11281 64
subst 11993 9475 11411 11648 11284
subst 11900 11901 11419 11992 11994
refl 11897
law 11996
subst 11899 10065 11419 11995 11997
+ 1 11281
= 11287 11999
= 11278 1
= 11278 2414
= 11277 1
= 11277 70
refl 11272
law 12005
subst 12004 9475 11411 11648 12006
subst 12003 11445 11300 11490 12007
refl 11273
law 12009
subst 12002 11272 11300 12008 12010
subst 12001 11328 11293 11366 12011
+ 11273 10065
refl 12013
law 12014
subst 12000 11273 11293 12012 12015
subst 11288 11897 11664 11998 12016
subst 11288 11664 11296 11896 12017
subst 11288 11296 11266 11663 12018
subst 11280 10065 17 11286 12019
subst 11271 11273 589 11276 12020
mp 11267 11268 12021
intro 12022
mp 11264 1665 12023
intro 12024
gen 12025
mp 11258 1665 12026
intro 12027
dne 12028
mp 11255 1665 12029
intro 12030
gen 12031
mp 542 11250 12032
intro 12033
dne 12034
mp 556 11244 12035
intro 12036
intro 12037
intro 12038
gen 12039
gen 12040
gen 12041
gen 12042
gen 12043
mp 566 11237 12044
intro 12045
+ 5481 17
* 743 12047
+ 117 12048
= 12049 1
* 1 4218
* 1 4929
* 117 117
* 17 12053
* 1 12054
+ 17 4929
+ 5 12056
+ 12055 12057
+ 12052 12058
+ 12051 12059
+ 64 12060
* 5 12047
+ 12062 117
* 12063 638
+ 12064 17
= 1 12065
= 12065 1
+ 12055 12056
+ 12052 12068
+ 12051 12069
+ 64 12070
+ 12071 5
* 5 4223
* 132 132
* 117 12074
* 5 12075
+ 117 5491
+ 12076 12077
+ 5492 12078
+ 12073 12079
+ 3856 12080
+ 12081 17
= 12082 1
+ 12070 5
+ 64 12084
+ 12080 17
+ 3856 12086
+ 3856 1
= 12087 12088
= 12086 1
+ 12069 5
+ 12051 12091
+ 12079 17
+ 12073 12093
+ 12073 1
= 12094 12095
= 12093 1
+ 12068 5
+ 12052 12098
+ 12078 17
+ 5492 12100
+ 5492 1
= 12101 12102
= 12100 1
+ 12056 5
+ 12055 12105
+ 12077 17
+ 12076 12107
+ 12076 1
= 12108 12109
= 12107 1
+ 5 4929
+ 17 12112
+ 117 25
+ 17 118
= 12114 12115
spec 6448 5 6449
spec 12116 4929 12117
+ 4929 5
+ 17 12119
+ 5491 17
+ 117 12121
= 12122 118
+ 5491 1
+ 1 5491
= 12124 12125
spec 15 4929 1665
spec 12126 5 12127
refl 12120
law 12129
subst 12123 12119 12112 12128 12130
+ 12077 1
+ 117 12124
= 12132 12133
spec 6464 4929 6465
spec 12134 5 12135
subst 12111 12120 12113 12131 12136
subst 12111 12113 12057 12118 12137
refl 12106
law 12139
subst 12110 12105 12057 12138 12140
+ 12078 1
+ 12076 12132
= 12142 12143
* 272 272
* 132 12145
* 17 12146
+ 12147 5
+ 12148 1
+ 12147 8
= 12149 12150
all 12151
spec 23 12055 1665
spec 12152 12056 12153
spec 12144 5 12154
subst 12104 12106 12058 12141 12155
refl 12099
law 12157
subst 12103 12098 12058 12156 12158
+ 12079 1
+ 5492 12142
= 12160 12161
* 17 5495
+ 12163 5
+ 12164 1
+ 12163 8
= 12165 12166
all 12167
spec 23 12052 1665
spec 12168 12068 12169
spec 12162 5 12170
subst 12097 12099 12059 12159 12171
refl 12092
law 12173
subst 12096 12091 12059 12172 12174
+ 12080 1
+ 12073 12160
= 12176 12177
* 17 874
+ 12179 5
+ 12180 1
+ 12179 8
= 12181 12182
all 12183
spec 23 12051 1665
spec 12184 12069 12185
spec 12178 5 12186
subst 12090 12092 12060 12175 12187
refl 12085
law 12189
subst 12089 12084 12060 12188 12190
+ 12081 1
+ 3856 12176
= 12192 12193
+ 12119 1
+ 4929 8
= 12195 12196
all 12197
spec 23 64 1665
spec 12198 12070 12199
spec 12194 5 12200
subst 12083 12085 12061 12191 12201
= 12065 42
= 12064 1
+ 12052 17
+ 64 12205
* 12206 4370
+ 5492 117
+ 3856 12208
* 12209 4372
= 12210 1
+ 64 12051
+ 12212 12069
+ 3856 12073
+ 12214 1
+ 3856 12095
= 12215 12216
spec 12198 12051 12199
spec 12217 12069 12218
* 64 4370
* 12205 4370
+ 12220 12221
* 3856 4372
* 12208 4372
+ 12223 12224
= 12225 1
+ 12212 12221
+ 12214 12224
= 12228 12215
= 12224 1
+ 12052 12055
+ 12231 12056
+ 5492 12076
+ 12233 1
+ 5492 12109
= 12234 12235
spec 12168 12055 12169
spec 12236 12056 12237
* 12052 4370
* 17 4370
+ 12239 12240
* 5492 4372
* 117 4372
+ 12242 12243
= 12244 1
+ 12231 12240
+ 12233 12243
= 12247 12234
= 12243 1
+ 11458 4929
* 117 51
+ 12251 5491
= 12252 12125
spec 53 17 1665
refl 12250
law 12255
subst 12253 11458 17 12254 12256
* 117 309
+ 12251 331
= 12258 12259
= 2711 2716
all 12261
spec 74 17 1665
spec 12262 51 12263
spec 12260 117 12264
subst 12249 12250 12056 12257 12265
refl 12246
law 12267
subst 12248 12240 12056 12266 12268
+ 1 12243
= 12244 12270
= 12242 1
* 12052 51
* 12052 117
+ 12273 12274
* 5492 51
* 5492 132
+ 12276 12277
= 12278 1
+ 12052 12274
+ 5492 12277
= 12281 12102
= 12277 1
* 4929 117
* 1 12284
* 5491 132
* 5 12286
= 12287 59
* 5491 1
* 117 1418
= 12289 12290
all 6337
spec 86 17 1665
spec 12292 117 12293
spec 12291 117 12294
refl 12285
law 12296
subst 12288 12284 12054 12295 12297
* 5492 1
* 5 12289
= 12299 12300
spec 85 4929 3879
spec 12301 117 12302
subst 12283 12285 12055 12298 12303
refl 12280
law 12305
subst 12282 12274 12055 12304 12306
+ 1 12277
= 12278 12308
spec 53 12052 1665
refl 12275
law 12311
subst 12309 12273 12052 12310 12312
subst 12279 12280 12231 12307 12313
* 5492 309
+ 12276 12299
= 12315 12316
* 12163 8
* 12163 5
* 12163 1
+ 12319 12320
= 12318 12321
all 12322
spec 74 12052 1665
spec 12323 51 12324
spec 12317 117 12325
subst 12272 12275 12231 12314 12326
refl 12241
law 12328
subst 12271 12239 12231 12327 12329
subst 12245 12246 12232 12269 12330
* 12208 1
+ 12299 331
= 12332 12333
* 12164 1
+ 12320 59
= 12335 12336
all 12337
spec 80 12052 1665
spec 12338 17 12339
spec 12334 4370 12340
subst 12230 12241 12232 12331 12341
subst 12230 12232 12069 12238 12342
refl 12227
law 12344
subst 12229 12221 12069 12343 12345
+ 1 12224
= 12225 12347
= 12223 1
* 64 51
* 64 117
+ 12350 12351
* 3856 51
* 3856 132
+ 12353 12354
= 12355 1
+ 64 12351
+ 3856 12354
= 12358 12088
* 3856 1
* 5 70
= 12360 12361
spec 85 5 3879
spec 12362 117 12363
refl 12357
law 12365
subst 12359 12351 12051 12364 12366
+ 1 12354
= 12355 12368
spec 53 64 1665
refl 12352
law 12371
subst 12369 12350 64 12370 12372
subst 12356 12357 12212 12367 12373
* 3856 309
+ 12353 12360
= 12375 12376
* 4929 8
* 4929 5
* 4929 1
+ 12379 12380
= 12378 12381
all 12382
spec 74 64 1665
spec 12383 51 12384
spec 12377 117 12385
subst 12349 12352 12212 12374 12386
refl 12222
law 12388
subst 12348 12220 12212 12387 12389
subst 12226 12227 12213 12346 12390
* 12209 1
+ 12360 12332
= 12392 12393
* 12119 1
+ 12380 59
= 12395 12396
all 12397
spec 80 64 1665
spec 12398 12205 12399
spec 12394 4370 12400
subst 12211 12222 12213 12391 12401
subst 12211 12213 12071 12219 12402
* 12206 376
* 12209 638
= 12405 12392
refl 12404
law 12407
subst 12406 376 4370 4426 12408
* 1 638
= 12064 12410
= 12063 1
+ 64 12052
+ 12413 17
+ 3856 5492
+ 12415 1
+ 3856 12102
= 12416 12417
spec 12198 12052 12199
spec 12418 17 12419
= 12063 6414
= 12062 1
* 1 12112
* 5 25
+ 3856 59
= 12424 12425
spec 73 5 11508
spec 12426 4929 12427
= 12062 59
= 12047 1
= 12047 42
spec 4231 17 4232
refl 522
law 12433
subst 12431 426 4929 12432 12434
subst 12430 12119 12112 12128 12435
refl 525
law 12437
subst 12429 522 12112 12436 12438
subst 12422 12423 12413 12428 12439
refl 526
law 12441
subst 12421 525 12413 12440 12442
subst 12412 12414 12206 12420 12443
refl 527
law 12445
subst 12411 526 12206 12444 12446
subst 12204 12404 12207 12409 12447
subst 12204 12207 12071 12403 12448
refl 528
law 12450
subst 12203 527 12071 12449 12451
subst 12067 12072 12061 12202 12452
subst 12066 528 12061 12453 12451
+ 12055 12112
+ 12052 12455
+ 12051 12456
+ 64 12457
+ 17 12458
+ 17 5491
+ 12076 12460
+ 5492 12461
+ 12073 12462
+ 3856 12463
+ 117 12464
= 12465 1
+ 17 12457
+ 64 12467
+ 117 12463
+ 3856 12469
= 12470 12088
= 12469 1
+ 17 12456
+ 12051 12473
+ 117 12462
+ 12073 12475
= 12476 12095
= 12475 1
+ 17 12455
+ 12052 12479
+ 117 12461
+ 5492 12481
= 12482 12102
= 12481 1
+ 12055 12113
+ 117 12460
+ 12076 12486
= 12487 12109
refl 12485
law 12489
subst 12488 12113 12057 12118 12490
+ 117 12109
+ 12076 118
= 12492 12493
spec 6448 12055 6449
spec 12494 12112 12495
subst 12484 12485 12058 12491 12496
refl 12480
law 12498
subst 12483 12479 12058 12497 12499
+ 117 12102
+ 5492 118
= 12501 12502
spec 6448 12052 6449
spec 12503 12455 12504
subst 12478 12480 12059 12500 12505
refl 12474
law 12507
subst 12477 12473 12059 12506 12508
+ 117 12095
+ 12073 118
= 12510 12511
spec 6448 12051 6449
spec 12512 12456 12513
subst 12472 12474 12060 12509 12514
refl 12468
law 12516
subst 12471 12467 12060 12515 12517
+ 117 12088
+ 3856 118
= 12519 12520
spec 6448 64 6449
spec 12521 12457 12522
subst 12466 12468 12061 12518 12523
= 12049 118
= 12048 1
+ 1 1048
+ 51 12527
* 12528 12112
+ 5 5498
+ 51 12530
* 12531 12460
= 12532 1
+ 12051 12231
+ 64 12534
+ 12112 12535
+ 12073 12233
+ 3856 12537
+ 12460 12538
= 12539 1
+ 12055 4929
+ 12052 12541
+ 12051 12542
+ 64 12543
+ 5 12544
+ 12076 5491
+ 5492 12546
+ 12073 12547
+ 3856 12548
+ 17 12549
= 12550 1
+ 5 12543
+ 64 12552
+ 17 12548
+ 3856 12554
= 12555 12088
= 12554 1
+ 5 12542
+ 12051 12558
+ 17 12547
+ 12073 12560
= 12561 12095
= 12560 1
+ 5 12541
+ 12052 12564
+ 17 12546
+ 5492 12566
= 12567 12102
+ 17 12109
+ 12076 25
= 12569 12570
spec 11695 12055 11696
spec 12571 4929 12572
refl 12565
law 12574
subst 12568 12564 12455 12573 12575
+ 17 12102
+ 5492 25
= 12577 12578
spec 11695 12052 11696
spec 12579 12541 12580
subst 12563 12565 12456 12576 12581
refl 12559
law 12583
subst 12562 12558 12456 12582 12584
+ 17 12095
+ 12073 25
= 12586 12587
spec 11695 12051 11696
spec 12588 12542 12589
subst 12557 12559 12457 12585 12590
refl 12553
law 12592
subst 12556 12552 12457 12591 12593
+ 17 12088
+ 3856 25
= 12595 12596
spec 11695 64 11696
spec 12597 12543 12598
subst 12551 12553 12458 12594 12599
+ 4929 12535
+ 5 12601
+ 5491 12538
+ 17 12603
= 12604 25
= 12603 1
+ 4929 12534
+ 64 12607
+ 5491 12537
+ 3856 12609
= 12610 12088
= 12609 1
+ 4929 12231
+ 12051 12613
+ 5491 12233
+ 12073 12615
= 12616 12095
= 12615 1
+ 4929 12055
+ 12052 12619
+ 5491 12076
+ 5492 12621
= 12622 12102
spec 12126 12055 12127
refl 12620
law 12625
subst 12623 12619 12541 12624 12626
+ 5491 12102
+ 5492 12124
= 12628 12629
+ 5495 8
+ 5495 1
+ 5 12632
= 12631 12633
all 12634
spec 34 4929 1665
spec 12635 12052 12636
spec 12630 12055 12637
subst 12618 12620 12542 12627 12638
refl 12614
law 12640
subst 12617 12613 12542 12639 12641
+ 5491 12095
+ 12073 12124
= 12643 12644
spec 12635 12051 12636
spec 12645 12231 12646
subst 12612 12614 12543 12642 12647
refl 12608
law 12649
subst 12611 12607 12543 12648 12650
+ 5491 12088
+ 3856 12124
= 12652 12653
spec 12635 64 12636
spec 12654 12534 12655
subst 12606 12608 12544 12651 12656
refl 12602
law 12658
subst 12605 12601 12544 12657 12659
+ 12460 1
+ 17 12124
= 12661 12662
spec 11362 4929 11363
spec 12663 12535 12664
subst 12540 12602 12545 12660 12665
subst 12540 12545 12458 12600 12666
* 51 12112
* 12527 12112
+ 12668 12669
* 51 12460
* 12530 12460
+ 12671 12672
= 12673 1
+ 12112 12669
+ 12460 12672
= 12676 12661
= 12672 1
+ 12051 12055
+ 12413 12679
+ 12073 12076
+ 12415 12681
= 12682 1
+ 12052 12679
+ 64 12684
+ 5492 12681
+ 3856 12686
= 12687 12088
+ 5492 12095
+ 12073 12102
= 12689 12690
+ 12163 1
+ 5 12692
= 12166 12693
all 12694
spec 34 12052 1665
spec 12695 12051 12696
spec 12691 12055 12697
refl 12685
law 12699
subst 12688 12684 12534 12698 12700
spec 12418 12679 12419
subst 12683 12685 12535 12701 12702
* 1048 12112
+ 12423 12704
* 5 12460
* 5498 12460
+ 12706 12707
= 12708 1
+ 12413 12704
+ 12415 12707
= 12711 12416
= 12707 1
* 1048 5
* 1048 4929
+ 12714 12715
* 5498 17
* 5498 5491
+ 12717 12718
= 12719 1
+ 12051 12715
+ 12073 12718
= 12722 12095
= 12718 1
* 117 4929
* 1 12725
* 132 5491
* 5 12727
= 12728 59
= 12727 1
* 426 117
* 5481 132
= 12732 4230
refl 12731
law 12734
subst 12733 426 4929 12432 12735
= 1 12732
* 5481 1
* 132 331
= 12738 12739
spec 5525 17 5526
spec 12740 117 12741
subst 12737 12731 12725 12742 12735
subst 12730 12731 12284 12736 12743
subst 12730 12284 12054 12295 12744
refl 12726
law 12746
subst 12729 12725 12054 12745 12747
spec 6326 4929 6327
subst 12724 12726 12055 12748 12749
refl 12721
law 12751
subst 12723 12715 12055 12750 12752
+ 1 12718
= 12719 12754
= 12717 1
* 1 153
* 5 151
= 12758 59
refl 12757
law 12760
subst 12759 153 4218 4233 12761
spec 6326 5 6327
subst 12756 12757 12051 12762 12763
refl 12716
law 12765
subst 12755 12714 12051 12764 12766
subst 12720 12721 12679 12753 12767
* 5498 25
+ 12717 6324
= 12769 12770
* 5500 8
* 5500 5
* 5500 1
+ 12773 12774
= 12772 12775
all 12776
spec 74 1048 1665
spec 12777 5 12778
spec 12771 4929 12779
subst 12713 12716 12679 12768 12780
refl 12710
law 12782
subst 12712 12704 12679 12781 12783
+ 1 12707
= 12708 12785
refl 12705
law 12787
subst 12786 12423 12413 12428 12788
subst 12709 12710 12680 12784 12789
* 12530 1
+ 59 6324
= 12791 12792
spec 79 1048 11534
spec 12793 12112 12794
subst 12678 12705 12680 12790 12795
subst 12678 12680 12535 12703 12796
refl 12675
law 12798
subst 12677 12669 12535 12797 12799
+ 1 12672
= 12673 12801
= 12671 1
* 51 4929
+ 238 12804
* 51 5491
+ 3423 12806
= 12807 1
+ 5 12804
+ 17 12806
= 12810 25
spec 56 4929 1665
refl 12809
law 12813
subst 12811 12804 4929 12812 12814
+ 1 12806
= 12807 12816
refl 12805
law 12818
subst 12817 238 5 4386 12819
subst 12808 12809 12112 12815 12820
* 51 25
+ 3423 55
= 12822 12823
* 51 8
+ 238 55
= 12825 12826
all 12827
spec 74 51 1665
spec 12828 5 12829
spec 12824 4929 12830
subst 12803 12805 12112 12821 12831
refl 12670
law 12833
subst 12802 12668 12112 12832 12834
subst 12674 12675 12536 12800 12835
* 12531 1
+ 55 12791
= 12837 12838
spec 4398 12527 4399
spec 12839 12112 12840
subst 12533 12670 12536 12836 12841
subst 12533 12536 12458 12667 12842
* 12528 522
* 12531 12047
= 12845 12837
refl 12844
law 12847
subst 12846 522 12112 12436 12848
* 1 12047
= 12048 12850
= 743 1
+ 12527 51
+ 12530 51
= 12854 1
+ 51 1048
+ 1 12856
+ 5 309
+ 51 8
= 12858 12859
spec 34 1 1665
spec 33 51 12861
spec 12860 1048 12862
+ 1048 51
+ 1 12864
+ 5498 51
+ 5 12866
= 12867 8
+ 5498 1
+ 1 5498
= 12869 12870
spec 15 1048 1665
spec 12871 51 12872
refl 12865
law 12874
subst 12868 12864 12856 12873 12875
+ 12530 1
+ 5 12869
= 12877 12878
spec 22 1048 11404
spec 12879 51 12880
subst 12855 12865 12857 12876 12881
subst 12855 12857 12528 12863 12882
s 12527
= 1 12854
+ 12527 0
s 12886
+ 12530 0
s 12888
= 12889 198
add0 12527
law 12891
refl 12887
law 12893
subst 12890 12886 12527 12892 12894
addS 12527 0
law 12896
subst 12855 12887 12884 12895 12897
refl 12853
law 12899
subst 12885 12853 12884 12898 12900
= 743 198
= 645 1
* 4370 1
* 4372 5
= 12905 1
+ 55 331
+ 238 2539
= 12908 1
+ 1 331
+ 5 2539
= 12911 8
refl 12910
law 12913
subst 12912 331 1048 6330 12914
+ 1 2539
= 12908 12916
refl 12907
law 12918
subst 12917 55 1 3370 12919
subst 12909 12910 12527 12915 12920
spec 4393 1 4400
subst 12906 12907 12527 12921 12922
= 645 64
refl 381
law 12925
subst 12924 376 4370 4426 12926
subst 12903 12904 12527 12923 12927
refl 521
law 12929
subst 12902 381 12527 12928 12930
subst 12852 12884 12853 12901 12931
subst 12852 12853 12528 12883 12932
refl 523
law 12934
subst 12851 521 12528 12933 12935
subst 12526 12844 12529 12849 12936
subst 12526 12529 12458 12843 12937
refl 524
law 12939
subst 12525 523 12458 12938 12940
subst 12050 12459 12061 12524 12941
subst 12050 12061 528 12454 12942
gen 12943
gen 12944
gen 12945
gen 12946
mp 533 12046 12947
intro 12948
imp 500 10820
all 12950
imp 12951 89
all 12952
imp 12953 89
imp 209 12954
all 12955
spec 12955 1 1665
mp 97 12957 3582
intro 12958
imp 380 10820
all 12960
imp 12961 89
all 12962
imp 12963 89
imp 456 12964
imp 12955 12965
all 12966
imp 3236 511
all 12968
imp 12969 89
all 12970
imp 12971 89
imp 102 12972
ind 12955
* 6 117
s 12975
* 12976 1
* 258 0
s 12978
= 12977 12979
imp 12980 89
all 12981
imp 12982 89
imp 3236 12983
all 12984
spec 12970 0 1665
mp 12985 12986 3263
intro 12987
intro 12988
mp 12973 12974 12989
spec 10024 5 10025
mp 107 12991 10027
mp 456 12992 1665
mp 209 1665 12993
= 7 638
imp 12995 89
all 12996
imp 12997 89
* 9506 17
s 12999
= 10830 13000
imp 13001 89
all 13002
imp 13003 89
imp 12998 13004
all 13005
imp 13006 89
all 13007
imp 13008 89
* 461 5
= 13010 11032
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
= 118 117
imp 13017 89
all 13018
imp 13019 89
* 591 5
= 13021 11043
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 4113 13028
imp 10971 13029
imp 9504 13030
imp 9501 13031
imp 9059 1704
imp 322 13033
all 13034
* 762 5
s 11068
= 13036 13037
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 456 13044
imp 9631 13045
imp 13035 13046
imp 9550 13047
all 13048
= 309 596
imp 13050 89
all 13051
imp 13052 89
imp 441 1828
imp 322 13054
all 13055
* 795 5
* 8765 1
s 13058
= 13057 13059
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 456 13066
imp 452 13067
imp 13056 13068
imp 13053 13069
all 13070
all 13071
spec 477 117 1665
spec 13072 17 13073
spec 13049 17 13074
spec 13032 5 13075
mp 437 13076 1665
mp 448 13077 1665
spec 97 17 1665
mp 13020 13078 13079
mp 817 13080 1665
= 7 640
imp 13082 89
all 13083
imp 13084 89
* 11173 17
s 13086
= 11205 13087
imp 13088 89
all 13089
imp 13090 89
imp 13085 13091
all 13092
imp 13093 89
all 13094
imp 13095 89
= 7 866
imp 13097 89
all 13098
imp 13099 89
* 9775 1
* 9806 17
s 13102
= 13101 13103
imp 13104 89
all 13105
imp 13106 89
imp 13100 13107
all 13108
imp 13109 89
all 13110
imp 13111 89
* 132 13087
+ 13113 17
* 11173 13114
s 13115
= 11205 13116
imp 13117 89
all 13118
imp 13119 89
imp 13085 13120
all 13121
* 17 11032
+ 13123 1
spec 13110 13124 1665
* 795 1
= 13126 5
imp 13127 89
all 13128
imp 13129 89
s 11281
* 10879 13131
* 117 13131
+ 13133 5
* 9506 13134
s 13135
= 1 13116
* 11173 1
s 13138
* 132 13139
+ 13140 1
* 11173 13141
s 13142
* 11175 13139
= 13143 13144
* 9806 1
s 13146
* 5 13147
+ 13148 1
* 9806 13149
s 13150
* 9806 5
s 13152
* 13153 13147
= 13151 13154
all 13155
spec 488 9506 1665
spec 13156 117 13157
spec 13145 5 13158
refl 13136
law 13160
subst 13137 13136 13132 13159 13161
imp 3917 89
* 11175 13087
= 11205 13164
imp 13165 89
all 13166
imp 13167 89
* 9806 272
s 13169
= 13126 13170
imp 13171 89
all 13172
imp 13173 89
* 13170 5
= 13126 13175
imp 13176 89
all 13177
imp 13178 89
imp 13174 13179
= 11125 17
imp 13181 89
all 13182
imp 13183 89
= 11125 69
imp 13185 89
all 13186
imp 13187 89
imp 13184 13188
all 13189
* 198 589
s 13191
spec 342 13192 1665
spec 13190 10879 13193
spec 13180 13131 13194
= 13101 13170
imp 13196 89
all 13197
imp 13198 89
imp 11202 13199
spec 13200 1 1665
spec 214 132 10771
spec 345 1 1665
spec 344 132 13203
mp 13085 13204 1665
mp 8912 13202 13205
mp 13163 13206 1665
mp 3548 13201 13207
mp 11209 13195 13208
mp 13168 1665 13209
intro 13210
* 9806 117
s 13212
* 13170 13213
= 13101 13214
imp 13215 89
all 13216
imp 13217 89
subst 3563 1 132 1665 3565
* 866 767
s 13220
* 13221 1
= 13222 5
imp 13223 89
all 13224
imp 13225 89
* 13131 10879
= 1 13164
* 11175 1
* 1 11175
= 13229 13230
spec 66 10879 1665
spec 13231 13131 13232
refl 13132
law 13234
subst 13228 13132 13227 13233 13235
* 8735 1
= 13237 13087
imp 13238 89
all 13239
imp 13240 89
= 13222 13213
imp 13242 89
all 13243
imp 13244 89
* 13213 5
= 13222 13246
imp 13247 89
all 13248
imp 13249 89
imp 13245 13250
* 1286 800
s 13252
* 13253 1
= 13254 17
imp 13255 89
all 13256
imp 13257 89
= 13254 69
imp 13259 89
all 13260
imp 13261 89
imp 13258 13262
all 13263
spec 342 8706 1665
spec 13264 13131 13265
spec 13251 10879 13266
* 8706 17
= 13268 13131
spec 13239 17 1665
mp 13269 13270 1665
intro 13271
mp 13241 13267 13272
subst 13226 13227 13132 13236 13273
subst 13218 132 1 13219 13274
mp 13168 1665 13275
intro 13276
mp 13163 13211 13277
intro 13278
dne 13279
subst 13130 13132 13136 13162 13280
intro 13281
gen 13282
mp 13122 13125 13283
intro 13284
mp 13112 1665 13285
intro 13286
gen 13287
mp 13013 1665 13288
intro 13289
dne 13290
mp 13096 1665 13291
intro 13292
gen 13293
mp 13016 13081 13294
intro 13295
dne 13296
mp 13009 1665 13297
intro 13298
gen 13299
mp 12953 12994 13300
intro 13301
dne 13302
intro 13303
intro 13304
gen 13305
mp 12967 12990 13306
mp 12956 12959 13307
intro 13308
intro 13309
gen 13310
gen 13311
mp 520 12949 13312
intro 13313
* 17 4184
+ 13315 5
* 117 13316
s 13317
= 13318 1
* 17 17
* 5 13320
* 1 13321
+ 1369 3856
+ 13322 13323
+ 51 13324
s 426
* 13326 4184
= 1 13327
= 13327 1
+ 51 3856
+ 51 1369
* 13330 13331
+ 51 4929
* 13333 4219
= 13334 1
+ 13322 3856
+ 13331 13336
* 5 12054
+ 13338 4929
+ 4219 13339
= 13340 1
+ 1369 13336
+ 51 13342
+ 4218 13339
+ 51 13344
= 13345 309
+ 13338 1
+ 4218 13347
+ 4218 1
+ 13338 13349
= 13348 13350
+ 4223 8
+ 5 4224
= 13352 13353
all 13354
spec 34 1369 1665
spec 13355 13322 13356
spec 13351 3856 13357
refl 13343
law 13359
subst 13346 13342 13324 13358 13360
+ 4219 1
+ 51 13349
= 13362 13363
+ 4394 1
= 13365 12859
all 13366
spec 23 51 1665
spec 13367 1369 13368
spec 13364 13336 13369
subst 13341 13343 13325 13361 13370
* 51 13331
* 3856 13331
+ 13372 13373
* 51 4219
* 4929 4219
+ 13375 13376
= 13377 1
+ 13331 13373
+ 4219 13376
= 13380 13362
= 13376 1
+ 3856 13322
+ 4929 1
+ 1 4929
= 13384 13385
spec 15 3856 1665
spec 13386 13322 13387
* 3856 1369
+ 12353 13389
* 4929 51
* 4929 4218
+ 13391 13392
= 13393 1
+ 3856 13389
+ 4929 13392
= 13396 13384
= 13392 1
* 1 13320
* 5 13399
* 5 12053
* 17 13401
= 13402 1
* 64 13320
spec 12362 13320 12363
* 59 13320
* 69 12053
* 1 12053
= 13407 13408
= 70 1369
spec 66 5 1665
spec 13410 1 13411
refl 13406
law 13413
subst 13409 59 64 13412 13414
= 1 13407
spec 5510 1 5511
spec 84 13320 13417
subst 13416 13406 13400 13418 13414
subst 13403 13406 13404 13415 13419
subst 13403 13404 13322 13405 13420
* 17 1369
* 5 13422
* 117 4218
* 17 13424
= 13425 70
= 13424 1
* 1369 17
* 4218 1
* 5 331
= 13429 13430
spec 85 17 3879
spec 13431 17 13432
* 70 17
* 153 117
= 13435 1048
= 331 1048
spec 66 17 1665
spec 13437 1 13438
refl 13434
law 13440
subst 13436 70 1369 13439 13441
= 1 13435
spec 12292 1 12293
spec 5509 17 13444
subst 13443 13434 13422 13445 13441
subst 13427 13434 13428 13442 13446
subst 13427 13428 13399 13433 13447
refl 13423
law 13449
subst 13426 13422 13399 13448 13450
* 17 331
= 12380 13452
spec 5510 17 5511
spec 13453 1369 13454
subst 13398 13423 13400 13451 13455
subst 13398 13400 13322 13421 13456
refl 13395
law 13458
subst 13397 13389 13322 13457 13459
+ 1 13392
= 13393 13461
spec 53 3856 1665
refl 13390
law 13464
subst 13462 12353 3856 13463 13465
subst 13394 13395 13383 13460 13466
* 4929 309
+ 13391 12380
= 13468 13469
* 5491 8
+ 5494 12289
= 13471 13472
all 13473
spec 74 3856 1665
spec 13474 51 13475
spec 13470 1369 13476
subst 13382 13390 13383 13467 13477
subst 13382 13383 13336 13388 13478
refl 13379
law 13480
subst 13381 13373 13336 13479 13481
+ 1 13376
= 13377 13483
= 13375 1
* 51 51
* 51 1369
+ 13486 13487
* 51 4218
+ 13486 13489
= 13490 1
+ 51 13487
+ 51 13489
= 13493 309
spec 56 1369 1665
refl 13492
law 13496
subst 13494 13487 1369 13495 13497
+ 1 13489
= 13490 13499
spec 56 51 1665
refl 13488
law 13502
subst 13500 13486 51 13501 13503
subst 13491 13492 13331 13498 13504
* 51 309
+ 13486 55
= 13506 13507
spec 12828 51 12829
spec 13508 1369 13509
subst 13485 13488 13331 13505 13510
refl 13374
law 13512
subst 13484 13372 13331 13511 13513
subst 13378 13379 13337 13482 13514
* 13333 1
+ 55 12380
= 13516 13517
spec 4398 3856 4399
spec 13518 13331 13519
subst 13335 13374 13337 13515 13520
subst 13335 13337 13325 13371 13521
* 13330 479
* 13333 4184
= 13524 13516
= 4184 1
+ 1369 51
+ 1 4218
= 13349 13528
spec 15 1369 1665
spec 13529 51 13530
s 1369
= 1 4222
= 4222 1
+ 1369 0
s 13535
= 4244 198
add0 1369
law 13538
refl 13536
law 13540
subst 13537 13535 1369 13539 13541
addS 1369 0
law 13543
subst 13534 13536 13532 13542 13544
refl 13527
law 13546
subst 13533 13527 13532 13545 13547
= 4184 198
refl 479
law 13550
subst 13549 70 1369 13439 13551
subst 13526 13532 13527 13548 13552
subst 13526 13527 13331 13531 13553
refl 13523
law 13555
subst 13525 479 13331 13554 13556
* 1 4184
= 13327 13558
= 13326 1
+ 3856 51
spec 13386 51 13387
s 3856
+ 4929 51
= 1 13564
= 13564 1
+ 3856 0
s 13567
+ 4929 0
s 13569
= 13570 198
add0 3856
law 13572
refl 13568
law 13574
subst 13571 13567 3856 13573 13575
addS 3856 0
law 13577
subst 13566 13568 13563 13576 13578
refl 13561
law 13580
subst 13565 13561 13563 13579 13581
= 13326 198
spec 13437 5 13438
refl 484
law 13585
subst 13583 69 3856 13584 13586
subst 13560 13563 13561 13582 13587
subst 13560 13561 13330 13562 13588
refl 485
law 13590
subst 13559 484 13330 13589 13591
subst 13329 13523 13332 13557 13592
subst 13329 13332 13325 13522 13593
subst 13328 485 13325 13594 13591
+ 13324 51
+ 4218 4929
+ 13338 13597
+ 13598 51
= 13599 1
+ 51 13323
+ 13322 13601
+ 13338 309
+ 51 13347
= 13603 13604
* 17 12075
+ 13606 8
+ 13606 1
+ 5 13608
= 13607 13609
all 13610
spec 34 13322 1665
spec 13611 51 13612
spec 13605 13323 13613
+ 13323 51
+ 13322 13615
+ 13597 51
+ 13338 13617
= 13618 13347
= 13617 1
+ 1369 13330
+ 4218 309
= 13622 13363
spec 13355 51 13356
spec 13623 3856 13624
+ 1369 13561
+ 4218 13564
= 13627 13349
refl 13626
law 13629
subst 13628 13561 13330 13562 13630
+ 13597 1
+ 4218 13384
= 13632 13633
+ 4223 5
+ 13635 1
= 13636 13352
all 13637
spec 23 1369 1665
spec 13638 3856 13639
spec 13634 51 13640
subst 13620 13626 13621 13631 13641
subst 13620 13621 13601 13625 13642
refl 13616
law 13644
subst 13619 13615 13601 13643 13645
+ 13598 1
+ 13338 13632
= 13647 13648
+ 13606 5
+ 13650 1
= 13651 13607
all 13652
spec 23 13322 1665
spec 13653 13323 13654
spec 13649 51 13655
subst 13600 13616 13602 13646 13656
subst 13600 13602 13325 13614 13657
s 13324
= 1 13599
+ 13324 0
s 13661
+ 13598 0
s 13663
= 13664 198
add0 13324
law 13666
refl 13662
law 13668
subst 13665 13661 13324 13667 13669
addS 13324 0
law 13671
subst 13600 13662 13659 13670 13672
refl 13596
law 13674
subst 13660 13596 13659 13673 13675
= 13318 198
= 13317 1
* 1 3856
+ 13679 5
+ 1 13680
* 17 13681
* 5 4929
+ 13683 17
+ 5 13684
* 117 13685
= 13686 1
* 17 13680
+ 70 13688
* 117 13684
+ 153 13690
= 13691 1
+ 1369 13688
+ 4218 13690
= 13694 13349
= 13690 1
* 17 13679
+ 13697 69
* 117 13683
+ 13699 426
= 13700 1
+ 13322 69
+ 13338 426
= 13703 13347
refl 13702
law 13705
subst 13704 69 3856 13584 13706
+ 1 426
= 13700 13708
= 13699 1
* 17 3856
* 1 13711
* 5 12725
= 13713 59
= 12725 1
* 3856 17
spec 13453 17 13454
* 69 17
= 12731 1048
refl 13718
law 13720
subst 13719 69 3856 13584 13721
= 1 12731
* 117 70
= 1225 13724
spec 12292 5 12293
spec 13725 17 13726
subst 13723 13718 13711 13727 13721
subst 13715 13718 13716 13722 13728
subst 13715 13716 13321 13717 13729
refl 13712
law 13731
subst 13714 13711 13321 13730 13732
* 1369 3856
spec 13431 3856 13432
* 70 3856
* 153 4929
= 13737 12052
refl 13736
law 13739
subst 13738 70 1369 13439 13740
= 1 13737
spec 5509 3856 13444
subst 13742 13736 13697 13743 13740
subst 13710 13736 13734 13741 13744
subst 13710 13734 13712 13735 13745
subst 13710 13712 13322 13733 13746
refl 13698
law 13748
subst 13709 13697 13322 13747 13749
subst 13701 13702 13336 13707 13750
+ 13683 1
* 117 13752
+ 13699 331
= 13753 13754
spec 12262 13679 12263
spec 13755 5 13756
subst 13696 13698 13336 13751 13757
refl 13693
law 13759
subst 13695 13688 13336 13758 13760
+ 1 13690
= 13691 13762
refl 13689
law 13764
subst 13763 70 1369 13439 13765
subst 13692 13693 13342 13761 13766
spec 12262 1 12263
spec 11471 13680 13768
subst 13687 13689 13342 13767 13769
subst 13687 13342 13324 13358 13770
= 13317 331
= 13316 1
+ 13680 1
+ 13684 5
= 13775 1
+ 13679 13
+ 13683 8
+ 5 13752
= 13778 13779
* 17 5491
+ 13781 8
+ 13781 1
+ 5 13783
= 13782 13784
all 13785
spec 34 13679 1665
spec 13786 1 13787
spec 13780 5 13788
+ 13679 8
+ 13683 18
= 13791 13752
refl 13790
law 13793
subst 13792 8 13 11653 13794
+ 13684 1
+ 13683 25
= 13796 13797
+ 13781 5
+ 13799 1
= 13800 13782
all 13801
spec 23 13679 1665
spec 13802 5 13803
spec 13798 1 13804
subst 13776 13790 13777 13795 13805
subst 13776 13777 13681 13789 13806
= 13316 13
= 13315 1
* 5 13331
* 17 4219
= 13811 1
+ 5 13679
spec 10793 13679 10794
* 5 1369
+ 11455 13815
* 17 4218
+ 11458 13817
= 13818 1
+ 5 13815
+ 17 13817
= 13821 25
= 13817 1
* 64 17
spec 12362 17 12363
* 59 17
* 69 117
= 13827 1048
refl 13826
law 13829
subst 13828 59 64 13412 13830
= 1 13827
spec 84 17 13417
subst 13832 13826 13815 13833 13830
subst 13823 13826 13824 13831 13834
subst 13823 13824 13679 13825 13835
refl 13820
law 13837
subst 13822 13815 13679 13836 13838
+ 1 13817
= 13818 13840
refl 13816
law 13842
subst 13841 11455 5 6125 13843
subst 13819 13820 13813 13839 13844
spec 11487 1369 11488
subst 13812 13816 13813 13845 13846
subst 13812 13813 13680 13814 13847
= 13315 70
refl 480
law 13850
subst 13849 479 13331 13554 13851
subst 13809 13810 13680 13848 13852
refl 481
law 13854
subst 13808 480 13680 13853 13855
subst 13773 13774 13681 13807 13856
refl 482
law 13858
subst 13772 481 13681 13857 13859
subst 13678 13682 13324 13771 13860
refl 483
law 13862
subst 13677 482 13324 13861 13863
subst 13319 13659 13596 13676 13864
subst 13319 13596 13325 13658 13865
subst 13319 13325 485 13595 13866
gen 13867
gen 13868
gen 13869
mp 489 13314 13870
intro 13871
* 8088 5
* 8706 1
s 13874
= 13873 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
= 58 272
imp 13883 89
all 13884
spec 9503 198 1665
spec 313 1 1665
mp 313 13886 13887
= 118 132
imp 13889 89
all 13890
imp 13891 89
imp 712 191
imp 9354 13893
spec 3253 17 3254
spec 13894 117 13895
+ 198 5
= 13897 17
spec 498 5 1665
+ 6 17
= 13900 1
+ 51 13
+ 173 5
= 1 13903
= 13903 1
+ 6386 5
= 13906 1
+ 51 18
= 13908 309
refl 12859
law 13910
subst 13909 8 13 11653 13911
+ 6386 1
+ 51 25
= 13913 13914
spec 13367 5 13368
spec 13915 1 13916
subst 13907 12859 13902 13912 13917
= 13903 13
= 173 1
spec 10793 51 10794
= 1 6413
= 6413 1
= 6420 198
add0 5
law 13925
refl 3455
law 13927
subst 13924 3454 5 13926 13928
addS 5 0
law 13930
subst 13923 3455 6 13929 13931
refl 3449
law 13933
subst 13922 3449 6 13932 13934
subst 13920 3449 4394 13921 13935
refl 7
law 13937
subst 13919 6 4394 13936 13938
subst 13905 13365 13902 13918 13939
subst 13904 7 13902 13940 13938
+ 309 5
spec 13367 1 13368
spec 13366 5 13943
= 13900 42
refl 13897
law 13946
subst 13945 198 309 3475 13947
subst 13901 13942 13902 13944 13948
subst 13901 13902 7 13941 13949
subst 13901 7 17 1665 13950
mp 13898 13899 13951
intro 13952
mp 500 13896 13953
mp 13892 13954 1665
mp 4113 13888 13955
* 9653 5
s 13237
= 13957 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
* 8088 1
* 8087 8087
* 8087 13967
s 13968
= 13966 13969
imp 13970 89
all 13971
= 309 8087
imp 13973 89
all 13974
imp 13975 89
spec 424 457 1665
= 309 645
imp 13978 89
all 13979
imp 13980 89
imp 322 13981
imp 10979 13982
spec 329 173 1665
spec 13983 272 13984
mp 10975 13985 11010
mp 9550 13986 1665
mp 13976 13977 13987
* 640 767
s 13989
* 13990 5
s 13222
= 13991 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
* 638 9652
* 4143 14000
+ 14001 5
* 9653 14002
= 14003 13958
imp 14004 89
all 14005
imp 14006 89
* 376 8087
* 4183 14008
+ 14009 1
spec 13997 14010 1665
* 8088 14010
* 8706 14009
s 14013
= 14012 14014
spec 14005 14009 1665
= 14003 1
* 8088 14009
+ 14018 13966
* 9653 14001
+ 14020 13957
= 14021 1
+ 14018 13969
* 9652 9652
* 9652 14024
s 14025
+ 14020 14026
= 14027 1
* 590 14009
s 14029
+ 14018 14030
* 8644 14001
s 14032
+ 14020 14033
= 14034 1
+ 8088 590
* 14036 14009
s 14037
+ 9653 8644
* 14039 14001
s 14040
* 1 14001
s 14042
= 14041 14043
= 1 8735
= 8735 1
+ 376 173
* 14047 589
s 14048
+ 638 376
* 14050 596
s 14051
= 14052 1
+ 8087 590
s 14054
= 1 14039
+ 9653 1
+ 9652 1
s 14058
= 14057 14059
spec 11 8087 1665
spec 14060 590 14061
refl 14036
law 14063
subst 14056 14036 14055 14062 14064
= 14052 198
* 14050 1
+ 648 381
= 14067 14068
+ 640 5
* 14070 1
+ 10251 59
= 14071 14072
all 14073
spec 80 376 1665
spec 14074 173 14075
spec 14069 589 14076
refl 14049
law 14078
subst 14066 14048 14054 14077 14079
subst 14053 14055 14036 14065 14080
s 3869
= 8735 14082
+ 376 17
s 14084
= 1 14050
addS 376 17
law 14087
refl 14047
law 14089
subst 14086 14047 14085 14088 14090
= 640 198
+ 638 117
= 1 14093
refl 14084
law 14095
subst 14094 14084 132 1665 14096
refl 638
law 14098
subst 14092 132 14084 14097 14099
subst 11624 14085 14047 14091 14100
refl 8706
law 14102
subst 14083 638 14047 14101 14103
subst 14046 14049 14036 14081 14104
subst 14045 8706 14036 14105 14103
refl 14038
law 14107
subst 14044 14036 8706 14106 14108
+ 14018 14029
s 14110
+ 14020 14032
s 14112
= 14113 198
= 1 14040
* 14039 1
* 9653 1
* 8644 1
+ 14117 14118
= 14116 14119
+ 13990 5
* 14121 1
* 13990 1
+ 14123 59
= 14122 14124
all 14125
spec 80 8088 1665
spec 14126 590 14127
spec 14120 14009 14128
refl 14037
law 14130
subst 14115 14037 14110 14129 14131
refl 14111
law 14133
subst 14114 14110 14037 14132 14134
addS 14018 14029
law 14136
subst 14035 14111 14038 14135 14137
subst 14035 14038 14014 14109 14138
+ 14020 198
= 14027 14140
= 1 14032
= 14032 1
* 173 4183
* 589 14008
* 14144 14145
* 596 14000
* 1 14147
= 14148 14025
* 376 4143
= 1 14150
= 14150 1
* 173 5
* 376 14153
* 376 17
* 638 14155
= 14156 648
refl 14154
law 14158
subst 14157 14153 589 1665 14159
+ 13683 4218
+ 3856 14161
+ 5 14162
= 1 14156
= 14156 1
+ 5 3856
* 4370 14166
* 4372 12056
= 14168 1
+ 14166 14161
+ 12056 1
+ 17 13384
= 14171 14172
spec 11362 3856 11363
spec 14173 14161 14174
* 51 14166
* 117 14166
+ 14176 14177
* 51 12056
* 132 12056
+ 14179 14180
= 14181 1
+ 14166 14177
+ 12056 14180
= 14184 14171
= 14180 1
+ 4218 13683
spec 4226 13683 4227
* 117 3856
+ 153 14189
* 132 4929
+ 151 14191
= 14192 1
+ 4218 14189
+ 4223 14191
= 14195 4224
= 14191 1
* 5 426
* 17 5481
= 14199 70
refl 14198
law 14201
subst 14200 426 4929 12432 14202
* 4218 17
spec 5506 17 5512
* 153 17
* 151 117
= 14207 1048
refl 14206
law 14209
subst 14208 153 4218 4233 14210
= 1 14207
spec 5521 17 5527
subst 14212 14206 14189 14213 14210
subst 14197 14206 14204 14211 14214
subst 14197 14204 14198 14205 14215
subst 14197 14198 13683 14203 14216
refl 14194
law 14218
subst 14196 14189 13683 14217 14219
+ 1 14191
= 14192 14221
refl 14190
law 14223
subst 14222 153 4218 4233 14224
subst 14193 14194 14187 14220 14225
* 132 25
+ 151 1418
= 14227 14228
* 272 8
+ 2469 1273
= 14230 14231
all 14232
spec 74 117 1665
spec 14233 5 14234
spec 14229 3856 14235
subst 14186 14190 14187 14226 14236
subst 14186 14187 14161 14188 14237
refl 14183
law 14239
subst 14185 14177 14161 14238 14240
+ 1 14180
= 14181 14242
= 14179 1
* 51 3856
+ 238 14245
+ 3423 12804
= 14247 1
+ 5 14245
+ 17 12804
= 14250 25
spec 56 3856 1665
refl 14249
law 14253
subst 14251 14245 3856 14252 14254
+ 1 12804
= 14247 14256
refl 14246
law 14258
subst 14257 238 5 4386 14259
subst 14248 14249 14166 14255 14260
spec 12824 3856 12830
subst 14244 14246 14166 14261 14262
refl 14178
law 14264
subst 14243 14176 14166 14263 14265
subst 14182 14183 14170 14241 14266
spec 4393 14166 4400
subst 14169 14178 14170 14267 14268
subst 14169 14170 14163 14175 14269
* 4370 14153
* 4372 14155
= 14272 4391
= 14155 1
* 6386 5
* 4370 17
= 14276 1
+ 238 69
+ 3423 426
= 14279 1
+ 5 69
+ 17 426
= 14282 25
refl 14281
law 14284
subst 14283 69 3856 13584 14285
= 14279 13708
refl 14278
law 14288
subst 14287 238 5 4386 14289
subst 14280 14281 14166 14286 14290
= 12904 12907
spec 4398 17 4399
spec 14292 5 14293
subst 14277 14278 14166 14291 14294
= 14155 1369
refl 14153
law 14297
subst 14296 173 6386 6431 14298
subst 14274 14275 14166 14295 14299
refl 14271
law 14301
subst 14273 14153 14166 14300 14302
* 1 14155
= 14156 14304
subst 14305 376 4370 4426 14159
subst 14165 14271 14167 14303 14306
subst 14165 14167 14163 14270 14307
subst 14164 14154 14163 14308 14159
* 6386 4367
+ 17 4223
* 4370 14311
= 14312 1
+ 3856 13683
+ 4367 14314
+ 4929 13781
+ 14311 14316
= 14317 1
+ 4218 14314
+ 5 14319
+ 4223 14316
+ 17 14321
= 14322 25
= 14321 1
+ 3856 14187
+ 4223 13781
+ 4929 14326
= 14327 13384
refl 14325
law 14329
subst 14328 14187 14161 14188 14330
+ 4223 13384
+ 4929 4224
= 14332 14333
+ 874 8
+ 874 1
+ 5 14336
= 14335 14337
all 14338
spec 34 4218 1665
spec 14339 3856 14340
spec 14334 13683 14341
subst 14324 14325 14162 14331 14342
refl 14320
law 14344
subst 14323 14319 14162 14343 14345
+ 14311 1
+ 17 4224
= 14347 14348
spec 11362 4218 11363
spec 14349 14314 14350
subst 14318 14320 14163 14346 14351
* 51 4367
* 17 4367
+ 14353 14354
* 51 14311
* 117 14311
+ 14356 14357
= 14358 1
+ 4367 14354
+ 14311 14357
= 14361 14347
= 14357 1
+ 69 13817
* 117 4223
+ 426 14365
= 14366 1
+ 3856 13817
+ 4929 14365
= 14369 13384
= 14365 1
* 3856 117
spec 13453 117 13454
* 426 132
= 14374 4230
refl 13827
law 14376
subst 14375 69 3856 13584 14377
= 1 14374
spec 13725 117 13726
subst 14379 13827 13817 14380 14377
subst 14371 13827 14372 14378 14381
subst 14371 14372 13683 14373 14382
refl 14368
law 14384
subst 14370 13817 13683 14383 14385
+ 1 14365
= 14366 14387
refl 14364
law 14389
subst 14388 69 3856 13584 14390
subst 14367 14368 14314 14386 14391
* 117 25
+ 426 331
= 14393 14394
spec 12262 5 12263
spec 14395 4218 14396
subst 14363 14364 14314 14392 14397
refl 14360
law 14399
subst 14362 14354 14314 14398 14400
+ 1 14357
= 14358 14402
= 14356 1
+ 238 13489
* 51 4223
+ 3423 14406
= 14407 1
+ 5 13489
+ 17 14406
= 14410 25
spec 56 4218 1665
refl 14409
law 14413
subst 14411 13489 4218 14412 14414
+ 1 14406
= 14407 14416
refl 14405
law 14418
subst 14417 238 5 4386 14419
subst 14408 14409 4367 14415 14420
spec 12824 4218 12830
subst 14404 14405 4367 14421 14422
refl 14355
law 14424
subst 14403 14353 4367 14423 14425
subst 14359 14360 14315 14401 14426
spec 14292 4367 14293
subst 14313 14355 14315 14427 14428
subst 14313 14315 14163 14352 14429
* 6386 4183
* 4370 4143
= 14432 12904
refl 14431
law 14434
subst 14433 4183 4367 4430 14435
* 1 4143
= 14150 14437
refl 14144
law 14439
subst 14438 173 6386 6431 14440
subst 14152 14431 14310 14436 14441
subst 14152 14310 14163 14430 14442
subst 14152 14163 14154 14309 14443
subst 14152 14154 8087 14160 14444
subst 14151 14144 8087 14445 14440
* 9652 1
= 14447 14025
= 1 14147
= 14147 1
* 589 376
* 14451 8087
* 596 638
* 14453 9652
* 1 9652
= 14454 14455
spec 3870 376 3871
refl 14452
law 14458
subst 14456 14451 8087 14457 14459
= 1 14454
* 14453 1
* 596 648
= 14462 14463
spec 3897 376 3898
spec 14464 8087 14465
subst 14461 14452 14145 14466 14459
subst 14450 14452 13967 14460 14467
refl 14145
law 14469
subst 14449 14145 13967 14468 14470
refl 13968
law 14472
subst 14448 13967 14145 14471 14473
subst 14149 8087 14144 14446 14474
* 4143 1
* 8644 14476
* 14150 1634
= 14477 14478
* 8690 59
* 645 1796
= 14480 14481
all 14482
* 7025 59
* 1021 70
= 14484 14485
all 14486
all 14487
spec 432 173 1665
spec 14488 589 14489
spec 14483 4183 14490
spec 14479 14008 14491
subst 14143 14146 13968 14475 14492
refl 14029
law 14494
subst 14142 14029 13968 14493 14495
refl 14023
law 14497
subst 14141 13968 14029 14496 14498
subst 14028 14031 14014 14139 14499
+ 14020 1
= 14021 14501
refl 14019
law 14503
subst 14502 13966 13969 1665 14504
subst 14022 14023 14014 14500 14505
+ 14001 1
* 9653 14507
+ 14020 14117
= 14508 14509
* 13990 8
+ 13991 14123
= 14511 14512
all 14513
spec 74 8088 1665
spec 14514 14009 14515
spec 14510 1 14516
subst 14017 14019 14014 14506 14517
mp 14015 14016 14518
intro 14519
mp 14007 14011 14520
intro 14521
mp 13999 1665 14522
intro 14523
gen 14524
mp 13972 13988 14525
intro 14526
dne 14527
mp 13965 1665 14528
intro 14529
gen 14530
mp 13885 13956 14531
intro 14532
dne 14533
mp 13882 1665 14534
intro 14535
gen 14536
mp 455 1665 14537
intro 14538
dne 14539
intro 14540
intro 14541
intro 14542
intro 14543
gen 14544
gen 14545
gen 14546
gen 14547
mp 478 13872 14548
intro 14549
* 5481 69
= 14551 1
* 117 83
* 117 69
* 132 14554
= 14555 1
* 117 12361
* 151 153
= 1 14558
spec 5521 70 5527
refl 428
law 14561
subst 14559 428 14557 14560 14562
= 14555 1418
= 14554 1
* 17 153
= 1 14566
= 14566 1
= 14566 70
refl 12361
law 14570
subst 14569 70 1369 13439 14571
subst 14568 13815 13679 13836 14572
subst 14567 12361 13679 14573 14571
* 17 64
= 14189 1
* 1 69
= 14198 59
refl 14577
law 14579
subst 14578 69 3856 13584 14580
* 1369 5
spec 13431 5 13432
* 70 5
= 14206 1369
refl 14584
law 14586
subst 14585 70 1369 13439 14587
= 1 14206
spec 5509 5 13444
subst 14589 14584 14575 14590 14587
subst 14576 14584 14582 14588 14591
subst 14576 14582 14577 14583 14592
subst 14576 14577 13679 14581 14593
= 14554 331
refl 83
law 14596
subst 14595 59 64 13412 14597
subst 14565 14575 13679 14594 14598
subst 14565 13679 12361 14574 14599
refl 14553
law 14601
subst 14564 83 12361 14600 14602
subst 14556 14557 428 14563 14603
spec 12740 59 12741
subst 14552 14553 428 14604 14605
gen 14606
gen 14607
gen 14608
gen 14609
mp 433 14550 14610
intro 14611
spec 415 1 1665
mp 322 14613 1665
* 173 1
* 17 13320
s 14616
= 14615 14617
imp 14618 89
all 14619
imp 14620 89
s 59
* 6 14622
= 14623 419
spec 14619 14622 1665
s 64
* 198 14626
* 1 1
* 1 14628
s 14629
= 14627 14630
subst 4954 5 198 1665 4956
* 6 5
s 14633
* 8323 14634
= 14635 1
+ 14628 14629
+ 14628 14637
+ 14628 14638
+ 1 14639
+ 1 14640
+ 1 14641
+ 51 14642
+ 51 14643
* 198 198
* 198 14645
s 14646
* 6 6
* 6 14648
s 14649
= 1 14650
= 14650 1
+ 14643 51
+ 417 418
+ 417 14654
+ 417 14655
+ 5 14656
+ 5 14657
+ 5 14658
+ 51 14659
+ 14660 51
= 14661 1
+ 14642 51
+ 51 14663
+ 14659 51
+ 51 14665
= 14666 309
= 14665 1
+ 51 14641
+ 1 14669
spec 12860 14641 12862
+ 14641 51
+ 1 14672
+ 14658 51
+ 5 14674
= 14675 8
= 14674 1
+ 51 14640
+ 1 14678
spec 12860 14640 12862
+ 14640 51
+ 1 14681
+ 14657 51
+ 5 14683
= 14684 8
= 14683 1
+ 51 14639
+ 1 14687
spec 12860 14639 12862
+ 14639 51
+ 1 14690
+ 14656 51
+ 5 14692
= 14693 8
= 14692 1
+ 51 14638
+ 14628 14696
+ 417 309
+ 417 1
+ 51 14699
= 14698 14700
+ 13320 8
+ 13320 1
+ 5 14703
= 14702 14704
all 14705
spec 34 14628 1665
spec 14706 51 14707
spec 14701 14638 14708
+ 14638 51
+ 14628 14710
+ 14655 51
+ 417 14712
= 14713 14699
= 14712 1
+ 51 14637
+ 14628 14716
spec 14701 14637 14708
+ 14637 51
+ 14628 14719
+ 14654 51
+ 417 14721
= 14722 14699
= 14721 1
+ 51 14629
+ 14628 14725
spec 14701 14629 14708
+ 14629 51
+ 14628 14728
+ 418 51
+ 417 14730
= 14731 14699
+ 418 1
+ 1 418
= 14733 14734
spec 15 14629 1665
spec 14735 51 14736
refl 14729
law 14738
subst 14732 14728 14725 14737 14739
+ 14654 1
+ 417 14733
= 14741 14742
+ 13320 5
+ 14744 1
= 14745 14702
all 14746
spec 23 14628 1665
spec 14747 14629 14748
spec 14743 51 14749
subst 14724 14729 14726 14740 14750
subst 14724 14726 14716 14727 14751
refl 14720
law 14753
subst 14723 14719 14716 14752 14754
+ 14655 1
+ 417 14741
= 14756 14757
spec 14747 14637 14748
spec 14758 51 14759
subst 14715 14720 14717 14755 14760
subst 14715 14717 14696 14718 14761
refl 14711
law 14763
subst 14714 14710 14696 14762 14764
+ 14656 1
+ 417 14756
= 14766 14767
spec 14747 14638 14748
spec 14768 51 14769
subst 14695 14711 14697 14765 14770
subst 14695 14697 14687 14709 14771
refl 14691
law 14773
subst 14694 14690 14687 14772 14774
+ 14657 1
+ 5 14766
= 14776 14777
spec 22 14639 11404
spec 14778 51 14779
subst 14686 14691 14688 14775 14780
subst 14686 14688 14678 14689 14781
refl 14682
law 14783
subst 14685 14681 14678 14782 14784
+ 14658 1
+ 5 14776
= 14786 14787
spec 22 14640 11404
spec 14788 51 14789
subst 14677 14682 14679 14785 14790
subst 14677 14679 14669 14680 14791
refl 14673
law 14793
subst 14676 14672 14669 14792 14794
+ 14659 1
+ 5 14786
= 14796 14797
spec 22 14641 11404
spec 14798 51 14799
subst 14668 14673 14670 14795 14800
subst 14668 14670 14643 14671 14801
refl 14664
law 14803
subst 14667 14663 14643 14802 14804
+ 14660 1
+ 51 14796
= 14806 14807
spec 13367 14642 13368
spec 14808 51 14809
subst 14662 14664 14644 14805 14810
s 14643
= 1 14661
+ 14643 0
s 14814
+ 14660 0
s 14816
= 14817 198
add0 14643
law 14819
refl 14815
law 14821
subst 14818 14814 14643 14820 14822
addS 14643 0
law 14824
subst 14662 14815 14812 14823 14825
refl 14653
law 14827
subst 14813 14653 14812 14826 14828
= 14650 198
= 14649 1
+ 1 14628
+ 1 14832
+ 51 14833
* 309 14834
+ 5 417
+ 5 14836
+ 51 14837
* 4394 14838
= 14839 1
+ 1 14638
+ 14834 14841
+ 5 14655
+ 14838 14843
= 14844 1
+ 14833 14841
+ 51 14846
+ 14837 14843
+ 51 14848
= 14849 309
= 14848 1
+ 14832 14841
+ 1 14852
+ 14836 14843
+ 5 14854
= 14855 8
= 14854 1
+ 14628 14841
+ 1 14858
+ 417 14843
+ 5 14860
= 14861 8
+ 417 8
+ 5 14699
= 14863 14864
spec 14706 1 14707
spec 14865 14638 14866
refl 14859
law 14868
subst 14862 14858 14640 14867 14869
+ 14836 1
= 14871 14864
spec 22 14628 11404
spec 14872 14841 14873
subst 14857 14859 14641 14870 14874
refl 14853
law 14876
subst 14856 14852 14641 14875 14877
+ 14837 1
+ 5 14871
= 14879 14880
spec 22 14832 11404
spec 14881 14841 14882
subst 14851 14853 14642 14878 14883
refl 14847
law 14885
subst 14850 14846 14642 14884 14886
+ 14838 1
+ 51 14879
= 14888 14889
spec 13367 14833 13368
spec 14890 14841 14891
subst 14845 14847 14643 14887 14892
* 51 14834
* 1 14834
+ 14894 14895
* 51 14838
* 5 14838
+ 14897 14898
= 14899 1
+ 14834 14895
+ 14838 14898
= 14902 14888
= 14898 1
* 1 14833
+ 52 14905
* 5 14837
+ 11455 14907
= 14908 1
+ 1 14905
+ 5 14907
= 14911 8
= 14907 1
* 1 14832
+ 14628 14914
* 5 14836
+ 417 14916
= 14917 14699
* 5 8
+ 417 59
= 14919 14920
spec 73 1 11508
spec 14921 14628 14922
refl 14915
law 14924
subst 14918 14914 14637 14923 14925
spec 14921 14832 14922
subst 14913 14915 14638 14926 14927
refl 14910
law 14929
subst 14912 14905 14638 14928 14930
+ 1 14907
= 14908 14932
refl 14906
law 14934
subst 14933 52 1 11516 14935
subst 14909 14910 14841 14931 14936
spec 11523 14833 11524
subst 14904 14906 14841 14937 14938
refl 14901
law 14940
subst 14903 14895 14841 14939 14941
+ 1 14898
= 14899 14943
= 14897 1
* 51 14833
+ 13486 14946
* 51 14837
+ 13486 14948
= 14949 1
+ 51 14946
+ 51 14948
= 14952 309
= 14948 1
* 51 14832
+ 55 14955
* 51 14836
+ 238 14957
= 14958 1
+ 1 14955
+ 5 14957
= 14961 8
= 14957 1
* 51 14628
+ 55 14964
* 51 417
+ 238 14966
= 14967 1
+ 1 14964
+ 5 14966
= 14970 8
spec 56 14628 1665
refl 14969
law 14973
subst 14971 14964 14628 14972 14974
+ 1 14966
= 14967 14976
refl 14965
law 14978
subst 14977 55 1 3370 14979
subst 14968 14969 14832 14975 14980
spec 12828 1 12829
spec 12827 14628 14982
subst 14963 14965 14832 14981 14983
refl 14960
law 14985
subst 14962 14955 14832 14984 14986
+ 1 14957
= 14958 14988
refl 14956
law 14990
subst 14989 55 1 3370 14991
subst 14959 14960 14833 14987 14992
spec 12827 14832 14982
subst 14954 14956 14833 14993 14994
refl 14951
law 14996
subst 14953 14946 14833 14995 14997
+ 1 14948
= 14949 14999
refl 14947
law 15001
subst 15000 13486 51 13501 15002
subst 14950 14951 14834 14998 15003
spec 13508 14833 13509
subst 14945 14947 14834 15004 15005
refl 14896
law 15007
subst 14944 14894 14834 15006 15008
subst 14900 14901 14842 14942 15009
spec 4398 1 4399
spec 4397 14834 15011
subst 14840 14896 14842 15010 15012
subst 14840 14842 14643 14893 15013
* 309 14645
* 4394 14648
= 15016 4395
= 14648 1
* 309 309
* 4394 4394
= 15020 1
+ 309 14832
spec 13366 14832 13943
* 1 309
+ 13506 15024
* 51 4394
* 5 4394
+ 15026 15027
= 15028 1
+ 309 15024
+ 4394 15027
= 15031 13365
= 15027 1
+ 52 14628
+ 11455 417
+ 1 417
= 15035 15036
refl 15034
law 15038
subst 15037 52 1 11516 15039
spec 11523 1 11524
subst 15033 15034 14832 15040 15041
refl 15030
law 15043
subst 15032 15024 14832 15042 15044
+ 1 15027
= 15028 15046
= 15026 1
+ 13486 238
= 15049 1
+ 51 55
+ 51 238
= 15052 309
refl 15051
law 15054
subst 15053 55 1 3370 15055
+ 1 238
= 15049 15057
refl 13507
law 15059
subst 15058 13486 51 13501 15060
subst 15050 15051 309 15056 15061
spec 13508 1 13509
subst 15048 13507 309 15062 15063
refl 15025
law 15065
subst 15047 13506 309 15064 15066
subst 15029 15030 15022 15045 15067
spec 4397 309 15011
subst 15021 15025 15022 15068 15069
subst 15021 15022 14834 15023 15070
* 309 198
* 4394 6
= 15073 4395
refl 15072
law 15075
subst 15074 198 309 3475 15076
* 1 6
= 14648 15078
refl 14645
law 15080
subst 15079 198 309 3475 15081
subst 15018 15072 15019 15077 15082
subst 15018 15019 14834 15071 15083
refl 15015
law 15085
subst 15017 14645 14834 15084 15086
* 1 14648
= 14649 15088
refl 14646
law 15090
subst 15089 198 309 3475 15091
subst 14831 15015 14835 15087 15092
subst 14831 14835 14643 15014 15093
refl 14647
law 15095
subst 14830 14646 14643 15094 15096
subst 14652 14812 14653 14829 15097
subst 14652 14653 14644 14811 15098
subst 14651 14647 14644 15099 15096
+ 51 309
+ 51 14832
* 15101 15102
+ 51 4394
+ 51 14836
* 15104 15105
= 15106 1
+ 1 14841
+ 51 15108
+ 15102 15109
+ 5 14843
+ 51 15111
+ 15105 15112
= 15113 1
+ 14832 15109
+ 51 15115
+ 14836 15112
+ 51 15117
= 15118 309
= 15117 1
+ 14628 15109
+ 1 15121
+ 417 15112
+ 5 15123
= 15124 8
= 15123 1
+ 14628 15108
+ 51 15127
+ 417 15111
+ 51 15129
= 15130 309
= 15129 1
spec 14865 14841 14866
subst 15132 14859 14641 14870 15133
refl 15128
law 15135
subst 15131 15127 14641 15134 15136
spec 14701 15108 14708
subst 15126 15128 14669 15137 15138
refl 15122
law 15140
subst 15125 15121 14669 15139 15141
spec 14872 15109 14873
subst 15120 15122 14670 15142 15143
subst 15120 14670 14643 14671 15144
refl 15116
law 15146
subst 15119 15115 14643 15145 15147
+ 15105 1
+ 51 14871
= 15149 15150
spec 13367 14832 13368
spec 15151 15109 15152
subst 15114 15116 14644 15148 15153
* 51 15102
* 309 15102
+ 15155 15156
* 51 15105
* 4394 15105
+ 15158 15159
= 15160 1
+ 15102 15156
+ 15105 15159
= 15163 15149
= 15159 1
+ 1 14637
+ 15102 15166
+ 5 14654
+ 15105 15168
= 15169 1
+ 14832 15166
+ 51 15171
+ 14836 15168
+ 51 15173
= 15174 309
= 15173 1
+ 14628 15166
+ 1 15177
+ 417 15168
+ 5 15179
= 15180 8
spec 14865 14637 14866
refl 15178
law 15183
subst 15181 15177 14841 15182 15184
spec 14872 15166 14873
subst 15176 15178 15108 15185 15186
refl 15172
law 15188
subst 15175 15171 15108 15187 15189
spec 15151 15166 15152
subst 15170 15172 15109 15190 15191
* 1 15102
+ 15155 15193
* 5 15105
+ 15158 15195
= 15196 1
+ 15102 15193
+ 15105 15195
= 15199 15149
= 15195 1
+ 52 14914
+ 11455 14916
= 15203 1
+ 1 14914
+ 5 14916
= 15206 8
refl 15205
law 15208
subst 15207 14914 14637 14923 15209
+ 1 14916
= 15203 15211
refl 15202
law 15213
subst 15212 52 1 11516 15214
subst 15204 15205 15166 15210 15215
spec 11523 14832 11524
subst 15201 15202 15166 15216 15217
refl 15198
law 15219
subst 15200 15193 15166 15218 15220
+ 1 15195
= 15196 15222
= 15158 1
+ 13486 14955
+ 13486 14957
= 15226 1
+ 51 14955
+ 51 14957
= 15229 309
refl 15228
law 15231
subst 15230 14955 14832 14984 15232
= 15226 14988
refl 15225
law 15235
subst 15234 13486 51 13501 15236
subst 15227 15228 15102 15233 15237
spec 13508 14832 13509
subst 15224 15225 15102 15238 15239
refl 15194
law 15241
subst 15223 15155 15102 15240 15242
subst 15197 15198 15167 15221 15243
spec 4397 15102 15011
subst 15165 15194 15167 15244 15245
subst 15165 15167 15109 15192 15246
refl 15162
law 15248
subst 15164 15156 15109 15247 15249
+ 1 15159
= 15160 15251
refl 15157
law 15253
subst 15252 15155 15102 15240 15254
subst 15161 15162 15110 15250 15255
* 15104 1
+ 55 4395
= 15257 15258
spec 4398 309 4399
spec 15259 15102 15260
subst 15107 15157 15110 15256 15261
subst 15107 15110 14644 15154 15262
* 198 1
s 15264
* 15101 15265
* 15104 14634
= 15267 15257
= 14634 1
+ 14832 51
+ 14836 51
= 15271 1
+ 51 14628
+ 1 15273
spec 12860 14628 12862
+ 14628 51
+ 1 15276
+ 417 51
+ 5 15278
= 15279 8
= 14699 15036
spec 15 14628 1665
spec 15281 51 15282
refl 15277
law 15284
subst 15280 15276 15273 15283 15285
spec 14872 51 14873
subst 15272 15277 15274 15286 15287
subst 15272 15274 15102 15275 15288
s 14832
= 1 15271
+ 14832 0
s 15292
+ 14836 0
s 15294
= 15295 198
add0 14832
law 15297
refl 15293
law 15299
subst 15296 15292 14832 15298 15300
addS 14832 0
law 15302
subst 15272 15293 15290 15301 15303
refl 15270
law 15305
subst 15291 15270 15290 15304 15306
= 14634 198
= 14633 1
* 309 1
* 4394 5
= 15311 1
+ 55 14628
+ 238 417
= 15314 15036
refl 15313
law 15316
subst 15315 55 1 3370 15317
spec 4397 1 15011
subst 15312 15313 14832 15318 15319
= 14633 64
refl 15264
law 15322
subst 15321 198 309 3475 15323
subst 15309 15310 14832 15320 15324
refl 15265
law 15326
subst 15308 15264 14832 15325 15327
subst 15269 15290 15270 15307 15328
subst 15269 15270 15102 15289 15329
refl 15266
law 15331
subst 15268 15265 15102 15330 15332
* 1 14634
= 14635 15334
s 198
= 8323 1
+ 309 51
+ 4394 51
= 15339 1
+ 51 3446
+ 51 3449
= 15342 309
refl 15341
law 15344
subst 15343 3446 309 3448 15345
spec 13366 51 13943
subst 15340 15341 15101 15346 15347
s 309
= 1 15339
+ 309 0
s 15351
+ 4394 0
s 15353
= 15354 198
add0 309
law 15356
refl 15352
law 15358
subst 15355 15351 309 15357 15359
addS 309 0
law 15361
subst 15340 15352 15349 15360 15362
refl 15338
law 15364
subst 15350 15338 15349 15363 15365
= 8323 198
refl 15336
law 15368
subst 15367 198 309 3475 15369
subst 15337 15349 15338 15366 15370
subst 15337 15338 15101 15348 15371
* 15336 15265
refl 15373
law 15374
subst 15335 15336 15101 15372 15375
subst 14636 15266 15103 15333 15376
subst 14636 15103 14644 15263 15377
subst 14636 14644 14647 15100 15378
subst 14631 198 5 14632 15379
mp 14624 14625 15380
intro 15381
mp 14621 1665 15382
intro 15383
gen 15384
mp 201 14614 15385
intro 15386
dne 15387
intro 15388
gen 15389
mp 425 14612 15390
intro 15391
spec 203 1 1665
imp 322 3555
spec 194 0 1665
spec 15394 1 15395
mp 322 15396 1665
mp 3554 15397 3566
intro 15398
mp 197 15393 15399
intro 15400
gen 15401
mp 416 15392 15402
intro 15403
imp 403 89
all 15405
= 10045 17
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 693 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
* 198 5
spec 393 15417 1665
spec 15416 17 15418
imp 701 89
all 15420
imp 15421 89
spec 15420 1 1665
imp 10052 701
* 458 1
+ 15425 5
= 15426 589
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 7812 15431
imp 15432 89
imp 15433 7821
all 15434
= 396 596
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
imp 262 15440
imp 15441 89
= 596 264
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 262 15447
imp 15448 89
imp 15442 15449
all 15450
all 15451
spec 407 117 1665
spec 15452 17 15453
spec 15435 5 15454
spec 15424 1 15455
mp 403 15456 1665
mp 271 15423 15457
intro 15458
mp 15422 1665 15459
intro 15460
gen 15461
mp 15406 15419 15462
intro 15463
dne 15464
gen 15465
gen 15466
gen 15467
mp 414 15404 15468
intro 15469
mp 402 1665 10191
intro 15471
dne 15472
mp 262 1665 15473
mp 400 1665 1665
intro 15475
intro 15476
mp 402 1665 15477
intro 15478
dne 15479
spec 541 1 1665
= 1 10204
subst 15482 396 132 1665 10214
subst 3915 396 264 10215 15483
mp 265 15481 15484
intro 15485
mp 543 1665 15486
intro 15487
gen 15488
mp 399 15480 15489
intro 15490
dne 15491
mp 268 15474 15492
intro 15493
intro 15494
gen 15495
gen 15496
gen 15497
gen 15498
mp 408 15470 15499
intro 15500
= 382 173
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
imp 380 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 392 15511
all 15512
+ 14615 5
= 15514 0
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 3220 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
ind 392
+ 58 0
= 15526 0
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 313 15531
imp 15532 89
spec 15522 0 1665
mp 313 1665 13887
* 198 0
+ 15536 0
= 15537 0
spec 15528 0 1665
* 6 0
+ 15540 0
= 15541 1
mul0 198
law 15543
add0 15536
law 15545
subst 15542 15536 0 15544 15546
mp 15538 15539 15547
intro 15548
mp 15530 15535 15549
intro 15550
mp 15533 15534 15551
intro 15552
mp 15524 15525 15553
+ 648 5
= 15555 376
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 12998 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
mp 386 1665 1665
intro 15566
intro 15567
mp 388 1665 15568
intro 15569
dne 15570
+ 10251 5
= 15572 638
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 13085 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
= 6 376
imp 15583 89
= 8026 638
imp 15585 89
all 15586
imp 15587 89
+ 648 173
= 15589 376
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15588 15594
imp 15595 89
spec 15580 6 1665
imp 13920 89
= 8031 5
imp 15599 89
all 15600
imp 15601 89
imp 15598 15602
imp 3250 15603
spec 215 6 1665
spec 15604 376 15605
mp 9375 15606 1665
mp 15584 15607 1665
mp 15588 1665 15608
+ 381 6
= 15610 173
spec 15591 1 1665
+ 645 173
= 15613 1
s 382
s 10236
= 15616 198
refl 15615
law 15618
subst 15617 382 17 1665 15619
addS 381 5
law 15621
subst 15614 15615 173 15620 15622
mp 15611 15612 15623
intro 15624
mp 15593 15609 15625
intro 15626
mp 15596 15597 15627
intro 15628
mp 15582 1665 15629
intro 15630
+ 648 0
= 15632 376
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 10979 15637
imp 15638 89
spec 15580 0 1665
spec 313 117 1665
mp 10979 1665 15641
* 376 198
+ 15643 0
= 15644 173
spec 15634 198 1665
+ 10676 0
= 15647 1
+ 381 376
= 10518 1
+ 64 1
+ 64 173
= 15651 15652
= 1 638
= 1 173
refl 6
law 15656
subst 15655 6 376 1665 15657
refl 376
law 15659
subst 15654 376 6 15658 15660
+ 58 6
refl 15662
law 15663
subst 15653 6 376 15661 15664
subst 15650 15610 173 15623 15665
mulS 376 1
law 15667
add0 15643
law 15669
subst 15648 15643 15649 15668 15670
subst 15648 15649 173 15666 15671
mp 15645 15646 15672
intro 15673
mp 15636 15642 15674
intro 15675
mp 15639 15640 15676
intro 15677
mp 15582 1665 15678
intro 15679
mp 15584 15631 15680
intro 15681
dne 15682
mp 15582 1665 15683
intro 15684
gen 15685
mp 385 15571 15686
intro 15687
dne 15688
intro 15689
mp 388 1665 10409
intro 15691
dne 15692
mp 380 15690 15693
mp 15565 1665 15694
intro 15695
gen 15696
mp 391 1665 15697
intro 15698
dne 15699
intro 15700
gen 15701
mp 15513 15554 15702
gen 15703
mp 394 15501 15704
intro 15705
= 8 376
imp 15707 89
all 15708
imp 15709 89
imp 15710 361
imp 322 15711
all 15712
imp 15713 365
imp 15714 89
imp 15715 89
imp 322 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 373 15721
all 15722
imp 1579 361
imp 322 15724
all 15725
imp 15726 205
imp 15727 89
imp 15728 89
imp 322 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
ind 373
= 59 173
imp 15736 89
all 15737
imp 15738 89
imp 1579 15739
imp 322 15740
all 15741
imp 107 89
imp 15742 15743
imp 15744 89
imp 15745 89
imp 313 15746
imp 15747 89
spec 15732 198 1665
= 309 0
imp 15750 89
all 15751
imp 15752 89
spec 186 0 1665
imp 113 322
imp 318 15755
all 15756
spec 130 51 1665
spec 15757 1 15758
spec 15756 0 15759
mp 322 15760 1665
mp 1579 15761 1665
mp 15753 15754 15762
intro 15763
dne 15764
intro 15765
intro 15766
gen 15767
mp 15742 1665 15768
mp 107 15769 10027
intro 15770
mp 15745 15535 15771
intro 15772
mp 15748 15749 15773
intro 15774
mp 15734 15735 15775
= 8 638
imp 15777 89
all 15778
imp 15779 89
imp 15780 361
imp 322 15781
all 15782
imp 712 89
imp 15783 15784
imp 15785 89
imp 15786 89
imp 322 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
* 5 173
= 309 15793
imp 15794 89
all 15795
imp 15796 89
* 17 376
= 59 15798
imp 15799 89
all 15800
imp 15801 89
imp 15710 15802
imp 322 15803
all 15804
= 118 15793
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 15805 15810
imp 15811 89
imp 15812 89
imp 15797 15813
imp 15814 89
spec 15790 15078 1665
= 309 173
imp 15817 89
all 15818
imp 15819 89
spec 329 1 1665
spec 328 6 15821
mp 322 15822 1665
spec 313 5 1665
mp 15820 15823 15824
mp 15797 1665 15825
imp 15655 89
= 70 117
imp 15828 89
all 15829
imp 15830 89
= 70 153
imp 15832 89
all 15833
imp 15834 89
imp 15831 15835
spec 342 1 1665
spec 341 5 15837
spec 15836 173 15838
imp 441 493
imp 322 15840
spec 15841 1 1665
mp 322 15842 1665
spec 344 17 13203
spec 214 173 10771
mp 15710 15845 1665
mp 15827 15846 1665
mp 380 15844 15847
mp 357 15843 15848
mp 361 15839 15849
mp 15802 1665 15850
intro 15851
= 64 15793
spec 15800 5 1665
= 1369 15798
subst 3563 1 173 1665 3565
* 1 376
= 381 15857
spec 66 173 1665
spec 15858 5 15859
subst 15855 173 1 15856 15860
mp 15853 15854 15861
intro 15862
mp 15802 1665 15863
intro 15864
mp 15827 15852 15865
intro 15866
dne 15867
intro 15868
intro 15869
gen 15870
mp 15805 1665 15871
= 8 15793
imp 15873 89
all 15874
imp 15875 89
spec 9164 1 9165
spec 10926 15078 15877
mp 126 15878 1665
spec 352 1 1665
spec 351 6 15880
mp 15820 15881 15824
mp 15876 15879 15882
mp 15809 15872 15883
intro 15884
mp 15812 15826 15885
intro 15886
mp 15815 15816 15887
intro 15888
intro 15889
mp 126 1665 1665
intro 15891
intro 15892
mp 366 1665 15893
intro 15894
dne 15895
mp 126 15890 15896
intro 15897
mp 364 1665 1665
intro 15899
intro 15900
mp 366 1665 15901
intro 15902
dne 15903
mp 364 15898 15904
intro 15905
mp 367 1665 1665
intro 15907
intro 15908
mp 369 1665 15909
intro 15910
dne 15911
mp 367 15906 15912
intro 15913
mp 369 1665 9332
intro 15915
dne 15916
mp 322 15914 15917
intro 15918
mp 370 15919 1665
mp 15792 1665 15920
intro 15921
gen 15922
mp 372 1665 15923
intro 15924
dne 15925
intro 15926
gen 15927
mp 15723 15776 15928
gen 15929
mp 375 15706 15930
intro 15931
+ 11458 1
= 15933 69
imp 15934 89
all 15935
imp 15936 89
= 25 11458
imp 15938 89
all 15939
imp 15940 89
= 118 12251
imp 15942 89
all 15943
imp 15944 89
+ 12251 1
= 15946 5
imp 15947 89
all 15948
imp 15949 89
imp 15950 126
imp 15945 15951
spec 10927 11455 10928
spec 15952 59 15953
= 5 11455
spec 10774 11455 10775
= 1 11458
refl 11455
law 15958
subst 15957 11455 5 6125 15959
mp 15955 15956 15960
mp 15941 15954 15961
= 15946 153
imp 15963 89
all 15964
imp 15965 89
imp 322 15966
imp 13020 15967
= 152 2539
imp 15969 89
all 15970
imp 15971 89
imp 113 15972
imp 10971 15973
all 15974
= 2505 153
imp 15976 89
all 15977
imp 15978 89
imp 113 15979
imp 2902 15980
all 15981
all 15982
spec 162 5 1665
spec 15983 5 15984
spec 15975 51 15985
spec 15968 1 15986
mp 9367 15987 9369
mp 322 15988 1665
mp 15937 15962 15989
intro 15990
gen 15991
gen 15992
mp 353 15932 15993
intro 15994
+ 6413 1
= 15996 3449
imp 15997 89
all 15998
imp 15999 89
= 2340 18
imp 16001 89
all 16002
imp 16003 89
imp 16004 1319
all 16005
spec 171 5 1665
spec 16006 1 16007
spec 169 51 16008
= 174 3449
imp 16010 89
all 16011
imp 16012 89
= 15996 173
imp 16014 89
all 16015
imp 16016 89
+ 4405 1
= 16018 376
imp 16019 89
all 16020
imp 16021 89
= 16018 5
imp 16023 89
all 16024
imp 16025 89
imp 3250 16026
imp 16022 16027
+ 4407 1
= 16029 17
imp 16030 89
all 16031
imp 16032 89
= 16029 5
imp 16034 89
all 16035
imp 16036 89
imp 113 16037
imp 16033 16038
all 16039
spec 130 3449 1665
spec 16040 6 16041
spec 16028 3446 16042
= 3449 6
imp 13923 16026
spec 115 3449 1665
spec 16045 6 16046
subst 15655 6 4394 13936 15657
subst 13923 4394 6 16048 13921
mp 16044 16047 16049
mp 16017 16043 16050
= 7 3449
imp 16052 89
all 16053
imp 16054 89
= 742 173
imp 16056 89
all 16057
imp 16058 89
imp 191 3250
imp 16059 16060
spec 7229 198 7230
spec 16061 3446 16062
mp 178 16063 1665
= 198 3446
spec 3441 3446 3442
subst 3450 3446 309 3448 3466
subst 3440 309 3446 16067 3475
mp 16065 16066 16068
mp 16055 16064 16069
mp 16013 16051 16070
mp 16000 16009 16071
intro 16072
gen 16073
gen 16074
mp 346 15995 16075
intro 16076
= 1418 426
imp 16078 89
all 16079
imp 16080 89
* 117 64
= 16082 69
spec 16079 64 1665
* 132 3856
= 16085 1
* 331 5
* 2539 17
= 16088 1369
refl 16087
law 16090
subst 16089 331 17 1665 16091
= 1 16088
spec 6337 5 6338
subst 16093 16087 16082 16094 16091
subst 16086 16087 69 16092 16095
mp 16083 16084 16096
intro 16097
mp 16081 1665 16098
intro 16099
gen 16100
mp 334 1665 16101
intro 16102
dne 16103
intro 16104
gen 16105
gen 16106
gen 16107
mp 343 16077 16108
intro 16109
+ 13486 1
= 16111 69
imp 16112 89
all 16113
imp 16114 89
= 309 13486
imp 16116 89
all 16117
imp 16118 89
= 16111 5
imp 16120 89
all 16121
imp 16122 89
imp 16123 322
imp 16119 16124
spec 15757 13486 15758
spec 16125 59 16126
= 51 13486
= 51 1
imp 16129 322
spec 115 51 1665
spec 16130 13486 16131
= 1 13486
refl 13486
law 16134
subst 16133 13486 51 13501 16135
mp 16128 16132 16136
mp 16119 16127 16137
= 16111 153
imp 16139 89
all 16140
imp 16141 89
imp 322 16142
imp 570 16143
= 10990 2539
imp 16145 89
all 16146
imp 16147 89
imp 113 16148
imp 437 16149
all 16150
spec 11005 5 11006
spec 16151 51 16152
spec 16144 1 16153
mp 318 16154 1665
mp 322 16155 1665
mp 16115 16138 16156
intro 16157
intro 16158
gen 16159
gen 16160
mp 330 16110 16161
intro 16162
imp 102 313
spec 180 0 1665
spec 16164 1 16165
mp 102 16166 2700
gen 16167
mp 314 16163 16168
intro 16169
= 51 245
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
imp 243 16175
imp 16176 89
= 51 264
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 262 16182
imp 16183 89
s 5498
+ 16185 1
= 16186 278
imp 16187 89
all 16188
imp 16189 89
+ 283 5498
= 51 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16190 16196
imp 16197 89
imp 16184 16198
imp 256 16199
all 16200
all 16201
imp 16177 89
imp 16202 16203
imp 16204 89
imp 16205 89
imp 16177 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
spec 305 51 1665
s 13486
= 237 16213
imp 16214 89
all 16215
imp 16216 89
* 1 16213
+ 16218 51
= 51 16219
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 16217 16224
imp 16225 89
* 173 51
s 16227
= 7 16228
imp 16229 89
all 16230
imp 16231 89
* 1 16228
+ 16233 5
= 51 16234
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
imp 16232 16239
imp 16240 89
+ 4239 1
* 276 51
s 16243
= 16242 16244
imp 16245 89
all 16246
imp 16247 89
* 1 16244
+ 16249 4218
= 51 16250
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
imp 16248 16255
imp 16256 89
imp 16241 16257
imp 256 16258
all 16259
all 16260
imp 16226 89
imp 16261 16262
imp 16263 89
imp 16264 89
imp 16226 16265
imp 16266 89
spec 16209 51 1665
+ 236 0
= 16269 16213
spec 16215 0 1665
= 16269 1
+ 51 51
= 1 16213
= 16213 1
= 1 16273
= 16273 1
+ 51 0
s 16278
= 16279 198
add0 51
law 16281
refl 16279
law 16283
subst 16280 16278 51 16282 16284
addS 51 0
law 16286
subst 16277 16279 236 16285 16287
refl 16273
law 16289
subst 16276 16273 236 16288 16290
= 16213 198
refl 16213
law 16293
subst 16292 13486 51 13501 16294
subst 16275 236 16273 16291 16295
subst 16274 16213 16273 16296 16294
+ 16273 0
add0 16273
law 16299
= 16269 3452
refl 16269
law 16302
subst 16301 236 16273 16291 16303
subst 16272 16298 16273 16300 16304
subst 16272 16273 16213 16297 16305
mp 16270 16271 16306
intro 16307
mp 16217 1665 16308
* 0 16213
+ 16310 51
= 51 16311
spec 16221 0 1665
= 1 16311
= 16311 1
+ 0 51
spec 3 51 1665
= 16311 3446
= 16310 1
* 0 16273
spec 49 16273 1665
= 16310 48
refl 16310
law 16323
subst 16322 16213 16273 16296 16324
subst 16319 16320 0 16321 16325
refl 16311
law 16327
subst 16318 16310 0 16326 16328
subst 16315 16316 51 16317 16329
subst 16314 16311 51 16330 16328
mp 16312 16313 16331
intro 16332
mp 16223 16309 16333
intro 16334
mp 16226 1665 16335
mp 16261 1665 9431
mp 16226 16337 16335
intro 16338
mp 16264 16336 16339
intro 16340
mp 16267 16268 16341
intro 16342
mp 16211 16212 16343
intro 16344
gen 16345
mp 308 16170 16346
intro 16347
imp 122 89
= 226 225
= 225 5466
= 17 117
imp 16351 16352
imp 13892 16353
= 5466 226
= 117 5
imp 16355 16356
imp 1319 16357
all 16358
spec 231 5 1665
spec 16359 17 16360
spec 16354 1 16361
imp 15784 441
spec 211 17 1665
spec 16363 5 16364
mp 16349 16365 1665
mp 452 16362 16366
* 117 6
= 1 16368
refl 225
law 16370
subst 16369 225 226 1665 16371
mp 16350 16367 16372
subst 4954 5 17 16373 4956
mp 37 1665 16374
intro 16375
= 5466 225
imp 16377 6903
imp 137 16378
* 132 198
= 16380 226
= 132 5
imp 16381 16382
imp 2359 16383
all 16384
spec 231 17 1665
spec 16385 5 16386
spec 16379 1 16387
mp 122 16388 1665
mp 227 16389 1665
mp 37 1665 16390
intro 16391
mp 16349 16376 16392
intro 16393
dne 16394
intro 16395
gen 16396
gen 16397
gen 16398
mp 235 16348 16399
intro 16400
= 15078 0
= 132 133
= 1 4412
refl 4410
law 16405
subst 16404 4410 117 4416 16406
subst 16403 0 1 3566 16407
subst 2453 118 17 1665 16408
intro 16409
= 15651 0
= 12088 0
imp 16412 196
spec 223 64 1665
spec 16413 1 16414
+ 3856 5
= 16416 1
= 1 15793
mulS 1 5
law 16419
refl 15078
law 16421
subst 16418 15078 15651 16420 16422
subst 16417 15078 0 1665 16423
mp 16411 16415 16424
mp 196 16410 16425
intro 16426
+ 16368 15078
+ 16368 0
= 16428 16429
+ 1 15793
= 16431 3452
= 15793 0
imp 16432 16433
+ 1 15798
= 16435 13
= 15798 5
imp 16436 16437
all 16438
spec 46 15078 1665
spec 16439 0 16440
spec 16434 16368 16441
* 132 173
+ 16443 15793
= 16444 1
* 118 6
* 2339 173
= 16447 1
* 17 6
* 117 173
= 16450 1
+ 16443 0
= 1 16452
add0 16368
law 16454
refl 16429
law 16456
subst 16453 16429 16368 16455 16457
= 1 16443
refl 16368
law 16460
subst 16459 16368 16449 1665 16461
subst 16451 16368 16429 16458 16462
* 1 173
= 16447 16464
refl 16446
law 16466
subst 16465 118 17 1665 16467
subst 16448 16449 16429 16463 16468
+ 4218 117
+ 64 16470
+ 1 16471
= 1 16447
* 6414 4394
+ 5 132
* 16475 6386
= 16476 1
+ 1 64
+ 16478 16470
+ 14166 1
+ 5 12088
= 16480 16481
spec 22 64 11404
spec 16482 16470 16483
* 1 4394
* 117 4394
+ 16485 16486
* 5 6386
* 132 6386
+ 16488 16489
= 16490 1
+ 16478 16486
+ 14166 16489
= 16493 16480
= 16489 1
+ 117 4218
spec 2415 4218 2416
+ 12251 153
* 132 51
+ 16499 151
= 16500 1
+ 117 153
+ 132 151
= 16503 133
refl 16502
law 16505
subst 16504 153 4218 4233 16506
= 16500 4384
spec 53 117 1665
refl 16498
law 16510
subst 16508 12251 117 16509 16511
subst 16501 16502 16496 16507 16512
* 132 309
+ 16499 1418
= 16514 16515
spec 14233 51 14234
spec 16516 5 16517
subst 16495 16498 16496 16513 16518
subst 16495 16496 16470 16497 16519
refl 16492
law 16521
subst 16494 16486 16470 16520 16522
+ 1 16489
= 16490 16524
= 16488 1
+ 52 64
+ 11455 3856
+ 1 3856
= 16528 16529
refl 16527
law 16531
subst 16530 52 1 11516 16532
spec 11523 5 11524
subst 16526 16527 16478 16533 16534
refl 16487
law 16536
subst 16525 16485 16478 16535 16537
subst 16491 16492 16479 16523 16538
* 16475 1
+ 59 1418
= 16540 16541
spec 79 117 11534
spec 16542 4394 16543
subst 16477 16487 16479 16539 16544
subst 16477 16479 16472 16484 16545
* 6414 6
* 16475 173
= 16548 16540
refl 16547
law 16550
subst 16549 6 4394 13936 16551
spec 2415 1 2416
subst 16465 118 6414 16553 16467
subst 16448 16547 16474 16552 16554
subst 16448 16474 16472 16546 16555
subst 16473 16446 16472 16556 16467
+ 16470 16478
+ 4223 132
+ 16559 14166
= 16560 1
+ 64 117
+ 1 16562
+ 4218 16563
+ 3856 132
+ 5 16565
+ 4223 16566
= 16567 1
+ 4218 16562
+ 1 16569
+ 4223 16565
+ 5 16571
= 16572 8
+ 4223 12088
+ 3856 4224
= 16574 16575
spec 14339 64 14340
spec 16576 117 16577
refl 16570
law 16579
subst 16573 16569 16471 16578 16580
spec 14339 1 14340
spec 13354 16562 16582
subst 16568 16570 16472 16581 16583
+ 117 16478
+ 4218 16585
+ 132 14166
+ 4223 16587
= 16588 4224
= 16587 1
+ 117 64
+ 1 16591
+ 132 3856
+ 5 16593
= 16594 8
spec 2415 64 2416
refl 16592
law 16597
subst 16595 16591 16562 16596 16598
spec 6447 64 11859
subst 16590 16592 16563 16599 16600
refl 16586
law 16602
subst 16589 16585 16563 16601 16603
+ 16559 1
+ 4223 133
= 16605 16606
+ 874 5
+ 16608 1
= 16609 14335
all 16610
spec 23 4218 1665
spec 16611 117 16612
spec 16607 16478 16613
subst 16561 16586 16564 16604 16614
subst 16561 16564 16472 16584 16615
+ 16470 15078
+ 16559 15793
= 16618 16605
= 15793 1
= 15793 59
subst 16621 6 4394 13936 16422
subst 16620 16485 16478 16535 16622
refl 16617
law 16624
subst 16619 15078 16478 16623 16625
= 16444 16431
= 16443 1
= 16443 1418
subst 16629 6 4394 13936 16461
subst 16628 16486 16470 16520 16630
refl 16428
law 16632
subst 16627 16368 16470 16631 16633
subst 16445 16617 16558 16626 16634
subst 16445 16558 16472 16616 16635
subst 16445 16472 16446 16557 16636
subst 16445 16446 16429 16469 16637
mp 16430 16442 16638
mp 16402 16427 16639
mp 6903 1665 16640
intro 16641
gen 16642
mp 121 1665 16643
intro 16644
dne 16645
intro 16646
intro 16647
gen 16648
gen 16649
gen 16650
mp 232 16401 16651
intro 16652
+ 5 198
= 16654 0
= 198 0
imp 16655 16656
imp 222 16657
all 16658
= 3452 0
imp 16660 3271
ind 222
mp 16661 16662 3347
= 9 0
nz 8
law 16665
s 18
= 16667 1
+ 17 6
= 1 16669
addS 5 1
law 16671
refl 16654
law 16673
subst 16670 16654 9 16672 16674
subst 16668 16654 0 1665 16675
mp 16664 16666 16676
intro 16677
dne 16678
intro 16679
intro 16680
gen 16681
mp 16659 16663 16682
gen 16683
mp 224 16653 16684
intro 16685
spec 7229 1 7230
spec 3252 5 16687
spec 8310 1 8311
mp 113 16689 1665
mp 192 16690 1665
mp 191 16688 16691
mp 209 16692 1665
mp 9412 9413 16693
intro 16694
dne 16695
intro 16696
intro 16697
gen 16698
gen 16699
mp 220 16686 16700
intro 16701
mp 197 15393 1665
spec 1447 1 1665
+ 638 5
= 16705 1
= 1 138
refl 140
law 16708
subst 16707 140 17 1665 16709
subst 1510 17 140 16710 2322
= 16705 133
+ 51 6414
+ 117 198
+ 132 6
= 1 16715
= 16715 1
+ 132 4394
= 16718 1
+ 51 2339
= 16720 309
refl 6443
law 16722
subst 16721 118 6414 16553 16723
+ 132 309
+ 51 133
= 16725 16726
spec 11851 51 11852
spec 16727 1 16728
subst 16719 6443 16713 16724 16729
= 16715 133
refl 16714
law 16732
subst 16731 198 309 3475 16733
subst 16717 6442 16713 16730 16734
subst 16716 16714 16713 16735 16733
+ 4370 1
+ 4372 5
= 16738 1
+ 4372 1
= 16740 16726
spec 13367 117 13368
spec 16741 1 16742
subst 16739 6443 16713 16724 16743
= 16705 13
refl 742
law 16746
subst 16745 376 4370 4426 16747
subst 16706 16737 16713 16744 16748
subst 16706 16713 16714 16736 16749
subst 16712 198 5 14632 16750
subst 16706 140 17 16711 16751
mp 3243 16704 16752
intro 16753
mp 1449 1665 16754
intro 16755
gen 16756
mp 201 16703 16757
intro 16758
dne 16759
mp 3246 1665 16760
intro 16761
= 117 118
subst 16763 0 1 3566 6163
subst 7512 25 5 1665 16764
mp 37 1665 16765
intro 16766
dne 16767
mp 3246 1665 16768
intro 16769
mp 197 16762 16770
intro 16771
dne 16772
mp 3246 1665 16773
intro 16774
gen 16775
mp 112 1665 16776
intro 16777
dne 16778
intro 16779
intro 16780
gen 16781
gen 16782
mp 216 16702 16783
intro 16784
imp 191 89
= 8 173
imp 16787 89
all 16788
imp 16789 89
imp 16786 16790
all 16791
imp 211 16792
all 16793
imp 102 89
imp 16795 1579
all 16796
ind 211
mp 102 1665 2700
intro 16799
dne 16800
intro 16801
gen 16802
mp 16797 16798 16803
= 25 376
imp 16805 89
all 16806
imp 16807 89
spec 180 1 1665
spec 179 17 16809
spec 16363 1 1665
= 639 6
imp 16812 89
all 16813
imp 16814 89
imp 712 16815
spec 180 17 1665
spec 16816 1 16817
mp 126 16818 1665
subst 7226 198 5 14632 16819
mp 3246 1665 16820
intro 16821
mp 365 16811 16822
mp 357 16810 16823
subst 15780 198 5 14632 16824
mp 16808 1665 16825
intro 16826
gen 16827
mp 201 16703 16828
intro 16829
dne 16830
mp 16790 1665 16831
intro 16832
spec 102 6 1665
subst 15710 0 1 3566 16834
mp 16790 1665 16835
intro 16836
mp 197 16833 16837
intro 16838
dne 16839
intro 16840
gen 16841
intro 16842
gen 16843
mp 16794 16804 16844
mp 212 16785 16845
intro 16846
imp 16656 89
= 6 198
imp 16849 89
all 16850
imp 16851 89
imp 16848 16852
imp 203 16853
all 16854
imp 3271 89
= 0 198
imp 16857 89
all 16858
imp 16859 89
imp 16856 16860
ind 203
mp 3271 1665 3346
intro 16863
dne 16864
intro 16865
mp 16861 16862 16866
= 198 198
spec 16850 1 1665
refl 198
law 16870
mp 16868 16869 16871
intro 16872
intro 16873
intro 16874
gen 16875
mp 16855 16867 16876
mp 204 16847 16877
intro 16878
mp 191 16688 1665
spec 115 1 1665
spec 114 5 16881
subst 4954 5 1 1665 4956
mp 3563 16882 16883
mp 209 16880 16884
mp 9412 9413 16885
intro 16886
intro 16887
gen 16888
gen 16889
mp 195 16879 16890
intro 16891
nz 1
law 16893
= 16654 3454
+ 1 6
= 16896 3452
= 6 0
imp 16897 16898
+ 1 173
= 16900 13
= 173 5
imp 16901 16902
all 16903
spec 46 198 1665
spec 16904 0 16905
spec 16899 5 16906
= 16669 1
= 1 6157
refl 3454
law 16910
subst 16909 3454 5 13926 16911
subst 13905 5 3454 16912 1665
+ 17 4394
= 16914 1
+ 17 309
= 16916 13914
spec 11695 51 11696
spec 16917 1 16918
subst 16915 12859 13902 13912 16919
= 16669 25
subst 16921 198 309 3475 16674
subst 16908 12858 13902 16920 16922
subst 16908 13902 7 13941 16923
subst 16908 7 3454 16913 16924
mp 16895 16907 16925
mp 16656 16894 16926
mp 89 1665 16927
intro 16928
gen 16929
mp 184 1665 16930
intro 16931
dne 16932
intro 16933
gen 16934
mp 187 16892 16935
intro 16936
spec 16057 1 1665
+ 376 5
= 16939 198
= 1 140
refl 25
law 16942
subst 16941 25 5 1665 16943
subst 4954 5 25 16944 4956
= 16939 1
+ 51 42
s 25
s 140
= 1 16949
= 16949 1
+ 42 51
+ 5 117
+ 16953 51
= 16954 1
+ 1 6386
spec 12860 17 12862
+ 1 6413
+ 5 4405
= 16959 8
refl 16958
law 16961
subst 16960 6413 6386 6417 16962
+ 16953 1
= 16964 11693
spec 22 17 11404
spec 16965 51 16966
subst 16955 16958 16956 16963 16967
subst 16955 16956 16947 16957 16968
s 42
= 1 16954
+ 42 0
s 16972
+ 16953 0
s 16974
= 16975 198
add0 42
law 16977
refl 16973
law 16979
subst 16976 16972 42 16978 16980
addS 42 0
law 16982
subst 16955 16973 16970 16981 16983
refl 16952
law 16985
subst 16971 16952 16970 16984 16986
= 16949 198
spec 6415 1 6416
refl 16948
law 16990
subst 16988 25 42 16989 16991
subst 16951 16970 16952 16987 16992
subst 16951 16952 16947 16969 16993
subst 16950 16948 16947 16994 16991
+ 4370 5
= 16996 1
+ 51 140
= 16998 309
refl 13914
law 17000
subst 16999 25 42 16989 17001
= 16737 6443
spec 13367 17 13368
spec 17003 1 17004
subst 16997 13914 16947 17002 17005
= 16939 13
refl 174
law 17008
subst 17007 173 6386 6431 17009
subst 16946 13913 16947 17006 17010
subst 16946 16947 16948 16995 17011
subst 16940 25 5 16945 17012
mp 175 16938 17013
intro 17014
mp 16059 1665 17015
intro 17016
gen 17017
mp 112 1665 17018
intro 17019
dne 17020
intro 17021
gen 17022
gen 17023
mp 181 16937 17024
intro 17025
spec 135 1 1665
+ 118 5
= 17028 18
= 2340 118
= 2339 117
imp 17030 17031
= 8860 8
= 8859 5
imp 17033 17034
all 17035
spec 40 118 1665
spec 17036 17 17037
spec 17032 5 17038
+ 2339 17
= 17040 1
+ 1 16953
+ 138 5
= 1 17043
= 17043 1
+ 6381 5
= 17046 1
+ 5 6414
spec 32 117 11711
+ 17 2339
= 17050 25
refl 11693
law 17052
subst 17051 118 6414 16553 17053
+ 6381 1
+ 17 133
= 17055 17056
spec 11362 117 11363
spec 17057 1 17058
subst 17047 11693 17048 17054 17059
subst 17047 17048 17042 17049 17060
= 17043 13
spec 2415 5 2416
refl 164
law 17064
subst 17062 140 16953 17063 17065
subst 17045 16964 17042 17061 17066
subst 17044 164 17042 17067 17065
+ 6414 5
+ 16475 17
= 17070 1
+ 1 140
+ 5 138
= 17073 8
refl 17072
law 17075
subst 17074 140 16953 17063 17076
+ 16475 1
= 17078 6446
spec 22 117 11404
spec 17079 5 17080
subst 17071 17072 17042 17077 17081
= 17040 42
refl 17028
law 17084
subst 17083 118 6414 16553 17085
subst 17041 17069 17042 17082 17086
subst 17041 17042 164 17068 17087
subst 17041 164 18 1665 17088
mp 17029 17039 17089
mp 119 17027 17090
intro 17091
mp 137 1665 17092
intro 17093
gen 17094
mp 167 1665 17095
intro 17096
dne 17097
intro 17098
gen 17099
gen 17100
gen 17101
mp 172 17026 17102
intro 17103
= 4311 151
imp 17105 89
all 17106
imp 17107 89
= 4323 1128
imp 17109 89
all 17110
imp 17111 89
+ 4218 1418
+ 1128 17113
= 17114 151
spec 17110 17113 1665
+ 4223 64
+ 4169 17117
= 17118 1048
= 1 11251
refl 552
law 17121
subst 17120 552 132 1665 17122
subst 1690 132 552 17123 10207
* 11251 5
+ 4223 17125
+ 4169 17126
* 11251 1
= 17127 17128
= 1 2339
refl 118
law 17131
subst 17130 118 17 1665 17132
subst 1510 17 118 17133 2322
= 17127 1
+ 4218 874
+ 5486 17136
+ 64 17137
* 552 118
* 11251 2339
= 1 17140
= 17140 1
+ 5 272
* 17143 6414
+ 17 589
* 17145 16475
= 17146 1
+ 64 4218
+ 5486 874
+ 17148 17149
+ 3856 4223
+ 927 7755
+ 17151 17152
= 17153 1
+ 4218 17149
+ 64 17155
+ 4223 17152
+ 3856 17157
= 17158 12088
+ 4223 11332
+ 927 4224
= 17160 17161
spec 14339 5486 14340
spec 17162 874 17163
refl 17156
law 17165
subst 17159 17155 17137 17164 17166
+ 17151 1
= 17168 16575
spec 12198 4218 12199
spec 17169 17149 17170
subst 17154 17156 17138 17167 17171
* 5 6414
* 272 6414
+ 17173 17174
* 17 16475
* 589 16475
+ 17176 17177
= 17178 1
+ 17148 17174
+ 17151 17177
= 17181 17168
= 17177 1
+ 1273 1128
+ 2552 4169
= 17185 1
+ 5486 1128
+ 927 4169
= 17188 11332
spec 11920 117 11921
refl 17187
law 17191
subst 17189 1128 874 17190 17192
+ 1 4169
= 17185 17194
refl 17184
law 17196
subst 17195 1273 5486 11922 17197
subst 17186 17187 17149 17193 17198
spec 2649 1 2650
spec 2734 117 17200
subst 17183 17184 17149 17199 17201
refl 17180
law 17203
subst 17182 17174 17149 17202 17204
+ 1 17177
= 17178 17206
= 17176 1
+ 59 4218
+ 69 4223
= 17210 4225
refl 17209
law 17212
subst 17211 59 64 13412 17213
spec 11472 1 11473
spec 72 117 17215
subst 17208 17209 17148 17214 17216
refl 17175
law 17218
subst 17207 17173 17148 17217 17219
subst 17179 17180 17150 17205 17220
* 17145 1
+ 70 2316
= 17222 17223
* 140 1
+ 331 59
= 17225 17226
all 17227
spec 80 5 1665
spec 17228 272 17229
spec 17224 6414 17230
subst 17147 17175 17150 17221 17231
subst 17147 17150 17138 17172 17232
* 17143 118
* 17145 2339
= 17235 17222
refl 17234
law 17237
subst 17236 118 6414 16553 17238
* 1 2339
= 17140 17240
spec 11564 5 11565
refl 17139
law 17243
subst 17241 552 17143 17242 17244
subst 17142 17234 17144 17239 17245
subst 17142 17144 17138 17233 17246
subst 17141 17139 17138 17247 17244
+ 5486 4218
+ 64 17249
+ 874 17250
+ 927 4223
+ 3856 17252
+ 7755 17253
= 17254 1
+ 874 17249
+ 64 17256
+ 7755 17252
+ 3856 17258
= 17259 12088
= 17258 1
+ 874 4218
+ 5486 17262
+ 7755 4223
+ 927 17264
= 17265 11332
+ 7755 1
+ 1 7755
= 17267 17268
spec 15 874 1665
spec 17269 4218 17270
refl 17263
law 17272
subst 17266 17262 17136 17271 17273
+ 7755 11332
+ 927 17267
= 17275 17276
+ 7782 8
+ 7782 1
+ 5 17279
= 17278 17280
all 17281
spec 34 874 1665
spec 17282 5486 17283
spec 17277 4218 17284
subst 17261 17263 17137 17274 17285
refl 17257
law 17287
subst 17260 17256 17137 17286 17288
+ 7755 12088
+ 3856 17267
= 17290 17291
spec 17282 64 17283
spec 17292 17249 17293
subst 17255 17257 17138 17289 17294
* 552 1
+ 4218 17296
+ 874 17297
+ 7755 17126
= 17299 17267
= 17126 1
+ 64 5486
+ 4218 17302
+ 3856 927
+ 4223 17304
= 17305 1
+ 4218 5486
+ 64 17307
+ 4223 927
+ 3856 17309
= 17310 12088
spec 4226 5486 4227
refl 17308
law 17313
subst 17311 17307 17249 17312 17314
spec 16576 5486 16577
subst 17306 17308 17250 17315 17316
= 17126 4224
= 17125 1
* 17143 1
* 17145 5
= 17321 1
+ 59 1273
+ 69 2552
= 17324 1
+ 64 1273
+ 3856 2552
= 17327 12088
refl 17326
law 17329
subst 17328 1273 5486 11922 17330
= 17324 2617
refl 17323
law 17333
subst 17332 59 64 13412 17334
subst 17325 17326 17302 17331 17335
spec 17224 1 17230
subst 17322 17323 17302 17336 17337
= 17125 64
refl 17296
law 17340
subst 17339 552 17143 17242 17341
subst 17319 17320 17302 17338 17342
refl 17297
law 17344
subst 17318 17296 17302 17343 17345
subst 17301 17303 17250 17317 17346
refl 17298
law 17348
subst 17300 17297 17250 17347 17349
+ 1 17126
= 17127 17351
+ 1128 17297
refl 17353
law 17354
subst 17352 1128 874 17190 17355
subst 17135 17298 17251 17350 17356
subst 17135 17251 17138 17295 17357
subst 17135 17138 17139 17248 17358
subst 17129 118 17 17134 17359
subst 17119 552 132 17124 17360
mp 17115 17116 17361
intro 17362
mp 17112 1665 17363
intro 17364
gen 17365
mp 121 1665 17366
intro 17367
dne 17368
mp 17108 1665 17369
intro 17370
gen 17371
mp 136 1665 17372
intro 17373
dne 17374
intro 17375
intro 17376
gen 17377
gen 17378
gen 17379
gen 17380
mp 163 17104 17381
intro 17382
+ 2235 1
= 17384 138
imp 17385 89
all 17386
imp 17387 89
+ 1131 1
= 17389 2235
imp 17390 89
all 17391
imp 17392 89
+ 2235 8
= 17394 138
spec 17391 8 1665
+ 1131 18
= 17397 6414
+ 11251 1
= 17397 17399
= 17397 1
+ 5 6438
+ 1 17402
+ 552 118
+ 11251 2339
= 1 17405
= 17405 1
+ 17143 6414
+ 17145 16475
= 17409 1
+ 1 6438
+ 5 17411
spec 32 6438 11711
+ 272 6414
+ 5 17414
+ 589 16475
+ 17 17416
= 17417 25
= 17416 1
+ 1 2235
+ 5 1131
= 17421 8
spec 11564 117 11565
refl 17420
law 17424
subst 17422 2235 6438 17423 17425
+ 596 8
+ 5 1588
= 17427 17428
all 17429
spec 34 272 1665
spec 17430 1 17431
spec 6405 117 17432
subst 17419 17420 17411 17426 17433
refl 17415
law 17435
subst 17418 17414 17411 17434 17436
+ 17145 1
+ 17 2547
= 17438 17439
spec 11362 272 11363
spec 17440 6414 17441
subst 17410 17415 17412 17437 17442
subst 17410 17412 17403 17413 17443
+ 17143 118
+ 17145 2339
= 17446 17438
refl 17445
law 17448
subst 17447 118 6414 16553 17449
+ 1 2339
= 17405 17451
refl 17404
law 17453
subst 17452 552 17143 17242 17454
subst 17407 17445 17408 17450 17455
subst 17407 17408 17403 17444 17456
subst 17406 17404 17403 17457 17454
+ 6438 13
+ 132 589
+ 17460 11413
= 17461 1
+ 1 17143
+ 117 17463
+ 5 17145
+ 132 17465
= 17466 1
+ 117 17143
+ 1 17468
+ 132 17145
+ 5 17470
= 17471 8
+ 132 25
= 17473 17056
spec 11851 5 11852
spec 17474 272 17475
refl 17469
law 17477
subst 17472 17468 17402 17476 17478
spec 6447 17143 11859
subst 17467 17469 17403 17479 17480
+ 272 13
+ 117 17482
+ 589 11413
+ 132 17484
= 17485 133
= 17484 1
+ 1 552
+ 5 11251
= 17489 8
refl 17488
law 17491
subst 17490 552 17143 17242 17492
spec 6405 5 17432
subst 17487 17488 17463 17493 17494
refl 17483
law 17496
subst 17486 17482 17463 17495 17497
+ 17460 1
+ 132 2547
= 17499 17500
= 2351 11848
all 17502
spec 23 117 1665
spec 17503 272 17504
spec 17501 13 17505
subst 17462 17483 17464 17498 17506
subst 17462 17464 17403 17481 17507
+ 6438 8
+ 17460 18
= 17510 17499
refl 17509
law 17512
subst 17511 8 13 11653 17513
+ 1 18
= 17397 17515
refl 17394
law 17517
subst 17516 2235 6438 17423 17518
subst 17401 17509 17459 17514 17519
subst 17401 17459 17403 17508 17520
subst 17401 17403 17404 17458 17521
subst 17400 118 17 17134 17522
subst 17398 552 132 17124 17523
mp 17395 17396 17524
intro 17525
mp 17393 1665 17526
intro 17527
gen 17528
mp 121 1665 17529
intro 17530
dne 17531
mp 17388 1665 17532
intro 17533
gen 17534
mp 136 1665 17535
intro 17536
dne 17537
intro 17538
intro 17539
gen 17540
gen 17541
gen 17542
gen 17543
mp 150 17383 17544
intro 17545
= 6445 17
spec 2900 8 1665
+ 272 18
= 17549 1
= 17549 13
= 1 8859
subst 17552 2339 117 1665 8985
subst 3917 117 2339 17553 3919
+ 1 16475
+ 8859 5
= 1 17556
= 17556 1
+ 9168 5
= 17559 1
+ 5 2414
spec 32 132 11711
+ 17 552
= 17563 25
spec 6394 1 6395
refl 6446
law 17566
subst 17564 133 2414 17565 17567
+ 9168 1
+ 17 1334
= 17569 17570
spec 11362 132 11363
spec 17571 1 17572
subst 17560 6446 17561 17568 17573
subst 17560 17561 17555 17562 17574
= 17556 13
spec 6394 5 6395
refl 2340
law 17578
subst 17576 2339 16475 17577 17579
subst 17558 17078 17555 17575 17580
subst 17557 2340 17555 17581 17579
+ 132 13
+ 272 11413
= 17584 1
+ 5 8859
= 17586 8
refl 17451
law 17588
subst 17587 2339 16475 17577 17589
spec 6406 1 6407
spec 11850 5 17591
subst 17585 17451 17555 17590 17592
= 17549 1334
refl 6445
law 17595
subst 17594 8 13 11653 17596
subst 17550 17583 17555 17593 17597
subst 17550 17555 2340 17582 17598
subst 17551 2339 117 17554 17599
subst 17550 118 17 17134 17600
mp 17547 17548 17601
intro 17602
mp 2902 1665 17603
intro 17604
gen 17605
mp 121 1665 17606
intro 17607
dne 17608
mp 1319 1665 17609
intro 17610
gen 17611
mp 121 1665 17612
intro 17613
dne 17614
intro 17615
intro 17616
gen 17617
gen 17618
gen 17619
mp 131 17546 17620
intro 17621
= 3454 1
spec 111 0 1665
= 6157 1
subst 17625 5 1 1665 13926
mp 17623 17624 17626
intro 17627
intro 17628
gen 17629
gen 17630
mp 116 17622 17631
intro 17632
= 3446 198
spec 105 51 1665
= 1 6
subst 17636 198 309 3475 16871
subst 3451 309 198 17637 3448
mp 17634 17635 17638
intro 17639
gen 17640
mp 108 17633 17641
intro 17642
spec 100 1 1665
spec 3 1 1665
mp 3 17644 17645
intro 17646
gen 17647
mp 103 17643 17648
intro 17649
= 3452 1
spec 95 0 1665
mp 17651 17652 3458
intro 17653
gen 17654
mp 98 17650 17655
intro 17656
* 1 0
= 17658 0
spec 90 0 1665
mul0 1
law 17661
mp 17659 17660 17662
intro 17663
gen 17664
mp 93 17657 17665
intro 17666
* 69 198
* 17 226
= 17668 17669
imp 84 17670
all 17671
* 59 0
* 5 17658
= 17673 17674
ind 84
* 69 0
= 17677 1
* 5 0
* 17 0
= 17680 70
= 1 17679
refl 17658
law 17683
subst 17682 17658 0 17662 17684
refl 17679
law 17686
subst 17681 0 17658 17685 17687
= 1 17680
mul0 5
law 17690
subst 17689 17679 0 17691 17687
subst 3554 17679 17674 17688 17692
mul0 59
law 17694
subst 17678 0 17674 17693 17695
mp 17675 17676 17696
* 426 6
= 17698 1
+ 82 69
* 426 5
+ 17701 426
= 17702 1
+ 83 69
+ 14554 426
= 17705 1
+ 59 5
* 17 17707
+ 69 17
* 117 17709
= 17710 331
= 1 16449
mulS 5 1
law 17713
refl 226
law 17715
subst 17712 226 17707 17714 17716
refl 17708
law 17718
subst 17711 17707 226 17717 17719
= 1 17710
+ 69 1
* 117 17722
+ 14554 331
= 17723 17724
spec 12262 59 12263
spec 17725 5 17726
subst 17721 17708 17704 17727 17719
subst 17706 17708 17669 17720 17728
= 17702 13708
refl 17700
law 17731
subst 17730 82 83 1665 17732
subst 17703 17704 17669 17729 17733
mulS 69 1
law 17735
subst 17699 17700 17669 17734 17736
intro 17737
gen 17738
mp 17672 17697 17739
gen 17740
gen 17741
mp 87 17667 17742
intro 17743
* 1662 5
= 17745 1
* 1 18
* 5 1662
= 17748 1
+ 1369 64
+ 4218 3856
= 17751 1
+ 70 64
+ 153 3856
+ 153 1
= 17754 17755
spec 66 1 1665
spec 65 5 17757
refl 17753
law 17759
subst 17756 64 59 17758 17760
= 17751 16529
spec 65 17 17757
refl 17750
law 17764
subst 17762 1369 70 17763 17765
subst 17752 17753 77 17761 17766
* 5 118
+ 4218 59
= 17768 17769
spec 73 17 11508
spec 17770 5 17771
subst 17749 17750 77 17767 17772
* 1662 1
* 1 1662
= 17774 17775
spec 66 18 1665
spec 17776 1 17777
subst 17746 17747 77 17773 17778
gen 17779
gen 17780
gen 17781
mp 81 17744 17782
intro 17783
* 17 16654
+ 69 225
= 17785 17786
imp 72 17787
all 17788
* 5 3452
+ 59 17679
= 17790 17791
ind 72
* 17 3454
= 17794 1
= 69 1
+ 59 0
+ 69 0
= 17798 17722
refl 17797
law 17800
subst 17799 0 17679 17692 17801
= 1 17798
add0 59
law 17804
subst 17803 17797 59 17805 17801
subst 17796 17797 17791 17802 17806
= 17794 70
refl 17790
law 17809
subst 17808 3452 1 3458 17810
subst 17795 59 17791 17807 17811
mp 17792 17793 17812
* 117 16669
= 17814 1
* 17 9
* 117 16667
= 17817 1
+ 68 17
* 117 18
+ 17820 117
= 17821 1
+ 71 17
+ 426 153
+ 17824 117
= 17825 1
+ 70 17
+ 69 17827
+ 153 117
+ 426 17829
+ 426 1
= 17830 17831
mulS 17 1
law 17833
subst 16369 225 17827 17834 16371
refl 17828
law 17836
subst 17832 17827 225 17835 17837
+ 17824 1
+ 426 17755
= 17839 17840
+ 5481 5
+ 17842 1
+ 5481 8
= 17843 17844
all 17845
spec 23 69 1665
spec 17846 70 17847
spec 17841 17 17848
subst 17826 17828 17786 17838 17849
= 17821 6414
refl 17819
law 17852
subst 17851 68 71 1665 17853
subst 17822 17823 17786 17850 17854
mulS 17 8
law 17856
subst 17818 17819 17786 17855 17857
= 17814 331
refl 17785
law 17860
subst 17859 16654 9 16672 17861
subst 17815 17816 17786 17858 17862
intro 17863
gen 17864
mp 17789 17813 17865
gen 17866
gen 17867
mp 75 17784 17868
intro 17869
= 226 15417
imp 65 17871
all 17872
= 17658 48
ind 65
= 17679 1
* 0 5
= 1 17877
spec 49 1 1665
refl 48
law 17880
subst 17878 48 0 17879 17881
subst 17876 0 48 17882 17662
mp 17874 17875 17883
= 16449 1
= 17709 1
+ 64 5
* 6 17
= 1 17888
spec 62 1 1665
spec 61 5 17890
refl 15417
law 17892
subst 17889 15417 17887 17891 17893
= 17709 42
refl 17707
law 17896
subst 17895 59 64 1665 17897
subst 17886 17887 15417 17894 17898
subst 17885 17707 15417 17899 17714
intro 17900
gen 17901
mp 17873 17884 17902
gen 17903
mp 67 17870 17904
intro 17905
* 6 198
+ 226 198
= 17907 17908
imp 61 17909
all 17910
+ 17658 0
= 15536 17912
ind 61
= 15540 1
+ 17679 0
= 1 17916
add0 17658
law 17918
refl 17912
law 17920
subst 17917 17912 17658 17919 17921
subst 3554 17658 17912 17922 17685
subst 17915 0 17912 17923 15544
mp 17913 17914 17924
* 173 6
= 17926 1
+ 14153 173
= 17928 1
+ 60 6
+ 69 5
+ 17931 173
= 17932 1
+ 60 5
s 17934
+ 17931 17
s 17936
= 17937 1
+ 17707 1
s 17939
+ 17709 5
s 17941
= 17942 1
+ 17707 198
+ 17709 6
= 17945 16896
refl 17944
law 17947
subst 17946 17707 226 17717 17948
= 1 17945
addS 17707 1
law 17951
subst 17950 17944 17940 17952 17948
subst 17943 17944 17908 17949 17953
= 17937 198
+ 17931 1
+ 17722 5
= 17956 17957
+ 522 1
+ 17831 5
= 17959 17960
all 17961
spec 29 59 1665
spec 17962 1 17963
spec 17958 5 17964
refl 17935
law 17966
subst 17955 17934 17939 17965 17967
subst 17938 17940 17908 17954 17968
addS 60 5
law 17970
subst 17933 17935 17908 17969 17971
= 17928 16900
subst 17973 58 60 1665 15664
subst 17929 17930 17908 17972 17974
mulS 6 1
law 17976
subst 17927 15662 17908 17975 17977
intro 17978
gen 17979
mp 17911 17925 17980
gen 17981
mp 63 17906 17982
intro 17983
* 51 198
= 17985 198
imp 56 17986
all 17987
* 51 0
= 17989 0
ind 56
mul0 51
law 17992
mp 17990 17991 17993
* 51 6
= 17995 1
+ 55 51
+ 238 51
= 17998 1
+ 55 0
s 18000
+ 238 0
s 18002
= 18003 1
subst 3468 55 1 1665 3470
= 18003 198
add0 55
law 18007
refl 18001
law 18009
subst 18006 18000 55 18008 18010
subst 18004 3436 198 18005 18011
addS 55 0
law 18013
subst 17999 18001 198 18012 18014
mulS 51 1
law 18016
subst 17996 17997 198 18015 18017
intro 18018
gen 18019
mp 17988 17994 18020
mp 57 17984 18021
intro 18022
= 11455 1
+ 17658 1
+ 17679 5
= 18026 1
= 18026 13
refl 18025
law 18029
subst 18028 17658 0 17662 18030
subst 18027 2 1 17645 18031
mulS 1 0
law 18033
subst 18024 18025 1 18032 18034
gen 18035
mp 54 18023 18036
intro 18037
* 0 198
= 18039 0
imp 49 18040
all 18041
* 0 0
= 18043 0
ind 49
mul0 0
law 18046
mp 18044 18045 18047
* 0 6
= 18049 1
+ 48 0
+ 17877 0
= 18052 1
add0 48
law 18054
subst 18053 48 0 1665 18055
mulS 0 1
law 18057
subst 18050 18051 0 18056 18058
intro 18059
gen 18060
mp 18042 18048 18061
mp 50 18038 18062
intro 18063
= 118 25
imp 18065 6903
= 133 8
imp 18067 16382
all 18068
spec 40 17 1665
spec 18069 5 18070
spec 18066 1 18071
= 140 1
= 16953 1
spec 14 5 3447
subst 18074 13 8 18075 1665
subst 18073 42 8 18076 16989
mp 36 18072 18077
intro 18078
gen 18079
gen 18080
gen 18081
mp 47 18064 18082
intro 18083
+ 17 198
= 18085 16654
imp 18086 37
imp 38 18087
all 18088
= 3454 3452
imp 18090 109
ind 38
subst 17625 3452 1 3458 1665
subst 3561 3454 1 18093 16912
intro 18094
mp 18091 18092 18095
= 16948 9
inj 25 8
law 18098
+ 117 6
= 18100 1
subst 18101 16654 9 16672 1665
= 1 18100
addS 17 1
law 18104
refl 18085
law 18106
subst 18103 18085 16948 18105 18107
subst 16951 18085 9 18102 18108
mp 18097 18099 18109
mp 36 1665 18110
intro 18111
intro 18112
gen 18113
mp 18089 18096 18114
gen 18115
gen 18116
mp 41 18084 18117
intro 18118
+ 117 18
= 18120 1
+ 1662 5
= 18122 1
+ 11413 1
+ 2405 1
= 18125 12115
spec 11362 17 11363
spec 18126 1 18127
= 18122 13
spec 6415 5 6416
refl 19
law 18131
subst 18129 18 11413 18130 18132
subst 18123 18124 31 18128 18133
= 1 18122
+ 1662 1
= 18136 12114
spec 6464 5 6465
spec 18137 1 18138
subst 18135 19 20 18139 18132
subst 18121 19 31 18134 18140
gen 18141
gen 18142
gen 18143
mp 35 18119 18144
intro 18145
+ 17 13
+ 140 17
= 1 18148
spec 6464 1 6465
spec 11361 5 18150
refl 26
law 18152
subst 18149 26 18147 18151 18153
= 18120 118
refl 20
law 18156
subst 18155 8 13 11653 18157
subst 18121 18147 26 18154 18158
subst 18123 20 26 18159 18139
gen 18160
gen 18161
gen 18162
mp 30 18146 18163
intro 18164
+ 18 198
+ 17 16654
= 18166 18167
imp 21 18168
all 18169
+ 8 0
+ 5 3452
= 18171 18172
ind 21
+ 18 0
= 18175 1
= 18 25
= 1 3454
refl 3452
law 18179
subst 18178 3452 1 3458 18180
refl 8
law 18182
subst 18177 1 3452 18181 18183
add0 8
law 18185
subst 18176 8 18172 18184 18186
mp 18173 18174 18187
+ 1662 6
= 18189 1
s 19
s 18122
= 18192 1
s 20
s 18120
= 18195 1
+ 17 9
+ 117 16667
= 18198 118
refl 18197
law 18200
subst 18199 9 16654 16675 18201
= 1 18198
addS 17 8
law 18204
subst 18203 18197 18194 18205 18201
subst 18196 18197 18167 18202 18206
= 18192 198
refl 18191
law 18209
subst 18208 19 20 1665 18210
subst 18193 18194 18167 18207 18211
addS 18 1
law 18213
subst 18190 18191 18167 18212 18214
intro 18215
gen 18216
mp 18170 18188 18217
gen 18218
gen 18219
mp 24 18165 18220
intro 18221
= 16654 13897
imp 14 18223
all 18224
= 3452 2
ind 14
= 1 2341
refl 2
law 18229
subst 18228 2 1 17645 18230
subst 17623 1 2 18231 3458
mp 18226 18227 18232
s 13
= 1 13900
spec 11 1 1665
spec 10 5 18236
subst 18235 13897 18234 18237 13947
= 16667 198
refl 9
law 18240
subst 18239 8 13 1665 18241
subst 16668 18234 13897 18238 18242
subst 16908 9 13897 18243 16672
intro 18244
gen 18245
mp 18225 18233 18246
gen 18247
mp 16 18222 18248
intro 18249
+ 6 198
s 16654
= 18251 18252
imp 10 18253
all 18254
+ 198 0
= 18256 3453
ind 10
+ 6 0
= 18259 1
subst 16849 1 3452 18181 16871
add0 198
law 18262
subst 18260 198 3453 18261 18263
mp 18257 18258 18264
+ 173 6
= 18266 1
s 7
s 13903
= 18269 1
s 9
s 16667
= 18272 198
refl 18271
law 18274
subst 18273 9 16654 16675 18275
= 18269 198
refl 18268
law 18278
subst 18277 7 9 1665 18279
subst 18270 18271 18252 18276 18280
addS 6 1
law 18282
subst 18267 18268 18252 18281 18283
intro 18284
gen 18285
mp 18255 18265 18286
gen 18287
mp 12 18250 18288
intro 18289
+ 0 198
= 18291 198
imp 3 18292
all 18293
+ 0 0
= 18295 0
ind 3
add0 0
law 18298
mp 18296 18297 18299
+ 0 6
= 18301 1
s 2
s 2341
= 18304 198
refl 18303
law 18306
subst 18305 2 1 1665 18307
addS 0 1
law 18309
subst 18302 18303 198 18308 18310
intro 18311
gen 18312
mp 18294 18300 18313
mp 4 18290 18314"
run_cmd NormAddMeta.Checked.install ``target ``certificate `NormAddReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ NormAddKernel.Derives .pa [] target :=
  (NormAddKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : NormAddKernel.Env) : NormAddKernel.Holds ρ target :=
  NormAddKernel.accept_sound verified ρ
theorem paConsistent : ¬ NormAddKernel.Derives .pa [] .bot := NormAddKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False))) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n2 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False))) → (((((n1 + n2) = n3) → (∀ n5 : Nat, (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n3 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n3) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False)))) → ((((((n1 + n3) = n2) → (∀ n5 : Nat, (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n3 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n3) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False)))) → ((((n2 + n3) = n1) → (∀ n5 : Nat, (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n3 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n3) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False)))) → False)) → False) → False)) → False)))))))))))) :=
  NormAddKernel.export_negative verified NormAddKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (∃ n6 : Nat, ((n4 + n6) = n5)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (∃ n6 : Nat, ((n4 + n6) = n5)))) → ((((n1 + n2) = n3) → (∀ n5 : Nat, ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n3 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n3))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n3 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (∃ n6 : Nat, ((n4 + n6) = n5))))) ∧ ((((n1 + n3) = n2) → (∀ n5 : Nat, ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n3 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n3))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n3 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (∃ n6 : Nat, ((n4 + n6) = n5))))) ∧ (((n2 + n3) = n1) → (∀ n5 : Nat, ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n3 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n3))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n3 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (∃ n6 : Nat, ((n4 + n6) = n5)))))))))))))))))) :=
  NormAddKernel.export_correct verified NormAddKernel.emptyEnv em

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
end NormAddReplay
