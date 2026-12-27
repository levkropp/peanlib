-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact BinaryCastReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace BinaryCastKernel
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

end BinaryCastKernel



namespace BinaryCastKernel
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

end BinaryCastKernel



namespace BinaryCastKernel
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

end BinaryCastKernel



namespace BinaryCastKernel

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

end BinaryCastKernel



namespace BinaryCastKernel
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

end BinaryCastKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace BinaryCastKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``BinaryCastKernel.Term.var
  | "z" => some ``BinaryCastKernel.Term.zero
  | "s" => some ``BinaryCastKernel.Term.succ
  | "+" => some ``BinaryCastKernel.Term.add
  | "*" => some ``BinaryCastKernel.Term.mul
  | "bot" => some ``BinaryCastKernel.Form.bot
  | "=" => some ``BinaryCastKernel.Form.eq
  | "in" => some ``BinaryCastKernel.Form.mem
  | "imp" => some ``BinaryCastKernel.Form.imp
  | "all" => some ``BinaryCastKernel.Form.allN
  | "allS" => some ``BinaryCastKernel.Form.allS
  | "refl" => some ``BinaryCastKernel.Law.refl
  | "inj" => some ``BinaryCastKernel.Law.injective
  | "nz" => some ``BinaryCastKernel.Law.nonzero
  | "add0" => some ``BinaryCastKernel.Law.addZero
  | "addS" => some ``BinaryCastKernel.Law.addSucc
  | "mul0" => some ``BinaryCastKernel.Law.mulZero
  | "mulS" => some ``BinaryCastKernel.Law.mulSucc
  | "?" => some ``BinaryCastKernel.Proof.hole
  | "hyp" => some ``BinaryCastKernel.Proof.hyp
  | "law" => some ``BinaryCastKernel.Proof.law
  | "intro" => some ``BinaryCastKernel.Proof.intro
  | "mp" => some ``BinaryCastKernel.Proof.app
  | "dne" => some ``BinaryCastKernel.Proof.dne
  | "gen" => some ``BinaryCastKernel.Proof.genN
  | "genS" => some ``BinaryCastKernel.Proof.genS
  | "spec" => some ``BinaryCastKernel.Proof.specN
  | "specS" => some ``BinaryCastKernel.Proof.specS
  | "subst" => some ``BinaryCastKernel.Proof.subst
  | "ind" => some ``BinaryCastKernel.Proof.ind
  | "comp" => some ``BinaryCastKernel.Proof.comp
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

end BinaryCastKernel.Export



namespace BinaryCastMeta.Direct
open BinaryCastKernel Lean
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
  | term (t : BinaryCastKernel.Term)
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

def termM : BinaryCastKernel.Term → M Expr
  | .var n => do aM ``BinaryCastKernel.Term.var #[← natM n]
  | .zero => cM ``BinaryCastKernel.Term.zero
  | .succ x => do aM ``BinaryCastKernel.Term.succ #[← termM x]
  | .add x y => do aM ``BinaryCastKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``BinaryCastKernel.Term.mul #[← termM x,← termM y]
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

end BinaryCastMeta.Direct

open BinaryCastKernel Lean
namespace BinaryCastMeta.Checked
open BinaryCastMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (BinaryCastKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : BinaryCastKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : BinaryCastKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end BinaryCastMeta.Checked

namespace BinaryCastMeta.Checked
open BinaryCastKernel Lean Direct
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
end BinaryCastMeta.Checked



namespace BinaryCastReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : BinaryCastKernel.Form :=
  peanis_table% "v n7
v n4
+ 0 1
v n6
v n5
+ 3 4
= 2 5
+ 4 4
v n3
+ 7 8
v n0
+ 9 10
+ 1 1
v n2
+ 12 13
v n1
+ 14 15
= 11 16
+ 0 0
+ 18 8
+ 19 10
+ 3 3
+ 21 13
+ 22 15
= 20 23
imp 17 24
imp 6 25
all 26
all 27
all 28
all 29
all 30
all 31
all 32
all 33
+ 15 10
= 35 13
+ 13 10
= 37 8
bot
imp 38 39
all 40
imp 41 39
imp 42 36
+ 8 10
= 44 13
imp 45 39
all 46
imp 47 39
z
= 10 49
imp 48 50
imp 51 39
imp 43 52
imp 53 39
imp 36 54
all 55
all 56
all 57
= 37 15
+ 15 49
= 60 13
imp 42 61
= 49 49
imp 48 63
imp 64 39
imp 62 65
imp 66 39
imp 59 67
all 68
all 69
all 70
+ 15 15
* 13 72
+ 10 73
= 74 8
s 15
+ 76 10
= 77 8
imp 78 39
all 79
imp 80 39
+ 73 10
= 82 8
imp 83 39
imp 81 84
imp 85 39
imp 81 86
imp 75 87
all 88
all 89
all 90
all 91
+ 13 13
* 8 93
+ 15 94
= 95 1
s 13
+ 97 10
s 49
s 99
* 100 1
= 98 101
imp 102 39
all 103
imp 104 39
= 44 15
= 77 1
imp 107 39
all 108
imp 109 39
s 93
* 8 111
+ 112 10
= 113 1
imp 114 39
imp 110 115
imp 116 39
imp 106 117
imp 105 118
imp 96 119
all 120
all 121
all 122
all 123
all 124
= 98 1
imp 126 39
all 127
imp 128 39
* 8 13
+ 130 15
= 131 1
= 35 99
imp 133 39
all 134
imp 135 39
+ 12 10
+ 72 10
+ 138 94
= 137 139
+ 93 15
s 141
+ 142 10
= 143 101
imp 144 39
all 145
imp 146 39
imp 147 39
imp 140 148
imp 149 39
imp 136 150
imp 132 151
imp 129 152
all 153
all 154
all 155
all 156
all 157
+ 99 10
= 159 15
imp 160 39
all 161
imp 162 39
* 13 15
+ 164 10
= 165 8
imp 166 39
imp 81 167
imp 168 39
imp 169 39
all 170
imp 171 39
imp 172 39
all 173
imp 174 39
imp 163 175
all 176
all 177
s 8
+ 179 10
= 180 4
imp 181 39
all 182
imp 183 39
* 1 8
+ 185 13
= 186 4
imp 187 39
imp 184 188
imp 189 39
= 77 4
imp 191 39
all 192
imp 193 39
* 1 15
+ 195 10
= 196 4
imp 197 39
imp 194 198
imp 199 39
= 8 15
= 13 10
imp 202 39
imp 201 203
imp 204 39
imp 200 205
imp 190 206
all 207
all 208
all 209
all 210
all 211
all 212
+ 15 99
+ 10 99
= 214 215
= 15 10
imp 216 217
all 218
all 219
* 8 15
+ 13 221
* 8 10
+ 49 223
= 222 224
imp 225 39
all 226
imp 227 39
imp 228 39
all 229
imp 230 39
* 13 10
= 232 15
imp 233 39
all 234
imp 235 39
imp 231 236
imp 236 231
imp 238 39
imp 237 239
imp 240 39
all 241
all 242
imp 63 63
= 159 49
imp 245 39
all 246
imp 247 39
= 77 49
imp 249 39
all 250
imp 251 39
* 49 49
+ 253 10
= 254 15
imp 255 39
imp 252 256
imp 257 39
imp 258 39
all 259
imp 260 39
imp 248 261
imp 262 39
imp 244 263
imp 264 39
all 265
= 10 10
imp 63 267
* 49 10
+ 269 15
= 270 15
imp 271 39
all 272
imp 273 39
imp 274 39
imp 252 275
imp 276 39
imp 248 277
imp 278 39
imp 268 279
imp 280 39
all 281
= 159 13
imp 283 39
all 284
imp 285 39
imp 286 160
= 37 99
imp 288 39
all 289
imp 290 39
imp 291 50
imp 292 39
imp 287 293
imp 294 39
= 215 15
imp 286 296
imp 295 297
all 298
all 299
s 1
+ 301 10
= 302 8
imp 303 39
all 304
imp 305 39
s 14
+ 307 10
+ 8 8
+ 309 15
= 308 310
imp 311 39
all 312
imp 313 39
imp 136 314
imp 291 315
imp 306 316
all 317
all 318
all 319
all 320
= 8 13
= 98 15
imp 323 39
all 324
imp 325 39
imp 326 314
imp 322 327
all 328
all 329
all 330
all 331
+ 100 10
= 333 141
imp 334 39
all 335
imp 336 39
imp 286 337
all 338
all 339
= 77 13
imp 341 39
all 342
imp 343 39
imp 344 39
imp 326 345
all 346
all 347
imp 217 39
imp 326 349
all 350
all 351
imp 59 39
all 353
imp 354 39
imp 355 345
imp 345 355
imp 357 39
imp 356 358
imp 359 39
all 360
all 361
= 77 100
imp 363 39
all 364
imp 365 39
* 100 15
+ 367 10
= 368 138
imp 369 39
imp 366 370
imp 371 39
imp 366 372
all 373
all 374
= 180 13
imp 376 39
all 377
imp 378 39
s 310
+ 380 10
= 381 93
imp 382 39
all 383
imp 384 39
imp 136 385
imp 379 386
all 387
all 388
all 389
= 302 13
imp 391 39
all 392
imp 393 39
= 180 15
imp 395 39
all 396
imp 397 39
s 185
+ 399 10
= 400 164
imp 401 39
all 402
imp 403 39
imp 398 404
imp 394 405
all 406
all 407
all 408
all 409
s 164
+ 411 10
= 412 99
imp 413 39
all 414
imp 415 39
= 15 49
imp 416 417
imp 355 418
all 419
all 420
= 159 4
imp 422 39
all 423
imp 424 39
+ 4 10
= 426 1
imp 427 39
all 428
imp 429 39
= 196 8
* 4 1
s 432
+ 433 10
* 100 8
= 434 435
imp 436 39
all 437
imp 438 39
* 15 4
s 440
+ 441 10
= 442 8
imp 443 39
all 444
imp 445 39
imp 439 446
imp 431 447
imp 194 448
imp 430 449
imp 425 450
all 451
all 452
all 453
all 454
all 455
= 98 4
imp 457 39
all 458
imp 459 39
* 1 13
+ 461 15
= 462 8
* 15 10
= 464 4
imp 465 39
all 466
imp 467 39
= 464 1
imp 469 39
all 470
imp 471 39
= 464 3
imp 473 39
all 474
imp 475 39
= 464 13
imp 477 39
all 478
imp 479 39
imp 468 480
imp 476 481
all 482
imp 483 39
imp 472 484
imp 485 39
imp 486 39
imp 468 487
imp 488 39
= 464 8
imp 490 39
all 491
imp 492 39
imp 476 480
imp 493 494
all 495
imp 496 39
imp 468 497
imp 498 39
imp 499 39
imp 480 500
imp 501 39
imp 489 502
imp 463 503
imp 460 504
all 505
all 506
all 507
all 508
all 509
= 464 49
imp 511 39
all 512
imp 513 39
= 464 15
imp 515 39
all 516
imp 517 39
imp 480 480
imp 514 519
all 520
imp 521 39
imp 518 522
imp 523 39
imp 524 39
imp 514 525
imp 526 39
all 527
imp 493 480
imp 472 529
all 530
imp 531 39
imp 480 532
imp 533 39
imp 534 39
imp 493 535
imp 536 39
imp 472 480
imp 493 538
all 539
imp 540 39
imp 493 541
imp 542 39
imp 543 39
imp 480 544
imp 545 39
imp 537 546
all 547
all 548
all 549
* 99 15
s 551
= 333 552
imp 553 39
all 554
imp 555 39
* 10 552
+ 557 99
= 13 558
imp 559 39
all 560
imp 561 39
imp 562 39
imp 556 563
imp 564 39
= 98 3
imp 566 39
all 567
imp 568 39
* 97 8
s 570
= 77 571
imp 572 39
all 573
imp 574 39
* 10 571
+ 576 15
= 1 577
imp 578 39
all 579
imp 580 39
imp 581 39
imp 575 582
imp 583 39
* 15 0
s 585
+ 586 10
s 97
* 588 8
s 589
= 587 590
imp 591 39
all 592
imp 593 39
* 10 590
+ 595 585
= 1 596
imp 597 39
all 598
imp 599 39
imp 600 39
imp 594 601
imp 602 39
imp 584 603
imp 569 604
all 605
all 606
* 301 15
s 608
= 180 609
imp 610 39
all 611
imp 612 39
* 10 609
+ 614 8
= 13 615
imp 616 39
all 617
imp 618 39
imp 619 39
imp 613 620
imp 621 39
imp 622 39
imp 607 623
imp 624 39
imp 625 39
imp 565 626
imp 627 39
imp 628 39
all 629
imp 630 39
imp 631 39
all 632
imp 633 39
imp 634 39
all 635
imp 636 39
all 637
all 638
+ 1 10
= 640 8
imp 641 39
all 642
imp 643 39
v n8
= 98 645
imp 646 39
all 647
imp 648 39
v n9
* 15 650
s 651
+ 652 10
= 653 590
imp 654 39
all 655
imp 656 39
+ 595 651
= 1 658
imp 659 39
all 660
imp 661 39
imp 662 39
imp 657 663
imp 664 39
imp 584 665
imp 649 666
all 667
all 668
s 3
* 670 15
s 671
= 302 672
imp 673 39
all 674
imp 675 39
* 10 672
+ 677 1
= 13 678
imp 679 39
all 680
imp 681 39
imp 682 39
imp 676 683
imp 684 39
imp 685 39
imp 669 686
imp 687 39
imp 688 39
imp 565 689
imp 690 39
imp 691 39
all 692
imp 693 39
imp 694 39
all 695
imp 696 39
= 98 0
imp 698 39
all 699
imp 700 39
imp 701 666
all 702
all 703
s 4
* 705 15
s 706
= 180 707
imp 708 39
all 709
imp 710 39
* 10 707
+ 712 8
= 13 713
imp 714 39
all 715
imp 716 39
imp 717 39
imp 711 718
imp 719 39
imp 720 39
imp 704 721
imp 722 39
imp 723 39
imp 565 724
imp 725 39
imp 726 39
all 727
imp 728 39
imp 729 39
all 730
imp 731 39
imp 732 355
imp 697 733
imp 644 734
imp 425 735
all 736
all 737
all 738
all 739
all 740
imp 569 666
all 742
all 743
imp 744 623
imp 745 39
imp 746 39
imp 565 747
imp 748 39
imp 749 39
all 750
imp 751 39
imp 752 39
all 753
imp 754 39
+ 645 3
= 98 756
imp 757 39
all 758
imp 759 39
imp 760 666
all 761
all 762
* 4 8
s 764
+ 765 10
+ 3 1
s 767
* 768 15
s 769
= 766 770
imp 771 39
all 772
imp 773 39
* 10 770
+ 775 764
= 13 776
imp 777 39
all 778
imp 779 39
imp 780 39
imp 774 781
imp 782 39
imp 783 39
imp 763 784
imp 785 39
imp 786 39
imp 565 787
imp 788 39
imp 789 39
all 790
imp 791 39
imp 792 39
all 793
imp 794 39
imp 755 795
all 796
all 797
imp 634 798
all 799
all 800
all 801
s 10
+ 803 803
+ 10 10
s 805
s 806
= 804 807
all 808
+ 35 35
+ 72 805
= 810 811
all 812
all 813
s 810
+ 72 806
= 815 816
all 817
all 818
s 72
+ 820 805
= 815 821
all 822
all 823
s 35
+ 825 825
+ 820 806
= 826 827
all 828
all 829
+ 464 464
* 15 805
= 831 832
all 833
all 834
+ 831 15
* 15 806
= 836 837
all 838
all 839
* 100 10
= 841 805
all 842
imp 843 39
imp 840 844
imp 845 39
imp 846 39
imp 835 847
imp 848 39
imp 849 39
imp 830 850
imp 851 39
imp 852 39
imp 824 853
imp 854 39
imp 855 39
imp 819 856
imp 857 39
imp 858 39
imp 814 859
imp 860 39
imp 861 39
imp 809 862
imp 863 39
imp 864 39
imp 802 865
imp 866 39
imp 867 39
imp 741 868
imp 869 39
imp 870 39
imp 639 871
imp 872 39
imp 873 39
imp 550 874
imp 875 39
imp 876 39
imp 528 877
imp 878 39
imp 879 39
imp 510 880
imp 881 39
imp 882 39
imp 456 883
imp 884 39
imp 885 39
imp 421 886
imp 887 39
imp 888 39
imp 410 889
imp 890 39
imp 891 39
imp 390 892
imp 893 39
imp 894 39
imp 375 895
imp 896 39
imp 897 39
imp 362 898
imp 899 39
imp 900 39
imp 352 901
imp 902 39
imp 903 39
imp 348 904
imp 905 39
imp 906 39
imp 340 907
imp 908 39
imp 909 39
imp 332 910
imp 911 39
imp 912 39
imp 321 913
imp 914 39
imp 915 39
imp 300 916
imp 917 39
imp 918 39
imp 282 919
imp 920 39
imp 921 39
imp 266 922
imp 923 39
imp 924 39
imp 243 925
imp 926 39
imp 927 39
imp 220 928
imp 929 39
imp 930 39
imp 213 931
imp 932 39
imp 933 39
imp 178 934
imp 935 39
imp 936 39
imp 158 937
imp 938 39
imp 939 39
imp 125 940
imp 941 39
imp 942 39
imp 92 943
imp 944 39
imp 945 39
imp 71 946
imp 947 39
imp 948 39
imp 58 949
imp 950 39
imp 951 39
imp 34 952
imp 953 39"
noncomputable def certificate : BinaryCastKernel.Proof :=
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
v n7
+ 226 137
v n6
v n5
+ 228 229
= 227 230
+ 229 229
+ 232 122
+ 233 1
+ 137 137
+ 235 17
+ 236 5
= 234 237
+ 226 226
+ 239 122
+ 240 1
+ 228 228
+ 242 17
+ 243 5
= 241 244
imp 238 245
imp 231 246
all 247
all 248
all 249
all 250
all 251
all 252
all 253
all 254
= 8 0
imp 256 89
all 257
imp 258 89
imp 259 201
all 260
= 25 122
imp 262 89
all 263
imp 264 89
imp 265 211
imp 127 201
imp 267 89
imp 266 268
imp 269 89
imp 211 270
all 271
all 272
all 273
+ 5 0
= 275 17
imp 265 276
= 0 0
imp 127 278
imp 279 89
imp 277 280
imp 281 89
imp 115 282
all 283
all 284
all 285
+ 5 5
* 17 287
+ 1 288
= 289 122
= 7 122
imp 291 89
all 292
imp 293 89
+ 288 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 294 299
imp 290 300
all 301
all 302
all 303
all 304
s 145
+ 306 1
= 307 18
imp 308 89
all 309
imp 310 89
s 122
+ 312 1
= 313 17
imp 314 89
all 315
imp 316 89
imp 311 317
all 318
all 319
all 320
+ 17 17
* 122 322
+ 5 323
= 324 137
s 51
* 326 137
= 179 327
imp 328 89
all 329
imp 330 89
= 7 137
imp 332 89
all 333
imp 334 89
s 322
* 122 336
+ 337 1
= 338 137
imp 339 89
imp 335 340
imp 341 89
imp 128 342
imp 331 343
imp 325 344
all 345
all 346
all 347
all 348
all 349
= 179 137
imp 351 89
all 352
imp 353 89
* 122 17
+ 355 5
= 356 137
= 8 51
imp 358 89
all 359
imp 360 89
+ 235 1
+ 287 1
+ 363 323
= 362 364
+ 322 5
s 366
+ 367 1
= 368 327
imp 369 89
all 370
imp 371 89
imp 372 89
imp 365 373
imp 374 89
imp 361 375
imp 357 376
imp 354 377
all 378
all 379
all 380
all 381
all 382
+ 51 1
= 384 5
imp 385 89
all 386
imp 387 89
imp 388 207
all 389
= 384 6
imp 391 89
all 392
imp 393 89
all 394
= 7 312
imp 396 89
all 397
imp 398 89
* 312 1
+ 400 5
= 401 17
imp 402 89
all 403
imp 404 89
imp 405 89
imp 399 406
imp 407 89
imp 408 89
all 409
imp 410 89
all 411
all 412
+ 69 1
= 414 122
imp 415 89
imp 294 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 388 424
all 425
all 426
= 7 17
imp 428 89
all 429
imp 430 89
imp 210 431
all 432
all 433
s 137
+ 435 1
s 229
= 436 437
imp 438 89
all 439
imp 440 89
* 435 5
+ 442 122
= 443 229
* 435 1
+ 445 17
= 446 229
imp 447 214
imp 444 448
imp 441 449
all 450
all 451
all 452
all 453
all 454
all 455
= 313 229
imp 457 89
all 458
imp 459 89
* 137 122
+ 461 17
= 462 229
imp 463 89
imp 460 464
imp 465 89
= 7 229
imp 467 89
all 468
imp 469 89
* 137 5
+ 471 1
= 472 229
imp 473 89
imp 470 474
imp 475 89
= 122 5
= 17 1
imp 478 89
imp 477 479
imp 480 89
imp 476 481
imp 466 482
all 483
all 484
all 485
all 486
all 487
all 488
+ 5 51
+ 1 51
= 490 491
imp 492 114
all 493
all 494
* 122 1
= 496 17
imp 497 89
all 498
imp 499 89
= 496 18
imp 501 89
all 502
imp 503 89
= 496 5
imp 505 89
all 506
imp 507 89
imp 504 508
imp 500 509
all 510
all 511
all 512
imp 504 500
imp 508 514
all 515
all 516
all 517
+ 17 158
+ 0 496
= 519 520
imp 521 89
all 522
imp 523 89
imp 524 89
all 525
imp 526 89
= 70 5
imp 528 89
all 529
imp 530 89
imp 527 531
all 532
all 533
imp 531 527
all 535
all 536
imp 535 89
imp 532 538
imp 539 89
all 540
all 541
imp 278 278
= 384 0
imp 544 89
all 545
imp 546 89
= 7 0
imp 548 89
all 549
imp 550 89
* 0 0
+ 552 1
= 553 5
imp 554 89
imp 551 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 547 560
imp 561 89
imp 543 562
imp 563 89
all 564
= 1 1
imp 278 566
+ 48 5
= 568 5
imp 569 89
all 570
imp 571 89
imp 572 89
imp 551 573
imp 574 89
imp 547 575
imp 576 89
imp 567 577
imp 578 89
all 579
= 384 17
imp 581 89
all 582
imp 583 89
imp 584 385
= 25 51
imp 586 89
all 587
imp 588 89
imp 589 201
imp 590 89
imp 585 591
imp 592 89
= 491 5
imp 584 594
imp 593 595
all 596
all 597
= 436 122
imp 599 89
all 600
imp 601 89
s 236
+ 603 1
+ 122 122
+ 605 5
= 604 606
imp 607 89
all 608
imp 609 89
imp 361 610
imp 589 611
imp 602 612
all 613
all 614
all 615
all 616
s 143
+ 618 1
= 619 145
imp 620 89
all 621
imp 622 89
imp 118 623
imp 602 624
all 625
all 626
all 627
all 628
= 122 17
imp 196 610
imp 630 631
all 632
all 633
all 634
all 635
+ 326 1
= 637 366
imp 638 89
all 639
imp 640 89
imp 584 641
all 642
all 643
imp 431 89
imp 196 645
all 646
all 647
imp 196 89
imp 649 214
all 650
all 651
imp 118 645
imp 645 118
imp 654 89
imp 653 655
imp 656 89
all 657
all 658
= 7 326
imp 660 89
all 661
imp 662 89
* 326 5
+ 664 1
= 665 363
imp 666 89
imp 663 667
imp 668 89
imp 663 669
all 670
all 671
s 606
+ 673 1
= 674 322
imp 675 89
all 676
imp 677 89
imp 361 678
imp 317 679
all 680
all 681
all 682
s 156
+ 684 1
= 685 158
imp 686 89
all 687
imp 688 89
imp 118 689
imp 584 690
imp 602 691
all 692
all 693
all 694
all 695
= 384 69
imp 697 89
all 698
imp 699 89
imp 388 700
imp 584 701
all 702
all 703
= 436 17
imp 705 89
all 706
imp 707 89
= 313 5
imp 709 89
all 710
imp 711 89
s 461
+ 713 1
= 714 69
imp 715 89
all 716
imp 717 89
imp 712 718
imp 708 719
all 720
all 721
all 722
all 723
s 69
+ 725 1
= 726 51
imp 727 89
all 728
imp 729 89
= 5 0
imp 730 731
imp 118 732
all 733
all 734
s 158
+ 736 1
= 737 69
imp 738 89
all 739
imp 740 89
imp 741 317
all 742
all 743
all 744
= 384 229
imp 746 89
all 747
imp 748 89
+ 229 1
= 750 137
imp 751 89
all 752
imp 753 89
= 472 122
* 229 137
s 756
+ 757 1
* 326 122
= 758 759
imp 760 89
all 761
imp 762 89
* 5 229
s 764
+ 765 1
= 766 122
imp 767 89
all 768
imp 769 89
imp 763 770
imp 755 771
imp 470 772
imp 754 773
imp 749 774
all 775
all 776
all 777
all 778
all 779
* 229 5
+ 137 781
* 229 1
+ 122 783
= 782 784
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
+ 122 781
+ 17 783
= 792 793
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
= 782 793
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 800 807
imp 791 808
all 809
all 810
all 811
all 812
+ 122 471
* 137 1
+ 17 815
= 814 816
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
+ 17 471
+ 122 815
= 824 825
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 823 832
all 833
all 834
all 835
= 815 122
imp 837 89
all 838
imp 839 89
imp 823 800
imp 840 841
all 842
all 843
all 844
all 845
= 59 122
imp 847 89
all 848
imp 849 89
= 59 137
imp 851 89
all 852
imp 853 89
= 59 229
imp 855 89
all 856
imp 857 89
= 59 17
imp 859 89
all 860
imp 861 89
imp 858 862
imp 854 863
all 864
imp 865 89
imp 854 866
imp 867 89
imp 868 89
imp 850 869
imp 870 89
imp 850 863
all 872
imp 873 89
imp 854 874
imp 875 89
imp 876 89
imp 862 877
imp 878 89
imp 871 879
imp 791 880
all 881
all 882
all 883
all 884
imp 850 862
imp 854 886
all 887
imp 888 89
imp 862 889
imp 890 89
imp 891 89
imp 850 892
imp 893 89
imp 854 862
imp 850 895
all 896
imp 897 89
imp 850 898
imp 899 89
imp 900 89
imp 862 901
imp 902 89
imp 894 903
all 904
all 905
all 906
= 179 229
imp 908 89
all 909
imp 910 89
+ 156 5
= 912 122
= 59 228
imp 914 89
all 915
imp 916 89
imp 917 863
all 918
imp 919 89
imp 854 920
imp 921 89
imp 922 89
imp 858 923
imp 924 89
imp 917 862
imp 850 926
all 927
imp 928 89
imp 858 929
imp 930 89
imp 931 89
imp 862 932
imp 933 89
imp 925 934
imp 913 935
imp 911 936
all 937
all 938
all 939
all 940
all 941
imp 862 862
imp 97 943
all 944
imp 945 89
imp 92 946
imp 947 89
imp 948 89
imp 97 949
imp 950 89
all 951
* 51 5
s 953
= 637 954
imp 955 89
all 956
imp 957 89
* 1 954
+ 959 51
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 958 965
imp 966 89
= 179 0
imp 968 89
all 969
imp 970 89
* 178 122
s 972
= 7 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 5
= 137 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
s 178
* 987 122
s 988
= 766 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 764
= 137 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 986 1002
imp 971 1003
all 1004
all 1005
imp 967 89
imp 1006 1007
imp 1008 89
imp 1009 89
imp 967 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
all 1018
= 496 69
imp 1020 89
all 1021
imp 1022 89
imp 500 1023
all 1024
all 1025
all 1026
imp 183 118
all 1028
all 1029
= 25 69
imp 1031 89
all 1032
imp 1033 89
imp 388 1034
all 1035
all 1036
= 8 122
imp 1038 89
all 1039
imp 1040 89
imp 1041 862
imp 388 1042
all 1043
imp 131 89
imp 1044 1045
imp 1046 89
imp 1047 89
imp 388 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
all 1053
all 1054
* 973 1
+ 1056 5
= 1057 137
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 977 1062
imp 1063 89
imp 1064 986
all 1065
all 1066
all 1067
all 1068
imp 986 89
all 1070
imp 1071 89
all 1072
all 1073
all 1074
* 5 5
* 5 1076
s 1077
= 58 1078
imp 1079 89
all 1080
imp 1081 89
imp 388 1082
all 1083
* 355 59
* 158 70
= 1085 1086
all 1087
all 1088
all 1089
all 1090
= 384 137
imp 1092 89
all 1093
imp 1094 89
= 8 137
imp 1096 89
all 1097
imp 1098 89
imp 1099 858
imp 388 1100
all 1101
* 178 229
s 1103
* 1104 5
* 312 229
s 1106
* 1107 1
s 1108
= 1105 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 431 1116
imp 265 1117
imp 1102 1118
imp 1095 1119
all 1120
all 1121
all 1122
all 1123
s 70
* 5 1125
+ 1126 1
* 17 1127
s 1128
* 725 1125
= 1129 1130
all 1131
all 1132
all 1133
imp 214 850
imp 388 1135
all 1136
* 6 137
s 1138
* 1139 1
* 312 137
s 1141
* 1142 17
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
imp 294 1148
all 1149
imp 1150 89
all 1151
imp 1152 89
imp 1137 1153
imp 584 1154
all 1155
all 1156
s 400
* 1158 356
+ 17 1159
* 1 356
+ 1161 17
* 1162 312
+ 1163 5
= 1160 1164
all 1165
all 1166
all 1167
all 1168
= 179 1142
imp 1170 89
all 1171
imp 1172 89
* 1 1142
+ 1174 17
= 229 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
* 1142 1
= 1183 5
imp 1184 89
all 1185
imp 1186 89
+ 229 5
= 1188 1175
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1173 1193
imp 1194 89
imp 1187 1195
imp 1182 1196
all 1197
all 1198
all 1199
all 1200
all 1201
= 384 122
imp 1203 89
all 1204
imp 1205 89
imp 1041 854
imp 388 1207
all 1208
= 5 1175
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1173 1214
imp 1215 89
* 178 228
s 1217
= 7 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 5
= 226 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
= 122 1224
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1222 1236
imp 1237 89
imp 1231 1238
imp 911 1239
all 1240
all 1241
imp 1242 89
imp 1216 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1041 1248
imp 1209 1249
imp 1206 1250
all 1251
all 1252
all 1253
all 1254
imp 986 1099
all 1256
all 1257
all 1258
all 1259
= 179 312
imp 1261 89
all 1262
imp 1263 89
+ 400 17
= 1265 137
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
= 401 137
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 399 1277
imp 1278 89
imp 1279 114
imp 1272 1280
all 1281
all 1282
all 1283
all 1284
imp 986 1064
all 1286
all 1287
all 1288
all 1289
= 7 1142
imp 1291 89
all 1292
imp 1293 89
+ 1174 5
= 229 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1294 1300
imp 1301 89
imp 1302 114
imp 1182 1303
all 1304
all 1305
all 1306
all 1307
all 1308
= 138 5
imp 1310 89
all 1311
imp 1312 89
* 178 137
s 1314
= 7 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 5
= 122 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
imp 1231 1328
imp 911 1329
all 1330
all 1331
imp 1332 89
all 1333
imp 1334 89
imp 1313 1335
imp 1044 1336
imp 388 1337
all 1338
all 1339
all 1340
all 1341
s 442
= 313 1343
imp 1344 89
all 1345
imp 1346 89
* 1 1343
+ 1348 122
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1347 1354
imp 1355 89
= 179 228
imp 1357 89
all 1358
imp 1359 89
* 178 226
s 1361
= 7 1362
imp 1363 89
all 1364
imp 1365 89
v n8
* 1 1362
+ 1368 5
= 1367 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1366 1374
imp 1375 89
imp 1376 986
imp 1360 1377
all 1378
all 1379
imp 1380 89
imp 1356 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
all 1389
all 1390
all 1391
all 1392
* 178 1367
s 1394
= 7 1395
imp 1396 89
all 1397
imp 1398 89
v n9
* 1 1395
+ 1401 5
= 1400 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1399 1407
imp 1408 89
imp 1409 1231
imp 911 1410
all 1411
all 1412
= 179 122
imp 1414 89
all 1415
imp 1416 89
= 229 1321
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1319 1422
imp 1423 89
imp 1424 1231
imp 1417 1425
imp 1413 1426
all 1427
all 1428
all 1429
all 1430
all 1431
all 1432
all 1433
* 5 226
s 1435
+ 1436 1
= 1437 989
imp 1438 89
all 1439
imp 1440 89
+ 994 1435
= 137 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 986 1449
imp 1360 1450
all 1451
all 1452
imp 1356 89
imp 1453 1454
imp 1455 89
imp 1456 89
imp 967 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
s 228
= 179 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 1450
all 1471
all 1472
* 122 229
s 1474
+ 1475 1
s 435
* 1477 5
s 1478
= 1476 1479
imp 1480 89
all 1481
imp 1482 89
* 1 1479
+ 1484 1474
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1483 1490
imp 1491 89
imp 1492 89
imp 1473 1493
imp 1494 89
imp 1495 89
imp 967 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1465 1504
all 1505
all 1506
all 1507
imp 1465 89
all 1509
imp 1510 89
all 1511
all 1512
imp 202 118
imp 531 1514
all 1515
all 1516
* 5 228
s 1518
+ 1519 1
= 1520 989
imp 1521 89
all 1522
imp 1523 89
+ 994 1518
= 137 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1524 1530
imp 1531 89
imp 986 1532
imp 971 1533
all 1534
all 1535
= 313 954
imp 1537 89
all 1538
imp 1539 89
+ 959 122
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1540 1546
imp 1547 89
imp 1548 89
imp 1536 1549
imp 1550 89
imp 1551 89
imp 967 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
= 1 51
imp 1560 1561
all 1562
all 1563
= 313 1479
imp 1565 89
all 1566
imp 1567 89
+ 1484 122
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1568 1574
imp 1575 89
imp 1576 89
imp 1473 1577
imp 1578 89
imp 1579 89
imp 967 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 179 226
imp 1589 89
all 1590
imp 1591 89
* 5 1367
s 1593
+ 1594 1
= 1595 989
imp 1596 89
all 1597
imp 1598 89
+ 994 1593
= 137 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
imp 986 1607
imp 1592 1608
all 1609
all 1610
* 437 5
s 1612
= 313 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 122
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1611 1627
imp 1628 89
imp 1629 89
imp 967 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
* 1 122
= 5 1639
imp 1640 89
imp 1638 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1588 1646
all 1647
all 1648
all 1649
= 436 1613
imp 1651 89
all 1652
imp 1653 89
+ 1618 137
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1654 1660
imp 1661 89
imp 1662 89
imp 1611 1663
imp 1664 89
imp 1665 89
imp 967 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1638 114
imp 1674 1675
all 1676
all 1677
all 1678
all 1679
* 5 1400
s 1681
+ 1682 1
= 1683 989
imp 1684 89
all 1685
imp 1686 89
+ 994 1681
= 137 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 986 1695
imp 1360 1696
all 1697
all 1698
imp 1699 1454
imp 1700 89
imp 1701 89
imp 967 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
+ 1367 228
= 179 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 1696
all 1716
all 1717
* 229 122
s 1719
+ 1720 1
+ 228 137
s 1722
* 1723 5
s 1724
= 1721 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 1719
= 17 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
imp 1738 89
imp 1718 1739
imp 1740 89
imp 1741 89
imp 967 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1710 1750
all 1751
all 1752
imp 1465 1753
all 1754
all 1755
all 1756
= 179 1367
imp 1758 89
all 1759
imp 1760 89
imp 1761 1696
all 1762
all 1763
* 1466 5
s 1765
= 436 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 137
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
imp 1779 89
imp 1764 1780
imp 1781 89
imp 1782 89
imp 967 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1592 1696
all 1792
all 1793
imp 1794 1627
imp 1795 89
imp 1796 89
imp 967 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 531
imp 1791 1806
imp 142 1807
all 1808
all 1809
all 1810
all 1811
all 1812
imp 1465 388
all 1814
all 1815
imp 388 1816
all 1817
imp 1805 118
imp 1791 1819
imp 142 1820
imp 749 1821
all 1822
all 1823
all 1824
all 1825
all 1826
+ 203 203
+ 1 1
s 1829
s 1830
= 1828 1831
all 1832
+ 8 8
+ 287 1829
= 1834 1835
all 1836
all 1837
s 1834
+ 287 1830
= 1839 1840
all 1841
all 1842
s 287
+ 1844 1829
= 1839 1845
all 1846
all 1847
+ 9 9
+ 1844 1830
= 1849 1850
all 1851
all 1852
+ 59 59
* 5 1829
= 1854 1855
all 1856
all 1857
+ 1854 5
* 5 1830
= 1859 1860
all 1861
all 1862
* 326 1
= 1864 1829
all 1865
imp 1866 89
imp 1863 1867
imp 1868 89
imp 1869 89
imp 1858 1870
imp 1871 89
imp 1872 89
imp 1853 1873
imp 1874 89
imp 1875 89
imp 1848 1876
imp 1877 89
imp 1878 89
imp 1843 1879
imp 1880 89
imp 1881 89
imp 1838 1882
imp 1883 89
imp 1884 89
imp 1833 1885
imp 1886 89
imp 1887 89
imp 1757 1888
imp 1889 89
imp 1890 89
imp 1827 1891
imp 1892 89
imp 1893 89
imp 1513 1894
imp 1895 89
imp 1896 89
imp 907 1897
imp 1898 89
imp 1899 89
imp 952 1900
imp 1901 89
imp 1902 89
imp 942 1903
imp 1904 89
imp 1905 89
imp 780 1906
imp 1907 89
imp 1908 89
imp 735 1909
imp 1910 89
imp 1911 89
imp 724 1912
imp 1913 89
imp 1914 89
imp 683 1915
imp 1916 89
imp 1917 89
imp 672 1918
imp 1919 89
imp 1920 89
imp 659 1921
imp 1922 89
imp 1923 89
imp 200 1924
imp 1925 89
imp 1926 89
imp 648 1927
imp 1928 89
imp 1929 89
imp 644 1930
imp 1931 89
imp 1932 89
imp 636 1933
imp 1934 89
imp 1935 89
imp 617 1936
imp 1937 89
imp 1938 89
imp 598 1939
imp 1940 89
imp 1941 89
imp 580 1942
imp 1943 89
imp 1944 89
imp 565 1945
imp 1946 89
imp 1947 89
imp 542 1948
imp 1949 89
imp 1950 89
imp 495 1951
imp 1952 89
imp 1953 89
imp 489 1954
imp 1955 89
imp 1956 89
imp 427 1957
imp 1958 89
imp 1959 89
imp 383 1960
imp 1961 89
imp 1962 89
imp 350 1963
imp 1964 89
imp 1965 89
imp 305 1966
imp 1967 89
imp 1968 89
imp 286 1969
imp 1970 89
imp 1971 89
imp 274 1972
imp 1973 89
hyp
mp 255 1975 1975
mp 274 1975 1975
mp 286 1975 1975
mp 305 1975 1975
mp 350 1975 1975
mp 383 1975 1975
mp 427 1975 1975
mp 489 1975 1975
mp 495 1975 1975
mp 542 1975 1975
mp 565 1975 1975
mp 580 1975 1975
mp 598 1975 1975
mp 617 1975 1975
mp 636 1975 1975
mp 644 1975 1975
mp 648 1975 1975
mp 200 1975 1975
mp 659 1975 1975
mp 672 1975 1975
mp 683 1975 1975
mp 724 1975 1975
mp 735 1975 1975
mp 780 1975 1975
mp 942 1975 1975
mp 952 1975 1975
mp 907 1975 1975
mp 1513 1975 1975
mp 1827 1975 1975
mp 1757 1975 1975
mp 1833 1975 1975
mp 1838 1975 1975
mp 1843 1975 1975
mp 1848 1975 1975
mp 1853 1975 1975
mp 1858 1975 1975
mp 1863 1975 1975
mp 1866 2012 1975
intro 2013
mp 1869 2011 2014
intro 2015
mp 1872 2010 2016
intro 2017
mp 1875 2009 2018
intro 2019
mp 1878 2008 2020
intro 2021
mp 1881 2007 2022
intro 2023
mp 1884 2006 2024
intro 2025
mp 1887 2005 2026
intro 2027
mp 1890 2004 2028
intro 2029
mp 1893 2003 2030
intro 2031
mp 1896 2002 2032
intro 2033
mp 1899 2001 2034
intro 2035
mp 1902 2000 2036
intro 2037
mp 1905 1999 2038
intro 2039
mp 1908 1998 2040
intro 2041
mp 1911 1997 2042
intro 2043
mp 1914 1996 2044
intro 2045
mp 1917 1995 2046
intro 2047
mp 1920 1994 2048
intro 2049
mp 1923 1993 2050
intro 2051
mp 1926 1992 2052
intro 2053
mp 1929 1991 2054
intro 2055
mp 1932 1990 2056
intro 2057
mp 1935 1989 2058
intro 2059
mp 1938 1988 2060
intro 2061
mp 1941 1987 2062
intro 2063
mp 1944 1986 2064
intro 2065
mp 1947 1985 2066
intro 2067
mp 1950 1984 2068
intro 2069
mp 1953 1983 2070
intro 2071
mp 1956 1982 2072
intro 2073
mp 1959 1981 2074
intro 2075
mp 1962 1980 2076
intro 2077
mp 1965 1979 2078
intro 2079
mp 1968 1978 2080
intro 2081
mp 1971 1977 2082
intro 2083
mp 1974 1976 2084
intro 2085
intro 2086
= 664 1
+ 51 51
* 2089 1
* 2089 5
= 2091 1
+ 55 55
+ 953 953
= 2094 1
+ 1 55
+ 5 953
= 2097 8
spec 56 1 1975
refl 2096
law 2100
subst 2098 55 1 2099 2101
+ 1 953
= 2094 2103
refl 2093
law 2105
subst 2104 55 1 2099 2106
subst 2095 2096 1829 2102 2107
= 2090 2093
+ 51 5
* 2110 1
+ 55 59
= 2111 2112
all 2113
spec 80 51 1975
spec 2114 51 2115
spec 2109 1 2116
subst 2092 2093 1829 2108 2117
= 664 64
= 1 2089
= 2089 1
+ 51 0
s 2122
= 2123 203
add0 51
law 2125
refl 2123
law 2127
subst 2124 2122 51 2126 2128
addS 51 0
law 2130
subst 2121 2123 326 2129 2131
refl 2089
law 2133
subst 2120 2089 326 2132 2134
refl 1864
law 2136
subst 2119 326 2089 2135 2137
subst 2088 2090 1829 2118 2138
gen 2139
mp 1866 2087 2140
intro 2141
+ 69 69
+ 2143 17
= 2144 1
+ 64 5
+ 64 2146
* 17 1844
= 1 2148
= 2148 1
+ 51 1829
* 5 2151
+ 51 287
* 17 2153
= 2154 1
+ 64 64
+ 5 2156
* 5 17
+ 2158 2158
+ 17 2159
= 2160 1
+ 5 64
+ 64 2162
+ 17 2158
+ 2158 2164
+ 2158 1
= 2165 2166
= 25 42
spec 15 5 1975
spec 2168 64 2169
refl 2163
law 2171
subst 2167 2162 2146 2170 2172
+ 17 2166
+ 2158 25
= 2174 2175
+ 122 8
+ 5 123
= 2177 2178
all 2179
spec 34 5 1975
spec 2180 64 2181
spec 2176 64 2182
subst 2161 2163 2147 2173 2183
* 5 51
+ 2185 1855
* 17 51
+ 2187 288
= 2188 1
+ 5 1855
+ 17 288
= 2191 25
= 288 1
= 2143 1
+ 64 59
+ 2158 69
= 2196 2166
* 1 17
= 70 2198
spec 66 5 1975
spec 2199 1 2200
refl 2195
law 2202
subst 2197 59 64 2201 2203
+ 1 69
= 2143 2205
refl 1854
law 2207
subst 2206 59 64 2201 2208
subst 2194 2195 2156 2204 2209
* 122 8
+ 158 496
= 2211 2212
all 2213
spec 74 5 1975
spec 2214 1 2215
spec 72 1 2216
subst 2193 1854 2156 2210 2217
refl 2190
law 2219
subst 2192 1855 2156 2218 2220
= 2188 289
spec 53 5 1975
refl 2186
law 2224
subst 2222 2185 5 2223 2225
subst 2189 2190 2157 2221 2226
* 17 384
+ 2187 70
= 2228 2229
spec 2214 51 2215
spec 2230 1829 2231
subst 2155 2186 2157 2227 2232
subst 2155 2157 2147 2184 2233
= 2148 70
= 1844 1
+ 1829 51
+ 287 51
= 2238 1
+ 1 384
+ 5 384
+ 51 8
= 2241 2242
spec 34 1 1975
spec 33 51 2244
spec 2243 1 2245
+ 1 491
+ 5 490
= 2248 8
spec 15 1 1975
spec 14 51 2250
refl 2247
law 2252
subst 2249 491 384 2251 2253
+ 5 8
= 363 2255
spec 23 1 1975
spec 22 1 2257
spec 2256 51 2258
subst 2239 2247 2240 2254 2259
subst 2239 2240 2151 2246 2260
= 1 2238
+ 1829 0
s 2263
+ 287 0
s 2265
= 2266 203
add0 1829
law 2268
refl 2264
law 2270
subst 2267 2263 1829 2269 2271
addS 1829 0
law 2273
subst 2239 2264 1830 2272 2274
refl 2237
law 2276
subst 2262 2237 1830 2275 2277
subst 2236 2237 2151 2261 2278
refl 1860
law 2280
subst 2235 1830 2151 2279 2281
subst 2150 2152 2147 2234 2282
subst 2149 1860 2147 2283 2281
+ 2156 5
+ 2159 1
+ 2158 2166
= 2286 2287
* 17 122
+ 2289 5
+ 2290 1
+ 2289 8
= 2291 2292
all 2293
spec 23 64 1975
spec 2294 64 2295
spec 2288 5 2296
= 2144 42
refl 1859
law 2299
subst 2298 1854 2156 2210 2300
subst 2145 2285 2147 2297 2301
subst 2145 2147 1860 2284 2302
gen 2303
gen 2304
mp 1863 2142 2305
intro 2306
= 1 288
refl 1855
law 2309
subst 2308 1855 2156 2218 2310
subst 2194 2156 1855 2311 2210
gen 2312
gen 2313
mp 1858 2307 2314
intro 2315
s 18
+ 2317 2317
= 2318 1
+ 1 287
+ 1 2320
+ 51 2321
+ 51 2322
+ 336 1844
= 1 2324
= 2324 1
+ 2153 2151
+ 51 322
+ 2328 2153
= 2329 1
+ 287 2151
+ 51 2331
+ 322 2153
+ 51 2333
= 2334 384
= 2333 1
+ 1 13
+ 51 2337
+ 5 2338
+ 5 17
+ 5 2340
+ 51 2341
+ 17 2342
= 2343 1
+ 5 2337
+ 51 2345
+ 17 2341
+ 51 2347
= 2348 384
= 2347 1
+ 5 13
+ 1 2351
+ 17 2340
+ 5 2353
= 2354 8
spec 2180 1 2181
spec 32 5 2356
refl 2352
law 2358
subst 2355 2351 2320 2357 2359
spec 32 13 2356
subst 2350 2352 2321 2360 2361
refl 2346
law 2363
subst 2349 2345 2321 2362 2364
+ 17 384
+ 51 25
= 2366 2367
spec 2180 51 2181
spec 2368 2337 2369
subst 2344 2346 2322 2365 2370
+ 5 2151
+ 5 2372
+ 17 2153
+ 17 2374
= 2375 25
= 2374 1
+ 5 1829
+ 51 2378
+ 17 287
+ 51 2380
= 2381 384
= 2380 1
+ 1 8
+ 5 18
= 2385 8
spec 2168 1 2169
refl 2384
law 2388
subst 2386 8 13 2387 2389
spec 32 1 2356
subst 2383 2384 2337 2390 2391
refl 2379
law 2393
subst 2382 2378 2337 2392 2394
spec 2368 1829 2369
subst 2377 2379 2338 2395 2396
refl 2373
law 2398
subst 2376 2372 2338 2397 2399
+ 322 1
+ 17 25
= 2401 2402
= 169 2177
all 2404
spec 23 5 1975
spec 2405 5 2406
spec 2403 2151 2407
subst 2336 2373 2339 2400 2408
subst 2336 2339 2322 2371 2409
refl 2332
law 2411
subst 2335 2331 2322 2410 2412
+ 2328 1
+ 51 2401
= 2414 2415
+ 2110 1
= 2417 2242
all 2418
spec 23 51 1975
spec 2419 287 2420
spec 2416 2151 2421
subst 2330 2332 2323 2413 2422
+ 2153 1830
+ 2328 1844
= 2425 2414
refl 2424
law 2427
subst 2426 1830 2151 2279 2428
+ 1 1844
= 2324 2430
= 336 1
+ 322 51
= 2433 1
+ 5 2110
spec 2368 5 2369
+ 17 51
+ 17 2437
= 2438 25
spec 2168 51 2169
refl 2248
law 2441
subst 2439 490 2110 2440 2442
spec 2403 51 2407
subst 2434 2248 2435 2443 2444
subst 2434 2435 2153 2436 2445
= 1 2433
+ 322 0
s 2448
= 2449 203
add0 287
law 2451
refl 2266
law 2453
subst 2450 2265 287 2452 2454
addS 287 0
law 2456
subst 2434 2266 1844 2455 2457
refl 2238
law 2459
subst 2447 2238 1844 2458 2460
subst 2432 2238 2153 2446 2461
refl 1850
law 2463
subst 2431 1844 2153 2462 2464
subst 2326 2424 2327 2429 2465
subst 2326 2327 2323 2423 2466
subst 2325 1850 2323 2467 2464
+ 51 13
+ 2469 2469
+ 51 2340
+ 2471 2471
= 2472 1
+ 13 2469
+ 51 2474
+ 2340 2471
+ 51 2476
= 2477 384
= 2476 1
+ 51 2320
+ 1 2480
spec 2243 2320 2245
+ 5 2469
+ 1 2483
+ 17 2471
+ 5 2485
= 2486 8
= 2485 1
+ 51 2351
+ 51 2353
= 2490 384
refl 2489
law 2492
subst 2491 2351 2320 2357 2493
spec 2368 13 2369
subst 2488 2489 2480 2494 2495
refl 2484
law 2497
subst 2487 2483 2480 2496 2498
+ 2340 1
= 2500 31
spec 22 5 2257
spec 2501 2469 2502
subst 2479 2484 2481 2499 2503
subst 2479 2481 2322 2482 2504
refl 2475
law 2506
subst 2478 2474 2322 2505 2507
+ 2471 1
+ 51 2500
= 2509 2510
spec 2419 13 2420
spec 2511 2469 2512
subst 2473 2475 2323 2508 2513
+ 2469 9
+ 2471 2317
= 2516 2509
= 2317 1
+ 13 51
+ 2340 51
= 2520 1
+ 1 2110
spec 2243 5 2245
+ 1 490
+ 5 2437
= 2525 8
refl 2524
law 2527
subst 2526 490 2110 2440 2528
spec 2501 51 2502
subst 2521 2524 2522 2529 2530
subst 2521 2522 2469 2523 2531
s 13
= 1 2520
+ 13 0
s 2535
+ 2340 0
s 2537
= 2538 203
add0 13
law 2540
refl 2536
law 2542
subst 2539 2535 13 2541 2543
addS 13 0
law 2545
subst 2521 2536 2533 2544 2546
refl 2519
law 2548
subst 2534 2519 2533 2547 2549
= 2317 203
refl 9
law 2552
subst 2551 8 13 2387 2553
subst 2518 2533 2519 2550 2554
subst 2518 2519 2469 2532 2555
refl 2515
law 2557
subst 2517 9 2469 2556 2558
+ 1 2317
= 2318 2560
refl 1849
law 2562
subst 2561 9 2469 2556 2563
subst 2319 2515 2470 2559 2564
subst 2319 2470 2323 2514 2565
subst 2319 2323 1850 2468 2566
gen 2567
gen 2568
mp 1853 2316 2569
intro 2570
+ 18 18
s 2572
= 2573 1
+ 336 287
= 1 2575
= 2575 1
+ 2153 1829
+ 2328 287
= 2579 1
+ 51 1835
+ 322 287
+ 51 2582
= 2583 384
= 2582 1
+ 5 2378
+ 17 2380
= 2587 25
refl 2586
law 2589
subst 2588 2378 2337 2392 2590
spec 2403 1829 2407
subst 2585 2586 2345 2591 2592
subst 2585 2345 2321 2362 2593
refl 2581
law 2595
subst 2584 1835 2321 2594 2596
spec 2416 1829 2421
subst 2580 2581 2322 2597 2598
= 2575 2320
refl 1845
law 2601
subst 2600 1844 2153 2462 2602
subst 2577 2578 2322 2599 2603
subst 2576 1845 2322 2604 2602
+ 2321 51
+ 5 322
+ 5 2607
+ 2608 51
= 2609 1
+ 2320 51
+ 1 2611
+ 2607 51
+ 5 2613
= 2614 8
= 2613 1
+ 1 2153
spec 2243 287 2245
+ 1 2238
+ 5 2433
= 2620 8
refl 2619
law 2622
subst 2621 2238 2153 2446 2623
+ 2607 1
+ 5 2401
= 2625 2626
spec 22 287 2257
spec 2627 51 2628
subst 2616 2619 2617 2624 2629
subst 2616 2617 2480 2618 2630
refl 2612
law 2632
subst 2615 2611 2480 2631 2633
+ 2608 1
+ 5 2625
= 2635 2636
spec 22 2320 2257
spec 2637 51 2638
subst 2610 2612 2481 2634 2639
subst 2610 2481 2322 2482 2640
s 2321
= 1 2609
+ 2321 0
s 2644
+ 2608 0
s 2646
= 2647 203
add0 2321
law 2649
refl 2645
law 2651
subst 2648 2644 2321 2650 2652
addS 2321 0
law 2654
subst 2610 2645 2642 2653 2655
refl 2606
law 2657
subst 2643 2606 2642 2656 2658
= 2573 203
= 2572 1
+ 13 13
+ 2340 2340
= 2663 1
spec 2501 13 2502
subst 2664 2352 2321 2360 2665
+ 13 8
+ 2340 18
= 2668 2500
refl 2667
law 2670
subst 2669 8 13 2387 2671
+ 1 18
= 2572 2673
refl 1834
law 2675
subst 2674 8 13 2387 2676
subst 2661 2667 2662 2672 2677
subst 2661 2662 2321 2666 2678
refl 1839
law 2680
subst 2660 1834 2321 2679 2681
subst 2574 2642 2606 2659 2682
subst 2574 2606 2322 2641 2683
subst 2574 2322 1845 2605 2684
gen 2685
gen 2686
mp 1848 2571 2687
intro 2688
+ 322 1844
= 1 2690
= 2690 1
= 2690 2401
refl 1840
law 2694
subst 2693 1830 2151 2279 2695
subst 2692 2331 2322 2410 2696
subst 2691 1840 2322 2697 2695
subst 2574 2322 1840 2698 2684
gen 2699
gen 2700
mp 1843 2689 2701
intro 2702
= 1 2582
refl 1835
law 2705
subst 2704 1835 2321 2594 2706
subst 2661 2321 1835 2707 2679
gen 2708
gen 2709
mp 1838 2703 2710
intro 2711
+ 6 6
= 2713 1
+ 51 2151
s 1844
= 1 2716
= 2716 1
+ 2151 51
+ 2153 51
= 2720 1
+ 51 2237
+ 51 2238
= 2723 384
refl 2722
law 2725
subst 2724 2237 2151 2261 2726
+ 2153 1
+ 51 363
= 2728 2729
spec 2419 1829 2420
spec 2730 51 2731
subst 2721 2722 2715 2727 2732
s 2151
= 1 2720
+ 2151 0
s 2736
+ 2153 0
s 2738
= 2739 203
add0 2151
law 2741
refl 2737
law 2743
subst 2740 2736 2151 2742 2744
addS 2151 0
law 2746
subst 2721 2737 2734 2745 2747
refl 2719
law 2749
subst 2735 2719 2734 2748 2750
= 2716 203
refl 1831
law 2753
subst 2752 1830 2151 2279 2754
subst 2718 2734 2719 2751 2755
subst 2718 2719 2715 2733 2756
subst 2717 1831 2715 2757 2754
+ 384 384
+ 2110 2110
= 2760 1
+ 51 2240
+ 51 2435
= 2763 384
refl 2762
law 2765
subst 2764 2240 2151 2246 2766
spec 2419 1 2420
spec 2418 384 2768
subst 2761 2762 2715 2767 2769
+ 384 203
+ 2110 6
= 2772 2417
= 6 1
= 1 490
= 490 1
+ 1 0
s 2777
s 275
= 2779 203
add0 1
law 2781
refl 2778
law 2783
subst 2780 2777 1 2782 2784
addS 1 0
law 2786
subst 2776 2778 203 2785 2787
refl 491
law 2789
subst 2775 491 203 2788 2790
subst 2774 491 384 2251 2791
refl 2771
law 2793
subst 2773 203 384 2792 2794
+ 1 6
= 2713 2796
refl 1828
law 2798
subst 2797 203 384 2792 2799
subst 2714 2771 2759 2795 2800
subst 2714 2759 2715 2770 2801
subst 2714 2715 1831 2758 2802
gen 2803
mp 1833 2712 2804
intro 2805
imp 202 131
imp 508 2807
spec 1516 5 1975
spec 2808 1 2809
= 179 1400
imp 2811 89
all 2812
imp 2813 89
v n10
* 5 2815
s 2816
+ 2817 1
= 2818 989
imp 2819 89
all 2820
imp 2821 89
+ 994 2816
= 137 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
imp 986 2830
imp 2814 2831
all 2832
all 2833
+ 437 1
s 226
* 2836 5
s 2837
= 2835 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 229
= 17 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
imp 2851 89
imp 2834 2852
imp 2853 89
imp 2854 89
imp 967 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 1761 2831
all 2864
all 2865
= 313 1766
imp 2867 89
all 2868
imp 2869 89
+ 1771 122
= 17 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2870 2876
imp 2877 89
imp 2878 89
imp 2866 2879
imp 2880 89
imp 2881 89
imp 967 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 508
imp 2863 2891
imp 754 2892
+ 228 1
= 2894 229
imp 2895 89
all 2896
imp 2897 89
= 179 2815
imp 2899 89
all 2900
imp 2901 89
v n11
* 5 2903
s 2904
+ 2905 1
= 2906 989
imp 2907 89
all 2908
imp 2909 89
+ 994 2904
= 137 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2910 2916
imp 2917 89
imp 986 2918
imp 2902 2919
all 2920
all 2921
s 1367
* 2923 5
s 2924
= 436 2925
imp 2926 89
all 2927
imp 2928 89
* 1 2925
+ 2930 137
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2929 2936
imp 2937 89
imp 2938 89
imp 2922 2939
imp 2940 89
imp 2941 89
imp 967 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2814 2919
all 2951
all 2952
= 313 2838
imp 2954 89
all 2955
imp 2956 89
+ 2843 122
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2964 89
imp 2965 89
imp 2953 2966
imp 2967 89
imp 2968 89
imp 967 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 531
imp 2950 2978
imp 2898 2979
all 2980
+ 226 1
= 2982 122
imp 2983 89
all 2984
imp 2985 89
= 179 2903
imp 2987 89
all 2988
imp 2989 89
v n12
* 5 2991
s 2992
+ 2993 1
= 2994 989
imp 2995 89
all 2996
imp 2997 89
+ 994 2992
= 137 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2998 3004
imp 3005 89
imp 986 3006
imp 2990 3007
all 3008
all 3009
s 1400
* 3011 5
s 3012
= 436 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 137
= 17 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
imp 3026 89
imp 3010 3027
imp 3028 89
imp 3029 89
imp 967 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 1592 3007
all 3039
all 3040
imp 3041 1627
imp 3042 89
imp 3043 89
imp 967 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 531
imp 3038 3053
imp 2986 3054
all 3055
all 3056
v n13
* 5 3058
s 3059
+ 3060 1
= 3061 989
imp 3062 89
all 3063
imp 3064 89
+ 994 3059
= 137 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3065 3071
imp 3072 89
imp 986 3073
imp 1761 3074
all 3075
all 3076
imp 3077 1780
imp 3078 89
imp 3079 89
imp 967 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 1592 3074
all 3089
all 3090
imp 3091 1627
imp 3092 89
imp 3093 89
imp 967 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 531
imp 3088 3103
imp 142 3104
all 3105
all 3106
all 3107
spec 1812 137 1975
spec 3108 122 3109
spec 3057 17 3110
spec 2981 5 3111
spec 2893 1 3112
mp 142 3113 1975
mp 1791 3114 1975
mp 1805 3115 1975
mp 531 2810 3116
= 0 1
imp 3118 89
imp 388 3119
spec 199 0 1975
spec 3120 1 3121
imp 2890 388
imp 1360 2919
all 3124
all 3125
imp 3126 1454
imp 3127 89
imp 3128 89
imp 967 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 388
all 3138
spec 1817 137 1975
mp 749 3140 1975
spec 3139 17 3141
spec 3123 1 3142
mp 1805 3143 1975
mp 388 3122 3144
= 1 5
refl 1
law 3147
subst 3146 1 0 1975 3148
mp 3118 3145 3149
intro 3150
mp 202 3117 3151
intro 3152
intro 3153
intro 3154
intro 3155
gen 3156
gen 3157
gen 3158
gen 3159
gen 3160
mp 1827 2806 3161
intro 3162
imp 1588 388
all 3164
imp 1815 3165
all 3166
imp 1560 388
all 3168
ind 1815
imp 971 1450
all 3171
all 3172
imp 3173 1549
imp 3174 89
imp 3175 89
imp 967 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 1561
spec 1563 5 1975
spec 3185 1 3186
mp 1560 3187 1975
subst 3146 1 51 3188 3148
spec 102 51 1975
subst 388 51 1 3189 3190
intro 3191
gen 3192
mp 3169 3170 3193
= 179 2836
imp 3195 89
all 3196
imp 3197 89
imp 3198 1608
all 3199
all 3200
s 437
* 3202 5
s 3203
= 313 3204
imp 3205 89
all 3206
imp 3207 89
* 1 3204
+ 3209 122
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3208 3215
imp 3216 89
imp 3217 89
imp 3201 3218
imp 3219 89
imp 3220 89
imp 967 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 1764 2879
imp 3230 89
imp 3231 89
imp 967 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
* 1 137
= 5 3241
imp 3242 89
imp 3240 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3229 3248
imp 1470 1696
all 3250
all 3251
imp 3252 1577
imp 3253 89
imp 3254 89
imp 967 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 1592 2831
all 3264
all 3265
imp 3266 1627
imp 3267 89
imp 3268 89
imp 967 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
* 1 229
= 5 3278
imp 3279 89
imp 3277 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3263 3285
all 3286
spec 1649 17 1975
spec 3287 5 3288
spec 3249 1 3289
mp 1588 3290 1975
= 1 17
mp 1640 1975 1975
intro 3293
intro 3294
mp 1642 1975 3295
intro 3296
dne 3297
refl 5
law 3299
subst 3292 5 1639 3298 3300
spec 703 1 1975
spec 702 122 3302
imp 3240 388
spec 3304 1 1975
mp 1638 1975 1975
intro 3306
intro 3307
mp 1642 1975 3308
intro 3309
dne 3310
mp 1638 3305 3311
mp 388 3303 3312
mp 1095 3313 1975
subst 388 1639 5 3301 3314
mp 584 1975 3315
intro 3316
gen 3317
mp 1645 3291 3318
intro 3319
dne 3320
intro 3321
gen 3322
intro 3323
gen 3324
mp 3167 3194 3325
intro 3326
gen 3327
mp 1818 3163 3328
intro 3329
imp 3137 89
all 3331
imp 1360 3007
all 3333
all 3334
imp 3335 1454
imp 3336 89
imp 3337 89
imp 967 3338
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
spec 1512 229 1975
spec 3349 1 3350
= 783 5
imp 3352 89
all 3353
imp 3354 89
imp 2953 2852
imp 3356 89
imp 3357 89
imp 967 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
* 228 122
s 3367
+ 3368 1
= 3369 2838
imp 3370 89
all 3371
imp 3372 89
+ 2843 3367
= 17 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3373 3379
imp 3380 89
imp 3381 89
imp 2953 3382
imp 3383 89
imp 3384 89
imp 967 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 2902 3007
all 3394
all 3395
* 226 137
s 3397
+ 3398 1
= 3399 2925
imp 3400 89
all 3401
imp 3402 89
+ 2930 3397
= 17 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3403 3409
imp 3410 89
imp 3411 89
imp 3396 3412
imp 3413 89
imp 3414 89
imp 967 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
= 313 2925
imp 3424 89
all 3425
imp 3426 89
+ 2930 122
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 3435 89
imp 3396 3436
imp 3437 89
imp 3438 89
imp 967 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
= 471 1
imp 3447 3448
imp 3423 3449
imp 2990 3074
all 3451
all 3452
imp 3453 3027
imp 3454 89
imp 3455 89
imp 967 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
= 313 3013
imp 3465 89
all 3466
imp 3467 89
+ 3018 122
= 17 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3468 3474
imp 3475 89
imp 3476 89
imp 3453 3477
imp 3478 89
imp 3479 89
imp 967 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 114
imp 3464 3489
all 3490
v n14
* 5 3492
s 3493
+ 3494 1
= 3495 989
imp 3496 89
all 3497
imp 3498 89
+ 994 3493
= 137 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3499 3505
imp 3506 89
imp 986 3507
imp 1592 3508
all 3509
all 3510
imp 3511 1663
imp 3512 89
imp 3513 89
imp 967 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3511 1627
imp 3523 89
imp 3524 89
imp 967 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 114
imp 3522 3534
all 3535
all 3536
spec 1679 228 1975
spec 3537 137 3538
spec 3491 496 3539
spec 3450 17 3540
imp 911 3007
all 3542
all 3543
* 312 5
s 3545
= 3399 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 3397
= 17 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
imp 3559 89
imp 3544 3560
imp 3561 89
imp 3562 89
imp 967 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
+ 2903 226
= 179 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 3007
all 3577
all 3578
* 226 122
s 3580
+ 3581 1
+ 1400 229
s 3583
* 3584 5
s 3585
= 3582 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 3580
= 17 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
imp 3599 89
imp 3579 3600
imp 3601 89
imp 3602 89
imp 967 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3052 3611
imp 1360 3074
all 3613
all 3614
imp 3615 1454
imp 3616 89
imp 3617 89
imp 967 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
+ 2991 228
= 179 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 3074
all 3632
all 3633
* 1367 122
s 3635
+ 3636 1
+ 2815 137
s 3638
* 3639 5
s 3640
= 3637 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 3635
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
imp 3654 89
imp 3634 3655
imp 3656 89
imp 3657 89
imp 967 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3626 3666
all 3667
+ 1466 1
= 3669 2925
imp 3670 89
all 3671
imp 3672 89
+ 2930 228
= 17 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 3681 89
imp 2922 3682
imp 3683 89
imp 3684 89
imp 967 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3010 3477
imp 3694 89
imp 3695 89
imp 967 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 1360 3508
all 3705
all 3706
imp 3707 1454
imp 3708 89
imp 3709 89
imp 967 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
+ 3058 228
= 179 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 3508
all 3724
all 3725
+ 2903 137
s 3727
* 3728 5
s 3729
= 1721 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 1719
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3743 89
imp 3726 3744
imp 3745 89
imp 3746 89
imp 967 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3718 3755
all 3756
all 3757
imp 3704 3758
v n15
* 5 3760
s 3761
+ 3762 1
= 3763 989
imp 3764 89
all 3765
imp 3766 89
+ 994 3761
= 137 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3767 3773
imp 3774 89
imp 986 3775
imp 1360 3776
all 3777
all 3778
imp 3779 1454
imp 3780 89
imp 3781 89
imp 967 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 1715 3776
all 3791
all 3792
imp 3793 1739
imp 3794 89
imp 3795 89
imp 967 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3790 3804
all 3805
all 3806
imp 3626 3807
all 3808
spec 1756 228 1975
spec 3809 229 3810
spec 3759 122 3811
mp 3693 3812 1975
spec 3668 5 3813
spec 3612 1 3814
mp 3137 3815 1975
subst 3571 1188 137 1975 3816
mp 3393 3541 3817
mp 3366 3818 1975
= 496 496
= 815 471
imp 3821 89
spec 3822 1 1975
refl 496
law 3824
mp 3820 3823 3825
intro 3826
subst 3355 496 17 3819 3827
mp 840 1975 3828
intro 3829
gen 3830
mp 3332 3351 3831
intro 3832
dne 3833
mp 500 1975 3834
intro 3835
gen 3836
mp 141 1975 3837
intro 3838
dne 3839
intro 3840
intro 3841
intro 3842
gen 3843
gen 3844
gen 3845
gen 3846
gen 3847
mp 1813 3330 3848
intro 3849
+ 1367 1466
= 179 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 1696
all 3856
all 3857
+ 228 435
s 3859
* 3860 5
s 3861
= 1721 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 1719
= 17 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
imp 3875 89
imp 3858 3876
imp 3877 89
imp 3878 89
imp 967 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3263 3887
all 3888
imp 1752 3889
all 3890
imp 971 1608
all 3892
all 3893
imp 3894 1549
imp 3895 89
imp 3896 89
imp 967 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
+ 226 0
= 179 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 1608
all 3911
all 3912
+ 229 0
s 3914
* 3915 5
s 3916
= 714 3917
imp 3918 89
all 3919
imp 3920 89
* 1 3917
+ 3922 461
= 17 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3921 3928
imp 3929 89
imp 3930 89
imp 3913 3931
imp 3932 89
imp 3933 89
imp 967 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3905 3942
all 3943
ind 1752
+ 1367 0
= 179 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 1696
all 3951
all 3952
+ 228 0
s 3954
* 3955 5
s 3956
= 313 3957
imp 3958 89
all 3959
imp 3960 89
* 1 3957
+ 3962 122
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3961 3968
imp 3969 89
imp 3970 89
imp 3953 3971
imp 3972 89
imp 3973 89
imp 967 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
= 1 69
= 70 17
imp 971 1696
all 3985
all 3986
imp 3987 1549
imp 3988 89
imp 3989 89
imp 967 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 1561
spec 1563 122 1975
spec 3999 1 4000
mp 3905 4001 1975
subst 3146 1 51 4002 3148
subst 3984 51 1 4003 2223
refl 59
law 4005
subst 3983 59 5 4004 4006
imp 911 1696
all 4008
all 4009
= 2835 3546
imp 4011 89
all 4012
imp 4013 89
+ 3551 229
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
imp 4022 89
imp 4010 4023
imp 4024 89
imp 4025 89
imp 967 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
+ 17 0
+ 122 0
= 1 4036
add0 17
law 4038
refl 4035
law 4040
subst 4037 4035 17 4039 4041
subst 4034 17 4035 4042 1975
subst 3982 5 59 4007 4043
intro 4044
gen 4045
mp 3944 3945 4046
imp 3198 2831
all 4048
all 4049
imp 4050 3218
imp 4051 89
imp 4052 89
imp 967 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 1761 2919
all 4062
all 4063
imp 4064 2879
imp 4065 89
imp 4066 89
imp 967 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
* 1 228
= 5 4076
imp 4077 89
imp 4075 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4061 4083
imp 1470 2919
all 4085
all 4086
imp 4087 1577
imp 4088 89
imp 4089 89
imp 967 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
* 1 226
= 5 4099
imp 4100 89
imp 3052 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4098 4106
all 4107
spec 1649 137 1975
spec 4108 5 4109
spec 4084 1 4110
mp 3263 4111 1975
+ 1400 2836
= 179 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 2831
all 4118
all 4119
* 228 137
s 4121
+ 4122 1
+ 226 437
s 4124
* 4125 5
s 4126
= 4123 4127
imp 4128 89
all 4129
imp 4130 89
* 1 4127
+ 4132 4121
= 17 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4131 4138
imp 4139 89
imp 4140 89
imp 4120 4141
imp 4142 89
imp 4143 89
imp 967 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
+ 2815 2923
= 179 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 2919
all 4158
all 4159
s 3851
* 4161 5
s 4162
= 313 4163
imp 4164 89
all 4165
imp 4166 89
* 1 4163
+ 4168 122
= 17 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4167 4174
imp 4175 89
imp 4176 89
imp 4160 4177
imp 4178 89
imp 4179 89
imp 967 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
* 496 229
* 471 228
= 4190 1
* 122 3278
* 137 1518
= 4193 815
subst 3292 5 3278 1975 3300
refl 4192
law 4196
subst 4194 3278 5 4195 4197
* 1 1474
= 1 4193
= 4193 1
* 1639 229
* 5 137
* 4203 1
* 5 815
= 4204 4205
spec 86 1 1975
spec 85 122 4207
spec 4206 229 4208
= 4190 4076
= 815 3241
spec 66 122 1975
spec 4211 1 4212
refl 4189
law 4214
subst 4210 496 1639 4213 4215
= 1 4190
* 471 1
* 137 59
= 4218 4219
* 781 1
* 229 59
= 4221 4222
all 4223
spec 86 122 1975
spec 4224 1 4225
spec 4220 229 4226
subst 4217 4189 4192 4227 4215
subst 4201 4189 4202 4216 4228
subst 4201 4202 4199 4209 4229
subst 4200 4192 4199 4230 4197
subst 4191 4202 4199 4209 4216
subst 4191 4199 4192 4231 4232
subst 4191 4192 158 4198 4233
imp 911 2919
all 4235
all 4236
* 3397 1400
s 4238
+ 4239 1
= 4240 3546
imp 4241 89
all 4242
imp 4243 89
+ 3551 4238
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4244 4250
imp 4251 89
imp 4252 89
imp 4237 4253
imp 4254 89
imp 4255 89
imp 967 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
+ 137 178
+ 229 122
s 4266
= 4267 1
+ 17 137
+ 51 4269
+ 229 312
= 1 4271
= 4271 1
+ 51 17
+ 137 4274
+ 51 122
+ 229 4276
= 4277 1
+ 51 143
+ 51 4266
= 4280 384
+ 1 229
= 750 4282
spec 15 137 1975
spec 4283 17 4284
refl 4279
law 4286
subst 4281 143 4269 4285 4287
+ 229 384
+ 51 750
= 4289 4290
+ 228 8
+ 5 2894
= 4292 4293
all 4294
spec 34 137 1975
spec 4295 51 4296
spec 4291 17 4297
subst 4278 4279 4270 4288 4298
= 4271 750
= 312 1
+ 1 122
= 123 4302
spec 15 17 1975
spec 4303 51 4304
+ 122 51
= 1 4306
= 4306 1
s 4035
s 4036
= 4310 203
refl 4309
law 4312
subst 4311 4035 17 4039 4313
addS 17 0
law 4315
subst 4308 4309 178 4314 4316
refl 2437
law 4318
subst 4307 2437 178 4317 4319
subst 4301 2437 4274 4305 4320
refl 4265
law 4322
subst 4300 178 4274 4321 4323
subst 4273 4275 4270 4299 4324
subst 4272 4265 4270 4325 4323
+ 4269 51
+ 122 229
+ 4328 51
= 4329 1
+ 51 137
+ 17 4331
+ 122 384
+ 51 123
= 4333 4334
+ 137 8
+ 5 138
= 4336 4337
all 4338
spec 34 17 1975
spec 4339 51 4340
spec 4335 137 4341
+ 137 51
+ 17 4343
+ 229 51
+ 122 4345
= 4346 123
spec 4283 51 4284
refl 4344
law 4349
subst 4347 4343 4331 4348 4350
+ 4328 1
+ 122 750
= 4352 4353
+ 137 5
+ 4355 1
= 4356 4336
all 4357
spec 23 17 1975
spec 4358 137 4359
spec 4354 51 4360
subst 4330 4344 4332 4351 4361
subst 4330 4332 4270 4342 4362
s 4269
= 1 4329
+ 4269 0
s 4366
+ 4328 0
s 4368
= 4369 203
add0 4269
law 4371
refl 4367
law 4373
subst 4370 4366 4269 4372 4374
addS 4269 0
law 4376
subst 4330 4367 4364 4375 4377
refl 4327
law 4379
subst 4365 4327 4364 4378 4380
= 4267 203
refl 618
law 4383
subst 4382 143 4269 4285 4384
subst 4268 4364 4327 4381 4385
subst 4268 4327 4270 4363 4386
subst 4268 4270 4265 4326 4387
+ 1400 226
= 179 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 2831
all 4394
all 4395
+ 226 229
s 4397
* 4398 5
s 4399
= 3369 4400
imp 4401 89
all 4402
imp 4403 89
* 1 4400
+ 4405 3367
= 17 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4404 4411
imp 4412 89
imp 4413 89
imp 4396 4414
imp 4415 89
imp 4416 89
imp 967 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
+ 2815 1367
= 179 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 2919
all 4431
all 4432
s 1711
* 4434 5
s 4435
= 313 4436
imp 4437 89
all 4438
imp 4439 89
* 1 4436
+ 4441 122
= 17 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4440 4447
imp 4448 89
imp 4449 89
imp 4433 4450
imp 4451 89
imp 4452 89
imp 967 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
s 4426
= 179 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 2919
all 4467
all 4468
* 122 1400
s 4470
+ 4471 1
s 4434
* 4473 5
s 4474
= 4472 4475
imp 4476 89
all 4477
imp 4478 89
* 1 4475
+ 4480 4470
= 17 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4479 4486
imp 4487 89
imp 4488 89
imp 4469 4489
imp 4490 89
imp 4491 89
imp 967 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4461 4500
imp 1470 3007
all 4502
all 4503
* 122 2815
s 4505
+ 4506 1
= 4507 1479
imp 4508 89
all 4509
imp 4510 89
+ 1484 4505
= 17 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
imp 4519 89
imp 4504 4520
imp 4521 89
imp 4522 89
imp 967 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 3346 4531
all 4532
spec 1507 229 1975
spec 4533 143 4534
spec 4501 496 4535
= 3582 4436
imp 4537 89
all 4538
imp 4539 89
+ 4441 3580
= 17 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4540 4546
imp 4547 89
imp 4548 89
imp 4433 4549
imp 4550 89
imp 4551 89
imp 967 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4075 4560
spec 4561 1 1975
mp 3277 4562 1975
mp 4425 4536 4563
subst 4264 618 4265 4388 4564
subst 4188 4189 158 4234 4565
intro 4566
mp 3279 1975 1975
intro 4568
intro 4569
mp 3281 1975 4570
intro 4571
dne 4572
mp 3279 4567 4573
intro 4574
mp 3277 1975 1975
intro 4576
intro 4577
mp 3281 1975 4578
intro 4579
dne 4580
mp 3277 4575 4581
intro 4582
mp 3282 4583 1975
mp 4152 1975 4584
intro 4585
gen 4586
mp 3284 4112 4587
intro 4588
dne 4589
intro 4590
gen 4591
intro 4592
gen 4593
mp 3891 4047 4594
intro 4595
gen 4596
gen 4597
gen 4598
mp 1757 3850 4599
intro 4600
= 436 3204
imp 4602 89
all 4603
imp 4604 89
+ 3209 137
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 89
imp 3201 4614
imp 4615 89
imp 4616 89
imp 967 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 3229 114
imp 4625 4626
all 4627
all 4628
imp 1678 4629
all 4630
= 436 954
imp 4632 89
all 4633
imp 4634 89
+ 959 137
= 17 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4635 4641
imp 4642 89
imp 4643 89
imp 3173 4644
imp 4645 89
imp 4646 89
imp 967 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 3184 114
imp 4655 4656
all 4657
all 4658
ind 1678
imp 3905 1561
spec 1563 17 1975
spec 4661 1 4662
mp 3184 4663 1975
subst 3146 1 51 4664 3148
spec 4661 5 4662
mp 4655 4666 1975
subst 478 51 1 4665 4667
intro 4668
intro 4669
gen 4670
gen 4671
mp 4659 4660 4672
= 17 3241
imp 4674 89
imp 3240 4675
imp 4676 89
imp 4677 89
all 4678
= 179 2923
imp 4680 89
all 4681
imp 4682 89
imp 4683 1696
all 4684
all 4685
s 1466
* 4687 5
s 4688
= 313 4689
imp 4690 89
all 4691
imp 4692 89
* 1 4689
+ 4694 122
= 17 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4693 4700
imp 4701 89
imp 4702 89
imp 4686 4703
imp 4704 89
imp 4705 89
imp 967 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 2834 2966
imp 4715 89
imp 4716 89
imp 967 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 3280
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4714 4730
imp 1470 2831
all 4732
all 4733
imp 4734 1577
imp 4735 89
imp 4736 89
imp 967 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 1592 2919
all 4746
all 4747
imp 4748 1627
imp 4749 89
imp 4750 89
imp 967 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 4078
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4745 4764
all 4765
spec 1649 122 1975
spec 4766 17 4767
spec 4731 5 4768
mp 4625 4769 1975
= 17 3278
imp 4771 89
imp 4725 4772
imp 4773 89
imp 4774 89
all 4775
= 436 4689
imp 4777 89
all 4778
imp 4779 89
+ 4694 137
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
imp 4686 4789
imp 4790 89
imp 4791 89
imp 967 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
= 179 3011
imp 4801 89
all 4802
imp 4803 89
imp 4804 2831
all 4805
all 4806
s 2836
* 4808 5
s 4809
= 313 4810
imp 4811 89
all 4812
imp 4813 89
* 1 4810
+ 4815 122
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4814 4821
imp 4822 89
imp 4823 89
imp 4807 4824
imp 4825 89
imp 4826 89
imp 967 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 2922 3436
imp 4836 89
imp 4837 89
imp 967 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 4078
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4835 4851
spec 4108 122 4109
spec 4852 5 4853
mp 4800 4854 1975
= 137 1
* 17 228
= 4857 1
= 1 122
mp 4771 1975 1975
intro 4860
intro 4861
mp 4773 1975 4862
intro 4863
dne 4864
refl 17
law 4866
subst 4859 17 3278 4865 4867
= 4857 4076
= 436 2838
imp 4870 89
all 4871
imp 4872 89
+ 2843 137
= 17 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4873 4879
imp 4880 89
imp 4881 89
imp 2834 4882
imp 4883 89
imp 4884 89
imp 967 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
= 2835 2925
imp 4894 89
all 4895
imp 4896 89
+ 2930 229
= 17 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 89
imp 2922 4906
imp 4907 89
imp 4908 89
imp 967 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4846 478
imp 4917 4918
imp 3704 114
imp 3038 4920
all 4921
spec 4922 5 1975
spec 4919 1 4923
= 122 764
imp 4925 89
imp 4893 4926
mp 4893 1975 1975
intro 4928
intro 4929
mp 4927 1975 4930
intro 4931
dne 4932
mp 4893 4924 4933
mp 4725 1975 1975
intro 4935
intro 4936
mp 4773 1975 4937
intro 4938
dne 4939
mp 4725 4934 4940
refl 764
law 4942
subst 4869 5 1 4941 4943
subst 4858 3278 17 4868 4944
mp 4925 1975 1975
intro 4946
intro 4947
mp 4927 1975 4948
intro 4949
dne 4950
subst 4856 764 17 4945 4951
mp 630 1975 4952
intro 4953
gen 4954
mp 4776 4855 4955
intro 4956
dne 4957
mp 37 1975 4958
intro 4959
gen 4960
mp 4679 4770 4961
intro 4962
dne 4963
intro 4964
intro 4965
gen 4966
gen 4967
intro 4968
gen 4969
mp 4631 4673 4970
gen 4971
mp 1680 4601 4972
intro 4973
imp 4679 89
= 122 3278
imp 4976 89
imp 4725 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
* 437 17
s 4983
= 7 4984
imp 4985 89
all 4986
imp 4987 89
* 1 4984
+ 4989 5
= 122 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4988 4995
imp 4996 89
imp 4997 89
all 4998
= 229 979
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 977 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
all 5009
spec 1074 5 1975
spec 5010 1 5011
spec 1072 122 5012
= 137 4076
imp 5014 89
imp 4846 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
spec 5018 1 1975
= 137 960
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 958 5026
imp 5027 89
= 228 979
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 977 5033
imp 5034 89
= 228 1688
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 1687 5040
imp 5041 89
imp 5035 5042
imp 1761 5043
all 5044
all 5045
= 179 1766
imp 5047 89
all 5048
imp 5049 89
+ 1771 17
= 137 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5050 5056
imp 5057 89
imp 5058 89
imp 5046 5059
imp 5060 89
imp 5061 89
imp 5028 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
spec 4723 17 1975
* 51 17
s 5069
= 637 5070
imp 5071 89
all 5072
imp 5073 89
* 1 5070
+ 5075 51
= 122 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
* 987 137
s 5084
= 1595 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 1593
= 229 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
imp 1424 5098
imp 1592 5099
all 5100
all 5101
imp 5102 4998
imp 5103 89
imp 5104 89
imp 5083 5105
imp 5106 89
spec 5065 5 1975
mp 5083 1975 1975
= 313 2923
imp 5110 89
all 5111
imp 5112 89
= 7 1107
imp 5114 89
all 5115
imp 5116 89
* 1 1107
+ 5118 5
= 228 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
s 312
* 5127 229
s 5128
= 1683 5129
imp 5130 89
all 5131
imp 5132 89
* 1 5129
+ 5134 1681
= 228 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5133 5140
imp 5141 89
imp 5126 5142
imp 5113 5143
* 987 228
s 5145
= 2818 5146
imp 5147 89
all 5148
imp 5149 89
* 1 5146
+ 5151 2816
= 226 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5150 5157
imp 5158 89
imp 1231 5159
imp 4804 5160
all 5161
spec 5162 5 1975
spec 5144 1 5163
= 2982 2836
imp 5165 89
all 5166
imp 5167 89
= 313 1367
imp 5169 89
all 5170
imp 5171 89
+ 1367 1
= 5173 5
imp 5174 89
all 5175
imp 5176 89
imp 5177 712
imp 5172 5178
= 436 5
imp 5180 89
all 5181
imp 5182 89
imp 118 5183
imp 708 5184
all 5185
spec 135 6 1975
spec 5186 228 5187
spec 5179 1466 5188
mp 1592 5189 1975
spec 112 228 1975
mp 5168 5190 5191
mp 3198 5164 5192
mp 1424 5193 1975
intro 5194
intro 5195
gen 5196
gen 5197
mp 5102 1975 5198
mp 4997 5199 1975
intro 5200
mp 5104 5109 5201
intro 5202
mp 5107 5108 5203
intro 5204
mp 5067 5068 5205
intro 5206
mp 4725 1975 5207
* 3202 17
s 5209
= 1520 5210
imp 5211 89
all 5212
imp 5213 89
* 1 5210
+ 5215 1518
= 122 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5214 5221
imp 5222 89
= 436 5210
imp 5224 89
all 5225
imp 5226 89
+ 5215 137
= 122 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5227 5233
imp 5234 89
* 4687 122
s 5236
= 2835 5237
imp 5238 89
all 5239
imp 5240 89
* 1 5237
+ 5242 229
= 137 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5241 5248
imp 5249 89
= 7 5237
imp 5251 89
all 5252
imp 5253 89
+ 5242 5
= 137 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5254 5260
imp 5261 89
imp 5262 4856
imp 5250 5263
* 4808 137
s 5265
= 179 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 17
= 229 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
= 7 5266
imp 5280 89
all 5281
imp 5282 89
+ 5271 5
= 229 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 5291 114
imp 5279 5292
all 5293
= 179 1107
imp 5295 89
all 5296
imp 5297 89
+ 5118 17
= 228 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
imp 5126 114
imp 5306 5307
all 5308
all 5309
= 226 1175
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 1173 5315
imp 5316 89
= 226 1295
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 1294 5322
imp 5323 89
imp 5324 114
imp 5317 5325
all 5326
all 5327
all 5328
spec 1308 17 1975
spec 5329 5 5330
spec 5310 435 5331
spec 5294 122 5332
spec 5264 3278 5333
mp 5235 5334 1975
= 2835 437
imp 5336 89
all 5337
imp 5338 89
= 3669 1466
imp 5340 89
all 5341
imp 5342 89
* 1466 122
s 5344
= 7 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 5
= 137 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
= 1437 5237
imp 5359 89
all 5360
imp 5361 89
+ 5242 1435
= 137 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5358 5370
imp 5343 5371
imp 3198 5099
all 5373
spec 5374 137 1975
spec 5372 1 5375
spec 102 435 1975
mp 5339 5376 5377
mp 4997 5378 1975
mp 5223 5335 5379
mp 4976 5208 5380
intro 5381
mp 4979 5021 5382
intro 5383
mp 5020 1975 5384
intro 5385
gen 5386
mp 4999 5013 5387
intro 5388
dne 5389
intro 5390
mp 1576 1975 1975
intro 5392
intro 5393
mp 1578 1975 5394
intro 5395
dne 5396
mp 1576 5391 5397
intro 5398
mp 1473 1975 1975
intro 5400
intro 5401
mp 1578 1975 5402
intro 5403
dne 5404
mp 1473 5399 5405
intro 5406
mp 1579 1975 1975
intro 5408
intro 5409
mp 1581 1975 5410
intro 5411
dne 5412
mp 1579 5407 5413
intro 5414
mp 967 1975 1975
intro 5416
intro 5417
mp 1581 1975 5418
intro 5419
dne 5420
mp 967 5415 5421
intro 5422
mp 1582 5423 1975
mp 4982 1975 5424
intro 5425
gen 5426
mp 1584 1975 5427
intro 5428
dne 5429
mp 4975 1975 5430
intro 5431
gen 5432
mp 1587 1975 5433
intro 5434
dne 5435
intro 5436
gen 5437
gen 5438
gen 5439
mp 1650 4974 5440
intro 5441
= 5 51
= 17 51
= 436 5070
imp 5445 89
all 5446
imp 5447 89
+ 5075 137
= 122 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5448 5454
imp 5455 89
= 7 5070
imp 5457 89
all 5458
imp 5459 89
+ 5075 5
= 122 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
= 122 1
imp 5468 5469
imp 5456 5470
* 51 122
s 5472
= 179 5473
imp 5474 89
all 5475
imp 5476 89
* 1 5473
+ 5478 17
= 137 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5477 5484
imp 5485 89
= 7 5473
imp 5487 89
all 5488
imp 5489 89
+ 5478 5
= 137 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5490 5496
imp 5497 89
imp 5498 114
imp 5486 5499
all 5500
= 228 1175
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 1173 5506
imp 5507 89
= 228 1295
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 1294 5513
imp 5514 89
imp 5515 114
imp 5508 5516
all 5517
all 5518
all 5519
spec 1308 5 1975
spec 5520 1 5521
spec 1306 0 5522
spec 5501 17 5523
spec 5471 51 5524
mp 1548 5525 1975
mp 967 5526 1975
intro 5527
mp 1548 1975 1975
intro 5529
intro 5530
mp 1550 1975 5531
intro 5532
dne 5533
mp 1548 5528 5534
intro 5535
mp 1536 1975 1975
intro 5537
intro 5538
mp 1550 1975 5539
intro 5540
dne 5541
mp 1536 5536 5542
intro 5543
mp 1551 1975 1975
intro 5545
intro 5546
mp 1553 1975 5547
intro 5548
dne 5549
mp 1551 5544 5550
intro 5551
mp 1553 1975 5418
intro 5553
dne 5554
mp 967 5552 5555
intro 5556
mp 1554 5557 1975
mp 5444 1975 5558
intro 5559
gen 5560
mp 1556 1975 5561
intro 5562
dne 5563
mp 5443 1975 5564
intro 5565
gen 5566
mp 1559 1975 5567
intro 5568
dne 5569
intro 5570
gen 5571
gen 5572
mp 1564 5442 5573
intro 5574
+ 158 1
= 5576 17
imp 5577 89
all 5578
imp 5579 89
= 123 158
imp 5581 89
all 5582
imp 5583 89
= 138 156
imp 5585 89
all 5586
imp 5587 89
= 157 5
imp 5589 89
all 5590
imp 5591 89
imp 5592 1313
imp 5588 5593
= 750 17
imp 5595 89
all 5596
imp 5597 89
= 750 5
imp 5599 89
all 5600
imp 5601 89
imp 118 5602
imp 5598 5603
all 5604
spec 135 17 1975
spec 5605 70 5606
spec 5594 5 5607
= 138 471
imp 5609 89
all 5610
imp 5611 89
imp 388 5612
spec 1036 17 1975
spec 5613 1 5614
imp 3119 388
imp 107 5616
spec 220 0 1975
spec 5617 1 5618
spec 107 1 1975
mp 107 5619 5620
refl 0
law 5622
subst 201 0 1 1975 5623
mp 201 1975 5624
intro 5625
mp 3119 5621 5626
mp 388 5615 5627
mp 5584 5608 5628
= 158 1
imp 5630 5592
spec 120 70 1975
spec 5631 5 5632
mp 528 5633 1975
mp 5580 5629 5634
intro 5635
* 17 0
mul0 17
law 5638
= 158 496
refl 70
law 5641
subst 5640 1 0 1975 5642
subst 5630 5637 0 5639 5643
= 1 158
subst 5645 70 5 1975 5642
subst 478 70 0 5644 5646
mp 731 1975 5647
intro 5648
mp 202 5636 5649
mp 127 1975 5650
intro 5651
gen 5652
mp 530 1975 5653
intro 5654
dne 5655
intro 5656
intro 5657
gen 5658
gen 5659
mp 1517 5575 5660
intro 5661
imp 1588 89
all 5663
imp 5664 89
imp 1511 5665
all 5666
imp 1560 89
all 5668
imp 5669 89
ind 1511
spec 5668 51 1975
spec 1018 1 1975
mp 1018 5672 5673
intro 5674
mp 5670 5671 5675
imp 3229 89
all 5677
imp 5678 89
spec 5677 2198 1975
* 122 228
s 5681
+ 5682 1
= 5683 3204
imp 5684 89
all 5685
imp 5686 89
+ 3209 5681
= 17 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5687 5693
imp 5694 89
imp 5695 89
imp 3201 5696
imp 5697 89
imp 5698 89
imp 967 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 1638 5707
* 122 226
s 5709
+ 5710 1
= 5711 1479
imp 5712 89
all 5713
imp 5714 89
+ 1484 5709
= 17 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5715 5721
imp 5722 89
imp 5723 89
imp 3252 5724
imp 5725 89
imp 5726 89
imp 967 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 1710 5735
all 5736
spec 1507 17 1975
spec 5737 5 5738
spec 5708 1 5739
mp 1465 5740 1975
mp 1504 5680 5741
intro 5742
mp 5679 1975 5743
intro 5744
gen 5745
mp 1510 1975 5746
intro 5747
dne 5748
intro 5749
gen 5750
mp 5667 5676 5751
gen 5752
mp 1513 5662 5753
intro 5754
* 137 228
s 5756
+ 5757 1
= 5758 3204
imp 5759 89
all 5760
imp 5761 89
+ 3209 5756
= 17 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5762 5768
imp 5769 89
imp 5770 89
imp 3201 5771
imp 5772 89
imp 5773 89
imp 967 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
* 229 226
s 5783
+ 5784 1
= 5785 4689
imp 5786 89
all 5787
imp 5788 89
+ 4694 5783
= 17 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5789 5795
imp 5796 89
imp 5797 89
imp 4686 5798
imp 5799 89
imp 5800 89
imp 967 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
= 7 1104
imp 5810 89
all 5811
imp 5812 89
* 1 1104
+ 5814 5
= 228 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
imp 5822 986
imp 4683 5823
all 5824
all 5825
imp 5826 89
imp 5797 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 1231 986
imp 4804 5835
all 5836
all 5837
imp 5838 89
imp 4823 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
* 17 137
= 1400 1369
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 1366 5853
imp 5854 89
imp 5855 986
imp 1360 5856
all 5857
all 5858
imp 5859 89
imp 1356 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
all 5868
all 5869
spec 1392 5 1975
spec 5870 1 5871
spec 1390 312 5872
spec 5847 5848 5873
* 228 1367
s 5875
+ 5876 1
= 5877 4810
imp 5878 89
all 5879
imp 5880 89
+ 4815 5875
= 17 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5881 5887
imp 5888 89
imp 5889 89
imp 4807 5890
imp 5891 89
imp 5892 89
imp 967 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
s 2815
= 179 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 2919
all 5907
all 5908
* 226 1400
s 5910
+ 5911 1
s 2923
* 5913 5
s 5914
= 5912 5915
imp 5916 89
all 5917
imp 5918 89
* 1 5915
+ 5920 5910
= 17 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5919 5926
imp 5927 89
imp 5928 89
imp 5909 5929
imp 5930 89
imp 5931 89
imp 967 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
= 122 960
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 958 5945
imp 5946 89
= 229 2823
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 2822 5952
imp 5953 89
imp 5006 5954
imp 4804 5955
all 5956
all 5957
= 122 5882
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5881 5963
imp 5964 89
imp 5965 89
imp 5958 5966
imp 5967 89
imp 5968 89
imp 5947 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
spec 5938 5 1975
spec 5972 1 1975
= 637 5473
imp 5977 89
all 5978
imp 5979 89
+ 5478 51
= 137 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
= 384 1466
imp 5989 89
all 5990
imp 5991 89
= 384 2836
imp 5993 89
all 5994
imp 5995 89
* 51 137
s 5997
= 7 5998
imp 5999 89
all 6000
imp 6001 89
* 1 5998
+ 6003 5
= 229 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6002 6009
imp 6010 89
imp 6011 5468
imp 5996 6012
spec 5825 0 1975
spec 6013 51 6014
spec 394 229 1975
mp 5992 6015 6016
mp 5988 6017 1975
mp 967 1975 6018
= 5 226
imp 6020 89
* 987 229
s 6022
= 1683 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 1681
= 228 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
+ 987 1
= 6037 2923
imp 6038 89
all 6039
imp 6040 89
+ 5127 1
= 6042 3011
imp 6043 89
all 6044
imp 6045 89
* 5127 228
s 6047
= 7 6048
imp 6049 89
all 6050
imp 6051 89
* 1 6048
+ 6053 5
= 226 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
* 5127 137
s 6062
= 7 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 5
= 229 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
imp 6061 6076
imp 6046 6077
* 1 1367
imp 1376 5822
imp 5906 6080
all 6081
spec 6082 6 1975
spec 6078 6079 6083
= 6042 6
imp 6085 89
all 6086
imp 6087 89
imp 712 6088
spec 185 6 1975
spec 6089 226 6090
mp 1761 6091 1975
mp 6041 6084 6092
= 313 1400
imp 6094 89
all 6095
imp 6096 89
* 312 228
s 6098
= 7 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 5
= 226 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
= 2818 6048
imp 6113 89
all 6114
imp 6115 89
+ 6053 2816
= 226 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6116 6122
imp 6123 89
imp 6112 6124
imp 6097 6125
* 987 226
s 6127
= 2906 6128
imp 6129 89
all 6130
imp 6131 89
* 1 6128
+ 6133 2904
= 1367 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 6132 6139
imp 6140 89
imp 1376 6141
imp 2902 6142
all 6143
spec 6144 5 1975
spec 6126 1 6145
mp 1761 6146 1975
all 6082
s 2903
= 179 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 1410
all 6154
all 6155
= 313 3011
imp 6157 89
all 6158
imp 6159 89
imp 1302 6112
imp 6160 6161
imp 6156 6162
s 2991
= 179 6164
imp 6165 89
all 6166
imp 6167 89
* 178 1400
s 6169
= 7 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 5
= 2815 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
imp 6183 1376
imp 6168 6184
all 6185
all 6186
imp 5822 1376
imp 5906 6188
imp 6187 6189
all 6190
* 178 2815
s 6192
= 7 6193
imp 6194 89
all 6195
imp 6196 89
* 1 6193
+ 6198 5
= 2903 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6197 6204
imp 6205 89
imp 6206 1409
imp 911 6207
all 6208
all 6209
imp 1231 1409
imp 1417 6211
imp 6210 6212
all 6213
all 6214
* 178 2903
s 6216
= 7 6217
imp 6218 89
all 6219
imp 6220 89
* 1 6217
+ 6222 5
= 2991 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6221 6228
imp 6229 89
= 2815 1224
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 1222 6235
imp 6236 89
imp 6230 6237
imp 911 6238
all 6239
all 6240
= 1367 1321
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 1319 6246
imp 6247 89
imp 6248 6183
imp 1417 6249
imp 6241 6250
all 6251
all 6252
all 6253
* 178 2991
s 6255
= 7 6256
imp 6257 89
all 6258
imp 6259 89
* 1 6256
+ 6261 5
= 3058 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6260 6267
imp 6268 89
imp 6269 1231
imp 911 6270
all 6271
all 6272
imp 1424 6206
imp 1417 6274
imp 6273 6275
all 6276
all 6277
all 6278
all 6279
= 3492 1402
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 1399 6285
imp 6286 89
imp 6287 1231
imp 911 6288
all 6289
all 6290
= 2991 1224
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 1222 6296
imp 6297 89
imp 1424 6298
imp 1417 6299
imp 6291 6300
all 6301
all 6302
all 6303
all 6304
all 6305
spec 1433 229 1975
spec 6306 137 6307
spec 6280 122 6308
spec 6254 17 6309
spec 6215 2836 6310
spec 6191 5 6311
spec 6163 1 6312
mp 6148 6313 1975
mp 4683 6314 1975
mp 986 6315 1975
mp 5822 6147 6316
mp 6036 6093 6317
intro 6318
= 25 1367
imp 6320 89
all 6321
imp 6322 89
imp 479 712
imp 131 6324
spec 220 5 1975
spec 6325 226 6326
= 313 6
imp 6328 89
all 6329
imp 6330 89
imp 6331 131
spec 1029 5 1975
spec 6332 226 6333
mp 4683 6334 1975
mp 6323 6327 6335
mp 6021 6336 1975
mp 1761 6319 6337
mp 1695 1975 6338
intro 6339
* 17 2815
s 6341
+ 6342 1
s 6
* 6344 137
s 6345
= 6343 6346
imp 6347 89
all 6348
imp 6349 89
* 1 6346
+ 6351 6341
= 229 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6350 6357
imp 6358 89
subst 3292 5 226 1975 3300
s 3011
* 6361 137
s 6362
= 2818 6363
imp 6364 89
all 6365
imp 6366 89
* 1 6363
+ 6368 2816
= 229 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6367 6374
imp 6375 89
* 2923 122
s 6377
= 7 6378
imp 6379 89
all 6380
imp 6381 89
* 1 6378
+ 6383 5
= 137 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6382 6389
imp 6390 89
+ 2836 1
= 6392 6378
imp 6393 89
all 6394
imp 6395 89
+ 6383 226
= 137 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6396 6402
imp 6403 89
+ 2923 1
* 3011 137
s 6406
= 6405 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 1367
= 229 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
= 7 6407
imp 6421 89
all 6422
imp 6423 89
+ 6412 5
= 229 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6424 6430
imp 6431 89
= 226 1
imp 6432 6433
imp 6420 6434
* 5902 229
s 6436
= 179 6437
imp 6438 89
all 6439
imp 6440 89
* 1 6437
+ 6442 17
= 228 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6441 6448
imp 6449 89
= 7 6437
imp 6451 89
all 6452
imp 6453 89
+ 6442 5
= 228 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6454 6460
imp 6461 89
imp 6462 114
imp 6450 6463
all 6464
= 179 6099
imp 6466 89
all 6467
imp 6468 89
+ 6104 17
= 226 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6469 6475
imp 6476 89
imp 6112 114
imp 6477 6478
all 6479
all 6480
= 1367 1175
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 1173 6486
imp 6487 89
= 1367 1295
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 1294 6493
imp 6494 89
imp 6495 114
imp 6488 6496
all 6497
all 6498
all 6499
spec 1308 122 1975
spec 6500 17 6501
spec 6481 226 6502
spec 6465 228 6503
spec 6435 1 6504
* 2923 229
s 6506
= 6392 6507
imp 6508 89
all 6509
imp 6510 89
* 1 6507
+ 6512 226
= 228 6513
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 6511 6518
imp 6519 89
= 6405 2923
imp 6521 89
all 6522
imp 6523 89
+ 3011 1
= 6525 3011
imp 6526 89
all 6527
imp 6528 89
* 3011 228
s 6530
= 7 6531
imp 6532 89
all 6533
imp 6534 89
* 1 6531
+ 6536 5
= 226 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6535 6542
imp 6543 89
imp 6544 6432
imp 6529 6545
spec 6082 226 1975
spec 6546 228 6547
spec 102 2836 1975
mp 6524 6548 6549
mp 6520 6550 1975
mp 6404 6505 6551
= 179 1139
imp 6553 89
all 6554
imp 6555 89
* 1 1139
+ 6557 17
= 229 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6556 6563
imp 6564 89
subst 6565 5 226 1975 1975
mp 6391 6552 6566
subst 6376 228 1 6567 1975
subst 6359 226 5 6360 6568
mp 1695 1975 6569
intro 6570
mp 6021 6340 6571
intro 6572
dne 6573
intro 6574
intro 6575
gen 6576
gen 6577
mp 4686 1975 6578
mp 5797 6579 1975
intro 6580
mp 5800 6019 6581
intro 6582
mp 5803 5976 6583
intro 6584
mp 5974 5975 6585
intro 6586
intro 6587
mp 5826 1975 1975
intro 6589
intro 6590
mp 5828 1975 6591
intro 6592
dne 6593
mp 5826 6588 6594
intro 6595
mp 5797 1975 1975
intro 6597
intro 6598
mp 5828 1975 6599
intro 6600
dne 6601
mp 5797 6596 6602
intro 6603
mp 5829 6604 1975
mp 5940 1975 6605
intro 6606
gen 6607
mp 5831 1975 6608
intro 6609
dne 6610
mp 5901 1975 6611
intro 6612
gen 6613
mp 5834 5874 6614
intro 6615
dne 6616
intro 6617
mp 1356 1975 1975
intro 6619
intro 6620
mp 1455 1975 6621
intro 6622
dne 6623
mp 1356 6618 6624
intro 6625
mp 1453 1975 1975
intro 6627
intro 6628
mp 1455 1975 6629
intro 6630
dne 6631
mp 1453 6626 6632
intro 6633
mp 1456 1975 1975
intro 6635
intro 6636
mp 1458 1975 6637
intro 6638
dne 6639
mp 1456 6634 6640
intro 6641
mp 1458 1975 5418
intro 6643
dne 6644
mp 967 6642 6645
intro 6646
mp 1459 6647 1975
mp 5809 1975 6648
intro 6649
gen 6650
mp 1461 1975 6651
intro 6652
dne 6653
mp 5782 1975 6654
intro 6655
gen 6656
mp 1464 1975 6657
intro 6658
dne 6659
intro 6660
gen 6661
gen 6662
gen 6663
mp 1508 5755 6664
intro 6665
* 312 226
s 6667
= 7 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 5
= 1367 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
imp 6681 89
all 6682
imp 1409 89
all 6684
imp 6685 89
= 2815 979
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 977 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
all 6696
spec 1074 228 1975
spec 6697 229 6698
spec 6686 5 6699
= 179 6668
imp 6701 89
all 6702
imp 6703 89
+ 6673 17
= 1367 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6704 6710
imp 6711 89
* 435 1367
s 6713
= 7 6714
imp 6715 89
all 6716
imp 6717 89
* 1 6714
+ 6719 5
= 1400 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6718 6725
imp 6726 89
* 435 228
s 6728
= 179 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 17
= 226 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
= 7 6729
imp 6743 89
all 6744
imp 6745 89
+ 6734 5
= 226 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6746 6752
imp 6753 89
imp 6754 114
imp 6742 6755
* 437 226
s 6757
= 179 6758
imp 6759 89
all 6760
imp 6761 89
* 1 6758
+ 6763 17
= 1367 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6762 6769
imp 6770 89
= 7 6758
imp 6772 89
all 6773
imp 6774 89
+ 6763 5
= 1367 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6775 6781
imp 6782 89
imp 6783 114
imp 6771 6784
all 6785
* 312 1367
s 6787
= 179 6788
imp 6789 89
all 6790
imp 6791 89
* 1 6788
+ 6793 17
= 1400 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6792 6799
imp 6800 89
= 7 6788
imp 6802 89
all 6803
imp 6804 89
+ 6793 5
= 1400 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
imp 6813 114
imp 6801 6814
all 6815
all 6816
= 2815 1175
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 1173 6822
imp 6823 89
= 2815 1295
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 1294 6829
imp 6830 89
imp 6831 114
imp 6824 6832
all 6833
all 6834
all 6835
spec 1308 229 1975
spec 6836 137 6837
spec 6817 17 6838
spec 6786 1 6839
spec 6756 5 6840
= 313 137
imp 6842 89
all 6843
imp 6844 89
= 436 229
imp 6846 89
all 6847
imp 6848 89
imp 6727 6754
imp 6849 6850
imp 1360 6184
all 6852
spec 6853 17 1975
spec 6851 1 6854
mp 6845 6855 1975
mp 6681 6856 1975
mp 5126 6841 6857
mp 5306 6858 1975
subst 6727 1 5 6859 1975
mp 6712 1975 6860
intro 6861
gen 6862
mp 6683 6700 6863
intro 6864
dne 6865
intro 6866
intro 6867
intro 6868
gen 6869
gen 6870
gen 6871
gen 6872
gen 6873
gen 6874
gen 6875
mp 1434 6666 6876
intro 6877
imp 1099 862
imp 388 6879
all 6880
+ 229 17
+ 6882 1
= 6883 5
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
imp 6890 89
imp 388 6891
imp 6892 89
imp 6893 89
all 6894
+ 228 122
+ 6896 1
= 6897 5
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 1044 6902
imp 6903 89
imp 6904 89
imp 388 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
spec 1054 123 1975
spec 6910 5 6911
imp 1409 986
imp 1592 6913
all 6914
all 6915
imp 6916 89
imp 1662 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 1376 1328
imp 1360 6926
all 6927
all 6928
imp 6929 89
all 6930
= 8 229
imp 6932 89
all 6933
imp 6934 89
imp 6935 862
imp 388 6936
all 6937
= 2894 5
imp 6939 89
all 6940
imp 6941 89
imp 1409 1328
imp 1592 6943
all 6944
all 6945
imp 6946 89
all 6947
imp 6948 89
imp 6942 6949
imp 6938 6950
imp 388 6951
= 2982 5
imp 6953 89
all 6954
imp 6955 89
imp 6183 1328
imp 911 6957
all 6958
all 6959
imp 6960 89
all 6961
imp 6962 89
imp 6956 6963
imp 1044 6964
imp 388 6965
all 6966
= 2903 1224
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 1222 6972
imp 6973 89
imp 6974 1328
imp 911 6975
all 6976
all 6977
imp 6978 89
all 6979
imp 6980 89
imp 5177 6981
imp 1044 6982
imp 388 6983
all 6984
all 6985
spec 1341 137 1975
spec 6986 122 6987
spec 6967 17 6988
spec 6952 1 6989
mp 388 6990 1975
mp 6881 6991 1975
= 750 6882
imp 6993 89
all 6994
imp 6995 89
= 2894 6896
imp 6997 89
all 6998
imp 6999 89
imp 6901 6942
imp 7000 7001
= 2982 17
imp 7003 89
all 7004
imp 7005 89
imp 118 6956
imp 7006 7007
all 7008
spec 135 137 1975
spec 7009 4355 7010
spec 7002 1 7011
= 4355 4355
spec 6994 5 1975
refl 4355
law 7015
mp 7013 7014 7016
intro 7017
mp 6996 7012 7018
mp 6887 7019 1975
mp 5602 6992 7020
= 2835 1766
imp 7022 89
all 7023
imp 7024 89
+ 1771 229
= 17 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7025 7031
imp 7032 89
imp 6183 986
imp 1761 7034
all 7035
all 7036
imp 7037 89
imp 7033 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
* 437 122
s 7047
= 436 7048
imp 7049 89
all 7050
imp 7051 89
* 1 7048
+ 7053 137
= 5 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 7052 7059
imp 7060 89
= 137 5815
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 5813 7066
imp 7067 89
= 122 5815
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 5813 7073
imp 7074 89
imp 7068 7075
imp 1592 7076
all 7077
all 7078
imp 7079 89
imp 7061 7080
imp 7081 89
imp 7082 89
all 7083
imp 6935 850
imp 388 7085
all 7086
= 8 228
imp 7088 89
all 7089
imp 7090 89
imp 7091 854
imp 388 7092
all 7093
* 1466 137
s 7095
= 179 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 17
= 5 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
= 229 1224
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 1222 7114
imp 7115 89
imp 7116 1238
imp 1761 7117
all 7118
all 7119
imp 7120 89
imp 7109 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 1041 7126
imp 7094 7127
imp 1206 7128
imp 1041 858
imp 388 7130
all 7131
= 5 5299
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 5298 7137
imp 7138 89
= 228 1369
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 1366 7144
imp 7145 89
= 122 1369
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 1366 7151
imp 7152 89
imp 7146 7153
imp 911 7154
all 7155
all 7156
imp 7157 89
imp 7139 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 1099 7163
imp 7132 7164
imp 1095 7165
all 7166
spec 1254 1 1975
spec 1253 5 7168
spec 7167 122 7169
spec 7129 17 7170
mp 584 7171 1975
mp 7087 7172 1975
= 6897 17
imp 7174 89
all 7175
imp 7176 89
= 123 6896
imp 7178 89
all 7179
imp 7180 89
= 138 227
imp 7182 89
all 7183
imp 7184 89
+ 227 1
= 7186 5
imp 7187 89
all 7188
imp 7189 89
imp 7190 1313
imp 7185 7191
spec 5605 6882 5606
spec 7192 5 7193
+ 17 229
= 7195 6882
spec 7179 229 1975
spec 4303 229 4304
mp 7196 7197 7198
intro 7199
mp 7181 7194 7200
mp 7177 7201 1975
mp 127 7173 7202
= 3669 2838
imp 7204 89
all 7205
imp 7206 89
+ 2843 228
= 17 7208
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 7207 7213
imp 7214 89
imp 6206 986
imp 2814 7216
all 7217
all 7218
imp 7219 89
imp 7215 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
spec 7226 1 1975
imp 1409 7075
imp 1592 7230
all 7231
all 7232
imp 7233 89
imp 7061 7234
imp 7235 89
spec 7041 17 1975
mp 7061 1975 1975
= 229 6105
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 6103 7243
imp 7244 89
= 137 6105
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 6103 7250
imp 7251 89
imp 7245 7252
imp 5172 7253
= 229 1369
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 1366 7259
imp 7260 89
imp 7146 7261
imp 2814 7262
all 7263
spec 7264 5 1975
spec 7254 1 7265
mp 1592 7266 1975
* 312 1400
s 7268
= 7 7269
imp 7270 89
all 7271
imp 7272 89
* 1 7269
+ 7274 5
= 2815 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7273 7280
imp 7281 89
imp 7282 7245
imp 5172 7283
imp 6206 7146
imp 2814 7285
all 7286
spec 7287 5 1975
spec 7284 1 7288
mp 1592 7289 1975
mp 1409 7290 1975
mp 7068 7267 7291
intro 7292
intro 7293
gen 7294
gen 7295
mp 7233 7238 7296
intro 7297
mp 7236 7237 7298
intro 7299
mp 7043 7229 7300
intro 7301
intro 7302
mp 7079 1975 1975
intro 7304
intro 7305
mp 7081 1975 7306
intro 7307
dne 7308
mp 7079 7303 7309
intro 7310
intro 7238
intro 7312
mp 7081 1975 7313
intro 7314
dne 7315
mp 7061 7311 7316
intro 7317
mp 7082 7318 1975
mp 7228 1975 7319
intro 7320
gen 7321
mp 7084 7203 7322
intro 7323
dne 7324
mp 7046 1975 7325
intro 7326
gen 7327
mp 6931 7021 7328
intro 7329
dne 7330
intro 7331
mp 6887 1975 1975
intro 7333
intro 7334
mp 6889 1975 7335
intro 7336
dne 7337
mp 6887 7332 7338
intro 7339
mp 6881 1975 1975
intro 7341
intro 7342
mp 6889 1975 7343
intro 7344
dne 7345
mp 6881 7340 7346
intro 7347
mp 6890 1975 1975
intro 7349
intro 7350
mp 6892 1975 7351
intro 7352
dne 7353
mp 6890 7348 7354
intro 7355
mp 388 1975 1975
intro 7357
intro 7358
mp 6892 1975 7359
intro 7360
dne 7361
mp 388 7356 7362
intro 7363
mp 6893 7364 1975
mp 6925 1975 7365
intro 7366
gen 7367
mp 6895 6912 7368
intro 7369
dne 7370
gen 7371
gen 7372
gen 7373
gen 7374
mp 1393 6878 7375
intro 7376
imp 1376 7075
imp 354 7378
all 7379
all 7380
imp 7381 89
all 7382
imp 7383 89
imp 1041 7384
all 7385
= 25 17
imp 7387 89
all 7388
imp 7389 89
spec 7385 5 1975
spec 102 5 1975
mp 7390 7391 7392
intro 7393
= 179 435
imp 7395 89
all 7396
imp 7397 89
imp 7398 7378
all 7399
all 7400
imp 7401 89
all 7402
imp 7403 89
imp 294 7404
imp 7385 7405
all 7406
= 2 17
imp 7408 89
all 7409
imp 7410 89
imp 971 1329
all 7412
all 7413
imp 7414 89
all 7415
imp 7416 89
imp 7411 7417
ind 7385
= 0 979
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 977 7424
imp 7425 89
imp 5822 7426
imp 971 7427
all 7428
all 7429
spec 7415 0 1975
= 179 17
imp 7432 89
all 7433
imp 7434 89
spec 191 5 1975
= 313 0
imp 7437 89
all 7438
imp 7439 89
imp 107 712
imp 7440 7441
spec 5186 0 5187
spec 7442 5 7443
mp 971 7444 1975
spec 107 5 1975
mp 7411 7445 7446
mp 7435 7436 7447
intro 7448
dne 7449
intro 7450
intro 7451
gen 7452
gen 7453
mp 7430 7431 7454
intro 7455
intro 7456
mp 7418 7419 7457
mp 1041 1975 1975
= 179 437
imp 7460 89
all 7461
imp 7462 89
imp 1409 1238
imp 7463 7464
all 7465
all 7466
imp 7467 89
all 7468
imp 7469 89
imp 6112 89
all 7471
imp 1376 89
all 7473
imp 7474 89
= 1400 979
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 977 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
all 7485
spec 1074 229 1975
spec 7486 137 7487
spec 7475 5 7488
imp 6183 7153
imp 1470 7490
all 7491
all 7492
imp 7493 89
all 7494
imp 7495 89
* 435 229
s 7497
= 179 7498
imp 7499 89
all 7500
imp 7501 89
* 1 7498
+ 7503 17
= 5 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7502 7509
imp 7510 89
imp 7261 7153
imp 1360 7512
all 7513
all 7514
imp 7515 89
imp 7511 7516
imp 7517 89
imp 7518 89
all 7519
imp 6935 917
imp 388 7521
all 7522
* 437 228
s 7524
= 179 7525
imp 7526 89
all 7527
imp 7528 89
* 1 7525
+ 7530 17
= 5 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 7529 7536
imp 7537 89
= 228 1402
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 1399 7543
imp 7544 89
= 122 1402
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 1399 7550
imp 7551 89
imp 7545 7552
imp 1592 7553
all 7554
all 7555
imp 7556 89
imp 7538 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 6935 7562
imp 7523 7563
imp 749 7564
= 384 228
imp 7566 89
all 7567
imp 7568 89
= 59 226
imp 7570 89
all 7571
imp 7572 89
imp 1041 7573
imp 388 7574
all 7575
= 5 6705
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 6704 7581
imp 7582 89
= 226 6176
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 6174 7588
imp 7589 89
= 122 6176
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 6174 7595
imp 7596 89
imp 7590 7597
imp 911 7598
all 7599
all 7600
imp 7601 89
imp 7583 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7091 7607
imp 7576 7608
imp 7569 7609
all 7610
= 1367 1224
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 1222 7616
imp 7617 89
imp 7618 1238
imp 911 7619
all 7620
all 7621
imp 7622 89
imp 1216 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 1041 7628
imp 1209 7629
imp 1206 7630
all 7631
all 7632
spec 1254 5 1975
spec 7633 122 7634
spec 7611 17 7635
spec 7565 1 7636
mp 1095 7637 1975
= 8 226
imp 7639 89
all 7640
imp 7641 89
imp 7642 917
imp 388 7643
spec 7644 1 1975
mp 388 7645 1975
= 138 228
imp 7647 89
all 7648
imp 7649 89
= 25 229
imp 7651 89
all 7652
imp 7653 89
imp 5602 118
imp 7654 7655
spec 135 1 1975
spec 134 122 7657
spec 7656 229 7658
mp 1099 7659 1975
mp 7650 7660 1975
mp 7091 7646 7661
intro 7662
intro 7663
gen 7664
mp 1102 7638 7665
= 2982 137
imp 7667 89
all 7668
imp 7669 89
imp 5177 118
imp 6323 7671
spec 134 228 7657
spec 7672 122 7673
* 435 226
s 7675
= 7 7676
imp 7677 89
all 7678
imp 7679 89
* 1 7676
+ 7681 5
= 1367 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7680 7687
imp 7688 89
= 8 1367
imp 7690 89
all 7691
imp 7692 89
imp 7689 7693
= 8 1400
imp 7695 89
all 7696
imp 7697 89
imp 1409 7698
all 7699
= 8 2815
imp 7701 89
all 7702
imp 7703 89
imp 6693 7704
all 7705
all 7706
spec 1259 228 1975
spec 7707 229 7708
spec 7700 17 7709
spec 7694 1 7710
mp 6112 7711 1975
mp 7642 7674 7712
mp 7670 7713 1975
mp 1099 7666 7714
imp 6206 7552
imp 3198 7716
all 7717
all 7718
imp 7719 89
all 7720
imp 7721 89
spec 7720 1 1975
= 5 229
imp 7724 89
= 313 226
imp 7726 89
all 7727
imp 7728 89
= 228 6806
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 6805 7734
imp 7735 89
= 137 6806
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 6805 7741
imp 7742 89
imp 7736 7743
imp 7729 7744
= 229 6176
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 6174 7750
imp 7751 89
imp 7590 7752
imp 1761 7753
all 7754
spec 7755 5 1975
spec 7745 1 7756
mp 1360 7757 1975
* 312 2815
s 7759
= 7 7760
imp 7761 89
all 7762
imp 7763 89
* 1 7760
+ 7765 5
= 2903 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
imp 7773 7736
imp 7729 7774
imp 6230 7590
imp 1761 7776
all 7777
spec 7778 5 1975
spec 7775 1 7779
mp 1360 7780 1975
mp 6183 7781 1975
mp 7261 7758 7782
intro 7783
= 25 228
imp 7785 89
all 7786
imp 7787 89
spec 6325 229 6326
spec 6332 229 6333
mp 1470 7790 1975
mp 7788 7789 7791
mp 7725 7792 1975
mp 1360 7784 7793
mp 7153 1975 7794
intro 7795
* 6 1367
s 7797
= 179 7798
imp 7799 89
all 7800
imp 7801 89
* 1 7798
+ 7803 17
= 137 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7802 7809
imp 7810 89
subst 3292 5 229 1975 3300
* 1466 1400
s 7813
= 7 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 5
= 2815 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
* 2836 1367
s 7828
= 7 7829
imp 7830 89
all 7831
imp 7832 89
* 1 7829
+ 7834 5
= 137 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7833 7840
imp 7841 89
= 436 7814
imp 7843 89
all 7844
imp 7845 89
+ 7819 137
= 2815 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7846 7852
imp 7853 89
* 2836 2815
s 7855
= 2835 7856
imp 7857 89
all 7858
imp 7859 89
* 1 7856
+ 7861 229
= 2903 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7860 7867
imp 7868 89
= 7 7856
imp 7870 89
all 7871
imp 7872 89
+ 7861 5
= 2903 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7873 7879
imp 7880 89
imp 7881 4856
imp 7869 7882
* 2923 2903
s 7884
= 179 7885
imp 7886 89
all 7887
imp 7888 89
* 1 7885
+ 7890 17
= 2991 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7889 7896
imp 7897 89
= 7 7885
imp 7899 89
all 7900
imp 7901 89
+ 7890 5
= 2991 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7902 7908
imp 7909 89
imp 7910 114
imp 7898 7911
all 7912
* 312 2991
s 7914
= 179 7915
imp 7916 89
all 7917
imp 7918 89
* 1 7915
+ 7920 17
= 3058 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7919 7926
imp 7927 89
= 7 7915
imp 7929 89
all 7930
imp 7931 89
+ 7920 5
= 3058 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 7932 7938
imp 7939 89
imp 7940 114
imp 7928 7941
all 7942
all 7943
= 3492 1175
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 1173 7949
imp 7950 89
= 3492 1295
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 1294 7956
imp 7957 89
imp 7958 114
imp 7951 7959
all 7960
all 7961
all 7962
spec 1308 1400 1975
spec 7963 1367 7964
spec 7944 229 7965
spec 7913 122 7966
spec 7883 1 7967
mp 7854 7968 1975
mp 7827 7969 1975
subst 7842 122 1 7970 1975
intro 7971
* 6 2815
s 7973
= 179 7974
imp 7975 89
all 7976
imp 7977 89
* 1 7974
+ 7979 17
= 2903 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7978 7985
imp 7986 89
= 1 228
refl 229
law 7989
subst 7988 229 5 7812 7990
subst 7987 5 229 7991 1975
mp 7827 7972 7992
subst 7811 229 5 7812 7993
mp 7153 1975 7994
intro 7995
mp 7725 7796 7996
intro 7997
dne 7998
intro 7999
intro 8000
gen 8001
gen 8002
mp 7493 7723 8003
intro 8004
intro 8005
mp 7515 1975 1975
intro 8007
intro 8008
mp 7517 1975 8009
intro 8010
dne 8011
mp 7515 8006 8012
intro 8013
mp 7511 1975 1975
intro 8015
intro 8016
mp 7517 1975 8017
intro 8018
dne 8019
mp 7511 8014 8020
intro 8021
mp 7518 8022 1975
mp 7722 1975 8023
intro 8024
gen 8025
mp 7520 7715 8026
intro 8027
dne 8028
mp 7496 1975 8029
intro 8030
gen 8031
mp 7472 7489 8032
intro 8033
dne 8034
mp 7470 1975 8035
intro 8036
gen 8037
mp 7383 7459 8038
intro 8039
dne 8040
intro 8041
= 25 178
imp 8043 89
all 8044
imp 8045 89
imp 196 118
imp 8046 8047
spec 134 203 7657
spec 8048 17 8049
spec 112 1 1975
mp 112 8050 8051
mp 294 8052 1975
mp 1041 8042 8053
intro 8054
intro 8055
gen 8056
mp 7407 7458 8057
mp 7386 7394 8058
intro 8059
intro 8060
intro 8061
gen 8062
gen 8063
gen 8064
gen 8065
mp 1342 7377 8066
intro 8067
+ 1183 5
= 8069 229
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 1294 8074
imp 8075 89
+ 1183 17
= 8077 229
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 1173 8082
imp 8083 89
= 313 7498
imp 8085 89
all 8086
imp 8087 89
* 7498 1
+ 8089 122
= 8090 228
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8088 8095
imp 8096 89
= 7 7498
imp 8098 89
all 8099
imp 8100 89
+ 8089 5
= 8102 228
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8101 8107
imp 8108 89
imp 8109 478
imp 8097 8110
* 7525 1
+ 8112 17
= 8113 226
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 7529 8118
imp 8119 89
= 7 7525
imp 8121 89
all 8122
imp 8123 89
+ 8112 5
= 8125 226
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
imp 8132 114
imp 8120 8133
all 8134
= 1265 1367
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 1264 8140
imp 8141 89
= 401 1367
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 399 8147
imp 8148 89
imp 8149 114
imp 8142 8150
all 8151
all 8152
spec 1284 137 1975
spec 8153 972 8154
spec 8135 5 8155
spec 8111 1 8156
+ 7503 5
= 228 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8101 8163
imp 8164 89
imp 8165 8109
* 1218 1
+ 8167 5
= 8168 226
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 1222 8173
imp 8174 89
imp 1231 8175
all 8176
= 1367 979
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 977 8182
imp 8183 89
= 1057 1367
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 977 8189
imp 8190 89
imp 8184 8191
all 8192
all 8193
spec 1289 137 1975
spec 8194 122 8195
spec 8177 17 8196
spec 8166 5 8197
mp 1182 8198 1975
mp 8084 8157 8199
spec 8166 1 8197
mp 1302 8201 1975
mp 8076 8200 8202
intro 8203
intro 8204
gen 8205
gen 8206
gen 8207
gen 8208
gen 8209
mp 1309 8068 8210
intro 8211
mp 977 1975 1975
intro 8213
intro 8214
mp 985 1975 8215
intro 8216
dne 8217
mp 977 1975 8218
mp 983 1975 1975
intro 8220
intro 8221
mp 985 1975 8222
intro 8223
dne 8224
spec 8079 1 1975
* 1142 5
+ 8227 17
= 8228 1
= 1 229
refl 137
law 8231
subst 8230 137 979 1975 8232
= 8228 42
= 1183 1174
spec 66 973 1975
spec 8235 1 8236
refl 1057
law 8238
subst 8234 1056 978 8237 8239
subst 8229 979 137 8233 8240
mp 1058 8226 8241
intro 8242
mp 8081 1975 8243
intro 8244
gen 8245
mp 982 8225 8246
intro 8247
dne 8248
mp 1061 8219 8249
intro 8250
intro 8251
gen 8252
gen 8253
gen 8254
gen 8255
mp 1290 8212 8256
intro 8257
imp 447 89
all 8259
+ 442 17
= 443 8261
+ 1 137
= 8263 4302
= 137 122
imp 8264 8265
= 4282 13
= 229 5
imp 8267 8268
all 8269
spec 46 122 1975
spec 8270 17 8271
spec 8266 442 8272
+ 4983 137
= 8274 1
= 228 1
* 437 1
+ 8277 122
+ 4983 122
= 8278 8279
imp 1041 478
imp 131 8281
spec 224 5 1975
spec 8282 1 8283
= 313 437
imp 8285 89
all 8286
imp 8287 89
= 436 1466
imp 8289 89
all 8290
imp 8291 89
+ 1612 122
= 8293 228
+ 8277 137
= 8295 228
imp 8296 214
imp 8294 8297
imp 8292 8298
= 2835 2836
imp 8300 89
all 8301
imp 8302 89
+ 1765 137
= 8304 226
* 1466 1
+ 8306 229
= 8307 226
imp 8308 214
imp 8305 8309
imp 8303 8310
all 8311
= 3669 2923
imp 8313 89
all 8314
imp 8315 89
+ 2837 229
= 8317 1367
* 2836 1
+ 8319 17
= 8320 1367
imp 8321 214
imp 8318 8322
imp 8316 8323
all 8324
all 8325
= 436 3011
imp 8327 89
all 8328
imp 8329 89
+ 2924 122
= 8331 1400
* 2923 1
+ 8333 17
= 8334 1400
imp 8335 214
imp 8332 8336
imp 8330 8337
all 8338
all 8339
all 8340
= 443 2815
= 446 2815
imp 8343 214
imp 8342 8344
imp 441 8345
all 8346
all 8347
all 8348
all 8349
spec 455 229 1975
spec 8350 137 8351
spec 8341 17 8352
spec 8326 122 8353
spec 8312 1 8354
spec 8299 5 8355
mp 8288 8356 1975
mp 447 8357 1975
mp 444 8358 1975
mp 118 8284 8359
= 2835 1466
imp 8361 89
all 8362
imp 8363 89
= 8274 228
= 8278 228
imp 8366 1041
imp 8365 8367
imp 8364 8368
= 3669 2836
imp 8370 89
all 8371
imp 8372 89
+ 1765 229
= 8374 226
+ 8306 137
= 8376 226
imp 8377 214
imp 8375 8378
imp 8373 8379
all 8380
= 6392 2923
imp 8382 89
all 8383
imp 8384 89
+ 2837 228
= 8386 1367
imp 8387 8322
imp 8385 8388
all 8389
all 8390
spec 8341 122 8352
spec 8391 17 8392
spec 8381 5 8393
spec 8369 1 8394
mp 441 8395 1975
mp 444 8396 1975
mp 447 8397 1975
mp 214 8360 8398
subst 3292 5 1 8399 3300
subst 3146 1 5 8400 3148
refl 8261
law 8402
subst 8280 5 1 8401 8403
= 1 8293
refl 446
law 8406
subst 8405 446 229 1975 8407
subst 8276 446 8261 8404 8408
subst 8275 229 8261 8409 1975
mp 8262 8273 8410
mp 630 1975 8411
intro 8412
gen 8413
mp 8260 1975 8414
intro 8415
dne 8416
mp 37 1975 8417
intro 8418
gen 8419
mp 1268 1975 8420
intro 8421
dne 8422
intro 8423
mp 1276 1975 1975
intro 8425
intro 8426
mp 1278 1975 8427
intro 8428
dne 8429
mp 1276 8424 8430
intro 8431
mp 399 1975 1975
intro 8433
intro 8434
mp 1278 1975 8435
intro 8436
dne 8437
mp 399 8432 8438
intro 8439
mp 1279 8440 1975
intro 8441
mp 1269 1975 1975
intro 8443
intro 8444
mp 1271 1975 8445
intro 8446
dne 8447
mp 1269 8442 8448
intro 8449
mp 1264 1975 1975
intro 8451
intro 8452
mp 1271 1975 8453
intro 8454
dne 8455
mp 1264 8450 8456
intro 8457
mp 1272 8458 1975
intro 8459
intro 8460
gen 8461
gen 8462
gen 8463
gen 8464
mp 1285 8258 8465
intro 8466
+ 5 978
= 8468 137
spec 7652 978 1975
* 5 1142
+ 17 8471
= 8472 1
spec 2168 978 2169
subst 8473 979 137 8233 8474
mp 8469 8470 8475
intro 8476
mp 7654 1975 8477
intro 8478
gen 8479
mp 982 8225 8480
intro 8481
dne 8482
intro 8483
gen 8484
gen 8485
gen 8486
gen 8487
mp 1260 8467 8488
intro 8489
* 6 229
s 8491
* 8492 1
* 7498 17
s 8494
= 8493 8495
imp 8496 89
all 8497
imp 8498 89
imp 335 8499
all 8500
imp 8501 89
all 8502
imp 214 858
imp 388 8504
all 8505
* 6 228
s 8507
* 8508 1
* 6099 17
s 8510
= 8509 8511
imp 8512 89
all 8513
imp 8514 89
imp 294 8515
all 8516
imp 8517 89
all 8518
imp 8519 89
imp 8506 8520
imp 1095 8521
spec 1156 17 1975
spec 8522 5 8523
mp 1206 8524 1975
mp 1209 8525 1975
+ 7503 122
= 5 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 8088 8532
imp 8533 89
imp 1376 7153
imp 1360 8535
all 8536
all 8537
imp 8538 89
imp 8534 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
s 8227
* 1141 229
+ 8546 17
* 8545 8547
+ 229 8548
= 8549 1175
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 1173 8554
imp 8555 89
* 7525 122
s 8557
* 7524 226
+ 8559 137
* 8558 8560
+ 226 8561
= 8562 1224
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 1222 8567
imp 8568 89
imp 1231 8569
imp 911 8570
all 8571
all 8572
imp 8573 89
imp 8556 8574
imp 8575 89
s 1056
* 972 137
+ 8578 5
* 8577 8579
+ 137 8580
spec 8542 8581 1975
= 25 1141
imp 8583 89
all 8584
imp 8585 89
imp 131 6331
spec 185 5 1975
spec 8587 972 8588
= 138 1141
imp 8590 89
all 8591
imp 8592 89
= 25 137
imp 8594 89
all 8595
imp 8596 89
= 123 229
imp 8598 89
all 8599
imp 8600 89
imp 5602 131
imp 8601 8602
= 138 17
imp 8604 89
all 8605
imp 8606 89
imp 118 1313
imp 8607 8608
all 8609
spec 135 5 1975
spec 8610 122 8611
spec 8603 972 8612
mp 8597 8613 1975
+ 5997 1
= 8615 1141
imp 8616 89
all 8617
imp 8618 89
= 138 5997
imp 8620 89
all 8621
imp 8622 89
* 51 229
= 750 8624
imp 8625 89
all 8626
imp 8627 89
+ 8624 1
= 8629 5
imp 8630 89
all 8631
imp 8632 89
imp 8633 5602
imp 8628 8634
= 2894 17
imp 8636 89
all 8637
imp 8638 89
imp 118 6942
imp 8639 8640
all 8641
spec 135 122 1975
spec 8642 5472 8643
spec 8635 972 8644
= 122 5472
imp 4856 5602
spec 120 122 1975
spec 8647 5472 8648
= 1 5997
spec 56 122 1975
refl 5472
law 8652
subst 8650 5472 122 8651 8653
mp 8646 8649 8654
mp 8623 8645 8655
= 138 137
imp 8657 89
all 8658
imp 8659 89
= 384 312
imp 8661 89
all 8662
imp 8663 89
= 384 435
imp 8665 89
all 8666
imp 8667 89
= 8629 442
imp 8669 89
all 8670
imp 8671 89
imp 5602 8672
imp 8668 8673
= 384 437
imp 8675 89
all 8676
imp 8677 89
+ 5069 1
= 8679 1612
imp 8680 89
all 8681
imp 8682 89
imp 118 8683
imp 8678 8684
all 8685
= 8679 158
imp 8687 89
all 8688
imp 8689 89
imp 118 8690
imp 1206 8691
all 8692
all 8693
spec 167 51 1975
spec 8694 178 8695
spec 8686 122 8696
spec 8674 122 8697
spec 394 17 1975
mp 8664 8698 8699
spec 102 122 1975
mp 8660 8700 8701
mp 8619 8656 8702
mp 8593 8614 8703
mp 8586 8589 8704
mp 1173 1975 8705
* 1 8579
+ 8707 137
* 8708 973
+ 8709 5
= 8581 8710
spec 8551 8708 1975
s 1183
* 8713 8547
+ 229 8714
* 1 8547
+ 8716 229
* 8717 1142
+ 8718 17
= 8715 8719
s 8089
* 7497 228
+ 8722 5
* 8721 8723
+ 228 8724
* 1 8723
+ 8726 228
* 8727 7498
+ 8728 5
= 8725 8729
all 8730
s 8112
* 7524 17
+ 8733 5
* 8732 8734
+ 17 8735
* 1 8734
+ 8737 17
* 8738 7525
+ 8739 5
= 8736 8740
all 8741
all 8742
spec 1168 972 1975
spec 8743 137 8744
spec 8731 5 8745
spec 8720 1 8746
mp 8711 8712 8747
intro 8748
mp 8553 8706 8749
intro 8750
mp 8556 1975 8751
= 8167 8561
imp 8753 89
all 8754
imp 8755 89
* 6668 1
= 8757 5
imp 8758 89
all 8759
imp 8760 89
+ 1367 5
= 8762 6705
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 6704 8767
imp 8768 89
imp 8761 8769
imp 6712 8770
+ 8722 122
* 8495 8772
= 179 6714
imp 8774 89
all 8775
imp 8776 89
+ 6719 17
= 1400 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8777 8783
imp 8784 89
* 6714 1
= 8786 5
imp 8787 89
all 8788
imp 8789 89
+ 1400 5
= 8791 8778
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 8777 8796
imp 8797 89
imp 8790 8798
imp 8785 8799
all 8800
= 179 7269
imp 8802 89
all 8803
imp 8804 89
+ 7274 17
= 2815 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8805 8811
imp 8812 89
* 7269 1
= 8814 5
imp 8815 89
all 8816
imp 8817 89
+ 2815 5
= 8819 8806
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8805 8824
imp 8825 89
imp 8818 8826
imp 8813 8827
all 8828
all 8829
= 2903 1175
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 1173 8835
imp 8836 89
+ 2903 5
= 8838 1175
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 1173 8843
imp 8844 89
imp 1187 8845
imp 8837 8846
all 8847
all 8848
all 8849
spec 1201 228 1975
spec 8850 229 8851
spec 8830 5 8852
spec 8801 1 8853
spec 8771 8773 8854
mp 1231 8855 1975
= 8167 8558
imp 8857 89
all 8858
imp 8859 89
* 1466 226
s 8861
* 8862 137
s 8863
= 8757 8864
imp 8865 89
all 8866
imp 8867 89
* 8864 5
= 8757 8869
imp 8870 89
all 8871
imp 8872 89
imp 8868 8873
= 8786 17
imp 8875 89
all 8876
imp 8877 89
= 8786 69
imp 8879 89
all 8880
imp 8881 89
imp 8878 8882
all 8883
spec 1026 8492 1975
spec 8884 8495 8885
spec 8874 8772 8886
= 7 228
imp 8888 89
all 8889
imp 8890 89
* 6 226
s 8892
* 8893 1
= 8894 8864
imp 8895 89
all 8896
imp 8897 89
imp 8891 8898
spec 8899 5 1975
mp 911 8900 1975
mp 8860 8887 8901
mp 8756 8856 8902
intro 8903
intro 8904
gen 8905
gen 8906
mp 8573 8752 8907
intro 8908
mp 8576 8582 8909
intro 8910
mp 8544 1975 8911
intro 8912
gen 8913
mp 8503 8526 8914
intro 8915
dne 8916
intro 8917
intro 8918
intro 8919
gen 8920
gen 8921
gen 8922
gen 8923
mp 1255 8490 8924
intro 8925
mp 1173 1975 1975
intro 8927
intro 8928
mp 1181 1975 8929
intro 8930
dne 8931
mp 1173 1975 8932
mp 1179 1975 1975
intro 8934
intro 8935
mp 1181 1975 8936
intro 8937
dne 8938
+ 228 17
= 8940 8527
imp 8941 89
all 8942
imp 8943 89
= 8089 17
imp 8945 89
all 8946
+ 226 122
+ 7530 137
= 8948 8949
imp 8950 89
all 8951
imp 8952 89
* 8 7498
+ 8954 122
= 8940 8955
spec 8951 8 1975
* 18 7525
+ 8958 137
= 4302 8959
* 5 7498
+ 8961 122
= 1 226
refl 228
law 8964
subst 8963 228 8962 1975 8965
* 17 7525
+ 8967 137
+ 8968 1
= 8969 8959
* 7525 5
= 1 8971
refl 8089
law 8973
subst 8972 8089 17 1975 8974
subst 4859 17 8089 8975 4867
+ 8968 8971
= 8977 1
* 137 229
* 1 8979
* 5 8979
+ 764 122
+ 8981 8982
+ 5 8983
+ 3278 8984
+ 8980 8985
+ 1 8986
= 1 8959
= 8959 1
+ 8981 764
+ 5 8990
+ 3278 8991
+ 8980 8992
+ 1 8993
+ 8994 122
* 229 228
* 5 8996
* 17 8996
+ 8998 4857
+ 17 8999
+ 1518 9000
+ 8997 9001
+ 5 9002
+ 9003 137
= 9004 1
+ 8993 122
+ 1 9006
+ 9002 137
+ 5 9008
= 9009 8
= 9008 1
+ 8992 122
+ 8980 9012
+ 9001 137
+ 8997 9014
+ 8997 1
= 9015 9016
= 9014 1
+ 8991 122
+ 3278 9019
+ 9000 137
+ 1518 9021
+ 1518 1
= 9022 9023
= 9021 1
+ 8990 122
+ 5 9026
+ 8999 137
+ 17 9028
= 9029 25
+ 8999 1
+ 4857 1
+ 8998 9032
= 9031 9033
* 228 226
* 122 9035
+ 9036 5
+ 9037 1
+ 9036 8
= 9038 9039
all 9040
spec 23 8981 1975
spec 9041 764 9042
spec 9034 122 9043
refl 9027
law 9045
subst 9030 9026 8983 9044 9046
+ 9000 1
+ 17 9031
= 9048 9049
spec 2405 8990 2406
spec 9050 122 9051
subst 9025 9027 8984 9047 9052
refl 9020
law 9054
subst 9024 9019 8984 9053 9055
+ 9001 1
+ 1518 9048
= 9057 9058
* 17 226
+ 9060 5
+ 9061 1
+ 9060 8
= 9062 9063
all 9064
spec 23 3278 1975
spec 9065 8991 9066
spec 9059 122 9067
subst 9018 9020 8985 9056 9068
refl 9013
law 9070
subst 9017 9012 8985 9069 9071
+ 9002 1
+ 8997 9057
= 9073 9074
* 17 9035
+ 9076 5
+ 9077 1
+ 9076 8
= 9078 9079
all 9080
spec 23 8980 1975
spec 9081 8992 9082
spec 9075 122 9083
subst 9011 9013 8986 9072 9084
refl 9007
law 9086
subst 9010 9006 8986 9085 9087
+ 9003 1
+ 5 9073
= 9089 9090
spec 22 8993 2257
spec 9091 122 9092
subst 9005 9007 8987 9088 9093
= 8959 8263
= 8958 1
+ 8979 229
+ 51 9097
* 13 9098
+ 8996 228
+ 51 9100
* 2340 9101
= 9102 1
+ 8980 3278
+ 1 9104
+ 9105 8991
+ 8997 1518
+ 5 9107
+ 9108 9000
= 9109 1
+ 9104 8991
+ 1 9111
+ 9107 9000
+ 5 9113
= 9114 8
+ 9107 1
+ 8997 9023
= 9116 9117
spec 9081 3278 9082
spec 9118 8991 9119
refl 9112
law 9121
subst 9115 9111 8993 9120 9122
+ 9108 1
+ 5 9116
= 9124 9125
spec 22 9104 2257
spec 9126 8991 9127
subst 9110 9112 8994 9123 9128
* 1 9098
* 5 9098
+ 9130 9131
* 5 9101
* 17 9101
+ 9133 9134
= 9135 1
+ 9105 9131
+ 9108 9134
= 9138 9124
= 9134 1
* 5 9097
+ 2185 9141
* 17 9100
+ 2187 9143
= 9144 1
+ 5 9141
+ 17 9143
= 9147 25
+ 8996 1
* 17 9149
+ 8998 70
= 9150 9151
spec 2214 8979 2215
spec 9152 229 9153
refl 9146
law 9155
subst 9148 9141 8990 9154 9156
+ 1 9143
= 9144 9158
refl 9142
law 9160
subst 9159 2185 5 2223 9161
subst 9145 9146 8991 9157 9162
spec 2230 9097 2231
subst 9140 9142 8991 9163 9164
refl 9137
law 9166
subst 9139 9131 8991 9165 9167
+ 1 9134
= 9135 9169
= 9133 1
* 1 9097
+ 52 9172
* 5 9100
+ 2185 9174
= 9175 1
+ 1 9172
+ 5 9174
= 9178 8
* 5 9149
+ 8997 59
= 9180 9181
spec 74 1 1975
spec 73 8979 9183
spec 9182 229 9184
refl 9177
law 9186
subst 9179 9172 9104 9185 9187
+ 1 9174
= 9175 9189
spec 53 1 1975
refl 9173
law 9192
subst 9190 52 1 9191 9193
subst 9176 9177 9105 9188 9194
* 5 384
+ 2185 59
= 9196 9197
spec 73 51 9183
spec 9198 9097 9199
subst 9171 9173 9105 9195 9200
refl 9132
law 9202
subst 9170 9130 9105 9201 9203
subst 9136 9137 9106 9168 9204
* 2340 1
+ 59 70
= 9206 9207
spec 80 1 1975
spec 79 5 9209
spec 9208 9098 9210
subst 9103 9132 9106 9205 9211
subst 9103 9106 8994 9129 9212
* 13 7498
* 2340 7525
= 9215 9206
= 7525 1
+ 9097 51
+ 9100 51
= 9219 1
+ 51 229
+ 8979 9221
+ 8996 384
+ 51 9149
= 9223 9224
+ 9035 8
+ 9035 1
+ 5 9227
= 9226 9228
all 9229
spec 34 8979 1975
spec 9230 51 9231
spec 9225 229 9232
+ 8979 4345
+ 228 51
+ 8996 9235
= 9236 9149
+ 1 228
= 2894 9238
spec 15 229 1975
spec 9239 51 9240
refl 9234
law 9242
subst 9237 4345 9221 9241 9243
+ 9100 1
+ 8996 2894
= 9245 9246
+ 9035 5
+ 9248 1
= 9249 9226
all 9250
spec 23 8979 1975
spec 9251 229 9252
spec 9247 51 9253
subst 9220 9234 9222 9244 9254
subst 9220 9222 9098 9233 9255
s 9097
= 1 9219
+ 9097 0
s 9259
+ 9100 0
s 9261
= 9262 203
add0 9097
law 9264
refl 9260
law 9266
subst 9263 9259 9097 9265 9267
addS 9097 0
law 9269
subst 9220 9260 9257 9268 9270
refl 9218
law 9272
subst 9258 9218 9257 9271 9273
= 7525 203
= 7524 1
* 4331 229
* 9221 228
= 9278 1
+ 229 8979
spec 9239 8979 9240
+ 8624 8979
* 51 228
+ 9283 8996
+ 1 8996
= 9284 9285
spec 56 229 1975
refl 9282
law 9288
subst 9286 8624 229 9287 9289
* 9221 1
+ 55 783
= 9291 9292
spec 2114 137 2115
spec 9293 229 9294
subst 9279 9282 9280 9290 9295
subst 9279 9280 9097 9281 9296
= 7524 4076
= 437 1
= 1 4345
= 4345 1
+ 137 0
s 9302
= 3915 203
add0 137
law 9305
refl 9303
law 9307
subst 9304 9302 137 9306 9308
addS 137 0
law 9310
subst 9301 9303 435 9309 9311
refl 4343
law 9313
subst 9300 4343 435 9312 9314
subst 9299 4343 4331 4348 9315
refl 7497
law 9317
subst 9298 435 4331 9316 9318
subst 9276 9277 9097 9297 9319
refl 7498
law 9321
subst 9275 7497 9097 9320 9322
subst 9217 9257 9218 9274 9323
subst 9217 9218 9098 9256 9324
refl 9214
law 9326
subst 9216 7498 9098 9325 9327
= 8958 7530
refl 8954
law 9330
subst 9329 8 13 2387 9331
subst 9096 9214 9099 9328 9332
subst 9096 9099 8994 9213 9333
refl 8955
law 9335
subst 9095 8954 8994 9334 9336
subst 8989 8995 8987 9094 9337
subst 8988 8955 8987 9338 9336
+ 8984 9105
+ 4857 137
+ 8998 9341
+ 17 9342
+ 9343 9108
= 9344 1
+ 3278 8983
+ 8980 9346
+ 1 9347
+ 5 9348
+ 1518 9342
+ 8997 9350
+ 5 9351
+ 17 9352
= 9353 1
+ 5 9347
+ 1 9355
+ 17 9351
+ 5 9357
= 9358 8
= 9357 1
+ 5 9346
+ 8980 9361
+ 17 9350
+ 8997 9363
= 9364 9016
+ 17 9023
+ 1518 25
= 9366 9367
spec 2180 3278 2181
spec 9368 8983 9369
refl 9362
law 9371
subst 9365 9361 8985 9370 9372
+ 17 9016
+ 8997 25
= 9374 9375
spec 2180 8980 2181
spec 9376 9346 9377
subst 9360 9362 8986 9373 9378
refl 9356
law 9380
subst 9359 9355 8986 9379 9381
spec 32 9347 2356
subst 9354 9356 8987 9382 9383
+ 8983 9105
+ 5 9385
+ 9342 9108
+ 17 9387
= 9388 25
= 9387 1
+ 3278 8982
+ 8980 9391
+ 1 9392
+ 8981 9393
+ 1518 9341
+ 8997 9395
+ 5 9396
+ 8998 9397
= 9398 1
+ 8981 9392
+ 1 9400
+ 8998 9396
+ 5 9402
= 9403 8
= 9402 1
+ 8981 9391
+ 8980 9406
+ 8998 9395
+ 8997 9408
= 9409 9016
+ 8998 9023
+ 8998 1
+ 1518 9412
= 9411 9413
+ 9036 1
+ 5 9415
= 9039 9416
all 9417
spec 34 8981 1975
spec 9418 3278 9419
spec 9414 8982 9420
refl 9407
law 9422
subst 9410 9406 9346 9421 9423
+ 8998 9016
+ 8997 9412
= 9425 9426
spec 9418 8980 9419
spec 9427 9391 9428
subst 9405 9407 9347 9424 9429
refl 9401
law 9431
subst 9404 9400 9347 9430 9432
+ 8998 8
+ 5 9412
= 9434 9435
spec 9418 1 9419
spec 9436 9392 9437
subst 9399 9401 9348 9433 9438
+ 8982 9105
+ 8981 9440
+ 9341 9108
+ 8998 9442
= 9443 9412
= 9442 1
+ 3278 122
+ 8980 9446
+ 1 9447
+ 764 9448
+ 1518 137
+ 8997 9450
+ 5 9451
+ 4857 9452
= 9453 1
+ 764 9447
+ 1 9455
+ 4857 9451
+ 5 9457
= 9458 8
= 9457 1
+ 764 9446
+ 8980 9461
+ 4857 9450
+ 8997 9463
= 9464 9016
+ 4857 9023
+ 1518 9032
= 9466 9467
+ 5709 8
+ 5709 1
+ 5 9470
= 9469 9471
all 9472
spec 34 764 1975
spec 9473 3278 9474
spec 9468 122 9475
refl 9462
law 9477
subst 9465 9461 9391 9476 9478
+ 4857 9016
+ 8997 9032
= 9480 9481
spec 9473 8980 9474
spec 9482 9446 9483
subst 9460 9462 9392 9479 9484
refl 9456
law 9486
subst 9459 9455 9392 9485 9487
+ 4857 8
+ 5 9032
= 9489 9490
spec 9473 1 9474
spec 9491 9447 9492
subst 9454 9456 9393 9488 9493
+ 122 9105
+ 764 9495
+ 137 9108
+ 4857 9497
= 9498 9032
= 9497 1
+ 122 9104
+ 1 9501
+ 137 9107
+ 5 9503
= 9504 8
= 9503 1
+ 122 3278
+ 8980 9507
+ 137 1518
+ 8997 9509
= 9510 9016
= 138 8263
spec 15 122 1975
spec 9512 3278 9513
refl 9508
law 9515
subst 9511 9507 9446 9514 9516
+ 137 9016
+ 8997 138
= 9518 9519
+ 229 8
+ 5 750
= 9521 9522
all 9523
spec 34 122 1975
spec 9524 8980 9525
spec 9520 3278 9526
subst 9506 9508 9447 9517 9527
refl 9502
law 9529
subst 9505 9501 9447 9528 9530
spec 9524 1 9525
spec 4338 9104 9532
subst 9500 9502 9448 9531 9533
refl 9496
law 9535
subst 9499 9495 9448 9534 9536
+ 9341 1
+ 4857 138
= 9538 9539
+ 5709 5
+ 9541 1
= 9542 9469
all 9543
spec 23 764 1975
spec 9544 122 9545
spec 9540 9105 9546
subst 9445 9496 9449 9537 9547
subst 9445 9449 9393 9494 9548
refl 9441
law 9550
subst 9444 9440 9393 9549 9551
+ 9342 1
+ 8998 9538
= 9553 9554
spec 9041 8982 9042
spec 9555 9105 9556
subst 9390 9441 9394 9552 9557
subst 9390 9394 9348 9439 9558
refl 9386
law 9560
subst 9389 9385 9348 9559 9561
+ 9343 1
+ 17 9553
= 9563 9564
spec 2405 8983 2406
spec 9565 9105 9566
subst 9345 9386 9349 9562 9567
subst 9345 9349 8987 9384 9568
+ 8984 8089
+ 9343 8971
= 9571 9563
= 8971 1
* 9098 1
* 9101 5
= 9575 1
* 9097 1
+ 55 9577
* 9100 5
+ 953 9579
= 9580 1
+ 1 9577
+ 5 9579
= 9583 8
= 9579 1
* 8979 1
+ 9586 783
* 8996 5
* 228 5
+ 9588 9589
= 9590 1
+ 8980 783
+ 8997 9589
= 9593 9016
* 228 1
= 9595 4076
spec 66 229 1975
spec 9596 1 9597
refl 9592
law 9599
subst 9594 783 3278 9598 9600
+ 1 9589
= 9590 9602
= 9588 1
* 137 3278
* 229 1518
= 9606 1
* 3241 229
* 764 1
* 5 783
= 9609 9610
spec 85 137 4207
spec 9611 229 9612
* 815 229
* 781 228
= 9615 4076
= 783 3278
spec 66 137 1975
spec 9617 1 9618
refl 9614
law 9620
subst 9616 815 3241 9619 9621
= 1 9615
* 9589 1
* 228 59
= 9624 9625
all 9626
spec 86 137 1975
spec 9627 1 9628
spec 4223 229 9629
subst 9623 9614 9605 9630 9621
subst 9607 9614 9608 9622 9631
subst 9607 9608 8980 9613 9632
* 137 783
* 229 9589
= 9635 783
refl 9634
law 9637
subst 9636 783 3278 9598 9638
* 8996 1
* 229 9595
= 9640 9641
spec 9627 229 9628
spec 9642 1 9643
subst 9604 9634 9605 9639 9644
subst 9604 9605 8980 9633 9645
refl 9587
law 9647
subst 9603 9586 8980 9646 9648
subst 9591 9592 9104 9601 9649
* 9100 1
+ 9640 9595
= 9651 9652
* 9248 1
* 9035 1
+ 9655 59
= 9654 9656
all 9657
spec 80 8979 1975
spec 9658 229 9659
spec 9653 1 9660
subst 9585 9587 9104 9650 9661
refl 9582
law 9663
subst 9584 9577 9104 9662 9664
+ 1 9579
= 9580 9666
refl 9578
law 9668
subst 9667 55 1 2099 9669
subst 9581 9582 9105 9665 9670
* 9101 1
+ 55 9651
= 9672 9673
spec 2114 9097 2115
spec 9674 1 9675
subst 9576 9578 9105 9671 9676
= 8971 64
subst 9678 7498 9098 9325 8974
subst 9573 9574 9105 9677 9679
refl 9570
law 9681
subst 9572 8089 9105 9680 9682
+ 1 8971
= 8977 9684
= 8968 1
= 8968 8263
= 8967 1
= 8967 70
refl 8961
law 9690
subst 9689 7498 9098 9325 9691
subst 9688 9131 8991 9165 9692
refl 8962
law 9694
subst 9687 8961 8991 9693 9695
subst 9686 9019 8984 9053 9696
+ 8962 8089
refl 9698
law 9699
subst 9685 8962 8984 9697 9700
subst 8978 9570 9340 9683 9701
subst 8978 9340 8987 9569 9702
subst 8978 8987 8955 9339 9703
subst 8970 8089 17 8976 9704
subst 8960 8962 228 8966 9705
mp 8956 8957 9706
intro 9707
mp 8953 1975 9708
intro 9709
gen 9710
mp 8947 1975 9711
intro 9712
dne 9713
mp 8944 1975 9714
intro 9715
gen 9716
mp 1178 8939 9717
intro 9718
dne 9719
mp 1192 8933 9720
intro 9721
intro 9722
intro 9723
gen 9724
gen 9725
gen 9726
gen 9727
gen 9728
mp 1202 8926 9729
intro 9730
* 1343 462
+ 122 9732
= 9733 1
* 5 122
* 1 9735
* 1 2289
* 122 122
* 17 9738
* 1 9739
+ 17 2289
+ 5 9741
+ 9740 9742
+ 9737 9743
+ 9736 9744
+ 64 9745
* 5 462
+ 9747 122
* 9748 435
+ 9749 17
= 1 9750
= 9750 1
+ 9740 9741
+ 9737 9753
+ 9736 9754
+ 64 9755
+ 9756 5
* 5 5848
* 122 137
* 5 9759
* 137 137
* 122 9761
* 5 9762
+ 122 9759
+ 9763 9764
+ 9760 9765
+ 9758 9766
+ 2158 9767
+ 9768 17
= 9769 1
+ 9755 5
+ 64 9771
+ 9767 17
+ 2158 9773
= 9774 2166
= 9773 1
+ 9754 5
+ 9736 9777
+ 9766 17
+ 9758 9779
+ 9758 1
= 9780 9781
= 9779 1
+ 9753 5
+ 9737 9784
+ 9765 17
+ 9760 9786
+ 9760 1
= 9787 9788
= 9786 1
+ 9741 5
+ 9740 9791
+ 9764 17
+ 9763 9793
+ 9763 1
= 9794 9795
= 9793 1
+ 5 2289
+ 17 9798
+ 122 25
+ 17 123
= 9800 9801
spec 4339 5 4340
spec 9802 2289 9803
+ 17 2290
+ 9759 17
+ 122 9806
= 9807 123
+ 9759 1
+ 1 9759
= 9809 9810
spec 15 2289 1975
spec 9811 5 9812
refl 9805
law 9814
subst 9808 2290 9798 9813 9815
+ 9764 1
+ 122 9809
= 9817 9818
spec 4358 2289 4359
spec 9819 5 9820
subst 9797 9805 9799 9816 9821
subst 9797 9799 9742 9804 9822
refl 9792
law 9824
subst 9796 9791 9742 9823 9825
+ 9765 1
+ 9763 9817
= 9827 9828
* 229 229
* 137 9830
* 17 9831
+ 9832 5
+ 9833 1
+ 9832 8
= 9834 9835
all 9836
spec 23 9740 1975
spec 9837 9741 9838
spec 9829 5 9839
subst 9790 9792 9743 9826 9840
refl 9785
law 9842
subst 9789 9784 9743 9841 9843
+ 9766 1
+ 9760 9827
= 9845 9846
* 17 8979
+ 9848 5
+ 9849 1
+ 9848 8
= 9850 9851
all 9852
spec 23 9737 1975
spec 9853 9753 9854
spec 9847 5 9855
subst 9783 9785 9744 9844 9856
refl 9778
law 9858
subst 9782 9777 9744 9857 9859
+ 9767 1
+ 9758 9845
= 9861 9862
* 17 1474
+ 9864 5
+ 9865 1
+ 9864 8
= 9866 9867
all 9868
spec 23 9736 1975
spec 9869 9754 9870
spec 9863 5 9871
subst 9776 9778 9745 9860 9872
refl 9772
law 9874
subst 9775 9771 9745 9873 9875
+ 9768 1
+ 2158 9861
= 9877 9878
spec 2294 9755 2295
spec 9879 5 9880
subst 9770 9772 9746 9876 9881
= 9750 42
= 9749 1
+ 9737 17
+ 64 9885
* 9886 4276
+ 9760 122
+ 2158 9888
* 9889 4331
= 9890 1
+ 64 9736
+ 9892 9754
+ 2158 9758
+ 9894 1
+ 2158 9781
= 9895 9896
spec 2294 9736 2295
spec 9897 9754 9898
* 64 4276
* 9885 4276
+ 9900 9901
* 2158 4331
* 9888 4331
+ 9903 9904
= 9905 1
+ 9892 9901
+ 9894 9904
= 9908 9895
= 9904 1
+ 9737 9740
+ 9911 9741
+ 9760 9763
+ 9913 1
+ 9760 9795
= 9914 9915
spec 9853 9740 9854
spec 9916 9741 9917
* 9737 4276
* 17 4276
+ 9919 9920
* 9760 4331
* 122 4331
+ 9922 9923
= 9924 1
+ 9911 9920
+ 9913 9923
= 9927 9914
= 9923 1
+ 2187 2289
* 122 51
+ 9931 9759
= 9932 9810
spec 53 17 1975
refl 9930
law 9935
subst 9933 2187 17 9934 9936
* 122 384
+ 9931 496
= 9938 9939
* 137 8
+ 471 815
= 9941 9942
all 9943
spec 74 17 1975
spec 9944 51 9945
spec 9940 122 9946
subst 9929 9930 9741 9937 9947
refl 9926
law 9949
subst 9928 9920 9741 9948 9950
+ 1 9923
= 9924 9952
= 9922 1
* 9737 51
* 9737 122
+ 9955 9956
* 9760 51
* 9760 137
+ 9958 9959
= 9960 1
+ 9737 9956
+ 9760 9959
= 9963 9788
= 9959 1
* 2289 122
* 1 9966
* 9759 137
* 5 9968
= 9969 59
* 9759 1
* 122 815
= 9971 9972
all 4220
spec 86 17 1975
spec 9974 122 9975
spec 9973 122 9976
refl 9967
law 9978
subst 9970 9966 9739 9977 9979
* 9760 1
* 5 9971
= 9981 9982
spec 85 2289 4207
spec 9983 122 9984
subst 9965 9967 9740 9980 9985
refl 9962
law 9987
subst 9964 9956 9740 9986 9988
+ 1 9959
= 9960 9990
spec 53 9737 1975
refl 9957
law 9993
subst 9991 9955 9737 9992 9994
subst 9961 9962 9911 9989 9995
* 9760 384
+ 9958 9981
= 9997 9998
* 9848 8
* 9848 5
* 9848 1
+ 10001 10002
= 10000 10003
all 10004
spec 74 9737 1975
spec 10005 51 10006
spec 9999 122 10007
subst 9954 9957 9911 9996 10008
refl 9921
law 10010
subst 9953 9919 9911 10009 10011
subst 9925 9926 9912 9951 10012
* 9888 1
+ 9981 496
= 10014 10015
* 9849 1
+ 10002 59
= 10017 10018
all 10019
spec 80 9737 1975
spec 10020 17 10021
spec 10016 4276 10022
subst 9910 9921 9912 10013 10023
subst 9910 9912 9754 9918 10024
refl 9907
law 10026
subst 9909 9901 9754 10025 10027
+ 1 9904
= 9905 10029
= 9903 1
* 64 51
* 64 122
+ 10032 10033
* 2158 51
* 2158 137
+ 10035 10036
= 10037 1
+ 64 10033
+ 2158 10036
= 10040 2166
* 2158 1
* 5 70
= 10042 10043
spec 85 5 4207
spec 10044 122 10045
refl 10039
law 10047
subst 10041 10033 9736 10046 10048
+ 1 10036
= 10037 10050
spec 53 64 1975
refl 10034
law 10053
subst 10051 10032 64 10052 10054
subst 10038 10039 9892 10049 10055
* 2158 384
+ 10035 10042
= 10057 10058
* 2289 8
* 2289 5
* 2289 1
+ 10061 10062
= 10060 10063
all 10064
spec 74 64 1975
spec 10065 51 10066
spec 10059 122 10067
subst 10031 10034 9892 10056 10068
refl 9902
law 10070
subst 10030 9900 9892 10069 10071
subst 9906 9907 9893 10028 10072
* 9889 1
+ 10042 10014
= 10074 10075
* 2290 1
+ 10062 59
= 10077 10078
all 10079
spec 80 64 1975
spec 10080 9885 10081
spec 10076 4276 10082
subst 9891 9902 9893 10073 10083
subst 9891 9893 9756 9899 10084
* 9886 312
* 9889 435
= 10087 10074
= 435 1
spec 9512 51 9513
= 1 4343
= 4343 1
= 9303 203
add0 122
law 10094
refl 4310
law 10096
subst 10093 4036 122 10095 10097
addS 122 0
law 10099
subst 10092 4310 312 10098 10100
refl 4306
law 10102
subst 10091 4306 312 10101 10103
subst 10089 4306 4276 10090 10104
refl 10086
law 10106
subst 10088 312 4276 10105 10107
* 1 435
= 9749 10109
= 9748 1
+ 64 9737
+ 10112 17
+ 2158 9760
+ 10114 1
+ 2158 9788
= 10115 10116
spec 2294 9737 2295
spec 10117 17 10118
= 9748 4302
= 9747 1
* 1 9798
* 5 25
+ 2158 59
= 10123 10124
spec 73 5 9183
spec 10125 2289 10126
= 9747 59
= 462 1
= 462 42
spec 4211 17 4212
refl 356
law 10132
subst 10130 355 2289 10131 10133
subst 10129 2290 9798 9813 10134
refl 1161
law 10136
subst 10128 356 9798 10135 10137
subst 10121 10122 10112 10127 10138
refl 1162
law 10140
subst 10120 1161 10112 10139 10141
subst 10111 10113 9886 10119 10142
refl 1163
law 10144
subst 10110 1162 9886 10143 10145
subst 9884 10086 9887 10108 10146
subst 9884 9887 9756 10085 10147
refl 1164
law 10149
subst 9883 1163 9756 10148 10150
subst 9752 9757 9746 9882 10151
subst 9751 1164 9746 10152 10150
+ 9740 9798
+ 9737 10154
+ 9736 10155
+ 64 10156
+ 17 10157
+ 17 9759
+ 9763 10159
+ 9760 10160
+ 9758 10161
+ 2158 10162
+ 122 10163
= 10164 1
+ 17 10156
+ 64 10166
+ 122 10162
+ 2158 10168
= 10169 2166
= 10168 1
+ 17 10155
+ 9736 10172
+ 122 10161
+ 9758 10174
= 10175 9781
= 10174 1
+ 17 10154
+ 9737 10178
+ 122 10160
+ 9760 10180
= 10181 9788
= 10180 1
+ 9740 9799
+ 122 10159
+ 9763 10185
= 10186 9795
refl 10184
law 10188
subst 10187 9799 9742 9804 10189
+ 122 9795
+ 9763 123
= 10191 10192
spec 4339 9740 4340
spec 10193 9798 10194
subst 10183 10184 9743 10190 10195
refl 10179
law 10197
subst 10182 10178 9743 10196 10198
+ 122 9788
+ 9760 123
= 10200 10201
spec 4339 9737 4340
spec 10202 10154 10203
subst 10177 10179 9744 10199 10204
refl 10173
law 10206
subst 10176 10172 9744 10205 10207
+ 122 9781
+ 9758 123
= 10209 10210
spec 4339 9736 4340
spec 10211 10155 10212
subst 10171 10173 9745 10208 10213
refl 10167
law 10215
subst 10170 10166 9745 10214 10216
+ 122 2166
+ 2158 123
= 10218 10219
spec 4339 64 4340
spec 10220 10156 10221
subst 10165 10167 9746 10217 10222
= 9733 123
= 9732 1
+ 1 1639
+ 51 10226
* 10227 9798
+ 5 4203
+ 51 10229
* 10230 10159
= 10231 1
+ 9736 9911
+ 64 10233
+ 9798 10234
+ 9758 9913
+ 2158 10236
+ 10159 10237
= 10238 1
+ 9740 2289
+ 9737 10240
+ 9736 10241
+ 64 10242
+ 5 10243
+ 9763 9759
+ 9760 10245
+ 9758 10246
+ 2158 10247
+ 17 10248
= 10249 1
+ 5 10242
+ 64 10251
+ 17 10247
+ 2158 10253
= 10254 2166
= 10253 1
+ 5 10241
+ 9736 10257
+ 17 10246
+ 9758 10259
= 10260 9781
= 10259 1
+ 5 10240
+ 9737 10263
+ 17 10245
+ 9760 10265
= 10266 9788
+ 17 9795
+ 9763 25
= 10268 10269
spec 2180 9740 2181
spec 10270 2289 10271
refl 10264
law 10273
subst 10267 10263 10154 10272 10274
+ 17 9788
+ 9760 25
= 10276 10277
spec 2180 9737 2181
spec 10278 10240 10279
subst 10262 10264 10155 10275 10280
refl 10258
law 10282
subst 10261 10257 10155 10281 10283
+ 17 9781
+ 9758 25
= 10285 10286
spec 2180 9736 2181
spec 10287 10241 10288
subst 10256 10258 10156 10284 10289
refl 10252
law 10291
subst 10255 10251 10156 10290 10292
spec 2176 10242 2182
subst 10250 10252 10157 10293 10294
+ 2289 10234
+ 5 10296
+ 9759 10237
+ 17 10298
= 10299 25
= 10298 1
+ 2289 10233
+ 64 10302
+ 9759 10236
+ 2158 10304
= 10305 2166
= 10304 1
+ 2289 9911
+ 9736 10308
+ 9759 9913
+ 9758 10310
= 10311 9781
= 10310 1
+ 2289 9740
+ 9737 10314
+ 9759 9763
+ 9760 10316
= 10317 9788
spec 9811 9740 9812
refl 10315
law 10320
subst 10318 10314 10240 10319 10321
+ 9759 9788
+ 9760 9809
= 10323 10324
+ 8979 8
+ 8979 1
+ 5 10327
= 10326 10328
all 10329
spec 34 2289 1975
spec 10330 9737 10331
spec 10325 9740 10332
subst 10313 10315 10241 10322 10333
refl 10309
law 10335
subst 10312 10308 10241 10334 10336
+ 9759 9781
+ 9758 9809
= 10338 10339
spec 10330 9736 10331
spec 10340 9911 10341
subst 10307 10309 10242 10337 10342
refl 10303
law 10344
subst 10306 10302 10242 10343 10345
+ 9759 2166
+ 2158 9809
= 10347 10348
spec 10330 64 10331
spec 10349 10233 10350
subst 10301 10303 10243 10346 10351
refl 10297
law 10353
subst 10300 10296 10243 10352 10354
+ 10159 1
+ 17 9809
= 10356 10357
spec 2405 2289 2406
spec 10358 10234 10359
subst 10239 10297 10244 10355 10360
subst 10239 10244 10157 10295 10361
* 51 9798
* 10226 9798
+ 10363 10364
* 51 10159
* 10229 10159
+ 10366 10367
= 10368 1
+ 9798 10364
+ 10159 10367
= 10371 10356
= 10367 1
+ 9736 9740
+ 10112 10374
+ 9758 9763
+ 10114 10376
= 10377 1
+ 9737 10374
+ 64 10379
+ 9760 10376
+ 2158 10381
= 10382 2166
+ 9760 9781
+ 9758 9788
= 10384 10385
+ 9848 1
+ 5 10387
= 9851 10388
all 10389
spec 34 9737 1975
spec 10390 9736 10391
spec 10386 9740 10392
refl 10380
law 10394
subst 10383 10379 10233 10393 10395
spec 10117 10374 10118
subst 10378 10380 10234 10396 10397
* 1639 9798
+ 10122 10399
* 5 10159
* 4203 10159
+ 10401 10402
= 10403 1
+ 10112 10399
+ 10114 10402
= 10406 10115
= 10402 1
* 1639 5
* 1639 2289
+ 10409 10410
* 4203 17
* 4203 9759
+ 10412 10413
= 10414 1
+ 9736 10410
+ 9758 10413
= 10417 9781
= 10413 1
* 122 2289
* 1 10420
* 137 9759
* 5 10422
= 10423 59
= 10422 1
* 355 122
* 461 137
= 10427 3241
refl 10426
law 10429
subst 10428 355 2289 10131 10430
= 1 10427
* 461 1
* 137 496
= 10433 10434
spec 4224 17 4225
spec 10435 122 10436
subst 10432 10426 10420 10437 10430
subst 10425 10426 9966 10431 10438
subst 10425 9966 9739 9977 10439
refl 10421
law 10441
subst 10424 10420 9739 10440 10442
spec 4206 2289 4208
subst 10419 10421 9740 10443 10444
refl 10416
law 10446
subst 10418 10410 9740 10445 10447
+ 1 10413
= 10414 10449
= 10412 1
* 1 158
* 5 156
= 10453 59
spec 4211 5 4212
refl 10452
law 10456
subst 10454 158 9735 10455 10457
spec 4206 5 4208
subst 10451 10452 9736 10458 10459
refl 10411
law 10461
subst 10450 10409 9736 10460 10462
subst 10415 10416 10374 10448 10463
* 4203 25
+ 10412 4204
= 10465 10466
* 17 229
* 10468 8
* 10468 5
* 10468 1
+ 10470 10471
= 10469 10472
all 10473
spec 74 1639 1975
spec 10474 5 10475
spec 10467 2289 10476
subst 10408 10411 10374 10464 10477
refl 10405
law 10479
subst 10407 10399 10374 10478 10480
+ 1 10402
= 10403 10482
refl 10400
law 10484
subst 10483 10122 10112 10127 10485
subst 10404 10405 10375 10481 10486
* 10229 1
+ 59 4204
= 10488 10489
spec 79 1639 9209
spec 10490 9798 10491
subst 10373 10400 10375 10487 10492
subst 10373 10375 10234 10398 10493
refl 10370
law 10495
subst 10372 10364 10234 10494 10496
+ 1 10367
= 10368 10498
= 10366 1
* 51 2289
+ 953 10501
* 51 9759
+ 5069 10503
= 10504 1
+ 5 10501
+ 17 10503
= 10507 25
spec 56 2289 1975
refl 10506
law 10510
subst 10508 10501 2289 10509 10511
+ 1 10503
= 10504 10513
spec 56 5 1975
refl 10502
law 10516
subst 10514 953 5 10515 10517
subst 10505 10506 9798 10512 10518
* 51 25
+ 5069 55
= 10520 10521
* 51 8
+ 953 55
= 10523 10524
all 10525
spec 74 51 1975
spec 10526 5 10527
spec 10522 2289 10528
subst 10500 10502 9798 10519 10529
refl 10365
law 10531
subst 10499 10363 9798 10530 10532
subst 10369 10370 10235 10497 10533
* 10230 1
+ 55 10488
= 10535 10536
spec 2114 10226 2115
spec 10537 9798 10538
subst 10232 10365 10235 10534 10539
subst 10232 10235 10157 10362 10540
* 10227 356
* 10230 462
= 10543 10535
refl 10542
law 10545
subst 10544 356 9798 10135 10546
* 1 462
= 9732 10548
= 1343 1
+ 10226 51
+ 10229 51
= 10552 1
+ 51 1639
+ 1 10554
spec 2243 1639 2245
+ 1639 51
+ 1 10557
+ 4203 51
+ 5 10559
= 10560 8
+ 4203 1
+ 1 4203
= 10562 10563
spec 15 1639 1975
spec 10564 51 10565
refl 10558
law 10567
subst 10561 10557 10554 10566 10568
+ 10229 1
+ 5 10562
= 10570 10571
spec 22 1639 2257
spec 10572 51 10573
subst 10553 10558 10555 10569 10574
subst 10553 10555 10227 10556 10575
s 10226
= 1 10552
+ 10226 0
s 10579
+ 10229 0
s 10581
= 10582 203
add0 10226
law 10584
refl 10580
law 10586
subst 10583 10579 10226 10585 10587
addS 10226 0
law 10589
subst 10553 10580 10577 10588 10590
refl 10551
law 10592
subst 10578 10551 10577 10591 10593
= 1343 203
= 442 1
* 4276 1
* 4331 5
= 10598 1
+ 55 496
+ 953 471
= 10601 1
+ 1 496
+ 5 471
= 10604 8
refl 10603
law 10606
subst 10605 496 1639 4213 10607
+ 1 471
= 10601 10609
refl 10600
law 10611
subst 10610 55 1 2099 10612
subst 10602 10603 10226 10608 10613
* 4331 1
+ 55 815
= 10615 10616
spec 2114 122 2115
spec 10617 1 10618
subst 10599 10600 10226 10614 10619
= 442 64
refl 400
law 10622
subst 10621 312 4276 10105 10623
subst 10596 10597 10226 10620 10624
refl 1158
law 10626
subst 10595 400 10226 10625 10627
subst 10550 10577 10551 10594 10628
subst 10550 10551 10227 10576 10629
refl 1159
law 10631
subst 10549 1158 10227 10630 10632
subst 10225 10542 10228 10547 10633
subst 10225 10228 10157 10541 10634
refl 1160
law 10636
subst 10224 1159 10157 10635 10637
subst 9734 10158 9746 10223 10638
subst 9734 9746 1164 10153 10639
gen 10640
gen 10641
gen 10642
gen 10643
mp 1169 9731 10644
intro 10645
imp 294 8499
all 10647
imp 10648 89
all 10649
imp 10650 89
imp 214 10651
all 10652
spec 10652 1 1975
spec 102 1 1975
mp 102 10654 10655
intro 10656
imp 399 8499
all 10658
imp 10659 89
all 10660
imp 10661 89
imp 431 10662
imp 10652 10663
all 10664
imp 551 1148
all 10666
imp 10667 89
all 10668
imp 10669 89
imp 107 10670
ind 10652
* 6 122
s 10673
* 10674 1
* 973 0
s 10676
= 10675 10677
imp 10678 89
all 10679
imp 10680 89
imp 551 10681
all 10682
spec 10668 0 1975
spec 191 1 1975
imp 107 196
imp 971 10686
imp 118 712
imp 317 10688
all 10689
spec 135 203 1975
spec 10690 0 10691
spec 10687 1 10692
mp 551 10693 1975
mp 107 10694 5620
mp 190 10685 10695
intro 10696
dne 10697
intro 10698
gen 10699
mp 10683 10684 10700
intro 10701
intro 10702
mp 10671 10672 10703
spec 8048 5 8049
mp 112 10705 8051
mp 431 10706 1975
mp 214 1975 10707
= 7 435
imp 10709 89
all 10710
imp 10711 89
* 7525 17
s 10713
= 8509 10714
imp 10715 89
all 10716
imp 10717 89
imp 10712 10718
all 10719
imp 10720 89
all 10721
imp 10722 89
* 1107 5
= 10724 8721
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
= 123 122
imp 10731 89
all 10732
imp 10733 89
* 1218 5
= 10735 8732
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 335 10742
imp 8660 10743
imp 7523 10744
imp 749 10745
imp 7091 7573
imp 388 10747
all 10748
* 1362 5
s 8757
= 10750 10751
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 431 10758
imp 7654 10759
imp 10749 10760
imp 7569 10761
all 10762
= 384 226
imp 10764 89
all 10765
imp 10766 89
= 59 1367
imp 10768 89
all 10769
imp 10770 89
imp 1099 10771
imp 388 10772
all 10773
* 1395 5
* 6788 1
s 10776
= 10775 10777
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 431 10784
imp 265 10785
imp 10774 10786
imp 10767 10787
all 10788
all 10789
spec 1123 122 1975
spec 10790 17 10791
spec 10763 17 10792
spec 10746 5 10793
mp 1095 10794 1975
mp 1102 10795 1975
spec 102 17 1975
mp 10734 10796 10797
mp 1417 10798 1975
= 7 437
imp 10800 89
all 10801
imp 10802 89
* 8862 17
s 10804
= 8894 10805
imp 10806 89
all 10807
imp 10808 89
imp 10803 10809
all 10810
imp 10811 89
all 10812
imp 10813 89
= 7 1466
imp 10815 89
all 10816
imp 10817 89
* 7798 1
* 7829 17
s 10820
= 10819 10821
imp 10822 89
all 10823
imp 10824 89
imp 10818 10825
all 10826
imp 10827 89
all 10828
imp 10829 89
* 137 10805
+ 10831 17
* 8862 10832
s 10833
= 8894 10834
imp 10835 89
all 10836
imp 10837 89
imp 10803 10838
all 10839
* 17 8721
+ 10841 1
spec 10828 10842 1975
* 1395 1
= 10844 5
imp 10845 89
all 10846
imp 10847 89
s 8971
* 8558 10849
* 122 10849
+ 10851 5
* 7525 10852
s 10853
= 1 10834
* 8862 1
s 10856
* 137 10857
+ 10858 1
* 8862 10859
s 10860
* 8864 10857
= 10861 10862
* 7829 1
s 10864
* 5 10865
+ 10866 1
* 7829 10867
s 10868
* 7829 5
s 10870
* 10871 10865
= 10869 10872
all 10873
spec 1133 7525 1975
spec 10874 122 10875
spec 10863 5 10876
refl 10854
law 10878
subst 10855 10854 10850 10877 10879
= 1 137
imp 10881 89
* 8864 10805
= 8894 10883
imp 10884 89
all 10885
imp 10886 89
* 7829 229
s 10888
= 10844 10889
imp 10890 89
all 10891
imp 10892 89
* 10889 5
= 10844 10894
imp 10895 89
all 10896
imp 10897 89
imp 10893 10898
= 8814 17
imp 10900 89
all 10901
imp 10902 89
= 8814 69
imp 10904 89
all 10905
imp 10906 89
imp 10903 10907
all 10908
* 203 228
s 10910
spec 1026 10911 1975
spec 10909 8558 10912
spec 10899 10849 10913
= 10819 10889
imp 10915 89
all 10916
imp 10917 89
imp 8891 10918
spec 10919 1 1975
spec 220 1 1975
spec 219 137 10921
spec 1029 1 1975
spec 1028 137 10923
mp 10803 10924 1975
mp 6935 10922 10925
mp 10882 10926 1975
mp 470 10920 10927
mp 8898 10914 10928
mp 10887 1975 10929
intro 10930
* 7829 122
s 10932
* 10889 10933
= 10819 10934
imp 10935 89
all 10936
imp 10937 89
subst 3146 1 137 1975 3148
* 1466 1367
s 10940
* 10941 1
= 10942 5
imp 10943 89
all 10944
imp 10945 89
* 10849 8558
= 1 10883
* 8864 1
* 1 8864
= 10949 10950
spec 66 8558 1975
spec 10951 10849 10952
refl 10850
law 10954
subst 10948 10850 10947 10953 10955
* 6758 1
= 10957 10805
imp 10958 89
all 10959
imp 10960 89
= 10942 10933
imp 10962 89
all 10963
imp 10964 89
* 10933 5
= 10942 10966
imp 10967 89
all 10968
imp 10969 89
imp 10965 10970
* 2836 1400
s 10972
* 10973 1
= 10974 17
imp 10975 89
all 10976
imp 10977 89
= 10974 69
imp 10979 89
all 10980
imp 10981 89
imp 10978 10982
all 10983
spec 1026 6729 1975
spec 10984 10849 10985
spec 10971 8558 10986
* 6729 17
= 10988 10849
spec 10959 17 1975
mp 10989 10990 1975
intro 10991
mp 10961 10987 10992
subst 10946 10947 10850 10956 10993
subst 10938 137 1 10939 10994
mp 10887 1975 10995
intro 10996
mp 10882 10931 10997
intro 10998
dne 10999
subst 10848 10850 10854 10880 11000
intro 11001
gen 11002
mp 10840 10843 11003
intro 11004
mp 10830 1975 11005
intro 11006
gen 11007
mp 10727 1975 11008
intro 11009
dne 11010
mp 10814 1975 11011
intro 11012
gen 11013
mp 10730 10799 11014
intro 11015
dne 11016
mp 10723 1975 11017
intro 11018
gen 11019
mp 10650 10708 11020
intro 11021
dne 11022
intro 11023
intro 11024
gen 11025
mp 10665 10704 11026
mp 10653 10657 11027
intro 11028
intro 11029
gen 11030
gen 11031
mp 1157 10646 11032
intro 11033
* 17 736
+ 11035 5
* 122 11036
s 11037
= 11038 1
* 17 17
* 5 11040
* 1 11041
+ 2198 2158
+ 11042 11043
+ 51 11044
s 355
* 11046 736
= 1 11047
= 11047 1
+ 51 2158
+ 51 2198
* 11050 11051
+ 51 2289
+ 51 9735
* 11053 11054
= 11055 1
+ 11042 2158
+ 11051 11057
* 5 9739
+ 11059 2289
+ 11054 11060
= 11061 1
+ 2198 11057
+ 51 11063
+ 9735 11060
+ 51 11065
= 11066 384
+ 11059 1
+ 9735 11068
+ 9735 1
+ 11059 11070
= 11069 11071
+ 5848 8
+ 5848 1
+ 5 11074
= 11073 11075
all 11076
spec 34 2198 1975
spec 11077 11042 11078
spec 11072 2158 11079
refl 11064
law 11081
subst 11067 11063 11044 11080 11082
+ 11054 1
+ 51 11070
= 11084 11085
spec 2419 2198 2420
spec 11086 11057 11087
subst 11062 11064 11045 11083 11088
* 51 11051
* 2158 11051
+ 11090 11091
* 51 11054
* 2289 11054
+ 11093 11094
= 11095 1
+ 11051 11091
+ 11054 11094
= 11098 11084
= 11094 1
+ 2158 11042
+ 2289 1
+ 1 2289
= 11102 11103
spec 15 2158 1975
spec 11104 11042 11105
* 2158 2198
+ 10035 11107
* 2289 51
* 2289 9735
+ 11109 11110
= 11111 1
+ 2158 11107
+ 2289 11110
= 11114 11102
= 11110 1
* 1 11040
* 5 11117
* 5 9738
* 17 11119
= 11120 1
* 64 11040
spec 10044 11040 10045
* 59 11040
* 69 9738
* 1 9738
= 11125 11126
refl 11124
law 11128
subst 11127 59 64 2201 11129
= 1 11125
* 158 1
* 122 59
= 11132 11133
all 11134
spec 86 5 1975
spec 11135 1 11136
spec 84 11040 11137
subst 11131 11124 11118 11138 11129
subst 11121 11124 11122 11130 11139
subst 11121 11122 11042 11123 11140
* 17 2198
* 5 11142
* 122 9735
* 17 11144
= 11145 70
= 11144 1
* 2198 17
* 9735 1
* 5 496
= 11149 11150
spec 85 17 4207
spec 11151 17 11152
* 70 17
* 158 122
= 11155 1639
= 496 1639
spec 66 17 1975
spec 11157 1 11158
refl 11154
law 11160
subst 11156 70 2198 11159 11161
= 1 11155
spec 9974 1 9975
spec 11134 17 11164
subst 11163 11154 11142 11165 11161
subst 11147 11154 11148 11162 11166
subst 11147 11148 11117 11153 11167
refl 11143
law 11169
subst 11146 11142 11117 11168 11170
* 17 496
= 10062 11172
spec 11135 17 11136
spec 11173 2198 11174
subst 11116 11143 11118 11171 11175
subst 11116 11118 11042 11141 11176
refl 11113
law 11178
subst 11115 11107 11042 11177 11179
+ 1 11110
= 11111 11181
spec 53 2158 1975
refl 11108
law 11184
subst 11182 10035 2158 11183 11185
subst 11112 11113 11101 11180 11186
* 2289 384
+ 11109 10062
= 11188 11189
* 9759 8
* 9759 5
+ 11192 9971
= 11191 11193
all 11194
spec 74 2158 1975
spec 11195 51 11196
spec 11190 2198 11197
subst 11100 11108 11101 11187 11198
subst 11100 11101 11057 11106 11199
refl 11097
law 11201
subst 11099 11091 11057 11200 11202
+ 1 11094
= 11095 11204
= 11093 1
* 51 51
* 51 2198
+ 11207 11208
* 51 9735
+ 11207 11210
= 11211 1
+ 51 11208
+ 51 11210
= 11214 384
spec 56 2198 1975
refl 11213
law 11217
subst 11215 11208 2198 11216 11218
+ 1 11210
= 11211 11220
spec 56 51 1975
refl 11209
law 11223
subst 11221 11207 51 11222 11224
subst 11212 11213 11051 11219 11225
* 51 384
+ 11207 55
= 11227 11228
spec 10526 51 10527
spec 11229 2198 11230
subst 11206 11209 11051 11226 11231
refl 11092
law 11233
subst 11205 11090 11051 11232 11234
subst 11096 11097 11058 11203 11235
* 11053 1
+ 55 10062
= 11237 11238
spec 2114 2158 2115
spec 11239 11051 11240
subst 11056 11092 11058 11236 11241
subst 11056 11058 11045 11089 11242
* 11050 1125
* 11053 736
= 11245 11237
= 736 1
+ 2198 51
+ 1 9735
= 11070 11249
spec 15 2198 1975
spec 11250 51 11251
s 2198
+ 9735 51
= 1 11254
= 11254 1
+ 2198 0
s 11257
+ 9735 0
s 11259
= 11260 203
add0 2198
law 11262
refl 11258
law 11264
subst 11261 11257 2198 11263 11265
addS 2198 0
law 11267
subst 11256 11258 11253 11266 11268
refl 11248
law 11270
subst 11255 11248 11253 11269 11271
= 736 203
refl 1125
law 11274
subst 11273 70 2198 11159 11275
subst 11247 11253 11248 11272 11276
subst 11247 11248 11051 11252 11277
refl 11244
law 11279
subst 11246 1125 11051 11278 11280
* 1 736
= 11047 11282
= 11046 1
+ 2158 51
spec 11104 51 11105
s 2158
+ 2289 51
= 1 11288
= 11288 1
+ 2158 0
s 11291
+ 2289 0
s 11293
= 11294 203
add0 2158
law 11296
refl 11292
law 11298
subst 11295 11291 2158 11297 11299
addS 2158 0
law 11301
subst 11290 11292 11287 11300 11302
refl 11285
law 11304
subst 11289 11285 11287 11303 11305
= 11046 203
spec 11157 5 11158
refl 725
law 11309
subst 11307 69 2158 11308 11310
subst 11284 11287 11285 11306 11311
subst 11284 11285 11050 11286 11312
refl 1130
law 11314
subst 11283 725 11050 11313 11315
subst 11049 11244 11052 11281 11316
subst 11049 11052 11045 11243 11317
subst 11048 1130 11045 11318 11315
+ 11044 51
+ 9735 2289
+ 11059 11321
+ 11322 51
= 11323 1
+ 51 11043
+ 11042 11325
+ 11059 384
+ 51 11068
= 11327 11328
* 17 9762
+ 11330 8
+ 11330 1
+ 5 11332
= 11331 11333
all 11334
spec 34 11042 1975
spec 11335 51 11336
spec 11329 11043 11337
+ 11043 51
+ 11042 11339
+ 11321 51
+ 11059 11341
= 11342 11068
= 11341 1
+ 2198 11050
+ 9735 384
= 11346 11085
spec 11077 51 11078
spec 11347 2158 11348
+ 2198 11285
+ 9735 11288
= 11351 11070
refl 11350
law 11353
subst 11352 11285 11050 11286 11354
+ 11321 1
+ 9735 11102
= 11356 11357
+ 5848 5
+ 11359 1
= 11360 11073
all 11361
spec 23 2198 1975
spec 11362 2158 11363
spec 11358 51 11364
subst 11344 11350 11345 11355 11365
subst 11344 11345 11325 11349 11366
refl 11340
law 11368
subst 11343 11339 11325 11367 11369
+ 11322 1
+ 11059 11356
= 11371 11372
+ 11330 5
+ 11374 1
= 11375 11331
all 11376
spec 23 11042 1975
spec 11377 11043 11378
spec 11373 51 11379
subst 11324 11340 11326 11370 11380
subst 11324 11326 11045 11338 11381
s 11044
= 1 11323
+ 11044 0
s 11385
+ 11322 0
s 11387
= 11388 203
add0 11044
law 11390
refl 11386
law 11392
subst 11389 11385 11044 11391 11393
addS 11044 0
law 11395
subst 11324 11386 11383 11394 11396
refl 11320
law 11398
subst 11384 11320 11383 11397 11399
= 11038 203
= 11037 1
* 1 2158
+ 11403 5
+ 1 11404
* 17 11405
* 5 2289
+ 11407 17
+ 5 11408
* 122 11409
= 11410 1
* 17 11404
+ 70 11412
* 122 11408
+ 158 11414
= 11415 1
+ 2198 11412
+ 9735 11414
= 11418 11070
= 11414 1
* 17 11403
+ 11421 69
* 122 11407
+ 11423 355
= 11424 1
+ 11042 69
+ 11059 355
= 11427 11068
refl 11426
law 11429
subst 11428 69 2158 11308 11430
+ 1 355
= 11424 11432
= 11423 1
* 17 2158
* 1 11435
* 5 10420
= 11437 59
= 10420 1
* 2158 17
spec 11173 17 11174
* 69 17
= 10426 1639
refl 11442
law 11444
subst 11443 69 2158 11308 11445
= 1 10426
* 355 1
* 122 70
= 11448 11449
spec 9974 5 9975
spec 11450 17 11451
subst 11447 11442 11435 11452 11445
subst 11439 11442 11440 11446 11453
subst 11439 11440 11041 11441 11454
refl 11436
law 11456
subst 11438 11435 11041 11455 11457
* 2198 2158
spec 11151 2158 11152
* 70 2158
* 158 2289
= 11462 9737
refl 11461
law 11464
subst 11463 70 2198 11159 11465
= 1 11462
spec 11134 2158 11164
subst 11467 11461 11421 11468 11465
subst 11434 11461 11459 11466 11469
subst 11434 11459 11436 11460 11470
subst 11434 11436 11042 11458 11471
refl 11422
law 11473
subst 11433 11421 11042 11472 11474
subst 11425 11426 11057 11431 11475
+ 11407 1
* 122 11477
+ 11423 496
= 11478 11479
spec 9944 11403 9945
spec 11480 5 11481
subst 11420 11422 11057 11476 11482
refl 11417
law 11484
subst 11419 11412 11057 11483 11485
+ 1 11414
= 11415 11487
refl 11413
law 11489
subst 11488 70 2198 11159 11490
subst 11416 11417 11063 11486 11491
spec 9944 1 9945
spec 2213 11404 11493
subst 11411 11413 11063 11492 11494
subst 11411 11063 11044 11080 11495
= 11037 496
= 11036 1
+ 11404 1
+ 11408 5
= 11500 1
+ 11403 13
+ 11407 8
+ 5 11477
= 11503 11504
* 17 9759
+ 11506 8
+ 11506 1
+ 5 11508
= 11507 11509
all 11510
spec 34 11403 1975
spec 11511 1 11512
spec 11505 5 11513
+ 11403 8
+ 11407 18
= 11516 11477
refl 11515
law 11518
subst 11517 8 13 2387 11519
+ 11408 1
+ 11407 25
= 11521 11522
+ 11506 5
+ 11524 1
= 11525 11507
all 11526
spec 23 11403 1975
spec 11527 5 11528
spec 11523 1 11529
subst 11501 11515 11502 11520 11530
subst 11501 11502 11405 11514 11531
= 11036 13
= 11035 1
* 5 11051
* 17 11054
= 11536 1
+ 5 11403
spec 2168 11403 2169
* 5 2198
+ 2185 11540
* 17 9735
+ 2187 11542
= 11543 1
+ 5 11540
+ 17 11542
= 11546 25
= 11542 1
* 64 17
spec 10044 17 10045
* 59 17
* 69 122
= 11552 1639
refl 11551
law 11554
subst 11553 59 64 2201 11555
= 1 11552
spec 84 17 11137
subst 11557 11551 11540 11558 11555
subst 11548 11551 11549 11556 11559
subst 11548 11549 11403 11550 11560
refl 11545
law 11562
subst 11547 11540 11403 11561 11563
+ 1 11542
= 11543 11565
refl 11541
law 11567
subst 11566 2185 5 2223 11568
subst 11544 11545 11538 11564 11569
spec 2230 2198 2231
subst 11537 11541 11538 11570 11571
subst 11537 11538 11404 11539 11572
= 11035 70
refl 1126
law 11575
subst 11574 1125 11051 11278 11576
subst 11534 11535 11404 11573 11577
refl 1127
law 11579
subst 11533 1126 11404 11578 11580
subst 11498 11499 11405 11532 11581
refl 1128
law 11583
subst 11497 1127 11405 11582 11584
subst 11402 11406 11044 11496 11585
refl 1129
law 11587
subst 11401 1128 11044 11586 11588
subst 11039 11383 11320 11400 11589
subst 11039 11320 11045 11382 11590
subst 11039 11045 1130 11319 11591
gen 11592
gen 11593
gen 11594
mp 1134 11034 11595
intro 11596
* 6099 5
* 6729 1
s 11599
= 11598 11600
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
= 58 229
imp 11608 89
all 11609
spec 7522 203 1975
spec 394 1 1975
mp 394 11611 11612
= 123 137
imp 11614 89
all 11615
imp 11616 89
imp 1313 196
imp 354 11618
spec 10690 17 10691
spec 11619 122 11620
+ 203 5
= 11622 17
spec 292 5 1975
+ 6 17
= 11625 1
+ 178 5
= 1 11627
= 11627 1
+ 4274 5
= 11630 1
+ 51 18
= 11632 384
refl 2242
law 11634
subst 11633 8 13 2387 11635
+ 4274 1
= 11637 2367
spec 2419 5 2420
spec 11638 1 11639
subst 11631 2242 2469 11636 11640
= 11627 13
= 178 1
= 1 2437
= 2437 1
= 4309 203
add0 5
law 11647
refl 2779
law 11649
subst 11646 275 5 11648 11650
addS 5 0
law 11652
subst 11645 2779 6 11651 11653
refl 490
law 11655
subst 11644 490 6 11654 11656
subst 11643 490 2110 2440 11657
refl 7
law 11659
subst 11642 6 2110 11658 11660
subst 11629 2417 2469 11641 11661
subst 11628 7 2469 11662 11660
+ 384 5
spec 2418 5 2768
= 11625 42
refl 11622
law 11667
subst 11666 203 384 2792 11668
subst 11626 11664 2469 11665 11669
subst 11626 2469 7 11663 11670
subst 11626 7 17 1975 11671
mp 11623 11624 11672
intro 11673
mp 294 11621 11674
mp 11617 11675 1975
mp 335 11613 11676
* 7676 5
s 10957
= 11678 11679
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
* 6099 1
* 6098 6098
* 6098 11688
s 11689
= 11687 11690
imp 11691 89
all 11692
= 384 6098
imp 11694 89
all 11695
imp 11696 89
spec 1083 1103 1975
= 384 442
imp 11699 89
all 11700
imp 11701 89
imp 388 11702
imp 8668 11703
spec 703 178 1975
spec 11704 229 11705
mp 8664 11706 8699
mp 7569 11707 1975
mp 11697 11698 11708
* 437 1367
s 11710
* 11711 5
s 10942
= 11712 11713
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
* 435 17
* 435 7675
* 11721 11722
+ 11723 5
* 7676 11724
= 11725 11679
imp 11726 89
all 11727
imp 11728 89
* 312 6098
* 3545 11730
+ 11731 1
spec 11718 11732 1975
* 6099 11732
* 6729 11731
s 11735
= 11734 11736
spec 11727 11731 1975
= 11725 1
* 6099 11731
+ 11740 11687
* 7676 11723
+ 11742 11678
= 11743 1
+ 11740 11690
* 7675 7675
* 7675 11746
s 11747
+ 11742 11748
= 11749 1
* 1217 11731
s 11751
+ 11740 11752
* 6667 11723
s 11754
+ 11742 11755
= 11756 1
+ 6099 1217
* 11758 11731
s 11759
+ 7676 6667
* 11761 11723
s 11762
* 1 11723
s 11764
= 11763 11765
= 1 6758
= 6758 1
+ 312 178
* 11769 228
s 11770
+ 435 312
* 11772 226
s 11773
= 11774 1
+ 6098 1217
s 11776
= 1 11761
+ 7676 1
+ 7675 1
s 11780
= 11779 11781
spec 11 6098 1975
spec 11782 1217 11783
refl 11758
law 11785
subst 11778 11758 11777 11784 11786
= 11774 203
* 11772 1
+ 445 400
= 11789 11790
+ 437 5
* 11792 1
+ 8277 59
= 11793 11794
all 11795
spec 80 312 1975
spec 11796 178 11797
spec 11791 228 11798
refl 11771
law 11800
subst 11788 11770 11776 11799 11801
subst 11775 11777 11758 11787 11802
s 4099
= 6758 11804
+ 312 17
s 11806
= 1 11772
addS 312 17
law 11809
refl 11769
law 11811
subst 11808 11769 11807 11810 11812
= 437 203
+ 435 122
= 1 11815
refl 11806
law 11817
subst 11816 11806 137 1975 11818
refl 435
law 11820
subst 11814 137 11806 11819 11821
subst 9299 11807 11769 11813 11822
refl 6729
law 11824
subst 11805 435 11769 11823 11825
subst 11768 11771 11758 11803 11826
subst 11767 6729 11758 11827 11825
refl 11760
law 11829
subst 11766 11758 6729 11828 11830
+ 11740 11751
s 11832
+ 11742 11754
s 11834
= 11835 203
= 1 11762
* 11761 1
* 7676 1
* 6667 1
+ 11839 11840
= 11838 11841
+ 11711 5
* 11843 1
* 11711 1
+ 11845 59
= 11844 11846
all 11847
spec 80 6099 1975
spec 11848 1217 11849
spec 11842 11731 11850
refl 11759
law 11852
subst 11837 11759 11832 11851 11853
refl 11833
law 11855
subst 11836 11832 11759 11854 11856
addS 11740 11751
law 11858
subst 11757 11833 11760 11857 11859
subst 11757 11760 11736 11831 11860
+ 11742 203
= 11749 11862
= 1 11754
= 11754 1
* 178 3545
* 228 11730
* 11866 11867
* 226 11722
* 1 11869
= 11870 11747
* 312 11721
= 1 11872
= 11872 1
* 178 5
* 312 11875
* 312 17
* 435 11877
= 11878 445
refl 11876
law 11880
subst 11879 11875 228 1975 11881
+ 11407 9735
+ 2158 11883
+ 5 11884
= 1 11878
= 11878 1
+ 5 2158
* 4276 11888
* 4331 9741
= 11890 1
+ 11888 11883
+ 9741 1
+ 17 11102
= 11893 11894
spec 2405 2158 2406
spec 11895 11883 11896
* 51 11888
* 122 11888
+ 11898 11899
* 51 9741
* 137 9741
+ 11901 11902
= 11903 1
+ 11888 11899
+ 9741 11902
= 11906 11893
= 11902 1
+ 9735 11407
+ 1 5848
= 11074 11910
spec 15 9735 1975
spec 11911 11407 11912
* 122 2158
+ 158 11914
* 137 2289
+ 156 11916
= 11917 1
+ 9735 11914
+ 5848 11916
= 11920 11074
= 11916 1
* 5 355
* 17 461
= 11924 70
refl 11923
law 11926
subst 11925 355 2289 10131 11927
* 9735 17
* 5848 1
* 17 815
= 11930 11931
spec 11135 122 11136
spec 11932 17 11933
* 158 17
* 156 122
= 11936 1639
refl 11935
law 11938
subst 11937 158 9735 10455 11939
= 1 11936
* 156 1
* 137 70
= 11942 11943
spec 4224 5 4225
spec 11944 17 11945
subst 11941 11935 11914 11946 11939
subst 11922 11935 11929 11940 11947
subst 11922 11929 11923 11934 11948
subst 11922 11923 11407 11928 11949
refl 11919
law 11951
subst 11921 11914 11407 11950 11952
+ 1 11916
= 11917 11954
refl 11915
law 11956
subst 11955 158 9735 10455 11957
subst 11918 11919 11909 11953 11958
* 137 25
+ 156 815
= 11960 11961
* 229 8
+ 781 783
= 11963 11964
all 11965
spec 74 122 1975
spec 11966 5 11967
spec 11962 2158 11968
subst 11908 11915 11909 11959 11969
subst 11908 11909 11883 11913 11970
refl 11905
law 11972
subst 11907 11899 11883 11971 11973
+ 1 11902
= 11903 11975
= 11901 1
* 51 2158
+ 953 11978
+ 5069 10501
= 11980 1
+ 5 11978
+ 17 10501
= 11983 25
spec 56 2158 1975
refl 11982
law 11986
subst 11984 11978 2158 11985 11987
+ 1 10501
= 11980 11989
refl 11979
law 11991
subst 11990 953 5 10515 11992
subst 11981 11982 11888 11988 11993
spec 10522 2158 10528
subst 11977 11979 11888 11994 11995
refl 11900
law 11997
subst 11976 11898 11888 11996 11998
subst 11904 11905 11892 11974 11999
spec 10617 11888 10618
subst 11891 11900 11892 12000 12001
subst 11891 11892 11885 11897 12002
* 4276 11875
* 4331 11877
= 12005 10615
= 11877 1
* 4274 5
* 4276 17
= 12009 1
+ 953 69
+ 5069 355
= 12012 1
+ 5 69
+ 17 355
= 12015 25
refl 12014
law 12017
subst 12016 69 2158 11308 12018
= 12012 11432
refl 12011
law 12021
subst 12020 953 5 10515 12022
subst 12013 12014 11888 12019 12023
= 10597 10600
spec 2114 17 2115
spec 12025 5 12026
subst 12010 12011 11888 12024 12027
= 11877 2198
refl 11875
law 12030
subst 12029 178 4274 4321 12031
subst 12007 12008 11888 12028 12032
refl 12004
law 12034
subst 12006 11875 11888 12033 12035
* 1 11877
= 11878 12037
subst 12038 312 4276 10105 11881
subst 11887 12004 11889 12036 12039
subst 11887 11889 11885 12003 12040
subst 11886 11876 11885 12041 11881
+ 5 9735
* 4274 12043
+ 17 5848
* 4276 12045
= 12046 1
+ 2158 11407
+ 12043 12048
+ 2289 11506
+ 12045 12050
= 12051 1
+ 9735 12048
+ 5 12053
+ 5848 12050
+ 17 12055
= 12056 25
= 12055 1
+ 2158 11909
+ 5848 11506
+ 2289 12060
= 12061 11102
refl 12059
law 12063
subst 12062 11909 11883 11913 12064
+ 5848 11102
+ 2289 11074
= 12066 12067
+ 1474 8
+ 1474 1
+ 5 12070
= 12069 12071
all 12072
spec 34 9735 1975
spec 12073 2158 12074
spec 12068 11407 12075
subst 12058 12059 11884 12065 12076
refl 12054
law 12078
subst 12057 12053 11884 12077 12079
+ 12045 1
+ 17 11074
= 12081 12082
spec 2405 9735 2406
spec 12083 12048 12084
subst 12052 12054 11885 12080 12085
* 51 12043
* 17 12043
+ 12087 12088
* 51 12045
* 122 12045
+ 12090 12091
= 12092 1
+ 12043 12088
+ 12045 12091
= 12095 12081
= 12091 1
+ 69 11542
* 122 5848
+ 355 12099
= 12100 1
+ 2158 11542
+ 2289 12099
= 12103 11102
= 12099 1
* 2158 122
spec 11173 122 11174
* 355 137
= 12108 3241
refl 11552
law 12110
subst 12109 69 2158 11308 12111
= 1 12108
spec 11450 122 11451
subst 12113 11552 11542 12114 12111
subst 12105 11552 12106 12112 12115
subst 12105 12106 11407 12107 12116
refl 12102
law 12118
subst 12104 11542 11407 12117 12119
+ 1 12099
= 12100 12121
refl 12098
law 12123
subst 12122 69 2158 11308 12124
subst 12101 12102 12048 12120 12125
* 122 25
+ 355 496
= 12127 12128
spec 9944 5 9945
spec 12129 9735 12130
subst 12097 12098 12048 12126 12131
refl 12094
law 12133
subst 12096 12088 12048 12132 12134
+ 1 12091
= 12092 12136
= 12090 1
+ 953 11210
* 51 5848
+ 5069 12140
= 12141 1
+ 5 11210
+ 17 12140
= 12144 25
spec 56 9735 1975
refl 12143
law 12147
subst 12145 11210 9735 12146 12148
+ 1 12140
= 12141 12150
refl 12139
law 12152
subst 12151 953 5 10515 12153
subst 12142 12143 12043 12149 12154
spec 10522 9735 10528
subst 12138 12139 12043 12155 12156
refl 12089
law 12158
subst 12137 12087 12043 12157 12159
subst 12093 12094 12049 12135 12160
spec 12025 12043 12026
subst 12047 12089 12049 12161 12162
subst 12047 12049 11885 12086 12163
* 4274 3545
* 4276 11721
= 12166 10597
= 11721 1
* 4276 5
* 4331 17
= 12170 1
+ 953 158
+ 5069 156
= 12173 1
+ 5 158
+ 17 156
= 12176 25
refl 12175
law 12178
subst 12177 158 9735 10455 12179
+ 1 156
= 12173 12181
refl 12172
law 12183
subst 12182 953 5 10515 12184
subst 12174 12175 12043 12180 12185
spec 10617 5 10618
subst 12171 12172 12043 12186 12187
= 11721 2198
refl 3545
law 12190
subst 12189 312 4276 10105 12191
subst 12168 12169 12043 12188 12192
refl 12165
law 12194
subst 12167 3545 12043 12193 12195
* 1 11721
= 11872 12197
refl 11866
law 12199
subst 12198 178 4274 4321 12200
subst 11874 12165 12044 12196 12201
subst 11874 12044 11885 12164 12202
subst 11874 11885 11876 12042 12203
subst 11874 11876 6098 11882 12204
subst 11873 11866 6098 12205 12200
* 7675 1
= 12207 11747
= 1 11869
= 11869 1
* 228 312
* 12211 6098
* 226 435
* 12213 7675
* 1 7675
= 12214 12215
* 226 1
= 12217 4099
spec 66 228 1975
spec 12218 312 12219
refl 12212
law 12221
subst 12216 12211 6098 12220 12222
= 1 12214
* 12213 1
* 226 445
= 12225 12226
* 1367 5
* 12228 1
* 1367 59
= 12229 12230
all 12231
spec 86 228 1975
spec 12232 312 12233
spec 12227 6098 12234
subst 12224 12212 11867 12235 12222
subst 12210 12212 11688 12223 12236
refl 11867
law 12238
subst 12209 11867 11688 12237 12239
refl 11689
law 12241
subst 12208 11688 11867 12240 12242
subst 11871 6098 11866 12206 12243
* 11721 1
* 6667 12245
* 11872 12217
= 12246 12247
* 6713 59
* 1367 1
* 442 12250
= 12249 12251
all 12252
* 4983 59
* 1612 70
= 12254 12255
all 12256
all 12257
spec 1090 178 1975
spec 12258 228 12259
spec 12253 3545 12260
spec 12248 11730 12261
subst 11865 11868 11689 12244 12262
refl 11751
law 12264
subst 11864 11751 11689 12263 12265
refl 11745
law 12267
subst 11863 11689 11751 12266 12268
subst 11750 11753 11736 11861 12269
+ 11742 1
= 11743 12271
refl 11741
law 12273
subst 12272 11687 11690 1975 12274
subst 11744 11745 11736 12270 12275
+ 11723 1
* 7676 12277
+ 11742 11839
= 12278 12279
* 11711 8
+ 11712 11845
= 12281 12282
all 12283
spec 74 6099 1975
spec 12284 11731 12285
spec 12280 1 12286
subst 11739 11741 11736 12276 12287
mp 11737 11738 12288
intro 12289
mp 11729 11733 12290
intro 12291
mp 11720 1975 12292
intro 12293
gen 12294
mp 11693 11709 12295
intro 12296
dne 12297
mp 11686 1975 12298
intro 12299
gen 12300
mp 11610 11677 12301
intro 12302
dne 12303
mp 11607 1975 12304
intro 12305
gen 12306
mp 430 1975 12307
intro 12308
dne 12309
intro 12310
intro 12311
intro 12312
intro 12313
gen 12314
gen 12315
gen 12316
gen 12317
mp 1124 11597 12318
intro 12319
* 461 69
= 12321 1
* 122 83
* 122 69
* 137 12324
= 12325 1
* 122 10043
* 156 158
= 1 12328
spec 11944 70 11945
refl 1086
law 12331
subst 12329 1086 12327 12330 12332
= 12325 815
= 12324 1
* 17 158
= 1 12336
= 12336 1
= 12336 70
refl 10043
law 12340
subst 12339 70 2198 11159 12341
subst 12338 11540 11403 11561 12342
subst 12337 10043 11403 12343 12341
* 17 64
= 11914 1
* 1 69
= 11923 59
refl 12347
law 12349
subst 12348 69 2158 11308 12350
* 2198 5
spec 11151 5 11152
* 70 5
= 11935 2198
refl 12354
law 12356
subst 12355 70 2198 11159 12357
= 1 11935
spec 11134 5 11164
subst 12359 12354 12345 12360 12357
subst 12346 12354 12352 12358 12361
subst 12346 12352 12347 12353 12362
subst 12346 12347 11403 12351 12363
= 12324 496
refl 83
law 12366
subst 12365 59 64 2201 12367
subst 12335 12345 11403 12364 12368
subst 12335 11403 10043 12344 12369
refl 12323
law 12371
subst 12334 83 10043 12370 12372
subst 12326 12327 1086 12333 12373
spec 10435 59 10436
subst 12322 12323 1086 12374 12375
gen 12376
gen 12377
gen 12378
gen 12379
mp 1091 12320 12380
intro 12381
spec 389 1 1975
mp 388 12383 1975
* 178 1
* 17 11040
s 12386
= 12385 12387
imp 12388 89
all 12389
imp 12390 89
s 59
* 6 12392
= 12393 1078
spec 12389 12392 1975
s 64
* 203 12396
* 1 1
* 1 12398
s 12399
= 12397 12400
subst 3292 5 203 1975 3300
* 6 5
s 12403
* 6344 12404
= 12405 1
+ 12398 12399
+ 12398 12407
+ 12398 12408
+ 1 12409
+ 1 12410
+ 1 12411
+ 51 12412
+ 51 12413
* 203 203
* 203 12415
s 12416
* 6 6
* 6 12418
s 12419
= 1 12420
= 12420 1
+ 12413 51
+ 1076 1077
+ 1076 12424
+ 1076 12425
+ 5 12426
+ 5 12427
+ 5 12428
+ 51 12429
+ 12430 51
= 12431 1
+ 12412 51
+ 51 12433
+ 12429 51
+ 51 12435
= 12436 384
= 12435 1
+ 51 12411
+ 1 12439
spec 2243 12411 2245
+ 12411 51
+ 1 12442
+ 12428 51
+ 5 12444
= 12445 8
= 12444 1
+ 51 12410
+ 1 12448
spec 2243 12410 2245
+ 12410 51
+ 1 12451
+ 12427 51
+ 5 12453
= 12454 8
= 12453 1
+ 51 12409
+ 1 12457
spec 2243 12409 2245
+ 12409 51
+ 1 12460
+ 12426 51
+ 5 12462
= 12463 8
= 12462 1
+ 51 12408
+ 12398 12466
+ 1076 384
+ 1076 1
+ 51 12469
= 12468 12470
+ 11040 8
+ 11040 1
+ 5 12473
= 12472 12474
all 12475
spec 34 12398 1975
spec 12476 51 12477
spec 12471 12408 12478
+ 12408 51
+ 12398 12480
+ 12425 51
+ 1076 12482
= 12483 12469
= 12482 1
+ 51 12407
+ 12398 12486
spec 12471 12407 12478
+ 12407 51
+ 12398 12489
+ 12424 51
+ 1076 12491
= 12492 12469
= 12491 1
+ 51 12399
+ 12398 12495
spec 12471 12399 12478
+ 12399 51
+ 12398 12498
+ 1077 51
+ 1076 12500
= 12501 12469
+ 1077 1
+ 1 1077
= 12503 12504
spec 15 12399 1975
spec 12505 51 12506
refl 12499
law 12508
subst 12502 12498 12495 12507 12509
+ 12424 1
+ 1076 12503
= 12511 12512
+ 11040 5
+ 12514 1
= 12515 12472
all 12516
spec 23 12398 1975
spec 12517 12399 12518
spec 12513 51 12519
subst 12494 12499 12496 12510 12520
subst 12494 12496 12486 12497 12521
refl 12490
law 12523
subst 12493 12489 12486 12522 12524
+ 12425 1
+ 1076 12511
= 12526 12527
spec 12517 12407 12518
spec 12528 51 12529
subst 12485 12490 12487 12525 12530
subst 12485 12487 12466 12488 12531
refl 12481
law 12533
subst 12484 12480 12466 12532 12534
+ 12426 1
+ 1076 12526
= 12536 12537
spec 12517 12408 12518
spec 12538 51 12539
subst 12465 12481 12467 12535 12540
subst 12465 12467 12457 12479 12541
refl 12461
law 12543
subst 12464 12460 12457 12542 12544
+ 12427 1
+ 5 12536
= 12546 12547
spec 22 12409 2257
spec 12548 51 12549
subst 12456 12461 12458 12545 12550
subst 12456 12458 12448 12459 12551
refl 12452
law 12553
subst 12455 12451 12448 12552 12554
+ 12428 1
+ 5 12546
= 12556 12557
spec 22 12410 2257
spec 12558 51 12559
subst 12447 12452 12449 12555 12560
subst 12447 12449 12439 12450 12561
refl 12443
law 12563
subst 12446 12442 12439 12562 12564
+ 12429 1
+ 5 12556
= 12566 12567
spec 22 12411 2257
spec 12568 51 12569
subst 12438 12443 12440 12565 12570
subst 12438 12440 12413 12441 12571
refl 12434
law 12573
subst 12437 12433 12413 12572 12574
+ 12430 1
+ 51 12566
= 12576 12577
spec 2419 12412 2420
spec 12578 51 12579
subst 12432 12434 12414 12575 12580
s 12413
= 1 12431
+ 12413 0
s 12584
+ 12430 0
s 12586
= 12587 203
add0 12413
law 12589
refl 12585
law 12591
subst 12588 12584 12413 12590 12592
addS 12413 0
law 12594
subst 12432 12585 12582 12593 12595
refl 12423
law 12597
subst 12583 12423 12582 12596 12598
= 12420 203
= 12419 1
+ 1 12398
+ 1 12602
+ 51 12603
* 384 12604
+ 5 1076
+ 5 12606
+ 51 12607
* 2110 12608
= 12609 1
+ 1 12408
+ 12604 12611
+ 5 12425
+ 12608 12613
= 12614 1
+ 12603 12611
+ 51 12616
+ 12607 12613
+ 51 12618
= 12619 384
= 12618 1
+ 12602 12611
+ 1 12622
+ 12606 12613
+ 5 12624
= 12625 8
= 12624 1
+ 12398 12611
+ 1 12628
+ 1076 12613
+ 5 12630
= 12631 8
+ 1076 8
+ 5 12469
= 12633 12634
spec 12476 1 12477
spec 12635 12408 12636
refl 12629
law 12638
subst 12632 12628 12410 12637 12639
+ 12606 1
= 12641 12634
spec 22 12398 2257
spec 12642 12611 12643
subst 12627 12629 12411 12640 12644
refl 12623
law 12646
subst 12626 12622 12411 12645 12647
+ 12607 1
+ 5 12641
= 12649 12650
spec 22 12602 2257
spec 12651 12611 12652
subst 12621 12623 12412 12648 12653
refl 12617
law 12655
subst 12620 12616 12412 12654 12656
+ 12608 1
+ 51 12649
= 12658 12659
spec 2419 12603 2420
spec 12660 12611 12661
subst 12615 12617 12413 12657 12662
* 51 12604
* 1 12604
+ 12664 12665
* 51 12608
* 5 12608
+ 12667 12668
= 12669 1
+ 12604 12665
+ 12608 12668
= 12672 12658
= 12668 1
* 1 12603
+ 52 12675
* 5 12607
+ 2185 12677
= 12678 1
+ 1 12675
+ 5 12677
= 12681 8
= 12677 1
* 1 12602
+ 12398 12684
* 5 12606
+ 1076 12686
= 12687 12469
* 5 8
+ 1076 59
= 12689 12690
spec 73 1 9183
spec 12691 12398 12692
refl 12685
law 12694
subst 12688 12684 12407 12693 12695
spec 12691 12602 12692
subst 12683 12685 12408 12696 12697
refl 12680
law 12699
subst 12682 12675 12408 12698 12700
+ 1 12677
= 12678 12702
refl 12676
law 12704
subst 12703 52 1 9191 12705
subst 12679 12680 12611 12701 12706
spec 9198 12603 9199
subst 12674 12676 12611 12707 12708
refl 12671
law 12710
subst 12673 12665 12611 12709 12711
+ 1 12668
= 12669 12713
= 12667 1
* 51 12603
+ 11207 12716
* 51 12607
+ 11207 12718
= 12719 1
+ 51 12716
+ 51 12718
= 12722 384
= 12718 1
* 51 12602
+ 55 12725
* 51 12606
+ 953 12727
= 12728 1
+ 1 12725
+ 5 12727
= 12731 8
= 12727 1
* 51 12398
+ 55 12734
* 51 1076
+ 953 12736
= 12737 1
+ 1 12734
+ 5 12736
= 12740 8
spec 56 12398 1975
refl 12739
law 12743
subst 12741 12734 12398 12742 12744
+ 1 12736
= 12737 12746
refl 12735
law 12748
subst 12747 55 1 2099 12749
subst 12738 12739 12602 12745 12750
spec 10526 1 10527
spec 10525 12398 12752
subst 12733 12735 12602 12751 12753
refl 12730
law 12755
subst 12732 12725 12602 12754 12756
+ 1 12727
= 12728 12758
refl 12726
law 12760
subst 12759 55 1 2099 12761
subst 12729 12730 12603 12757 12762
spec 10525 12602 12752
subst 12724 12726 12603 12763 12764
refl 12721
law 12766
subst 12723 12716 12603 12765 12767
+ 1 12718
= 12719 12769
refl 12717
law 12771
subst 12770 11207 51 11222 12772
subst 12720 12721 12604 12768 12773
spec 11229 12603 11230
subst 12715 12717 12604 12774 12775
refl 12666
law 12777
subst 12714 12664 12604 12776 12778
subst 12670 12671 12612 12712 12779
spec 2114 1 2115
spec 2113 12604 12781
subst 12610 12666 12612 12780 12782
subst 12610 12612 12413 12663 12783
* 384 12415
* 2110 12418
= 12786 2111
= 12418 1
* 384 384
* 2110 2110
= 12790 1
+ 384 12602
spec 2418 12602 2768
* 1 384
+ 11227 12794
* 51 2110
* 5 2110
+ 12796 12797
= 12798 1
+ 384 12794
+ 2110 12797
= 12801 2417
= 12797 1
+ 52 12398
+ 2185 1076
+ 1 1076
= 12805 12806
refl 12804
law 12808
subst 12807 52 1 9191 12809
spec 9198 1 9199
subst 12803 12804 12602 12810 12811
refl 12800
law 12813
subst 12802 12794 12602 12812 12814
+ 1 12797
= 12798 12816
= 12796 1
+ 11207 953
= 12819 1
+ 51 55
+ 51 953
= 12822 384
refl 12821
law 12824
subst 12823 55 1 2099 12825
= 12819 2103
refl 11228
law 12828
subst 12827 11207 51 11222 12829
subst 12820 12821 384 12826 12830
spec 11229 1 11230
subst 12818 11228 384 12831 12832
refl 12795
law 12834
subst 12817 11227 384 12833 12835
subst 12799 12800 12792 12815 12836
spec 2113 384 12781
subst 12791 12795 12792 12837 12838
subst 12791 12792 12604 12793 12839
* 384 203
* 2110 6
= 12842 2111
refl 12841
law 12844
subst 12843 203 384 2792 12845
* 1 6
= 12418 12847
refl 12415
law 12849
subst 12848 203 384 2792 12850
subst 12788 12841 12789 12846 12851
subst 12788 12789 12604 12840 12852
refl 12785
law 12854
subst 12787 12415 12604 12853 12855
* 1 12418
= 12419 12857
refl 12416
law 12859
subst 12858 203 384 2792 12860
subst 12601 12785 12605 12856 12861
subst 12601 12605 12413 12784 12862
refl 12417
law 12864
subst 12600 12416 12413 12863 12865
subst 12422 12582 12423 12599 12866
subst 12422 12423 12414 12581 12867
subst 12421 12417 12414 12868 12865
+ 51 384
+ 51 12602
* 12870 12871
+ 51 2110
+ 51 12606
* 12873 12874
= 12875 1
+ 1 12611
+ 51 12877
+ 12871 12878
+ 5 12613
+ 51 12880
+ 12874 12881
= 12882 1
+ 12602 12878
+ 51 12884
+ 12606 12881
+ 51 12886
= 12887 384
= 12886 1
+ 12398 12878
+ 1 12890
+ 1076 12881
+ 5 12892
= 12893 8
= 12892 1
+ 12398 12877
+ 51 12896
+ 1076 12880
+ 51 12898
= 12899 384
= 12898 1
spec 12635 12611 12636
subst 12901 12629 12411 12640 12902
refl 12897
law 12904
subst 12900 12896 12411 12903 12905
spec 12471 12877 12478
subst 12895 12897 12439 12906 12907
refl 12891
law 12909
subst 12894 12890 12439 12908 12910
spec 12642 12878 12643
subst 12889 12891 12440 12911 12912
subst 12889 12440 12413 12441 12913
refl 12885
law 12915
subst 12888 12884 12413 12914 12916
+ 12874 1
+ 51 12641
= 12918 12919
spec 2419 12602 2420
spec 12920 12878 12921
subst 12883 12885 12414 12917 12922
* 51 12871
* 384 12871
+ 12924 12925
* 51 12874
* 2110 12874
+ 12927 12928
= 12929 1
+ 12871 12925
+ 12874 12928
= 12932 12918
= 12928 1
+ 1 12407
+ 12871 12935
+ 5 12424
+ 12874 12937
= 12938 1
+ 12602 12935
+ 51 12940
+ 12606 12937
+ 51 12942
= 12943 384
= 12942 1
+ 12398 12935
+ 1 12946
+ 1076 12937
+ 5 12948
= 12949 8
spec 12635 12407 12636
refl 12947
law 12952
subst 12950 12946 12611 12951 12953
spec 12642 12935 12643
subst 12945 12947 12877 12954 12955
refl 12941
law 12957
subst 12944 12940 12877 12956 12958
spec 12920 12935 12921
subst 12939 12941 12878 12959 12960
* 1 12871
+ 12924 12962
* 5 12874
+ 12927 12964
= 12965 1
+ 12871 12962
+ 12874 12964
= 12968 12918
= 12964 1
+ 52 12684
+ 2185 12686
= 12972 1
+ 1 12684
+ 5 12686
= 12975 8
refl 12974
law 12977
subst 12976 12684 12407 12693 12978
+ 1 12686
= 12972 12980
refl 12971
law 12982
subst 12981 52 1 9191 12983
subst 12973 12974 12935 12979 12984
spec 9198 12602 9199
subst 12970 12971 12935 12985 12986
refl 12967
law 12988
subst 12969 12962 12935 12987 12989
+ 1 12964
= 12965 12991
= 12927 1
+ 11207 12725
+ 11207 12727
= 12995 1
+ 51 12725
+ 51 12727
= 12998 384
refl 12997
law 13000
subst 12999 12725 12602 12754 13001
= 12995 12758
refl 12994
law 13004
subst 13003 11207 51 11222 13005
subst 12996 12997 12871 13002 13006
spec 11229 12602 11230
subst 12993 12994 12871 13007 13008
refl 12963
law 13010
subst 12992 12924 12871 13009 13011
subst 12966 12967 12936 12990 13012
spec 2113 12871 12781
subst 12934 12963 12936 13013 13014
subst 12934 12936 12878 12961 13015
refl 12931
law 13017
subst 12933 12925 12878 13016 13018
+ 1 12928
= 12929 13020
refl 12926
law 13022
subst 13021 12924 12871 13009 13023
subst 12930 12931 12879 13019 13024
* 12873 1
+ 55 2111
= 13026 13027
spec 2114 384 2115
spec 13028 12871 13029
subst 12876 12926 12879 13025 13030
subst 12876 12879 12414 12923 13031
* 203 1
s 13033
* 12870 13034
* 12873 12404
= 13036 13026
= 12404 1
+ 12602 51
+ 12606 51
= 13040 1
+ 51 12398
+ 1 13042
spec 2243 12398 2245
+ 12398 51
+ 1 13045
+ 1076 51
+ 5 13047
= 13048 8
= 12469 12806
spec 15 12398 1975
spec 13050 51 13051
refl 13046
law 13053
subst 13049 13045 13042 13052 13054
spec 12642 51 12643
subst 13041 13046 13043 13055 13056
subst 13041 13043 12871 13044 13057
s 12602
= 1 13040
+ 12602 0
s 13061
+ 12606 0
s 13063
= 13064 203
add0 12602
law 13066
refl 13062
law 13068
subst 13065 13061 12602 13067 13069
addS 12602 0
law 13071
subst 13041 13062 13059 13070 13072
refl 13039
law 13074
subst 13060 13039 13059 13073 13075
= 12404 203
= 12403 1
* 384 1
* 2110 5
= 13080 1
+ 55 12398
+ 953 1076
= 13083 12806
refl 13082
law 13085
subst 13084 55 1 2099 13086
spec 2113 1 12781
subst 13081 13082 12602 13087 13088
= 12403 64
refl 13033
law 13091
subst 13090 203 384 2792 13092
subst 13078 13079 12602 13089 13093
refl 13034
law 13095
subst 13077 13033 12602 13094 13096
subst 13038 13059 13039 13076 13097
subst 13038 13039 12871 13058 13098
refl 13035
law 13100
subst 13037 13034 12871 13099 13101
* 1 12404
= 12405 13103
s 203
= 6344 1
+ 384 51
+ 2110 51
= 13108 1
+ 51 491
+ 51 490
= 13111 384
refl 13110
law 13113
subst 13112 491 384 2251 13114
spec 2418 51 2768
subst 13109 13110 12870 13115 13116
s 384
= 1 13108
+ 384 0
s 13120
+ 2110 0
s 13122
= 13123 203
add0 384
law 13125
refl 13121
law 13127
subst 13124 13120 384 13126 13128
addS 384 0
law 13130
subst 13109 13121 13118 13129 13131
refl 13107
law 13133
subst 13119 13107 13118 13132 13134
= 6344 203
refl 13105
law 13137
subst 13136 203 384 2792 13138
subst 13106 13118 13107 13135 13139
subst 13106 13107 12870 13117 13140
* 13105 13034
refl 13142
law 13143
subst 13104 13105 12870 13141 13144
subst 12406 13035 12872 13102 13145
subst 12406 12872 12414 13032 13146
subst 12406 12414 12417 12869 13147
subst 12401 203 5 12402 13148
mp 12394 12395 13149
intro 13150
mp 12391 1975 13151
intro 13152
gen 13153
mp 206 12384 13154
intro 13155
dne 13156
intro 13157
gen 13158
mp 1084 12382 13159
intro 13160
imp 1064 89
all 13162
= 8069 17
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 1294 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
* 203 5
spec 412 13174 1975
spec 13173 17 13175
imp 1302 89
all 13177
imp 13178 89
spec 13177 1 1975
imp 8076 1302
* 1104 1
+ 13182 5
= 13183 228
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 5813 13188
imp 13189 89
imp 13190 5822
all 13191
= 1057 226
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 977 13197
imp 13198 89
= 226 979
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 977 13204
imp 13205 89
imp 13199 13206
all 13207
all 13208
spec 1068 122 1975
spec 13209 17 13210
spec 13192 5 13211
spec 13181 1 13212
mp 1064 13213 1975
mp 986 13180 13214
intro 13215
mp 13179 1975 13216
intro 13217
gen 13218
mp 13163 13176 13219
intro 13220
dne 13221
gen 13222
gen 13223
gen 13224
mp 1075 13161 13225
intro 13226
mp 1063 1975 8215
intro 13228
dne 13229
mp 977 1975 13230
mp 1061 1975 1975
intro 13232
intro 13233
mp 1063 1975 13234
intro 13235
dne 13236
spec 1177 1 1975
= 229 1
= 1 8228
subst 13240 1057 137 1975 8239
subst 13239 1057 979 8240 13241
mp 980 13238 13242
intro 13243
mp 1179 1975 13244
intro 13245
gen 13246
mp 1060 13237 13247
intro 13248
dne 13249
mp 983 13231 13250
intro 13251
intro 13252
gen 13253
gen 13254
gen 13255
gen 13256
mp 1069 13227 13257
intro 13258
= 8 312
imp 13260 89
all 13261
imp 13262 89
imp 13263 862
imp 388 13264
all 13265
imp 13266 1045
imp 13267 89
imp 13268 89
imp 388 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 1053 13274
all 13275
imp 259 862
imp 388 13277
all 13278
imp 13279 210
imp 13280 89
imp 13281 89
imp 388 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
ind 1053
= 59 178
imp 13289 89
all 13290
imp 13291 89
imp 259 13292
imp 388 13293
all 13294
imp 112 89
imp 13295 13296
imp 13297 89
imp 13298 89
imp 394 13299
imp 13300 89
spec 13285 203 1975
mp 394 1975 11612
spec 191 0 1975
imp 118 388
imp 584 13305
all 13306
spec 135 51 1975
spec 13307 1 13308
spec 13306 0 13309
mp 388 13310 1975
mp 259 13311 1975
mp 547 13304 13312
intro 13313
dne 13314
intro 13315
intro 13316
gen 13317
mp 13295 1975 13318
mp 112 13319 8051
intro 13320
mp 13298 13303 13321
intro 13322
mp 13301 13302 13323
intro 13324
mp 13287 13288 13325
= 8 435
imp 13327 89
all 13328
imp 13329 89
imp 13330 862
imp 388 13331
all 13332
imp 1313 89
imp 13333 13334
imp 13335 89
imp 13336 89
imp 388 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
* 5 178
= 384 13343
imp 13344 89
all 13345
imp 13346 89
* 17 312
= 59 13348
imp 13349 89
all 13350
imp 13351 89
imp 13263 13352
imp 388 13353
all 13354
= 123 13343
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 13355 13360
imp 13361 89
imp 13362 89
imp 13347 13363
imp 13364 89
spec 13340 12847 1975
= 384 178
imp 13367 89
all 13368
imp 13369 89
spec 702 6 3302
mp 388 13371 1975
spec 394 5 1975
mp 13370 13372 13373
mp 13347 1975 13374
= 1 178
imp 13376 89
= 70 122
imp 13378 89
all 13379
imp 13380 89
= 70 158
imp 13382 89
all 13383
imp 13384 89
imp 13381 13385
spec 1026 1 1975
spec 1025 5 13387
spec 13386 178 13388
imp 1099 850
imp 388 13390
spec 13391 1 1975
mp 388 13392 1975
spec 1028 17 10923
spec 219 178 10921
mp 13263 13395 1975
mp 13377 13396 1975
mp 399 13394 13397
mp 1041 13393 13398
mp 862 13389 13399
mp 13352 1975 13400
intro 13401
= 64 13343
spec 13350 5 1975
= 2198 13348
subst 3146 1 178 1975 3148
* 1 312
= 400 13407
spec 66 178 1975
spec 13408 5 13409
subst 13405 178 1 13406 13410
mp 13403 13404 13411
intro 13412
mp 13352 1975 13413
intro 13414
mp 13377 13402 13415
intro 13416
dne 13417
intro 13418
intro 13419
gen 13420
mp 13355 1975 13421
= 8 13343
imp 13423 89
all 13424
imp 13425 89
spec 5605 1 5606
spec 8609 12847 13427
mp 131 13428 1975
spec 1036 1 1975
spec 1035 6 13430
mp 13370 13431 13373
mp 13426 13429 13432
mp 13359 13422 13433
intro 13434
mp 13362 13375 13435
intro 13436
mp 13365 13366 13437
intro 13438
intro 13439
mp 131 1975 1975
intro 13441
intro 13442
mp 1046 1975 13443
intro 13444
dne 13445
mp 131 13440 13446
intro 13447
mp 1044 1975 1975
intro 13449
intro 13450
mp 1046 1975 13451
intro 13452
dne 13453
mp 1044 13448 13454
intro 13455
mp 1047 1975 1975
intro 13457
intro 13458
mp 1049 1975 13459
intro 13460
dne 13461
mp 1047 13456 13462
intro 13463
mp 1049 1975 7359
intro 13465
dne 13466
mp 388 13464 13467
intro 13468
mp 1050 13469 1975
mp 13342 1975 13470
intro 13471
gen 13472
mp 1052 1975 13473
intro 13474
dne 13475
intro 13476
gen 13477
mp 13276 13326 13478
gen 13479
mp 1055 13259 13480
intro 13481
+ 2187 1
= 13483 69
imp 13484 89
all 13485
imp 13486 89
= 25 2187
imp 13488 89
all 13489
imp 13490 89
= 123 9931
imp 13492 89
all 13493
imp 13494 89
+ 9931 1
= 13496 5
imp 13497 89
all 13498
imp 13499 89
imp 13500 131
imp 13495 13501
spec 8610 2185 8611
spec 13502 59 13503
= 5 2185
imp 478 131
spec 120 5 1975
spec 13506 2185 13507
= 1 2187
refl 2185
law 13510
subst 13509 2185 5 2223 13511
mp 13505 13508 13512
mp 13491 13504 13513
= 13496 158
imp 13515 89
all 13516
imp 13517 89
imp 388 13518
imp 10734 13519
= 157 471
imp 13521 89
all 13522
imp 13523 89
imp 118 13524
imp 8660 13525
all 13526
= 750 122
imp 13528 89
all 13529
imp 13530 89
* 229 17
+ 13532 1
= 13533 158
imp 13534 89
all 13535
imp 13536 89
imp 118 13537
imp 13531 13538
all 13539
all 13540
spec 167 5 1975
spec 13541 5 13542
spec 13527 51 13543
spec 13520 1 13544
mp 7390 13545 7392
mp 388 13546 1975
mp 13487 13514 13547
intro 13548
gen 13549
gen 13550
mp 1037 13482 13551
intro 13552
+ 2437 1
= 13554 490
imp 13555 89
all 13556
imp 13557 89
= 4356 18
imp 13559 89
all 13560
imp 13561 89
imp 13562 8607
all 13563
spec 176 5 1975
spec 13564 1 13565
spec 174 51 13566
= 179 490
imp 13568 89
all 13569
imp 13570 89
= 13554 178
imp 13572 89
all 13573
imp 13574 89
+ 4306 1
= 13576 312
imp 13577 89
all 13578
imp 13579 89
= 13576 5
imp 13581 89
all 13582
imp 13583 89
imp 712 13584
imp 13580 13585
+ 4343 1
= 13587 17
imp 13588 89
all 13589
imp 13590 89
= 13587 5
imp 13592 89
all 13593
imp 13594 89
imp 118 13595
imp 13591 13596
all 13597
spec 135 490 1975
spec 13598 6 13599
spec 13586 491 13600
= 490 6
imp 11645 13584
spec 120 490 1975
spec 13603 6 13604
refl 6
law 13606
subst 13376 6 2110 11658 13607
subst 11645 2110 6 13608 2440
mp 13602 13605 13609
mp 13575 13601 13610
= 7 490
imp 13612 89
all 13613
imp 13614 89
= 313 178
imp 13616 89
all 13617
imp 13618 89
imp 196 712
imp 13619 13620
spec 5186 203 5187
spec 13621 491 13622
mp 183 13623 1975
= 203 491
imp 2774 196
spec 120 203 1975
spec 13626 491 13627
subst 2775 491 384 2251 2790
subst 2774 384 491 13629 2792
mp 13625 13628 13630
mp 13615 13624 13631
mp 13571 13611 13632
mp 13558 13567 13633
intro 13634
gen 13635
gen 13636
mp 1030 13553 13637
intro 13638
= 815 355
imp 13640 89
all 13641
imp 13642 89
* 122 64
= 13644 69
spec 13641 64 1975
* 137 2158
= 13647 1
* 496 5
* 471 17
= 13650 2198
refl 13649
law 13652
subst 13651 496 17 1975 13653
= 1 13650
spec 4220 5 4226
subst 13655 13649 13644 13656 13653
subst 13648 13649 69 13654 13657
mp 13645 13646 13658
intro 13659
mp 13643 1975 13660
intro 13661
gen 13662
mp 499 1975 13663
intro 13664
dne 13665
intro 13666
gen 13667
gen 13668
gen 13669
mp 1027 13639 13670
intro 13671
= 51 960
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 958 13677
imp 13678 89
= 51 979
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 977 13684
imp 13685 89
s 4203
+ 13687 1
= 13688 989
imp 13689 89
all 13690
imp 13691 89
+ 994 4203
= 51 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13692 13698
imp 13699 89
imp 13686 13700
imp 971 13701
all 13702
all 13703
imp 13679 89
imp 13704 13705
imp 13706 89
imp 13707 89
imp 13679 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
spec 1016 51 1975
s 11207
= 637 13715
imp 13716 89
all 13717
imp 13718 89
* 1 13715
+ 13720 51
= 51 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 13719 13726
imp 13727 89
* 178 51
s 13729
= 7 13730
imp 13731 89
all 13732
imp 13733 89
* 1 13730
+ 13735 5
= 51 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13734 13741
imp 13742 89
s 9735
+ 13744 1
* 987 51
s 13746
= 13745 13747
imp 13748 89
all 13749
imp 13750 89
* 1 13747
+ 13752 9735
= 51 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13751 13758
imp 13759 89
imp 13743 13760
imp 971 13761
all 13762
all 13763
imp 13728 89
imp 13764 13765
imp 13766 89
imp 13767 89
imp 13728 13768
imp 13769 89
spec 13711 51 1975
+ 326 0
= 13772 13715
spec 13717 0 1975
= 13772 1
= 1 13715
= 13715 1
= 13715 203
refl 13715
law 13779
subst 13778 11207 51 11222 13780
subst 13777 326 2089 2135 13781
subst 13776 13715 2089 13782 13780
+ 2089 0
add0 2089
law 13785
= 13772 2777
refl 13772
law 13788
subst 13787 326 2089 2135 13789
subst 13775 13784 2089 13786 13790
subst 13775 2089 13715 13783 13791
mp 13773 13774 13792
intro 13793
mp 13719 1975 13794
* 0 13715
+ 13796 51
= 51 13797
spec 13723 0 1975
= 1 13797
= 13797 1
+ 0 51
spec 3 51 1975
= 13797 491
= 13796 1
* 0 2089
spec 49 2089 1975
= 13796 48
refl 13796
law 13809
subst 13808 13715 2089 13782 13810
subst 13805 13806 0 13807 13811
refl 13797
law 13813
subst 13804 13796 0 13812 13814
subst 13801 13802 51 13803 13815
subst 13800 13797 51 13816 13814
mp 13798 13799 13817
intro 13818
mp 13725 13795 13819
intro 13820
mp 13728 1975 13821
mp 13764 1975 7454
mp 13728 13823 13821
intro 13824
mp 13767 13822 13825
intro 13826
mp 13770 13771 13827
intro 13828
mp 13713 13714 13829
intro 13830
gen 13831
mp 1019 13672 13832
intro 13833
spec 97 1 1975
mp 97 1975 13835
spec 92 1 1975
mp 92 1975 13837
intro 1975
intro 13839
gen 13840
mp 945 13838 13841
intro 13842
mp 948 13836 13843
intro 13844
gen 13845
mp 952 13834 13846
intro 13847
imp 858 926
all 13849
imp 13850 89
imp 858 13851
imp 13852 89
imp 13853 89
imp 854 13854
imp 13855 89
+ 229 9589
+ 122 9595
= 13857 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
* 226 5
+ 228 13866
+ 137 12217
= 13867 13868
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 7573 862
imp 917 13876
all 13877
imp 13878 89
imp 917 13879
imp 13880 89
imp 13881 89
imp 858 13882
imp 13883 89
imp 854 13876
all 13885
imp 13886 89
imp 917 13887
imp 13888 89
imp 13889 89
imp 850 13890
imp 13891 89
imp 13884 13892
imp 13875 13893
+ 226 12228
+ 122 12250
= 13895 13896
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 10771 862
imp 7573 13904
all 13905
imp 13906 89
imp 7573 13907
imp 13908 89
imp 13909 89
imp 917 13910
imp 13911 89
imp 850 13904
all 13913
imp 13914 89
imp 7573 13915
imp 13916 89
imp 13917 89
imp 862 13918
imp 13919 89
imp 13912 13920
imp 13903 13921
all 13922
* 1400 5
+ 137 13924
* 1400 1
+ 122 13926
= 13925 13927
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
= 59 1400
imp 13935 89
all 13936
imp 13937 89
imp 13938 862
imp 854 13939
all 13940
imp 13941 89
imp 10771 13942
imp 13943 89
imp 13944 89
imp 850 13945
imp 13946 89
imp 850 13939
all 13948
imp 13949 89
imp 10771 13950
imp 13951 89
imp 13952 89
imp 862 13953
imp 13954 89
imp 13947 13955
imp 13934 13956
all 13957
all 13958
spec 884 137 1975
spec 13959 122 13960
spec 13923 5 13961
spec 13894 1 13962
* 229 0
+ 137 13964
= 13965 793
imp 13966 89
all 13967
imp 13968 89
spec 13863 0 1975
* 137 0
+ 122 13971
+ 5 156
= 13972 13973
spec 13967 17 1975
= 13965 1
+ 1719 17
= 13977 1
+ 5 5848
+ 17 1719
= 1 13980
= 13980 25
spec 9617 17 9618
refl 13973
law 13984
subst 13982 156 5848 13983 13985
subst 13981 13973 13979 13986 13985
+ 1 1474
= 12070 13988
spec 15 5848 1975
spec 13989 5 13990
= 13977 42
refl 912
law 13993
subst 13992 156 5848 13983 13994
subst 13978 11359 13979 13991 13995
subst 13978 13979 13973 13987 13996
= 1 13977
subst 13998 912 122 1975 13994
subst 4856 912 13973 13997 13999
= 13965 138
mul0 137
law 14002
refl 13972
law 14004
subst 14001 13971 0 14003 14005
subst 13976 4036 122 10095 14006
subst 13976 122 13973 14000 14007
mp 13974 13975 14008
intro 14009
mp 13969 13970 14010
intro 14011
mp 13865 13963 14012
imp 7573 926
all 14014
imp 14015 89
imp 858 14016
imp 14017 89
imp 14018 89
imp 917 14019
imp 14020 89
imp 14021 13884
imp 10771 886
all 14023
imp 14024 89
imp 862 14025
imp 14026 89
imp 14027 89
imp 7573 14028
imp 14029 89
imp 14030 13920
all 14031
spec 906 137 1975
spec 14032 122 14033
spec 14022 1 14034
mp 925 14035 1975
mp 13856 14013 14036
intro 14037
intro 14038
intro 14039
gen 14040
gen 14041
gen 14042
gen 14043
gen 14044
mp 942 13848 14045
intro 14046
mp 891 1975 1975
intro 14048
intro 14049
mp 893 1975 14050
intro 14051
dne 14052
mp 862 1975 1975
intro 14054
intro 14055
mp 890 14053 14056
intro 14057
dne 14058
mp 862 1975 14059
mp 850 1975 1975
intro 14061
intro 14062
mp 893 1975 14063
intro 14064
dne 14065
mp 850 1975 14066
imp 854 850
imp 858 14068
all 14069
imp 14070 89
imp 13381 14071
= 70 137
imp 14073 89
all 14074
imp 14075 89
imp 14072 89
imp 14077 89
imp 14076 14078
mp 14077 1975 1975
intro 14080
intro 14081
mp 14079 1975 14082
intro 14083
dne 14084
mp 14070 1975 1975
intro 14086
intro 14087
mp 14072 14085 14088
intro 14089
dne 14090
spec 14069 1 14091
mp 854 14092 1975
mp 850 14093 1975
intro 14094
intro 14095
gen 14096
mp 897 14067 14097
intro 14098
mp 900 14060 14099
intro 14100
intro 14101
gen 14102
gen 14103
gen 14104
mp 907 14047 14105
intro 14106
+ 122 69
+ 0 70
= 14108 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
spec 533 1 1975
spec 532 5 14117
+ 137 69
= 14119 14109
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
+ 137 70
= 14108 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
+ 137 158
+ 229 496
= 14135 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
+ 229 158
+ 17 496
= 14144 14145
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
= 14135 14145
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14152 14159
imp 14143 14160
+ 229 471
= 14162 825
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
= 14162 816
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 823 14176
imp 14169 14177
all 14178
spec 812 1 1975
spec 811 5 14180
spec 14179 17 14181
spec 14161 0 14182
+ 122 70
= 14119 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
= 519 14136
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14152 14198
spec 835 1 1975
spec 834 17 14200
spec 14199 5 14201
= 70 229
imp 14203 89
all 14204
imp 14205 89
+ 17 9595
= 13857 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
imp 14214 14152
imp 14206 14215
= 496 228
imp 14217 89
all 14218
imp 14219 89
+ 122 13866
+ 17 12217
= 14221 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 14229 823
imp 14220 14230
all 14231
spec 845 1 1975
spec 844 122 14233
spec 14232 17 14234
spec 14216 5 14235
mp 868 1975 1975
intro 14237
intro 14238
mp 870 1975 14239
intro 14240
dne 14241
mp 854 1975 1975
intro 14243
intro 14244
mp 867 14242 14245
intro 14246
dne 14247
mp 854 14236 14248
mp 791 14249 1975
mp 14191 14202 14250
mp 14134 14183 14251
spec 536 1 1975
spec 535 17 14253
mp 870 1975 14063
intro 14255
dne 14256
mp 850 14254 14257
mp 14126 14252 14258
mp 14116 14118 14259
mp 862 1975 14260
mp 854 1975 14248
imp 917 850
imp 858 14263
all 14264
imp 14265 89
imp 14206 14266
imp 14267 89
imp 14268 89
imp 14076 14269
mp 14268 1975 1975
intro 14271
intro 14272
mp 14270 1975 14273
intro 14274
dne 14275
mp 14265 1975 1975
intro 14277
intro 14278
mp 14267 14276 14279
intro 14280
dne 14281
spec 14264 1 14282
+ 229 69
= 14284 14109
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
spec 532 122 14117
= 14284 14127
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
+ 228 158
= 14300 14136
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
= 14300 14145
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
imp 14152 14314
imp 14307 14315
+ 226 471
= 14317 825
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
= 14317 816
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 823 14331
imp 14324 14332
all 14333
spec 811 122 14180
spec 14334 17 14335
spec 14316 0 14336
+ 229 70
= 14119 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
spec 14199 122 14201
+ 137 9589
+ 229 9595
= 14347 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
= 70 228
imp 14356 89
all 14357
imp 14358 89
+ 229 13866
= 14360 14222
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 14367 14152
imp 14359 14368
= 496 226
imp 14370 89
all 14371
imp 14372 89
+ 122 12228
+ 17 12250
= 14374 14375
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 823
imp 14373 14383
all 14384
spec 844 137 14233
spec 14385 17 14386
spec 14369 122 14387
mp 858 14388 1975
+ 137 9595
= 13857 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
= 13867 14222
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
+ 17 13866
+ 228 12217
= 14405 14406
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14404 14413
+ 17 12228
= 14415 13896
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
imp 14382 14422
all 14423
spec 835 137 1975
spec 14424 122 14425
spec 14414 17 14426
mp 14397 14427 1975
mp 14355 14389 14428
mp 14345 14346 14429
mp 14299 14337 14430
mp 850 14254 1975
mp 14126 14431 14432
mp 14291 14292 14433
mp 854 14283 14434
mp 858 14435 1975
intro 14436
intro 14437
gen 14438
mp 873 14262 14439
intro 14440
mp 876 14261 14441
intro 14442
intro 14443
intro 14444
gen 14445
gen 14446
gen 14447
gen 14448
mp 885 14107 14449
intro 14450
= 14347 13858
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
= 14360 13868
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
+ 228 12228
+ 229 12250
= 14466 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
* 226 355
+ 229 14475
= 14476 13868
imp 14477 89
all 14478
imp 14479 89
spec 14472 69 1975
* 228 69
+ 137 14482
* 228 70
+ 122 14484
= 14483 14485
spec 14478 70 1975
= 14476 1
* 228 17
* 14489 5
+ 137 14490
* 3580 17
+ 229 14492
= 14493 1
+ 229 14489
= 14495 1
= 14347 1
* 14489 1
+ 122 14498
* 3580 5
+ 137 14500
= 14501 1
* 1 4857
+ 14503 122
* 226 158
+ 137 14505
= 1 14506
= 14506 1
+ 122 14503
spec 9512 14503 9513
= 14506 138
= 14505 1
* 228 2198
* 226 9735
= 14514 1
* 1 14489
* 5 3580
= 14517 59
spec 12218 17 12219
refl 14516
law 14520
subst 14518 14489 4857 14519 14521
* 4076 17
* 1435 1
* 5 12217
= 14524 14525
spec 85 228 4207
spec 14526 17 14527
* 9595 17
* 13866 122
= 14530 1639
spec 12218 1 12219
refl 14529
law 14533
subst 14531 9595 4076 14532 14534
= 1 14530
* 13866 1
* 226 59
= 14537 14538
spec 12232 1 12233
spec 14539 17 14540
subst 14536 14529 14513 14541 14534
subst 14515 14529 14523 14535 14542
subst 14515 14523 14516 14528 14543
subst 14515 14516 14503 14522 14544
= 14505 12217
refl 14484
law 14547
subst 14546 70 2198 11159 14548
subst 14512 14513 14503 14545 14549
refl 14485
law 14551
subst 14511 14484 14503 14550 14552
subst 14508 14509 14504 14510 14553
subst 14507 14485 14504 14554 14552
= 14501 138
= 14500 1
* 4857 1
* 5709 5
= 14559 1
* 17 4076
* 122 1435
= 14562 1
* 2198 228
spec 11151 228 11152
* 70 228
* 158 226
= 14567 4099
refl 14566
law 14569
subst 14568 70 2198 11159 14570
= 1 14567
spec 11134 228 11164
subst 14572 14566 14561 14573 14570
subst 14563 14566 14564 14571 14574
subst 14563 14564 14503 14565 14575
* 17 9595
* 122 13866
= 14578 496
refl 14577
law 14580
subst 14579 9595 4076 14532 14581
* 5709 1
* 122 12217
= 14583 14584
spec 9974 228 9975
spec 14585 1 14586
subst 14560 14577 14561 14582 14587
subst 14560 14561 14503 14576 14588
= 14500 64
refl 14498
law 14591
subst 14590 14489 4857 14519 14592
subst 14557 14558 14503 14589 14593
refl 14499
law 14595
subst 14556 14498 14503 14594 14596
subst 14502 14509 14504 14510 14597
subst 14502 14504 14485 14555 14598
+ 137 64
= 14347 14600
= 1 3580
refl 14489
law 14603
subst 14602 14489 229 1975 14604
refl 784
law 14606
subst 14601 229 14489 14605 14607
subst 14497 14499 14485 14599 14608
subst 14496 784 14485 14609 1975
+ 229 2198
= 14493 14611
refl 14491
law 14613
subst 14612 14489 229 1975 14614
subst 14494 782 14485 14610 14615
* 5 4857
+ 14617 137
= 1 14493
+ 137 14617
spec 4283 14617 4284
= 14493 750
= 14492 1
* 4857 5
* 5709 17
= 14625 1
* 17 1518
* 122 9060
= 14628 1
* 2158 228
spec 11173 228 11174
* 69 228
* 355 226
= 14633 4099
refl 14632
law 14635
subst 14634 69 2158 11308 14636
= 1 14633
spec 11450 228 11451
subst 14638 14632 14627 14639 14636
subst 14629 14632 14630 14637 14640
subst 14629 14630 14617 14631 14641
* 17 9589
* 226 17
* 122 14644
= 14645 496
spec 12218 5 12219
refl 14643
law 14648
subst 14646 9589 1518 14647 14649
spec 14585 5 14586
subst 14626 14643 14627 14650 14651
subst 14626 14627 14617 14642 14652
= 14492 2198
refl 14490
law 14655
subst 14654 14489 4857 14519 14656
subst 14623 14624 14617 14653 14657
subst 14622 14490 14617 14658 14614
subst 14494 14620 14618 14621 14659
subst 14619 14491 14618 14660 14614
= 14476 750
= 14475 1
* 228 2158
* 226 2289
= 14665 1
* 5 14489
* 17 3580
= 14668 70
refl 14667
law 14670
subst 14669 14489 4857 14519 14671
* 1518 17
* 9060 1
* 17 12217
= 14674 14675
spec 11135 228 11136
spec 14676 17 14677
* 9589 17
* 14644 122
= 14680 1639
refl 14679
law 14682
subst 14681 9589 1518 14647 14683
= 1 14680
* 14644 1
* 226 70
= 14686 14687
spec 12232 5 12233
spec 14688 17 14689
subst 14685 14679 14664 14690 14683
subst 14666 14679 14673 14684 14691
subst 14666 14673 14667 14678 14692
subst 14666 14667 14617 14672 14693
= 14475 12217
refl 14482
law 14696
subst 14695 69 2158 11308 14697
subst 14663 14664 14617 14694 14698
refl 14483
law 14700
subst 14662 14482 14617 14699 14701
subst 14488 14620 14618 14621 14702
subst 14488 14618 14491 14661 14703
subst 14488 14491 14485 14616 14704
mp 14486 14487 14705
intro 14706
mp 14480 14481 14707
intro 14708
mp 14474 1975 14709
intro 14710
gen 14711
mp 787 1975 14712
intro 14713
dne 14714
mp 14465 1975 14715
intro 14716
gen 14717
mp 790 1975 14718
intro 14719
dne 14720
mp 14458 1975 14721
intro 14722
gen 14723
mp 839 1975 14724
intro 14725
dne 14726
intro 14727
intro 14728
gen 14729
gen 14730
gen 14731
gen 14732
mp 846 14451 14733
intro 14734
+ 137 783
= 792 14736
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
spec 14353 1 1975
= 816 814
spec 14738 5 1975
+ 137 13532
= 1 14747
refl 814
law 14749
subst 14748 814 816 1975 14750
mp 14745 14746 14751
intro 14752
mp 14740 14744 14753
intro 14754
mp 14355 1975 14755
intro 14756
gen 14757
mp 819 1975 14758
intro 14759
dne 14760
mp 14743 1975 14761
intro 14762
gen 14763
mp 822 1975 14764
intro 14765
dne 14766
intro 14767
gen 14768
gen 14769
gen 14770
mp 836 14735 14771
intro 14772
= 13895 14467
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
+ 1367 13924
+ 228 13926
= 14781 14782
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
* 1367 143
+ 226 14790
= 14791 14467
imp 14792 89
all 14793
imp 14794 89
spec 14787 145 1975
* 226 145
+ 228 14797
* 226 25
+ 137 14799
= 14798 14800
spec 14793 25 1975
= 14791 1
+ 228 3580
+ 14804 13866
* 1367 137
+ 226 14806
* 1367 17
+ 14807 14808
= 14809 1
+ 229 14644
+ 14811 13866
+ 228 3635
+ 14813 14808
= 14814 1
+ 14360 14644
+ 228 14808
+ 14817 3635
= 14818 1
+ 13868 14644
+ 229 12228
+ 14821 3635
= 14822 1
+ 9060 137
+ 4099 14824
* 1367 145
+ 229 14826
= 1 14827
= 14827 1
+ 4099 9060
+ 137 14830
* 122 1367
+ 1593 14832
+ 229 14833
= 14834 1
+ 137 9060
+ 4099 14836
+ 229 14832
+ 1593 14838
+ 1593 1
= 14839 14840
spec 4283 9060 4284
refl 14837
law 14843
subst 14841 14836 14824 14842 14844
+ 229 14840
+ 1593 750
= 14846 14847
spec 4295 4099 4296
spec 14848 9060 14849
subst 14835 14837 14825 14845 14850
= 14827 750
= 14826 1
* 226 42
+ 5 122
* 1367 14855
= 14856 1
+ 12217 14644
+ 12228 3635
= 14859 1
+ 4099 14644
+ 1593 3635
= 14862 14840
= 12250 6079
spec 66 226 1975
spec 14864 17 14865
refl 14861
law 14867
subst 14863 14644 9060 14866 14868
+ 1 3635
= 14859 14870
spec 14864 1 14865
refl 14858
law 14873
subst 14871 12217 4099 14872 14874
subst 14860 14861 14830 14869 14875
* 1367 8
+ 12228 12250
= 14877 14878
* 1400 8
+ 13924 13926
= 14880 14881
all 14882
spec 74 226 1975
spec 14883 1 14884
spec 14879 17 14885
subst 14857 14858 14830 14876 14886
= 14826 12250
spec 4303 1 4304
refl 14799
law 14890
subst 14888 25 42 14889 14891
subst 14853 14854 14830 14887 14892
refl 14800
law 14894
subst 14852 14799 14830 14893 14895
subst 14829 14831 14825 14851 14896
subst 14828 14800 14825 14897 14895
+ 4099 137
+ 14899 9060
+ 1593 229
+ 14901 14832
= 14902 1
+ 14901 1
= 14904 14847
* 17 1400
+ 14906 5
+ 14907 1
+ 14906 8
= 14908 14909
all 14910
spec 23 4099 1975
spec 14911 137 14912
spec 14905 9060 14913
subst 14903 14837 14825 14845 14914
+ 14899 14644
+ 14901 3635
= 14917 14904
refl 14916
law 14919
subst 14918 14644 9060 14866 14920
= 14822 14870
= 14821 1
+ 137 4099
spec 4283 4099 4284
= 14821 750
refl 13868
law 14927
subst 14926 12217 4099 14872 14928
subst 14923 14924 14899 14925 14929
refl 14820
law 14931
subst 14922 13868 14899 14930 14932
subst 14823 14916 14900 14921 14933
subst 14823 14900 14825 14915 14934
subst 14823 14825 14800 14898 14935
= 14818 14870
refl 14816
law 14938
subst 14937 14360 13868 1975 14939
subst 14819 14820 14800 14936 14940
+ 9060 229
+ 1435 14942
= 1 14818
+ 1435 229
+ 14945 9060
* 17 1367
+ 14947 228
+ 14948 14832
= 14949 1
+ 229 9060
+ 1435 14951
+ 228 14832
+ 14947 14953
+ 14947 1
= 14954 14955
spec 9239 9060 9240
refl 14952
law 14958
subst 14956 14951 14942 14957 14959
+ 14948 1
+ 14947 2894
= 14961 14962
+ 4470 5
+ 14964 1
+ 4470 8
= 14965 14966
all 14967
spec 23 1435 1975
spec 14968 229 14969
spec 14963 9060 14970
subst 14950 14952 14943 14960 14971
+ 14945 14644
+ 14948 3635
= 14974 14961
refl 14973
law 14976
subst 14975 14644 9060 14866 14977
= 14817 1
+ 229 1435
spec 9239 1435 9240
= 14817 2894
spec 14864 5 14865
refl 14360
law 14984
subst 14982 13866 1435 14983 14985
subst 14979 14980 14945 14981 14986
subst 14937 14360 14945 14987 14939
subst 14819 14973 14946 14978 14988
subst 14819 14946 14943 14972 14989
subst 14944 14816 14943 14990 14939
+ 14942 1435
+ 14832 228
+ 14993 14947
= 14994 1
+ 9060 14945
+ 14832 14955
+ 14832 1
+ 14947 14998
= 14997 14999
* 137 1400
+ 15001 8
+ 15001 1
+ 5 15003
= 15002 15004
all 15005
spec 34 9060 1975
spec 15006 1435 15007
spec 15000 229 15008
+ 9060 14980
+ 228 14947
+ 14832 15011
= 15012 14998
refl 15010
law 15014
subst 15013 14980 14945 14981 15015
+ 14993 1
+ 14832 2894
= 15017 15018
+ 15001 5
+ 15020 1
= 15021 15002
all 15022
spec 23 9060 1975
spec 15023 229 15024
spec 15019 1435 15025
subst 14995 15010 14996 15016 15026
subst 14995 14996 14943 15009 15027
+ 14942 13866
+ 14993 14808
= 15030 15017
refl 15029
law 15032
subst 15031 13866 1435 14983 15033
+ 1 14808
= 14814 15035
= 14813 1
= 14813 2894
refl 14811
law 15039
subst 15038 14644 9060 14866 15040
subst 15037 14951 14942 14957 15041
refl 14812
law 15043
subst 15036 14811 14942 15042 15044
subst 14815 15029 14992 15034 15045
subst 14815 14992 14943 15028 15046
subst 14815 14943 14816 14991 15047
subst 14815 14816 14800 14941 15048
= 14809 15035
refl 14805
law 15051
subst 15050 14804 14811 1975 15052
subst 14810 14812 14800 15049 15053
+ 5709 228
+ 1435 15055
= 1 14809
+ 15055 1435
* 137 1367
+ 15059 226
+ 15060 14947
= 15061 1
+ 1435 228
+ 5709 15063
+ 15059 14955
+ 15059 1
+ 14947 15066
= 15065 15067
* 229 1400
+ 15069 8
+ 15069 1
+ 5 15071
= 15070 15072
all 15073
spec 34 5709 1975
spec 15074 1435 15075
spec 15068 228 15076
+ 228 1435
+ 5709 15078
+ 226 14947
+ 15059 15080
= 15081 15066
+ 1 226
= 2982 15083
spec 15 228 1975
spec 15084 1435 15085
refl 15079
law 15087
subst 15082 15078 15063 15086 15088
+ 15060 1
+ 15059 2982
= 15090 15091
+ 15069 5
+ 15093 1
= 15094 15070
all 15095
spec 23 5709 1975
spec 15096 228 15097
spec 15092 1435 15098
subst 15062 15079 15064 15089 15099
subst 15062 15064 15056 15077 15100
+ 15055 13866
+ 15060 14808
= 15103 15090
refl 15102
law 15105
subst 15104 13866 1435 14983 15106
= 14807 1
+ 228 5709
spec 15084 5709 15085
= 14807 2982
spec 14864 122 14865
refl 14804
law 15113
subst 15111 3580 5709 15112 15114
subst 15108 15109 15055 15110 15115
subst 15050 14804 15055 15116 15052
subst 14810 15102 15058 15107 15117
subst 14810 15058 15056 15101 15118
subst 15057 14805 15056 15119 15052
+ 1435 5709
+ 228 15121
+ 14947 15059
+ 226 15123
= 15124 1
+ 1435 15109
+ 226 15059
+ 14947 15127
= 15128 14955
refl 15126
law 15130
subst 15129 15109 15055 15110 15131
+ 226 14955
+ 14947 2982
= 15133 15134
+ 1367 8
+ 5 5173
= 15136 15137
all 15138
spec 34 228 1975
spec 15139 1435 15140
spec 15135 5709 15141
subst 15125 15126 15056 15132 15142
= 14791 2982
= 14790 1
* 226 14855
* 1367 4269
= 15147 1
+ 13866 3580
+ 14808 14806
= 15150 1
+ 1435 3580
+ 14947 14806
= 15153 14955
refl 15152
law 15155
subst 15154 3580 5709 15112 15156
+ 1 14806
= 15150 15158
refl 15149
law 15160
subst 15159 13866 1435 14983 15161
subst 15151 15152 15121 15157 15162
* 1367 25
+ 14808 12250
= 15164 15165
spec 14883 5 14884
spec 15166 122 15167
subst 15148 15149 15121 15163 15168
= 14790 12250
spec 9512 5 9513
refl 14797
law 15172
subst 15170 145 14855 15171 15173
subst 15145 15146 15121 15169 15174
refl 14798
law 15176
subst 15144 14797 15121 15175 15177
subst 14803 15122 15056 15143 15178
subst 14803 15056 14805 15120 15179
subst 14803 14805 14800 15054 15180
mp 14801 14802 15181
intro 15182
mp 14795 14796 15183
intro 15184
mp 14789 1975 15185
intro 15186
gen 15187
mp 14461 1975 15188
intro 15189
dne 15190
mp 14780 1975 15191
intro 15192
gen 15193
mp 14464 1975 15194
intro 15195
dne 15196
mp 13875 1975 15197
intro 15198
gen 15199
mp 787 1975 15200
intro 15201
dne 15202
mp 13865 1975 15203
intro 15204
gen 15205
mp 790 1975 15206
intro 15207
dne 15208
intro 15209
intro 15210
gen 15211
gen 15212
gen 15213
gen 15214
mp 813 14773 15215
intro 15216
* 764 326
s 15218
+ 15219 1
* 122 326
= 15220 15221
imp 15222 89
all 15223
imp 15224 89
s 14624
+ 15226 1
= 15227 471
imp 15228 89
all 15229
imp 15230 89
s 4857
+ 15232 1
= 15233 137
imp 15234 89
all 15235
imp 15236 89
imp 15231 15237
s 14559
+ 15239 1
= 15240 69
imp 15241 89
all 15242
imp 15243 89
= 5711 17
imp 15245 89
all 15246
imp 15247 89
imp 15244 15248
all 15249
spec 744 3241 1975
spec 15250 17 15251
spec 15238 326 15252
* 4857 326
s 15254
+ 15255 1
= 15256 5
imp 15257 89
all 15258
imp 15259 89
* 326 17
* 17 326
= 759 1
= 1 15221
= 15221 1
* 17 2089
* 122 2089
= 15267 1
+ 2187 2187
+ 9931 9931
= 15270 1
+ 17 2187
+ 122 9931
= 15273 123
refl 15272
law 15275
subst 15274 2187 17 9934 15276
+ 1 9931
= 15270 15278
refl 15269
law 15280
subst 15279 2187 17 9934 15281
subst 15271 15272 322 15277 15282
spec 9940 51 9946
subst 15268 15269 322 15283 15284
= 15221 496
refl 15262
law 15287
subst 15286 326 2089 2135 15288
subst 15265 15266 322 15285 15289
subst 15264 15262 322 15290 15288
* 2089 17
* 2089 122
= 15293 1
+ 5069 5069
+ 5472 5472
= 15296 1
+ 17 5069
+ 122 5472
= 15299 123
spec 56 17 1975
refl 15298
law 15302
subst 15300 5069 17 15301 15303
+ 1 5472
= 15296 15305
refl 15295
law 15307
subst 15306 5069 17 15301 15308
subst 15297 15298 322 15304 15309
spec 2109 17 2116
subst 15294 15295 322 15310 15311
= 759 1639
refl 15261
law 15314
subst 15313 326 2089 2135 15315
subst 15263 15292 322 15312 15316
subst 15263 322 15262 15291 15317
= 7 327
imp 15319 89
all 15320
imp 15321 89
* 1864 137
* 3241 326
* 664 229
= 15325 1
+ 3241 3241
= 1 15218
= 15218 1
* 3241 2089
* 764 2089
= 15331 1
* 3241 51
+ 15333 15333
* 764 51
+ 15335 15335
= 15336 1
+ 3241 15333
+ 764 15335
+ 764 1
= 15339 15340
spec 53 3241 1975
refl 15338
law 15343
subst 15341 15333 3241 15342 15344
+ 1 15335
= 15336 15346
refl 15334
law 15348
subst 15347 15333 3241 15342 15349
subst 15337 15338 15327 15345 15350
* 764 384
+ 15335 9609
= 15352 15353
* 4857 8
+ 14624 14558
= 15355 15356
all 15357
spec 74 3241 1975
spec 15358 51 15359
spec 15354 51 15360
subst 15332 15334 15327 15351 15361
= 15218 9609
refl 15324
law 15364
subst 15363 326 2089 2135 15365
subst 15329 15330 15327 15362 15366
subst 15328 15324 15327 15367 15365
* 1829 137
* 287 1
= 15370 1854
spec 79 1 9209
spec 15371 137 15372
= 15325 3278
refl 15323
law 15375
subst 15374 1864 1829 2139 15376
subst 15326 15369 15327 15373 15377
subst 15326 15327 15324 15368 15378
= 10327 759
imp 15380 89
all 15381
imp 15382 89
s 15325
+ 15384 1
= 15385 8979
imp 15386 89
all 15387
imp 15388 89
* 15261 228
s 15390
+ 15391 1
= 15392 8996
imp 15393 89
all 15394
imp 15395 89
= 9149 5
imp 15397 89
all 15398
imp 15399 89
= 15392 5
imp 15401 89
all 15402
imp 15403 89
imp 15400 15404
imp 15396 15405
* 759 226
s 15407
+ 15408 1
= 15409 17
imp 15410 89
all 15411
imp 15412 89
= 15409 5
imp 15414 89
all 15415
imp 15416 89
imp 118 15417
imp 15413 15418
all 15419
s 15323
spec 135 15421 1975
spec 15420 9759 15422
spec 15406 15261 15423
= 750 229
imp 15425 89
all 15426
imp 15427 89
s 664
+ 15429 1
= 15430 137
imp 15431 89
all 15432
imp 15433 89
s 15261
+ 15435 1
= 15436 229
imp 15437 89
all 15438
imp 15439 89
= 15392 781
imp 15441 89
all 15442
imp 15443 89
imp 6942 15444
imp 7569 15445
imp 15440 15446
s 759
+ 15448 1
= 15449 228
imp 15450 89
all 15451
imp 15452 89
* 759 17
s 15454
+ 15455 1
= 15456 9589
imp 15457 89
all 15458
imp 15459 89
imp 118 15460
imp 584 15461
imp 15453 15462
all 15463
s 327
+ 15465 1
= 15466 122
imp 15467 89
all 15468
imp 15469 89
* 327 17
s 15471
+ 15472 1
= 15473 158
imp 15474 89
all 15475
imp 15476 89
imp 118 15477
imp 584 15478
imp 15470 15479
all 15480
all 15481
spec 695 1864 1975
spec 15482 122 15483
spec 15464 137 15484
spec 15447 137 15485
= 15436 5
imp 15487 89
all 15488
imp 15489 89
+ 3367 17
= 7 15491
imp 15492 89
all 15493
imp 15494 89
= 1 664
subst 15496 1864 1829 2139 2137
= 7 13532
imp 15498 89
all 15499
imp 15500 89
= 179 3367
imp 15502 89
all 15503
imp 15504 89
+ 336 1
+ 3367 5
= 15506 15507
imp 15508 89
all 15509
imp 15510 89
imp 118 15511
imp 15505 15512
= 313 3397
imp 15514 89
all 15515
imp 15516 89
+ 122 17
s 15518
+ 15519 1
+ 3397 5
= 15520 15521
imp 15522 89
all 15523
imp 15524 89
imp 118 15525
imp 15517 15526
all 15527
spec 628 1 1975
spec 627 471 15529
spec 15528 1 15530
spec 15513 1 15531
= 750 13532
imp 15533 89
all 15534
imp 15535 89
imp 6942 196
imp 1360 15537
spec 10690 137 10691
spec 15538 471 15539
mp 470 15540 1975
* 229 51
+ 15542 1
= 15543 13532
imp 15544 89
all 15545
imp 15546 89
= 750 15542
imp 15548 89
all 15549
imp 15550 89
* 228 51
= 2894 15552
imp 15553 89
all 15554
imp 15555 89
+ 15552 1
= 15557 5
imp 15558 89
all 15559
imp 15560 89
imp 15561 6942
imp 15556 15562
* 137 51
spec 7009 15564 7010
spec 15563 471 15565
= 137 15564
imp 13239 6942
spec 120 137 1975
spec 15568 15564 15569
= 1 15542
spec 53 137 1975
refl 15564
law 15573
subst 15571 15564 137 15572 15574
mp 15567 15570 15575
mp 15551 15566 15576
= 13533 13532
imp 15578 89
all 15579
imp 15580 89
= 15557 3367
imp 15582 89
all 15583
imp 15584 89
+ 3367 1
= 15586 5
imp 15587 89
all 15588
imp 15589 89
imp 15590 15561
imp 15585 15591
* 226 51
+ 15593 1
= 15594 17
imp 15595 89
all 15596
imp 15597 89
= 15594 5
imp 15599 89
all 15600
imp 15601 89
imp 118 15602
imp 15598 15603
all 15604
spec 135 15564 1975
spec 15605 471 15606
spec 15592 471 15607
= 2894 228
imp 15609 89
all 15610
imp 15611 89
= 15557 9589
imp 15613 89
all 15614
imp 15615 89
imp 388 15616
imp 15612 15617
= 2982 226
imp 15619 89
all 15620
imp 15621 89
+ 14644 1
= 15623 13866
imp 15624 89
all 15625
imp 15626 89
imp 118 15627
imp 15622 15628
all 15629
= 5173 122
imp 15631 89
all 15632
imp 15633 89
+ 14808 1
= 15635 158
imp 15636 89
all 15637
imp 15638 89
imp 118 15639
imp 15634 15640
all 15641
all 15642
spec 167 137 1975
spec 15643 137 15644
spec 15630 51 15645
spec 15618 5 15646
spec 102 137 1975
mp 15428 15647 15648
= 0 5
imp 15650 89
spec 5617 5 5618
mp 7411 15652 7446
spec 15538 1 15539
mp 470 15654 1975
+ 783 5
= 15656 5
subst 3292 5 0 1975 3300
+ 13964 5
= 15659 1
spec 3 1 1975
= 15659 13
+ 13971 1
refl 15663
law 15664
subst 15662 13971 0 14003 15665
subst 15660 2 1 15661 15666
subst 15657 0 5 15658 15667
+ 13532 5
= 1 15669
refl 472
law 15671
subst 15670 472 122 1975 15672
subst 4856 472 1 15668 15673
subst 6942 122 1 15674 1975
mp 5602 15655 15675
mp 190 10685 15676
intro 15677
subst 201 0 5 1975 5623
mp 731 15678 15679
intro 15680
mp 15651 15653 15681
mp 584 15649 15682
mp 15547 15608 15683
= 471 471
= 13532 1
imp 15686 15590
spec 120 471 1975
spec 15687 471 15688
refl 471
law 15690
mp 15685 15689 15691
mp 15581 15684 15692
mp 15547 15577 15693
mp 15536 15541 15694
mp 15501 15532 15695
mp 102 15696 10655
subst 15495 1829 1864 15497 15697
subst 15490 472 122 1975 15698
mp 15434 15486 15699
mp 749 15700 1975
mp 15428 15701 15648
mp 15389 15424 15702
= 8 327
imp 15704 89
all 15705
imp 15706 89
spec 9617 122 9618
+ 756 1
= 15709 757
imp 15710 89
all 15711
imp 15712 89
* 228 229
+ 15714 1
s 15714
= 15715 15716
imp 15717 89
all 15718
imp 15719 89
+ 15716 1
= 15721 5
imp 15722 89
all 15723
imp 15724 89
= 15715 5
imp 15726 89
all 15727
imp 15728 89
imp 15725 15729
imp 15720 15730
* 226 228
+ 15732 1
= 15733 17
imp 15734 89
all 15735
imp 15736 89
= 15733 5
imp 15738 89
all 15739
imp 15740 89
imp 118 15741
imp 15737 15742
all 15743
spec 135 461 1975
spec 15744 713 15745
spec 15731 15261 15746
spec 112 461 1975
mp 15713 15747 15748
mp 763 15749 1975
subst 15707 461 9759 15708 15750
mp 15383 15703 15751
subst 15322 15323 15324 15379 15752
subst 15260 15261 15262 15318 15753
mp 15225 15253 15754
intro 15755
intro 15756
intro 15757
intro 15758
intro 15759
gen 15760
gen 15761
gen 15762
gen 15763
gen 15764
mp 780 15217 15765
intro 15766
imp 265 89
imp 1045 294
spec 433 5 1975
spec 15769 17 15770
= 737 158
imp 15772 89
all 15773
imp 15774 89
spec 191 70 1975
= 414 158
imp 15777 89
all 15778
imp 15779 89
= 685 355
imp 15781 89
all 15782
imp 15783 89
+ 355 1
= 15785 5
imp 15786 89
all 15787
imp 15788 89
= 685 5
imp 15790 89
all 15791
imp 15792 89
imp 15789 15793
imp 15784 15794
= 1721 17
imp 15796 89
all 15797
imp 15798 89
= 1721 5
imp 15800 89
all 15801
imp 15802 89
imp 118 15803
imp 15799 15804
all 15805
spec 135 1125 1975
spec 15806 59 15807
spec 15795 70 15808
mp 741 15809 1975
= 15785 471
imp 15811 89
all 15812
imp 15813 89
imp 118 15814
imp 11617 15815
= 138 229
imp 15817 89
all 15818
imp 15819 89
= 157 781
imp 15821 89
all 15822
imp 15823 89
imp 118 15824
imp 15820 15825
all 15826
spec 13541 17 13542
spec 15827 1 15828
spec 15816 1 15829
mp 265 15830 1975
mp 102 15831 10655
mp 15780 15810 15832
mp 15775 15776 15833
intro 15834
mp 15768 15771 15835
intro 15836
gen 15837
gen 15838
gen 15839
mp 745 15767 15840
intro 15841
imp 731 89
= 726 69
imp 15844 89
all 15845
imp 15846 89
spec 191 59 1975
+ 11046 1
= 15849 51
imp 15850 89
all 15851
imp 15852 89
= 15849 5
imp 15854 89
all 15855
imp 15856 89
imp 388 15857
imp 15853 15858
= 714 17
imp 15860 89
all 15861
imp 15862 89
= 714 5
imp 15864 89
all 15865
imp 15866 89
imp 118 15867
imp 15863 15868
all 15869
spec 135 12392 1975
spec 15870 51 15871
spec 15859 59 15872
mp 730 15873 1975
= 384 158
imp 15875 89
all 15876
imp 15877 89
imp 388 15878
imp 1206 15879
spec 703 5 1975
spec 15880 1 15881
mp 731 1975 15679
intro 15883
mp 15651 15653 15884
mp 584 15882 15885
imp 131 388
imp 1206 15887
spec 13307 5 13308
spec 15888 1 15889
mp 584 15890 15885
mp 118 15891 1975
mp 388 15886 15892
mp 700 15874 15893
mp 15847 15848 15894
intro 15895
dne 15896
mp 731 1975 15897
intro 15898
mp 731 1975 1975
intro 15900
mp 15843 15899 15901
intro 15902
dne 15903
intro 15904
intro 15905
gen 15906
gen 15907
mp 735 15842 15908
intro 15909
= 17 0
imp 15911 89
= 2835 122
imp 15913 89
all 15914
imp 15915 89
= 758 158
imp 15917 89
all 15918
imp 15919 89
imp 1313 15920
imp 1095 15921
imp 15916 15922
= 3669 137
imp 15924 89
all 15925
imp 15926 89
s 14489
+ 15928 1
= 15929 471
imp 15930 89
all 15931
imp 15932 89
imp 118 15933
imp 584 15934
imp 15927 15935
all 15936
= 6392 122
imp 15938 89
all 15939
imp 15940 89
s 14644
+ 15942 1
= 15943 158
imp 15944 89
all 15945
imp 15946 89
imp 118 15947
imp 584 15948
imp 15941 15949
all 15950
all 15951
spec 695 122 1975
spec 15952 5 15953
spec 15937 17 15954
spec 15923 1 15955
mp 708 15956 1975
= 0 17
imp 15958 89
= 2 122
imp 15960 89
all 15961
imp 15962 89
spec 5617 17 5618
spec 107 17 1975
mp 15963 15964 15965
subst 201 0 17 1975 5623
mp 15911 1975 15967
intro 15968
mp 15959 15966 15969
mp 1206 15957 15970
= 123 312
imp 15972 89
all 15973
imp 15974 89
= 138 435
imp 15976 89
all 15977
imp 15978 89
imp 5183 1313
imp 15979 15980
spec 5605 178 5606
spec 15981 1 15982
spec 112 17 1975
mp 15975 15983 15984
mp 712 15985 1975
mp 131 15971 15986
mp 718 1975 15987
intro 15988
= 7 355
imp 15990 89
all 15991
imp 15992 89
= 0 815
subst 4859 17 0 1975 4867
= 1 13971
* 122 0
mul0 122
law 15998
refl 15997
law 16000
subst 15996 15997 0 15999 16001
subst 15994 0 17 15995 16002
= 2835 5
imp 16004 89
all 16005
imp 16006 89
imp 16007 388
imp 8678 16008
spec 13307 312 13308
spec 16009 5 16010
= 2 137
imp 16012 89
all 16013
imp 16014 89
imp 107 394
spec 185 0 1975
spec 16016 122 16017
spec 107 122 1975
mp 16015 16018 16019
mp 8668 16011 16020
mp 708 16021 1975
mp 584 15882 16022
imp 5183 388
imp 8668 16024
spec 13307 178 13308
spec 16025 1 16026
spec 16016 17 16017
mp 15963 16028 15965
mp 8664 16027 16029
mp 712 16030 1975
mp 388 16023 16031
subst 15993 0 355 16003 16032
mp 718 1975 16033
intro 16034
mp 15912 15989 16035
intro 16036
dne 16037
intro 16038
intro 16039
gen 16040
gen 16041
gen 16042
gen 16043
mp 724 15910 16044
intro 16045
+ 11207 1
= 16047 69
imp 16048 89
all 16049
imp 16050 89
= 384 11207
imp 16052 89
all 16053
imp 16054 89
= 16047 5
imp 16056 89
all 16057
imp 16058 89
imp 16059 388
imp 16055 16060
spec 13307 11207 13308
spec 16061 59 16062
= 51 11207
= 51 1
imp 16065 388
spec 120 51 1975
spec 16066 11207 16067
= 1 11207
refl 11207
law 16070
subst 16069 11207 51 11222 16071
mp 16064 16068 16072
mp 16055 16063 16073
= 16047 158
imp 16075 89
all 16076
imp 16077 89
imp 388 16078
imp 1206 16079
= 8679 471
imp 16081 89
all 16082
imp 16083 89
imp 118 16084
imp 1095 16085
all 16086
spec 8694 5 8695
spec 16087 51 16088
spec 16080 1 16089
mp 584 16090 1975
mp 388 16091 1975
mp 16051 16074 16092
intro 16093
intro 16094
gen 16095
gen 16096
mp 704 16046 16097
intro 16098
+ 11721 1
= 16100 158
imp 16101 89
all 16102
imp 16103 89
= 685 11721
imp 16105 89
all 16106
imp 16107 89
= 1721 7047
imp 16109 89
all 16110
imp 16111 89
+ 7047 1
= 16113 5
imp 16114 89
all 16115
imp 16116 89
imp 16117 15803
imp 16112 16118
= 4123 17
imp 16120 89
all 16121
imp 16122 89
= 4123 5
imp 16124 89
all 16125
imp 16126 89
imp 118 16127
imp 16123 16128
all 16129
spec 135 736 1975
spec 16130 3545 16131
spec 16119 70 16132
+ 156 51
+ 16134 1
= 16135 11721
imp 16136 89
all 16137
imp 16138 89
= 685 16134
imp 16140 89
all 16141
imp 16142 89
+ 1719 51
= 1721 16144
imp 16145 89
all 16146
imp 16147 89
+ 16144 1
= 16149 5
imp 16150 89
all 16151
imp 16152 89
imp 16153 15803
imp 16148 16154
+ 158 51
spec 16130 16156 16131
spec 16155 3545 16157
= 736 16156
= 684 1
imp 16160 15803
spec 120 736 1975
spec 16161 16156 16162
= 1 16134
= 16134 1
spec 11911 51 11912
= 16134 491
refl 16156
law 16168
subst 16167 158 9735 10455 16169
subst 16165 11254 11054 16166 16170
subst 16164 16156 11054 16171 16169
+ 5848 51
= 1 16173
= 16173 1
+ 5848 0
s 16176
= 16177 203
add0 9735
law 16179
refl 11260
law 16181
subst 16178 11259 9735 16180 16182
addS 9735 0
law 16184
subst 16175 11260 13744 16183 16185
refl 11254
law 16187
subst 16174 11254 13744 16186 16188
= 684 203
refl 736
law 16191
subst 16190 158 9735 10455 16192
subst 16160 13744 11254 16189 16193
subst 16160 11254 11054 16166 16194
subst 16160 11054 16156 16172 16195
mp 16159 16163 16196
mp 16143 16158 16197
+ 156 17
+ 16199 1
= 16200 11721
imp 16201 89
all 16202
imp 16203 89
= 16135 16199
imp 16205 89
all 16206
imp 16207 89
+ 1719 122
= 16149 16209
imp 16210 89
all 16211
imp 16212 89
+ 16209 1
= 16214 5
imp 16215 89
all 16216
imp 16217 89
imp 16218 16153
imp 16213 16219
+ 4121 51
+ 16221 1
= 16222 17
imp 16223 89
all 16224
imp 16225 89
= 16222 5
imp 16227 89
all 16228
imp 16229 89
imp 118 16230
imp 16226 16231
all 16232
+ 158 5
spec 135 16156 1975
spec 16233 16234 16235
spec 16220 3545 16236
= 157 156
imp 16238 89
all 16239
imp 16240 89
+ 1719 1
= 16242 1719
imp 16243 89
all 16244
imp 16245 89
+ 1719 5
= 16149 16247
imp 16248 89
all 16249
imp 16250 89
imp 388 16251
imp 16246 16252
+ 4121 1
= 16254 4121
imp 16255 89
all 16256
imp 16257 89
+ 4121 17
+ 16259 1
+ 4121 5
= 16260 16261
imp 16262 89
all 16263
imp 16264 89
imp 118 16265
imp 16258 16266
all 16267
* 226 229
+ 16269 1
= 16270 122
imp 16271 89
all 16272
imp 16273 89
+ 16269 17
+ 16275 1
= 16276 145
imp 16277 89
all 16278
imp 16279 89
imp 118 16280
imp 16274 16281
all 16282
all 16283
spec 154 158 1975
spec 16284 158 16285
spec 16268 51 16286
spec 16253 5 16287
spec 102 158 1975
mp 16241 16288 16289
mp 584 16290 1975
mp 16208 16237 16291
= 16234 3545
= 16199 1
imp 16294 16218
spec 120 16234 1975
spec 16295 3545 16296
= 1 11721
subst 16298 3545 12043 12193 12191
+ 9735 5
spec 11911 5 11912
= 16199 42
refl 16234
law 16303
subst 16302 158 9735 10455 16304
subst 16294 16300 12043 16301 16305
subst 16294 12043 3545 16299 16306
mp 16293 16297 16307
mp 16204 16292 16308
mp 16139 16198 16309
mp 16108 16133 16310
= 2835 137
imp 16312 89
all 16313
imp 16314 89
= 16113 471
imp 16316 89
all 16317
imp 16318 89
imp 131 16319
imp 16315 16320
= 3669 229
imp 16322 89
all 16323
imp 16324 89
* 1466 17
+ 16326 1
= 16327 781
imp 16328 89
all 16329
imp 16330 89
imp 118 16331
imp 16325 16332
all 16333
* 2836 17
+ 16335 1
= 16336 158
imp 16337 89
all 16338
imp 16339 89
imp 118 16340
imp 15941 16341
all 16342
all 16343
spec 167 312 1975
spec 16344 17 16345
spec 16334 5 16346
spec 16321 1 16347
mp 602 16348 1975
mp 118 16349 1975
mp 16104 16311 16350
intro 16351
intro 16352
intro 16353
gen 16354
gen 16355
gen 16356
gen 16357
mp 696 16099 16358
intro 16359
= 604 5
imp 16361 89
all 16362
imp 16363 89
= 2 51
imp 16365 89
all 16366
imp 16367 89
+ 232 17
s 16369
+ 16370 1
+ 235 5
= 16371 16372
imp 16373 89
all 16374
imp 16375 89
imp 361 16376
imp 589 16377
imp 16315 16378
all 16379
= 3669 122
imp 16381 89
all 16382
imp 16383 89
s 243
+ 16385 1
= 16386 606
imp 16387 89
all 16388
imp 16389 89
imp 361 16390
imp 589 16391
imp 16384 16392
all 16393
all 16394
spec 616 17 1975
spec 16395 5 16396
spec 16380 1 16397
spec 613 0 16398
mp 317 16399 1975
mp 361 16400 1975
spec 107 51 1975
mp 16368 16401 16402
subst 16364 2265 287 2452 16403
intro 16404
intro 16405
gen 16406
gen 16407
gen 16408
mp 683 16360 16409
intro 16410
mp 663 1975 1975
+ 15261 5
= 16413 1
= 1 366
= 366 1
+ 17 18
= 16417 25
refl 2255
law 16419
subst 16418 8 13 2387 16420
spec 2403 1 2407
subst 16416 2255 2351 16421 16422
subst 16416 2351 2320 2357 16423
refl 363
law 16425
subst 16415 363 2320 16424 16426
= 16413 13
= 15261 1
= 15292 1
= 15295 1
= 15298 25
refl 2097
law 16433
subst 16432 953 5 10515 16434
+ 1 5069
= 15295 16436
refl 2094
law 16438
subst 16437 953 5 10515 16439
subst 16431 2097 287 16435 16440
spec 2109 5 2116
subst 16430 2094 287 16441 16442
= 15261 2198
refl 664
law 16445
subst 16444 326 2089 2135 16446
subst 16429 2091 287 16443 16447
refl 665
law 16449
subst 16428 664 287 16448 16450
subst 16414 363 2320 16424 16451
subst 16414 2320 363 16427 16452
mp 666 16412 16453
intro 16454
intro 16455
gen 16456
gen 16457
mp 672 16411 16458
intro 16459
imp 131 196
imp 1417 16461
spec 10690 5 10691
spec 16462 1 16463
mp 431 16464 1975
mp 118 16465 1975
mp 190 10685 16466
intro 16467
intro 16468
mp 653 1975 16469
spec 651 1 1975
spec 650 5 16471
mp 645 16472 1975
intro 16473
mp 654 16470 16474
intro 16475
gen 16476
gen 16477
mp 659 16460 16478
intro 16479
imp 214 89
spec 433 1 1975
spec 432 5 16482
mp 16481 16483 1975
mp 196 1975 16484
intro 16485
dne 16486
intro 16487
gen 16488
gen 16489
mp 652 16480 16490
intro 16491
imp 712 479
spec 199 5 1975
spec 16493 1 16494
mp 196 16495 1975
intro 16496
gen 16497
gen 16498
mp 200 16492 16499
intro 16500
spec 5186 1 5187
spec 10689 5 16502
mp 196 16503 1975
mp 214 16504 10707
mp 7435 7436 16505
intro 16506
intro 16507
gen 16508
gen 16509
mp 648 16501 16510
intro 16511
= 2401 366
imp 16513 89
all 16514
imp 16515 89
= 637 322
imp 16517 89
all 16518
imp 16519 89
= 637 605
imp 16521 89
all 16522
imp 16523 89
+ 605 1
= 16525 5
imp 16526 89
all 16527
imp 16528 89
= 637 5
imp 16530 89
all 16531
imp 16532 89
imp 16529 16533
imp 16524 16534
= 637 17
imp 16536 89
all 16537
imp 16538 89
imp 118 16533
imp 16539 16540
all 16541
spec 135 326 1975
spec 16542 287 16543
spec 16535 363 16544
+ 2089 1
= 16546 322
imp 16547 89
all 16548
imp 16549 89
= 637 2089
imp 16551 89
all 16552
imp 16553 89
= 16546 5
imp 16555 89
all 16556
imp 16557 89
imp 16558 16533
imp 16554 16559
spec 16542 2089 16543
spec 16560 287 16561
= 326 2089
= 326 1
imp 16564 16533
spec 120 326 1975
spec 16565 2089 16566
mp 16563 16567 2135
mp 16554 16562 16568
= 2401 322
imp 16570 89
all 16571
imp 16572 89
= 16546 605
imp 16574 89
all 16575
imp 16576 89
imp 16529 16558
imp 16577 16578
= 16546 17
imp 16580 89
all 16581
imp 16582 89
imp 118 16558
imp 16583 16584
all 16585
spec 135 2089 1975
spec 16586 287 16587
spec 16579 287 16588
= 16546 145
imp 16590 89
all 16591
imp 16592 89
imp 388 16593
imp 1206 16594
= 11637 4355
imp 16596 89
all 16597
imp 16598 89
imp 118 16599
imp 1095 16600
all 16601
= 11637 145
imp 16603 89
all 16604
imp 16605 89
imp 118 16606
imp 1206 16607
all 16608
all 16609
spec 154 51 1975
spec 16610 5 16611
spec 16602 51 16612
spec 16595 5 16613
mp 584 16614 1975
mp 584 16615 1975
mp 16550 16589 16616
= 287 287
= 322 1
imp 16619 16529
spec 120 287 1975
spec 16620 287 16621
refl 287
law 16623
mp 16618 16622 16624
mp 16573 16617 16625
mp 16550 16569 16626
mp 16520 16545 16627
= 363 363
spec 16514 1 1975
mp 16629 16630 16426
intro 16631
mp 16516 16628 16632
intro 16633
gen 16634
gen 16635
mp 644 16512 16636
intro 16637
s 233
+ 16639 1
+ 287 17
= 16640 16641
imp 16642 89
all 16643
imp 16644 89
= 7 16369
imp 16646 89
all 16647
imp 16648 89
+ 5 605
= 1 236
= 236 1
+ 122 14855
+ 137 25
+ 17 138
= 16654 16655
spec 9524 5 9525
spec 16656 122 16657
+ 122 145
+ 137 143
= 16660 138
refl 16659
law 16662
subst 16661 145 14855 15171 16663
+ 137 138
= 362 16665
+ 1188 1
= 16667 9521
all 16668
spec 23 122 1975
spec 16669 122 16670
spec 16666 5 16671
subst 16652 16659 16653 16664 16672
subst 16652 16653 16650 16658 16673
refl 606
law 16675
subst 16651 606 16650 16674 16676
+ 122 232
s 16678
+ 16679 1
= 16680 5
imp 16681 89
all 16682
imp 16683 89
+ 1 605
= 1 16372
= 16372 1
+ 122 4302
spec 4338 122 9532
+ 122 123
+ 137 4355
= 16691 138
spec 9512 1 9513
refl 16690
law 16694
subst 16692 123 4302 16693 16695
spec 16666 1 16671
subst 16687 16690 16688 16696 16697
subst 16687 16688 16685 16689 16698
refl 16525
law 16700
subst 16686 16525 16685 16699 16701
= 362 235
imp 16703 89
all 16704
imp 16705 89
+ 232 1
= 16707 5
imp 16708 89
all 16709
imp 16710 89
= 16680 18
imp 16712 89
all 16713
imp 16714 89
imp 16711 16715
imp 317 16716
s 6882
+ 16718 1
= 16719 145
imp 16720 89
all 16721
imp 16722 89
imp 118 16723
imp 15916 16724
all 16725
all 16726
spec 628 5 1975
spec 16727 1 16728
spec 626 605 16729
spec 16717 605 16730
mp 196 16731 1975
spec 102 605 1975
mp 16706 16732 16733
subst 16684 16685 16525 16702 16734
subst 16649 16650 606 16677 16735
subst 16645 122 17 1975 16736
intro 16737
intro 16738
gen 16739
gen 16740
gen 16741
gen 16742
mp 636 16638 16743
intro 16744
+ 435 17
+ 16746 1
= 16747 145
imp 16748 89
all 16749
imp 16750 89
= 619 16746
imp 16752 89
all 16753
imp 16754 89
+ 4267 1
+ 437 122
= 16756 16757
imp 16758 89
all 16759
imp 16760 89
+ 16757 1
= 16762 5
imp 16763 89
all 16764
imp 16765 89
= 16756 5
imp 16767 89
all 16768
imp 16769 89
imp 16766 16770
imp 16761 16771
+ 1723 1
= 16773 17
imp 16774 89
all 16775
imp 16776 89
= 16773 5
imp 16778 89
all 16779
imp 16780 89
imp 118 16781
imp 16777 16782
all 16783
+ 312 5
spec 135 306 1975
spec 16784 16785 16786
spec 16772 25 16787
= 306 16785
= 618 1
imp 16790 16770
spec 120 306 1975
spec 16791 16785 16792
= 1 16746
s 138
= 436 16795
spec 11 122 1975
spec 16796 5 16797
refl 16785
law 16799
subst 16794 16785 306 16798 16800
mp 16789 16793 16801
mp 16755 16788 16802
= 16762 4355
imp 16804 89
all 16805
imp 16806 89
imp 131 16807
imp 16315 16808
+ 1466 17
+ 16810 1
= 16811 1188
imp 16812 89
all 16813
imp 16814 89
imp 118 16815
imp 16325 16816
all 16817
+ 2836 17
+ 16819 1
= 16820 145
imp 16821 89
all 16822
imp 16823 89
imp 118 16824
imp 15941 16825
all 16826
all 16827
spec 154 312 1975
spec 16828 17 16829
spec 16818 5 16830
spec 16809 1 16831
mp 602 16832 1975
mp 118 16833 1975
mp 16751 16803 16834
intro 16835
intro 16836
gen 16837
gen 16838
gen 16839
gen 16840
mp 629 16745 16841
intro 16842
+ 435 435
+ 16844 1
= 16845 606
imp 16846 89
all 16847
imp 16848 89
= 604 16844
imp 16850 89
all 16851
imp 16852 89
+ 437 437
= 16640 16854
imp 16855 89
all 16856
imp 16857 89
+ 16854 1
= 16859 5
imp 16860 89
all 16861
imp 16862 89
= 16640 5
imp 16864 89
all 16865
imp 16866 89
imp 16863 16867
imp 16858 16868
+ 242 137
s 16870
+ 16871 1
= 16872 17
imp 16873 89
all 16874
imp 16875 89
= 16872 5
imp 16877 89
all 16878
imp 16879 89
imp 118 16880
imp 16876 16881
all 16882
+ 312 312
spec 135 673 1975
spec 16883 16884 16885
spec 16869 2401 16886
+ 235 178
+ 16888 1
= 16889 16844
imp 16890 89
all 16891
imp 16892 89
= 604 16888
imp 16894 89
all 16895
imp 16896 89
+ 232 312
= 16640 16898
imp 16899 89
all 16900
imp 16901 89
+ 16898 1
= 16903 5
imp 16904 89
all 16905
imp 16906 89
imp 16907 16867
imp 16902 16908
+ 605 6
spec 16883 16910 16885
spec 16909 16884 16911
= 673 16910
= 603 1
imp 16914 16867
spec 120 673 1975
spec 16915 16910 16916
+ 51 16650
= 1 16888
= 16888 1
+ 605 2110
+ 235 4274
= 16922 1
+ 51 14855
+ 122 16924
+ 137 4270
= 16926 1
+ 51 16653
+ 137 4269
+ 51 16929
= 16930 384
refl 16928
law 16932
subst 16931 16653 16650 16658 16933
+ 137 384
+ 51 138
= 16935 16936
spec 9524 51 9525
spec 16937 14855 16938
subst 16927 16928 16918 16934 16939
+ 122 2110
+ 122 16941
+ 137 4275
= 16943 138
= 4275 1
+ 51 145
= 4279 384
refl 16946
law 16948
subst 16947 145 14855 15171 16949
spec 16937 5 16938
subst 16945 16946 16924 16950 16951
refl 16942
law 16953
subst 16944 16941 16924 16952 16954
spec 16666 2110 16671
subst 16923 16942 16925 16955 16956
subst 16923 16925 16918 16940 16957
= 16888 362
refl 16910
law 16960
subst 16959 6 2110 11658 16961
subst 16920 16921 16918 16958 16962
subst 16919 16910 16918 16963 16961
+ 16650 51
+ 17 235
+ 16966 51
= 16967 1
+ 51 605
+ 5 16969
spec 2368 605 2369
+ 605 51
+ 5 16972
+ 235 51
+ 17 16974
= 16975 25
= 16974 1
+ 122 4276
spec 16937 122 16938
+ 122 4306
+ 137 4343
= 16981 138
refl 16980
law 16983
subst 16982 4306 4276 10090 16984
spec 16666 51 16671
subst 16977 16980 16978 16985 16986
subst 16977 16978 16969 16979 16987
refl 16973
law 16989
subst 16976 16972 16969 16988 16990
+ 16966 1
+ 17 362
= 16992 16993
spec 2405 605 2406
spec 16994 51 16995
subst 16968 16973 16970 16991 16996
subst 16968 16970 16918 16971 16997
s 16650
= 1 16967
+ 16650 0
s 17001
+ 16966 0
s 17003
= 17004 203
add0 16650
law 17006
refl 17002
law 17008
subst 17005 17001 16650 17007 17009
addS 16650 0
law 17011
subst 16968 17002 16999 17010 17012
refl 16965
law 17014
subst 17000 16965 16999 17013 17015
= 603 203
refl 673
law 17018
subst 17017 606 16650 16674 17019
subst 16914 16999 16965 17016 17020
subst 16914 16965 16918 16998 17021
subst 16914 16918 16910 16964 17022
mp 16913 16917 17023
mp 16897 16912 17024
+ 235 326
+ 17026 1
= 17027 16844
imp 17028 89
all 17029
imp 17030 89
= 16889 17026
imp 17032 89
all 17033
imp 17034 89
+ 232 326
= 16903 17036
imp 17037 89
all 17038
imp 17039 89
+ 17036 1
= 17041 5
imp 17042 89
all 17043
imp 17044 89
imp 17045 16907
imp 17040 17046
+ 242 435
+ 17048 1
= 17049 17
imp 17050 89
all 17051
imp 17052 89
= 17049 5
imp 17054 89
all 17055
imp 17056 89
imp 118 17057
imp 17053 17058
all 17059
+ 605 326
spec 135 16910 1975
spec 17060 17061 17062
spec 17047 16884 17063
= 179 326
imp 17065 89
all 17066
imp 17067 89
= 16707 232
imp 17069 89
all 17070
imp 17071 89
+ 232 5
= 16903 17073
imp 17074 89
all 17075
imp 17076 89
imp 712 17077
imp 17072 17078
+ 242 1
= 17080 242
imp 17081 89
all 17082
imp 17083 89
+ 243 1
+ 242 5
= 17085 17086
imp 17087 89
all 17088
imp 17089 89
imp 118 17090
imp 17084 17091
all 17092
+ 239 1
= 17094 122
imp 17095 89
all 17096
imp 17097 89
+ 239 17
+ 17099 1
= 17100 145
imp 17101 89
all 17102
imp 17103 89
imp 118 17104
imp 17098 17105
all 17106
all 17107
spec 154 605 1975
spec 17108 605 17109
spec 17093 6 17110
spec 17079 326 17111
mp 16706 17112 16733
spec 8587 51 8588
mp 589 17114 1975
mp 17068 17113 17115
mp 17035 17064 17116
= 17061 16884
= 17026 1
imp 17119 17045
spec 120 17061 1975
spec 17120 16884 17121
+ 51 16969
= 1 16844
= 16844 1
+ 4276 4276
+ 4331 4331
= 17127 1
+ 51 16978
+ 137 4331
+ 51 17130
= 17131 384
refl 17129
law 17133
subst 17132 16978 16969 16979 17134
+ 4331 1
= 17136 16936
spec 2419 122 2420
spec 17137 4276 17138
subst 17128 17129 17123 17135 17139
+ 4276 312
+ 4331 435
= 17142 17136
refl 17141
law 17144
subst 17143 312 4276 10105 17145
+ 1 435
= 16844 17147
refl 16884
law 17149
subst 17148 312 4276 10105 17150
subst 17125 17141 17126 17146 17151
subst 17125 17126 17123 17140 17152
subst 17124 16884 17123 17153 17150
+ 605 2089
+ 235 2089
= 17156 1
+ 51 4276
+ 122 17158
+ 51 4331
+ 137 17160
= 17161 1
spec 16937 4276 16938
subst 17162 17129 17123 17135 17163
+ 122 2089
+ 122 17165
+ 137 2089
+ 137 17167
= 17168 138
= 17167 1
+ 51 4306
+ 51 4343
= 17172 384
refl 17171
law 17174
subst 17173 4306 4276 10090 17175
spec 16937 51 16938
subst 17170 17171 17158 17176 17177
refl 17166
law 17179
subst 17169 17165 17158 17178 17180
spec 16666 2089 16671
subst 17157 17166 17159 17181 17182
subst 17157 17159 17123 17164 17183
= 17026 362
refl 17061
law 17186
subst 17185 326 2089 2135 17187
subst 17119 17155 17123 17184 17188
subst 17119 17123 16884 17154 17189
mp 17118 17122 17190
mp 17031 17117 17191
mp 16893 17025 17192
mp 16853 16887 17193
= 16525 606
imp 17195 89
all 17196
imp 17197 89
= 16845 605
imp 17199 89
all 17200
imp 17201 89
= 16859 235
imp 17203 89
all 17204
imp 17205 89
= 362 5
imp 17207 89
all 17208
imp 17209 89
imp 17210 16863
imp 17206 17211
+ 1466 1466
+ 17213 1
= 17214 17
imp 17215 89
all 17216
imp 17217 89
= 17214 5
imp 17219 89
all 17220
imp 17221 89
imp 118 17222
imp 17218 17223
all 17224
spec 135 16884 1975
spec 17225 322 17226
spec 17212 2401 17227
= 16859 4355
imp 17229 89
all 17230
imp 17231 89
imp 16007 17232
imp 16315 17233
spec 16818 312 16830
spec 17234 17 17235
mp 602 17236 1975
mp 602 17237 1975
mp 17202 17228 17238
= 2401 2401
spec 17196 1 1975
refl 2401
law 17242
mp 17240 17241 17243
intro 17244
mp 17198 17239 17245
mp 16849 17194 17246
intro 17247
intro 17248
intro 17249
gen 17250
gen 17251
gen 17252
gen 17253
mp 617 16843 17254
intro 17255
mp 585 1975 1975
intro 17257
intro 17258
mp 592 1975 17259
intro 17260
dne 17261
mp 584 17262 1975
subst 2776 384 5 17263 2251
intro 17264
intro 17265
gen 17266
gen 17267
mp 598 17256 17268
intro 17269
intro 3148
mp 567 1975 17271
= 2 0
imp 17273 89
all 17274
imp 17275 89
imp 107 388
imp 547 17277
spec 13307 0 13308
spec 17278 0 17279
mp 547 17280 1975
spec 102 0 1975
mp 17276 17281 17282
mp 547 13304 17283
intro 17284
dne 17285
intro 17286
mp 576 17272 17287
intro 17288
gen 17289
mp 580 17270 17290
intro 17291
mp 543 1975 13839
mp 561 17293 17287
intro 17294
gen 17295
mp 565 17292 17296
intro 17297
+ 0 815
= 824 17299
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 508
spec 533 5 1975
spec 17307 1 17308
mp 532 1975 17309
imp 508 17306
spec 536 5 1975
spec 17311 1 17312
mp 535 17310 17313
intro 17314
gen 17315
gen 17316
mp 542 17298 17317
intro 17318
= 814 17299
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
+ 17 15997
= 17327 520
imp 17328 89
all 17329
imp 17330 89
spec 17324 0 1975
+ 5 5637
= 17333 14109
spec 17329 1 1975
= 17327 1
+ 0 158
= 1 17337
= 17337 1
+ 0 2198
spec 3 2198 1975
= 17337 2
refl 14109
law 17343
subst 17342 70 2198 11159 17344
subst 17339 17340 2198 17341 17345
subst 17338 14109 2198 17346 17344
subst 5630 2198 14109 17347 11159
subst 478 70 14109 17348 5646
= 17327 25
refl 17333
law 17351
subst 17350 5637 0 5639 17352
subst 17336 275 5 11648 17353
subst 17336 5 14109 17349 17354
mp 17334 17335 17355
intro 17356
mp 17331 17332 17357
intro 17358
mp 17326 1975 17359
intro 17360
gen 17361
mp 530 1975 17362
intro 17363
dne 17364
intro 17365
gen 17366
gen 17367
mp 537 17319 17368
intro 17369
+ 122 156
= 815 17371
imp 17372 89
all 17373
imp 17374 89
= 815 156
imp 17376 89
all 17377
imp 17378 89
= 783 4355
imp 17380 89
all 17381
imp 17382 89
= 783 137
imp 17384 89
all 17385
imp 17386 89
imp 17383 17387
imp 3355 17388
= 9595 5
imp 17390 89
all 17391
imp 17392 89
= 9595 18
imp 17394 89
all 17395
imp 17396 89
= 9595 17
imp 17398 89
all 17399
imp 17400 89
imp 17397 17401
imp 17393 17402
all 17403
spec 517 122 1975
spec 17404 17 17405
spec 17389 158 17406
= 158 158
spec 17377 5 1975
refl 158
law 17410
mp 17408 17409 17411
intro 17412
mp 17379 17407 17413
= 496 519
spec 17373 1 1975
= 1 17371
refl 519
law 17418
subst 17417 519 520 1975 17419
+ 0 471
= 1 17421
= 17421 1
+ 0 1639
spec 3 1639 1975
= 17421 2
refl 520
law 17427
subst 17426 496 1639 4213 17428
subst 17423 17424 1639 17425 17429
subst 17422 520 1639 17430 17428
subst 3448 1639 520 17431 4213
subst 3448 520 519 17420 17432
mp 17415 17416 17433
intro 17434
mp 17375 17414 17435
mp 840 1975 17436
intro 17437
gen 17438
mp 523 1975 17439
intro 17440
dne 17441
mp 500 1975 17442
intro 17443
gen 17444
mp 526 1975 17445
intro 17446
dne 17447
intro 17448
gen 17449
gen 17450
mp 534 17370 17451
intro 17452
= 496 2340
imp 17454 89
all 17455
imp 17456 89
= 815 17
imp 17458 89
all 17459
imp 17460 89
= 815 18
imp 17462 89
all 17463
imp 17464 89
= 815 5
imp 17466 89
all 17467
imp 17468 89
imp 17465 17469
imp 17461 17470
= 783 17
imp 17472 89
all 17473
imp 17474 89
= 783 18
imp 17476 89
all 17477
imp 17478 89
imp 17479 3355
imp 17475 17480
all 17481
spec 512 17 1975
spec 17482 1 17483
spec 17471 5 17484
mp 508 17485 1975
subst 17469 8 13 2387 1975
mp 17457 17486 17487
intro 17488
intro 17489
gen 17490
gen 17491
gen 17492
mp 518 17453 17493
intro 17494
= 815 15518
imp 17496 89
all 17497
= 783 122
imp 17499 89
all 17500
imp 17501 89
+ 137 122
+ 17503 1
= 17504 137
imp 17505 89
all 17506
imp 17507 89
spec 97 137 1975
subst 17393 0 17 15995 17509
intro 17510
= 123 0
imp 17512 89
all 17513
imp 17514 89
spec 260 17 1975
+ 122 137
+ 17517 1
+ 0 137
= 17518 17519
imp 17520 89
all 17521
imp 17522 89
+ 0 5
= 4356 17524
imp 17525 89
all 17526
imp 17527 89
= 138 0
imp 17529 89
all 17530
imp 17531 89
imp 17528 17532
= 16667 18
imp 17534 89
all 17535
imp 17536 89
imp 17537 5598
all 17538
spec 176 17 1975
spec 17539 0 17540
spec 17533 122 17541
= 17504 17519
imp 17543 89
all 17544
imp 17545 89
= 17518 17503
imp 17547 89
all 17548
imp 17549 89
+ 137 229
+ 17551 1
+ 229 137
= 17552 17553
imp 17554 89
all 17555
imp 17556 89
+ 17553 1
= 17558 5
imp 17559 89
all 17560
imp 17561 89
= 17552 5
imp 17563 89
all 17564
imp 17565 89
imp 17562 17566
imp 17557 17567
+ 0 122
+ 229 228
+ 17570 1
= 17571 17
imp 17572 89
all 17573
imp 17574 89
= 17571 5
imp 17576 89
all 17577
imp 17578 89
imp 118 17579
imp 17575 17580
all 17581
+ 17 122
spec 135 17583 1975
spec 17582 15518 17584
spec 17568 17569 17585
= 17583 15518
= 17517 1
imp 17588 17566
spec 120 17583 1975
spec 17589 15518 17590
= 1 17503
spec 9512 17 9513
refl 15518
law 17594
subst 17592 15518 17583 17593 17595
mp 17587 17591 17596
mp 17550 17586 17597
= 138 17519
imp 17599 89
all 17600
imp 17601 89
= 17558 229
imp 17603 89
all 17604
imp 17605 89
imp 5602 17562
imp 17606 17607
+ 230 1
= 17609 17
imp 17610 89
all 17611
imp 17612 89
= 17609 5
imp 17614 89
all 17615
imp 17616 89
imp 118 17617
imp 17613 17618
all 17619
spec 135 15518 1975
spec 17620 122 17621
spec 17608 17569 17622
mp 17508 17623 1975
= 122 17569
spec 8647 17569 8648
= 1 17519
spec 3 122 1975
refl 17569
law 17629
subst 17627 17569 122 17628 17630
mp 17625 17626 17631
mp 17602 17624 17632
mp 17546 17598 17633
mp 17523 17542 17634
mp 17515 17516 17635
mp 15911 17511 17636
intro 17637
+ 781 1
= 17639 137
imp 17640 89
all 17641
imp 17642 89
= 17504 781
imp 17644 89
all 17645
imp 17646 89
= 17558 14489
imp 17648 89
all 17649
imp 17650 89
+ 14489 1
= 17652 5
imp 17653 89
all 17654
imp 17655 89
imp 17656 17562
imp 17651 17657
spec 17620 815 17621
spec 17658 122 17659
= 15518 815
= 17503 1
imp 17662 17562
spec 120 15518 1975
spec 17663 815 17664
= 1 781
refl 815
law 17667
subst 17666 815 15518 1975 17668
mp 17661 17665 17669
mp 17647 17660 17670
= 13533 137
imp 17672 89
all 17673
imp 17674 89
= 17639 13532
imp 17676 89
all 17677
imp 17678 89
= 17652 3367
imp 17680 89
all 17681
imp 17682 89
imp 15590 17656
imp 17683 17684
+ 3580 1
= 17686 17
imp 17687 89
all 17688
imp 17689 89
= 17686 5
imp 17691 89
all 17692
imp 17693 89
imp 118 17694
imp 17690 17695
all 17696
spec 135 815 1975
spec 17697 471 17698
spec 17685 122 17699
= 17652 9589
imp 17701 89
all 17702
imp 17703 89
imp 118 17704
imp 15612 17705
spec 15630 1 15645
spec 17706 5 17707
mp 15428 17708 15648
imp 1045 1041
spec 216 5 1975
spec 17710 1 17711
mp 210 17712 1975
mp 214 17709 17713
mp 17679 17700 17714
= 471 122
spec 15687 122 15688
mp 17716 17717 1975
mp 17675 17715 17718
mp 17643 17671 17719
mp 17508 17638 17720
mp 17502 1975 17721
intro 17722
= 9595 137
imp 17724 89
all 17725
imp 17726 89
spec 17725 1 1975
= 14736 17503
= 9602 8263
= 9589 137
imp 17730 17731
+ 1 14644
= 17733 13
= 14644 5
imp 17734 17735
all 17736
spec 46 783 1975
spec 17737 122 17738
spec 17732 137 17739
= 13857 1
+ 13532 783
+ 3367 9589
= 17743 1
* 229 25
* 228 145
= 17746 1
= 17746 9595
refl 17745
law 17749
subst 17748 25 5 1975 17750
subst 17747 781 17503 1975 17751
= 1 17746
* 228 123
+ 3367 9595
= 17754 17755
* 226 8
+ 13866 12217
= 17757 17758
all 17759
spec 74 229 1975
spec 17760 17 17761
spec 17756 1 17762
subst 17753 17745 17742 17763 17750
subst 17744 17745 17503 17752 17764
= 13857 9602
= 1 3367
refl 13532
law 17768
subst 17767 13532 137 1975 17769
refl 14736
law 17771
subst 17766 137 13532 17770 17772
subst 17741 17742 17503 17765 17773
mp 17729 17740 17774
mp 17499 17728 17775
intro 17776
mp 17727 1975 17777
intro 17778
gen 17779
mp 117 1975 17780
intro 17781
dne 17782
mp 17502 1975 17783
intro 17784
mp 210 17723 17785
intro 17786
dne 17787
mp 17502 1975 17788
intro 17789
gen 17790
mp 17498 1975 17791
intro 17792
dne 17793
mp 17461 1975 17794
intro 17795
gen 17796
mp 499 1975 17797
intro 17798
dne 17799
intro 17800
intro 17801
gen 17802
gen 17803
gen 17804
mp 513 17495 17805
intro 17806
= 123 8
imp 17808 477
all 17809
spec 40 5 1975
spec 17810 1 17811
spec 38 51 17812
mp 492 17813 1975
intro 17814
gen 17815
gen 17816
mp 495 17807 17817
intro 17818
= 229 203
imp 17820 89
all 17821
spec 389 137 1975
spec 16025 137 16026
mp 8664 17824 16029
mp 460 1975 1975
intro 17826
intro 17827
mp 465 1975 17828
intro 17829
dne 17830
mp 460 17825 17831
mp 749 17823 17832
= 137 17
imp 477 89
imp 17834 17835
imp 17836 89
= 436 6
imp 17838 89
all 17839
imp 17840 89
* 203 137
+ 17842 122
= 17843 228
imp 17844 89
imp 17841 17845
imp 17846 89
* 203 17
+ 17848 5
= 17849 228
imp 17850 89
imp 183 17851
imp 17852 89
imp 7091 13239
imp 6942 17854
spec 224 137 1975
spec 17855 17 17856
+ 10673 17
= 17858 226
+ 58 137
= 17860 226
imp 17861 1099
imp 17859 17862
imp 13619 17863
= 436 312
imp 17865 89
all 17866
imp 17867 89
+ 11875 122
= 17869 1367
+ 12385 229
= 17871 1367
imp 17872 214
imp 17870 17873
imp 17868 17874
all 17875
= 2835 435
imp 17877 89
all 17878
imp 17879 89
+ 3545 137
= 17881 1400
= 1265 1400
imp 17883 214
imp 17882 17884
imp 17880 17885
all 17886
all 17887
= 443 2903
= 446 2903
imp 17890 214
imp 17889 17891
imp 441 17892
all 17893
all 17894
all 17895
all 17896
spec 455 228 1975
spec 17897 1 17898
spec 8349 5 17899
spec 17888 122 17900
spec 17876 17 17901
spec 17864 137 17902
mp 183 17903 1975
mp 17850 17904 1975
mp 17844 17905 1975
mp 13531 17857 17906
= 2835 178
imp 17908 89
all 17909
imp 17910 89
+ 8491 137
= 17912 226
+ 58 17
= 17914 226
imp 17915 7091
imp 17913 17916
imp 17911 17917
= 3669 312
imp 17919 89
all 17920
imp 17921 89
+ 11875 229
= 17923 1367
+ 12385 122
= 17925 1367
imp 17926 214
imp 17924 17927
imp 17922 17928
all 17929
= 6392 435
imp 17931 89
all 17932
imp 17933 89
+ 3545 228
= 17935 1400
imp 17936 17884
imp 17934 17937
all 17938
all 17939
spec 8349 122 17899
spec 17940 5 17941
spec 17930 137 17942
spec 17918 17 17943
mp 17841 17944 1975
mp 17844 17945 1975
mp 17850 17946 1975
mp 8601 17907 17947
mp 17834 1975 17948
+ 17842 5
= 17843 17950
= 8263 42
imp 17952 17834
spec 8270 5 8271
spec 17953 17842 17954
= 17912 1
= 17858 17914
subst 8230 137 17 17948 8232
refl 17849
law 17959
subst 17957 17 137 17958 17960
= 1 17858
subst 17962 17849 228 1975 17960
subst 6433 17849 17950 17961 17963
subst 17956 228 17950 17964 1975
mp 17951 17955 17965
mp 477 17949 17966
intro 17967
intro 17968
mp 17850 1975 1975
intro 17970
intro 17971
mp 17852 1975 17972
intro 17973
dne 17974
mp 17850 17969 17975
intro 17976
mp 183 1975 1975
intro 17978
intro 17979
mp 17852 1975 17980
intro 17981
dne 17982
mp 183 17977 17983
intro 17984
+ 1639 17
= 17986 226
imp 17987 89
imp 712 17988
imp 17989 89
subst 17990 229 203 1975 1975
mp 17853 17985 17991
intro 17992
mp 17844 1975 1975
intro 17994
intro 17995
mp 17846 1975 17996
intro 17997
dne 17998
mp 17844 17993 17999
intro 18000
mp 17841 1975 1975
intro 18002
intro 18003
mp 17846 1975 18004
intro 18005
dne 18006
mp 17841 18001 18007
intro 18008
+ 3278 137
= 18010 226
imp 18011 89
imp 16007 18012
imp 18013 89
subst 18014 229 203 1975 1975
mp 17847 18009 18015
mp 17837 1975 18016
intro 18017
gen 18018
mp 17822 17833 18019
intro 18020
dne 18021
intro 18022
intro 18023
gen 18024
gen 18025
gen 18026
gen 18027
gen 18028
gen 18029
mp 489 17819 18030
intro 18031
s 8274
+ 18033 1
= 18034 8274
imp 18035 89
all 18036
imp 18037 89
spec 191 443 1975
+ 8293 1
= 18040 8274
imp 18041 89
all 18042
imp 18043 89
= 18034 8293
imp 18045 89
all 18046
imp 18047 89
+ 5344 229
s 18049
+ 18050 1
+ 16326 137
= 18051 18052
imp 18053 89
all 18054
imp 18055 89
+ 18052 1
= 18057 5
imp 18058 89
all 18059
imp 18060 89
= 18051 5
imp 18062 89
all 18063
imp 18064 89
imp 18061 18065
imp 18056 18066
* 2836 137
+ 18068 228
s 18069
+ 18070 1
= 18071 17
imp 18072 89
all 18073
imp 18074 89
= 18071 5
imp 18076 89
all 18077
imp 18078 89
imp 118 18079
imp 18075 18080
all 18081
s 443
spec 135 18083 1975
spec 18082 446 18084
spec 18067 443 18085
+ 4983 437
+ 18087 1
= 18088 8293
imp 18089 89
all 18090
imp 18091 89
= 18034 18087
imp 18093 89
all 18094
imp 18095 89
+ 5344 1466
= 18051 18097
imp 18098 89
all 18099
imp 18100 89
+ 18097 1
= 18102 5
imp 18103 89
all 18104
imp 18105 89
imp 18106 18065
imp 18101 18107
+ 442 435
spec 18082 18109 18084
spec 18108 446 18110
+ 4983 435
+ 18112 1
= 18113 18087
imp 18114 89
all 18115
imp 18116 89
= 18034 18112
imp 18118 89
all 18119
imp 18120 89
+ 5344 437
= 18051 18122
imp 18123 89
all 18124
imp 18125 89
+ 18122 1
= 18127 5
imp 18128 89
all 18129
imp 18130 89
imp 18131 18065
imp 18126 18132
+ 442 312
spec 18082 18134 18084
spec 18133 18109 18135
= 18083 18134
= 18033 1
imp 18138 18065
spec 120 18083 1975
spec 18139 18134 18140
= 1 18112
addS 442 122
law 18143
refl 18134
law 18145
subst 18142 18134 18083 18144 18146
mp 18137 18141 18147
mp 18121 18136 18148
+ 4983 1
= 18150 4983
imp 18151 89
all 18152
imp 18153 89
+ 5344 1
= 18155 5344
imp 18156 89
all 18157
imp 18158 89
+ 5344 5
= 18127 18160
imp 18161 89
all 18162
imp 18163 89
imp 16007 18164
imp 18159 18165
+ 18068 1
= 18167 18068
imp 18168 89
all 18169
imp 18170 89
+ 18068 17
+ 18172 1
+ 18068 5
= 18173 18174
imp 18175 89
all 18176
imp 18177 89
imp 118 18178
imp 18171 18179
all 18180
+ 6506 1
= 18182 122
imp 18183 89
all 18184
imp 18185 89
+ 6506 17
+ 18187 1
= 18188 145
imp 18189 89
all 18190
imp 18191 89
imp 118 18192
imp 18186 18193
all 18194
all 18195
spec 154 442 1975
spec 18196 442 18197
spec 18181 312 18198
spec 18166 435 18199
spec 102 442 1975
mp 18154 18200 18201
mp 441 18202 1975
mp 18117 18149 18203
mp 18096 18111 18204
+ 1612 1
= 18206 8293
imp 18207 89
all 18208
imp 18209 89
= 18088 1612
imp 18211 89
all 18212
imp 18213 89
= 18102 16326
imp 18215 89
all 18216
imp 18217 89
= 16327 5
imp 18219 89
all 18220
imp 18221 89
imp 18222 18106
imp 18218 18223
+ 18068 2836
+ 18225 1
= 18226 17
imp 18227 89
all 18228
imp 18229 89
= 18226 5
imp 18231 89
all 18232
imp 18233 89
imp 118 18234
imp 18230 18235
all 18236
spec 135 18109 1975
spec 18237 445 18238
spec 18224 446 18239
* 437 178
+ 18241 1
= 18242 1612
imp 18243 89
all 18244
imp 18245 89
= 18088 18241
imp 18247 89
all 18248
imp 18249 89
* 1466 312
= 18102 18251
imp 18252 89
all 18253
imp 18254 89
+ 18251 1
= 18256 5
imp 18257 89
all 18258
imp 18259 89
imp 18260 18106
imp 18255 18261
* 435 6
spec 18237 18263 18238
spec 18262 445 18264
= 18109 18263
= 18087 1
imp 18267 18106
spec 120 18109 1975
spec 18268 18263 18269
= 1 18241
mulS 435 5
law 18272
refl 18263
law 18274
subst 18271 18263 18109 18273 18275
mp 18266 18270 18276
mp 18250 18265 18277
= 18256 1765
imp 18279 89
all 18280
imp 18281 89
imp 712 18282
imp 5343 18283
= 6392 2836
imp 18285 89
all 18286
imp 18287 89
= 16336 2837
imp 18289 89
all 18290
imp 18291 89
imp 118 18292
imp 18288 18293
all 18294
= 6405 122
imp 18296 89
all 18297
imp 18298 89
* 2923 17
+ 18300 1
= 18301 158
imp 18302 89
all 18303
imp 18304 89
imp 118 18305
imp 18299 18306
all 18307
all 18308
spec 167 435 1975
spec 18309 435 18310
spec 18295 6 18311
spec 18284 1 18312
mp 5339 18313 5377
mp 196 18314 1975
mp 18246 18278 18315
mp 18214 18240 18316
= 446 446
spec 18208 17 1975
mp 18318 18319 8407
intro 18320
mp 18210 18317 18321
mp 18092 18205 18322
mp 18048 18086 18323
= 446 443
= 8293 1
imp 18326 18061
spec 120 446 1975
spec 18327 443 18328
= 1 8274
refl 443
law 18331
subst 18330 443 229 1975 18332
subst 18326 229 443 18333 1975
mp 18325 18329 18334
mp 18044 18324 18335
mp 18038 18039 18336
intro 18337
mp 196 18338 16484
intro 18339
dne 18340
intro 18341
intro 18342
intro 18343
gen 18344
gen 18345
gen 18346
gen 18347
gen 18348
gen 18349
mp 456 18032 18350
intro 18351
imp 3146 89
spec 219 5 10921
mp 214 18354 17713
spec 13506 1 13507
subst 3146 1 5 1975 3148
mp 114 18356 18357
mp 118 1975 18358
intro 18359
mp 18353 18355 18360
intro 18361
gen 18362
gen 18363
mp 434 18352 18364
intro 18365
= 5576 137
imp 18367 89
imp 335 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
= 414 229
imp 18377 89
imp 294 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
= 7 178
imp 18387 89
all 18388
imp 18389 89
+ 12385 5
= 18391 137
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
imp 18390 18396
imp 18397 89
imp 18398 89
all 18399
spec 412 1 1975
spec 411 17 18401
+ 3545 1
= 18403 229
imp 18404 89
imp 10712 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
+ 442 1
= 18414 228
imp 18415 89
imp 10803 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
spec 18422 1 1975
imp 1264 18393
imp 18426 89
spec 18408 5 1975
mp 18392 8451 1975
intro 18429
mp 18427 18428 18430
intro 18431
mp 18410 18425 18432
intro 18433
mp 18424 1975 18434
intro 18435
gen 18436
mp 18394 1975 18437
intro 18438
dne 18439
intro 18440
mp 18395 1975 1975
intro 18442
intro 18443
mp 18397 1975 18444
intro 18445
dne 18446
mp 18395 18441 18447
intro 18448
mp 18390 1975 1975
intro 18450
intro 18451
mp 18397 1975 18452
intro 18453
dne 18454
mp 18390 18449 18455
intro 18456
mp 18398 18457 1975
mp 18413 1975 18458
intro 18459
gen 18460
mp 18400 18402 18461
intro 18462
dne 18463
subst 18386 203 5 12402 18464
mp 18376 1975 18465
intro 18466
gen 18467
mp 206 12384 18468
intro 18469
dne 18470
intro 18471
gen 18472
gen 18473
mp 427 18366 18474
intro 18475
= 401 178
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
imp 399 18481
imp 18482 89
imp 18483 89
all 18484
imp 18485 89
imp 411 18486
all 18487
= 18391 0
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
imp 18390 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
ind 411
+ 58 0
= 18500 0
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
imp 394 18505
imp 18506 89
spec 18496 0 1975
* 203 0
+ 18509 0
= 18510 0
spec 18502 0 1975
* 6 0
+ 18513 0
= 18514 1
mul0 203
law 18516
add0 18509
law 18518
subst 18515 18509 0 18517 18519
mp 18511 18512 18520
intro 18521
mp 18504 13303 18522
intro 18523
mp 18507 18508 18524
intro 18525
mp 18498 18499 18526
+ 445 5
= 18528 312
imp 18529 89
all 18530
imp 18531 89
imp 18532 89
imp 10712 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
mp 405 1975 1975
intro 18539
intro 18540
mp 407 1975 18541
intro 18542
dne 18543
+ 8277 5
= 18545 435
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
imp 10803 18550
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
= 6 312
imp 18556 89
= 6037 435
imp 18558 89
all 18559
imp 18560 89
+ 445 178
= 18562 312
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 18561 18567
imp 18568 89
spec 18553 6 1975
imp 11643 89
= 6042 5
imp 18572 89
all 18573
imp 18574 89
imp 18571 18575
imp 712 18576
spec 220 6 1975
spec 18577 312 18578
mp 7398 18579 1975
mp 18557 18580 1975
mp 18561 1975 18581
+ 400 6
= 18583 178
spec 18564 1 1975
+ 442 178
= 18586 1
s 401
s 8261
= 18589 203
refl 18588
law 18591
subst 18590 401 17 1975 18592
addS 400 5
law 18594
subst 18587 18588 178 18593 18595
mp 18584 18585 18596
intro 18597
mp 18566 18582 18598
intro 18599
mp 18569 18570 18600
intro 18601
mp 18555 1975 18602
intro 18603
+ 445 0
= 18605 312
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
imp 8668 18610
imp 18611 89
spec 18553 0 1975
spec 394 122 1975
mp 8668 1975 18614
* 312 203
+ 18616 0
= 18617 178
spec 18607 203 1975
+ 18263 0
= 18620 1
+ 400 312
= 18109 1
+ 64 1
+ 64 178
= 18624 18625
= 1 435
subst 13376 6 312 1975 13607
refl 312
law 18629
subst 18627 312 6 18628 18630
+ 58 6
refl 18632
law 18633
subst 18626 6 312 18631 18634
subst 18623 18583 178 18596 18635
mulS 312 1
law 18637
add0 18616
law 18639
subst 18621 18616 18622 18638 18640
subst 18621 18622 178 18636 18641
mp 18618 18619 18642
intro 18643
mp 18609 18615 18644
intro 18645
mp 18612 18613 18646
intro 18647
mp 18555 1975 18648
intro 18649
mp 18557 18604 18650
intro 18651
dne 18652
mp 18555 1975 18653
intro 18654
gen 18655
mp 404 18544 18656
intro 18657
dne 18658
intro 18659
mp 407 1975 8435
intro 18661
dne 18662
mp 399 18660 18663
mp 18538 1975 18664
intro 18665
gen 18666
mp 410 1975 18667
intro 18668
dne 18669
intro 18670
gen 18671
mp 18488 18527 18672
gen 18673
mp 413 18476 18674
intro 18675
spec 16016 1 16017
mp 107 18677 5620
gen 18678
mp 395 18676 18679
intro 18680
spec 208 1 1975
mp 388 3122 1975
mp 3118 18683 3149
intro 18684
mp 202 18682 18685
intro 18686
gen 18687
mp 390 18681 18688
intro 18689
= 17073 1
+ 356 356
+ 18692 1
+ 462 462
+ 18694 5
= 18695 1
+ 2289 2289
+ 5 18697
+ 5 18698
+ 1 18699
* 137 605
+ 366 18701
= 1 18702
= 18702 1
+ 2320 18697
+ 9759 9759
+ 2607 18706
= 18707 1
+ 287 18697
+ 1 18709
+ 322 18706
+ 5 18711
= 18712 8
spec 2403 18697 2407
refl 18710
law 18715
subst 18713 18709 18699 18714 18716
spec 2627 18697 2628
subst 18708 18710 18700 18717 18718
+ 2320 323
+ 2607 18701
= 18721 2625
= 18701 1
+ 355 355
+ 461 461
= 18725 1
+ 2289 355
+ 9759 461
= 18728 9809
refl 18727
law 18730
subst 18729 355 2289 10131 18731
+ 1 461
= 18725 18733
refl 18724
law 18735
subst 18734 355 2289 10131 18736
subst 18726 18727 18697 18732 18737
* 137 123
+ 461 815
= 18739 18740
spec 11966 17 11967
spec 18741 17 18742
subst 18723 18724 18697 18738 18743
refl 18720
law 18745
subst 18722 323 18697 18744 18746
+ 1 18701
= 18702 18748
refl 364
law 18750
subst 18749 363 2320 16424 18751
subst 18704 18720 18705 18747 18752
subst 18704 18705 18700 18719 18753
subst 18703 364 18700 18754 18751
+ 18699 1
+ 17 18706
+ 17 18757
+ 18758 5
= 18759 1
+ 1 18698
+ 5 18761
spec 32 18698 2356
+ 18698 1
+ 5 18764
+ 18757 5
+ 17 18766
= 18767 25
= 18766 1
+ 1 18697
+ 5 18770
spec 32 18697 2356
+ 18697 1
+ 5 18773
+ 18706 5
+ 17 18775
= 18776 25
= 18775 1
+ 2289 11103
+ 9759 8
+ 5 9809
= 18780 18781
spec 10330 1 10331
spec 18782 2289 18783
+ 2289 11102
+ 9759 5
+ 9759 18786
= 18787 9809
spec 9811 1 9812
refl 18785
law 18790
subst 18788 11102 11103 18789 18791
+ 18706 1
+ 9759 9809
= 18793 18794
+ 8979 5
+ 18796 1
= 18797 10326
all 18798
spec 23 2289 1975
spec 18799 2289 18800
spec 18795 1 18801
subst 18778 18785 18779 18792 18802
subst 18778 18779 18770 18784 18803
refl 18774
law 18805
subst 18777 18773 18770 18804 18806
+ 18757 1
+ 17 18793
= 18808 18809
spec 2405 18697 2406
spec 18810 1 18811
subst 18769 18774 18771 18807 18812
subst 18769 18771 18761 18772 18813
refl 18765
law 18815
subst 18768 18764 18761 18814 18816
+ 18758 1
+ 17 18808
= 18818 18819
spec 2405 18698 2406
spec 18820 1 18821
subst 18760 18765 18762 18817 18822
subst 18760 18762 18700 18763 18823
= 18695 13
= 18694 1
+ 9798 9798
+ 10159 10159
= 18828 1
+ 2289 9798
+ 5 18830
+ 9759 10159
+ 17 18832
= 18833 25
+ 9759 25
= 18835 10357
spec 10330 5 10331
spec 18836 2289 18837
refl 18831
law 18839
subst 18834 18830 18698 18838 18840
spec 10358 9798 10359
subst 18829 18831 18699 18841 18842
+ 9798 356
+ 10159 462
= 18845 10356
refl 18844
law 18847
subst 18846 356 9798 10135 18848
+ 1 462
= 18694 18850
refl 18692
law 18852
subst 18851 356 9798 10135 18853
subst 18826 18844 18827 18849 18854
subst 18826 18827 18699 18843 18855
refl 18693
law 18857
subst 18825 18692 18699 18856 18858
subst 18696 18756 18700 18824 18859
subst 18696 18700 364 18755 18860
+ 1829 5
= 18862 18695
= 1 462
subst 18864 356 137 1975 10133
subst 8230 137 356 18865 8232
subst 18863 356 137 18866 18858
subst 18691 18693 364 18861 18867
mp 365 1975 18868
+ 178 178
+ 18870 1
= 18871 327
imp 18872 89
all 18873
imp 18874 89
= 368 18870
imp 18876 89
all 18877
imp 18878 89
+ 605 17
s 18880
+ 18881 1
= 18882 16884
imp 18883 89
all 18884
imp 18885 89
+ 16884 1
= 18887 5
imp 18888 89
all 18889
imp 18890 89
= 18882 5
imp 18892 89
all 18893
imp 18894 89
imp 18891 18895
imp 18886 18896
+ 235 122
s 18898
+ 18899 1
= 18900 17
imp 18901 89
all 18902
imp 18903 89
= 18900 5
imp 18905 89
all 18906
imp 18907 89
imp 118 18908
imp 18904 18909
all 18910
s 363
spec 135 18912 1975
spec 18911 2713 18913
spec 18897 759 18914
+ 322 6
+ 18916 1
= 18917 18870
imp 18918 89
all 18919
imp 18920 89
= 368 18916
imp 18922 89
all 18923
imp 18924 89
+ 605 178
= 18882 18926
imp 18927 89
all 18928
imp 18929 89
+ 18926 1
= 18931 5
imp 18932 89
all 18933
imp 18934 89
imp 18935 18895
imp 18930 18936
+ 287 203
spec 18911 18938 18913
spec 18937 2713 18939
= 18912 18938
= 367 1
imp 18942 18895
spec 120 18912 1975
spec 18943 18938 18944
= 1 18916
= 18916 1
+ 287 384
+ 322 2110
= 18949 1
+ 5 2241
+ 17 2110
+ 17 18952
= 18953 25
= 18952 1
spec 2368 1 2369
subst 18955 2242 2469 11636 18956
refl 18951
law 18958
subst 18954 2241 2469 18957 18959
spec 2403 384 2407
subst 18950 18951 2483 18960 18961
subst 18950 2483 2480 2496 18962
= 18916 2401
refl 18938
law 18965
subst 18964 203 384 2792 18966
subst 18947 18948 2480 18963 18967
subst 18946 18938 2480 18968 18966
s 2320
= 1 2613
+ 2320 0
s 18972
+ 2607 0
s 18974
= 18975 203
add0 2320
law 18977
refl 18973
law 18979
subst 18976 18972 2320 18978 18980
addS 2320 0
law 18982
subst 2616 18973 18970 18981 18983
refl 2611
law 18985
subst 18971 2611 18970 18984 18986
= 367 203
refl 18912
law 18989
subst 18988 363 2320 16424 18990
subst 18942 18970 2611 18987 18991
subst 18942 2611 2480 2631 18992
subst 18942 2480 18938 18969 18993
mp 18941 18945 18994
mp 18925 18940 18995
+ 322 326
+ 18997 1
= 18998 18870
imp 18999 89
all 19000
imp 19001 89
= 18917 18997
imp 19003 89
all 19004
imp 19005 89
= 18931 17061
imp 19007 89
all 19008
imp 19009 89
+ 17061 1
= 19011 5
imp 19012 89
all 19013
imp 19014 89
imp 19015 18935
imp 19010 19016
+ 235 312
+ 19018 1
= 19019 17
imp 19020 89
all 19021
imp 19022 89
= 19019 5
imp 19024 89
all 19025
imp 19026 89
imp 118 19027
imp 19023 19028
all 19029
+ 287 326
spec 135 18938 1975
spec 19030 19031 19032
spec 19017 2713 19033
= 16525 605
imp 19035 89
all 19036
imp 19037 89
= 18931 606
imp 19039 89
all 19040
imp 19041 89
imp 196 19042
imp 19038 19043
+ 236 1
= 19045 16372
imp 19046 89
all 19047
imp 19048 89
imp 118 19049
imp 16706 19050
all 19051
= 16707 122
imp 19053 89
all 19054
imp 19055 89
+ 16369 1
= 19057 145
imp 19058 89
all 19059
imp 19060 89
imp 118 19061
imp 19056 19062
all 19063
all 19064
spec 154 287 1975
spec 19065 287 19066
spec 19052 203 19067
spec 19044 326 19068
spec 102 287 1975
mp 16573 19069 19070
spec 185 1 1975
spec 184 51 19072
mp 361 19073 1975
mp 663 19071 19074
mp 19006 19034 19075
= 19031 2713
= 18997 1
imp 19078 19015
spec 120 19031 1975
spec 19079 2713 19080
+ 51 2153
= 1 18870
= 18870 1
+ 4274 4274
= 19085 1
+ 17 4274
+ 51 19087
= 19088 384
refl 2763
law 19090
subst 19089 2435 2153 2436 19091
spec 11638 2110 11639
subst 19086 2763 19082 19092 19093
+ 4274 178
= 19095 11637
refl 2772
law 19097
subst 19096 6 2110 11658 19098
+ 1 178
= 18870 19100
refl 2713
law 19102
subst 19101 6 2110 11658 19103
subst 19084 2772 2760 19099 19104
subst 19084 2760 19082 19094 19105
subst 19083 2713 19082 19106 19103
+ 287 2089
+ 322 2089
= 19109 1
+ 5 12873
+ 51 4274
+ 17 19112
= 19113 1
spec 2368 2110 2369
subst 19114 2763 19082 19092 19115
+ 5 2089
+ 5 19117
+ 17 2089
+ 17 19119
= 19120 25
= 19119 1
+ 51 2437
= 19123 384
refl 13111
law 19125
subst 19124 490 2110 2440 19126
spec 2368 51 2369
subst 19122 13111 12873 19127 19128
refl 19118
law 19130
subst 19121 19117 12873 19129 19131
spec 2403 2089 2407
subst 19110 19118 19111 19132 19133
subst 19110 19111 19082 19116 19134
= 18997 2401
refl 19031
law 19137
subst 19136 326 2089 2135 19138
subst 19078 19108 19082 19135 19139
subst 19078 19082 2713 19107 19140
mp 19077 19081 19141
mp 19002 19076 19142
mp 18921 18996 19143
mp 18879 18915 19144
= 18871 18870
imp 19146 89
all 19147
imp 19148 89
= 18887 16884
imp 19150 89
all 19151
imp 19152 89
imp 18891 18891
imp 19153 19154
= 16845 17
imp 19156 89
all 19157
imp 19158 89
= 16845 5
imp 19160 89
all 19161
imp 19162 89
imp 118 19163
imp 19159 19164
all 19165
spec 135 2713 1975
spec 19166 2713 19167
spec 19155 759 19168
= 2713 2713
imp 19084 18891
spec 120 2713 1975
spec 19171 2713 19172
mp 19170 19173 19103
mp 19149 19169 19174
= 362 327
imp 19176 89
all 19177
imp 19178 89
= 18871 235
imp 19180 89
all 19181
imp 19182 89
= 18887 232
imp 19184 89
all 19185
imp 19186 89
imp 16711 18891
imp 19187 19188
spec 19166 605 19167
spec 19189 759 19190
= 18887 1188
imp 19192 89
all 19193
imp 19194 89
imp 712 19195
imp 460 19196
= 436 228
imp 19198 89
all 19199
imp 19200 89
+ 228 5
= 16747 19202
imp 19203 89
all 19204
imp 19205 89
imp 118 19206
imp 19201 19207
all 19208
+ 437 17
+ 19210 1
= 19211 145
imp 19212 89
all 19213
imp 19214 89
imp 118 19215
imp 15916 19216
all 19217
all 19218
spec 154 6 1975
spec 19219 122 19220
spec 19209 6 19221
spec 19197 122 19222
mp 354 19223 1975
mp 354 19224 1975
mp 19183 19191 19225
= 605 759
= 235 1
imp 19228 16711
spec 120 605 1975
spec 19229 759 19230
= 1 327
= 327 1
* 2089 137
= 19234 1
+ 5997 5997
= 19236 1
+ 137 5997
= 19238 138
refl 15299
law 19240
subst 19239 5472 122 8651 19241
+ 1 5997
= 19236 19243
refl 15296
law 19245
subst 19244 5472 122 8651 19246
subst 19237 15299 605 19242 19247
spec 2109 122 2116
subst 19235 15296 605 19248 19249
= 327 3241
refl 759
law 19252
subst 19251 326 2089 2135 19253
subst 19233 15293 605 19250 19254
subst 19232 759 605 19255 19253
mp 19227 19231 19256
mp 19179 19226 19257
mp 18875 19175 19258
mp 18875 19145 19259
mp 372 18869 19260
intro 19261
intro 19262
intro 19263
intro 19264
gen 19265
gen 19266
gen 19267
gen 19268
gen 19269
mp 383 18690 19270
intro 19271
+ 5 137
s 19273
+ 19274 1
= 19275 235
imp 19276 89
all 19277
imp 19278 89
+ 2317 1
= 19280 1188
imp 19281 89
all 19282
imp 19283 89
imp 19284 911
spec 320 1 1975
spec 319 122 19286
spec 19285 122 19287
= 7 232
imp 19289 89
all 19290
imp 19291 89
= 1 4355
refl 123
law 19294
subst 19293 123 5 1975 19295
subst 478 123 4302 16693 19296
subst 712 759 605 19255 1975
subst 19292 5 4302 19297 19298
mp 19279 19288 19299
mp 335 1975 19300
s 605
* 137 19302
+ 19303 5
= 19304 1
+ 123 323
+ 4355 18701
= 19307 1
+ 17 18701
= 18748 19309
refl 324
law 19311
subst 19310 5 123 19296 19312
subst 19308 324 137 1975 19313
+ 2289 122
+ 2289 19315
+ 1 19316
= 1 19307
+ 4302 18697
+ 19273 18706
= 19320 1
+ 122 18697
+ 1 19322
+ 137 18706
+ 5 19324
= 19325 8
= 19324 1
+ 122 2289
+ 2289 19328
+ 137 9759
+ 9759 19330
= 19331 9809
spec 9512 2289 9513
refl 19329
law 19334
subst 19332 19328 19315 19333 19335
+ 137 9809
+ 9759 138
= 19337 19338
spec 9524 2289 9525
spec 19339 2289 19340
subst 19327 19329 19316 19336 19341
refl 19323
law 19343
subst 19326 19322 19316 19342 19344
+ 19273 1
= 19346 4337
spec 22 122 2257
spec 19347 18697 19348
subst 19321 19323 19317 19345 19349
+ 4302 323
+ 19273 18701
= 19352 19346
refl 19351
law 19354
subst 19353 323 18697 18744 19355
= 19307 18748
refl 19306
law 19358
subst 19357 123 4302 16693 19359
subst 19308 19351 19319 19356 19360
subst 19308 19319 19317 19350 19361
subst 19318 19306 19317 19362 19359
+ 19316 1
+ 9759 137
+ 9759 19365
+ 19366 5
= 19367 1
+ 1 19315
+ 2289 19369
spec 18782 19315 18783
+ 19315 1
+ 2289 19372
+ 19365 5
+ 9759 19374
= 19375 9809
= 19374 1
+ 2289 4302
spec 18782 122 18783
+ 2289 123
+ 9759 4355
= 19381 9809
refl 19380
law 19383
subst 19382 123 4302 16693 19384
+ 19365 1
= 19386 19338
spec 18799 122 18800
spec 19387 1 19388
subst 19377 19380 19378 19385 19389
subst 19377 19378 19369 19379 19390
refl 19373
law 19392
subst 19376 19372 19369 19391 19393
+ 19366 1
+ 9759 19386
= 19395 19396
spec 18799 19315 18800
spec 19397 1 19398
subst 19368 19373 19370 19394 19399
subst 19368 19370 19317 19371 19400
= 19304 13
= 19303 1
* 122 2328
* 137 16969
= 19405 1
+ 9931 323
+ 15564 18701
= 19408 1
+ 122 323
+ 137 18701
= 19411 138
refl 19410
law 19413
subst 19412 323 18697 18744 19414
= 19408 18748
spec 53 122 1975
refl 19407
law 19418
subst 19416 9931 122 19417 19419
subst 19409 19410 19322 19415 19420
* 137 384
+ 15564 815
= 19422 19423
spec 11966 51 11967
spec 19424 322 19425
subst 19406 19407 19322 19421 19426
subst 19406 19322 19316 19342 19427
= 19303 815
= 19302 1
= 16972 1
spec 4335 17 4341
= 16980 123
refl 2438
law 19434
subst 19433 2437 4274 4305 19435
= 16525 16690
spec 4358 17 4359
spec 19437 51 19438
subst 19431 2438 19087 19436 19439
subst 19431 19087 2328 19432 19440
= 1 16972
+ 605 0
s 19443
= 19444 203
add0 322
law 19446
refl 2449
law 19448
subst 19445 2448 322 19447 19449
addS 322 0
law 19451
subst 19431 2449 336 19450 19452
refl 2433
law 19454
subst 19442 2433 336 19453 19455
subst 19430 2433 2328 19441 19456
refl 337
law 19458
subst 19429 336 2328 19457 19459
subst 19403 19404 19316 19428 19460
refl 338
law 19462
subst 19402 337 19316 19461 19463
subst 19305 19364 19317 19401 19464
subst 19305 19317 19306 19363 19465
subst 19305 19306 137 19314 19466
mp 339 19301 19467
intro 19468
intro 19469
intro 19470
intro 19471
gen 19472
gen 19473
gen 19474
gen 19475
gen 19476
mp 350 19272 19477
intro 19478
+ 16785 1
= 19480 18
imp 19481 89
all 19482
imp 19483 89
+ 435 5
+ 19485 1
= 19486 145
imp 19487 89
all 19488
imp 19489 89
imp 19490 602
+ 11792 1
= 19492 18
imp 19493 89
all 19494
imp 19495 89
= 2835 17
imp 19497 89
all 19498
imp 19499 89
imp 19496 19500
all 19501
spec 176 178 1975
spec 19502 5 19503
spec 19491 1 19504
= 19480 306
imp 19506 89
all 19507
imp 19508 89
= 16747 618
imp 19510 89
all 19511
imp 19512 89
= 619 5
imp 19514 89
all 19515
imp 19516 89
= 16747 5
imp 19518 89
all 19519
imp 19520 89
imp 19517 19521
imp 19513 19522
= 16762 17
imp 19524 89
all 19525
imp 19526 89
imp 118 16766
imp 19527 19528
all 19529
s 25
spec 135 179 1975
spec 19530 19531 19532
spec 19523 8 19533
= 179 19531
= 16785 1
imp 19536 19521
spec 120 179 1975
spec 19537 19531 19538
s 123
= 313 19540
spec 11 17 1975
spec 19541 1 19542
mp 19535 19539 19543
mp 19509 19534 19544
mp 311 19545 1975
mp 19484 19505 19546
intro 19547
gen 19548
gen 19549
gen 19550
mp 321 19479 19551
intro 19552
mp 294 1975 1975
+ 323 5
= 19555 1
+ 1 2159
= 1 324
= 324 8
= 323 1
= 18724 1
= 18727 11102
refl 2196
law 19563
subst 19562 69 2158 11308 19564
= 18724 11432
refl 2143
law 19567
subst 19566 69 2158 11308 19568
subst 19561 2196 2159 19565 19569
spec 12129 5 12130
subst 19560 2143 2159 19570 19571
refl 289
law 19573
subst 19559 288 2159 19572 19574
subst 19558 289 19557 19575 19574
+ 18697 5
= 19577 1
+ 1 2158
+ 2158 19579
+ 5 11102
= 2292 19581
all 18782
spec 34 2158 1975
spec 19583 1 19584
spec 19582 2158 19585
+ 2289 2290
= 19587 11102
spec 11104 1 11105
refl 2287
law 19590
subst 19588 2166 19579 19589 19591
= 18773 18785
+ 18786 1
= 19594 18780
all 19595
spec 23 2158 1975
spec 19596 2158 19597
spec 19593 1 19598
subst 19578 2287 19580 19592 19599
subst 19578 19580 19557 19586 19600
= 19555 13
refl 295
law 19603
subst 19602 288 2159 19572 19604
subst 19556 2286 19557 19601 19605
subst 19556 19557 289 19576 19606
subst 19556 289 122 1975 19607
mp 296 19554 19608
intro 19609
intro 19610
intro 19611
gen 19612
gen 19613
gen 19614
gen 19615
mp 305 19553 19616
intro 19617
= 4035 1
imp 1099 5469
imp 1313 19620
spec 224 17 1975
spec 19621 5 19622
spec 125 1 1975
mp 115 19624 1975
intro 19625
mp 127 19623 19626
mp 265 19627 1975
subst 4859 17 5 19628 4867
subst 19619 5 17 19629 11648
intro 19630
mp 277 1975 19631
intro 5623
mp 279 19632 19633
intro 19634
intro 19635
gen 19636
gen 19637
gen 19638
mp 286 19618 19639
intro 19640
mp 266 1975 13839
spec 260 1 1975
+ 0 17
= 2500 19644
imp 19645 89
all 19646
imp 19647 89
= 19 17524
imp 19649 89
all 19650
imp 19651 89
= 25 0
imp 19653 89
all 19654
imp 19655 89
imp 19652 19656
spec 176 1 1975
spec 175 0 19658
spec 19657 5 19659
= 123 19644
imp 19661 89
all 19662
imp 19663 89
= 2500 122
imp 19665 89
all 19666
imp 19667 89
+ 17583 1
= 19669 137
imp 19670 89
all 19671
imp 19672 89
= 19669 5
imp 19674 89
all 19675
imp 19676 89
imp 1313 19677
imp 19673 19678
= 17518 17
imp 19680 89
all 19681
imp 19682 89
= 17518 5
imp 19684 89
all 19685
imp 19686 89
imp 118 19687
imp 19683 19688
all 19689
spec 135 13 1975
spec 19690 17 19691
spec 19679 17524 19692
= 13 17
= 2340 1
imp 19695 19677
spec 120 13 1975
spec 19696 17 19697
= 1 18
refl 8
law 19700
subst 19699 8 13 2387 19701
subst 19695 8 17 1975 19702
mp 19694 19698 19703
mp 19668 19693 19704
= 25 19644
imp 19706 89
all 19707
imp 19708 89
imp 131 1313
imp 142 19710
spec 5605 5 5606
spec 19711 17524 19712
mp 127 19713 1975
= 5 17524
spec 13506 17524 13507
= 1 19644
spec 3 5 1975
refl 17524
law 19719
subst 19717 17524 5 19718 19720
mp 19715 19716 19721
mp 19709 19714 19722
mp 19664 19705 19723
mp 19648 19660 19724
mp 259 19643 19725
intro 19726
mp 267 19642 19727
intro 19728
intro 19729
gen 19730
gen 19731
gen 19732
mp 274 19641 19733
intro 19734
spec 224 1 1975
spec 223 0 19736
mp 259 19737 1975
mp 107 19738 5620
intro 19739
gen 19740
mp 261 19735 19741
intro 19742
+ 241 235
+ 244 235
= 19744 19745
+ 1367 1367
+ 19747 137
+ 19748 5
+ 19749 1
+ 240 17
+ 19751 1
= 19750 19752
= 19749 19751
imp 19753 19754
+ 1400 1400
+ 19756 229
+ 19757 17
+ 19758 1
= 19759 8
= 19758 5
imp 19760 19761
all 19762
spec 40 241 1975
spec 19763 244 19764
spec 19755 235 19765
+ 19749 232
= 19767 1
+ 227 227
+ 19769 122
+ 19770 1
+ 1367 229
+ 19772 19772
+ 19773 137
+ 19774 5
= 19775 1
+ 230 230
+ 19777 122
+ 19778 1
+ 226 228
+ 19780 19780
+ 19781 137
+ 19782 5
= 19783 1
+ 242 234
+ 16870 5
+ 239 19786
= 19787 1
+ 242 237
+ 233 17
+ 239 19790
= 19791 1
+ 137 242
+ 137 19793
+ 17 19794
+ 5 19795
+ 19751 232
= 1 19797
= 19797 1
+ 17 242
+ 5 19800
+ 19801 235
+ 122 239
+ 17 19803
+ 19804 232
= 19805 1
+ 19800 235
+ 5 19807
+ 19803 232
+ 17 19809
= 19810 25
= 19809 1
+ 242 235
+ 17 19813
+ 239 232
+ 122 19815
= 19816 123
= 19815 1
+ 137 228
+ 137 19819
+ 228 19820
+ 229 226
+ 229 19822
+ 226 19823
= 19824 1
+ 228 19819
+ 137 19826
+ 226 19822
+ 229 19828
= 19829 750
+ 226 750
+ 229 2982
= 19831 19832
spec 15139 137 15140
spec 19833 228 19834
refl 19827
law 19836
subst 19830 19826 19793 19835 19837
spec 19833 19819 19834
subst 19825 19827 19794 19838 19839
+ 228 235
+ 228 19841
+ 226 232
+ 226 19843
= 19844 2982
= 19843 1
+ 137 1722
+ 229 4397
= 19848 750
spec 15084 137 15085
refl 19847
law 19851
subst 19849 1722 19819 19850 19852
spec 19833 137 19834
subst 19846 19847 19820 19853 19854
refl 19842
law 19856
subst 19845 19841 19820 19855 19857
+ 226 2982
= 17094 19859
+ 8762 1
= 19861 15136
all 19862
spec 23 228 1975
spec 19863 228 19864
spec 19860 235 19865
subst 19818 19842 19821 19858 19866
subst 19818 19821 19794 19840 19867
refl 19814
law 19869
subst 19817 19813 19794 19868 19870
+ 19803 1
+ 122 17094
= 19872 19873
spec 4358 242 4359
spec 19874 235 19875
subst 19812 19814 19795 19871 19876
refl 19808
law 19878
subst 19811 19807 19795 19877 19879
+ 19804 1
+ 17 19872
= 19881 19882
spec 2405 19800 2406
spec 19883 235 19884
subst 19806 19808 19796 19880 19885
+ 1 232
= 19797 19887
= 19751 1
+ 19800 5
+ 19803 17
= 19891 1
+ 5 242
+ 17 19893
spec 9802 242 9803
+ 17 17086
+ 122 17099
= 19897 123
= 17099 1
+ 5 228
+ 228 19900
+ 226 25
+ 17 2982
= 19902 19903
spec 15139 5 15140
spec 19904 228 19905
+ 228 19202
+ 226 17
+ 226 19908
= 19909 2982
spec 15084 5 15085
refl 19907
law 19912
subst 19910 19202 19900 19911 19913
spec 19860 5 19865
subst 19899 19907 19901 19914 19915
subst 19899 19901 19893 19906 19916
refl 19896
law 19918
subst 19898 17086 19893 19917 19919
spec 19874 5 19875
subst 19892 19896 19894 19920 19921
subst 19892 19894 19801 19895 19922
= 19751 42
= 240 1
+ 17 228
+ 228 19926
+ 226 123
+ 122 2982
= 19928 19929
spec 15139 17 15140
spec 19930 228 19931
+ 228 8940
+ 226 8948
= 19934 2982
spec 15084 17 15085
refl 19933
law 19937
subst 19935 8940 19926 19936 19938
spec 19860 17 19865
subst 19925 19933 19927 19939 19940
subst 19925 19927 19800 19932 19941
refl 244
law 19943
subst 19924 243 19800 19942 19944
subst 19889 19890 19801 19923 19945
refl 19745
law 19947
subst 19888 244 19801 19946 19948
subst 19799 19802 19796 19886 19949
subst 19798 19745 19796 19950 19948
+ 5 16966
+ 242 19952
+ 17 16678
+ 239 19954
= 19955 1
+ 17 19820
+ 5 19957
+ 228 19958
+ 122 19823
+ 17 19960
+ 226 19961
= 19962 1
+ 228 19957
+ 5 19964
+ 226 19960
+ 17 19966
= 19967 25
= 19966 1
+ 17 19821
+ 122 19824
= 19971 123
refl 19970
law 19973
subst 19972 19821 19794 19840 19974
spec 19930 19820 19931
subst 19969 19970 19795 19975 19976
refl 19965
law 19978
subst 19968 19964 19795 19977 19979
spec 19904 19957 19905
subst 19963 19965 19796 19980 19981
+ 228 19952
+ 228 19983
+ 226 19954
+ 226 19985
= 19986 2982
= 19985 1
+ 228 16966
+ 5 19989
+ 226 16678
+ 17 19991
= 19992 25
= 19991 1
+ 17 19841
+ 122 19843
= 19996 123
refl 19995
law 19998
subst 19997 19841 19820 19855 19999
spec 19930 235 19931
subst 19994 19995 19957 20000 20001
refl 19990
law 20003
subst 19993 19989 19957 20002 20004
spec 19904 16966 19905
subst 19988 19990 19958 20005 20006
refl 19984
law 20008
subst 19987 19983 19958 20007 20009
spec 19860 19952 19865
subst 19956 19984 19959 20010 20011
subst 19956 19959 19796 19982 20012
= 19791 17094
= 19790 1
+ 16966 5
+ 16678 17
= 20017 1
+ 5 235
+ 17 20019
spec 9802 235 9803
+ 17 16372
+ 122 16369
= 20023 123
= 16369 1
+ 137 19273
+ 229 25
+ 17 750
= 20027 20028
spec 4295 5 4296
spec 20029 137 20030
+ 229 6882
= 20032 750
spec 4283 5 4284
refl 16691
law 20035
subst 20033 4355 19273 20034 20036
+ 229 750
= 16707 20038
+ 19202 1
= 20040 4292
all 20041
spec 23 137 1975
spec 20042 137 20043
spec 20039 5 20044
subst 20025 16691 20026 20037 20045
subst 20025 20026 20019 20031 20046
refl 20022
law 20048
subst 20024 16372 20019 20047 20049
+ 16678 1
+ 122 16707
= 20051 20052
spec 4358 235 4359
spec 20053 5 20054
subst 20018 20022 20020 20050 20055
subst 20018 20020 19952 20021 20056
= 19790 42
= 233 1
+ 229 123
= 20060 4353
spec 4295 17 4296
spec 20061 137 20062
+ 229 4266
= 20064 750
refl 16660
law 20066
subst 20065 143 4269 4285 20067
spec 20039 17 20044
subst 20059 16660 16929 20068 20069
subst 20059 16929 16966 20063 20070
refl 237
law 20072
subst 20058 236 16966 20071 20073
subst 20015 20016 19952 20057 20074
refl 19789
law 20076
subst 20014 237 19952 20075 20077
subst 19792 19953 19796 20013 20078
subst 19792 19796 19745 19951 20079
= 17094 19791
= 1 19786
refl 234
law 20083
subst 20082 234 237 1975 20084
subst 20081 237 234 20085 20077
subst 19788 19789 19745 20080 20086
+ 229 242
+ 229 20088
+ 122 20089
+ 1 20090
= 1 19787
+ 1 16678
+ 242 20093
+ 5 19793
+ 239 20095
= 20096 1
+ 229 17570
+ 122 20098
+ 1 20099
+ 228 20100
+ 228 226
+ 228 20102
+ 137 20103
+ 5 20104
+ 226 20105
= 20106 1
+ 228 20099
+ 1 20108
+ 226 20104
+ 5 20110
= 20111 8
= 20110 1
+ 228 20098
+ 122 20114
+ 226 20103
+ 137 20116
= 20117 138
= 20116 1
+ 228 17570
+ 229 20120
+ 226 20102
+ 228 20122
= 20123 2894
+ 226 2894
+ 228 2982
= 20125 20126
spec 15139 229 15140
spec 20127 228 20128
refl 20121
law 20130
subst 20124 20120 20088 20129 20131
spec 20127 17570 20128
subst 20119 20121 20089 20132 20133
refl 20115
law 20135
subst 20118 20114 20089 20134 20136
+ 226 138
+ 137 2982
= 20138 20139
spec 15139 122 15140
spec 20140 20098 20141
subst 20113 20115 20090 20137 20142
refl 20109
law 20144
subst 20112 20108 20090 20143 20145
+ 226 8
+ 5 2982
= 20147 20148
spec 15139 1 15140
spec 20149 20099 20150
subst 20107 20109 20091 20146 20151
+ 228 20093
+ 228 20153
+ 226 20095
+ 226 20155
= 20156 2982
= 20155 1
+ 228 16678
+ 1 20159
+ 226 19793
+ 5 20161
= 20162 8
= 20161 1
+ 228 232
+ 122 20165
+ 226 242
+ 137 20167
= 20168 138
= 20167 1
+ 229 230
+ 228 19780
= 20172 2894
spec 15084 229 15085
refl 20171
law 20175
subst 20173 230 17570 20174 20176
spec 20127 229 20128
subst 20170 20171 20098 20177 20178
refl 20166
law 20180
subst 20169 20165 20098 20179 20181
spec 20140 232 20141
subst 20164 20166 20099 20182 20183
refl 20160
law 20185
subst 20163 20159 20099 20184 20186
spec 20149 16678 20150
subst 20158 20160 20100 20187 20188
refl 20154
law 20190
subst 20157 20153 20100 20189 20191
spec 19860 20093 19865
subst 20097 20154 20101 20192 20193
subst 20097 20101 20091 20152 20194
= 19787 17094
= 19786 1
+ 19793 5
= 20198 1
+ 122 19887
spec 4338 232 9532
+ 137 17086
= 20202 138
= 17086 1
+ 229 4282
all 20149
spec 34 229 1975
spec 20206 1 20207
spec 4294 229 20208
= 19907 2894
spec 9239 1 9240
refl 20038
law 20212
subst 20210 750 4282 20211 20213
+ 228 2894
= 17080 20215
+ 226 5
+ 20217 1
= 20218 20147
all 20219
spec 23 229 1975
spec 20220 229 20221
spec 20216 1 20222
subst 20204 20038 20205 20214 20223
subst 20204 20205 19887 20209 20224
refl 20052
law 20226
subst 20203 16707 19887 20225 20227
+ 19793 1
+ 137 17080
= 20229 20230
spec 16669 232 16670
spec 20231 1 20232
subst 20199 20052 20200 20228 20233
subst 20199 20200 20093 20201 20234
= 19786 13
= 16870 1
+ 229 4328
+ 228 138
+ 137 2894
= 20239 20240
spec 20206 122 20207
spec 20241 229 20242
+ 228 1722
= 20244 2894
spec 9239 122 9240
refl 20064
law 20247
subst 20245 4266 4328 20246 20248
spec 20216 122 20222
subst 20237 20064 20238 20249 20250
subst 20237 20238 16678 20243 20251
subst 20236 233 16678 20252 20084
subst 20197 20051 20093 20235 20253
refl 19785
law 20255
subst 20196 234 20093 20254 20256
subst 19788 20094 20091 20195 20257
subst 20092 19785 20091 20258 20256
+ 20090 1
+ 228 239
+ 228 20261
+ 137 20262
+ 20263 5
= 20264 1
+ 1 20089
+ 122 20266
spec 4338 20089 9532
+ 20089 1
+ 122 20269
+ 20262 5
+ 137 20271
= 20272 138
= 20271 1
+ 1 20088
+ 229 20275
spec 4294 20088 20208
+ 20088 1
+ 229 20278
+ 20261 5
+ 228 20280
= 20281 2894
= 20280 1
+ 1 242
+ 229 20284
spec 4294 242 20208
+ 229 17080
+ 239 5
+ 228 20288
= 20289 2894
= 20288 1
+ 228 9238
spec 20149 228 20150
+ 226 20217
= 20294 2982
spec 15084 1 15085
refl 20215
law 20297
subst 20295 2894 9238 20296 20298
spec 19860 1 19865
subst 20291 20215 20292 20299 20300
subst 20291 20292 20284 20293 20301
refl 20287
law 20303
subst 20290 17080 20284 20302 20304
+ 20261 1
+ 228 17094
= 20306 20307
spec 20220 242 20221
spec 20308 1 20309
subst 20283 20287 20285 20305 20310
subst 20283 20285 20275 20286 20311
refl 20279
law 20313
subst 20282 20278 20275 20312 20314
+ 20262 1
+ 228 20306
= 20316 20317
spec 20220 20088 20221
spec 20318 1 20319
subst 20274 20279 20276 20315 20320
subst 20274 20276 20266 20277 20321
refl 20270
law 20323
subst 20273 20269 20266 20322 20324
+ 20263 1
+ 137 20316
= 20326 20327
spec 16669 20089 16670
spec 20328 1 20329
subst 20265 20270 20267 20325 20330
subst 20265 20267 20091 20268 20331
= 19783 13
= 19782 1
+ 20089 122
+ 20262 137
= 20336 1
+ 122 20088
+ 229 20338
spec 20241 20088 20242
+ 20088 122
+ 229 20341
+ 20261 137
+ 228 20343
= 20344 2894
= 20343 1
+ 122 242
+ 229 20347
spec 20241 242 20242
+ 242 122
+ 229 20350
+ 239 137
+ 228 20352
= 20353 2894
= 20352 1
+ 122 228
+ 228 20356
spec 20140 228 20141
+ 228 6896
+ 226 227
= 20360 2982
spec 15084 122 15085
refl 20359
law 20363
subst 20361 6896 20356 20362 20364
spec 19860 122 19865
subst 20355 20359 20357 20365 20366
subst 20355 20357 20347 20358 20367
refl 20351
law 20369
subst 20354 20350 20347 20368 20370
spec 20308 122 20309
subst 20346 20351 20348 20371 20372
subst 20346 20348 20338 20349 20373
refl 20342
law 20375
subst 20345 20341 20338 20374 20376
spec 20318 122 20319
subst 20337 20342 20339 20377 20378
subst 20337 20339 20090 20340 20379
= 19782 8263
= 19781 1
+ 17570 17570
+ 20102 20102
= 20384 1
+ 20102 1
= 20386 20126
spec 20220 228 20221
spec 20387 17570 20388
subst 20385 20121 20089 20132 20389
+ 17570 230
+ 20102 19780
= 20392 20386
refl 20391
law 20394
subst 20393 230 17570 20174 20395
+ 1 19780
= 19781 20397
refl 19777
law 20399
subst 20398 230 17570 20174 20400
subst 20382 20391 20383 20396 20401
subst 20382 20383 20089 20390 20402
refl 19778
law 20404
subst 20381 19777 20089 20403 20405
subst 20334 20335 20090 20380 20406
refl 19779
law 20408
subst 20333 19778 20090 20407 20409
subst 19784 20260 20091 20332 20410
subst 19784 20091 19785 20259 20411
subst 19784 19785 19745 20087 20412
+ 1829 137
+ 20414 5
= 20415 19783
= 1 19772
refl 227
law 20418
subst 20417 227 230 1975 20419
subst 20416 230 227 20420 20409
subst 19776 19779 19745 20413 20421
+ 137 239
+ 137 20423
+ 122 20424
+ 1 20425
= 1 19775
+ 20425 1
+ 229 19747
+ 229 20429
+ 137 20430
+ 20431 5
= 20432 1
+ 1 20424
+ 122 20434
spec 4338 20424 9532
+ 20424 1
+ 122 20437
+ 20430 5
+ 137 20439
= 20440 138
= 20439 1
+ 1 20423
+ 137 20443
spec 4295 1 4296
spec 9523 20423 20445
+ 20423 1
+ 137 20447
+ 20429 5
+ 229 20449
= 20450 750
= 20449 1
+ 1 239
+ 137 20453
spec 9523 239 20445
+ 137 17094
+ 19747 5
+ 229 20457
= 20458 750
= 20457 1
+ 226 15083
+ 1400 8
+ 1400 1
+ 5 20463
= 20462 20464
all 20465
spec 34 226 1975
spec 20466 1 20467
spec 15138 226 20468
+ 1367 8762
= 20470 5173
+ 1 1367
= 5173 20472
spec 15 226 1975
spec 20473 1 20474
refl 19859
law 20476
subst 20471 2982 15083 20475 20477
+ 19747 1
+ 1367 5173
= 20479 20480
+ 8791 1
= 20482 20462
all 20483
spec 23 226 1975
spec 20484 226 20485
spec 20481 1 20486
subst 20460 19859 20461 20478 20487
subst 20460 20461 20453 20469 20488
refl 20456
law 20490
subst 20459 17094 20453 20489 20491
+ 20429 1
+ 229 20479
= 20493 20494
spec 20042 239 20043
spec 20495 1 20496
subst 20452 20456 20454 20492 20497
subst 20452 20454 20443 20455 20498
refl 20448
law 20500
subst 20451 20447 20443 20499 20501
+ 20430 1
+ 229 20493
= 20503 20504
spec 20042 20423 20043
spec 20505 1 20506
subst 20442 20448 20444 20502 20507
subst 20442 20444 20434 20446 20508
refl 20438
law 20510
subst 20441 20437 20434 20509 20511
+ 20431 1
+ 137 20503
= 20513 20514
spec 16669 20424 16670
spec 20515 1 20516
subst 20433 20438 20435 20512 20517
subst 20433 20435 20426 20436 20518
= 19775 13
= 19774 1
+ 20424 122
+ 20430 137
= 20523 1
+ 122 20423
+ 137 20525
+ 229 138
+ 137 750
= 20527 20528
spec 4295 122 4296
spec 20529 20423 20530
+ 20423 122
+ 137 20532
+ 20429 137
+ 229 20534
= 20535 750
= 20534 1
+ 137 19803
spec 20529 239 20530
+ 137 240
+ 229 19748
= 20541 750
= 19748 1
+ 122 226
+ 226 20544
+ 1367 138
+ 137 5173
= 20546 20547
spec 20466 122 20467
spec 20548 226 20549
+ 1367 137
+ 1367 20551
= 20552 5173
spec 20473 122 20474
refl 19934
law 20555
subst 20553 8948 20544 20554 20556
spec 20481 122 20486
subst 20543 19934 20545 20557 20558
subst 20543 20545 19803 20550 20559
refl 20540
law 20561
subst 20542 240 19803 20560 20562
spec 20495 122 20496
subst 20537 20540 20538 20563 20564
subst 20537 20538 20525 20539 20565
refl 20533
law 20567
subst 20536 20532 20525 20566 20568
spec 20505 122 20506
subst 20524 20533 20526 20569 20570
subst 20524 20526 20425 20531 20571
= 19774 8263
= 19773 1
+ 137 226
+ 20575 20575
+ 229 1367
+ 20577 20577
= 20578 1
+ 226 20575
+ 137 20580
+ 1367 20577
+ 229 20582
= 20583 750
+ 1367 750
+ 229 5173
= 20585 20586
spec 20466 137 20467
spec 20587 226 20588
refl 20581
law 20590
subst 20584 20580 20423 20589 20591
+ 20577 1
= 20593 20586
spec 20042 226 20043
spec 20594 20575 20595
subst 20579 20581 20424 20592 20596
+ 20575 227
+ 20577 19772
= 20599 20593
spec 20473 137 20474
refl 20598
law 20602
subst 20600 227 20575 20601 20603
+ 1 19772
= 19773 20605
refl 19769
law 20607
subst 20606 227 20575 20601 20608
subst 20574 20598 20576 20604 20609
subst 20574 20576 20424 20597 20610
refl 19770
law 20612
subst 20573 19769 20424 20611 20613
subst 20521 20522 20425 20572 20614
refl 19771
law 20616
subst 20520 19770 20425 20615 20617
subst 19776 20428 20426 20519 20618
subst 20427 19771 20426 20619 20617
+ 1 19803
+ 20621 235
+ 137 19747
+ 5 20623
+ 20624 232
= 20625 1
+ 19803 235
+ 1 20627
+ 20623 232
+ 5 20629
= 20630 8
= 20629 1
+ 239 235
+ 122 20633
+ 19747 232
+ 137 20635
= 20636 138
= 20635 1
+ 137 20575
+ 226 20639
+ 229 20577
+ 1367 20641
= 20642 1
spec 20587 20575 20588
subst 20643 20581 20424 20592 20644
+ 226 235
+ 226 20646
+ 1367 232
+ 1367 20648
= 20649 5173
= 20648 1
+ 137 227
+ 229 19772
= 20653 750
refl 20652
law 20655
subst 20654 227 20575 20601 20656
spec 20587 137 20588
subst 20651 20652 20639 20657 20658
refl 20647
law 20660
subst 20650 20646 20639 20659 20661
spec 20481 235 20486
subst 20638 20647 20640 20662 20663
subst 20638 20640 20424 20645 20664
refl 20634
law 20666
subst 20637 20633 20424 20665 20667
+ 20623 1
+ 137 20479
= 20669 20670
spec 16669 239 16670
spec 20671 235 20672
subst 20632 20634 20425 20668 20673
refl 20628
law 20675
subst 20631 20627 20425 20674 20676
+ 20624 1
+ 5 20669
= 20678 20679
spec 22 19803 2257
spec 20680 235 20681
subst 20626 20628 20426 20677 20682
= 19767 19887
= 19749 1
+ 20623 5
= 20686 1
+ 122 20453
spec 4338 239 9532
+ 137 20457
= 20690 138
refl 19873
law 20692
subst 20691 17094 20453 20489 20693
spec 20671 1 20672
subst 20687 19873 20688 20694 20695
subst 20687 20688 20621 20689 20696
= 19749 13
refl 241
law 20699
subst 20698 240 19803 20560 20700
subst 20685 19872 20621 20697 20701
refl 19744
law 20703
subst 20684 241 20621 20702 20704
subst 19768 20622 20426 20683 20705
subst 19768 20426 19771 20620 20706
subst 19768 19771 19745 20422 20707
mp 19746 19766 20708
intro 20709
intro 20710
gen 20711
gen 20712
gen 20713
gen 20714
gen 20715
gen 20716
gen 20717
gen 20718
mp 255 19743 20719
intro 20720
spec 6325 1 6326
mp 118 20722 1975
mp 197 20723 1975
mp 196 16503 20724
mp 214 20725 1975
mp 7435 7436 20726
intro 20727
dne 20728
intro 20729
intro 20730
gen 20731
gen 20732
mp 225 20721 20733
intro 20734
mp 202 18682 1975
spec 600 1 1975
= 19485 1
= 1 143
refl 145
law 20740
subst 20739 145 17 1975 20741
subst 4859 17 145 20742 4867
= 19485 138
+ 51 4302
+ 122 203
+ 137 6
= 1 20747
= 20747 1
+ 137 2110
= 20750 1
+ 51 4355
= 20752 384
refl 4334
law 20754
subst 20753 123 4302 16693 20755
spec 16937 1 16938
subst 20751 4334 20745 20756 20757
= 20747 138
refl 20746
law 20760
subst 20759 203 384 2792 20761
subst 20749 4333 20745 20758 20762
subst 20748 20746 20745 20763 20761
+ 4276 1
+ 4331 5
= 20766 1
spec 17137 1 17138
subst 20767 4334 20745 20756 20768
= 19485 13
refl 313
law 20771
subst 20770 312 4276 10105 20772
subst 20738 20765 20745 20769 20773
subst 20738 20745 20746 20764 20774
subst 20744 203 5 12402 20775
subst 20738 145 17 20743 20776
mp 314 20737 20777
intro 20778
mp 602 1975 20779
intro 20780
gen 20781
mp 206 20736 20782
intro 20783
dne 20784
mp 317 1975 20785
intro 20786
= 122 123
subst 20788 0 1 3149 4042
subst 5469 25 5 1975 20789
mp 37 1975 20790
intro 20791
dne 20792
mp 317 1975 20793
intro 20794
mp 202 20787 20795
intro 20796
dne 20797
mp 317 1975 20798
intro 20799
gen 20800
mp 117 1975 20801
intro 20802
dne 20803
intro 20804
intro 20805
gen 20806
gen 20807
mp 221 20735 20808
intro 20809
= 8 178
imp 20811 89
all 20812
imp 20813 89
imp 649 20814
all 20815
imp 216 20816
all 20817
imp 107 89
imp 20819 259
all 20820
ind 216
mp 107 1975 5620
intro 20823
dne 20824
intro 20825
gen 20826
mp 20821 20822 20827
= 25 312
imp 20829 89
all 20830
imp 20831 89
spec 184 17 19072
imp 13334 1099
spec 20834 1 1975
imp 1313 17841
spec 185 17 1975
spec 20836 1 20837
mp 131 20838 1975
subst 5183 203 5 12402 20839
mp 317 1975 20840
intro 20841
mp 1045 20835 20842
mp 1041 20833 20843
subst 13330 203 5 12402 20844
mp 20832 1975 20845
intro 20846
gen 20847
mp 206 20736 20848
intro 20849
dne 20850
mp 20814 1975 20851
intro 20852
spec 107 6 1975
subst 13263 0 1 3149 20854
mp 20814 1975 20855
intro 20856
mp 202 20853 20857
intro 20858
dne 20859
intro 20860
gen 20861
intro 20862
gen 20863
mp 20818 20828 20864
mp 217 20810 20865
intro 20866
= 203 0
imp 20868 89
= 6 203
imp 20870 89
all 20871
imp 20872 89
imp 20869 20873
imp 208 20874
all 20875
imp 278 89
= 0 203
imp 20878 89
all 20879
imp 20880 89
imp 20877 20881
ind 208
mp 278 1975 5623
intro 20884
dne 20885
intro 20886
mp 20882 20883 20887
= 203 203
spec 20871 1 1975
refl 203
law 20891
mp 20889 20890 20892
intro 20893
intro 20894
intro 20895
gen 20896
mp 20876 20888 20897
mp 209 20867 20898
intro 20899
spec 120 1 1975
spec 119 5 20901
subst 3292 5 1 1975 3300
mp 3146 20902 20903
mp 214 16504 20904
mp 7435 7436 20905
intro 20906
intro 20907
gen 20908
gen 20909
mp 200 20900 20910
intro 20911
nz 1
law 20913
+ 5 203
= 20915 275
= 2796 2777
= 6 0
imp 20917 20918
= 19100 13
= 178 5
imp 20920 20921
all 20922
spec 46 203 1975
spec 20923 0 20924
spec 20919 5 20925
+ 17 6
= 20927 1
= 1 4035
refl 275
law 20930
subst 20929 275 5 11648 20931
subst 11629 5 275 20932 1975
= 20927 25
refl 20915
law 20935
subst 20934 203 384 2792 20936
subst 20928 2241 2469 18957 20937
subst 20928 2469 7 11663 20938
subst 20928 7 275 20933 20939
mp 20916 20926 20940
mp 20868 20914 20941
mp 89 1975 20942
intro 20943
gen 20944
mp 189 1975 20945
intro 20946
dne 20947
intro 20948
gen 20949
mp 192 20912 20950
intro 20951
spec 13617 1 1975
= 16785 203
= 1 145
refl 25
law 20956
subst 20955 25 5 1975 20957
subst 3292 5 25 20958 3300
+ 51 42
= 1 306
= 306 1
+ 42 51
+ 14855 51
= 20964 1
+ 1 4274
spec 2243 17 2245
+ 1 2437
+ 5 4306
= 20969 8
refl 20968
law 20971
subst 20970 2437 4274 4305 20972
+ 14855 1
= 20974 2178
spec 22 17 2257
spec 20975 51 20976
subst 20965 20968 20966 20973 20977
subst 20965 20966 20960 20967 20978
s 42
= 1 20964
+ 42 0
s 20982
+ 14855 0
s 20984
= 20985 203
add0 42
law 20987
refl 20983
law 20989
subst 20986 20982 42 20988 20990
addS 42 0
law 20992
subst 20965 20983 20980 20991 20993
refl 20963
law 20995
subst 20981 20963 20980 20994 20996
= 306 203
refl 19531
law 20999
subst 20998 25 42 14889 21000
subst 20962 20980 20963 20997 21001
subst 20962 20963 20960 20979 21002
subst 20961 19531 20960 21003 21000
+ 4276 5
= 21005 1
= 16946 384
refl 2367
law 21008
subst 21007 25 42 14889 21009
= 20765 4334
spec 2419 17 2420
spec 21011 1 21012
subst 21006 2367 20960 21010 21013
= 16785 13
refl 179
law 21016
subst 21015 178 4274 4321 21017
subst 19536 11637 20960 21014 21018
subst 19536 20960 19531 21004 21019
subst 20954 25 5 20959 21020
mp 180 20953 21021
intro 21022
mp 13619 1975 21023
intro 21024
gen 21025
mp 117 1975 21026
intro 21027
dne 21028
intro 21029
gen 21030
gen 21031
mp 186 20952 21032
intro 21033
spec 140 1 1975
+ 123 5
= 21036 18
= 4356 123
= 4355 122
imp 21038 21039
= 6883 8
= 6882 5
imp 21041 21042
all 21043
spec 40 123 1975
spec 21044 17 21045
spec 21040 5 21046
+ 4355 17
= 21048 1
+ 1 14855
+ 143 5
= 1 21051
= 21051 1
+ 4269 5
= 21054 1
+ 5 4302
spec 32 122 2356
+ 17 4355
= 21058 25
refl 2178
law 21060
subst 21059 123 4302 16693 21061
+ 4269 1
= 21063 16655
spec 2405 122 2406
spec 21064 1 21065
subst 21055 2178 21056 21062 21066
subst 21055 21056 21050 21057 21067
= 21051 13
refl 169
law 21070
subst 21069 145 14855 15171 21071
subst 21053 20974 21050 21068 21072
subst 21052 169 21050 21073 21071
+ 4302 5
+ 19273 17
= 21076 1
+ 1 145
+ 5 143
= 21079 8
refl 21078
law 21081
subst 21080 145 14855 15171 21082
spec 19347 5 19348
subst 21077 21078 21050 21083 21084
= 21048 42
refl 21036
law 21087
subst 21086 123 4302 16693 21088
subst 21049 21075 21050 21085 21089
subst 21049 21050 169 21074 21090
subst 21049 169 18 1975 21091
mp 21037 21047 21092
mp 124 21035 21093
intro 21094
mp 142 1975 21095
intro 21096
gen 21097
mp 172 1975 21098
intro 21099
dne 21100
intro 21101
gen 21102
gen 21103
gen 21104
mp 177 21034 21105
intro 21106
= 16242 156
imp 21108 89
all 21109
imp 21110 89
= 16254 1719
imp 21112 89
all 21113
imp 21114 89
+ 9735 815
+ 1719 21116
= 21117 156
spec 21113 21116 1975
+ 5848 64
+ 4121 21120
= 21121 1639
= 1 8940
refl 1188
law 21124
subst 21123 1188 137 1975 21125
subst 8230 137 1188 21126 8232
* 8940 5
+ 5848 21128
+ 4121 21129
* 8940 1
= 21130 21131
subst 19293 123 17 1975 19295
subst 4859 17 123 21133 4867
= 21130 1
+ 9735 1474
+ 3278 21136
+ 64 21137
* 1188 123
* 8940 4355
= 1 21140
= 21140 1
+ 5 229
* 21143 4302
* 19926 19273
= 21145 1
+ 64 9735
+ 3278 1474
+ 21147 21148
+ 2158 5848
+ 1518 5756
+ 21150 21151
= 21152 1
+ 9735 21148
+ 64 21154
+ 5848 21151
+ 2158 21156
= 21157 2166
+ 5848 9023
+ 1518 11074
= 21159 21160
spec 12073 3278 12074
spec 21161 1474 21162
refl 21155
law 21164
subst 21158 21154 21137 21163 21165
+ 21150 1
+ 2158 11074
= 21167 21168
spec 2294 9735 2295
spec 21169 21148 21170
subst 21153 21155 21138 21166 21171
* 5 4302
* 229 4302
+ 21173 21174
* 17 19273
* 228 19273
+ 21176 21177
= 21178 1
+ 21147 21174
+ 21150 21177
= 21181 21167
= 21177 1
+ 783 1719
+ 9589 4121
= 21185 1
+ 3278 1719
+ 1518 4121
= 21188 9023
spec 9596 122 9597
refl 21187
law 21191
subst 21189 1719 1474 21190 21192
+ 1 4121
= 21185 21194
refl 21184
law 21196
subst 21195 783 3278 9598 21197
subst 21186 21187 21148 21193 21198
* 228 8
+ 9589 9595
= 21200 21201
spec 17760 1 17761
spec 21202 122 21203
subst 21183 21184 21148 21199 21204
refl 21180
law 21206
subst 21182 21174 21148 21205 21207
+ 1 21177
= 21178 21209
= 21176 1
+ 59 9735
+ 69 5848
= 21213 11910
refl 21212
law 21215
subst 21214 59 64 2201 21216
spec 72 122 2216
subst 21211 21212 21147 21217 21218
refl 21175
law 21220
subst 21210 21173 21147 21219 21221
subst 21179 21180 21149 21208 21222
* 19926 1
+ 70 9595
= 21224 21225
* 145 1
+ 496 59
= 21227 21228
all 21229
spec 80 5 1975
spec 21230 229 21231
spec 21226 4302 21232
subst 21146 21175 21149 21223 21233
subst 21146 21149 21138 21172 21234
* 21143 123
* 19926 4355
= 21237 21224
refl 21236
law 21239
subst 21238 123 4302 16693 21240
* 1 4355
= 21140 21242
spec 9239 5 9240
refl 21139
law 21245
subst 21243 1188 21143 21244 21246
subst 21142 21236 21144 21241 21247
subst 21142 21144 21138 21235 21248
subst 21141 21139 21138 21249 21246
+ 3278 9735
+ 64 21251
+ 1474 21252
+ 1518 5848
+ 2158 21254
+ 5756 21255
= 21256 1
+ 1474 21251
+ 64 21258
+ 5756 21254
+ 2158 21260
= 21261 2166
= 21260 1
+ 1474 9735
+ 3278 21264
+ 5756 5848
+ 1518 21266
= 21267 9023
+ 5756 1
+ 1 5756
= 21269 21270
spec 15 1474 1975
spec 21271 9735 21272
refl 21265
law 21274
subst 21268 21264 21136 21273 21275
+ 5756 9023
+ 1518 21269
= 21277 21278
+ 5783 8
+ 5783 1
+ 5 21281
= 21280 21282
all 21283
spec 34 1474 1975
spec 21284 3278 21285
spec 21279 9735 21286
subst 21263 21265 21137 21276 21287
refl 21259
law 21289
subst 21262 21258 21137 21288 21290
+ 5756 2166
+ 2158 21269
= 21292 21293
spec 21284 64 21285
spec 21294 21251 21295
subst 21257 21259 21138 21291 21296
* 1188 1
+ 9735 21298
+ 1474 21299
+ 5756 21129
= 21301 21269
= 21129 1
+ 64 3278
+ 9735 21304
+ 2158 1518
+ 5848 21306
= 21307 1
+ 9735 3278
+ 64 21309
+ 5848 1518
+ 2158 21311
= 21312 2166
spec 11911 3278 11912
refl 21310
law 21315
subst 21313 21309 21251 21314 21316
+ 5848 2166
= 21318 21168
spec 12073 64 12074
spec 21319 3278 21320
subst 21308 21310 21252 21317 21321
= 21129 11074
= 21128 1
* 21143 1
* 19926 5
= 21326 1
+ 59 783
+ 69 9589
= 21329 1
+ 64 783
+ 2158 9589
= 21332 2166
refl 21331
law 21334
subst 21333 783 3278 9598 21335
= 21329 9602
refl 21328
law 21338
subst 21337 59 64 2201 21339
subst 21330 21331 21304 21336 21340
spec 21226 1 21232
subst 21327 21328 21304 21341 21342
= 21128 64
refl 21298
law 21345
subst 21344 1188 21143 21244 21346
subst 21324 21325 21304 21343 21347
refl 21299
law 21349
subst 21323 21298 21304 21348 21350
subst 21303 21305 21252 21322 21351
refl 21300
law 21353
subst 21302 21299 21252 21352 21354
+ 1 21129
= 21130 21356
+ 1719 21299
refl 21358
law 21359
subst 21357 1719 1474 21190 21360
subst 21135 21300 21253 21355 21361
subst 21135 21253 21138 21297 21362
subst 21135 21138 21139 21250 21363
subst 21132 123 17 21134 21364
subst 21122 1188 137 21127 21365
mp 21118 21119 21366
intro 21367
mp 21115 1975 21368
intro 21369
gen 21370
mp 126 1975 21371
intro 21372
dne 21373
mp 21111 1975 21374
intro 21375
gen 21376
mp 141 1975 21377
intro 21378
dne 21379
intro 21380
intro 21381
gen 21382
gen 21383
gen 21384
gen 21385
mp 168 21107 21386
intro 21387
+ 4266 1
= 21389 143
imp 21390 89
all 21391
imp 21392 89
+ 1722 1
= 21394 4266
imp 21395 89
all 21396
imp 21397 89
+ 4266 8
= 21399 143
spec 21396 8 1975
+ 1722 18
= 21402 4302
+ 8940 1
= 21402 21404
= 21402 1
+ 5 4328
+ 1 21407
+ 1188 123
+ 8940 4355
= 1 21410
= 21410 1
+ 21143 4302
+ 19926 19273
= 21414 1
+ 1 4328
+ 5 21416
spec 32 4328 2356
+ 229 4302
+ 5 21419
+ 228 19273
+ 17 21421
= 21422 25
= 21421 1
+ 1 4266
+ 5 1722
= 21426 8
refl 21425
law 21428
subst 21427 4266 4328 20246 21429
spec 4294 122 20208
subst 21424 21425 21416 21430 21431
refl 21420
law 21433
subst 21423 21419 21416 21432 21434
+ 19926 1
+ 17 2894
= 21436 21437
spec 2405 229 2406
spec 21438 4302 21439
subst 21415 21420 21417 21435 21440
subst 21415 21417 21408 21418 21441
+ 21143 123
+ 19926 4355
= 21444 21436
refl 21443
law 21446
subst 21445 123 4302 16693 21447
+ 1 4355
= 21410 21449
refl 21409
law 21451
subst 21450 1188 21143 21244 21452
subst 21412 21443 21413 21448 21453
subst 21412 21413 21408 21442 21454
subst 21411 21409 21408 21455 21452
+ 4328 13
+ 19819 2340
= 21458 1
+ 1 21143
+ 122 21460
+ 5 19926
+ 137 21462
= 21463 1
+ 122 21143
+ 1 21465
+ 137 19926
+ 5 21467
= 21468 8
spec 16656 229 16657
refl 21466
law 21471
subst 21469 21465 21407 21470 21472
spec 4338 21143 9532
subst 21464 21466 21408 21473 21474
+ 229 13
+ 122 21476
+ 228 2340
+ 137 21478
= 21479 138
= 21478 1
+ 1 1188
+ 5 8940
= 21483 8
refl 21482
law 21485
subst 21484 1188 21143 21244 21486
spec 4294 5 20208
subst 21481 21482 21460 21487 21488
refl 21477
law 21490
subst 21480 21476 21460 21489 21491
+ 19819 1
= 21493 20240
spec 16669 229 16670
spec 21494 13 21495
subst 21459 21477 21461 21492 21496
subst 21459 21461 21408 21475 21497
+ 4328 8
+ 19819 18
= 21500 21493
refl 21499
law 21502
subst 21501 8 13 2387 21503
= 21402 2673
refl 21399
law 21506
subst 21505 4266 4328 20246 21507
subst 21406 21499 21457 21504 21508
subst 21406 21457 21408 21498 21509
subst 21406 21408 21409 21456 21510
subst 21405 123 17 21134 21511
subst 21403 1188 137 21127 21512
mp 21400 21401 21513
intro 21514
mp 21398 1975 21515
intro 21516
gen 21517
mp 126 1975 21518
intro 21519
dne 21520
mp 21393 1975 21521
intro 21522
gen 21523
mp 141 1975 21524
intro 21525
dne 21526
intro 21527
intro 21528
gen 21529
gen 21530
gen 21531
gen 21532
mp 155 21388 21533
intro 21534
= 4336 17
spec 13529 8 1975
+ 229 18
= 21538 1
= 21538 13
= 1 6882
subst 21541 4355 122 1975 7016
refl 122
law 21543
subst 10881 122 4355 21542 21544
+ 1 19273
+ 6882 5
= 1 21547
= 21547 1
+ 7195 5
= 21550 1
+ 5 8263
spec 32 137 2356
+ 17 1188
= 21554 25
spec 4283 1 4284
refl 4337
law 21557
subst 21555 138 8263 21556 21558
+ 7195 1
= 21560 20028
spec 2405 137 2406
spec 21561 1 21562
subst 21551 4337 21552 21559 21563
subst 21551 21552 21546 21553 21564
= 21547 13
refl 4356
law 21567
subst 21566 4355 19273 20034 21568
subst 21549 19346 21546 21565 21569
subst 21548 4356 21546 21570 21568
+ 137 13
+ 229 2340
= 21573 1
+ 5 6882
= 21575 8
refl 21449
law 21577
subst 21576 4355 19273 20034 21578
spec 9523 5 20445
subst 21574 21449 21546 21579 21580
= 21538 750
refl 4336
law 21583
subst 21582 8 13 2387 21584
subst 21539 21572 21546 21581 21585
subst 21539 21546 4356 21571 21586
subst 21540 4355 122 21545 21587
subst 21539 123 17 21134 21588
mp 21536 21537 21589
intro 21590
mp 13531 1975 21591
intro 21592
gen 21593
mp 126 1975 21594
intro 21595
dne 21596
mp 8607 1975 21597
intro 21598
gen 21599
mp 126 1975 21600
intro 21601
dne 21602
intro 21603
intro 21604
gen 21605
gen 21606
gen 21607
mp 136 21535 21608
intro 21609
= 275 1
spec 116 0 1975
subst 19619 5 1 1975 11648
mp 21611 21612 21613
intro 21614
intro 21615
gen 21616
gen 21617
mp 121 21610 21618
intro 21619
= 491 203
spec 110 51 1975
= 1 6
subst 21623 203 384 2792 20892
subst 2776 384 203 21624 2251
mp 21621 21622 21625
intro 21626
gen 21627
mp 113 21620 21628
intro 21629
spec 105 1 1975
mp 3 21631 15661
intro 21632
gen 21633
mp 108 21630 21634
intro 21635
= 2777 1
spec 100 0 1975
mp 21637 21638 2782
intro 21639
gen 21640
mp 103 21636 21641
intro 21642
* 1 0
= 21644 0
spec 95 0 1975
mul0 1
law 21647
mp 21645 21646 21648
intro 21649
gen 21650
mp 98 21643 21651
intro 21652
spec 90 51 1975
mp 53 21654 9191
intro 21655
gen 21656
mp 93 21653 21657
intro 21658
* 69 203
* 5 203
* 17 21661
= 21660 21662
imp 84 21663
all 21664
* 59 0
* 5 21644
= 21666 21667
ind 84
* 69 0
= 21670 1
* 5 0
= 5637 70
= 1 21672
refl 21644
law 21675
subst 21674 21644 0 21648 21676
refl 21672
law 21678
subst 21673 0 21644 21677 21679
= 1 5637
mul0 5
law 21682
subst 21681 21672 0 21683 21679
subst 3118 21672 21667 21680 21684
mul0 59
law 21686
subst 21671 0 21667 21685 21687
mp 21668 21669 21688
* 355 6
= 21690 1
+ 82 69
* 355 5
+ 21693 355
= 21694 1
+ 83 69
+ 12324 355
= 21697 1
+ 59 5
* 17 21699
+ 69 17
* 122 21701
= 21702 496
* 17 6
= 1 21704
mulS 5 1
law 21706
refl 21661
law 21708
subst 21705 21661 21699 21707 21709
refl 21700
law 21711
subst 21703 21699 21661 21710 21712
= 1 21702
* 122 414
+ 12324 496
= 21715 21716
spec 9944 59 9945
spec 21717 5 21718
subst 21714 21700 21696 21719 21712
subst 21698 21700 21662 21713 21720
= 21694 11432
refl 21692
law 21723
subst 21722 82 83 1975 21724
subst 21695 21696 21662 21721 21725
mulS 69 1
law 21727
subst 21691 21692 21662 21726 21728
intro 21729
gen 21730
mp 21665 21689 21731
gen 21732
gen 21733
mp 87 21659 21734
intro 21735
* 15518 5
= 21737 1
* 1 18
* 5 15518
= 21740 1
+ 2198 64
+ 9735 2158
= 21743 1
+ 70 64
+ 158 2158
= 21746 5576
spec 66 1 1975
spec 65 5 21748
refl 21745
law 21750
subst 21747 64 59 21749 21751
= 21743 19579
spec 65 17 21748
refl 21742
law 21755
subst 21753 2198 70 21754 21756
subst 21744 21745 77 21752 21757
* 5 123
+ 9735 59
= 21759 21760
spec 73 17 9183
spec 21761 5 21762
subst 21741 21742 77 21758 21763
* 15518 1
* 1 15518
= 21765 21766
spec 66 18 1975
spec 21767 1 21768
subst 21738 21739 77 21764 21769
gen 21770
gen 21771
gen 21772
mp 81 21736 21773
intro 21774
* 17 20915
* 17 203
+ 69 21777
= 21776 21778
imp 72 21779
all 21780
* 5 2777
+ 59 21672
= 21782 21783
ind 72
* 17 275
= 21786 1
= 69 1
+ 59 0
+ 69 0
= 21790 414
refl 21789
law 21792
subst 21791 0 21672 21684 21793
= 1 21790
add0 59
law 21796
subst 21795 21789 59 21797 21793
subst 21788 21789 21783 21794 21798
= 21786 70
refl 21782
law 21801
subst 21800 2777 1 2782 21802
subst 21787 59 21783 21799 21803
mp 21784 21785 21804
* 122 20927
= 21806 1
* 17 9
* 122 2317
= 21809 1
+ 68 17
* 122 18
+ 21812 122
= 21813 1
+ 71 17
+ 355 158
+ 21816 122
= 21817 1
+ 70 17
+ 69 21819
+ 158 122
+ 355 21821
= 21822 15785
* 122 6
= 1 21824
mulS 17 1
law 21826
refl 21777
law 21828
subst 21825 21777 21819 21827 21829
refl 21820
law 21831
subst 21823 21819 21777 21830 21832
+ 21816 1
+ 355 5576
= 21834 21835
+ 461 5
+ 21837 1
+ 461 8
= 21838 21839
all 21840
spec 23 69 1975
spec 21841 70 21842
spec 21836 17 21843
subst 21818 21820 21778 21833 21844
= 21813 4302
refl 21811
law 21847
subst 21846 68 71 1975 21848
subst 21814 21815 21778 21845 21849
mulS 17 8
law 21851
subst 21810 21811 21778 21850 21852
= 21806 496
addS 5 1
law 21855
refl 21776
law 21857
subst 21854 20915 9 21856 21858
subst 21807 21808 21778 21853 21859
intro 21860
gen 21861
mp 21781 21805 21862
gen 21863
gen 21864
mp 75 21775 21865
intro 21866
= 21661 13174
imp 65 21868
all 21869
= 21644 48
ind 65
= 21672 1
* 0 5
= 1 21874
spec 49 1 1975
refl 48
law 21877
subst 21875 48 0 21876 21878
subst 21873 0 48 21879 21648
mp 21871 21872 21880
= 21704 1
= 21701 1
* 6 17
= 1 21884
spec 62 1 1975
spec 61 5 21886
refl 13174
law 21888
subst 21885 13174 2146 21887 21889
= 21701 42
refl 21699
law 21892
subst 21891 59 64 1975 21893
subst 21883 2146 13174 21890 21894
subst 21882 21699 13174 21895 21707
intro 21896
gen 21897
mp 21870 21881 21898
gen 21899
mp 67 21867 21900
intro 21901
* 6 203
+ 21661 203
= 21903 21904
imp 61 21905
all 21906
+ 21644 0
= 18509 21908
ind 61
= 18513 1
+ 21672 0
= 1 21912
add0 21644
law 21914
refl 21908
law 21916
subst 21913 21908 21644 21915 21917
subst 3118 21644 21908 21918 21677
subst 21911 0 21908 21919 18517
mp 21909 21910 21920
* 178 6
= 21922 1
+ 11875 178
= 21924 1
+ 60 6
+ 69 5
+ 21927 178
= 21928 1
+ 60 5
s 21930
+ 21927 17
s 21932
= 21933 1
+ 21699 1
s 21935
+ 21701 5
s 21937
= 21938 1
+ 21699 203
+ 21701 6
= 21941 2796
refl 21940
law 21943
subst 21942 21699 21661 21710 21944
= 1 21941
addS 21699 1
law 21947
subst 21946 21940 21936 21948 21944
subst 21939 21940 21904 21945 21949
= 21933 203
+ 21927 1
+ 414 5
= 21952 21953
+ 356 1
+ 15785 5
= 21955 21956
all 21957
spec 29 59 1975
spec 21958 1 21959
spec 21954 5 21960
refl 21931
law 21962
subst 21951 21930 21935 21961 21963
subst 21934 21936 21904 21950 21964
addS 60 5
law 21966
subst 21929 21931 21904 21965 21967
= 21924 19100
subst 21969 58 60 1975 18634
subst 21925 21926 21904 21968 21970
mulS 6 1
law 21972
subst 21923 18632 21904 21971 21973
intro 21974
gen 21975
mp 21907 21921 21976
gen 21977
mp 63 21902 21978
intro 21979
* 51 203
= 21981 203
imp 56 21982
all 21983
* 51 0
= 21985 0
ind 56
mul0 51
law 21988
mp 21986 21987 21989
* 51 6
= 21991 1
+ 55 51
+ 953 51
= 21994 1
+ 55 0
s 21996
+ 953 0
s 21998
= 21999 1
s 55
= 954 203
refl 22001
law 22003
subst 22002 55 1 1975 22004
= 21999 203
add0 55
law 22007
refl 21997
law 22009
subst 22006 21996 55 22008 22010
subst 22000 22001 203 22005 22011
addS 55 0
law 22013
subst 21995 21997 203 22012 22014
mulS 51 1
law 22016
subst 21992 21993 203 22015 22017
intro 22018
gen 22019
mp 21984 21990 22020
mp 57 21980 22021
intro 22022
= 2185 1
+ 21644 1
+ 21672 5
= 22026 1
= 22026 13
refl 22025
law 22029
subst 22028 21644 0 21648 22030
subst 22027 2 1 15661 22031
mulS 1 0
law 22033
subst 22024 22025 1 22032 22034
gen 22035
mp 54 22023 22036
intro 22037
* 0 203
= 22039 0
imp 49 22040
all 22041
= 552 0
ind 49
mul0 0
law 22045
mp 22043 22044 22046
* 0 6
= 22048 1
+ 48 0
+ 21874 0
= 22051 1
add0 48
law 22053
subst 22052 48 0 1975 22054
mulS 0 1
law 22056
subst 22049 22050 0 22055 22057
intro 22058
gen 22059
mp 22042 22047 22060
mp 50 22038 22061
intro 22062
= 123 25
imp 22064 630
= 138 8
= 137 5
imp 22066 22067
all 22068
spec 40 17 1975
spec 22069 5 22070
spec 22065 1 22071
= 145 1
= 14855 1
spec 14 5 2250
subst 22074 13 8 22075 1975
subst 22073 42 8 22076 14889
mp 36 22072 22077
intro 22078
gen 22079
gen 22080
gen 22081
mp 47 22063 22082
intro 22083
+ 17 203
= 22085 20915
imp 22086 37
imp 38 22087
all 22088
= 275 2777
imp 22090 114
ind 38
subst 19619 2777 1 2782 1975
subst 478 275 1 22093 20932
intro 22094
mp 22091 22092 22095
= 19531 9
inj 25 8
law 22098
+ 122 6
= 22100 1
subst 22101 20915 9 21856 1975
= 1 22100
addS 17 1
law 22104
refl 22085
law 22106
subst 22103 22085 19531 22105 22107
subst 20962 22085 9 22102 22108
mp 22097 22099 22109
mp 36 1975 22110
intro 22111
intro 22112
gen 22113
mp 22089 22096 22114
gen 22115
gen 22116
mp 41 22084 22117
intro 22118
+ 122 18
= 22120 1
+ 15518 5
= 22122 1
= 19669 9801
spec 2405 17 2406
spec 22124 1 22125
= 22122 13
spec 4303 5 4304
refl 19
law 22129
subst 22127 18 2340 22128 22130
subst 22123 2500 31 22126 22131
= 1 22122
+ 15518 1
= 22134 9800
spec 4358 5 4359
spec 22135 1 22136
subst 22133 19 20 22137 22130
subst 22121 19 31 22132 22138
gen 22139
gen 22140
gen 22141
mp 35 22119 22142
intro 22143
+ 17 13
+ 145 17
= 1 22146
spec 4358 1 4359
spec 2404 5 22148
refl 26
law 22150
subst 22147 26 22145 22149 22151
= 22120 123
refl 20
law 22154
subst 22153 8 13 2387 22155
subst 22121 22145 26 22152 22156
subst 22123 20 26 22157 22137
gen 22158
gen 22159
gen 22160
mp 30 22144 22161
intro 22162
+ 18 203
+ 17 20915
= 22164 22165
imp 21 22166
all 22167
+ 8 0
+ 5 2777
= 22169 22170
ind 21
+ 18 0
= 22173 1
= 18 25
= 1 275
refl 2777
law 22177
subst 22176 2777 1 2782 22178
subst 22175 1 2777 22179 19701
add0 8
law 22181
subst 22174 8 22170 22180 22182
mp 22171 22172 22183
+ 15518 6
= 22185 1
s 19
s 22122
= 22188 1
s 20
s 22120
= 22191 1
+ 17 9
+ 122 2317
= 22194 123
= 1 20927
subst 22196 20915 9 21856 20936
refl 22193
law 22198
subst 22195 9 20915 22197 22199
= 1 22194
addS 17 8
law 22202
subst 22201 22193 22190 22203 22199
subst 22192 22193 22165 22200 22204
= 22188 203
refl 22187
law 22207
subst 22206 19 20 1975 22208
subst 22189 22190 22165 22205 22209
addS 18 1
law 22211
subst 22186 22187 22165 22210 22212
intro 22213
gen 22214
mp 22168 22184 22215
gen 22216
gen 22217
mp 24 22163 22218
intro 22219
= 20915 11622
imp 14 22221
all 22222
= 2777 2
ind 14
= 1 17524
refl 2
law 22227
subst 22226 2 1 15661 22228
subst 21611 1 2 22229 2782
mp 22224 22225 22230
= 1 11625
spec 11 1 1975
spec 10 5 22233
subst 22232 11622 2533 22234 11668
subst 2551 8 13 1975 2553
subst 2518 2533 11622 22235 22236
subst 20928 9 11622 22237 21856
intro 22238
gen 22239
mp 22223 22231 22240
gen 22241
mp 16 22220 22242
intro 22243
+ 6 203
s 20915
= 22245 22246
imp 10 22247
all 22248
+ 203 0
= 22250 2778
ind 10
+ 6 0
= 22253 1
subst 20870 1 2777 22179 20892
add0 203
law 22256
subst 22254 203 2778 22255 22257
mp 22251 22252 22258
+ 178 6
= 22260 1
s 7
s 11627
= 22263 1
s 9
s 2317
= 22266 203
refl 22265
law 22268
subst 22267 9 20915 22197 22269
= 22263 203
refl 22262
law 22272
subst 22271 7 9 1975 22273
subst 22264 22265 22246 22270 22274
addS 6 1
law 22276
subst 22261 22262 22246 22275 22277
intro 22278
gen 22279
mp 22249 22259 22280
gen 22281
mp 12 22244 22282
intro 22283
+ 0 203
= 22285 203
imp 3 22286
all 22287
+ 0 0
= 22289 0
ind 3
add0 0
law 22292
mp 22290 22291 22293
+ 0 6
= 22295 1
s 2
s 17524
= 22298 203
refl 22297
law 22300
subst 22299 2 1 1975 22301
addS 0 1
law 22303
subst 22296 22297 203 22302 22304
intro 22305
gen 22306
mp 22288 22294 22307
mp 4 22284 22308"
run_cmd BinaryCastMeta.Checked.install ``target ``certificate `BinaryCastReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ BinaryCastKernel.Derives .pa [] target :=
  (BinaryCastKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : BinaryCastKernel.Env) : BinaryCastKernel.Holds ρ target :=
  BinaryCastKernel.accept_sound verified ρ
theorem paConsistent : ¬ BinaryCastKernel.Derives .pa [] .bot := BinaryCastKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + n3) = (n1 + n2)) → (((((n2 + n2) + n4) + n7) = (((n3 + n3) + n5) + n6)) → ((((n0 + n0) + n4) + n7) = (((n1 + n1) + n5) + n6)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + 0) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (0 = 0)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * (n2 + n2)) + n3) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((n1 + n4) = n3) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * (Nat.succ (n2 + n2))) + n4) = n0) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → (((∀ n5 : Nat, (((n4 + n5) = (Nat.succ 0)) → False)) → False) → (((((n0 + n0) + n4) = (((n3 + n3) + n4) + (n1 * (n2 + n2)))) → (((∀ n5 : Nat, ((((Nat.succ ((n3 + n3) + n4)) + n5) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n4) + n5) = n0) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (n1 + (Nat.succ 0))) → (n0 = n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, ((((0 = 0) → (0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = 0) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = 0) → False)) → False) → ((((0 * 0) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, ((((0 = 0) → (n0 = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = 0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = 0) → False)) → False) → (((∀ n1 : Nat, ((((0 * n1) + n0) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((n1 + (Nat.succ 0)) = n0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = (Nat.succ 0)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3)) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = ((n0 + n0) + n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((n0 = n1) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + n1) = ((n0 + n0) + n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = (Nat.succ 0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ ((n0 + n0) + n2)) + n3) = (n1 + n1)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 * n1)) + n4) = (n2 * n3)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (n0 * n1)) + n2) = (Nat.succ 0)) → False)) → False) → (n0 = 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n3) + n4) = n1) → (((∀ n5 : Nat, ((((Nat.succ (n0 * n1)) + n5) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = n2) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 + n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n2 * n4)) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + (n2 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (((Nat.succ n0) + (Nat.succ n0)) = (Nat.succ (Nat.succ (n0 + n0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) + (n0 + n1)) = ((n0 + n0) + (n1 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((Nat.succ ((n0 + n1) + (n0 + n1))) = ((n0 + n0) + (Nat.succ (n1 + n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((Nat.succ ((n0 + n1) + (n0 + n1))) = ((Nat.succ (n0 + n0)) + (n1 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((Nat.succ (n0 + n1)) + (Nat.succ (n0 + n1))) = ((Nat.succ (n0 + n0)) + (Nat.succ (n1 + n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) + (n0 * n1)) = (n0 * (n1 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n1) + (n0 * n1)) + n0) = (n0 * (Nat.succ (n1 + n1)))))) → ((∀ n0 : Nat, (((Nat.succ (Nat.succ 0)) * n0) = (n0 + n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  BinaryCastKernel.export_negative verified BinaryCastKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + n3) = (n1 + n2)) → (((((n2 + n2) + n4) + n7) = (((n3 + n3) + n5) + n6)) → ((((n0 + n0) + n4) + n7) = (((n1 + n1) + n5) + n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + 0) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (0 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * (n2 + n2)) + n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n1))) → (((n1 + n4) = n3) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * (Nat.succ (n2 + n2))) + n4) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n1)) → ((((n1 * n2) + n3) = n0) → ((∃ n5 : Nat, ((n4 + n5) = (Nat.succ 0))) → ((((n0 + n0) + n4) = (((n3 + n3) + n4) + (n1 * (n2 + n2)))) ∧ (∃ n5 : Nat, (((Nat.succ ((n3 + n3) + n4)) + n5) = ((Nat.succ (Nat.succ 0)) * n1)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) ∧ (((n1 * n2) + n3) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n4) + n5) = n0)) → ((n2 = n4) ∧ (n3 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (n1 + (Nat.succ 0))) → (n0 = n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))))))) ∧ ((∀ n0 : Nat, (((0 = 0) → (0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = 0)) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = 0)) ∧ (((0 * 0) + n1) = n0)))))) ∧ ((∀ n0 : Nat, (((0 = 0) → (n0 = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = 0)) → ((∃ n1 : Nat, (((Nat.succ n0) + n1) = 0)) ∧ (∃ n1 : Nat, (((0 * n1) + n0) = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((n1 + (Nat.succ 0)) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → ((∃ n4 : Nat, ((n3 + n4) = (Nat.succ 0))) → (∃ n4 : Nat, (((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = ((n0 + n0) + n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((n0 = n1) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)) ∧ (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + n1) = ((n0 + n0) + n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, ((n2 + n3) = (Nat.succ 0))) → (∃ n3 : Nat, (((Nat.succ ((n0 + n0) + n2)) + n3) = (n1 + n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n0 * n1)) + n4) = (n2 * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ (n0 * n1)) + n2) = (Nat.succ 0))) → (n0 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n0 + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) → ((((n0 * n3) + n4) = n1) → ((∃ n5 : Nat, (((Nat.succ (n0 * n1)) + n5) = ((Nat.succ (Nat.succ 0)) * n2))) → (∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = n2)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → ((((n0 * n2) + n3) = n1) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((∃ n5 : Nat, ((n4 * n5) = n3)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 + n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n2 * n4)) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + (n2 * n4)))))))))))))))) ∧ ((∀ n0 : Nat, (((Nat.succ n0) + (Nat.succ n0)) = (Nat.succ (Nat.succ (n0 + n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) + (n0 + n1)) = ((n0 + n0) + (n1 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((Nat.succ ((n0 + n1) + (n0 + n1))) = ((n0 + n0) + (Nat.succ (n1 + n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((Nat.succ ((n0 + n1) + (n0 + n1))) = ((Nat.succ (n0 + n0)) + (n1 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((Nat.succ (n0 + n1)) + (Nat.succ (n0 + n1))) = ((Nat.succ (n0 + n0)) + (Nat.succ (n1 + n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) + (n0 * n1)) = (n0 * (n1 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n1) + (n0 * n1)) + n0) = (n0 * (Nat.succ (n1 + n1)))))) ∧ (∀ n0 : Nat, (((Nat.succ (Nat.succ 0)) * n0) = (n0 + n0)))))))))))))))))))))))))))))))))))))))) :=
  BinaryCastKernel.export_correct verified BinaryCastKernel.emptyEnv em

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
end BinaryCastReplay
