-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact HalfReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace HalfKernel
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

end HalfKernel



namespace HalfKernel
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

end HalfKernel



namespace HalfKernel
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

end HalfKernel



namespace HalfKernel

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

end HalfKernel



namespace HalfKernel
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

end HalfKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace HalfKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``HalfKernel.Term.var
  | "z" => some ``HalfKernel.Term.zero
  | "s" => some ``HalfKernel.Term.succ
  | "+" => some ``HalfKernel.Term.add
  | "*" => some ``HalfKernel.Term.mul
  | "bot" => some ``HalfKernel.Form.bot
  | "=" => some ``HalfKernel.Form.eq
  | "in" => some ``HalfKernel.Form.mem
  | "imp" => some ``HalfKernel.Form.imp
  | "all" => some ``HalfKernel.Form.allN
  | "allS" => some ``HalfKernel.Form.allS
  | "refl" => some ``HalfKernel.Law.refl
  | "inj" => some ``HalfKernel.Law.injective
  | "nz" => some ``HalfKernel.Law.nonzero
  | "add0" => some ``HalfKernel.Law.addZero
  | "addS" => some ``HalfKernel.Law.addSucc
  | "mul0" => some ``HalfKernel.Law.mulZero
  | "mulS" => some ``HalfKernel.Law.mulSucc
  | "?" => some ``HalfKernel.Proof.hole
  | "hyp" => some ``HalfKernel.Proof.hyp
  | "law" => some ``HalfKernel.Proof.law
  | "intro" => some ``HalfKernel.Proof.intro
  | "mp" => some ``HalfKernel.Proof.app
  | "dne" => some ``HalfKernel.Proof.dne
  | "gen" => some ``HalfKernel.Proof.genN
  | "genS" => some ``HalfKernel.Proof.genS
  | "spec" => some ``HalfKernel.Proof.specN
  | "specS" => some ``HalfKernel.Proof.specS
  | "subst" => some ``HalfKernel.Proof.subst
  | "ind" => some ``HalfKernel.Proof.ind
  | "comp" => some ``HalfKernel.Proof.comp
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

end HalfKernel.Export



namespace HalfMeta.Direct
open HalfKernel Lean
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
  | term (t : HalfKernel.Term)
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

def termM : HalfKernel.Term → M Expr
  | .var n => do aM ``HalfKernel.Term.var #[← natM n]
  | .zero => cM ``HalfKernel.Term.zero
  | .succ x => do aM ``HalfKernel.Term.succ #[← termM x]
  | .add x y => do aM ``HalfKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``HalfKernel.Term.mul #[← termM x,← termM y]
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

end HalfMeta.Direct

open HalfKernel Lean
namespace HalfMeta.Checked
open HalfMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (HalfKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : HalfKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : HalfKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end HalfMeta.Checked

namespace HalfMeta.Checked
open HalfKernel Lean Direct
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
end HalfMeta.Checked



namespace HalfReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : HalfKernel.Form :=
  peanis_table% "z
s 0
s 1
= 2 0
v n0
= 4 0
imp 3 5
+ 1 4
= 7 2
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 4
= 15 2
imp 16 9
all 17
imp 18 9
* 2 13
+ 20 4
= 21 20
imp 22 9
imp 19 23
imp 24 9
imp 25 9
all 26
imp 27 9
imp 12 28
imp 29 9
imp 6 30
imp 31 9
all 32
v n3
= 34 0
imp 3 35
v n4
* 2 37
+ 38 4
v n6
= 39 40
imp 41 9
imp 19 42
imp 43 9
imp 44 9
all 45
imp 46 9
imp 12 47
imp 48 9
imp 36 49
imp 50 9
v n2
= 52 0
imp 3 53
* 2 34
+ 55 4
v n5
= 56 57
imp 58 9
imp 19 59
imp 60 9
imp 61 9
all 62
imp 63 9
imp 12 64
imp 65 9
imp 54 66
imp 67 9
= 13 0
imp 3 69
* 2 52
+ 71 4
= 72 57
imp 73 9
imp 19 74
imp 75 9
imp 76 9
all 77
imp 78 9
imp 12 79
imp 80 9
imp 70 81
imp 82 9
= 21 40
imp 84 9
imp 19 85
imp 86 9
imp 87 9
all 88
imp 89 9
imp 12 90
imp 91 9
imp 6 92
imp 93 9
= 13 52
= 4 34
imp 96 9
imp 95 97
imp 98 9
imp 94 99
imp 83 100
imp 68 101
imp 51 102
all 103
all 104
all 105
all 106
all 107
all 108
imp 109 9
imp 33 110
imp 111 9"
noncomputable def certificate : HalfKernel.Proof :=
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
= 7 98
imp 193 80
all 194
imp 195 80
+ 66 1
= 197 98
imp 198 80
imp 196 199
imp 200 80
= 17 0
= 5 0
imp 202 203
+ 51 1
= 205 98
imp 206 80
all 207
imp 208 80
= 7 113
imp 210 80
all 211
imp 212 80
* 98 17
+ 214 1
= 215 113
imp 216 80
imp 213 217
imp 218 80
imp 219 80
all 220
imp 221 80
imp 209 222
imp 223 80
imp 204 224
imp 225 80
imp 201 226
all 227
all 228
all 229
all 230
= 205 6
imp 232 80
all 233
imp 234 80
all 235
s 51
= 237 0
imp 238 168
= 205 237
imp 240 80
all 241
imp 242 80
= 7 237
imp 244 80
all 245
imp 246 80
* 237 5
+ 248 1
= 249 248
imp 250 80
imp 247 251
imp 252 80
imp 253 80
all 254
imp 255 80
imp 243 256
imp 257 80
imp 239 258
imp 259 80
all 260
= 205 5
imp 262 80
all 263
imp 264 80
imp 265 174
all 266
= 7 17
imp 268 80
all 269
imp 270 80
imp 177 271
all 272
all 273
s 113
+ 275 1
v n5
s 277
= 276 278
imp 279 80
all 280
imp 281 80
* 275 5
+ 283 98
= 284 277
* 275 1
+ 286 17
= 287 277
imp 288 181
imp 285 289
imp 282 290
all 291
all 292
all 293
all 294
all 295
all 296
s 98
+ 298 1
= 299 277
imp 300 80
all 301
imp 302 80
* 113 98
+ 304 17
= 305 277
imp 306 80
imp 303 307
imp 308 80
= 7 277
imp 310 80
all 311
imp 312 80
* 113 5
+ 314 1
= 315 277
imp 316 80
imp 313 317
imp 318 80
= 98 5
= 17 1
imp 321 80
imp 320 322
imp 323 80
imp 319 324
imp 309 325
all 326
all 327
all 328
all 329
all 330
all 331
imp 202 168
+ 134 1
= 334 113
imp 335 80
imp 213 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 209 341
imp 342 80
imp 333 343
imp 344 80
imp 345 90
imp 226 346
all 347
all 348
all 349
all 350
= 98 0
imp 238 352
* 237 113
+ 354 1
v n6
= 355 356
imp 357 80
imp 247 358
imp 359 80
imp 360 80
all 361
imp 362 80
imp 243 363
imp 364 80
imp 353 365
imp 366 80
imp 238 202
* 237 98
+ 369 1
= 370 277
imp 371 80
imp 247 372
imp 373 80
imp 374 80
all 375
imp 376 80
imp 243 377
imp 378 80
imp 368 379
imp 380 80
imp 238 203
* 237 17
+ 383 1
= 384 277
imp 385 80
imp 247 386
imp 387 80
imp 388 80
all 389
imp 390 80
imp 243 391
imp 392 80
imp 382 393
imp 394 80
= 249 356
imp 396 80
imp 247 397
imp 398 80
imp 399 80
all 400
imp 401 80
imp 243 402
imp 403 80
imp 239 404
imp 405 80
= 5 17
= 1 98
imp 408 80
imp 407 409
imp 410 80
imp 406 411
imp 395 412
imp 381 413
imp 367 414
all 415
all 416
all 417
all 418
all 419
all 420
hyp
spec 260 1 422
gen 423
mp 261 422 424
= 113 0
imp 238 426
* 237 277
+ 428 1
v n7
= 429 430
imp 431 80
imp 247 432
imp 433 80
imp 434 80
all 435
imp 436 80
imp 243 437
imp 438 80
imp 427 439
imp 440 80
= 370 356
imp 442 80
imp 247 443
imp 444 80
imp 445 80
all 446
imp 447 80
imp 243 448
imp 449 80
imp 368 450
imp 451 80
= 249 430
imp 453 80
imp 247 454
imp 455 80
imp 456 80
all 457
imp 458 80
imp 243 459
imp 460 80
imp 239 461
imp 462 80
= 17 98
= 1 113
imp 465 80
imp 464 466
imp 467 80
imp 463 468
imp 452 469
imp 367 470
imp 441 471
= 277 0
imp 238 473
* 237 356
+ 475 1
v n8
= 476 477
imp 478 80
imp 247 479
imp 480 80
imp 481 80
all 482
imp 483 80
imp 243 484
imp 485 80
imp 474 486
imp 487 80
= 384 430
imp 489 80
imp 247 490
imp 491 80
imp 492 80
all 493
imp 494 80
imp 243 495
imp 496 80
imp 382 497
imp 498 80
= 249 477
imp 500 80
imp 247 501
imp 502 80
imp 503 80
all 504
imp 505 80
imp 243 506
imp 507 80
imp 239 508
imp 509 80
= 5 113
= 1 277
imp 512 80
imp 511 513
imp 514 80
imp 510 515
imp 499 516
imp 441 517
imp 488 518
all 519
= 356 0
imp 238 521
* 237 430
+ 523 1
v n9
= 524 525
imp 526 80
imp 247 527
imp 528 80
imp 529 80
all 530
imp 531 80
imp 243 532
imp 533 80
imp 522 534
imp 535 80
= 370 477
imp 537 80
imp 247 538
imp 539 80
imp 540 80
all 541
imp 542 80
imp 243 543
imp 544 80
imp 368 545
imp 546 80
= 384 477
imp 548 80
imp 247 549
imp 550 80
imp 551 80
all 552
imp 553 80
imp 243 554
imp 555 80
imp 382 556
imp 557 80
= 249 525
imp 559 80
imp 247 560
imp 561 80
imp 562 80
all 563
imp 564 80
imp 243 565
imp 566 80
imp 239 567
imp 568 80
= 1 356
imp 570 80
imp 407 571
imp 572 80
imp 569 573
imp 558 574
imp 547 575
imp 536 576
all 577
all 578
v n10
= 355 580
imp 581 80
imp 247 582
imp 583 80
imp 584 80
all 585
imp 586 80
imp 243 587
imp 588 80
imp 353 589
imp 590 80
= 370 525
imp 592 80
imp 247 593
imp 594 80
imp 595 80
all 596
imp 597 80
imp 243 598
imp 599 80
imp 368 600
imp 601 80
= 384 525
imp 603 80
imp 247 604
imp 605 80
imp 606 80
all 607
imp 608 80
imp 243 609
imp 610 80
imp 382 611
imp 612 80
= 249 580
imp 614 80
imp 247 615
imp 616 80
imp 617 80
all 618
imp 619 80
imp 243 620
imp 621 80
imp 239 622
imp 623 80
imp 624 411
imp 613 625
imp 602 626
imp 591 627
all 628
all 629
all 630
v n11
= 355 632
imp 633 80
imp 247 634
imp 635 80
imp 636 80
all 637
imp 638 80
imp 243 639
imp 640 80
imp 353 641
imp 642 80
= 249 632
imp 644 80
imp 247 645
imp 646 80
imp 647 80
all 648
imp 649 80
imp 243 650
imp 651 80
imp 239 652
imp 653 80
imp 654 411
imp 395 655
imp 381 656
imp 643 657
all 658
all 659
all 660
all 661
spec 420 277 422
spec 662 113 663
spec 631 98 664
spec 579 17 665
spec 520 5 666
spec 472 1 667
mp 367 668 422
mp 381 669 422
mp 395 670 422
mp 406 671 422
intro 672
intro 673
intro 674
intro 675
gen 676
gen 677
gen 678
gen 679
gen 680
gen 681
mp 421 425 682
intro 683
intro 684
imp 406 321
imp 452 686
imp 463 90
imp 499 688
all 689
= 215 477
imp 691 80
imp 213 692
imp 693 80
imp 694 80
all 695
imp 696 80
imp 209 697
imp 698 80
imp 204 699
imp 700 80
= 334 477
imp 702 80
imp 213 703
imp 704 80
imp 705 80
all 706
imp 707 80
imp 209 708
imp 709 80
imp 333 710
imp 711 80
imp 712 90
imp 701 713
all 714
all 715
spec 350 113 422
spec 716 237 717
spec 690 5 718
spec 687 17 719
mp 395 720 422
mp 381 721 422
mp 407 422 722
imp 510 90
imp 558 724
all 725
= 215 525
imp 727 80
imp 213 728
imp 729 80
imp 730 80
all 731
imp 732 80
imp 209 733
imp 734 80
imp 204 735
imp 736 80
= 334 525
imp 738 80
imp 213 739
imp 740 80
imp 741 80
all 742
imp 743 80
imp 209 744
imp 745 80
imp 333 746
imp 747 80
imp 748 90
imp 737 749
all 750
all 751
spec 350 277 422
spec 752 237 753
spec 726 1 754
spec 689 98 755
mp 406 756 422
mp 367 757 422
mp 408 723 758
intro 759
intro 760
intro 761
intro 762
intro 763
gen 764
gen 765
gen 766
gen 767
gen 768
gen 769
mp 421 685 770
intro 771
imp 202 80
mp 223 422 422
intro 774
intro 775
mp 225 422 776
intro 777
dne 778
= 0 17
imp 780 80
= 2 98
imp 782 80
all 783
imp 784 80
= 0 1
imp 786 80
imp 787 265
imp 88 788
spec 187 0 422
spec 789 17 790
spec 88 17 422
mp 785 791 792
refl 0
law 794
subst 168 0 17 422 795
mp 202 422 796
intro 797
mp 781 793 798
mp 209 779 799
= 133 277
imp 801 80
imp 313 802
imp 803 80
imp 804 80
all 805
= 205 113
imp 807 80
all 808
imp 809 80
imp 352 203
imp 806 80
imp 810 812
imp 813 80
imp 811 814
mp 813 422 422
intro 816
intro 817
mp 815 422 818
intro 819
dne 820
= 0 98
imp 822 80
= 2 113
imp 824 80
all 825
imp 826 80
spec 789 98 790
spec 88 98 422
mp 827 828 829
subst 168 0 98 422 795
mp 352 422 831
intro 832
mp 823 830 833
mp 810 821 834
= 98 17
imp 836 164
= 146 277
imp 838 80
all 839
imp 840 80
+ 304 5
= 842 277
imp 843 80
imp 841 844
imp 845 80
= 299 356
imp 847 80
all 848
imp 849 80
* 277 113
+ 851 17
= 852 356
imp 853 80
imp 850 854
imp 855 80
= 7 356
imp 857 80
all 858
imp 859 80
* 277 98
+ 861 1
= 862 356
imp 863 80
imp 860 864
imp 865 80
= 113 98
imp 867 322
imp 868 80
imp 866 869
imp 856 870
= 276 430
imp 872 80
all 873
imp 874 80
* 356 277
+ 876 98
= 877 430
imp 878 80
imp 875 879
imp 880 80
= 7 430
imp 882 80
all 883
imp 884 80
* 356 5
+ 886 1
= 887 430
imp 888 80
imp 885 889
imp 890 80
= 277 5
= 98 1
imp 893 80
imp 892 894
imp 895 80
imp 891 896
imp 881 897
all 898
= 299 477
imp 900 80
all 901
imp 902 80
* 430 356
+ 904 17
= 905 477
imp 906 80
imp 903 907
imp 908 80
= 7 477
imp 910 80
all 911
imp 912 80
* 430 5
+ 914 1
= 915 477
imp 916 80
imp 913 917
imp 918 80
= 356 5
imp 920 322
imp 921 80
imp 919 922
imp 909 923
all 924
all 925
= 299 525
imp 927 80
all 928
imp 929 80
* 477 98
+ 931 17
= 932 525
imp 933 80
imp 930 934
imp 935 80
= 7 525
imp 937 80
all 938
imp 939 80
* 477 5
+ 941 1
= 942 525
imp 943 80
imp 940 944
imp 945 80
imp 946 324
imp 936 947
all 948
all 949
all 950
= 305 580
imp 952 80
imp 303 953
imp 954 80
= 315 580
imp 956 80
imp 313 957
imp 958 80
imp 959 324
imp 955 960
all 961
all 962
all 963
all 964
spec 331 277 422
spec 965 113 966
spec 951 98 967
spec 926 5 968
spec 899 17 969
spec 871 1 970
mp 846 971 422
mp 804 972 422
mp 836 422 422
intro 974
intro 975
mp 837 973 976
intro 977
dne 978
intro 979
mp 801 422 422
intro 981
intro 982
mp 803 422 983
intro 984
dne 985
mp 801 980 986
intro 987
mp 313 422 422
intro 989
intro 990
mp 803 422 991
intro 992
dne 993
mp 313 988 994
intro 995
mp 804 996 422
mp 836 422 997
intro 998
gen 999
mp 806 835 1000
intro 1001
dne 1002
intro 1003
mp 216 422 422
intro 1005
intro 1006
mp 218 422 1007
intro 1008
dne 1009
mp 216 1004 1010
intro 1011
mp 213 422 422
intro 1013
intro 1014
mp 218 422 1015
intro 1016
dne 1017
mp 213 1012 1018
intro 1019
mp 219 1020 422
mp 37 422 1021
intro 1022
gen 1023
mp 221 800 1024
intro 1025
dne 1026
mp 90 422 1027
intro 1028
= 1 5
mp 333 422 422
intro 1031
intro 1032
mp 344 422 1033
intro 1034
dne 1035
mp 202 1036 422
refl 1
law 1038
subst 1030 1 0 1037 1039
mp 204 422 422
intro 1041
intro 1042
mp 225 422 1043
intro 1044
dne 1045
mp 202 1046 422
subst 321 0 1 1040 1047
mp 90 422 1048
intro 1049
mp 773 1029 1050
intro 1051
dne 1052
intro 1053
intro 1054
gen 1055
gen 1056
gen 1057
gen 1058
mp 351 772 1059
intro 1060
= 277 170
imp 1062 80
all 1063
= 205 277
imp 1065 80
all 1066
imp 1067 80
spec 266 113 422
= 205 298
imp 1070 80
all 1071
imp 1072 80
= 205 275
imp 1074 80
all 1075
imp 1076 80
= 276 5
imp 1078 80
all 1079
imp 1080 80
imp 1081 265
imp 1077 1082
= 205 17
imp 1084 80
all 1085
imp 1086 80
imp 94 265
imp 1087 1088
all 1089
spec 111 51 422
spec 1090 145 1091
spec 1083 113 1092
imp 88 235
spec 152 0 422
spec 1094 17 1095
mp 785 1096 792
mp 1073 1093 1097
mp 303 422 422
intro 1099
intro 1100
mp 308 422 1101
intro 1102
dne 1103
mp 303 1098 1104
mp 1068 1069 1105
= 113 17
imp 320 80
imp 1107 1108
imp 1109 80
= 276 6
imp 1111 80
all 1112
imp 1113 80
* 170 113
+ 1115 98
= 1116 356
imp 1117 80
imp 1114 1118
imp 1119 80
* 170 17
+ 1121 5
= 1122 356
imp 1123 80
imp 150 1124
imp 1125 80
= 99 277
imp 1127 80
all 1128
imp 1129 80
+ 277 1
= 1131 98
imp 1132 80
all 1133
imp 1134 80
+ 356 1
= 1136 5
imp 1137 80
all 1138
imp 1139 80
= 8 356
imp 1141 80
all 1142
imp 1143 80
= 277 1
imp 1144 1145
imp 1140 1146
spec 191 113 422
spec 1147 17 1148
= 299 145
imp 1150 80
all 1151
imp 1152 80
* 6 98
+ 1154 17
= 1155 430
+ 55 113
= 1157 430
= 8 113
imp 1159 80
all 1160
imp 1161 80
imp 1158 1162
imp 1156 1163
imp 1153 1164
= 276 298
imp 1166 80
all 1167
imp 1168 80
* 145 5
+ 1170 98
= 1171 477
* 145 1
+ 1173 277
= 1174 477
imp 1175 181
imp 1172 1176
imp 1169 1177
all 1178
+ 278 1
= 1180 275
imp 1181 80
all 1182
imp 1183 80
* 298 5
+ 1185 113
= 1186 525
* 298 1
+ 1188 17
= 1189 525
imp 1190 181
imp 1187 1191
imp 1184 1192
all 1193
all 1194
= 284 580
= 287 580
imp 1197 181
imp 1196 1198
imp 282 1199
all 1200
all 1201
all 1202
= 284 632
= 287 632
imp 1205 181
imp 1204 1206
imp 282 1207
all 1208
all 1209
all 1210
all 1211
spec 296 356 422
spec 1212 1 1213
spec 1203 5 1214
spec 1195 98 1215
spec 1179 17 1216
spec 1165 113 1217
mp 150 1218 422
mp 1123 1219 422
mp 1117 1220 422
mp 1135 1149 1221
= 1180 145
imp 1223 80
all 1224
imp 1225 80
* 6 277
+ 1227 113
= 1228 430
+ 55 17
= 1230 430
imp 1231 1144
imp 1229 1232
imp 1226 1233
s 356
+ 1235 1
= 1236 298
imp 1237 80
all 1238
imp 1239 80
+ 1170 277
= 1241 477
+ 1173 98
= 1243 477
imp 1244 181
imp 1242 1245
imp 1240 1246
all 1247
s 430
+ 1249 1
= 1250 275
imp 1251 80
all 1252
imp 1253 80
+ 1185 356
= 1255 525
imp 1256 1191
imp 1254 1257
all 1258
all 1259
spec 1203 98 1214
spec 1260 5 1261
spec 1248 113 1262
spec 1234 17 1263
mp 1114 1264 422
mp 1117 1265 422
mp 1123 1266 422
mp 1130 1222 1267
mp 1107 422 1268
+ 1115 5
= 1116 1270
+ 1 113
= 1272 42
imp 1273 1107
+ 1 277
= 1275 13
imp 1276 892
all 1277
spec 46 98 422
spec 1278 5 1279
spec 1274 1115 1280
= 1228 1
= 430 1
= 1155 1230
refl 113
law 1285
subst 512 113 17 1268 1286
refl 1122
law 1288
subst 1284 17 113 1287 1289
= 1 1155
subst 1291 1122 356 422 1289
subst 1283 1122 1270 1290 1292
subst 1282 356 1270 1293 422
mp 1271 1281 1294
mp 320 1269 1295
intro 1296
intro 1297
mp 1123 422 422
intro 1299
intro 1300
mp 1125 422 1301
intro 1302
dne 1303
mp 1123 1298 1304
intro 1305
mp 150 422 422
intro 1307
intro 1308
mp 1125 422 1309
intro 1310
dne 1311
mp 150 1306 1312
intro 1313
= 299 5
imp 1315 80
all 1316
imp 1317 80
* 1 98
+ 1319 17
= 1320 430
imp 1321 80
imp 1318 1322
imp 1323 80
subst 1324 277 170 422 422
mp 1126 1314 1325
intro 1326
mp 1117 422 422
intro 1328
intro 1329
mp 1119 422 1330
intro 1331
dne 1332
mp 1117 1327 1333
intro 1334
mp 1114 422 422
intro 1336
intro 1337
mp 1119 422 1338
intro 1339
dne 1340
mp 1114 1335 1341
intro 1342
= 1180 5
imp 1344 80
all 1345
imp 1346 80
* 1 277
+ 1348 113
= 1349 430
imp 1350 80
imp 1347 1351
imp 1352 80
subst 1353 277 170 422 422
mp 1120 1343 1354
mp 1110 422 1355
intro 1356
gen 1357
mp 1064 1106 1358
intro 1359
dne 1360
intro 1361
intro 1362
gen 1363
gen 1364
gen 1365
gen 1366
gen 1367
gen 1368
mp 332 1061 1369
intro 1370
* 278 17
+ 1372 113
s 1373
+ 1374 1
= 1375 1373
imp 1376 80
all 1377
imp 1378 80
spec 158 284 422
* 278 5
+ 1381 98
+ 1382 1
= 1383 1373
imp 1384 80
all 1385
imp 1386 80
= 1375 1382
imp 1388 80
all 1389
imp 1390 80
* 1235 98
+ 1392 277
s 1393
+ 1394 1
* 1235 17
+ 1396 113
= 1395 1397
imp 1398 80
all 1399
imp 1400 80
+ 1397 1
= 1402 5
imp 1403 80
all 1404
imp 1405 80
= 1395 5
imp 1407 80
all 1408
imp 1409 80
imp 1406 1410
imp 1401 1411
* 1249 113
+ 1413 356
s 1414
+ 1415 1
= 1416 17
imp 1417 80
all 1418
imp 1419 80
= 1416 5
imp 1421 80
all 1422
imp 1423 80
imp 94 1424
imp 1420 1425
all 1426
s 284
spec 111 1428 422
spec 1427 287 1429
spec 1412 284 1430
+ 1372 278
+ 1432 1
= 1433 1382
imp 1434 80
all 1435
imp 1436 80
= 1375 1432
imp 1438 80
all 1439
imp 1440 80
+ 1392 1235
= 1395 1442
imp 1443 80
all 1444
imp 1445 80
+ 1442 1
= 1447 5
imp 1448 80
all 1449
imp 1450 80
imp 1451 1410
imp 1446 1452
+ 283 275
spec 1427 1454 1429
spec 1453 287 1455
+ 1372 275
+ 1457 1
= 1458 1432
imp 1459 80
all 1460
imp 1461 80
= 1375 1457
imp 1463 80
all 1464
imp 1465 80
+ 1392 278
= 1395 1467
imp 1468 80
all 1469
imp 1470 80
+ 1467 1
= 1472 5
imp 1473 80
all 1474
imp 1475 80
imp 1476 1410
imp 1471 1477
+ 283 298
spec 1427 1479 1429
spec 1478 1454 1480
= 1428 1479
= 1374 1
imp 1483 1410
spec 96 1428 422
spec 1484 1479 1485
= 1 1457
addS 283 98
law 1488
refl 1479
law 1490
subst 1487 1479 1428 1489 1491
mp 1482 1486 1492
mp 1466 1481 1493
+ 1372 1
= 1495 1372
imp 1496 80
all 1497
imp 1498 80
+ 1392 1
= 1500 1392
imp 1501 80
all 1502
imp 1503 80
+ 1392 5
= 1472 1505
imp 1506 80
all 1507
imp 1508 80
imp 1347 1509
imp 1504 1510
+ 1413 1
= 1512 1413
imp 1513 80
all 1514
imp 1515 80
+ 1413 17
+ 1517 1
+ 1413 5
= 1518 1519
imp 1520 80
all 1521
imp 1522 80
imp 94 1523
imp 1516 1524
all 1525
s 477
* 1527 277
+ 1528 1
= 1529 98
imp 1530 80
all 1531
imp 1532 80
+ 1528 17
+ 1534 1
= 1535 121
imp 1536 80
all 1537
imp 1538 80
imp 94 1539
imp 1533 1540
all 1541
all 1542
spec 130 283 422
spec 1543 283 1544
spec 1526 298 1545
spec 1511 275 1546
spec 83 283 422
mp 1499 1547 1548
mp 282 1549 422
mp 1462 1494 1550
mp 1441 1456 1551
+ 1381 1
= 1553 1382
imp 1554 80
all 1555
imp 1556 80
= 1433 1381
imp 1558 80
all 1559
imp 1560 80
= 1447 1396
imp 1562 80
all 1563
imp 1564 80
+ 1396 1
= 1566 5
imp 1567 80
all 1568
imp 1569 80
imp 1570 1451
imp 1565 1571
+ 1413 1249
+ 1573 1
= 1574 17
imp 1575 80
all 1576
imp 1577 80
= 1574 5
imp 1579 80
all 1580
imp 1581 80
imp 94 1582
imp 1578 1583
all 1584
spec 111 1454 422
spec 1585 286 1586
spec 1572 287 1587
* 278 145
+ 1589 1
= 1590 1381
imp 1591 80
all 1592
imp 1593 80
= 1433 1589
imp 1595 80
all 1596
imp 1597 80
* 1235 298
= 1447 1599
imp 1600 80
all 1601
imp 1602 80
+ 1599 1
= 1604 5
imp 1605 80
all 1606
imp 1607 80
imp 1608 1451
imp 1603 1609
* 275 6
spec 1585 1611 1586
spec 1610 286 1612
= 1454 1611
= 1432 1
imp 1615 1451
spec 96 1454 422
spec 1616 1611 1617
= 1 1589
mulS 275 5
law 1620
refl 1611
law 1622
subst 1619 1611 1454 1621 1623
mp 1614 1618 1624
mp 1598 1613 1625
= 1180 278
imp 1627 80
all 1628
imp 1629 80
= 1236 1235
imp 1631 80
all 1632
imp 1633 80
* 1235 5
= 1604 1635
imp 1636 80
all 1637
imp 1638 80
imp 1318 1639
imp 1634 1640
= 1250 1249
imp 1642 80
all 1643
imp 1644 80
* 1249 17
+ 1646 1
* 1249 5
= 1647 1648
imp 1649 80
all 1650
imp 1651 80
imp 94 1652
imp 1645 1653
all 1654
+ 1527 1
= 1656 98
imp 1657 80
all 1658
imp 1659 80
* 1527 17
+ 1661 1
= 1662 134
imp 1663 80
all 1664
imp 1665 80
imp 94 1666
imp 1660 1667
all 1668
all 1669
spec 143 275 422
spec 1670 275 1671
spec 1655 6 1672
spec 1641 1 1673
spec 83 275 422
mp 1630 1674 1675
mp 163 1676 422
mp 1594 1626 1677
mp 1561 1588 1678
= 287 287
spec 1555 17 422
refl 287
law 1682
mp 1680 1681 1683
intro 1684
mp 1557 1679 1685
mp 1437 1552 1686
mp 1391 1431 1687
= 287 284
= 1382 1
imp 1690 1406
spec 96 287 422
spec 1691 284 1692
= 1 1373
refl 284
law 1695
subst 1694 284 277 422 1696
subst 1690 277 284 1697 422
mp 1689 1693 1698
mp 1387 1688 1699
mp 1379 1380 1700
intro 1701
imp 181 80
spec 273 1 422
spec 272 5 1704
mp 1703 1705 422
mp 163 1702 1706
intro 1707
dne 1708
intro 1709
intro 1710
intro 1711
gen 1712
gen 1713
gen 1714
gen 1715
gen 1716
gen 1717
mp 297 1371 1718
intro 1719
imp 1030 80
spec 187 1 422
spec 186 5 1722
imp 107 80
= 8 98
imp 1725 80
all 1726
imp 1727 80
imp 1724 1728
spec 183 5 422
spec 1729 1 1730
mp 177 1731 422
mp 181 1723 1732
imp 321 107
spec 96 5 422
spec 1734 1 1735
subst 1030 1 5 422 1039
mp 90 1736 1737
mp 94 422 1738
intro 1739
mp 1721 1733 1740
intro 1741
gen 1742
gen 1743
mp 274 1720 1744
intro 1745
spec 175 1 422
imp 265 787
spec 166 0 422
spec 1748 1 1749
mp 265 1750 422
subst 1030 1 0 422 1039
mp 786 1751 1752
intro 1753
mp 169 1747 1754
intro 1755
gen 1756
mp 267 1746 1757
intro 1758
* 237 1
+ 1760 0
= 1761 1760
imp 1762 80
imp 243 1763
imp 1764 80
= 384 383
imp 1766 80
imp 247 1767
imp 1768 80
imp 1769 80
all 1770
imp 1771 80
imp 243 1772
imp 1773 80
imp 382 1774
imp 1775 80
imp 253 1776
= 249 383
imp 1778 80
imp 247 1779
imp 1780 80
= 384 369
imp 1782 80
imp 247 1783
imp 1784 80
imp 1785 80
all 1786
imp 1787 80
imp 243 1788
imp 1789 80
imp 382 1790
imp 1791 80
imp 1781 1792
all 1793
= 197 369
imp 1795 80
imp 196 1796
imp 1797 80
= 215 354
imp 1799 80
imp 213 1800
imp 1801 80
imp 1802 80
all 1803
imp 1804 80
imp 209 1805
imp 1806 80
imp 204 1807
imp 1808 80
imp 1798 1809
all 1810
all 1811
spec 230 1760 422
spec 1812 237 1813
spec 1794 1 1814
spec 1777 0 1815
spec 235 51 422
mp 243 422 1817
+ 248 0
= 1819 1
+ 1 1
= 1 248
= 248 1
+ 51 51
* 1824 1
* 1824 5
= 1826 1
+ 52 52
* 51 5
+ 1829 1829
= 1830 1
+ 1 52
+ 5 1829
= 1833 8
spec 53 1 422
refl 1832
law 1836
subst 1834 52 1 1835 1837
+ 1 1829
= 1830 1839
refl 1828
law 1841
subst 1840 52 1 1835 1842
subst 1831 1832 1821 1838 1843
= 1825 1828
+ 51 5
* 1846 1
+ 52 56
= 1847 1848
all 1849
spec 77 51 422
spec 1850 51 1851
spec 1845 1 1852
subst 1827 1828 1821 1844 1853
= 248 61
= 1 1824
= 1824 1
+ 51 0
s 1858
= 1859 170
add0 51
law 1861
refl 1859
law 1863
subst 1860 1858 51 1862 1864
addS 51 0
law 1866
subst 1857 1859 237 1865 1867
refl 1824
law 1869
subst 1856 1824 237 1868 1870
refl 1760
law 1872
subst 1855 237 1824 1871 1873
subst 1823 1825 1821 1854 1874
subst 1822 1760 1821 1875 1873
+ 1821 0
add0 1821
law 1878
+ 1 0
= 1819 1880
refl 1761
law 1882
subst 1881 1760 1821 1875 1883
subst 1820 1877 1821 1879 1884
subst 1820 1821 1760 1876 1885
mp 1762 1818 1886
intro 1887
mp 1765 1816 1888
gen 1889
mp 261 1759 1890
intro 1891
spec 1094 1 1095
spec 88 1 422
mp 88 1893 1894
gen 1895
mp 236 1892 1896
intro 1897
spec 1748 17 1749
= 205 145
imp 1900 80
all 1901
imp 1902 80
imp 163 265
imp 1903 1904
spec 1090 170 1091
spec 1905 17 1906
mp 235 1907 1895
mp 196 422 422
intro 1909
intro 1910
mp 200 422 1911
intro 1912
dne 1913
mp 196 1908 1914
mp 209 1899 1915
refl 17
law 1917
subst 408 17 0 422 1918
mp 780 1916 1919
intro 1920
dne 1921
intro 1922
mp 204 422 1923
spec 220 1 422
mp 201 1925 422
intro 1926
intro 1927
mp 223 1924 1928
intro 1929
intro 1930
gen 1931
gen 1932
gen 1933
gen 1934
mp 231 1898 1935
intro 1936
= 146 17
imp 1938 80
all 1939
imp 1940 80
spec 158 5 422
= 299 17
imp 1943 80
all 1944
imp 1945 80
imp 94 1318
imp 1946 1947
= 276 17
imp 1949 80
all 1950
imp 1951 80
imp 94 1081
imp 1952 1953
all 1954
spec 111 6 422
spec 1955 1 1956
spec 1948 5 1957
imp 322 1318
imp 107 1959
spec 187 5 422
spec 1960 1 1961
mp 94 1962 422
mp 164 1963 422
mp 163 1958 1964
mp 181 1965 422
mp 1941 1942 1966
intro 1967
dne 1968
intro 1969
intro 1970
gen 1971
gen 1972
mp 192 1937 1973
intro 1974
mp 169 1747 422
= 276 98
imp 1977 80
all 1978
imp 1979 80
spec 1978 1 422
+ 275 5
= 1982 1
= 1 119
refl 121
law 1985
subst 1984 121 17 422 1986
subst 408 17 121 1987 1918
= 1982 114
= 1 17
refl 5
law 1991
subst 1990 5 170 422 1992
+ 1 98
+ 51 1994
+ 98 170
+ 113 6
= 1 1997
= 1997 1
+ 98 205
+ 113 1846
= 2001 1
+ 51 99
+ 113 5
+ 51 2004
= 2005 205
= 114 1272
spec 15 98 422
spec 2007 1 2008
refl 2003
law 2010
subst 2006 99 1994 2009 2011
+ 113 205
+ 51 114
= 2013 2014
+ 277 8
+ 5 1131
= 2016 2017
all 2018
spec 34 98 422
spec 2019 51 2020
spec 2015 1 2021
subst 2002 2003 1995 2012 2022
= 1997 114
= 6 1
+ 1 51
spec 15 1 422
spec 14 51 2027
+ 5 51
= 1 2029
= 2029 1
s 1880
+ 5 0
s 2033
= 2034 170
add0 1
law 2036
refl 2032
law 2038
subst 2035 1880 1 2037 2039
addS 1 0
law 2041
subst 2031 2032 170 2040 2042
refl 2026
law 2044
subst 2030 2026 170 2043 2045
subst 2025 2026 205 2028 2046
refl 1996
law 2048
subst 2024 170 205 2047 2049
subst 1999 2000 1995 2023 2050
subst 1998 1996 1995 2051 2049
+ 51 98
+ 2053 1
+ 51 113
+ 2055 5
= 2056 1
+ 2055 1
= 2058 2014
+ 1846 1
+ 51 8
= 2060 2061
all 2062
spec 23 51 422
spec 2063 98 2064
spec 2059 1 2065
subst 2057 2003 1995 2012 2066
= 1982 13
= 275 1
+ 98 51
spec 2007 51 2008
+ 113 51
= 1 2072
= 2072 1
+ 98 0
s 2075
+ 113 0
s 2077
= 2078 170
add0 98
law 2080
refl 2076
law 2082
subst 2079 2075 98 2081 2083
addS 98 0
law 2085
subst 2074 2076 298 2084 2086
refl 2070
law 2088
subst 2073 2070 298 2087 2089
subst 2069 2070 2053 2071 2090
refl 299
law 2092
subst 2068 298 2053 2091 2093
subst 1983 2054 1995 2067 2094
subst 1983 1995 1996 2052 2095
subst 1989 170 5 1993 2096
subst 1983 121 17 1988 2097
mp 1943 1981 2098
intro 2099
mp 1980 422 2100
intro 2101
gen 2102
mp 173 1976 2103
intro 2104
dne 2105
mp 1946 422 2106
intro 2107
= 98 99
= 1 2075
+ 17 0
add0 17
law 2112
refl 2111
law 2114
subst 2110 2111 17 2113 2115
subst 2109 0 1 1752 2116
subst 893 25 5 422 2117
mp 37 422 2118
intro 2119
dne 2120
mp 1946 422 2121
intro 2122
mp 169 2108 2123
intro 2124
dne 2125
mp 1946 422 2126
intro 2127
gen 2128
mp 93 422 2129
intro 2130
dne 2131
intro 2132
intro 2133
gen 2134
gen 2135
mp 188 1975 2136
intro 2137
imp 163 80
= 8 145
imp 2140 80
all 2141
imp 2142 80
imp 2139 2143
all 2144
imp 183 2145
all 2146
imp 88 80
= 8 0
imp 2149 80
all 2150
imp 2151 80
imp 2148 2152
all 2153
ind 183
mp 88 422 1894
intro 2156
dne 2157
intro 2158
gen 2159
mp 2154 2155 2160
= 25 298
imp 2162 80
all 2163
imp 2164 80
= 8 275
imp 2166 80
all 2167
imp 2168 80
spec 152 1 422
spec 151 17 2170
= 114 5
imp 2172 80
all 2173
imp 2174 80
imp 2175 80
imp 2176 1162
spec 2177 1 422
imp 2175 1114
spec 152 17 422
spec 2179 1 2180
mp 107 2181 422
subst 1081 170 5 1993 2182
mp 1946 422 2183
intro 2184
mp 1724 2178 2185
mp 1728 2171 2186
subst 2169 170 5 1993 2187
mp 2165 422 2188
intro 2189
gen 2190
mp 173 1976 2191
intro 2192
dne 2193
mp 2143 422 2194
intro 2195
= 8 298
imp 2197 80
all 2198
imp 2199 80
spec 88 6 422
subst 2200 0 1 1752 2201
mp 2143 422 2202
intro 2203
mp 169 2196 2204
intro 2205
dne 2206
intro 2207
gen 2208
intro 2209
gen 2210
mp 2147 2161 2211
mp 184 2138 2212
intro 2213
= 170 0
imp 2215 80
= 6 170
imp 2217 80
all 2218
imp 2219 80
imp 2216 2220
imp 175 2221
all 2222
= 0 0
imp 2224 80
= 0 170
imp 2226 80
all 2227
imp 2228 80
imp 2225 2229
ind 175
mp 2224 422 795
intro 2232
dne 2233
intro 2234
mp 2230 2231 2235
= 170 170
spec 2218 1 422
refl 170
law 2239
mp 2237 2238 2240
intro 2241
intro 2242
intro 2243
gen 2244
mp 2223 2236 2245
mp 176 2214 2246
intro 2247
mp 163 1958 422
spec 96 1 422
spec 95 5 2250
subst 1990 5 1 422 1992
mp 1030 2251 2252
mp 181 2249 2253
mp 1941 1942 2254
intro 2255
intro 2256
gen 2257
gen 2258
mp 167 2248 2259
intro 2260
nz 1
law 2262
+ 5 170
= 2264 2033
+ 1 6
= 2266 1880
= 6 0
imp 2267 2268
+ 1 145
= 2270 13
= 145 5
imp 2271 2272
all 2273
spec 46 170 422
spec 2274 0 2275
spec 2269 5 2276
+ 17 6
= 2278 1
+ 145 5
= 2280 1
= 1 2111
add0 5
law 2283
refl 2033
law 2285
subst 2282 2033 5 2284 2286
subst 2281 5 2033 2287 422
+ 51 13
= 1 2280
+ 51 17
+ 2291 5
= 2292 1
+ 51 18
= 2294 205
= 25 42
spec 15 5 422
spec 2296 1 2297
refl 2061
law 2299
subst 2295 8 13 2298 2300
+ 2291 1
+ 51 25
= 2302 2303
spec 2063 5 2064
spec 2304 1 2305
subst 2293 2061 2289 2301 2306
= 2280 13
= 145 1
spec 2296 51 2297
+ 17 51
= 1 2311
= 2311 1
s 2111
= 2314 170
refl 2034
law 2316
subst 2315 2033 5 2284 2317
addS 5 0
law 2319
subst 2313 2034 6 2318 2320
refl 2029
law 2322
subst 2312 2029 6 2321 2323
subst 2309 2029 1846 2310 2324
refl 7
law 2326
subst 2308 6 1846 2325 2327
subst 2281 2060 2289 2307 2328
subst 2290 7 2289 2329 2327
+ 5 205
+ 17 1846
= 2332 1
+ 17 205
= 2334 2303
+ 98 8
+ 5 99
= 2336 2337
all 2338
spec 34 5 422
spec 2339 51 2340
spec 2335 1 2341
subst 2333 2061 2289 2301 2342
= 2278 25
refl 2264
law 2345
subst 2344 170 205 2047 2346
subst 2279 2331 2289 2343 2347
subst 2279 2289 7 2330 2348
subst 2279 7 2033 2288 2349
mp 2265 2277 2350
mp 2215 2263 2351
mp 80 422 2352
intro 2353
gen 2354
mp 156 422 2355
intro 2356
dne 2357
intro 2358
gen 2359
mp 159 2261 2360
intro 2361
spec 1151 1 422
+ 298 5
= 2364 170
= 1 121
refl 25
law 2367
subst 2366 25 5 422 2368
subst 1990 5 25 2369 1992
= 2364 1
+ 51 42
s 25
s 121
= 1 2374
= 2374 1
+ 42 51
+ 5 98
+ 2378 51
= 2379 1
+ 1 2291
= 2331 2061
spec 34 1 422
spec 33 51 2383
spec 2382 17 2384
+ 1 2311
+ 5 2070
= 2387 8
= 99 1994
spec 15 17 422
spec 2389 51 2390
refl 2386
law 2392
subst 2388 2311 2291 2391 2393
+ 2378 1
= 2395 2337
spec 23 1 422
spec 22 17 2397
spec 2396 51 2398
subst 2380 2386 2381 2394 2399
subst 2380 2381 2372 2385 2400
s 42
= 1 2379
+ 42 0
s 2404
+ 2378 0
s 2406
= 2407 170
add0 42
law 2409
refl 2405
law 2411
subst 2408 2404 42 2410 2412
addS 42 0
law 2414
subst 2380 2405 2402 2413 2415
refl 2377
law 2417
subst 2403 2377 2402 2416 2418
= 2374 170
spec 2389 1 2390
refl 2373
law 2422
subst 2420 25 42 2421 2423
subst 2376 2402 2377 2419 2424
subst 2376 2377 2372 2401 2425
subst 2375 2373 2372 2426 2423
+ 2053 5
= 2428 1
+ 51 121
= 2430 205
refl 2303
law 2432
subst 2431 25 42 2421 2433
= 2054 2003
spec 2063 17 2064
spec 2435 1 2436
subst 2429 2303 2372 2434 2437
= 2364 13
= 298 1
= 1 2070
= 2070 1
= 2076 170
refl 2314
law 2444
subst 2443 2111 17 2113 2445
addS 17 0
law 2447
subst 2442 2314 145 2446 2448
refl 2311
law 2450
subst 2441 2311 145 2449 2451
subst 2440 2311 2291 2391 2452
refl 146
law 2454
subst 2439 145 2291 2453 2455
subst 2371 2302 2372 2438 2456
subst 2371 2372 2373 2427 2457
subst 2365 25 5 2370 2458
mp 147 2363 2459
intro 2460
mp 1153 422 2461
intro 2462
gen 2463
mp 93 422 2464
intro 2465
dne 2466
intro 2467
gen 2468
gen 2469
mp 153 2362 2470
intro 2471
= 862 132
imp 2473 80
all 2474
imp 2475 80
* 356 113
+ 2477 1
= 2478 861
imp 2479 80
all 2480
imp 2481 80
* 5 98
* 113 1
+ 2483 2484
+ 861 2485
= 2486 132
spec 2480 2485 422
* 17 113
+ 2489 61
+ 2477 2490
= 2491 1319
+ 277 5
+ 356 17
= 1 2494
refl 2493
law 2496
subst 2495 2493 113 422 2497
subst 512 113 2493 2498 1286
* 2494 5
+ 2489 2500
+ 2477 2501
* 2494 1
= 2502 2503
= 1 2004
refl 99
law 2506
subst 2505 99 17 422 2507
subst 408 17 99 2508 1918
= 2502 1
* 98 277
+ 2483 2511
+ 1348 2512
+ 61 2513
* 2493 99
* 2494 2004
= 1 2516
= 2516 1
+ 5 277
* 2519 1994
+ 17 356
+ 5 113
* 2521 2522
= 2523 1
+ 61 2483
+ 1348 2511
+ 2525 2526
* 5 17
+ 2528 2489
* 5 356
* 113 356
+ 2530 2531
+ 2529 2532
= 2533 1
+ 2483 2526
+ 61 2535
+ 2489 2532
+ 2528 2537
+ 2528 1
= 2538 2539
+ 2530 1
+ 2489 2541
+ 2489 1
+ 2530 2543
= 2542 2544
+ 2511 8
+ 2511 1
+ 5 2547
= 2546 2548
all 2549
spec 34 2483 422
spec 2550 1348 2551
spec 2545 2511 2552
refl 2536
law 2554
subst 2540 2535 2513 2553 2555
+ 2529 1
+ 2528 2543
= 2557 2558
* 17 98
+ 2560 5
+ 2561 1
+ 2560 8
= 2562 2563
all 2564
spec 23 61 422
spec 2565 2483 2566
spec 2559 2526 2567
subst 2534 2536 2514 2556 2568
* 5 1994
* 277 1994
+ 2570 2571
* 17 2522
* 356 2522
+ 2573 2574
= 2575 1
+ 2525 2571
+ 2529 2574
= 2578 2557
= 2574 1
* 277 1
+ 2581 861
+ 886 2477
= 2583 1
+ 1348 861
+ 2530 2477
= 2586 2541
* 356 1
* 1 356
= 2588 2589
spec 63 277 422
spec 2590 98 2591
refl 2585
law 2593
subst 2587 861 2511 2592 2594
+ 1 2477
= 2583 2596
spec 2590 1 2591
refl 2582
law 2599
subst 2597 2581 1348 2598 2600
subst 2584 2585 2526 2595 2601
* 356 8
+ 886 2588
= 2603 2604
* 430 8
* 430 1
+ 914 2607
= 2606 2608
all 2609
spec 71 277 422
spec 2610 1 2611
spec 2605 98 2612
subst 2580 2582 2526 2602 2613
refl 2577
law 2615
subst 2579 2571 2526 2614 2616
+ 1 2574
= 2575 2618
= 2573 1
+ 56 2483
+ 66 2489
+ 1 2489
= 2622 2623
* 1 17
= 67 2625
spec 63 5 422
spec 2626 1 2627
refl 2621
law 2629
subst 2624 56 61 2628 2630
* 98 8
* 98 1
+ 134 2633
= 2632 2634
all 2635
spec 71 5 422
spec 2636 1 2637
spec 69 98 2638
subst 2620 2621 2525 2631 2639
refl 2572
law 2641
subst 2619 2570 2525 2640 2642
subst 2576 2577 2527 2617 2643
* 2521 1
+ 67 2588
= 2645 2646
* 121 1
+ 2633 56
= 2648 2649
all 2650
spec 77 5 422
spec 2651 277 2652
spec 2647 1994 2653
subst 2524 2572 2527 2644 2654
subst 2524 2527 2514 2569 2655
* 2519 99
* 2521 2004
= 2658 2645
refl 2657
law 2660
subst 2659 99 1994 2009 2661
* 1 2004
= 2516 2663
+ 1 356
= 1136 2665
spec 15 277 422
spec 2666 5 2667
refl 2515
law 2669
subst 2664 2493 2519 2668 2670
subst 2518 2657 2520 2662 2671
subst 2518 2520 2514 2656 2672
subst 2517 2515 2514 2673 2670
+ 1348 2483
+ 61 2675
+ 2511 2676
+ 2530 2489
+ 2528 2678
+ 2531 2679
= 2680 1
+ 2511 2675
+ 61 2682
+ 2531 2678
+ 2528 2684
= 2685 2539
= 2684 1
+ 2511 2483
+ 1348 2688
+ 2531 2489
+ 2530 2690
= 2691 2541
+ 2531 1
+ 1 2531
= 2693 2694
spec 15 2511 422
spec 2695 2483 2696
refl 2689
law 2698
subst 2692 2688 2512 2697 2699
+ 2531 2541
+ 2530 2693
= 2701 2702
* 277 430
+ 2704 8
+ 2704 1
+ 5 2706
= 2705 2707
all 2708
spec 34 2511 422
spec 2709 1348 2710
spec 2703 2483 2711
subst 2687 2689 2513 2700 2712
refl 2683
law 2714
subst 2686 2682 2513 2713 2715
+ 2531 2539
+ 2528 2693
= 2717 2718
spec 2709 61 2710
spec 2719 2675 2720
subst 2681 2683 2514 2716 2721
* 2493 1
+ 2483 2723
+ 2511 2724
+ 2531 2501
= 2726 2693
= 2501 1
+ 61 1348
+ 2483 2729
+ 2528 2530
+ 2489 2731
= 2732 1
+ 2483 1348
+ 61 2734
+ 2489 2530
+ 2528 2736
= 2737 2539
= 2543 2623
spec 15 2483 422
spec 2739 1348 2740
refl 2735
law 2742
subst 2738 2734 2675 2741 2743
+ 2489 2539
= 2745 2558
spec 2550 61 2551
spec 2746 1348 2747
subst 2733 2735 2676 2744 2748
= 2501 2543
= 2500 1
* 2519 1
* 2521 5
= 2753 1
+ 56 2581
+ 66 886
= 2756 1
+ 61 2581
+ 2528 886
= 2759 2539
refl 2758
law 2761
subst 2760 2581 1348 2598 2762
+ 1 886
= 2756 2764
refl 2755
law 2766
subst 2765 56 61 2628 2767
subst 2757 2758 2729 2763 2768
spec 2647 1 2653
subst 2754 2755 2729 2769 2770
= 2500 61
refl 2723
law 2773
subst 2772 2493 2519 2668 2774
subst 2751 2752 2729 2771 2775
refl 2724
law 2777
subst 2750 2723 2729 2776 2778
subst 2728 2730 2676 2749 2779
refl 2725
law 2781
subst 2727 2724 2676 2780 2782
+ 1 2501
= 2502 2784
+ 861 2724
refl 2786
law 2787
subst 2785 861 2511 2592 2788
subst 2510 2725 2677 2783 2789
subst 2510 2677 2514 2722 2790
subst 2510 2514 2515 2674 2791
subst 2504 99 17 2509 2792
subst 2492 2493 113 2499 2793
mp 2487 2488 2794
intro 2795
mp 2482 422 2796
intro 2797
gen 2798
mp 102 422 2799
intro 2800
dne 2801
mp 2476 422 2802
intro 2803
gen 2804
mp 117 422 2805
intro 2806
dne 2807
intro 2808
intro 2809
gen 2810
gen 2811
gen 2812
gen 2813
mp 144 2472 2814
intro 2815
+ 277 98
+ 2817 1
= 2818 119
imp 2819 80
all 2820
imp 2821 80
+ 356 113
+ 2823 1
= 2824 2817
imp 2825 80
all 2826
imp 2827 80
+ 2817 8
= 2829 119
spec 2826 8 422
+ 2823 18
= 2832 1994
+ 2494 1
= 2832 2834
= 2832 1
+ 98 277
+ 5 2837
+ 1 2838
+ 2493 99
+ 2494 2004
= 1 2841
= 2841 1
+ 2519 1994
+ 2521 2522
= 2845 1
+ 1 2837
+ 5 2847
spec 2339 1 2340
spec 32 2837 2849
+ 277 1994
+ 5 2851
+ 356 2522
+ 17 2853
= 2854 25
= 2853 1
+ 1 2817
+ 5 2823
= 2858 8
spec 2666 98 2667
refl 2857
law 2861
subst 2859 2817 2837 2860 2862
+ 356 8
+ 5 1136
= 2864 2865
+ 430 8
+ 430 1
+ 5 2868
= 2867 2869
all 2870
spec 34 277 422
spec 2871 1 2872
spec 2866 98 2873
subst 2856 2857 2847 2863 2874
refl 2852
law 2876
subst 2855 2851 2847 2875 2877
+ 2521 1
+ 17 1136
= 2879 2880
+ 121 1
= 2882 2336
all 2883
spec 23 5 422
spec 2884 277 2885
spec 2881 1994 2886
subst 2846 2852 2848 2878 2887
subst 2846 2848 2839 2850 2888
+ 2519 99
+ 2521 2004
= 2891 2879
refl 2890
law 2893
subst 2892 99 1994 2009 2894
+ 1 2004
= 2841 2896
refl 2840
law 2898
subst 2897 2493 2519 2668 2899
subst 2843 2890 2844 2895 2900
subst 2843 2844 2839 2889 2901
subst 2842 2840 2839 2902 2899
+ 2837 13
+ 113 356
+ 5 17
+ 2905 2906
= 2907 1
+ 1 2519
+ 98 2909
+ 5 2521
+ 113 2911
= 2912 1
+ 98 2519
+ 1 2914
+ 113 2521
+ 5 2916
= 2917 8
+ 113 25
+ 17 114
= 2919 2920
spec 2019 5 2020
spec 2921 277 2922
refl 2915
law 2924
subst 2918 2914 2838 2923 2925
+ 113 8
+ 5 114
= 2927 2928
spec 2019 1 2020
spec 2929 2519 2930
subst 2913 2915 2839 2926 2931
+ 277 13
+ 98 2933
+ 356 2906
+ 113 2935
= 2936 114
= 2935 1
+ 1 2493
+ 5 2494
= 2940 8
refl 2939
law 2942
subst 2941 2493 2519 2668 2943
spec 2866 5 2873
subst 2938 2939 2909 2944 2945
refl 2934
law 2947
subst 2937 2933 2909 2946 2948
+ 2905 1
+ 113 1136
= 2950 2951
+ 2493 1
= 2953 2016
all 2954
spec 23 98 422
spec 2955 277 2956
spec 2952 13 2957
subst 2908 2934 2910 2949 2958
subst 2908 2910 2839 2932 2959
+ 2837 8
+ 2905 18
= 2962 2950
refl 2961
law 2964
subst 2963 8 13 2298 2965
+ 1 18
= 2832 2967
refl 2829
law 2969
subst 2968 2817 2837 2860 2970
subst 2836 2961 2904 2966 2971
subst 2836 2904 2839 2960 2972
subst 2836 2839 2840 2903 2973
subst 2835 99 17 2509 2974
subst 2833 2493 113 2499 2975
mp 2830 2831 2976
intro 2977
mp 2828 422 2978
intro 2979
gen 2980
mp 102 422 2981
intro 2982
dne 2983
mp 2822 422 2984
intro 2985
gen 2986
mp 117 422 2987
intro 2988
dne 2989
intro 2990
intro 2991
gen 2992
gen 2993
gen 2994
gen 2995
mp 131 2816 2996
intro 2997
= 114 17
imp 2999 80
all 3000
imp 3001 80
= 2927 17
spec 1133 8 422
+ 277 18
= 3005 1
= 3005 13
+ 277 17
= 1 3008
refl 2004
law 3010
subst 3009 2004 98 422 3011
refl 98
law 3013
subst 465 98 2004 3012 3014
+ 1 2522
+ 2004 1
+ 3008 5
= 1 3018
= 3018 1
+ 2522 1
+ 17 277
+ 3022 5
= 3023 1
+ 5 1272
spec 32 113 2849
+ 17 2493
= 3027 25
= 1131 1275
spec 15 113 422
spec 3029 1 3030
refl 2928
law 3032
subst 3028 114 1272 3031 3033
+ 3022 1
+ 17 1131
= 3035 3036
spec 2884 113 2885
spec 3037 1 3038
subst 3024 2928 3025 3034 3039
subst 3024 3025 3016 3026 3040
= 3018 13
spec 3029 5 3030
refl 3017
law 3044
subst 3042 2004 2522 3043 3045
subst 3020 3021 3016 3041 3046
subst 3019 3017 3016 3047 3045
+ 113 13
+ 277 2906
= 3050 1
+ 5 3008
= 3052 8
refl 2896
law 3054
subst 3053 2004 2522 3043 3055
all 2866
spec 34 113 422
spec 3057 1 3058
spec 2018 5 3059
subst 3051 2896 3016 3056 3060
= 3005 1131
refl 2927
law 3063
subst 3062 8 13 2298 3064
subst 3006 3049 3016 3061 3065
subst 3006 3016 3017 3048 3066
subst 3007 2004 98 3015 3067
subst 3006 99 17 2509 3068
mp 3003 3004 3069
intro 3070
mp 1135 422 3071
intro 3072
gen 3073
mp 102 422 3074
intro 3075
dne 3076
mp 3002 422 3077
intro 3078
gen 3079
mp 102 422 3080
intro 3081
dne 3082
intro 3083
intro 3084
gen 3085
gen 3086
gen 3087
mp 112 2998 3088
intro 3089
= 2033 1
spec 92 0 422
= 2111 1
subst 3093 5 1 422 2284
mp 3091 3092 3094
intro 3095
intro 3096
gen 3097
gen 3098
mp 97 3090 3099
intro 3100
spec 86 1 422
spec 3 1 422
mp 3 3102 3103
intro 3104
gen 3105
mp 89 3101 3106
intro 3107
= 1880 1
spec 81 0 422
mp 3109 3110 2037
intro 3111
gen 3112
mp 84 3108 3113
intro 3114
+ 98 17
* 3116 5
= 3117 1
* 1 18
* 5 3116
= 3120 1
+ 2625 61
+ 2483 2528
= 3123 1
+ 67 61
+ 134 2528
= 3126 334
spec 63 1 422
spec 62 5 3128
refl 3125
law 3130
subst 3127 61 56 3129 3131
+ 1 2528
= 3123 3133
spec 62 17 3128
refl 3122
law 3136
subst 3134 2625 67 3135 3137
subst 3124 3125 74 3132 3138
* 5 99
+ 2483 56
= 3140 3141
spec 71 1 422
spec 70 17 3143
spec 3142 5 3144
subst 3121 3122 74 3139 3145
* 3116 1
* 1 3116
= 3147 3148
spec 63 18 422
spec 3149 1 3150
subst 3118 3119 74 3146 3151
gen 3152
gen 3153
gen 3154
mp 78 3115 3155
intro 3156
* 17 2264
* 17 170
+ 66 3159
= 3158 3160
imp 69 3161
all 3162
* 5 1880
* 5 0
+ 56 3165
= 3164 3166
ind 69
* 17 2033
= 3169 1
= 66 1
+ 56 0
+ 66 0
= 3173 197
* 17 0
= 1 3175
mul0 5
law 3177
refl 3165
law 3179
subst 3176 3165 0 3178 3180
refl 3172
law 3182
subst 3174 0 3165 3181 3183
= 1 3173
add0 56
law 3186
subst 3185 3172 56 3187 3183
subst 3171 3172 3166 3184 3188
= 3169 67
refl 3164
law 3191
subst 3190 1880 1 2037 3192
subst 3170 56 3166 3189 3193
mp 3167 3168 3194
* 98 2278
= 3196 1
* 17 9
s 18
* 98 3199
= 3200 1
+ 65 17
* 98 18
+ 3203 98
= 3204 1
+ 68 17
+ 214 134
+ 3207 98
= 3208 1
+ 67 17
+ 66 3210
+ 134 98
+ 214 3212
= 3213 215
* 98 6
= 1 3215
mulS 17 1
law 3217
refl 3159
law 3219
subst 3216 3159 3210 3218 3220
refl 3211
law 3222
subst 3214 3210 3159 3221 3223
+ 3207 1
+ 214 334
= 3225 3226
+ 842 1
+ 304 8
= 3228 3229
all 3230
spec 23 66 422
spec 3231 67 3232
spec 3227 17 3233
subst 3209 3211 3160 3224 3234
= 3204 1994
refl 3202
law 3237
subst 3236 65 68 422 3238
subst 3205 3206 3160 3235 3239
mulS 17 8
law 3241
subst 3201 3202 3160 3240 3242
= 3196 2633
addS 5 1
law 3245
refl 3158
law 3247
subst 3244 2264 9 3246 3248
subst 3197 3198 3160 3243 3249
intro 3250
gen 3251
mp 3163 3195 3252
gen 3253
gen 3254
mp 72 3157 3255
intro 3256
* 5 170
* 170 5
= 3258 3259
imp 62 3260
all 3261
* 1 0
= 3263 48
ind 62
= 3165 1
* 0 5
= 1 3267
spec 49 1 422
refl 48
law 3270
subst 3268 48 0 3269 3271
mul0 1
law 3273
subst 3266 0 48 3272 3274
mp 3264 3265 3275
* 17 6
= 3277 1
+ 56 5
+ 66 17
= 3280 1
+ 61 5
* 6 17
= 1 3283
spec 59 1 422
spec 58 5 3285
refl 3259
law 3287
subst 3284 3259 3282 3286 3288
= 3280 42
refl 3279
law 3291
subst 3290 56 61 422 3292
subst 3281 3282 3259 3289 3293
mulS 5 1
law 3295
subst 3278 3279 3259 3294 3296
intro 3297
gen 3298
mp 3262 3276 3299
gen 3300
mp 64 3257 3301
intro 3302
* 6 170
+ 3258 170
= 3304 3305
imp 58 3306
all 3307
* 170 0
+ 3263 0
= 3309 3310
ind 58
* 6 0
= 3313 1
+ 3165 0
= 1 3315
add0 3263
law 3317
refl 3310
law 3319
subst 3316 3310 3263 3318 3320
= 1 3165
refl 3263
law 3323
subst 3322 3263 0 3274 3324
subst 786 3263 3310 3321 3325
mul0 170
law 3327
subst 3314 0 3310 3326 3328
mp 3311 3312 3329
* 145 6
= 3331 1
+ 55 6
+ 1170 145
= 3334 1
+ 57 6
+ 66 5
+ 3337 145
= 3338 1
+ 57 5
s 3340
+ 3337 17
s 3342
= 3343 1
+ 3279 1
s 3345
+ 3280 5
s 3347
= 3348 1
+ 3279 170
+ 3280 6
= 3351 2266
= 1 3277
refl 3258
law 3354
subst 3353 3258 3279 3296 3355
refl 3350
law 3357
subst 3352 3279 3258 3356 3358
= 1 3351
addS 3279 1
law 3361
subst 3360 3350 3346 3362 3358
subst 3349 3350 3305 3359 3363
= 3343 170
+ 3337 1
+ 197 5
= 3366 3367
+ 214 5
+ 3369 1
+ 215 5
= 3370 3371
all 3372
spec 29 56 422
spec 3373 1 3374
spec 3368 5 3375
refl 3341
law 3377
subst 3365 3340 3345 3376 3378
subst 3344 3346 3305 3364 3379
addS 57 5
law 3381
subst 3339 3341 3305 3380 3382
= 3334 2270
refl 3333
law 3385
subst 3384 55 57 422 3386
subst 3335 3336 3305 3383 3387
mulS 6 1
law 3389
subst 3332 3333 3305 3388 3390
intro 3391
gen 3392
mp 3308 3330 3393
gen 3394
mp 60 3303 3395
intro 3396
* 51 170
= 3398 170
imp 53 3399
all 3400
* 51 0
= 3402 0
ind 53
mul0 51
law 3405
mp 3403 3404 3406
* 51 6
= 3408 1
+ 52 51
+ 1829 51
= 3411 1
+ 52 0
s 3413
+ 1829 0
s 3415
= 3416 1
s 52
s 1829
= 3419 170
refl 3418
law 3421
subst 3420 52 1 422 3422
= 3416 170
add0 52
law 3425
refl 3414
law 3427
subst 3424 3413 52 3426 3428
subst 3417 3418 170 3423 3429
addS 52 0
law 3431
subst 3412 3414 170 3430 3432
mulS 51 1
law 3434
subst 3409 3410 170 3433 3435
intro 3436
gen 3437
mp 3401 3407 3438
mp 54 3397 3439
intro 3440
* 0 170
= 3442 0
imp 49 3443
all 3444
* 0 0
= 3446 0
ind 49
mul0 0
law 3449
mp 3447 3448 3450
* 0 6
= 3452 1
+ 48 0
+ 3267 0
= 3455 1
add0 48
law 3457
subst 3456 48 0 422 3458
mulS 0 1
law 3460
subst 3453 3454 0 3459 3461
intro 3462
gen 3463
mp 3445 3451 3464
mp 50 3441 3465
intro 3466
= 99 25
imp 3468 836
= 114 8
= 113 5
imp 3470 3471
all 3472
spec 40 17 422
spec 3473 5 3474
spec 3469 1 3475
= 121 1
= 2378 1
spec 14 5 2027
subst 3478 13 8 3479 422
subst 3477 42 8 3480 2421
mp 36 3476 3481
intro 3482
gen 3483
gen 3484
gen 3485
mp 47 3467 3486
intro 3487
+ 17 170
= 3489 2264
imp 3490 37
imp 38 3491
all 3492
= 2033 1880
imp 3494 90
ind 38
subst 3093 1880 1 2037 422
subst 321 2033 1 3497 2287
intro 3498
mp 3495 3496 3499
= 2373 9
inj 25 8
law 3502
+ 98 6
= 3504 1
subst 3505 2264 9 3246 422
= 1 3504
addS 17 1
law 3508
refl 3489
law 3510
subst 3507 3489 2373 3509 3511
subst 2376 3489 9 3506 3512
mp 3501 3503 3513
mp 36 422 3514
intro 3515
intro 3516
gen 3517
mp 3493 3500 3518
gen 3519
gen 3520
mp 41 3488 3521
intro 3522
+ 98 18
= 3524 1
+ 3116 5
= 3526 1
+ 2906 1
+ 17 98
+ 3529 1
+ 17 99
= 3530 3531
spec 2884 17 2885
spec 3532 1 3533
= 3526 13
spec 2389 5 2390
refl 19
law 3537
subst 3535 18 2906 3536 3538
subst 3527 3528 31 3534 3539
= 1 3526
+ 3116 1
+ 98 25
= 3542 3543
= 3017 2927
all 3545
spec 23 17 422
spec 3546 5 3547
spec 3544 1 3548
subst 3541 19 20 3549 3538
subst 3525 19 31 3540 3550
gen 3551
gen 3552
gen 3553
mp 35 3523 3554
intro 3555
+ 17 13
+ 121 17
= 1 3558
spec 3546 1 3547
spec 2883 5 3560
refl 26
law 3562
subst 3559 26 3557 3561 3563
= 3524 99
refl 20
law 3566
subst 3565 8 13 2298 3567
subst 3525 3557 26 3564 3568
subst 3527 20 26 3569 3549
gen 3570
gen 3571
gen 3572
mp 30 3556 3573
intro 3574
+ 18 170
+ 17 2264
= 3576 3577
imp 21 3578
all 3579
+ 8 0
+ 5 1880
= 3581 3582
ind 21
+ 18 0
= 3585 1
= 18 25
= 1 2033
refl 1880
law 3589
subst 3588 1880 1 2037 3590
refl 8
law 3592
subst 3587 1 1880 3591 3593
add0 8
law 3595
subst 3586 8 3582 3594 3596
mp 3583 3584 3597
+ 3116 6
= 3599 1
s 19
s 3526
= 3602 1
s 20
s 3524
= 3605 1
+ 17 9
+ 98 3199
= 3608 99
= 1 2278
subst 3610 2264 9 3246 2346
refl 3607
law 3612
subst 3609 9 2264 3611 3613
= 1 3608
addS 17 8
law 3616
subst 3615 3607 3604 3617 3613
subst 3606 3607 3577 3614 3618
= 3602 170
refl 3601
law 3621
subst 3620 19 20 422 3622
subst 3603 3604 3577 3619 3623
addS 18 1
law 3625
subst 3600 3601 3577 3624 3626
intro 3627
gen 3628
mp 3580 3598 3629
gen 3630
gen 3631
mp 24 3575 3632
intro 3633
+ 170 5
= 2264 3635
imp 14 3636
all 3637
= 1880 2
ind 14
+ 0 5
= 1 3641
refl 2
law 3643
subst 3642 2 1 3103 3644
subst 3091 1 2 3645 2037
mp 3639 3640 3646
= 3199 1
s 13
+ 6 17
= 1 3650
spec 11 1 422
spec 10 5 3652
refl 3635
law 3654
subst 3651 3635 3649 3653 3655
= 3199 170
refl 9
law 3658
subst 3657 8 13 422 3659
subst 3648 3649 3635 3656 3660
subst 2279 9 3635 3661 3246
intro 3662
gen 3663
mp 3638 3647 3664
gen 3665
mp 16 3634 3666
intro 3667
+ 6 170
s 2264
= 3669 3670
imp 10 3671
all 3672
+ 170 0
= 3674 2032
ind 10
+ 6 0
= 3677 1
subst 2217 1 1880 3591 2240
add0 170
law 3680
subst 3678 170 2032 3679 3681
mp 3675 3676 3682
+ 145 6
= 3684 1
s 7
s 2280
= 3687 1
s 9
s 3199
= 3690 170
refl 3689
law 3692
subst 3691 9 2264 3611 3693
= 3687 170
refl 3686
law 3696
subst 3695 7 9 422 3697
subst 3688 3689 3670 3694 3698
addS 6 1
law 3700
subst 3685 3686 3670 3699 3701
intro 3702
gen 3703
mp 3673 3683 3704
gen 3705
mp 12 3668 3706
intro 3707
+ 0 170
= 3709 170
imp 3 3710
all 3711
+ 0 0
= 3713 0
ind 3
add0 0
law 3716
mp 3714 3715 3717
+ 0 6
= 3719 1
s 2
s 3641
= 3722 170
refl 3721
law 3724
subst 3723 2 1 422 3725
addS 0 1
law 3727
subst 3720 3721 170 3726 3728
intro 3729
gen 3730
mp 3712 3718 3731
mp 4 3708 3732"
run_cmd HalfMeta.Checked.install ``target ``certificate `HalfReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ HalfKernel.Derives .pa [] target :=
  (HalfKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : HalfKernel.Env) : HalfKernel.Holds ρ target :=
  HalfKernel.accept_sound verified ρ
theorem paConsistent : ¬ HalfKernel.Derives .pa [] .bot := HalfKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + n1) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n4) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n5) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((n4 = n3) → ((n5 = n2) → False)) → False))))))))))) → False)) → False) :=
  HalfKernel.export_negative verified HalfKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + n1) = ((Nat.succ (Nat.succ 0)) * n0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n6) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n6) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n4) + n6) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n5) + n6) = n0))))) → ((n4 = n3) ∧ (n5 = n2))))))))))))) :=
  HalfKernel.export_correct verified HalfKernel.emptyEnv em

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
end HalfReplay
