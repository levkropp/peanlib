-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact PValueReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PValueKernel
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

end PValueKernel



namespace PValueKernel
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

end PValueKernel



namespace PValueKernel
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

end PValueKernel



namespace PValueKernel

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

end PValueKernel



namespace PValueKernel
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

end PValueKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PValueKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PValueKernel.Term.var
  | "z" => some ``PValueKernel.Term.zero
  | "s" => some ``PValueKernel.Term.succ
  | "+" => some ``PValueKernel.Term.add
  | "*" => some ``PValueKernel.Term.mul
  | "bot" => some ``PValueKernel.Form.bot
  | "=" => some ``PValueKernel.Form.eq
  | "in" => some ``PValueKernel.Form.mem
  | "imp" => some ``PValueKernel.Form.imp
  | "all" => some ``PValueKernel.Form.allN
  | "allS" => some ``PValueKernel.Form.allS
  | "refl" => some ``PValueKernel.Law.refl
  | "inj" => some ``PValueKernel.Law.injective
  | "nz" => some ``PValueKernel.Law.nonzero
  | "add0" => some ``PValueKernel.Law.addZero
  | "addS" => some ``PValueKernel.Law.addSucc
  | "mul0" => some ``PValueKernel.Law.mulZero
  | "mulS" => some ``PValueKernel.Law.mulSucc
  | "?" => some ``PValueKernel.Proof.hole
  | "hyp" => some ``PValueKernel.Proof.hyp
  | "law" => some ``PValueKernel.Proof.law
  | "intro" => some ``PValueKernel.Proof.intro
  | "mp" => some ``PValueKernel.Proof.app
  | "dne" => some ``PValueKernel.Proof.dne
  | "gen" => some ``PValueKernel.Proof.genN
  | "genS" => some ``PValueKernel.Proof.genS
  | "spec" => some ``PValueKernel.Proof.specN
  | "specS" => some ``PValueKernel.Proof.specS
  | "subst" => some ``PValueKernel.Proof.subst
  | "ind" => some ``PValueKernel.Proof.ind
  | "comp" => some ``PValueKernel.Proof.comp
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

end PValueKernel.Export



namespace PValueMeta.Direct
open PValueKernel Lean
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
  | term (t : PValueKernel.Term)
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

def termM : PValueKernel.Term → M Expr
  | .var n => do aM ``PValueKernel.Term.var #[← natM n]
  | .zero => cM ``PValueKernel.Term.zero
  | .succ x => do aM ``PValueKernel.Term.succ #[← termM x]
  | .add x y => do aM ``PValueKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PValueKernel.Term.mul #[← termM x,← termM y]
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

end PValueMeta.Direct

open PValueKernel Lean
namespace PValueMeta.Checked
open PValueMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PValueKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : PValueKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PValueKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PValueMeta.Checked

namespace PValueMeta.Checked
open PValueKernel Lean Direct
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
end PValueMeta.Checked



namespace PValueReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PValueKernel.Form :=
  peanis_table% "v n1
z
= 0 1
v n0
= 3 1
imp 2 4
bot
imp 2 6
s 1
= 3 8
imp 7 9
imp 10 6
imp 5 11
imp 12 6
imp 4 2
imp 5 6
imp 14 15
imp 16 6
imp 13 17
all 18
all 19
* 0 3
= 21 1
imp 22 6
all 23
imp 24 6
v n2
= 21 26
imp 27 6
all 28
imp 29 6
imp 30 9
imp 25 31
all 32
imp 33 9
all 34
s 8
+ 36 3
v n5
= 37 38
imp 39 6
all 40
imp 41 6
v n6
= 21 43
imp 44 6
all 45
imp 46 6
imp 9 6
= 3 38
imp 48 49
imp 47 50
all 51
imp 52 6
imp 42 53
imp 54 6
v n3
= 56 1
imp 57 6
= 26 1
imp 59 6
= 21 38
imp 61 6
all 62
imp 63 6
v n4
= 21 65
imp 66 6
all 67
imp 68 6
imp 69 9
imp 64 70
all 71
+ 43 3
= 73 8
imp 74 6
all 75
imp 76 6
imp 77 59
= 65 1
imp 79 59
* 8 0
s 81
= 37 82
imp 83 6
all 84
imp 85 6
* 3 82
+ 87 8
= 26 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
s 26
+ 96 3
v n8
= 97 98
imp 99 6
all 100
imp 101 6
s 0
+ 103 3
* 96 56
s 105
= 104 106
imp 107 6
all 108
imp 109 6
* 3 106
+ 111 0
= 65 112
imp 113 6
all 114
imp 115 6
imp 116 6
imp 110 117
imp 118 6
v n11
* 0 120
s 121
+ 122 3
s 96
* 124 56
s 125
= 123 126
imp 127 6
all 128
imp 129 6
* 3 126
+ 131 121
= 65 132
imp 133 6
all 134
imp 135 6
imp 136 6
imp 130 137
imp 138 6
imp 119 139
imp 102 140
all 141
all 142
s 56
+ 144 3
s 43
* 146 0
s 147
= 145 148
imp 149 6
all 150
imp 151 6
* 3 148
+ 153 56
= 26 154
imp 155 6
all 156
imp 157 6
imp 158 6
imp 152 159
imp 160 6
imp 161 6
imp 143 162
imp 163 6
imp 164 6
imp 95 165
imp 166 6
imp 167 6
all 168
imp 169 6
imp 170 6
all 171
imp 172 6
* 3 0
= 174 38
imp 175 6
imp 173 176
imp 177 6
imp 178 6
all 179
imp 180 6
= 37 43
imp 182 6
all 183
imp 184 6
imp 79 6
* 43 3
= 187 0
imp 188 6
all 189
imp 190 6
imp 191 6
imp 186 192
imp 185 193
imp 194 6
imp 181 195
imp 196 6
imp 197 6
imp 80 198
imp 199 6
imp 200 6
imp 78 201
imp 202 6
imp 203 6
all 204
imp 205 6
imp 77 2
imp 57 2
v n7
= 97 209
imp 210 6
all 211
imp 212 6
imp 213 140
all 214
all 215
s 38
* 217 0
s 218
= 145 219
imp 220 6
all 221
imp 222 6
* 3 219
+ 224 56
= 26 225
imp 226 6
all 227
imp 228 6
imp 229 6
imp 223 230
imp 231 6
imp 232 6
imp 216 233
imp 234 6
imp 235 6
imp 95 236
imp 237 6
imp 238 6
all 239
imp 240 6
imp 241 6
all 242
imp 243 6
= 174 65
imp 245 6
imp 244 246
imp 247 6
imp 248 6
all 249
imp 250 6
imp 58 192
imp 185 252
imp 253 6
imp 251 254
imp 255 6
imp 256 6
imp 208 257
imp 258 6
imp 259 6
imp 207 260
imp 261 6
imp 262 6
all 263
imp 264 6
+ 0 3
= 266 26
imp 267 6
all 268
imp 269 6
* 38 3
= 271 56
imp 272 6
all 273
imp 274 6
imp 275 6
imp 270 276
imp 276 270
imp 278 6
imp 277 279
imp 280 6
imp 265 281
imp 206 282
imp 72 283
imp 60 284
imp 58 285
imp 55 286
all 287
all 288
all 289
all 290
all 291
= 37 56
imp 293 6
all 294
imp 295 6
= 3 56
imp 48 297
imp 69 298
all 299
imp 300 6
imp 296 301
imp 302 6
+ 65 3
= 304 8
imp 305 6
all 306
imp 307 6
imp 308 2
imp 59 2
v n9
* 0 311
s 312
+ 313 3
= 314 126
imp 315 6
all 316
imp 317 6
+ 131 312
= 65 319
imp 320 6
all 321
imp 322 6
imp 323 6
imp 318 324
imp 325 6
imp 119 326
imp 213 327
all 328
all 329
imp 330 233
imp 331 6
imp 332 6
imp 95 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 338 6
all 339
imp 340 6
= 174 56
imp 342 6
imp 341 343
imp 344 6
imp 345 6
all 346
imp 347 6
= 37 65
imp 349 6
all 350
imp 351 6
* 65 3
= 353 0
imp 354 6
all 355
imp 356 6
imp 357 6
imp 60 358
imp 352 359
imp 360 6
imp 348 361
imp 362 6
imp 363 6
imp 310 364
imp 365 6
imp 366 6
imp 309 367
imp 368 6
imp 369 6
all 370
imp 371 6
* 56 3
= 373 26
imp 374 6
all 375
imp 376 6
+ 8 3
= 378 0
imp 379 6
all 380
imp 381 6
imp 377 382
imp 372 383
imp 7 384
imp 303 385
all 386
all 387
all 388
= 37 26
imp 390 6
all 391
imp 392 6
* 0 98
s 394
+ 395 3
= 396 126
imp 397 6
all 398
imp 399 6
+ 131 394
= 65 401
imp 402 6
all 403
imp 404 6
imp 405 6
imp 400 406
imp 407 6
imp 119 408
imp 213 409
all 410
all 411
s 65
+ 413 3
= 414 219
imp 415 6
all 416
imp 417 6
+ 224 65
= 26 419
imp 420 6
all 421
imp 422 6
imp 423 6
imp 418 424
imp 425 6
imp 426 6
imp 412 427
imp 428 6
imp 429 6
imp 95 430
imp 431 6
imp 432 6
all 433
imp 434 6
imp 435 6
all 436
imp 437 6
+ 38 3
= 439 8
imp 440 6
all 441
imp 442 6
imp 443 2
v n10
* 0 445
s 446
+ 447 3
= 448 126
imp 449 6
all 450
imp 451 6
+ 131 446
= 65 453
imp 454 6
all 455
imp 456 6
imp 457 6
imp 452 458
imp 459 6
imp 119 460
imp 213 461
all 462
all 463
imp 464 233
imp 465 6
imp 466 6
imp 95 467
imp 468 6
imp 469 6
all 470
imp 471 6
imp 472 6
all 473
imp 474 6
imp 475 343
imp 476 6
imp 477 6
all 478
imp 479 6
= 271 0
imp 481 6
all 482
imp 483 6
imp 484 6
imp 60 485
imp 42 486
imp 487 6
imp 480 488
imp 489 6
imp 490 6
imp 310 491
imp 492 6
imp 493 6
imp 444 494
imp 495 6
imp 496 6
all 497
imp 498 6
= 3 26
imp 499 500
imp 438 501
all 502
all 503
imp 393 504
all 505
all 506
+ 56 3
= 508 8
imp 509 6
all 510
imp 511 6
imp 512 2
= 8 1
imp 514 2
imp 412 233
imp 516 6
imp 517 6
imp 95 518
imp 519 6
imp 520 6
all 521
imp 522 6
imp 523 6
all 524
imp 525 6
= 174 8
imp 527 6
imp 526 528
imp 529 6
imp 530 6
all 531
imp 532 6
imp 514 6
= 373 0
imp 535 6
all 536
imp 537 6
imp 538 6
imp 534 539
imp 296 540
imp 541 6
imp 533 542
imp 543 6
imp 544 6
imp 515 545
imp 546 6
imp 547 6
imp 513 548
imp 549 6
imp 550 6
all 551
imp 552 6
imp 553 4
all 554
all 555
= 37 0
imp 557 6
all 558
imp 559 6
imp 526 343
imp 561 6
imp 562 6
all 563
imp 564 6
imp 60 539
imp 296 566
imp 567 6
imp 565 568
imp 569 6
imp 570 6
imp 310 571
imp 572 6
imp 573 6
imp 513 574
imp 575 6
imp 576 6
all 577
imp 578 6
imp 579 9
all 580
imp 560 581
all 582
* 26 3
= 584 0
imp 585 6
all 586
imp 587 6
imp 588 6
imp 372 4
all 590
imp 589 591
all 592
all 593
imp 594 6
imp 583 595
imp 596 6
imp 597 6
imp 556 598
imp 599 6
imp 600 6
imp 507 601
imp 602 6
imp 603 6
imp 389 604
imp 605 6
imp 606 6
imp 292 607
imp 608 6
imp 609 6
imp 35 610
imp 611 6
imp 612 6
imp 20 613
imp 614 6"
noncomputable def certificate : PValueKernel.Proof :=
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
= 55 5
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
= 5 0
imp 236 196
imp 236 89
= 1 51
imp 238 239
imp 240 89
imp 237 241
imp 242 89
imp 196 236
imp 237 89
imp 244 245
imp 246 89
imp 243 247
all 248
all 249
= 59 0
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
imp 258 239
imp 254 259
all 260
imp 261 239
all 262
s 51
+ 264 1
* 51 5
s 266
= 265 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 51
= 17 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
= 174 0
imp 281 89
all 282
imp 283 89
* 173 117
s 285
= 7 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 5
= 132 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
v n5
* 5 300
s 301
+ 302 1
s 173
* 304 117
s 305
= 303 306
imp 307 89
all 308
imp 309 89
* 1 306
+ 311 301
= 132 312
imp 313 89
all 314
imp 315 89
imp 316 89
imp 310 317
imp 318 89
imp 299 319
imp 284 320
all 321
all 322
imp 280 89
imp 323 324
imp 325 89
imp 326 89
imp 280 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 332 89
all 333
imp 334 89
all 335
+ 51 1
= 337 6
imp 338 89
all 339
imp 340 89
all 341
= 337 17
imp 343 89
all 344
imp 345 89
= 337 5
imp 347 89
all 348
imp 349 89
= 337 69
imp 351 89
all 352
imp 353 89
imp 350 354
imp 346 355
all 356
all 357
* 117 1
= 359 17
imp 360 89
all 361
imp 362 89
= 359 69
imp 364 89
all 365
imp 366 89
imp 363 367
all 368
all 369
all 370
imp 178 113
all 372
all 373
= 25 69
imp 375 89
all 376
imp 377 89
imp 350 378
all 379
all 380
= 8 117
imp 382 89
all 383
imp 384 89
imp 385 258
imp 350 386
all 387
imp 126 89
imp 388 389
imp 390 89
imp 391 89
imp 350 392
imp 393 89
imp 394 89
all 395
imp 396 89
all 397
all 398
s 117
= 7 400
imp 401 89
all 402
imp 403 89
* 400 1
+ 405 5
= 406 17
imp 407 89
all 408
imp 409 89
imp 410 89
imp 404 411
imp 412 89
imp 413 89
all 414
imp 415 89
all 416
all 417
* 286 1
+ 419 5
= 420 132
imp 421 89
all 422
imp 423 89
imp 424 89
imp 290 425
imp 426 89
imp 427 299
all 428
all 429
all 430
all 431
imp 299 89
all 433
imp 434 89
all 435
all 436
all 437
imp 350 202
all 439
* 5 5
* 5 441
s 442
= 58 443
imp 444 89
all 445
imp 446 89
imp 350 447
all 448
* 117 17
* 450 59
* 153 70
= 451 452
all 453
all 454
all 455
all 456
= 337 132
imp 458 89
all 459
imp 460 89
= 8 132
imp 462 89
all 463
imp 464 89
= 59 300
imp 466 89
all 467
imp 468 89
imp 465 469
imp 350 470
all 471
= 25 117
imp 473 89
all 474
imp 475 89
= 7 17
imp 477 89
all 478
imp 479 89
* 173 300
s 481
* 482 5
* 400 300
s 484
* 485 1
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 480 494
imp 476 495
imp 472 496
imp 461 497
all 498
all 499
all 500
all 501
s 70
* 5 503
+ 504 1
* 17 505
s 506
s 69
* 508 503
= 507 509
all 510
all 511
all 512
= 59 117
imp 514 89
all 515
imp 516 89
imp 209 517
imp 350 518
all 519
= 7 117
imp 521 89
all 522
imp 523 89
* 6 132
s 525
* 526 1
* 400 132
s 528
* 529 17
s 530
= 527 531
imp 532 89
all 533
imp 534 89
imp 524 535
all 536
imp 537 89
all 538
imp 539 89
imp 520 540
imp 346 541
all 542
all 543
s 405
+ 450 5
* 545 546
+ 17 547
* 1 546
+ 549 17
* 550 400
+ 551 5
= 548 552
all 553
all 554
all 555
all 556
= 174 529
imp 558 89
all 559
imp 560 89
* 1 529
+ 562 17
= 300 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
* 529 1
= 571 5
imp 572 89
all 573
imp 574 89
+ 300 5
= 576 563
imp 577 89
all 578
imp 579 89
imp 580 89
imp 561 581
imp 582 89
imp 575 583
imp 570 584
all 585
all 586
all 587
all 588
all 589
= 337 117
imp 591 89
all 592
imp 593 89
= 59 132
imp 595 89
all 596
imp 597 89
imp 385 598
imp 350 599
all 600
= 5 563
imp 602 89
all 603
imp 604 89
imp 605 89
imp 561 606
imp 607 89
= 174 300
imp 609 89
all 610
imp 611 89
v n6
* 173 613
s 614
= 7 615
imp 616 89
all 617
imp 618 89
v n7
* 1 615
+ 621 5
= 620 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 619 627
imp 628 89
= 117 622
imp 630 89
all 631
imp 632 89
imp 633 89
imp 619 634
imp 635 89
imp 629 636
imp 612 637
all 638
all 639
imp 640 89
imp 608 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 385 646
imp 601 647
imp 594 648
all 649
all 650
all 651
all 652
imp 299 465
all 654
all 655
all 656
all 657
imp 205 480
all 659
all 660
s 132
+ 662 1
s 300
= 663 664
imp 665 89
all 666
imp 667 89
* 662 5
+ 669 117
= 670 300
* 662 1
+ 672 17
= 673 300
imp 674 209
imp 671 675
imp 668 676
all 677
all 678
all 679
all 680
all 681
all 682
= 174 400
imp 684 89
all 685
imp 686 89
+ 405 17
= 688 132
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
= 406 132
imp 696 89
all 697
imp 698 89
imp 699 89
imp 404 700
imp 701 89
imp 702 109
imp 695 703
all 704
all 705
all 706
all 707
imp 299 427
all 709
all 710
all 711
all 712
= 7 529
imp 714 89
all 715
imp 716 89
+ 562 5
= 300 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 717 723
imp 724 89
imp 725 109
imp 570 726
all 727
all 728
all 729
all 730
all 731
= 133 5
imp 733 89
all 734
imp 735 89
* 173 132
s 737
= 7 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 5
= 117 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
imp 629 751
imp 612 752
all 753
all 754
imp 755 89
all 756
imp 757 89
imp 736 758
imp 388 759
imp 350 760
all 761
all 762
all 763
all 764
+ 400 1
s 669
= 766 767
imp 768 89
all 769
imp 770 89
* 1 767
+ 772 117
= 17 773
imp 774 89
all 775
imp 776 89
imp 777 89
imp 771 778
imp 779 89
= 174 613
imp 781 89
all 782
imp 783 89
* 173 620
s 785
= 7 786
imp 787 89
all 788
imp 789 89
v n8
* 1 786
+ 792 5
= 791 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 790 798
imp 799 89
imp 800 299
imp 784 801
all 802
all 803
imp 804 89
imp 780 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
all 813
all 814
all 815
all 816
* 173 791
s 818
= 7 819
imp 820 89
all 821
imp 822 89
v n9
* 1 819
+ 825 5
= 824 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 823 831
imp 832 89
imp 833 629
imp 612 834
all 835
all 836
= 174 117
imp 838 89
all 839
imp 840 89
= 300 744
imp 842 89
all 843
imp 844 89
imp 845 89
imp 742 846
imp 847 89
imp 848 629
imp 841 849
imp 837 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
* 5 620
s 859
+ 860 1
= 861 306
imp 862 89
all 863
imp 864 89
+ 311 859
= 132 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 865 871
imp 872 89
imp 299 873
imp 784 874
all 875
all 876
imp 780 89
imp 877 878
imp 879 89
imp 880 89
imp 280 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
s 613
= 174 890
imp 891 89
all 892
imp 893 89
imp 894 874
all 895
all 896
* 117 300
s 898
+ 899 1
s 662
* 901 5
s 902
= 900 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 898
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
imp 916 89
imp 897 917
imp 918 89
imp 919 89
imp 280 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 889 928
all 929
all 930
all 931
imp 889 89
all 933
imp 934 89
all 935
all 936
= 70 5
imp 938 89
all 939
imp 940 89
= 359 5
imp 942 89
all 943
imp 944 89
imp 941 945
imp 363 946
all 947
all 948
all 949
* 5 613
s 951
+ 952 1
= 953 306
imp 954 89
all 955
imp 956 89
+ 311 951
= 132 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 957 963
imp 964 89
imp 299 965
imp 284 966
all 967
all 968
= 766 267
imp 970 89
all 971
imp 972 89
+ 272 117
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 973 979
imp 980 89
imp 981 89
imp 969 982
imp 983 89
imp 984 89
imp 280 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 239
all 994
all 995
= 766 903
imp 997 89
all 998
imp 999 89
+ 908 117
= 17 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 1000 1006
imp 1007 89
imp 1008 89
imp 897 1009
imp 1010 89
imp 1011 89
imp 280 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
= 174 620
imp 1021 89
all 1022
imp 1023 89
* 5 791
s 1025
+ 1026 1
= 1027 306
imp 1028 89
all 1029
imp 1030 89
+ 311 1025
= 132 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 299 1039
imp 1024 1040
all 1041
all 1042
* 664 5
s 1044
= 766 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 117
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1043 1059
imp 1060 89
imp 1061 89
imp 280 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
* 1 117
= 5 1071
imp 1072 89
imp 1070 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1020 1078
all 1079
all 1080
all 1081
= 663 1045
imp 1083 89
all 1084
imp 1085 89
+ 1050 132
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1093 89
imp 1094 89
imp 1043 1095
imp 1096 89
imp 1097 89
imp 280 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1070 109
imp 1106 1107
all 1108
all 1109
all 1110
all 1111
* 5 824
s 1113
+ 1114 1
= 1115 306
imp 1116 89
all 1117
imp 1118 89
+ 311 1113
= 132 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1119 1125
imp 1126 89
imp 299 1127
imp 784 1128
all 1129
all 1130
imp 1131 878
imp 1132 89
imp 1133 89
imp 280 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
+ 791 613
= 174 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 1128
all 1148
all 1149
* 300 117
s 1151
+ 1152 1
+ 613 132
s 1154
* 1155 5
s 1156
= 1153 1157
imp 1158 89
all 1159
imp 1160 89
* 1 1157
+ 1162 1151
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
imp 1170 89
imp 1150 1171
imp 1172 89
imp 1173 89
imp 280 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1142 1182
all 1183
all 1184
imp 889 1185
all 1186
all 1187
all 1188
= 174 791
imp 1190 89
all 1191
imp 1192 89
imp 1193 1128
all 1194
all 1195
* 890 5
s 1197
= 663 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 132
= 17 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 89
imp 1196 1212
imp 1213 89
imp 1214 89
imp 280 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1024 1128
all 1224
all 1225
imp 1226 1059
imp 1227 89
imp 1228 89
imp 280 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 941
imp 1223 1238
imp 137 1239
all 1240
all 1241
all 1242
all 1243
all 1244
= 17 0
imp 1246 89
* 450 1
= 1248 153
imp 1249 89
all 1250
imp 1251 89
imp 1252 941
imp 1247 1253
all 1254
all 1255
all 1256
= 265 300
imp 1258 89
all 1259
imp 1260 89
v n10
* 5 1262
s 1263
+ 1264 1
= 1265 306
imp 1266 89
all 1267
imp 1268 89
+ 311 1263
= 132 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1269 1275
imp 1276 89
imp 299 1277
imp 1024 1278
all 1279
all 1280
imp 1281 1059
imp 1282 89
imp 1283 89
imp 280 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
= 64 117
imp 1292 1293
all 1294
* 300 1
= 1296 5
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
= 174 824
imp 1302 89
all 1303
imp 1304 89
imp 1305 1278
all 1306
all 1307
s 620
* 1309 5
s 1310
= 766 1311
imp 1312 89
all 1313
imp 1314 89
* 1 1311
+ 1316 117
= 17 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1315 1322
imp 1323 89
imp 1324 89
imp 1308 1325
imp 1326 89
imp 1327 89
imp 280 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 598
all 1337
= 133 17
imp 1339 89
all 1340
imp 1341 89
imp 1338 1342
imp 1342 1338
imp 1344 89
imp 1343 1345
imp 1346 89
imp 1301 1347
imp 1295 1348
imp 1247 1349
imp 1261 1350
all 1351
all 1352
all 1353
all 1354
all 1355
+ 300 1
= 1357 51
imp 1358 89
all 1359
imp 1360 89
imp 1361 1246
= 117 0
imp 1363 1246
imp 1193 1278
all 1365
all 1366
= 766 1198
imp 1368 89
all 1369
imp 1370 89
+ 1203 117
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1379 89
imp 1367 1380
imp 1381 89
imp 1382 89
imp 280 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
* 1 17
= 1392 132
imp 1393 89
imp 1391 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1363 89
= 1296 17
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1400 1405
imp 1261 1406
imp 1407 89
imp 1399 1408
imp 1409 89
imp 1410 89
imp 1364 1411
imp 1412 89
imp 1413 89
imp 1362 1414
imp 1415 89
imp 1237 1293
imp 1416 1417
all 1418
all 1419
all 1420
all 1421
all 1422
= 133 51
imp 1424 89
all 1425
imp 1426 89
imp 1427 236
imp 1246 236
imp 1293 89
imp 1237 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
= 265 132
imp 1436 89
all 1437
imp 1438 89
* 132 1
= 1440 5
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1247 1445
imp 1439 1446
imp 1447 89
imp 1435 1448
imp 1449 89
imp 1450 89
imp 1429 1451
imp 1452 89
imp 1453 89
imp 1428 1454
imp 1455 89
all 1417
imp 1456 1457
all 1458
all 1459
all 1460
all 1461
imp 1456 1447
all 1463
all 1464
all 1465
all 1466
imp 1237 598
all 1468
imp 1456 1469
all 1470
all 1471
all 1472
all 1473
= 118 51
imp 1475 89
all 1476
imp 1477 89
imp 1478 236
= 0 0
imp 1480 236
= 64 0
imp 1482 89
imp 1070 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
= 265 117
imp 1489 89
all 1490
imp 1491 89
imp 1480 89
imp 945 89
imp 1493 1494
imp 1492 1495
imp 1496 89
imp 1488 1497
imp 1498 89
imp 1499 89
imp 1481 1500
imp 1501 89
imp 1502 89
imp 1479 1503
imp 1504 89
imp 1505 236
all 1506
all 1507
all 1508
imp 1456 1428
all 1510
all 1511
all 1512
all 1513
+ 613 1
= 1515 51
imp 1516 89
all 1517
imp 1518 89
imp 1519 1363
= 132 0
imp 1521 1363
v n11
* 5 1523
s 1524
+ 1525 1
= 1526 306
imp 1527 89
all 1528
imp 1529 89
+ 311 1524
= 132 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1530 1536
imp 1537 89
imp 299 1538
imp 1305 1539
all 1540
all 1541
imp 1542 1325
imp 1543 89
imp 1544 89
imp 280 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
= 1071 300
imp 1554 89
imp 1553 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
= 265 613
imp 1561 89
all 1562
imp 1563 89
imp 1521 89
* 613 1
= 1566 117
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1565 1571
imp 1564 1572
imp 1573 89
imp 1560 1574
imp 1575 89
imp 1576 89
imp 1522 1577
imp 1578 89
imp 1579 89
imp 1520 1580
imp 1581 89
imp 1519 236
imp 1521 236
imp 1024 1539
all 1585
all 1586
imp 1587 1059
imp 1588 89
imp 1589 89
imp 280 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
= 64 300
imp 1599 89
imp 1598 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1566 5
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1565 1610
imp 1564 1611
imp 1612 89
imp 1605 1613
imp 1614 89
imp 1615 89
imp 1584 1616
imp 1617 89
imp 1618 89
imp 1583 1619
imp 1620 89
= 117 5
imp 1621 1622
imp 1582 1623
all 1624
all 1625
all 1626
all 1627
all 1628
all 1629
imp 941 89
imp 1456 89
all 1632
imp 1633 89
imp 1634 196
all 1635
imp 1631 1636
all 1637
all 1638
= 663 117
imp 1640 89
all 1641
imp 1642 89
s 151
+ 1644 1
= 1645 153
imp 1646 89
all 1647
imp 1648 89
imp 113 1649
imp 346 1650
imp 1643 1651
all 1652
all 1653
all 1654
all 1655
imp 1634 89
all 1657
imp 1658 89
all 1659
all 1660
imp 1070 258
all 1662
imp 1361 236
imp 1292 1430
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1247 1301
imp 1261 1670
imp 1671 89
imp 1669 1672
imp 1673 89
imp 1674 89
imp 1429 1675
imp 1676 89
imp 1677 89
imp 1664 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 126
all 1684
imp 1663 1685
imp 1685 1663
imp 1687 89
imp 1686 1688
imp 1689 89
imp 197 1690
imp 1492 1691
all 1692
all 1693
all 1694
imp 239 89
= 1 117
imp 1696 1697
imp 598 1698
all 1699
imp 1700 89
imp 1492 1701
imp 1702 89
imp 784 1040
all 1704
all 1705
imp 1706 878
imp 1707 89
imp 1708 89
imp 280 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 517
all 1718
imp 1363 236
= 64 132
imp 1721 89
imp 1292 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1400 1301
imp 1261 1728
imp 1729 89
imp 1727 1730
imp 1731 89
imp 1732 89
imp 1720 1733
imp 1734 89
imp 1735 89
imp 1664 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 113
all 1742
imp 1719 1743
imp 1743 1719
imp 1745 89
imp 1744 1746
imp 1747 89
imp 238 1748
imp 1703 1749
all 1750
all 1751
all 1752
= 174 51
imp 1754 89
all 1755
imp 1756 89
imp 1757 320
all 1758
all 1759
* 264 5
s 1761
= 766 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 117
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1760 1776
imp 1777 89
imp 1778 89
imp 280 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
all 1787
imp 363 350
imp 1634 1789
imp 238 1790
imp 1703 1791
all 1792
all 1793
all 1794
= 59 613
imp 1796 89
all 1797
imp 1798 89
= 1 300
imp 1696 1800
imp 1799 1801
all 1802
imp 1803 89
imp 1261 1804
imp 1805 89
imp 598 239
imp 469 1807
all 1808
imp 1519 1246
imp 1521 1246
imp 1193 1539
all 1812
all 1813
imp 1814 1380
imp 1815 89
imp 1816 89
imp 280 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 1600
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1613
imp 1831 89
imp 1832 89
imp 1811 1833
imp 1834 89
imp 1835 89
imp 1810 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1598 1722
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1400 1610
imp 1564 1847
imp 1848 89
imp 1846 1849
imp 1850 89
imp 1851 89
imp 1720 1852
imp 1853 89
imp 1854 89
imp 1583 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
= 1296 117
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 209 1865
imp 1865 209
imp 1867 89
imp 1866 1868
imp 1869 89
imp 1860 1870
imp 1841 1871
imp 1809 1872
imp 1247 1873
imp 1400 1874
imp 1806 1875
all 1876
all 1877
all 1878
all 1879
all 1880
imp 1621 89
all 1882
imp 1883 89
= 1 17
imp 1884 1885
all 1886
imp 1456 1887
all 1888
all 1889
all 1890
all 1891
imp 889 350
all 1893
all 1894
imp 350 1895
all 1896
imp 197 113
imp 941 1898
all 1899
all 1900
= 48 5
imp 1902 89
all 1903
imp 1904 89
imp 1905 196
all 1906
imp 258 109
imp 941 1908
all 1909
all 1910
= 59 51
imp 1912 89
all 1913
imp 1914 89
imp 1915 239
all 1916
= 52 5
imp 1918 89
imp 1070 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
= 359 51
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 197 1929
imp 1492 1930
imp 1931 89
imp 1924 1932
imp 1933 89
imp 1934 89
imp 244 1935
imp 1936 89
imp 1937 89
imp 1479 1938
imp 1939 89
imp 889 1940
imp 1492 1941
all 1942
all 1943
all 1944
= 265 17
imp 1946 89
all 1947
imp 1948 89
imp 1683 1885
imp 1106 1950
all 1951
all 1952
imp 1949 1953
all 1954
all 1955
= 25 51
imp 1957 89
all 1958
imp 1959 89
imp 1960 1636
all 1961
all 1962
= 51 0
imp 1964 236
= 64 51
imp 1966 89
imp 1070 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1964 89
imp 1973 1494
imp 1492 1974
imp 1975 89
imp 1972 1976
imp 1977 89
imp 1978 89
imp 1965 1979
imp 1980 89
imp 1981 89
imp 1479 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 196
all 1988
all 1989
= 265 5
imp 1991 89
all 1992
imp 1993 89
imp 1070 1430
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1247 1494
imp 1492 2000
imp 2001 89
imp 1999 2002
imp 2003 89
imp 2004 89
imp 1429 2005
imp 2006 89
imp 2007 89
imp 1479 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 239
all 2014
imp 1994 2015
all 2016
imp 1639 89
imp 2017 2018
imp 2019 89
imp 2020 89
imp 1990 2021
imp 2022 89
imp 2023 89
imp 1956 2024
imp 2025 89
imp 2026 89
imp 1795 2027
imp 2028 89
imp 2029 89
imp 1881 2030
imp 2031 89
imp 2032 89
imp 263 2033
imp 2034 89
hyp
mp 250 2036 2036
mp 263 2036 2036
mp 1881 2036 2036
mp 1795 2036 2036
mp 1956 2036 2036
mp 1990 2036 2036
mp 2017 2036 2036
mp 1639 2043 2036
intro 2044
mp 2020 2042 2045
intro 2046
mp 2023 2041 2047
intro 2048
mp 2026 2040 2049
intro 2050
mp 2029 2039 2051
intro 2052
mp 2032 2038 2053
intro 2054
mp 2035 2037 2055
intro 2056
intro 2057
imp 1757 966
all 2059
all 2060
= 663 1762
imp 2062 89
all 2063
imp 2064 89
+ 1767 132
= 17 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 2065 2071
imp 2072 89
imp 2073 89
imp 2061 2074
imp 2075 89
imp 2076 89
imp 280 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 1757 874
all 2086
all 2087
+ 664 1
= 2089 1762
imp 2090 89
all 2091
imp 2092 89
+ 1767 300
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
imp 2101 89
imp 2088 2102
imp 2103 89
imp 2104 89
imp 280 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 1237 1722
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 1400 1445
imp 1439 2119
imp 2120 89
imp 2118 2121
imp 2122 89
imp 2123 89
imp 1720 2124
imp 2125 89
imp 2126 89
imp 1428 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 239
imp 2113 2133
imp 1757 1040
all 2135
all 2136
imp 2137 2074
imp 2138 89
imp 2139 89
imp 280 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 1683 239
imp 2148 2149
all 2150
imp 1226 1095
imp 2152 89
imp 2153 89
imp 280 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 1598 1430
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 1247 1610
imp 1564 2168
imp 2169 89
imp 2167 2170
imp 2171 89
imp 2172 89
imp 1429 2173
imp 2174 89
imp 2175 89
imp 1583 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 1885
imp 2162 2182
all 2183
all 2184
imp 1492 2185
spec 1955 5 2036
spec 2186 51 2187
mp 1949 2188 2036
spec 2151 5 2189
spec 2134 1 2190
spec 1787 5 2036
mp 2085 2191 2192
mp 2013 2193 2036
intro 2194
gen 2195
intro 2196
gen 2197
mp 2017 2058 2198
intro 2199
= 8 51
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 1915 89
spec 1638 1 2036
spec 1637 51 2207
spec 115 1 2036
spec 114 51 2209
spec 1916 1 2036
mp 1915 2211 2036
mp 239 2210 2212
mp 2204 2036 2213
intro 2214
mp 2206 2208 2215
mp 1989 2036 2216
intro 2217
spec 1962 1 2036
spec 1961 51 2219
mp 2204 2220 2036
mp 1989 2036 2221
intro 2222
mp 2205 2218 2223
intro 2224
dne 2225
gen 2226
mp 1990 2200 2227
intro 2228
imp 1391 1722
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 1730
imp 2235 89
imp 2236 89
imp 1364 2237
imp 2238 89
imp 2239 89
imp 1362 2240
imp 2241 89
imp 2242 1362
imp 1621 1583
all 2244
+ 620 1
= 2246 51
imp 2247 89
all 2248
imp 2249 89
imp 2250 236
v n12
* 5 2252
s 2253
+ 2254 1
= 2255 306
imp 2256 89
all 2257
imp 2258 89
+ 311 2253
= 132 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2259 2265
imp 2266 89
imp 299 2267
imp 1024 2268
all 2269
all 2270
imp 2271 1059
imp 2272 89
imp 2273 89
imp 280 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 1430
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
= 265 620
imp 2288 89
all 2289
imp 2290 89
* 620 1
= 2292 5
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 1247 2297
imp 2291 2298
imp 2299 89
imp 2287 2300
imp 2301 89
imp 2302 89
imp 1429 2303
imp 2304 89
imp 2305 89
imp 2251 2306
imp 2307 89
imp 2308 2251
all 2309
all 2310
spec 1513 117 2036
spec 2311 17 2312
spec 2245 5 2313
spec 2243 1 2314
mp 1456 2315 2036
mp 1427 2316 2036
mp 236 2036 2317
intro 2318
gen 2319
mp 1633 2036 2320
intro 2321
dne 2322
intro 2323
gen 2324
intro 2325
gen 2326
gen 2327
mp 1963 2229 2328
intro 2329
imp 1860 1697
imp 1427 1246
imp 236 1246
imp 1196 1380
imp 2334 89
imp 2335 89
imp 280 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
= 52 17
imp 2345 89
imp 2344 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
= 1440 51
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 238 2356
imp 1439 2357
imp 2358 89
imp 2351 2359
imp 2360 89
imp 2361 89
imp 2333 2362
imp 2363 89
imp 2364 89
imp 2332 2365
imp 2366 89
imp 1361 1363
imp 1246 1363
imp 1336 1430
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 1672
imp 2375 89
imp 2376 89
imp 2369 2377
imp 2378 89
imp 2379 89
imp 2368 2380
imp 2381 89
imp 2282 1600
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 1565 2297
imp 2291 2388
imp 2389 89
imp 2387 2390
imp 2391 89
imp 2392 89
imp 1584 2393
imp 2394 89
imp 2395 89
imp 2251 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
= 1 132
imp 2401 2402
all 2403
imp 2382 2404
+ 791 1
= 2406 51
imp 2407 89
all 2408
imp 2409 89
imp 2410 236
= 300 0
imp 2412 236
v n13
* 5 2414
s 2415
+ 2416 1
= 2417 306
imp 2418 89
all 2419
imp 2420 89
+ 311 2415
= 132 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2421 2427
imp 2428 89
imp 299 2429
imp 1024 2430
all 2431
all 2432
imp 2433 1059
imp 2434 89
imp 2435 89
imp 280 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
= 64 613
imp 2445 89
imp 2444 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
= 265 791
imp 2452 89
all 2453
imp 2454 89
imp 2412 89
* 791 1
= 2457 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2455 2463
imp 2464 89
imp 2451 2465
imp 2466 89
imp 2467 89
imp 2413 2468
imp 2469 89
imp 2470 89
imp 2411 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 1885
all 2477
imp 1857 2478
all 2479
+ 824 1
= 2481 51
imp 2482 89
all 2483
imp 2484 89
imp 2485 236
v n14
* 5 2487
s 2488
+ 2489 1
= 2490 306
imp 2491 89
all 2492
imp 2493 89
+ 311 2488
= 132 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2494 2500
imp 2501 89
imp 299 2502
imp 1024 2503
all 2504
all 2505
imp 2506 1059
imp 2507 89
imp 2508 89
imp 280 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 1600
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
= 265 824
imp 2523 89
all 2524
imp 2525 89
* 824 1
= 2527 5
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 1565 2532
imp 2526 2533
imp 2534 89
imp 2522 2535
imp 2536 89
imp 2537 89
imp 1584 2538
imp 2539 89
imp 2540 89
imp 2486 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 1885
all 2547
imp 2308 2548
all 2549
all 2550
spec 1891 117 2036
spec 2551 5 2552
spec 2480 17 2553
spec 2405 51 2554
imp 196 1363
imp 1336 1919
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
= 1296 51
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 197 2566
imp 1261 2567
imp 2568 89
imp 2561 2569
imp 2570 89
imp 2571 89
imp 2556 2572
imp 2573 89
imp 2574 89
imp 2368 2575
imp 2576 89
imp 2344 2577
imp 1261 2578
imp 784 1278
all 2580
all 2581
imp 2582 878
imp 2583 89
imp 2584 89
imp 280 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 1598 1919
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
= 1566 51
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 197 2603
imp 1564 2604
imp 2605 89
imp 2598 2606
imp 2607 89
imp 2608 89
imp 244 2609
imp 2610 89
imp 2611 89
imp 1583 2612
imp 2613 89
imp 2593 2614
imp 1564 2615
all 2616
spec 1944 117 2036
spec 2617 17 2618
spec 2579 5 2619
mp 1439 2620 2036
mp 1106 2621 2036
mp 2367 2555 2622
spec 2331 1 2623
mp 1683 2624 2036
intro 2625
intro 2626
gen 2627
gen 2628
intro 2629
gen 2630
gen 2631
mp 1956 2330 2632
intro 2633
= 265 51
imp 2635 89
all 2636
imp 2637 89
spec 186 51 2036
imp 736 1994
imp 1439 2640
imp 113 1994
imp 1949 2642
all 2643
spec 130 264 2036
spec 2644 17 2645
spec 2641 51 2646
mp 1492 2647 2036
mp 1478 2648 2036
mp 2638 2639 2649
intro 2650
dne 2651
intro 2652
mp 1479 2036 2653
= 0 1
imp 2655 89
imp 350 2656
spec 194 0 2036
spec 2657 1 2658
imp 1070 350
imp 1142 350
all 2661
spec 1896 17 2036
= 337 264
imp 2664 89
all 2665
imp 2666 89
imp 1994 350
imp 2667 2668
imp 113 350
imp 346 2670
all 2671
spec 130 51 2036
spec 2672 264 2673
spec 2669 17 2674
spec 107 51 2036
mp 2667 2675 2676
mp 1492 2677 2036
mp 594 2663 2678
spec 2662 5 2679
spec 2660 1 2680
mp 889 2681 2036
mp 350 2659 2682
= 1 5
refl 1
law 2685
subst 2684 1 0 2036 2686
mp 2655 2683 2687
intro 2688
mp 196 2689 2036
intro 2690
dne 2691
intro 2692
mp 244 2036 2693
imp 53 89
imp 889 2695
imp 2696 89
spec 1922 1 2036
mp 889 2036 2036
spec 53 1 2036
mp 53 2699 2700
intro 2701
mp 2697 2698 2702
intro 2703
mp 1924 2036 2704
= 17 51
= 51 17
= 51 1
imp 2708 89
imp 1994 2709
spec 194 51 2036
spec 2710 17 2711
mp 1492 2712 2036
refl 17
law 2714
subst 1697 17 51 2036 2715
mp 2707 2713 2716
intro 2717
spec 1916 17 2036
mp 1928 2719 2036
mp 2706 2718 2720
intro 2721
intro 2722
intro 2723
mp 1931 2705 2724
intro 2725
mp 1934 2694 2726
intro 2727
mp 1937 2654 2728
intro 2729
intro 2730
intro 2731
gen 2732
gen 2733
gen 2734
mp 1945 2634 2735
intro 2736
spec 1910 1 2036
spec 1909 51 2738
mp 1915 2739 2036
spec 92 1 2036
mp 92 2740 2741
intro 2742
gen 2743
mp 1917 2737 2744
intro 2745
= 17 1
imp 385 2747
imp 126 2748
spec 219 5 2036
spec 2749 1 2750
imp 197 126
imp 945 2752
spec 1900 5 2036
spec 2753 1 2754
mp 941 2755 2036
mp 197 2756 2036
mp 113 2751 2757
spec 1900 1 2036
spec 1899 5 2759
mp 258 2760 2036
mp 238 2761 2036
mp 209 2758 2762
mp 109 2036 2763
intro 2764
refl 5
law 2766
subst 1885 5 0 2036 2767
subst 109 0 5 2768 2036
intro 2769
= 48 17
imp 2771 89
all 2772
imp 2773 89
spec 1906 5 2036
subst 517 1 0 2036 2036
mp 2774 2775 2776
mp 236 2770 2777
subst 2684 1 5 2778 2686
mp 109 2036 2779
intro 2780
mp 197 2765 2781
intro 2782
dne 2783
mp 109 2036 2784
intro 2785
subst 2747 0 1 2687 2036
intro 2787
spec 1906 1 2036
subst 258 5 0 2036 2036
mp 1905 2789 2790
mp 196 2788 2791
mp 109 2036 2792
intro 2793
mp 238 2786 2794
intro 2795
dne 2796
intro 2797
intro 2798
gen 2799
gen 2800
mp 1911 2746 2801
intro 2802
spec 49 1 2036
* 0 5
= 1 2805
refl 48
law 2807
subst 2806 48 5 2036 2808
subst 2747 48 0 2804 2809
mp 236 2036 2810
intro 2811
gen 2812
mp 1904 2036 2813
intro 2814
dne 2815
intro 2816
gen 2817
mp 1907 2803 2818
intro 2819
+ 153 1
= 2821 17
imp 2822 89
all 2823
imp 2824 89
= 118 153
imp 2826 89
all 2827
imp 2828 89
= 133 151
imp 2830 89
all 2831
imp 2832 89
= 152 5
imp 2834 89
all 2835
imp 2836 89
imp 2837 736
imp 2833 2838
= 1357 17
imp 2840 89
all 2841
imp 2842 89
= 1357 5
imp 2844 89
all 2845
imp 2846 89
imp 113 2847
imp 2843 2848
all 2849
spec 130 17 2036
spec 2850 70 2851
spec 2839 5 2852
* 132 5
= 133 2854
imp 2855 89
all 2856
imp 2857 89
imp 350 2858
spec 380 17 2036
spec 2859 1 2860
imp 2656 350
imp 102 2862
spec 215 0 2036
spec 2863 1 2864
spec 102 1 2036
mp 102 2865 2866
refl 0
law 2868
subst 196 0 1 2036 2869
mp 196 2036 2870
intro 2871
mp 2656 2867 2872
mp 350 2861 2873
mp 2829 2853 2874
= 153 1
imp 2876 2837
spec 115 70 2036
spec 2877 5 2878
mp 938 2879 2036
mp 2825 2875 2880
intro 2881
* 17 0
mul0 17
law 2884
= 153 359
refl 70
law 2887
subst 2886 1 0 2036 2888
subst 2876 2883 0 2885 2889
= 1 153
subst 2891 70 5 2036 2888
subst 2747 70 0 2890 2892
mp 236 2036 2893
intro 2894
mp 197 2882 2895
mp 122 2036 2896
intro 2897
gen 2898
mp 940 2036 2899
intro 2900
dne 2901
intro 2902
intro 2903
gen 2904
gen 2905
mp 1901 2820 2906
intro 2907
imp 1020 350
all 2909
imp 1894 2910
all 2911
imp 993 350
all 2913
ind 1894
imp 284 874
all 2916
all 2917
imp 2918 982
imp 2919 89
imp 2920 89
imp 280 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 239
spec 995 5 2036
spec 2930 1 2931
mp 993 2932 2036
subst 2684 1 51 2933 2686
spec 97 51 2036
subst 350 51 1 2934 2935
intro 2936
gen 2937
mp 2914 2915 2938
= 174 1309
imp 2940 89
all 2941
imp 2942 89
imp 2943 1040
all 2944
all 2945
s 664
* 2947 5
s 2948
= 766 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 117
= 17 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
imp 2962 89
imp 2946 2963
imp 2964 89
imp 2965 89
imp 280 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
* 1 132
= 5 2975
imp 2976 89
imp 2344 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2974 2982
imp 894 1128
all 2984
all 2985
imp 2986 1009
imp 2987 89
imp 2988 89
imp 280 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
* 1 300
= 5 2998
imp 2999 89
imp 1292 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 2997 3005
all 3006
spec 1081 17 2036
spec 3007 5 3008
spec 2983 1 3009
mp 1020 3010 2036
mp 1072 2036 2036
intro 3012
intro 3013
mp 1074 2036 3014
intro 3015
dne 3016
subst 1885 5 1071 3017 2767
spec 357 1 2036
spec 356 117 3019
imp 2344 350
spec 3021 1 2036
mp 1070 2036 2036
intro 3023
intro 3024
mp 1074 2036 3025
intro 3026
dne 3027
mp 1070 3022 3028
mp 350 3020 3029
mp 461 3030 2036
subst 350 1071 5 3018 3031
mp 346 2036 3032
intro 3033
gen 3034
mp 1077 3011 3035
intro 3036
dne 3037
intro 3038
gen 3039
intro 3040
gen 3041
mp 2912 2939 3042
intro 3043
gen 3044
mp 1897 2908 3045
intro 3046
= 5 117
imp 2250 1246
imp 2412 1246
imp 1193 2268
all 3051
all 3052
imp 3053 1380
imp 3054 89
imp 3055 89
imp 280 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
= 1392 613
imp 3065 89
imp 3064 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
= 2292 17
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 2456 3076
imp 2291 3077
imp 3078 89
imp 3071 3079
imp 3080 89
imp 3081 89
imp 3050 3082
imp 3083 89
imp 3084 89
imp 3049 3085
imp 3086 89
imp 2250 1521
imp 2412 1521
= 174 1262
imp 3090 89
all 3091
imp 3092 89
imp 3093 2268
all 3094
all 3095
s 791
* 3097 5
s 3098
= 766 3099
imp 3100 89
all 3101
imp 3102 89
* 1 3099
+ 3104 117
= 17 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3103 3110
imp 3111 89
imp 3112 89
imp 3096 3113
imp 3114 89
imp 3115 89
imp 280 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 2446
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 2456 2297
imp 2291 3130
imp 3131 89
imp 3129 3132
imp 3133 89
imp 3134 89
imp 3089 3135
imp 3136 89
imp 3137 89
imp 3088 3138
imp 3139 89
= 17 132
imp 3140 3141
imp 3087 3142
imp 2410 1363
= 613 0
imp 3145 1363
imp 1305 2430
all 3147
all 3148
imp 3149 1325
imp 3150 89
imp 3151 89
imp 280 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
= 1071 620
imp 3161 89
imp 3160 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3145 89
= 2457 117
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3168 3173
imp 2455 3174
imp 3175 89
imp 3167 3176
imp 3177 89
imp 3178 89
imp 3146 3179
imp 3180 89
imp 3181 89
imp 3144 3182
imp 3183 89
imp 3145 236
= 64 620
imp 3186 89
imp 2444 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3168 2462
imp 2455 3193
imp 3194 89
imp 3192 3195
imp 3196 89
imp 3197 89
imp 3185 3198
imp 3199 89
imp 3200 89
imp 2411 3201
imp 3202 89
imp 3203 1622
imp 3184 3204
all 3205
imp 2485 1521
= 620 0
imp 3208 1521
imp 3093 2503
all 3210
all 3211
imp 3212 3113
imp 3213 89
imp 3214 89
imp 280 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
= 1071 791
imp 3224 89
imp 3223 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3208 89
= 2527 117
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3231 3236
imp 2526 3237
imp 3238 89
imp 3230 3239
imp 3240 89
imp 3241 89
imp 3209 3242
imp 3243 89
imp 3244 89
imp 3207 3245
imp 3246 89
imp 3208 236
= 64 791
imp 3249 89
imp 2517 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3231 2532
imp 2526 3256
imp 3257 89
imp 3255 3258
imp 3259 89
imp 3260 89
imp 3248 3261
imp 3262 89
imp 3263 89
imp 2486 3264
imp 3265 89
= 132 5
imp 3266 3267
imp 3247 3268
all 3269
all 3270
+ 1262 1
= 3272 51
imp 3273 89
all 3274
imp 3275 89
imp 3276 1363
= 791 0
imp 3278 1363
v n15
* 5 3280
s 3281
+ 3282 1
= 3283 306
imp 3284 89
all 3285
imp 3286 89
+ 311 3281
= 132 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3287 3293
imp 3294 89
imp 299 3295
imp 1305 3296
all 3297
all 3298
imp 3299 1325
imp 3300 89
imp 3301 89
imp 280 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
= 1071 824
imp 3311 89
imp 3310 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
= 265 1262
imp 3318 89
all 3319
imp 3320 89
imp 3278 89
* 1262 1
= 3323 117
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3322 3328
imp 3321 3329
imp 3330 89
imp 3317 3331
imp 3332 89
imp 3333 89
imp 3279 3334
imp 3335 89
imp 3336 89
imp 3277 3337
imp 3338 89
imp 3276 236
imp 3278 236
imp 1024 3296
all 3342
all 3343
imp 3344 1059
imp 3345 89
imp 3346 89
imp 280 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
= 64 824
imp 3356 89
imp 3355 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
= 3323 5
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3322 3367
imp 3321 3368
imp 3369 89
imp 3362 3370
imp 3371 89
imp 3372 89
imp 3341 3373
imp 3374 89
imp 3375 89
imp 3340 3376
imp 3377 89
imp 3378 1622
imp 3339 3379
all 3380
all 3381
all 3382
+ 1523 1
= 3384 51
imp 3385 89
all 3386
imp 3387 89
imp 3388 1363
v n16
* 5 3390
s 3391
+ 3392 1
= 3393 306
imp 3394 89
all 3395
imp 3396 89
+ 311 3391
= 132 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3397 3403
imp 3404 89
imp 299 3405
imp 1305 3406
all 3407
all 3408
imp 3409 1325
imp 3410 89
imp 3411 89
imp 280 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 1555
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
= 265 1523
imp 3426 89
all 3427
imp 3428 89
* 1523 1
= 3430 117
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 1565 3435
imp 3429 3436
imp 3437 89
imp 3425 3438
imp 3439 89
imp 3440 89
imp 1522 3441
imp 3442 89
imp 3443 89
imp 3389 3444
imp 3445 89
imp 3388 236
imp 1024 3406
all 3448
all 3449
imp 3450 1059
imp 3451 89
imp 3452 89
imp 280 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 1600
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
= 3430 5
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 1565 3471
imp 3429 3472
imp 3473 89
imp 3466 3474
imp 3475 89
imp 3476 89
imp 1584 3477
imp 3478 89
imp 3479 89
imp 3447 3480
imp 3481 89
imp 3482 1622
imp 3446 3483
all 3484
all 3485
all 3486
all 3487
spec 1629 300 2036
spec 3488 132 3489
spec 3383 5 3490
spec 3271 1 3491
spec 3206 117 3492
spec 3143 17 3493
mp 1621 3494 2036
mp 1582 3495 2036
mp 3048 2036 3496
intro 3497
gen 3498
mp 1883 2036 3499
intro 3500
dne 3501
intro 3502
gen 3503
intro 3504
gen 3505
gen 3506
gen 3507
gen 3508
mp 1892 3047 3509
intro 3510
= 1296 132
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
= 337 0
imp 3517 89
all 3518
imp 3519 89
spec 186 0 2036
= 2 0
imp 3522 89
all 3523
imp 3524 89
imp 102 350
imp 3520 3526
spec 2672 0 2673
spec 3527 0 3528
spec 2672 1 2673
spec 2671 5 3530
mp 350 3531 2036
mp 209 3532 2036
subst 350 5 0 2036 3533
mp 3520 3529 3534
spec 97 0 2036
mp 3525 3535 3536
mp 3520 3521 3537
intro 3538
dne 3539
intro 3540
= 59 620
imp 3542 89
all 3543
imp 3544 89
= 1 613
imp 1696 3546
imp 3545 3547
all 3548
imp 3549 89
imp 1564 3550
imp 3551 89
= 1566 132
imp 3553 89
all 3554
imp 3555 89
imp 3556 350
imp 2401 3557
imp 1400 3558
imp 3552 3559
= 59 791
imp 3561 89
all 3562
imp 3563 89
= 1 620
imp 1696 3565
imp 3564 3566
all 3567
imp 3568 89
imp 2291 3569
imp 3570 89
imp 2444 1430
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 1247 2462
imp 2455 3577
imp 3578 89
imp 3576 3579
imp 3580 89
imp 3581 89
imp 1429 3582
imp 3583 89
imp 3584 89
imp 2411 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3075 350
imp 3590 3591
imp 238 3592
imp 3571 3593
all 3594
spec 1794 132 2036
spec 3595 17 3596
spec 3560 1 3597
mp 1806 3598 2036
mp 1247 3599 2036
mp 1860 3600 2036
mp 1864 3601 2036
mp 350 3541 3602
intro 3603
imp 2282 2446
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 3132
imp 3610 89
imp 3611 89
imp 2413 3612
imp 3613 89
imp 3614 89
imp 2251 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 196
imp 3590 196
all 3622
imp 1610 3623
spec 1638 132 2036
spec 3624 117 3625
mp 3516 3626 2036
spec 3621 5 3627
mp 1841 3628 2036
mp 236 3604 3629
intro 3630
= 51 132
spec 2710 132 2711
mp 1261 2036 2036
intro 3634
intro 3635
mp 1805 2036 3636
intro 3637
dne 3638
mp 1261 3633 3639
spec 1808 132 2036
mp 3515 3641 2036
mp 1864 3642 2036
refl 132
law 3644
subst 1800 132 51 3643 3645
mp 3632 3640 3646
intro 3647
mp 3516 3631 3648
intro 3649
intro 3650
mp 1866 2036 3651
imp 2401 196
spec 3624 17 3625
mp 1865 3654 2036
spec 3653 1 3655
mp 1860 3656 2036
subst 2684 1 0 3657 2686
spec 102 5 2036
subst 385 0 1 3658 3659
intro 3660
mp 1867 3652 3661
intro 3662
intro 3663
intro 3664
intro 3665
intro 3666
intro 3667
intro 3668
gen 3669
gen 3670
gen 3671
gen 3672
gen 3673
mp 1881 3511 3674
intro 3675
imp 1741 350
imp 2137 1776
imp 3678 89
imp 3679 89
imp 280 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 517
all 3689
all 3677
imp 3690 3691
imp 3691 3690
imp 3693 89
imp 3692 3694
imp 1696 2402
imp 469 3696
all 3697
imp 3698 89
imp 1439 3699
imp 3700 89
imp 1142 598
all 3702
imp 1884 113
all 3704
imp 3703 3705
imp 3705 3703
imp 3707 89
imp 3706 3708
imp 3709 89
imp 1247 3710
imp 3701 3711
imp 2593 517
all 3713
imp 2282 1722
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 1400 2297
imp 2291 3720
imp 3721 89
imp 3719 3722
imp 3723 89
imp 3724 89
imp 1720 3725
imp 3726 89
imp 3727 89
imp 2251 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 113
all 3734
imp 3714 3735
imp 3735 3714
imp 3737 89
imp 3736 3738
imp 3739 89
imp 238 3740
imp 1806 3741
all 3742
spec 1752 17 2036
spec 3743 5 3744
spec 3712 51 3745
mp 1703 3746 2036
mp 238 3747 2036
mp 3692 2036 2036
intro 3749
intro 3750
mp 3695 3748 3751
intro 3752
dne 3753
+ 890 1
= 3755 1762
imp 3756 89
all 3757
imp 3758 89
+ 1767 613
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3759 3765
imp 3766 89
imp 3767 89
imp 2137 3768
imp 3769 89
imp 3770 89
imp 280 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 1757 1128
all 3780
all 3781
imp 3782 2074
imp 3783 89
imp 3784 89
imp 280 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3782 1776
imp 3794 89
imp 3795 89
imp 280 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 109
imp 3793 3805
imp 1757 1278
all 3807
all 3808
imp 3809 2074
imp 3810 89
imp 3811 89
imp 280 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3809 1776
imp 3821 89
imp 3822 89
imp 280 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 109
imp 3820 3832
all 3833
imp 1587 1095
imp 3835 89
imp 3836 89
imp 280 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 1598 109
imp 3845 3846
all 3847
all 3848
spec 1111 117 2036
spec 3849 51 3850
spec 3834 1 3851
spec 3806 117 3852
mp 3688 3853 2036
spec 1787 117 2036
mp 3779 3854 3855
subst 2684 1 117 3856 2686
subst 598 117 1 3857 2036
intro 3858
gen 3859
mp 3690 3754 3860
spec 3677 1 3861
mp 1634 3862 2036
intro 3863
intro 3864
intro 3865
intro 3866
gen 3867
gen 3868
gen 3869
mp 1795 3676 3870
intro 3871
imp 2061 1776
imp 3873 89
imp 3874 89
imp 280 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
spec 56 1 2036
* 117 132
s 3885
+ 3886 1
= 3887 1762
imp 3888 89
all 3889
imp 3890 89
+ 1767 3885
= 17 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3891 3897
imp 3898 89
imp 3899 89
imp 2061 3900
imp 3901 89
imp 3902 89
imp 280 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 993 3911
spec 931 1 2036
spec 930 0 3913
spec 3912 51 3914
spec 335 1 2036
mp 335 3915 3916
subst 3883 55 1 3884 3917
gen 3918
mp 1788 3872 3919
intro 3920
imp 1237 258
all 3922
imp 2181 126
all 3924
imp 3923 3925
imp 3925 3923
imp 3927 89
imp 3926 3928
imp 3929 89
imp 197 3930
imp 1439 3931
imp 1292 258
all 3933
imp 2308 89
all 3935
imp 3936 89
imp 3937 126
all 3938
imp 3934 3939
imp 3939 3934
imp 3941 89
imp 3940 3942
imp 3943 89
imp 197 3944
imp 1261 3945
all 3946
spec 1694 17 2036
spec 3947 1 3948
spec 3932 5 3949
mp 1492 2036 2036
intro 3951
intro 3952
mp 1702 2036 3953
intro 3954
dne 3955
mp 1492 3950 3956
mp 238 3957 2036
intro 3958
intro 3959
gen 3960
gen 3961
gen 3962
mp 1753 3921 3963
intro 3964
imp 1825 1721
all 3966
imp 3093 1539
all 3968
all 3969
imp 3970 3113
imp 3971 89
imp 3972 89
imp 280 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 469
all 3982
= 1357 117
imp 3984 89
all 3985
imp 3986 89
imp 3983 3987
imp 3987 3983
imp 3989 89
imp 3988 3990
imp 3991 89
imp 1610 3992
imp 3967 3993
imp 1400 3994
imp 1564 3995
imp 2282 1599
all 3997
= 174 1523
imp 3999 89
all 4000
imp 4001 89
imp 4002 2268
all 4003
all 4004
s 824
* 4006 5
s 4007
= 766 4008
imp 4009 89
all 4010
imp 4011 89
* 1 4008
+ 4013 117
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4012 4019
imp 4020 89
imp 4021 89
imp 4005 4022
imp 4023 89
imp 4024 89
imp 280 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 1799
all 4034
= 1515 17
imp 4036 89
all 4037
imp 4038 89
imp 4035 4039
imp 4039 4035
imp 4041 89
imp 4040 4042
imp 4043 89
imp 2297 4044
imp 3998 4045
imp 1565 4046
imp 2291 4047
all 4048
imp 2444 1293
all 4050
= 174 2252
imp 4052 89
all 4053
imp 4054 89
imp 4055 2430
all 4056
all 4057
s 1262
* 4059 5
s 4060
= 766 4061
imp 4062 89
all 4063
imp 4064 89
* 1 4061
+ 4066 117
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4065 4072
imp 4073 89
imp 4074 89
imp 4058 4075
imp 4076 89
imp 4077 89
imp 280 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 598
all 4087
= 2246 17
imp 4089 89
all 4090
imp 4091 89
imp 4088 4092
imp 4092 4088
imp 4094 89
imp 4093 4095
imp 4096 89
imp 2462 4097
imp 4051 4098
imp 1247 4099
imp 2455 4100
all 4101
all 4102
imp 2517 1293
all 4104
imp 1305 2503
all 4106
all 4107
imp 4108 1325
imp 4109 89
imp 4110 89
imp 280 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 598
all 4120
imp 4121 1342
imp 1342 4121
imp 4123 89
imp 4122 4124
imp 4125 89
imp 2532 4126
imp 4105 4127
imp 1247 4128
imp 2526 4129
all 4130
all 4131
all 4132
spec 1355 132 2036
spec 4133 117 4134
spec 4103 17 4135
spec 4049 5 4136
spec 3996 1 4137
mp 1261 4138 2036
mp 1247 4139 2036
imp 1825 1722
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 1849
imp 4146 89
imp 4147 89
imp 1364 4148
imp 4149 89
imp 4150 89
imp 1810 4151
imp 4152 89
imp 4153 3967
imp 2398 3998
all 4155
imp 3587 4051
all 4157
all 4158
spec 1461 132 2036
spec 4159 17 4160
spec 4156 5 4161
spec 4154 1 4162
mp 1680 4163 2036
mp 1295 4140 4164
imp 4153 1848
imp 2398 2389
all 4167
imp 3587 3578
all 4169
all 4170
spec 1466 132 2036
spec 4171 17 4172
spec 4168 5 4173
spec 4166 1 4174
mp 1680 4175 2036
mp 1261 4176 2036
mp 1247 4177 2036
mp 1301 4165 4178
mp 1343 2036 2036
intro 4180
intro 4181
mp 1346 4179 4182
intro 4183
dne 4184
mp 1338 4185 2036
mp 1342 2036 4186
intro 4187
gen 4188
mp 1682 2036 4189
intro 4190
dne 4191
intro 4192
gen 4193
intro 4194
mp 1686 2036 4195
imp 1683 89
all 4197
imp 2181 89
all 4199
imp 4200 89
spec 1660 17 2036
spec 4201 1 4202
imp 2344 517
all 4204
mp 1344 2036 2036
intro 4206
intro 4207
mp 1346 4179 4208
intro 4209
dne 4210
imp 4153 89
all 4212
imp 4213 89
imp 2401 2847
spec 4215 5 2036
spec 4212 1 2036
mp 1680 4217 2036
intro 4218
mp 4214 4216 4219
mp 1342 4211 4220
mp 1338 2036 4221
intro 4222
gen 4223
mp 1682 2036 4224
intro 4225
dne 4226
mp 4205 2036 4227
intro 4228
gen 4229
mp 4198 4203 4230
intro 4231
dne 4232
intro 4233
mp 1687 4196 4234
intro 4235
intro 4236
intro 4237
gen 4238
gen 4239
gen 4240
mp 1695 3965 4241
intro 4242
imp 4198 89
imp 480 4244
all 4245
all 4246
= 7 6
imp 4248 89
all 4249
imp 4250 89
= 7 173
imp 4252 89
all 4253
imp 4254 89
imp 4255 4244
imp 480 4201
all 4257
spec 4258 198 2036
spec 4256 1 4259
spec 97 198 2036
mp 4251 4260 4261
gen 4262
intro 4263
all 4256
imp 4246 4265
all 4266
= 7 0
imp 4268 89
all 4269
imp 4270 89
imp 4271 1659
all 4272
ind 4246
spec 186 1 2036
imp 102 191
imp 284 4276
= 766 17
imp 4278 89
all 4279
imp 4280 89
= 766 5
imp 4282 89
all 4283
imp 4284 89
imp 113 4285
imp 4281 4286
all 4287
spec 130 198 2036
spec 4288 0 4289
spec 4277 1 4290
mp 4271 4291 2036
mp 102 4292 2866
mp 185 4275 4293
intro 4294
dne 4295
intro 4296
gen 4297
mp 4273 4274 4298
imp 1478 89
imp 1427 1480
imp 236 1480
imp 284 1128
all 4303
all 4304
imp 4305 982
imp 4306 89
imp 4307 89
imp 280 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
= 64 17
imp 4317 89
imp 4316 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 238 1445
imp 1439 4324
imp 4325 89
imp 4323 4326
imp 4327 89
imp 4328 89
imp 4302 4329
imp 4330 89
imp 4331 89
imp 4301 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
spec 4197 0 2036
imp 1478 1480
imp 196 1480
imp 284 1040
all 4341
all 4342
imp 4343 982
imp 4344 89
imp 4345 89
imp 280 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
= 64 5
imp 4355 89
imp 4354 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 197 1494
imp 1492 4362
imp 4363 89
imp 4361 4364
imp 4365 89
imp 4366 89
imp 4340 4367
imp 4368 89
imp 4369 89
imp 4339 4370
imp 4371 89
spec 4335 1 2036
intro 2869
mp 4339 2036 4374
mp 4340 2036 4374
imp 2918 324
imp 4377 89
imp 4378 89
imp 280 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 56 89
imp 4387 4388
imp 4389 89
spec 4359 51 2036
spec 335 17 2036
mp 4387 2036 4392
mp 56 4393 3884
intro 4394
mp 4390 4391 4395
intro 4396
mp 4361 2036 4397
intro 2036
intro 4399
mp 4363 4398 4400
intro 4401
mp 4366 4376 4402
intro 4403
mp 4369 4375 4404
intro 4405
mp 4372 4373 4406
intro 4407
mp 4337 4338 4408
intro 4409
mp 4244 2036 4410
intro 4411
imp 1860 89
all 4413
imp 4414 89
imp 3937 89
all 4416
imp 4417 89
imp 524 4418
spec 4419 1 2036
+ 267 1
= 4421 17
imp 4422 89
all 4423
imp 4424 89
= 7 267
imp 4426 89
all 4427
imp 4428 89
* 51 17
s 4430
= 174 4431
imp 4432 89
all 4433
imp 4434 89
+ 4431 1
= 4436 5
imp 4437 89
all 4438
imp 4439 89
imp 4440 191
imp 4435 4441
s 55
spec 4288 4443 4289
spec 4442 5 4444
= 198 4443
= 6 1
imp 4447 191
spec 115 198 2036
spec 4448 4443 4449
= 1 267
= 267 1
+ 1 51
spec 15 1 2036
spec 14 51 4454
+ 5 51
= 1 4456
= 4456 1
+ 1 0
s 4459
+ 5 0
s 4461
= 4462 198
add0 1
law 4464
refl 4460
law 4466
subst 4463 4459 1 4465 4467
addS 1 0
law 4469
subst 4458 4460 198 4468 4470
refl 4453
law 4472
subst 4457 4453 198 4471 4473
= 267 198
refl 4443
law 4476
subst 4475 55 1 3884 4477
subst 4452 198 4453 4474 4478
subst 4452 4453 337 4455 4479
subst 4451 4443 337 4480 4477
subst 4447 4453 337 4455 4474
subst 4447 337 4443 4481 4482
mp 4446 4450 4483
mp 4429 4445 4484
+ 2854 1
= 4486 17
imp 4487 89
all 4488
imp 4489 89
= 4421 2854
imp 4491 89
all 4492
imp 4493 89
* 300 17
= 4436 4495
imp 4496 89
all 4497
imp 4498 89
+ 4495 1
= 4500 5
imp 4501 89
all 4502
imp 4503 89
imp 4504 4440
imp 4499 4505
* 51 117
s 4507
+ 4508 1
= 4509 17
imp 4510 89
all 4511
imp 4512 89
= 4509 5
imp 4514 89
all 4515
imp 4516 89
imp 113 4517
imp 4513 4518
all 4519
spec 130 4443 2036
spec 4520 359 4521
spec 4506 5 4522
* 300 5
= 4436 4524
imp 4525 89
all 4526
imp 4527 89
imp 113 4528
imp 346 4529
imp 1261 4530
* 613 5
= 4436 4532
imp 4533 89
all 4534
imp 4535 89
imp 113 4536
imp 346 4537
imp 1564 4538
all 4539
= 4436 153
imp 4541 89
all 4542
imp 4543 89
imp 113 4544
imp 346 4545
imp 1492 4546
all 4547
all 4548
spec 1655 51 2036
spec 4549 117 4550
spec 4540 1 4551
spec 4531 1 4552
imp 1427 89
imp 2847 89
= 7 300
imp 4556 89
all 4557
imp 4558 89
imp 4555 4559
spec 660 117 2036
spec 4560 51 4561
mp 4554 4562 2036
mp 1439 4553 4563
= 1440 0
mul0 117
law 4566
subst 4565 0 1 2687 4567
= 1 2854
refl 359
law 4570
subst 4569 359 5 2036 4571
subst 2747 359 0 4568 4572
mp 236 2036 4573
intro 4574
mp 196 4575 2870
intro 4576
mp 2656 2867 4577
mp 350 4564 4578
spec 97 1 2036
mp 97 4579 4580
mp 4494 4523 4581
= 2854 1
imp 4583 4504
spec 115 359 2036
spec 4584 5 4585
mp 942 4586 2036
mp 4490 4582 4587
mp 4425 4485 4588
mp 480 4420 4589
imp 2401 89
all 4591
imp 4592 89
imp 2476 89
all 4594
imp 4595 89
imp 2517 3187
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 3168 2532
imp 2526 4602
imp 4603 89
imp 4601 4604
imp 4605 89
imp 4606 89
imp 3185 4607
imp 4608 89
imp 4609 89
imp 2486 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
= 400 0
imp 2410 4619
imp 2412 4619
= 174 4006
imp 4622 89
all 4623
imp 4624 89
imp 4625 2430
all 4626
all 4627
s 1309
* 4629 5
s 4630
= 766 4631
imp 4632 89
all 4633
imp 4634 89
* 1 4631
+ 4636 117
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4635 4642
imp 4643 89
imp 4644 89
imp 4628 4645
imp 4646 89
imp 4647 89
imp 280 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 2446
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 2465
imp 4662 89
imp 4663 89
imp 4621 4664
imp 4665 89
imp 4666 89
imp 4620 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
spec 4616 173 2036
= 173 0
imp 2250 4674
imp 1521 4674
= 174 3097
imp 4677 89
all 4678
imp 4679 89
imp 4680 2268
all 4681
all 4682
s 890
* 4684 5
s 4685
= 766 4686
imp 4687 89
all 4688
imp 4689 89
* 1 4686
+ 4691 117
= 17 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4690 4697
imp 4698 89
imp 4699 89
imp 4683 4700
imp 4701 89
imp 4702 89
imp 280 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
= 1392 300
imp 4712 89
imp 4711 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 1565 3076
imp 2291 4719
imp 4720 89
imp 4718 4721
imp 4722 89
imp 4723 89
imp 4676 4724
imp 4725 89
imp 4726 89
imp 4675 4727
imp 4728 89
spec 4670 5 2036
mp 2250 2036 2036
intro 4731
dne 4732
intro 4733
mp 4675 2036 4734
mp 1521 2036 2036
intro 4736
dne 4737
intro 4738
mp 4676 2036 4739
imp 2943 1539
all 4741
all 4742
* 117 824
s 4744
+ 4745 1
= 4746 2949
imp 4747 89
all 4748
imp 4749 89
+ 2954 4744
= 17 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4750 4756
imp 4757 89
imp 4758 89
imp 4743 4759
imp 4760 89
imp 4761 89
imp 280 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
* 1 613
* 4771 5
= 4772 132
imp 4773 89
imp 4770 4774
imp 4775 89
spec 4716 4771 2036
* 117 1262
s 4778
+ 4779 1
= 4780 4686
imp 4781 89
all 4782
imp 4783 89
+ 4691 4778
= 17 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
imp 4792 89
imp 4683 4793
imp 4794 89
imp 4795 89
imp 280 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 3064 4804
imp 784 2430
all 4806
all 4807
imp 4808 878
imp 4809 89
imp 4810 89
imp 280 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 894 2430
all 4820
all 4821
* 117 1523
s 4823
+ 4824 1
= 4825 903
imp 4826 89
all 4827
imp 4828 89
+ 908 4823
= 17 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4829 4835
imp 4836 89
imp 4837 89
imp 4822 4838
imp 4839 89
imp 4840 89
imp 280 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4819 4849
all 4850
spec 931 613 2036
spec 4851 17 4852
spec 4805 1 4853
mp 1598 4854 2036
mp 4770 2036 4855
* 859 17
= 4857 1
* 613 64
* 5 17
* 620 4860
= 4861 1
* 613 117
= 4861 2292
refl 4859
law 4865
subst 4864 64 117 2036 4866
subst 4862 4863 132 2036 4867
* 1 951
= 1 4861
* 1 4532
* 620 17
* 5 4872
= 4873 59
* 1 620
= 2292 4875
spec 66 613 2036
spec 4876 5 4877
refl 4871
law 4879
subst 4874 4532 951 4878 4880
* 859 1
* 5 2292
= 4882 4883
spec 86 1 2036
spec 85 613 4885
spec 4884 5 4886
* 1566 5
* 620 5
* 4889 17
= 4890 1392
spec 4876 1 4877
refl 4888
law 4893
subst 4891 1566 4771 4892 4894
= 1 4890
* 4889 1
* 620 59
= 4897 4898
* 791 5
* 4900 1
* 791 59
= 4901 4902
all 4903
spec 86 613 2036
spec 4904 1 4905
spec 4899 5 4906
subst 4896 4888 4859 4907 4894
subst 4862 4888 4772 4895 4908
subst 4862 4772 4871 4887 4909
subst 4862 4871 4869 4881 4910
subst 4870 4859 4869 4911 4866
subst 4858 4871 4869 4881 4887
subst 4858 4869 4859 4912 4913
subst 4858 4859 132 4868 4914
mp 4773 4856 4915
intro 4916
mp 4776 4777 4917
intro 4918
mp 4718 2036 4919
mp 2291 2036 2036
= 300 1
= 2292 0
refl 117
law 4924
subst 2402 117 0 2036 4925
mul0 613
law 4927
subst 4923 0 117 4926 4928
* 620 132
= 1 4930
refl 4863
law 4932
subst 4931 4863 132 2036 4933
subst 4922 4863 0 4929 4934
mp 1521 2036 4935
intro 4936
mp 1400 4921 4937
intro 4938
intro 4939
mp 4720 4920 4940
intro 4941
mp 4723 4740 4942
intro 4943
mp 4726 4735 4944
intro 4945
mp 4729 4730 4946
intro 4947
mp 4672 4673 4948
intro 4949
intro 4950
mp 1293 2036 2036
intro 4952
intro 4953
mp 2163 2036 4954
intro 4955
dne 4956
mp 1293 4951 4957
intro 4958
mp 1598 2036 2036
intro 4960
intro 4961
mp 2163 2036 4962
intro 4963
dne 4964
mp 1598 4959 4965
intro 4966
mp 2164 4967 2036
mp 4618 2036 4968
intro 4969
gen 4970
mp 2166 2036 4971
intro 4972
dne 4973
intro 4974
mp 2169 2036 2036
intro 4976
intro 4977
mp 2171 2036 4978
intro 4979
dne 4980
mp 2169 4975 4981
intro 4982
mp 2167 2036 2036
intro 4984
intro 4985
mp 2171 2036 4986
intro 4987
dne 4988
mp 2167 4983 4989
intro 4990
mp 2172 2036 2036
intro 4992
intro 4993
mp 2174 2036 4994
intro 4995
dne 4996
mp 2172 4991 4997
intro 4998
mp 1429 2036 2036
intro 5000
intro 5001
mp 2174 2036 5002
intro 5003
dne 5004
mp 1429 4999 5005
intro 5006
mp 2175 2036 2036
intro 5008
intro 5009
mp 2177 2036 5010
intro 5011
dne 5012
mp 2175 5007 5013
intro 5014
mp 1583 2036 2036
intro 5016
intro 5017
mp 2177 2036 5018
intro 5019
dne 5020
mp 1583 5015 5021
intro 5022
mp 2178 5023 2036
mp 4596 2036 5024
intro 5025
gen 5026
mp 2180 2036 5027
intro 5028
dne 5029
mp 4593 2036 5030
intro 5031
gen 5032
mp 4200 4590 5033
intro 5034
dne 5035
mp 4415 2036 5036
intro 5037
gen 5038
mp 944 2036 5039
intro 5040
dne 5041
mp 4244 2036 5042
intro 5043
mp 1494 4412 5044
intro 5045
dne 5046
mp 4244 2036 5047
intro 5048
mp 196 2036 2036
intro 5050
dne 5051
intro 5052
intro 5053
mp 4363 4398 5054
intro 5055
mp 4366 4376 5056
intro 5057
mp 4369 4375 5058
intro 5059
mp 4372 4373 5060
intro 5061
mp 4337 4338 5062
intro 5063
mp 4244 2036 5064
intro 5065
mp 197 5049 5066
intro 5067
dne 5068
mp 4244 2036 5069
intro 5070
intro 2653
mp 4363 4398 5072
intro 5073
mp 4366 4376 5074
intro 5075
mp 4369 4375 5076
intro 5077
mp 4372 4373 5078
intro 5079
mp 4337 4338 5080
intro 5081
mp 4244 2036 5082
intro 5083
mp 4300 5071 5084
intro 5085
dne 5086
intro 5087
= 7 132
imp 5089 89
all 5090
imp 5091 89
imp 5092 4418
spec 5093 1 2036
imp 126 191
imp 841 5095
spec 4288 5 4289
spec 5096 17 5097
mp 480 5098 2036
= 766 6
imp 5100 89
all 5101
imp 5102 89
imp 5103 126
spec 373 5 2036
spec 5104 17 5105
mp 687 5106 2036
mp 476 5099 5107
mp 524 5094 5108
intro 5109
gen 5110
mp 4258 5088 5111
intro 5112
gen 5113
intro 5114
gen 5115
mp 4267 4299 5116
mp 4247 4264 5117
gen 5118
mp 1661 4243 5119
intro 5120
* 662 17
+ 5122 1
= 5123 153
imp 5124 89
all 5125
imp 5126 89
= 1645 5122
imp 5128 89
all 5129
imp 5130 89
* 664 117
= 1153 5132
imp 5133 89
all 5134
imp 5135 89
+ 5132 1
= 5137 5
imp 5138 89
all 5139
imp 5140 89
= 1153 5
imp 5142 89
all 5143
imp 5144 89
imp 5141 5145
imp 5136 5146
* 613 132
s 5148
+ 5149 1
= 5150 17
imp 5151 89
all 5152
imp 5153 89
= 5150 5
imp 5155 89
all 5156
imp 5157 89
imp 113 5158
imp 5154 5159
all 5160
* 400 5
s 153
spec 130 5163 2036
spec 5161 5162 5164
spec 5147 70 5165
+ 151 51
+ 5167 1
= 5168 5122
imp 5169 89
all 5170
imp 5171 89
= 1645 5167
imp 5173 89
all 5174
imp 5175 89
+ 1151 51
= 1153 5177
imp 5178 89
all 5179
imp 5180 89
+ 5177 1
= 5182 5
imp 5183 89
all 5184
imp 5185 89
imp 5186 5145
imp 5181 5187
+ 153 51
spec 5161 5189 5164
spec 5188 5162 5190
= 5163 5189
= 1644 1
imp 5193 5145
spec 115 5163 2036
spec 5194 5189 5195
* 5 117
+ 51 5197
= 1 5167
= 5167 1
+ 5197 51
* 17 132
+ 5202 1
+ 1 5202
= 5203 5204
spec 15 5197 2036
spec 5205 51 5206
= 5167 4453
= 1440 2975
spec 66 117 2036
spec 5209 5 5210
refl 5189
law 5212
subst 5208 153 5197 5211 5213
subst 5200 5201 5198 5207 5214
subst 5199 5189 5198 5215 5213
s 5197
+ 5202 51
= 1 5218
= 5218 1
+ 5197 0
s 5221
+ 5202 0
s 5223
= 5224 198
add0 5197
law 5226
refl 5222
law 5228
subst 5225 5221 5197 5227 5229
addS 5197 0
law 5231
subst 5220 5222 5217 5230 5232
refl 5201
law 5234
subst 5219 5201 5217 5233 5235
= 1644 198
refl 5163
law 5238
subst 5237 153 5197 5211 5239
subst 5193 5217 5201 5236 5240
subst 5193 5201 5198 5207 5241
subst 5193 5198 5189 5216 5242
mp 5192 5196 5243
mp 5176 5191 5244
+ 151 17
+ 5246 1
= 5247 5122
imp 5248 89
all 5249
imp 5250 89
= 5168 5246
imp 5252 89
all 5253
imp 5254 89
+ 1151 117
= 5182 5256
imp 5257 89
all 5258
imp 5259 89
+ 5256 1
= 5261 5
imp 5262 89
all 5263
imp 5264 89
imp 5265 5186
imp 5260 5266
+ 5148 51
+ 5268 1
= 5269 17
imp 5270 89
all 5271
imp 5272 89
= 5269 5
imp 5274 89
all 5275
imp 5276 89
imp 113 5277
imp 5273 5278
all 5279
+ 153 5
spec 130 5189 2036
spec 5280 5281 5282
spec 5267 5162 5283
= 152 151
imp 5285 89
all 5286
imp 5287 89
+ 1151 1
= 5289 1151
imp 5290 89
all 5291
imp 5292 89
+ 1151 5
= 5182 5294
imp 5295 89
all 5296
imp 5297 89
imp 350 5298
imp 5293 5299
+ 5148 1
= 5301 5148
imp 5302 89
all 5303
imp 5304 89
+ 5148 17
+ 5306 1
+ 5148 5
= 5307 5308
imp 5309 89
all 5310
imp 5311 89
imp 113 5312
imp 5305 5313
all 5314
* 620 300
+ 5316 1
= 5317 117
imp 5318 89
all 5319
imp 5320 89
+ 5316 17
+ 5322 1
= 5323 140
imp 5324 89
all 5325
imp 5326 89
imp 113 5327
imp 5321 5328
all 5329
all 5330
spec 149 153 2036
spec 5331 153 5332
spec 5315 51 5333
spec 5300 5 5334
spec 97 153 2036
mp 5288 5335 5336
mp 346 5337 2036
mp 5255 5284 5338
= 5281 5162
= 5246 1
imp 5341 5265
spec 115 5281 2036
spec 5342 5162 5343
+ 5 5197
= 1 5122
= 5122 1
+ 51 117
* 5348 5
+ 51 132
* 5350 17
= 5351 1
+ 266 153
+ 4430 151
= 5354 1
+ 5 153
+ 17 151
= 5357 25
refl 5356
law 5359
subst 5358 153 5197 5211 5360
+ 1 151
= 5354 5362
spec 56 5 2036
refl 5353
law 5365
subst 5363 266 5 5364 5366
subst 5355 5356 5345 5361 5367
* 5350 1
+ 55 1440
= 5369 5370
+ 51 5
* 5372 1
+ 55 59
= 5373 5374
all 5375
spec 80 51 2036
spec 5376 117 5377
spec 5371 5 5378
subst 5352 5353 5345 5368 5379
= 5122 1392
= 662 1
+ 117 51
+ 1 132
= 133 5384
spec 15 117 2036
spec 5385 51 5386
+ 132 51
= 1 5388
= 5388 1
+ 117 0
s 5391
+ 132 0
s 5393
= 5394 198
add0 117
law 5396
refl 5392
law 5398
subst 5395 5391 117 5397 5399
addS 117 0
law 5401
subst 5390 5392 400 5400 5402
refl 5383
law 5404
subst 5389 5383 400 5403 5405
subst 5382 5383 5348 5387 5406
refl 5162
law 5408
subst 5381 400 5348 5407 5409
subst 5347 5349 5345 5380 5410
subst 5346 5162 5345 5411 5409
+ 5197 5
spec 5205 5 5206
= 5246 42
refl 5281
law 5416
subst 5415 153 5197 5211 5417
subst 5341 5413 5345 5414 5418
subst 5341 5345 5162 5412 5419
mp 5340 5344 5420
mp 5251 5339 5421
mp 5172 5245 5422
mp 5131 5166 5423
= 2089 132
imp 5425 89
all 5426
imp 5427 89
= 5137 2854
imp 5429 89
all 5430
imp 5431 89
imp 126 5432
imp 5428 5433
= 3755 300
imp 5435 89
all 5436
imp 5437 89
* 890 17
+ 5439 1
= 5440 4524
imp 5441 89
all 5442
imp 5443 89
imp 113 5444
imp 5438 5445
all 5446
+ 1309 1
= 5448 117
imp 5449 89
all 5450
imp 5451 89
* 1309 17
+ 5453 1
= 5454 153
imp 5455 89
all 5456
imp 5457 89
imp 113 5458
imp 5452 5459
all 5460
all 5461
spec 162 400 2036
spec 5462 17 5463
spec 5447 5 5464
spec 5434 1 5465
mp 1643 5466 2036
mp 113 5467 2036
mp 5127 5424 5468
intro 5469
intro 5470
intro 5471
gen 5472
gen 5473
gen 5474
gen 5475
mp 1656 5121 5476
intro 5477
imp 1246 1480
= 1071 117
imp 5480 89
imp 4316 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
= 1440 117
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 1247 5491
imp 1439 5492
imp 5493 89
imp 5486 5494
imp 5495 89
imp 5496 89
imp 5479 5497
imp 5498 89
imp 5499 89
imp 4301 5500
imp 5501 89
imp 1361 1480
imp 1363 1480
imp 284 1278
all 5505
all 5506
imp 5507 982
imp 5508 89
imp 5509 89
imp 280 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 1722
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 1730
imp 5524 89
imp 5525 89
imp 5504 5526
imp 5527 89
imp 5528 89
imp 5503 5529
imp 5530 89
imp 5531 1246
imp 1416 5532
= 1071 613
imp 5534 89
imp 3124 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
= 2292 117
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 2456 5545
imp 2291 5546
imp 5547 89
imp 5540 5548
imp 5549 89
imp 5550 89
imp 3089 5551
imp 5552 89
imp 5553 89
imp 3088 5554
imp 5555 89
imp 3617 3267
imp 5556 5557
all 5558
all 5559
all 3206
all 5561
imp 2485 1363
imp 4119 1555
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 1565 3236
imp 2526 5569
imp 5570 89
imp 5568 5571
imp 5572 89
imp 5573 89
imp 1522 5574
imp 5575 89
imp 5576 89
imp 5563 5577
imp 5578 89
imp 2543 1622
imp 5579 5580
all 5581
all 5582
all 5583
all 5584
spec 1629 117 2036
spec 5585 17 5586
spec 5562 5 5587
spec 5560 1 5588
spec 1625 0 5589
spec 5533 17 5590
mp 1456 5591 2036
mp 4301 2036 4374
mp 5479 2036 4374
imp 4343 324
imp 5595 89
imp 5596 89
imp 280 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
= 4430 17
imp 5606 89
imp 5605 5607
imp 5608 89
spec 5484 51 2036
spec 335 117 2036
mp 5605 2036 5611
spec 56 17 2036
mp 5606 5612 5613
intro 5614
mp 5609 5610 5615
intro 5616
mp 5486 2036 5617
mp 5493 5618 4400
intro 5619
mp 5496 5594 5620
intro 5621
mp 5499 5593 5622
intro 5623
mp 5502 5592 5624
mp 236 2036 5625
intro 5626
gen 5627
mp 1633 2036 5628
intro 5629
dne 5630
intro 5631
gen 5632
intro 5633
gen 5634
gen 5635
mp 1639 5478 5636
intro 5637
imp 1519 89
= 25 132
imp 5640 89
all 5641
imp 5642 89
= 8 300
imp 5644 89
all 5645
imp 5646 89
= 132 1
imp 5647 5648
imp 2847 5649
spec 219 117 2036
spec 5650 5 5651
imp 1553 1799
all 5653
imp 5654 1342
imp 1342 5654
imp 5656 89
imp 5655 5657
imp 1598 1599
all 5659
imp 3064 2445
all 5661
imp 3124 3545
all 5663
imp 5664 3987
imp 3987 5664
imp 5666 89
imp 5665 5667
imp 5668 89
imp 2297 5669
imp 5662 5670
imp 2456 5671
imp 2291 5672
imp 2444 3186
all 5674
imp 4002 2430
all 5676
all 5677
imp 5678 4022
imp 5679 89
imp 5680 89
imp 280 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 3564
all 5690
imp 5691 4039
imp 4039 5691
imp 5693 89
imp 5692 5694
imp 5695 89
imp 2462 5696
imp 5675 5697
imp 3168 5698
imp 2455 5699
all 5700
imp 4055 2503
all 5702
all 5703
imp 5704 4075
imp 5705 89
imp 5706 89
imp 280 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 598
all 5716
imp 5717 4092
imp 4092 5717
imp 5719 89
imp 5718 5720
imp 5721 89
imp 2532 5722
imp 4105 5723
imp 1247 5724
imp 2526 5725
all 5726
all 5727
imp 3355 1293
all 5729
imp 3310 598
all 5731
imp 5732 1342
imp 1342 5732
imp 5734 89
imp 5733 5735
imp 5736 89
imp 3367 5737
imp 5730 5738
imp 1247 5739
imp 3321 5740
all 5741
all 5742
all 5743
spec 1355 300 2036
spec 5744 117 5745
spec 5728 132 5746
spec 5701 5 5747
spec 5673 1 5748
= 2246 5
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
= 7 620
imp 5755 89
all 5756
imp 5757 89
imp 5754 5758
spec 660 300 2036
spec 5759 51 5760
mp 5639 5761 2036
mp 1564 5749 5762
mp 1565 5763 2036
imp 3064 2446
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 3132
imp 5770 89
imp 5771 89
imp 3050 5772
imp 5773 89
imp 5774 89
imp 3049 5775
imp 5776 89
imp 5777 5662
imp 3203 5675
all 5779
imp 2517 1430
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 1247 2532
imp 2526 5786
imp 5787 89
imp 5785 5788
imp 5789 89
imp 5790 89
imp 1429 5791
imp 5792 89
imp 5793 89
imp 2486 5794
imp 5795 89
imp 5796 4105
all 5797
all 5798
spec 1461 300 2036
spec 5799 132 5800
spec 5780 5 5801
spec 5778 1 5802
mp 1621 5803 2036
mp 5660 5764 5804
imp 5777 3131
imp 3203 3194
all 5807
imp 5796 5787
all 5809
all 5810
spec 1466 300 2036
spec 5811 132 5812
spec 5808 5 5813
spec 5806 1 5814
mp 1621 5815 2036
mp 1564 5816 5762
mp 1565 5817 2036
mp 1610 5805 5818
mp 5655 2036 2036
intro 5820
intro 5821
mp 5658 5819 5822
intro 5823
dne 5824
imp 3140 5664
imp 2444 3564
all 5827
imp 3203 5828
all 5829
imp 2517 598
all 5831
imp 5796 5832
all 5833
all 5834
spec 1473 300 2036
spec 5835 132 5836
spec 5830 117 5837
spec 5826 17 5838
mp 1582 5839 2036
mp 5654 5825 5840
mp 1342 5652 5841
imp 1598 1799
all 5843
imp 5844 5643
imp 5643 5844
imp 5846 89
imp 5845 5847
imp 1553 1554
all 5849
imp 3124 2445
all 5851
imp 3064 3545
all 5853
= 118 300
imp 5855 89
all 5856
imp 5857 89
imp 5854 5858
imp 5858 5854
imp 5860 89
imp 5859 5861
imp 5862 89
imp 2297 5863
imp 5852 5864
imp 2456 5865
imp 2291 5866
imp 3160 3564
all 5868
imp 5869 1342
imp 1342 5869
imp 5871 89
imp 5870 5872
imp 5873 89
imp 2462 5874
imp 5675 5875
imp 3168 5876
imp 2455 5877
all 5878
imp 3223 598
all 5880
imp 5881 2843
imp 2843 5881
imp 5883 89
imp 5882 5884
imp 5885 89
imp 2532 5886
imp 4105 5887
imp 1247 5888
imp 2526 5889
all 5890
all 5891
spec 5744 5 5745
spec 5892 132 5893
spec 5879 117 5894
spec 5867 17 5895
mp 1564 5896 5762
mp 1565 5897 2036
imp 3140 5852
spec 5780 117 5801
spec 5899 17 5900
mp 1582 5901 2036
mp 5850 5898 5902
imp 3140 3131
spec 5808 117 5813
spec 5904 17 5905
mp 1582 5906 2036
mp 1564 5907 5762
mp 1565 5908 2036
mp 1571 5903 5909
mp 5845 2036 2036
intro 5911
intro 5912
mp 5848 5910 5913
intro 5914
dne 5915
imp 5777 5854
spec 5830 5 5837
spec 5917 1 5918
mp 1621 5919 2036
mp 5844 5916 5920
mp 5643 5842 5921
mp 1622 2036 5922
intro 5923
imp 1598 1483
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 1493 1610
imp 1564 5930
imp 5931 89
imp 5929 5932
imp 5933 89
imp 5934 89
imp 1481 5935
imp 5936 89
imp 5937 89
imp 1583 5938
imp 5939 89
imp 1480 1246
imp 3064 1483
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 1493 2297
imp 2291 5947
imp 5948 89
imp 5946 5949
imp 5950 89
imp 5951 89
imp 5941 5952
imp 5953 89
imp 5954 89
imp 3049 5955
imp 5956 89
imp 5957 1246
imp 2444 1483
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 1493 2462
imp 2455 5964
imp 5965 89
imp 5963 5966
imp 5967 89
imp 5968 89
imp 1481 5969
imp 5970 89
imp 5971 89
imp 2411 5972
imp 5973 89
imp 5974 236
all 5975
spec 1508 300 2036
spec 5976 5 5977
spec 5958 1 5978
imp 196 1246
= 1392 5
imp 5981 89
imp 3064 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 197 3076
imp 2291 5988
imp 5989 89
imp 5987 5990
imp 5991 89
imp 5992 89
imp 5980 5993
imp 5994 89
imp 5995 89
imp 3049 5996
imp 5997 89
subst 5998 132 0 2036 2036
mp 5940 5979 5999
subst 1885 5 0 6000 2767
imp 1480 1363
= 1071 0
imp 6003 89
imp 1553 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 1493 1571
imp 1564 6010
imp 6011 89
imp 6009 6012
imp 6013 89
imp 6014 89
imp 6002 6015
imp 6016 89
imp 6017 89
imp 1520 6018
imp 6019 89
imp 1480 1521
imp 3124 1483
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 5949
imp 6027 89
imp 6028 89
imp 6021 6029
imp 6030 89
imp 6031 89
imp 3088 6032
imp 6033 89
imp 6034 1521
spec 5976 117 5977
spec 6035 17 6036
imp 196 1521
= 2975 5
imp 6039 89
imp 3124 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
= 2292 132
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 197 6050
imp 2291 6051
imp 6052 89
imp 6045 6053
imp 6054 89
imp 6055 89
imp 6038 6056
imp 6057 89
imp 6058 89
imp 3088 6059
imp 6060 89
subst 6061 132 0 2036 2036
mp 6020 6037 6062
subst 5648 0 5 6001 6063
mp 1622 2036 6064
intro 6065
mp 1565 5924 6066
intro 6067
dne 6068
mp 1622 2036 6069
intro 6070
imp 5777 3049
imp 3203 2411
all 6073
imp 5796 2486
all 6075
all 6076
spec 1513 300 2036
spec 6077 132 6078
spec 6074 5 6079
spec 6072 1 6080
mp 1621 6081 2036
mp 1519 6082 2036
subst 1885 5 0 6083 2767
imp 3140 3088
spec 6074 117 6079
spec 6085 17 6086
mp 1582 6087 2036
mp 1519 6088 2036
subst 5648 0 5 6084 6089
mp 1622 2036 6090
intro 6091
mp 5639 6071 6092
intro 6093
dne 6094
intro 6095
intro 6096
gen 6097
gen 6098
gen 6099
gen 6100
gen 6101
gen 6102
mp 1630 5638 6103
intro 6104
mp 1427 2036 2036
intro 6106
mp 1447 2036 2036
intro 6108
intro 6109
mp 1449 2036 6110
intro 6111
dne 6112
mp 1447 6107 6113
intro 6114
mp 1435 2036 2036
intro 6116
intro 6117
mp 1449 2036 6118
intro 6119
dne 6120
mp 1435 6115 6121
intro 6122
mp 1450 2036 2036
intro 6124
intro 6125
mp 1452 2036 6126
intro 6127
dne 6128
mp 1450 6123 6129
intro 6130
mp 1452 2036 5002
intro 6132
dne 6133
mp 1429 6131 6134
intro 6135
mp 1453 2036 2036
intro 6137
intro 6138
mp 1455 2036 6139
intro 6140
dne 6141
mp 1453 6136 6142
intro 6143
mp 1428 2036 2036
intro 6145
intro 6146
mp 1455 2036 6147
intro 6148
dne 6149
mp 1428 6144 6150
intro 6151
mp 1456 6152 2036
intro 6153
intro 6154
gen 6155
gen 6156
gen 6157
gen 6158
mp 1514 6105 6159
intro 6160
mp 1480 2036 2869
intro 6162
mp 1496 2036 2036
intro 6164
intro 6165
mp 1498 2036 6166
intro 6167
dne 6168
mp 1496 6163 6169
intro 6170
mp 1488 2036 2036
intro 6172
intro 6173
mp 1498 2036 6174
intro 6175
dne 6176
mp 1488 6171 6177
intro 6178
mp 1499 2036 2036
intro 6180
intro 6181
mp 1501 2036 6182
intro 6183
dne 6184
mp 1499 6179 6185
intro 6186
mp 1481 2036 2036
intro 6188
intro 6189
mp 1501 2036 6190
intro 6191
dne 6192
mp 1481 6187 6193
intro 6194
mp 1502 2036 2036
intro 6196
intro 6197
mp 1504 2036 6198
intro 6199
dne 6200
mp 1502 6195 6201
intro 6202
mp 1479 2036 2036
intro 6204
intro 6205
mp 1504 2036 6206
intro 6207
dne 6208
mp 1479 6203 6209
intro 6210
mp 1505 6211 2036
intro 6212
gen 6213
gen 6214
gen 6215
mp 1509 6161 6216
intro 6217
spec 596 5 2036
imp 1391 1393
imp 1582 6220
imp 3124 3066
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 3079
imp 6227 89
imp 6228 89
imp 3089 6229
imp 6230 89
imp 6231 89
imp 3088 6232
imp 6233 89
imp 1553 1599
imp 6234 6235
all 6236
imp 2410 1246
imp 3145 1246
imp 1193 2430
all 6240
all 6241
imp 6242 1380
imp 6243 89
imp 6244 89
imp 280 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
= 1392 620
imp 6254 89
imp 6253 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
= 2457 17
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 3168 6265
imp 2455 6266
imp 6267 89
imp 6260 6268
imp 6269 89
imp 6270 89
imp 6239 6271
imp 6272 89
imp 6273 89
imp 6238 6274
imp 6275 89
imp 2282 2445
imp 6276 6277
all 6278
all 6279
imp 2485 1246
imp 1193 2503
all 6282
all 6283
imp 6284 1380
imp 6285 89
imp 6286 89
imp 280 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 1394
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
= 2527 17
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 1400 6305
imp 2526 6306
imp 6307 89
imp 6300 6308
imp 6309 89
imp 6310 89
imp 1364 6311
imp 6312 89
imp 6313 89
imp 6281 6314
imp 6315 89
imp 6316 4050
all 6317
all 6318
all 6319
spec 1422 132 2036
spec 6320 117 6321
spec 6280 17 6322
spec 6237 5 6323
spec 6221 1 6324
mp 1416 6325 2036
mp 1237 6326 2036
mp 1293 6219 6327
intro 6328
intro 6329
gen 6330
intro 6331
gen 6332
gen 6333
gen 6334
gen 6335
mp 1474 6218 6336
intro 6337
mp 1439 2036 2036
mp 1247 6339 2036
intro 6340
mp 1447 6341 6113
intro 6342
mp 1435 6343 6121
intro 6344
mp 1450 6345 6129
intro 6346
mp 1429 6347 6134
intro 6348
mp 1453 6349 6142
intro 6350
mp 1428 6351 6150
intro 6352
mp 1456 6353 2036
intro 6354
intro 6355
intro 6356
gen 6357
gen 6358
gen 6359
gen 6360
mp 1467 6338 6361
intro 6362
intro 6327
gen 6364
intro 6365
gen 6366
gen 6367
gen 6368
gen 6369
mp 1462 6363 6370
intro 6371
= 4860 132
imp 1367 1212
imp 6374 89
imp 6375 89
imp 280 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
= 663 1311
imp 6385 89
all 6386
imp 6387 89
+ 1316 132
= 17 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6388 6394
imp 6395 89
imp 6396 89
imp 1542 6397
imp 6398 89
imp 6399 89
imp 280 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 1553 109
imp 6408 6409
= 663 3099
imp 6411 89
all 6412
imp 6413 89
+ 3104 132
= 17 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6414 6420
imp 6421 89
imp 6422 89
imp 3096 6423
imp 6424 89
imp 6425 89
imp 280 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 3124 109
imp 6434 6435
all 6436
imp 2433 1095
imp 6438 89
imp 6439 89
imp 280 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 2444 109
imp 6448 6449
all 6450
all 6451
spec 1111 300 2036
spec 6452 117 6453
spec 6437 1 6454
spec 6410 5 6455
mp 1391 6456 2036
mp 6384 6457 2036
subst 1554 1 5 6458 2036
intro 6459
mp 1393 2036 2036
intro 6461
intro 6462
mp 1395 2036 6463
intro 6464
dne 6465
mp 1393 6460 6466
intro 6467
mp 1391 2036 2036
intro 6469
intro 6470
mp 1395 2036 6471
intro 6472
dne 6473
mp 1391 6468 6474
intro 6475
mp 1396 6476 2036
mp 6373 2036 6477
intro 6478
gen 6479
mp 1398 2036 6480
intro 6481
dne 6482
intro 6483
mp 1407 2036 2036
intro 6485
intro 6486
mp 1409 2036 6487
intro 6488
dne 6489
mp 1407 6484 6490
intro 6491
mp 1399 2036 2036
intro 6493
intro 6494
mp 1409 2036 6495
intro 6496
dne 6497
mp 1399 6492 6498
intro 6499
mp 1410 2036 2036
intro 6501
intro 6502
mp 1412 2036 6503
intro 6504
dne 6505
mp 1410 6500 6506
intro 6507
mp 1364 2036 2036
intro 6509
intro 6510
mp 1412 2036 6511
intro 6512
dne 6513
mp 1364 6508 6514
intro 6515
mp 1413 2036 2036
intro 6517
intro 6518
mp 1415 2036 6519
intro 6520
dne 6521
mp 1413 6516 6522
intro 6523
mp 1362 2036 2036
intro 6525
intro 6526
mp 1415 2036 6527
intro 6528
dne 6529
mp 1362 6524 6530
intro 6531
mp 1416 6532 2036
intro 6533
intro 6534
gen 6535
gen 6536
gen 6537
gen 6538
gen 6539
mp 1423 6372 6540
intro 6541
imp 1292 89
all 6543
imp 784 1539
all 6545
all 6546
imp 6547 878
imp 6548 89
imp 6549 89
imp 280 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
spec 936 132 2036
spec 6561 5 6562
imp 3981 89
all 6564
imp 784 2268
all 6566
all 6567
imp 6568 878
imp 6569 89
imp 6570 89
imp 280 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
spec 936 300 2036
spec 6582 132 6583
* 17 620
* 6585 1
= 6586 300
imp 6587 89
all 6588
imp 6589 89
* 17 117
= 6586 6591
imp 6592 89
all 6593
imp 6594 89
* 117 791
* 6596 1
= 6597 153
imp 6598 89
all 6599
imp 6600 89
imp 6601 2461
imp 1247 6602
* 151 1
= 6604 2854
imp 6605 89
all 6606
imp 6607 89
imp 6608 941
imp 1400 6609
all 6610
spec 1256 5 2036
spec 6611 613 6612
spec 6603 17 6613
spec 49 17 2036
subst 6003 0 5 2768 6615
= 1 6591
refl 4860
law 6618
subst 6617 4860 132 2036 6619
subst 4922 4860 0 6616 6620
mp 1521 2036 6621
intro 6622
mp 238 6614 6623
= 6597 5
imp 6625 89
all 6626
imp 6627 89
subst 6628 132 4860 6620 2036
mp 6595 6624 6629
mp 5544 2036 6630
intro 6631
= 6586 5
imp 6633 89
all 6634
imp 6635 89
= 6597 17
imp 6637 89
all 6638
imp 6639 89
imp 941 6628
imp 6640 6641
* 132 824
* 6643 1
= 6644 17
imp 6645 89
all 6646
imp 6647 89
= 6644 5
imp 6649 89
all 6650
imp 6651 89
imp 941 6652
imp 6648 6653
all 6654
spec 949 951 2036
spec 6655 1 6656
spec 6642 132 6657
imp 4680 1539
all 6659
all 6660
s 6643
+ 6662 1
= 6663 4686
imp 6664 89
all 6665
imp 6666 89
+ 4691 6643
= 17 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 6667 6673
imp 6674 89
imp 6675 89
imp 6661 6676
imp 6677 89
imp 6678 89
imp 280 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
= 663 613
imp 6688 89
all 6689
imp 6690 89
= 2089 620
imp 6692 89
all 6693
imp 6694 89
imp 4625 2268
all 6696
all 6697
* 300 1262
s 6699
+ 6700 1
= 6701 4631
imp 6702 89
all 6703
imp 6704 89
+ 4636 6699
= 17 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6705 6711
imp 6712 89
imp 6713 89
imp 6698 6714
imp 6715 89
imp 6716 89
imp 280 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 4033 6628
imp 6725 6726
imp 6695 6727
= 3755 791
imp 6729 89
all 6730
imp 6731 89
= 174 4059
imp 6733 89
all 6734
imp 6735 89
imp 6736 2430
all 6737
all 6738
s 3097
* 6740 5
s 6741
= 663 6742
imp 6743 89
all 6744
imp 6745 89
* 1 6742
+ 6747 132
= 17 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6746 6753
imp 6754 89
imp 6755 89
imp 6739 6756
imp 6757 89
imp 6758 89
imp 280 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 4086 941
imp 6767 6768
imp 6732 6769
all 6770
s 1523
= 174 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 2503
all 6777
all 6778
s 4006
* 6780 5
s 6781
= 663 6782
imp 6783 89
all 6784
imp 6785 89
* 1 6782
+ 6787 132
= 17 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6786 6793
imp 6794 89
imp 6795 89
imp 6779 6796
imp 6797 89
imp 6798 89
imp 280 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 2517 941
imp 6807 6808
imp 5452 6809
all 6810
all 6811
imp 1193 3296
all 6813
all 6814
imp 6815 1212
imp 6816 89
imp 6817 89
imp 280 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 3355 941
imp 6826 6827
imp 137 6828
all 6829
all 6830
all 6831
spec 1244 613 2036
spec 6832 400 6833
spec 6812 300 6834
spec 6771 951 6835
spec 6728 1 6836
= 1515 132
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
spec 5759 117 5760
mp 6842 6843 2036
mp 6691 6837 6844
imp 1814 1212
imp 6846 89
imp 6847 89
imp 280 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 1305 2268
all 6857
all 6858
imp 6859 1325
imp 6860 89
imp 6861 89
imp 280 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
= 4780 4631
imp 6871 89
all 6872
imp 6873 89
+ 4636 4778
= 17 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6874 6880
imp 6881 89
imp 6882 89
imp 6698 6883
imp 6884 89
imp 6885 89
imp 280 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6870 6894
spec 4851 117 4852
spec 6895 5 6896
mp 6856 6897 2036
mp 6687 6845 6898
mp 3981 6899 2036
mp 6636 6658 6900
spec 4034 1 2036
mp 3981 6902 2036
mp 469 6901 6903
mp 6590 6632 6904
intro 6905
imp 6870 1554
spec 6907 5 2036
mp 6856 6908 2036
mp 6373 6906 6909
mp 89 2036 6910
intro 6911
gen 6912
mp 6565 6584 6913
intro 6914
dne 6915
mp 89 2036 6916
intro 6917
gen 6918
mp 6544 6563 6919
intro 6920
dne 6921
intro 6922
dne 6923
intro 6924
mp 1343 2036 6925
imp 1825 89
all 6927
spec 6582 17 6583
= 70 300
imp 6930 89
all 6931
imp 6932 89
= 1440 17
imp 6934 89
all 6935
imp 6936 89
imp 941 1444
imp 6937 6938
all 6939
spec 949 5 2036
spec 6940 1 6941
spec 947 132 6942
imp 3970 6423
imp 6944 89
imp 6945 89
imp 280 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
= 2246 300
imp 6955 89
all 6956
imp 6957 89
= 2089 4008
imp 6959 89
all 6960
imp 6961 89
+ 4013 300
= 17 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6962 6968
imp 6969 89
imp 6970 89
imp 4005 6971
imp 6972 89
imp 6973 89
imp 280 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6870 945
imp 6982 6983
imp 6958 6984
= 2406 613
imp 6986 89
all 6987
imp 6988 89
= 663 4061
imp 6990 89
all 6991
imp 6992 89
+ 4066 132
= 17 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6993 6999
imp 7000 89
imp 7001 89
imp 4058 7002
imp 7003 89
imp 7004 89
imp 280 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 3093 2430
all 7014
all 7015
imp 7016 3113
imp 7017 89
imp 7018 89
imp 280 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 941
imp 7013 7028
imp 6989 7029
all 7030
= 2481 117
imp 7032 89
all 7033
imp 7034 89
= 174 2414
imp 7036 89
all 7037
imp 7038 89
imp 7039 2503
all 7040
all 7041
* 6772 5
s 7043
= 663 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 132
= 17 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
imp 7057 89
imp 7042 7058
imp 7059 89
imp 7060 89
imp 280 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 6808
imp 7035 7070
all 7071
all 7072
spec 6832 300 6833
spec 7073 117 7074
spec 7031 5 7075
spec 6985 1 7076
mp 6841 7077 2036
mp 6954 7078 2036
mp 1825 7079 2036
mp 941 6943 7080
spec 467 17 2036
spec 6907 1 2036
mp 1825 7083 2036
mp 1393 7082 7084
intro 7085
mp 469 7081 7086
mp 6933 2036 7087
intro 7088
gen 7089
mp 6928 6929 7090
intro 7091
dne 7092
intro 7093
gen 7094
intro 7095
mp 1344 6926 7096
intro 7097
intro 7098
intro 7099
intro 7100
intro 7101
gen 7102
gen 7103
gen 7104
gen 7105
gen 7106
mp 1356 6542 7107
intro 7108
spec 361 1 2036
= 132 198
imp 7111 89
all 7112
spec 203 117 2036
mp 1400 7114 2036
= 153 17
* 153 198
= 7117 225
* 151 198
* 117 198
= 7119 7120
= 151 117
imp 7121 7122
* 1151 198
= 7124 226
= 1151 5
imp 7125 7126
all 7127
spec 234 153 2036
spec 7128 17 7129
spec 7123 1 7130
= 6604 359
* 151 300
= 7133 1
* 132 117
* 7135 5
* 300 132
* 7137 17
= 7138 1
= 1296 2998
spec 66 132 2036
spec 7140 17 7141
subst 7139 151 5202 7142 2036
* 5 3885
= 1 7138
* 3885 5
* 132 300
* 7147 17
= 7148 1
* 5 132
* 117 7150
* 17 300
* 132 7152
= 7153 1
* 5197 132
* 5202 1
* 17 1440
= 7156 7157
* 153 1
* 117 59
= 7159 7160
all 7161
spec 86 5 2036
spec 7162 117 7163
spec 7158 132 7164
* 153 132
= 7133 2998
refl 7166
law 7168
subst 7167 153 5197 5211 7169
= 1 7133
* 132 70
= 6604 7172
* 4524 1
* 300 59
= 7174 7175
all 7176
spec 86 117 2036
spec 7177 5 7178
spec 7173 132 7179
subst 7171 7166 7151 7180 7169
subst 7154 7166 7155 7170 7181
subst 7154 7155 7144 7165 7182
* 117 2854
* 132 4495
= 7185 1440
spec 7140 5 7141
refl 7184
law 7188
subst 7186 2854 7150 7187 7189
* 7147 1
* 132 1296
= 7191 7192
spec 7177 132 7178
spec 7193 5 7194
subst 7149 7184 7151 7190 7195
subst 7149 7151 7144 7183 7196
= 7138 1392
spec 7140 117 7141
refl 7136
law 7200
subst 7198 7135 3885 7199 7201
subst 7139 7146 7144 7197 7202
subst 7145 7136 7144 7203 7201
subst 7134 7155 7144 7165 7170
subst 7134 7144 7136 7204 7205
subst 7134 7136 5202 7143 7206
subst 7132 132 198 2036 7207
mp 7118 7131 7208
mp 7116 2036 7209
intro 7210
gen 7211
mp 7113 7115 7212
intro 7213
dne 7214
mp 938 7110 7215
intro 7216
mp 363 2036 7217
intro 7218
gen 7219
mp 1251 2036 7220
intro 7221
dne 7222
intro 7223
intro 7224
gen 7225
gen 7226
gen 7227
mp 1257 7109 7228
intro 7229
spec 6582 1 6583
= 2089 1311
imp 7232 89
all 7233
imp 7234 89
+ 1316 300
= 17 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
imp 7243 89
imp 1542 7244
imp 7245 89
imp 7246 89
imp 280 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
s 4863
+ 7256 1
= 7257 1311
imp 7258 89
all 7259
imp 7260 89
+ 1316 4863
= 17 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7261 7267
imp 7268 89
imp 7269 89
imp 1542 7270
imp 7271 89
imp 7272 89
imp 280 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
s 4930
+ 7282 1
= 7283 3099
imp 7284 89
all 7285
imp 7286 89
+ 3104 4930
= 17 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
imp 7295 89
imp 3096 7296
imp 7297 89
imp 7298 89
imp 280 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 3124 4583
imp 7307 7308
= 663 4008
imp 7310 89
all 7311
imp 7312 89
+ 4013 132
= 17 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 7321 89
imp 5678 7322
imp 7323 89
imp 7324 89
imp 280 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 5689 109
imp 7333 7334
all 7335
imp 2506 1095
imp 7337 89
imp 7338 89
imp 280 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 2517 109
imp 7347 7348
all 7349
all 7350
spec 1111 613 2036
spec 7351 132 7352
spec 7336 359 7353
spec 7309 17 7354
imp 612 2268
all 7356
all 7357
s 5162
= 7283 7359
imp 7360 89
all 7361
imp 7362 89
* 1 7359
+ 7364 4930
= 17 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7363 7370
imp 7371 89
imp 7372 89
imp 7358 7373
imp 7374 89
imp 7375 89
imp 280 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
+ 1523 620
= 174 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 2268
all 7390
all 7391
* 620 117
s 7393
+ 7394 1
+ 824 300
s 7396
* 7397 5
s 7398
= 7395 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 7393
= 17 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
imp 7412 89
imp 7392 7413
imp 7414 89
imp 7415 89
imp 280 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 2282 7424
+ 2252 613
= 174 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 2430
all 7431
all 7432
* 791 117
s 7434
+ 7435 1
+ 1262 132
s 7437
* 7438 5
s 7439
= 7436 7440
imp 7441 89
all 7442
imp 7443 89
* 1 7440
+ 7445 7434
= 17 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7444 7451
imp 7452 89
imp 7453 89
imp 7433 7454
imp 7455 89
imp 7456 89
imp 280 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 4819 7465
all 7466
= 3755 3099
imp 7468 89
all 7469
imp 7470 89
+ 3104 613
= 17 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7471 7477
imp 7478 89
imp 7479 89
imp 3970 7480
imp 7481 89
imp 7482 89
imp 280 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 784 2503
all 7492
all 7493
imp 7494 878
imp 7495 89
imp 7496 89
imp 280 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
+ 2414 613
= 174 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 2503
all 7511
all 7512
+ 1523 132
s 7514
* 7515 5
s 7516
= 1153 7517
imp 7518 89
all 7519
imp 7520 89
* 1 7517
+ 7522 1151
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7521 7528
imp 7529 89
imp 7530 89
imp 7513 7531
imp 7532 89
imp 7533 89
imp 280 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7505 7542
all 7543
all 7544
imp 4033 7545
imp 784 3296
all 7547
all 7548
imp 7549 878
imp 7550 89
imp 7551 89
imp 280 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 1147 3296
all 7561
all 7562
imp 7563 1171
imp 7564 89
imp 7565 89
imp 280 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7560 7574
all 7575
all 7576
imp 4819 7577
all 7578
spec 1188 613 2036
spec 7579 300 7580
spec 7546 117 7581
mp 7491 7582 2036
spec 7467 5 7583
spec 7425 1 7584
mp 6558 7585 2036
subst 7384 576 132 2036 7586
mp 7281 7355 7587
mp 7255 7588 2036
= 359 359
= 1440 2854
imp 7591 89
spec 7592 1 2036
mp 7590 7593 4571
intro 7594
subst 1300 359 17 7589 7595
mp 5490 2036 7596
intro 7597
gen 7598
mp 6560 7231 7599
intro 7600
dne 7601
mp 363 2036 7602
intro 7603
gen 7604
mp 136 2036 7605
intro 7606
dne 7607
intro 7608
intro 7609
intro 7610
gen 7611
gen 7612
gen 7613
gen 7614
gen 7615
mp 1245 7230 7616
intro 7617
+ 791 890
= 174 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 1128
all 7624
all 7625
+ 613 662
s 7627
* 7628 5
s 7629
= 1153 7630
imp 7631 89
all 7632
imp 7633 89
* 1 7630
+ 7635 1151
= 17 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
imp 7643 89
imp 7626 7644
imp 7645 89
imp 7646 89
imp 280 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 2997 7655
all 7656
imp 1184 7657
all 7658
+ 620 0
= 174 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 1040
all 7665
all 7666
s 7135
+ 7668 1
+ 300 0
s 7670
* 7671 5
s 7672
= 7669 7673
imp 7674 89
all 7675
imp 7676 89
* 1 7673
+ 7678 7135
= 17 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7677 7684
imp 7685 89
imp 7686 89
imp 7667 7687
imp 7688 89
imp 7689 89
imp 280 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 4354 7698
all 7699
ind 1184
+ 791 0
= 174 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 1128
all 7707
all 7708
+ 613 0
s 7710
* 7711 5
s 7712
= 766 7713
imp 7714 89
all 7715
imp 7716 89
* 1 7713
+ 7718 117
= 17 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7717 7724
imp 7725 89
imp 7726 89
imp 7709 7727
imp 7728 89
imp 7729 89
imp 280 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
= 1 69
= 70 17
imp 4316 239
spec 995 117 2036
spec 7741 1 7742
mp 4354 7743 2036
subst 2684 1 51 7744 2686
spec 53 5 2036
subst 7740 51 1 7745 7746
refl 59
law 7748
subst 7739 59 5 7747 7749
imp 612 1128
all 7751
all 7752
= 2089 7359
imp 7754 89
all 7755
imp 7756 89
+ 7364 300
= 17 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7757 7763
imp 7764 89
imp 7765 89
imp 7753 7766
imp 7767 89
imp 7768 89
imp 280 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
+ 17 0
= 1 5391
add0 17
law 7780
refl 7778
law 7782
subst 7779 7778 17 7781 7783
subst 7777 17 7778 7784 2036
subst 7738 5 59 7750 7785
intro 7786
gen 7787
mp 7700 7701 7788
imp 2943 1278
all 7790
all 7791
imp 7792 2963
imp 7793 89
imp 7794 89
imp 280 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
= 5 4771
imp 7804 89
imp 1825 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7803 7810
imp 894 1539
all 7812
all 7813
imp 7814 1009
imp 7815 89
imp 7816 89
imp 280 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
= 5 4875
imp 7826 89
imp 2282 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7825 7832
all 7833
spec 1081 132 2036
spec 7834 5 7835
spec 7811 1 7836
mp 2997 7837 2036
+ 824 1309
= 174 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 1278
all 7844
all 7845
+ 620 664
s 7847
* 7848 5
s 7849
= 5150 7850
imp 7851 89
all 7852
imp 7853 89
* 1 7850
+ 7855 5148
= 17 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7854 7861
imp 7862 89
imp 7863 89
imp 7846 7864
imp 7865 89
imp 7866 89
imp 280 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
+ 1262 3097
= 174 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 1539
all 7881
all 7882
s 7619
* 7884 5
s 7885
= 766 7886
imp 7887 89
all 7888
imp 7889 89
* 1 7886
+ 7891 117
= 17 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7890 7897
imp 7898 89
imp 7899 89
imp 7883 7900
imp 7901 89
imp 7902 89
imp 280 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
* 359 300
* 2854 613
= 7913 1
* 117 2998
* 132 951
= 7916 1440
subst 1885 5 2998 2036 2767
refl 7915
law 7919
subst 7917 2998 5 7918 7920
* 1 898
= 1 7916
= 7916 1
* 1071 300
* 7150 1
* 5 1440
= 7926 7927
spec 85 117 4885
spec 7928 300 7929
= 7913 4771
spec 5209 1 5210
refl 7912
law 7933
subst 7931 359 1071 7932 7934
= 1 7913
* 2854 1
* 132 59
= 7937 7938
spec 7177 1 7178
spec 7939 300 7940
subst 7936 7912 7915 7941 7934
subst 7924 7912 7925 7935 7942
subst 7924 7925 7922 7930 7943
subst 7923 7915 7922 7944 7920
subst 7914 7925 7922 7930 7935
subst 7914 7922 7915 7945 7946
subst 7914 7915 153 7921 7947
imp 612 1539
all 7949
all 7950
* 4930 824
s 7952
+ 7953 1
= 7954 7359
imp 7955 89
all 7956
imp 7957 89
+ 7364 7952
= 17 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7958 7964
imp 7965 89
imp 7966 89
imp 7951 7967
imp 7968 89
imp 7969 89
imp 280 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
s 138
+ 132 173
+ 300 117
s 7981
= 7982 1
+ 17 132
+ 51 7984
+ 300 400
= 1 7986
= 7986 1
+ 51 17
+ 132 7989
+ 300 5348
= 7991 1
+ 51 138
+ 51 7981
= 7994 337
+ 1 300
= 1357 7996
spec 15 132 2036
spec 7997 17 7998
refl 7993
law 8000
subst 7995 138 7984 7999 8001
+ 300 337
+ 51 1357
= 8003 8004
+ 613 8
+ 5 1515
= 8006 8007
all 8008
spec 34 132 2036
spec 8009 51 8010
spec 8005 17 8011
subst 7992 7993 7985 8002 8012
= 7986 1357
= 400 1
+ 17 51
+ 1 117
= 118 8017
spec 15 17 2036
spec 8018 51 8019
= 1 5383
= 5383 1
s 7778
= 5392 198
refl 8023
law 8025
subst 8024 7778 17 7781 8026
addS 17 0
law 8028
subst 8022 8023 173 8027 8029
refl 8016
law 8031
subst 8021 8016 173 8030 8032
subst 8015 8016 7989 8020 8033
refl 7980
law 8035
subst 8014 173 7989 8034 8036
subst 7988 7990 7985 8013 8037
subst 7987 7980 7985 8038 8036
+ 7984 51
+ 117 300
+ 8041 51
= 8042 1
+ 17 5350
+ 117 337
+ 51 118
= 8045 8046
+ 132 8
+ 5 133
= 8048 8049
all 8050
spec 34 17 2036
spec 8051 51 8052
spec 8047 132 8053
+ 17 5388
+ 300 51
+ 117 8056
= 8057 118
spec 7997 51 7998
refl 8055
law 8060
subst 8058 5388 5350 8059 8061
+ 8041 1
+ 117 1357
= 8063 8064
+ 132 5
+ 8066 1
= 8067 8048
all 8068
spec 23 17 2036
spec 8069 132 8070
spec 8065 51 8071
subst 8043 8055 8044 8062 8072
subst 8043 8044 7985 8054 8073
s 7984
= 1 8042
+ 7984 0
s 8077
+ 8041 0
s 8079
= 8080 198
add0 7984
law 8082
refl 8078
law 8084
subst 8081 8077 7984 8083 8085
addS 7984 0
law 8087
subst 8043 8078 8075 8086 8088
refl 8040
law 8090
subst 8076 8040 8075 8089 8091
= 7982 198
refl 7979
law 8094
subst 8093 138 7984 7999 8095
subst 7983 8075 8040 8092 8096
subst 7983 8040 7985 8074 8097
subst 7983 7985 7980 8039 8098
+ 824 620
= 174 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 1278
all 8105
all 8106
+ 620 300
s 8108
* 8109 5
s 8110
= 7257 8111
imp 8112 89
all 8113
imp 8114 89
* 1 8111
+ 8116 4863
= 17 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8115 8122
imp 8123 89
imp 8124 89
imp 8107 8125
imp 8126 89
imp 8127 89
imp 280 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
+ 1262 791
= 174 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 1539
all 8142
all 8143
s 1143
* 8145 5
s 8146
= 766 8147
imp 8148 89
all 8149
imp 8150 89
* 1 8147
+ 8152 117
= 17 8153
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 8151 8158
imp 8159 89
imp 8160 89
imp 8144 8161
imp 8162 89
imp 8163 89
imp 280 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
s 8137
= 174 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 1539
all 8178
all 8179
s 8145
* 8181 5
s 8182
= 4746 8183
imp 8184 89
all 8185
imp 8186 89
* 1 8183
+ 8188 4744
= 17 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8187 8194
imp 8195 89
imp 8196 89
imp 8180 8197
imp 8198 89
imp 8199 89
imp 280 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8172 8208
imp 894 2268
all 8210
all 8211
= 4780 903
imp 8213 89
all 8214
imp 8215 89
+ 908 4778
= 17 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
imp 8224 89
imp 8212 8225
imp 8226 89
imp 8227 89
imp 280 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 6579 8236
all 8237
spec 931 300 2036
spec 8238 138 8239
spec 8209 359 8240
= 7395 8147
imp 8242 89
all 8243
imp 8244 89
+ 8152 7393
= 17 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8245 8251
imp 8252 89
imp 8253 89
imp 8144 8254
imp 8255 89
imp 8256 89
imp 280 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 1825 8265
spec 8266 1 2036
mp 1292 8267 2036
mp 8136 8241 8268
subst 7978 7979 7980 8099 8269
subst 7911 7912 153 7948 8270
intro 8271
mp 2999 2036 2036
intro 8273
intro 8274
mp 3001 2036 8275
intro 8276
dne 8277
mp 2999 8272 8278
intro 8279
mp 1292 2036 2036
intro 8281
intro 8282
mp 3001 2036 8283
intro 8284
dne 8285
mp 1292 8280 8286
intro 8287
mp 3002 8288 2036
mp 7875 2036 8289
intro 8290
gen 8291
mp 3004 7838 8292
intro 8293
dne 8294
intro 8295
gen 8296
intro 8297
gen 8298
mp 7659 7789 8299
intro 8300
gen 8301
gen 8302
gen 8303
mp 1189 7618 8304
intro 8305
= 663 2949
imp 8307 89
all 8308
imp 8309 89
+ 2954 132
= 17 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8310 8316
imp 8317 89
imp 8318 89
imp 2946 8319
imp 8320 89
imp 8321 89
imp 280 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 2974 109
imp 8330 8331
all 8332
all 8333
imp 1110 8334
all 8335
= 663 267
imp 8337 89
all 8338
imp 8339 89
+ 272 132
= 17 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8340 8346
imp 8347 89
imp 8348 89
imp 2918 8349
imp 8350 89
imp 8351 89
imp 280 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 2929 109
imp 8360 8361
all 8362
all 8363
ind 1110
imp 4354 239
spec 995 17 2036
spec 8366 1 8367
mp 2929 8368 2036
subst 2684 1 51 8369 2686
spec 8366 5 8367
mp 8360 8371 2036
subst 2747 51 1 8370 8372
intro 8373
intro 8374
gen 8375
gen 8376
mp 8364 8365 8377
= 17 2975
imp 8379 89
imp 2344 8380
imp 8381 89
imp 8382 89
all 8383
imp 4680 1128
all 8385
all 8386
imp 8387 4700
imp 8388 89
imp 8389 89
imp 280 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 1336 3000
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8398 8403
imp 894 1278
all 8405
all 8406
imp 8407 1009
imp 8408 89
imp 8409 89
imp 280 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 1598 7805
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8418 8423
all 8424
spec 1081 117 2036
spec 8425 17 8426
spec 8404 5 8427
mp 8330 8428 2036
= 17 2998
imp 8430 89
imp 1336 8431
imp 8432 89
imp 8433 89
all 8434
= 663 4686
imp 8436 89
all 8437
imp 8438 89
+ 4691 132
= 17 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8439 8445
imp 8446 89
imp 8447 89
imp 8387 8448
imp 8449 89
imp 8450 89
imp 280 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 4625 1278
all 8460
all 8461
imp 8462 4645
imp 8463 89
imp 8464 89
imp 280 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 3981 7805
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8473 8478
spec 7834 117 7835
spec 8479 5 8480
mp 8459 8481 2036
= 117 17
* 17 613
= 8484 1
mp 8430 2036 2036
intro 8486
intro 8487
mp 8432 2036 8488
intro 8489
dne 8490
subst 1697 17 2998 8491 2715
= 8484 4771
imp 1308 6397
imp 8494 89
imp 8495 89
imp 280 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
= 2089 3099
imp 8505 89
all 8506
imp 8507 89
+ 3104 300
= 17 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 8508 8514
imp 8515 89
imp 8516 89
imp 3970 8517
imp 8518 89
imp 8519 89
imp 280 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 3981 2747
imp 8528 8529
imp 4005 7322
imp 8531 89
imp 8532 89
imp 280 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 4033 109
imp 8541 8542
all 8543
spec 8544 5 2036
spec 8530 1 8545
= 117 301
imp 8547 89
imp 8504 8548
mp 8504 2036 2036
intro 8550
intro 8551
mp 8549 2036 8552
intro 8553
dne 8554
mp 8504 8546 8555
mp 1336 2036 2036
intro 8557
intro 8558
mp 8432 2036 8559
intro 8560
dne 8561
mp 1336 8556 8562
refl 301
law 8564
subst 8493 5 1 8563 8565
subst 8485 2998 17 8492 8566
mp 8547 2036 2036
intro 8568
intro 8569
mp 8549 2036 8570
intro 8571
dne 8572
subst 5648 301 17 8567 8573
mp 8483 2036 8574
intro 8575
gen 8576
mp 8435 8482 8577
intro 8578
dne 8579
mp 37 2036 8580
intro 8581
gen 8582
mp 8384 8429 8583
intro 8584
dne 8585
intro 8586
intro 8587
gen 8588
gen 8589
intro 8590
gen 8591
mp 8336 8378 8592
gen 8593
mp 1112 8306 8594
intro 8595
imp 8384 89
= 117 2998
imp 8598 89
imp 1336 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
* 664 17
s 8605
= 7 8606
imp 8607 89
all 8608
imp 8609 89
* 1 8606
+ 8611 5
= 117 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 8610 8617
imp 8618 89
imp 8619 89
all 8620
= 300 292
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 290 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
all 8631
spec 437 5 2036
spec 8632 1 8633
spec 435 117 8634
= 132 4771
imp 8636 89
imp 3981 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
spec 8640 1 2036
= 132 273
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 271 8648
imp 8649 89
= 613 292
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 290 8655
imp 8656 89
= 613 1120
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 1119 8662
imp 8663 89
imp 8657 8664
imp 1193 8665
all 8666
all 8667
= 174 1198
imp 8669 89
all 8670
imp 8671 89
+ 1203 17
= 132 8673
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 8672 8678
imp 8679 89
imp 8680 89
imp 8668 8681
imp 8682 89
imp 8683 89
imp 8650 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
spec 1334 17 2036
= 265 4431
imp 8691 89
all 8692
imp 8693 89
* 1 4431
+ 8695 51
= 117 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 8694 8701
imp 8702 89
* 304 132
s 8704
= 1027 8705
imp 8706 89
all 8707
imp 8708 89
* 1 8705
+ 8710 1025
= 300 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8709 8716
imp 8717 89
imp 848 8718
imp 1024 8719
all 8720
all 8721
imp 8722 8620
imp 8723 89
imp 8724 89
imp 8703 8725
imp 8726 89
spec 8687 5 2036
mp 8703 2036 2036
= 766 3097
imp 8730 89
all 8731
imp 8732 89
= 7 485
imp 8734 89
all 8735
imp 8736 89
* 1 485
+ 8738 5
= 613 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8737 8744
imp 8745 89
s 400
* 8747 300
s 8748
= 1115 8749
imp 8750 89
all 8751
imp 8752 89
* 1 8749
+ 8754 1113
= 613 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8753 8760
imp 8761 89
imp 8746 8762
imp 8733 8763
* 304 613
s 8765
= 1265 8766
imp 8767 89
all 8768
imp 8769 89
* 1 8766
+ 8771 1263
= 620 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8770 8777
imp 8778 89
imp 629 8779
imp 4625 8780
all 8781
spec 8782 5 2036
spec 8764 1 8783
= 2246 1309
imp 8785 89
all 8786
imp 8787 89
= 766 791
imp 8789 89
all 8790
imp 8791 89
= 2406 5
imp 8793 89
all 8794
imp 8795 89
imp 8796 4285
imp 8792 8797
= 663 17
imp 8799 89
all 8800
imp 8801 89
= 663 5
imp 8803 89
all 8804
imp 8805 89
imp 113 8806
imp 8802 8807
all 8808
spec 130 6 2036
spec 8809 613 8810
spec 8798 890 8811
mp 1024 8812 2036
spec 107 613 2036
mp 8788 8813 8814
mp 2943 8784 8815
mp 848 8816 2036
intro 8817
intro 8818
gen 8819
gen 8820
mp 8722 2036 8821
mp 8619 8822 2036
intro 8823
mp 8724 8729 8824
intro 8825
mp 8727 8728 8826
intro 8827
mp 8689 8690 8828
intro 8829
mp 1336 2036 8830
* 2947 17
s 8832
= 953 8833
imp 8834 89
all 8835
imp 8836 89
* 1 8833
+ 8838 951
= 117 8839
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 8837 8844
imp 8845 89
= 663 8833
imp 8847 89
all 8848
imp 8849 89
+ 8838 132
= 117 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8850 8856
imp 8857 89
* 4684 117
s 8859
= 2089 8860
imp 8861 89
all 8862
imp 8863 89
* 1 8860
+ 8865 300
= 132 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8864 8871
imp 8872 89
= 7 8860
imp 8874 89
all 8875
imp 8876 89
+ 8865 5
= 132 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8877 8883
imp 8884 89
imp 8885 5648
imp 8873 8886
* 4629 132
s 8888
= 174 8889
imp 8890 89
all 8891
imp 8892 89
* 1 8889
+ 8894 17
= 300 8895
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 8893 8900
imp 8901 89
= 7 8889
imp 8903 89
all 8904
imp 8905 89
+ 8894 5
= 300 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
imp 8914 109
imp 8902 8915
all 8916
= 174 485
imp 8918 89
all 8919
imp 8920 89
+ 8738 17
= 613 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 8921 8927
imp 8928 89
imp 8746 109
imp 8929 8930
all 8931
all 8932
= 620 563
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 561 8938
imp 8939 89
= 620 718
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 717 8945
imp 8946 89
imp 8947 109
imp 8940 8948
all 8949
all 8950
all 8951
spec 731 17 2036
spec 8952 5 8953
spec 8933 662 8954
spec 8917 117 8955
spec 8887 2998 8956
mp 8858 8957 2036
= 2089 664
imp 8959 89
all 8960
imp 8961 89
= 3755 890
imp 8963 89
all 8964
imp 8965 89
* 890 117
s 8967
= 7 8968
imp 8969 89
all 8970
imp 8971 89
* 1 8968
+ 8973 5
= 132 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8972 8979
imp 8980 89
= 861 8860
imp 8982 89
all 8983
imp 8984 89
+ 8865 859
= 132 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8985 8991
imp 8992 89
imp 8981 8993
imp 8966 8994
imp 2943 8719
all 8996
spec 8997 132 2036
spec 8995 1 8998
spec 97 662 2036
mp 8962 8999 9000
mp 8619 9001 2036
mp 8846 8958 9002
mp 8598 8831 9003
intro 9004
mp 8601 8643 9005
intro 9006
mp 8642 2036 9007
intro 9008
gen 9009
mp 8621 8635 9010
intro 9011
dne 9012
intro 9013
mp 1008 2036 2036
intro 9015
intro 9016
mp 1010 2036 9017
intro 9018
dne 9019
mp 1008 9014 9020
intro 9021
mp 897 2036 2036
intro 9023
intro 9024
mp 1010 2036 9025
intro 9026
dne 9027
mp 897 9022 9028
intro 9029
mp 1011 2036 2036
intro 9031
intro 9032
mp 1013 2036 9033
intro 9034
dne 9035
mp 1011 9030 9036
intro 9037
mp 280 2036 2036
intro 9039
intro 9040
mp 1013 2036 9041
intro 9042
dne 9043
mp 280 9038 9044
intro 9045
mp 1014 9046 2036
mp 8604 2036 9047
intro 9048
gen 9049
mp 1016 2036 9050
intro 9051
dne 9052
mp 8597 2036 9053
intro 9054
gen 9055
mp 1019 2036 9056
intro 9057
dne 9058
intro 9059
gen 9060
gen 9061
gen 9062
mp 1082 8596 9063
intro 9064
= 5 51
= 663 4431
imp 9067 89
all 9068
imp 9069 89
+ 8695 132
= 117 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
= 7 4431
imp 9079 89
all 9080
imp 9081 89
+ 8695 5
= 117 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9082 9088
imp 9089 89
= 117 1
imp 9090 9091
imp 9078 9092
= 174 4508
imp 9094 89
all 9095
imp 9096 89
* 1 4508
+ 9098 17
= 132 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9097 9104
imp 9105 89
= 7 4508
imp 9107 89
all 9108
imp 9109 89
+ 9098 5
= 132 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9110 9116
imp 9117 89
imp 9118 109
imp 9106 9119
all 9120
= 613 563
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 561 9126
imp 9127 89
= 613 718
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 717 9133
imp 9134 89
imp 9135 109
imp 9128 9136
all 9137
all 9138
all 9139
spec 731 5 2036
spec 9140 1 9141
spec 729 0 9142
spec 9121 17 9143
spec 9093 51 9144
mp 981 9145 2036
mp 280 9146 2036
intro 9147
mp 981 2036 2036
intro 9149
intro 9150
mp 983 2036 9151
intro 9152
dne 9153
mp 981 9148 9154
intro 9155
mp 969 2036 2036
intro 9157
intro 9158
mp 983 2036 9159
intro 9160
dne 9161
mp 969 9156 9162
intro 9163
mp 984 2036 2036
intro 9165
intro 9166
mp 986 2036 9167
intro 9168
dne 9169
mp 984 9164 9170
intro 9171
mp 986 2036 9041
intro 9173
dne 9174
mp 280 9172 9175
intro 9176
mp 987 9177 2036
mp 2706 2036 9178
intro 9179
gen 9180
mp 989 2036 9181
intro 9182
dne 9183
mp 9066 2036 9184
intro 9185
gen 9186
mp 992 2036 9187
intro 9188
dne 9189
intro 9190
gen 9191
gen 9192
mp 996 9065 9193
intro 9194
= 7938 17
spec 1862 59 2036
* 300 69
= 9198 1
* 4495 5
= 9200 1
= 9200 64
refl 7937
law 9203
subst 9202 2854 117 2036 9204
subst 9201 359 17 2036 9205
= 1 9200
* 4495 1
* 300 70
= 9208 9209
* 4532 1
* 613 59
= 9211 9212
all 9213
spec 86 132 2036
spec 9214 5 9215
spec 9210 1 9216
subst 9207 7937 7938 9217 9204
subst 9199 7937 17 9206 9218
mp 9196 9197 9219
intro 9220
mp 1864 2036 9221
intro 9222
gen 9223
mp 362 2036 9224
intro 9225
dne 9226
mp 6937 2036 9227
intro 9228
gen 9229
mp 362 2036 9230
intro 9231
dne 9232
intro 9233
intro 9234
gen 9235
gen 9236
gen 9237
mp 950 9195 9238
intro 9239
imp 1020 89
all 9241
imp 9242 89
imp 935 9243
all 9244
imp 993 89
all 9246
imp 9247 89
ind 935
spec 9246 51 2036
mp 335 9250 3916
intro 9251
mp 9248 9249 9252
imp 2974 89
all 9254
imp 9255 89
spec 9254 1392 2036
* 117 613
s 9258
+ 9259 1
= 9260 2949
imp 9261 89
all 9262
imp 9263 89
+ 2954 9258
= 17 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9264 9270
imp 9271 89
imp 9272 89
imp 2946 9273
imp 9274 89
imp 9275 89
imp 280 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 1070 9284
* 117 620
s 9286
+ 9287 1
= 9288 903
imp 9289 89
all 9290
imp 9291 89
+ 908 9286
= 17 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9292 9298
imp 9299 89
imp 9300 89
imp 2986 9301
imp 9302 89
imp 9303 89
imp 280 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 1142 9312
all 9313
spec 931 17 2036
spec 9314 5 9315
spec 9285 1 9316
mp 889 9317 2036
mp 928 9257 9318
intro 9319
mp 9256 2036 9320
intro 9321
gen 9322
mp 934 2036 9323
intro 9324
dne 9325
intro 9326
gen 9327
mp 9245 9253 9328
gen 9329
mp 937 9240 9330
intro 9331
* 132 613
s 9333
+ 9334 1
= 9335 2949
imp 9336 89
all 9337
imp 9338 89
+ 2954 9333
= 17 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 9339 9345
imp 9346 89
imp 9347 89
imp 2946 9348
imp 9349 89
imp 9350 89
imp 280 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
* 300 620
s 9360
+ 9361 1
= 9362 4686
imp 9363 89
all 9364
imp 9365 89
+ 4691 9360
= 17 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 9366 9372
imp 9373 89
imp 9374 89
imp 8387 9375
imp 9376 89
imp 9377 89
imp 280 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
= 7 482
imp 9387 89
all 9388
imp 9389 89
* 1 482
+ 9391 5
= 613 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9390 9397
imp 9398 89
imp 9399 299
imp 4680 9400
all 9401
all 9402
imp 9403 89
imp 9374 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 629 299
imp 4625 9412
all 9413
all 9414
imp 9415 89
imp 4644 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
= 824 793
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 790 9429
imp 9430 89
imp 9431 299
imp 784 9432
all 9433
all 9434
imp 9435 89
imp 780 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
all 9444
all 9445
spec 816 5 2036
spec 9446 1 9447
spec 814 400 9448
spec 9424 5202 9449
* 613 791
s 9451
+ 9452 1
= 9453 4631
imp 9454 89
all 9455
imp 9456 89
+ 4636 9451
= 17 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
imp 9457 9463
imp 9464 89
imp 9465 89
imp 8462 9466
imp 9467 89
imp 9468 89
imp 280 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 6736 1539
all 9478
all 9479
* 620 824
s 9481
+ 9482 1
= 9483 6742
imp 9484 89
all 9485
imp 9486 89
+ 6747 9481
= 17 9488
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 9487 9493
imp 9494 89
imp 9495 89
imp 9480 9496
imp 9497 89
imp 9498 89
imp 280 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
= 117 273
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
imp 271 9512
imp 9513 89
= 300 1270
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 1269 9519
imp 9520 89
imp 8628 9521
imp 4625 9522
all 9523
all 9524
= 117 9458
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9457 9530
imp 9531 89
imp 9532 89
imp 9525 9533
imp 9534 89
imp 9535 89
imp 9514 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
spec 9505 5 2036
spec 9539 1 2036
= 265 4508
imp 9544 89
all 9545
imp 9546 89
+ 9098 51
= 132 9548
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 9547 9553
imp 9554 89
= 337 890
imp 9556 89
all 9557
imp 9558 89
= 337 1309
imp 9560 89
all 9561
imp 9562 89
* 51 132
s 9564
= 7 9565
imp 9566 89
all 9567
imp 9568 89
* 1 9565
+ 9570 5
= 300 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9569 9576
imp 9577 89
imp 9578 9090
imp 9563 9579
spec 9402 0 2036
spec 9580 51 9581
spec 341 300 2036
mp 9559 9582 9583
mp 9555 9584 2036
mp 280 2036 9585
= 5 620
imp 9587 89
* 304 300
s 9589
= 1115 9590
imp 9591 89
all 9592
imp 9593 89
* 1 9590
+ 9595 1113
= 613 9596
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 9594 9601
imp 9602 89
+ 304 1
= 9604 3097
imp 9605 89
all 9606
imp 9607 89
+ 8747 1
= 9609 4006
imp 9610 89
all 9611
imp 9612 89
* 8747 613
s 9614
= 7 9615
imp 9616 89
all 9617
imp 9618 89
* 1 9615
+ 9620 5
= 620 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9619 9626
imp 9627 89
* 8747 132
s 9629
= 7 9630
imp 9631 89
all 9632
imp 9633 89
* 1 9630
+ 9635 5
= 300 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9634 9641
imp 9642 89
imp 9628 9643
imp 9613 9644
* 1 791
imp 800 9399
imp 6736 9647
all 9648
spec 9649 6 2036
spec 9645 9646 9650
= 9609 6
imp 9652 89
all 9653
imp 9654 89
imp 4285 9655
spec 180 6 2036
spec 9656 620 9657
mp 1193 9658 2036
mp 9608 9651 9659
= 766 824
imp 9661 89
all 9662
imp 9663 89
* 400 613
s 9665
= 7 9666
imp 9667 89
all 9668
imp 9669 89
* 1 9666
+ 9671 5
= 620 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9670 9677
imp 9678 89
= 1265 9615
imp 9680 89
all 9681
imp 9682 89
+ 9620 1263
= 620 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9683 9689
imp 9690 89
imp 9679 9691
imp 9664 9692
* 304 620
s 9694
= 1526 9695
imp 9696 89
all 9697
imp 9698 89
* 1 9695
+ 9700 1524
= 791 9701
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 9699 9706
imp 9707 89
imp 800 9708
imp 3093 9709
all 9710
spec 9711 5 2036
spec 9693 1 9712
mp 1193 9713 2036
all 9649
imp 6776 834
all 9716
all 9717
= 766 4006
imp 9719 89
all 9720
imp 9721 89
imp 725 9679
imp 9722 9723
imp 9718 9724
s 2252
= 174 9726
imp 9727 89
all 9728
imp 9729 89
* 173 824
s 9731
= 7 9732
imp 9733 89
all 9734
imp 9735 89
* 1 9732
+ 9737 5
= 1262 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 9736 9743
imp 9744 89
imp 9745 800
imp 9730 9746
all 9747
all 9748
imp 9399 800
imp 6736 9750
imp 9749 9751
all 9752
* 173 1262
s 9754
= 7 9755
imp 9756 89
all 9757
imp 9758 89
* 1 9755
+ 9760 5
= 1523 9761
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
imp 9759 9766
imp 9767 89
imp 9768 833
imp 612 9769
all 9770
all 9771
imp 629 833
imp 841 9773
imp 9772 9774
all 9775
all 9776
* 173 1523
s 9778
= 7 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 5
= 2252 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
= 1262 622
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 619 9797
imp 9798 89
imp 9792 9799
imp 612 9800
all 9801
all 9802
= 791 744
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 742 9808
imp 9809 89
imp 9810 9745
imp 841 9811
imp 9803 9812
all 9813
all 9814
all 9815
* 173 2252
s 9817
= 7 9818
imp 9819 89
all 9820
imp 9821 89
* 1 9818
+ 9823 5
= 2414 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9822 9829
imp 9830 89
imp 9831 629
imp 612 9832
all 9833
all 9834
imp 848 9768
imp 841 9836
imp 9835 9837
all 9838
all 9839
all 9840
all 9841
= 2487 826
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 823 9847
imp 9848 89
imp 9849 629
imp 612 9850
all 9851
all 9852
= 2252 622
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 619 9858
imp 9859 89
imp 848 9860
imp 841 9861
imp 9853 9862
all 9863
all 9864
all 9865
all 9866
all 9867
spec 857 300 2036
spec 9868 132 9869
spec 9842 117 9870
spec 9816 17 9871
spec 9777 1309 9872
spec 9753 5 9873
spec 9725 1 9874
mp 9715 9875 2036
mp 4680 9876 2036
mp 299 9877 2036
mp 9399 9714 9878
mp 9603 9660 9879
intro 9880
= 25 791
imp 9882 89
all 9883
imp 9884 89
imp 2747 89
imp 9886 4285
imp 126 9887
spec 215 5 2036
spec 9888 620 9889
spec 5104 620 5105
mp 4680 9891 2036
mp 9885 9890 9892
mp 9588 9893 2036
mp 1193 9881 9894
mp 1127 2036 9895
intro 9896
* 17 1262
s 9898
+ 9899 1
s 6
* 9901 132
s 9902
= 9900 9903
imp 9904 89
all 9905
imp 9906 89
* 1 9903
+ 9908 9898
= 300 9909
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 9907 9914
imp 9915 89
subst 1885 5 620 2036 2767
* 6780 132
s 9918
= 1265 9919
imp 9920 89
all 9921
imp 9922 89
* 1 9919
+ 9924 1263
= 300 9925
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 9923 9930
imp 9931 89
* 3097 117
s 9933
= 7 9934
imp 9935 89
all 9936
imp 9937 89
* 1 9934
+ 9939 5
= 132 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9938 9945
imp 9946 89
= 5448 9934
imp 9948 89
all 9949
imp 9950 89
+ 9939 620
= 132 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9951 9957
imp 9958 89
+ 3097 1
* 4006 132
s 9961
= 9960 9962
imp 9963 89
all 9964
imp 9965 89
* 1 9962
+ 9967 791
= 300 9968
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 9966 9973
imp 9974 89
= 7 9962
imp 9976 89
all 9977
imp 9978 89
+ 9967 5
= 300 9980
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 9979 9985
imp 9986 89
= 620 1
imp 9987 9988
imp 9975 9989
* 4059 300
s 9991
= 174 9992
imp 9993 89
all 9994
imp 9995 89
* 1 9992
+ 9997 17
= 613 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 9996 10003
imp 10004 89
= 7 9992
imp 10006 89
all 10007
imp 10008 89
+ 9997 5
= 613 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 10009 10015
imp 10016 89
imp 10017 109
imp 10005 10018
all 10019
= 174 9666
imp 10021 89
all 10022
imp 10023 89
+ 9671 17
= 620 10025
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
imp 10024 10030
imp 10031 89
imp 9679 109
imp 10032 10033
all 10034
all 10035
= 791 563
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 561 10041
imp 10042 89
= 791 718
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 717 10048
imp 10049 89
imp 10050 109
imp 10043 10051
all 10052
all 10053
all 10054
spec 731 117 2036
spec 10055 17 10056
spec 10036 620 10057
spec 10020 613 10058
spec 9990 1 10059
* 3097 300
s 10061
= 5448 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 620
= 613 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
= 9960 3097
imp 10076 89
all 10077
imp 10078 89
+ 4006 1
= 10080 4006
imp 10081 89
all 10082
imp 10083 89
* 4006 613
s 10085
= 7 10086
imp 10087 89
all 10088
imp 10089 89
* 1 10086
+ 10091 5
= 620 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10090 10097
imp 10098 89
imp 10099 9987
imp 10084 10100
spec 9649 620 2036
spec 10101 613 10102
spec 97 1309 2036
mp 10079 10103 10104
mp 10075 10105 2036
mp 9959 10060 10106
= 174 526
imp 10108 89
all 10109
imp 10110 89
* 1 526
+ 10112 17
= 300 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10111 10118
imp 10119 89
subst 10120 5 620 2036 2036
mp 9947 10107 10121
subst 9932 613 1 10122 2036
subst 9916 620 5 9917 10123
mp 1127 2036 10124
intro 10125
mp 9588 9897 10126
intro 10127
dne 10128
intro 10129
intro 10130
gen 10131
gen 10132
mp 8387 2036 10133
mp 9374 10134 2036
intro 10135
mp 9377 9586 10136
intro 10137
mp 9380 9543 10138
intro 10139
mp 9541 9542 10140
intro 10141
intro 10142
mp 9403 2036 2036
intro 10144
intro 10145
mp 9405 2036 10146
intro 10147
dne 10148
mp 9403 10143 10149
intro 10150
mp 9374 2036 2036
intro 10152
intro 10153
mp 9405 2036 10154
intro 10155
dne 10156
mp 9374 10151 10157
intro 10158
mp 9406 10159 2036
mp 9507 2036 10160
intro 10161
gen 10162
mp 9408 2036 10163
intro 10164
dne 10165
mp 9477 2036 10166
intro 10167
gen 10168
mp 9411 9450 10169
intro 10170
dne 10171
intro 10172
mp 780 2036 2036
intro 10174
intro 10175
mp 879 2036 10176
intro 10177
dne 10178
mp 780 10173 10179
intro 10180
mp 877 2036 2036
intro 10182
intro 10183
mp 879 2036 10184
intro 10185
dne 10186
mp 877 10181 10187
intro 10188
mp 880 2036 2036
intro 10190
intro 10191
mp 882 2036 10192
intro 10193
dne 10194
mp 880 10189 10195
intro 10196
mp 882 2036 9041
intro 10198
dne 10199
mp 280 10197 10200
intro 10201
mp 883 10202 2036
mp 9386 2036 10203
intro 10204
gen 10205
mp 885 2036 10206
intro 10207
dne 10208
mp 9359 2036 10209
intro 10210
gen 10211
mp 888 2036 10212
intro 10213
dne 10214
intro 10215
gen 10216
gen 10217
gen 10218
mp 932 9332 10219
intro 10220
* 400 620
s 10222
= 7 10223
imp 10224 89
all 10225
imp 10226 89
* 1 10223
+ 10228 5
= 791 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10227 10234
imp 10235 89
imp 10236 89
all 10237
imp 833 89
all 10239
imp 10240 89
= 1262 292
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 290 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
all 10251
spec 437 613 2036
spec 10252 300 10253
spec 10241 5 10254
= 174 10223
imp 10256 89
all 10257
imp 10258 89
+ 10228 17
= 791 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10259 10265
imp 10266 89
* 662 791
s 10268
= 7 10269
imp 10270 89
all 10271
imp 10272 89
* 1 10269
+ 10274 5
= 824 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10273 10280
imp 10281 89
* 662 613
s 10283
= 174 10284
imp 10285 89
all 10286
imp 10287 89
* 1 10284
+ 10289 17
= 620 10290
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10288 10295
imp 10296 89
= 7 10284
imp 10298 89
all 10299
imp 10300 89
+ 10289 5
= 620 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 10301 10307
imp 10308 89
imp 10309 109
imp 10297 10310
* 664 620
s 10312
= 174 10313
imp 10314 89
all 10315
imp 10316 89
* 1 10313
+ 10318 17
= 791 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10317 10324
imp 10325 89
= 7 10313
imp 10327 89
all 10328
imp 10329 89
+ 10318 5
= 791 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 10330 10336
imp 10337 89
imp 10338 109
imp 10326 10339
all 10340
* 400 791
s 10342
= 174 10343
imp 10344 89
all 10345
imp 10346 89
* 1 10343
+ 10348 17
= 824 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10347 10354
imp 10355 89
= 7 10343
imp 10357 89
all 10358
imp 10359 89
+ 10348 5
= 824 10361
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 10360 10366
imp 10367 89
imp 10368 109
imp 10356 10369
all 10370
all 10371
= 1262 563
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 561 10377
imp 10378 89
= 1262 718
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 717 10384
imp 10385 89
imp 10386 109
imp 10379 10387
all 10388
all 10389
all 10390
spec 731 300 2036
spec 10391 132 10392
spec 10372 17 10393
spec 10341 1 10394
spec 10311 5 10395
= 766 132
imp 10397 89
all 10398
imp 10399 89
= 663 300
imp 10401 89
all 10402
imp 10403 89
imp 10282 10309
imp 10404 10405
imp 784 9746
all 10407
spec 10408 17 2036
spec 10406 1 10409
mp 10400 10410 2036
mp 10236 10411 2036
mp 8746 10396 10412
mp 8929 10413 2036
subst 10282 1 5 10414 2036
mp 10267 2036 10415
intro 10416
gen 10417
mp 10238 10255 10418
intro 10419
dne 10420
intro 10421
intro 10422
intro 10423
gen 10424
gen 10425
gen 10426
gen 10427
gen 10428
gen 10429
gen 10430
mp 858 10221 10431
intro 10432
imp 465 258
imp 350 10434
all 10435
+ 300 17
+ 10437 1
= 10438 5
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
imp 10436 10443
imp 10444 89
imp 10445 89
imp 350 10446
imp 10447 89
imp 10448 89
all 10449
+ 613 117
+ 10451 1
= 10452 5
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 388 10457
imp 10458 89
imp 10459 89
imp 350 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
spec 398 118 2036
spec 10465 5 10466
imp 833 299
imp 1024 10468
all 10469
all 10470
imp 10471 89
imp 1094 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 800 751
imp 784 10481
all 10482
all 10483
imp 10484 89
all 10485
imp 5647 258
imp 350 10487
all 10488
= 1515 5
imp 10490 89
all 10491
imp 10492 89
imp 833 751
imp 1024 10494
all 10495
all 10496
imp 10497 89
all 10498
imp 10499 89
imp 10493 10500
imp 10489 10501
imp 350 10502
imp 9745 751
imp 612 10504
all 10505
all 10506
imp 10507 89
all 10508
imp 10509 89
imp 5753 10510
imp 388 10511
imp 350 10512
all 10513
= 1523 622
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
imp 619 10519
imp 10520 89
imp 10521 751
imp 612 10522
all 10523
all 10524
imp 10525 89
all 10526
imp 10527 89
imp 8796 10528
imp 388 10529
imp 350 10530
all 10531
all 10532
spec 764 132 2036
spec 10533 117 10534
spec 10514 17 10535
spec 10503 1 10536
mp 350 10537 2036
mp 10436 10538 2036
= 1357 10437
imp 10540 89
all 10541
imp 10542 89
= 1515 10451
imp 10544 89
all 10545
imp 10546 89
imp 10456 10493
imp 10547 10548
imp 113 5753
imp 4092 10550
all 10551
spec 130 132 2036
spec 10552 8066 10553
spec 10549 1 10554
= 8066 8066
spec 10541 5 2036
refl 8066
law 10558
mp 10556 10557 10559
intro 10560
mp 10543 10555 10561
mp 10442 10562 2036
mp 2847 10539 10563
= 2089 1198
imp 10565 89
all 10566
imp 10567 89
+ 1203 300
= 17 10569
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
imp 10568 10574
imp 10575 89
imp 9745 299
imp 1193 10577
all 10578
all 10579
imp 10580 89
imp 10576 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
s 5132
= 663 10590
imp 10591 89
all 10592
imp 10593 89
* 1 10590
+ 10595 132
= 5 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 10594 10601
imp 10602 89
= 132 9392
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
imp 9390 10608
imp 10609 89
= 117 9392
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 9390 10615
imp 10616 89
imp 10610 10617
imp 1024 10618
all 10619
all 10620
imp 10621 89
imp 10603 10622
imp 10623 89
imp 10624 89
all 10625
imp 5647 517
imp 350 10627
all 10628
= 8 613
imp 10630 89
all 10631
imp 10632 89
imp 10633 598
imp 350 10634
all 10635
* 890 132
s 10637
= 174 10638
imp 10639 89
all 10640
imp 10641 89
* 1 10638
+ 10643 17
= 5 10644
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 10642 10649
imp 10650 89
= 300 622
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 619 10656
imp 10657 89
imp 10658 636
imp 1193 10659
all 10660
all 10661
imp 10662 89
imp 10651 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 385 10668
imp 10636 10669
imp 594 10670
imp 385 469
imp 350 10672
all 10673
= 5 8922
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 8921 10679
imp 10680 89
= 613 793
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 790 10686
imp 10687 89
= 117 793
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 790 10693
imp 10694 89
imp 10688 10695
imp 612 10696
all 10697
all 10698
imp 10699 89
imp 10681 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 465 10705
imp 10674 10706
imp 461 10707
all 10708
spec 652 1 2036
spec 651 5 10710
spec 10709 117 10711
spec 10671 17 10712
mp 346 10713 2036
mp 10629 10714 2036
= 10452 17
imp 10716 89
all 10717
imp 10718 89
= 118 10451
imp 10720 89
all 10721
imp 10722 89
+ 620 132
= 133 10724
imp 10725 89
all 10726
imp 10727 89
+ 10724 1
= 10729 5
imp 10730 89
all 10731
imp 10732 89
imp 10733 736
imp 10728 10734
spec 2850 10437 2851
spec 10735 5 10736
+ 17 300
= 10738 10437
spec 10721 300 2036
spec 8018 300 8019
mp 10739 10740 10741
intro 10742
mp 10723 10737 10743
mp 10719 10744 2036
mp 122 10715 10745
= 3755 1311
imp 10747 89
all 10748
imp 10749 89
+ 1316 613
= 17 10751
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 10750 10756
imp 10757 89
imp 9768 299
imp 1305 10759
all 10760
all 10761
imp 10762 89
imp 10758 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
spec 10769 1 2036
imp 833 10617
imp 1024 10773
all 10774
all 10775
imp 10776 89
imp 10603 10777
imp 10778 89
spec 10584 17 2036
mp 10603 2036 2036
= 300 9672
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 9670 10786
imp 10787 89
= 132 9672
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 9670 10793
imp 10794 89
imp 10788 10795
imp 8792 10796
= 300 793
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 790 10802
imp 10803 89
imp 10688 10804
imp 1305 10805
all 10806
spec 10807 5 2036
spec 10797 1 10808
mp 1024 10809 2036
* 400 824
s 10811
= 7 10812
imp 10813 89
all 10814
imp 10815 89
* 1 10812
+ 10817 5
= 1262 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10816 10823
imp 10824 89
imp 10825 10788
imp 8792 10826
imp 9768 10688
imp 1305 10828
all 10829
spec 10830 5 2036
spec 10827 1 10831
mp 1024 10832 2036
mp 833 10833 2036
mp 10610 10810 10834
intro 10835
intro 10836
gen 10837
gen 10838
mp 10776 10781 10839
intro 10840
mp 10779 10780 10841
intro 10842
mp 10586 10772 10843
intro 10844
intro 10845
mp 10621 2036 2036
intro 10847
intro 10848
mp 10623 2036 10849
intro 10850
dne 10851
mp 10621 10846 10852
intro 10853
intro 10781
intro 10855
mp 10623 2036 10856
intro 10857
dne 10858
mp 10603 10854 10859
intro 10860
mp 10624 10861 2036
mp 10771 2036 10862
intro 10863
gen 10864
mp 10626 10746 10865
intro 10866
dne 10867
mp 10589 2036 10868
intro 10869
gen 10870
mp 10486 10564 10871
intro 10872
dne 10873
intro 10874
mp 10442 2036 2036
intro 10876
intro 10877
mp 10444 2036 10878
intro 10879
dne 10880
mp 10442 10875 10881
intro 10882
mp 10436 2036 2036
intro 10884
intro 10885
mp 10444 2036 10886
intro 10887
dne 10888
mp 10436 10883 10889
intro 10890
mp 10445 2036 2036
intro 10892
intro 10893
mp 10447 2036 10894
intro 10895
dne 10896
mp 10445 10891 10897
intro 10898
mp 350 2036 2036
intro 10900
intro 10901
mp 10447 2036 10902
intro 10903
dne 10904
mp 350 10899 10905
intro 10906
mp 10448 10907 2036
mp 10480 2036 10908
intro 10909
gen 10910
mp 10450 10467 10911
intro 10912
dne 10913
gen 10914
gen 10915
gen 10916
gen 10917
mp 817 10433 10918
intro 10919
= 174 132
imp 10921 89
all 10922
imp 10923 89
imp 800 10617
imp 10924 10925
all 10926
all 10927
imp 10928 89
all 10929
imp 10930 89
imp 385 10931
all 10932
= 25 17
imp 10934 89
all 10935
imp 10936 89
spec 10932 5 2036
spec 97 5 2036
mp 10937 10938 10939
intro 10940
= 174 662
imp 10942 89
all 10943
imp 10944 89
imp 10945 10925
all 10946
all 10947
imp 10948 89
all 10949
imp 10950 89
imp 524 10951
imp 10932 10952
all 10953
= 2 17
imp 10955 89
all 10956
imp 10957 89
imp 284 752
all 10959
all 10960
imp 10961 89
all 10962
imp 10963 89
imp 10958 10964
ind 10932
= 0 292
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 290 10971
imp 10972 89
imp 9399 10973
imp 284 10974
all 10975
all 10976
spec 10962 0 2036
= 174 17
imp 10979 89
all 10980
imp 10981 89
spec 186 5 2036
= 766 0
imp 10984 89
all 10985
imp 10986 89
imp 102 4285
imp 10987 10988
spec 8809 0 8810
spec 10989 5 10990
mp 284 10991 2036
mp 10958 10992 3659
mp 10982 10983 10993
intro 10994
dne 10995
intro 10996
intro 10997
gen 10998
gen 10999
mp 10977 10978 11000
intro 11001
intro 11002
mp 10965 10966 11003
mp 385 2036 2036
= 174 664
imp 11006 89
all 11007
imp 11008 89
imp 833 636
imp 11009 11010
all 11011
all 11012
imp 11013 89
all 11014
imp 11015 89
imp 9679 89
all 11017
imp 800 89
all 11019
imp 11020 89
= 824 292
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 290 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
all 11031
spec 437 300 2036
spec 11032 132 11033
spec 11021 5 11034
imp 9745 10695
imp 894 11036
all 11037
all 11038
imp 11039 89
all 11040
imp 11041 89
* 662 300
s 11043
= 174 11044
imp 11045 89
all 11046
imp 11047 89
* 1 11044
+ 11049 17
= 5 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11048 11055
imp 11056 89
imp 10804 10695
imp 784 11058
all 11059
all 11060
imp 11061 89
imp 11057 11062
imp 11063 89
imp 11064 89
all 11065
= 337 300
imp 11067 89
all 11068
imp 11069 89
imp 5647 1799
imp 350 11071
all 11072
* 664 613
s 11074
= 174 11075
imp 11076 89
all 11077
imp 11078 89
* 1 11075
+ 11080 17
= 5 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 11079 11086
imp 11087 89
= 613 826
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 823 11093
imp 11094 89
= 117 826
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 823 11100
imp 11101 89
imp 11095 11102
imp 1024 11103
all 11104
all 11105
imp 11106 89
imp 11088 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 5647 11112
imp 11073 11113
imp 11070 11114
= 337 613
imp 11116 89
all 11117
imp 11118 89
imp 385 3545
imp 350 11120
all 11121
= 5 10260
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 10259 11127
imp 11128 89
= 620 9738
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 9736 11134
imp 11135 89
= 117 9738
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 9736 11141
imp 11142 89
imp 11136 11143
imp 612 11144
all 11145
all 11146
imp 11147 89
imp 11129 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 10633 11153
imp 11122 11154
imp 11119 11155
all 11156
= 791 622
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
imp 619 11162
imp 11163 89
imp 11164 636
imp 612 11165
all 11166
all 11167
imp 11168 89
imp 608 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 385 11174
imp 601 11175
imp 594 11176
all 11177
all 11178
spec 652 5 2036
spec 11179 117 11180
spec 11157 17 11181
spec 11115 1 11182
mp 461 11183 2036
= 8 620
imp 11185 89
all 11186
imp 11187 89
imp 11188 1799
imp 350 11189
spec 11190 1 2036
mp 350 11191 2036
= 133 613
imp 11193 89
all 11194
imp 11195 89
= 25 300
imp 11197 89
all 11198
imp 11199 89
imp 2847 113
imp 11200 11201
spec 130 1 2036
spec 129 117 11203
spec 11202 300 11204
mp 465 11205 2036
mp 11196 11206 2036
mp 10633 11192 11207
intro 11208
intro 11209
gen 11210
mp 472 11184 11211
= 2246 132
imp 11213 89
all 11214
imp 11215 89
imp 8796 113
imp 9885 11217
spec 129 613 11203
spec 11218 117 11219
* 662 620
s 11221
= 7 11222
imp 11223 89
all 11224
imp 11225 89
* 1 11222
+ 11227 5
= 791 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11226 11233
imp 11234 89
= 8 791
imp 11236 89
all 11237
imp 11238 89
imp 11235 11239
= 8 824
imp 11241 89
all 11242
imp 11243 89
imp 833 11244
all 11245
= 8 1262
imp 11247 89
all 11248
imp 11249 89
imp 10248 11250
all 11251
all 11252
spec 657 613 2036
spec 11253 300 11254
spec 11246 17 11255
spec 11240 1 11256
mp 9679 11257 2036
mp 11188 11220 11258
mp 11216 11259 2036
mp 465 11212 11260
imp 9768 11102
imp 2943 11262
all 11263
all 11264
imp 11265 89
all 11266
imp 11267 89
spec 11266 1 2036
= 5 300
imp 11270 89
= 766 620
imp 11272 89
all 11273
imp 11274 89
= 613 10361
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 10360 11280
imp 11281 89
= 132 10361
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 10360 11287
imp 11288 89
imp 11282 11289
imp 11275 11290
= 300 9738
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 9736 11296
imp 11297 89
imp 11136 11298
imp 1193 11299
all 11300
spec 11301 5 2036
spec 11291 1 11302
mp 784 11303 2036
* 400 1262
s 11305
= 7 11306
imp 11307 89
all 11308
imp 11309 89
* 1 11306
+ 11311 5
= 1523 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 11310 11317
imp 11318 89
imp 11319 11282
imp 11275 11320
imp 9792 11136
imp 1193 11322
all 11323
spec 11324 5 2036
spec 11321 1 11325
mp 784 11326 2036
mp 9745 11327 2036
mp 10804 11304 11328
intro 11329
= 25 613
imp 11331 89
all 11332
imp 11333 89
spec 9888 300 9889
spec 5104 300 5105
mp 894 11336 2036
mp 11334 11335 11337
mp 11271 11338 2036
mp 784 11330 11339
mp 10695 2036 11340
intro 11341
* 6 791
s 11343
= 174 11344
imp 11345 89
all 11346
imp 11347 89
* 1 11344
+ 11349 17
= 132 11350
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 11348 11355
imp 11356 89
subst 1885 5 300 2036 2767
* 890 824
s 11359
= 7 11360
imp 11361 89
all 11362
imp 11363 89
* 1 11360
+ 11365 5
= 1262 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11364 11371
imp 11372 89
* 1309 791
s 11374
= 7 11375
imp 11376 89
all 11377
imp 11378 89
* 1 11375
+ 11380 5
= 132 11381
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 11379 11386
imp 11387 89
= 663 11360
imp 11389 89
all 11390
imp 11391 89
+ 11365 132
= 1262 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11392 11398
imp 11399 89
* 1309 1262
s 11401
= 2089 11402
imp 11403 89
all 11404
imp 11405 89
* 1 11402
+ 11407 300
= 1523 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
imp 11406 11413
imp 11414 89
= 7 11402
imp 11416 89
all 11417
imp 11418 89
+ 11407 5
= 1523 11420
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 11419 11425
imp 11426 89
imp 11427 5648
imp 11415 11428
* 3097 1523
s 11430
= 174 11431
imp 11432 89
all 11433
imp 11434 89
* 1 11431
+ 11436 17
= 2252 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 11435 11442
imp 11443 89
= 7 11431
imp 11445 89
all 11446
imp 11447 89
+ 11436 5
= 2252 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11448 11454
imp 11455 89
imp 11456 109
imp 11444 11457
all 11458
* 400 2252
s 11460
= 174 11461
imp 11462 89
all 11463
imp 11464 89
* 1 11461
+ 11466 17
= 2414 11467
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 11465 11472
imp 11473 89
= 7 11461
imp 11475 89
all 11476
imp 11477 89
+ 11466 5
= 2414 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11478 11484
imp 11485 89
imp 11486 109
imp 11474 11487
all 11488
all 11489
= 2487 563
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 561 11495
imp 11496 89
= 2487 718
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 717 11502
imp 11503 89
imp 11504 109
imp 11497 11505
all 11506
all 11507
all 11508
spec 731 824 2036
spec 11509 791 11510
spec 11490 300 11511
spec 11459 117 11512
spec 11429 1 11513
mp 11400 11514 2036
mp 11373 11515 2036
subst 11388 117 1 11516 2036
intro 11517
* 6 1262
s 11519
= 174 11520
imp 11521 89
all 11522
imp 11523 89
* 1 11520
+ 11525 17
= 1523 11526
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 11524 11531
imp 11532 89
refl 300
law 11534
subst 3546 300 5 11358 11535
subst 11533 5 300 11536 2036
mp 11373 11518 11537
subst 11357 300 5 11358 11538
mp 10695 2036 11539
intro 11540
mp 11271 11342 11541
intro 11542
dne 11543
intro 11544
intro 11545
gen 11546
gen 11547
mp 11039 11269 11548
intro 11549
intro 11550
mp 11061 2036 2036
intro 11552
intro 11553
mp 11063 2036 11554
intro 11555
dne 11556
mp 11061 11551 11557
intro 11558
mp 11057 2036 2036
intro 11560
intro 11561
mp 11063 2036 11562
intro 11563
dne 11564
mp 11057 11559 11565
intro 11566
mp 11064 11567 2036
mp 11268 2036 11568
intro 11569
gen 11570
mp 11066 11261 11571
intro 11572
dne 11573
mp 11042 2036 11574
intro 11575
gen 11576
mp 11018 11035 11577
intro 11578
dne 11579
mp 11016 2036 11580
intro 11581
gen 11582
mp 10930 11005 11583
intro 11584
dne 11585
intro 11586
= 25 173
imp 11588 89
all 11589
imp 11590 89
imp 191 113
imp 11591 11592
spec 129 198 11203
spec 11593 17 11594
spec 107 1 2036
mp 107 11595 11596
mp 524 11597 2036
mp 385 11587 11598
intro 11599
intro 11600
gen 11601
mp 10954 11004 11602
mp 10933 10941 11603
intro 11604
intro 11605
intro 11606
gen 11607
gen 11608
gen 11609
gen 11610
mp 765 10920 11611
intro 11612
+ 571 5
= 11614 300
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 717 11619
imp 11620 89
+ 571 17
= 11622 300
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 561 11627
imp 11628 89
= 766 11044
imp 11630 89
all 11631
imp 11632 89
* 11044 1
+ 11634 117
= 11635 613
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
imp 11633 11640
imp 11641 89
= 7 11044
imp 11643 89
all 11644
imp 11645 89
+ 11634 5
= 11647 613
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
imp 11646 11652
imp 11653 89
imp 11654 2747
imp 11642 11655
* 11075 1
+ 11657 17
= 11658 620
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11079 11663
imp 11664 89
= 7 11075
imp 11666 89
all 11667
imp 11668 89
+ 11657 5
= 11670 620
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 11669 11675
imp 11676 89
imp 11677 109
imp 11665 11678
all 11679
= 688 791
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
imp 687 11685
imp 11686 89
= 406 791
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 404 11692
imp 11693 89
imp 11694 109
imp 11687 11695
all 11696
all 11697
spec 707 132 2036
spec 11698 285 11699
spec 11680 5 11700
spec 11656 1 11701
+ 11049 5
= 613 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11646 11708
imp 11709 89
imp 11710 11654
* 615 1
+ 11712 5
= 11713 620
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 619 11718
imp 11719 89
imp 629 11720
all 11721
= 791 292
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 290 11727
imp 11728 89
= 420 791
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
imp 290 11734
imp 11735 89
imp 11729 11736
all 11737
all 11738
spec 712 132 2036
spec 11739 117 11740
spec 11722 17 11741
spec 11711 5 11742
mp 570 11743 2036
mp 11629 11702 11744
spec 11711 1 11742
mp 725 11746 2036
mp 11621 11745 11747
intro 11748
intro 11749
gen 11750
gen 11751
gen 11752
gen 11753
gen 11754
mp 732 11613 11755
intro 11756
mp 290 2036 2036
intro 11758
intro 11759
mp 298 2036 11760
intro 11761
dne 11762
mp 290 2036 11763
mp 296 2036 2036
intro 11765
intro 11766
mp 298 2036 11767
intro 11768
dne 11769
spec 11624 1 2036
* 529 5
+ 11772 17
= 11773 1
subst 1800 132 292 2036 3645
= 11773 42
= 571 562
spec 66 286 2036
spec 11777 1 11778
refl 420
law 11780
subst 11776 419 291 11779 11781
subst 11774 292 132 11775 11782
mp 421 11771 11783
intro 11784
mp 11626 2036 11785
intro 11786
gen 11787
mp 295 11770 11788
intro 11789
dne 11790
mp 424 11764 11791
intro 11792
intro 11793
gen 11794
gen 11795
gen 11796
gen 11797
mp 713 11757 11798
intro 11799
imp 674 89
all 11801
+ 669 17
= 670 11803
= 5384 8017
= 132 117
imp 11805 11806
= 7996 13
= 300 5
imp 11808 11809
all 11810
spec 46 117 2036
spec 11811 17 11812
spec 11807 669 11813
+ 8605 132
= 11815 1
= 613 1
* 664 1
+ 11818 117
+ 8605 117
= 11819 11820
= 766 664
imp 11822 89
all 11823
imp 11824 89
= 663 890
imp 11826 89
all 11827
imp 11828 89
+ 1044 117
= 11830 613
+ 11818 132
= 11832 613
imp 11833 209
imp 11831 11834
imp 11829 11835
= 2089 1309
imp 11837 89
all 11838
imp 11839 89
+ 1197 132
= 11841 620
* 890 1
+ 11843 300
= 11844 620
imp 11845 209
imp 11842 11846
imp 11840 11847
all 11848
= 3755 3097
imp 11850 89
all 11851
imp 11852 89
+ 1310 300
= 11854 791
* 1309 1
+ 11856 17
= 11857 791
imp 11858 209
imp 11855 11859
imp 11853 11860
all 11861
all 11862
= 663 4006
imp 11864 89
all 11865
imp 11866 89
+ 3098 117
= 11868 824
* 3097 1
+ 11870 17
= 11871 824
imp 11872 209
imp 11869 11873
imp 11867 11874
all 11875
all 11876
all 11877
= 670 1262
= 673 1262
imp 11880 209
imp 11879 11881
imp 668 11882
all 11883
all 11884
all 11885
all 11886
spec 682 300 2036
spec 11887 132 11888
spec 11878 17 11889
spec 11863 117 11890
spec 11849 1 11891
spec 11836 5 11892
mp 11825 11893 2036
mp 674 11894 2036
mp 671 11895 2036
mp 113 2751 11896
= 2089 890
imp 11898 89
all 11899
imp 11900 89
= 11815 613
= 11819 613
imp 11903 385
imp 11902 11904
imp 11901 11905
= 3755 1309
imp 11907 89
all 11908
imp 11909 89
+ 1197 300
= 11911 620
+ 11843 132
= 11913 620
imp 11914 209
imp 11912 11915
imp 11910 11916
all 11917
= 5448 3097
imp 11919 89
all 11920
imp 11921 89
+ 1310 613
= 11923 791
imp 11924 11859
imp 11922 11925
all 11926
all 11927
spec 11878 117 11889
spec 11928 17 11929
spec 11918 5 11930
spec 11906 1 11931
mp 668 11932 2036
mp 671 11933 2036
mp 674 11934 2036
mp 209 11897 11935
subst 1885 5 1 11936 2767
subst 2684 1 5 11937 2686
refl 11803
law 11939
subst 11821 5 1 11938 11940
= 1 11830
refl 673
law 11943
subst 11942 673 300 2036 11944
subst 11817 673 11803 11941 11945
subst 11816 300 11803 11946 2036
mp 11804 11814 11947
mp 8483 2036 11948
intro 11949
gen 11950
mp 11802 2036 11951
intro 11952
dne 11953
mp 37 2036 11954
intro 11955
gen 11956
mp 691 2036 11957
intro 11958
dne 11959
intro 11960
mp 699 2036 2036
intro 11962
intro 11963
mp 701 2036 11964
intro 11965
dne 11966
mp 699 11961 11967
intro 11968
mp 404 2036 2036
intro 11970
intro 11971
mp 701 2036 11972
intro 11973
dne 11974
mp 404 11969 11975
intro 11976
mp 702 11977 2036
intro 11978
mp 692 2036 2036
intro 11980
intro 11981
mp 694 2036 11982
intro 11983
dne 11984
mp 692 11979 11985
intro 11986
mp 687 2036 2036
intro 11988
intro 11989
mp 694 2036 11990
intro 11991
dne 11992
mp 687 11987 11993
intro 11994
mp 695 11995 2036
intro 11996
intro 11997
gen 11998
gen 11999
gen 12000
gen 12001
mp 708 11800 12002
intro 12003
s 11815
+ 12005 1
= 12006 11815
imp 12007 89
all 12008
imp 12009 89
spec 186 670 2036
+ 11830 1
= 12012 11815
imp 12013 89
all 12014
imp 12015 89
= 12006 11830
imp 12017 89
all 12018
imp 12019 89
+ 8967 300
s 12021
+ 12022 1
+ 5439 132
= 12023 12024
imp 12025 89
all 12026
imp 12027 89
+ 12024 1
= 12029 5
imp 12030 89
all 12031
imp 12032 89
= 12023 5
imp 12034 89
all 12035
imp 12036 89
imp 12033 12037
imp 12028 12038
* 1309 132
+ 12040 613
s 12041
+ 12042 1
= 12043 17
imp 12044 89
all 12045
imp 12046 89
= 12043 5
imp 12048 89
all 12049
imp 12050 89
imp 113 12051
imp 12047 12052
all 12053
s 670
spec 130 12055 2036
spec 12054 673 12056
spec 12039 670 12057
+ 8605 664
+ 12059 1
= 12060 11830
imp 12061 89
all 12062
imp 12063 89
= 12006 12059
imp 12065 89
all 12066
imp 12067 89
+ 8967 890
= 12023 12069
imp 12070 89
all 12071
imp 12072 89
+ 12069 1
= 12074 5
imp 12075 89
all 12076
imp 12077 89
imp 12078 12037
imp 12073 12079
+ 669 662
spec 12054 12081 12056
spec 12080 673 12082
+ 8605 662
+ 12084 1
= 12085 12059
imp 12086 89
all 12087
imp 12088 89
= 12006 12084
imp 12090 89
all 12091
imp 12092 89
+ 8967 664
= 12023 12094
imp 12095 89
all 12096
imp 12097 89
+ 12094 1
= 12099 5
imp 12100 89
all 12101
imp 12102 89
imp 12103 12037
imp 12098 12104
+ 669 400
spec 12054 12106 12056
spec 12105 12081 12107
= 12055 12106
= 12005 1
imp 12110 12037
spec 115 12055 2036
spec 12111 12106 12112
= 1 12084
addS 669 117
law 12115
refl 12106
law 12117
subst 12114 12106 12055 12116 12118
mp 12109 12113 12119
mp 12093 12108 12120
+ 8605 1
= 12122 8605
imp 12123 89
all 12124
imp 12125 89
+ 8967 1
= 12127 8967
imp 12128 89
all 12129
imp 12130 89
= 2089 5
imp 12132 89
all 12133
imp 12134 89
+ 8967 5
= 12099 12136
imp 12137 89
all 12138
imp 12139 89
imp 12135 12140
imp 12131 12141
+ 12040 1
= 12143 12040
imp 12144 89
all 12145
imp 12146 89
+ 12040 17
+ 12148 1
+ 12040 5
= 12149 12150
imp 12151 89
all 12152
imp 12153 89
imp 113 12154
imp 12147 12155
all 12156
+ 10061 1
= 12158 117
imp 12159 89
all 12160
imp 12161 89
+ 10061 17
+ 12163 1
= 12164 140
imp 12165 89
all 12166
imp 12167 89
imp 113 12168
imp 12162 12169
all 12170
all 12171
spec 149 669 2036
spec 12172 669 12173
spec 12157 400 12174
spec 12142 662 12175
spec 97 669 2036
mp 12126 12176 12177
mp 668 12178 2036
mp 12089 12121 12179
mp 12068 12083 12180
+ 1044 1
= 12182 11830
imp 12183 89
all 12184
imp 12185 89
= 12060 1044
imp 12187 89
all 12188
imp 12189 89
= 12074 5439
imp 12191 89
all 12192
imp 12193 89
= 5440 5
imp 12195 89
all 12196
imp 12197 89
imp 12198 12078
imp 12194 12199
+ 12040 1309
+ 12201 1
= 12202 17
imp 12203 89
all 12204
imp 12205 89
= 12202 5
imp 12207 89
all 12208
imp 12209 89
imp 113 12210
imp 12206 12211
all 12212
spec 130 12081 2036
spec 12213 672 12214
spec 12200 673 12215
* 664 173
+ 12217 1
= 12218 1044
imp 12219 89
all 12220
imp 12221 89
= 12060 12217
imp 12223 89
all 12224
imp 12225 89
* 890 400
= 12074 12227
imp 12228 89
all 12229
imp 12230 89
+ 12227 1
= 12232 5
imp 12233 89
all 12234
imp 12235 89
imp 12236 12078
imp 12231 12237
* 662 6
spec 12213 12239 12214
spec 12238 672 12240
= 12081 12239
= 12059 1
imp 12243 12078
spec 115 12081 2036
spec 12244 12239 12245
= 1 12217
mulS 662 5
law 12248
refl 12239
law 12250
subst 12247 12239 12081 12249 12251
mp 12242 12246 12252
mp 12226 12241 12253
= 12232 1197
imp 12255 89
all 12256
imp 12257 89
imp 4285 12258
imp 8966 12259
= 5448 1309
imp 12261 89
all 12262
imp 12263 89
= 5454 1310
imp 12265 89
all 12266
imp 12267 89
imp 113 12268
imp 12264 12269
all 12270
= 9960 117
imp 12272 89
all 12273
imp 12274 89
* 3097 17
+ 12276 1
= 12277 153
imp 12278 89
all 12279
imp 12280 89
imp 113 12281
imp 12275 12282
all 12283
all 12284
spec 162 662 2036
spec 12285 662 12286
spec 12271 6 12287
spec 12260 1 12288
mp 8962 12289 9000
mp 191 12290 2036
mp 12222 12254 12291
mp 12190 12216 12292
= 673 673
spec 12184 17 2036
mp 12294 12295 11944
intro 12296
mp 12186 12293 12297
mp 12064 12181 12298
mp 12020 12058 12299
= 673 670
= 11830 1
imp 12302 12033
spec 115 673 2036
spec 12303 670 12304
= 1 11815
refl 670
law 12307
subst 12306 670 300 2036 12308
subst 12302 300 670 12309 2036
mp 12301 12305 12310
mp 12016 12300 12311
mp 12010 12011 12312
intro 12313
imp 209 89
spec 660 1 2036
spec 659 5 12316
mp 12315 12317 2036
mp 191 12314 12318
intro 12319
dne 12320
intro 12321
intro 12322
intro 12323
gen 12324
gen 12325
gen 12326
gen 12327
gen 12328
gen 12329
mp 683 12004 12330
intro 12331
imp 2684 89
spec 215 1 2036
spec 214 5 12334
imp 389 385
spec 211 5 2036
spec 12336 1 12337
mp 205 12338 2036
mp 209 12335 12339
imp 2747 126
spec 115 5 2036
spec 12341 1 12342
subst 2684 1 5 2036 2686
mp 109 12343 12344
mp 113 2036 12345
intro 12346
mp 12333 12340 12347
intro 12348
gen 12349
gen 12350
mp 661 12332 12351
intro 12352
+ 5 291
= 12354 132
spec 11198 291 2036
* 5 529
+ 17 12357
= 12358 1
= 25 42
spec 15 5 2036
spec 12360 291 12361
subst 12359 292 132 11775 12362
mp 12355 12356 12363
intro 12364
mp 11200 2036 12365
intro 12366
gen 12367
mp 295 11770 12368
intro 12369
dne 12370
intro 12371
gen 12372
gen 12373
gen 12374
gen 12375
mp 658 12353 12376
intro 12377
* 6 300
s 12379
* 12380 1
* 11044 17
s 12382
= 12381 12383
imp 12384 89
all 12385
imp 12386 89
imp 5092 12387
all 12388
imp 12389 89
all 12390
imp 209 469
imp 350 12392
all 12393
* 6 613
s 12395
* 12396 1
* 9666 17
s 12398
= 12397 12399
imp 12400 89
all 12401
imp 12402 89
imp 524 12403
all 12404
imp 12405 89
all 12406
imp 12407 89
imp 12394 12408
imp 461 12409
spec 543 17 2036
spec 12410 5 12411
mp 594 12412 2036
mp 601 12413 2036
+ 11049 117
= 5 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 11633 12420
imp 12421 89
imp 800 10695
imp 784 12423
all 12424
all 12425
imp 12426 89
imp 12422 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
s 11772
* 528 300
+ 12434 17
* 12433 12435
+ 300 12436
= 12437 563
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 561 12442
imp 12443 89
* 11075 117
s 12445
* 11074 620
+ 12447 132
* 12446 12448
+ 620 12449
= 12450 622
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 619 12455
imp 12456 89
imp 629 12457
imp 612 12458
all 12459
all 12460
imp 12461 89
imp 12444 12462
imp 12463 89
s 419
* 285 132
+ 12466 5
* 12465 12467
+ 132 12468
spec 12430 12469 2036
= 25 528
imp 12471 89
all 12472
imp 12473 89
imp 126 5103
spec 180 5 2036
spec 12475 285 12476
= 133 528
imp 12478 89
all 12479
imp 12480 89
imp 2847 126
imp 5858 12482
imp 113 736
imp 1342 12484
all 12485
spec 130 5 2036
spec 12486 117 12487
spec 12483 285 12488
mp 5643 12489 2036
+ 9564 1
= 12491 528
imp 12492 89
all 12493
imp 12494 89
= 133 9564
imp 12496 89
all 12497
imp 12498 89
* 51 300
= 1357 12500
imp 12501 89
all 12502
imp 12503 89
+ 12500 1
= 12505 5
imp 12506 89
all 12507
imp 12508 89
imp 12509 2847
imp 12504 12510
imp 113 10493
imp 4039 12512
all 12513
spec 130 117 2036
spec 12514 4507 12515
spec 12511 285 12516
= 117 4507
imp 5648 2847
spec 115 117 2036
spec 12519 4507 12520
= 1 9564
spec 56 117 2036
refl 4507
law 12524
subst 12522 4507 117 12523 12525
mp 12518 12521 12526
mp 12499 12517 12527
= 133 132
imp 12529 89
all 12530
imp 12531 89
= 337 400
imp 12533 89
all 12534
imp 12535 89
= 337 662
imp 12537 89
all 12538
imp 12539 89
= 12505 669
imp 12541 89
all 12542
imp 12543 89
imp 2847 12544
imp 12540 12545
= 337 664
imp 12547 89
all 12548
imp 12549 89
+ 4430 1
= 12551 1044
imp 12552 89
all 12553
imp 12554 89
imp 113 12555
imp 12550 12556
all 12557
= 12551 153
imp 12559 89
all 12560
imp 12561 89
imp 113 12562
imp 594 12563
all 12564
all 12565
spec 162 51 2036
spec 12566 173 12567
spec 12558 117 12568
spec 12546 117 12569
spec 341 17 2036
mp 12536 12570 12571
spec 97 117 2036
mp 12532 12572 12573
mp 12495 12528 12574
mp 12481 12490 12575
mp 12474 12477 12576
mp 561 2036 12577
* 1 12467
+ 12579 132
* 12580 286
+ 12581 5
= 12469 12582
spec 12439 12580 2036
s 571
* 12585 12435
+ 300 12586
* 1 12435
+ 12588 300
* 12589 529
+ 12590 17
= 12587 12591
s 11634
* 11043 613
+ 12594 5
* 12593 12595
+ 613 12596
* 1 12595
+ 12598 613
* 12599 11044
+ 12600 5
= 12597 12601
all 12602
s 11657
* 11074 17
+ 12605 5
* 12604 12606
+ 17 12607
* 1 12606
+ 12609 17
* 12610 11075
+ 12611 5
= 12608 12612
all 12613
all 12614
spec 556 285 2036
spec 12615 132 12616
spec 12603 5 12617
spec 12592 1 12618
mp 12583 12584 12619
intro 12620
mp 12441 12578 12621
intro 12622
mp 12444 2036 12623
= 11712 12449
imp 12625 89
all 12626
imp 12627 89
* 10223 1
= 12629 5
imp 12630 89
all 12631
imp 12632 89
+ 791 5
= 12634 10260
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 10259 12639
imp 12640 89
imp 12633 12641
imp 10267 12642
+ 12594 117
* 12383 12644
= 174 10269
imp 12646 89
all 12647
imp 12648 89
+ 10274 17
= 824 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12649 12655
imp 12656 89
* 10269 1
= 12658 5
imp 12659 89
all 12660
imp 12661 89
+ 824 5
= 12663 12650
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 12649 12668
imp 12669 89
imp 12662 12670
imp 12657 12671
all 12672
= 174 10812
imp 12674 89
all 12675
imp 12676 89
+ 10817 17
= 1262 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12677 12683
imp 12684 89
* 10812 1
= 12686 5
imp 12687 89
all 12688
imp 12689 89
+ 1262 5
= 12691 12678
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 12677 12696
imp 12697 89
imp 12690 12698
imp 12685 12699
all 12700
all 12701
= 1523 563
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 561 12707
imp 12708 89
+ 1523 5
= 12710 563
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 561 12715
imp 12716 89
imp 575 12717
imp 12709 12718
all 12719
all 12720
all 12721
spec 589 613 2036
spec 12722 300 12723
spec 12702 5 12724
spec 12673 1 12725
spec 12643 12645 12726
mp 629 12727 2036
= 11712 12446
imp 12729 89
all 12730
imp 12731 89
* 890 620
s 12733
* 12734 132
s 12735
= 12629 12736
imp 12737 89
all 12738
imp 12739 89
* 12736 5
= 12629 12741
imp 12742 89
all 12743
imp 12744 89
imp 12740 12745
= 12658 17
imp 12747 89
all 12748
imp 12749 89
= 12658 69
imp 12751 89
all 12752
imp 12753 89
imp 12750 12754
all 12755
spec 370 12380 2036
spec 12756 12383 12757
spec 12746 12644 12758
= 7 613
imp 12760 89
all 12761
imp 12762 89
* 6 620
s 12764
* 12765 1
= 12766 12736
imp 12767 89
all 12768
imp 12769 89
imp 12763 12770
spec 12771 5 2036
mp 612 12772 2036
mp 12732 12759 12773
mp 12628 12728 12774
intro 12775
intro 12776
gen 12777
gen 12778
mp 12461 12624 12779
intro 12780
mp 12464 12470 12781
intro 12782
mp 12432 2036 12783
intro 12784
gen 12785
mp 12391 12414 12786
intro 12787
dne 12788
intro 12789
intro 12790
intro 12791
gen 12792
gen 12793
gen 12794
gen 12795
mp 653 12378 12796
intro 12797
mp 561 2036 2036
intro 12799
intro 12800
mp 569 2036 12801
intro 12802
dne 12803
mp 561 2036 12804
mp 567 2036 2036
intro 12806
intro 12807
mp 569 2036 12808
intro 12809
dne 12810
+ 613 17
= 12812 12415
imp 12813 89
all 12814
imp 12815 89
= 11634 17
imp 12817 89
all 12818
+ 620 117
+ 11080 132
= 12820 12821
imp 12822 89
all 12823
imp 12824 89
* 8 11044
+ 12826 117
= 12812 12827
spec 12823 8 2036
* 18 11075
+ 12830 132
= 8017 12831
* 5 11044
+ 12833 117
refl 613
law 12835
subst 3565 613 12834 2036 12836
* 17 11075
+ 12838 132
+ 12839 1
= 12840 12831
* 11075 5
= 1 12842
refl 11634
law 12844
subst 12843 11634 17 2036 12845
subst 1697 17 11634 12846 2715
+ 12839 12842
= 12848 1
* 1 7147
* 5 7147
+ 301 117
+ 12851 12852
+ 5 12853
+ 2998 12854
+ 12850 12855
+ 1 12856
= 1 12831
= 12831 1
+ 12851 301
+ 5 12860
+ 2998 12861
+ 12850 12862
+ 1 12863
+ 12864 117
* 300 613
* 5 12866
* 17 12866
+ 12868 8484
+ 17 12869
+ 951 12870
+ 12867 12871
+ 5 12872
+ 12873 132
= 12874 1
+ 12863 117
+ 1 12876
+ 12872 132
+ 5 12878
= 12879 8
= 12878 1
+ 12862 117
+ 12850 12882
+ 12871 132
+ 12867 12884
+ 12867 1
= 12885 12886
= 12884 1
+ 12861 117
+ 2998 12889
+ 12870 132
+ 951 12891
+ 951 1
= 12892 12893
= 12891 1
+ 12860 117
+ 5 12896
+ 12869 132
+ 17 12898
= 12899 25
+ 12869 1
+ 8484 1
+ 12868 12902
= 12901 12903
* 613 620
* 117 12905
+ 12906 5
+ 12907 1
+ 12906 8
= 12908 12909
all 12910
spec 23 12851 2036
spec 12911 301 12912
spec 12904 117 12913
refl 12897
law 12915
subst 12900 12896 12853 12914 12916
+ 12870 1
+ 17 12901
= 12918 12919
+ 117 8
= 164 12921
all 12922
spec 23 5 2036
spec 12923 12860 12924
spec 12920 117 12925
subst 12895 12897 12854 12917 12926
refl 12890
law 12928
subst 12894 12889 12854 12927 12929
+ 12871 1
+ 951 12918
= 12931 12932
+ 6585 5
+ 12934 1
+ 6585 8
= 12935 12936
all 12937
spec 23 2998 2036
spec 12938 12861 12939
spec 12933 117 12940
subst 12888 12890 12855 12930 12941
refl 12883
law 12943
subst 12887 12882 12855 12942 12944
+ 12872 1
+ 12867 12931
= 12946 12947
* 17 12905
+ 12949 5
+ 12950 1
+ 12949 8
= 12951 12952
all 12953
spec 23 12850 2036
spec 12954 12862 12955
spec 12948 117 12956
subst 12881 12883 12856 12945 12957
refl 12877
law 12959
subst 12880 12876 12856 12958 12960
+ 12873 1
+ 5 12946
= 12962 12963
spec 23 1 2036
spec 22 12863 12965
spec 12964 117 12966
subst 12875 12877 12857 12961 12967
= 12831 5384
= 12830 1
+ 7147 300
+ 51 12971
* 13 12972
+ 5 17
+ 12866 613
+ 51 12975
* 12974 12976
= 12977 1
+ 12850 2998
+ 1 12979
+ 12980 12861
+ 12867 951
+ 5 12982
+ 12983 12870
= 12984 1
+ 12979 12861
+ 1 12986
+ 12982 12870
+ 5 12988
= 12989 8
+ 12982 1
+ 12867 12893
= 12991 12992
spec 12954 2998 12955
spec 12993 12861 12994
refl 12987
law 12996
subst 12990 12986 12863 12995 12997
+ 12983 1
+ 5 12991
= 12999 13000
spec 22 12979 12965
spec 13001 12861 13002
subst 12985 12987 12864 12998 13003
* 1 12972
* 5 12972
+ 13005 13006
* 5 12976
* 17 12976
+ 13008 13009
= 13010 1
+ 12980 13006
+ 12983 13009
= 13013 12999
= 13009 1
* 5 51
* 5 12971
+ 13016 13017
* 17 51
* 17 12975
+ 13019 13020
= 13021 1
+ 5 13017
+ 17 13020
= 13024 25
+ 12866 1
* 17 13026
+ 12868 70
= 13027 13028
* 117 8
+ 153 359
= 13030 13031
all 13032
spec 74 5 2036
spec 13033 7147 13034
spec 13029 300 13035
refl 13023
law 13037
subst 13025 13017 12860 13036 13038
+ 1 13020
= 13021 13040
refl 13018
law 13042
subst 13041 13016 5 7746 13043
subst 13022 13023 12861 13039 13044
* 17 337
+ 13019 70
= 13046 13047
spec 13033 51 13034
spec 13048 12971 13049
subst 13015 13018 12861 13045 13050
refl 13012
law 13052
subst 13014 13006 12861 13051 13053
+ 1 13009
= 13010 13055
= 13008 1
* 1 12971
+ 52 13058
* 5 12975
+ 13016 13060
= 13061 1
+ 1 13058
+ 5 13060
= 13064 8
* 5 13026
+ 12867 59
= 13066 13067
spec 74 1 2036
spec 73 7147 13069
spec 13068 300 13070
refl 13063
law 13072
subst 13065 13058 12979 13071 13073
+ 1 13060
= 13061 13075
refl 13059
law 13077
subst 13076 52 1 2700 13078
subst 13062 13063 12980 13074 13079
* 5 337
+ 13016 59
= 13081 13082
spec 73 51 13069
spec 13083 12971 13084
subst 13057 13059 12980 13080 13085
refl 13007
law 13087
subst 13056 13005 12980 13086 13088
subst 13011 13012 12981 13054 13089
* 12974 1
+ 59 70
= 13091 13092
spec 80 1 2036
spec 79 5 13094
spec 13093 12972 13095
subst 12978 13007 12981 13090 13096
subst 12978 12981 12864 13004 13097
* 13 11044
* 12974 11075
= 13100 13091
= 11075 1
+ 12971 51
+ 12975 51
= 13104 1
+ 51 300
+ 7147 13106
+ 12866 337
+ 51 13026
= 13108 13109
+ 12905 8
+ 12905 1
+ 5 13112
= 13111 13113
all 13114
spec 34 7147 2036
spec 13115 51 13116
spec 13110 300 13117
+ 7147 8056
+ 613 51
+ 12866 13120
= 13121 13026
+ 1 613
= 1515 13123
spec 15 300 2036
spec 13124 51 13125
refl 13119
law 13127
subst 13122 8056 13106 13126 13128
+ 12975 1
+ 12866 1515
= 13130 13131
+ 12905 5
+ 13133 1
= 13134 13111
all 13135
spec 23 7147 2036
spec 13136 300 13137
spec 13132 51 13138
subst 13105 13119 13107 13129 13139
subst 13105 13107 12972 13118 13140
s 12971
= 1 13104
+ 12971 0
s 13144
+ 12975 0
s 13146
= 13147 198
add0 12971
law 13149
refl 13145
law 13151
subst 13148 13144 12971 13150 13152
addS 12971 0
law 13154
subst 13105 13145 13142 13153 13155
refl 13103
law 13157
subst 13143 13103 13142 13156 13158
= 11075 198
= 11074 1
* 5350 300
* 13106 613
= 13163 1
+ 300 7147
spec 13124 7147 13125
+ 12500 7147
* 51 613
+ 13168 12866
+ 1 12866
= 13169 13170
spec 56 300 2036
refl 13167
law 13173
subst 13171 12500 300 13172 13174
* 13106 1
+ 55 1296
= 13176 13177
spec 5376 132 5377
spec 13178 300 13179
subst 13164 13167 13165 13175 13180
subst 13164 13165 12971 13166 13181
= 11074 4771
= 664 1
= 1 8056
= 8056 1
= 7671 198
add0 132
law 13188
refl 5394
law 13190
subst 13187 5393 132 13189 13191
addS 132 0
law 13193
subst 13186 5394 662 13192 13194
refl 5388
law 13196
subst 13185 5388 662 13195 13197
subst 13184 5388 5350 8059 13198
refl 11043
law 13200
subst 13183 662 5350 13199 13201
subst 13161 13162 12971 13182 13202
refl 11044
law 13204
subst 13160 11043 12971 13203 13205
subst 13102 13142 13103 13159 13206
subst 13102 13103 12972 13141 13207
refl 13099
law 13209
subst 13101 11044 12972 13208 13210
= 12830 11080
spec 12360 1 12361
refl 12826
law 13214
subst 13212 8 13 13213 13215
subst 12970 13099 12973 13211 13216
subst 12970 12973 12864 13098 13217
refl 12827
law 13219
subst 12969 12826 12864 13218 13220
subst 12859 12865 12857 12968 13221
subst 12858 12827 12857 13222 13220
+ 12854 12980
+ 8484 132
+ 12868 13225
+ 17 13226
+ 13227 12983
= 13228 1
+ 2998 12853
+ 12850 13230
+ 1 13231
+ 5 13232
+ 951 13226
+ 12867 13234
+ 5 13235
+ 17 13236
= 13237 1
+ 5 13231
+ 1 13239
+ 17 13235
+ 5 13241
= 13242 8
= 13241 1
+ 5 13230
+ 12850 13245
+ 17 13234
+ 12867 13247
= 13248 12886
+ 17 12893
+ 951 25
= 13250 13251
+ 5 118
= 12921 13253
all 13254
spec 34 5 2036
spec 13255 2998 13256
spec 13252 12853 13257
refl 13246
law 13259
subst 13249 13245 12855 13258 13260
+ 17 12886
+ 12867 25
= 13262 13263
spec 13255 12850 13256
spec 13264 13230 13265
subst 13244 13246 12856 13261 13266
refl 13240
law 13268
subst 13243 13239 12856 13267 13269
spec 13255 1 13256
spec 32 13231 13271
subst 13238 13240 12857 13270 13272
+ 12853 12980
+ 5 13274
+ 13226 12983
+ 17 13276
= 13277 25
= 13276 1
+ 2998 12852
+ 12850 13280
+ 1 13281
+ 12851 13282
+ 951 13225
+ 12867 13284
+ 5 13285
+ 12868 13286
= 13287 1
+ 12851 13281
+ 1 13289
+ 12868 13285
+ 5 13291
= 13292 8
= 13291 1
+ 12851 13280
+ 12850 13295
+ 12868 13284
+ 12867 13297
= 13298 12886
+ 12868 12893
+ 12868 1
+ 951 13301
= 13300 13302
+ 12906 1
+ 5 13304
= 12909 13305
all 13306
spec 34 12851 2036
spec 13307 2998 13308
spec 13303 12852 13309
refl 13296
law 13311
subst 13299 13295 13230 13310 13312
+ 12868 12886
+ 12867 13301
= 13314 13315
spec 13307 12850 13308
spec 13316 13280 13317
subst 13294 13296 13231 13313 13318
refl 13290
law 13320
subst 13293 13289 13231 13319 13321
+ 12868 8
+ 5 13301
= 13323 13324
spec 13307 1 13308
spec 13325 13281 13326
subst 13288 13290 13232 13322 13327
+ 12852 12980
+ 12851 13329
+ 13225 12983
+ 12868 13331
= 13332 13301
= 13331 1
+ 2998 117
+ 12850 13335
+ 1 13336
+ 301 13337
+ 951 132
+ 12867 13339
+ 5 13340
+ 8484 13341
= 13342 1
+ 301 13336
+ 1 13344
+ 8484 13340
+ 5 13346
= 13347 8
= 13346 1
+ 301 13335
+ 12850 13350
+ 8484 13339
+ 12867 13352
= 13353 12886
+ 8484 12893
+ 951 12902
= 13355 13356
+ 9286 8
+ 9286 1
+ 5 13359
= 13358 13360
all 13361
spec 34 301 2036
spec 13362 2998 13363
spec 13357 117 13364
refl 13351
law 13366
subst 13354 13350 13280 13365 13367
+ 8484 12886
+ 12867 12902
= 13369 13370
spec 13362 12850 13363
spec 13371 13335 13372
subst 13349 13351 13281 13368 13373
refl 13345
law 13375
subst 13348 13344 13281 13374 13376
+ 8484 8
+ 5 12902
= 13378 13379
spec 13362 1 13363
spec 13380 13336 13381
subst 13343 13345 13282 13377 13382
+ 117 12980
+ 301 13384
+ 132 12983
+ 8484 13386
= 13387 12902
= 13386 1
+ 117 12979
+ 1 13390
+ 132 12982
+ 5 13392
= 13393 8
= 13392 1
+ 117 2998
+ 12850 13396
+ 132 951
+ 12867 13398
= 13399 12886
spec 5385 2998 5386
refl 13397
law 13402
subst 13400 13396 13335 13401 13403
+ 132 12886
+ 12867 133
= 13405 13406
+ 300 8
+ 5 1357
= 13408 13409
all 13410
spec 34 117 2036
spec 13411 12850 13412
spec 13407 2998 13413
subst 13395 13397 13336 13404 13414
refl 13391
law 13416
subst 13394 13390 13336 13415 13417
spec 13411 1 13412
spec 8050 12979 13419
subst 13389 13391 13337 13418 13420
refl 13385
law 13422
subst 13388 13384 13337 13421 13423
+ 13225 1
+ 8484 133
= 13425 13426
+ 9286 5
+ 13428 1
= 13429 13358
all 13430
spec 23 301 2036
spec 13431 117 13432
spec 13427 12980 13433
subst 13334 13385 13338 13424 13434
subst 13334 13338 13282 13383 13435
refl 13330
law 13437
subst 13333 13329 13282 13436 13438
+ 13226 1
+ 12868 13425
= 13440 13441
spec 12911 12852 12912
spec 13442 12980 13443
subst 13279 13330 13283 13439 13444
subst 13279 13283 13232 13328 13445
refl 13275
law 13447
subst 13278 13274 13232 13446 13448
+ 13227 1
+ 17 13440
= 13450 13451
spec 12923 12853 12924
spec 13452 12980 13453
subst 13229 13275 13233 13449 13454
subst 13229 13233 12857 13273 13455
+ 12854 11634
+ 13227 12842
= 13458 13450
= 12842 1
* 12972 1
* 12976 5
= 13462 1
* 12971 1
+ 55 13464
* 12975 5
+ 266 13466
= 13467 1
+ 1 13464
+ 5 13466
= 13470 8
= 13466 1
+ 7191 1296
* 12866 5
+ 13474 4532
= 13475 1
+ 12850 1296
+ 12867 4532
= 13478 12886
= 1566 4771
spec 66 300 2036
spec 13480 1 13481
refl 13477
law 13483
subst 13479 1296 2998 13482 13484
+ 1 4532
= 13475 13486
= 13474 1
* 132 2998
* 300 951
= 13490 1
* 2975 300
* 301 1
* 5 1296
= 13493 13494
spec 85 132 4885
spec 13495 300 13496
* 1440 300
* 4524 613
= 13499 4771
spec 7140 1 7141
refl 13498
law 13502
subst 13500 1440 2975 13501 13503
= 1 13499
spec 9214 1 9215
spec 7176 300 13506
subst 13505 13498 13489 13507 13503
subst 13491 13498 13492 13504 13508
subst 13491 13492 12850 13497 13509
* 300 4532
= 13511 1296
refl 7192
law 13513
subst 13512 1296 2998 13482 13514
* 12866 1
* 300 1566
= 13516 13517
spec 9214 300 9215
spec 13518 1 13519
subst 13488 7192 13489 13515 13520
subst 13488 13489 12850 13510 13521
refl 13473
law 13523
subst 13487 7191 12850 13522 13524
subst 13476 13477 12979 13485 13525
* 12975 1
+ 13516 1566
= 13527 13528
* 13133 1
* 12905 1
+ 13531 59
= 13530 13532
all 13533
spec 80 7147 2036
spec 13534 300 13535
spec 13529 1 13536
subst 13472 13473 12979 13526 13537
refl 13469
law 13539
subst 13471 13464 12979 13538 13540
+ 1 13466
= 13467 13542
refl 13465
law 13544
subst 13543 55 1 3884 13545
subst 13468 13469 12980 13541 13546
* 12976 1
+ 55 13527
= 13548 13549
spec 5376 12971 5377
spec 13550 1 13551
subst 13463 13465 12980 13547 13552
= 12842 64
subst 13554 11044 12972 13208 12845
subst 13460 13461 12980 13553 13555
refl 13457
law 13557
subst 13459 11634 12980 13556 13558
+ 1 12842
= 12848 13560
= 12839 1
= 12839 5384
= 12838 1
= 12838 70
refl 12833
law 13566
subst 13565 11044 12972 13208 13567
subst 13564 13006 12861 13051 13568
refl 12834
law 13570
subst 13563 12833 12861 13569 13571
subst 13562 12889 12854 12927 13572
+ 12834 11634
refl 13574
law 13575
subst 13561 12834 12854 13573 13576
subst 12849 13457 13224 13559 13577
subst 12849 13224 12857 13456 13578
subst 12849 12857 12827 13223 13579
subst 12841 11634 17 12847 13580
subst 12832 12834 613 12837 13581
mp 12828 12829 13582
intro 13583
mp 12825 2036 13584
intro 13585
gen 13586
mp 12819 2036 13587
intro 13588
dne 13589
mp 12816 2036 13590
intro 13591
gen 13592
mp 566 12811 13593
intro 13594
dne 13595
mp 580 12805 13596
intro 13597
intro 13598
intro 13599
gen 13600
gen 13601
gen 13602
gen 13603
gen 13604
mp 590 12798 13605
intro 13606
+ 7135 17
* 767 13608
+ 117 13609
= 13610 1
* 1 5197
* 1 6591
* 117 117
* 17 13614
* 1 13615
+ 17 6591
+ 5 13617
+ 13616 13618
+ 13613 13619
+ 13612 13620
+ 64 13621
* 5 13608
+ 13623 117
* 13624 662
+ 13625 17
= 1 13626
= 13626 1
+ 13616 13617
+ 13613 13629
+ 13612 13630
+ 64 13631
+ 13632 5
* 5 5202
* 132 132
* 117 13635
* 5 13636
+ 117 3885
+ 13637 13638
+ 7144 13639
+ 13634 13640
+ 4860 13641
+ 13642 17
= 13643 1
+ 13631 5
+ 64 13645
+ 13641 17
+ 4860 13647
+ 4860 1
= 13648 13649
= 13647 1
+ 13630 5
+ 13612 13652
+ 13640 17
+ 13634 13654
+ 13634 1
= 13655 13656
= 13654 1
+ 13629 5
+ 13613 13659
+ 13639 17
+ 7144 13661
+ 7144 1
= 13662 13663
= 13661 1
+ 13617 5
+ 13616 13666
+ 13638 17
+ 13637 13668
+ 13637 1
= 13669 13670
= 13668 1
+ 5 6591
+ 17 13673
+ 117 25
+ 17 118
= 13675 13676
spec 8051 5 8052
spec 13677 6591 13678
+ 6591 5
+ 17 13680
+ 3885 17
+ 117 13682
= 13683 118
+ 3885 1
+ 1 3885
= 13685 13686
spec 15 6591 2036
spec 13687 5 13688
refl 13681
law 13690
subst 13684 13680 13673 13689 13691
+ 13638 1
+ 117 13685
= 13693 13694
spec 8069 6591 8070
spec 13695 5 13696
subst 13672 13681 13674 13692 13697
subst 13672 13674 13618 13679 13698
refl 13667
law 13700
subst 13671 13666 13618 13699 13701
+ 13639 1
+ 13637 13693
= 13703 13704
* 300 300
* 132 13706
* 17 13707
+ 13708 5
+ 13709 1
+ 13708 8
= 13710 13711
all 13712
spec 23 13616 2036
spec 13713 13617 13714
spec 13705 5 13715
subst 13665 13667 13619 13702 13716
refl 13660
law 13718
subst 13664 13659 13619 13717 13719
+ 13640 1
+ 7144 13703
= 13721 13722
* 17 7147
+ 13724 5
+ 13725 1
+ 13724 8
= 13726 13727
all 13728
spec 23 13613 2036
spec 13729 13629 13730
spec 13723 5 13731
subst 13658 13660 13620 13720 13732
refl 13653
law 13734
subst 13657 13652 13620 13733 13735
+ 13641 1
+ 13634 13721
= 13737 13738
* 17 898
+ 13740 5
+ 13741 1
+ 13740 8
= 13742 13743
all 13744
spec 23 13612 2036
spec 13745 13630 13746
spec 13739 5 13747
subst 13651 13653 13621 13736 13748
refl 13646
law 13750
subst 13650 13645 13621 13749 13751
+ 13642 1
+ 4860 13737
= 13753 13754
+ 13680 1
+ 6591 8
= 13756 13757
all 13758
spec 23 64 2036
spec 13759 13631 13760
spec 13755 5 13761
subst 13644 13646 13622 13752 13762
= 13626 42
= 13625 1
+ 13613 17
+ 64 13766
* 13767 5348
+ 7144 117
+ 4860 13769
* 13770 5350
= 13771 1
+ 64 13612
+ 13773 13630
+ 4860 13634
+ 13775 1
+ 4860 13656
= 13776 13777
spec 13759 13612 13760
spec 13778 13630 13779
* 64 5348
* 13766 5348
+ 13781 13782
* 4860 5350
* 13769 5350
+ 13784 13785
= 13786 1
+ 13773 13782
+ 13775 13785
= 13789 13776
= 13785 1
+ 13613 13616
+ 13792 13617
+ 7144 13637
+ 13794 1
+ 7144 13670
= 13795 13796
spec 13729 13616 13730
spec 13797 13617 13798
* 13613 5348
* 17 5348
+ 13800 13801
* 7144 5350
* 117 5350
+ 13803 13804
= 13805 1
+ 13792 13801
+ 13794 13804
= 13808 13795
= 13804 1
+ 13019 6591
* 117 51
+ 13812 3885
= 13813 13686
spec 53 17 2036
refl 13811
law 13816
subst 13814 13019 17 13815 13817
* 117 337
+ 13812 359
= 13819 13820
* 132 8
+ 2854 1440
= 13822 13823
all 13824
spec 74 17 2036
spec 13825 51 13826
spec 13821 117 13827
subst 13810 13811 13617 13818 13828
refl 13807
law 13830
subst 13809 13801 13617 13829 13831
+ 1 13804
= 13805 13833
= 13803 1
* 13613 51
* 13613 117
+ 13836 13837
* 7144 51
* 7144 132
+ 13839 13840
= 13841 1
+ 13613 13837
+ 7144 13840
= 13844 13663
= 13840 1
* 6591 117
* 1 13847
* 3885 132
* 5 13849
= 13850 59
* 3885 1
* 117 1440
= 13852 13853
all 7939
spec 86 17 2036
spec 13855 117 13856
spec 13854 117 13857
refl 13848
law 13859
subst 13851 13847 13615 13858 13860
* 7144 1
* 5 13852
= 13862 13863
spec 85 6591 4885
spec 13864 117 13865
subst 13846 13848 13616 13861 13866
refl 13843
law 13868
subst 13845 13837 13616 13867 13869
+ 1 13840
= 13841 13871
spec 53 13613 2036
refl 13838
law 13874
subst 13872 13836 13613 13873 13875
subst 13842 13843 13792 13870 13876
* 7144 337
+ 13839 13862
= 13878 13879
* 13724 8
* 13724 5
* 13724 1
+ 13882 13883
= 13881 13884
all 13885
spec 74 13613 2036
spec 13886 51 13887
spec 13880 117 13888
subst 13835 13838 13792 13877 13889
refl 13802
law 13891
subst 13834 13800 13792 13890 13892
subst 13806 13807 13793 13832 13893
* 13769 1
+ 13862 359
= 13895 13896
* 13725 1
+ 13883 59
= 13898 13899
all 13900
spec 80 13613 2036
spec 13901 17 13902
spec 13897 5348 13903
subst 13791 13802 13793 13894 13904
subst 13791 13793 13630 13799 13905
refl 13788
law 13907
subst 13790 13782 13630 13906 13908
+ 1 13785
= 13786 13910
= 13784 1
* 64 51
* 64 117
+ 13913 13914
* 4860 51
* 4860 132
+ 13916 13917
= 13918 1
+ 64 13914
+ 4860 13917
= 13921 13649
* 4860 1
* 5 70
= 13923 13924
spec 85 5 4885
spec 13925 117 13926
refl 13920
law 13928
subst 13922 13914 13612 13927 13929
+ 1 13917
= 13918 13931
spec 53 64 2036
refl 13915
law 13934
subst 13932 13913 64 13933 13935
subst 13919 13920 13773 13930 13936
* 4860 337
+ 13916 13923
= 13938 13939
* 6591 8
* 6591 5
* 6591 1
+ 13942 13943
= 13941 13944
all 13945
spec 74 64 2036
spec 13946 51 13947
spec 13940 117 13948
subst 13912 13915 13773 13937 13949
refl 13783
law 13951
subst 13911 13781 13773 13950 13952
subst 13787 13788 13774 13909 13953
* 13770 1
+ 13923 13895
= 13955 13956
* 13680 1
+ 13943 59
= 13958 13959
all 13960
spec 80 64 2036
spec 13961 13766 13962
spec 13957 5348 13963
subst 13772 13783 13774 13954 13964
subst 13772 13774 13632 13780 13965
* 13767 400
* 13770 662
= 13968 13955
refl 13967
law 13970
subst 13969 400 5348 5407 13971
* 1 662
= 13625 13973
= 13624 1
+ 64 13613
+ 13976 17
+ 4860 7144
+ 13978 1
+ 4860 13663
= 13979 13980
spec 13759 13613 13760
spec 13981 17 13982
= 13624 8017
= 13623 1
* 1 13673
* 5 25
+ 4860 59
= 13987 13988
spec 73 5 13069
spec 13989 6591 13990
= 13623 59
= 13608 1
= 13608 42
spec 5209 17 5210
refl 546
law 13996
subst 13994 450 6591 13995 13997
subst 13993 13680 13673 13689 13998
refl 549
law 14000
subst 13992 546 13673 13999 14001
subst 13985 13986 13976 13991 14002
refl 550
law 14004
subst 13984 549 13976 14003 14005
subst 13975 13977 13767 13983 14006
refl 551
law 14008
subst 13974 550 13767 14007 14009
subst 13765 13967 13768 13972 14010
subst 13765 13768 13632 13966 14011
refl 552
law 14013
subst 13764 551 13632 14012 14014
subst 13628 13633 13622 13763 14015
subst 13627 552 13622 14016 14014
+ 13616 13673
+ 13613 14018
+ 13612 14019
+ 64 14020
+ 17 14021
+ 17 3885
+ 13637 14023
+ 7144 14024
+ 13634 14025
+ 4860 14026
+ 117 14027
= 14028 1
+ 17 14020
+ 64 14030
+ 117 14026
+ 4860 14032
= 14033 13649
= 14032 1
+ 17 14019
+ 13612 14036
+ 117 14025
+ 13634 14038
= 14039 13656
= 14038 1
+ 17 14018
+ 13613 14042
+ 117 14024
+ 7144 14044
= 14045 13663
= 14044 1
+ 13616 13674
+ 117 14023
+ 13637 14049
= 14050 13670
refl 14048
law 14052
subst 14051 13674 13618 13679 14053
+ 117 13670
+ 13637 118
= 14055 14056
spec 8051 13616 8052
spec 14057 13673 14058
subst 14047 14048 13619 14054 14059
refl 14043
law 14061
subst 14046 14042 13619 14060 14062
+ 117 13663
+ 7144 118
= 14064 14065
spec 8051 13613 8052
spec 14066 14018 14067
subst 14041 14043 13620 14063 14068
refl 14037
law 14070
subst 14040 14036 13620 14069 14071
+ 117 13656
+ 13634 118
= 14073 14074
spec 8051 13612 8052
spec 14075 14019 14076
subst 14035 14037 13621 14072 14077
refl 14031
law 14079
subst 14034 14030 13621 14078 14080
+ 117 13649
+ 4860 118
= 14082 14083
spec 8051 64 8052
spec 14084 14020 14085
subst 14029 14031 13622 14081 14086
= 13610 118
= 13609 1
+ 1 1071
+ 51 14090
* 14091 13673
+ 5 7150
+ 51 14093
* 14094 14023
= 14095 1
+ 13612 13792
+ 64 14097
+ 13673 14098
+ 13634 13794
+ 4860 14100
+ 14023 14101
= 14102 1
+ 13616 6591
+ 13613 14104
+ 13612 14105
+ 64 14106
+ 5 14107
+ 13637 3885
+ 7144 14109
+ 13634 14110
+ 4860 14111
+ 17 14112
= 14113 1
+ 5 14106
+ 64 14115
+ 17 14111
+ 4860 14117
= 14118 13649
= 14117 1
+ 5 14105
+ 13612 14121
+ 17 14110
+ 13634 14123
= 14124 13656
= 14123 1
+ 5 14104
+ 13613 14127
+ 17 14109
+ 7144 14129
= 14130 13663
+ 17 13670
+ 13637 25
= 14132 14133
spec 13255 13616 13256
spec 14134 6591 14135
refl 14128
law 14137
subst 14131 14127 14018 14136 14138
+ 17 13663
+ 7144 25
= 14140 14141
spec 13255 13613 13256
spec 14142 14104 14143
subst 14126 14128 14019 14139 14144
refl 14122
law 14146
subst 14125 14121 14019 14145 14147
+ 17 13656
+ 13634 25
= 14149 14150
spec 13255 13612 13256
spec 14151 14105 14152
subst 14120 14122 14020 14148 14153
refl 14116
law 14155
subst 14119 14115 14020 14154 14156
+ 17 13649
+ 4860 25
= 14158 14159
spec 13255 64 13256
spec 14160 14106 14161
subst 14114 14116 14021 14157 14162
+ 6591 14098
+ 5 14164
+ 3885 14101
+ 17 14166
= 14167 25
= 14166 1
+ 6591 14097
+ 64 14170
+ 3885 14100
+ 4860 14172
= 14173 13649
= 14172 1
+ 6591 13792
+ 13612 14176
+ 3885 13794
+ 13634 14178
= 14179 13656
= 14178 1
+ 6591 13616
+ 13613 14182
+ 3885 13637
+ 7144 14184
= 14185 13663
spec 13687 13616 13688
refl 14183
law 14188
subst 14186 14182 14104 14187 14189
+ 3885 13663
+ 7144 13685
= 14191 14192
+ 7147 8
+ 7147 1
+ 5 14195
= 14194 14196
all 14197
spec 34 6591 2036
spec 14198 13613 14199
spec 14193 13616 14200
subst 14181 14183 14105 14190 14201
refl 14177
law 14203
subst 14180 14176 14105 14202 14204
+ 3885 13656
+ 13634 13685
= 14206 14207
spec 14198 13612 14199
spec 14208 13792 14209
subst 14175 14177 14106 14205 14210
refl 14171
law 14212
subst 14174 14170 14106 14211 14213
+ 3885 13649
+ 4860 13685
= 14215 14216
spec 14198 64 14199
spec 14217 14097 14218
subst 14169 14171 14107 14214 14219
refl 14165
law 14221
subst 14168 14164 14107 14220 14222
+ 14023 1
+ 17 13685
= 14224 14225
spec 12923 6591 12924
spec 14226 14098 14227
subst 14103 14165 14108 14223 14228
subst 14103 14108 14021 14163 14229
* 51 13673
* 14090 13673
+ 14231 14232
* 51 14023
* 14093 14023
+ 14234 14235
= 14236 1
+ 13673 14232
+ 14023 14235
= 14239 14224
= 14235 1
+ 13612 13616
+ 13976 14242
+ 13634 13637
+ 13978 14244
= 14245 1
+ 13613 14242
+ 64 14247
+ 7144 14244
+ 4860 14249
= 14250 13649
+ 7144 13656
+ 13634 13663
= 14252 14253
+ 13724 1
+ 5 14255
= 13727 14256
all 14257
spec 34 13613 2036
spec 14258 13612 14259
spec 14254 13616 14260
refl 14248
law 14262
subst 14251 14247 14097 14261 14263
spec 13981 14242 13982
subst 14246 14248 14098 14264 14265
* 1071 13673
+ 13986 14267
* 5 14023
* 7150 14023
+ 14269 14270
= 14271 1
+ 13976 14267
+ 13978 14270
= 14274 13979
= 14270 1
* 1071 5
* 1071 6591
+ 14277 14278
* 7150 17
* 7150 3885
+ 14280 14281
= 14282 1
+ 13612 14278
+ 13634 14281
= 14285 13656
= 14281 1
* 117 6591
* 1 14288
* 132 3885
* 5 14290
= 14291 59
= 14290 1
* 450 117
* 7135 132
= 14295 2975
refl 14294
law 14297
subst 14296 450 6591 13995 14298
= 1 14295
* 7135 1
* 132 359
= 14301 14302
spec 7177 17 7178
spec 14303 117 14304
subst 14300 14294 14288 14305 14298
subst 14293 14294 13847 14299 14306
subst 14293 13847 13615 13858 14307
refl 14289
law 14309
subst 14292 14288 13615 14308 14310
spec 7928 6591 7929
subst 14287 14289 13616 14311 14312
refl 14284
law 14314
subst 14286 14278 13616 14313 14315
+ 1 14281
= 14282 14317
= 14280 1
* 1 153
* 5 151
= 14321 59
refl 14320
law 14323
subst 14322 153 5197 5211 14324
spec 7928 5 7929
subst 14319 14320 13612 14325 14326
refl 14279
law 14328
subst 14318 14277 13612 14327 14329
subst 14283 14284 14242 14316 14330
* 7150 25
+ 14280 7926
= 14332 14333
* 7152 8
* 7152 5
* 7152 1
+ 14336 14337
= 14335 14338
all 14339
spec 74 1071 2036
spec 14340 5 14341
spec 14334 6591 14342
subst 14276 14279 14242 14331 14343
refl 14273
law 14345
subst 14275 14267 14242 14344 14346
+ 1 14270
= 14271 14348
refl 14268
law 14350
subst 14349 13986 13976 13991 14351
subst 14272 14273 14243 14347 14352
* 14093 1
+ 59 7926
= 14354 14355
spec 79 1071 13094
spec 14356 13673 14357
subst 14241 14268 14243 14353 14358
subst 14241 14243 14098 14266 14359
refl 14238
law 14361
subst 14240 14232 14098 14360 14362
+ 1 14235
= 14236 14364
= 14234 1
* 51 6591
+ 266 14367
* 51 3885
+ 4430 14369
= 14370 1
+ 5 14367
+ 17 14369
= 14373 25
spec 56 6591 2036
refl 14372
law 14376
subst 14374 14367 6591 14375 14377
+ 1 14369
= 14370 14379
refl 14368
law 14381
subst 14380 266 5 5364 14382
subst 14371 14372 13673 14378 14383
* 51 25
+ 4430 55
= 14385 14386
* 51 8
+ 266 55
= 14388 14389
all 14390
spec 74 51 2036
spec 14391 5 14392
spec 14387 6591 14393
subst 14366 14368 13673 14384 14394
refl 14233
law 14396
subst 14365 14231 13673 14395 14397
subst 14237 14238 14099 14363 14398
* 14094 1
+ 55 14354
= 14400 14401
spec 5376 14090 5377
spec 14402 13673 14403
subst 14096 14233 14099 14399 14404
subst 14096 14099 14021 14230 14405
* 14091 546
* 14094 13608
= 14408 14400
refl 14407
law 14410
subst 14409 546 13673 13999 14411
* 1 13608
= 13609 14413
= 767 1
+ 14090 51
+ 14093 51
= 14417 1
+ 51 1071
+ 1 14419
+ 5 337
+ 51 8
= 14421 14422
spec 34 1 2036
spec 33 51 14424
spec 14423 1071 14425
+ 1071 51
+ 1 14427
+ 7150 51
+ 5 14429
= 14430 8
+ 7150 1
+ 1 7150
= 14432 14433
spec 15 1071 2036
spec 14434 51 14435
refl 14428
law 14437
subst 14431 14427 14419 14436 14438
+ 14093 1
+ 5 14432
= 14440 14441
spec 22 1071 12965
spec 14442 51 14443
subst 14418 14428 14420 14439 14444
subst 14418 14420 14091 14426 14445
s 14090
= 1 14417
+ 14090 0
s 14449
+ 14093 0
s 14451
= 14452 198
add0 14090
law 14454
refl 14450
law 14456
subst 14453 14449 14090 14455 14457
addS 14090 0
law 14459
subst 14418 14450 14447 14458 14460
refl 14416
law 14462
subst 14448 14416 14447 14461 14463
= 767 198
= 669 1
* 5348 1
* 5350 5
= 14468 1
+ 55 359
+ 266 2854
= 14471 1
+ 1 359
+ 5 2854
= 14474 8
refl 14473
law 14476
subst 14475 359 1071 7932 14477
+ 1 2854
= 14471 14479
refl 14470
law 14481
subst 14480 55 1 3884 14482
subst 14472 14473 14090 14478 14483
spec 5371 1 5378
subst 14469 14470 14090 14484 14485
= 669 64
refl 405
law 14488
subst 14487 400 5348 5407 14489
subst 14466 14467 14090 14486 14490
refl 545
law 14492
subst 14465 405 14090 14491 14493
subst 14415 14447 14416 14464 14494
subst 14415 14416 14091 14446 14495
refl 547
law 14497
subst 14414 545 14091 14496 14498
subst 14089 14407 14092 14412 14499
subst 14089 14092 14021 14406 14500
refl 548
law 14502
subst 14088 547 14021 14501 14503
subst 13611 14022 13622 14087 14504
subst 13611 13622 552 14017 14505
gen 14506
gen 14507
gen 14508
gen 14509
mp 557 13607 14510
intro 14511
imp 524 12387
all 14513
imp 14514 89
all 14515
imp 14516 89
imp 209 14517
all 14518
spec 14518 1 2036
mp 97 14520 4580
intro 14521
imp 404 12387
all 14523
imp 14524 89
all 14525
imp 14526 89
imp 480 14527
imp 14518 14528
all 14529
imp 4271 535
all 14531
imp 14532 89
all 14533
imp 14534 89
imp 102 14535
ind 14518
* 6 117
s 14538
* 14539 1
* 286 0
s 14541
= 14540 14542
imp 14543 89
all 14544
imp 14545 89
imp 4271 14546
all 14547
spec 14533 0 2036
mp 14548 14549 4298
intro 14550
intro 14551
mp 14536 14537 14552
spec 11593 5 11594
mp 107 14554 11596
mp 480 14555 2036
mp 209 2036 14556
= 7 662
imp 14558 89
all 14559
imp 14560 89
* 11075 17
s 14562
= 12397 14563
imp 14564 89
all 14565
imp 14566 89
imp 14561 14567
all 14568
imp 14569 89
all 14570
imp 14571 89
* 485 5
= 14573 12593
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
= 118 117
imp 14580 89
all 14581
imp 14582 89
* 615 5
= 14584 12604
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 5092 14591
imp 12532 14592
imp 11073 14593
imp 11070 14594
imp 10633 3545
imp 350 14596
all 14597
* 786 5
s 12629
= 14599 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 480 14607
imp 11200 14608
imp 14598 14609
imp 11119 14610
all 14611
= 337 620
imp 14613 89
all 14614
imp 14615 89
imp 465 3564
imp 350 14617
all 14618
* 819 5
* 10343 1
s 14621
= 14620 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 480 14629
imp 476 14630
imp 14619 14631
imp 14616 14632
all 14633
all 14634
spec 501 117 2036
spec 14635 17 14636
spec 14612 17 14637
spec 14595 5 14638
mp 461 14639 2036
mp 472 14640 2036
spec 97 17 2036
mp 14583 14641 14642
mp 841 14643 2036
= 7 664
imp 14645 89
all 14646
imp 14647 89
* 12734 17
s 14649
= 12766 14650
imp 14651 89
all 14652
imp 14653 89
imp 14648 14654
all 14655
imp 14656 89
all 14657
imp 14658 89
= 7 890
imp 14660 89
all 14661
imp 14662 89
* 11344 1
* 11375 17
s 14665
= 14664 14666
imp 14667 89
all 14668
imp 14669 89
imp 14663 14670
all 14671
imp 14672 89
all 14673
imp 14674 89
* 132 14650
+ 14676 17
* 12734 14677
s 14678
= 12766 14679
imp 14680 89
all 14681
imp 14682 89
imp 14648 14683
all 14684
* 17 12593
+ 14686 1
spec 14673 14687 2036
* 819 1
= 14689 5
imp 14690 89
all 14691
imp 14692 89
s 12842
* 12446 14694
* 117 14694
+ 14696 5
* 11075 14697
s 14698
= 1 14679
* 12734 1
s 14701
* 132 14702
+ 14703 1
* 12734 14704
s 14705
* 12736 14702
= 14706 14707
* 11375 1
s 14709
* 5 14710
+ 14711 1
* 11375 14712
s 14713
* 11375 5
s 14715
* 14716 14710
= 14714 14717
all 14718
spec 512 11075 2036
spec 14719 117 14720
spec 14708 5 14721
refl 14699
law 14723
subst 14700 14699 14695 14722 14724
imp 2402 89
* 12736 14650
= 12766 14727
imp 14728 89
all 14729
imp 14730 89
* 11375 300
s 14732
= 14689 14733
imp 14734 89
all 14735
imp 14736 89
* 14733 5
= 14689 14738
imp 14739 89
all 14740
imp 14741 89
imp 14737 14742
= 12686 17
imp 14744 89
all 14745
imp 14746 89
= 12686 69
imp 14748 89
all 14749
imp 14750 89
imp 14747 14751
all 14752
* 198 613
s 14754
spec 370 14755 2036
spec 14753 12446 14756
spec 14743 14694 14757
= 14664 14733
imp 14759 89
all 14760
imp 14761 89
imp 12763 14762
spec 14763 1 2036
spec 214 132 12334
spec 373 1 2036
spec 372 132 14766
mp 14648 14767 2036
mp 5647 14765 14768
mp 14726 14769 2036
mp 4559 14764 14770
mp 12770 14758 14771
mp 14731 2036 14772
intro 14773
* 11375 117
s 14775
* 14733 14776
= 14664 14777
imp 14778 89
all 14779
imp 14780 89
subst 2684 1 132 2036 2686
* 890 791
s 14783
* 14784 1
= 14785 5
imp 14786 89
all 14787
imp 14788 89
* 14694 12446
= 1 14727
* 12736 1
* 1 12736
= 14792 14793
spec 66 12446 2036
spec 14794 14694 14795
refl 14695
law 14797
subst 14791 14695 14790 14796 14798
* 10313 1
= 14800 14650
imp 14801 89
all 14802
imp 14803 89
= 14785 14776
imp 14805 89
all 14806
imp 14807 89
* 14776 5
= 14785 14809
imp 14810 89
all 14811
imp 14812 89
imp 14808 14813
* 1309 824
s 14815
* 14816 1
= 14817 17
imp 14818 89
all 14819
imp 14820 89
= 14817 69
imp 14822 89
all 14823
imp 14824 89
imp 14821 14825
all 14826
spec 370 10284 2036
spec 14827 14694 14828
spec 14814 12446 14829
* 10284 17
= 14831 14694
spec 14802 17 2036
mp 14832 14833 2036
intro 14834
mp 14804 14830 14835
subst 14789 14790 14695 14799 14836
subst 14781 132 1 14782 14837
mp 14731 2036 14838
intro 14839
mp 14726 14774 14840
intro 14841
dne 14842
subst 14693 14695 14699 14725 14843
intro 14844
gen 14845
mp 14685 14688 14846
intro 14847
mp 14675 2036 14848
intro 14849
gen 14850
mp 14576 2036 14851
intro 14852
dne 14853
mp 14659 2036 14854
intro 14855
gen 14856
mp 14579 14644 14857
intro 14858
dne 14859
mp 14572 2036 14860
intro 14861
gen 14862
mp 14516 14557 14863
intro 14864
dne 14865
intro 14866
intro 14867
gen 14868
mp 14530 14553 14869
mp 14519 14522 14870
intro 14871
intro 14872
gen 14873
gen 14874
mp 544 14512 14875
intro 14876
* 17 5163
+ 14878 5
* 117 14879
s 14880
= 14881 1
* 17 17
* 5 14883
* 1 14884
+ 1392 4860
+ 14885 14886
+ 51 14887
s 450
* 14889 5163
= 1 14890
= 14890 1
+ 51 4860
+ 51 1392
* 14893 14894
+ 51 6591
* 14896 5198
= 14897 1
+ 14885 4860
+ 14894 14899
* 5 13615
+ 14901 6591
+ 5198 14902
= 14903 1
+ 1392 14899
+ 51 14905
+ 5197 14902
+ 51 14907
= 14908 337
+ 14901 1
+ 5197 14910
+ 5197 1
+ 14901 14912
= 14911 14913
+ 5202 8
+ 5 5203
= 14915 14916
all 14917
spec 34 1392 2036
spec 14918 14885 14919
spec 14914 4860 14920
refl 14906
law 14922
subst 14909 14905 14887 14921 14923
+ 5198 1
+ 51 14912
= 14925 14926
+ 5372 1
= 14928 14422
all 14929
spec 23 51 2036
spec 14930 1392 14931
spec 14927 14899 14932
subst 14904 14906 14888 14924 14933
* 51 14894
* 4860 14894
+ 14935 14936
* 51 5198
* 6591 5198
+ 14938 14939
= 14940 1
+ 14894 14936
+ 5198 14939
= 14943 14925
= 14939 1
+ 4860 14885
+ 6591 1
+ 1 6591
= 14947 14948
spec 15 4860 2036
spec 14949 14885 14950
* 4860 1392
+ 13916 14952
* 6591 51
* 6591 5197
+ 14954 14955
= 14956 1
+ 4860 14952
+ 6591 14955
= 14959 14947
= 14955 1
* 1 14883
* 5 14962
* 5 13614
* 17 14964
= 14965 1
* 64 14883
spec 13925 14883 13926
* 59 14883
* 69 13614
* 1 13614
= 14970 14971
= 70 1392
spec 66 5 2036
spec 14973 1 14974
refl 14969
law 14976
subst 14972 59 64 14975 14977
= 1 14970
spec 7162 1 7163
spec 84 14883 14980
subst 14979 14969 14963 14981 14977
subst 14966 14969 14967 14978 14982
subst 14966 14967 14885 14968 14983
* 17 1392
* 5 14985
* 117 5197
* 17 14987
= 14988 70
= 14987 1
* 1392 17
* 5197 1
* 5 359
= 14992 14993
spec 85 17 4885
spec 14994 17 14995
* 70 17
* 153 117
= 14998 1071
= 359 1071
spec 66 17 2036
spec 15000 1 15001
refl 14997
law 15003
subst 14999 70 1392 15002 15004
= 1 14998
spec 13855 1 13856
spec 7161 17 15007
subst 15006 14997 14985 15008 15004
subst 14990 14997 14991 15005 15009
subst 14990 14991 14962 14996 15010
refl 14986
law 15012
subst 14989 14985 14962 15011 15013
* 17 359
= 13943 15015
spec 7162 17 7163
spec 15016 1392 15017
subst 14961 14986 14963 15014 15018
subst 14961 14963 14885 14984 15019
refl 14958
law 15021
subst 14960 14952 14885 15020 15022
+ 1 14955
= 14956 15024
spec 53 4860 2036
refl 14953
law 15027
subst 15025 13916 4860 15026 15028
subst 14957 14958 14946 15023 15029
* 6591 337
+ 14954 13943
= 15031 15032
* 3885 8
+ 7146 13852
= 15034 15035
all 15036
spec 74 4860 2036
spec 15037 51 15038
spec 15033 1392 15039
subst 14945 14953 14946 15030 15040
subst 14945 14946 14899 14951 15041
refl 14942
law 15043
subst 14944 14936 14899 15042 15044
+ 1 14939
= 14940 15046
= 14938 1
* 51 51
* 51 1392
+ 15049 15050
* 51 5197
+ 15049 15052
= 15053 1
+ 51 15050
+ 51 15052
= 15056 337
spec 56 1392 2036
refl 15055
law 15059
subst 15057 15050 1392 15058 15060
+ 1 15052
= 15053 15062
spec 56 51 2036
refl 15051
law 15065
subst 15063 15049 51 15064 15066
subst 15054 15055 14894 15061 15067
* 51 337
+ 15049 55
= 15069 15070
spec 14391 51 14392
spec 15071 1392 15072
subst 15048 15051 14894 15068 15073
refl 14937
law 15075
subst 15047 14935 14894 15074 15076
subst 14941 14942 14900 15045 15077
* 14896 1
+ 55 13943
= 15079 15080
spec 5376 4860 5377
spec 15081 14894 15082
subst 14898 14937 14900 15078 15083
subst 14898 14900 14888 14934 15084
* 14893 503
* 14896 5163
= 15087 15079
= 5163 1
+ 1392 51
+ 1 5197
= 14912 15091
spec 15 1392 2036
spec 15092 51 15093
s 1392
= 1 5201
= 5201 1
+ 1392 0
s 15098
= 5222 198
add0 1392
law 15101
refl 15099
law 15103
subst 15100 15098 1392 15102 15104
addS 1392 0
law 15106
subst 15097 15099 15095 15105 15107
refl 15090
law 15109
subst 15096 15090 15095 15108 15110
= 5163 198
refl 503
law 15113
subst 15112 70 1392 15002 15114
subst 15089 15095 15090 15111 15115
subst 15089 15090 14894 15094 15116
refl 15086
law 15118
subst 15088 503 14894 15117 15119
* 1 5163
= 14890 15121
= 14889 1
+ 4860 51
spec 14949 51 14950
s 4860
+ 6591 51
= 1 15127
= 15127 1
+ 4860 0
s 15130
+ 6591 0
s 15132
= 15133 198
add0 4860
law 15135
refl 15131
law 15137
subst 15134 15130 4860 15136 15138
addS 4860 0
law 15140
subst 15129 15131 15126 15139 15141
refl 15124
law 15143
subst 15128 15124 15126 15142 15144
= 14889 198
spec 15000 5 15001
refl 508
law 15148
subst 15146 69 4860 15147 15149
subst 15123 15126 15124 15145 15150
subst 15123 15124 14893 15125 15151
refl 509
law 15153
subst 15122 508 14893 15152 15154
subst 14892 15086 14895 15120 15155
subst 14892 14895 14888 15085 15156
subst 14891 509 14888 15157 15154
+ 14887 51
+ 5197 6591
+ 14901 15160
+ 15161 51
= 15162 1
+ 51 14886
+ 14885 15164
+ 14901 337
+ 51 14910
= 15166 15167
* 17 13636
+ 15169 8
+ 15169 1
+ 5 15171
= 15170 15172
all 15173
spec 34 14885 2036
spec 15174 51 15175
spec 15168 14886 15176
+ 14886 51
+ 14885 15178
+ 15160 51
+ 14901 15180
= 15181 14910
= 15180 1
+ 1392 14893
+ 5197 337
= 15185 14926
spec 14918 51 14919
spec 15186 4860 15187
+ 1392 15124
+ 5197 15127
= 15190 14912
refl 15189
law 15192
subst 15191 15124 14893 15125 15193
+ 15160 1
+ 5197 14947
= 15195 15196
+ 5202 5
+ 15198 1
= 15199 14915
all 15200
spec 23 1392 2036
spec 15201 4860 15202
spec 15197 51 15203
subst 15183 15189 15184 15194 15204
subst 15183 15184 15164 15188 15205
refl 15179
law 15207
subst 15182 15178 15164 15206 15208
+ 15161 1
+ 14901 15195
= 15210 15211
+ 15169 5
+ 15213 1
= 15214 15170
all 15215
spec 23 14885 2036
spec 15216 14886 15217
spec 15212 51 15218
subst 15163 15179 15165 15209 15219
subst 15163 15165 14888 15177 15220
s 14887
= 1 15162
+ 14887 0
s 15224
+ 15161 0
s 15226
= 15227 198
add0 14887
law 15229
refl 15225
law 15231
subst 15228 15224 14887 15230 15232
addS 14887 0
law 15234
subst 15163 15225 15222 15233 15235
refl 15159
law 15237
subst 15223 15159 15222 15236 15238
= 14881 198
= 14880 1
* 1 4860
+ 15242 5
+ 1 15243
* 17 15244
* 5 6591
+ 15246 17
+ 5 15247
* 117 15248
= 15249 1
* 17 15243
+ 70 15251
* 117 15247
+ 153 15253
= 15254 1
+ 1392 15251
+ 5197 15253
= 15257 14912
= 15253 1
* 17 15242
+ 15260 69
* 117 15246
+ 15262 450
= 15263 1
+ 14885 69
+ 14901 450
= 15266 14910
refl 15265
law 15268
subst 15267 69 4860 15147 15269
+ 1 450
= 15263 15271
= 15262 1
* 17 4860
* 1 15274
* 5 14288
= 15276 59
= 14288 1
* 4860 17
spec 15016 17 15017
* 69 17
= 14294 1071
refl 15281
law 15283
subst 15282 69 4860 15147 15284
= 1 14294
* 117 70
= 1248 15287
spec 13855 5 13856
spec 15288 17 15289
subst 15286 15281 15274 15290 15284
subst 15278 15281 15279 15285 15291
subst 15278 15279 14884 15280 15292
refl 15275
law 15294
subst 15277 15274 14884 15293 15295
* 1392 4860
spec 14994 4860 14995
* 70 4860
* 153 6591
= 15300 13613
refl 15299
law 15302
subst 15301 70 1392 15002 15303
= 1 15300
spec 7161 4860 15007
subst 15305 15299 15260 15306 15303
subst 15273 15299 15297 15304 15307
subst 15273 15297 15275 15298 15308
subst 15273 15275 14885 15296 15309
refl 15261
law 15311
subst 15272 15260 14885 15310 15312
subst 15264 15265 14899 15270 15313
+ 15246 1
* 117 15315
+ 15262 359
= 15316 15317
spec 13825 15242 13826
spec 15318 5 15319
subst 15259 15261 14899 15314 15320
refl 15256
law 15322
subst 15258 15251 14899 15321 15323
+ 1 15253
= 15254 15325
refl 15252
law 15327
subst 15326 70 1392 15002 15328
subst 15255 15256 14905 15324 15329
spec 13825 1 13826
spec 13032 15243 15331
subst 15250 15252 14905 15330 15332
subst 15250 14905 14887 14921 15333
= 14880 359
= 14879 1
+ 15243 1
+ 15247 5
= 15338 1
+ 15242 13
+ 15246 8
+ 5 15315
= 15341 15342
* 17 3885
+ 15344 8
+ 15344 1
+ 5 15346
= 15345 15347
all 15348
spec 34 15242 2036
spec 15349 1 15350
spec 15343 5 15351
+ 15242 8
+ 15246 18
= 15354 15315
refl 15353
law 15356
subst 15355 8 13 13213 15357
+ 15247 1
+ 15246 25
= 15359 15360
+ 15344 5
+ 15362 1
= 15363 15345
all 15364
spec 23 15242 2036
spec 15365 5 15366
spec 15361 1 15367
subst 15339 15353 15340 15358 15368
subst 15339 15340 15244 15352 15369
= 14879 13
= 14878 1
* 5 14894
* 17 5198
= 15374 1
+ 5 15242
spec 12360 15242 12361
* 5 1392
+ 13016 15378
* 17 5197
+ 13019 15380
= 15381 1
+ 5 15378
+ 17 15380
= 15384 25
= 15380 1
* 64 17
spec 13925 17 13926
* 59 17
* 69 117
= 15390 1071
refl 15389
law 15392
subst 15391 59 64 14975 15393
= 1 15390
spec 84 17 14980
subst 15395 15389 15378 15396 15393
subst 15386 15389 15387 15394 15397
subst 15386 15387 15242 15388 15398
refl 15383
law 15400
subst 15385 15378 15242 15399 15401
+ 1 15380
= 15381 15403
refl 15379
law 15405
subst 15404 13016 5 7746 15406
subst 15382 15383 15376 15402 15407
spec 13048 1392 13049
subst 15375 15379 15376 15408 15409
subst 15375 15376 15243 15377 15410
= 14878 70
refl 504
law 15413
subst 15412 503 14894 15117 15414
subst 15372 15373 15243 15411 15415
refl 505
law 15417
subst 15371 504 15243 15416 15418
subst 15336 15337 15244 15370 15419
refl 506
law 15421
subst 15335 505 15244 15420 15422
subst 15241 15245 14887 15334 15423
refl 507
law 15425
subst 15240 506 14887 15424 15426
subst 14882 15222 15159 15239 15427
subst 14882 15159 14888 15221 15428
subst 14882 14888 509 15158 15429
gen 15430
gen 15431
gen 15432
mp 513 14877 15433
intro 15434
* 9666 5
* 10284 1
s 15437
= 15436 15438
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
= 58 300
imp 15446 89
all 15447
spec 11072 198 2036
spec 341 1 2036
mp 341 15449 15450
= 118 132
imp 15452 89
all 15453
imp 15454 89
imp 736 191
imp 10924 15456
spec 4288 17 4289
spec 15457 117 15458
+ 198 5
= 15460 17
spec 522 5 2036
+ 6 17
= 15463 1
+ 51 13
+ 173 5
= 1 15466
= 15466 1
+ 7989 5
= 15469 1
+ 51 18
= 15471 337
refl 14422
law 15473
subst 15472 8 13 13213 15474
+ 7989 1
+ 51 25
= 15476 15477
spec 14930 5 14931
spec 15478 1 15479
subst 15470 14422 15465 15475 15480
= 15466 13
= 173 1
spec 12360 51 12361
= 1 8016
= 8016 1
= 8023 198
add0 5
law 15488
refl 4462
law 15490
subst 15487 4461 5 15489 15491
addS 5 0
law 15493
subst 15486 4462 6 15492 15494
refl 4456
law 15496
subst 15485 4456 6 15495 15497
subst 15483 4456 5372 15484 15498
refl 7
law 15500
subst 15482 6 5372 15499 15501
subst 15468 14928 15465 15481 15502
subst 15467 7 15465 15503 15501
+ 337 5
spec 14930 1 14931
spec 14929 5 15506
= 15463 42
refl 15460
law 15509
subst 15508 198 337 4482 15510
subst 15464 15505 15465 15507 15511
subst 15464 15465 7 15504 15512
subst 15464 7 17 2036 15513
mp 15461 15462 15514
intro 15515
mp 524 15459 15516
mp 15455 15517 2036
mp 5092 15451 15518
* 11222 5
s 14800
= 15520 15521
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
* 9666 1
* 9665 9665
* 9665 15530
s 15531
= 15529 15532
imp 15533 89
all 15534
= 337 9665
imp 15536 89
all 15537
imp 15538 89
spec 448 481 2036
= 337 669
imp 15541 89
all 15542
imp 15543 89
imp 350 15544
imp 12540 15545
spec 357 173 2036
spec 15546 300 15547
mp 12536 15548 12571
mp 11119 15549 2036
mp 15539 15540 15550
* 664 791
s 15552
* 15553 5
s 14785
= 15554 15555
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
* 662 11221
* 5122 15563
+ 15564 5
* 11222 15565
= 15566 15521
imp 15567 89
all 15568
imp 15569 89
* 400 9665
* 5162 15571
+ 15572 1
spec 15560 15573 2036
* 9666 15573
* 10284 15572
s 15576
= 15575 15577
spec 15568 15572 2036
= 15566 1
* 9666 15572
+ 15581 15529
* 11222 15564
+ 15583 15520
= 15584 1
+ 15581 15532
* 11221 11221
* 11221 15587
s 15588
+ 15583 15589
= 15590 1
* 614 15572
s 15592
+ 15581 15593
* 10222 15564
s 15595
+ 15583 15596
= 15597 1
+ 9666 614
* 15599 15572
s 15600
+ 11222 10222
* 15602 15564
s 15603
* 1 15564
s 15605
= 15604 15606
= 1 10313
= 10313 1
+ 400 173
* 15610 613
s 15611
+ 662 400
* 15613 620
s 15614
= 15615 1
+ 9665 614
s 15617
= 1 15602
+ 11222 1
+ 11221 1
s 15621
= 15620 15622
spec 11 9665 2036
spec 15623 614 15624
refl 15599
law 15626
subst 15619 15599 15618 15625 15627
= 15615 198
* 15613 1
+ 672 405
= 15630 15631
+ 664 5
* 15633 1
+ 11818 59
= 15634 15635
all 15636
spec 80 400 2036
spec 15637 173 15638
spec 15632 613 15639
refl 15612
law 15641
subst 15629 15611 15617 15640 15642
subst 15616 15618 15599 15628 15643
s 4875
= 10313 15645
+ 400 17
s 15647
= 1 15613
addS 400 17
law 15650
refl 15610
law 15652
subst 15649 15610 15648 15651 15653
= 664 198
+ 662 117
= 1 15656
refl 15647
law 15658
subst 15657 15647 132 2036 15659
refl 662
law 15661
subst 15655 132 15647 15660 15662
subst 13184 15648 15610 15654 15663
refl 10284
law 15665
subst 15646 662 15610 15664 15666
subst 15609 15612 15599 15644 15667
subst 15608 10284 15599 15668 15666
refl 15601
law 15670
subst 15607 15599 10284 15669 15671
+ 15581 15592
s 15673
+ 15583 15595
s 15675
= 15676 198
= 1 15603
* 15602 1
* 11222 1
* 10222 1
+ 15680 15681
= 15679 15682
+ 15553 5
* 15684 1
* 15553 1
+ 15686 59
= 15685 15687
all 15688
spec 80 9666 2036
spec 15689 614 15690
spec 15683 15572 15691
refl 15600
law 15693
subst 15678 15600 15673 15692 15694
refl 15674
law 15696
subst 15677 15673 15600 15695 15697
addS 15581 15592
law 15699
subst 15598 15674 15601 15698 15700
subst 15598 15601 15577 15672 15701
+ 15583 198
= 15590 15703
= 1 15595
= 15595 1
* 173 5162
* 613 15571
* 15707 15708
* 620 15563
* 1 15710
= 15711 15588
* 400 5122
= 1 15713
= 15713 1
* 173 5
* 400 15716
* 400 17
* 662 15718
= 15719 672
refl 15717
law 15721
subst 15720 15716 613 2036 15722
+ 15246 5197
+ 4860 15724
+ 5 15725
= 1 15719
= 15719 1
+ 5 4860
* 5348 15729
* 5350 13617
= 15731 1
+ 15729 15724
+ 13617 1
+ 17 14947
= 15734 15735
spec 12923 4860 12924
spec 15736 15724 15737
* 51 15729
* 117 15729
+ 15739 15740
* 51 13617
* 132 13617
+ 15742 15743
= 15744 1
+ 15729 15740
+ 13617 15743
= 15747 15734
= 15743 1
+ 5197 15246
spec 5205 15246 5206
* 117 4860
+ 153 15752
* 132 6591
+ 151 15754
= 15755 1
+ 5197 15752
+ 5202 15754
= 15758 5203
= 15754 1
* 5 450
* 17 7135
= 15762 70
refl 15761
law 15764
subst 15763 450 6591 13995 15765
* 5197 17
spec 7158 17 7164
* 153 17
* 151 117
= 15770 1071
refl 15769
law 15772
subst 15771 153 5197 5211 15773
= 1 15770
spec 7173 17 7179
subst 15775 15769 15752 15776 15773
subst 15760 15769 15767 15774 15777
subst 15760 15767 15761 15768 15778
subst 15760 15761 15246 15766 15779
refl 15757
law 15781
subst 15759 15752 15246 15780 15782
+ 1 15754
= 15755 15784
refl 15753
law 15786
subst 15785 153 5197 5211 15787
subst 15756 15757 15750 15783 15788
* 132 25
+ 151 1440
= 15790 15791
* 300 8
+ 4524 1296
= 15793 15794
all 15795
spec 74 117 2036
spec 15796 5 15797
spec 15792 4860 15798
subst 15749 15753 15750 15789 15799
subst 15749 15750 15724 15751 15800
refl 15746
law 15802
subst 15748 15740 15724 15801 15803
+ 1 15743
= 15744 15805
= 15742 1
* 51 4860
+ 266 15808
+ 4430 14367
= 15810 1
+ 5 15808
+ 17 14367
= 15813 25
spec 56 4860 2036
refl 15812
law 15816
subst 15814 15808 4860 15815 15817
+ 1 14367
= 15810 15819
refl 15809
law 15821
subst 15820 266 5 5364 15822
subst 15811 15812 15729 15818 15823
spec 14387 4860 14393
subst 15807 15809 15729 15824 15825
refl 15741
law 15827
subst 15806 15739 15729 15826 15828
subst 15745 15746 15733 15804 15829
spec 5371 15729 5378
subst 15732 15741 15733 15830 15831
subst 15732 15733 15726 15738 15832
* 5348 15716
* 5350 15718
= 15835 5369
= 15718 1
* 7989 5
* 5348 17
= 15839 1
+ 266 69
+ 4430 450
= 15842 1
+ 5 69
+ 17 450
= 15845 25
refl 15844
law 15847
subst 15846 69 4860 15147 15848
= 15842 15271
refl 15841
law 15851
subst 15850 266 5 5364 15852
subst 15843 15844 15729 15849 15853
= 14467 14470
spec 5376 17 5377
spec 15855 5 15856
subst 15840 15841 15729 15854 15857
= 15718 1392
refl 15716
law 15860
subst 15859 173 7989 8034 15861
subst 15837 15838 15729 15858 15862
refl 15834
law 15864
subst 15836 15716 15729 15863 15865
* 1 15718
= 15719 15867
subst 15868 400 5348 5407 15722
subst 15728 15834 15730 15866 15869
subst 15728 15730 15726 15833 15870
subst 15727 15717 15726 15871 15722
* 7989 5345
+ 17 5202
* 5348 15874
= 15875 1
+ 4860 15246
+ 5345 15877
+ 6591 15344
+ 15874 15879
= 15880 1
+ 5197 15877
+ 5 15882
+ 5202 15879
+ 17 15884
= 15885 25
= 15884 1
+ 4860 15750
+ 5202 15344
+ 6591 15889
= 15890 14947
refl 15888
law 15892
subst 15891 15750 15724 15751 15893
+ 5202 14947
+ 6591 5203
= 15895 15896
+ 898 8
+ 898 1
+ 5 15899
= 15898 15900
all 15901
spec 34 5197 2036
spec 15902 4860 15903
spec 15897 15246 15904
subst 15887 15888 15725 15894 15905
refl 15883
law 15907
subst 15886 15882 15725 15906 15908
+ 15874 1
+ 17 5203
= 15910 15911
spec 12923 5197 12924
spec 15912 15877 15913
subst 15881 15883 15726 15909 15914
* 51 5345
* 17 5345
+ 15916 15917
* 51 15874
* 117 15874
+ 15919 15920
= 15921 1
+ 5345 15917
+ 15874 15920
= 15924 15910
= 15920 1
+ 69 15380
* 117 5202
+ 450 15928
= 15929 1
+ 4860 15380
+ 6591 15928
= 15932 14947
= 15928 1
* 4860 117
spec 15016 117 15017
* 450 132
= 15937 2975
refl 15390
law 15939
subst 15938 69 4860 15147 15940
= 1 15937
spec 15288 117 15289
subst 15942 15390 15380 15943 15940
subst 15934 15390 15935 15941 15944
subst 15934 15935 15246 15936 15945
refl 15931
law 15947
subst 15933 15380 15246 15946 15948
+ 1 15928
= 15929 15950
refl 15927
law 15952
subst 15951 69 4860 15147 15953
subst 15930 15931 15877 15949 15954
* 117 25
+ 450 359
= 15956 15957
spec 13825 5 13826
spec 15958 5197 15959
subst 15926 15927 15877 15955 15960
refl 15923
law 15962
subst 15925 15917 15877 15961 15963
+ 1 15920
= 15921 15965
= 15919 1
+ 266 15052
* 51 5202
+ 4430 15969
= 15970 1
+ 5 15052
+ 17 15969
= 15973 25
spec 56 5197 2036
refl 15972
law 15976
subst 15974 15052 5197 15975 15977
+ 1 15969
= 15970 15979
refl 15968
law 15981
subst 15980 266 5 5364 15982
subst 15971 15972 5345 15978 15983
spec 14387 5197 14393
subst 15967 15968 5345 15984 15985
refl 15918
law 15987
subst 15966 15916 5345 15986 15988
subst 15922 15923 15878 15964 15989
spec 15855 5345 15856
subst 15876 15918 15878 15990 15991
subst 15876 15878 15726 15915 15992
* 7989 5162
* 5348 5122
= 15995 14467
refl 15994
law 15997
subst 15996 5162 5345 5411 15998
* 1 5122
= 15713 16000
refl 15707
law 16002
subst 16001 173 7989 8034 16003
subst 15715 15994 15873 15999 16004
subst 15715 15873 15726 15993 16005
subst 15715 15726 15717 15872 16006
subst 15715 15717 9665 15723 16007
subst 15714 15707 9665 16008 16003
* 11221 1
= 16010 15588
= 1 15710
= 15710 1
* 613 400
* 16014 9665
* 620 662
* 16016 11221
* 1 11221
= 16017 16018
spec 4876 400 4877
refl 16015
law 16021
subst 16019 16014 9665 16020 16022
= 1 16017
* 16016 1
* 620 672
= 16025 16026
spec 4904 400 4905
spec 16027 9665 16028
subst 16024 16015 15708 16029 16022
subst 16013 16015 15530 16023 16030
refl 15708
law 16032
subst 16012 15708 15530 16031 16033
refl 15531
law 16035
subst 16011 15530 15708 16034 16036
subst 15712 9665 15707 16009 16037
* 5122 1
* 10222 16039
* 15713 2292
= 16040 16041
* 10268 59
* 669 2457
= 16043 16044
all 16045
* 8605 59
* 1044 70
= 16047 16048
all 16049
all 16050
spec 456 173 2036
spec 16051 613 16052
spec 16046 5162 16053
spec 16042 15571 16054
subst 15706 15709 15531 16038 16055
refl 15592
law 16057
subst 15705 15592 15531 16056 16058
refl 15586
law 16060
subst 15704 15531 15592 16059 16061
subst 15591 15594 15577 15702 16062
+ 15583 1
= 15584 16064
refl 15582
law 16066
subst 16065 15529 15532 2036 16067
subst 15585 15586 15577 16063 16068
+ 15564 1
* 11222 16070
+ 15583 15680
= 16071 16072
* 15553 8
+ 15554 15686
= 16074 16075
all 16076
spec 74 9666 2036
spec 16077 15572 16078
spec 16073 1 16079
subst 15580 15582 15577 16069 16080
mp 15578 15579 16081
intro 16082
mp 15570 15574 16083
intro 16084
mp 15562 2036 16085
intro 16086
gen 16087
mp 15535 15551 16088
intro 16089
dne 16090
mp 15528 2036 16091
intro 16092
gen 16093
mp 15448 15519 16094
intro 16095
dne 16096
mp 15445 2036 16097
intro 16098
gen 16099
mp 479 2036 16100
intro 16101
dne 16102
intro 16103
intro 16104
intro 16105
intro 16106
gen 16107
gen 16108
gen 16109
gen 16110
mp 502 15435 16111
intro 16112
* 7135 69
= 16114 1
* 117 83
* 117 69
* 132 16117
= 16118 1
* 117 13924
* 151 153
= 1 16121
spec 7173 70 7179
refl 452
law 16124
subst 16122 452 16120 16123 16125
= 16118 1440
= 16117 1
* 17 153
= 1 16129
= 16129 1
= 16129 70
refl 13924
law 16133
subst 16132 70 1392 15002 16134
subst 16131 15378 15242 15399 16135
subst 16130 13924 15242 16136 16134
* 17 64
= 15752 1
* 1 69
= 15761 59
refl 16140
law 16142
subst 16141 69 4860 15147 16143
* 1392 5
spec 14994 5 14995
* 70 5
= 15769 1392
refl 16147
law 16149
subst 16148 70 1392 15002 16150
= 1 15769
spec 7161 5 15007
subst 16152 16147 16138 16153 16150
subst 16139 16147 16145 16151 16154
subst 16139 16145 16140 16146 16155
subst 16139 16140 15242 16144 16156
= 16117 359
refl 83
law 16159
subst 16158 59 64 14975 16160
subst 16128 16138 15242 16157 16161
subst 16128 15242 13924 16137 16162
refl 16116
law 16164
subst 16127 83 13924 16163 16165
subst 16119 16120 452 16126 16166
spec 14303 59 14304
subst 16115 16116 452 16167 16168
gen 16169
gen 16170
gen 16171
gen 16172
mp 457 16113 16173
intro 16174
spec 439 1 2036
mp 350 16176 2036
* 173 1
* 17 14883
s 16179
= 16178 16180
imp 16181 89
all 16182
imp 16183 89
s 59
* 6 16185
= 16186 443
spec 16182 16185 2036
s 64
* 198 16189
* 1 1
* 1 16191
s 16192
= 16190 16193
subst 1885 5 198 2036 2767
* 6 5
s 16196
* 9901 16197
= 16198 1
+ 16191 16192
+ 16191 16200
+ 16191 16201
+ 1 16202
+ 1 16203
+ 1 16204
+ 51 16205
+ 51 16206
* 198 198
* 198 16208
s 16209
* 6 6
* 6 16211
s 16212
= 1 16213
= 16213 1
+ 16206 51
+ 441 442
+ 441 16217
+ 441 16218
+ 5 16219
+ 5 16220
+ 5 16221
+ 51 16222
+ 16223 51
= 16224 1
+ 16205 51
+ 51 16226
+ 16222 51
+ 51 16228
= 16229 337
= 16228 1
+ 51 16204
+ 1 16232
spec 14423 16204 14425
+ 16204 51
+ 1 16235
+ 16221 51
+ 5 16237
= 16238 8
= 16237 1
+ 51 16203
+ 1 16241
spec 14423 16203 14425
+ 16203 51
+ 1 16244
+ 16220 51
+ 5 16246
= 16247 8
= 16246 1
+ 51 16202
+ 1 16250
spec 14423 16202 14425
+ 16202 51
+ 1 16253
+ 16219 51
+ 5 16255
= 16256 8
= 16255 1
+ 51 16201
+ 16191 16259
+ 441 337
+ 441 1
+ 51 16262
= 16261 16263
+ 14883 8
+ 14883 1
+ 5 16266
= 16265 16267
all 16268
spec 34 16191 2036
spec 16269 51 16270
spec 16264 16201 16271
+ 16201 51
+ 16191 16273
+ 16218 51
+ 441 16275
= 16276 16262
= 16275 1
+ 51 16200
+ 16191 16279
spec 16264 16200 16271
+ 16200 51
+ 16191 16282
+ 16217 51
+ 441 16284
= 16285 16262
= 16284 1
+ 51 16192
+ 16191 16288
spec 16264 16192 16271
+ 16192 51
+ 16191 16291
+ 442 51
+ 441 16293
= 16294 16262
+ 442 1
+ 1 442
= 16296 16297
spec 15 16192 2036
spec 16298 51 16299
refl 16292
law 16301
subst 16295 16291 16288 16300 16302
+ 16217 1
+ 441 16296
= 16304 16305
+ 14883 5
+ 16307 1
= 16308 16265
all 16309
spec 23 16191 2036
spec 16310 16192 16311
spec 16306 51 16312
subst 16287 16292 16289 16303 16313
subst 16287 16289 16279 16290 16314
refl 16283
law 16316
subst 16286 16282 16279 16315 16317
+ 16218 1
+ 441 16304
= 16319 16320
spec 16310 16200 16311
spec 16321 51 16322
subst 16278 16283 16280 16318 16323
subst 16278 16280 16259 16281 16324
refl 16274
law 16326
subst 16277 16273 16259 16325 16327
+ 16219 1
+ 441 16319
= 16329 16330
spec 16310 16201 16311
spec 16331 51 16332
subst 16258 16274 16260 16328 16333
subst 16258 16260 16250 16272 16334
refl 16254
law 16336
subst 16257 16253 16250 16335 16337
+ 16220 1
+ 5 16329
= 16339 16340
spec 22 16202 12965
spec 16341 51 16342
subst 16249 16254 16251 16338 16343
subst 16249 16251 16241 16252 16344
refl 16245
law 16346
subst 16248 16244 16241 16345 16347
+ 16221 1
+ 5 16339
= 16349 16350
spec 22 16203 12965
spec 16351 51 16352
subst 16240 16245 16242 16348 16353
subst 16240 16242 16232 16243 16354
refl 16236
law 16356
subst 16239 16235 16232 16355 16357
+ 16222 1
+ 5 16349
= 16359 16360
spec 22 16204 12965
spec 16361 51 16362
subst 16231 16236 16233 16358 16363
subst 16231 16233 16206 16234 16364
refl 16227
law 16366
subst 16230 16226 16206 16365 16367
+ 16223 1
+ 51 16359
= 16369 16370
spec 14930 16205 14931
spec 16371 51 16372
subst 16225 16227 16207 16368 16373
s 16206
= 1 16224
+ 16206 0
s 16377
+ 16223 0
s 16379
= 16380 198
add0 16206
law 16382
refl 16378
law 16384
subst 16381 16377 16206 16383 16385
addS 16206 0
law 16387
subst 16225 16378 16375 16386 16388
refl 16216
law 16390
subst 16376 16216 16375 16389 16391
= 16213 198
= 16212 1
+ 1 16191
+ 1 16395
+ 51 16396
* 337 16397
+ 5 441
+ 5 16399
+ 51 16400
* 5372 16401
= 16402 1
+ 1 16201
+ 16397 16404
+ 5 16218
+ 16401 16406
= 16407 1
+ 16396 16404
+ 51 16409
+ 16400 16406
+ 51 16411
= 16412 337
= 16411 1
+ 16395 16404
+ 1 16415
+ 16399 16406
+ 5 16417
= 16418 8
= 16417 1
+ 16191 16404
+ 1 16421
+ 441 16406
+ 5 16423
= 16424 8
+ 441 8
+ 5 16262
= 16426 16427
spec 16269 1 16270
spec 16428 16201 16429
refl 16422
law 16431
subst 16425 16421 16203 16430 16432
+ 16399 1
= 16434 16427
spec 22 16191 12965
spec 16435 16404 16436
subst 16420 16422 16204 16433 16437
refl 16416
law 16439
subst 16419 16415 16204 16438 16440
+ 16400 1
+ 5 16434
= 16442 16443
spec 22 16395 12965
spec 16444 16404 16445
subst 16414 16416 16205 16441 16446
refl 16410
law 16448
subst 16413 16409 16205 16447 16449
+ 16401 1
+ 51 16442
= 16451 16452
spec 14930 16396 14931
spec 16453 16404 16454
subst 16408 16410 16206 16450 16455
* 51 16397
* 1 16397
+ 16457 16458
* 51 16401
* 5 16401
+ 16460 16461
= 16462 1
+ 16397 16458
+ 16401 16461
= 16465 16451
= 16461 1
* 1 16396
+ 52 16468
* 5 16400
+ 13016 16470
= 16471 1
+ 1 16468
+ 5 16470
= 16474 8
= 16470 1
* 1 16395
+ 16191 16477
* 5 16399
+ 441 16479
= 16480 16262
* 5 8
+ 441 59
= 16482 16483
spec 73 1 13069
spec 16484 16191 16485
refl 16478
law 16487
subst 16481 16477 16200 16486 16488
spec 16484 16395 16485
subst 16476 16478 16201 16489 16490
refl 16473
law 16492
subst 16475 16468 16201 16491 16493
+ 1 16470
= 16471 16495
refl 16469
law 16497
subst 16496 52 1 2700 16498
subst 16472 16473 16404 16494 16499
spec 13083 16396 13084
subst 16467 16469 16404 16500 16501
refl 16464
law 16503
subst 16466 16458 16404 16502 16504
+ 1 16461
= 16462 16506
= 16460 1
* 51 16396
+ 15049 16509
* 51 16400
+ 15049 16511
= 16512 1
+ 51 16509
+ 51 16511
= 16515 337
= 16511 1
* 51 16395
+ 55 16518
* 51 16399
+ 266 16520
= 16521 1
+ 1 16518
+ 5 16520
= 16524 8
= 16520 1
* 51 16191
+ 55 16527
* 51 441
+ 266 16529
= 16530 1
+ 1 16527
+ 5 16529
= 16533 8
spec 56 16191 2036
refl 16532
law 16536
subst 16534 16527 16191 16535 16537
+ 1 16529
= 16530 16539
refl 16528
law 16541
subst 16540 55 1 3884 16542
subst 16531 16532 16395 16538 16543
spec 14391 1 14392
spec 14390 16191 16545
subst 16526 16528 16395 16544 16546
refl 16523
law 16548
subst 16525 16518 16395 16547 16549
+ 1 16520
= 16521 16551
refl 16519
law 16553
subst 16552 55 1 3884 16554
subst 16522 16523 16396 16550 16555
spec 14390 16395 16545
subst 16517 16519 16396 16556 16557
refl 16514
law 16559
subst 16516 16509 16396 16558 16560
+ 1 16511
= 16512 16562
refl 16510
law 16564
subst 16563 15049 51 15064 16565
subst 16513 16514 16397 16561 16566
spec 15071 16396 15072
subst 16508 16510 16397 16567 16568
refl 16459
law 16570
subst 16507 16457 16397 16569 16571
subst 16463 16464 16405 16505 16572
spec 5376 1 5377
spec 5375 16397 16574
subst 16403 16459 16405 16573 16575
subst 16403 16405 16206 16456 16576
* 337 16208
* 5372 16211
= 16579 5373
= 16211 1
* 337 337
* 5372 5372
= 16583 1
+ 337 16395
spec 14929 16395 15506
* 1 337
+ 15069 16587
* 51 5372
* 5 5372
+ 16589 16590
= 16591 1
+ 337 16587
+ 5372 16590
= 16594 14928
= 16590 1
+ 52 16191
+ 13016 441
+ 1 441
= 16598 16599
refl 16597
law 16601
subst 16600 52 1 2700 16602
spec 13083 1 13084
subst 16596 16597 16395 16603 16604
refl 16593
law 16606
subst 16595 16587 16395 16605 16607
+ 1 16590
= 16591 16609
= 16589 1
+ 15049 266
= 16612 1
+ 51 55
+ 51 266
= 16615 337
refl 16614
law 16617
subst 16616 55 1 3884 16618
+ 1 266
= 16612 16620
refl 15070
law 16622
subst 16621 15049 51 15064 16623
subst 16613 16614 337 16619 16624
spec 15071 1 15072
subst 16611 15070 337 16625 16626
refl 16588
law 16628
subst 16610 15069 337 16627 16629
subst 16592 16593 16585 16608 16630
spec 5375 337 16574
subst 16584 16588 16585 16631 16632
subst 16584 16585 16397 16586 16633
* 337 198
* 5372 6
= 16636 5373
refl 16635
law 16638
subst 16637 198 337 4482 16639
* 1 6
= 16211 16641
refl 16208
law 16643
subst 16642 198 337 4482 16644
subst 16581 16635 16582 16640 16645
subst 16581 16582 16397 16634 16646
refl 16578
law 16648
subst 16580 16208 16397 16647 16649
* 1 16211
= 16212 16651
refl 16209
law 16653
subst 16652 198 337 4482 16654
subst 16394 16578 16398 16650 16655
subst 16394 16398 16206 16577 16656
refl 16210
law 16658
subst 16393 16209 16206 16657 16659
subst 16215 16375 16216 16392 16660
subst 16215 16216 16207 16374 16661
subst 16214 16210 16207 16662 16659
+ 51 337
+ 51 16395
* 16664 16665
+ 51 5372
+ 51 16399
* 16667 16668
= 16669 1
+ 1 16404
+ 51 16671
+ 16665 16672
+ 5 16406
+ 51 16674
+ 16668 16675
= 16676 1
+ 16395 16672
+ 51 16678
+ 16399 16675
+ 51 16680
= 16681 337
= 16680 1
+ 16191 16672
+ 1 16684
+ 441 16675
+ 5 16686
= 16687 8
= 16686 1
+ 16191 16671
+ 51 16690
+ 441 16674
+ 51 16692
= 16693 337
= 16692 1
spec 16428 16404 16429
subst 16695 16422 16204 16433 16696
refl 16691
law 16698
subst 16694 16690 16204 16697 16699
spec 16264 16671 16271
subst 16689 16691 16232 16700 16701
refl 16685
law 16703
subst 16688 16684 16232 16702 16704
spec 16435 16672 16436
subst 16683 16685 16233 16705 16706
subst 16683 16233 16206 16234 16707
refl 16679
law 16709
subst 16682 16678 16206 16708 16710
+ 16668 1
+ 51 16434
= 16712 16713
spec 14930 16395 14931
spec 16714 16672 16715
subst 16677 16679 16207 16711 16716
* 51 16665
* 337 16665
+ 16718 16719
* 51 16668
* 5372 16668
+ 16721 16722
= 16723 1
+ 16665 16719
+ 16668 16722
= 16726 16712
= 16722 1
+ 1 16200
+ 16665 16729
+ 5 16217
+ 16668 16731
= 16732 1
+ 16395 16729
+ 51 16734
+ 16399 16731
+ 51 16736
= 16737 337
= 16736 1
+ 16191 16729
+ 1 16740
+ 441 16731
+ 5 16742
= 16743 8
spec 16428 16200 16429
refl 16741
law 16746
subst 16744 16740 16404 16745 16747
spec 16435 16729 16436
subst 16739 16741 16671 16748 16749
refl 16735
law 16751
subst 16738 16734 16671 16750 16752
spec 16714 16729 16715
subst 16733 16735 16672 16753 16754
* 1 16665
+ 16718 16756
* 5 16668
+ 16721 16758
= 16759 1
+ 16665 16756
+ 16668 16758
= 16762 16712
= 16758 1
+ 52 16477
+ 13016 16479
= 16766 1
+ 1 16477
+ 5 16479
= 16769 8
refl 16768
law 16771
subst 16770 16477 16200 16486 16772
+ 1 16479
= 16766 16774
refl 16765
law 16776
subst 16775 52 1 2700 16777
subst 16767 16768 16729 16773 16778
spec 13083 16395 13084
subst 16764 16765 16729 16779 16780
refl 16761
law 16782
subst 16763 16756 16729 16781 16783
+ 1 16758
= 16759 16785
= 16721 1
+ 15049 16518
+ 15049 16520
= 16789 1
+ 51 16518
+ 51 16520
= 16792 337
refl 16791
law 16794
subst 16793 16518 16395 16547 16795
= 16789 16551
refl 16788
law 16798
subst 16797 15049 51 15064 16799
subst 16790 16791 16665 16796 16800
spec 15071 16395 15072
subst 16787 16788 16665 16801 16802
refl 16757
law 16804
subst 16786 16718 16665 16803 16805
subst 16760 16761 16730 16784 16806
spec 5375 16665 16574
subst 16728 16757 16730 16807 16808
subst 16728 16730 16672 16755 16809
refl 16725
law 16811
subst 16727 16719 16672 16810 16812
+ 1 16722
= 16723 16814
refl 16720
law 16816
subst 16815 16718 16665 16803 16817
subst 16724 16725 16673 16813 16818
* 16667 1
+ 55 5373
= 16820 16821
spec 5376 337 5377
spec 16822 16665 16823
subst 16670 16720 16673 16819 16824
subst 16670 16673 16207 16717 16825
* 198 1
s 16827
* 16664 16828
* 16667 16197
= 16830 16820
= 16197 1
+ 16395 51
+ 16399 51
= 16834 1
+ 51 16191
+ 1 16836
spec 14423 16191 14425
+ 16191 51
+ 1 16839
+ 441 51
+ 5 16841
= 16842 8
= 16262 16599
spec 15 16191 2036
spec 16844 51 16845
refl 16840
law 16847
subst 16843 16839 16836 16846 16848
spec 16435 51 16436
subst 16835 16840 16837 16849 16850
subst 16835 16837 16665 16838 16851
s 16395
= 1 16834
+ 16395 0
s 16855
+ 16399 0
s 16857
= 16858 198
add0 16395
law 16860
refl 16856
law 16862
subst 16859 16855 16395 16861 16863
addS 16395 0
law 16865
subst 16835 16856 16853 16864 16866
refl 16833
law 16868
subst 16854 16833 16853 16867 16869
= 16197 198
= 16196 1
* 337 1
* 5372 5
= 16874 1
+ 55 16191
+ 266 441
= 16877 16599
refl 16876
law 16879
subst 16878 55 1 3884 16880
spec 5375 1 16574
subst 16875 16876 16395 16881 16882
= 16196 64
refl 16827
law 16885
subst 16884 198 337 4482 16886
subst 16872 16873 16395 16883 16887
refl 16828
law 16889
subst 16871 16827 16395 16888 16890
subst 16832 16853 16833 16870 16891
subst 16832 16833 16665 16852 16892
refl 16829
law 16894
subst 16831 16828 16665 16893 16895
* 1 16197
= 16198 16897
s 198
= 9901 1
+ 337 51
+ 5372 51
= 16902 1
+ 51 4453
+ 51 4456
= 16905 337
refl 16904
law 16907
subst 16906 4453 337 4455 16908
spec 14929 51 15506
subst 16903 16904 16664 16909 16910
s 337
= 1 16902
+ 337 0
s 16914
+ 5372 0
s 16916
= 16917 198
add0 337
law 16919
refl 16915
law 16921
subst 16918 16914 337 16920 16922
addS 337 0
law 16924
subst 16903 16915 16912 16923 16925
refl 16901
law 16927
subst 16913 16901 16912 16926 16928
= 9901 198
refl 16899
law 16931
subst 16930 198 337 4482 16932
subst 16900 16912 16901 16929 16933
subst 16900 16901 16664 16911 16934
* 16899 16828
refl 16936
law 16937
subst 16898 16899 16664 16935 16938
subst 16199 16829 16666 16896 16939
subst 16199 16666 16207 16826 16940
subst 16199 16207 16210 16663 16941
subst 16194 198 5 16195 16942
mp 16187 16188 16943
intro 16944
mp 16184 2036 16945
intro 16946
gen 16947
mp 201 16177 16948
intro 16949
dne 16950
intro 16951
gen 16952
mp 449 16175 16953
intro 16954
spec 203 1 2036
mp 350 2659 2036
mp 2655 16957 2687
intro 16958
mp 197 16956 16959
intro 16960
gen 16961
mp 440 16955 16962
intro 16963
imp 427 89
all 16965
= 11614 17
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
imp 717 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
* 198 5
spec 417 16977 2036
spec 16976 17 16978
imp 725 89
all 16980
imp 16981 89
spec 16980 1 2036
imp 11621 725
* 482 1
+ 16985 5
= 16986 613
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
imp 9390 16991
imp 16992 89
imp 16993 9399
all 16994
= 420 620
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
imp 290 17000
imp 17001 89
= 620 292
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 290 17007
imp 17008 89
imp 17002 17009
all 17010
all 17011
spec 431 117 2036
spec 17012 17 17013
spec 16995 5 17014
spec 16984 1 17015
mp 427 17016 2036
mp 299 16983 17017
intro 17018
mp 16982 2036 17019
intro 17020
gen 17021
mp 16966 16979 17022
intro 17023
dne 17024
gen 17025
gen 17026
gen 17027
mp 438 16964 17028
intro 17029
mp 426 2036 11760
intro 17031
dne 17032
mp 290 2036 17033
mp 424 2036 2036
intro 17035
intro 17036
mp 426 2036 17037
intro 17038
dne 17039
spec 565 1 2036
= 1 11773
subst 17042 420 132 2036 11781
subst 4922 420 292 11782 17043
mp 293 17041 17044
intro 17045
mp 567 2036 17046
intro 17047
gen 17048
mp 423 17040 17049
intro 17050
dne 17051
mp 296 17034 17052
intro 17053
intro 17054
gen 17055
gen 17056
gen 17057
gen 17058
mp 432 17030 17059
intro 17060
= 406 173
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
imp 404 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
imp 416 17071
all 17072
+ 16178 5
= 17074 0
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
imp 4255 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
ind 416
+ 58 0
= 17086 0
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 341 17091
imp 17092 89
spec 17082 0 2036
mp 341 2036 15450
* 198 0
+ 17096 0
= 17097 0
spec 17088 0 2036
* 6 0
+ 17100 0
= 17101 1
mul0 198
law 17103
add0 17096
law 17105
subst 17102 17096 0 17104 17106
mp 17098 17099 17107
intro 17108
mp 17090 17095 17109
intro 17110
mp 17093 17094 17111
intro 17112
mp 17084 17085 17113
+ 672 5
= 17115 400
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 14561 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
mp 410 2036 2036
intro 17126
intro 17127
mp 412 2036 17128
intro 17129
dne 17130
+ 11818 5
= 17132 662
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
imp 14648 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
= 6 400
imp 17143 89
= 9604 662
imp 17145 89
all 17146
imp 17147 89
+ 672 173
= 17149 400
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 17148 17154
imp 17155 89
spec 17140 6 2036
imp 15483 89
= 9609 5
imp 17159 89
all 17160
imp 17161 89
imp 17158 17162
imp 4285 17163
spec 215 6 2036
spec 17164 400 17165
mp 10945 17166 2036
mp 17144 17167 2036
mp 17148 2036 17168
+ 405 6
= 17170 173
spec 17151 1 2036
+ 669 173
= 17173 1
s 406
s 11803
= 17176 198
refl 17175
law 17178
subst 17177 406 17 2036 17179
addS 405 5
law 17181
subst 17174 17175 173 17180 17182
mp 17171 17172 17183
intro 17184
mp 17153 17169 17185
intro 17186
mp 17156 17157 17187
intro 17188
mp 17142 2036 17189
intro 17190
+ 672 0
= 17192 400
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 12540 17197
imp 17198 89
spec 17140 0 2036
spec 341 117 2036
mp 12540 2036 17201
* 400 198
+ 17203 0
= 17204 173
spec 17194 198 2036
+ 12239 0
= 17207 1
+ 405 400
= 12081 1
+ 64 1
+ 64 173
= 17211 17212
= 1 662
= 1 173
refl 6
law 17216
subst 17215 6 400 2036 17217
refl 400
law 17219
subst 17214 400 6 17218 17220
+ 58 6
refl 17222
law 17223
subst 17213 6 400 17221 17224
subst 17210 17170 173 17183 17225
mulS 400 1
law 17227
add0 17203
law 17229
subst 17208 17203 17209 17228 17230
subst 17208 17209 173 17226 17231
mp 17205 17206 17232
intro 17233
mp 17196 17202 17234
intro 17235
mp 17199 17200 17236
intro 17237
mp 17142 2036 17238
intro 17239
mp 17144 17191 17240
intro 17241
dne 17242
mp 17142 2036 17243
intro 17244
gen 17245
mp 409 17131 17246
intro 17247
dne 17248
intro 17249
mp 412 2036 11972
intro 17251
dne 17252
mp 404 17250 17253
mp 17125 2036 17254
intro 17255
gen 17256
mp 415 2036 17257
intro 17258
dne 17259
intro 17260
gen 17261
mp 17073 17114 17262
gen 17263
mp 418 17061 17264
intro 17265
= 8 400
imp 17267 89
all 17268
imp 17269 89
imp 17270 258
imp 350 17271
all 17272
imp 17273 389
imp 17274 89
imp 17275 89
imp 350 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 397 17281
all 17282
imp 221 89
all 17284
imp 17285 89
imp 17286 258
imp 350 17287
all 17288
imp 17289 205
imp 17290 89
imp 17291 89
imp 350 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
ind 397
= 59 173
imp 17299 89
all 17300
imp 17301 89
imp 17286 17302
imp 350 17303
all 17304
imp 107 89
imp 17305 17306
imp 17307 89
imp 17308 89
imp 341 17309
imp 17310 89
spec 17295 198 2036
spec 2671 0 3530
mp 350 17313 2036
mp 17286 17314 2036
mp 3520 3521 17315
intro 17316
dne 17317
intro 17318
intro 17319
gen 17320
mp 17305 2036 17321
mp 107 17322 11596
intro 17323
mp 17308 17095 17324
intro 17325
mp 17311 17312 17326
intro 17327
mp 17297 17298 17328
= 8 662
imp 17330 89
all 17331
imp 17332 89
imp 17333 258
imp 350 17334
all 17335
imp 736 89
imp 17336 17337
imp 17338 89
imp 17339 89
imp 350 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
* 5 173
= 337 17346
imp 17347 89
all 17348
imp 17349 89
* 17 400
= 59 17351
imp 17352 89
all 17353
imp 17354 89
imp 17270 17355
imp 350 17356
all 17357
= 118 17346
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
imp 17358 17363
imp 17364 89
imp 17365 89
imp 17350 17366
imp 17367 89
spec 17343 16641 2036
= 337 173
imp 17370 89
all 17371
imp 17372 89
spec 356 6 3019
mp 350 17374 2036
spec 341 5 2036
mp 17373 17375 17376
mp 17350 2036 17377
imp 17215 89
= 70 117
imp 17380 89
all 17381
imp 17382 89
= 70 153
imp 17384 89
all 17385
imp 17386 89
imp 17383 17387
spec 370 1 2036
spec 369 5 17389
spec 17388 173 17390
imp 465 517
imp 350 17392
spec 17393 1 2036
mp 350 17394 2036
spec 372 17 14766
spec 214 173 12334
mp 17270 17397 2036
mp 17379 17398 2036
mp 404 17396 17399
mp 385 17395 17400
mp 258 17391 17401
mp 17355 2036 17402
intro 17403
= 64 17346
spec 17353 5 2036
= 1392 17351
subst 2684 1 173 2036 2686
* 1 400
= 405 17409
spec 66 173 2036
spec 17410 5 17411
subst 17407 173 1 17408 17412
mp 17405 17406 17413
intro 17414
mp 17355 2036 17415
intro 17416
mp 17379 17404 17417
intro 17418
dne 17419
intro 17420
intro 17421
gen 17422
mp 17358 2036 17423
= 8 17346
imp 17425 89
all 17426
imp 17427 89
spec 2850 1 2851
spec 12485 16641 17429
mp 126 17430 2036
spec 380 1 2036
spec 379 6 17432
mp 17373 17433 17376
mp 17428 17431 17434
mp 17362 17424 17435
intro 17436
mp 17365 17378 17437
intro 17438
mp 17368 17369 17439
intro 17440
intro 17441
mp 126 2036 2036
intro 17443
intro 17444
mp 390 2036 17445
intro 17446
dne 17447
mp 126 17442 17448
intro 17449
mp 388 2036 2036
intro 17451
intro 17452
mp 390 2036 17453
intro 17454
dne 17455
mp 388 17450 17456
intro 17457
mp 391 2036 2036
intro 17459
intro 17460
mp 393 2036 17461
intro 17462
dne 17463
mp 391 17458 17464
intro 17465
mp 393 2036 10902
intro 17467
dne 17468
mp 350 17466 17469
intro 17470
mp 394 17471 2036
mp 17345 2036 17472
intro 17473
gen 17474
mp 396 2036 17475
intro 17476
dne 17477
intro 17478
gen 17479
mp 17283 17329 17480
gen 17481
mp 399 17266 17482
intro 17483
+ 13019 1
= 17485 69
imp 17486 89
all 17487
imp 17488 89
= 25 13019
imp 17490 89
all 17491
imp 17492 89
= 118 13812
imp 17494 89
all 17495
imp 17496 89
+ 13812 1
= 17498 5
imp 17499 89
all 17500
imp 17501 89
imp 17502 126
imp 17497 17503
spec 12486 13016 12487
spec 17504 59 17505
= 5 13016
spec 12341 13016 12342
= 1 13019
refl 13016
law 17510
subst 17509 13016 5 7746 17511
mp 17507 17508 17512
mp 17493 17506 17513
= 17498 153
imp 17515 89
all 17516
imp 17517 89
imp 350 17518
imp 14583 17519
= 152 2854
imp 17521 89
all 17522
imp 17523 89
imp 113 17524
imp 12532 17525
all 17526
= 4500 153
imp 17528 89
all 17529
imp 17530 89
imp 113 17531
imp 3987 17532
all 17533
all 17534
spec 162 5 2036
spec 17535 5 17536
spec 17527 51 17537
spec 17520 1 17538
mp 10937 17539 10939
mp 350 17540 2036
mp 17489 17514 17541
intro 17542
gen 17543
gen 17544
mp 381 17484 17545
intro 17546
+ 8016 1
= 17548 4456
imp 17549 89
all 17550
imp 17551 89
= 8067 18
imp 17553 89
all 17554
imp 17555 89
imp 17556 1342
all 17557
spec 171 5 2036
spec 17558 1 17559
spec 169 51 17560
= 174 4456
imp 17562 89
all 17563
imp 17564 89
= 17548 173
imp 17566 89
all 17567
imp 17568 89
+ 5383 1
= 17570 400
imp 17571 89
all 17572
imp 17573 89
= 17570 5
imp 17575 89
all 17576
imp 17577 89
imp 4285 17578
imp 17574 17579
+ 5388 1
= 17581 17
imp 17582 89
all 17583
imp 17584 89
= 17581 5
imp 17586 89
all 17587
imp 17588 89
imp 113 17589
imp 17585 17590
all 17591
spec 130 4456 2036
spec 17592 6 17593
spec 17580 4453 17594
= 4456 6
imp 15486 17578
spec 115 4456 2036
spec 17597 6 17598
subst 17215 6 5372 15499 17217
subst 15486 5372 6 17600 15484
mp 17596 17599 17601
mp 17569 17595 17602
= 7 4456
imp 17604 89
all 17605
imp 17606 89
= 766 173
imp 17608 89
all 17609
imp 17610 89
imp 191 4285
imp 17611 17612
spec 8809 198 8810
spec 17613 4453 17614
mp 178 17615 2036
= 198 4453
spec 4448 4453 4449
subst 4457 4453 337 4455 4473
subst 4447 337 4453 17619 4482
mp 17617 17618 17620
mp 17607 17616 17621
mp 17565 17603 17622
mp 17552 17561 17623
intro 17624
gen 17625
gen 17626
mp 374 17547 17627
intro 17628
= 1440 450
imp 17630 89
all 17631
imp 17632 89
* 117 64
= 17634 69
spec 17631 64 2036
* 132 4860
= 17637 1
* 359 5
* 2854 17
= 17640 1392
refl 17639
law 17642
subst 17641 359 17 2036 17643
= 1 17640
spec 7939 5 7940
subst 17645 17639 17634 17646 17643
subst 17638 17639 69 17644 17647
mp 17635 17636 17648
intro 17649
mp 17633 2036 17650
intro 17651
gen 17652
mp 362 2036 17653
intro 17654
dne 17655
intro 17656
gen 17657
gen 17658
gen 17659
mp 371 17629 17660
intro 17661
+ 15049 1
= 17663 69
imp 17664 89
all 17665
imp 17666 89
= 337 15049
imp 17668 89
all 17669
imp 17670 89
= 17663 5
imp 17672 89
all 17673
imp 17674 89
imp 17675 350
imp 17671 17676
spec 2672 15049 2673
spec 17677 59 17678
= 51 15049
imp 2708 350
spec 115 51 2036
spec 17681 15049 17682
= 1 15049
refl 15049
law 17685
subst 17684 15049 51 15064 17686
mp 17680 17683 17687
mp 17671 17679 17688
= 17663 153
imp 17690 89
all 17691
imp 17692 89
imp 350 17693
imp 594 17694
= 12551 2854
imp 17696 89
all 17697
imp 17698 89
imp 113 17699
imp 461 17700
all 17701
spec 12566 5 12567
spec 17702 51 17703
spec 17695 1 17704
mp 346 17705 2036
mp 350 17706 2036
mp 17667 17689 17707
intro 17708
intro 17709
gen 17710
gen 17711
mp 358 17662 17712
intro 17713
imp 102 341
spec 180 0 2036
spec 17715 1 17716
mp 102 17717 2866
gen 17718
mp 342 17714 17719
intro 17720
= 51 273
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
imp 271 17726
imp 17727 89
= 51 292
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 290 17733
imp 17734 89
s 7150
+ 17736 1
= 17737 306
imp 17738 89
all 17739
imp 17740 89
+ 311 7150
= 51 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 17741 17747
imp 17748 89
imp 17735 17749
imp 284 17750
all 17751
all 17752
imp 17728 89
imp 17753 17754
imp 17755 89
imp 17756 89
imp 17728 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
spec 333 51 2036
s 15049
= 265 17764
imp 17765 89
all 17766
imp 17767 89
* 1 17764
+ 17769 51
= 51 17770
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
imp 17768 17775
imp 17776 89
* 173 51
s 17778
= 7 17779
imp 17780 89
all 17781
imp 17782 89
* 1 17779
+ 17784 5
= 51 17785
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
imp 17783 17790
imp 17791 89
+ 5217 1
* 304 51
s 17794
= 17793 17795
imp 17796 89
all 17797
imp 17798 89
* 1 17795
+ 17800 5197
= 51 17801
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
imp 17799 17806
imp 17807 89
imp 17792 17808
imp 284 17809
all 17810
all 17811
imp 17777 89
imp 17812 17813
imp 17814 89
imp 17815 89
imp 17777 17816
imp 17817 89
spec 17760 51 2036
+ 264 0
= 17820 17764
spec 17766 0 2036
= 17820 1
+ 51 51
= 1 17764
= 17764 1
= 1 17824
= 17824 1
+ 51 0
s 17829
= 17830 198
add0 51
law 17832
refl 17830
law 17834
subst 17831 17829 51 17833 17835
addS 51 0
law 17837
subst 17828 17830 264 17836 17838
refl 17824
law 17840
subst 17827 17824 264 17839 17841
= 17764 198
refl 17764
law 17844
subst 17843 15049 51 15064 17845
subst 17826 264 17824 17842 17846
subst 17825 17764 17824 17847 17845
+ 17824 0
add0 17824
law 17850
= 17820 4459
refl 17820
law 17853
subst 17852 264 17824 17842 17854
subst 17823 17849 17824 17851 17855
subst 17823 17824 17764 17848 17856
mp 17821 17822 17857
intro 17858
mp 17768 2036 17859
* 0 17764
+ 17861 51
= 51 17862
spec 17772 0 2036
= 1 17862
= 17862 1
+ 0 51
spec 3 51 2036
= 17862 4453
= 17861 1
* 0 17824
spec 49 17824 2036
= 17861 48
refl 17861
law 17874
subst 17873 17764 17824 17847 17875
subst 17870 17871 0 17872 17876
refl 17862
law 17878
subst 17869 17861 0 17877 17879
subst 17866 17867 51 17868 17880
subst 17865 17862 51 17881 17879
mp 17863 17864 17882
intro 17883
mp 17774 17860 17884
intro 17885
mp 17777 2036 17886
mp 17812 2036 11000
mp 17777 17888 17886
intro 17889
mp 17815 17887 17890
intro 17891
mp 17818 17819 17892
intro 17893
mp 17762 17763 17894
intro 17895
gen 17896
mp 336 17721 17897
intro 17898
= 59 5
imp 17900 89
all 17901
imp 17902 89
spec 260 1 2036
* 1 0
= 17905 0
spec 252 0 2036
mul0 1
law 17908
mp 17906 17907 17909
intro 17910
mp 254 17904 17911
spec 17901 51 2036
mp 53 17913 2700
intro 17914
mp 17903 17912 17915
intro 17916
gen 17917
mp 263 17899 17918
intro 17919
= 0 51
= 337 51
imp 17922 89
all 17923
imp 17924 89
spec 2657 51 2658
mp 17925 17926 2935
mp 240 2036 2036
intro 17928
intro 17929
mp 242 2036 17930
intro 17931
dne 17932
mp 238 17933 2036
subst 2655 1 51 17934 2687
mp 17921 17927 17935
intro 17936
dne 17937
intro 17938
dne 17939
intro 17940
mp 244 2036 17941
mp 237 2036 2036
intro 17943
intro 17944
mp 242 2036 17945
intro 17946
dne 17947
mp 236 17948 2036
intro 17949
mp 237 17942 17950
intro 17951
intro 17952
gen 17953
gen 17954
mp 250 17920 17955
intro 17956
imp 122 89
= 226 225
= 225 7120
= 17 117
imp 17960 17961
imp 15455 17962
= 7120 226
imp 17964 1622
imp 1342 17965
all 17966
spec 231 5 2036
spec 17967 17 17968
spec 17963 1 17969
imp 17337 465
spec 211 17 2036
spec 17971 5 17972
mp 17958 17973 2036
mp 476 17970 17974
* 117 6
= 1 17976
refl 225
law 17978
subst 17977 225 226 2036 17979
mp 17959 17975 17980
subst 1885 5 17 17981 2767
mp 37 2036 17982
intro 17983
= 7120 225
imp 17985 8483
imp 137 17986
* 132 198
= 17988 226
imp 17989 3267
imp 2843 17990
all 17991
spec 231 17 2036
spec 17992 5 17993
spec 17987 1 17994
mp 122 17995 2036
mp 227 17996 2036
mp 37 2036 17997
intro 17998
mp 17958 17984 17999
intro 18000
dne 18001
intro 18002
gen 18003
gen 18004
gen 18005
mp 235 17957 18006
intro 18007
= 16641 0
= 132 133
= 1 5393
refl 5391
law 18012
subst 18011 5391 117 5397 18013
subst 18010 0 1 2687 18014
subst 5648 118 17 2036 18015
intro 18016
= 17211 0
= 13649 0
imp 18019 196
spec 223 64 2036
spec 18020 1 18021
+ 4860 5
= 18023 1
= 1 17346
mulS 1 5
law 18026
refl 16641
law 18028
subst 18025 16641 17211 18027 18029
subst 18024 16641 0 2036 18030
mp 18018 18022 18031
mp 196 18017 18032
intro 18033
+ 17976 16641
+ 17976 0
= 18035 18036
+ 1 17346
= 18038 4459
= 17346 0
imp 18039 18040
+ 1 17351
= 18042 13
= 17351 5
imp 18043 18044
all 18045
spec 46 16641 2036
spec 18046 0 18047
spec 18041 17976 18048
* 132 173
+ 18050 17346
= 18051 1
* 118 6
* 8066 173
= 18054 1
* 17 6
* 117 173
= 18057 1
+ 18050 0
= 1 18059
add0 17976
law 18061
refl 18036
law 18063
subst 18060 18036 17976 18062 18064
= 1 18050
refl 17976
law 18067
subst 18066 17976 18056 2036 18068
subst 18058 17976 18036 18065 18069
* 1 173
= 18054 18071
refl 18053
law 18073
subst 18072 118 17 2036 18074
subst 18055 18056 18036 18070 18075
+ 5197 117
+ 64 18077
+ 1 18078
= 1 18054
* 8017 5372
+ 5 132
* 18082 7989
= 18083 1
+ 1 64
+ 18085 18077
+ 15729 1
+ 5 13649
= 18087 18088
spec 22 64 12965
spec 18089 18077 18090
* 1 5372
* 117 5372
+ 18092 18093
* 5 7989
* 132 7989
+ 18095 18096
= 18097 1
+ 18085 18093
+ 15729 18096
= 18100 18087
= 18096 1
+ 117 5197
spec 5385 5197 5386
+ 13812 153
* 132 51
+ 18106 151
= 18107 1
+ 117 153
+ 132 151
= 18110 133
refl 18109
law 18112
subst 18111 153 5197 5211 18113
= 18107 5362
spec 53 117 2036
refl 18105
law 18117
subst 18115 13812 117 18116 18118
subst 18108 18109 18103 18114 18119
* 132 337
+ 18106 1440
= 18121 18122
spec 15796 51 15797
spec 18123 5 18124
subst 18102 18105 18103 18120 18125
subst 18102 18103 18077 18104 18126
refl 18099
law 18128
subst 18101 18093 18077 18127 18129
+ 1 18096
= 18097 18131
= 18095 1
+ 52 64
+ 13016 4860
+ 1 4860
= 18135 18136
refl 18134
law 18138
subst 18137 52 1 2700 18139
spec 13083 5 13084
subst 18133 18134 18085 18140 18141
refl 18094
law 18143
subst 18132 18092 18085 18142 18144
subst 18098 18099 18086 18130 18145
* 18082 1
+ 59 1440
= 18147 18148
spec 79 117 13094
spec 18149 5372 18150
subst 18084 18094 18086 18146 18151
subst 18084 18086 18079 18091 18152
* 8017 6
* 18082 173
= 18155 18147
refl 18154
law 18157
subst 18156 6 5372 15499 18158
spec 5385 1 5386
subst 18072 118 8017 18160 18074
subst 18055 18154 18081 18159 18161
subst 18055 18081 18079 18153 18162
subst 18080 18053 18079 18163 18074
+ 18077 18085
+ 5202 132
+ 18166 15729
= 18167 1
+ 64 117
+ 1 18169
+ 5197 18170
+ 4860 132
+ 5 18172
+ 5202 18173
= 18174 1
+ 5197 18169
+ 1 18176
+ 5202 18172
+ 5 18178
= 18179 8
+ 5202 13649
+ 4860 5203
= 18181 18182
spec 15902 64 15903
spec 18183 117 18184
refl 18177
law 18186
subst 18180 18176 18078 18185 18187
spec 15902 1 15903
spec 14917 18169 18189
subst 18175 18177 18079 18188 18190
+ 117 18085
+ 5197 18192
+ 132 15729
+ 5202 18194
= 18195 5203
= 18194 1
+ 117 64
+ 1 18198
+ 132 4860
+ 5 18200
= 18201 8
spec 5385 64 5386
refl 18199
law 18204
subst 18202 18198 18169 18203 18205
spec 8050 64 13419
subst 18197 18199 18170 18206 18207
refl 18193
law 18209
subst 18196 18192 18170 18208 18210
+ 18166 1
+ 5202 133
= 18212 18213
+ 898 5
+ 18215 1
= 18216 15898
all 18217
spec 23 5197 2036
spec 18218 117 18219
spec 18214 18085 18220
subst 18168 18193 18171 18211 18221
subst 18168 18171 18079 18191 18222
+ 18077 16641
+ 18166 17346
= 18225 18212
= 17346 1
= 17346 59
subst 18228 6 5372 15499 18029
subst 18227 18092 18085 18142 18229
refl 18224
law 18231
subst 18226 16641 18085 18230 18232
= 18051 18038
= 18050 1
= 18050 1440
subst 18236 6 5372 15499 18068
subst 18235 18093 18077 18127 18237
refl 18035
law 18239
subst 18234 17976 18077 18238 18240
subst 18052 18224 18165 18233 18241
subst 18052 18165 18079 18223 18242
subst 18052 18079 18053 18164 18243
subst 18052 18053 18036 18076 18244
mp 18037 18049 18245
mp 18009 18034 18246
mp 8483 2036 18247
intro 18248
gen 18249
mp 121 2036 18250
intro 18251
dne 18252
intro 18253
intro 18254
gen 18255
gen 18256
gen 18257
mp 232 18008 18258
intro 18259
+ 5 198
= 18261 0
= 198 0
imp 18262 18263
imp 222 18264
all 18265
= 4459 0
imp 18267 1480
ind 222
mp 18268 18269 4374
= 9 0
nz 8
law 18272
s 18
= 18274 1
+ 17 6
= 1 18276
addS 5 1
law 18278
refl 18261
law 18280
subst 18277 18261 9 18279 18281
subst 18275 18261 0 2036 18282
mp 18271 18273 18283
intro 18284
dne 18285
intro 18286
intro 18287
gen 18288
mp 18266 18270 18289
gen 18290
mp 224 18260 18291
intro 18292
spec 8809 1 8810
spec 4287 5 18294
spec 9888 1 9889
mp 113 18296 2036
mp 192 18297 2036
mp 191 18295 18298
mp 209 18299 2036
mp 10982 10983 18300
intro 18301
dne 18302
intro 18303
intro 18304
gen 18305
gen 18306
mp 220 18293 18307
intro 18308
mp 197 16956 2036
spec 1641 1 2036
+ 662 5
= 18312 1
= 1 138
refl 140
law 18315
subst 18314 140 17 2036 18316
subst 1697 17 140 18317 2715
= 18312 133
+ 51 8017
+ 117 198
+ 132 6
= 1 18322
= 18322 1
+ 132 5372
= 18325 1
+ 51 8066
= 18327 337
refl 8046
law 18329
subst 18328 118 8017 18160 18330
+ 132 337
+ 51 133
= 18332 18333
spec 13411 51 13412
spec 18334 1 18335
subst 18326 8046 18320 18331 18336
= 18322 133
refl 18321
law 18339
subst 18338 198 337 4482 18340
subst 18324 8045 18320 18337 18341
subst 18323 18321 18320 18342 18340
+ 5348 1
+ 5350 5
= 18345 1
+ 5350 1
= 18347 18333
spec 14930 117 14931
spec 18348 1 18349
subst 18346 8046 18320 18331 18350
= 18312 13
refl 766
law 18353
subst 18352 400 5348 5407 18354
subst 18313 18344 18320 18351 18355
subst 18313 18320 18321 18343 18356
subst 18319 198 5 16195 18357
subst 18313 140 17 18318 18358
mp 4278 18311 18359
intro 18360
mp 1643 2036 18361
intro 18362
gen 18363
mp 201 18310 18364
intro 18365
dne 18366
mp 4281 2036 18367
intro 18368
= 117 118
subst 18370 0 1 2687 7784
subst 9091 25 5 2036 18371
mp 37 2036 18372
intro 18373
dne 18374
mp 4281 2036 18375
intro 18376
mp 197 18369 18377
intro 18378
dne 18379
mp 4281 2036 18380
intro 18381
gen 18382
mp 112 2036 18383
intro 18384
dne 18385
intro 18386
intro 18387
gen 18388
gen 18389
mp 216 18309 18390
intro 18391
imp 191 89
= 8 173
imp 18394 89
all 18395
imp 18396 89
imp 18393 18397
all 18398
imp 211 18399
all 18400
imp 102 89
imp 18402 17286
all 18403
ind 211
mp 102 2036 2866
intro 18406
dne 18407
intro 18408
gen 18409
mp 18404 18405 18410
= 25 400
imp 18412 89
all 18413
imp 18414 89
spec 180 1 2036
spec 179 17 18416
spec 17971 1 2036
= 663 6
imp 18419 89
all 18420
imp 18421 89
imp 736 18422
spec 180 17 2036
spec 18423 1 18424
mp 126 18425 2036
subst 8806 198 5 16195 18426
mp 4281 2036 18427
intro 18428
mp 389 18418 18429
mp 385 18417 18430
subst 17333 198 5 16195 18431
mp 18415 2036 18432
intro 18433
gen 18434
mp 201 18310 18435
intro 18436
dne 18437
mp 18397 2036 18438
intro 18439
spec 102 6 2036
subst 17270 0 1 2687 18441
mp 18397 2036 18442
intro 18443
mp 197 18440 18444
intro 18445
dne 18446
intro 18447
gen 18448
intro 18449
gen 18450
mp 18401 18411 18451
mp 212 18392 18452
intro 18453
imp 18263 89
= 6 198
imp 18456 89
all 18457
imp 18458 89
imp 18455 18459
imp 203 18460
all 18461
= 0 198
imp 18463 89
all 18464
imp 18465 89
imp 1493 18466
ind 203
dne 6163
intro 18469
mp 18467 18468 18470
= 198 198
spec 18457 1 2036
refl 198
law 18474
mp 18472 18473 18475
intro 18476
intro 18477
intro 18478
gen 18479
mp 18462 18471 18480
mp 204 18454 18481
intro 18482
mp 191 18295 2036
spec 114 5 2209
subst 1885 5 1 2036 2767
mp 2684 18485 18486
mp 209 18484 18487
mp 10982 10983 18488
intro 18489
intro 18490
gen 18491
gen 18492
mp 195 18483 18493
intro 18494
nz 1
law 18496
= 18261 4461
+ 1 6
= 18499 4459
= 6 0
imp 18500 18501
+ 1 173
= 18503 13
= 173 5
imp 18504 18505
all 18506
spec 46 198 2036
spec 18507 0 18508
spec 18502 5 18509
= 18276 1
= 1 7778
refl 4461
law 18513
subst 18512 4461 5 15489 18514
subst 15468 5 4461 18515 2036
+ 17 5372
= 18517 1
+ 17 337
= 18519 15477
spec 13255 51 13256
spec 18520 1 18521
subst 18518 14422 15465 15475 18522
= 18276 25
subst 18524 198 337 4482 18281
subst 18511 14421 15465 18523 18525
subst 18511 15465 7 15504 18526
subst 18511 7 4461 18516 18527
mp 18498 18510 18528
mp 18263 18497 18529
mp 89 2036 18530
intro 18531
gen 18532
mp 184 2036 18533
intro 18534
dne 18535
intro 18536
gen 18537
mp 187 18495 18538
intro 18539
spec 17609 1 2036
+ 400 5
= 18542 198
= 1 140
refl 25
law 18545
subst 18544 25 5 2036 18546
subst 1885 5 25 18547 2767
= 18542 1
+ 51 42
s 25
s 140
= 1 18552
= 18552 1
+ 42 51
+ 5 117
+ 18556 51
= 18557 1
+ 1 7989
spec 14423 17 14425
+ 1 8016
+ 5 5383
= 18562 8
refl 18561
law 18564
subst 18563 8016 7989 8020 18565
+ 18556 1
= 18567 13253
spec 22 17 12965
spec 18568 51 18569
subst 18558 18561 18559 18566 18570
subst 18558 18559 18550 18560 18571
s 42
= 1 18557
+ 42 0
s 18575
+ 18556 0
s 18577
= 18578 198
add0 42
law 18580
refl 18576
law 18582
subst 18579 18575 42 18581 18583
addS 42 0
law 18585
subst 18558 18576 18573 18584 18586
refl 18555
law 18588
subst 18574 18555 18573 18587 18589
= 18552 198
spec 8018 1 8019
refl 18551
law 18593
subst 18591 25 42 18592 18594
subst 18554 18573 18555 18590 18595
subst 18554 18555 18550 18572 18596
subst 18553 18551 18550 18597 18594
+ 5348 5
= 18599 1
+ 51 140
= 18601 337
refl 15477
law 18603
subst 18602 25 42 18592 18604
= 18344 8046
spec 14930 17 14931
spec 18606 1 18607
subst 18600 15477 18550 18605 18608
= 18542 13
refl 174
law 18611
subst 18610 173 7989 8034 18612
subst 18549 15476 18550 18609 18613
subst 18549 18550 18551 18598 18614
subst 18543 25 5 18548 18615
mp 175 18541 18616
intro 18617
mp 17611 2036 18618
intro 18619
gen 18620
mp 112 2036 18621
intro 18622
dne 18623
intro 18624
gen 18625
gen 18626
mp 181 18540 18627
intro 18628
spec 135 1 2036
+ 118 5
= 18631 18
= 8067 118
= 8066 117
imp 18633 18634
= 10438 8
= 10437 5
imp 18636 18637
all 18638
spec 40 118 2036
spec 18639 17 18640
spec 18635 5 18641
+ 8066 17
= 18643 1
+ 1 18556
+ 138 5
= 1 18646
= 18646 1
+ 7984 5
= 18649 1
+ 5 8017
spec 32 117 13271
+ 17 8066
= 18653 25
refl 13253
law 18655
subst 18654 118 8017 18160 18656
+ 7984 1
+ 17 133
= 18658 18659
spec 12923 117 12924
spec 18660 1 18661
subst 18650 13253 18651 18657 18662
subst 18650 18651 18645 18652 18663
= 18646 13
spec 5385 5 5386
refl 164
law 18667
subst 18665 140 18556 18666 18668
subst 18648 18567 18645 18664 18669
subst 18647 164 18645 18670 18668
+ 8017 5
+ 18082 17
= 18673 1
+ 1 140
+ 5 138
= 18676 8
refl 18675
law 18678
subst 18677 140 18556 18666 18679
+ 18082 1
= 18681 8049
spec 22 117 12965
spec 18682 5 18683
subst 18674 18675 18645 18680 18684
= 18643 42
refl 18631
law 18687
subst 18686 118 8017 18160 18688
subst 18644 18672 18645 18685 18689
subst 18644 18645 164 18671 18690
subst 18644 164 18 2036 18691
mp 18632 18642 18692
mp 119 18630 18693
intro 18694
mp 137 2036 18695
intro 18696
gen 18697
mp 167 2036 18698
intro 18699
dne 18700
intro 18701
gen 18702
gen 18703
gen 18704
mp 172 18629 18705
intro 18706
= 5289 151
imp 18708 89
all 18709
imp 18710 89
= 5301 1151
imp 18712 89
all 18713
imp 18714 89
+ 5197 1440
+ 1151 18716
= 18717 151
spec 18713 18716 2036
+ 5202 64
+ 5148 18720
= 18721 1071
= 1 12812
refl 576
law 18724
subst 18723 576 132 2036 18725
subst 1800 132 576 18726 3645
* 12812 5
+ 5202 18728
+ 5148 18729
* 12812 1
= 18730 18731
= 1 8066
refl 118
law 18734
subst 18733 118 17 2036 18735
subst 1697 17 118 18736 2715
= 18730 1
+ 5197 898
+ 2998 18739
+ 64 18740
* 576 118
* 12812 8066
= 1 18743
= 18743 1
+ 5 300
* 18746 8017
+ 17 613
* 18748 18082
= 18749 1
+ 64 5197
+ 2998 898
+ 18751 18752
+ 4860 5202
+ 951 9333
+ 18754 18755
= 18756 1
+ 5197 18752
+ 64 18758
+ 5202 18755
+ 4860 18760
= 18761 13649
+ 5202 12893
+ 951 5203
= 18763 18764
spec 15902 2998 15903
spec 18765 898 18766
refl 18759
law 18768
subst 18762 18758 18740 18767 18769
+ 18754 1
= 18771 18182
spec 13759 5197 13760
spec 18772 18752 18773
subst 18757 18759 18741 18770 18774
* 5 8017
* 300 8017
+ 18776 18777
* 17 18082
* 613 18082
+ 18779 18780
= 18781 1
+ 18751 18777
+ 18754 18780
= 18784 18771
= 18780 1
+ 1296 1151
+ 4532 5148
= 18788 1
+ 2998 1151
+ 951 5148
= 18791 12893
spec 13480 117 13481
refl 18790
law 18794
subst 18792 1151 898 18793 18795
+ 1 5148
= 18788 18797
refl 18787
law 18799
subst 18798 1296 2998 13482 18800
subst 18789 18790 18752 18796 18801
* 613 8
+ 4532 1566
= 18803 18804
* 620 8
+ 4889 2292
= 18806 18807
all 18808
spec 74 300 2036
spec 18809 1 18810
spec 18805 117 18811
subst 18786 18787 18752 18802 18812
refl 18783
law 18814
subst 18785 18777 18752 18813 18815
+ 1 18780
= 18781 18817
= 18779 1
+ 59 5197
+ 69 5202
= 18821 5204
refl 18820
law 18823
subst 18822 59 64 14975 18824
spec 13033 1 13034
spec 72 117 18826
subst 18819 18820 18751 18825 18827
refl 18778
law 18829
subst 18818 18776 18751 18828 18830
subst 18782 18783 18753 18816 18831
* 18748 1
+ 70 1566
= 18833 18834
* 140 1
+ 359 59
= 18836 18837
all 18838
spec 80 5 2036
spec 18839 300 18840
spec 18835 8017 18841
subst 18750 18778 18753 18832 18842
subst 18750 18753 18741 18775 18843
* 18746 118
* 18748 8066
= 18846 18833
refl 18845
law 18848
subst 18847 118 8017 18160 18849
* 1 8066
= 18743 18851
spec 13124 5 13125
refl 18742
law 18854
subst 18852 576 18746 18853 18855
subst 18745 18845 18747 18850 18856
subst 18745 18747 18741 18844 18857
subst 18744 18742 18741 18858 18855
+ 2998 5197
+ 64 18860
+ 898 18861
+ 951 5202
+ 4860 18863
+ 9333 18864
= 18865 1
+ 898 18860
+ 64 18867
+ 9333 18863
+ 4860 18869
= 18870 13649
= 18869 1
+ 898 5197
+ 2998 18873
+ 9333 5202
+ 951 18875
= 18876 12893
+ 9333 1
+ 1 9333
= 18878 18879
spec 15 898 2036
spec 18880 5197 18881
refl 18874
law 18883
subst 18877 18873 18739 18882 18884
+ 9333 12893
+ 951 18878
= 18886 18887
+ 9360 8
+ 9360 1
+ 5 18890
= 18889 18891
all 18892
spec 34 898 2036
spec 18893 2998 18894
spec 18888 5197 18895
subst 18872 18874 18740 18885 18896
refl 18868
law 18898
subst 18871 18867 18740 18897 18899
+ 9333 13649
+ 4860 18878
= 18901 18902
spec 18893 64 18894
spec 18903 18860 18904
subst 18866 18868 18741 18900 18905
* 576 1
+ 5197 18907
+ 898 18908
+ 9333 18729
= 18910 18878
= 18729 1
+ 64 2998
+ 5197 18913
+ 4860 951
+ 5202 18915
= 18916 1
+ 5197 2998
+ 64 18918
+ 5202 951
+ 4860 18920
= 18921 13649
spec 5205 2998 5206
refl 18919
law 18924
subst 18922 18918 18860 18923 18925
spec 18183 2998 18184
subst 18917 18919 18861 18926 18927
= 18729 5203
= 18728 1
* 18746 1
* 18748 5
= 18932 1
+ 59 1296
+ 69 4532
= 18935 1
+ 64 1296
+ 4860 4532
= 18938 13649
refl 18937
law 18940
subst 18939 1296 2998 13482 18941
= 18935 13486
refl 18934
law 18944
subst 18943 59 64 14975 18945
subst 18936 18937 18913 18942 18946
spec 18835 1 18841
subst 18933 18934 18913 18947 18948
= 18728 64
refl 18907
law 18951
subst 18950 576 18746 18853 18952
subst 18930 18931 18913 18949 18953
refl 18908
law 18955
subst 18929 18907 18913 18954 18956
subst 18912 18914 18861 18928 18957
refl 18909
law 18959
subst 18911 18908 18861 18958 18960
+ 1 18729
= 18730 18962
+ 1151 18908
refl 18964
law 18965
subst 18963 1151 898 18793 18966
subst 18738 18909 18862 18961 18967
subst 18738 18862 18741 18906 18968
subst 18738 18741 18742 18859 18969
subst 18732 118 17 18737 18970
subst 18722 576 132 18727 18971
mp 18718 18719 18972
intro 18973
mp 18715 2036 18974
intro 18975
gen 18976
mp 121 2036 18977
intro 18978
dne 18979
mp 18711 2036 18980
intro 18981
gen 18982
mp 136 2036 18983
intro 18984
dne 18985
intro 18986
intro 18987
gen 18988
gen 18989
gen 18990
gen 18991
mp 163 18707 18992
intro 18993
+ 7981 1
= 18995 138
imp 18996 89
all 18997
imp 18998 89
+ 1154 1
= 19000 7981
imp 19001 89
all 19002
imp 19003 89
+ 7981 8
= 19005 138
spec 19002 8 2036
+ 1154 18
= 19008 8017
+ 12812 1
= 19008 19010
= 19008 1
+ 5 8041
+ 1 19013
+ 576 118
+ 12812 8066
= 1 19016
= 19016 1
+ 18746 8017
+ 18748 18082
= 19020 1
+ 1 8041
+ 5 19022
spec 32 8041 13271
+ 300 8017
+ 5 19025
+ 613 18082
+ 17 19027
= 19028 25
= 19027 1
+ 1 7981
+ 5 1154
= 19032 8
spec 13124 117 13125
refl 19031
law 19035
subst 19033 7981 8041 19034 19036
+ 620 8
+ 5 2246
= 19038 19039
all 19040
spec 34 300 2036
spec 19041 1 19042
spec 8008 117 19043
subst 19030 19031 19022 19037 19044
refl 19026
law 19046
subst 19029 19025 19022 19045 19047
+ 18748 1
+ 17 1515
= 19049 19050
spec 12923 300 12924
spec 19051 8017 19052
subst 19021 19026 19023 19048 19053
subst 19021 19023 19014 19024 19054
+ 18746 118
+ 18748 8066
= 19057 19049
refl 19056
law 19059
subst 19058 118 8017 18160 19060
+ 1 8066
= 19016 19062
refl 19015
law 19064
subst 19063 576 18746 18853 19065
subst 19018 19056 19019 19061 19066
subst 19018 19019 19014 19055 19067
subst 19017 19015 19014 19068 19065
+ 8041 13
+ 132 613
+ 19071 12974
= 19072 1
+ 1 18746
+ 117 19074
+ 5 18748
+ 132 19076
= 19077 1
+ 117 18746
+ 1 19079
+ 132 18748
+ 5 19081
= 19082 8
+ 132 25
= 19084 18659
spec 13411 5 13412
spec 19085 300 19086
refl 19080
law 19088
subst 19083 19079 19013 19087 19089
spec 8050 18746 13419
subst 19078 19080 19014 19090 19091
+ 300 13
+ 117 19093
+ 613 12974
+ 132 19095
= 19096 133
= 19095 1
+ 1 576
+ 5 12812
= 19100 8
refl 19099
law 19102
subst 19101 576 18746 18853 19103
spec 8008 5 19043
subst 19098 19099 19074 19104 19105
refl 19094
law 19107
subst 19097 19093 19074 19106 19108
+ 19071 1
+ 132 1515
= 19110 19111
+ 576 1
= 19113 13408
all 19114
spec 23 117 2036
spec 19115 300 19116
spec 19112 13 19117
subst 19073 19094 19075 19109 19118
subst 19073 19075 19014 19092 19119
+ 8041 8
+ 19071 18
= 19122 19110
refl 19121
law 19124
subst 19123 8 13 13213 19125
+ 1 18
= 19008 19127
refl 19005
law 19129
subst 19128 7981 8041 19034 19130
subst 19012 19121 19070 19126 19131
subst 19012 19070 19014 19120 19132
subst 19012 19014 19015 19069 19133
subst 19011 118 17 18737 19134
subst 19009 576 132 18727 19135
mp 19006 19007 19136
intro 19137
mp 19004 2036 19138
intro 19139
gen 19140
mp 121 2036 19141
intro 19142
dne 19143
mp 18999 2036 19144
intro 19145
gen 19146
mp 136 2036 19147
intro 19148
dne 19149
intro 19150
intro 19151
gen 19152
gen 19153
gen 19154
gen 19155
mp 150 18994 19156
intro 19157
= 8048 17
spec 3985 8 2036
+ 300 18
= 19161 1
= 19161 13
= 1 10437
subst 19164 8066 117 2036 10559
subst 2402 117 8066 19165 4925
+ 1 18082
+ 10437 5
= 1 19168
= 19168 1
+ 10738 5
= 19171 1
+ 5 5384
spec 32 132 13271
+ 17 576
= 19175 25
spec 7997 1 7998
refl 8049
law 19178
subst 19176 133 5384 19177 19179
+ 10738 1
+ 17 1357
= 19181 19182
spec 12923 132 12924
spec 19183 1 19184
subst 19172 8049 19173 19180 19185
subst 19172 19173 19167 19174 19186
= 19168 13
spec 7997 5 7998
refl 8067
law 19190
subst 19188 8066 18082 19189 19191
subst 19170 18681 19167 19187 19192
subst 19169 8067 19167 19193 19191
+ 132 13
+ 300 12974
= 19196 1
+ 5 10437
= 19198 8
refl 19062
law 19200
subst 19199 8066 18082 19189 19201
spec 8009 1 8010
spec 13410 5 19203
subst 19197 19062 19167 19202 19204
= 19161 1357
refl 8048
law 19207
subst 19206 8 13 13213 19208
subst 19162 19195 19167 19205 19209
subst 19162 19167 8067 19194 19210
subst 19163 8066 117 19166 19211
subst 19162 118 17 18737 19212
mp 19159 19160 19213
intro 19214
mp 3987 2036 19215
intro 19216
gen 19217
mp 121 2036 19218
intro 19219
dne 19220
mp 1342 2036 19221
intro 19222
gen 19223
mp 121 2036 19224
intro 19225
dne 19226
intro 19227
intro 19228
gen 19229
gen 19230
gen 19231
mp 131 19158 19232
intro 19233
= 4461 1
spec 111 0 2036
= 7778 1
subst 19237 5 1 2036 15489
mp 19235 19236 19238
intro 19239
intro 19240
gen 19241
gen 19242
mp 116 19234 19243
intro 19244
= 4453 198
spec 105 51 2036
= 1 6
subst 19248 198 337 4482 18475
subst 4458 337 198 19249 4455
mp 19246 19247 19250
intro 19251
gen 19252
mp 108 19245 19253
intro 19254
spec 100 1 2036
spec 3 1 2036
mp 3 19256 19257
intro 19258
gen 19259
mp 103 19255 19260
intro 19261
= 4459 1
spec 95 0 2036
mp 19263 19264 4465
intro 19265
gen 19266
mp 98 19262 19267
intro 19268
spec 90 1 2036
mp 56 19270 3884
intro 19271
gen 19272
mp 93 19269 19273
intro 19274
* 69 198
* 17 226
= 19276 19277
imp 84 19278
all 19279
* 59 0
* 5 17905
= 19281 19282
ind 84
* 69 0
= 19285 1
* 5 0
= 2883 70
= 1 19287
refl 17905
law 19290
subst 19289 17905 0 17909 19291
refl 19287
law 19293
subst 19288 0 17905 19292 19294
= 1 2883
mul0 5
law 19297
subst 19296 19287 0 19298 19294
subst 2655 19287 19282 19295 19299
mul0 59
law 19301
subst 19286 0 19282 19300 19302
mp 19283 19284 19303
* 450 6
= 19305 1
+ 82 69
* 450 5
+ 19308 450
= 19309 1
+ 83 69
+ 16117 450
= 19312 1
+ 59 5
* 17 19314
+ 69 17
* 117 19316
= 19317 359
= 1 18056
mulS 5 1
law 19320
refl 226
law 19322
subst 19319 226 19314 19321 19323
refl 19315
law 19325
subst 19318 19314 226 19324 19326
= 1 19317
+ 69 1
* 117 19329
+ 16117 359
= 19330 19331
spec 13825 59 13826
spec 19332 5 19333
subst 19328 19315 19311 19334 19326
subst 19313 19315 19277 19327 19335
= 19309 15271
refl 19307
law 19338
subst 19337 82 83 2036 19339
subst 19310 19311 19277 19336 19340
mulS 69 1
law 19342
subst 19306 19307 19277 19341 19343
intro 19344
gen 19345
mp 19280 19304 19346
gen 19347
gen 19348
mp 87 19275 19349
intro 19350
+ 117 17
* 19352 5
= 19353 1
* 1 18
* 5 19352
= 19356 1
+ 1392 64
+ 5197 4860
= 19359 1
+ 70 64
+ 153 4860
= 19362 2821
spec 66 1 2036
spec 65 5 19364
refl 19361
law 19366
subst 19363 64 59 19365 19367
= 19359 18136
spec 65 17 19364
refl 19358
law 19371
subst 19369 1392 70 19370 19372
subst 19360 19361 77 19368 19373
* 5 118
+ 5197 59
= 19375 19376
spec 73 17 13069
spec 19377 5 19378
subst 19357 19358 77 19374 19379
* 19352 1
* 1 19352
= 19381 19382
spec 66 18 2036
spec 19383 1 19384
subst 19354 19355 77 19380 19385
gen 19386
gen 19387
gen 19388
mp 81 19351 19389
intro 19390
* 17 18261
+ 69 225
= 19392 19393
imp 72 19394
all 19395
* 5 4459
+ 59 19287
= 19397 19398
ind 72
* 17 4461
= 19401 1
= 69 1
+ 59 0
+ 69 0
= 19405 19329
refl 19404
law 19407
subst 19406 0 19287 19299 19408
= 1 19405
add0 59
law 19411
subst 19410 19404 59 19412 19408
subst 19403 19404 19398 19409 19413
= 19401 70
refl 19397
law 19416
subst 19415 4459 1 4465 19417
subst 19402 59 19398 19414 19418
mp 19399 19400 19419
* 117 18276
= 19421 1
* 17 9
* 117 18274
= 19424 1
+ 68 17
* 117 18
+ 19427 117
= 19428 1
+ 71 17
+ 450 153
+ 19431 117
= 19432 1
+ 70 17
+ 69 19434
+ 153 117
+ 450 19436
+ 450 1
= 19437 19438
mulS 17 1
law 19440
subst 17977 225 19434 19441 17979
refl 19435
law 19443
subst 19439 19434 225 19442 19444
+ 19431 1
+ 450 2821
= 19446 19447
+ 7135 5
+ 19449 1
+ 7135 8
= 19450 19451
all 19452
spec 23 69 2036
spec 19453 70 19454
spec 19448 17 19455
subst 19433 19435 19393 19445 19456
= 19428 8017
refl 19426
law 19459
subst 19458 68 71 2036 19460
subst 19429 19430 19393 19457 19461
mulS 17 8
law 19463
subst 19425 19426 19393 19462 19464
= 19421 359
refl 19392
law 19467
subst 19466 18261 9 18279 19468
subst 19422 19423 19393 19465 19469
intro 19470
gen 19471
mp 19396 19420 19472
gen 19473
gen 19474
mp 75 19391 19475
intro 19476
= 226 16977
imp 65 19478
all 19479
= 17905 48
ind 65
= 19287 1
subst 2806 48 0 2804 2808
subst 19483 0 48 19484 17909
mp 19481 19482 19485
= 18056 1
= 19316 1
+ 64 5
* 6 17
= 1 19490
spec 62 1 2036
spec 61 5 19492
refl 16977
law 19494
subst 19491 16977 19489 19493 19495
= 19316 42
refl 19314
law 19498
subst 19497 59 64 2036 19499
subst 19488 19489 16977 19496 19500
subst 19487 19314 16977 19501 19321
intro 19502
gen 19503
mp 19480 19486 19504
gen 19505
mp 67 19477 19506
intro 19507
* 6 198
+ 226 198
= 19509 19510
imp 61 19511
all 19512
+ 17905 0
= 17096 19514
ind 61
= 17100 1
+ 19287 0
= 1 19518
add0 17905
law 19520
refl 19514
law 19522
subst 19519 19514 17905 19521 19523
subst 2655 17905 19514 19524 19292
subst 19517 0 19514 19525 17104
mp 19515 19516 19526
* 173 6
= 19528 1
+ 15716 173
= 19530 1
+ 60 6
+ 69 5
+ 19533 173
= 19534 1
+ 60 5
s 19536
+ 19533 17
s 19538
= 19539 1
+ 19314 1
s 19541
+ 19316 5
s 19543
= 19544 1
+ 19314 198
+ 19316 6
= 19547 18499
refl 19546
law 19549
subst 19548 19314 226 19324 19550
= 1 19547
addS 19314 1
law 19553
subst 19552 19546 19542 19554 19550
subst 19545 19546 19510 19551 19555
= 19539 198
+ 19533 1
+ 19329 5
= 19558 19559
+ 546 1
+ 19438 5
= 19561 19562
all 19563
spec 29 59 2036
spec 19564 1 19565
spec 19560 5 19566
refl 19537
law 19568
subst 19557 19536 19541 19567 19569
subst 19540 19542 19510 19556 19570
addS 60 5
law 19572
subst 19535 19537 19510 19571 19573
= 19530 18503
subst 19575 58 60 2036 17224
subst 19531 19532 19510 19574 19576
mulS 6 1
law 19578
subst 19529 17222 19510 19577 19579
intro 19580
gen 19581
mp 19513 19527 19582
gen 19583
mp 63 19508 19584
intro 19585
* 51 198
= 19587 198
imp 56 19588
all 19589
* 51 0
= 19591 0
ind 56
mul0 51
law 19594
mp 19592 19593 19595
* 51 6
= 19597 1
+ 55 51
+ 266 51
= 19600 1
+ 55 0
s 19602
+ 266 0
s 19604
= 19605 1
subst 4475 55 1 2036 4477
= 19605 198
add0 55
law 19609
refl 19603
law 19611
subst 19608 19602 55 19610 19612
subst 19606 4443 198 19607 19613
addS 55 0
law 19615
subst 19601 19603 198 19614 19616
mulS 51 1
law 19618
subst 19598 19599 198 19617 19619
intro 19620
gen 19621
mp 19590 19596 19622
mp 57 19586 19623
intro 19624
= 13016 1
+ 17905 1
+ 19287 5
= 19628 1
= 19628 13
refl 19627
law 19631
subst 19630 17905 0 17909 19632
subst 19629 2 1 19257 19633
mulS 1 0
law 19635
subst 19626 19627 1 19634 19636
gen 19637
mp 54 19625 19638
intro 19639
* 0 198
= 19641 0
imp 49 19642
all 19643
* 0 0
= 19645 0
ind 49
mul0 0
law 19648
mp 19646 19647 19649
* 0 6
= 19651 1
+ 48 0
+ 2805 0
= 19654 1
add0 48
law 19656
subst 19655 48 0 2036 19657
mulS 0 1
law 19659
subst 19652 19653 0 19658 19660
intro 19661
gen 19662
mp 19644 19650 19663
mp 50 19640 19664
intro 19665
= 118 25
imp 19667 8483
= 133 8
imp 19669 3267
all 19670
spec 40 17 2036
spec 19671 5 19672
spec 19668 1 19673
= 140 1
= 18556 1
spec 14 5 4454
subst 19676 13 8 19677 2036
subst 19675 42 8 19678 18592
mp 36 19674 19679
intro 19680
gen 19681
gen 19682
gen 19683
mp 47 19666 19684
intro 19685
+ 17 198
= 19687 18261
imp 19688 37
imp 38 19689
all 19690
= 4461 4459
imp 19692 109
ind 38
subst 19237 4459 1 4465 2036
subst 2747 4461 1 19695 18515
intro 19696
mp 19693 19694 19697
= 18551 9
inj 25 8
law 19700
+ 117 6
= 19702 1
subst 19703 18261 9 18279 2036
= 1 19702
addS 17 1
law 19706
refl 19687
law 19708
subst 19705 19687 18551 19707 19709
subst 18554 19687 9 19704 19710
mp 19699 19701 19711
mp 36 2036 19712
intro 19713
intro 19714
gen 19715
mp 19691 19698 19716
gen 19717
gen 19718
mp 41 19686 19719
intro 19720
+ 117 18
= 19722 1
+ 19352 5
= 19724 1
+ 12974 1
+ 17 117
+ 19727 1
= 19728 13676
spec 12923 17 12924
spec 19729 1 19730
= 19724 13
spec 8018 5 8019
refl 19
law 19734
subst 19732 18 12974 19733 19735
subst 19725 19726 31 19731 19736
= 1 19724
+ 19352 1
= 19739 13675
spec 8069 5 8070
spec 19740 1 19741
subst 19738 19 20 19742 19735
subst 19723 19 31 19737 19743
gen 19744
gen 19745
gen 19746
mp 35 19721 19747
intro 19748
+ 17 13
+ 140 17
= 1 19751
spec 8069 1 8070
spec 12922 5 19753
refl 26
law 19755
subst 19752 26 19750 19754 19756
= 19722 118
refl 20
law 19759
subst 19758 8 13 13213 19760
subst 19723 19750 26 19757 19761
subst 19725 20 26 19762 19742
gen 19763
gen 19764
gen 19765
mp 30 19749 19766
intro 19767
+ 18 198
+ 17 18261
= 19769 19770
imp 21 19771
all 19772
+ 8 0
+ 5 4459
= 19774 19775
ind 21
+ 18 0
= 19778 1
= 18 25
= 1 4461
refl 4459
law 19782
subst 19781 4459 1 4465 19783
refl 8
law 19785
subst 19780 1 4459 19784 19786
add0 8
law 19788
subst 19779 8 19775 19787 19789
mp 19776 19777 19790
+ 19352 6
= 19792 1
s 19
s 19724
= 19795 1
s 20
s 19722
= 19798 1
+ 17 9
+ 117 18274
= 19801 118
refl 19800
law 19803
subst 19802 9 18261 18282 19804
= 1 19801
addS 17 8
law 19807
subst 19806 19800 19797 19808 19804
subst 19799 19800 19770 19805 19809
= 19795 198
refl 19794
law 19812
subst 19811 19 20 2036 19813
subst 19796 19797 19770 19810 19814
addS 18 1
law 19816
subst 19793 19794 19770 19815 19817
intro 19818
gen 19819
mp 19773 19791 19820
gen 19821
gen 19822
mp 24 19768 19823
intro 19824
= 18261 15460
imp 14 19826
all 19827
= 4459 2
ind 14
+ 0 5
= 1 19831
refl 2
law 19833
subst 19832 2 1 19257 19834
subst 19235 1 2 19835 4465
mp 19829 19830 19836
s 13
= 1 15463
spec 11 1 2036
spec 10 5 19840
subst 19839 15460 19838 19841 15510
= 18274 198
refl 9
law 19844
subst 19843 8 13 2036 19845
subst 18275 19838 15460 19842 19846
subst 18511 9 15460 19847 18279
intro 19848
gen 19849
mp 19828 19837 19850
gen 19851
mp 16 19825 19852
intro 19853
+ 6 198
s 18261
= 19855 19856
imp 10 19857
all 19858
+ 198 0
= 19860 4460
ind 10
+ 6 0
= 19863 1
subst 18456 1 4459 19784 18475
add0 198
law 19866
subst 19864 198 4460 19865 19867
mp 19861 19862 19868
+ 173 6
= 19870 1
s 7
s 15466
= 19873 1
s 9
s 18274
= 19876 198
refl 19875
law 19878
subst 19877 9 18261 18282 19879
= 19873 198
refl 19872
law 19882
subst 19881 7 9 2036 19883
subst 19874 19875 19856 19880 19884
addS 6 1
law 19886
subst 19871 19872 19856 19885 19887
intro 19888
gen 19889
mp 19859 19869 19890
gen 19891
mp 12 19854 19892
intro 19893
+ 0 198
= 19895 198
imp 3 19896
all 19897
+ 0 0
= 19899 0
ind 3
add0 0
law 19902
mp 19900 19901 19903
+ 0 6
= 19905 1
s 2
s 19831
= 19908 198
refl 19907
law 19910
subst 19909 2 1 2036 19911
addS 0 1
law 19913
subst 19906 19907 198 19912 19914
intro 19915
gen 19916
mp 19898 19904 19917
mp 4 19894 19918"
run_cmd PValueMeta.Checked.install ``target ``certificate `PValueReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PValueKernel.Derives .pa [] target :=
  (PValueKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PValueKernel.Env) : PValueKernel.Holds ρ target :=
  PValueKernel.accept_sound verified ρ
theorem paConsistent : ¬ PValueKernel.Derives .pa [] .bot := PValueKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → (n1 = (Nat.succ 0))) → False)) → False) → ((((n1 = 0) → (n0 = 0)) → (((n0 = 0) → (n1 = 0)) → False)) → False)))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → (n0 = (Nat.succ 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n2) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → False)) → (((((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → False) → ((∀ n5 : Nat, (((n4 + n5) = n3) → False)) → False)) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n1)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((((Nat.succ 0) = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  PValueKernel.export_negative verified PValueKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (n1 = (Nat.succ 0)))) → (((n1 = 0) → (n0 = 0)) ∧ ((n0 = 0) → (n1 = 0)))))) ∧ ((∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = (Nat.succ 0))))) → (n0 = (Nat.succ 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (((n1 = 0) → False) → (((n2 = 0) → False) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False))))))) → ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n2))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n2 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False))))))) → (((∃ n5 : Nat, ((n4 + n5) = n3)) → ((∃ n5 : Nat, ((n0 * n5) = n2)) → False)) ∧ (((∃ n5 : Nat, ((n0 * n5) = n2)) → False) → (∃ n5 : Nat, ((n4 + n5) = n3))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n1 = 0) → False) → ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n3 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = (Nat.succ 0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (n2 = 0))))))))))))) :=
  PValueKernel.export_correct verified PValueKernel.emptyEnv em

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
end PValueReplay
