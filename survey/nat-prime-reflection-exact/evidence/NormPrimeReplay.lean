-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact NormPrimeReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace NormPrimeKernel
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

end NormPrimeKernel



namespace NormPrimeKernel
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

end NormPrimeKernel



namespace NormPrimeKernel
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

end NormPrimeKernel



namespace NormPrimeKernel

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

end NormPrimeKernel



namespace NormPrimeKernel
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

end NormPrimeKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace NormPrimeKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``NormPrimeKernel.Term.var
  | "z" => some ``NormPrimeKernel.Term.zero
  | "s" => some ``NormPrimeKernel.Term.succ
  | "+" => some ``NormPrimeKernel.Term.add
  | "*" => some ``NormPrimeKernel.Term.mul
  | "bot" => some ``NormPrimeKernel.Form.bot
  | "=" => some ``NormPrimeKernel.Form.eq
  | "in" => some ``NormPrimeKernel.Form.mem
  | "imp" => some ``NormPrimeKernel.Form.imp
  | "all" => some ``NormPrimeKernel.Form.allN
  | "allS" => some ``NormPrimeKernel.Form.allS
  | "refl" => some ``NormPrimeKernel.Law.refl
  | "inj" => some ``NormPrimeKernel.Law.injective
  | "nz" => some ``NormPrimeKernel.Law.nonzero
  | "add0" => some ``NormPrimeKernel.Law.addZero
  | "addS" => some ``NormPrimeKernel.Law.addSucc
  | "mul0" => some ``NormPrimeKernel.Law.mulZero
  | "mulS" => some ``NormPrimeKernel.Law.mulSucc
  | "?" => some ``NormPrimeKernel.Proof.hole
  | "hyp" => some ``NormPrimeKernel.Proof.hyp
  | "law" => some ``NormPrimeKernel.Proof.law
  | "intro" => some ``NormPrimeKernel.Proof.intro
  | "mp" => some ``NormPrimeKernel.Proof.app
  | "dne" => some ``NormPrimeKernel.Proof.dne
  | "gen" => some ``NormPrimeKernel.Proof.genN
  | "genS" => some ``NormPrimeKernel.Proof.genS
  | "spec" => some ``NormPrimeKernel.Proof.specN
  | "specS" => some ``NormPrimeKernel.Proof.specS
  | "subst" => some ``NormPrimeKernel.Proof.subst
  | "ind" => some ``NormPrimeKernel.Proof.ind
  | "comp" => some ``NormPrimeKernel.Proof.comp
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

end NormPrimeKernel.Export



namespace PeanisMeta.Direct
open NormPrimeKernel Lean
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
  | term (t : NormPrimeKernel.Term)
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

def termM : NormPrimeKernel.Term → M Expr
  | .var n => do aM ``NormPrimeKernel.Term.var #[← natM n]
  | .zero => cM ``NormPrimeKernel.Term.zero
  | .succ x => do aM ``NormPrimeKernel.Term.succ #[← termM x]
  | .add x y => do aM ``NormPrimeKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``NormPrimeKernel.Term.mul #[← termM x,← termM y]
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

end PeanisMeta.Direct

open NormPrimeKernel Lean
namespace PeanisMeta.Checked
open PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (NormPrimeKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : NormPrimeKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : NormPrimeKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PeanisMeta.Checked

namespace PeanisMeta.Checked
open NormPrimeKernel Lean Direct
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
end PeanisMeta.Checked



namespace NormPrimeReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : NormPrimeKernel.Form :=
  peanis_table% "v n2
z
s 1
= 0 2
v n0
= 4 2
imp 3 5
bot
imp 3 7
s 2
+ 9 4
v n1
= 10 11
imp 12 7
all 13
imp 14 7
* 11 4
v n3
= 16 17
imp 18 7
all 19
imp 20 7
s 11
+ 22 4
= 23 0
imp 24 7
all 25
imp 26 7
v n4
= 16 28
imp 29 7
all 30
imp 31 7
imp 32 7
imp 27 33
imp 15 34
all 35
imp 36 7
imp 21 37
imp 38 7
imp 39 7
imp 15 40
imp 41 7
imp 8 42
imp 43 7
imp 6 44
imp 45 7
s 9
+ 47 4
= 48 0
imp 49 7
all 50
imp 51 7
= 9 1
= 2 11
imp 53 54
+ 2 4
= 56 9
imp 57 7
all 58
imp 59 7
= 10 9
imp 61 7
all 62
imp 63 7
* 9 4
+ 65 2
= 66 0
imp 67 7
all 68
imp 69 7
imp 70 7
imp 64 71
imp 72 7
imp 60 73
imp 74 7
imp 55 75
imp 76 7
+ 0 4
= 78 11
imp 79 7
all 80
imp 81 7
imp 82 7
imp 77 83
imp 84 7
imp 85 7
imp 52 86
imp 87 7
= 10 17
imp 89 7
all 90
imp 91 7
imp 88 92
imp 46 93
all 94
all 95
all 96
= 10 0
imp 98 7
all 99
imp 100 7
= 11 2
imp 102 5
imp 102 7
= 16 0
imp 105 7
all 106
imp 107 7
imp 21 7
imp 27 109
imp 15 110
all 111
imp 112 7
imp 108 113
imp 114 7
imp 115 7
imp 15 116
imp 117 7
imp 104 118
imp 119 7
imp 103 120
imp 121 7
= 48 47
imp 123 7
all 124
imp 125 7
= 2 47
imp 53 127
= 66 47
imp 129 7
all 130
imp 131 7
imp 132 7
imp 64 133
imp 134 7
imp 60 135
imp 136 7
imp 128 137
imp 138 7
= 48 11
imp 140 7
all 141
imp 142 7
imp 143 7
imp 139 144
imp 145 7
imp 146 7
imp 126 147
imp 148 7
imp 122 149
imp 77 150
imp 101 151
all 152
all 153
+ 0 9
= 155 11
= 17 2
imp 157 5
imp 157 7
v n5
= 16 160
imp 161 7
all 162
imp 163 7
imp 164 7
imp 27 165
imp 15 166
all 167
imp 168 7
imp 32 169
imp 170 7
imp 171 7
imp 15 172
imp 173 7
imp 159 174
imp 175 7
imp 158 176
imp 177 7
= 48 17
imp 179 7
all 180
imp 181 7
= 2 0
imp 53 183
= 66 17
imp 185 7
all 186
imp 187 7
imp 188 7
imp 64 189
imp 190 7
imp 60 191
imp 192 7
imp 184 193
imp 194 7
+ 17 4
= 196 11
imp 197 7
all 198
imp 199 7
imp 200 7
imp 195 201
imp 202 7
imp 203 7
imp 182 204
imp 205 7
= 4 0
imp 207 7
imp 208 88
imp 206 209
imp 178 210
imp 156 211
all 212
all 213
all 214
all 215
imp 5 7
= 4 17
imp 217 218
imp 32 219
all 220
imp 221 7
imp 92 222
imp 223 7
imp 224 7
imp 225 88
imp 206 226
imp 178 227
imp 156 228
all 229
all 230
all 231
all 232
+ 17 9
= 234 0
= 28 2
imp 236 102
imp 236 7
* 0 4
= 239 160
imp 240 7
all 241
imp 242 7
= 23 17
imp 244 7
all 245
imp 246 7
v n6
= 16 248
imp 249 7
all 250
imp 251 7
imp 252 7
imp 247 253
imp 15 254
all 255
imp 256 7
imp 243 257
imp 258 7
imp 259 7
imp 101 260
imp 261 7
imp 238 262
imp 263 7
imp 237 264
imp 265 7
= 48 28
imp 267 7
all 268
imp 269 7
= 2 17
imp 53 271
= 66 28
imp 273 7
all 274
imp 275 7
imp 276 7
imp 64 277
imp 278 7
imp 60 279
imp 280 7
imp 272 281
imp 282 7
+ 28 4
= 284 0
imp 285 7
all 286
imp 287 7
imp 288 7
imp 283 289
imp 290 7
imp 291 7
imp 270 292
imp 293 7
= 17 1
= 4 28
imp 295 296
= 56 28
imp 298 7
all 299
imp 300 7
= 23 28
imp 302 7
all 303
imp 304 7
* 28 4
+ 306 11
= 307 160
imp 308 7
all 309
imp 310 7
imp 311 7
imp 305 312
imp 313 7
imp 301 314
imp 315 7
imp 297 316
imp 317 7
= 4 1
imp 319 7
= 196 0
imp 321 7
all 322
imp 323 7
imp 324 7
imp 195 325
imp 326 7
imp 327 7
imp 182 328
imp 329 7
imp 320 330
imp 318 331
imp 294 332
imp 266 333
imp 235 334
all 335
all 336
all 337
all 338
all 339
imp 122 5
imp 102 341
all 342
all 343
= 0 11
= 1 11
imp 53 346
+ 65 1
= 348 0
imp 349 7
all 350
imp 351 7
imp 352 7
imp 60 353
imp 354 7
imp 60 355
imp 356 7
imp 347 357
imp 358 7
= 4 9
imp 46 360
imp 359 361
imp 345 362
all 363
all 364
all 365
= 17 0
= 11 1
= 1 0
imp 368 369
= 56 0
imp 371 7
all 372
imp 373 7
+ 239 1
= 375 17
imp 376 7
all 377
imp 378 7
imp 379 7
imp 374 380
imp 381 7
imp 374 382
imp 383 7
imp 370 384
imp 385 7
= 4 11
imp 386 387
imp 88 388
imp 46 389
imp 367 390
all 391
all 392
all 393
all 394
s 17
+ 396 4
* 0 0
= 397 398
imp 399 7
all 400
imp 401 7
imp 402 207
imp 88 403
imp 46 404
all 405
all 406
all 407
imp 217 387
imp 108 409
all 410
imp 411 7
imp 15 412
imp 413 7
imp 414 7
imp 319 415
all 416
imp 5 415
all 418
imp 387 224
imp 122 420
imp 101 421
imp 345 422
all 423
all 424
all 425
= 11 4
imp 217 207
imp 21 428
all 429
imp 430 7
imp 101 431
imp 432 7
imp 433 7
imp 415 434
imp 427 435
all 436
all 437
* 0 11
= 439 4
imp 101 415
imp 92 441
imp 440 442
all 443
all 444
all 445
* 2 11
s 447
= 56 448
imp 449 7
all 450
imp 451 7
* 4 448
+ 453 1
= 0 454
imp 455 7
all 456
imp 457 7
imp 458 7
imp 452 459
imp 460 7
* 9 11
s 462
= 10 463
imp 464 7
all 465
imp 466 7
* 4 463
+ 468 2
= 0 469
imp 470 7
all 471
imp 472 7
imp 473 7
imp 467 474
imp 475 7
s 396
+ 477 4
v n7
= 478 479
imp 480 7
all 481
imp 482 7
s 0
+ 484 4
* 396 28
s 486
= 485 487
imp 488 7
all 489
imp 490 7
* 4 487
+ 492 0
= 160 493
imp 494 7
all 495
imp 496 7
imp 497 7
imp 491 498
imp 499 7
* 477 28
s 501
= 23 502
imp 503 7
all 504
imp 505 7
* 4 502
+ 507 11
= 160 508
imp 509 7
all 510
imp 511 7
imp 512 7
imp 506 513
imp 514 7
+ 0 11
s 516
+ 517 4
s 477
* 519 28
s 520
= 518 521
imp 522 7
all 523
imp 524 7
* 4 521
+ 526 516
= 160 527
imp 528 7
all 529
imp 530 7
imp 531 7
imp 525 532
imp 533 7
imp 515 534
imp 500 535
imp 483 536
all 537
all 538
all 539
s 28
* 541 11
s 542
= 397 543
imp 544 7
all 545
imp 546 7
* 4 543
+ 548 17
= 0 549
imp 550 7
all 551
imp 552 7
imp 553 7
imp 547 554
imp 555 7
imp 556 7
imp 540 557
imp 558 7
imp 559 7
imp 476 560
imp 561 7
imp 562 7
imp 461 563
imp 564 7
imp 565 7
all 566
imp 567 7
imp 568 7
all 569
imp 570 7
imp 571 7
all 572
imp 573 7
all 574
v n8
= 478 576
imp 577 7
all 578
imp 579 7
imp 580 536
all 581
all 582
all 583
s 160
* 585 11
s 586
= 397 587
imp 588 7
all 589
imp 590 7
* 4 587
+ 592 17
= 0 593
imp 594 7
all 595
imp 596 7
imp 597 7
imp 591 598
imp 599 7
imp 600 7
imp 584 601
imp 602 7
imp 603 7
imp 476 604
imp 605 7
imp 606 7
imp 461 607
imp 608 7
imp 609 7
all 610
imp 611 7
imp 612 7
all 613
imp 614 7
imp 571 615
imp 345 616
all 617
all 618
all 619
imp 620 7
imp 575 621
imp 622 7
imp 623 7
imp 446 624
imp 625 7
imp 626 7
imp 438 627
imp 628 7
imp 629 7
imp 426 630
imp 631 7
imp 632 7
imp 419 633
imp 634 7
imp 635 7
imp 417 636
imp 637 7
imp 638 7
imp 408 639
imp 640 7
imp 641 7
imp 395 642
imp 643 7
imp 644 7
imp 366 645
imp 646 7
imp 647 7
imp 344 648
imp 649 7
imp 650 7
imp 340 651
imp 652 7
imp 653 7
imp 233 654
imp 655 7
imp 656 7
imp 216 657
imp 658 7
imp 659 7
imp 154 660
imp 661 7
imp 662 7
imp 97 663
imp 664 7"
noncomputable def certificate : NormPrimeKernel.Proof :=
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
= 51 51
= 1 51
imp 231 232
imp 231 89
s 51
+ 235 1
= 236 5
imp 237 89
all 238
imp 239 89
= 59 51
imp 241 89
all 242
imp 243 89
= 7 17
imp 245 89
all 246
imp 247 89
imp 244 89
imp 248 249
imp 240 250
all 251
imp 252 89
imp 244 253
imp 254 89
imp 255 89
imp 240 256
imp 257 89
imp 234 258
imp 259 89
imp 233 260
imp 261 89
imp 262 232
all 263
+ 51 1
= 265 6
imp 266 89
all 267
imp 268 89
all 269
imp 215 248
all 271
all 272
imp 201 89
imp 274 219
all 275
all 276
= 236 17
imp 278 89
all 279
imp 280 89
= 70 127
imp 282 89
all 283
imp 284 89
= 7 127
imp 286 89
all 287
imp 288 89
= 59 142
imp 290 89
all 291
imp 292 89
imp 293 89
imp 289 294
imp 240 295
all 296
imp 297 89
imp 285 298
imp 299 89
imp 300 89
imp 281 301
imp 302 89
= 59 127
imp 304 89
all 305
imp 306 89
imp 248 294
imp 240 308
all 309
imp 310 89
imp 307 311
imp 312 89
imp 313 89
imp 240 314
imp 315 89
imp 316 119
imp 303 317
all 318
all 319
all 320
* 235 1
= 322 5
imp 323 89
all 324
imp 325 89
= 236 235
imp 327 89
all 328
imp 329 89
= 7 235
imp 331 89
all 332
imp 333 89
= 59 17
imp 335 89
all 336
imp 337 89
imp 338 89
imp 334 339
imp 240 340
all 341
imp 342 89
imp 326 343
imp 344 89
imp 345 89
imp 330 346
imp 347 89
imp 326 348
all 349
= 0 51
imp 351 232
imp 351 89
imp 102 89
imp 248 354
imp 240 355
all 356
imp 357 89
imp 102 358
imp 359 89
imp 360 89
imp 240 361
imp 362 89
imp 353 363
imp 364 89
imp 352 365
imp 366 89
= 1 235
imp 367 368
all 369
= 17 51
imp 371 232
imp 371 89
imp 373 316
imp 374 89
imp 372 375
imp 376 89
s 235
+ 378 1
= 379 17
imp 380 89
all 381
imp 382 89
= 235 0
= 51 5
imp 384 385
= 265 235
imp 387 89
all 388
imp 389 89
+ 322 51
= 391 17
imp 392 89
all 393
imp 394 89
imp 395 89
imp 330 396
imp 397 89
imp 390 398
imp 399 89
imp 386 400
imp 401 89
imp 402 215
imp 403 89
imp 404 89
imp 383 405
imp 406 89
= 236 127
imp 408 89
all 409
imp 410 89
imp 407 411
imp 377 412
all 413
all 414
all 415
= 70 5
imp 417 89
all 418
imp 419 89
= 5 51
imp 421 89
imp 232 89
= 1 5
imp 423 424
imp 338 425
all 426
imp 427 89
imp 240 428
imp 429 89
imp 430 89
imp 202 431
imp 422 432
imp 420 433
all 434
all 435
imp 201 431
imp 281 437
imp 420 438
all 439
all 440
imp 424 89
imp 442 89
imp 423 443
imp 444 89
imp 445 89
imp 338 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 431 451
imp 240 452
all 453
= 48 5
imp 455 89
all 456
imp 457 89
imp 458 206
all 459
= 5 0
imp 461 89
imp 207 462
imp 420 463
all 464
all 465
= 265 5
imp 467 89
all 468
imp 469 89
= 25 69
imp 471 89
all 472
imp 473 89
imp 470 474
all 475
all 476
imp 207 123
imp 420 478
all 479
all 480
imp 248 89
imp 240 482
imp 483 89
imp 484 89
imp 338 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 431 490
imp 240 491
all 492
imp 248 339
imp 240 494
all 495
imp 496 89
imp 240 497
imp 498 89
imp 430 499
imp 499 430
imp 501 89
imp 500 502
imp 503 89
all 504
* 127 1
= 506 17
imp 507 89
all 508
imp 509 89
= 506 5
imp 511 89
all 512
imp 513 89
imp 420 514
imp 510 515
all 516
all 517
all 518
imp 307 89
imp 248 520
imp 240 521
all 522
imp 523 89
imp 338 524
imp 525 89
imp 526 89
imp 240 527
imp 528 89
imp 529 430
all 530
all 531
imp 421 232
imp 422 529
imp 534 89
imp 533 535
imp 536 89
imp 537 430
all 538
imp 423 539
all 540
+ 69 1
= 542 127
imp 543 89
imp 289 544
imp 545 89
= 17 0
= 1 127
imp 547 548
= 265 127
imp 550 89
all 551
imp 552 89
+ 506 5
= 554 142
imp 555 89
all 556
imp 557 89
imp 558 89
imp 289 559
imp 560 89
imp 553 561
imp 562 89
imp 549 563
imp 564 89
imp 546 565
all 566
all 567
all 568
all 569
imp 430 240
all 571
= 8 0
imp 573 89
all 574
imp 575 89
imp 576 206
all 577
= 506 18
imp 579 89
all 580
imp 581 89
imp 582 514
imp 510 583
all 584
all 585
all 586
imp 582 510
imp 514 588
all 589
all 590
all 591
+ 17 163
+ 0 506
= 593 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 601 420
all 602
all 603
* 142 5
+ 127 605
* 142 1
+ 17 607
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
all 613
imp 614 89
+ 17 605
+ 127 607
= 616 617
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 615 624
all 625
all 626
all 627
imp 470 212
all 629
s 127
= 7 631
imp 632 89
all 633
imp 634 89
* 631 1
+ 636 5
= 637 17
imp 638 89
all 639
imp 640 89
imp 641 89
imp 635 642
imp 643 89
imp 644 89
all 645
imp 646 89
all 647
all 648
imp 546 89
all 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 470 655
all 656
all 657
imp 547 461
= 7 142
imp 660 89
all 661
imp 662 89
* 127 17
+ 664 1
= 665 142
imp 666 89
imp 663 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 553 672
imp 673 89
imp 659 674
imp 675 89
imp 546 676
all 677
all 678
all 679
all 680
imp 461 206
= 265 17
imp 683 89
all 684
imp 685 89
imp 686 652
imp 687 89
imp 682 688
imp 689 89
imp 690 89
all 691
imp 692 89
all 693
all 694
s 142
+ 696 1
v n5
s 698
= 697 699
imp 700 89
all 701
imp 702 89
* 696 5
+ 704 127
= 705 698
* 696 1
+ 707 17
= 708 698
imp 709 219
imp 706 710
imp 703 711
all 712
all 713
all 714
all 715
all 716
all 717
+ 631 1
= 719 698
imp 720 89
all 721
imp 722 89
* 142 127
+ 724 17
= 725 698
imp 726 89
imp 723 727
imp 728 89
= 7 698
imp 730 89
all 731
imp 732 89
+ 605 1
= 734 698
imp 735 89
imp 733 736
imp 737 89
= 127 5
= 17 1
imp 740 89
imp 739 741
imp 742 89
imp 738 743
imp 729 744
all 745
all 746
all 747
all 748
all 749
all 750
imp 565 546
imp 676 752
imp 553 753
all 754
all 755
all 756
all 757
imp 565 543
imp 676 759
all 760
all 761
all 762
all 763
= 1 17
imp 461 765
+ 70 5
= 767 127
imp 768 89
all 769
imp 770 89
imp 771 89
imp 248 772
imp 773 89
imp 686 774
imp 775 89
imp 766 776
imp 777 89
+ 142 506
= 593 779
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 778 786
all 787
all 788
all 789
imp 778 89
all 791
imp 792 89
all 793
all 794
+ 17 142
* 698 5
+ 796 797
+ 17 127
* 698 1
+ 799 800
= 798 801
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
+ 142 797
+ 127 800
= 809 810
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 808 817
all 818
all 819
all 820
all 821
imp 817 808
all 823
all 824
all 825
all 826
imp 420 601
all 828
all 829
+ 127 17
+ 831 607
= 606 832
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 839 514
imp 514 839
imp 841 89
imp 840 842
imp 843 89
all 844
all 845
all 846
+ 799 1
= 848 5
imp 849 89
all 850
imp 851 89
imp 201 852
imp 615 853
all 854
all 855
all 856
+ 5 127
= 184 858
imp 859 89
all 860
imp 861 89
imp 862 123
imp 615 863
all 864
all 865
all 866
= 184 127
imp 868 89
all 869
imp 870 89
imp 289 119
imp 871 872
imp 615 873
all 874
all 875
all 876
+ 127 797
+ 17 800
= 878 879
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
= 809 879
imp 887 89
all 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 886 893
imp 817 894
all 895
all 896
all 897
all 898
+ 17 506
= 593 900
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
all 907
all 908
* 0 5
+ 127 910
+ 17 48
= 911 912
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 119
imp 119 919
imp 921 89
imp 920 922
imp 923 89
all 924
all 925
= 142 0
= 5 127
imp 927 928
= 265 698
imp 930 89
all 931
imp 932 89
= 184 698
imp 934 89
all 935
imp 936 89
+ 800 17
= 938 142
imp 939 89
all 940
imp 941 89
imp 942 89
imp 937 943
imp 944 89
imp 933 945
imp 946 89
imp 929 947
imp 948 89
imp 927 765
+ 800 5
= 951 127
imp 952 89
all 953
imp 954 89
imp 955 89
imp 733 956
imp 957 89
imp 933 958
imp 959 89
imp 950 960
imp 961 89
v n6
* 963 5
+ 698 964
* 963 1
+ 142 966
= 965 967
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 119
imp 119 974
imp 976 89
imp 975 977
imp 978 89
imp 962 979
imp 949 980
all 981
all 982
all 983
all 984
all 985
imp 547 928
+ 506 17
= 988 142
imp 989 89
all 990
imp 991 89
imp 992 89
imp 871 993
imp 994 89
imp 553 995
imp 996 89
imp 987 997
imp 998 89
imp 565 119
imp 999 1000
all 1001
all 1002
all 1003
all 1004
= 767 0
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 248 1010
imp 1011 89
imp 686 1012
imp 1013 89
imp 682 1014
imp 1015 89
imp 1016 206
all 1017
all 1018
imp 206 285
imp 285 206
imp 1021 89
imp 1020 1022
imp 1023 89
imp 778 1024
all 1025
all 1026
all 1027
imp 537 338
all 1029
all 1030
= 379 378
imp 1032 89
all 1033
imp 1034 89
= 51 378
imp 384 1036
= 391 378
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 330 1042
imp 1043 89
imp 390 1044
imp 1045 89
imp 1037 1046
imp 1047 89
= 379 5
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1048 1053
imp 1054 89
imp 1055 89
imp 1035 1056
imp 1057 89
imp 537 1058
imp 402 1059
imp 281 1060
all 1061
all 1062
imp 188 123
all 1064
all 1065
imp 423 765
imp 307 1067
all 1068
imp 1069 89
imp 281 1070
imp 1071 89
imp 338 424
imp 424 338
imp 1074 89
imp 1073 1075
imp 1076 89
imp 240 1077
imp 1072 1078
all 1079
all 1080
+ 17 235
= 1082 5
= 127 51
imp 1084 232
imp 1084 89
= 59 698
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 248 1091
imp 240 1092
all 1093
imp 1094 89
imp 293 1095
imp 1096 89
imp 1097 89
imp 240 1098
imp 1099 89
imp 1086 1100
imp 1101 89
imp 1085 1102
imp 1103 89
= 379 127
imp 1105 89
all 1106
imp 1107 89
= 51 17
imp 384 1109
= 391 127
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
imp 330 1115
imp 1116 89
imp 390 1117
imp 1118 89
imp 1110 1119
imp 1120 89
imp 136 89
imp 1121 1122
imp 1123 89
imp 1124 89
imp 1108 1125
imp 1126 89
imp 765 89
imp 1128 407
imp 1127 1129
imp 1104 1130
imp 1083 1131
all 1132
all 1133
all 1134
all 1135
imp 423 548
imp 293 1137
all 1138
imp 1139 89
imp 411 1140
imp 1141 89
imp 1142 89
imp 1143 407
imp 1127 1144
imp 1104 1145
imp 1083 1146
all 1147
all 1148
all 1149
all 1150
+ 127 235
= 1152 17
= 142 51
imp 1154 421
imp 1154 89
= 70 698
imp 1157 89
all 1158
imp 1159 89
= 59 963
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 289 1165
imp 240 1166
all 1167
imp 1168 89
imp 1160 1169
imp 1170 89
imp 1171 89
imp 281 1172
imp 1173 89
imp 1156 1174
imp 1175 89
imp 1155 1176
imp 1177 89
= 379 142
imp 1179 89
all 1180
imp 1181 89
= 51 127
imp 384 1183
= 391 142
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 330 1189
imp 1190 89
imp 390 1191
imp 1192 89
imp 1184 1193
imp 1194 89
= 143 17
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1195 1200
imp 1201 89
imp 1202 89
imp 1182 1203
imp 1204 89
= 127 0
= 1 142
imp 1206 1207
= 265 142
imp 1209 89
all 1210
imp 1211 89
+ 607 5
= 1213 698
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 663 1218
imp 1219 89
imp 1212 1220
imp 1221 89
imp 1208 1222
imp 1223 89
imp 132 89
imp 1121 1225
imp 1226 89
imp 1227 89
imp 1108 1228
imp 1229 89
imp 207 1230
imp 1224 1231
imp 1205 1232
imp 1178 1233
imp 1153 1234
all 1235
all 1236
all 1237
all 1238
all 1239
imp 537 232
imp 421 1241
all 1242
all 1243
imp 529 89
all 1245
imp 1246 89
imp 1247 89
all 523
imp 1248 1249
all 1250
imp 316 89
all 1252
imp 1253 89
imp 338 1254
imp 240 1255
all 1256
all 1257
imp 537 89
all 1259
imp 1260 89
all 1261
imp 338 119
imp 420 1263
all 1264
all 1265
imp 244 232
all 1267
imp 537 368
all 1269
imp 1270 326
imp 326 1270
imp 1272 89
imp 1271 1273
imp 1274 89
all 1275
= 0 5
imp 384 1277
+ 322 0
= 1279 17
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 390 1284
imp 1285 89
imp 390 1286
imp 1287 89
imp 1278 1288
imp 1289 89
imp 377 368
imp 1290 1291
imp 37 1292
all 1293
all 1294
all 1295
imp 377 219
all 1297
imp 338 1298
imp 240 1299
all 1300
all 1301
= 127 17
= 0 17
imp 461 1304
+ 70 0
= 1306 127
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 686 1311
imp 1312 89
imp 686 1313
imp 1314 89
imp 1305 1315
imp 1316 89
imp 1317 424
imp 407 1318
imp 377 1319
imp 1303 1320
all 1321
all 1322
all 1323
all 1324
imp 547 206
+ 163 1
= 1327 142
imp 1328 89
imp 663 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 553 1334
imp 1335 89
imp 1326 1336
imp 1337 89
imp 1338 119
imp 676 1339
all 1340
all 1341
all 1342
all 1343
imp 537 470
all 1345
all 1346
imp 371 421
imp 373 303
imp 1349 89
imp 1348 1350
imp 1351 89
imp 690 335
imp 1352 1353
all 1354
all 1355
all 1356
= 184 631
imp 1358 89
all 1359
imp 1360 89
+ 636 17
= 1362 142
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1361 1367
imp 1368 89
= 637 142
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 635 1374
imp 1375 89
imp 1376 119
imp 1369 1377
all 1378
all 1379
all 1380
all 1381
* 183 127
s 1383
= 7 1384
imp 1385 89
all 1386
imp 1387 89
* 1 1384
+ 1389 5
= 142 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1388 1395
imp 1396 89
* 1384 1
+ 1398 5
= 1399 142
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1388 1404
imp 1405 89
imp 1397 1406
all 1407
all 1408
all 1409
all 1410
* 631 142
s 1412
= 184 1413
imp 1414 89
all 1415
imp 1416 89
* 1 1413
+ 1418 17
= 698 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1417 1424
imp 1425 89
= 7 1413
imp 1427 89
all 1428
imp 1429 89
+ 1418 5
= 698 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1430 1436
imp 1437 89
imp 1438 119
imp 1426 1439
all 1440
all 1441
all 1442
all 1443
all 1444
* 51 5
s 1446
= 236 1447
imp 1448 89
all 1449
imp 1450 89
* 1 1447
+ 1452 51
= 17 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1451 1458
imp 1459 89
= 184 0
imp 1461 89
all 1462
imp 1463 89
* 5 963
s 1465
+ 1466 1
s 183
* 1468 127
s 1469
= 1467 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 1465
= 142 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1397 1483
imp 1464 1484
all 1485
all 1486
= 719 1447
imp 1488 89
all 1489
imp 1490 89
+ 1452 127
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 1487 1500
imp 1501 89
imp 1502 89
imp 1460 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 232
all 1512
all 1513
imp 1406 1397
all 1515
all 1516
all 1517
all 1518
imp 1397 89
all 1520
imp 1521 89
all 1522
all 1523
all 1524
s 963
= 184 1526
imp 1527 89
all 1528
imp 1529 89
v n7
* 5 1531
s 1532
+ 1533 1
= 1534 1470
imp 1535 89
all 1536
imp 1537 89
+ 1475 1532
= 142 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1397 1546
imp 1530 1547
all 1548
all 1549
s 696
* 1551 5
s 1552
= 719 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 127
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 89
imp 1550 1567
imp 1568 89
imp 1569 89
imp 1460 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 184 1531
imp 1579 89
all 1580
imp 1581 89
v n8
* 5 1583
s 1584
+ 1585 1
= 1586 1470
imp 1587 89
all 1588
imp 1589 89
+ 1475 1584
= 142 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 1397 1598
imp 1582 1599
all 1600
all 1601
* 699 5
s 1603
= 719 1604
imp 1605 89
all 1606
imp 1607 89
* 1 1604
+ 1609 127
= 17 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1608 1615
imp 1616 89
imp 1617 89
imp 1602 1618
imp 1619 89
imp 1620 89
imp 1460 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
* 1 127
= 5 1630
imp 1631 89
imp 1629 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1578 1637
all 1638
all 1639
all 1640
= 697 1604
imp 1642 89
all 1643
imp 1644 89
+ 1609 142
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
imp 1653 89
imp 1602 1654
imp 1655 89
imp 1656 89
imp 1460 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1629 119
imp 1665 1666
all 1667
all 1668
all 1669
all 1670
= 265 69
imp 1672 89
all 1673
imp 1674 89
imp 470 1675
imp 686 1676
all 1677
all 1678
= 506 69
imp 1680 89
all 1681
imp 1682 89
imp 510 1683
all 1684
all 1685
all 1686
= 8 127
imp 1688 89
all 1689
imp 1690 89
imp 1691 338
imp 470 1692
all 1693
imp 1694 1122
imp 1695 89
imp 1696 89
imp 470 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
all 1702
all 1703
* 5 5
* 5 1705
s 1706
= 58 1707
imp 1708 89
all 1709
imp 1710 89
imp 470 1711
all 1712
* 664 59
* 163 70
= 1714 1715
all 1716
all 1717
all 1718
all 1719
= 8 142
imp 1721 89
all 1722
imp 1723 89
imp 1724 1090
imp 470 1725
all 1726
= 25 127
imp 1728 89
all 1729
imp 1730 89
* 183 698
s 1732
* 1733 5
* 631 698
s 1735
* 1736 1
s 1737
= 1734 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 248 1745
imp 1731 1746
imp 1727 1747
imp 1212 1748
all 1749
all 1750
all 1751
all 1752
s 70
* 5 1754
+ 1755 1
* 17 1756
s 1757
s 69
* 1759 1754
= 1758 1760
all 1761
all 1762
all 1763
imp 219 307
imp 470 1765
all 1766
* 6 142
s 1768
* 1769 1
* 1413 17
s 1771
= 1770 1772
imp 1773 89
all 1774
imp 1775 89
imp 289 1776
all 1777
imp 1778 89
all 1779
imp 1780 89
imp 1767 1781
imp 686 1782
all 1783
all 1784
s 636
+ 664 5
* 1786 1787
+ 17 1788
* 1 1787
+ 1790 17
* 1791 631
+ 1792 5
= 1789 1793
all 1794
all 1795
all 1796
all 1797
* 1413 1
= 1799 5
imp 1800 89
all 1801
imp 1802 89
+ 698 5
= 1804 1419
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1417 1809
imp 1810 89
imp 1803 1811
imp 1426 1812
all 1813
all 1814
all 1815
all 1816
all 1817
imp 1691 293
imp 470 1819
all 1820
= 5 1419
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1417 1826
imp 1827 89
* 183 963
s 1829
= 7 1830
imp 1831 89
all 1832
imp 1833 89
* 1 1830
+ 1835 5
= 1531 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1834 1841
imp 1842 89
= 127 1836
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1834 1848
imp 1849 89
imp 1843 1850
imp 937 1851
all 1852
all 1853
imp 1854 89
imp 1828 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1691 1860
imp 1821 1861
imp 553 1862
all 1863
all 1864
all 1865
all 1866
imp 1397 1724
all 1868
all 1869
all 1870
all 1871
= 143 5
imp 1873 89
all 1874
imp 1875 89
* 183 142
s 1877
= 7 1878
imp 1879 89
all 1880
imp 1881 89
* 1 1878
+ 1883 5
= 127 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1882 1889
imp 1890 89
imp 1843 1891
imp 937 1892
all 1893
all 1894
imp 1895 89
all 1896
imp 1897 89
imp 1876 1898
imp 1694 1899
imp 470 1900
all 1901
all 1902
all 1903
all 1904
s 704
= 719 1906
imp 1907 89
all 1908
imp 1909 89
* 1 1906
+ 1911 127
= 17 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1910 1917
imp 1918 89
= 184 963
imp 1920 89
all 1921
imp 1922 89
* 183 1531
s 1924
= 7 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 5
= 1583 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
imp 1938 1397
imp 1923 1939
all 1940
all 1941
imp 1942 89
imp 1919 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
all 1951
all 1952
all 1953
all 1954
* 183 1583
s 1956
= 7 1957
imp 1958 89
all 1959
imp 1960 89
v n9
* 1 1957
+ 1963 5
= 1962 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1961 1969
imp 1970 89
imp 1971 1843
imp 937 1972
all 1973
all 1974
= 698 1884
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1882 1980
imp 1981 89
imp 1982 1843
imp 871 1983
imp 1975 1984
all 1985
all 1986
all 1987
all 1988
all 1989
all 1990
all 1991
imp 1923 1547
all 1993
all 1994
imp 1919 89
imp 1995 1996
imp 1997 89
imp 1998 89
imp 1460 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
* 127 698
s 2008
+ 2009 1
= 2010 1553
imp 2011 89
all 2012
imp 2013 89
+ 1558 2008
= 17 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2021 89
imp 2022 89
imp 1550 2023
imp 2024 89
imp 2025 89
imp 1460 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2007 2034
all 2035
all 2036
all 2037
* 5 698
s 2039
+ 2040 1
= 2041 1470
imp 2042 89
all 2043
imp 2044 89
+ 1475 2039
= 142 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2045 2051
imp 2052 89
imp 1397 2053
imp 1464 2054
all 2055
all 2056
imp 1460 89
imp 2057 2058
imp 2059 89
imp 2060 89
imp 1460 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
all 2069
= 184 51
imp 2071 89
all 2072
imp 2073 89
imp 2074 2054
all 2075
all 2076
* 235 5
s 2078
= 719 2079
imp 2080 89
all 2081
imp 2082 89
* 1 2079
+ 2084 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2083 2090
imp 2091 89
imp 2092 89
imp 2077 2093
imp 2094 89
imp 2095 89
imp 1460 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
all 2104
= 184 235
imp 2106 89
all 2107
imp 2108 89
imp 2109 2054
all 2110
all 2111
* 127 127
s 2113
+ 2114 1
* 378 5
s 2116
= 2115 2117
imp 2118 89
all 2119
imp 2120 89
* 1 2117
+ 2122 2113
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2121 2128
imp 2129 89
imp 2130 89
imp 2112 2131
imp 2132 89
imp 2133 89
imp 1460 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
all 2142
imp 537 248
all 2144
imp 431 2145
imp 2145 431
imp 2147 89
imp 2146 2148
imp 2149 89
imp 240 2150
all 2151
imp 690 123
imp 1352 2153
all 2154
all 2155
imp 431 2156
imp 470 2157
all 2158
imp 2109 1484
all 2160
all 2161
= 719 2117
imp 2163 89
all 2164
imp 2165 89
+ 2122 127
= 17 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
imp 2174 89
imp 2162 2175
imp 2176 89
imp 2177 89
imp 1460 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 1691
imp 1352 2187
all 2188
all 2189
imp 431 2190
imp 470 2191
all 2192
imp 537 424
all 2194
imp 430 2195
all 2196
* 17 17
= 719 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 765
imp 407 2203
imp 377 2204
all 2205
all 2206
all 2207
= 236 0
imp 2209 89
all 2210
imp 2211 89
imp 423 206
imp 102 2213
all 2214
imp 2215 89
imp 2212 2216
imp 2217 89
imp 2218 89
imp 206 431
all 2220
= 236 51
imp 2222 89
all 2223
imp 2224 89
imp 423 232
imp 244 2226
all 2227
imp 2228 89
imp 2225 2229
imp 2230 89
imp 2231 89
imp 232 431
all 2233
imp 2195 89
imp 240 2235
imp 2236 89
imp 430 2237
imp 2237 430
imp 2239 89
imp 2238 2240
imp 2241 89
all 2242
imp 377 119
imp 1352 2244
all 2245
all 2246
all 2247
imp 424 1142
imp 537 2249
imp 281 2250
imp 37 2251
all 2252
all 2253
all 2254
imp 1072 89
imp 431 2256
imp 119 2257
all 2258
all 2259
= 697 127
imp 2261 89
all 2262
imp 2263 89
s 161
+ 2265 1
= 2266 163
imp 2267 89
all 2268
imp 2269 89
imp 123 2270
imp 686 2271
imp 2264 2272
all 2273
all 2274
all 2275
all 2276
= 69 1
imp 281 431
imp 411 2279
imp 2278 2280
all 2281
all 2282
all 2283
= 265 1447
imp 2285 89
all 2286
imp 2287 89
+ 1452 0
= 17 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2288 2294
imp 2295 89
= 236 2079
imp 2297 89
all 2298
imp 2299 89
+ 2084 51
= 17 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
s 631
+ 2309 1
= 2310 0
imp 2311 89
all 2312
imp 2313 89
* 2309 142
s 2315
= 7 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 5
= 698 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
s 18
+ 2330 1
s 2309
* 2332 142
s 2333
= 2331 2334
imp 2335 89
all 2336
imp 2337 89
* 1 2334
+ 2339 18
= 698 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2338 2345
imp 2346 89
imp 2329 2347
imp 1426 2348
imp 2314 2349
all 2350
all 2351
all 2352
imp 2296 89
imp 2353 2354
imp 2355 89
imp 2356 89
imp 2308 2357
imp 2358 89
imp 2359 89
imp 2296 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
= 2310 51
imp 2369 89
all 2370
imp 2371 89
imp 2372 2349
all 2373
all 2374
all 2375
imp 2308 89
imp 2376 2377
imp 2378 89
imp 2379 89
imp 2308 2380
imp 2381 89
imp 2382 89
imp 2296 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
s 1531
= 2310 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 2349
all 2397
all 2398
all 2399
imp 2400 1567
imp 2401 89
imp 2402 89
imp 2308 2403
imp 2404 89
imp 2405 89
imp 2296 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
= 2310 1583
imp 2415 89
all 2416
imp 2417 89
imp 2418 2349
all 2419
all 2420
all 2421
imp 2422 1618
imp 2423 89
imp 2424 89
imp 2308 2425
imp 2426 89
imp 2427 89
imp 2296 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
s 1583
s 2437
= 2310 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 2349
all 2443
all 2444
all 2445
+ 127 142
s 2447
+ 2448 1
s 699
s 2450
* 2451 5
s 2452
= 2449 2453
imp 2454 89
all 2455
imp 2456 89
* 1 2453
+ 2458 2447
= 17 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
imp 2466 89
imp 2446 2467
imp 2468 89
imp 2469 89
imp 2308 2470
imp 2471 89
imp 2472 89
imp 2296 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2436 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2414 2487
all 2488
all 2489
imp 2414 89
all 2491
imp 2492 89
all 2493
= 2310 1531
imp 2495 89
all 2496
imp 2497 89
imp 2498 2349
all 2499
all 2500
all 2501
imp 2502 1996
imp 2503 89
imp 2504 89
imp 2308 2505
imp 2506 89
imp 2507 89
imp 2296 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
all 2519
imp 2516 2436
imp 37 2521
all 2522
all 2523
all 2524
imp 2525 89
imp 2520 2526
imp 2527 89
imp 2528 89
imp 2284 2529
imp 2530 89
imp 2531 89
imp 2260 2532
imp 2533 89
imp 2534 89
imp 2255 2535
imp 2536 89
imp 2537 89
imp 2234 2538
imp 2539 89
imp 2540 89
imp 2221 2541
imp 2542 89
imp 2543 89
imp 2208 2544
imp 2545 89
imp 2546 89
imp 1325 2547
imp 2548 89
imp 2549 89
imp 1296 2550
imp 2551 89
imp 2552 89
imp 1244 2553
imp 2554 89
imp 2555 89
imp 1240 2556
imp 2557 89
imp 2558 89
imp 1151 2559
imp 2560 89
imp 2561 89
imp 1136 2562
imp 2563 89
imp 2564 89
imp 1063 2565
imp 2566 89
hyp
mp 416 2568 2568
mp 1063 2568 2568
mp 1136 2568 2568
mp 1151 2568 2568
mp 1240 2568 2568
mp 1244 2568 2568
mp 1296 2568 2568
mp 1325 2568 2568
mp 2208 2568 2568
mp 2221 2568 2568
mp 2234 2568 2568
mp 2255 2568 2568
mp 2260 2568 2568
mp 2284 2568 2568
mp 2520 2568 2568
mp 2525 2583 2568
intro 2584
mp 2528 2582 2585
intro 2586
mp 2531 2581 2587
intro 2588
mp 2534 2580 2589
intro 2590
mp 2537 2579 2591
intro 2592
mp 2540 2578 2593
intro 2594
mp 2543 2577 2595
intro 2596
mp 2546 2576 2597
intro 2598
mp 2549 2575 2599
intro 2600
mp 2552 2574 2601
intro 2602
mp 2555 2573 2603
intro 2604
mp 2558 2572 2605
intro 2606
mp 2561 2571 2607
intro 2608
mp 2564 2570 2609
intro 2610
mp 2567 2569 2611
intro 2612
intro 2613
= 2310 963
imp 2615 89
all 2616
imp 2617 89
imp 2618 2349
all 2619
all 2620
all 2621
* 631 5
s 2623
= 697 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 142
= 17 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
imp 2637 89
imp 2622 2638
imp 2639 89
imp 2640 89
imp 2308 2641
imp 2642 89
imp 2643 89
imp 2296 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
refl 17
law 2653
subst 548 17 5 2568 2654
subst 2652 5 17 2655 2568
intro 2656
intro 2657
gen 2658
gen 2659
gen 2660
mp 2525 2614 2661
intro 2662
imp 2519 2493
all 2664
imp 2353 1500
imp 2666 89
imp 2667 89
imp 2308 2668
imp 2669 89
imp 2670 89
imp 2296 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
ind 2519
spec 2680 0 2568
mp 2368 2684 2568
intro 2685
mp 2682 2683 2686
spec 2493 1 2568
intro 2688
gen 2689
mp 2665 2687 2690
mp 2520 2663 2691
intro 2692
s 2392
= 2310 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 2349
all 2699
all 2700
all 2701
s 1551
* 2703 5
s 2704
= 719 2705
imp 2706 89
all 2707
imp 2708 89
* 1 2705
+ 2710 127
= 17 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2709 2716
imp 2717 89
imp 2718 89
imp 2702 2719
imp 2720 89
imp 2721 89
imp 2308 2722
imp 2723 89
imp 2724 89
imp 2296 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2493 2736
all 2737
imp 2376 2093
imp 2739 89
imp 2740 89
imp 2308 2741
imp 2742 89
imp 2743 89
imp 2296 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
ind 2493
spec 2753 51 2568
mp 2391 2757 2568
intro 2758
mp 2755 2756 2759
= 719 2453
imp 2761 89
all 2762
imp 2763 89
+ 2458 127
= 17 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 2772 89
imp 2446 2773
imp 2774 89
imp 2775 89
imp 2308 2776
imp 2777 89
imp 2778 89
imp 2296 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
= 2310 2437
imp 2791 89
all 2792
imp 2793 89
imp 2794 2349
all 2795
all 2796
all 2797
* 2450 5
s 2799
= 719 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 127
= 17 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
imp 2813 89
imp 2798 2814
imp 2815 89
imp 2816 89
imp 2308 2817
imp 2818 89
imp 2819 89
imp 2296 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
= 2310 1962
imp 2829 89
all 2830
imp 2831 89
imp 2832 2349
all 2833
all 2834
all 2835
* 1526 5
s 2837
= 719 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 127
= 17 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
imp 2851 89
imp 2836 2852
imp 2853 89
imp 2854 89
imp 2308 2855
imp 2856 89
imp 2857 89
imp 2296 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
s 1962
s 2867
= 2310 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 2349
all 2873
all 2874
all 2875
s 1526
s 2877
* 2878 5
s 2879
= 2449 2880
imp 2881 89
all 2882
imp 2883 89
* 1 2880
+ 2885 2447
= 17 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2884 2891
imp 2892 89
imp 2893 89
imp 2876 2894
imp 2895 89
imp 2896 89
imp 2308 2897
imp 2898 89
imp 2899 89
imp 2296 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2866 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2828 2914
spec 2489 5 2568
spec 2915 1 2916
mp 2414 2917 2568
= 719 2880
imp 2919 89
all 2920
imp 2921 89
+ 2885 127
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 2930 89
imp 2876 2931
imp 2932 89
imp 2933 89
imp 2308 2934
imp 2935 89
imp 2936 89
imp 2296 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
spec 2946 13 2568
mp 2481 2568 2568
intro 2950
intro 2951
mp 2483 2568 2952
intro 2953
dne 2954
mp 2481 2949 2955
intro 2956
mp 2948 2568 2957
intro 2958
gen 2959
mp 2486 2918 2960
intro 2961
dne 2962
mp 2790 2568 2963
intro 2964
gen 2965
mp 2492 2568 2966
intro 2967
dne 2968
intro 2969
gen 2970
mp 2738 2760 2971
mp 2494 2693 2972
intro 2973
+ 127 698
s 2975
+ 2976 1
= 2977 2880
imp 2978 89
all 2979
imp 2980 89
+ 2885 2975
= 17 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2981 2987
imp 2988 89
imp 2989 89
imp 2876 2990
imp 2991 89
imp 2992 89
imp 2308 2993
imp 2994 89
imp 2995 89
imp 2296 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2866 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
v n10
= 2310 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 2349
all 3016
all 3017
all 3018
* 2392 5
s 3020
= 719 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 127
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
imp 3019 3035
imp 3036 89
imp 3037 89
imp 2308 3038
imp 3039 89
imp 3040 89
imp 2296 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
s 3011
s 3050
= 2310 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 2349
all 3056
all 3057
all 3058
+ 127 963
s 3060
+ 3061 1
s 2694
* 3063 5
s 3064
= 3062 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 3060
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
imp 3059 3079
imp 3080 89
imp 3081 89
imp 2308 3082
imp 3083 89
imp 3084 89
imp 2296 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3049 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
* 699 17
s 3100
= 7 3101
imp 3102 89
all 3103
imp 3104 89
* 1 3101
+ 3106 5
= 127 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3105 3112
imp 3113 89
imp 3114 89
all 3115
= 698 1390
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 1388 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
all 3126
spec 1524 5 2568
spec 3127 1 3128
spec 1522 127 3129
v n11
= 2310 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 2349
all 3136
all 3137
all 3138
* 2437 5
s 3140
= 719 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 127
= 17 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
imp 3154 89
imp 3139 3155
imp 3156 89
imp 3157 89
imp 2308 3158
imp 3159 89
imp 3160 89
imp 2296 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
s 3131
s 3170
= 2310 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 2349
all 3176
all 3177
all 3178
+ 127 1531
s 3180
+ 3181 1
s 2438
* 3183 5
s 3184
= 3182 3185
imp 3186 89
all 3187
imp 3188 89
* 1 3185
+ 3190 3180
= 17 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3189 3196
imp 3197 89
imp 3198 89
imp 3179 3199
imp 3200 89
imp 3201 89
imp 2308 3202
imp 3203 89
imp 3204 89
imp 2296 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3169 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
spec 3217 1 2568
= 142 2289
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 2288 3225
imp 3226 89
= 142 2301
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 2300 3232
imp 3233 89
= 1531 1419
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 1417 3239
imp 3240 89
= 1531 2322
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 2320 3246
imp 3247 89
= 1531 2340
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 2338 3253
imp 3254 89
imp 3248 3255
imp 3241 3256
imp 2832 3257
all 3258
all 3259
all 3260
= 184 2838
imp 3262 89
all 3263
imp 3264 89
+ 2843 17
= 142 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
imp 3273 89
imp 3261 3274
imp 3275 89
imp 3276 89
imp 3234 3277
imp 3278 89
imp 3279 89
imp 3227 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
spec 3047 17 2568
* 51 17
s 3287
= 265 3288
imp 3289 89
all 3290
imp 3291 89
* 1 3288
+ 3293 0
= 127 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3292 3299
imp 3300 89
* 235 17
s 3302
= 236 3303
imp 3304 89
all 3305
imp 3306 89
* 1 3303
+ 3308 51
= 127 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3307 3314
imp 3315 89
= 184 1736
imp 3317 89
all 3318
imp 3319 89
* 1 1736
+ 3321 17
= 963 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
* 2309 698
s 3330
= 7 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 5
= 963 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
* 2332 698
s 3345
= 2331 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 18
= 963 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
imp 3344 3359
imp 3329 3360
imp 2418 3361
all 3362
all 3363
all 3364
imp 3365 3115
imp 3366 89
imp 3367 89
imp 3316 3368
imp 3369 89
imp 3370 89
imp 3301 3371
imp 3372 89
spec 3283 5 2568
mp 3301 2568 2568
mp 3316 2568 2568
+ 1551 1
= 3377 2867
imp 3378 89
all 3379
imp 3380 89
* 696 963
s 3382
= 719 3383
imp 3384 89
all 3385
imp 3386 89
* 1 3383
+ 3388 127
= 1531 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
* 1551 963
s 3397
= 7 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 5
= 1531 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
s 150
+ 3412 1
* 2703 963
s 3414
= 3413 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 150
= 1531 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
imp 3411 3428
imp 3396 3429
imp 3381 3430
+ 2450 1
= 3432 3050
imp 3433 89
all 3434
imp 3435 89
* 699 1531
s 3437
= 184 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 17
= 1583 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
* 2450 1531
s 3452
= 7 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 5
= 1583 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
* 2451 1531
s 3467
= 2331 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 18
= 1583 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
imp 3466 3481
imp 3451 3482
imp 3436 3483
all 3484
= 2310 3170
imp 3486 89
all 3487
imp 3488 89
* 631 1583
s 3490
= 184 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 17
= 1962 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
* 2309 1583
s 3505
= 7 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 5
= 1962 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
* 2332 1583
s 3520
= 2331 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 18
= 1962 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
imp 3519 3534
imp 3504 3535
imp 3489 3536
all 3537
all 3538
spec 3539 17 2568
spec 3485 5 3540
spec 3431 1 3541
+ 1583 1
= 3543 2437
imp 3544 89
all 3545
imp 3546 89
= 3377 1962
imp 3548 89
all 3549
imp 3550 89
+ 1962 1
= 3552 5
imp 3553 89
all 3554
imp 3555 89
= 3377 5
imp 3557 89
all 3558
imp 3559 89
imp 3556 3560
imp 3551 3561
= 3432 17
imp 3563 89
all 3564
imp 3565 89
= 3432 5
imp 3567 89
all 3568
imp 3569 89
imp 123 3570
imp 3566 3571
all 3572
spec 140 1468 2568
spec 3573 1531 3574
spec 3562 2392 3575
mp 2418 3576 2568
spec 117 1531 2568
mp 3547 3577 3578
mp 2794 3542 3579
mp 3329 3580 2568
mp 3344 3581 2568
intro 3582
intro 3583
intro 3584
gen 3585
gen 3586
gen 3587
mp 3365 2568 3588
mp 3114 3589 2568
intro 3590
mp 3367 3376 3591
intro 3592
mp 3370 3375 3593
intro 3594
mp 3373 3374 3595
intro 3596
mp 3285 3286 3597
intro 3598
mp 3049 2568 3599
= 184 2868
imp 3601 89
all 3602
imp 3603 89
imp 1843 1397
imp 3604 3605
all 3606
all 3607
imp 3608 89
imp 3078 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
= 719 3185
imp 3617 89
all 3618
imp 3619 89
+ 3190 127
= 17 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3620 3626
imp 3627 89
= 184 3051
imp 3629 89
all 3630
imp 3631 89
imp 3632 1939
all 3633
all 3634
imp 3635 89
imp 3628 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
+ 1 127
imp 1971 1397
imp 1923 3646
all 3647
all 3648
imp 3649 89
imp 1919 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
all 3658
= 3011 1931
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 1929 3664
imp 3665 89
imp 3666 1397
imp 1923 3667
all 3668
all 3669
imp 3670 89
imp 1919 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
all 3679
all 3680
spec 1954 17 2568
spec 3681 5 3682
spec 3659 1551 3683
spec 3644 3645 3684
+ 142 1531
s 3686
+ 3687 1
= 3688 3185
imp 3689 89
all 3690
imp 3691 89
+ 3190 3686
= 17 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3692 3698
imp 3699 89
imp 3700 89
imp 3179 3701
imp 3702 89
imp 3703 89
imp 2308 3704
imp 3705 89
imp 3706 89
imp 2296 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
v n12
s 3716
s 3717
= 2310 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 2349
all 3723
all 3724
all 3725
+ 698 1583
s 3727
+ 3728 1
s 2868
* 3730 5
s 3731
= 3729 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 3727
= 17 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
imp 3745 89
imp 3726 3746
imp 3747 89
imp 3748 89
imp 2308 3749
imp 3750 89
imp 3751 89
imp 2296 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
= 127 2289
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 2288 3765
imp 3766 89
= 127 2301
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 2300 3772
imp 3773 89
= 963 1419
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 1417 3779
imp 3780 89
= 963 2322
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 2320 3786
imp 3787 89
= 963 2340
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 2338 3793
imp 3794 89
imp 3788 3795
imp 3781 3796
imp 3175 3797
all 3798
all 3799
all 3800
= 127 3693
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3692 3806
imp 3807 89
imp 3808 89
imp 3801 3809
imp 3810 89
imp 3811 89
imp 3774 3812
imp 3813 89
imp 3814 89
imp 3767 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
spec 3758 5 2568
spec 3818 1 2568
* 51 142
s 3823
= 265 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 0
= 698 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
= 265 2694
imp 3838 89
all 3839
imp 3840 89
= 265 2438
imp 3842 89
all 3843
imp 3844 89
* 51 698
s 3846
= 7 3847
imp 3848 89
all 3849
imp 3850 89
* 1 3847
+ 3852 5
= 963 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3851 3858
imp 3859 89
= 7 3288
imp 3861 89
all 3862
imp 3863 89
+ 3293 5
= 127 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3864 3870
imp 3871 89
imp 3860 3872
imp 3845 3873
spec 3607 0 2568
spec 3874 0 3875
spec 269 1526 2568
mp 3841 3876 3877
mp 3837 3878 2568
mp 2296 2568 3879
* 235 142
s 3881
= 236 3882
imp 3883 89
all 3884
imp 3885 89
* 1 3882
+ 3887 51
= 698 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3886 3893
imp 3894 89
= 236 2694
imp 3896 89
all 3897
imp 3898 89
= 236 2438
imp 3900 89
all 3901
imp 3902 89
* 235 698
s 3904
= 7 3905
imp 3906 89
all 3907
imp 3908 89
* 1 3905
+ 3910 5
= 963 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3909 3916
imp 3917 89
= 7 3303
imp 3919 89
all 3920
imp 3921 89
+ 3308 5
= 127 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3922 3928
imp 3929 89
imp 3918 3930
imp 3903 3931
spec 3607 51 2568
spec 3932 51 3933
= 265 2392
imp 3935 89
all 3936
imp 3937 89
= 236 6
imp 3939 89
all 3940
imp 3941 89
imp 470 3942
spec 190 51 2568
spec 3943 1526 3944
spec 269 963 2568
mp 3938 3945 3946
mp 3899 3934 3947
mp 3895 3948 2568
mp 2308 2568 3949
= 17 1962
imp 3951 89
= 2310 3050
imp 3953 89
all 3954
imp 3955 89
* 2332 1531
s 3957
= 2331 3958
imp 3959 89
all 3960
imp 3961 89
* 1 3958
+ 3963 18
= 1583 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3962 3969
imp 3970 89
+ 2332 1
= 3972 3051
imp 3973 89
all 3974
imp 3975 89
+ 2703 1
= 3977 3171
imp 3978 89
all 3979
imp 3980 89
* 2703 1583
s 3982
= 7 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 5
= 1962 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
* 2703 698
s 3997
= 7 3998
imp 3999 89
all 4000
imp 4001 89
* 1 3998
+ 4003 5
= 963 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4002 4009
imp 4010 89
imp 3996 4011
imp 3981 4012
= 184 3718
imp 4014 89
all 4015
imp 4016 89
* 183 1962
s 4018
= 7 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 5
= 3011 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
imp 4032 1843
imp 4017 4033
all 4034
spec 4035 1468 2568
spec 4013 8 4036
= 3977 6
imp 4038 89
all 4039
imp 4040 89
imp 3560 4041
spec 190 1468 2568
spec 4042 2867 4043
mp 3956 4044 2568
mp 3976 4037 4045
* 2309 1531
s 4047
= 7 4048
imp 4049 89
all 4050
imp 4051 89
* 1 4048
+ 4053 5
= 1583 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4052 4059
imp 4060 89
* 631 1531
s 4062
= 184 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 17
= 1583 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
= 3377 3170
imp 4077 89
all 4078
imp 4079 89
* 696 1583
s 4081
= 719 4082
imp 4083 89
all 4084
imp 4085 89
* 1 4082
+ 4087 127
= 1962 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4086 4093
imp 4094 89
* 1551 1583
s 4096
= 7 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 5
= 1962 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
= 3413 3983
imp 4111 89
all 4112
imp 4113 89
+ 3988 150
= 1962 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4114 4120
imp 4121 89
imp 4110 4122
imp 4095 4123
imp 4080 4124
= 3432 3717
imp 4126 89
all 4127
imp 4128 89
* 699 1962
s 4130
= 184 4131
imp 4132 89
all 4133
imp 4134 89
* 1 4131
+ 4136 17
= 3011 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4135 4142
imp 4143 89
* 2450 1962
s 4145
= 7 4146
imp 4147 89
all 4148
imp 4149 89
* 1 4146
+ 4151 5
= 3011 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4150 4157
imp 4158 89
* 2451 1962
s 4160
= 2331 4161
imp 4162 89
all 4163
imp 4164 89
* 1 4161
+ 4166 18
= 3011 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4165 4172
imp 4173 89
imp 4159 4174
imp 4144 4175
imp 4129 4176
all 4177
v n13
s 4179
= 2310 4180
imp 4181 89
all 4182
imp 4183 89
* 631 3011
s 4185
= 184 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 17
= 3131 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
* 2309 3011
s 4200
= 7 4201
imp 4202 89
all 4203
imp 4204 89
* 1 4201
+ 4206 5
= 3131 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4205 4212
imp 4213 89
* 2332 3011
s 4215
= 2331 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 18
= 3131 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
imp 4214 4229
imp 4199 4230
imp 4184 4231
all 4232
all 4233
spec 4234 17 2568
spec 4178 5 4235
spec 4125 1 4236
mp 3956 4237 2568
= 719 3051
imp 4239 89
all 4240
imp 4241 89
all 4035
s 4180
= 184 4244
imp 4245 89
all 4246
imp 4247 89
* 183 3011
s 4249
= 7 4250
imp 4251 89
all 4252
imp 4253 89
* 1 4250
+ 4255 5
= 3131 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
imp 4263 1938
imp 4248 4264
all 4265
all 4266
= 697 3171
imp 4268 89
all 4269
imp 4270 89
* 696 698
s 4272
= 7 4273
imp 4274 89
all 4275
imp 4276 89
* 1 4273
+ 4278 5
= 963 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4277 4284
imp 4285 89
= 7 4082
imp 4287 89
all 4288
imp 4289 89
+ 4087 5
= 1962 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4290 4296
imp 4297 89
imp 4286 4298
imp 4271 4299
imp 4267 4300
v n14
s 4302
s 4303
= 184 4304
imp 4305 89
all 4306
imp 4307 89
* 183 3131
s 4309
= 7 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 5
= 3716 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
imp 4323 1971
imp 4308 4324
all 4325
all 4326
imp 1843 4032
imp 4017 4328
imp 4327 4329
all 4330
* 183 3716
s 4332
= 7 4333
imp 4334 89
all 4335
imp 4336 89
* 1 4333
+ 4338 5
= 4179 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4337 4344
imp 4345 89
imp 4346 4032
imp 937 4347
all 4348
all 4349
imp 1938 4263
imp 871 4351
imp 4350 4352
all 4353
all 4354
* 183 4179
s 4356
= 7 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 5
= 4302 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
= 3131 1836
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 1834 4375
imp 4376 89
imp 4370 4377
imp 937 4378
all 4379
all 4380
= 1962 1884
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 1882 4386
imp 4387 89
imp 4388 4323
imp 871 4389
imp 4381 4390
all 4391
all 4392
all 4393
* 183 4302
s 4395
= 7 4396
imp 4397 89
all 4398
imp 4399 89
v n15
* 1 4396
+ 4402 5
= 4401 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4400 4408
imp 4409 89
imp 4410 1843
imp 937 4411
all 4412
all 4413
imp 1982 4346
imp 871 4415
imp 4414 4416
all 4417
all 4418
all 4419
all 4420
v n16
= 4422 1964
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 1961 4427
imp 4428 89
imp 4429 1843
imp 937 4430
all 4431
all 4432
= 4302 1836
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 1834 4438
imp 4439 89
imp 1982 4440
imp 871 4441
imp 4433 4442
all 4443
all 4444
all 4445
all 4446
all 4447
spec 1991 1531 2568
spec 4448 963 4449
spec 4421 142 4450
spec 4394 127 4451
spec 4355 2868 4452
spec 4331 17 4453
spec 4301 5 4454
mp 4243 4455 2568
= 719 2309
imp 4457 89
all 4458
imp 4459 89
= 697 1551
imp 4461 89
all 4462
imp 4463 89
= 697 5
imp 4465 89
all 4466
imp 4467 89
imp 3560 4468
imp 4464 4469
+ 699 1
= 4471 17
imp 4472 89
all 4473
imp 4474 89
= 4471 5
imp 4476 89
all 4477
imp 4478 89
imp 123 4479
imp 4475 4480
all 4481
spec 140 183 2568
spec 4482 1468 4483
spec 4470 2868 4484
spec 117 183 2568
mp 4460 4485 4486
mp 3055 4487 2568
mp 4242 4456 4488
mp 1426 4489 2568
mp 4076 4238 4490
= 3377 3171
imp 4492 89
all 4493
imp 4494 89
* 1551 698
s 4496
= 7 4497
imp 4498 89
all 4499
imp 4500 89
* 1 4497
+ 4502 5
= 963 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4501 4508
imp 4509 89
imp 4510 4110
imp 4495 4511
imp 4267 4512
spec 4331 183 4453
spec 4513 1 4514
mp 4243 4515 2568
mp 3055 4516 2568
mp 2329 4517 2568
mp 4061 4491 4518
mp 3971 4046 4519
intro 4520
= 719 3011
imp 4522 89
all 4523
imp 4524 89
= 3377 6
imp 4526 89
all 4527
imp 4528 89
imp 4468 4529
spec 190 183 2568
spec 4530 1962 4531
= 128 3011
imp 4533 89
all 4534
imp 4535 89
= 127 1
imp 4537 89
imp 4538 4468
imp 1876 4539
spec 225 17 2568
spec 4540 1962 4541
= 719 3050
imp 4543 89
all 4544
imp 4545 89
= 697 6
imp 4547 89
all 4548
imp 4549 89
imp 4550 1876
spec 1065 17 2568
spec 4551 1962 4552
imp 4529 4468
spec 1065 183 2568
spec 4554 2867 4555
mp 3055 4556 2568
mp 4546 4553 4557
mp 4536 4542 4558
mp 3952 4559 2568
mp 4525 4532 4560
mp 3956 4521 4561
mp 2347 2568 4562
intro 4563
s 831
+ 4565 1
s 6
s 4567
* 4568 698
s 4569
= 4566 4570
imp 4571 89
all 4572
imp 4573 89
* 1 4570
+ 4575 831
= 963 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4574 4581
imp 4582 89
subst 548 17 1962 2568 2654
+ 5 17
s 4585
+ 4586 1
s 3171
* 4588 698
s 4589
= 4587 4590
imp 4591 89
all 4592
imp 4593 89
* 1 4590
+ 4595 4585
= 963 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4594 4601
imp 4602 89
* 3050 142
s 4604
= 184 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 17
= 698 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
+ 1526 1
= 4619 4605
imp 4620 89
all 4621
imp 4622 89
+ 4610 963
= 698 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4623 4629
imp 4630 89
+ 2392 1
* 3170 698
s 4633
= 4632 4634
imp 4635 89
all 4636
imp 4637 89
* 1 4634
+ 4639 1531
= 963 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4638 4645
imp 4646 89
= 7 4634
imp 4648 89
all 4649
imp 4650 89
+ 4639 5
= 963 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4651 4657
imp 4658 89
= 963 1
imp 4659 4660
imp 4647 4661
* 3717 963
s 4663
= 184 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 17
= 1531 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
= 7 4664
imp 4678 89
all 4679
imp 4680 89
+ 4669 5
= 1531 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 119
imp 4677 4690
all 4691
= 7 4063
imp 4693 89
all 4694
imp 4695 89
+ 4068 5
= 1583 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4696 4702
imp 4703 89
imp 4704 119
imp 4076 4705
all 4706
all 4707
= 1962 1419
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 1417 4713
imp 4714 89
= 1962 1431
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 1430 4720
imp 4721 89
imp 4722 119
imp 4715 4723
all 4724
all 4725
all 4726
spec 1444 142 2568
spec 4727 127 4728
spec 4708 1962 4729
spec 4692 698 4730
spec 4662 5 4731
* 3050 1531
s 4733
= 4619 4734
imp 4735 89
all 4736
imp 4737 89
* 1 4734
+ 4739 963
= 1583 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4738 4745
imp 4746 89
+ 3050 1
= 4748 3051
imp 4749 89
all 4750
imp 4751 89
+ 3170 1
= 4753 3171
imp 4754 89
all 4755
imp 4756 89
* 3170 1583
s 4758
= 7 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 5
= 1962 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
imp 4772 4659
imp 4757 4773
spec 4035 1962 2568
spec 4774 698 4775
= 4748 3050
imp 4777 89
all 4778
imp 4779 89
= 4753 3170
imp 4781 89
all 4782
imp 4783 89
= 4753 5
imp 4785 89
all 4786
imp 4787 89
imp 4788 4788
imp 4784 4789
+ 3717 1
= 4791 17
imp 4792 89
all 4793
imp 4794 89
= 4791 5
imp 4796 89
all 4797
imp 4798 89
imp 123 4799
imp 4795 4800
all 4801
spec 140 2867 2568
spec 4802 2867 4803
spec 4790 2868 4804
spec 107 2867 2568
mp 4780 4805 4806
spec 117 2867 2568
mp 4752 4807 4808
mp 4752 4776 4809
mp 4747 4810 2568
mp 4631 4732 4811
* 6 698
s 4813
= 719 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 127
= 963 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
subst 4827 17 1962 2568 2568
mp 4618 4812 4828
+ 1531 5
s 4830
+ 4831 1
= 4832 4590
imp 4833 89
all 4834
imp 4835 89
+ 4595 4830
= 963 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
* 3051 142
s 4845
= 7 4846
imp 4847 89
all 4848
imp 4849 89
* 1 4846
+ 4851 5
= 698 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4850 4857
imp 4858 89
+ 2867 1
= 4860 4846
imp 4861 89
all 4862
imp 4863 89
+ 4851 1962
= 698 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4864 4870
imp 4871 89
* 3171 698
s 4873
= 4748 4874
imp 4875 89
all 4876
imp 4877 89
* 1 4874
+ 4879 3011
= 963 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4878 4885
imp 4886 89
= 7 4874
imp 4888 89
all 4889
imp 4890 89
+ 4879 5
= 963 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
= 1962 1
imp 4899 4900
imp 4887 4901
* 3718 963
s 4903
= 184 4904
imp 4905 89
all 4906
imp 4907 89
* 1 4904
+ 4909 17
= 1531 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
= 7 4904
imp 4918 89
all 4919
imp 4920 89
+ 4909 5
= 1531 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 4929 119
imp 4917 4930
all 4931
spec 4708 2867 4729
spec 4932 1583 4933
spec 4902 1 4934
* 3051 1531
s 4936
= 4860 4937
imp 4938 89
all 4939
imp 4940 89
* 1 4937
+ 4942 1962
= 1583 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4941 4948
imp 4949 89
+ 3051 1
= 4951 3051
imp 4952 89
all 4953
imp 4954 89
+ 3171 1
= 4956 3171
imp 4957 89
all 4958
imp 4959 89
* 3171 1583
s 4961
= 7 4962
imp 4963 89
all 4964
imp 4965 89
* 1 4962
+ 4967 5
= 1962 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4966 4973
imp 4974 89
imp 4975 4899
imp 4960 4976
spec 4035 2867 2568
spec 4977 1583 4978
spec 107 2868 2568
mp 4955 4979 4980
mp 4950 4981 2568
mp 4872 4935 4982
* 4567 698
s 4984
= 184 4985
imp 4986 89
all 4987
imp 4988 89
* 1 4985
+ 4990 17
= 963 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4989 4996
imp 4997 89
subst 4998 17 1962 2568 2568
mp 4859 4983 4999
subst 4844 1583 1 5000 2568
subst 4603 698 5 4829 5001
subst 4583 1962 17 4584 5002
mp 2347 2568 5003
intro 5004
mp 3952 4564 5005
intro 5006
dne 5007
intro 5008
intro 5009
intro 5010
gen 5011
gen 5012
gen 5013
mp 3059 2568 5014
mp 3078 5015 2568
intro 5016
mp 3081 3950 5017
intro 5018
mp 3084 3880 5019
intro 5020
mp 3087 3822 5021
intro 5022
mp 3820 3821 5023
intro 5024
intro 5025
mp 3608 2568 2568
intro 5027
intro 5028
mp 3610 2568 5029
intro 5030
dne 5031
mp 3608 5026 5032
intro 5033
mp 3078 2568 2568
intro 5035
intro 5036
mp 3610 2568 5037
intro 5038
dne 5039
mp 3078 5034 5040
intro 5041
mp 3611 5042 2568
mp 3760 2568 5043
intro 5044
gen 5045
mp 3613 2568 5046
intro 5047
dne 5048
mp 3715 2568 5049
intro 5050
gen 5051
mp 3616 3685 5052
intro 5053
dne 5054
mp 3093 3600 5055
intro 5056
mp 3096 3220 5057
intro 5058
mp 3219 2568 5059
intro 5060
gen 5061
mp 3116 3130 5062
intro 5063
dne 5064
intro 5065
mp 1566 2568 2568
intro 5067
intro 5068
mp 2401 2568 5069
intro 5070
dne 5071
mp 1566 5066 5072
intro 5073
mp 2400 2568 2568
intro 5075
intro 5076
mp 2401 2568 5077
intro 5078
dne 5079
mp 2400 5074 5080
intro 5081
mp 2402 2568 2568
intro 5083
intro 5084
mp 2404 2568 5085
intro 5086
dne 5087
mp 2402 5082 5088
intro 5089
mp 2308 2568 2568
intro 5091
intro 5092
mp 2404 2568 5093
intro 5094
dne 5095
mp 2308 5090 5096
intro 5097
mp 2405 2568 2568
intro 5099
intro 5100
mp 2407 2568 5101
intro 5102
dne 5103
mp 2405 5098 5104
intro 5105
mp 2296 2568 2568
intro 5107
intro 5108
mp 2407 2568 5109
intro 5110
dne 5111
mp 2296 5106 5112
intro 5113
mp 2408 5114 2568
mp 3099 2568 5115
intro 5116
gen 5117
mp 2410 2568 5118
intro 5119
dne 5120
mp 3010 2568 5121
intro 5122
gen 5123
mp 2413 2568 5124
intro 5125
dne 5126
intro 5127
gen 5128
gen 5129
mp 2490 2974 5130
intro 5131
s 378
= 5133 2289
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 2288 5138
imp 5139 89
= 5133 2301
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 2300 5145
imp 5146 89
= 5133 1419
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 1417 5152
imp 5153 89
= 5133 2322
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 2320 5159
imp 5160 89
= 5133 2340
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 2338 5166
imp 5167 89
imp 5161 5168
imp 5154 5169
imp 2372 5170
all 5171
all 5172
all 5173
imp 5147 89
imp 5174 5175
imp 5176 89
imp 5177 89
imp 5147 5178
imp 5179 89
imp 5180 89
imp 5140 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
spec 2389 5133 2568
* 51 51
s 5188
= 265 5189
imp 5190 89
all 5191
imp 5192 89
* 1 5189
+ 5194 0
= 5133 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 5193 5200
imp 5201 89
* 235 51
s 5203
= 236 5204
imp 5205 89
all 5206
imp 5207 89
* 1 5204
+ 5209 51
= 5133 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5208 5215
imp 5216 89
* 631 51
s 5218
= 184 5219
imp 5220 89
all 5221
imp 5222 89
* 1 5219
+ 5224 17
= 5133 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5223 5230
imp 5231 89
* 2309 51
s 5233
= 7 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 5
= 5133 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
* 2332 51
s 5248
= 2331 5249
imp 5250 89
all 5251
imp 5252 89
* 1 5249
+ 5254 18
= 5133 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5253 5260
imp 5261 89
imp 5247 5262
imp 5232 5263
imp 2372 5264
all 5265
all 5266
all 5267
imp 5217 89
imp 5268 5269
imp 5270 89
imp 5271 89
imp 5217 5272
imp 5273 89
imp 5274 89
imp 5202 5275
imp 5276 89
spec 5184 51 2568
+ 51 51
= 5279 5189
spec 5191 51 2568
= 1 5189
= 5189 1
= 1 5279
= 5279 1
+ 51 0
s 5286
= 5287 208
add0 51
law 5289
refl 5287
law 5291
subst 5288 5286 51 5290 5292
addS 51 0
law 5294
subst 5285 5287 235 5293 5295
refl 5279
law 5297
subst 5284 5279 235 5296 5298
= 5189 208
spec 56 51 2568
refl 5189
law 5302
subst 5300 5188 51 5301 5303
subst 5283 235 5279 5299 5304
subst 5282 5189 5279 5305 5303
mp 5280 5281 5306
intro 5307
mp 5193 2568 5308
* 235 5189
+ 5310 0
= 5133 5311
spec 5197 235 2568
= 5133 1
+ 51 5279
+ 51 5315
= 1 5311
= 5311 1
+ 5316 0
add0 5316
law 5320
+ 1 0
= 5311 5322
= 5310 1
* 5279 5279
= 5325 1
+ 5279 5279
+ 5279 1
+ 51 265
= 5328 5329
+ 51 5
+ 5331 1
+ 51 8
= 5332 5333
all 5334
spec 23 51 2568
spec 5335 51 5336
spec 5330 5279 5337
* 51 5279
+ 5339 5339
= 5340 1
+ 5279 5339
= 5342 5328
= 5339 1
+ 5188 5188
= 5345 1
+ 51 5188
= 5347 265
refl 5347
law 5349
subst 5348 5188 51 5301 5350
+ 1 5188
= 5345 5352
refl 5345
law 5354
subst 5353 5188 51 5301 5355
subst 5346 5347 5279 5351 5356
* 51 265
+ 5188 55
= 5358 5359
* 51 8
+ 1446 55
= 5361 5362
all 5363
spec 74 51 2568
spec 5364 51 5365
spec 5360 51 5366
subst 5344 5345 5279 5357 5367
refl 5342
law 5369
subst 5343 5339 5279 5368 5370
+ 1 5339
= 5340 5372
refl 5340
law 5374
subst 5373 5339 5279 5368 5375
subst 5341 5342 5327 5371 5376
* 5279 1
+ 55 55
= 5378 5379
* 5331 1
+ 55 59
= 5381 5382
all 5383
spec 80 51 2568
spec 5384 51 5385
spec 5380 5279 5386
subst 5326 5340 5327 5377 5387
subst 5326 5327 5316 5338 5388
* 5279 5189
= 5390 5378
refl 5390
law 5392
subst 5391 5189 5279 5305 5393
= 5310 5194
refl 5310
law 5396
subst 5395 235 5279 5299 5397
subst 5324 5390 5325 5394 5398
subst 5324 5325 5316 5389 5399
refl 5311
law 5401
subst 5323 5310 5316 5400 5402
subst 5318 5319 5316 5321 5403
subst 5317 5311 5316 5404 5402
+ 5315 51
= 5406 1
+ 5279 51
+ 51 5408
= 5409 265
spec 5330 51 5337
refl 5409
law 5412
subst 5410 5408 5315 5411 5413
+ 5315 1
+ 51 5328
= 5415 5416
spec 5335 5279 5336
spec 5417 51 5418
subst 5407 5409 5316 5414 5419
s 5315
= 1 5406
+ 5315 0
s 5423
= 5424 208
add0 5315
law 5426
refl 5424
law 5428
subst 5425 5423 5315 5427 5429
addS 5315 0
law 5431
subst 5407 5424 5421 5430 5432
refl 5406
law 5434
subst 5422 5406 5421 5433 5435
= 5133 208
= 378 1
s 5279
= 1 5408
= 5408 1
+ 5279 0
s 5442
= 5443 208
add0 5279
law 5445
refl 5443
law 5447
subst 5444 5442 5279 5446 5448
addS 5279 0
law 5450
subst 5441 5443 5439 5449 5451
refl 5408
law 5453
subst 5440 5408 5439 5452 5454
= 378 208
refl 378
law 5457
subst 5456 235 5279 5299 5458
subst 5438 5439 5408 5455 5459
subst 5438 5408 5315 5411 5460
refl 5133
law 5462
subst 5437 378 5315 5461 5463
subst 5314 5421 5406 5436 5464
subst 5314 5406 5316 5420 5465
subst 5314 5316 5311 5405 5466
mp 5312 5313 5467
intro 5468
mp 5199 5309 5469
intro 5470
mp 5202 2568 5471
+ 235 51
= 5473 5204
spec 5206 51 2568
= 5473 1
= 1 5204
= 5204 1
= 5204 208
= 5203 1
* 5279 51
= 5481 1
spec 5380 51 5386
subst 5482 5345 5279 5357 5483
= 5203 52
refl 5203
law 5486
subst 5485 235 5279 5299 5487
subst 5480 5481 5279 5484 5488
refl 5204
law 5490
subst 5479 5203 5279 5489 5491
subst 5478 5439 5408 5455 5492
subst 5478 5408 5315 5411 5493
subst 5477 5204 5315 5494 5491
+ 1 51
= 5473 5496
refl 5473
law 5498
subst 5497 235 5279 5299 5499
subst 5476 5408 5315 5411 5500
subst 5476 5315 5204 5495 5501
mp 5474 5475 5502
intro 5503
mp 5208 2568 5504
* 51 5204
+ 5506 51
= 5133 5507
spec 5212 51 2568
= 1 5507
= 5507 1
= 5507 5496
= 5506 1
* 51 5315
= 5514 1
+ 5188 5339
= 5516 1
+ 51 5339
= 5518 265
refl 5518
law 5520
subst 5519 5339 5279 5368 5521
= 5516 5372
refl 5516
law 5524
subst 5523 5188 51 5301 5525
subst 5517 5518 5315 5522 5526
spec 5360 5279 5366
subst 5515 5516 5315 5527 5528
= 5506 55
refl 5506
law 5531
subst 5530 5204 5315 5494 5532
subst 5513 5514 5315 5529 5533
refl 5507
law 5535
subst 5512 5506 5315 5534 5536
subst 5511 5406 5316 5420 5537
subst 5510 5507 5316 5538 5536
subst 5314 5316 5507 5539 5466
mp 5508 5509 5540
intro 5541
mp 5214 5505 5542
intro 5543
mp 5217 2568 5544
= 2310 631
imp 5546 89
all 5547
imp 5548 89
spec 196 183 2568
= 265 631
imp 5551 89
all 5552
imp 5553 89
= 3377 51
imp 5555 89
all 5556
imp 5557 89
imp 470 3560
imp 5558 5559
spec 3573 51 3574
spec 5560 183 5561
mp 2372 5562 2568
spec 269 17 2568
mp 5554 5563 5564
mp 5549 5550 5565
intro 5566
dne 5567
intro 5568
intro 5569
intro 5570
gen 5571
gen 5572
gen 5573
mp 5268 2568 5574
mp 5217 5575 5544
intro 5576
mp 5271 5545 5577
intro 5578
mp 5274 5472 5579
intro 5580
mp 5277 5278 5581
intro 5582
mp 5186 5187 5583
intro 5584
mp 2391 5132 5585
intro 5586
imp 2314 5170
all 5588
all 5589
all 5590
imp 5140 89
imp 5591 5592
imp 5593 89
imp 5594 89
imp 5147 5595
imp 5596 89
imp 5597 89
imp 5140 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
spec 2366 5133 2568
imp 2314 5264
all 5605
all 5606
all 5607
imp 5202 89
imp 5608 5609
imp 5610 89
imp 5611 89
imp 5217 5612
imp 5613 89
imp 5614 89
imp 5202 5615
imp 5616 89
spec 5601 51 2568
= 2 631
imp 5619 89
all 5620
imp 5621 89
= 3377 0
imp 5623 89
all 5624
imp 5625 89
imp 112 3560
imp 5626 5627
spec 3573 0 3574
spec 5628 183 5629
mp 2314 5630 2568
spec 112 183 2568
mp 5622 5631 5632
mp 5549 5550 5633
intro 5634
dne 5635
intro 5636
intro 5637
intro 5638
gen 5639
gen 5640
gen 5641
mp 5608 2568 5642
mp 5202 5643 5471
intro 5644
mp 5611 5545 5645
intro 5646
mp 5614 5472 5647
intro 5648
mp 5617 5618 5649
intro 5650
mp 5603 5604 5651
intro 5652
mp 2368 5587 5653
intro 5654
= 719 5
imp 5656 89
all 5657
imp 5658 89
= 607 5
imp 5660 89
all 5661
imp 5662 89
= 236 142
imp 5664 89
all 5665
imp 5666 89
imp 4468 431
imp 5667 5668
imp 5663 5669
spec 440 17 2568
spec 5670 1 5671
spec 512 5 2568
mp 2278 5673 2568
intro 5674
mp 514 5672 5675
mp 411 5676 2568
* 51 127
s 5678
+ 5679 1
= 5680 5
imp 5681 89
all 5682
imp 5683 89
= 719 5679
imp 5685 89
all 5686
imp 5687 89
= 697 3824
imp 5689 89
all 5690
imp 5691 89
+ 3824 1
= 5693 5
imp 5694 89
all 5695
imp 5696 89
imp 5697 4468
imp 5692 5698
spec 4482 3288 4483
spec 5699 1 5700
= 183 3288
= 631 1
imp 5703 4468
spec 125 183 2568
spec 5704 3288 5705
+ 51 17
= 1 5679
= 5679 1
+ 17 51
= 128 3645
spec 15 17 2568
spec 5711 51 5712
+ 127 51
= 1 5714
= 5714 1
+ 17 0
s 5717
+ 127 0
s 5719
= 5720 208
add0 17
law 5722
refl 5718
law 5724
subst 5721 5717 17 5723 5725
addS 17 0
law 5727
subst 5716 5718 183 5726 5728
refl 5710
law 5730
subst 5715 5710 183 5729 5731
= 5679 208
spec 56 17 2568
refl 3288
law 5735
subst 5733 3287 17 5734 5736
subst 5709 183 5710 5732 5737
subst 5709 5710 5707 5713 5738
subst 5708 3288 5707 5739 5736
subst 5703 5710 5707 5713 5732
subst 5703 5707 3288 5740 5741
mp 5702 5706 5742
mp 5688 5701 5743
* 17 127
+ 5745 1
= 5746 5
imp 5747 89
all 5748
imp 5749 89
= 5680 5745
imp 5751 89
all 5752
imp 5753 89
* 127 142
= 5693 5755
imp 5756 89
all 5757
imp 5758 89
+ 5755 1
= 5760 5
imp 5761 89
all 5762
imp 5763 89
imp 5764 5697
imp 5759 5765
+ 3847 1
= 5767 17
imp 5768 89
all 5769
imp 5770 89
= 5767 5
imp 5772 89
all 5773
imp 5774 89
imp 123 5775
imp 5771 5776
all 5777
* 5 17
spec 140 3288 2568
spec 5778 5779 5780
spec 5766 1 5781
= 128 127
imp 5783 89
all 5784
imp 5785 89
= 5693 163
imp 5787 89
all 5788
imp 5789 89
imp 1876 5790
imp 1212 5791
imp 411 5792
+ 3288 1
= 5794 605
imp 5795 89
all 5796
imp 5797 89
imp 123 5798
imp 686 5799
imp 5667 5800
all 5801
= 5794 163
imp 5803 89
all 5804
imp 5805 89
imp 123 5806
imp 686 5807
imp 411 5808
all 5809
all 5810
spec 2276 51 2568
spec 5811 5 5812
spec 5802 17 5813
spec 5793 17 5814
mp 281 5815 2568
imp 240 470
imp 390 5817
imp 123 470
imp 686 5819
all 5820
spec 140 51 2568
spec 5821 235 5822
spec 5818 17 5823
= 2 51
imp 5825 89
all 5826
imp 5827 89
imp 112 269
spec 190 0 2568
spec 5829 51 5830
spec 112 51 2568
mp 5828 5831 5832
mp 390 5824 5833
mp 411 5834 2568
mp 553 5816 5835
spec 107 17 2568
mp 5786 5836 5837
mp 5754 5782 5838
= 5779 1
= 5745 1
imp 5841 5764
spec 125 5779 2568
spec 5842 1 5843
= 1 664
= 506 1630
spec 66 17 2568
spec 5846 5 5847
refl 69
law 5849
subst 5845 69 5779 5848 5850
subst 5841 69 1 2568 5851
mp 5840 5844 5852
mp 5750 5839 5853
mp 5684 5744 5854
mp 5659 5677 5855
intro 5856
intro 5857
intro 5858
gen 5859
gen 5860
gen 5861
mp 2284 5655 5862
intro 5863
* 696 17
+ 5865 1
= 5866 163
imp 5867 89
all 5868
imp 5869 89
= 2266 5865
imp 5871 89
all 5872
imp 5873 89
* 698 127
s 5875
+ 5876 1
* 699 127
= 5877 5878
imp 5879 89
all 5880
imp 5881 89
+ 5878 1
= 5883 5
imp 5884 89
all 5885
imp 5886 89
= 5877 5
imp 5888 89
all 5889
imp 5890 89
imp 5887 5891
imp 5882 5892
* 963 142
s 5894
+ 5895 1
= 5896 17
imp 5897 89
all 5898
imp 5899 89
= 5896 5
imp 5901 89
all 5902
imp 5903 89
imp 123 5904
imp 5900 5905
all 5906
s 163
spec 140 5908 2568
spec 5907 2623 5909
spec 5893 70 5910
+ 161 51
+ 5912 1
= 5913 5865
imp 5914 89
all 5915
imp 5916 89
= 2266 5912
imp 5918 89
all 5919
imp 5920 89
+ 5875 51
= 5877 5922
imp 5923 89
all 5924
imp 5925 89
+ 5922 1
= 5927 5
imp 5928 89
all 5929
imp 5930 89
imp 5931 5891
imp 5926 5932
+ 163 51
spec 5907 5934 5909
spec 5933 2623 5935
= 5908 5934
= 2265 1
imp 5938 5891
spec 125 5908 2568
spec 5939 5934 5940
* 5 127
+ 51 5942
= 1 5912
= 5912 1
+ 5942 51
* 17 142
+ 5947 1
+ 1 5947
= 5948 5949
spec 15 5942 2568
spec 5950 51 5951
= 5912 5496
* 1 142
= 607 5954
spec 66 127 2568
spec 5955 5 5956
refl 5934
law 5958
subst 5953 163 5942 5957 5959
subst 5945 5946 5943 5952 5960
subst 5944 5934 5943 5961 5959
s 5942
+ 5947 51
= 1 5964
= 5964 1
+ 5942 0
s 5967
+ 5947 0
s 5969
= 5970 208
add0 5942
law 5972
refl 5968
law 5974
subst 5971 5967 5942 5973 5975
addS 5942 0
law 5977
subst 5966 5968 5963 5976 5978
refl 5946
law 5980
subst 5965 5946 5963 5979 5981
= 2265 208
refl 5908
law 5984
subst 5983 163 5942 5957 5985
subst 5938 5963 5946 5982 5986
subst 5938 5946 5943 5952 5987
subst 5938 5943 5934 5962 5988
mp 5937 5941 5989
mp 5921 5936 5990
+ 161 17
+ 5992 1
= 5993 5865
imp 5994 89
all 5995
imp 5996 89
= 5913 5992
imp 5998 89
all 5999
imp 6000 89
+ 5875 127
= 5927 6002
imp 6003 89
all 6004
imp 6005 89
+ 6002 1
= 6007 5
imp 6008 89
all 6009
imp 6010 89
imp 6011 5931
imp 6006 6012
+ 5894 51
+ 6014 1
= 6015 17
imp 6016 89
all 6017
imp 6018 89
= 6015 5
imp 6020 89
all 6021
imp 6022 89
imp 123 6023
imp 6019 6024
all 6025
+ 163 5
spec 140 5934 2568
spec 6026 6027 6028
spec 6013 2623 6029
= 162 161
imp 6031 89
all 6032
imp 6033 89
+ 5875 1
= 6035 5875
imp 6036 89
all 6037
imp 6038 89
+ 5875 5
= 5927 6040
imp 6041 89
all 6042
imp 6043 89
imp 470 6044
imp 6039 6045
+ 5894 1
= 6047 5894
imp 6048 89
all 6049
imp 6050 89
+ 5894 17
+ 6052 1
+ 5894 5
= 6053 6054
imp 6055 89
all 6056
imp 6057 89
imp 123 6058
imp 6051 6059
all 6060
* 1531 698
+ 6062 1
= 6063 127
imp 6064 89
all 6065
imp 6066 89
+ 6062 17
+ 6068 1
= 6069 150
imp 6070 89
all 6071
imp 6072 89
imp 123 6073
imp 6067 6074
all 6075
all 6076
spec 159 163 2568
spec 6077 163 6078
spec 6061 51 6079
spec 6046 5 6080
spec 107 163 2568
mp 6034 6081 6082
mp 686 6083 2568
mp 6001 6030 6084
= 6027 2623
= 5992 1
imp 6087 6011
spec 125 6027 2568
spec 6088 2623 6089
+ 5 5942
= 1 5865
= 5865 1
+ 51 127
* 6094 5
+ 51 142
* 6096 17
= 6097 1
+ 1446 163
+ 3287 161
= 6100 1
+ 5 163
+ 17 161
= 6103 25
refl 6102
law 6105
subst 6104 163 5942 5957 6106
+ 1 161
= 6100 6108
spec 56 5 2568
refl 6099
law 6111
subst 6109 1446 5 6110 6112
subst 6101 6102 6091 6107 6113
* 6096 1
+ 55 607
= 6115 6116
spec 5384 127 5385
spec 6117 5 6118
subst 6098 6099 6091 6114 6119
* 1 17
= 5865 6121
= 696 1
+ 1 142
= 143 6124
spec 15 127 2568
spec 6125 51 6126
+ 142 51
= 1 6128
= 6128 1
+ 142 0
s 6131
= 6132 208
add0 127
law 6134
refl 5720
law 6136
subst 6133 5719 127 6135 6137
addS 127 0
law 6139
subst 6130 5720 631 6138 6140
refl 5714
law 6142
subst 6129 5714 631 6141 6143
subst 6123 5714 6094 6127 6144
refl 2623
law 6146
subst 6122 631 6094 6145 6147
subst 6093 6095 6091 6120 6148
subst 6092 2623 6091 6149 6147
+ 5942 5
spec 5950 5 5951
= 5992 42
refl 6027
law 6154
subst 6153 163 5942 5957 6155
subst 6087 6151 6091 6152 6156
subst 6087 6091 2623 6150 6157
mp 6086 6090 6158
mp 5997 6085 6159
mp 5917 5991 6160
mp 5874 5911 6161
= 4471 142
imp 6163 89
all 6164
imp 6165 89
= 5883 605
imp 6167 89
all 6168
imp 6169 89
imp 136 6170
imp 6166 6171
= 4619 698
imp 6173 89
all 6174
imp 6175 89
* 1526 17
+ 6177 1
= 6178 797
imp 6179 89
all 6180
imp 6181 89
imp 123 6182
imp 6176 6183
all 6184
= 4632 127
imp 6186 89
all 6187
imp 6188 89
* 2392 17
+ 6190 1
= 6191 163
imp 6192 89
all 6193
imp 6194 89
imp 123 6195
imp 6189 6196
all 6197
all 6198
spec 172 631 2568
spec 6199 17 6200
spec 6185 5 6201
spec 6172 1 6202
mp 2264 6203 2568
mp 123 6204 2568
mp 5870 6162 6205
intro 6206
intro 6207
intro 6208
gen 6209
gen 6210
gen 6211
gen 6212
mp 2277 5864 6213
intro 6214
subst 430 5 1 2568 2568
mp 430 2568 6216
intro 6217
intro 6218
intro 6219
gen 6220
gen 6221
mp 2260 6215 6222
intro 6223
imp 377 765
all 6225
imp 6226 89
imp 281 6227
imp 6228 89
imp 1072 6229
imp 6229 1072
imp 6231 89
imp 6230 6232
spec 2242 5 2568
mp 6231 2568 2568
intro 6235
intro 6236
mp 6233 6234 6237
intro 6238
dne 6239
mp 281 2568 2568
imp 1084 421
= 70 142
imp 6243 89
all 6244
imp 6245 89
imp 289 1091
imp 240 6247
all 6248
imp 6249 89
imp 6246 6250
imp 6251 89
imp 6252 89
imp 281 6253
imp 6254 89
imp 1086 6255
imp 6256 89
imp 6242 6257
imp 6258 89
imp 1104 119
imp 6259 6260
imp 1154 232
imp 248 1165
imp 240 6263
all 6264
imp 6265 89
imp 1090 6266
imp 6267 89
imp 6268 89
imp 240 6269
imp 6270 89
imp 1156 6271
imp 6272 89
imp 6262 6273
imp 6274 89
imp 6275 119
imp 1178 6276
all 6277
spec 2247 17 2568
spec 6278 1 6279
spec 6261 5 6280
mp 377 6281 2568
mp 1352 6282 2568
subst 119 5 17 2568 6283
intro 6284
gen 6285
mp 6226 6241 6286
intro 6287
mp 6229 6240 6288
subst 430 5 17 2655 6289
intro 6290
intro 6291
intro 6292
intro 6293
gen 6294
gen 6295
gen 6296
mp 2255 6224 6297
intro 6298
= 506 142
imp 6300 89
all 6301
imp 6302 89
imp 663 1091
imp 240 6304
all 6305
imp 6306 89
imp 6303 6307
imp 6308 89
imp 6309 89
imp 411 6310
imp 6311 89
imp 1100 740
imp 6312 6313
imp 6271 119
imp 1174 6315
all 6316
spec 320 17 2568
spec 6317 5 6318
spec 6314 1 6319
mp 1349 2568 2568
intro 6321
intro 6322
mp 1351 2568 6323
intro 6324
dne 6325
mp 373 6326 2568
mp 303 6320 6327
mp 374 2568 2568
intro 6329
intro 6330
mp 376 2568 6331
intro 6332
dne 6333
mp 373 6334 2568
mp 316 6328 6335
mp 119 2568 6336
intro 6337
mp 372 2568 2568
intro 6339
intro 6340
mp 376 2568 6341
intro 6342
dne 6343
mp 371 6344 2568
refl 1
law 6346
subst 424 1 51 6345 6347
mp 1348 2568 2568
intro 6349
intro 6350
mp 1351 2568 6351
intro 6352
dne 6353
mp 371 6354 2568
subst 740 51 1 6348 6355
mp 119 2568 6356
intro 6357
mp 373 6338 6358
intro 6359
dne 6360
intro 6361
intro 6362
gen 6363
gen 6364
gen 6365
mp 2248 6299 6366
intro 6367
mp 240 2568 2568
intro 6369
intro 6370
mp 429 2568 6371
intro 6372
dne 6373
mp 240 2568 6374
spec 2196 1 2568
mp 430 6376 2568
mp 2195 6375 6377
intro 6378
intro 6379
mp 2238 2568 6380
spec 1261 1 2568
spec 6225 1 2568
mp 537 6383 2568
imp 377 430
spec 540 5 2568
spec 196 51 2568
subst 240 5 51 2568 2568
mp 2225 6387 6388
intro 6389
mp 422 6386 6390
spec 6385 1 6391
mp 537 6392 2568
subst 430 1 5 6384 6393
mp 1072 2568 6394
intro 6395
gen 6396
mp 1260 6382 6397
intro 6398
dne 6399
intro 6400
mp 2195 2568 2568
intro 6402
intro 6403
mp 2236 2568 6404
intro 6405
dne 6406
mp 2195 6401 6407
intro 6408
mp 2236 2568 6371
intro 6410
dne 6411
mp 240 6409 6412
intro 6413
mp 2237 6414 2568
intro 6415
mp 2239 6381 6416
intro 6417
gen 6418
mp 2243 6368 6419
intro 6420
subst 430 1 51 2568 2568
mp 2231 2568 6422
intro 6423
intro 6424
gen 6425
mp 2234 6421 6426
intro 6427
mp 2225 2568 2568
intro 6429
intro 6430
mp 2230 2568 6431
intro 6432
dne 6433
mp 2225 6387 6434
intro 6435
mp 2232 6428 6436
intro 6437
subst 430 1 0 2568 2568
mp 2218 2568 6439
intro 6440
intro 6441
gen 6442
mp 2221 6438 6443
intro 6444
imp 112 240
imp 2212 6446
imp 123 240
imp 281 6448
all 6449
spec 140 235 2568
spec 6450 0 6451
spec 6447 51 6452
mp 2212 2568 2568
intro 6454
intro 6455
mp 2217 2568 6456
intro 6457
dne 6458
mp 2212 6453 6459
mp 5828 6460 5832
mp 2225 6387 6461
intro 6462
mp 2219 6445 6463
intro 6464
imp 1104 548
spec 2196 17 2568
mp 1142 6467 2568
spec 6466 1 6468
mp 377 6469 2568
intro 6470
= 719 127
imp 6472 89
all 6473
imp 6474 89
spec 196 17 2568
+ 2198 1
= 6477 127
imp 6478 89
all 6479
imp 6480 89
= 697 2113
imp 6482 89
all 6483
imp 6484 89
+ 2113 1
= 6486 5
imp 6487 89
all 6488
imp 6489 89
imp 6490 4468
imp 6485 6491
spec 4482 1705 4483
spec 6492 17 6493
mp 2202 6494 2568
+ 1705 1
= 6496 127
imp 6497 89
all 6498
imp 6499 89
= 6477 1705
imp 6501 89
all 6502
imp 6503 89
= 6486 2198
imp 6505 89
all 6506
imp 6507 89
= 6477 5
imp 6509 89
all 6510
imp 6511 89
imp 6512 6490
imp 6508 6513
* 142 142
+ 6515 1
= 6516 17
imp 6517 89
all 6518
imp 6519 89
= 6516 5
imp 6521 89
all 6522
imp 6523 89
imp 123 6524
imp 6520 6525
all 6526
* 1 1
spec 140 1705 2568
spec 6527 6528 6529
spec 6514 17 6530
= 6486 69
imp 6532 89
all 6533
imp 6534 89
imp 136 6535
imp 132 6536
+ 698 1
= 6538 127
imp 6539 89
all 6540
imp 6541 89
* 698 17
+ 6543 1
= 6544 163
imp 6545 89
all 6546
imp 6547 89
imp 123 6548
imp 6542 6549
all 6550
all 6551
spec 172 5 2568
spec 6552 1 6553
spec 170 5 6554
spec 6537 1 6555
mp 123 6556 2568
mp 123 6557 2568
mp 6504 6531 6558
imp 2186 1724
imp 6259 6560
= 8 698
imp 6562 89
all 6563
imp 6564 89
imp 2186 6565
imp 1178 6566
all 6567
spec 2192 17 2568
imp 1127 5667
imp 1104 6570
= 236 698
imp 6572 89
all 6573
imp 6574 89
imp 407 6575
imp 6275 6576
all 6577
spec 415 17 2568
spec 6578 5 6579
spec 6571 1 6580
mp 377 6581 2568
mp 407 6582 2568
mp 411 5834 6583
mp 553 6569 6584
mp 1143 6585 2568
spec 6568 1 6586
spec 6561 6528 6587
mp 377 6588 2568
spec 2142 1 2568
mp 2142 6589 6590
mp 6500 6559 6591
mp 6481 6495 6592
mp 6475 6476 6593
intro 6594
mp 123 2568 2568
intro 6596
intro 6597
mp 403 2568 6598
intro 6599
dne 6600
mp 123 6595 6601
intro 6602
mp 402 2568 2568
intro 6604
intro 6605
mp 403 2568 6606
intro 6607
dne 6608
mp 402 6603 6609
intro 6610
mp 404 2568 2568
intro 6612
intro 6613
mp 406 2568 6614
intro 6615
dne 6616
mp 404 6611 6617
intro 6618
mp 383 2568 2568
intro 6620
intro 6621
mp 406 2568 6622
intro 6623
dne 6624
mp 383 6619 6625
intro 6626
mp 407 6627 2568
intro 6628
dne 6629
mp 1142 6471 6630
intro 6631
intro 6632
intro 6633
gen 6634
gen 6635
gen 6636
mp 2208 6465 6637
intro 6638
spec 229 1 2568
spec 228 5 6640
imp 377 1691
= 70 17
imp 6643 89
all 6644
imp 6645 89
imp 1104 219
all 6647
imp 307 6648
imp 240 6649
spec 1301 5 2568
spec 6650 5 6651
intro 6241
intro 6653
mp 1071 2568 6654
intro 6655
dne 6656
mp 281 6652 6657
spec 92 5 2568
mp 6646 6658 6659
spec 6642 1 6660
mp 537 6661 2568
mp 219 6641 6662
spec 276 1 2568
spec 275 5 6664
spec 440 1 2568
spec 439 5 6666
imp 377 307
spec 1030 5 2568
spec 6668 1 6669
mp 537 6670 2568
mp 338 6667 6671
mp 534 2568 2568
intro 6673
intro 6674
mp 536 2568 6675
intro 6676
dne 6677
subst 240 5 51 2568 6657
mp 2225 6387 6679
intro 6680
mp 422 6678 6681
mp 528 6682 6371
intro 6683
dne 6684
mp 240 6672 6685
mp 248 6686 2568
mp 1072 6687 2568
intro 6688
mp 482 6665 6689
mp 123 6663 6690
intro 6691
gen 6692
intro 6693
gen 6694
mp 2197 6639 6695
intro 6696
imp 1338 89
all 6698
= 542 698
imp 6700 89
imp 289 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 686 6706
imp 6707 89
imp 682 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
spec 694 17 2568
spec 6713 5 6714
= 25 142
imp 6716 89
all 6717
imp 6718 89
imp 1084 371
imp 1086 6312
imp 6721 89
imp 6720 6722
imp 6723 89
imp 1154 1084
= 607 698
imp 6726 89
all 6727
imp 6728 89
imp 733 1165
imp 240 6730
all 6731
imp 6732 89
imp 6729 6733
imp 6734 89
imp 6735 89
imp 5667 6736
imp 6737 89
imp 1156 6738
imp 6739 89
imp 6725 6740
imp 6741 89
imp 1206 206
imp 738 89
all 6744
imp 6745 89
imp 1212 6746
imp 6747 89
imp 6743 6748
imp 6749 89
imp 6750 6300
imp 6742 6751
= 698 51
imp 6753 421
imp 6753 89
= 70 963
imp 6756 89
all 6757
imp 6758 89
= 59 1531
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 289 6764
imp 240 6765
all 6766
imp 6767 89
imp 6759 6768
imp 6769 89
imp 6770 89
imp 281 6771
imp 6772 89
imp 6755 6773
imp 6774 89
imp 6754 6775
imp 6776 89
= 542 963
imp 6778 89
imp 289 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 686 6784
imp 6785 89
imp 682 6786
imp 6787 89
imp 6788 1087
imp 6777 6789
all 6790
spec 1356 127 2568
spec 6791 17 6792
spec 6752 1 6793
mp 6724 6794 2568
mp 1338 6795 2568
= 8 161
imp 6797 89
all 6798
imp 6799 89
imp 2109 1547
all 6801
all 6802
* 698 698
s 6804
+ 6805 1
= 6806 2117
imp 6807 89
all 6808
imp 6809 89
+ 2122 6804
= 17 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6810 6816
imp 6817 89
imp 6818 89
imp 6803 6819
imp 6820 89
imp 6821 89
imp 1460 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
= 697 2117
imp 6831 89
all 6832
imp 6833 89
+ 2122 142
= 17 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6834 6840
imp 6841 89
imp 6842 89
imp 6803 6843
imp 6844 89
imp 6845 89
imp 1460 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 2109 1599
all 6855
all 6856
= 4471 2117
imp 6858 89
all 6859
imp 6860 89
+ 2122 698
= 17 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6861 6867
imp 6868 89
imp 6869 89
imp 6857 6870
imp 6871 89
imp 6872 89
imp 1460 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6857 2175
imp 6882 89
imp 6883 89
imp 1460 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 740
imp 6881 6893
* 5 1962
s 6895
+ 6896 1
= 6897 1470
imp 6898 89
all 6899
imp 6900 89
+ 1475 6895
= 142 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6901 6907
imp 6908 89
imp 1397 6909
imp 2109 6910
all 6911
all 6912
imp 6913 6843
imp 6914 89
imp 6915 89
imp 1460 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6913 2175
imp 6925 89
imp 6926 89
imp 1460 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 119
imp 6924 6936
all 6937
* 5 3011
s 6939
+ 6940 1
= 6941 1470
imp 6942 89
all 6943
imp 6944 89
+ 1475 6939
= 142 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6945 6951
imp 6952 89
imp 1397 6953
imp 1582 6954
all 6955
all 6956
imp 6957 1654
imp 6958 89
imp 6959 89
imp 1460 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6957 1618
imp 6969 89
imp 6970 89
imp 1460 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 119
imp 6968 6980
all 6981
all 6982
spec 1670 17 2568
spec 6983 235 6984
spec 6938 5 6985
spec 6894 2198 6986
mp 6854 6987 2568
spec 2142 17 2568
mp 6830 6988 6989
refl 5
law 6991
subst 765 5 2198 6990 6992
= 143 142
imp 6994 89
all 6995
imp 6996 89
= 6516 605
imp 6998 89
all 6999
imp 7000 89
imp 1876 7001
imp 6997 7002
= 6538 698
imp 7004 89
all 7005
imp 7006 89
= 6544 797
imp 7008 89
all 7009
imp 7010 89
imp 123 7011
imp 7007 7012
all 7013
+ 963 1
= 7015 127
imp 7016 89
all 7017
imp 7018 89
* 963 17
+ 7020 1
= 7021 163
imp 7022 89
all 7023
imp 7024 89
imp 123 7025
imp 7019 7026
all 7027
all 7028
spec 172 17 2568
spec 7029 17 7030
spec 7014 17 7031
spec 7003 1 7032
mp 5786 7033 5837
imp 6750 1876
imp 6742 7035
imp 6788 123
imp 6777 7037
all 7038
imp 423 1207
imp 1090 7040
all 7041
imp 7042 89
imp 5667 7043
imp 7044 89
imp 7045 89
spec 2158 127 2568
mp 1212 7047 2568
mp 7046 7048 2568
spec 7039 17 7049
spec 7036 1 7050
mp 6724 7051 2568
mp 1338 7052 2568
mp 136 7034 7053
subst 6800 2198 5 6993 7054
subst 136 70 127 6796 7055
mp 6719 2568 7056
intro 7057
gen 7058
mp 6699 6715 7059
intro 7060
dne 7061
intro 7062
intro 7063
gen 7064
gen 7065
intro 7066
intro 7067
gen 7068
mp 2193 6697 7069
intro 7070
imp 6275 219
all 7072
imp 293 7073
imp 240 7074
spec 1301 17 2568
spec 7075 1 7076
= 51 1
imp 7078 89
imp 7079 240
imp 470 7080
spec 225 51 2568
spec 7081 1 7082
= 0 1
imp 7084 89
imp 7085 470
imp 112 7086
spec 225 0 2568
spec 7087 1 7088
spec 112 1 2568
mp 112 7089 7090
= 265 0
imp 7092 89
all 7093
imp 7094 89
spec 196 0 2568
* 5 0
mul0 5
law 7098
= 69 70
refl 59
law 7101
subst 7100 1 0 2568 7102
subst 2278 7097 0 7099 7103
= 1 69
imp 1338 282
imp 6724 7106
imp 6710 290
imp 1178 7108
all 7109
spec 1356 17 2568
spec 7110 5 7111
spec 7107 1 7112
mp 1352 7113 2568
mp 690 7114 2568
subst 7105 59 17 7115 7102
subst 4537 59 0 7104 7116
subst 470 17 0 7117 2568
mp 7095 7096 7118
intro 7119
refl 0
law 7121
subst 206 0 1 2568 7122
mp 206 7120 7123
intro 7124
mp 7085 7091 7125
mp 470 7083 7126
* 5 51
* 17 51
= 7129 1
= 7129 70
subst 424 1 51 2568 6347
refl 7128
law 7133
subst 7131 51 1 7132 7134
subst 7130 59 17 7115 7135
= 1 7129
spec 53 5 2568
subst 7137 7128 5 7138 7134
subst 740 7128 17 7136 7139
imp 1104 663
all 7141
imp 1143 7142
imp 7142 1143
imp 7144 89
imp 7143 7145
spec 2151 17 2568
imp 1109 89
spec 7081 17 7082
mp 553 7149 2568
refl 51
law 7151
subst 232 51 17 2568 7152
mp 371 2568 7153
intro 7154
mp 7148 7150 7155
mp 411 7147 7156
mp 7143 2568 2568
intro 7158
intro 7159
mp 7146 7157 7160
intro 7161
dne 7162
mp 1143 7163 2568
spec 7141 5 7164
mp 1352 7165 2568
subst 663 5 17 7140 7166
mp 6475 6476 7167
intro 7168
subst 232 51 1 2568 7152
mp 232 7169 7170
intro 7171
mp 7079 7127 7172
mp 240 7077 7173
= 64 17
spec 305 5 2568
= 70 6121
spec 66 5 2568
spec 7177 1 7178
subst 7105 59 64 7179 7102
subst 5840 59 17 7115 7180
mp 7175 7176 7181
intro 7182
mp 307 7174 7183
spec 6647 5 7184
mp 1352 7185 2568
mp 123 2568 7186
intro 7187
imp 740 136
spec 125 5 2568
spec 7189 1 7190
subst 740 51 1 7132 2568
mp 119 7191 7192
intro 7193
= 1446 1
subst 2278 17 51 2568 7115
= 1446 64
subst 765 5 51 2568 6992
refl 55
law 7199
subst 7197 51 5 7198 7200
subst 7195 59 51 7196 7201
= 1 1446
spec 56 1 2568
subst 7203 55 1 7204 7200
subst 119 55 51 7202 7205
mp 232 7194 7206
intro 7207
mp 421 7208 6355
mp 123 2568 7209
intro 7210
mp 373 7188 7211
intro 7212
dne 7213
intro 7214
intro 7215
gen 7216
gen 7217
intro 7218
intro 7219
gen 7220
mp 2159 7071 7221
intro 7222
spec 225 1 2568
spec 224 5 7224
mp 281 6652 2568
mp 6646 7226 6659
spec 6642 1 7227
mp 537 7228 2568
mp 219 7225 7229
subst 430 1 5 2568 6393
mp 1072 2568 7231
intro 7232
mp 442 7230 7233
intro 7234
gen 7235
intro 7236
mp 2146 2568 7237
mp 422 6678 6390
mp 528 7239 6371
intro 7240
dne 7241
mp 240 6672 7242
imp 377 289
spec 7244 1 2568
mp 537 7245 2568
mp 248 7243 7246
mp 2256 2568 7247
intro 7248
gen 7249
mp 1260 6382 7250
intro 7251
dne 7252
intro 7253
mp 2147 7238 7254
intro 7255
intro 7256
gen 7257
mp 2152 7223 7258
intro 7259
imp 2074 1484
all 7261
all 7262
imp 7263 2093
imp 7264 89
imp 7265 89
imp 1460 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
s 5755
+ 7275 1
= 7276 2117
imp 7277 89
all 7278
imp 7279 89
+ 2122 5755
= 17 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7280 7286
imp 7287 89
imp 7288 89
imp 2162 7289
imp 7290 89
imp 7291 89
imp 1460 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7274 7300
spec 2037 1 2568
spec 2036 51 7302
spec 7301 1 7303
spec 2104 1 2568
mp 2104 7304 7305
gen 7306
mp 2143 7260 7307
intro 7308
= 7276 2079
imp 7310 89
all 7311
imp 7312 89
+ 2084 5755
= 17 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 7321 89
imp 7263 7322
imp 7323 89
imp 7324 89
imp 1460 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 1511 7333
spec 2036 0 7302
spec 7334 51 7335
spec 2069 1 2568
mp 2069 7336 7337
subst 7274 55 1 7204 7338
gen 7339
mp 2105 7309 7340
intro 7341
= 51 1453
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 1451 7347
imp 7348 89
= 51 1390
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 1388 7354
imp 7355 89
* 5 142
s 7357
+ 7358 1
= 7359 1470
imp 7360 89
all 7361
imp 7362 89
+ 1475 7357
= 51 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 7363 7369
imp 7370 89
imp 7356 7371
imp 1464 7372
all 7373
all 7374
imp 7349 89
imp 7375 7376
imp 7377 89
imp 7378 89
imp 7349 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
spec 2067 51 2568
= 236 5189
imp 7386 89
all 7387
imp 7388 89
+ 5194 51
= 51 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7389 7395
imp 7396 89
* 183 51
s 7398
= 7 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 5
= 51 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
+ 5963 1
* 1468 51
s 7414
= 7413 7415
imp 7416 89
all 7417
imp 7418 89
* 1 7415
+ 7420 5942
= 51 7421
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 7419 7426
imp 7427 89
imp 7412 7428
imp 1464 7429
all 7430
all 7431
imp 7397 89
imp 7432 7433
imp 7434 89
imp 7435 89
imp 7397 7436
imp 7437 89
spec 7382 51 2568
+ 235 0
= 7440 5189
spec 7387 0 2568
= 7440 1
= 7440 5322
refl 7440
law 7445
subst 7444 235 5279 5299 7446
subst 7443 5442 5279 5446 7447
subst 7443 5279 5189 5306 7448
mp 7441 7442 7449
intro 7450
mp 7389 2568 7451
* 0 5189
+ 7453 51
= 51 7454
spec 7392 0 2568
= 1 7454
= 7454 1
+ 0 51
spec 3 51 2568
= 7454 5496
= 7453 1
* 0 5279
spec 49 5279 2568
= 7453 48
refl 7453
law 7466
subst 7465 5189 5279 5305 7467
subst 7462 7463 0 7464 7468
refl 7454
law 7470
subst 7461 7453 0 7469 7471
subst 7458 7459 51 7460 7472
subst 7457 7454 51 7473 7471
mp 7455 7456 7474
intro 7475
mp 7394 7452 7476
intro 7477
mp 7397 2568 7478
= 184 17
imp 7480 89
all 7481
imp 7482 89
spec 196 5 2568
= 2 17
imp 7485 89
all 7486
imp 7487 89
= 719 0
imp 7489 89
all 7490
imp 7491 89
imp 112 5659
imp 7492 7493
= 697 17
imp 7495 89
all 7496
imp 7497 89
imp 123 4468
imp 7498 7499
all 7500
spec 140 6 2568
spec 7501 0 7502
spec 7494 5 7503
mp 1464 7504 2568
spec 112 5 2568
mp 7488 7505 7506
mp 7483 7484 7507
intro 7508
dne 7509
intro 7510
intro 7511
gen 7512
gen 7513
mp 7432 2568 7514
mp 7397 7515 7478
intro 7516
mp 7435 7479 7517
intro 7518
mp 7438 7439 7519
intro 7520
mp 7384 7385 7521
intro 7522
gen 7523
mp 2070 7342 7524
intro 7525
= 184 2392
imp 7527 89
all 7528
imp 7529 89
imp 7530 1599
all 7531
all 7532
* 142 963
s 7534
+ 7535 1
= 7536 2800
imp 7537 89
all 7538
imp 7539 89
+ 2805 7534
= 17 7541
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7540 7546
imp 7547 89
imp 7548 89
imp 7533 7549
imp 7550 89
imp 7551 89
imp 1460 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
= 184 2437
imp 7561 89
all 7562
imp 7563 89
imp 7564 6910
all 7565
all 7566
* 698 1531
s 7568
+ 7569 1
* 2877 5
s 7571
= 7570 7572
imp 7573 89
all 7574
imp 7575 89
* 1 7572
+ 7577 7568
= 17 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7576 7583
imp 7584 89
imp 7585 89
imp 7567 7586
imp 7587 89
imp 7588 89
imp 1460 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
= 7 1733
imp 7598 89
all 7599
imp 7600 89
* 1 1733
+ 7602 5
= 963 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7601 7608
imp 7609 89
imp 7610 1397
imp 7564 7611
all 7612
all 7613
imp 7614 89
imp 7585 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
* 2694 5
s 7623
= 719 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 127
= 17 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
= 184 2867
imp 7638 89
all 7639
imp 7640 89
imp 7641 3605
all 7642
all 7643
imp 7644 89
imp 7637 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
= 1962 1931
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 1929 7658
imp 7659 89
imp 7660 1397
imp 1923 7661
all 7662
all 7663
imp 7664 89
imp 1919 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
all 7673
all 7674
spec 1954 5 2568
spec 7675 1 7676
spec 1952 631 7677
spec 7653 5947 7678
imp 7641 6954
all 7680
all 7681
* 963 1583
s 7683
+ 7684 1
= 7685 7624
imp 7686 89
all 7687
imp 7688 89
+ 7629 7683
= 17 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7689 7695
imp 7696 89
imp 7697 89
imp 7682 7698
imp 7699 89
imp 7700 89
imp 1460 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
= 184 3050
imp 7710 89
all 7711
imp 7712 89
* 5 3131
s 7714
+ 7715 1
= 7716 1470
imp 7717 89
all 7718
imp 7719 89
+ 1475 7714
= 142 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
imp 1397 7728
imp 7713 7729
all 7730
all 7731
* 1531 1962
s 7733
+ 7734 1
* 2438 5
s 7736
= 7735 7737
imp 7738 89
all 7739
imp 7740 89
* 1 7737
+ 7742 7733
= 17 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7741 7748
imp 7749 89
imp 7750 89
imp 7732 7751
imp 7752 89
imp 7753 89
imp 1460 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
= 127 1453
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 1451 7767
imp 7768 89
= 698 6946
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 6945 7774
imp 7775 89
imp 3123 7776
imp 7641 7777
all 7778
all 7779
= 127 7690
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 7689 7785
imp 7786 89
imp 7787 89
imp 7780 7788
imp 7789 89
imp 7790 89
imp 7769 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
spec 7760 5 2568
spec 7794 1 2568
= 236 5679
imp 7799 89
all 7800
imp 7801 89
* 1 5679
+ 7803 51
= 142 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7802 7809
imp 7810 89
= 265 1526
imp 7812 89
all 7813
imp 7814 89
= 7 3824
imp 7816 89
all 7817
imp 7818 89
+ 3829 5
= 698 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7819 7825
imp 7826 89
imp 7827 3872
imp 3938 7828
spec 7613 0 2568
spec 7829 51 7830
spec 269 698 2568
mp 7815 7831 7832
mp 7811 7833 2568
mp 1460 2568 7834
= 5 1531
imp 7836 89
= 184 1583
imp 7838 89
all 7839
imp 7840 89
* 1468 698
s 7842
= 6897 7843
imp 7844 89
all 7845
imp 7846 89
* 1 7843
+ 7848 6895
= 963 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
+ 1468 1
= 7857 2437
imp 7858 89
all 7859
imp 7860 89
= 2310 2867
imp 7862 89
all 7863
imp 7864 89
* 2309 963
s 7866
= 7 7867
imp 7868 89
all 7869
imp 7870 89
* 1 7867
+ 7872 5
= 1531 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7871 7878
imp 7879 89
imp 7880 2329
imp 7865 7881
* 1 1583
imp 1938 7610
imp 7713 7884
all 7885
spec 7886 6 2568
spec 7882 7883 7887
= 2310 6
imp 7889 89
all 7890
imp 7891 89
imp 5659 7892
spec 190 6 2568
spec 7893 1531 7894
mp 7841 7895 2568
mp 7861 7888 7896
= 719 1962
imp 7898 89
all 7899
imp 7900 89
* 631 963
s 7902
= 7 7903
imp 7904 89
all 7905
imp 7906 89
* 1 7903
+ 7908 5
= 1531 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7907 7914
imp 7915 89
= 6941 7867
imp 7917 89
all 7918
imp 7919 89
+ 7872 6939
= 1531 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7920 7926
imp 7927 89
imp 7916 7928
imp 7901 7929
= 184 3011
imp 7931 89
all 7932
imp 7933 89
* 1468 1531
s 7935
= 7716 7936
imp 7937 89
all 7938
imp 7939 89
* 1 7936
+ 7941 7714
= 1583 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7940 7947
imp 7948 89
imp 1938 7949
imp 7934 7950
all 7951
spec 7952 5 2568
spec 7930 1 7953
mp 7841 7954 2568
all 7886
= 184 3170
imp 7957 89
all 7958
imp 7959 89
imp 7960 1972
all 7961
all 7962
= 719 2867
imp 7964 89
all 7965
imp 7966 89
imp 1438 7916
imp 7967 7968
imp 7963 7969
= 184 3717
imp 7971 89
all 7972
imp 7973 89
imp 4032 1938
imp 7974 7975
all 7976
all 7977
imp 7610 1938
imp 7713 7979
imp 7978 7980
all 7981
imp 4263 1971
imp 937 7983
all 7984
all 7985
imp 1843 1971
imp 871 7987
imp 7986 7988
all 7989
all 7990
= 3011 1836
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 1834 7996
imp 7997 89
imp 4323 7998
imp 937 7999
all 8000
all 8001
= 1583 1884
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 1882 8007
imp 8008 89
imp 8009 4032
imp 871 8010
imp 8002 8011
all 8012
all 8013
all 8014
imp 4346 1843
imp 937 8016
all 8017
all 8018
imp 1982 4263
imp 871 8020
imp 8019 8021
all 8022
all 8023
all 8024
all 8025
= 4302 1964
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 1961 8031
imp 8032 89
imp 8033 1843
imp 937 8034
all 8035
all 8036
= 3716 1836
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 1834 8042
imp 8043 89
imp 1982 8044
imp 871 8045
imp 8037 8046
all 8047
all 8048
all 8049
all 8050
all 8051
spec 1991 698 2568
spec 8052 142 8053
spec 8026 127 8054
spec 8015 17 8055
spec 7991 2392 8056
spec 7982 5 8057
spec 7970 1 8058
mp 7956 8059 2568
mp 7564 8060 2568
mp 1397 8061 2568
mp 7610 7955 8062
mp 7856 7897 8063
intro 8064
= 25 1583
imp 8066 89
all 8067
imp 8068 89
imp 741 5659
imp 136 8070
spec 225 5 2568
spec 8071 1531 8072
= 719 6
imp 8074 89
all 8075
imp 8076 89
imp 8077 136
spec 1065 5 2568
spec 8078 1531 8079
mp 7564 8080 2568
mp 8069 8073 8081
mp 7837 8082 2568
mp 7841 8065 8083
mp 6909 2568 8084
intro 8085
* 17 3011
s 8087
+ 8088 1
* 4567 142
s 8090
= 8089 8091
imp 8092 89
all 8093
imp 8094 89
* 1 8091
+ 8096 8087
= 698 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8095 8102
imp 8103 89
subst 765 5 1531 2568 6992
* 2868 142
s 8106
= 6941 8107
imp 8108 89
all 8109
imp 8110 89
* 1 8107
+ 8112 6939
= 698 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8111 8118
imp 8119 89
* 2437 127
s 8121
= 7 8122
imp 8123 89
all 8124
imp 8125 89
* 1 8122
+ 8127 5
= 142 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8126 8133
imp 8134 89
= 4632 8122
imp 8136 89
all 8137
imp 8138 89
+ 8127 1531
= 142 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8139 8145
imp 8146 89
+ 2437 1
* 2867 142
s 8149
= 8148 8150
imp 8151 89
all 8152
imp 8153 89
* 1 8150
+ 8155 1583
= 698 8156
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8154 8161
imp 8162 89
= 7 8150
imp 8164 89
all 8165
imp 8166 89
+ 8155 5
= 698 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
= 1531 1
imp 8175 8176
imp 8163 8177
* 3050 698
s 8179
= 184 8180
imp 8181 89
all 8182
imp 8183 89
* 1 8180
+ 8185 17
= 963 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8184 8191
imp 8192 89
= 7 8180
imp 8194 89
all 8195
imp 8196 89
+ 8185 5
= 963 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8197 8203
imp 8204 89
imp 8205 119
imp 8193 8206
all 8207
= 184 7903
imp 8209 89
all 8210
imp 8211 89
+ 7908 17
= 1531 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8212 8218
imp 8219 89
imp 7916 119
imp 8220 8221
all 8222
all 8223
= 1583 1419
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 1417 8229
imp 8230 89
= 1583 1431
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 1430 8236
imp 8237 89
imp 8238 119
imp 8231 8239
all 8240
all 8241
all 8242
spec 1444 127 2568
spec 8243 17 8244
spec 8224 1531 8245
spec 8208 963 8246
spec 8178 1 8247
* 2437 698
s 8249
= 4632 8250
imp 8251 89
all 8252
imp 8253 89
* 1 8250
+ 8255 1531
= 963 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8254 8261
imp 8262 89
= 8148 2437
imp 8264 89
all 8265
imp 8266 89
= 4860 2867
imp 8268 89
all 8269
imp 8270 89
* 2867 963
s 8272
= 7 8273
imp 8274 89
all 8275
imp 8276 89
* 1 8273
+ 8278 5
= 1531 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 8277 8284
imp 8285 89
imp 8286 8175
imp 8271 8287
spec 7886 1531 2568
spec 8288 963 8289
spec 107 2392 2568
mp 8267 8290 8291
mp 8263 8292 2568
mp 8147 8248 8293
= 184 1769
imp 8295 89
all 8296
imp 8297 89
* 1 1769
+ 8299 17
= 698 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 8298 8305
imp 8306 89
subst 8307 5 1531 2568 2568
mp 8135 8294 8308
subst 8120 963 1 8309 2568
subst 8104 1531 5 8105 8310
mp 6909 2568 8311
intro 8312
mp 7837 8086 8313
intro 8314
dne 8315
intro 8316
intro 8317
gen 8318
gen 8319
mp 7567 2568 8320
mp 7585 8321 2568
intro 8322
mp 7588 7835 8323
intro 8324
mp 7591 7798 8325
intro 8326
mp 7796 7797 8327
intro 8328
intro 8329
mp 7614 2568 2568
intro 8331
intro 8332
mp 7616 2568 8333
intro 8334
dne 8335
mp 7614 8330 8336
intro 8337
mp 7585 2568 2568
intro 8339
intro 8340
mp 7616 2568 8341
intro 8342
dne 8343
mp 7585 8338 8344
intro 8345
mp 7617 8346 2568
mp 7762 2568 8347
intro 8348
gen 8349
mp 7619 2568 8350
intro 8351
dne 8352
mp 7709 2568 8353
intro 8354
gen 8355
mp 7622 7679 8356
intro 8357
dne 8358
intro 8359
mp 1919 2568 2568
intro 8361
intro 8362
mp 1997 2568 8363
intro 8364
dne 8365
mp 1919 8360 8366
intro 8367
mp 1995 2568 2568
intro 8369
intro 8370
mp 1997 2568 8371
intro 8372
dne 8373
mp 1995 8368 8374
intro 8375
mp 1998 2568 2568
intro 8377
intro 8378
mp 2000 2568 8379
intro 8380
dne 8381
mp 1998 8376 8382
intro 8383
mp 1460 2568 2568
intro 8385
intro 8386
mp 2000 2568 8387
intro 8388
dne 8389
mp 1460 8384 8390
intro 8391
mp 2001 8392 2568
mp 7597 2568 8393
intro 8394
gen 8395
mp 2003 2568 8396
intro 8397
dne 8398
mp 7560 2568 8399
intro 8400
gen 8401
mp 2006 2568 8402
intro 8403
dne 8404
intro 8405
gen 8406
gen 8407
gen 8408
mp 2038 7526 8409
intro 8410
imp 4704 89
all 8412
imp 1971 89
all 8414
imp 8415 89
= 3011 1390
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 1388 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
all 8426
spec 1524 963 2568
spec 8427 698 8428
spec 8416 5 8429
= 7 1736
imp 8431 89
all 8432
imp 8433 89
+ 3321 5
= 963 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8434 8440
imp 8441 89
= 184 3383
imp 8443 89
all 8444
imp 8445 89
+ 3388 17
= 1531 8447
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 8446 8452
imp 8453 89
= 7 3383
imp 8455 89
all 8456
imp 8457 89
+ 3388 5
= 1531 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8458 8464
imp 8465 89
imp 8466 119
imp 8454 8467
= 7 3438
imp 8469 89
all 8470
imp 8471 89
+ 3443 5
= 1583 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8472 8478
imp 8479 89
imp 8480 119
imp 3451 8481
all 8482
= 7 3491
imp 8484 89
all 8485
imp 8486 89
+ 3496 5
= 1962 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8495 119
imp 3504 8496
all 8497
all 8498
= 3011 1419
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 1417 8504
imp 8505 89
= 3011 1431
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 1430 8511
imp 8512 89
imp 8513 119
imp 8506 8514
all 8515
all 8516
all 8517
spec 1444 698 2568
spec 8518 142 8519
spec 8499 17 8520
spec 8483 1 8521
spec 8468 5 8522
= 719 142
imp 8524 89
all 8525
imp 8526 89
= 697 698
imp 8528 89
all 8529
imp 8530 89
imp 4298 8466
imp 8531 8532
imp 1923 7975
all 8534
spec 8535 17 2568
spec 8533 1 8536
mp 8527 8537 2568
mp 4704 8538 2568
mp 8442 8523 8539
mp 3329 8540 2568
subst 4298 1 5 8541 2568
mp 4076 2568 8542
intro 8543
gen 8544
mp 8413 8430 8545
intro 8546
dne 8547
intro 8548
intro 8549
intro 8550
gen 8551
gen 8552
gen 8553
gen 8554
gen 8555
gen 8556
gen 8557
mp 1992 8411 8558
intro 8559
imp 1724 338
imp 470 8561
all 8562
+ 698 17
+ 8564 1
= 8565 5
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8563 8570
imp 8571 89
imp 8572 89
imp 470 8573
imp 8574 89
imp 8575 89
all 8576
+ 963 127
+ 8578 1
= 8579 5
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 1694 8584
imp 8585 89
imp 8586 89
imp 470 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
spec 1703 128 2568
spec 8592 5 8593
imp 1582 3646
all 8595
all 8596
imp 8597 89
imp 1653 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 1938 1891
imp 1923 8607
all 8608
all 8609
imp 8610 89
all 8611
= 6538 5
imp 8613 89
all 8614
imp 8615 89
imp 6565 338
imp 470 8617
all 8618
= 7015 5
imp 8620 89
all 8621
imp 8622 89
imp 1971 1891
imp 1582 8624
all 8625
all 8626
imp 8627 89
all 8628
imp 8629 89
imp 8623 8630
imp 8619 8631
imp 470 8632
+ 1531 1
= 8634 5
imp 8635 89
all 8636
imp 8637 89
imp 4032 1891
imp 937 8639
all 8640
all 8641
imp 8642 89
all 8643
imp 8644 89
imp 8638 8645
imp 1694 8646
imp 470 8647
all 8648
= 3543 5
imp 8650 89
all 8651
imp 8652 89
imp 4377 1891
imp 937 8654
all 8655
all 8656
imp 8657 89
all 8658
imp 8659 89
imp 8653 8660
imp 1694 8661
imp 470 8662
all 8663
all 8664
spec 1904 142 2568
spec 8665 127 8666
spec 8649 17 8667
spec 8633 1 8668
mp 470 8669 2568
mp 8563 8670 2568
= 6538 8564
imp 8672 89
all 8673
imp 8674 89
= 7015 8578
imp 8676 89
all 8677
imp 8678 89
imp 8583 8623
imp 8679 8680
= 8634 17
imp 8682 89
all 8683
imp 8684 89
imp 123 8638
imp 8685 8686
all 8687
+ 142 5
spec 140 142 2568
spec 8688 8689 8690
spec 8681 1 8691
= 8689 8689
spec 8673 5 2568
refl 8689
law 8695
mp 8693 8694 8696
intro 8697
mp 8675 8692 8698
mp 8569 8699 2568
mp 8616 8671 8700
= 4471 2838
imp 8702 89
all 8703
imp 8704 89
+ 2843 698
= 17 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8705 8711
imp 8712 89
imp 4032 1397
imp 7841 8714
all 8715
all 8716
imp 8717 89
imp 8713 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
s 5878
= 697 8727
imp 8728 89
all 8729
imp 8730 89
* 1 8727
+ 8732 142
= 5 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 8731 8738
imp 8739 89
= 142 7603
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 7601 8745
imp 8746 89
= 127 7603
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 7601 8752
imp 8753 89
imp 8747 8754
imp 1582 8755
all 8756
all 8757
imp 8758 89
imp 8740 8759
imp 8760 89
imp 8761 89
all 8762
imp 6565 307
imp 470 8764
all 8765
= 8 963
imp 8767 89
all 8768
imp 8769 89
imp 8770 293
imp 470 8771
all 8772
* 1526 142
s 8774
= 184 8775
imp 8776 89
all 8777
imp 8778 89
* 1 8775
+ 8780 17
= 5 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8779 8786
imp 8787 89
= 698 1836
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 1834 8793
imp 8794 89
imp 8795 1850
imp 7841 8796
all 8797
all 8798
imp 8799 89
imp 8788 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 1691 8805
imp 8773 8806
imp 553 8807
imp 1691 1090
imp 470 8809
all 8810
= 5 3322
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 3320 8816
imp 8817 89
= 963 1931
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
imp 1929 8823
imp 8824 89
= 127 1931
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 1929 8830
imp 8831 89
imp 8825 8832
imp 937 8833
all 8834
all 8835
imp 8836 89
imp 8818 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 1724 8842
imp 8811 8843
imp 1212 8844
all 8845
spec 1866 1 2568
spec 1865 5 8847
spec 8846 127 8848
spec 8808 17 8849
mp 686 8850 2568
mp 8766 8851 2568
= 8579 17
imp 8853 89
all 8854
imp 8855 89
= 128 8578
imp 8857 89
all 8858
imp 8859 89
+ 1531 142
= 143 8861
imp 8862 89
all 8863
imp 8864 89
+ 8861 1
= 8866 5
imp 8867 89
all 8868
imp 8869 89
imp 8870 1876
imp 8865 8871
= 6538 17
imp 8873 89
all 8874
imp 8875 89
imp 123 8616
imp 8876 8877
all 8878
spec 140 17 2568
spec 8879 8564 8880
spec 8872 5 8881
+ 17 698
= 8883 8564
spec 8858 698 2568
spec 5711 698 5712
mp 8884 8885 8886
intro 8887
mp 8860 8882 8888
mp 8856 8889 2568
mp 132 8852 8890
= 4619 3021
imp 8892 89
all 8893
imp 8894 89
+ 3026 963
= 17 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8895 8901
imp 8902 89
= 184 1962
imp 8904 89
all 8905
imp 8906 89
imp 4263 1397
imp 8907 8908
all 8909
all 8910
imp 8911 89
imp 8903 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
spec 8918 1 2568
imp 1971 8754
imp 1582 8922
all 8923
all 8924
imp 8925 89
imp 8740 8926
imp 8927 89
spec 8721 17 2568
mp 8740 2568 2568
= 719 1583
imp 8931 89
all 8932
imp 8933 89
= 698 7909
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 7907 8939
imp 8940 89
= 142 7909
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 7907 8946
imp 8947 89
imp 8941 8948
imp 8934 8949
= 698 1931
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 1929 8955
imp 8956 89
imp 8825 8957
imp 8907 8958
all 8959
spec 8960 5 2568
spec 8950 1 8961
mp 1582 8962 2568
* 631 1962
s 8964
= 7 8965
imp 8966 89
all 8967
imp 8968 89
* 1 8965
+ 8970 5
= 3011 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8969 8976
imp 8977 89
imp 8978 8941
imp 8934 8979
imp 4263 8825
imp 8907 8981
all 8982
spec 8983 5 2568
spec 8980 1 8984
mp 1582 8985 2568
mp 1971 8986 2568
mp 8747 8963 8987
intro 8988
intro 8989
gen 8990
gen 8991
mp 8925 8930 8992
intro 8993
mp 8928 8929 8994
intro 8995
mp 8723 8921 8996
intro 8997
intro 8998
mp 8758 2568 2568
intro 9000
intro 9001
mp 8760 2568 9002
intro 9003
dne 9004
mp 8758 8999 9005
intro 9006
intro 8930
intro 9008
mp 8760 2568 9009
intro 9010
dne 9011
mp 8740 9007 9012
intro 9013
mp 8761 9014 2568
mp 8920 2568 9015
intro 9016
gen 9017
mp 8763 8891 9018
intro 9019
dne 9020
mp 8726 2568 9021
intro 9022
gen 9023
mp 8612 8701 9024
intro 9025
dne 9026
intro 9027
mp 8569 2568 2568
intro 9029
intro 9030
mp 8571 2568 9031
intro 9032
dne 9033
mp 8569 9028 9034
intro 9035
mp 8563 2568 2568
intro 9037
intro 9038
mp 8571 2568 9039
intro 9040
dne 9041
mp 8563 9036 9042
intro 9043
mp 8572 2568 2568
intro 9045
intro 9046
mp 8574 2568 9047
intro 9048
dne 9049
mp 8572 9044 9050
intro 9051
mp 470 2568 2568
intro 9053
intro 9054
mp 8574 2568 9055
intro 9056
dne 9057
mp 470 9052 9058
intro 9059
mp 8575 9060 2568
mp 8606 2568 9061
intro 9062
gen 9063
mp 8577 8594 9064
intro 9065
dne 9066
gen 9067
gen 9068
gen 9069
gen 9070
mp 1955 8560 9071
intro 9072
= 184 142
imp 9074 89
all 9075
imp 9076 89
imp 1938 8754
imp 9077 9078
all 9079
all 9080
imp 9081 89
all 9082
imp 9083 89
imp 1691 9084
all 9085
= 25 17
imp 9087 89
all 9088
imp 9089 89
spec 9085 5 2568
spec 107 5 2568
mp 9090 9091 9092
intro 9093
= 184 696
imp 9095 89
all 9096
imp 9097 89
imp 9098 9078
all 9099
all 9100
imp 9101 89
all 9102
imp 9103 89
imp 289 9104
imp 9085 9105
all 9106
imp 1464 1892
all 9108
all 9109
imp 9110 89
all 9111
imp 9112 89
imp 7488 9113
ind 9085
= 0 1390
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 1388 9120
imp 9121 89
imp 7610 9122
imp 1464 9123
all 9124
all 9125
spec 9111 0 2568
mp 9126 9127 7514
intro 9128
intro 9129
mp 9114 9115 9130
mp 1691 2568 2568
= 184 699
imp 9133 89
all 9134
imp 9135 89
imp 1971 1850
imp 9136 9137
all 9138
all 9139
imp 9140 89
all 9141
imp 9142 89
imp 7916 89
all 9144
imp 1938 89
all 9146
imp 9147 89
= 1962 1390
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 1388 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
all 9158
spec 1524 698 2568
spec 9159 142 9160
spec 9148 5 9161
imp 4032 8832
imp 1530 9163
all 9164
all 9165
imp 9166 89
all 9167
imp 9168 89
= 184 4273
imp 9170 89
all 9171
imp 9172 89
+ 4278 17
= 5 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9173 9179
imp 9180 89
imp 8957 8832
imp 1923 9182
all 9183
all 9184
imp 9185 89
imp 9181 9186
imp 9187 89
imp 9188 89
all 9189
imp 6565 1164
imp 470 9191
all 9192
* 699 963
s 9194
= 184 9195
imp 9196 89
all 9197
imp 9198 89
* 1 9195
+ 9200 17
= 5 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9199 9206
imp 9207 89
= 963 1964
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 1961 9213
imp 9214 89
= 127 1964
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 1961 9220
imp 9221 89
imp 9215 9222
imp 1582 9223
all 9224
all 9225
imp 9226 89
imp 9208 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 6565 9232
imp 9193 9233
imp 933 9234
= 265 963
imp 9236 89
all 9237
imp 9238 89
imp 1691 6763
imp 470 9240
all 9241
= 5 4069
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 4067 9247
imp 9248 89
= 1531 4025
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 4023 9254
imp 9255 89
= 127 4025
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 4023 9261
imp 9262 89
imp 9256 9263
imp 937 9264
all 9265
all 9266
imp 9267 89
imp 9249 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 8770 9273
imp 9242 9274
imp 9239 9275
all 9276
= 1583 1836
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 1834 9282
imp 9283 89
imp 9284 1850
imp 937 9285
all 9286
all 9287
imp 9288 89
imp 1828 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 1691 9294
imp 1821 9295
imp 553 9296
all 9297
all 9298
spec 1866 5 2568
spec 9299 127 9300
spec 9277 17 9301
spec 9235 1 9302
mp 1212 9303 2568
= 8 1531
imp 9305 89
all 9306
imp 9307 89
imp 9308 1164
imp 470 9309
spec 9310 1 2568
mp 470 9311 2568
= 143 963
imp 9313 89
all 9314
imp 9315 89
= 25 698
imp 9317 89
all 9318
imp 9319 89
imp 8616 123
imp 9320 9321
spec 140 1 2568
spec 139 127 9323
spec 9322 698 9324
mp 1724 9325 2568
mp 9316 9326 2568
mp 8770 9312 9327
intro 9328
intro 9329
gen 9330
mp 1727 9304 9331
= 8634 142
imp 9333 89
all 9334
imp 9335 89
imp 8653 123
imp 8069 9337
spec 139 963 9323
spec 9338 127 9339
* 696 1531
s 9341
= 7 9342
imp 9343 89
all 9344
imp 9345 89
* 1 9342
+ 9347 5
= 1583 9348
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 9346 9353
imp 9354 89
= 8 1583
imp 9356 89
all 9357
imp 9358 89
imp 9355 9359
= 8 1962
imp 9361 89
all 9362
imp 9363 89
imp 1971 9364
all 9365
= 8 3011
imp 9367 89
all 9368
imp 9369 89
imp 8423 9370
all 9371
all 9372
spec 1871 963 2568
spec 9373 698 9374
spec 9366 17 9375
spec 9360 1 9376
mp 7916 9377 2568
mp 9308 9340 9378
mp 9336 9379 2568
mp 1724 9332 9380
imp 4263 9222
imp 7530 9382
all 9383
all 9384
imp 9385 89
all 9386
imp 9387 89
spec 9386 1 2568
= 5 698
imp 9390 89
= 719 1531
imp 9392 89
all 9393
imp 9394 89
= 963 8488
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 8487 9400
imp 9401 89
= 142 8488
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 8487 9407
imp 9408 89
imp 9402 9409
imp 9395 9410
= 698 4025
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 4023 9416
imp 9417 89
imp 9256 9418
imp 7841 9419
all 9420
spec 9421 5 2568
spec 9411 1 9422
mp 1923 9423 2568
= 7 4186
imp 9425 89
all 9426
imp 9427 89
+ 4191 5
= 3131 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9428 9434
imp 9435 89
imp 9436 9402
imp 9395 9437
imp 4323 9256
imp 7841 9439
all 9440
spec 9441 5 2568
spec 9438 1 9442
mp 1923 9443 2568
mp 4032 9444 2568
mp 8957 9424 9445
intro 9446
= 25 963
imp 9448 89
all 9449
imp 9450 89
spec 8071 698 8072
spec 8078 698 8079
mp 1530 9453 2568
mp 9451 9452 9454
mp 9391 9455 2568
mp 1923 9447 9456
mp 8832 2568 9457
intro 9458
* 6 1583
s 9460
= 184 9461
imp 9462 89
all 9463
imp 9464 89
* 1 9461
+ 9466 17
= 142 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9465 9472
imp 9473 89
subst 765 5 698 2568 6992
* 1526 1962
s 9476
= 7 9477
imp 9478 89
all 9479
imp 9480 89
* 1 9477
+ 9482 5
= 3011 9483
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9481 9488
imp 9489 89
* 2392 1583
s 9491
= 7 9492
imp 9493 89
all 9494
imp 9495 89
* 1 9492
+ 9497 5
= 142 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9496 9503
imp 9504 89
= 697 9477
imp 9506 89
all 9507
imp 9508 89
+ 9482 142
= 3011 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9509 9515
imp 9516 89
* 2392 3011
s 9518
= 4471 9519
imp 9520 89
all 9521
imp 9522 89
* 1 9519
+ 9524 698
= 3131 9525
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9523 9530
imp 9531 89
= 7 9519
imp 9533 89
all 9534
imp 9535 89
+ 9524 5
= 3131 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9536 9542
imp 9543 89
= 142 1
imp 9544 9545
imp 9532 9546
* 2437 3131
s 9548
= 184 9549
imp 9550 89
all 9551
imp 9552 89
* 1 9549
+ 9554 17
= 3716 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9553 9560
imp 9561 89
= 7 9549
imp 9563 89
all 9564
imp 9565 89
+ 9554 5
= 3716 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9566 9572
imp 9573 89
imp 9574 119
imp 9562 9575
all 9576
* 631 3716
s 9578
= 184 9579
imp 9580 89
all 9581
imp 9582 89
* 1 9579
+ 9584 17
= 4179 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9583 9590
imp 9591 89
= 7 9579
imp 9593 89
all 9594
imp 9595 89
+ 9584 5
= 4179 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9596 9602
imp 9603 89
imp 9604 119
imp 9592 9605
all 9606
all 9607
= 4302 1419
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 1417 9613
imp 9614 89
= 4302 1431
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
imp 1430 9620
imp 9621 89
imp 9622 119
imp 9615 9623
all 9624
all 9625
all 9626
spec 1444 1962 2568
spec 9627 1583 9628
spec 9608 698 9629
spec 9577 127 9630
spec 9547 1 9631
mp 9517 9632 2568
mp 9490 9633 2568
subst 9505 127 1 9634 2568
intro 9635
* 6 3011
s 9637
= 184 9638
imp 9639 89
all 9640
imp 9641 89
* 1 9638
+ 9643 17
= 3131 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9642 9649
imp 9650 89
= 1 963
refl 698
law 9653
subst 9652 698 5 9475 9654
subst 9651 5 698 9655 2568
mp 9490 9636 9656
subst 9474 698 5 9475 9657
mp 8832 2568 9658
intro 9659
mp 9391 9459 9660
intro 9661
dne 9662
intro 9663
intro 9664
gen 9665
gen 9666
mp 9166 9389 9667
intro 9668
intro 9669
mp 9185 2568 2568
intro 9671
intro 9672
mp 9187 2568 9673
intro 9674
dne 9675
mp 9185 9670 9676
intro 9677
mp 9181 2568 2568
intro 9679
intro 9680
mp 9187 2568 9681
intro 9682
dne 9683
mp 9181 9678 9684
intro 9685
mp 9188 9686 2568
mp 9388 2568 9687
intro 9688
gen 9689
mp 9190 9381 9690
intro 9691
dne 9692
mp 9169 2568 9693
intro 9694
gen 9695
mp 9145 9162 9696
intro 9697
dne 9698
mp 9143 2568 9699
intro 9700
gen 9701
mp 9083 9132 9702
intro 9703
dne 9704
intro 9705
= 25 183
imp 9707 89
all 9708
imp 9709 89
imp 201 123
imp 9710 9711
spec 139 208 9323
spec 9712 17 9713
spec 117 1 2568
mp 117 9714 9715
mp 289 9716 2568
mp 1691 9706 9717
intro 9718
intro 9719
gen 9720
mp 9107 9131 9721
mp 9086 9094 9722
intro 9723
intro 9724
intro 9725
gen 9726
gen 9727
gen 9728
gen 9729
mp 1905 9073 9730
intro 9731
mp 1394 2568 2568
intro 9733
intro 9734
mp 1396 2568 9735
intro 9736
dne 9737
+ 5 1389
= 9739 142
spec 9318 1389 2568
* 5 1413
+ 17 9742
= 9743 1
= 1 698
refl 142
law 9746
subst 9745 142 1390 2568 9747
= 25 42
spec 15 5 2568
spec 9749 1389 9750
subst 9744 1390 142 9748 9751
mp 9740 9741 9752
intro 9753
mp 9320 2568 9754
intro 9755
gen 9756
mp 1393 9738 9757
intro 9758
dne 9759
intro 9760
gen 9761
gen 9762
gen 9763
gen 9764
mp 1872 9732 9765
intro 9766
* 4814 1
* 4273 17
s 9769
= 9768 9770
imp 9771 89
all 9772
imp 9773 89
imp 663 9774
all 9775
imp 9776 89
all 9777
imp 219 1090
imp 470 9779
all 9780
* 6 963
s 9782
* 9783 1
* 7903 17
s 9785
= 9784 9786
imp 9787 89
all 9788
imp 9789 89
imp 289 9790
all 9791
imp 9792 89
all 9793
imp 9794 89
imp 9781 9795
imp 1212 9796
spec 1784 17 2568
spec 9797 5 9798
mp 553 9799 2568
mp 1821 9800 2568
= 719 4273
imp 9802 89
all 9803
imp 9804 89
+ 4278 127
= 5 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 9805 9811
imp 9812 89
imp 1938 8832
imp 1923 9814
all 9815
all 9816
imp 9817 89
imp 9813 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
* 1413 5
s 9824
* 1412 698
+ 9826 17
* 9825 9827
+ 698 9828
= 9829 1419
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 1417 9834
imp 9835 89
* 9195 127
s 9837
* 9194 1531
+ 9839 142
* 9838 9840
+ 1531 9841
= 9842 1836
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 1834 9847
imp 9848 89
imp 1843 9849
imp 937 9850
all 9851
all 9852
imp 9853 89
imp 9836 9854
imp 9855 89
s 1398
* 1383 142
+ 9858 5
* 9857 9859
+ 142 9860
spec 9821 9861 2568
= 25 1412
imp 9863 89
all 9864
imp 9865 89
imp 136 8077
spec 190 5 2568
spec 9867 1383 9868
= 143 1412
imp 9870 89
all 9871
imp 9872 89
= 128 698
imp 9874 89
all 9875
imp 9876 89
imp 8616 136
imp 9877 9878
imp 123 1876
imp 1199 9880
all 9881
spec 140 5 2568
spec 9882 127 9883
spec 9879 1383 9884
mp 6719 9885 2568
+ 3823 1
= 9887 1412
imp 9888 89
all 9889
imp 9890 89
= 143 3823
imp 9892 89
all 9893
imp 9894 89
= 6538 3846
imp 9896 89
all 9897
imp 9898 89
+ 3846 1
= 9900 5
imp 9901 89
all 9902
imp 9903 89
imp 9904 8616
imp 9899 9905
= 7015 17
imp 9907 89
all 9908
imp 9909 89
imp 123 8623
imp 9910 9911
all 9912
spec 140 127 2568
spec 9913 5678 9914
spec 9906 1383 9915
= 127 5678
imp 9545 8616
spec 125 127 2568
spec 9918 5678 9919
= 1 3823
spec 56 127 2568
refl 5678
law 9923
subst 9921 5678 127 9922 9924
mp 9917 9920 9925
mp 9895 9916 9926
= 265 696
imp 9928 89
all 9929
imp 9930 89
= 9900 704
imp 9932 89
all 9933
imp 9934 89
imp 8616 9935
imp 9931 9936
= 265 699
imp 9938 89
all 9939
imp 9940 89
+ 3287 1
= 9942 1603
imp 9943 89
all 9944
imp 9945 89
imp 123 9946
imp 9941 9947
all 9948
= 9942 163
imp 9950 89
all 9951
imp 9952 89
imp 123 9953
imp 553 9954
all 9955
all 9956
spec 172 51 2568
spec 9957 183 9958
spec 9949 127 9959
spec 9937 127 9960
mp 5554 9961 5564
spec 107 127 2568
mp 6997 9962 9963
mp 9891 9927 9964
mp 9873 9886 9965
mp 9866 9869 9966
mp 1417 2568 9967
* 1 9859
+ 9969 142
* 9970 1384
+ 9971 5
= 9861 9972
spec 9831 9970 2568
s 1799
* 9975 9827
+ 698 9976
* 1 9827
+ 9978 698
* 9979 1413
+ 9980 17
= 9977 9981
* 4273 1
s 9983
* 4272 963
+ 9985 5
* 9984 9986
+ 963 9987
* 1 9986
+ 9989 963
* 9990 4273
+ 9991 5
= 9988 9992
all 9993
* 9195 1
s 9995
* 9194 17
+ 9997 5
* 9996 9998
+ 17 9999
* 1 9998
+ 10001 17
* 10002 9195
+ 10003 5
= 10000 10004
all 10005
all 10006
spec 1797 1383 2568
spec 10007 142 10008
spec 9994 5 10009
spec 9982 1 10010
mp 9973 9974 10011
intro 10012
mp 9833 9968 10013
intro 10014
mp 9836 2568 10015
* 1830 1
= 10017 9841
imp 10018 89
all 10019
imp 10020 89
* 4063 1
= 10022 5
imp 10023 89
all 10024
imp 10025 89
+ 1583 5
= 10027 4069
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 4067 10032
imp 10033 89
imp 10026 10034
imp 4076 10035
+ 9985 127
* 9770 10037
= 184 4082
imp 10039 89
all 10040
imp 10041 89
+ 4087 17
= 1962 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10042 10048
imp 10049 89
* 4082 1
= 10051 5
imp 10052 89
all 10053
imp 10054 89
+ 1962 5
= 10056 10043
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10042 10061
imp 10062 89
imp 10055 10063
imp 10050 10064
all 10065
= 184 8965
imp 10067 89
all 10068
imp 10069 89
+ 8970 17
= 3011 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10070 10076
imp 10077 89
* 8965 1
= 10079 5
imp 10080 89
all 10081
imp 10082 89
+ 3011 5
= 10084 10071
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10070 10089
imp 10090 89
imp 10083 10091
imp 10078 10092
all 10093
all 10094
= 3131 1419
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 1417 10100
imp 10101 89
+ 3131 5
= 10103 1419
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 1417 10108
imp 10109 89
imp 1803 10110
imp 10102 10111
all 10112
all 10113
all 10114
spec 1817 963 2568
spec 10115 698 10116
spec 10095 5 10117
spec 10066 1 10118
spec 10036 10038 10119
mp 1843 10120 2568
= 10017 9838
imp 10122 89
all 10123
imp 10124 89
* 1526 1531
s 10126
* 10127 142
s 10128
= 10022 10129
imp 10130 89
all 10131
imp 10132 89
* 10129 5
= 10022 10134
imp 10135 89
all 10136
imp 10137 89
imp 10133 10138
= 10051 17
imp 10140 89
all 10141
imp 10142 89
= 10051 69
imp 10144 89
all 10145
imp 10146 89
imp 10143 10147
all 10148
spec 1686 4814 2568
spec 10149 9770 10150
spec 10139 10037 10151
= 7 963
imp 10153 89
all 10154
imp 10155 89
* 6 1531
s 10157
* 10158 1
= 10159 10129
imp 10160 89
all 10161
imp 10162 89
imp 10156 10163
spec 10164 5 2568
mp 937 10165 2568
mp 10125 10152 10166
mp 10021 10121 10167
intro 10168
intro 10169
gen 10170
gen 10171
mp 9853 10016 10172
intro 10173
mp 9856 9862 10174
intro 10175
mp 9823 2568 10176
intro 10177
gen 10178
mp 9778 9801 10179
intro 10180
dne 10181
intro 10182
intro 10183
intro 10184
gen 10185
gen 10186
gen 10187
gen 10188
mp 1867 9767 10189
intro 10190
mp 1417 2568 2568
intro 10192
intro 10193
mp 1425 2568 10194
intro 10195
dne 10196
mp 1417 2568 10197
mp 1423 2568 2568
intro 10199
intro 10200
mp 1425 2568 10201
intro 10202
dne 10203
+ 963 17
= 10205 9806
imp 10206 89
all 10207
imp 10208 89
= 9983 17
imp 10210 89
all 10211
+ 1531 127
+ 9200 142
= 10213 10214
imp 10215 89
all 10216
imp 10217 89
* 8 4273
+ 10219 127
= 10205 10220
spec 10216 8 2568
* 18 9195
+ 10223 142
= 3645 10224
* 5 4273
+ 10226 127
= 1 1531
refl 963
law 10229
subst 10228 963 10227 2568 10230
* 17 9195
+ 10232 142
+ 10233 1
= 10234 10224
* 9195 5
= 1 10236
refl 9983
law 10238
subst 10237 9983 17 2568 10239
subst 548 17 9983 10240 2654
+ 10233 10236
= 10242 1
* 142 698
* 1 10244
* 1 698
* 5 10244
+ 2039 127
+ 10247 10248
+ 5 10249
+ 10246 10250
+ 10245 10251
+ 1 10252
= 1 10224
= 10224 1
+ 10247 2039
+ 5 10256
+ 10246 10257
+ 10245 10258
+ 1 10259
+ 10260 127
* 698 963
* 5 10262
* 17 10262
* 17 963
+ 10264 10265
+ 17 10266
+ 1465 10267
+ 10263 10268
+ 5 10269
+ 10270 142
= 10271 1
+ 10259 127
+ 1 10273
+ 10269 142
+ 5 10275
= 10276 8
= 10275 1
+ 10258 127
+ 10245 10279
+ 10268 142
+ 10263 10281
+ 10263 1
= 10282 10283
= 10281 1
+ 10257 127
+ 10246 10286
+ 10267 142
+ 1465 10288
+ 1465 1
= 10289 10290
= 10288 1
+ 10256 127
+ 5 10293
+ 10266 142
+ 17 10295
= 10296 25
+ 10266 1
+ 10265 1
+ 10264 10299
= 10298 10300
* 963 1531
* 127 10302
+ 10303 5
+ 10304 1
+ 10303 8
= 10305 10306
all 10307
spec 23 10247 2568
spec 10308 2039 10309
spec 10301 127 10310
refl 10294
law 10312
subst 10297 10293 10249 10311 10313
+ 10267 1
+ 17 10298
= 10315 10316
+ 127 8
= 174 10318
all 10319
spec 23 5 2568
spec 10320 10256 10321
spec 10317 127 10322
subst 10292 10294 10250 10314 10323
refl 10287
law 10325
subst 10291 10286 10250 10324 10326
+ 10268 1
+ 1465 10315
= 10328 10329
* 17 1531
+ 10331 5
+ 10332 1
+ 10331 8
= 10333 10334
all 10335
spec 23 10246 2568
spec 10336 10257 10337
spec 10330 127 10338
subst 10285 10287 10251 10327 10339
refl 10280
law 10341
subst 10284 10279 10251 10340 10342
+ 10269 1
+ 10263 10328
= 10344 10345
* 17 10302
+ 10347 5
+ 10348 1
+ 10347 8
= 10349 10350
all 10351
spec 23 10245 2568
spec 10352 10258 10353
spec 10346 127 10354
subst 10278 10280 10252 10343 10355
refl 10274
law 10357
subst 10277 10273 10252 10356 10358
+ 10270 1
+ 5 10344
= 10360 10361
spec 23 1 2568
spec 22 10259 10363
spec 10362 127 10364
subst 10272 10274 10253 10359 10365
= 10224 6124
= 10223 1
+ 10244 698
+ 51 10369
* 13 10370
+ 10262 963
+ 51 10372
* 4585 10373
= 10374 1
+ 10245 10246
+ 1 10376
+ 10377 10257
+ 10263 1465
+ 5 10379
+ 10380 10267
= 10381 1
+ 10376 10257
+ 1 10383
+ 10379 10267
+ 5 10385
= 10386 8
+ 10379 1
+ 10263 10290
= 10388 10389
spec 10352 10246 10353
spec 10390 10257 10391
refl 10384
law 10393
subst 10387 10383 10259 10392 10394
+ 10380 1
+ 5 10388
= 10396 10397
spec 22 10376 10363
spec 10398 10257 10399
subst 10382 10384 10260 10395 10400
* 1 10370
* 5 10370
+ 10402 10403
* 5 10373
* 17 10373
+ 10405 10406
= 10407 1
+ 10377 10403
+ 10380 10406
= 10410 10396
= 10406 1
* 5 10369
+ 7128 10413
* 17 10372
+ 7129 10415
= 10416 1
+ 5 10413
+ 17 10415
= 10419 25
+ 10262 1
* 17 10421
+ 10264 70
= 10422 10423
* 127 8
+ 163 506
= 10425 10426
all 10427
spec 74 5 2568
spec 10428 10244 10429
spec 10424 698 10430
refl 10418
law 10432
subst 10420 10413 10256 10431 10433
+ 1 10415
= 10416 10435
refl 10414
law 10437
subst 10436 7128 5 7138 10438
subst 10417 10418 10257 10434 10439
* 17 265
+ 7129 70
= 10441 10442
spec 10428 51 10429
spec 10443 10369 10444
subst 10412 10414 10257 10440 10445
refl 10409
law 10447
subst 10411 10403 10257 10446 10448
+ 1 10406
= 10407 10450
= 10405 1
* 1 10369
+ 52 10453
* 5 10372
+ 7128 10455
= 10456 1
+ 1 10453
+ 5 10455
= 10459 8
* 5 10421
+ 10263 59
= 10461 10462
spec 74 1 2568
spec 73 10244 10464
spec 10463 698 10465
refl 10458
law 10467
subst 10460 10453 10376 10466 10468
+ 1 10455
= 10456 10470
spec 53 1 2568
refl 10454
law 10473
subst 10471 52 1 10472 10474
subst 10457 10458 10377 10469 10475
* 5 265
+ 7128 59
= 10477 10478
spec 73 51 10464
spec 10479 10369 10480
subst 10452 10454 10377 10476 10481
refl 10404
law 10483
subst 10451 10402 10377 10482 10484
subst 10408 10409 10378 10449 10485
* 4585 1
+ 59 70
= 10487 10488
spec 80 1 2568
spec 79 5 10490
spec 10489 10370 10491
subst 10375 10404 10378 10486 10492
subst 10375 10378 10260 10401 10493
* 13 4273
* 4585 9195
= 10496 10487
= 9195 1
+ 10369 51
+ 10372 51
= 10500 1
+ 51 698
+ 10244 10502
+ 10262 265
+ 51 10421
= 10504 10505
+ 10302 8
+ 10302 1
+ 5 10508
= 10507 10509
all 10510
spec 34 10244 2568
spec 10511 51 10512
spec 10506 698 10513
+ 698 51
+ 10244 10515
+ 963 51
+ 10262 10517
= 10518 10421
+ 1 963
= 7015 10520
spec 15 698 2568
spec 10521 51 10522
refl 10516
law 10524
subst 10519 10515 10502 10523 10525
+ 10372 1
+ 10262 7015
= 10527 10528
+ 10302 5
+ 10530 1
= 10531 10507
all 10532
spec 23 10244 2568
spec 10533 698 10534
spec 10529 51 10535
subst 10501 10516 10503 10526 10536
subst 10501 10503 10370 10514 10537
s 10369
= 1 10500
+ 10369 0
s 10541
+ 10372 0
s 10543
= 10544 208
add0 10369
law 10546
refl 10542
law 10548
subst 10545 10541 10369 10547 10549
addS 10369 0
law 10551
subst 10501 10542 10539 10550 10552
refl 10499
law 10554
subst 10540 10499 10539 10553 10555
= 9195 208
= 9194 1
* 6096 698
* 10502 963
= 10560 1
+ 698 10244
spec 10521 10244 10522
+ 3846 10244
* 51 963
+ 10565 10262
+ 1 10262
= 10566 10567
spec 56 698 2568
refl 10564
law 10570
subst 10568 3846 698 10569 10571
* 10502 1
+ 55 800
= 10573 10574
spec 5384 142 5385
spec 10575 698 10576
subst 10561 10564 10562 10572 10577
subst 10561 10562 10369 10563 10578
* 1 963
= 9194 10580
= 699 1
+ 1 698
= 6538 10583
spec 15 142 2568
spec 10584 51 10585
= 1 10515
= 10515 1
+ 698 0
s 10589
= 10590 208
add0 142
law 10592
refl 6132
law 10594
subst 10591 6131 142 10593 10595
addS 142 0
law 10597
subst 10588 6132 696 10596 10598
refl 6128
law 10600
subst 10587 6128 696 10599 10601
subst 10582 6128 6096 10586 10602
refl 4272
law 10604
subst 10581 696 6096 10603 10605
subst 10558 10559 10369 10579 10606
refl 4273
law 10608
subst 10557 4272 10369 10607 10609
subst 10498 10539 10499 10556 10610
subst 10498 10499 10370 10538 10611
refl 10495
law 10613
subst 10497 4273 10370 10612 10614
= 10223 9200
spec 9749 1 9750
refl 10219
law 10618
subst 10616 8 13 10617 10619
subst 10368 10495 10371 10615 10620
subst 10368 10371 10260 10494 10621
refl 10220
law 10623
subst 10367 10219 10260 10622 10624
subst 10255 10261 10253 10366 10625
subst 10254 10220 10253 10626 10624
+ 10250 10377
+ 10265 142
+ 10264 10629
+ 17 10630
+ 10631 10380
= 10632 1
+ 10246 10249
+ 10245 10634
+ 1 10635
+ 5 10636
+ 1465 10630
+ 10263 10638
+ 5 10639
+ 17 10640
= 10641 1
+ 5 10635
+ 1 10643
+ 17 10639
+ 5 10645
= 10646 8
= 10645 1
+ 5 10634
+ 10245 10649
+ 17 10638
+ 10263 10651
= 10652 10283
+ 17 10290
+ 1465 25
= 10654 10655
+ 5 128
= 10318 10657
all 10658
spec 34 5 2568
spec 10659 10246 10660
spec 10656 10249 10661
refl 10650
law 10663
subst 10653 10649 10251 10662 10664
+ 17 10283
+ 10263 25
= 10666 10667
spec 10659 10245 10660
spec 10668 10634 10669
subst 10648 10650 10252 10665 10670
refl 10644
law 10672
subst 10647 10643 10252 10671 10673
spec 10659 1 10660
spec 32 10635 10675
subst 10642 10644 10253 10674 10676
+ 10249 10377
+ 5 10678
+ 10630 10380
+ 17 10680
= 10681 25
= 10680 1
+ 10246 10248
+ 10245 10684
+ 1 10685
+ 10247 10686
+ 1465 10629
+ 10263 10688
+ 5 10689
+ 10264 10690
= 10691 1
+ 10247 10685
+ 1 10693
+ 10264 10689
+ 5 10695
= 10696 8
= 10695 1
+ 10247 10684
+ 10245 10699
+ 10264 10688
+ 10263 10701
= 10702 10283
+ 10264 10290
+ 10264 1
+ 1465 10705
= 10704 10706
+ 10303 1
+ 5 10708
= 10306 10709
all 10710
spec 34 10247 2568
spec 10711 10246 10712
spec 10707 10248 10713
refl 10700
law 10715
subst 10703 10699 10634 10714 10716
+ 10264 10283
+ 10263 10705
= 10718 10719
spec 10711 10245 10712
spec 10720 10684 10721
subst 10698 10700 10635 10717 10722
refl 10694
law 10724
subst 10697 10693 10635 10723 10725
+ 10264 8
+ 5 10705
= 10727 10728
spec 10711 1 10712
spec 10729 10685 10730
subst 10692 10694 10636 10726 10731
+ 10248 10377
+ 10247 10733
+ 10629 10380
+ 10264 10735
= 10736 10705
= 10735 1
+ 10246 127
+ 10245 10739
+ 1 10740
+ 2039 10741
+ 1465 142
+ 10263 10743
+ 5 10744
+ 10265 10745
= 10746 1
+ 2039 10740
+ 1 10748
+ 10265 10744
+ 5 10750
= 10751 8
= 10750 1
+ 2039 10739
+ 10245 10754
+ 10265 10743
+ 10263 10756
= 10757 10283
+ 10265 10290
+ 1465 10299
= 10759 10760
* 127 1531
+ 10762 8
+ 10762 1
+ 5 10764
= 10763 10765
all 10766
spec 34 2039 2568
spec 10767 10246 10768
spec 10761 127 10769
refl 10755
law 10771
subst 10758 10754 10684 10770 10772
+ 10265 10283
+ 10263 10299
= 10774 10775
spec 10767 10245 10768
spec 10776 10739 10777
subst 10753 10755 10685 10773 10778
refl 10749
law 10780
subst 10752 10748 10685 10779 10781
+ 10265 8
+ 5 10299
= 10783 10784
spec 10767 1 10768
spec 10785 10740 10786
subst 10747 10749 10686 10782 10787
+ 127 10377
+ 2039 10789
+ 142 10380
+ 10265 10791
= 10792 10299
= 10791 1
+ 127 10376
+ 1 10795
+ 142 10379
+ 5 10797
= 10798 8
= 10797 1
+ 127 10246
+ 10245 10801
+ 142 1465
+ 10263 10803
= 10804 10283
spec 6125 10246 6126
refl 10802
law 10807
subst 10805 10801 10739 10806 10808
+ 142 10283
+ 10263 143
= 10810 10811
+ 698 8
+ 5 6538
= 10813 10814
all 10815
spec 34 127 2568
spec 10816 10245 10817
spec 10812 10246 10818
subst 10800 10802 10740 10809 10819
refl 10796
law 10821
subst 10799 10795 10740 10820 10822
+ 142 8
+ 5 143
= 10824 10825
spec 10816 1 10817
spec 10826 10376 10827
subst 10794 10796 10741 10823 10828
refl 10790
law 10830
subst 10793 10789 10741 10829 10831
+ 10629 1
+ 10265 143
= 10833 10834
+ 10762 5
+ 10836 1
= 10837 10763
all 10838
spec 23 2039 2568
spec 10839 127 10840
spec 10835 10377 10841
subst 10738 10790 10742 10832 10842
subst 10738 10742 10686 10788 10843
refl 10734
law 10845
subst 10737 10733 10686 10844 10846
+ 10630 1
+ 10264 10833
= 10848 10849
spec 10308 10248 10309
spec 10850 10377 10851
subst 10683 10734 10687 10847 10852
subst 10683 10687 10636 10732 10853
refl 10679
law 10855
subst 10682 10678 10636 10854 10856
+ 10631 1
+ 17 10848
= 10858 10859
spec 10320 10249 10321
spec 10860 10377 10861
subst 10633 10679 10637 10857 10862
subst 10633 10637 10253 10677 10863
+ 10250 9983
+ 10631 10236
= 10866 10858
= 10236 1
* 10370 1
* 10373 5
= 10870 1
* 10369 1
+ 55 10872
* 10372 5
+ 1446 10874
= 10875 1
+ 1 10872
+ 5 10874
= 10878 8
= 10874 1
* 10244 1
+ 10881 800
* 10262 5
+ 10883 964
= 10884 1
+ 10245 800
+ 10263 964
= 10887 10283
= 966 10580
spec 66 698 2568
spec 10889 1 10890
refl 10886
law 10892
subst 10888 800 10246 10891 10893
+ 1 964
= 10884 10895
= 10883 1
* 142 10246
* 698 1465
= 10899 1
* 5954 698
* 2039 1
* 5 800
= 10902 10903
spec 86 1 2568
spec 85 142 10905
spec 10904 698 10906
* 607 698
* 797 963
= 10909 10580
= 800 10246
spec 66 142 2568
spec 10911 1 10912
refl 10908
law 10914
subst 10910 607 5954 10913 10915
= 1 10909
* 797 1
* 698 59
= 10918 10919
* 964 1
* 963 59
= 10921 10922
all 10923
spec 86 142 2568
spec 10924 1 10925
spec 10920 698 10926
subst 10917 10908 10898 10927 10915
subst 10900 10908 10901 10916 10928
subst 10900 10901 10245 10907 10929
* 142 800
* 698 964
= 10932 800
refl 10931
law 10934
subst 10933 800 10246 10891 10935
* 10262 1
* 698 966
= 10937 10938
spec 10924 698 10925
spec 10939 1 10940
subst 10897 10931 10898 10936 10941
subst 10897 10898 10245 10930 10942
refl 10882
law 10944
subst 10896 10881 10245 10943 10945
subst 10885 10886 10376 10894 10946
* 10372 1
+ 10937 966
= 10948 10949
* 10530 1
* 10302 1
+ 10952 59
= 10951 10953
all 10954
spec 80 10244 2568
spec 10955 698 10956
spec 10950 1 10957
subst 10880 10882 10376 10947 10958
refl 10877
law 10960
subst 10879 10872 10376 10959 10961
+ 1 10874
= 10875 10963
refl 10873
law 10965
subst 10964 55 1 7204 10966
subst 10876 10877 10377 10962 10967
* 10373 1
+ 55 10948
= 10969 10970
spec 5384 10369 5385
spec 10971 1 10972
subst 10871 10873 10377 10968 10973
= 10236 64
subst 10975 4273 10370 10612 10239
subst 10868 10869 10377 10974 10976
refl 10865
law 10978
subst 10867 9983 10377 10977 10979
+ 1 10236
= 10242 10981
= 10233 1
= 10233 6124
= 10232 1
= 10232 70
refl 10226
law 10987
subst 10986 4273 10370 10612 10988
subst 10985 10403 10257 10446 10989
refl 10227
law 10991
subst 10984 10226 10257 10990 10992
subst 10983 10286 10250 10324 10993
+ 10227 9983
refl 10995
law 10996
subst 10982 10227 10250 10994 10997
subst 10243 10865 10628 10980 10998
subst 10243 10628 10253 10864 10999
subst 10243 10253 10220 10627 11000
subst 10235 9983 17 10241 11001
subst 10225 10227 963 10231 11002
mp 10221 10222 11003
intro 11004
mp 10218 2568 11005
intro 11006
gen 11007
mp 10212 2568 11008
intro 11009
dne 11010
mp 10209 2568 11011
intro 11012
gen 11013
mp 1422 10204 11014
intro 11015
dne 11016
mp 1808 10198 11017
intro 11018
intro 11019
intro 11020
gen 11021
gen 11022
gen 11023
gen 11024
gen 11025
mp 1818 10191 11026
intro 11027
* 1906 725
+ 127 11029
= 11030 1
* 1 5942
* 1 5745
* 17 2113
* 1 11034
+ 17 5745
+ 5 11036
+ 11035 11037
+ 11033 11038
+ 11032 11039
+ 64 11040
* 5 725
+ 11042 127
* 11043 696
+ 11044 17
= 1 11045
= 11045 1
+ 11035 11036
+ 11033 11048
+ 11032 11049
+ 64 11050
+ 11051 5
* 5 5947
* 5 5755
* 127 6515
* 5 11055
+ 127 5755
+ 11056 11057
+ 11054 11058
+ 11053 11059
+ 5779 11060
+ 11061 17
= 11062 1
+ 11050 5
+ 64 11064
+ 11060 17
+ 5779 11066
+ 5779 1
= 11067 11068
= 11066 1
+ 11049 5
+ 11032 11071
+ 11059 17
+ 11053 11073
+ 11053 1
= 11074 11075
= 11073 1
+ 11048 5
+ 11033 11078
+ 11058 17
+ 11054 11080
+ 11054 1
= 11081 11082
= 11080 1
+ 11036 5
+ 11035 11085
+ 11057 17
+ 11056 11087
+ 11056 1
= 11088 11089
= 11087 1
+ 5 5745
+ 17 11092
+ 127 25
+ 17 128
= 11094 11095
all 10826
spec 34 17 2568
spec 11097 5 11098
spec 11096 5745 11099
+ 5745 5
+ 17 11101
+ 5755 17
+ 127 11103
= 11104 128
+ 1 5755
= 5760 11106
spec 15 5745 2568
spec 11107 5 11108
refl 11102
law 11110
subst 11105 11101 11092 11109 11111
+ 11057 1
+ 127 5760
= 11113 11114
+ 8689 1
= 11116 10824
all 11117
spec 23 17 2568
spec 11118 5745 11119
spec 11115 5 11120
subst 11091 11102 11093 11112 11121
subst 11091 11093 11037 11100 11122
refl 11086
law 11124
subst 11090 11085 11037 11123 11125
+ 11058 1
+ 11056 11113
= 11127 11128
* 142 6804
* 17 11130
+ 11131 5
+ 11132 1
+ 11131 8
= 11133 11134
all 11135
spec 23 11035 2568
spec 11136 11036 11137
spec 11129 5 11138
subst 11084 11086 11038 11126 11139
refl 11079
law 11141
subst 11083 11078 11038 11140 11142
+ 11059 1
+ 11054 11127
= 11144 11145
* 17 10244
+ 11147 5
+ 11148 1
+ 11147 8
= 11149 11150
all 11151
spec 23 11033 2568
spec 11152 11048 11153
spec 11146 5 11154
subst 11077 11079 11039 11143 11155
refl 11072
law 11157
subst 11076 11071 11039 11156 11158
+ 11060 1
+ 11053 11144
= 11160 11161
* 17 2008
+ 11163 5
+ 11164 1
+ 11163 8
= 11165 11166
all 11167
spec 23 11032 2568
spec 11168 11049 11169
spec 11162 5 11170
subst 11070 11072 11040 11159 11171
refl 11065
law 11173
subst 11069 11064 11040 11172 11174
+ 11061 1
+ 5779 11160
= 11176 11177
+ 11101 1
+ 5745 8
= 11179 11180
all 11181
spec 23 64 2568
spec 11182 11050 11183
spec 11178 5 11184
subst 11063 11065 11041 11175 11185
= 11045 42
= 11044 1
+ 11033 17
+ 64 11189
* 11190 6094
+ 11054 127
+ 5779 11192
* 11193 6096
= 11194 1
+ 64 11032
+ 11196 11049
+ 5779 11053
+ 11198 1
+ 5779 11075
= 11199 11200
spec 11182 11032 11183
spec 11201 11049 11202
* 64 6094
* 11189 6094
+ 11204 11205
* 5779 6096
* 11192 6096
+ 11207 11208
= 11209 1
+ 11196 11205
+ 11198 11208
= 11212 11199
= 11208 1
+ 11033 11035
+ 11215 11036
+ 11054 11056
+ 11217 1
+ 11054 11089
= 11218 11219
spec 11152 11035 11153
spec 11220 11036 11221
* 11033 6094
* 17 6094
+ 11223 11224
* 11054 6096
* 127 6096
+ 11226 11227
= 11228 1
+ 11215 11224
+ 11217 11227
= 11231 11218
= 11227 1
+ 7129 5745
* 127 51
+ 11235 5755
= 11236 11106
spec 53 17 2568
refl 11234
law 11239
subst 11237 7129 17 11238 11240
* 127 265
+ 11235 506
= 11242 11243
* 142 8
+ 605 607
= 11245 11246
all 11247
spec 74 17 2568
spec 11248 51 11249
spec 11244 127 11250
subst 11233 11234 11036 11241 11251
refl 11230
law 11253
subst 11232 11224 11036 11252 11254
+ 1 11227
= 11228 11256
= 11226 1
* 11033 51
* 11033 127
+ 11259 11260
* 11054 51
* 11054 142
+ 11262 11263
= 11264 1
+ 11033 11260
+ 11054 11263
= 11267 11082
= 11263 1
* 5745 127
* 1 11270
* 5755 142
* 5 11272
= 11273 59
* 5755 1
* 127 607
= 11275 11276
* 605 1
* 142 59
= 11278 11279
all 11280
spec 86 17 2568
spec 11281 127 11282
spec 11277 127 11283
refl 11271
law 11285
subst 11274 11270 11034 11284 11286
* 11054 1
* 5 11275
= 11288 11289
spec 85 5745 10905
spec 11290 127 11291
subst 11269 11271 11035 11287 11292
refl 11266
law 11294
subst 11268 11260 11035 11293 11295
+ 1 11263
= 11264 11297
spec 53 11033 2568
refl 11261
law 11300
subst 11298 11259 11033 11299 11301
subst 11265 11266 11215 11296 11302
* 11054 265
+ 11262 11288
= 11304 11305
* 11147 8
* 11147 5
* 11147 1
+ 11308 11309
= 11307 11310
all 11311
spec 74 11033 2568
spec 11312 51 11313
spec 11306 127 11314
subst 11258 11261 11215 11303 11315
refl 11225
law 11317
subst 11257 11223 11215 11316 11318
subst 11229 11230 11216 11255 11319
* 11192 1
+ 11288 506
= 11321 11322
* 11148 1
+ 11309 59
= 11324 11325
all 11326
spec 80 11033 2568
spec 11327 17 11328
spec 11323 6094 11329
subst 11214 11225 11216 11320 11330
subst 11214 11216 11049 11222 11331
refl 11211
law 11333
subst 11213 11205 11049 11332 11334
+ 1 11208
= 11209 11336
= 11207 1
* 64 51
* 64 127
+ 11339 11340
* 5779 51
* 5779 142
+ 11342 11343
= 11344 1
+ 64 11340
+ 5779 11343
= 11347 11068
* 5779 1
* 5 70
= 11349 11350
spec 85 5 10905
spec 11351 127 11352
refl 11346
law 11354
subst 11348 11340 11032 11353 11355
+ 1 11343
= 11344 11357
spec 53 64 2568
refl 11341
law 11360
subst 11358 11339 64 11359 11361
subst 11345 11346 11196 11356 11362
* 5779 265
+ 11342 11349
= 11364 11365
* 5745 8
* 5745 5
* 5745 1
+ 11368 11369
= 11367 11370
all 11371
spec 74 64 2568
spec 11372 51 11373
spec 11366 127 11374
subst 11338 11341 11196 11363 11375
refl 11206
law 11377
subst 11337 11204 11196 11376 11378
subst 11210 11211 11197 11335 11379
* 11193 1
+ 11349 11321
= 11381 11382
* 11101 1
+ 11369 59
= 11384 11385
all 11386
spec 80 64 2568
spec 11387 11189 11388
spec 11383 6094 11389
subst 11195 11206 11197 11380 11390
subst 11195 11197 11051 11203 11391
* 11190 631
* 11193 696
= 11394 11381
refl 11393
law 11396
subst 11395 631 6094 6145 11397
* 1 696
= 11044 11399
= 11043 1
+ 64 11033
+ 11402 17
+ 5779 11054
+ 11404 1
+ 5779 11082
= 11405 11406
spec 11182 11033 11183
spec 11407 17 11408
= 11043 3645
= 11042 1
* 1 11092
* 5 25
+ 5779 59
= 11413 11414
spec 73 5 10464
spec 11415 5745 11416
= 11042 59
= 725 1
= 725 42
spec 5955 17 5956
refl 1787
law 11422
subst 11420 664 5745 11421 11423
subst 11419 11101 11092 11109 11424
refl 1790
law 11426
subst 11418 1787 11092 11425 11427
subst 11411 11412 11402 11417 11428
refl 1791
law 11430
subst 11410 1790 11402 11429 11431
subst 11401 11403 11190 11409 11432
refl 1792
law 11434
subst 11400 1791 11190 11433 11435
subst 11188 11393 11191 11398 11436
subst 11188 11191 11051 11392 11437
refl 1793
law 11439
subst 11187 1792 11051 11438 11440
subst 11047 11052 11041 11186 11441
subst 11046 1793 11041 11442 11440
+ 11035 11092
+ 11033 11444
+ 11032 11445
+ 64 11446
+ 17 11447
+ 17 5755
+ 11056 11449
+ 11054 11450
+ 11053 11451
+ 5779 11452
+ 127 11453
= 11454 1
+ 17 11446
+ 64 11456
+ 127 11452
+ 5779 11458
= 11459 11068
= 11458 1
+ 17 11445
+ 11032 11462
+ 127 11451
+ 11053 11464
= 11465 11075
= 11464 1
+ 17 11444
+ 11033 11468
+ 127 11450
+ 11054 11470
= 11471 11082
= 11470 1
+ 11035 11093
+ 127 11449
+ 11056 11475
= 11476 11089
refl 11474
law 11478
subst 11477 11093 11037 11100 11479
+ 127 11089
+ 11056 128
= 11481 11482
spec 11097 11035 11098
spec 11483 11092 11484
subst 11473 11474 11038 11480 11485
refl 11469
law 11487
subst 11472 11468 11038 11486 11488
+ 127 11082
+ 11054 128
= 11490 11491
spec 11097 11033 11098
spec 11492 11444 11493
subst 11467 11469 11039 11489 11494
refl 11463
law 11496
subst 11466 11462 11039 11495 11497
+ 127 11075
+ 11053 128
= 11499 11500
spec 11097 11032 11098
spec 11501 11445 11502
subst 11461 11463 11040 11498 11503
refl 11457
law 11505
subst 11460 11456 11040 11504 11506
+ 127 11068
+ 5779 128
= 11508 11509
spec 11097 64 11098
spec 11510 11446 11511
subst 11455 11457 11041 11507 11512
= 11030 128
= 11029 1
+ 1 1630
+ 51 11516
* 11517 11092
+ 5 7357
+ 51 11519
* 11520 11449
= 11521 1
+ 11032 11215
+ 64 11523
+ 11092 11524
+ 11053 11217
+ 5779 11526
+ 11449 11527
= 11528 1
+ 11035 5745
+ 11033 11530
+ 11032 11531
+ 64 11532
+ 5 11533
+ 11056 5755
+ 11054 11535
+ 11053 11536
+ 5779 11537
+ 17 11538
= 11539 1
+ 5 11532
+ 64 11541
+ 17 11537
+ 5779 11543
= 11544 11068
= 11543 1
+ 5 11531
+ 11032 11547
+ 17 11536
+ 11053 11549
= 11550 11075
= 11549 1
+ 5 11530
+ 11033 11553
+ 17 11535
+ 11054 11555
= 11556 11082
+ 17 11089
+ 11056 25
= 11558 11559
spec 10659 11035 10660
spec 11560 5745 11561
refl 11554
law 11563
subst 11557 11553 11444 11562 11564
+ 17 11082
+ 11054 25
= 11566 11567
spec 10659 11033 10660
spec 11568 11530 11569
subst 11552 11554 11445 11565 11570
refl 11548
law 11572
subst 11551 11547 11445 11571 11573
+ 17 11075
+ 11053 25
= 11575 11576
spec 10659 11032 10660
spec 11577 11531 11578
subst 11546 11548 11446 11574 11579
refl 11542
law 11581
subst 11545 11541 11446 11580 11582
+ 17 11068
+ 5779 25
= 11584 11585
spec 10659 64 10660
spec 11586 11532 11587
subst 11540 11542 11447 11583 11588
+ 5745 11524
+ 5 11590
+ 5755 11527
+ 17 11592
= 11593 25
= 11592 1
+ 5745 11523
+ 64 11596
+ 5755 11526
+ 5779 11598
= 11599 11068
= 11598 1
+ 5745 11215
+ 11032 11602
+ 5755 11217
+ 11053 11604
= 11605 11075
= 11604 1
+ 5745 11035
+ 11033 11608
+ 5755 11056
+ 11054 11610
= 11611 11082
spec 11107 11035 11108
refl 11609
law 11614
subst 11612 11608 11530 11613 11615
+ 5755 11082
+ 11054 5760
= 11617 11618
+ 10244 8
+ 10244 1
+ 5 11621
= 11620 11622
all 11623
spec 34 5745 2568
spec 11624 11033 11625
spec 11619 11035 11626
subst 11607 11609 11531 11616 11627
refl 11603
law 11629
subst 11606 11602 11531 11628 11630
+ 5755 11075
+ 11053 5760
= 11632 11633
spec 11624 11032 11625
spec 11634 11215 11635
subst 11601 11603 11532 11631 11636
refl 11597
law 11638
subst 11600 11596 11532 11637 11639
+ 5755 11068
+ 5779 5760
= 11641 11642
spec 11624 64 11625
spec 11643 11523 11644
subst 11595 11597 11533 11640 11645
refl 11591
law 11647
subst 11594 11590 11533 11646 11648
+ 11449 1
+ 17 5760
= 11650 11651
spec 10320 5745 10321
spec 11652 11524 11653
subst 11529 11591 11534 11649 11654
subst 11529 11534 11447 11589 11655
* 51 11092
* 11516 11092
+ 11657 11658
* 51 11449
* 11519 11449
+ 11660 11661
= 11662 1
+ 11092 11658
+ 11449 11661
= 11665 11650
= 11661 1
+ 11032 11035
+ 11402 11668
+ 11053 11056
+ 11404 11670
= 11671 1
+ 11033 11668
+ 64 11673
+ 11054 11670
+ 5779 11675
= 11676 11068
+ 11054 11075
+ 11053 11082
= 11678 11679
+ 11147 1
+ 5 11681
= 11150 11682
all 11683
spec 34 11033 2568
spec 11684 11032 11685
spec 11680 11035 11686
refl 11674
law 11688
subst 11677 11673 11523 11687 11689
spec 11407 11668 11408
subst 11672 11674 11524 11690 11691
* 1630 11092
+ 11412 11693
* 5 11449
* 7357 11449
+ 11695 11696
= 11697 1
+ 11402 11693
+ 11404 11696
= 11700 11405
= 11696 1
* 1630 5
* 1630 5745
+ 11703 11704
* 7357 17
* 7357 5755
+ 11706 11707
= 11708 1
+ 11032 11704
+ 11053 11707
= 11711 11075
= 11707 1
* 127 5745
* 1 11714
* 142 5755
* 5 11716
= 11717 59
= 11716 1
* 664 127
* 724 142
= 11721 5954
refl 11720
law 11723
subst 11722 664 5745 11421 11724
= 1 11721
* 724 1
* 142 506
= 11727 11728
all 10920
spec 86 127 2568
spec 11730 17 11731
spec 11729 127 11732
subst 11726 11720 11714 11733 11724
subst 11719 11720 11270 11725 11734
subst 11719 11270 11034 11284 11735
refl 11715
law 11737
subst 11718 11714 11034 11736 11738
* 7357 1
* 5 607
= 11740 11741
spec 85 127 10905
spec 11742 5745 11743
subst 11713 11715 11035 11739 11744
refl 11710
law 11746
subst 11712 11704 11035 11745 11747
+ 1 11707
= 11708 11749
= 11706 1
* 1 163
* 5 161
= 11753 59
refl 11752
law 11755
subst 11754 163 5942 5957 11756
spec 11742 5 11743
subst 11751 11752 11032 11757 11758
refl 11705
law 11760
subst 11750 11703 11032 11759 11761
subst 11709 11710 11668 11748 11762
* 7357 25
+ 11706 11740
= 11764 11765
* 17 698
* 11767 8
* 11767 5
* 11767 1
+ 11769 11770
= 11768 11771
all 11772
spec 74 1630 2568
spec 11773 5 11774
spec 11766 5745 11775
subst 11702 11705 11668 11763 11776
refl 11699
law 11778
subst 11701 11693 11668 11777 11779
+ 1 11696
= 11697 11781
refl 11694
law 11783
subst 11782 11412 11402 11417 11784
subst 11698 11699 11669 11780 11785
* 11519 1
+ 59 11740
= 11787 11788
spec 79 1630 10490
spec 11789 11092 11790
subst 11667 11694 11669 11786 11791
subst 11667 11669 11524 11692 11792
refl 11664
law 11794
subst 11666 11658 11524 11793 11795
+ 1 11661
= 11662 11797
= 11660 1
* 51 5745
+ 1446 11800
* 51 5755
+ 3287 11802
= 11803 1
+ 5 11800
+ 17 11802
= 11806 25
spec 56 5745 2568
refl 11805
law 11809
subst 11807 11800 5745 11808 11810
+ 1 11802
= 11803 11812
refl 11801
law 11814
subst 11813 1446 5 6110 11815
subst 11804 11805 11092 11811 11816
* 51 25
+ 3287 55
= 11818 11819
spec 5364 5 5365
spec 11820 5745 11821
subst 11799 11801 11092 11817 11822
refl 11659
law 11824
subst 11798 11657 11092 11823 11825
subst 11663 11664 11525 11796 11826
* 11520 1
+ 55 11787
= 11828 11829
spec 5384 11516 5385
spec 11830 11092 11831
subst 11522 11659 11525 11827 11832
subst 11522 11525 11447 11656 11833
* 11517 1787
* 11520 725
= 11836 11828
refl 11835
law 11838
subst 11837 1787 11092 11425 11839
* 1 725
= 11029 11841
= 1906 1
+ 11516 51
+ 11519 51
= 11845 1
+ 51 1630
+ 1 11847
+ 5 265
= 11849 5333
spec 34 1 2568
spec 33 51 11851
spec 11850 1630 11852
+ 1630 51
+ 1 11854
+ 7357 51
+ 5 11856
= 11857 8
+ 7357 1
+ 1 7357
= 11859 11860
spec 15 1630 2568
spec 11861 51 11862
refl 11855
law 11864
subst 11858 11854 11847 11863 11865
+ 11519 1
+ 5 11859
= 11867 11868
spec 22 1630 10363
spec 11869 51 11870
subst 11846 11855 11848 11866 11871
subst 11846 11848 11517 11853 11872
s 11516
= 1 11845
+ 11516 0
s 11876
+ 11519 0
s 11878
= 11879 208
add0 11516
law 11881
refl 11877
law 11883
subst 11880 11876 11516 11882 11884
addS 11516 0
law 11886
subst 11846 11877 11874 11885 11887
refl 11844
law 11889
subst 11875 11844 11874 11888 11890
= 1906 208
= 704 1
* 6094 1
* 6096 5
= 11895 1
+ 55 506
+ 1446 605
= 11898 1
+ 1 506
+ 5 605
= 11901 8
spec 5955 1 5956
refl 11900
law 11904
subst 11902 506 1630 11903 11905
+ 1 605
= 11898 11907
refl 11897
law 11909
subst 11908 55 1 7204 11910
subst 11899 11900 11516 11906 11911
spec 6117 1 6118
subst 11896 11897 11516 11912 11913
= 704 64
refl 636
law 11916
subst 11915 631 6094 6145 11917
subst 11893 11894 11516 11914 11918
refl 1786
law 11920
subst 11892 636 11516 11919 11921
subst 11843 11874 11844 11891 11922
subst 11843 11844 11517 11873 11923
refl 1788
law 11925
subst 11842 1786 11517 11924 11926
subst 11515 11835 11518 11840 11927
subst 11515 11518 11447 11834 11928
refl 1789
law 11930
subst 11514 1788 11447 11929 11931
subst 11031 11448 11041 11513 11932
subst 11031 11041 1793 11443 11933
gen 11934
gen 11935
gen 11936
gen 11937
mp 1798 11028 11938
intro 11939
imp 289 9774
all 11941
imp 11942 89
all 11943
imp 11944 89
imp 219 11945
all 11946
spec 11946 1 2568
spec 107 1 2568
mp 107 11948 11949
intro 11950
imp 635 9774
all 11952
imp 11953 89
all 11954
imp 11955 89
imp 248 11956
imp 11946 11957
all 11958
= 7 0
imp 11960 89
all 11961
imp 11962 89
imp 11963 1776
all 11964
imp 11965 89
all 11966
imp 11967 89
imp 112 11968
ind 11946
* 6 127
s 11971
* 11972 1
* 1384 0
s 11974
= 11973 11975
imp 11976 89
all 11977
imp 11978 89
imp 11963 11979
all 11980
spec 11966 0 2568
spec 196 1 2568
imp 112 201
imp 1464 11984
= 719 17
imp 11986 89
all 11987
imp 11988 89
imp 123 5659
imp 11989 11990
all 11991
spec 140 208 2568
spec 11992 0 11993
spec 11985 1 11994
mp 11963 11995 2568
mp 112 11996 7090
mp 195 11983 11997
intro 11998
dne 11999
intro 12000
gen 12001
mp 11981 11982 12002
intro 12003
intro 12004
mp 11969 11970 12005
spec 9712 5 9713
mp 117 12007 9715
mp 248 12008 2568
mp 219 2568 12009
= 7 696
imp 12011 89
all 12012
imp 12013 89
* 9195 17
s 12015
= 9784 12016
imp 12017 89
all 12018
imp 12019 89
imp 12014 12020
all 12021
imp 12022 89
all 12023
imp 12024 89
* 1736 5
= 12026 9984
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
* 1830 5
= 12033 9996
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 663 12040
imp 6997 12041
imp 9193 12042
imp 933 12043
imp 8770 6763
imp 470 12045
all 12046
* 1925 5
s 10022
= 12048 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 248 12056
imp 9320 12057
imp 12047 12058
imp 9239 12059
all 12060
= 265 1531
imp 12062 89
all 12063
imp 12064 89
= 59 1583
imp 12066 89
all 12067
imp 12068 89
imp 1724 12069
imp 470 12070
all 12071
* 1957 5
* 3491 1
s 12074
= 12073 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 248 12082
imp 1731 12083
imp 12072 12084
imp 12065 12085
all 12086
all 12087
spec 1752 127 2568
spec 12088 17 12089
spec 12061 17 12090
spec 12044 5 12091
mp 1212 12092 2568
mp 1727 12093 2568
mp 5786 12094 5837
mp 871 12095 2568
= 7 699
imp 12097 89
all 12098
imp 12099 89
* 10127 17
s 12101
= 10159 12102
imp 12103 89
all 12104
imp 12105 89
imp 12100 12106
all 12107
imp 12108 89
all 12109
imp 12110 89
= 7 1526
imp 12112 89
all 12113
imp 12114 89
* 9461 1
* 9492 17
s 12117
= 12116 12118
imp 12119 89
all 12120
imp 12121 89
imp 12115 12122
all 12123
imp 12124 89
all 12125
imp 12126 89
* 142 12102
+ 12128 17
* 10127 12129
s 12130
= 10159 12131
imp 12132 89
all 12133
imp 12134 89
imp 12100 12135
all 12136
* 17 9984
+ 12138 1
spec 12125 12139 2568
* 1957 1
= 12141 5
imp 12142 89
all 12143
imp 12144 89
s 10236
* 9838 12146
* 127 12146
+ 12148 5
* 9195 12149
s 12150
= 1 12131
* 10127 1
s 12153
* 142 12154
+ 12155 1
* 10127 12156
s 12157
* 10129 12154
= 12158 12159
* 9492 1
s 12161
* 5 12162
+ 12163 1
* 9492 12164
s 12165
* 9492 5
s 12167
* 12168 12162
= 12166 12169
all 12170
spec 1763 9195 2568
spec 12171 127 12172
spec 12160 5 12173
refl 12151
law 12175
subst 12152 12151 12147 12174 12176
imp 1207 89
* 10129 12102
= 10159 12179
imp 12180 89
all 12181
imp 12182 89
* 9492 698
s 12184
= 12141 12185
imp 12186 89
all 12187
imp 12188 89
* 12185 5
= 12141 12190
imp 12191 89
all 12192
imp 12193 89
imp 12189 12194
= 10079 17
imp 12196 89
all 12197
imp 12198 89
= 10079 69
imp 12200 89
all 12201
imp 12202 89
imp 12199 12203
all 12204
* 208 963
s 12206
spec 1686 12207 2568
spec 12205 9838 12208
spec 12195 12146 12209
= 12116 12185
imp 12211 89
all 12212
imp 12213 89
imp 10156 12214
spec 12215 1 2568
spec 224 142 7224
spec 1065 1 2568
spec 1064 142 12218
mp 12100 12219 2568
mp 6565 12217 12220
mp 12178 12221 2568
mp 733 12216 12222
mp 10163 12210 12223
mp 12183 2568 12224
intro 12225
* 9492 127
s 12227
* 12185 12228
= 12116 12229
imp 12230 89
all 12231
imp 12232 89
subst 424 1 142 2568 6347
* 1526 1583
s 12235
* 12236 1
= 12237 5
imp 12238 89
all 12239
imp 12240 89
* 12146 9838
= 1 12179
* 10129 1
* 1 10129
= 12244 12245
spec 66 9838 2568
spec 12246 12146 12247
refl 12147
law 12249
subst 12243 12147 12242 12248 12250
* 3438 1
= 12252 12102
imp 12253 89
all 12254
imp 12255 89
= 12237 12228
imp 12257 89
all 12258
imp 12259 89
* 12228 5
= 12237 12261
imp 12262 89
all 12263
imp 12264 89
imp 12260 12265
* 2392 1962
s 12267
* 12268 1
= 12269 17
imp 12270 89
all 12271
imp 12272 89
= 12269 69
imp 12274 89
all 12275
imp 12276 89
imp 12273 12277
all 12278
spec 1686 3383 2568
spec 12279 12146 12280
spec 12266 9838 12281
* 3383 17
= 12283 12146
spec 12254 17 2568
mp 12284 12285 2568
intro 12286
mp 12256 12282 12287
subst 12241 12242 12147 12251 12288
subst 12233 142 1 12234 12289
mp 12183 2568 12290
intro 12291
mp 12178 12226 12292
intro 12293
dne 12294
subst 12145 12147 12151 12177 12295
intro 12296
gen 12297
mp 12137 12140 12298
intro 12299
mp 12127 2568 12300
intro 12301
gen 12302
mp 12029 2568 12303
intro 12304
dne 12305
mp 12111 2568 12306
intro 12307
gen 12308
mp 12032 12096 12309
intro 12310
dne 12311
mp 12025 2568 12312
intro 12313
gen 12314
mp 11944 12010 12315
intro 12316
dne 12317
intro 12318
intro 12319
gen 12320
mp 11959 12006 12321
mp 11947 11951 12322
intro 12323
intro 12324
gen 12325
gen 12326
mp 1785 11940 12327
intro 12328
* 17 5908
+ 12330 5
* 127 12331
s 12332
= 12333 1
* 5 2198
* 1 12335
+ 6121 5779
+ 12336 12337
+ 51 12338
s 664
* 12340 5908
= 1 12341
= 12341 1
+ 51 5779
+ 51 6121
* 12344 12345
+ 51 5745
* 12347 5943
= 12348 1
+ 12336 5779
+ 12345 12350
* 5 11034
+ 12352 5745
+ 5943 12353
= 12354 1
+ 6121 12350
+ 51 12356
+ 5942 12353
+ 51 12358
= 12359 265
+ 12352 1
+ 5942 12361
+ 5942 1
+ 12352 12363
= 12362 12364
+ 5947 8
+ 5 5948
= 12366 12367
all 12368
spec 34 6121 2568
spec 12369 12336 12370
spec 12365 5779 12371
refl 12357
law 12373
subst 12360 12356 12338 12372 12374
+ 5943 1
+ 51 12363
= 12376 12377
spec 5335 6121 5336
spec 12378 12350 12379
subst 12355 12357 12339 12375 12380
* 51 12345
* 5779 12345
+ 12382 12383
* 51 5943
* 5745 5943
+ 12385 12386
= 12387 1
+ 12345 12383
+ 5943 12386
= 12390 12376
= 12386 1
+ 5779 12336
+ 1 5745
= 5746 12394
spec 15 5779 2568
spec 12395 12336 12396
* 5779 6121
+ 11342 12398
* 5745 51
* 5745 5942
+ 12400 12401
= 12402 1
+ 5779 12398
+ 5745 12401
= 12405 5746
= 12401 1
* 1 2198
* 5 12408
* 5 2113
* 17 12410
= 12411 1
* 64 2198
spec 11351 2198 11352
* 59 2198
* 69 2113
* 1 2113
= 12416 12417
refl 12415
law 12419
subst 12418 59 64 7179 12420
= 1 12416
* 163 1
* 127 59
= 12423 12424
all 12425
spec 86 5 2568
spec 12426 1 12427
spec 84 2198 12428
subst 12422 12415 12409 12429 12420
subst 12412 12415 12413 12421 12430
subst 12412 12413 12336 12414 12431
* 17 6121
* 5 12433
* 127 5942
* 17 12435
= 12436 70
= 12435 1
* 6121 17
* 5942 1
* 5 506
= 12440 12441
spec 85 17 10905
spec 12442 17 12443
* 70 17
* 163 127
= 12446 1630
spec 5846 1 5847
refl 12445
law 12449
subst 12447 70 6121 12448 12450
= 1 12446
spec 11281 1 11282
spec 12425 17 12453
subst 12452 12445 12433 12454 12450
subst 12438 12445 12439 12451 12455
subst 12438 12439 12408 12444 12456
refl 12434
law 12458
subst 12437 12433 12408 12457 12459
* 17 506
= 11369 12461
spec 12426 17 12427
spec 12462 6121 12463
subst 12407 12434 12409 12460 12464
subst 12407 12409 12336 12432 12465
refl 12404
law 12467
subst 12406 12398 12336 12466 12468
+ 1 12401
= 12402 12470
spec 53 5779 2568
refl 12399
law 12473
subst 12471 11342 5779 12472 12474
subst 12403 12404 12393 12469 12475
* 5745 265
+ 12400 11369
= 12477 12478
* 5755 8
* 5755 5
+ 12481 11275
= 12480 12482
all 12483
spec 74 5779 2568
spec 12484 51 12485
spec 12479 6121 12486
subst 12392 12399 12393 12476 12487
subst 12392 12393 12350 12397 12488
refl 12389
law 12490
subst 12391 12383 12350 12489 12491
+ 1 12386
= 12387 12493
= 12385 1
* 51 6121
+ 5188 12496
* 51 5942
+ 5188 12498
= 12499 1
+ 51 12496
+ 51 12498
= 12502 265
spec 56 6121 2568
refl 12501
law 12505
subst 12503 12496 6121 12504 12506
+ 1 12498
= 12499 12508
refl 12497
law 12510
subst 12509 5188 51 5301 12511
subst 12500 12501 12345 12507 12512
spec 5360 6121 5366
subst 12495 12497 12345 12513 12514
refl 12384
law 12516
subst 12494 12382 12345 12515 12517
subst 12388 12389 12351 12492 12518
* 12347 1
+ 55 11369
= 12520 12521
spec 5384 5779 5385
spec 12522 12345 12523
subst 12349 12384 12351 12519 12524
subst 12349 12351 12339 12381 12525
* 12344 1754
* 12347 5908
= 12528 12520
= 5908 1
+ 6121 51
+ 1 5942
= 12363 12532
spec 15 6121 2568
spec 12533 51 12534
s 6121
= 1 5946
= 5946 1
+ 6121 0
s 12539
= 5968 208
add0 6121
law 12542
refl 12540
law 12544
subst 12541 12539 6121 12543 12545
addS 6121 0
law 12547
subst 12538 12540 12536 12546 12548
refl 12531
law 12550
subst 12537 12531 12536 12549 12551
= 5908 208
refl 1754
law 12554
subst 12553 70 6121 12448 12555
subst 12530 12536 12531 12552 12556
subst 12530 12531 12345 12535 12557
refl 12527
law 12559
subst 12529 1754 12345 12558 12560
* 1 5908
= 12341 12562
= 12340 1
+ 5779 51
spec 12395 51 12396
s 5779
+ 5745 51
= 1 12568
= 12568 1
+ 5779 0
s 12571
+ 5745 0
s 12573
= 12574 208
add0 5779
law 12576
refl 12572
law 12578
subst 12575 12571 5779 12577 12579
addS 5779 0
law 12581
subst 12570 12572 12567 12580 12582
refl 12565
law 12584
subst 12569 12565 12567 12583 12585
= 12340 208
refl 1759
law 12588
subst 12587 69 5779 5848 12589
subst 12564 12567 12565 12586 12590
subst 12564 12565 12344 12566 12591
refl 1760
law 12593
subst 12563 1759 12344 12592 12594
subst 12343 12527 12346 12561 12595
subst 12343 12346 12339 12526 12596
subst 12342 1760 12339 12597 12594
+ 12338 51
+ 5942 5745
+ 12352 12600
+ 12601 51
= 12602 1
+ 51 12337
+ 12336 12604
+ 12352 265
+ 51 12361
= 12606 12607
* 17 11055
+ 12609 8
+ 12609 1
+ 5 12611
= 12610 12612
all 12613
spec 34 12336 2568
spec 12614 51 12615
spec 12608 12337 12616
+ 12337 51
+ 12336 12618
+ 12600 51
+ 12352 12620
= 12621 12361
= 12620 1
+ 6121 12344
+ 5942 265
= 12625 12377
spec 12369 51 12370
spec 12626 5779 12627
+ 6121 12565
+ 5942 12568
= 12630 12363
refl 12629
law 12632
subst 12631 12565 12344 12566 12633
+ 12600 1
+ 5942 5746
= 12635 12636
+ 5947 5
+ 12638 1
= 12639 12366
all 12640
spec 23 6121 2568
spec 12641 5779 12642
spec 12637 51 12643
subst 12623 12629 12624 12634 12644
subst 12623 12624 12604 12628 12645
refl 12619
law 12647
subst 12622 12618 12604 12646 12648
+ 12601 1
+ 12352 12635
= 12650 12651
+ 12609 5
+ 12653 1
= 12654 12610
all 12655
spec 23 12336 2568
spec 12656 12337 12657
spec 12652 51 12658
subst 12603 12619 12605 12649 12659
subst 12603 12605 12339 12617 12660
s 12338
= 1 12602
+ 12338 0
s 12664
+ 12601 0
s 12666
= 12667 208
add0 12338
law 12669
refl 12665
law 12671
subst 12668 12664 12338 12670 12672
addS 12338 0
law 12674
subst 12603 12665 12662 12673 12675
refl 12599
law 12677
subst 12663 12599 12662 12676 12678
= 12333 208
= 12332 1
* 1 5779
+ 12682 5
+ 1 12683
* 17 12684
* 5 5745
+ 12686 17
+ 5 12687
* 127 12688
= 12689 1
* 17 12683
+ 70 12691
* 127 12687
+ 163 12693
= 12694 1
+ 6121 12691
+ 5942 12693
= 12697 12363
= 12693 1
* 17 12682
+ 12700 69
* 127 12686
+ 12702 664
= 12703 1
+ 12336 69
+ 12352 664
= 12706 12361
refl 12705
law 12708
subst 12707 69 5779 5848 12709
+ 1 664
= 12703 12711
= 12702 1
* 17 5779
* 1 12714
* 5 11714
= 12716 59
= 11714 1
* 5779 17
spec 12462 17 12463
* 69 17
= 11720 1630
refl 12721
law 12723
subst 12722 69 5779 5848 12724
= 1 11720
* 664 1
* 127 70
= 12727 12728
spec 11281 5 11282
spec 12729 17 12730
subst 12726 12721 12714 12731 12724
subst 12718 12721 12719 12725 12732
subst 12718 12719 12335 12720 12733
refl 12715
law 12735
subst 12717 12714 12335 12734 12736
* 6121 5779
spec 12442 5779 12443
* 70 5779
* 163 5745
= 12741 11033
refl 12740
law 12743
subst 12742 70 6121 12448 12744
= 1 12741
spec 12425 5779 12453
subst 12746 12740 12700 12747 12744
subst 12713 12740 12738 12745 12748
subst 12713 12738 12715 12739 12749
subst 12713 12715 12336 12737 12750
refl 12701
law 12752
subst 12712 12700 12336 12751 12753
subst 12704 12705 12350 12710 12754
+ 12686 1
* 127 12756
+ 12702 506
= 12757 12758
spec 11248 12682 11249
spec 12759 5 12760
subst 12699 12701 12350 12755 12761
refl 12696
law 12763
subst 12698 12691 12350 12762 12764
+ 1 12693
= 12694 12766
refl 12692
law 12768
subst 12767 70 6121 12448 12769
subst 12695 12696 12356 12765 12770
spec 11248 1 11249
spec 10427 12683 12772
subst 12690 12692 12356 12771 12773
subst 12690 12356 12338 12372 12774
= 12332 506
= 12331 1
+ 12683 1
+ 12687 5
= 12779 1
+ 12682 13
+ 12686 8
+ 5 12756
= 12782 12783
* 17 5755
+ 12785 8
+ 12785 1
+ 5 12787
= 12786 12788
all 12789
spec 34 12682 2568
spec 12790 1 12791
spec 12784 5 12792
+ 12682 8
+ 12686 18
= 12795 12756
refl 12794
law 12797
subst 12796 8 13 10617 12798
+ 12687 1
+ 12686 25
= 12800 12801
+ 12785 5
+ 12803 1
= 12804 12786
all 12805
spec 23 12682 2568
spec 12806 5 12807
spec 12802 1 12808
subst 12780 12794 12781 12799 12809
subst 12780 12781 12684 12793 12810
= 12331 13
= 12330 1
* 5 12345
* 17 5943
= 12815 1
+ 5 12682
spec 9749 12682 9750
* 5 6121
+ 7128 12819
* 17 5942
+ 7129 12821
= 12822 1
+ 5 12819
+ 17 12821
= 12825 25
= 12821 1
* 64 17
spec 11351 17 11352
* 59 17
* 69 127
= 12831 1630
refl 12830
law 12833
subst 12832 59 64 7179 12834
= 1 12831
spec 84 17 12428
subst 12836 12830 12819 12837 12834
subst 12827 12830 12828 12835 12838
subst 12827 12828 12682 12829 12839
refl 12824
law 12841
subst 12826 12819 12682 12840 12842
+ 1 12821
= 12822 12844
refl 12820
law 12846
subst 12845 7128 5 7138 12847
subst 12823 12824 12817 12843 12848
spec 10443 6121 10444
subst 12816 12820 12817 12849 12850
subst 12816 12817 12683 12818 12851
= 12330 70
refl 1755
law 12854
subst 12853 1754 12345 12558 12855
subst 12813 12814 12683 12852 12856
refl 1756
law 12858
subst 12812 1755 12683 12857 12859
subst 12777 12778 12684 12811 12860
refl 1757
law 12862
subst 12776 1756 12684 12861 12863
subst 12681 12685 12338 12775 12864
refl 1758
law 12866
subst 12680 1757 12338 12865 12867
subst 12334 12662 12599 12679 12868
subst 12334 12599 12339 12661 12869
subst 12334 12339 1760 12598 12870
gen 12871
gen 12872
gen 12873
mp 1764 12329 12874
intro 12875
* 7903 5
* 3383 1
s 12878
= 12877 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
= 58 698
imp 12887 89
all 12888
spec 9192 208 2568
spec 269 1 2568
mp 269 12890 12891
= 128 142
imp 12893 89
all 12894
imp 12895 89
imp 1876 201
imp 9077 12897
spec 11992 17 11993
spec 12898 127 12899
+ 208 5
= 12901 17
spec 287 5 2568
+ 6 17
= 12904 1
+ 51 13
+ 183 5
= 1 12907
= 12907 1
+ 5707 5
= 12910 1
+ 51 18
= 12912 265
refl 5333
law 12914
subst 12913 8 13 10617 12915
+ 5707 1
+ 51 25
= 12917 12918
spec 5335 5 5336
spec 12919 1 12920
subst 12911 5333 12906 12916 12921
= 12907 13
= 183 1
+ 5 51
spec 9749 51 9750
= 1 5710
= 5710 1
+ 5 0
s 12929
= 5718 208
add0 5
law 12932
refl 12930
law 12934
subst 12931 12929 5 12933 12935
addS 5 0
law 12937
subst 12928 12930 6 12936 12938
refl 12925
law 12940
subst 12927 12925 6 12939 12941
subst 12924 12925 5331 12926 12942
refl 7
law 12944
subst 12923 6 5331 12943 12945
subst 12909 5332 12906 12922 12946
subst 12908 7 12906 12947 12945
+ 265 5
spec 5335 1 5336
spec 5334 5 12950
= 12904 42
= 6 1
spec 15 1 2568
spec 14 51 12954
= 1 12925
= 12925 1
s 5322
= 12930 208
add0 1
law 12960
refl 12958
law 12962
subst 12959 5322 1 12961 12963
addS 1 0
law 12965
subst 12957 12958 208 12964 12966
refl 5496
law 12968
subst 12956 5496 208 12967 12969
subst 12953 5496 265 12955 12970
refl 12901
law 12972
subst 12952 208 265 12971 12973
subst 12905 12949 12906 12951 12974
subst 12905 12906 7 12948 12975
subst 12905 7 17 2568 12976
mp 12902 12903 12977
intro 12978
mp 289 12900 12979
mp 12896 12980 2568
mp 663 12892 12981
* 9342 5
s 12252
= 12983 12984
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
* 7903 1
* 7902 7902
* 7902 12993
s 12994
= 12992 12995
imp 12996 89
all 12997
= 265 7902
imp 12999 89
all 13000
imp 13001 89
spec 1712 1732 2568
= 265 704
imp 13004 89
all 13005
imp 13006 89
imp 470 13007
imp 9931 13008
spec 1678 183 2568
spec 13009 698 13010
mp 5554 13011 5564
mp 9239 13012 2568
mp 13002 13003 13013
* 699 1583
s 13015
* 13016 5
s 12237
= 13017 13018
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
* 696 9341
* 5865 13026
+ 13027 5
* 9342 13028
= 13029 12984
imp 13030 89
all 13031
imp 13032 89
* 631 7902
* 2623 13034
+ 13035 1
spec 13023 13036 2568
* 7903 13036
* 3383 13035
s 13039
= 13038 13040
spec 13031 13035 2568
= 13029 1
* 7903 13035
+ 13044 12992
* 9342 13027
+ 13046 12983
= 13047 1
+ 13044 12995
* 9341 9341
* 9341 13050
s 13051
+ 13046 13052
= 13053 1
* 1829 13035
s 13055
+ 13044 13056
* 4062 13027
s 13058
+ 13046 13059
= 13060 1
+ 7903 1829
* 13062 13035
s 13063
+ 9342 4062
* 13065 13027
s 13066
* 1 13027
s 13068
= 13067 13069
= 1 3438
= 3438 1
+ 631 183
* 13073 963
s 13074
+ 696 631
* 13076 1531
s 13077
= 13078 1
+ 7902 1829
s 13080
= 1 13065
+ 9342 1
+ 9341 1
s 13084
= 13083 13085
spec 11 7902 2568
spec 13086 1829 13087
refl 13062
law 13089
subst 13082 13062 13081 13088 13090
= 13078 208
* 13076 1
+ 707 636
= 13093 13094
+ 699 5
* 13096 1
* 699 1
+ 13098 59
= 13097 13099
all 13100
spec 80 631 2568
spec 13101 183 13102
spec 13095 963 13103
refl 13075
law 13105
subst 13092 13074 13080 13104 13106
subst 13079 13081 13062 13091 13107
* 1 1531
s 13109
= 3438 13110
+ 631 17
s 13112
= 1 13076
addS 631 17
law 13115
refl 13073
law 13117
subst 13114 13073 13113 13116 13118
= 699 208
+ 696 127
= 1 13121
refl 13112
law 13123
subst 13122 13112 142 2568 13124
refl 696
law 13126
subst 13120 142 13112 13125 13127
subst 10582 13113 13073 13119 13128
refl 3383
law 13130
subst 13111 696 13073 13129 13131
subst 13072 13075 13062 13108 13132
subst 13071 3383 13062 13133 13131
refl 13064
law 13135
subst 13070 13062 3383 13134 13136
+ 13044 13055
s 13138
+ 13046 13058
s 13140
= 13141 208
= 1 13066
* 13065 1
* 9342 1
* 4062 1
+ 13145 13146
= 13144 13147
+ 13016 5
* 13149 1
* 13016 1
+ 13151 59
= 13150 13152
all 13153
spec 80 7903 2568
spec 13154 1829 13155
spec 13148 13035 13156
refl 13063
law 13158
subst 13143 13063 13138 13157 13159
refl 13139
law 13161
subst 13142 13138 13063 13160 13162
addS 13044 13055
law 13164
subst 13061 13139 13064 13163 13165
subst 13061 13064 13040 13137 13166
+ 13046 208
= 13053 13168
= 1 13058
= 13058 1
* 183 2623
* 963 13034
* 13172 13173
* 1531 13026
* 1 13175
= 13176 13051
* 631 5865
= 1 13178
= 13178 1
* 183 5
* 631 13181
* 631 17
* 696 13183
= 13184 707
refl 13182
law 13186
subst 13185 13181 963 2568 13187
+ 12686 5942
+ 5779 13189
+ 5 13190
= 1 13184
= 13184 1
+ 5 5779
* 6094 13194
* 6096 11036
= 13196 1
+ 13194 13189
+ 11036 1
+ 17 5746
= 13199 13200
spec 10320 5779 10321
spec 13201 13189 13202
* 51 13194
* 127 13194
+ 13204 13205
* 51 11036
* 142 11036
+ 13207 13208
= 13209 1
+ 13194 13205
+ 11036 13208
= 13212 13199
= 13208 1
+ 5942 12686
spec 5950 12686 5951
* 127 5779
+ 163 13217
* 142 5745
+ 161 13219
= 13220 1
+ 5942 13217
+ 5947 13219
= 13223 5948
= 13219 1
* 5 664
* 17 724
= 13227 70
refl 13226
law 13229
subst 13228 664 5745 11421 13230
* 5942 17
* 5947 1
* 17 607
= 13233 13234
spec 12426 127 12427
spec 13235 17 13236
* 163 17
* 161 127
= 13239 1630
refl 13238
law 13241
subst 13240 163 5942 5957 13242
= 1 13239
* 161 1
* 142 70
= 13245 13246
spec 11730 5 11731
spec 13247 17 13248
subst 13244 13238 13217 13249 13242
subst 13225 13238 13232 13243 13250
subst 13225 13232 13226 13237 13251
subst 13225 13226 12686 13231 13252
refl 13222
law 13254
subst 13224 13217 12686 13253 13255
+ 1 13219
= 13220 13257
refl 13218
law 13259
subst 13258 163 5942 5957 13260
subst 13221 13222 13215 13256 13261
* 142 25
+ 161 607
= 13263 13264
* 698 8
+ 797 800
= 13266 13267
all 13268
spec 74 127 2568
spec 13269 5 13270
spec 13265 5779 13271
subst 13214 13218 13215 13262 13272
subst 13214 13215 13189 13216 13273
refl 13211
law 13275
subst 13213 13205 13189 13274 13276
+ 1 13208
= 13209 13278
= 13207 1
* 51 5779
+ 1446 13281
+ 3287 11800
= 13283 1
+ 5 13281
+ 17 11800
= 13286 25
spec 56 5779 2568
refl 13285
law 13289
subst 13287 13281 5779 13288 13290
+ 1 11800
= 13283 13292
refl 13282
law 13294
subst 13293 1446 5 6110 13295
subst 13284 13285 13194 13291 13296
spec 11820 5779 11821
subst 13280 13282 13194 13297 13298
refl 13206
law 13300
subst 13279 13204 13194 13299 13301
subst 13210 13211 13198 13277 13302
spec 6117 13194 6118
subst 13197 13206 13198 13303 13304
subst 13197 13198 13191 13203 13305
* 6094 13181
* 6096 13183
= 13308 6115
= 13183 1
* 5707 5
* 6094 17
= 13312 1
+ 1446 69
+ 3287 664
= 13315 1
+ 5 69
+ 17 664
= 13318 25
refl 13317
law 13320
subst 13319 69 5779 5848 13321
= 13315 12711
refl 13314
law 13324
subst 13323 1446 5 6110 13325
subst 13316 13317 13194 13322 13326
= 11894 11897
spec 5384 17 5385
spec 13328 5 13329
subst 13313 13314 13194 13327 13330
= 13183 6121
refl 13181
law 13333
subst 13332 183 5707 5741 13334
subst 13310 13311 13194 13331 13335
refl 13307
law 13337
subst 13309 13181 13194 13336 13338
* 1 13183
= 13184 13340
subst 13341 631 6094 6145 13187
subst 13193 13307 13195 13339 13342
subst 13193 13195 13191 13306 13343
subst 13192 13182 13191 13344 13187
* 5707 6091
+ 17 5947
* 6094 13347
= 13348 1
+ 5779 12686
+ 6091 13350
+ 5745 12785
+ 13347 13352
= 13353 1
+ 5942 13350
+ 5 13355
+ 5947 13352
+ 17 13357
= 13358 25
= 13357 1
+ 5779 13215
+ 5947 12785
+ 5745 13362
= 13363 5746
refl 13361
law 13365
subst 13364 13215 13189 13216 13366
+ 5947 5746
+ 5745 5948
= 13368 13369
+ 2008 8
+ 2008 1
+ 5 13372
= 13371 13373
all 13374
spec 34 5942 2568
spec 13375 5779 13376
spec 13370 12686 13377
subst 13360 13361 13190 13367 13378
refl 13356
law 13380
subst 13359 13355 13190 13379 13381
+ 13347 1
+ 17 5948
= 13383 13384
spec 10320 5942 10321
spec 13385 13350 13386
subst 13354 13356 13191 13382 13387
* 51 6091
* 17 6091
+ 13389 13390
* 51 13347
* 127 13347
+ 13392 13393
= 13394 1
+ 6091 13390
+ 13347 13393
= 13397 13383
= 13393 1
+ 69 12821
* 127 5947
+ 664 13401
= 13402 1
+ 5779 12821
+ 5745 13401
= 13405 5746
= 13401 1
* 5779 127
spec 12462 127 12463
* 664 142
= 13410 5954
refl 12831
law 13412
subst 13411 69 5779 5848 13413
= 1 13410
spec 12729 127 12730
subst 13415 12831 12821 13416 13413
subst 13407 12831 13408 13414 13417
subst 13407 13408 12686 13409 13418
refl 13404
law 13420
subst 13406 12821 12686 13419 13421
+ 1 13401
= 13402 13423
refl 13400
law 13425
subst 13424 69 5779 5848 13426
subst 13403 13404 13350 13422 13427
* 127 25
+ 664 506
= 13429 13430
spec 11248 5 11249
spec 13431 5942 13432
subst 13399 13400 13350 13428 13433
refl 13396
law 13435
subst 13398 13390 13350 13434 13436
+ 1 13393
= 13394 13438
= 13392 1
+ 1446 12498
* 51 5947
+ 3287 13442
= 13443 1
+ 5 12498
+ 17 13442
= 13446 25
spec 56 5942 2568
refl 13445
law 13449
subst 13447 12498 5942 13448 13450
+ 1 13442
= 13443 13452
refl 13441
law 13454
subst 13453 1446 5 6110 13455
subst 13444 13445 6091 13451 13456
spec 11820 5942 11821
subst 13440 13441 6091 13457 13458
refl 13391
law 13460
subst 13439 13389 6091 13459 13461
subst 13395 13396 13351 13437 13462
spec 13328 6091 13329
subst 13349 13391 13351 13463 13464
subst 13349 13351 13191 13388 13465
* 5707 2623
* 6094 5865
= 13468 11894
refl 13467
law 13470
subst 13469 2623 6091 6149 13471
* 1 5865
= 13178 13473
refl 13172
law 13475
subst 13474 183 5707 5741 13476
subst 13180 13467 13346 13472 13477
subst 13180 13346 13191 13466 13478
subst 13180 13191 13182 13345 13479
subst 13180 13182 7902 13188 13480
subst 13179 13172 7902 13481 13476
* 9341 1
= 13483 13051
= 1 13175
= 13175 1
* 963 631
* 13487 7902
* 1531 696
* 13489 9341
* 1 9341
= 13490 13491
* 1531 1
= 13493 13109
spec 66 963 2568
spec 13494 631 13495
refl 13488
law 13497
subst 13492 13487 7902 13496 13498
= 1 13490
* 13489 1
* 1531 707
= 13501 13502
* 1583 5
* 13504 1
* 1583 59
= 13505 13506
all 13507
spec 86 963 2568
spec 13508 631 13509
spec 13503 7902 13510
subst 13500 13488 13173 13511 13498
subst 13486 13488 12993 13499 13512
refl 13173
law 13514
subst 13485 13173 12993 13513 13515
refl 12994
law 13517
subst 13484 12993 13173 13516 13518
subst 13177 7902 13172 13482 13519
* 5865 1
* 4062 13521
* 13178 13493
= 13522 13523
* 4081 59
* 1583 1
* 704 13526
= 13525 13527
all 13528
* 3100 59
* 1603 70
= 13530 13531
all 13532
all 13533
spec 1719 183 2568
spec 13534 963 13535
spec 13529 2623 13536
spec 13524 13034 13537
subst 13171 13174 12994 13520 13538
refl 13055
law 13540
subst 13170 13055 12994 13539 13541
refl 13049
law 13543
subst 13169 12994 13055 13542 13544
subst 13054 13057 13040 13167 13545
+ 13046 1
= 13047 13547
refl 13045
law 13549
subst 13548 12992 12995 2568 13550
subst 13048 13049 13040 13546 13551
+ 13027 1
* 9342 13553
+ 13046 13145
= 13554 13555
* 13016 8
+ 13017 13151
= 13557 13558
all 13559
spec 74 7903 2568
spec 13560 13035 13561
spec 13556 1 13562
subst 13043 13045 13040 13552 13563
mp 13041 13042 13564
intro 13565
mp 13033 13037 13566
intro 13567
mp 13025 2568 13568
intro 13569
gen 13570
mp 12998 13014 13571
intro 13572
dne 13573
mp 12991 2568 13574
intro 13575
gen 13576
mp 12889 12982 13577
intro 13578
dne 13579
mp 12886 2568 13580
intro 13581
gen 13582
mp 247 2568 13583
intro 13584
dne 13585
intro 13586
intro 13587
intro 13588
intro 13589
gen 13590
gen 13591
gen 13592
gen 13593
mp 1753 12876 13594
intro 13595
* 724 69
= 13597 1
* 127 83
* 127 69
* 142 13600
= 13601 1
* 127 11350
* 161 163
= 1 13604
spec 13247 70 13248
refl 1715
law 13607
subst 13605 1715 13603 13606 13608
= 13601 607
= 13600 1
* 17 163
= 1 13612
= 13612 1
= 13612 70
refl 11350
law 13616
subst 13615 70 6121 12448 13617
subst 13614 12819 12682 12840 13618
subst 13613 11350 12682 13619 13617
* 17 64
= 13217 1
* 1 69
= 13226 59
refl 13623
law 13625
subst 13624 69 5779 5848 13626
* 6121 5
spec 12442 5 12443
* 70 5
= 13238 6121
refl 13630
law 13632
subst 13631 70 6121 12448 13633
= 1 13238
spec 12425 5 12453
subst 13635 13630 13621 13636 13633
subst 13622 13630 13628 13634 13637
subst 13622 13628 13623 13629 13638
subst 13622 13623 12682 13627 13639
= 13600 506
refl 83
law 13642
subst 13641 59 64 7179 13643
subst 13611 13621 12682 13640 13644
subst 13611 12682 11350 13620 13645
refl 13599
law 13647
subst 13610 83 11350 13646 13648
subst 13602 13603 1715 13609 13649
spec 11729 59 11732
subst 13598 13599 1715 13650 13651
gen 13652
gen 13653
gen 13654
gen 13655
mp 1720 13596 13656
intro 13657
spec 629 1 2568
mp 470 13659 2568
* 183 1
* 17 2198
s 13662
= 13661 13663
imp 13664 89
all 13665
imp 13666 89
s 59
* 6 13668
= 13669 1707
spec 13665 13668 2568
s 64
* 208 13672
* 1 6528
s 13674
= 13673 13675
subst 765 5 208 2568 6992
* 6 5
s 13678
* 4567 13679
= 13680 1
+ 6528 13674
+ 6528 13682
+ 6528 13683
+ 1 13684
+ 1 13685
+ 1 13686
+ 51 13687
+ 51 13688
* 208 208
* 208 13690
s 13691
* 6 6
* 6 13693
s 13694
= 1 13695
= 13695 1
+ 13688 51
+ 1705 1706
+ 1705 13699
+ 1705 13700
+ 5 13701
+ 5 13702
+ 5 13703
+ 51 13704
+ 13705 51
= 13706 1
+ 13687 51
+ 51 13708
+ 13704 51
+ 51 13710
= 13711 265
= 13710 1
+ 51 13686
+ 1 13714
spec 11850 13686 11852
+ 13686 51
+ 1 13717
+ 13703 51
+ 5 13719
= 13720 8
= 13719 1
+ 51 13685
+ 1 13723
spec 11850 13685 11852
+ 13685 51
+ 1 13726
+ 13702 51
+ 5 13728
= 13729 8
= 13728 1
+ 51 13684
+ 1 13732
spec 11850 13684 11852
+ 13684 51
+ 1 13735
+ 13701 51
+ 5 13737
= 13738 8
= 13737 1
+ 51 13683
+ 6528 13741
+ 1705 265
+ 51 6496
= 13743 13744
+ 2198 8
+ 5 6477
= 13746 13747
all 13748
spec 34 6528 2568
spec 13749 51 13750
spec 13745 13683 13751
+ 13683 51
+ 6528 13753
+ 13700 51
+ 1705 13755
= 13756 6496
= 13755 1
+ 51 13682
+ 6528 13759
spec 13745 13682 13751
+ 13682 51
+ 6528 13762
+ 13699 51
+ 1705 13764
= 13765 6496
= 13764 1
+ 51 13674
+ 6528 13768
spec 13745 13674 13751
+ 13674 51
+ 6528 13771
+ 1706 51
+ 1705 13773
= 13774 6496
+ 1706 1
+ 1 1706
= 13776 13777
spec 15 13674 2568
spec 13778 51 13779
refl 13772
law 13781
subst 13775 13771 13768 13780 13782
+ 13699 1
+ 1705 13776
= 13784 13785
+ 2198 5
+ 13787 1
= 13788 13746
all 13789
spec 23 6528 2568
spec 13790 13674 13791
spec 13786 51 13792
subst 13767 13772 13769 13783 13793
subst 13767 13769 13759 13770 13794
refl 13763
law 13796
subst 13766 13762 13759 13795 13797
+ 13700 1
+ 1705 13784
= 13799 13800
spec 13790 13682 13791
spec 13801 51 13802
subst 13758 13763 13760 13798 13803
subst 13758 13760 13741 13761 13804
refl 13754
law 13806
subst 13757 13753 13741 13805 13807
+ 13701 1
+ 1705 13799
= 13809 13810
spec 13790 13683 13791
spec 13811 51 13812
subst 13740 13754 13742 13808 13813
subst 13740 13742 13732 13752 13814
refl 13736
law 13816
subst 13739 13735 13732 13815 13817
+ 13702 1
+ 5 13809
= 13819 13820
spec 22 13684 10363
spec 13821 51 13822
subst 13731 13736 13733 13818 13823
subst 13731 13733 13723 13734 13824
refl 13727
law 13826
subst 13730 13726 13723 13825 13827
+ 13703 1
+ 5 13819
= 13829 13830
spec 22 13685 10363
spec 13831 51 13832
subst 13722 13727 13724 13828 13833
subst 13722 13724 13714 13725 13834
refl 13718
law 13836
subst 13721 13717 13714 13835 13837
+ 13704 1
+ 5 13829
= 13839 13840
spec 22 13686 10363
spec 13841 51 13842
subst 13713 13718 13715 13838 13843
subst 13713 13715 13688 13716 13844
refl 13709
law 13846
subst 13712 13708 13688 13845 13847
+ 13705 1
+ 51 13839
= 13849 13850
spec 5335 13687 5336
spec 13851 51 13852
subst 13707 13709 13689 13848 13853
s 13688
= 1 13706
+ 13688 0
s 13857
+ 13705 0
s 13859
= 13860 208
add0 13688
law 13862
refl 13858
law 13864
subst 13861 13857 13688 13863 13865
addS 13688 0
law 13867
subst 13707 13858 13855 13866 13868
refl 13698
law 13870
subst 13856 13698 13855 13869 13871
= 13695 208
= 13694 1
+ 1 6528
+ 1 13875
+ 51 13876
* 265 13877
+ 5 1705
+ 5 13879
+ 51 13880
* 5331 13881
= 13882 1
+ 1 13683
+ 13877 13884
+ 5 13700
+ 13881 13886
= 13887 1
+ 13876 13884
+ 51 13889
+ 13880 13886
+ 51 13891
= 13892 265
= 13891 1
+ 13875 13884
+ 1 13895
+ 13879 13886
+ 5 13897
= 13898 8
= 13897 1
+ 6528 13884
+ 1 13901
+ 1705 13886
+ 5 13903
= 13904 8
+ 1705 8
+ 5 6496
= 13906 13907
spec 13749 1 13750
spec 13908 13683 13909
refl 13902
law 13911
subst 13905 13901 13685 13910 13912
+ 13879 1
= 13914 13907
spec 22 6528 10363
spec 13915 13884 13916
subst 13900 13902 13686 13913 13917
refl 13896
law 13919
subst 13899 13895 13686 13918 13920
+ 13880 1
+ 5 13914
= 13922 13923
spec 22 13875 10363
spec 13924 13884 13925
subst 13894 13896 13687 13921 13926
refl 13890
law 13928
subst 13893 13889 13687 13927 13929
+ 13881 1
+ 51 13922
= 13931 13932
spec 5335 13876 5336
spec 13933 13884 13934
subst 13888 13890 13688 13930 13935
* 51 13877
* 1 13877
+ 13937 13938
* 51 13881
* 5 13881
+ 13940 13941
= 13942 1
+ 13877 13938
+ 13881 13941
= 13945 13931
= 13941 1
* 1 13876
+ 52 13948
* 5 13880
+ 7128 13950
= 13951 1
+ 1 13948
+ 5 13950
= 13954 8
= 13950 1
* 1 13875
+ 6528 13957
* 5 13879
+ 1705 13959
= 13960 6496
* 5 8
+ 1705 59
= 13962 13963
spec 73 1 10464
spec 13964 6528 13965
refl 13958
law 13967
subst 13961 13957 13682 13966 13968
spec 13964 13875 13965
subst 13956 13958 13683 13969 13970
refl 13953
law 13972
subst 13955 13948 13683 13971 13973
+ 1 13950
= 13951 13975
refl 13949
law 13977
subst 13976 52 1 10472 13978
subst 13952 13953 13884 13974 13979
spec 10479 13876 10480
subst 13947 13949 13884 13980 13981
refl 13944
law 13983
subst 13946 13938 13884 13982 13984
+ 1 13941
= 13942 13986
= 13940 1
* 51 13876
+ 5188 13989
* 51 13880
+ 5188 13991
= 13992 1
+ 51 13989
+ 51 13991
= 13995 265
= 13991 1
* 51 13875
+ 55 13998
* 51 13879
+ 1446 14000
= 14001 1
+ 1 13998
+ 5 14000
= 14004 8
= 14000 1
* 51 6528
+ 55 14007
* 51 1705
+ 1446 14009
= 14010 1
+ 1 14007
+ 5 14009
= 14013 8
spec 56 6528 2568
refl 14012
law 14016
subst 14014 14007 6528 14015 14017
+ 1 14009
= 14010 14019
refl 14008
law 14021
subst 14020 55 1 7204 14022
subst 14011 14012 13875 14018 14023
spec 5364 1 5365
spec 5363 6528 14025
subst 14006 14008 13875 14024 14026
refl 14003
law 14028
subst 14005 13998 13875 14027 14029
+ 1 14000
= 14001 14031
refl 13999
law 14033
subst 14032 55 1 7204 14034
subst 14002 14003 13876 14030 14035
spec 5363 13875 14025
subst 13997 13999 13876 14036 14037
refl 13994
law 14039
subst 13996 13989 13876 14038 14040
+ 1 13991
= 13992 14042
refl 13990
law 14044
subst 14043 5188 51 5301 14045
subst 13993 13994 13877 14041 14046
spec 5360 13876 5366
subst 13988 13990 13877 14047 14048
refl 13939
law 14050
subst 13987 13937 13877 14049 14051
subst 13943 13944 13885 13985 14052
spec 5384 1 5385
spec 5383 13877 14054
subst 13883 13939 13885 14053 14055
subst 13883 13885 13688 13936 14056
* 265 13690
* 5331 13693
= 14059 5381
= 13693 1
* 265 265
* 5331 5331
= 14063 1
+ 265 13875
spec 5334 13875 12950
* 1 265
+ 5358 14067
* 51 5331
* 5 5331
+ 14069 14070
= 14071 1
+ 265 14067
+ 5331 14070
= 14074 5332
= 14070 1
+ 52 6528
+ 7128 1705
+ 1 1705
= 14078 14079
refl 14077
law 14081
subst 14080 52 1 10472 14082
spec 10479 1 10480
subst 14076 14077 13875 14083 14084
refl 14073
law 14086
subst 14075 14067 13875 14085 14087
+ 1 14070
= 14071 14089
= 14069 1
+ 5188 1446
= 14092 1
+ 51 55
+ 51 1446
= 14095 265
refl 14094
law 14097
subst 14096 55 1 7204 14098
+ 1 1446
= 14092 14100
refl 5359
law 14102
subst 14101 5188 51 5301 14103
subst 14093 14094 265 14099 14104
spec 5360 1 5366
subst 14091 5359 265 14105 14106
refl 14068
law 14108
subst 14090 5358 265 14107 14109
subst 14072 14073 14065 14088 14110
spec 5383 265 14054
subst 14064 14068 14065 14111 14112
subst 14064 14065 13877 14066 14113
* 265 208
* 5331 6
= 14116 5381
refl 14115
law 14118
subst 14117 208 265 12971 14119
* 1 6
= 13693 14121
refl 13690
law 14123
subst 14122 208 265 12971 14124
subst 14061 14115 14062 14120 14125
subst 14061 14062 13877 14114 14126
refl 14058
law 14128
subst 14060 13690 13877 14127 14129
* 1 13693
= 13694 14131
refl 13691
law 14133
subst 14132 208 265 12971 14134
subst 13874 14058 13878 14130 14135
subst 13874 13878 13688 14057 14136
refl 13692
law 14138
subst 13873 13691 13688 14137 14139
subst 13697 13855 13698 13872 14140
subst 13697 13698 13689 13854 14141
subst 13696 13692 13689 14142 14139
+ 51 13875
* 5329 14144
+ 51 5331
+ 51 13879
* 14146 14147
= 14148 1
+ 1 13884
+ 51 14150
+ 14144 14151
+ 5 13886
+ 51 14153
+ 14147 14154
= 14155 1
+ 13875 14151
+ 51 14157
+ 13879 14154
+ 51 14159
= 14160 265
= 14159 1
+ 6528 14151
+ 1 14163
+ 1705 14154
+ 5 14165
= 14166 8
= 14165 1
+ 6528 14150
+ 51 14169
+ 1705 14153
+ 51 14171
= 14172 265
= 14171 1
spec 13908 13884 13909
subst 14174 13902 13686 13913 14175
refl 14170
law 14177
subst 14173 14169 13686 14176 14178
spec 13745 14150 13751
subst 14168 14170 13714 14179 14180
refl 14164
law 14182
subst 14167 14163 13714 14181 14183
spec 13915 14151 13916
subst 14162 14164 13715 14184 14185
subst 14162 13715 13688 13716 14186
refl 14158
law 14188
subst 14161 14157 13688 14187 14189
+ 14147 1
+ 51 13914
= 14191 14192
spec 5335 13875 5336
spec 14193 14151 14194
subst 14156 14158 13689 14190 14195
* 51 14144
* 265 14144
+ 14197 14198
* 51 14147
* 5331 14147
+ 14200 14201
= 14202 1
+ 14144 14198
+ 14147 14201
= 14205 14191
= 14201 1
+ 1 13682
+ 14144 14208
+ 5 13699
+ 14147 14210
= 14211 1
+ 13875 14208
+ 51 14213
+ 13879 14210
+ 51 14215
= 14216 265
= 14215 1
+ 6528 14208
+ 1 14219
+ 1705 14210
+ 5 14221
= 14222 8
spec 13908 13682 13909
refl 14220
law 14225
subst 14223 14219 13884 14224 14226
spec 13915 14208 13916
subst 14218 14220 14150 14227 14228
refl 14214
law 14230
subst 14217 14213 14150 14229 14231
spec 14193 14208 14194
subst 14212 14214 14151 14232 14233
* 1 14144
+ 14197 14235
* 5 14147
+ 14200 14237
= 14238 1
+ 14144 14235
+ 14147 14237
= 14241 14191
= 14237 1
+ 52 13957
+ 7128 13959
= 14245 1
+ 1 13957
+ 5 13959
= 14248 8
refl 14247
law 14250
subst 14249 13957 13682 13966 14251
+ 1 13959
= 14245 14253
refl 14244
law 14255
subst 14254 52 1 10472 14256
subst 14246 14247 14208 14252 14257
spec 10479 13875 10480
subst 14243 14244 14208 14258 14259
refl 14240
law 14261
subst 14242 14235 14208 14260 14262
+ 1 14237
= 14238 14264
= 14200 1
+ 5188 13998
+ 5188 14000
= 14268 1
+ 51 13998
+ 51 14000
= 14271 265
refl 14270
law 14273
subst 14272 13998 13875 14027 14274
= 14268 14031
refl 14267
law 14277
subst 14276 5188 51 5301 14278
subst 14269 14270 14144 14275 14279
spec 5360 13875 5366
subst 14266 14267 14144 14280 14281
refl 14236
law 14283
subst 14265 14197 14144 14282 14284
subst 14239 14240 14209 14263 14285
spec 5383 14144 14054
subst 14207 14236 14209 14286 14287
subst 14207 14209 14151 14234 14288
refl 14204
law 14290
subst 14206 14198 14151 14289 14291
+ 1 14201
= 14202 14293
refl 14199
law 14295
subst 14294 14197 14144 14282 14296
subst 14203 14204 14152 14292 14297
* 14146 1
+ 55 5381
= 14299 14300
spec 5384 265 5385
spec 14301 14144 14302
subst 14149 14199 14152 14298 14303
subst 14149 14152 13689 14196 14304
* 208 1
s 14306
* 5329 14307
* 14146 13679
= 14309 14299
= 13679 1
+ 13875 51
+ 13879 51
= 14313 1
+ 51 6528
+ 1 14315
spec 11850 6528 11852
+ 6528 51
+ 1 14318
+ 1705 51
+ 5 14320
= 14321 8
= 6496 14079
spec 15 6528 2568
spec 14323 51 14324
refl 14319
law 14326
subst 14322 14318 14315 14325 14327
spec 13915 51 13916
subst 14314 14319 14316 14328 14329
subst 14314 14316 14144 14317 14330
s 13875
= 1 14313
+ 13875 0
s 14334
+ 13879 0
s 14336
= 14337 208
add0 13875
law 14339
refl 14335
law 14341
subst 14338 14334 13875 14340 14342
addS 13875 0
law 14344
subst 14314 14335 14332 14343 14345
refl 14312
law 14347
subst 14333 14312 14332 14346 14348
= 13679 208
= 13678 1
* 265 1
* 5331 5
= 14353 1
+ 55 6528
+ 1446 1705
= 14356 14079
refl 14355
law 14358
subst 14357 55 1 7204 14359
spec 5383 1 14054
subst 14354 14355 13875 14360 14361
= 13678 64
refl 14306
law 14364
subst 14363 208 265 12971 14365
subst 14351 14352 13875 14362 14366
refl 14307
law 14368
subst 14350 14306 13875 14367 14369
subst 14311 14332 14312 14349 14370
subst 14311 14312 14144 14331 14371
refl 14308
law 14373
subst 14310 14307 14144 14372 14374
* 1 13679
= 13680 14376
s 208
= 4567 1
+ 265 51
+ 5331 51
= 14381 1
+ 51 5496
+ 51 12925
= 14384 265
refl 14383
law 14386
subst 14385 5496 265 12955 14387
spec 5334 51 12950
subst 14382 14383 5329 14388 14389
s 265
= 1 14381
+ 265 0
s 14393
+ 5331 0
s 14395
= 14396 208
add0 265
law 14398
refl 14394
law 14400
subst 14397 14393 265 14399 14401
addS 265 0
law 14403
subst 14382 14394 14391 14402 14404
refl 14380
law 14406
subst 14392 14380 14391 14405 14407
= 4567 208
refl 14378
law 14410
subst 14409 208 265 12971 14411
subst 14379 14391 14380 14408 14412
subst 14379 14380 5329 14390 14413
* 14378 14307
refl 14415
law 14416
subst 14377 14378 5329 14414 14417
subst 13681 14308 14145 14375 14418
subst 13681 14145 13689 14305 14419
subst 13681 13689 13692 14143 14420
subst 13676 208 5 13677 14421
mp 13670 13671 14422
intro 14423
mp 13667 2568 14424
intro 14425
gen 14426
mp 211 13660 14427
intro 14428
dne 14429
intro 14430
gen 14431
mp 1713 13658 14432
intro 14433
= 8 631
imp 14435 89
all 14436
imp 14437 89
imp 14438 338
imp 470 14439
all 14440
imp 14441 1122
imp 14442 89
imp 14443 89
imp 470 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 1702 14449
all 14450
imp 576 338
imp 470 14452
all 14453
imp 14454 215
imp 14455 89
imp 14456 89
imp 470 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
ind 1702
= 59 183
imp 14464 89
all 14465
imp 14466 89
imp 576 14467
imp 470 14468
all 14469
imp 117 89
imp 14470 14471
imp 14472 89
imp 14473 89
imp 269 14474
imp 14475 89
spec 14460 208 2568
mp 269 2568 12891
spec 5821 1 5822
spec 5820 0 14479
mp 470 14480 2568
mp 576 14481 2568
mp 7095 7096 14482
intro 14483
dne 14484
intro 14485
intro 14486
gen 14487
mp 14470 2568 14488
mp 117 14489 9715
intro 14490
mp 14473 14478 14491
intro 14492
mp 14476 14477 14493
intro 14494
mp 14462 14463 14495
= 8 696
imp 14497 89
all 14498
imp 14499 89
imp 14500 338
imp 470 14501
all 14502
imp 1876 89
imp 14503 14504
imp 14505 89
imp 14506 89
imp 470 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
* 5 183
= 265 14513
imp 14514 89
all 14515
imp 14516 89
* 17 631
= 59 14518
imp 14519 89
all 14520
imp 14521 89
imp 14438 14522
imp 470 14523
all 14524
= 128 14513
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 14525 14530
imp 14531 89
imp 14532 89
imp 14517 14533
imp 14534 89
spec 14510 14121 2568
= 265 183
imp 14537 89
all 14538
imp 14539 89
spec 1678 1 2568
spec 1677 6 14541
mp 470 14542 2568
spec 269 5 2568
mp 14540 14543 14544
mp 14517 2568 14545
= 1 183
imp 14547 89
= 70 163
imp 14549 89
all 14550
imp 14551 89
imp 285 14552
spec 1686 1 2568
spec 1685 5 14554
spec 14553 183 14555
imp 1724 307
imp 470 14557
spec 14558 1 2568
mp 470 14559 2568
spec 1064 17 12218
spec 224 183 7224
mp 14438 14562 2568
mp 14548 14563 2568
mp 635 14561 14564
mp 1691 14560 14565
mp 338 14556 14566
mp 14522 2568 14567
intro 14568
= 64 14513
spec 14520 5 2568
= 6121 14518
subst 424 1 183 2568 6347
* 1 631
= 636 14574
spec 66 183 2568
spec 14575 5 14576
subst 14572 183 1 14573 14577
mp 14570 14571 14578
intro 14579
mp 14522 2568 14580
intro 14581
mp 14548 14569 14582
intro 14583
dne 14584
intro 14585
intro 14586
gen 14587
mp 14525 2568 14588
= 8 14513
imp 14590 89
all 14591
imp 14592 89
spec 8879 1 8880
spec 9881 14121 14594
mp 136 14595 2568
spec 476 1 2568
spec 475 6 14597
mp 14540 14598 14544
mp 14593 14596 14599
mp 14529 14589 14600
intro 14601
mp 14532 14546 14602
intro 14603
mp 14535 14536 14604
intro 14605
intro 14606
mp 136 2568 2568
intro 14608
intro 14609
mp 1695 2568 14610
intro 14611
dne 14612
mp 136 14607 14613
intro 14614
mp 1694 2568 2568
intro 14616
intro 14617
mp 1695 2568 14618
intro 14619
dne 14620
mp 1694 14615 14621
intro 14622
mp 1696 2568 2568
intro 14624
intro 14625
mp 1698 2568 14626
intro 14627
dne 14628
mp 1696 14623 14629
intro 14630
mp 1698 2568 9055
intro 14632
dne 14633
mp 470 14631 14634
intro 14635
mp 1699 14636 2568
mp 14512 2568 14637
intro 14638
gen 14639
mp 1701 2568 14640
intro 14641
dne 14642
intro 14643
gen 14644
mp 14451 14496 14645
gen 14646
mp 1704 14434 14647
intro 14648
= 607 664
imp 14650 89
all 14651
imp 14652 89
* 127 64
= 14654 69
spec 14651 64 2568
* 142 5779
= 14657 1
* 506 5
* 605 17
= 14660 6121
refl 14659
law 14662
subst 14661 506 17 2568 14663
= 1 14660
spec 11730 1 11731
spec 11280 5 14666
subst 14665 14659 14654 14667 14663
subst 14658 14659 69 14664 14668
mp 14655 14656 14669
intro 14670
mp 14653 2568 14671
intro 14672
gen 14673
mp 509 2568 14674
intro 14675
dne 14676
intro 14677
gen 14678
gen 14679
gen 14680
mp 1687 14649 14681
intro 14682
+ 5188 1
= 14684 69
imp 14685 89
all 14686
imp 14687 89
= 265 5188
imp 14689 89
all 14690
imp 14691 89
= 14684 5
imp 14693 89
all 14694
imp 14695 89
imp 14696 470
imp 14692 14697
spec 5821 5188 5822
spec 14698 59 14699
= 51 5188
imp 7078 470
spec 125 51 2568
spec 14702 5188 14703
= 1 5188
refl 5188
law 14706
subst 14705 5188 51 5301 14707
mp 14701 14704 14708
mp 14692 14700 14709
= 14684 163
imp 14711 89
all 14712
imp 14713 89
imp 470 14714
imp 553 14715
= 9942 605
imp 14717 89
all 14718
imp 14719 89
imp 123 14720
imp 1212 14721
all 14722
spec 9957 5 9958
spec 14723 51 14724
spec 14716 1 14725
mp 686 14726 2568
mp 470 14727 2568
mp 14688 14710 14728
intro 14729
intro 14730
gen 14731
gen 14732
mp 1679 14683 14733
intro 14734
= 697 2800
imp 14736 89
all 14737
imp 14738 89
+ 2805 142
= 17 14740
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
imp 14739 14745
imp 14746 89
imp 14747 89
imp 7533 14748
imp 14749 89
imp 14750 89
imp 1460 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 7533 2814
imp 14760 89
imp 14761 89
imp 1460 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
imp 14770 119
imp 14759 14771
all 14772
all 14773
imp 1669 14774
all 14775
imp 1464 1547
all 14777
all 14778
= 697 1447
imp 14780 89
all 14781
imp 14782 89
+ 1452 142
= 17 14784
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 14783 14789
imp 14790 89
imp 14791 89
imp 14779 14792
imp 14793 89
imp 14794 89
imp 1460 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 14779 1500
imp 14804 89
imp 14805 89
imp 1460 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 14814 119
imp 14803 14815
all 14816
all 14817
ind 1669
imp 1464 1599
all 14820
all 14821
imp 14822 1500
imp 14823 89
imp 14824 89
imp 1460 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 232
spec 1513 17 2568
spec 14834 1 14835
mp 14814 14836 2568
subst 424 1 51 14837 6347
spec 14834 5 14835
mp 14803 14839 2568
subst 740 51 1 14838 14840
intro 14841
intro 14842
gen 14843
gen 14844
mp 14818 14819 14845
imp 7841 6910
all 14847
all 14848
imp 14849 2852
imp 14850 89
imp 14851 89
imp 1460 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
= 17 5954
imp 14861 89
imp 14860 14862
imp 14863 89
imp 14864 89
all 14865
= 719 7572
imp 14867 89
all 14868
imp 14869 89
+ 7577 127
= 17 14871
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 14870 14876
imp 14877 89
imp 14878 89
imp 7567 14879
imp 14880 89
imp 14881 89
imp 1460 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 8907 6954
all 14891
all 14892
imp 14893 3035
imp 14894 89
imp 14895 89
imp 1460 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
= 5 10246
imp 14905 89
imp 14904 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14890 14911
imp 1530 6954
all 14913
all 14914
imp 14915 1567
imp 14916 89
imp 14917 89
imp 1460 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 1582 7729
all 14927
all 14928
imp 14929 1618
imp 14930 89
imp 14931 89
imp 1460 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
= 5 10580
imp 14941 89
imp 14940 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14926 14947
all 14948
spec 1640 127 2568
spec 14949 17 14950
spec 14912 5 14951
mp 14759 14952 2568
= 17 10246
imp 14954 89
imp 14904 14955
imp 14956 89
imp 14957 89
all 14958
= 697 7572
imp 14960 89
all 14961
imp 14962 89
+ 7577 142
= 17 14964
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 14963 14969
imp 14970 89
imp 14971 89
imp 7567 14972
imp 14973 89
imp 14974 89
imp 1460 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 7637 89
imp 7682 14984
imp 14985 89
imp 14986 89
imp 1460 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 7934 7729
all 14996
all 14997
imp 14998 3155
imp 14999 89
imp 15000 89
imp 1460 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 15009 14942
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 14995 15014
imp 1530 7729
all 15016
all 15017
imp 15018 1567
imp 15019 89
imp 15020 89
imp 1460 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
* 5 3716
s 15030
+ 15031 1
= 15032 1470
imp 15033 89
all 15034
imp 15035 89
+ 1475 15030
= 142 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 15036 15042
imp 15043 89
imp 1397 15044
imp 1582 15045
all 15046
all 15047
imp 15048 1618
imp 15049 89
imp 15050 89
imp 1460 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
= 5 13109
imp 15060 89
imp 15059 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15029 15066
all 15067
spec 1640 142 2568
spec 15068 127 15069
spec 15015 5 15070
mp 14983 15071 2568
= 10265 1
mp 14954 2568 2568
intro 15074
intro 15075
mp 14956 2568 15076
intro 15077
dne 15078
subst 548 17 10246 15079 2654
= 10265 10580
= 697 3021
imp 15082 89
all 15083
imp 15084 89
+ 3026 142
= 17 15086
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
imp 15085 15091
imp 15092 89
imp 15093 89
imp 14893 15094
imp 15095 89
imp 15096 89
imp 1460 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
= 4471 3141
imp 15106 89
all 15107
imp 15108 89
+ 3146 698
= 17 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15109 15115
imp 15116 89
imp 15117 89
imp 14998 15118
imp 15119 89
imp 15120 89
imp 1460 15121
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15009 740
imp 15129 15130
= 184 3131
imp 15132 89
all 15133
imp 15134 89
imp 15135 15045
all 15136
all 15137
* 2867 5
s 15139
= 697 15140
imp 15141 89
all 15142
imp 15143 89
* 1 15140
+ 15145 142
= 17 15146
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
imp 15144 15151
imp 15152 89
imp 15153 89
imp 15138 15154
imp 15155 89
imp 15156 89
imp 1460 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
= 719 15140
imp 15166 89
all 15167
imp 15168 89
+ 15145 127
= 17 15170
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 15169 15175
imp 15176 89
imp 15177 89
imp 15138 15178
imp 15179 89
imp 15180 89
imp 1460 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 119
imp 15165 15190
all 15191
spec 15192 5 2568
spec 15131 1 15193
= 127 2039
imp 15195 89
imp 15105 15196
mp 15105 2568 2568
intro 15198
intro 15199
mp 15197 2568 15200
intro 15201
dne 15202
mp 15105 15194 15203
mp 14904 2568 2568
intro 15205
intro 15206
mp 14956 2568 15207
intro 15208
dne 15209
mp 14904 15204 15210
refl 2039
law 15212
subst 15081 5 1 15211 15213
subst 15073 10246 17 15080 15214
mp 15195 2568 2568
intro 15216
intro 15217
mp 15197 2568 15218
intro 15219
dne 15220
subst 9545 2039 17 15215 15221
mp 1303 2568 15222
intro 15223
gen 15224
mp 14959 15072 15225
intro 15226
dne 15227
mp 37 2568 15228
intro 15229
gen 15230
mp 14866 14953 15231
intro 15232
dne 15233
intro 15234
intro 15235
gen 15236
gen 15237
intro 15238
gen 15239
mp 14776 14846 15240
gen 15241
mp 1671 14735 15242
intro 15243
imp 14866 89
= 127 10246
imp 15246 89
imp 14904 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
= 142 10580
imp 15253 89
imp 15009 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
spec 15257 1 2568
= 142 1453
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
imp 1451 15265
imp 15266 89
= 963 1390
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 1388 15272
imp 15273 89
= 963 6902
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 6901 15279
imp 15280 89
imp 15274 15281
imp 7841 15282
all 15283
all 15284
imp 15285 3274
imp 15286 89
imp 15287 89
imp 15267 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
spec 14902 17 2568
= 236 3288
imp 15295 89
all 15296
imp 15297 89
+ 3293 51
= 127 15299
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 15298 15304
imp 15305 89
* 1468 142
s 15307
= 1586 15308
imp 15309 89
all 15310
imp 15311 89
* 1 15308
+ 15313 1584
= 698 15314
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
imp 15312 15319
imp 15320 89
imp 1982 15321
imp 1582 15322
all 15323
all 15324
imp 15325 3115
imp 15326 89
imp 15327 89
imp 15306 15328
imp 15329 89
spec 15291 5 2568
mp 15306 2568 2568
= 719 2437
imp 15333 89
all 15334
imp 15335 89
= 6897 3331
imp 15337 89
all 15338
imp 15339 89
+ 3336 6895
= 963 15341
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 15340 15346
imp 15347 89
imp 8442 15348
imp 15336 15349
* 1468 963
s 15351
= 6941 15352
imp 15353 89
all 15354
imp 15355 89
* 1 15352
+ 15357 6939
= 1531 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15356 15363
imp 15364 89
imp 1843 15365
imp 7641 15366
all 15367
spec 15368 5 2568
spec 15350 1 15369
= 8634 2392
imp 15371 89
all 15372
imp 15373 89
imp 8653 5659
imp 8934 15375
spec 7501 963 7502
spec 15376 1526 15377
mp 1582 15378 2568
spec 117 963 2568
mp 15374 15379 15380
mp 7530 15370 15381
mp 1982 15382 2568
intro 15383
intro 15384
gen 15385
gen 15386
mp 15325 2568 15387
mp 3114 15388 2568
intro 15389
mp 15327 15332 15390
intro 15391
mp 15330 15331 15392
intro 15393
mp 15293 15294 15394
intro 15395
mp 14904 2568 15396
* 2450 17
s 15398
= 1467 15399
imp 15400 89
all 15401
imp 15402 89
* 1 15399
+ 15404 1465
= 127 15405
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 15403 15410
imp 15411 89
= 697 15399
imp 15413 89
all 15414
imp 15415 89
+ 15404 142
= 127 15417
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
imp 15416 15422
imp 15423 89
* 2877 127
s 15425
= 4471 15426
imp 15427 89
all 15428
imp 15429 89
* 1 15426
+ 15431 698
= 142 15432
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
imp 15430 15437
imp 15438 89
= 7 15426
imp 15440 89
all 15441
imp 15442 89
+ 15431 5
= 142 15444
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 15443 15449
imp 15450 89
imp 15451 9545
imp 15439 15452
* 2694 142
s 15454
= 184 15455
imp 15456 89
all 15457
imp 15458 89
* 1 15455
+ 15460 17
= 698 15461
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 15459 15466
imp 15467 89
= 7 15455
imp 15469 89
all 15470
imp 15471 89
+ 15460 5
= 698 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 15472 15478
imp 15479 89
imp 15480 119
imp 15468 15481
all 15482
imp 8442 119
imp 3329 15484
all 15485
all 15486
= 1531 1431
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 1430 15492
imp 15493 89
imp 15494 119
imp 3241 15495
all 15496
all 15497
all 15498
spec 1444 17 2568
spec 15499 5 15500
spec 15487 696 15501
spec 15483 127 15502
spec 15453 10246 15503
mp 15424 15504 2568
= 4471 699
imp 15506 89
all 15507
imp 15508 89
= 4619 1526
imp 15510 89
all 15511
imp 15512 89
* 1526 127
s 15514
= 7 15515
imp 15516 89
all 15517
imp 15518 89
* 1 15515
+ 15520 5
= 142 15521
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 15519 15526
imp 15527 89
= 1534 15426
imp 15529 89
all 15530
imp 15531 89
+ 15431 1532
= 142 15533
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 15532 15538
imp 15539 89
imp 15528 15540
imp 15513 15541
imp 7530 15322
all 15543
spec 15544 142 2568
spec 15542 1 15545
spec 107 696 2568
mp 15509 15546 15547
mp 3114 15548 2568
mp 15412 15505 15549
mp 15246 15397 15550
intro 15551
mp 15249 15260 15552
intro 15553
mp 15259 2568 15554
intro 15555
gen 15556
mp 3116 3130 15557
intro 15558
dne 15559
intro 15560
mp 1568 2568 5069
intro 15562
dne 15563
mp 1566 15561 15564
intro 15565
mp 1550 2568 2568
intro 15567
intro 15568
mp 1568 2568 15569
intro 15570
dne 15571
mp 1550 15566 15572
intro 15573
mp 1569 2568 2568
intro 15575
intro 15576
mp 1571 2568 15577
intro 15578
dne 15579
mp 1569 15574 15580
intro 15581
mp 1571 2568 8387
intro 15583
dne 15584
mp 1460 15582 15585
intro 15586
mp 1572 15587 2568
mp 15252 2568 15588
intro 15589
gen 15590
mp 1574 2568 15591
intro 15592
dne 15593
mp 15245 2568 15594
intro 15595
gen 15596
mp 1577 2568 15597
intro 15598
dne 15599
intro 15600
gen 15601
gen 15602
gen 15603
mp 1641 15244 15604
intro 15605
imp 1406 89
all 15607
+ 1799 5
= 15609 17
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 1430 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
* 208 5
spec 648 15620 2568
spec 15619 17 15621
imp 1438 89
all 15623
imp 15624 89
spec 15623 1 2568
= 15609 698
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
imp 1430 15631
imp 15632 89
imp 15633 1438
* 1733 1
+ 15635 5
= 15636 963
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 7601 15641
imp 15642 89
imp 15643 7610
all 15644
= 1399 1531
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 1388 15650
imp 15651 89
= 1531 1390
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
imp 1388 15657
imp 15658 89
imp 15652 15659
all 15660
all 15661
spec 1518 127 2568
spec 15662 17 15663
spec 15645 5 15664
spec 15634 1 15665
mp 1406 15666 2568
mp 1397 15626 15667
intro 15668
mp 15625 2568 15669
intro 15670
gen 15671
mp 15608 15622 15672
intro 15673
dne 15674
gen 15675
gen 15676
gen 15677
mp 1525 15606 15678
intro 15679
mp 1388 2568 2568
intro 15681
intro 15682
mp 1405 2568 15683
intro 15684
dne 15685
mp 1388 2568 15686
mp 1403 2568 2568
intro 15688
intro 15689
mp 1405 2568 15690
intro 15691
dne 15692
spec 1421 1 2568
= 698 1
+ 9824 17
= 15696 42
= 1799 1418
spec 66 1384 2568
spec 15698 1 15699
refl 1399
law 15701
subst 15697 1398 1389 15700 15702
= 1 15696
subst 15704 1399 142 2568 15702
subst 15695 1399 1390 15703 15705
mp 1391 15694 15706
intro 15707
mp 1423 2568 15708
intro 15709
gen 15710
mp 1402 15693 15711
intro 15712
dne 15713
mp 1394 15687 15714
intro 15715
intro 15716
gen 15717
gen 15718
gen 15719
gen 15720
mp 1519 15680 15721
intro 15722
= 697 3288
imp 15724 89
all 15725
imp 15726 89
+ 3293 142
= 127 15728
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
imp 15727 15733
imp 15734 89
imp 3872 4537
imp 15735 15736
= 184 5679
imp 15738 89
all 15739
imp 15740 89
+ 7803 17
= 142 15742
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
imp 15741 15747
imp 15748 89
= 7 5679
imp 15750 89
all 15751
imp 15752 89
+ 7803 5
= 142 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15753 15759
imp 15760 89
imp 15761 119
imp 15749 15762
all 15763
= 963 1431
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
imp 1430 15769
imp 15770 89
imp 15771 119
imp 3781 15772
all 15773
all 15774
all 15775
spec 1444 5 2568
spec 15776 1 15777
spec 1442 0 15778
spec 15764 17 15779
spec 15737 51 15780
mp 1499 15781 2568
mp 1460 15782 2568
intro 15783
mp 1499 2568 2568
intro 15785
intro 15786
mp 1501 2568 15787
intro 15788
dne 15789
mp 1499 15784 15790
intro 15791
mp 1487 2568 2568
intro 15793
intro 15794
mp 1501 2568 15795
intro 15796
dne 15797
mp 1487 15792 15798
intro 15799
mp 1502 2568 2568
intro 15801
intro 15802
mp 1504 2568 15803
intro 15804
dne 15805
mp 1502 15800 15806
intro 15807
mp 1504 2568 8387
intro 15809
dne 15810
mp 1460 15808 15811
intro 15812
mp 1505 15813 2568
mp 371 2568 15814
intro 15815
gen 15816
mp 1507 2568 15817
intro 15818
dne 15819
mp 421 2568 15820
intro 15821
gen 15822
mp 1510 2568 15823
intro 15824
dne 15825
intro 15826
gen 15827
gen 15828
mp 1514 15723 15829
intro 15830
+ 1799 17
= 15832 698
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 1417 15837
imp 15838 89
+ 9983 127
= 15840 963
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 9805 15845
imp 15846 89
+ 9983 5
= 15848 963
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 4277 15853
imp 15854 89
imp 15855 740
imp 15847 15856
+ 9995 17
= 15858 1531
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
imp 9199 15863
imp 15864 89
= 7 9195
imp 15866 89
all 15867
imp 15868 89
+ 9995 5
= 15870 1531
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 15869 15875
imp 15876 89
imp 15877 119
imp 15865 15878
all 15879
= 1362 1583
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 1361 15885
imp 15886 89
= 637 1583
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 635 15892
imp 15893 89
imp 15894 119
imp 15887 15895
all 15896
all 15897
spec 1381 142 2568
spec 15898 1383 15899
spec 15880 5 15900
spec 15857 1 15901
imp 4286 15855
+ 10017 5
= 15904 1531
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
imp 1834 15909
imp 15910 89
imp 1843 15911
all 15912
= 1583 1390
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
imp 1388 15918
imp 15919 89
= 1399 1583
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
imp 1388 15925
imp 15926 89
imp 15920 15927
all 15928
all 15929
spec 1410 142 2568
spec 15930 127 15931
spec 15913 17 15932
spec 15903 5 15933
mp 1426 15934 2568
mp 15839 15902 15935
spec 15903 1 15933
mp 1438 15937 2568
mp 15633 15936 15938
intro 15939
intro 15940
gen 15941
gen 15942
gen 15943
gen 15944
gen 15945
mp 1445 15831 15946
intro 15947
mp 1396 2568 15683
intro 15949
dne 15950
mp 1388 2568 15951
spec 15834 1 2568
= 15696 1
subst 15954 1390 142 9748 15703
mp 1400 15953 15955
intro 15956
mp 15836 2568 15957
intro 15958
gen 15959
mp 1393 9738 15960
intro 15961
dne 15962
mp 1403 15952 15963
intro 15964
intro 15965
gen 15966
gen 15967
gen 15968
gen 15969
mp 1411 15948 15970
intro 15971
imp 709 89
all 15973
+ 704 17
= 705 15975
= 6124 3645
= 142 127
imp 15977 15978
= 10583 13
= 698 5
imp 15980 15981
all 15982
spec 46 127 2568
spec 15983 17 15984
spec 15979 704 15985
+ 3100 142
= 15987 1
+ 13098 127
+ 3100 127
= 15989 15990
imp 1691 740
imp 136 15992
spec 229 5 2568
spec 15993 1 15994
= 719 699
imp 15996 89
all 15997
imp 15998 89
= 697 1526
imp 16000 89
all 16001
imp 16002 89
+ 1603 127
= 16004 963
+ 13098 142
= 16006 963
imp 16007 219
imp 16005 16008
imp 16003 16009
= 4471 2392
imp 16011 89
all 16012
imp 16013 89
+ 2837 142
= 16015 1531
* 1526 1
+ 16017 698
= 16018 1531
imp 16019 219
imp 16016 16020
imp 16014 16021
all 16022
= 4619 2437
imp 16024 89
all 16025
imp 16026 89
+ 3020 698
= 16028 1583
* 2392 1
+ 16030 17
= 16031 1583
imp 16032 219
imp 16029 16033
imp 16027 16034
all 16035
all 16036
= 697 2867
imp 16038 89
all 16039
imp 16040 89
+ 3140 127
= 16042 1962
* 2437 1
+ 16044 17
= 16045 1962
imp 16046 219
imp 16043 16047
imp 16041 16048
all 16049
all 16050
all 16051
= 705 3011
= 708 3011
imp 16054 219
imp 16053 16055
imp 703 16056
all 16057
all 16058
all 16059
all 16060
spec 717 698 2568
spec 16061 142 16062
spec 16052 17 16063
spec 16037 127 16064
spec 16023 1 16065
spec 16010 5 16066
mp 15999 16067 2568
mp 709 16068 2568
mp 706 16069 2568
mp 123 15995 16070
= 4471 1526
imp 16072 89
all 16073
imp 16074 89
= 15987 963
= 15989 963
imp 16077 1691
imp 16076 16078
imp 16075 16079
= 4619 2392
imp 16081 89
all 16082
imp 16083 89
+ 2837 698
= 16085 1531
+ 16017 142
= 16087 1531
imp 16088 219
imp 16086 16089
imp 16084 16090
all 16091
= 4632 2437
imp 16093 89
all 16094
imp 16095 89
+ 3020 963
= 16097 1583
imp 16098 16033
imp 16096 16099
all 16100
all 16101
spec 16052 127 16063
spec 16102 17 16103
spec 16092 5 16104
spec 16080 1 16105
mp 703 16106 2568
mp 706 16107 2568
mp 709 16108 2568
mp 219 16071 16109
subst 765 5 1 16110 6992
subst 424 1 5 16111 6347
refl 15975
law 16113
subst 15991 5 1 16112 16114
= 1 16004
refl 708
law 16117
subst 16116 708 698 2568 16118
subst 4660 708 15975 16115 16119
subst 15988 698 15975 16120 2568
mp 15976 15986 16121
mp 1303 2568 16122
intro 16123
gen 16124
mp 15974 2568 16125
intro 16126
dne 16127
mp 37 2568 16128
intro 16129
gen 16130
mp 1365 2568 16131
intro 16132
dne 16133
intro 16134
mp 1373 2568 2568
intro 16136
intro 16137
mp 1375 2568 16138
intro 16139
dne 16140
mp 1373 16135 16141
intro 16142
mp 635 2568 2568
intro 16144
intro 16145
mp 1375 2568 16146
intro 16147
dne 16148
mp 635 16143 16149
intro 16150
mp 1376 16151 2568
intro 16152
mp 1366 2568 2568
intro 16154
intro 16155
mp 1368 2568 16156
intro 16157
dne 16158
mp 1366 16153 16159
intro 16160
mp 1361 2568 2568
intro 16162
intro 16163
mp 1368 2568 16164
intro 16165
dne 16166
mp 1361 16161 16167
intro 16168
mp 1369 16169 2568
intro 16170
intro 16171
gen 16172
gen 16173
gen 16174
gen 16175
mp 1382 15972 16176
intro 16177
imp 1104 293
spec 1030 17 2568
spec 16179 5 16180
mp 1352 16181 2568
= 69 127
= 664 1
= 664 506
imp 1206 547
+ 724 1
= 16187 698
imp 16188 89
imp 733 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 1212 16194
imp 16195 89
imp 16186 16196
imp 16197 89
imp 6750 740
imp 16198 16199
imp 927 461
= 6544 963
imp 16202 89
imp 10156 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 933 16208
imp 16209 89
imp 16201 16210
imp 16211 89
imp 927 206
+ 797 1
= 16214 963
imp 16215 89
imp 10156 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 933 16221
imp 16222 89
imp 16213 16223
imp 16224 89
imp 16225 119
imp 16212 16226
all 16227
= 665 1531
imp 16229 89
imp 663 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 553 16235
imp 16236 89
imp 659 16237
imp 16238 89
= 1327 1531
imp 16240 89
imp 663 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 553 16246
imp 16247 89
imp 1326 16248
imp 16249 89
imp 16250 119
imp 16239 16251
all 16252
all 16253
spec 1343 127 2568
spec 16254 17 16255
spec 16228 5 16256
spec 16200 1 16257
mp 676 16258 2568
imp 553 1308
imp 16260 89
imp 1206 461
= 162 698
imp 16263 89
imp 733 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 1212 16269
imp 16270 89
imp 16262 16271
imp 16272 89
imp 1331 16273
imp 738 16212
all 16275
imp 6781 16239
all 16277
all 16278
spec 680 127 2568
spec 16279 17 16280
spec 16276 1 16281
spec 16274 0 16282
imp 6275 470
spec 1346 127 2568
spec 16284 17 16285
mp 6724 16286 2568
mp 553 2568 16287
+ 163 0
= 16289 1
= 1 163
refl 70
law 16292
subst 16291 70 6121 12448 16293
= 16289 5322
refl 1306
law 16296
subst 16295 70 6121 12448 16297
subst 16290 12539 6121 12543 16298
subst 16290 6121 70 16294 16299
subst 16290 70 127 2568 16300
mp 1307 16288 16301
intro 16302
mp 16261 16283 16303
mp 1338 16259 16304
subst 16185 5 1 16305 5850
subst 16184 70 127 2568 16306
mp 16183 2568 16307
intro 16308
gen 16309
mp 284 16182 16310
intro 16311
dne 16312
intro 16313
intro 16314
gen 16315
gen 16316
gen 16317
mp 1357 16178 16318
intro 16319
spec 5818 1 5823
mp 390 16321 5833
mp 422 6678 2568
mp 528 16323 6371
intro 16324
dne 16325
mp 240 16322 16326
mp 470 2568 16327
intro 16328
mp 533 2568 2568
intro 16330
intro 16331
mp 536 2568 16332
intro 16333
dne 16334
mp 421 16335 2568
subst 424 1 51 16336 6347
spec 269 0 2568
subst 470 51 1 16337 16338
mp 470 2568 16339
intro 16340
mp 422 16329 16341
intro 16342
dne 16343
intro 16344
gen 16345
gen 16346
mp 1347 16320 16347
intro 16348
imp 547 89
mp 673 2568 2568
intro 16351
intro 16352
mp 675 2568 16353
intro 16354
dne 16355
imp 1304 89
= 2 127
imp 16358 89
all 16359
imp 16360 89
spec 7087 17 7088
spec 112 17 2568
mp 16361 16362 16363
subst 206 0 17 2568 7122
mp 547 2568 16365
intro 16366
mp 16357 16364 16367
mp 553 16356 16368
mp 16270 2568 2568
intro 16370
intro 16371
mp 16272 2568 16372
intro 16373
dne 16374
= 0 127
imp 16376 89
= 2 142
imp 16378 89
all 16379
imp 16380 89
spec 7087 127 7088
spec 112 127 2568
mp 16381 16382 16383
subst 206 0 127 2568 7122
mp 1206 2568 16385
intro 16386
mp 16377 16384 16387
mp 1212 16375 16388
imp 1303 202
+ 724 5
= 16391 698
imp 16392 89
imp 937 16393
imp 16394 89
= 719 963
imp 16396 89
all 16397
imp 16398 89
* 698 142
+ 16400 17
= 16401 963
imp 16402 89
imp 16399 16403
imp 16404 89
= 6035 963
imp 16406 89
imp 10156 16407
imp 16408 89
imp 15978 741
imp 16410 89
imp 16409 16411
imp 16405 16412
= 697 1531
imp 16414 89
all 16415
imp 16416 89
* 963 698
+ 16418 127
= 16419 1531
imp 16420 89
imp 16417 16421
imp 16422 89
= 7 1531
imp 16424 89
all 16425
imp 16426 89
+ 964 1
= 16428 1531
imp 16429 89
imp 16427 16430
imp 16431 89
imp 15981 4538
imp 16433 89
imp 16432 16434
imp 16423 16435
all 16436
* 1531 963
+ 16438 17
= 16439 1583
imp 16440 89
imp 8934 16441
imp 16442 89
= 7 1583
imp 16444 89
all 16445
imp 16446 89
* 1531 5
+ 16448 1
= 16449 1583
imp 16450 89
imp 16447 16451
imp 16452 89
= 963 5
imp 16454 741
imp 16455 89
imp 16453 16456
imp 16443 16457
all 16458
all 16459
* 1583 127
+ 16461 17
= 16462 1962
imp 16463 89
imp 7901 16464
imp 16465 89
= 7 1962
imp 16467 89
all 16468
imp 16469 89
+ 13504 1
= 16471 1962
imp 16472 89
imp 16470 16473
imp 16474 89
imp 16475 743
imp 16466 16476
all 16477
all 16478
all 16479
= 725 3011
imp 16481 89
imp 723 16482
imp 16483 89
= 734 3011
imp 16485 89
imp 733 16486
imp 16487 89
imp 16488 743
imp 16484 16489
all 16490
all 16491
all 16492
all 16493
spec 750 698 2568
spec 16494 142 16495
spec 16480 127 16496
spec 16460 5 16497
spec 16437 17 16498
spec 16413 1 16499
mp 16395 16500 2568
mp 16266 16501 2568
mp 1303 2568 2568
intro 16503
intro 16504
mp 16390 16502 16505
intro 16506
dne 16507
intro 16508
mp 16263 2568 2568
intro 16510
intro 16511
mp 16265 2568 16512
intro 16513
dne 16514
mp 16263 16509 16515
intro 16516
mp 733 2568 2568
intro 16518
intro 16519
mp 16265 2568 16520
intro 16521
dne 16522
mp 733 16517 16523
intro 16524
mp 16266 16525 2568
mp 1303 2568 16526
intro 16527
gen 16528
mp 16268 16389 16529
intro 16530
dne 16531
intro 16532
mp 666 2568 2568
intro 16534
intro 16535
mp 668 2568 16536
intro 16537
dne 16538
mp 666 16533 16539
intro 16540
mp 663 2568 2568
intro 16542
intro 16543
mp 668 2568 16544
intro 16545
dne 16546
mp 663 16541 16547
intro 16548
mp 669 16549 2568
mp 37 2568 16550
intro 16551
gen 16552
mp 671 16369 16553
intro 16554
dne 16555
mp 119 2568 16556
intro 16557
mp 1326 2568 2568
intro 16559
intro 16560
mp 1337 2568 16561
intro 16562
dne 16563
mp 547 16564 2568
subst 424 1 0 16565 6347
mp 659 2568 2568
intro 16567
intro 16568
mp 675 2568 16569
intro 16570
dne 16571
mp 547 16572 2568
subst 740 0 1 16566 16573
mp 119 2568 16574
intro 16575
mp 16350 16558 16576
intro 16577
dne 16578
intro 16579
intro 16580
gen 16581
gen 16582
gen 16583
gen 16584
mp 1344 16349 16585
intro 16586
imp 1104 1691
spec 7075 5 7076
= 236 378
imp 16590 89
all 16591
imp 16592 89
imp 1052 240
imp 16593 16594
spec 6450 378 6451
spec 16595 5 16596
spec 117 235 2568
mp 16593 16597 16598
mp 383 16599 2568
mp 281 16589 16600
= 0 0
imp 16602 285
imp 285 16602
imp 16604 89
imp 16603 16605
imp 206 6303
imp 6303 206
imp 16608 89
imp 16607 16609
imp 16610 89
imp 565 16611
imp 461 1207
= 767 698
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
imp 248 16618
imp 16619 89
imp 686 16620
imp 16621 89
imp 16613 16622
imp 16623 89
imp 206 1160
imp 1160 206
imp 16626 89
imp 16625 16627
imp 16628 89
imp 16624 16629
all 16630
spec 1027 17 2568
spec 16631 5 16632
spec 16612 0 16633
mp 1317 16634 2568
mp 16603 2568 2568
intro 16636
intro 16637
mp 16606 16635 16638
intro 16639
dne 16640
mp 16602 16641 7122
mp 285 16601 16642
spec 16588 1 16643
mp 377 16644 2568
mp 219 6641 16645
mp 123 16646 2568
intro 16647
mp 123 16648 6601
intro 16649
mp 402 16650 6609
intro 16651
mp 404 16652 6617
intro 16653
mp 383 16654 6625
intro 16655
mp 407 16656 2568
intro 16657
intro 16658
intro 16659
intro 16660
gen 16661
gen 16662
gen 16663
gen 16664
mp 1325 16587 16665
intro 16666
imp 5659 89
imp 16668 1691
spec 276 5 2568
spec 16669 1 16670
mp 313 2568 2568
intro 16672
intro 16673
mp 315 2568 16674
intro 16675
dne 16676
mp 310 2568 2568
intro 16678
intro 16679
mp 312 16677 16680
intro 16681
dne 16682
spec 309 5 16683
mp 281 16684 2568
mp 201 16685 2568
mp 285 16686 2568
intro 16687
mp 316 16688 6335
intro 16689
mp 274 16671 16690
mp 219 2568 16691
intro 16692
spec 5818 5 5823
spec 117 51 2568
mp 390 16694 16695
mp 281 16696 2568
subst 1691 51 1 6348 16697
mp 219 2568 16698
intro 16699
mp 373 16693 16700
intro 16701
dne 16702
intro 16703
gen 16704
intro 16705
intro 16706
gen 16707
gen 16708
mp 1302 16667 16709
intro 16710
imp 1104 368
= 322 127
imp 16713 89
all 16714
imp 16715 89
all 16712
imp 16717 16716
imp 16716 16717
imp 16719 89
imp 16718 16720
spec 1275 17 2568
mp 16719 2568 2568
intro 16723
intro 16724
mp 16721 16722 16725
intro 16726
dne 16727
= 322 17
imp 16729 89
all 16730
imp 16731 89
imp 16602 16732
imp 16732 16602
imp 16734 89
imp 16733 16735
imp 384 765
+ 322 5
= 16738 127
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
imp 334 16743
imp 16744 89
imp 390 16745
imp 16746 89
imp 16737 16747
imp 16748 89
imp 206 16716
imp 16716 206
imp 16751 89
imp 16750 16752
imp 16753 89
imp 16749 16754
imp 461 548
= 767 142
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 248 16761
imp 16762 89
imp 686 16763
imp 16764 89
imp 16756 16765
imp 16766 89
imp 206 6246
imp 6246 206
imp 16769 89
imp 16768 16770
imp 16771 89
imp 16767 16772
all 16773
spec 1027 5 2568
spec 16774 235 16775
spec 16755 0 16776
mp 1290 16777 2568
mp 16733 2568 2568
intro 16779
intro 16780
mp 16736 16778 16781
intro 16782
dne 16783
mp 16602 16784 7122
subst 326 5 17 2655 16785
mp 16716 16728 16786
spec 16712 1 16787
mp 377 16788 2568
intro 16789
intro 16790
intro 16791
gen 16792
gen 16793
gen 16794
mp 1296 16711 16795
intro 16796
spec 1291 1 2568
mp 537 16798 2568
subst 307 1 235 16799 6671
mp 16732 2568 16800
intro 16801
gen 16802
mp 1260 6382 16803
intro 16804
dne 16805
intro 16806
mp 1271 2568 16807
imp 334 520
imp 240 16809
all 16810
imp 16811 89
imp 16732 16812
imp 16813 89
imp 16814 89
imp 330 16815
imp 16816 89
imp 1100 119
imp 6255 16818
all 16819
spec 320 5 2568
spec 16820 1 16821
spec 318 235 16822
= 235 51
spec 107 235 2568
subst 240 235 51 2568 16825
mp 2225 6387 16826
intro 16827
= 322 51
imp 16829 89
all 16830
imp 16831 89
spec 1267 235 2568
subst 326 5 51 2568 2568
mp 16832 16833 16834
mp 16824 16828 16835
intro 16836
mp 422 6678 16837
mp 529 16823 16838
spec 349 5 2568
mp 16732 16840 2568
mp 16817 16839 16841
intro 16842
gen 16843
intro 16844
mp 1272 16808 16845
intro 16846
gen 16847
mp 1276 16797 16848
intro 16849
spec 1265 1 2568
spec 1264 51 16851
mp 244 16852 2568
spec 97 1 2568
mp 97 16853 16854
intro 16855
gen 16856
mp 1268 16850 16857
intro 16858
imp 207 136
imp 514 16860
spec 480 5 2568
spec 16861 1 16862
mp 420 16863 2568
mp 207 16864 2568
mp 123 15995 16865
spec 480 1 2568
spec 479 5 16867
mp 338 16868 2568
mp 462 16869 2568
mp 219 16866 16870
mp 119 2568 16871
intro 16872
subst 765 5 0 2568 6992
subst 119 0 5 16874 2568
intro 16875
= 48 17
imp 16877 89
all 16878
imp 16879 89
spec 459 5 2568
subst 307 1 0 2568 2568
mp 16880 16881 16882
mp 461 16876 16883
subst 424 1 5 16884 6347
mp 119 2568 16885
intro 16886
mp 207 16873 16887
intro 16888
dne 16889
mp 119 2568 16890
intro 16891
subst 424 1 0 2568 6347
subst 740 0 1 16893 2568
intro 16894
spec 459 1 2568
subst 338 5 0 2568 2568
mp 458 16896 16897
mp 206 16895 16898
mp 119 2568 16899
intro 16900
mp 462 16892 16901
intro 16902
dne 16903
intro 16904
intro 16905
gen 16906
gen 16907
mp 1266 16859 16908
intro 16909
spec 1257 1 2568
spec 1256 1 16911
mp 206 2568 7123
intro 16913
mp 7085 7091 16914
mp 470 7083 16915
mp 232 2568 7170
intro 16917
mp 7079 16916 16918
mp 240 16912 16919
spec 92 1 2568
mp 92 16920 16921
imp 377 89
all 16923
imp 16924 89
spec 16923 1 2568
mp 421 2568 2568
intro 16927
dne 16928
intro 16929
mp 533 2568 16930
intro 2568
mp 534 16931 16932
intro 16933
mp 537 16926 16934
intro 16935
mp 16925 2568 16936
intro 16937
gen 16938
mp 1246 16922 16939
intro 16940
dne 16941
mp 1261 2568 16942
intro 16943
spec 1256 235 16911
mp 330 16945 16825
* 235 0
= 16947 0
= 322 0
imp 16949 89
spec 16950 0 2568
= 16947 1
* 5279 0
mul0 5279
law 16954
* 1 0
= 16947 16956
refl 16947
law 16958
subst 16957 235 5279 5299 16959
subst 16952 16953 0 16955 16960
mp 16948 16951 16961
intro 16962
subst 326 0 1 16893 16963
mp 326 16946 16964
mp 1246 16965 16939
intro 16966
dne 16967
mp 1261 2568 16968
intro 16969
mp 207 16944 16970
intro 16971
dne 16972
mp 1261 2568 16973
intro 16974
imp 232 231
= 7 51
imp 16977 89
all 16978
imp 16979 89
imp 16980 339
imp 240 16981
all 16982
imp 16983 89
imp 97 16984
imp 16985 89
imp 16986 89
imp 2225 16987
imp 16988 89
imp 423 16989
imp 16990 89
imp 16976 16991
imp 16992 89
spec 1259 51 2568
intro 7152
mp 16976 2568 16995
mp 232 2568 2568
intro 16997
dne 16998
intro 16999
mp 16990 16996 17000
intro 17001
mp 16993 16994 17002
intro 17003
mp 1261 2568 17004
intro 17005
mp 423 16975 17006
intro 17007
dne 17008
gen 17009
mp 1262 16910 17010
intro 17011
= 7 6
imp 17013 89
all 17014
imp 17015 89
= 7 183
imp 17017 89
all 17018
imp 17019 89
imp 17020 520
imp 240 17021
imp 1254 89
spec 1250 5 2568
mp 17023 17024 2568
spec 310 208 17025
spec 17022 1 17026
mp 240 17027 2568
spec 107 208 2568
mp 17016 17028 17029
mp 338 17030 2568
intro 17031
dne 17032
intro 17033
intro 17034
gen 17035
gen 17036
mp 1258 17012 17037
intro 17038
all 17022
imp 523 17040
all 17041
imp 11963 339
imp 240 17043
all 17044
ind 523
intro 11999
intro 17047
gen 17048
mp 17045 17046 17049
imp 1100 89
all 17051
imp 17052 89
spec 17051 5 2568
spec 1064 5 12218
mp 17020 17055 2568
mp 219 6641 17056
mp 482 6665 2568
mp 123 17057 17058
subst 240 1 5 17059 2568
mp 281 2568 17060
subst 293 1 5 17059 2568
mp 285 2568 17062
mp 297 17063 2568
intro 17064
mp 300 17061 17065
intro 17066
mp 303 17054 17067
intro 17068
mp 17053 2568 17069
mp 89 2568 17070
intro 17071
spec 296 1 2568
mp 240 17073 2568
mp 248 17074 2568
mp 307 17075 2568
mp 89 2568 17076
intro 17077
mp 482 17072 17078
intro 17079
dne 17080
intro 17081
intro 17082
intro 17083
gen 17084
intro 17085
gen 17086
mp 17042 17050 17087
intro 17088
gen 17089
mp 1251 17039 17090
intro 17091
spec 263 1 2568
imp 232 421
imp 289 339
imp 240 17095
all 17096
imp 17097 89
imp 420 17098
imp 17099 89
imp 17100 89
imp 281 17101
imp 17102 89
imp 423 17103
imp 17104 89
imp 17094 17105
imp 17106 89
subst 17107 5 51 2568 2568
mp 262 17093 17108
intro 17109
intro 17110
gen 17111
gen 17112
mp 1244 17092 17113
intro 17114
imp 928 89
+ 142 235
= 17117 127
imp 6753 232
imp 248 6764
imp 240 17120
all 17121
imp 17122 89
imp 1164 17123
imp 17124 89
imp 17125 89
imp 240 17126
imp 17127 89
imp 6755 17128
imp 17129 89
imp 17119 17130
imp 17131 89
= 379 698
imp 17133 89
all 17134
imp 17135 89
= 51 142
imp 384 17137
= 391 698
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 330 17143
imp 17144 89
imp 390 17145
imp 17146 89
imp 17138 17147
imp 17148 89
imp 8616 89
imp 17149 17150
imp 17151 89
imp 17152 89
imp 17136 17153
imp 17154 89
imp 1195 14504
imp 17156 89
imp 17157 89
imp 1182 17158
imp 17159 89
imp 12178 17160
imp 17155 17161
imp 17132 17162
imp 17118 17163
+ 698 235
= 17165 5
= 963 51
imp 17167 232
imp 17167 89
imp 12069 89
imp 248 17170
imp 240 17171
all 17172
imp 17173 89
imp 6763 17174
imp 17175 89
imp 17176 89
imp 240 17177
imp 17178 89
imp 17169 17179
imp 17180 89
imp 17168 17181
imp 17182 89
= 379 963
imp 17184 89
all 17185
imp 17186 89
= 51 698
imp 384 17188
= 391 963
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
imp 330 17194
imp 17195 89
imp 390 17196
imp 17197 89
imp 17189 17198
imp 17199 89
imp 8623 89
imp 17200 17201
imp 17202 89
imp 17203 89
imp 17187 17204
imp 17205 89
imp 9745 89
imp 17207 407
imp 17206 17208
imp 17183 17209
imp 17166 17210
all 17211
= 1531 51
imp 17213 232
imp 17213 89
= 59 1962
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 248 17220
imp 240 17221
all 17222
imp 17223 89
imp 12069 17224
imp 17225 89
imp 17226 89
imp 240 17227
imp 17228 89
imp 17215 17229
imp 17230 89
imp 17214 17231
imp 17232 89
imp 17233 1130
imp 1083 17234
all 17235
all 17236
spec 1135 142 2568
spec 17237 127 17238
spec 17212 17 17239
spec 17164 5 17240
mp 1153 17241 2568
mp 1178 17242 2568
mp 1205 17243 2568
imp 206 6729
imp 6729 206
imp 17246 89
imp 17245 17247
imp 927 9745
= 951 963
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
imp 733 17254
imp 17255 89
imp 933 17256
imp 17257 89
imp 17249 17258
imp 17259 89
= 800 963
imp 17261 89
all 17262
imp 17263 89
imp 206 17264
imp 17264 206
imp 17266 89
imp 17265 17267
imp 17268 89
imp 17260 17269
imp 461 9652
= 767 1531
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
imp 248 17276
imp 17277 89
imp 686 17278
imp 17279 89
imp 17271 17280
imp 17281 89
= 70 1531
imp 17283 89
all 17284
imp 17285 89
imp 206 17286
imp 17286 206
imp 17288 89
imp 17287 17289
imp 17290 89
imp 17282 17291
all 17292
spec 1027 142 2568
spec 17293 127 17294
spec 17270 1 17295
mp 1224 17296 2568
mp 17246 2568 2568
intro 17298
intro 17299
mp 17248 17297 17300
intro 17301
dne 17302
imp 17132 1164
spec 1030 142 2568
spec 17304 5 17305
mp 1178 17306 2568
subst 1164 5 127 2568 17307
mp 6729 17303 17308
mp 206 2568 17309
intro 17310
mp 17116 17244 17311
intro 17312
intro 17313
intro 17314
intro 17315
intro 17316
gen 17317
gen 17318
gen 17319
gen 17320
gen 17321
mp 1240 17115 17322
intro 17323
imp 548 89
imp 17325 1127
imp 17160 17326
imp 6275 17327
imp 1153 17328
= 17117 5
imp 12178 407
imp 17155 17331
imp 17132 17332
imp 17330 17333
all 17334
imp 17183 1130
imp 1083 17336
all 17337
all 17338
spec 1135 127 2568
spec 17339 17 17340
spec 17335 5 17341
spec 17329 1 17342
mp 1083 17343 2568
mp 1104 17344 2568
mp 1127 17345 2568
imp 6275 430
spec 540 127 2568
imp 240 7079
spec 204 51 2568
spec 17349 127 17350
imp 17160 6575
imp 6275 17352
= 236 963
imp 17354 89
all 17355
imp 17356 89
imp 407 17357
imp 17132 17358
all 17359
spec 415 127 2568
spec 17360 17 17361
spec 17353 1 17362
mp 1104 17363 2568
mp 1127 17364 2568
mp 5667 17351 17365
refl 127
law 17367
subst 1207 127 51 2568 17368
mp 1183 17366 17369
intro 17370
mp 1086 17348 17371
spec 17347 1 17372
mp 1104 17373 2568
subst 430 1 17 2568 17374
mp 1142 2568 17375
intro 17376
mp 1128 17346 17377
intro 17378
intro 17379
intro 17380
intro 17381
gen 17382
gen 17383
gen 17384
gen 17385
mp 1151 17324 17386
intro 17387
imp 384 7078
= 391 5
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
imp 330 17394
imp 17395 89
imp 390 17396
imp 17397 89
imp 17389 17398
imp 17399 89
imp 219 89
imp 17400 17401
imp 17402 89
imp 17403 89
imp 1052 17404
imp 17405 89
= 51 1082
imp 384 17407
= 391 1152
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 330 17413
imp 17414 89
imp 390 17415
imp 17416 89
imp 17408 17417
imp 17418 89
+ 1152 1
= 17420 5
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
imp 17419 17425
imp 17426 89
= 379 1152
imp 17428 89
all 17429
imp 17430 89
= 128 1152
imp 17432 89
all 17433
imp 17434 89
imp 1876 1052
imp 1182 17436
imp 123 1052
imp 383 17438
all 17439
spec 140 378 2568
spec 17440 17 17441
spec 17437 1082 17442
mp 1108 17443 2568
= 1082 1082
spec 17433 235 2568
refl 1082
law 17447
mp 17445 17446 17448
intro 17449
mp 17435 17444 17450
mp 17431 2568 17451
imp 384 206
+ 2078 1
= 17454 142
imp 17455 89
imp 334 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 390 17461
imp 17462 89
imp 17453 17463
imp 17464 89
imp 17465 89
all 17466
spec 6713 235 6714
= 51 1152
imp 384 17469
= 391 17117
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
imp 330 17475
imp 17476 89
imp 390 17477
imp 17478 89
imp 17470 17479
imp 17480 89
* 235 208
+ 17482 51
= 17483 1152
imp 17484 89
imp 330 17485
imp 17486 89
* 235 6
+ 17488 1
= 17489 17117
imp 17490 89
imp 334 17491
imp 17492 89
= 1 17117
imp 384 17494
= 16738 17165
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
imp 334 17500
imp 17501 89
imp 390 17502
imp 17503 89
imp 17495 17504
imp 17505 89
imp 17493 17506
= 17454 17165
imp 17508 89
imp 334 17509
imp 17510 89
= 1 17165
imp 384 17512
+ 963 235
= 16738 17514
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 334 17519
imp 17520 89
imp 390 17521
imp 17522 89
imp 17513 17523
imp 17524 89
imp 17511 17525
all 17526
= 542 17514
imp 17528 89
imp 289 17529
imp 17530 89
= 1 17514
imp 547 17532
+ 1531 235
= 554 17534
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
imp 289 17539
imp 17540 89
imp 553 17541
imp 17542 89
imp 17533 17543
imp 17544 89
imp 17531 17545
all 17546
all 17547
spec 569 1152 2568
spec 17548 235 17549
spec 17527 208 17550
spec 17507 51 17551
mp 330 2568 16825
+ 17488 51
= 17554 1
+ 391 235
+ 2078 51
+ 17557 235
+ 1 235
= 17558 17559
imp 384 461
+ 3302 1
= 17562 698
imp 17563 89
imp 334 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 390 17569
imp 17570 89
imp 17561 17571
imp 17572 89
imp 384 1207
= 16738 698
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
imp 334 17579
imp 17580 89
imp 390 17581
imp 17582 89
imp 17574 17583
imp 17584 89
imp 17585 17455
imp 17573 17586
= 17562 963
imp 17588 89
imp 334 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 390 17594
imp 17595 89
imp 17561 17596
imp 17597 89
imp 384 9745
= 16738 963
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 334 17604
imp 17605 89
imp 390 17606
imp 17607 89
imp 17599 17608
imp 17609 89
= 17454 698
imp 17610 17611
imp 17598 17612
all 17613
imp 547 9652
= 554 1531
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
imp 289 17620
imp 17621 89
imp 553 17622
imp 17623 89
imp 17615 17624
imp 17625 89
imp 17626 6778
imp 16239 17627
all 17628
all 17629
spec 763 127 2568
spec 17630 235 17631
spec 17614 1 17632
spec 17587 51 17633
mp 17465 17634 2568
mp 1195 17635 2568
refl 17556
law 17637
subst 17560 391 127 17636 17638
+ 1 1
+ 51 17640
+ 51 17641
+ 51 17642
= 1 17558
= 17558 1
+ 17641 5279
+ 5 5
+ 51 17647
+ 17648 5279
= 17649 1
+ 17640 5279
+ 51 17651
+ 17647 5279
+ 51 17653
= 17654 265
= 17653 1
+ 1 5329
+ 5 14146
= 17658 1
+ 1 265
+ 51 17660
+ 5 5331
+ 51 17662
= 17663 265
spec 11850 1 11852
refl 17661
law 17666
subst 17664 17660 17641 17665 17667
spec 11850 265 11852
subst 17659 17661 17642 17668 17669
+ 1 5279
+ 1 17671
+ 5 5279
+ 5 17673
= 17674 8
= 17673 1
spec 11850 51 11852
subst 17676 14383 5329 14388 17677
refl 17672
law 17679
subst 17675 17671 5329 17678 17680
+ 17647 1
+ 5 8
= 17682 17683
spec 22 1 10363
spec 17684 5279 17685
subst 17656 17672 17657 17681 17686
subst 17656 17657 17642 17670 17687
refl 17652
law 17689
subst 17655 17651 17642 17688 17690
+ 17648 1
+ 51 17682
= 17692 17693
spec 5335 17640 5336
spec 17694 5279 17695
subst 17650 17652 17643 17691 17696
+ 17641 235
+ 17648 235
= 17699 17692
refl 17698
law 17701
subst 17700 235 5279 5299 17702
= 17557 1
+ 17640 51
+ 17647 51
= 17706 1
+ 1 5496
+ 5 12925
= 17709 8
refl 17708
law 17711
subst 17710 5496 265 12955 17712
spec 17684 51 17685
subst 17707 17708 17660 17713 17714
subst 17707 17660 17641 17665 17715
= 17557 5496
= 2078 1
* 5279 5
= 17719 1
+ 1446 1446
= 17721 1
+ 1 55
+ 5 1446
= 17724 8
refl 17723
law 17726
subst 17725 55 1 7204 17727
= 17721 14100
refl 5379
law 17730
subst 17729 55 1 7204 17731
subst 17722 17723 17640 17728 17732
spec 5380 1 5386
subst 17720 5379 17640 17733 17734
= 2078 64
refl 322
law 17737
subst 17736 235 5279 5299 17738
subst 17718 5378 17640 17735 17739
refl 391
law 17741
subst 17717 322 17640 17740 17742
subst 17704 17705 17641 17716 17743
subst 17560 391 17641 17744 17638
subst 17645 17698 17646 17703 17745
subst 17645 17646 17643 17697 17746
subst 17644 17556 17643 17747 17638
+ 17642 51
+ 51 17648
+ 17750 51
= 17751 1
+ 17641 51
+ 51 17753
+ 17648 51
+ 51 17755
= 17756 265
= 17755 1
+ 51 17705
+ 51 17706
= 17760 265
refl 17759
law 17762
subst 17761 17705 17641 17716 17763
spec 17694 51 17695
subst 17758 17759 17642 17764 17765
refl 17754
law 17767
subst 17757 17753 17642 17766 17768
+ 17750 1
+ 51 17692
= 17770 17771
spec 5335 17641 5336
spec 17772 51 17773
subst 17752 17754 17643 17769 17774
= 17554 5496
= 17488 1
* 5279 265
* 5279 5331
= 17779 1
+ 265 265
+ 5331 5331
= 17782 1
spec 5334 265 12950
subst 17783 17661 17642 17668 17784
+ 5358 5358
+ 14069 14069
= 17787 1
+ 265 5358
+ 5331 14069
= 17790 5332
refl 17789
law 17792
subst 17791 5358 265 14107 17793
+ 1 14069
= 17787 17795
refl 17786
law 17797
subst 17796 5358 265 14107 17798
subst 17788 17789 17781 17794 17799
spec 5380 265 5386
subst 17780 17786 17781 17800 17801
subst 17780 17781 17642 17785 17802
* 5279 208
* 5279 6
= 17805 5378
refl 17804
law 17807
subst 17806 208 265 12971 17808
= 17488 14121
refl 17482
law 17811
subst 17810 235 5279 5299 17812
subst 17777 17804 17778 17809 17813
subst 17777 17778 17642 17803 17814
refl 17483
law 17816
subst 17776 17482 17642 17815 17817
subst 17555 17749 17643 17775 17818
subst 17555 17643 17556 17748 17819
subst 17555 17556 1152 17639 17820
mp 17484 17553 17821
intro 17822
mp 17487 17552 17823
mp 17481 2568 17824
intro 17825
gen 17826
mp 17467 17468 17827
intro 17828
dne 17829
mp 17419 2568 17830
= 379 235
imp 17832 89
all 17833
imp 17834 89
spec 196 235 2568
= 128 235
imp 17837 89
all 17838
imp 17839 89
spec 17437 235 17442
mp 1108 17841 2568
= 235 1
imp 326 17843
imp 17843 326
imp 17845 89
imp 17844 17846
spec 1080 1 2568
spec 1079 235 17848
mp 430 17849 17374
mp 330 17850 16825
mp 17844 2568 2568
intro 17852
intro 17853
mp 17847 17851 17854
intro 17855
dne 17856
= 17482 5
spec 16730 208 2568
+ 391 51
+ 17557 51
= 17861 1
= 1 696
refl 631
law 17864
subst 17863 631 6094 6145 17865
subst 6130 6094 631 17866 6127
subst 6130 631 5 2568 17867
= 17861 5496
refl 17860
law 17870
subst 17869 391 127 17636 17871
subst 17862 5714 5 17868 17872
= 1 17861
subst 17869 391 17641 17744 17871
subst 17862 17753 17642 17766 17875
subst 17874 17860 17642 17876 17871
subst 17777 17642 17860 17877 17815
subst 17777 17860 5 17873 17878
mp 17858 17859 17879
intro 17880
mp 16732 2568 17881
intro 17882
gen 17883
mp 17467 17468 17884
intro 17885
dne 17886
mp 326 17857 17887
refl 235
law 17889
subst 368 235 1 17888 17890
subst 1876 1 235 17891 2568
mp 17840 17842 17892
mp 17835 17836 17893
intro 17894
imp 14500 5703
imp 4468 17896
spec 229 183 2568
spec 17897 1 17898
spec 4540 1 4541
mp 136 17900 2568
subst 548 17 1 2568 2654
mp 765 2568 17902
intro 17903
mp 741 17901 17904
mp 5659 17899 17905
= 7 2309
imp 17907 89
all 17908
imp 17909 89
spec 1064 183 12218
= 184 183
imp 17912 89
all 17913
imp 17914 89
imp 201 201
imp 17915 17916
spec 11992 208 11993
spec 17917 1468 17918
= 208 208
imp 12953 201
spec 125 208 2568
spec 17921 208 17922
refl 208
law 17924
mp 17920 17923 17925
mp 17016 17919 17926
= 17420 2309
imp 17928 89
all 17929
imp 17930 89
= 7 1152
imp 17932 89
all 17933
imp 17934 89
= 184 17117
imp 17936 89
all 17937
imp 17938 89
+ 17117 1
= 17940 5
imp 17941 89
all 17942
imp 17943 89
imp 17944 201
imp 17939 17945
spec 11992 1082 11993
spec 17946 1468 17947
imp 17944 89
= 7 17117
imp 17950 89
all 17951
imp 17952 89
imp 17949 17953
spec 272 1082 2568
spec 17954 1 17955
mp 17425 17956 2568
mp 17935 17948 17957
= 1082 1468
= 1152 1
imp 17960 17944
spec 125 1082 2568
spec 17961 1468 17962
+ 51 5707
= 1 2309
= 2309 1
+ 5707 51
+ 6094 51
= 17968 1
+ 51 5710
+ 51 5714
= 17971 265
refl 17970
law 17973
subst 17972 5710 5707 5713 17974
+ 6094 1
+ 51 128
= 17976 17977
spec 5335 17 5336
spec 17978 51 17979
subst 17969 17970 17964 17975 17980
s 5707
= 1 17968
+ 5707 0
s 17984
+ 6094 0
s 17986
= 17987 208
add0 5707
law 17989
refl 17985
law 17991
subst 17988 17984 5707 17990 17992
addS 5707 0
law 17994
subst 17969 17985 17982 17993 17995
refl 17967
law 17997
subst 17983 17967 17982 17996 17998
= 2309 208
refl 1468
law 18001
subst 18000 183 5707 5741 18002
subst 17966 17982 17967 17999 18003
subst 17966 17967 17964 17981 18004
subst 17965 1468 17964 18005 18002
+ 17 5279
+ 127 5279
= 18008 1
+ 127 265
= 18010 17977
spec 11097 51 11098
spec 18011 51 18012
subst 18009 17970 17964 17975 18013
= 1152 128
subst 18015 235 5279 5299 17448
subst 17960 18007 17964 18014 18016
subst 17960 17964 1468 18006 18017
mp 17959 17963 18018
mp 17931 17958 18019
mp 17910 17927 18020
mp 17910 17911 18021
mp 14438 17906 18022
mp 12924 17895 18023
intro 18024
dne 18025
mp 17424 17831 18026
intro 18027
mp 17427 17452 18028
intro 18029
intro 18030
mp 1123 2568 14610
intro 18032
dne 18033
mp 136 18031 18034
intro 18035
mp 1121 2568 2568
intro 18037
intro 18038
mp 1123 2568 18039
intro 18040
dne 18041
mp 1121 18036 18042
intro 18043
mp 1124 2568 2568
intro 18045
intro 18046
mp 1126 2568 18047
intro 18048
dne 18049
mp 1124 18044 18050
intro 18051
mp 1108 2568 2568
intro 18053
intro 18054
mp 1126 2568 18055
intro 18056
dne 18057
mp 1108 18052 18058
intro 18059
mp 1127 18060 2568
subst 17406 1082 5 2568 18061
intro 18062
intro 18063
intro 18064
intro 18065
gen 18066
gen 18067
gen 18068
gen 18069
mp 1136 17388 18070
intro 18071
mp 1069 2568 2568
intro 18073
intro 18074
mp 1071 2568 18075
intro 18076
dne 18077
spec 1068 1 18078
mp 338 18079 2568
spec 17349 1 17350
mp 240 18081 2568
mp 7078 18082 7132
intro 18083
mp 423 18080 18084
intro 18085
mp 1073 2568 18086
subst 420 1 5 2568 16921
intro 18088
mp 1074 18087 18089
intro 18090
intro 18091
intro 18092
gen 18093
gen 18094
mp 1081 18072 18095
intro 18096
+ 5710 1
= 18098 12925
imp 18099 89
all 18100
imp 18101 89
= 11116 18
imp 18103 89
all 18104
imp 18105 89
imp 18106 1199
all 18107
spec 181 5 2568
spec 18108 1 18109
spec 179 51 18110
= 184 12925
imp 18112 89
all 18113
imp 18114 89
= 18098 183
imp 18116 89
all 18117
imp 18118 89
+ 5714 1
= 18120 631
imp 18121 89
all 18122
imp 18123 89
= 18120 5
imp 18125 89
all 18126
imp 18127 89
imp 5659 18128
imp 18124 18129
+ 6128 1
= 18131 17
imp 18132 89
all 18133
imp 18134 89
= 18131 5
imp 18136 89
all 18137
imp 18138 89
imp 123 18139
imp 18135 18140
all 18141
spec 140 12925 2568
spec 18142 6 18143
spec 18130 5496 18144
= 12925 6
imp 12928 18128
spec 125 12925 2568
spec 18147 6 18148
refl 6
law 18150
subst 14547 6 5331 12943 18151
subst 12928 5331 6 18152 12926
mp 18146 18149 18153
mp 18119 18145 18154
= 7 12925
imp 18156 89
all 18157
imp 18158 89
= 719 183
imp 18160 89
all 18161
imp 18162 89
imp 201 5659
imp 18163 18164
spec 7501 208 7502
spec 18165 5496 18166
mp 188 18167 2568
= 208 5496
spec 17921 5496 17922
subst 12956 5496 265 12955 12969
subst 12953 265 5496 18171 12971
mp 18169 18170 18172
mp 18159 18168 18173
mp 18115 18155 18174
mp 18102 18111 18175
intro 18176
gen 18177
gen 18178
mp 1066 18097 18179
intro 18180
spec 107 378 2568
mp 1035 2568 18182
+ 5203 51
= 18184 378
imp 18185 89
imp 330 18186
imp 18187 89
+ 5203 1
= 18189 378
imp 18190 89
imp 334 18191
imp 18192 89
= 1 378
imp 384 18194
= 16738 378
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 334 18200
imp 18201 89
imp 390 18202
imp 18203 89
imp 18195 18204
imp 18205 89
imp 18193 18206
= 17454 378
imp 18208 89
imp 334 18209
imp 18210 89
imp 18211 18206
all 18212
= 542 378
imp 18214 89
imp 289 18215
imp 18216 89
imp 547 18194
= 554 378
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
imp 289 18223
imp 18224 89
imp 553 18225
imp 18226 89
imp 18218 18227
imp 18228 89
imp 18217 18229
all 18230
all 18231
spec 569 378 2568
spec 18232 235 18233
spec 18213 51 18234
spec 18207 51 18235
= 18184 1
subst 18194 378 5315 5461 5458
= 18184 5496
refl 18184
law 18240
subst 18239 5203 5279 5489 18241
subst 18237 5408 5315 5411 18242
subst 18237 5315 378 18238 18243
mp 18185 17553 18244
intro 18245
mp 18188 18236 18246
mp 1048 2568 18247
imp 17843 89
imp 18249 1052
imp 240 18250
spec 225 235 2568
spec 18251 1 18252
spec 571 1 2568
spec 17349 5 17350
mp 281 18255 2568
mp 385 18256 7198
intro 18257
mp 422 6386 18258
spec 6385 1 18259
mp 537 18260 2568
mp 430 18254 18261
mp 240 18253 18262
= 265 51
imp 18264 89
all 18265
imp 18266 89
imp 470 7085
spec 204 0 2568
spec 18268 51 18269
mp 18267 18270 16338
= 51 0
imp 18272 16732
imp 16732 18272
imp 18274 89
imp 18273 18275
spec 16755 51 16776
mp 402 18277 2568
mp 18274 2568 2568
intro 18279
intro 18280
mp 18276 18278 18281
intro 18282
dne 18283
subst 368 235 1 2568 17890
subst 307 1 235 18285 6671
mp 16732 18284 18286
subst 232 51 0 18287 7152
mp 351 18271 18288
intro 18289
mp 18249 18263 18290
mp 1052 18248 18291
intro 18292
mp 1055 18183 18293
intro 18294
intro 18295
mp 430 18296 18261
intro 18297
mp 281 18298 2568
intro 18299
intro 18300
intro 18301
gen 18302
gen 18303
mp 1063 18181 18304
intro 18305
mp 526 2568 2568
intro 18307
intro 18308
mp 528 16323 18309
intro 18310
dne 18311
mp 338 2568 2568
intro 18313
intro 18314
mp 525 18312 18315
intro 18316
dne 18317
mp 338 2568 18318
intro 18319
spec 97 5 2568
subst 307 51 1 16337 18321
mp 338 2568 18322
intro 18323
mp 422 18320 18324
intro 18325
dne 18326
intro 18327
gen 18328
gen 18329
mp 1031 18306 18330
intro 18331
+ 142 163
= 18333 594
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
all 18338
imp 18339 89
+ 0 607
= 616 18341
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 18348 514
spec 603 5 2568
spec 18349 17 18350
+ 698 605
= 18352 608
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
+ 17 797
= 18360 810
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 886 18367
all 18368
spec 627 5 2568
spec 18369 1 18370
spec 625 17 18371
+ 698 607
= 616 18373
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 565 18380
+ 963 506
= 593 18382
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 16624 18389
all 18390
spec 789 17 2568
spec 18391 5 18392
spec 18381 1 18393
mp 778 18394 2568
mp 786 18372 18395
subst 18359 1 0 2568 18396
mp 18340 18351 18397
intro 18398
mp 1020 2568 18399
= 554 0
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 289 18405
imp 18406 89
imp 553 18407
imp 18408 89
imp 1326 18409
imp 18410 89
imp 18411 89
all 18412
imp 1016 89
all 18414
imp 18415 89
spec 794 0 2568
spec 18416 5 18417
= 1213 0
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
imp 663 18423
imp 18424 89
imp 1212 18425
imp 18426 89
imp 6743 18427
imp 18428 89
imp 18429 206
spec 1018 17 2568
spec 18430 1 18431
mp 18411 18432 2568
= 18352 18341
imp 18434 89
all 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 18440 119
imp 119 18440
imp 18442 89
imp 18441 18443
= 17 142
imp 1206 18445
+ 607 127
= 18447 698
imp 18448 89
all 18449
imp 18450 89
imp 18451 89
imp 8527 18452
imp 18453 89
imp 1212 18454
imp 18455 89
imp 18446 18456
imp 18457 89
+ 963 797
+ 0 800
= 18459 18460
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
imp 18467 740
imp 740 18467
imp 18469 89
imp 18468 18470
imp 18471 89
imp 18429 18472
imp 18458 18473
imp 927 9390
= 938 963
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
imp 937 18480
imp 18481 89
imp 933 18482
imp 18483 89
imp 18475 18484
imp 18485 89
= 951 0
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
imp 733 18491
imp 18492 89
imp 933 18493
imp 18494 89
imp 16213 18495
imp 18496 89
+ 1531 964
+ 0 966
= 18498 18499
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
imp 18506 119
imp 119 18506
imp 18508 89
imp 18507 18509
imp 18510 89
imp 18497 18511
imp 18486 18512
all 18513
= 698 0
= 5 963
imp 18515 18516
+ 966 17
= 18518 1531
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 1923 18523
imp 18524 89
imp 9239 18525
imp 18526 89
imp 18517 18527
imp 18528 89
imp 18515 765
+ 966 5
= 18531 127
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
imp 10156 18536
imp 18537 89
imp 9239 18538
imp 18539 89
imp 18530 18540
imp 18541 89
+ 1583 16448
+ 142 13493
= 18543 18544
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 18551 119
imp 119 18551
imp 18553 89
imp 18552 18554
imp 18555 89
imp 18542 18556
imp 18529 18557
all 18558
all 18559
= 963 0
imp 18561 928
+ 13493 17
= 18563 142
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
imp 1582 18568
imp 18569 89
imp 12065 18570
imp 18571 89
imp 18562 18572
imp 18573 89
imp 18561 765
+ 13493 5
= 18576 127
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 16427 18581
imp 18582 89
imp 12065 18583
imp 18584 89
imp 18575 18585
imp 18586 89
+ 698 13504
+ 142 13526
= 18588 18589
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
all 18594
imp 18595 89
imp 18596 119
imp 119 18596
imp 18598 89
imp 18597 18599
imp 18600 89
imp 18587 18601
imp 18574 18602
all 18603
all 18604
all 18605
spec 985 17 2568
spec 18606 127 18607
spec 18560 0 18608
spec 18514 5 18609
spec 18474 1 18610
mp 999 18611 2568
mp 18411 18612 2568
mp 18441 2568 2568
intro 18614
intro 18615
mp 18444 18613 18616
intro 18617
dne 18618
= 18360 18460
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 5663 18626
spec 829 17 2568
spec 18627 127 18628
mp 6303 18629 2568
mp 18440 18619 18630
subst 740 1 0 18433 18631
mp 461 2568 18632
intro 18633
gen 18634
mp 18413 18418 18635
intro 18636
dne 18637
intro 18638
mp 1021 18400 18639
intro 18640
intro 18641
gen 18642
gen 18643
gen 18644
mp 1028 18332 18645
intro 18646
imp 461 16602
= 1306 0
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
imp 686 18653
imp 18654 89
imp 686 18655
imp 18656 89
imp 18648 18657
imp 18658 89
= 988 0
imp 18660 89
all 18661
imp 18662 89
imp 18663 89
imp 871 18664
imp 18665 89
imp 553 18666
imp 18667 89
imp 659 18668
imp 18669 89
imp 18411 119
imp 18670 18671
+ 607 17
= 18673 0
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
imp 9077 18678
imp 18679 89
imp 1212 18680
imp 18681 89
imp 16262 18682
imp 18683 89
imp 18429 119
imp 18684 18685
all 18686
all 18672
all 18688
spec 1004 0 2568
spec 18689 5 18690
spec 18687 1 18691
spec 18672 0 18692
mp 1016 18693 2568
intro 7122
mp 18648 2568 18695
mp 686 2568 2568
+ 7097 0
= 18698 0
spec 18650 0 2568
* 17 0
+ 18701 0
= 18702 1
+ 0 0
add0 0
law 18705
= 18702 5322
refl 18698
law 18708
subst 18707 7097 0 7099 18709
subst 18703 18704 0 18706 18710
mp 18699 18700 18711
intro 18712
mp 18652 18697 18713
intro 18714
intro 18715
mp 18656 18696 18716
intro 18717
mp 18659 18694 18718
intro 18719
gen 18720
gen 18721
mp 1019 18647 18722
intro 18723
imp 8527 990
imp 18725 89
= 18673 698
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
imp 9077 18731
imp 18732 89
imp 723 18728
imp 18734 89
imp 1303 89
imp 119 18736
+ 605 127
= 18738 698
imp 18739 89
imp 8531 18740
imp 18741 89
= 4471 963
imp 18743 89
all 18744
imp 18745 89
+ 6543 142
= 18747 963
imp 18748 89
imp 18746 18749
imp 18750 89
imp 9545 89
imp 37 18752
imp 18753 89
imp 16218 18754
imp 18751 18755
= 4619 1531
imp 18757 89
all 18758
imp 18759 89
* 963 127
+ 18761 698
= 18762 1531
imp 18763 89
imp 18760 18764
imp 18765 89
imp 15695 89
imp 739 18767
imp 18768 89
imp 16432 18769
imp 18766 18770
all 18771
* 1531 142
+ 18773 17
= 18774 1583
imp 18775 89
imp 8934 18776
imp 18777 89
= 142 5
imp 18779 741
imp 18780 89
imp 16453 18781
imp 18778 18782
all 18783
all 18784
spec 16480 5 16496
spec 18785 127 18786
spec 18772 1 18787
spec 18756 17 18788
mp 18742 18789 2568
mp 18735 18790 2568
mp 18737 18791 16505
intro 18792
dne 18793
intro 18794
mp 723 2568 2568
mp 18727 18796 2568
intro 18797
mp 18735 18795 18798
mp 1303 2568 18799
intro 18800
gen 18801
mp 18729 2568 18802
intro 18803
dne 18804
intro 18805
mp 18730 2568 2568
intro 18807
intro 18808
mp 18732 2568 18809
intro 18810
dne 18811
mp 18730 18806 18812
intro 18813
mp 9077 2568 2568
intro 18815
intro 18816
mp 18732 2568 18817
intro 18818
dne 18819
mp 9077 18814 18820
intro 18821
= 5 142
imp 1206 18823
imp 1212 18733
imp 18825 89
imp 18824 18826
mp 18825 2568 2568
intro 18828
intro 18829
mp 18827 2568 18830
intro 18831
dne 18832
mp 1212 18833 16388
mp 18733 18822 18834
intro 18835
mp 8527 2568 2568
mp 989 18837 2568
intro 18838
mp 18726 18836 18839
mp 37 2568 18840
intro 18841
gen 18842
mp 991 2568 18843
intro 18844
dne 18845
intro 18846
mp 992 2568 2568
intro 18848
intro 18849
mp 994 2568 18850
intro 18851
dne 18852
mp 992 18847 18853
intro 18854
mp 871 2568 2568
intro 18856
intro 18857
mp 994 2568 18858
intro 18859
dne 18860
mp 871 18855 18861
intro 18862
mp 996 2568 2568
intro 18864
intro 18865
mp 998 2568 18866
intro 18867
dne 18868
mp 553 18869 16368
mp 995 18863 18870
mp 119 2568 18871
intro 18872
mp 549 2568 2568
intro 18874
intro 18875
mp 564 2568 18876
intro 18877
dne 18878
mp 547 18879 2568
subst 424 1 127 18880 6347
mp 987 2568 2568
intro 18882
intro 18883
mp 998 2568 18884
intro 18885
dne 18886
mp 547 18887 2568
subst 740 127 1 18881 18888
mp 119 2568 18889
intro 18890
mp 16350 18873 18891
intro 18892
dne 18893
intro 18894
intro 18895
gen 18896
gen 18897
gen 18898
gen 18899
mp 1005 18724 18900
intro 18901
imp 927 89
+ 127 964
+ 17 966
= 18904 18905
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
+ 142 16448
+ 17 13493
= 18913 18914
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 10156 740
imp 16399 18922
imp 18921 18923
+ 127 13504
+ 17 13526
= 18925 18926
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
imp 16427 119
imp 1582 18934
imp 18933 18935
all 18936
spec 876 142 2568
spec 18937 5 18938
spec 18924 1 18939
= 965 18905
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
+ 698 966
= 18904 18948
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
+ 963 13493
= 18913 18956
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
+ 963 16448
= 18964 18914
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18971 18921
imp 18963 18972
+ 127 13526
= 18588 18974
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
= 18588 18926
imp 18982 89
all 18983
imp 18984 89
imp 18985 89
all 18986
imp 18987 89
imp 18933 18988
imp 18981 18989
all 18990
* 1962 5
+ 142 18992
* 1962 1
+ 127 18994
= 18993 18995
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
+ 127 18992
+ 17 18994
= 19003 19004
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
= 18993 19004
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 19011 19018
imp 19002 19019
all 19020
all 19021
spec 898 142 2568
spec 19022 5 19023
spec 18991 127 19024
spec 18973 1 19025
imp 18515 1207
= 18531 698
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
imp 10156 19032
imp 19033 89
imp 9239 19034
imp 19035 89
imp 19027 19036
imp 19037 89
+ 17 16448
= 19039 18956
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19038 19046
imp 461 9745
= 767 963
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 248 19053
imp 19054 89
imp 686 19055
imp 19056 89
imp 19048 19057
imp 19058 89
+ 1531 506
= 593 19060
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
all 19065
imp 19066 89
imp 19059 19067
all 19068
spec 789 127 2568
spec 19069 142 19070
spec 19047 5 19071
mp 949 19072 2568
mp 18955 19026 19073
+ 142 964
= 19075 18905
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
+ 698 13493
= 18964 19083
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
+ 698 16448
= 19091 18914
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 19098 18971
imp 19090 19099
+ 1531 13504
= 19101 18974
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
= 19101 18926
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 18933 19115
imp 19108 19116
all 19117
spec 19022 127 19023
spec 19118 17 19119
spec 19100 1 19120
mp 974 19121 2568
+ 17 964
= 19123 967
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
+ 127 16448
= 19131 18914
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
all 19136
imp 19137 89
+ 127 13493
= 19039 19139
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
imp 19138 19146
+ 17 13504
= 19148 18974
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 18933 19155
all 19156
spec 627 142 2568
spec 19157 1 19158
spec 19147 17 19159
imp 18515 548
= 18531 142
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
imp 10156 19166
imp 19167 89
imp 9239 19168
imp 19169 89
imp 19161 19170
imp 19171 89
= 19039 19083
imp 19173 89
all 19174
imp 19175 89
imp 19176 89
all 19177
imp 19178 89
imp 19172 19179
spec 18391 142 18392
spec 19180 1 19181
mp 962 19182 2568
mp 19130 19160 19183
mp 19082 19122 19184
mp 18947 19074 19185
mp 18912 18940 19186
mp 946 2568 2568
intro 19188
intro 19189
mp 948 2568 19190
intro 19191
dne 19192
= 0 142
imp 19194 89
= 2 698
imp 19196 89
all 19197
imp 19198 89
spec 7087 142 7088
spec 112 142 2568
mp 19199 19200 19201
subst 206 0 142 2568 7122
mp 927 2568 19203
intro 19204
mp 19195 19202 19205
mp 933 19193 19206
mp 937 2568 2568
intro 19208
intro 19209
mp 944 19207 19210
intro 19211
dne 19212
mp 937 19187 19213
mp 959 2568 2568
intro 19215
intro 19216
mp 961 2568 19217
intro 19218
dne 19219
mp 933 19220 19206
mp 957 19221 16520
intro 19222
dne 19223
mp 733 19214 19224
mp 119 2568 19225
intro 19226
mp 950 2568 2568
intro 19228
intro 19229
mp 961 2568 19230
intro 19231
dne 19232
mp 927 19233 2568
subst 424 1 17 19234 6347
+ 698 910
+ 142 48
= 19236 19237
imp 19238 89
all 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 19244 1303
imp 1303 19244
imp 19246 89
imp 19245 19247
+ 963 910
= 19249 912
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
all 19254
imp 19255 89
imp 19256 9545
imp 9545 19256
imp 19258 89
imp 19257 19259
imp 19260 89
spec 925 127 2568
spec 19261 17 19262
mp 19245 2568 2568
intro 19264
intro 19265
mp 19248 19263 19266
intro 19267
dne 19268
+ 963 69
+ 698 70
= 19270 19271
imp 19272 89
all 19273
imp 19274 89
imp 19275 89
all 19276
imp 19277 89
subst 19278 142 0 2568 2568
mp 19244 19269 19279
subst 9545 17 1 19235 19280
mp 929 2568 2568
intro 19282
intro 19283
mp 948 2568 19284
intro 19285
dne 19286
mp 927 19287 2568
subst 740 127 1 19281 19288
mp 119 2568 19289
intro 19290
mp 18903 19227 19291
intro 19292
dne 19293
intro 19294
mp 975 2568 19295
= 18904 967
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
+ 127 966
= 965 19304
imp 19305 89
all 19306
imp 19307 89
imp 19308 89
all 19309
imp 19310 89
= 18964 18544
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
all 19316
imp 19317 89
imp 18921 18971
imp 19318 19319
spec 19118 5 19119
spec 19320 17 19321
= 19039 18544
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 18921 19329
spec 19157 5 19158
spec 19330 127 19331
mp 18955 19332 19073
mp 19311 19322 19333
subst 765 5 1 2568 6992
subst 19179 1 5 19335 19183
mp 19303 19334 19336
intro 19337
mp 976 19296 19338
intro 19339
intro 19340
intro 19341
gen 19342
gen 19343
gen 19344
gen 19345
gen 19346
mp 986 18902 19347
intro 19348
* 0 17
+ 142 19350
= 19351 1
= 911 1
= 911 128
spec 49 1 2568
refl 912
law 19356
subst 19354 48 0 19355 19357
subst 19353 5717 17 5723 19358
subst 19352 912 17 19359 2568
= 1 19351
= 19351 143
spec 49 5 2568
refl 911
law 19364
subst 19362 910 0 19363 19365
subst 19352 5719 127 6135 19366
subst 19361 911 127 19367 19365
subst 9545 911 17 19360 19368
mp 1303 2568 19369
intro 19370
gen 19371
mp 915 2568 19372
intro 19373
dne 19374
mp 37 2568 19375
intro 19376
gen 19377
mp 918 2568 19378
intro 19379
dne 19380
intro 19381
mp 920 2568 19382
+ 142 910
= 19384 912
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
+ 17 910
= 19392 912
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
all 19397
imp 19398 89
spec 908 0 2568
spec 19399 5 19400
subst 19391 5 1 2568 19401
intro 19402
mp 921 19383 19403
intro 19404
gen 19405
gen 19406
mp 926 19349 19407
intro 19408
+ 5 18701
+ 5 70
= 19410 19411
imp 19412 89
all 19413
imp 19414 89
spec 905 0 2568
+ 1 7097
= 19417 19417
spec 19413 0 2568
refl 19417
law 19420
mp 19418 19419 19421
intro 19422
mp 19415 19416 19423
intro 19424
gen 19425
gen 19426
mp 909 19409 19427
intro 19428
= 19091 18544
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
+ 698 13526
= 19101 19436
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
+ 1583 18992
+ 963 18994
= 19444 19445
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
* 1583 148
+ 1531 19453
= 19454 19436
imp 19455 89
all 19456
imp 19457 89
spec 19450 150 2568
* 1531 150
+ 963 19460
* 1531 25
+ 142 19462
= 19461 19463
spec 19456 25 2568
= 19454 1
* 1531 127
+ 963 19467
+ 19468 16448
* 1583 142
+ 1531 19470
* 1583 17
+ 19471 19472
= 19473 1
* 1531 17
+ 698 19475
+ 19476 16448
+ 963 16461
+ 19478 19472
= 19479 1
+ 19091 19475
+ 963 19472
+ 19482 16461
= 19483 1
+ 18544 19475
+ 18588 16461
= 19486 1
+ 10331 142
+ 13109 19488
* 1583 150
+ 698 19490
= 1 19491
= 19491 1
+ 13109 10331
+ 142 19494
* 127 1583
+ 1584 19496
+ 698 19497
= 19498 1
+ 142 10331
+ 13109 19500
+ 698 19496
+ 1584 19502
+ 1584 1
= 19503 19504
spec 10584 10331 10585
refl 19501
law 19507
subst 19505 19500 19488 19506 19508
+ 698 19504
+ 1584 6538
= 19510 19511
+ 963 8
+ 5 7015
= 19513 19514
all 19515
spec 34 142 2568
spec 19516 13109 19517
spec 19512 10331 19518
subst 19499 19501 19489 19509 19519
= 19491 6538
= 19490 1
* 1531 42
* 1583 858
= 19524 1
+ 13493 19475
+ 13504 16461
= 19527 1
+ 13109 19475
+ 1584 16461
= 19530 19504
= 13526 7883
spec 66 1531 2568
spec 19532 17 19533
refl 19529
law 19535
subst 19531 19475 10331 19534 19536
+ 1 16461
= 19527 19538
spec 19532 1 19533
refl 19526
law 19541
subst 19539 13493 13109 19540 19542
subst 19528 19529 19494 19537 19543
* 1583 8
+ 13504 13526
= 19545 19546
* 1962 8
+ 18992 18994
= 19548 19549
all 19550
spec 74 1531 2568
spec 19551 1 19552
spec 19547 17 19553
subst 19525 19526 19494 19544 19554
= 19490 13526
spec 5711 1 5712
refl 19462
law 19558
subst 19556 25 42 19557 19559
subst 19522 19523 19494 19555 19560
refl 19463
law 19562
subst 19521 19462 19494 19561 19563
subst 19493 19495 19489 19520 19564
subst 19492 19463 19489 19565 19563
+ 13109 142
+ 19567 10331
+ 1584 698
+ 19569 19496
= 19570 1
+ 19569 1
= 19572 19511
* 17 1962
+ 19574 5
+ 19575 1
+ 19574 8
= 19576 19577
all 19578
spec 23 13109 2568
spec 19579 142 19580
spec 19573 10331 19581
subst 19571 19501 19489 19509 19582
+ 19567 19475
+ 19569 16461
= 19585 19572
refl 19584
law 19587
subst 19586 19475 10331 19534 19588
= 19486 19538
= 18588 1
+ 142 13109
spec 10584 13109 10585
= 18588 6538
refl 18544
law 19595
subst 19594 13493 13109 19540 19596
subst 19591 19592 19567 19593 19597
refl 19485
law 19599
subst 19590 18544 19567 19598 19600
subst 19487 19584 19568 19589 19601
subst 19487 19568 19489 19583 19602
subst 19487 19489 19463 19566 19603
= 19483 19538
refl 19481
law 19606
subst 19605 19091 18544 2568 19607
subst 19484 19485 19463 19604 19608
+ 10331 698
+ 1532 19610
= 1 19483
+ 1532 698
+ 19613 10331
* 17 1583
+ 19615 963
+ 19616 19496
= 19617 1
+ 698 10331
+ 1532 19619
+ 963 19496
+ 19615 19621
+ 19615 1
= 19622 19623
spec 10521 10331 10522
refl 19620
law 19626
subst 19624 19619 19610 19625 19627
+ 19616 1
+ 19615 7015
= 19629 19630
* 127 1962
+ 19632 5
+ 19633 1
+ 19632 8
= 19634 19635
all 19636
spec 23 1532 2568
spec 19637 698 19638
spec 19631 10331 19639
subst 19618 19620 19611 19628 19640
+ 19613 19475
+ 19616 16461
= 19643 19629
refl 19642
law 19645
subst 19644 19475 10331 19534 19646
= 19482 1
+ 698 1532
spec 10521 1532 10522
= 19482 7015
spec 19532 5 19533
refl 19091
law 19653
subst 19651 16448 1532 19652 19654
subst 19648 19649 19613 19650 19655
subst 19605 19091 19613 19656 19607
subst 19484 19642 19614 19647 19657
subst 19484 19614 19611 19641 19658
subst 19612 19481 19611 19659 19607
+ 19610 1532
+ 19496 963
+ 19662 19615
= 19663 1
+ 10331 19613
+ 19496 19623
+ 19496 1
+ 19615 19667
= 19666 19668
* 142 1962
+ 19670 8
+ 19670 1
+ 5 19672
= 19671 19673
all 19674
spec 34 10331 2568
spec 19675 1532 19676
spec 19669 698 19677
+ 10331 19649
+ 963 19615
+ 19496 19680
= 19681 19667
refl 19679
law 19683
subst 19682 19649 19613 19650 19684
+ 19662 1
+ 19496 7015
= 19686 19687
+ 19670 5
+ 19689 1
= 19690 19671
all 19691
spec 23 10331 2568
spec 19692 698 19693
spec 19688 1532 19694
subst 19664 19679 19665 19685 19695
subst 19664 19665 19611 19678 19696
+ 19610 16448
+ 19662 19472
= 19699 19686
refl 19698
law 19701
subst 19700 16448 1532 19652 19702
+ 1 19472
= 19479 19704
= 19478 1
= 19478 7015
refl 19476
law 19708
subst 19707 19475 10331 19534 19709
subst 19706 19619 19610 19625 19710
refl 19477
law 19712
subst 19705 19476 19610 19711 19713
subst 19480 19698 19661 19703 19714
subst 19480 19661 19611 19697 19715
subst 19480 19611 19481 19660 19716
subst 19480 19481 19463 19609 19717
= 19473 19704
refl 19469
law 19720
subst 19719 19468 19476 2568 19721
subst 19474 19477 19463 19718 19722
+ 10762 963
+ 1532 19724
= 1 19473
+ 19724 1532
* 142 1583
+ 19728 1531
+ 19729 19615
= 19730 1
+ 1532 963
+ 10762 19732
+ 19728 19623
+ 19728 1
+ 19615 19735
= 19734 19736
* 698 1962
+ 19738 8
+ 19738 1
+ 5 19740
= 19739 19741
all 19742
spec 34 10762 2568
spec 19743 1532 19744
spec 19737 963 19745
+ 963 1532
+ 10762 19747
+ 1531 19615
+ 19728 19749
= 19750 19735
+ 1 1531
= 8634 19752
spec 15 963 2568
spec 19753 1532 19754
refl 19748
law 19756
subst 19751 19747 19732 19755 19757
+ 19729 1
+ 19728 8634
= 19759 19760
+ 19738 5
+ 19762 1
= 19763 19739
all 19764
spec 23 10762 2568
spec 19765 963 19766
spec 19761 1532 19767
subst 19731 19748 19733 19758 19768
subst 19731 19733 19725 19746 19769
+ 19724 16448
+ 19729 19472
= 19772 19759
refl 19771
law 19774
subst 19773 16448 1532 19652 19775
= 19471 1
+ 963 10762
spec 19753 10762 19754
= 19471 8634
spec 19532 127 19533
refl 19468
law 19782
subst 19780 19467 10762 19781 19783
subst 19777 19778 19724 19779 19784
subst 19719 19468 19724 19785 19721
subst 19474 19771 19727 19776 19786
subst 19474 19727 19725 19770 19787
subst 19726 19469 19725 19788 19721
+ 1532 10762
+ 963 19790
+ 19615 19728
+ 1531 19792
= 19793 1
+ 1532 19778
+ 1531 19728
+ 19615 19796
= 19797 19623
refl 19795
law 19799
subst 19798 19778 19724 19779 19800
+ 1531 19623
+ 19615 8634
= 19802 19803
+ 1583 8
+ 5 3543
= 19805 19806
all 19807
spec 34 963 2568
spec 19808 1532 19809
spec 19804 10762 19810
subst 19794 19795 19725 19801 19811
= 19454 8634
= 19453 1
* 1531 858
* 1583 796
= 19816 1
+ 16448 19467
+ 19472 19470
= 19819 1
+ 1532 19467
+ 19615 19470
= 19822 19623
refl 19821
law 19824
subst 19823 19467 10762 19781 19825
+ 1 19470
= 19819 19827
refl 19818
law 19829
subst 19828 16448 1532 19652 19830
subst 19820 19821 19790 19826 19831
* 1583 25
+ 19472 13526
= 19833 19834
spec 19551 5 19552
spec 19835 127 19836
subst 19817 19818 19790 19832 19837
= 19453 13526
spec 6125 5 6126
refl 19460
law 19841
subst 19839 150 858 19840 19842
subst 19814 19815 19790 19838 19843
refl 19461
law 19845
subst 19813 19460 19790 19844 19846
subst 19466 19791 19725 19812 19847
subst 19466 19725 19469 19789 19848
subst 19466 19469 19463 19723 19849
mp 19464 19465 19850
intro 19851
mp 19458 19459 19852
intro 19853
mp 19452 2568 19854
intro 19855
gen 19856
mp 19432 2568 19857
intro 19858
dne 19859
mp 19443 2568 19860
intro 19861
gen 19862
mp 19435 2568 19863
intro 19864
dne 19865
mp 19318 2568 19866
intro 19867
gen 19868
mp 813 2568 19869
intro 19870
dne 19871
mp 19311 2568 19872
intro 19873
gen 19874
mp 816 2568 19875
intro 19876
dne 19877
intro 19878
intro 19879
gen 19880
gen 19881
gen 19882
gen 19883
mp 899 19429 19884
intro 19885
+ 5 142
= 719 19887
imp 19888 89
all 19889
imp 19890 89
imp 19891 136
imp 893 19892
+ 5 698
= 184 19894
imp 19895 89
all 19896
imp 19897 89
imp 19898 123
imp 18912 19899
all 19900
spec 866 17 2568
spec 19901 5 19902
spec 19893 1 19903
mp 615 19904 2568
= 128 858
imp 19906 89
all 19907
imp 19908 89
imp 1876 5659
imp 8527 19910
spec 7501 17 7502
spec 19911 42 19912
mp 871 19913 2568
spec 19907 1 2568
mp 9749 19915 19557
intro 19916
mp 19909 19914 19917
mp 862 19905 19918
mp 123 15995 19919
= 7 799
imp 19921 89
all 19922
imp 19923 89
= 184 19887
imp 19925 89
all 19926
imp 19927 89
imp 19928 123
imp 886 19929
spec 19901 1 19902
spec 19930 5 19931
+ 142 800
= 18360 19933
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
imp 893 19940
= 19123 19304
imp 19942 89
all 19943
imp 19944 89
imp 19945 89
all 19946
imp 19947 89
imp 18912 19948
all 19949
spec 627 17 2568
spec 19950 5 19951
spec 19941 1 19952
mp 615 19953 2568
mp 624 19932 19954
= 128 799
imp 19956 89
all 19957
imp 19958 89
spec 12898 4585 12899
mp 289 19960 2568
= 18 4585
spec 19957 5 2568
spec 5711 5 5712
mp 19962 19963 19964
intro 19965
mp 19959 19961 19966
mp 19924 19955 19967
mp 219 19920 19968
intro 19969
intro 19970
intro 19971
gen 19972
gen 19973
gen 19974
mp 877 19886 19975
intro 19976
+ 858 1
= 19978 17
imp 19979 89
all 19980
imp 19981 89
= 719 796
imp 19983 89
all 19984
imp 19985 89
+ 796 1
= 19987 5
imp 19988 89
all 19989
imp 19990 89
imp 19991 5659
imp 19986 19992
spec 7501 42 7502
spec 19993 5 19994
mp 862 19995 2568
imp 201 19991
imp 886 19997
+ 8883 1
= 19999 5
imp 20000 89
all 20001
imp 20002 89
imp 201 20003
imp 18912 20004
all 20005
spec 856 17 2568
spec 20006 1 20007
spec 19998 5 20008
mp 624 20009 19954
imp 1122 289
spec 272 5 2568
spec 20011 1 20012
mp 215 20013 2568
mp 248 20010 20014
mp 19982 19996 20015
mp 7483 7484 20016
intro 20017
dne 20018
intro 20019
intro 20020
gen 20021
gen 20022
gen 20023
mp 867 19977 20024
intro 20025
= 128 631
imp 20027 89
all 20028
imp 20029 89
imp 5659 136
imp 20030 20031
spec 9882 6 9883
spec 20032 1 20033
spec 117 5 2568
mp 9710 20034 20035
mp 201 20036 2568
+ 2447 1
= 20038 17
imp 20039 89
all 20040
imp 20041 89
= 174 17
imp 20043 89
all 20044
imp 20045 89
= 20038 150
imp 20047 89
all 20048
imp 20049 89
+ 142 698
+ 20051 1
= 20052 148
imp 20053 89
all 20054
imp 20055 89
= 149 5
imp 20057 89
all 20058
imp 20059 89
= 20052 5
imp 20061 89
all 20062
imp 20063 89
imp 20060 20064
imp 20056 20065
+ 698 963
+ 20067 1
= 20068 17
imp 20069 89
all 20070
imp 20071 89
= 20068 5
imp 20073 89
all 20074
imp 20075 89
imp 123 20076
imp 20072 20077
all 20078
spec 140 799 2568
spec 20079 25 20080
spec 20066 5 20081
= 20052 8689
imp 20083 89
all 20084
imp 20085 89
imp 8616 20086
imp 6997 20087
= 8565 1804
imp 20089 89
all 20090
imp 20091 89
imp 123 20092
imp 7007 20093
all 20094
+ 10205 1
= 20096 150
imp 20097 89
all 20098
imp 20099 89
imp 123 20100
imp 7019 20101
all 20102
all 20103
spec 159 17 2568
spec 20104 17 20105
spec 20095 127 20106
spec 20088 1 20107
mp 5786 20108 5837
= 800 5
imp 20110 89
all 20111
imp 20112 89
imp 207 8616
imp 20113 20114
spec 480 127 2568
spec 20115 1 20116
+ 148 800
= 809 20118
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20125 5663
imp 5663 20125
imp 20127 89
imp 20126 20128
+ 8564 966
= 965 20130
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 20137 20113
imp 20113 20137
imp 20139 89
imp 20138 20140
imp 20141 89
+ 831 13493
= 19131 20143
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
= 966 5
imp 20151 89
all 20152
imp 20153 89
imp 20150 20154
imp 20154 20150
imp 20156 89
imp 20155 20157
imp 20158 89
all 20159
spec 846 127 2568
spec 20160 17 20161
spec 20142 1 20162
mp 20126 2568 2568
intro 20164
intro 20165
mp 20129 20163 20166
intro 20167
dne 20168
= 1 150
refl 25
law 20171
subst 20170 25 5 2568 20172
subst 18947 5 25 20173 2568
mp 20125 20169 20174
mp 5663 20117 20175
mp 207 20176 2568
mp 1876 20109 20177
mp 20050 20082 20178
= 150 1
imp 20180 20060
spec 125 25 2568
spec 20181 5 20182
mp 120 20183 2568
mp 20046 20179 20184
intro 20185
imp 4468 4538
spec 204 17 2568
spec 20187 5 20188
mp 11989 20189 2568
= 5719 1
= 5719 128
refl 5717
law 20193
subst 20192 0 1 16893 20194
subst 20191 25 5 2568 20195
= 1 5719
subst 20197 5717 17 5723 20194
subst 4537 5717 5 20196 20198
mp 37 20190 20199
intro 20200
mp 207 20186 20201
mp 20042 2568 20202
intro 20203
gen 20204
mp 122 20037 20205
intro 20206
dne 20207
intro 20208
intro 20209
gen 20210
gen 20211
gen 20212
mp 857 20026 20213
intro 20214
imp 18626 5663
spec 603 17 2568
spec 20216 1 20217
+ 831 605
+ 5719 607
= 20219 20220
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
all 20225
imp 20226 89
+ 799 797
+ 5717 800
= 20228 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
= 878 18460
imp 20237 89
all 20238
imp 20239 89
imp 20240 89
all 20241
imp 20242 89
imp 20236 20243
+ 796 964
+ 799 966
= 20245 20246
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
= 19075 19304
imp 20254 89
all 20255
imp 20256 89
imp 20257 89
all 20258
imp 20259 89
imp 20253 20260
all 20261
+ 796 16448
+ 799 13493
= 20263 20264
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
= 18913 19139
imp 20272 89
all 20273
imp 20274 89
imp 20275 89
all 20276
imp 20277 89
imp 20271 20278
all 20279
all 20280
spec 821 17 2568
spec 20281 1 20282
spec 20262 0 20283
spec 20244 5 20284
+ 142 127
+ 20286 797
= 20287 879
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
all 20292
imp 20293 89
= 1 5717
refl 12929
law 20296
subst 20295 12929 5 12933 20297
refl 8
law 20299
spec 19941 8 19952
mp 839 20301 2568
subst 19940 8 8 20300 20302
subst 20294 5 12929 20298 20303
mp 20227 20285 20304
mp 18348 20218 20305
intro 20306
mp 840 2568 20307
= 20219 617
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
all 20313
imp 20314 89
+ 20286 800
= 18360 20316
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
all 20321
imp 20322 89
imp 20294 20323
spec 19950 8 19951
spec 20324 5 20325
+ 6131 800
= 18360 20327
imp 20328 89
all 20329
imp 20330 89
imp 20331 89
all 20332
imp 20333 89
imp 20243 20236
imp 20260 20253
all 20336
imp 20278 20271
all 20338
all 20339
spec 826 17 2568
spec 20340 1 20341
spec 20337 0 20342
spec 20335 5 20343
spec 18627 1 18628
mp 514 20345 2568
mp 18348 20344 20346
subst 20334 8 8 20300 20347
subst 20294 12929 5 12933 20348
mp 20315 20326 20349
intro 20350
mp 841 20308 20351
intro 20352
gen 20353
gen 20354
gen 20355
mp 847 20215 20356
intro 20357
= 606 18341
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
all 20363
imp 20364 89
* 127 0
+ 17 20366
= 20367 594
imp 20368 89
all 20369
imp 20370 89
spec 20363 0 2568
+ 0 70
= 19410 20373
spec 20369 1 2568
= 20367 1
= 163 1
+ 0 163
= 1 20378
= 20378 1
+ 0 6121
spec 3 6121 2568
= 20378 2
refl 20373
law 20384
subst 20383 70 6121 12448 20385
subst 20380 20381 6121 20382 20386
subst 20379 20373 6121 20387 20385
subst 20377 6121 20373 20388 12448
subst 16291 70 5 2568 16293
subst 740 70 20373 20389 20390
= 20367 25
mul0 17
law 20393
refl 19410
law 20395
subst 20392 18701 0 20394 20396
subst 20376 12929 5 12933 20397
subst 20376 5 20373 20391 20398
mp 20374 20375 20399
intro 20400
mp 20371 20372 20401
intro 20402
mp 20365 2568 20403
intro 20404
gen 20405
mp 419 2568 20406
intro 20407
dne 20408
intro 20409
gen 20410
gen 20411
mp 830 20358 20412
intro 20413
+ 2975 964
+ 2447 966
= 20415 20416
imp 20417 89
all 20418
imp 20419 89
imp 20420 89
all 20421
imp 20422 89
+ 142 963
+ 20424 16448
+ 20051 13493
= 20425 20426
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
all 20431
imp 20432 89
+ 2975 7020
= 20434 20416
imp 20435 89
all 20436
imp 20437 89
spec 20431 5 2568
spec 20436 1 2568
= 20434 1
+ 17 809
+ 698 7020
+ 127 20443
= 20444 1
+ 17 810
+ 127 19075
= 20447 1
+ 10246 799
+ 2447 964
= 1 20450
= 20450 1
+ 799 10246
+ 2447 1465
= 20454 1
+ 17 10739
+ 127 10290
+ 1465 128
= 20457 20458
spec 11097 10246 11098
spec 20459 127 20460
+ 17 10801
+ 127 10803
= 20463 128
refl 20462
law 20465
subst 20464 10801 10739 10806 20466
+ 127 143
= 20038 20468
spec 11118 127 11119
spec 20469 10246 20470
subst 20455 20462 20456 20467 20471
subst 20455 20456 20449 20461 20472
= 20450 20038
refl 801
law 20475
subst 20474 800 10246 10891 20476
subst 20452 20453 20449 20473 20477
subst 20451 801 20449 20478 20476
= 20447 128
= 19075 1
= 19075 143
refl 810
law 20483
subst 20482 800 10246 10891 20484
subst 20481 10801 10739 10806 20485
refl 20446
law 20487
subst 20480 810 10739 20486 20488
subst 20448 20456 20449 20461 20489
subst 20448 20449 801 20479 20490
= 20444 128
refl 20442
law 20493
subst 20492 809 810 2568 20494
subst 20445 20446 801 20491 20495
+ 2039 796
= 1 20444
+ 2039 142
+ 17 20499
+ 127 10299
+ 10265 128
= 20501 20502
spec 11097 2039 11098
spec 20503 142 20504
= 20443 1
+ 142 2039
spec 10584 2039 10585
= 20443 6538
spec 10889 5 10890
refl 809
law 20511
subst 20509 797 2039 20510 20512
subst 20506 20507 20499 20508 20513
subst 20492 809 20499 20514 20494
subst 20445 20500 20497 20505 20515
subst 20498 20442 20497 20516 20494
+ 796 2039
+ 2975 10265
= 20519 1
+ 17 20507
+ 698 10265
+ 127 20522
= 20523 128
refl 20521
law 20525
subst 20524 20507 20499 20508 20526
+ 2975 1
+ 127 6538
= 20528 20529
spec 11118 142 11119
spec 20530 2039 20531
subst 20520 20521 20500 20527 20532
subst 20520 20500 20497 20505 20533
= 20434 20528
refl 798
law 20536
subst 20535 797 2039 20510 20537
subst 20441 20518 20497 20534 20538
subst 20441 20497 20442 20517 20539
subst 20441 20442 801 20496 20540
mp 802 20440 20541
intro 20542
mp 20438 20439 20543
intro 20544
mp 20433 2568 20545
intro 20546
gen 20547
mp 813 2568 20548
intro 20549
dne 20550
mp 20423 2568 20551
intro 20552
gen 20553
mp 816 2568 20554
intro 20555
dne 20556
intro 20557
gen 20558
gen 20559
gen 20560
gen 20561
mp 827 20414 20562
intro 20563
= 20443 967
imp 20565 89
all 20566
imp 20567 89
spec 19088 5 2568
spec 20566 1 2568
= 20442 20446
+ 1 20443
+ 1 19075
= 20572 20573
= 20443 19075
imp 20574 20575
+ 1 19468
= 20577 13
= 19468 5
imp 20578 20579
all 20580
spec 46 809 2568
spec 20581 810 20582
spec 20576 17 20583
= 1 20447
subst 20585 20446 20449 20490 20488
subst 20452 20449 20446 20586 20478
subst 20441 801 20446 20587 2568
= 1 20434
subst 20589 798 20497 20539 20537
subst 20445 20497 798 20590 20516
subst 20445 798 20446 20588 20591
mp 20571 20584 20592
mp 811 20570 20593
intro 20594
mp 20568 20569 20595
intro 20596
mp 19090 2568 20597
intro 20598
gen 20599
mp 804 2568 20600
intro 20601
dne 20602
mp 974 2568 20603
intro 20604
gen 20605
mp 807 2568 20606
intro 20607
dne 20608
intro 20609
gen 20610
gen 20611
gen 20612
gen 20613
mp 822 20564 20614
intro 20615
= 542 142
imp 20617 89
imp 289 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 470 20626
spec 657 5 2568
spec 20627 1 20628
mp 470 20629 16915
imp 565 89
all 20631
imp 20632 89
imp 1224 89
all 20634
imp 20635 89
spec 20634 1 2568
imp 669 1224
imp 738 17260
all 20639
imp 6781 17626
all 20641
all 20642
spec 569 127 2568
spec 20643 17 20644
spec 20640 5 20645
spec 20638 1 20646
mp 546 20647 2568
mp 565 20637 20648
intro 20649
mp 20636 2568 20650
intro 20651
gen 20652
mp 651 2568 20653
intro 20654
dne 20655
mp 20633 2568 20656
intro 20657
gen 20658
mp 654 20630 20659
intro 20660
dne 20661
mp 793 2568 20662
intro 20663
= 5 5
imp 206 20665
+ 59 17
= 20667 17
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
imp 201 20672
imp 20673 89
imp 470 20674
imp 20675 89
imp 20666 20676
imp 20677 89
spec 791 5 2568
intro 6992
mp 20666 2568 20680
spec 18268 1 18269
mp 470 20682 2568
mp 7084 20683 16893
intro 20684
dne 20685
intro 20686
mp 20675 20681 20687
intro 20688
mp 20678 20679 20689
intro 20690
mp 793 2568 20691
intro 20692
mp 207 20664 20693
intro 20694
dne 20695
gen 20696
gen 20697
mp 795 20616 20698
intro 20699
= 606 18373
imp 20701 89
all 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
spec 20705 1 2568
+ 127 18701
= 19411 20709
spec 781 0 2568
= 593 1
+ 163 17
= 20713 1
+ 142 20366
= 1 20715
= 20715 1
= 20715 143
refl 20709
law 20719
subst 20718 18701 0 20394 20720
subst 20717 5719 127 6135 20721
subst 20716 20709 127 20722 20720
imp 1224 1328
imp 16273 20724
imp 17260 735
imp 16212 20726
all 20727
spec 17630 17 17631
spec 20728 1 20729
spec 20725 5 20730
mp 1338 20731 2568
mp 999 20732 2568
subst 20714 127 20709 20723 20733
+ 6121 5
= 1 20713
= 20713 42
refl 767
law 20738
subst 20737 70 6121 12448 20739
subst 20736 767 20735 20740 20739
+ 5 6121
spec 9749 6121 9750
= 593 25
refl 19411
law 20745
subst 20744 70 6121 12448 20746
subst 20712 20742 20735 20743 20747
subst 20712 20735 767 20741 20748
subst 20712 767 20709 20734 20749
mp 20710 20711 20750
intro 20751
mp 783 20708 20752
intro 20753
mp 20707 2568 20754
intro 20755
gen 20756
mp 6699 6715 20757
intro 20758
dne 20759
intro 20760
gen 20761
gen 20762
gen 20763
mp 790 20700 20764
intro 20765
imp 1224 669
imp 16198 20767
imp 1212 20768
imp 17260 738
imp 16212 20770
imp 933 20771
all 20772
imp 17626 6781
imp 16239 20774
imp 553 20775
all 20776
all 20777
spec 757 127 2568
spec 20778 17 20779
spec 20773 5 20780
spec 20769 1 20781
mp 553 20782 16368
mp 676 20783 2568
mp 565 20784 2568
mp 543 2568 2568
intro 20786
intro 20787
mp 545 20785 20788
intro 20789
dne 20790
mp 543 2568 20791
intro 20792
= 1787 1
spec 3 1 2568
= 1787 13
= 664 6121
subst 20797 17 0 2568 5850
subst 16184 910 0 19363 20798
refl 542
law 20800
subst 20796 69 0 20799 20801
subst 20794 2 1 20795 20802
subst 20794 1 127 18880 20803
mp 543 2568 20804
intro 20805
mp 16350 20793 20806
intro 20807
dne 20808
intro 20809
intro 20810
gen 20811
gen 20812
gen 20813
gen 20814
mp 764 20766 20815
intro 20816
mp 553 16356 2568
= 1787 142
imp 20819 89
imp 9077 20820
imp 20821 89
+ 16400 1
= 20823 963
imp 20824 89
imp 10156 20825
imp 20826 89
= 5 17
imp 20828 89
imp 4537 20829
imp 16218 18781
imp 16405 20831
spec 16437 1 16498
spec 20832 17 20833
mp 16395 20834 2568
mp 18735 20835 2568
mp 20828 2568 2568
intro 20837
intro 20838
mp 20830 20836 20839
intro 20840
dne 20841
subst 20827 5 17 20842 2568
intro 20843
mp 18735 20844 18798
mp 729 2568 20845
intro 20846
gen 20847
mp 18729 2568 20848
intro 20849
dne 20850
intro 20851
mp 18730 20852 18812
intro 20853
mp 9077 20854 18820
intro 20855
mp 1212 18833 2568
mp 18733 20856 20857
intro 20858
mp 666 20859 16539
intro 20860
mp 663 20861 16547
intro 20862
mp 669 20863 2568
mp 20822 2568 20864
intro 20865
gen 20866
mp 671 20818 20867
intro 20868
dne 20869
intro 20870
intro 20871
intro 20872
gen 20873
gen 20874
gen 20875
gen 20876
mp 758 20817 20877
intro 20878
= 698 208
imp 20880 89
all 20881
spec 629 142 2568
imp 4468 470
imp 9931 20884
spec 5821 183 5822
spec 20885 142 20886
spec 5829 17 5830
mp 16361 20888 16363
mp 5554 20887 20889
intro 18796
intro 20891
mp 728 2568 20892
intro 20893
dne 20894
mp 723 20890 20895
mp 933 20883 20896
= 142 17
imp 739 89
imp 20898 20899
imp 20900 89
* 208 142
+ 20902 127
= 20903 963
imp 20904 89
imp 4550 20905
imp 20906 89
* 208 17
+ 20908 5
= 20909 963
imp 20910 89
imp 188 20911
imp 20912 89
imp 8770 15695
imp 8623 20914
spec 229 142 2568
spec 20915 17 20916
+ 11971 17
= 20918 1531
+ 58 142
= 20920 1531
imp 20921 1724
imp 20919 20922
imp 18163 20923
= 697 631
imp 20925 89
all 20926
imp 20927 89
+ 13181 127
= 20929 1583
+ 13661 698
= 20931 1583
imp 20932 219
imp 20930 20933
imp 20928 20934
all 20935
= 4471 696
imp 20937 89
all 20938
imp 20939 89
+ 2623 142
= 20941 1962
= 1362 1962
imp 20943 219
imp 20942 20944
imp 20940 20945
all 20946
all 20947
= 705 3131
= 708 3131
imp 20950 219
imp 20949 20951
imp 703 20952
all 20953
all 20954
all 20955
all 20956
spec 717 963 2568
spec 20957 1 20958
spec 16060 5 20959
spec 20948 127 20960
spec 20936 17 20961
spec 20924 142 20962
mp 188 20963 2568
mp 20910 20964 2568
mp 20904 20965 2568
mp 6542 20917 20966
= 4471 183
imp 20968 89
all 20969
imp 20970 89
+ 4813 142
= 20972 1531
+ 58 17
= 20974 1531
imp 20975 8770
imp 20973 20976
imp 20971 20977
= 4619 631
imp 20979 89
all 20980
imp 20981 89
+ 13181 698
= 20983 1583
+ 13661 127
= 20985 1583
imp 20986 219
imp 20984 20987
imp 20982 20988
all 20989
= 4632 696
imp 20991 89
all 20992
imp 20993 89
+ 2623 963
= 20995 1962
imp 20996 20944
imp 20994 20997
all 20998
all 20999
spec 16060 127 20959
spec 21000 5 21001
spec 20990 142 21002
spec 20978 17 21003
mp 4550 21004 2568
mp 20904 21005 2568
mp 20910 21006 2568
mp 9877 20967 21007
mp 20898 2568 21008
+ 20902 5
= 20903 21010
= 6124 42
imp 21012 20898
spec 15983 5 15984
spec 21013 20902 21014
= 20972 1
= 20918 20974
subst 9745 142 17 21008 9747
refl 20909
law 21019
subst 21017 17 142 21018 21020
= 1 20918
subst 21022 20909 963 2568 21020
subst 8176 20909 21010 21021 21023
subst 21016 963 21010 21024 2568
mp 21011 21015 21025
mp 739 21009 21026
intro 21027
intro 21028
mp 20910 2568 2568
intro 21030
intro 21031
mp 20912 2568 21032
intro 21033
dne 21034
mp 20910 21029 21035
intro 21036
mp 188 2568 2568
intro 21038
intro 21039
mp 20912 2568 21040
intro 21041
dne 21042
mp 188 21037 21043
intro 21044
+ 1630 17
= 21046 1531
imp 21047 89
imp 5659 21048
imp 21049 89
subst 21050 698 208 2568 2568
mp 20913 21045 21051
intro 21052
mp 20904 2568 2568
intro 21054
intro 21055
mp 20906 2568 21056
intro 21057
dne 21058
mp 20904 21053 21059
intro 21060
mp 4550 2568 2568
intro 21062
intro 21063
mp 20906 2568 21064
intro 21065
dne 21066
mp 4550 21061 21067
intro 21068
+ 10246 142
= 21070 1531
imp 21071 89
imp 4479 21072
imp 21073 89
subst 21074 698 208 2568 2568
mp 20907 21069 21075
mp 20901 2568 21076
intro 21077
gen 21078
mp 20882 20897 21079
intro 21080
dne 21081
intro 21082
intro 21083
gen 21084
gen 21085
gen 21086
gen 21087
gen 21088
gen 21089
mp 751 20879 21090
intro 21091
s 15987
+ 21093 1
= 21094 15987
imp 21095 89
all 21096
imp 21097 89
spec 196 705 2568
+ 16004 1
= 21100 15987
imp 21101 89
all 21102
imp 21103 89
= 21094 16004
imp 21105 89
all 21106
imp 21107 89
+ 15514 698
s 21109
+ 21110 1
+ 6177 142
= 21111 21112
imp 21113 89
all 21114
imp 21115 89
+ 21112 1
= 21117 5
imp 21118 89
all 21119
imp 21120 89
= 21111 5
imp 21122 89
all 21123
imp 21124 89
imp 21121 21125
imp 21116 21126
* 2392 142
+ 21128 963
s 21129
+ 21130 1
= 21131 17
imp 21132 89
all 21133
imp 21134 89
= 21131 5
imp 21136 89
all 21137
imp 21138 89
imp 123 21139
imp 21135 21140
all 21141
s 705
spec 140 21143 2568
spec 21142 708 21144
spec 21127 705 21145
+ 3100 699
+ 21147 1
= 21148 16004
imp 21149 89
all 21150
imp 21151 89
= 21094 21147
imp 21153 89
all 21154
imp 21155 89
+ 15514 1526
= 21111 21157
imp 21158 89
all 21159
imp 21160 89
+ 21157 1
= 21162 5
imp 21163 89
all 21164
imp 21165 89
imp 21166 21125
imp 21161 21167
+ 704 696
spec 21142 21169 21144
spec 21168 708 21170
+ 3100 696
+ 21172 1
= 21173 21147
imp 21174 89
all 21175
imp 21176 89
= 21094 21172
imp 21178 89
all 21179
imp 21180 89
+ 15514 699
= 21111 21182
imp 21183 89
all 21184
imp 21185 89
+ 21182 1
= 21187 5
imp 21188 89
all 21189
imp 21190 89
imp 21191 21125
imp 21186 21192
+ 704 631
spec 21142 21194 21144
spec 21193 21169 21195
= 21143 21194
= 21093 1
imp 21198 21125
spec 125 21143 2568
spec 21199 21194 21200
= 1 21172
addS 704 127
law 21203
refl 21194
law 21205
subst 21202 21194 21143 21204 21206
mp 21197 21201 21207
mp 21181 21196 21208
+ 3100 1
= 21210 3100
imp 21211 89
all 21212
imp 21213 89
+ 15514 1
= 21215 15514
imp 21216 89
all 21217
imp 21218 89
+ 15514 5
= 21187 21220
imp 21221 89
all 21222
imp 21223 89
imp 4479 21224
imp 21219 21225
+ 21128 1
= 21227 21128
imp 21228 89
all 21229
imp 21230 89
+ 21128 17
+ 21232 1
+ 21128 5
= 21233 21234
imp 21235 89
all 21236
imp 21237 89
imp 123 21238
imp 21231 21239
all 21240
+ 8249 1
= 21242 127
imp 21243 89
all 21244
imp 21245 89
+ 8249 17
+ 21247 1
= 21248 150
imp 21249 89
all 21250
imp 21251 89
imp 123 21252
imp 21246 21253
all 21254
all 21255
spec 159 704 2568
spec 21256 704 21257
spec 21241 631 21258
spec 21226 696 21259
spec 107 704 2568
mp 21214 21260 21261
mp 703 21262 2568
mp 21177 21209 21263
mp 21156 21171 21264
+ 1603 1
= 21266 16004
imp 21267 89
all 21268
imp 21269 89
= 21148 1603
imp 21271 89
all 21272
imp 21273 89
= 21162 6177
imp 21275 89
all 21276
imp 21277 89
= 6178 5
imp 21279 89
all 21280
imp 21281 89
imp 21282 21166
imp 21278 21283
+ 21128 2392
+ 21285 1
= 21286 17
imp 21287 89
all 21288
imp 21289 89
= 21286 5
imp 21291 89
all 21292
imp 21293 89
imp 123 21294
imp 21290 21295
all 21296
spec 140 21169 2568
spec 21297 707 21298
spec 21284 708 21299
* 699 183
+ 21301 1
= 21302 1603
imp 21303 89
all 21304
imp 21305 89
= 21148 21301
imp 21307 89
all 21308
imp 21309 89
* 1526 631
= 21162 21311
imp 21312 89
all 21313
imp 21314 89
+ 21311 1
= 21316 5
imp 21317 89
all 21318
imp 21319 89
imp 21320 21166
imp 21315 21321
* 696 6
spec 21297 21323 21298
spec 21322 707 21324
= 21169 21323
= 21147 1
imp 21327 21166
spec 125 21169 2568
spec 21328 21323 21329
= 1 21301
mulS 696 5
law 21332
refl 21323
law 21334
subst 21331 21323 21169 21333 21335
mp 21326 21330 21336
mp 21310 21325 21337
= 21316 2837
imp 21339 89
all 21340
imp 21341 89
imp 5659 21342
imp 15513 21343
= 4632 2392
imp 21345 89
all 21346
imp 21347 89
= 6191 3020
imp 21349 89
all 21350
imp 21351 89
imp 123 21352
imp 21348 21353
all 21354
= 8148 127
imp 21356 89
all 21357
imp 21358 89
* 2437 17
+ 21360 1
= 21361 163
imp 21362 89
all 21363
imp 21364 89
imp 123 21365
imp 21359 21366
all 21367
all 21368
spec 172 696 2568
spec 21369 696 21370
spec 21355 6 21371
spec 21344 1 21372
mp 15509 21373 15547
mp 201 21374 2568
mp 21306 21338 21375
mp 21274 21300 21376
= 708 708
spec 21268 17 2568
mp 21378 21379 16118
intro 21380
mp 21270 21377 21381
mp 21152 21265 21382
mp 21108 21146 21383
= 708 705
= 16004 1
imp 21386 21121
spec 125 708 2568
spec 21387 705 21388
= 1 15987
refl 705
law 21391
subst 21390 705 698 2568 21392
subst 21386 698 705 21393 2568
mp 21385 21389 21394
mp 21104 21384 21395
mp 21098 21099 21396
intro 21397
spec 272 1 2568
spec 271 5 21399
mp 17401 21400 2568
mp 201 21398 21401
intro 21402
dne 21403
intro 21404
intro 21405
intro 21406
gen 21407
gen 21408
gen 21409
gen 21410
gen 21411
gen 21412
mp 718 21092 21413
intro 21414
imp 6699 89
imp 6750 89
all 21417
imp 21418 89
spec 21417 5 2568
imp 669 16198
spec 16276 5 16281
spec 21421 1 21422
mp 546 21423 2568
mp 676 21420 21424
intro 21425
mp 21419 2568 21426
intro 21427
gen 21428
mp 651 2568 21429
intro 21430
dne 21431
mp 21416 2568 21432
intro 21433
gen 21434
mp 654 20630 21435
intro 21436
dne 21437
mp 693 2568 21438
intro 21439
imp 206 16602
+ 7097 1
= 21442 17
imp 21443 89
imp 248 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 470 21449
imp 21450 89
imp 21441 21451
imp 21452 89
spec 691 0 2568
mp 21441 2568 18695
mp 21450 21455 20687
intro 21456
mp 21453 21454 21457
intro 21458
mp 693 2568 21459
intro 21460
mp 207 21440 21461
intro 21462
dne 21463
gen 21464
gen 21465
mp 695 21415 21466
intro 21467
spec 18268 17 18269
imp 201 470
imp 14540 21470
spec 5821 208 5822
spec 21471 17 21472
spec 5829 1 5830
mp 112 21474 7090
mp 269 21473 21475
mp 289 2568 2568
intro 21477
intro 21478
mp 545 2568 21479
intro 21480
dne 21481
mp 289 21476 21482
mp 553 21469 21483
subst 548 17 0 2568 2654
mp 1304 21484 21485
intro 21486
dne 21487
intro 21488
mp 659 2568 21489
spec 670 1 2568
mp 546 21491 2568
intro 21492
intro 21493
mp 673 21490 21494
intro 21495
intro 21496
gen 21497
gen 21498
gen 21499
gen 21500
mp 681 21468 21501
intro 21502
imp 1334 89
all 21504
imp 21505 89
imp 6706 89
all 21507
imp 21508 89
+ 13661 5
= 21510 142
imp 21511 89
all 21512
imp 21513 89
imp 21514 89
imp 17020 21515
imp 21516 89
imp 21517 89
all 21518
spec 648 1 2568
spec 647 17 21520
+ 2623 1
= 21522 698
imp 21523 89
imp 12014 21524
imp 21525 89
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
all 21530
imp 21531 89
+ 704 1
= 21533 963
imp 21534 89
imp 12100 21535
imp 21536 89
imp 21537 89
all 21538
imp 21539 89
imp 21540 89
all 21541
imp 21542 89
spec 21541 1 2568
imp 1361 21512
imp 21545 89
spec 21527 5 2568
mp 21511 16162 2568
intro 21548
mp 21546 21547 21549
intro 21550
mp 21529 21544 21551
intro 21552
mp 21543 2568 21553
intro 21554
gen 21555
mp 21513 2568 21556
intro 21557
dne 21558
intro 21559
mp 21514 2568 2568
intro 21561
intro 21562
mp 21516 2568 21563
intro 21564
dne 21565
mp 21514 21560 21566
intro 21567
mp 17020 2568 2568
intro 21569
intro 21570
mp 21516 2568 21571
intro 21572
dne 21573
mp 17020 21568 21574
intro 21575
mp 21517 21576 2568
mp 21532 2568 21577
intro 21578
gen 21579
mp 21519 21521 21580
intro 21581
dne 21582
subst 21509 208 5 13677 21583
mp 21506 2568 21584
intro 21585
gen 21586
mp 211 13660 21587
intro 21588
dne 21589
intro 21590
gen 21591
gen 21592
mp 658 21503 21593
intro 21594
= 637 183
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
imp 635 21600
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
imp 647 21605
all 21606
= 21510 0
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
imp 17020 21612
imp 21613 89
imp 21614 89
all 21615
imp 21616 89
ind 647
+ 58 0
= 21619 0
imp 21620 89
all 21621
imp 21622 89
imp 21623 89
imp 269 21624
imp 21625 89
spec 21615 0 2568
* 208 0
+ 21628 0
= 21629 0
spec 21621 0 2568
* 6 0
+ 21632 0
= 21633 1
mul0 208
law 21635
add0 21628
law 21637
subst 21634 21628 0 21636 21638
mp 21630 21631 21639
intro 21640
mp 21623 14478 21641
intro 21642
mp 21626 21627 21643
intro 21644
mp 21617 21618 21645
+ 707 5
= 21647 631
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
imp 12014 21652
imp 21653 89
imp 21654 89
all 21655
imp 21656 89
mp 641 2568 2568
intro 21658
intro 21659
mp 643 2568 21660
intro 21661
dne 21662
+ 13098 5
= 21664 696
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
imp 12100 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
= 6 631
imp 21675 89
= 7857 696
imp 21677 89
all 21678
imp 21679 89
+ 707 183
= 21681 631
imp 21682 89
all 21683
imp 21684 89
imp 21685 89
imp 21680 21686
imp 21687 89
spec 21672 6 2568
imp 12924 89
= 2310 5
imp 21691 89
all 21692
imp 21693 89
imp 21690 21694
imp 5659 21695
spec 225 6 2568
spec 21696 631 21697
mp 9098 21698 2568
mp 21676 21699 2568
mp 21680 2568 21700
+ 636 6
= 21702 183
spec 21683 1 2568
+ 704 183
= 21705 1
s 637
s 15975
= 21708 208
refl 21707
law 21710
subst 21709 637 17 2568 21711
addS 636 5
law 21713
subst 21706 21707 183 21712 21714
mp 21703 21704 21715
intro 21716
mp 21685 21701 21717
intro 21718
mp 21688 21689 21719
intro 21720
mp 21674 2568 21721
intro 21722
+ 707 0
= 21724 631
imp 21725 89
all 21726
imp 21727 89
imp 21728 89
imp 9931 21729
imp 21730 89
spec 21672 0 2568
spec 269 127 2568
mp 9931 2568 21733
* 631 208
+ 21735 0
= 21736 183
spec 21726 208 2568
+ 21323 0
= 21739 1
+ 636 631
= 21169 1
+ 64 1
+ 64 183
= 21743 21744
subst 14547 6 631 2568 18151
subst 17863 631 6 21746 17865
+ 58 6
refl 21748
law 21749
subst 21745 6 631 21747 21750
subst 21742 21702 183 21715 21751
mulS 631 1
law 21753
add0 21735
law 21755
subst 21740 21735 21741 21754 21756
subst 21740 21741 183 21752 21757
mp 21737 21738 21758
intro 21759
mp 21728 21734 21760
intro 21761
mp 21731 21732 21762
intro 21763
mp 21674 2568 21764
intro 21765
mp 21676 21723 21766
intro 21767
dne 21768
mp 21674 2568 21769
intro 21770
gen 21771
mp 640 21663 21772
intro 21773
dne 21774
intro 21775
mp 643 2568 16146
intro 21777
dne 21778
mp 635 21776 21779
mp 21657 2568 21780
intro 21781
gen 21782
mp 646 2568 21783
intro 21784
dne 21785
intro 21786
gen 21787
mp 21607 21646 21788
gen 21789
mp 649 21595 21790
intro 21791
spec 213 1 2568
mp 207 21793 20685
intro 21794
gen 21795
mp 630 21792 21796
intro 21797
= 878 19933
imp 21799 89
all 21800
imp 21801 89
imp 21802 89
all 21803
imp 21804 89
= 19075 18948
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
spec 21810 1 2568
= 608 606
spec 21800 5 2568
+ 142 6543
= 1 21816
refl 606
law 21818
subst 21817 606 608 2568 21819
mp 21814 21815 21820
intro 21821
mp 21802 21813 21822
intro 21823
mp 21812 2568 21824
intro 21825
gen 21826
mp 611 2568 21827
intro 21828
dne 21829
mp 21805 2568 21830
intro 21831
gen 21832
mp 614 2568 21833
intro 21834
dne 21835
intro 21836
gen 21837
gen 21838
gen 21839
mp 628 21798 21840
intro 21841
= 607 127
imp 21843 89
all 21844
imp 21845 89
+ 127 161
= 607 21847
imp 21848 89
all 21849
imp 21850 89
= 607 161
imp 21852 89
all 21853
imp 21854 89
= 800 8689
imp 21856 89
all 21857
imp 21858 89
= 800 142
imp 21860 89
all 21861
imp 21862 89
imp 21859 21863
imp 20113 21864
= 966 18
imp 21866 89
all 21867
imp 21868 89
= 966 17
imp 21870 89
all 21871
imp 21872 89
imp 21869 21873
imp 20154 21874
all 21875
spec 591 127 2568
spec 21876 17 21877
spec 21865 163 21878
= 163 163
spec 21853 5 2568
refl 163
law 21882
mp 21880 21881 21883
intro 21884
mp 21855 21879 21885
= 506 593
spec 21849 1 2568
= 605 1
= 1 21847
refl 593
law 21891
subst 21890 593 594 2568 21892
+ 0 605
= 1 21894
= 21894 1
+ 0 1630
spec 3 1630 2568
= 21894 2
refl 594
law 21900
subst 21899 506 1630 11903 21901
subst 21896 21897 1630 21898 21902
subst 21895 594 1630 21903 21901
subst 21889 1630 594 21904 11903
subst 21889 594 593 21893 21905
mp 21887 21888 21906
intro 21907
mp 21851 21886 21908
mp 21846 2568 21909
intro 21910
gen 21911
mp 597 2568 21912
intro 21913
dne 21914
mp 510 2568 21915
intro 21916
gen 21917
mp 600 2568 21918
intro 21919
dne 21920
intro 21921
gen 21922
gen 21923
mp 604 21842 21924
intro 21925
= 506 4585
imp 21927 89
all 21928
imp 21929 89
= 607 17
imp 21931 89
all 21932
imp 21933 89
= 607 18
imp 21935 89
all 21936
imp 21937 89
imp 21938 5663
imp 21934 21939
= 800 17
imp 21941 89
all 21942
imp 21943 89
= 800 18
imp 21945 89
all 21946
imp 21947 89
imp 21948 20113
imp 21944 21949
all 21950
spec 586 17 2568
spec 21951 1 21952
spec 21940 5 21953
mp 514 21954 2568
subst 5663 8 13 10617 2568
mp 21930 21955 21956
intro 21957
intro 21958
gen 21959
gen 21960
gen 21961
mp 592 21926 21962
intro 21963
= 607 831
imp 21965 89
all 21966
= 800 127
imp 21968 89
all 21969
imp 21970 89
+ 20286 1
= 21972 142
imp 21973 89
all 21974
imp 21975 89
spec 102 142 2568
subst 20154 0 17 21485 21977
intro 21978
= 128 0
imp 21980 89
all 21981
imp 21982 89
spec 577 17 2568
+ 0 142
= 20038 21985
imp 21986 89
all 21987
imp 21988 89
+ 0 5
= 11116 21990
imp 21991 89
all 21992
imp 21993 89
= 143 0
imp 21995 89
all 21996
imp 21997 89
imp 21994 21998
+ 1804 1
= 22000 18
imp 22001 89
all 22002
imp 22003 89
imp 22004 8876
all 22005
spec 181 17 2568
spec 22006 0 22007
spec 21999 127 22008
= 21972 21985
imp 22010 89
all 22011
imp 22012 89
= 20038 20286
imp 22014 89
all 22015
imp 22016 89
+ 698 142
= 20052 22018
imp 22019 89
all 22020
imp 22021 89
+ 22018 1
= 22023 5
imp 22024 89
all 22025
imp 22026 89
imp 22027 20064
imp 22022 22028
+ 0 127
spec 20079 831 20080
spec 22029 22030 22031
= 799 831
= 2447 1
imp 22034 20064
spec 125 799 2568
spec 22035 831 22036
= 1 20286
spec 6125 17 6126
refl 831
law 22040
subst 22038 831 799 22039 22041
mp 22033 22037 22042
mp 22017 22032 22043
= 143 21985
imp 22045 89
all 22046
imp 22047 89
= 22023 698
imp 22049 89
all 22050
imp 22051 89
imp 8616 22027
imp 22052 22053
+ 963 698
+ 22055 1
= 22056 17
imp 22057 89
all 22058
imp 22059 89
= 22056 5
imp 22061 89
all 22062
imp 22063 89
imp 123 22064
imp 22060 22065
all 22066
spec 140 831 2568
spec 22067 127 22068
spec 22054 22030 22069
mp 21976 22070 2568
= 127 22030
spec 9918 22030 9919
= 1 21985
spec 3 127 2568
refl 22030
law 22076
subst 22074 22030 127 22075 22077
mp 22072 22073 22078
mp 22048 22071 22079
mp 22013 22044 22080
mp 21989 22009 22081
mp 21983 21984 22082
mp 547 21979 22083
intro 22084
= 16214 142
imp 22086 89
all 22087
imp 22088 89
= 21972 797
imp 22090 89
all 22091
imp 22092 89
= 22023 7020
imp 22094 89
all 22095
imp 22096 89
= 7021 5
imp 22098 89
all 22099
imp 22100 89
imp 22101 22027
imp 22097 22102
spec 22067 607 22068
spec 22103 127 22104
= 831 607
= 20286 1
imp 22107 22027
spec 125 831 2568
spec 22108 607 22109
= 1 797
refl 607
law 22112
subst 22111 607 831 2568 22113
mp 22106 22110 22114
mp 22093 22105 22115
= 6544 142
imp 22117 89
all 22118
imp 22119 89
= 16214 6543
imp 22121 89
all 22122
imp 22123 89
= 7021 18761
imp 22125 89
all 22126
imp 22127 89
+ 18761 1
= 22129 5
imp 22130 89
all 22131
imp 22132 89
imp 22133 22101
imp 22128 22134
+ 19467 1
= 22136 17
imp 22137 89
all 22138
imp 22139 89
= 22136 5
imp 22141 89
all 22142
imp 22143 89
imp 123 22144
imp 22140 22145
all 22146
spec 140 607 2568
spec 22147 605 22148
spec 22135 127 22149
= 7015 963
imp 22151 89
all 22152
imp 22153 89
= 7021 964
imp 22155 89
all 22156
imp 22157 89
imp 123 22158
imp 22154 22159
= 8634 1531
imp 22161 89
all 22162
imp 22163 89
+ 19475 1
= 22165 16448
imp 22166 89
all 22167
imp 22168 89
imp 123 22169
imp 22164 22170
all 22171
= 3543 127
imp 22173 89
all 22174
imp 22175 89
+ 19472 1
= 22177 163
imp 22178 89
all 22179
imp 22180 89
imp 123 22181
imp 22176 22182
all 22183
all 22184
spec 172 142 2568
spec 22185 142 22186
spec 22172 1 22187
spec 22160 5 22188
spec 107 142 2568
mp 7007 22189 22190
imp 1122 1691
spec 221 5 2568
spec 22192 1 22193
mp 215 22194 2568
mp 219 22191 22195
mp 22124 22150 22196
= 605 127
= 6543 1
imp 22199 22133
spec 125 605 2568
spec 22200 127 22201
mp 22198 22202 2568
mp 22120 22197 22203
mp 22089 22116 22204
mp 21976 22085 22205
mp 21971 2568 22206
intro 22207
= 966 142
imp 22209 89
all 22210
imp 22211 89
spec 22210 1 2568
= 19933 20286
= 10895 6124
= 964 142
imp 22215 22216
+ 1 19475
= 22218 13
= 19475 5
imp 22219 22220
all 22221
spec 46 800 2568
spec 22222 127 22223
spec 22217 142 22224
= 965 1
+ 6543 800
+ 18761 964
= 22228 1
* 698 25
* 963 150
= 22231 1
= 22231 966
refl 22230
law 22234
subst 22233 25 5 2568 22235
subst 22232 797 20286 2568 22236
= 1 22231
* 963 128
+ 18761 966
= 22239 22240
* 1531 8
+ 16448 13493
= 22242 22243
all 22244
spec 74 698 2568
spec 22245 17 22246
spec 22241 1 22247
subst 22238 22230 22227 22248 22235
subst 22229 22230 20286 22237 22249
= 965 10895
= 1 18761
refl 6543
law 22253
subst 22252 6543 142 2568 22254
refl 19933
law 22256
subst 22251 142 6543 22255 22257
subst 22226 22227 20286 22250 22258
mp 22214 22225 22259
mp 21968 22213 22260
intro 22261
mp 22212 2568 22262
intro 22263
gen 22264
mp 122 2568 22265
intro 22266
dne 22267
mp 21971 2568 22268
intro 22269
mp 215 22208 22270
intro 22271
dne 22272
mp 21971 2568 22273
intro 22274
gen 22275
mp 21967 2568 22276
intro 22277
dne 22278
mp 21934 2568 22279
intro 22280
gen 22281
mp 509 2568 22282
intro 22283
dne 22284
intro 22285
intro 22286
gen 22287
gen 22288
gen 22289
mp 587 21964 22290
intro 22291
spec 228 0 6640
mp 576 22293 2568
mp 112 22294 7090
intro 22295
gen 22296
mp 578 22292 22297
intro 22298
intro 6374
gen 22300
mp 572 22299 22301
intro 22302
mp 549 2568 21489
mp 289 2568 21482
spec 556 5 2568
mp 545 2568 20788
intro 22307
dne 22308
mp 543 22306 22309
intro 22310
mp 558 22305 22311
intro 22312
intro 22313
mp 562 22304 22314
intro 22315
intro 22316
gen 22317
gen 22318
gen 22319
gen 22320
mp 570 22303 22321
intro 22322
imp 316 430
spec 531 5 2568
spec 22324 1 22325
mp 529 22326 16323
intro 22327
gen 22328
intro 22329
gen 22330
mp 541 22323 22331
intro 22332
spec 504 1 2568
mp 501 2568 2568
intro 22335
intro 22336
mp 503 22334 22337
intro 22338
dne 22339
mp 300 2568 2568
intro 22341
intro 22342
mp 302 2568 22343
intro 22344
dne 22345
mp 297 2568 2568
intro 22347
intro 22348
mp 299 22346 22349
intro 22350
dne 22351
spec 296 1 22352
mp 240 22353 2568
mp 248 22354 2568
imp 514 420
imp 285 22356
spec 518 1 2568
spec 517 5 22358
spec 22357 17 22359
mp 338 22360 2568
mp 285 22361 2568
mp 307 22355 22362
intro 22363
intro 22364
intro 22365
gen 22366
mp 496 6369 22367
intro 22368
mp 499 22340 22369
intro 22370
mp 523 2568 2568
intro 22372
intro 22373
mp 525 2568 22374
intro 22375
dne 22376
mp 523 22371 22377
intro 22378
mp 525 2568 18315
intro 22380
dne 22381
mp 338 22379 22382
intro 22383
mp 528 2568 18309
intro 22385
dne 22386
mp 526 22384 22387
intro 22388
mp 528 2568 6371
intro 22390
dne 22391
mp 240 22389 22392
intro 22393
mp 529 22394 2568
intro 22395
gen 22396
gen 22397
mp 532 22333 22398
intro 22399
= 11279 17
spec 21969 59 2568
* 698 69
= 22403 1
* 6543 5
= 22405 1
= 22405 64
refl 11278
law 22408
subst 22407 605 127 2568 22409
subst 22406 506 17 2568 22410
= 1 22405
* 6543 1
* 698 70
= 22413 22414
spec 10924 5 10925
spec 22415 1 22416
subst 22412 11278 11279 22417 22409
subst 22404 11278 17 22411 22418
mp 22401 22402 22419
intro 22420
mp 21971 2568 22421
intro 22422
gen 22423
mp 509 2568 22424
intro 22425
dne 22426
mp 21934 2568 22427
intro 22428
gen 22429
mp 509 2568 22430
intro 22431
dne 22432
intro 22433
intro 22434
gen 22435
gen 22436
gen 22437
mp 519 22400 22438
intro 22439
mp 338 6667 2568
mp 240 22441 2568
mp 248 22442 2568
mp 1072 22443 2568
intro 22444
intro 22445
intro 22446
gen 22447
mp 496 6375 22448
intro 22449
intro 22450
mp 500 2568 22451
spec 492 1 2568
mp 240 22453 2568
mp 431 22454 2568
imp 289 520
imp 240 22456
spec 22457 1 2568
mp 240 22458 2568
mp 248 22459 2568
mp 338 22460 2568
intro 22461
mp 248 2568 2568
intro 22463
intro 22464
mp 483 2568 22465
intro 22466
dne 22467
mp 248 22462 22468
intro 22469
mp 483 2568 6371
intro 22471
dne 22472
mp 240 22470 22473
intro 22474
mp 484 2568 2568
intro 22476
intro 22477
mp 486 2568 22478
intro 22479
dne 22480
mp 484 22475 22481
intro 22482
mp 486 2568 18315
intro 22484
dne 22485
mp 338 22483 22486
intro 22487
mp 487 22488 2568
mp 89 2568 22489
intro 22490
gen 22491
mp 489 22455 22492
intro 22493
dne 22494
intro 22495
dne 22496
intro 22497
mp 496 2568 2568
intro 22499
intro 22500
mp 498 2568 22501
intro 22502
dne 22503
mp 496 22498 22504
intro 22505
mp 498 2568 6371
intro 22507
dne 22508
mp 240 22506 22509
intro 22510
mp 499 22511 2568
intro 22512
mp 501 22452 22513
intro 22514
gen 22515
mp 505 22440 22516
intro 22517
spec 453 1 2568
mp 240 22519 2568
mp 431 22520 2568
imp 289 89
imp 240 22522
imp 22523 89
imp 22524 89
imp 307 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
spec 22528 1 2568
spec 465 1 2568
spec 464 5 22532
mp 338 22533 2568
spec 18268 5 18269
mp 686 22535 16697
mp 1277 22536 16874
intro 22537
mp 462 22534 22538
mp 206 22539 7123
intro 22540
mp 7085 7091 22541
mp 470 7083 22542
mp 7079 22543 16918
mp 240 2568 22544
mp 462 16869 22538
mp 219 7225 22546
mp 442 22547 2568
mp 248 22545 22548
intro 22549
mp 484 18313 22550
intro 22551
mp 487 22531 22552
intro 22553
intro 22554
mp 442 2568 2568
intro 22556
intro 22557
mp 444 2568 22558
intro 22559
dne 22560
mp 442 22555 22561
intro 22562
mp 423 2568 2568
intro 22564
intro 22565
mp 444 2568 22566
intro 22567
dne 22568
mp 423 22563 22569
intro 22570
mp 445 2568 2568
intro 22572
intro 22573
mp 447 2568 22574
intro 22575
dne 22576
mp 445 22571 22577
intro 22578
mp 447 2568 18315
intro 22580
dne 22581
mp 338 22579 22582
intro 22583
mp 448 22584 2568
mp 22530 2568 22585
intro 22586
gen 22587
mp 450 22521 22588
intro 22589
dne 22590
intro 22591
intro 22592
gen 22593
mp 493 22518 22594
intro 22595
= 1327 17
imp 22597 89
all 22598
imp 22599 89
= 128 163
imp 22601 89
all 22602
imp 22603 89
= 143 161
imp 22605 89
all 22606
imp 22607 89
= 162 5
imp 22609 89
all 22610
imp 22611 89
imp 22612 1876
imp 22608 22613
spec 8879 70 8880
spec 22614 5 22615
= 143 605
imp 22617 89
all 22618
imp 22619 89
imp 470 22620
spec 476 17 2568
spec 22621 1 22622
mp 470 22623 16915
mp 22604 22616 22624
imp 20377 22612
spec 125 70 2568
spec 22626 5 22627
mp 417 22628 2568
mp 22600 22625 22629
intro 22630
= 163 506
subst 22632 1 0 2568 16293
subst 20377 18701 0 20394 22633
subst 740 70 0 22634 20390
mp 461 2568 22635
intro 22636
mp 207 22631 22637
mp 132 2568 22638
intro 22639
gen 22640
mp 419 2568 22641
intro 22642
dne 22643
intro 22644
intro 22645
gen 22646
gen 22647
mp 481 22596 22648
intro 22649
+ 7129 1
= 22651 69
imp 22652 89
all 22653
imp 22654 89
= 25 7129
imp 22656 89
all 22657
imp 22658 89
= 128 11235
imp 22660 89
all 22661
imp 22662 89
+ 11235 1
= 22664 5
imp 22665 89
all 22666
imp 22667 89
imp 22668 136
imp 22663 22669
spec 9882 7128 9883
spec 22670 59 22671
= 5 7128
spec 7189 7128 7190
mp 22673 22674 7139
mp 22659 22672 22675
= 22664 163
imp 22677 89
all 22678
imp 22679 89
imp 470 22680
imp 5786 22681
= 162 605
imp 22683 89
all 22684
imp 22685 89
imp 123 22686
imp 6997 22687
all 22688
spec 6552 5 6553
spec 22689 51 22690
spec 22682 1 22691
mp 9090 22692 9092
mp 470 22693 2568
mp 22655 22676 22694
intro 22695
gen 22696
gen 22697
mp 477 22650 22698
intro 22699
mp 206 2568 16898
intro 22701
intro 22702
intro 22703
gen 22704
gen 22705
mp 466 22700 22706
intro 22707
= 1 910
refl 48
law 22710
subst 22709 48 5 2568 22711
subst 740 48 0 19355 22712
mp 461 2568 22713
intro 22714
gen 22715
mp 457 2568 22716
intro 22717
dne 22718
intro 22719
gen 22720
mp 460 22708 22721
intro 22722
imp 1128 89
imp 423 22724
imp 22725 89
imp 22726 89
imp 307 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
spec 22730 1 2568
mp 442 22564 2568
intro 22734
mp 445 18313 22735
intro 22736
mp 448 22733 22737
intro 22738
mp 22732 2568 22739
intro 22740
dne 22741
intro 22742
intro 22743
gen 22744
mp 427 6369 22745
intro 22746
mp 430 2568 22747
intro 22748
dne 22749
intro 22750
intro 22751
gen 22752
mp 454 22723 22753
intro 22754
imp 741 431
imp 373 22756
imp 514 22757
spec 435 5 2568
spec 22758 1 22759
mp 420 22760 2568
mp 422 22761 18258
imp 5659 741
spec 204 5 2568
spec 22763 1 22764
mp 201 22765 2568
mp 202 22762 22766
intro 22767
intro 22768
intro 22769
gen 22770
gen 22771
mp 441 22755 22772
intro 22773
mp 427 2568 2568
intro 22775
intro 22776
mp 429 2568 22777
intro 22778
dne 22779
spec 426 5 22780
mp 420 22781 2568
mp 422 22782 2568
mp 119 2568 22783
intro 22784
intro 22785
intro 22786
intro 22787
gen 22788
gen 22789
mp 436 22774 22790
intro 22791
mp 553 7149 16368
mp 7148 22793 7155
mp 411 2568 22794
intro 22795
= 25 235
imp 22797 89
all 22798
imp 22799 89
imp 136 1052
imp 1108 22801
spec 17440 5 17441
spec 22802 235 22803
mp 383 22804 2568
= 8 235
imp 22806 89
all 22807
imp 22808 89
spec 9882 1 9883
spec 138 235 22810
mp 123 22811 2568
subst 17107 17 51 2568 2568
mp 262 17093 22813
subst 424 1 51 22814 6347
spec 269 51 2568
subst 22809 51 1 22815 22816
mp 22809 22812 22817
mp 22800 22805 22818
mp 17835 17836 22819
intro 22820
dne 22821
mp 411 2568 22822
intro 22823
mp 373 22796 22824
intro 22825
dne 22826
mp 411 2568 22827
intro 22828
spec 369 1 2568
subst 17107 17 0 2568 2568
mp 367 22830 22831
subst 136 1 235 22832 2568
mp 22800 22805 22833
mp 17835 17836 22834
intro 22835
dne 22836
mp 411 2568 22837
intro 22838
mp 16350 22829 22839
intro 22840
dne 22841
intro 22842
mp 123 22843 6601
intro 22844
mp 402 22845 6609
intro 22846
mp 404 22847 6617
intro 22848
mp 383 22849 6625
intro 22850
mp 407 22851 2568
intro 22852
intro 22853
gen 22854
gen 22855
gen 22856
mp 416 22792 22857
intro 22858
all 16950
imp 22860 89
imp 334 354
imp 240 22862
all 22863
imp 22864 89
imp 22861 22865
imp 22866 89
imp 22867 89
imp 330 22868
imp 22869 89
= 70 0
imp 22871 89
all 22872
imp 22873 89
imp 289 354
imp 240 22875
all 22876
imp 22877 89
imp 22874 22878
imp 22879 89
imp 22880 89
imp 281 22881
imp 22882 89
imp 363 119
imp 22883 22884
all 22885
spec 320 0 2568
spec 22886 1 22887
spec 22885 235 22888
mp 364 2568 2568
intro 22890
intro 22891
mp 366 2568 22892
intro 22893
dne 22894
mp 353 22895 18271
mp 363 22889 22896
spec 349 0 2568
mp 22861 22898 16963
mp 22870 22897 22899
intro 22900
gen 22901
mp 370 22859 22902
intro 22903
mp 326 2568 2568
imp 240 201
imp 2109 22906
spec 11992 235 11993
spec 22907 1 22908
mp 334 22909 2568
mp 240 22910 2568
mp 195 11983 22911
intro 22912
intro 22913
intro 22914
gen 22915
mp 342 22905 22916
intro 22917
mp 345 17553 22918
intro 22919
intro 22920
gen 22921
mp 350 22904 22922
intro 22923
mp 123 15995 17058
mp 274 16671 2568
mp 219 22925 22926
mp 119 2568 22927
intro 22928
mp 315 2568 6371
intro 22930
dne 22931
mp 240 22353 22932
mp 248 22933 2568
mp 307 2568 2568
intro 22935
intro 22936
mp 312 16677 22937
intro 22938
dne 22939
mp 307 22934 22940
intro 22941
dne 22942
mp 119 2568 22943
intro 22944
mp 482 22929 22945
intro 22946
dne 22947
mp 119 2568 22948
intro 22949
mp 302 2568 6654
intro 22951
dne 22952
mp 281 16684 22953
mp 201 22954 2568
mp 285 2568 2568
intro 22956
intro 22957
mp 299 22346 22958
intro 22959
dne 22960
mp 285 22955 22961
intro 22962
dne 22963
mp 119 2568 22964
intro 22965
mp 274 22950 22966
intro 22967
dne 22968
intro 22969
intro 22970
gen 22971
gen 22972
gen 22973
mp 321 22924 22974
intro 22975
mp 201 2568 21401
intro 22977
dne 22978
intro 22979
gen 22980
gen 22981
mp 277 22976 22982
intro 22983
mp 219 7225 22195
subst 424 1 5 2568 6347
mp 119 7191 22986
mp 123 2568 22987
intro 22988
mp 442 22985 22989
intro 22990
gen 22991
gen 22992
mp 273 22984 22993
intro 22994
gen 21475
mp 270 22995 22996
intro 22997
mp 233 2568 2568
intro 22999
intro 23000
mp 261 2568 23001
intro 23002
dne 23003
mp 231 23004 7152
intro 23005
gen 23006
mp 264 22998 23007
intro 23008
spec 7501 1 7502
spec 11991 5 23010
spec 8071 1 8072
mp 123 23012 2568
mp 202 23013 2568
mp 201 23011 23014
mp 219 23015 2568
mp 7483 7484 23016
intro 23017
dne 23018
intro 23019
intro 23020
gen 23021
gen 23022
mp 230 23009 23023
intro 23024
mp 207 21793 2568
spec 2262 1 2568
+ 696 5
= 23028 1
= 1 148
refl 150
law 23031
subst 23030 150 17 2568 23032
subst 548 17 150 23033 2654
= 23028 143
+ 51 3645
+ 127 208
+ 142 6
= 1 23038
= 23038 1
+ 142 5331
= 23041 1
+ 51 8689
= 23043 265
spec 6125 1 6126
refl 17977
law 23046
subst 23044 128 3645 23045 23047
+ 142 265
+ 51 143
= 23049 23050
spec 10816 51 10817
spec 23051 1 23052
subst 23042 17977 23036 23048 23053
= 23038 143
refl 23037
law 23056
subst 23055 208 265 12971 23057
subst 23040 18010 23036 23054 23058
subst 23039 23037 23036 23059 23057
+ 6096 5
= 23061 1
+ 6096 1
= 23063 23050
spec 5335 127 5336
spec 23064 1 23065
subst 23062 17977 23036 23048 23066
= 23028 13
refl 719
law 23069
subst 23068 631 6094 6145 23070
subst 23029 17976 23036 23067 23071
subst 23029 23036 23037 23060 23072
subst 23035 208 5 13677 23073
subst 23029 150 17 23034 23074
mp 11986 23027 23075
intro 23076
mp 2264 2568 23077
intro 23078
gen 23079
mp 211 23026 23080
intro 23081
dne 23082
mp 11989 2568 23083
intro 23084
= 127 128
subst 23086 0 1 16893 20198
subst 4537 25 5 2568 23087
mp 37 2568 23088
intro 23089
dne 23090
mp 11989 2568 23091
intro 23092
mp 207 23085 23093
intro 23094
dne 23095
mp 11989 2568 23096
intro 23097
gen 23098
mp 122 2568 23099
intro 23100
dne 23101
intro 23102
intro 23103
gen 23104
gen 23105
mp 226 23025 23106
intro 23107
= 8 183
imp 23109 89
all 23110
imp 23111 89
imp 274 23112
all 23113
imp 221 23114
all 23115
imp 112 89
imp 23117 576
all 23118
ind 221
mp 112 2568 7090
intro 23121
dne 23122
intro 23123
gen 23124
mp 23119 23120 23125
= 25 631
imp 23127 89
all 23128
imp 23129 89
spec 190 1 2568
spec 189 17 23131
imp 14504 1724
spec 23133 1 2568
imp 1876 4550
spec 190 17 2568
spec 23135 1 23136
mp 136 23137 2568
subst 4468 208 5 13677 23138
mp 11989 2568 23139
intro 23140
mp 1122 23134 23141
mp 1691 23132 23142
subst 14500 208 5 13677 23143
mp 23130 2568 23144
intro 23145
gen 23146
mp 211 23026 23147
intro 23148
dne 23149
mp 23112 2568 23150
intro 23151
spec 112 6 2568
subst 14438 0 1 16893 23153
mp 23112 2568 23154
intro 23155
mp 207 23152 23156
intro 23157
dne 23158
intro 23159
gen 23160
intro 23161
gen 23162
mp 23116 23126 23163
mp 222 23108 23164
intro 23165
= 208 0
imp 23167 89
= 6 208
imp 23169 89
all 23170
imp 23171 89
imp 23168 23172
imp 213 23173
all 23174
imp 16602 89
= 0 208
imp 23177 89
all 23178
imp 23179 89
imp 23176 23180
ind 213
mp 16602 2568 7122
intro 23183
dne 23184
intro 23185
mp 23181 23182 23186
spec 23170 1 2568
mp 17920 23188 17925
intro 23189
intro 23190
intro 23191
gen 23192
mp 23175 23187 23193
mp 214 23166 23194
intro 23195
mp 201 23011 2568
spec 125 1 2568
spec 124 5 23198
mp 424 23199 19335
mp 219 23197 23200
mp 7483 7484 23201
intro 23202
intro 23203
gen 23204
gen 23205
mp 205 23196 23206
intro 23207
nz 1
law 23209
+ 5 208
= 23211 12929
+ 1 6
= 23213 5322
= 6 0
imp 23214 23215
+ 1 183
= 23217 13
= 183 5
imp 23218 23219
all 23220
spec 46 208 2568
spec 23221 0 23222
spec 23216 5 23223
+ 17 6
= 23225 1
subst 12909 5 12929 20298 2568
+ 17 5331
= 23228 1
+ 17 265
= 23230 12918
spec 10659 51 10660
spec 23231 1 23232
subst 23229 5333 12906 12916 23233
= 23225 25
refl 23211
law 23236
subst 23235 208 265 12971 23237
subst 23226 11849 12906 23234 23238
subst 23226 12906 7 12948 23239
subst 23226 7 12929 23227 23240
mp 23212 23224 23241
mp 23167 23210 23242
mp 89 2568 23243
intro 23244
gen 23245
mp 194 2568 23246
intro 23247
dne 23248
intro 23249
gen 23250
mp 197 23208 23251
intro 23252
spec 18161 1 2568
+ 631 5
= 23255 208
subst 765 5 25 20173 6992
= 23255 1
+ 51 42
s 25
= 1 3412
= 3412 1
+ 42 51
+ 858 51
= 23264 1
+ 1 5707
spec 11850 17 11852
+ 1 5710
+ 5 5714
= 23269 8
refl 23268
law 23271
subst 23270 5710 5707 5713 23272
= 19978 10657
spec 22 17 10363
spec 23274 51 23275
subst 23265 23268 23266 23273 23276
subst 23265 23266 23259 23267 23277
s 42
= 1 23264
+ 42 0
s 23281
+ 858 0
s 23283
= 23284 208
add0 42
law 23286
refl 23282
law 23288
subst 23285 23281 42 23287 23289
addS 42 0
law 23291
subst 23265 23282 23279 23290 23292
refl 23263
law 23294
subst 23280 23263 23279 23293 23295
= 3412 208
refl 23260
law 23298
subst 23297 25 42 19557 23299
subst 23262 23279 23263 23296 23300
subst 23262 23263 23259 23278 23301
subst 23261 23260 23259 23302 23299
+ 6094 5
= 23304 1
+ 51 150
= 23306 265
refl 12918
law 23308
subst 23307 25 42 19557 23309
spec 17978 1 17979
subst 23305 12918 23259 23310 23311
= 23255 13
refl 184
law 23314
subst 23313 183 5707 5741 23315
subst 23258 12917 23259 23312 23316
subst 23258 23259 23260 23303 23317
subst 23256 25 5 23257 23318
mp 185 23254 23319
intro 23320
mp 18163 2568 23321
intro 23322
gen 23323
mp 122 2568 23324
intro 23325
dne 23326
intro 23327
gen 23328
gen 23329
mp 191 23253 23330
intro 23331
spec 145 1 2568
+ 128 5
= 23334 18
= 11116 128
= 8689 127
imp 23336 23337
= 8565 8
= 8564 5
imp 23339 23340
all 23341
spec 40 128 2568
spec 23342 17 23343
spec 23338 5 23344
+ 8689 17
= 23346 1
+ 1 858
+ 148 5
= 1 23349
= 23349 1
+ 796 5
= 23352 1
+ 5 3645
spec 32 127 10675
+ 17 8689
= 23356 25
refl 10657
law 23358
subst 23357 128 3645 23045 23359
+ 17 143
= 19987 23361
spec 10320 127 10321
spec 23362 1 23363
subst 23353 10657 23354 23360 23364
subst 23353 23354 23348 23355 23365
= 23349 13
refl 174
law 23368
subst 23367 150 858 19840 23369
subst 23351 19978 23348 23366 23370
subst 23350 174 23348 23371 23369
+ 3645 5
+ 19887 17
= 23374 1
+ 1 150
+ 5 148
= 23377 8
refl 23376
law 23379
subst 23378 150 858 19840 23380
+ 19887 1
= 23382 10825
spec 22 127 10363
spec 23383 5 23384
subst 23375 23376 23348 23381 23385
= 23346 42
refl 23334
law 23388
subst 23387 128 3645 23045 23389
subst 23347 23373 23348 23386 23390
subst 23347 23348 174 23372 23391
subst 23347 174 18 2568 23392
mp 23335 23345 23393
mp 129 23333 23394
intro 23395
mp 147 2568 23396
intro 23397
gen 23398
mp 177 2568 23399
intro 23400
dne 23401
intro 23402
gen 23403
gen 23404
gen 23405
mp 182 23332 23406
intro 23407
= 6035 161
imp 23409 89
all 23410
imp 23411 89
= 6047 5875
imp 23413 89
all 23414
imp 23415 89
+ 5942 607
+ 5875 23417
= 23418 161
spec 23414 23417 2568
+ 5947 64
+ 5894 23421
= 23422 1630
= 1 10205
refl 1804
law 23425
subst 23424 1804 142 2568 23426
subst 9745 142 1804 23427 9747
* 10205 5
+ 5947 23429
+ 5894 23430
* 10205 1
= 23431 23432
= 1 8689
refl 128
law 23435
subst 23434 128 17 2568 23436
subst 548 17 128 23437 2654
= 23431 1
+ 5942 2008
+ 10246 23440
+ 64 23441
* 1804 128
* 10205 8689
= 1 23444
= 23444 1
* 19894 3645
+ 17 963
* 23448 19887
= 23449 1
+ 64 5942
+ 10246 2008
+ 23451 23452
+ 5779 5947
+ 1465 7534
+ 23454 23455
= 23456 1
+ 5942 23452
+ 64 23458
+ 5947 23455
+ 5779 23460
= 23461 11068
+ 5947 10290
+ 1465 5948
= 23463 23464
spec 13375 10246 13376
spec 23465 2008 23466
refl 23459
law 23468
subst 23462 23458 23441 23467 23469
+ 23454 1
+ 5779 5948
= 23471 23472
spec 11182 5942 11183
spec 23473 23452 23474
subst 23457 23459 23442 23470 23475
* 5 3645
* 698 3645
+ 23477 23478
* 17 19887
* 963 19887
+ 23480 23481
= 23482 1
+ 23451 23478
+ 23454 23481
= 23485 23471
= 23481 1
+ 800 5875
+ 964 5894
= 23489 1
+ 10246 5875
+ 1465 5894
= 23492 10290
spec 10889 127 10890
refl 23491
law 23495
subst 23493 5875 2008 23494 23496
+ 1 5894
= 23489 23498
refl 23488
law 23500
subst 23499 800 10246 10891 23501
subst 23490 23491 23452 23497 23502
* 963 8
+ 964 966
= 23504 23505
spec 22245 1 22246
spec 23506 127 23507
subst 23487 23488 23452 23503 23508
refl 23484
law 23510
subst 23486 23478 23452 23509 23511
+ 1 23481
= 23482 23513
= 23480 1
+ 59 5942
+ 69 5947
= 23517 5949
refl 23516
law 23519
subst 23518 59 64 7179 23520
spec 10428 1 10429
spec 72 127 23522
subst 23515 23516 23451 23521 23523
refl 23479
law 23525
subst 23514 23477 23451 23524 23526
subst 23483 23484 23453 23512 23527
* 23448 1
+ 70 966
= 23529 23530
* 150 1
+ 506 59
= 23532 23533
all 23534
spec 80 5 2568
spec 23535 698 23536
spec 23531 3645 23537
subst 23450 23479 23453 23528 23538
subst 23450 23453 23442 23476 23539
* 19894 128
* 23448 8689
= 23542 23529
refl 23541
law 23544
subst 23543 128 3645 23045 23545
* 1 8689
= 23444 23547
spec 10521 5 10522
refl 23443
law 23550
subst 23548 1804 19894 23549 23551
subst 23446 23541 23447 23546 23552
subst 23446 23447 23442 23540 23553
subst 23445 23443 23442 23554 23551
+ 10246 5942
+ 64 23556
+ 2008 23557
+ 1465 5947
+ 5779 23559
+ 7534 23560
= 23561 1
+ 2008 23556
+ 64 23563
+ 7534 23559
+ 5779 23565
= 23566 11068
= 23565 1
+ 2008 5942
+ 10246 23569
+ 7534 5947
+ 1465 23571
= 23572 10290
+ 7534 1
+ 1 7534
= 23574 23575
spec 15 2008 2568
spec 23576 5942 23577
refl 23570
law 23579
subst 23573 23569 23440 23578 23580
+ 7534 10290
+ 1465 23574
= 23582 23583
+ 7568 8
+ 7568 1
+ 5 23586
= 23585 23587
all 23588
spec 34 2008 2568
spec 23589 10246 23590
spec 23584 5942 23591
subst 23568 23570 23441 23581 23592
refl 23564
law 23594
subst 23567 23563 23441 23593 23595
+ 7534 11068
+ 5779 23574
= 23597 23598
spec 23589 64 23590
spec 23599 23556 23600
subst 23562 23564 23442 23596 23601
* 1804 1
+ 5942 23603
+ 2008 23604
+ 7534 23430
= 23606 23574
= 23430 1
+ 64 10246
+ 5942 23609
+ 5779 1465
+ 5947 23611
= 23612 1
+ 5942 10246
+ 64 23614
+ 5947 1465
+ 5779 23616
= 23617 11068
spec 5950 10246 5951
refl 23615
law 23620
subst 23618 23614 23556 23619 23621
+ 5947 11068
= 23623 23472
spec 13375 64 13376
spec 23624 10246 23625
subst 23613 23615 23557 23622 23626
= 23430 5948
= 23429 1
* 19894 1
* 23448 5
= 23631 1
+ 59 800
+ 69 964
= 23634 1
+ 64 800
+ 5779 964
= 23637 11068
refl 23636
law 23639
subst 23638 800 10246 10891 23640
= 23634 10895
refl 23633
law 23643
subst 23642 59 64 7179 23644
subst 23635 23636 23609 23641 23645
spec 23531 1 23537
subst 23632 23633 23609 23646 23647
= 23429 64
refl 23603
law 23650
subst 23649 1804 19894 23549 23651
subst 23629 23630 23609 23648 23652
refl 23604
law 23654
subst 23628 23603 23609 23653 23655
subst 23608 23610 23557 23627 23656
refl 23605
law 23658
subst 23607 23604 23557 23657 23659
+ 1 23430
= 23431 23661
+ 5875 23604
refl 23663
law 23664
subst 23662 5875 2008 23494 23665
subst 23439 23605 23558 23660 23666
subst 23439 23558 23442 23602 23667
subst 23439 23442 23443 23555 23668
subst 23433 128 17 23438 23669
subst 23423 1804 142 23428 23670
mp 23419 23420 23671
intro 23672
mp 23416 2568 23673
intro 23674
gen 23675
mp 131 2568 23676
intro 23677
dne 23678
mp 23412 2568 23679
intro 23680
gen 23681
mp 146 2568 23682
intro 23683
dne 23684
intro 23685
intro 23686
gen 23687
gen 23688
gen 23689
gen 23690
mp 173 23408 23691
intro 23692
+ 698 127
+ 23694 1
= 23695 148
imp 23696 89
all 23697
imp 23698 89
+ 963 142
+ 23700 1
= 23701 23694
imp 23702 89
all 23703
imp 23704 89
+ 23694 8
= 23706 148
spec 23703 8 2568
+ 23700 18
= 23709 3645
= 23709 20096
= 23709 1
+ 5 2975
+ 1 23713
+ 1804 128
+ 10205 8689
= 1 23716
= 23716 1
+ 19894 3645
+ 23448 19887
= 23720 1
+ 1 2975
+ 5 23722
spec 32 2975 10675
+ 698 3645
+ 5 23725
+ 963 19887
+ 17 23727
= 23728 25
= 23727 1
+ 1 23694
+ 5 23700
= 23732 8
spec 10521 127 10522
refl 23731
law 23735
subst 23733 23694 2975 23734 23736
+ 1531 8
+ 5 8634
= 23738 23739
all 23740
spec 34 698 2568
spec 23741 1 23742
spec 19515 127 23743
subst 23730 23731 23722 23737 23744
refl 23726
law 23746
subst 23729 23725 23722 23745 23747
+ 23448 1
+ 17 7015
= 23749 23750
spec 10320 698 10321
spec 23751 3645 23752
subst 23721 23726 23723 23748 23753
subst 23721 23723 23714 23724 23754
+ 19894 128
+ 23448 8689
= 23757 23749
refl 23756
law 23759
subst 23758 128 3645 23045 23760
+ 1 8689
= 23716 23762
refl 23715
law 23764
subst 23763 1804 19894 23549 23765
subst 23718 23756 23719 23761 23766
subst 23718 23719 23714 23755 23767
subst 23717 23715 23714 23768 23765
+ 2975 13
+ 20424 4585
= 23771 1
+ 1 19894
+ 127 23773
+ 5 23448
+ 142 23775
= 23776 1
+ 127 19894
+ 1 23778
+ 142 23448
+ 5 23780
= 23781 8
+ 142 25
= 23783 23361
spec 10816 5 10817
spec 23784 698 23785
refl 23779
law 23787
subst 23782 23778 23713 23786 23788
spec 10826 19894 10827
subst 23777 23779 23714 23789 23790
+ 698 13
+ 127 23792
+ 963 4585
+ 142 23794
= 23795 143
= 23794 1
+ 1 1804
+ 5 10205
= 23799 8
refl 23798
law 23801
subst 23800 1804 19894 23549 23802
spec 19515 5 23743
subst 23797 23798 23773 23803 23804
refl 23793
law 23806
subst 23796 23792 23773 23805 23807
+ 20424 1
+ 142 7015
= 23809 23810
= 22000 10813
all 23812
spec 23 127 2568
spec 23813 698 23814
spec 23811 13 23815
subst 23772 23793 23774 23808 23816
subst 23772 23774 23714 23791 23817
+ 2975 8
+ 20424 18
= 23820 23809
refl 23819
law 23822
subst 23821 8 13 10617 23823
+ 1 18
= 23709 23825
refl 23706
law 23827
subst 23826 23694 2975 23734 23828
subst 23712 23819 23770 23824 23829
subst 23712 23770 23714 23818 23830
subst 23712 23714 23715 23769 23831
subst 23711 128 17 23438 23832
subst 23710 1804 142 23428 23833
mp 23707 23708 23834
intro 23835
mp 23705 2568 23836
intro 23837
gen 23838
mp 131 2568 23839
intro 23840
dne 23841
mp 23699 2568 23842
intro 23843
gen 23844
mp 146 2568 23845
intro 23846
dne 23847
intro 23848
intro 23849
gen 23850
gen 23851
gen 23852
gen 23853
mp 160 23693 23854
intro 23855
= 10824 17
spec 6540 8 2568
+ 698 18
= 23859 1
= 23859 13
= 1 8564
subst 23862 8689 127 2568 8696
subst 1207 127 8689 23863 17368
+ 1 19887
+ 8564 5
= 1 23866
= 23866 1
+ 8883 5
= 23869 1
+ 5 6124
spec 32 142 10675
+ 17 1804
= 23873 25
spec 10584 1 10585
refl 10825
law 23876
subst 23874 143 6124 23875 23877
+ 17 6538
= 19999 23879
spec 10320 142 10321
spec 23880 1 23881
subst 23870 10825 23871 23878 23882
subst 23870 23871 23865 23872 23883
= 23866 13
spec 10584 5 10585
refl 11116
law 23887
subst 23885 8689 19887 23886 23888
subst 23868 23382 23865 23884 23889
subst 23867 11116 23865 23890 23888
+ 142 13
+ 698 4585
= 23893 1
+ 5 8564
= 23895 8
refl 23762
law 23897
subst 23896 8689 19887 23886 23898
spec 19516 1 19517
spec 10815 5 23900
subst 23894 23762 23865 23899 23901
= 23859 6538
refl 10824
law 23904
subst 23903 8 13 10617 23905
subst 23860 23892 23865 23902 23906
subst 23860 23865 11116 23891 23907
subst 23861 8689 127 23864 23908
subst 23860 128 17 23438 23909
mp 23857 23858 23910
intro 23911
mp 6542 2568 23912
intro 23913
gen 23914
mp 131 2568 23915
intro 23916
dne 23917
mp 1199 2568 23918
intro 23919
gen 23920
mp 131 2568 23921
intro 23922
dne 23923
intro 23924
intro 23925
gen 23926
gen 23927
gen 23928
mp 141 23856 23929
intro 23930
= 12929 1
spec 121 0 2568
= 5717 1
subst 23934 5 1 2568 12933
mp 23932 23933 23935
intro 23936
intro 23937
gen 23938
gen 23939
mp 126 23931 23940
intro 23941
= 5496 208
spec 115 51 2568
= 1 6
subst 23945 208 265 12971 17925
subst 12957 265 208 23946 12955
mp 23943 23944 23947
intro 23948
gen 23949
mp 118 23942 23950
intro 23951
spec 110 1 2568
mp 3 23953 20795
intro 23954
gen 23955
mp 113 23952 23956
intro 23957
= 5322 1
spec 105 0 2568
mp 23959 23960 12961
intro 23961
gen 23962
mp 108 23958 23963
intro 23964
= 16956 0
spec 100 0 2568
mul0 1
law 23968
mp 23966 23967 23969
intro 23970
gen 23971
mp 103 23965 23972
intro 23973
spec 95 1 2568
mp 56 23975 7204
intro 23976
gen 23977
mp 98 23974 23978
intro 23979
spec 90 51 2568
mp 53 23981 10472
intro 23982
gen 23983
mp 93 23980 23984
intro 23985
* 69 208
* 5 208
* 17 23988
= 23987 23989
imp 84 23990
all 23991
* 59 0
* 5 16956
= 23993 23994
ind 84
* 69 0
= 23997 1
= 18701 70
= 1 7097
refl 16956
law 24001
subst 24000 16956 0 23969 24002
refl 7097
law 24004
subst 23999 0 16956 24003 24005
= 1 18701
subst 24007 7097 0 7099 24005
subst 7084 7097 23994 24006 24008
mul0 59
law 24010
subst 23998 0 23994 24009 24011
mp 23995 23996 24012
* 664 6
= 24014 1
+ 82 69
* 664 5
+ 24017 664
= 24018 1
+ 83 69
+ 13600 664
= 24021 1
+ 59 5
* 17 24023
+ 69 17
* 127 24025
= 24026 506
* 17 6
= 1 24028
mulS 5 1
law 24030
refl 23988
law 24032
subst 24029 23988 24023 24031 24033
refl 24024
law 24035
subst 24027 24023 23988 24034 24036
= 1 24026
* 127 542
+ 13600 506
= 24039 24040
spec 11248 59 11249
spec 24041 5 24042
subst 24038 24024 24020 24043 24036
subst 24022 24024 23989 24037 24044
= 24018 12711
refl 24016
law 24047
subst 24046 82 83 2568 24048
subst 24019 24020 23989 24045 24049
mulS 69 1
law 24051
subst 24015 24016 23989 24050 24052
intro 24053
gen 24054
mp 23992 24013 24055
gen 24056
gen 24057
mp 87 23986 24058
intro 24059
* 831 5
= 24061 1
* 1 18
* 5 831
= 24064 1
+ 6121 64
+ 5942 5779
= 24067 1
+ 70 64
+ 163 5779
= 24070 1327
spec 66 1 2568
spec 65 5 24072
refl 24069
law 24074
subst 24071 64 59 24073 24075
+ 1 5779
= 24067 24077
spec 65 17 24072
refl 24066
law 24080
subst 24078 6121 70 24079 24081
subst 24068 24069 77 24076 24082
* 5 128
+ 5942 59
= 24084 24085
spec 73 17 10464
spec 24086 5 24087
subst 24065 24066 77 24083 24088
* 831 1
* 1 831
= 24090 24091
spec 66 18 2568
spec 24092 1 24093
subst 24062 24063 77 24089 24094
gen 24095
gen 24096
gen 24097
mp 81 24060 24098
intro 24099
* 17 23211
* 17 208
+ 69 24102
= 24101 24103
imp 72 24104
all 24105
* 5 5322
+ 59 7097
= 24107 24108
ind 72
* 17 12929
= 24111 1
+ 59 0
+ 69 0
= 24114 542
refl 24113
law 24116
subst 24115 0 7097 24008 24117
= 1 24114
add0 59
law 24120
subst 24119 24113 59 24121 24117
subst 2278 24113 24108 24118 24122
= 24111 70
refl 24107
law 24125
subst 24124 5322 1 12961 24126
subst 24112 59 24108 24123 24127
mp 24109 24110 24128
* 127 23225
= 24130 1
* 17 9
* 127 2330
= 24133 1
+ 68 17
* 127 18
+ 24136 127
= 24137 1
+ 71 17
+ 664 163
+ 24140 127
= 24141 1
+ 70 17
+ 69 24143
+ 163 127
+ 664 24145
= 24146 665
* 127 6
= 1 24148
mulS 17 1
law 24150
refl 24102
law 24152
subst 24149 24102 24143 24151 24153
refl 24144
law 24155
subst 24147 24143 24102 24154 24156
+ 24140 1
+ 664 1327
= 24158 24159
+ 16391 1
+ 724 8
= 24161 24162
all 24163
spec 23 69 2568
spec 24164 70 24165
spec 24160 17 24166
subst 24142 24144 24103 24157 24167
= 24137 3645
refl 24135
law 24170
subst 24169 68 71 2568 24171
subst 24138 24139 24103 24168 24172
mulS 17 8
law 24174
subst 24134 24135 24103 24173 24175
= 24130 506
addS 5 1
law 24178
refl 24101
law 24180
subst 24177 23211 9 24179 24181
subst 24131 24132 24103 24176 24182
intro 24183
gen 24184
mp 24106 24129 24185
gen 24186
gen 24187
mp 75 24100 24188
intro 24189
= 23988 15620
imp 65 24191
all 24192
= 16956 48
ind 65
= 7097 1
subst 22709 48 0 19355 22711
subst 24196 0 48 24197 23969
mp 24194 24195 24198
= 24028 1
= 24025 1
+ 64 5
* 6 17
= 1 24203
spec 62 1 2568
spec 61 5 24205
refl 15620
law 24207
subst 24204 15620 24202 24206 24208
= 24025 42
refl 24023
law 24211
subst 24210 59 64 2568 24212
subst 24201 24202 15620 24209 24213
subst 24200 24023 15620 24214 24031
intro 24215
gen 24216
mp 24193 24199 24217
gen 24218
mp 67 24190 24219
intro 24220
* 6 208
+ 23988 208
= 24222 24223
imp 61 24224
all 24225
+ 16956 0
= 21628 24227
ind 61
= 21632 1
= 1 18698
add0 16956
law 24232
refl 24227
law 24234
subst 24231 24227 16956 24233 24235
subst 7084 16956 24227 24236 24003
subst 24230 0 24227 24237 21636
mp 24228 24229 24238
* 183 6
= 24240 1
+ 13181 183
= 24242 1
+ 60 6
+ 69 5
+ 24245 183
= 24246 1
+ 60 5
s 24248
+ 24245 17
s 24250
= 24251 1
+ 24023 1
s 24253
+ 24025 5
s 24255
= 24256 1
+ 24023 208
+ 24025 6
= 24259 23213
refl 24258
law 24261
subst 24260 24023 23988 24034 24262
= 1 24259
addS 24023 1
law 24265
subst 24264 24258 24254 24266 24262
subst 24257 24258 24223 24263 24267
= 24251 208
+ 24245 1
+ 542 5
= 24270 24271
+ 1787 1
+ 665 5
= 24273 24274
all 24275
spec 29 59 2568
spec 24276 1 24277
spec 24272 5 24278
refl 24249
law 24280
subst 24269 24248 24253 24279 24281
subst 24252 24254 24223 24268 24282
addS 60 5
law 24284
subst 24247 24249 24223 24283 24285
= 24242 23217
subst 24287 58 60 2568 21750
subst 24243 24244 24223 24286 24288
mulS 6 1
law 24290
subst 24241 21748 24223 24289 24291
intro 24292
gen 24293
mp 24226 24239 24294
gen 24295
mp 63 24221 24296
intro 24297
* 51 208
= 24299 208
imp 56 24300
all 24301
* 51 0
= 24303 0
ind 56
mul0 51
law 24306
mp 24304 24305 24307
* 51 6
= 24309 1
+ 55 51
+ 1446 51
= 24312 1
+ 55 0
s 24314
+ 1446 0
s 24316
= 24317 1
s 55
= 1447 208
refl 24319
law 24321
subst 24320 55 1 2568 24322
= 24317 208
add0 55
law 24325
refl 24315
law 24327
subst 24324 24314 55 24326 24328
subst 24318 24319 208 24323 24329
addS 55 0
law 24331
subst 24313 24315 208 24330 24332
mulS 51 1
law 24334
subst 24310 24311 208 24333 24335
intro 24336
gen 24337
mp 24302 24308 24338
mp 57 24298 24339
intro 24340
= 7128 1
+ 16956 1
+ 7097 5
= 24344 1
= 24344 13
refl 24343
law 24347
subst 24346 16956 0 23969 24348
subst 24345 2 1 20795 24349
mulS 1 0
law 24351
subst 24342 24343 1 24350 24352
gen 24353
mp 54 24341 24354
intro 24355
* 0 208
= 24357 0
imp 49 24358
all 24359
* 0 0
= 24361 0
ind 49
mul0 0
law 24364
mp 24362 24363 24365
* 0 6
= 24367 1
+ 48 0
+ 910 0
= 24370 1
add0 48
law 24372
subst 24371 48 0 2568 24373
mulS 0 1
law 24375
subst 24368 24369 0 24374 24376
intro 24377
gen 24378
mp 24360 24366 24379
mp 50 24356 24380
intro 24381
= 128 25
imp 24383 1303
= 143 8
imp 24385 18779
all 24386
spec 40 17 2568
spec 24387 5 24388
spec 24384 1 24389
= 858 1
spec 14 5 12954
subst 24391 13 8 24392 2568
subst 20180 42 8 24393 19557
mp 36 24390 24394
intro 24395
gen 24396
gen 24397
gen 24398
mp 47 24382 24399
intro 24400
+ 17 208
= 24402 23211
imp 24403 37
imp 38 24404
all 24405
= 12929 5322
imp 24407 119
ind 38
subst 23934 5322 1 12961 2568
subst 740 12929 1 24410 20298
intro 24411
mp 24408 24409 24412
= 23260 9
inj 25 8
law 24415
+ 127 6
= 24417 1
subst 24418 23211 9 24179 2568
= 1 24417
addS 17 1
law 24421
refl 24402
law 24423
subst 24420 24402 23260 24422 24424
subst 23262 24402 9 24419 24425
mp 24414 24416 24426
mp 36 2568 24427
intro 24428
intro 24429
gen 24430
mp 24406 24413 24431
gen 24432
gen 24433
mp 41 24401 24434
intro 24435
+ 127 18
= 24437 1
+ 831 5
= 24439 1
+ 4585 1
= 848 11095
spec 10320 17 10321
spec 24442 1 24443
= 24439 13
refl 19
law 24446
subst 24445 18 4585 19964 24447
subst 24440 24441 31 24444 24448
= 1 24439
+ 831 1
= 24451 11094
spec 11118 5 11119
spec 24452 1 24453
subst 24450 19 20 24454 24447
subst 24438 19 31 24449 24455
gen 24456
gen 24457
gen 24458
mp 35 24436 24459
intro 24460
+ 17 13
+ 150 17
= 1 24463
spec 11118 1 11119
spec 10319 5 24465
refl 26
law 24467
subst 24464 26 24462 24466 24468
= 24437 128
refl 20
law 24471
subst 24470 8 13 10617 24472
subst 24438 24462 26 24469 24473
subst 24440 20 26 24474 24454
gen 24475
gen 24476
gen 24477
mp 30 24461 24478
intro 24479
+ 18 208
+ 17 23211
= 24481 24482
imp 21 24483
all 24484
+ 8 0
+ 5 5322
= 24486 24487
ind 21
+ 18 0
= 24490 1
= 18 25
= 1 12929
refl 5322
law 24494
subst 24493 5322 1 12961 24495
subst 24492 1 5322 24496 20300
add0 8
law 24498
subst 24491 8 24487 24497 24499
mp 24488 24489 24500
+ 831 6
= 24502 1
s 19
s 24439
= 24505 1
s 20
s 24437
= 24508 1
+ 17 9
+ 127 2330
= 24511 128
= 1 23225
subst 24513 23211 9 24179 23237
refl 24510
law 24515
subst 24512 9 23211 24514 24516
= 1 24511
addS 17 8
law 24519
subst 24518 24510 24507 24520 24516
subst 24509 24510 24482 24517 24521
= 24505 208
refl 24504
law 24524
subst 24523 19 20 2568 24525
subst 24506 24507 24482 24522 24526
addS 18 1
law 24528
subst 24503 24504 24482 24527 24529
intro 24530
gen 24531
mp 24485 24501 24532
gen 24533
gen 24534
mp 24 24480 24535
intro 24536
= 23211 12901
imp 14 24538
all 24539
= 5322 2
ind 14
= 1 21990
refl 2
law 24544
subst 24543 2 1 20795 24545
subst 23932 1 2 24546 12961
mp 24541 24542 24547
= 2330 1
s 13
= 1 12904
spec 11 1 2568
spec 10 5 24552
subst 24551 12901 24550 24553 12973
= 2330 208
refl 9
law 24556
subst 24555 8 13 2568 24557
subst 24549 24550 12901 24554 24558
subst 23226 9 12901 24559 24179
intro 24560
gen 24561
mp 24540 24548 24562
gen 24563
mp 16 24537 24564
intro 24565
+ 6 208
s 23211
= 24567 24568
imp 10 24569
all 24570
+ 208 0
= 24572 12958
ind 10
+ 6 0
= 24575 1
subst 23169 1 5322 24496 17925
add0 208
law 24578
subst 24576 208 12958 24577 24579
mp 24573 24574 24580
+ 183 6
= 24582 1
s 7
s 12907
= 24585 1
s 9
s 2330
= 24588 208
refl 24587
law 24590
subst 24589 9 23211 24514 24591
= 24585 208
refl 24584
law 24594
subst 24593 7 9 2568 24595
subst 24586 24587 24568 24592 24596
addS 6 1
law 24598
subst 24583 24584 24568 24597 24599
intro 24600
gen 24601
mp 24571 24581 24602
gen 24603
mp 12 24566 24604
intro 24605
+ 0 208
= 24607 208
imp 3 24608
all 24609
= 18704 0
ind 3
mp 24611 24612 18706
+ 0 6
= 24614 1
s 2
s 21990
= 24617 208
refl 24616
law 24619
subst 24618 2 1 2568 24620
addS 0 1
law 24622
subst 24615 24616 208 24621 24623
intro 24624
gen 24625
mp 24610 24613 24626
mp 4 24606 24627"
run_cmd PeanisMeta.Checked.install ``target ``certificate `NormPrimeReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ NormPrimeKernel.Derives .pa [] target :=
  (NormPrimeKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : NormPrimeKernel.Env) : NormPrimeKernel.Holds ρ target :=
  NormPrimeKernel.accept_sound verified ρ
theorem paConsistent : ¬ NormPrimeKernel.Derives .pa [] .bot := NormPrimeKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n1) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + (Nat.succ (Nat.succ 0))) = n2) → (((((n0 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n1) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → False)) → False) → False)) → False) → (((n3 = n1) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n2) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + (Nat.succ (Nat.succ 0))) = n2) → (((((n0 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n1) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n2) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + (Nat.succ (Nat.succ 0))) = n2) → (((((n0 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n1) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n3) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n4 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((n1 * n5) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((n4 = 0) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n2) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 = (Nat.succ 0)) → (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + 0) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ (Nat.succ 0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → (((((n1 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) → ((((n1 = (Nat.succ 0)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n2) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (0 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((n2 * n4) + 0) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n2))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n1) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (n1 * n1)) → False)) → False) → (n2 = n0))))))) → ((((∀ n0 : Nat, ((n0 = 0) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False))) → ((((∀ n0 : Nat, ((n0 = (Nat.succ 0)) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n1 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = n1) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 = n1) → ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) = n2) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → False))))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  NormPrimeKernel.export_negative verified NormPrimeKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n1)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1))))) ∧ (∃ n3 : Nat, ((n1 + n3) = n2)))) → (∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) = n0))))) → ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)) = (Nat.succ (Nat.succ (Nat.succ 0)))))))) ∧ (∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + (Nat.succ (Nat.succ 0))) = n2) → ((((n0 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n1)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1))))) ∧ (∃ n4 : Nat, ((n1 + n4) = n3)))) → (((n3 = n1) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n2)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n2))))) ∧ (∃ n4 : Nat, ((n2 + n4) = n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + (Nat.succ (Nat.succ 0))) = n2) → ((((n0 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n1)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1))))) ∧ (∃ n4 : Nat, ((n1 + n4) = n3)))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n2)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n2))))) ∧ (∃ n4 : Nat, ((n2 + n4) = n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + (Nat.succ (Nat.succ 0))) = n2) → ((((n0 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n1)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n1))))) ∧ (∃ n5 : Nat, ((n1 + n5) = n3)))) → ((((n1 = 0) → (n4 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (∃ n5 : Nat, (((n1 * n5) + n4) = n0))))) → (((n4 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n2)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2))))) ∧ (∃ n5 : Nat, ((n2 + n5) = n3)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 = (Nat.succ 0)) → ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (n1 = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + 0) = n1))))) → ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (n2 = (Nat.succ (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → ((((n1 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) ∧ (((n1 = (Nat.succ 0)) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n2)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n2))))) ∧ (∃ n4 : Nat, ((n2 + n4) = n3)))) → ((((n2 = 0) → (0 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (∃ n4 : Nat, (((n2 * n4) + 0) = n1))))) → (n3 = n2))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n1)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1))))) ∧ (∃ n3 : Nat, ((n1 + n3) = n2)))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (n1 * n1))) → (n2 = n0))))))) ∧ ((∀ n0 : Nat, ((n0 = 0) → (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → False))) ∧ ((∀ n0 : Nat, ((n0 = (Nat.succ 0)) → (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → False))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n1 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))))))) → ((n2 = n1) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 = n1) → ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) = n2) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → False))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2))))))))))))))))))))))))))))) :=
  NormPrimeKernel.export_correct verified NormPrimeKernel.emptyEnv em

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
end NormPrimeReplay
