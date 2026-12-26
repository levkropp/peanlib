-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact CoprimeProductReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CoprimeKernelPA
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

end CoprimeKernelPA



namespace CoprimeKernelPA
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

end CoprimeKernelPA



namespace CoprimeKernelPA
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

end CoprimeKernelPA



namespace CoprimeKernelPA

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

end CoprimeKernelPA



namespace CoprimeKernelPA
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

end CoprimeKernelPA



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CoprimeKernelPA.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CoprimeKernelPA.Term.var
  | "z" => some ``CoprimeKernelPA.Term.zero
  | "s" => some ``CoprimeKernelPA.Term.succ
  | "+" => some ``CoprimeKernelPA.Term.add
  | "*" => some ``CoprimeKernelPA.Term.mul
  | "bot" => some ``CoprimeKernelPA.Form.bot
  | "=" => some ``CoprimeKernelPA.Form.eq
  | "in" => some ``CoprimeKernelPA.Form.mem
  | "imp" => some ``CoprimeKernelPA.Form.imp
  | "all" => some ``CoprimeKernelPA.Form.allN
  | "allS" => some ``CoprimeKernelPA.Form.allS
  | "refl" => some ``CoprimeKernelPA.Law.refl
  | "inj" => some ``CoprimeKernelPA.Law.injective
  | "nz" => some ``CoprimeKernelPA.Law.nonzero
  | "add0" => some ``CoprimeKernelPA.Law.addZero
  | "addS" => some ``CoprimeKernelPA.Law.addSucc
  | "mul0" => some ``CoprimeKernelPA.Law.mulZero
  | "mulS" => some ``CoprimeKernelPA.Law.mulSucc
  | "?" => some ``CoprimeKernelPA.Proof.hole
  | "hyp" => some ``CoprimeKernelPA.Proof.hyp
  | "law" => some ``CoprimeKernelPA.Proof.law
  | "intro" => some ``CoprimeKernelPA.Proof.intro
  | "mp" => some ``CoprimeKernelPA.Proof.app
  | "dne" => some ``CoprimeKernelPA.Proof.dne
  | "gen" => some ``CoprimeKernelPA.Proof.genN
  | "genS" => some ``CoprimeKernelPA.Proof.genS
  | "spec" => some ``CoprimeKernelPA.Proof.specN
  | "specS" => some ``CoprimeKernelPA.Proof.specS
  | "subst" => some ``CoprimeKernelPA.Proof.subst
  | "ind" => some ``CoprimeKernelPA.Proof.ind
  | "comp" => some ``CoprimeKernelPA.Proof.comp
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

elab "coprime_table% " table:str : term => readTable constructorName table.getString

end CoprimeKernelPA.Export



namespace CoprimeKernelMetaPA.Direct
open CoprimeKernelPA Lean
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
  | term (t : CoprimeKernelPA.Term)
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

def termM : CoprimeKernelPA.Term → M Expr
  | .var n => do aM ``CoprimeKernelPA.Term.var #[← natM n]
  | .zero => cM ``CoprimeKernelPA.Term.zero
  | .succ x => do aM ``CoprimeKernelPA.Term.succ #[← termM x]
  | .add x y => do aM ``CoprimeKernelPA.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``CoprimeKernelPA.Term.mul #[← termM x,← termM y]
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

end CoprimeKernelMetaPA.Direct

open CoprimeKernelPA Lean
namespace CoprimeKernelMetaPA.Checked
open CoprimeKernelMetaPA.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (CoprimeKernelPA.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : CoprimeKernelPA.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : CoprimeKernelPA.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end CoprimeKernelMetaPA.Checked

namespace CoprimeKernelMetaPA.Checked
open CoprimeKernelPA Lean Direct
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
end CoprimeKernelMetaPA.Checked



namespace CoprimeProductReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CoprimeKernelPA.Form :=
  coprime_table% "v n1
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n2
= 2 20
imp 21 5
all 22
imp 23 5
imp 24 16
imp 8 25
all 26
* 9 20
= 2 28
imp 29 5
all 30
imp 31 5
imp 32 16
imp 8 33
all 34
imp 27 35
imp 19 36
all 37
all 38
all 39
imp 13 25
all 41
* 3 9
= 2 43
imp 44 5
all 45
imp 46 5
imp 47 25
all 48
imp 42 49
imp 27 50
all 51
all 52
all 53
imp 54 5
imp 40 55
imp 56 5"
noncomputable def certificate : CoprimeKernelPA.Proof :=
  coprime_table% "z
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
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
imp 510 494
imp 267 549
all 550
imp 258 259
imp 510 552
all 553
imp 551 554
all 555
all 556
imp 231 89
all 558
imp 559 89
imp 560 206
all 561
imp 258 258
imp 102 563
all 564
imp 565 89
imp 92 566
imp 567 89
imp 568 89
imp 102 569
imp 570 89
all 571
imp 302 212
all 573
= 298 6
imp 575 89
all 576
imp 577 89
all 578
= 7 394
imp 580 89
all 581
imp 582 89
* 394 1
+ 584 5
= 585 17
imp 586 89
all 587
imp 588 89
imp 589 89
imp 583 590
imp 591 89
imp 592 89
all 593
imp 594 89
all 595
all 596
= 7 127
imp 598 89
all 599
imp 600 89
+ 69 1
= 602 127
imp 603 89
imp 601 604
imp 605 89
imp 606 89
all 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 302 612
all 613
all 614
= 17 0
= 1 127
imp 616 617
= 298 127
imp 619 89
all 620
imp 621 89
+ 330 5
= 623 142
imp 624 89
all 625
imp 626 89
imp 627 89
imp 601 628
imp 629 89
imp 622 630
imp 631 89
imp 618 632
imp 633 89
imp 606 634
all 635
all 636
all 637
all 638
imp 292 515
+ 70 5
= 641 127
imp 642 89
all 643
imp 644 89
imp 645 89
imp 317 646
imp 647 89
imp 443 648
imp 649 89
imp 640 650
imp 651 89
imp 652 89
all 653
imp 654 89
all 655
all 656
= 59 142
imp 658 89
all 659
imp 660 89
imp 510 258
imp 661 662
all 663
imp 664 89
imp 258 665
imp 666 89
imp 667 89
imp 510 668
imp 669 89
imp 661 258
imp 510 671
all 672
imp 673 89
imp 510 674
imp 675 89
imp 676 89
imp 258 677
imp 678 89
imp 670 679
all 680
all 681
all 682
= 330 18
imp 684 89
all 685
imp 686 89
imp 687 338
imp 334 688
all 689
all 690
all 691
imp 687 334
imp 338 693
all 694
all 695
all 696
+ 17 163
+ 0 330
= 698 699
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 291
all 707
all 708
v n5
* 710 5
+ 142 711
* 710 1
+ 127 713
= 712 714
imp 715 89
all 716
imp 717 89
imp 718 89
all 719
imp 720 89
+ 127 711
+ 17 713
= 722 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
= 712 723
imp 731 89
all 732
imp 733 89
imp 734 89
all 735
imp 736 89
imp 730 737
imp 721 738
all 739
all 740
all 741
all 742
* 142 5
+ 127 744
* 142 1
+ 17 746
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
+ 17 744
+ 127 746
= 755 756
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 754 763
all 764
all 765
all 766
= 746 127
imp 768 89
all 769
imp 770 89
imp 754 730
imp 771 772
all 773
all 774
all 775
all 776
imp 291 706
all 778
all 779
= 59 710
imp 781 89
all 782
imp 783 89
imp 784 258
imp 661 785
all 786
imp 787 89
imp 661 788
imp 789 89
imp 790 89
imp 510 791
imp 792 89
imp 510 785
all 794
imp 795 89
imp 661 796
imp 797 89
imp 798 89
imp 258 799
imp 800 89
imp 793 801
imp 721 802
all 803
all 804
all 805
all 806
imp 616 292
= 7 142
imp 809 89
all 810
imp 811 89
* 127 17
+ 813 1
= 814 142
imp 815 89
imp 812 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 622 821
imp 822 89
imp 808 823
imp 824 89
imp 606 825
all 826
all 827
all 828
all 829
imp 292 206
imp 443 609
imp 832 89
imp 831 833
imp 834 89
imp 835 89
all 836
imp 837 89
all 838
all 839
s 710
= 435 841
imp 842 89
all 843
imp 844 89
* 434 5
+ 846 127
= 847 710
* 434 1
+ 849 17
= 850 710
imp 851 219
imp 848 852
imp 845 853
all 854
all 855
all 856
all 857
all 858
all 859
= 480 710
imp 861 89
all 862
imp 863 89
* 142 127
+ 865 17
= 866 710
imp 867 89
imp 864 868
imp 869 89
= 7 710
imp 871 89
all 872
imp 873 89
+ 744 1
= 875 710
imp 876 89
imp 874 877
imp 878 89
= 127 5
= 17 1
imp 881 89
imp 880 882
imp 883 89
imp 879 884
imp 870 885
all 886
all 887
all 888
all 889
all 890
all 891
imp 634 606
imp 825 893
imp 622 894
all 895
all 896
all 897
all 898
imp 634 603
imp 825 900
all 901
all 902
all 903
all 904
+ 142 330
= 698 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 652 913
all 914
all 915
all 916
= 127 0
= 5 17
imp 918 919
= 298 142
imp 921 89
all 922
imp 923 89
= 184 142
imp 925 89
all 926
imp 927 89
+ 746 17
= 929 127
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 924 936
imp 937 89
imp 920 938
imp 939 89
imp 784 671
all 941
imp 942 89
imp 510 943
imp 944 89
imp 945 89
imp 661 946
imp 947 89
imp 801 948
imp 940 949
all 950
all 951
all 952
all 953
= 25 127
imp 955 89
all 956
imp 957 89
imp 670 89
all 959
imp 960 89
imp 958 961
all 962
all 963
all 964
all 961
all 966
* 813 1
= 968 163
imp 969 89
all 970
imp 971 89
imp 291 972
all 973
all 974
all 975
imp 616 89
imp 972 291
imp 977 978
all 979
all 980
all 981
= 330 710
imp 983 89
all 984
imp 985 89
= 330 142
imp 987 89
all 988
imp 989 89
v n6
= 59 991
imp 992 89
all 993
imp 994 89
imp 784 661
imp 995 996
all 997
imp 998 89
imp 990 999
imp 1000 89
imp 1001 89
imp 986 1002
imp 1003 89
* 17 710
= 59 1005
imp 1006 89
all 1007
imp 1008 89
* 17 142
= 59 1010
imp 1011 89
all 1012
imp 1013 89
* 17 127
= 59 1015
imp 1016 89
all 1017
imp 1018 89
imp 1014 1019
imp 1009 1020
imp 1004 1021
all 1022
all 1023
all 1024
all 1025
all 1026
imp 119 291
all 1028
all 1029
= 55 17
imp 1031 89
all 1032
imp 1033 89
= 59 51
imp 1035 89
all 1036
imp 1037 89
imp 258 1038
imp 510 1039
all 1040
imp 1041 89
imp 97 1042
imp 1043 89
imp 1044 89
imp 1034 1045
imp 1046 89
imp 554 1047
all 1048
all 1049
= 330 69
imp 1051 89
all 1052
imp 1053 89
imp 334 1054
all 1055
all 1056
all 1057
imp 510 259
imp 258 1059
all 1060
= 59 813
imp 1062 89
all 1063
imp 1064 89
imp 1065 510
imp 510 1065
imp 1067 89
imp 1066 1068
imp 1069 89
imp 1061 1070
all 1071
all 1072
all 1073
imp 661 259
imp 258 1075
all 1076
imp 1065 258
imp 258 1065
imp 1079 89
imp 1078 1080
imp 1081 89
imp 1077 1082
all 1083
all 1084
all 1085
imp 661 1059
all 1087
imp 661 552
all 1089
imp 1065 259
imp 661 1091
all 1092
imp 1090 1093
imp 1088 1094
all 1095
all 1096
all 1097
imp 554 1061
all 1099
all 1100
= 59 865
imp 1102 89
all 1103
imp 1104 89
imp 1105 552
all 1106
imp 554 1107
imp 1090 1108
all 1109
all 1110
all 1111
hyp
mp 1098 1113 1113
mp 1112 1114 1113
intro 1115
intro 1116
imp 1105 259
imp 258 1118
all 1119
spec 1100 1 1113
spec 1099 69 1121
imp 784 259
imp 510 1123
all 1124
* 710 17
= 59 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 259
imp 510 1131
all 1132
imp 554 1133
imp 1125 1134
spec 1097 1 1113
spec 1096 17 1136
spec 1135 5 1137
imp 784 552
all 1139
imp 258 1123
all 1141
imp 1140 1142
spec 1100 17 1113
spec 1143 1 1144
mp 1090 1145 1113
mp 1077 1138 1146
imp 1090 1077
spec 1100 5 1113
spec 1148 1 1149
mp 554 1150 1113
mp 1061 1147 1151
mp 1120 1122 1152
intro 1153
intro 1154
gen 1155
gen 1156
gen 1157
mp 1112 1117 1158
intro 1159
spec 1087 1 1113
mp 510 1161 1113
mp 258 1162 1113
intro 1163
intro 1164
gen 1165
intro 1166
gen 1167
gen 1168
mp 1101 1160 1169
intro 1170
imp 1065 89
imp 661 1172
imp 267 1173
all 1174
imp 784 494
imp 267 1176
all 1177
imp 1178 1140
spec 556 17 1113
spec 1179 59 1180
= 51 1
imp 1182 89
imp 254 1183
spec 204 51 1113
spec 1184 1 1185
mp 254 1113 1113
intro 1187
intro 1188
mp 266 1113 1189
intro 1190
dne 1191
mp 254 1186 1192
refl 1
law 1194
subst 261 1 51 1113 1195
mp 1182 1193 1196
intro 1197
imp 784 1059
spec 1199 1 1113
mp 661 1200 1113
imp 1105 510
imp 510 1105
imp 1203 89
imp 1202 1204
imp 1205 89
imp 1142 1206
imp 995 259
imp 258 1208
all 1209
imp 1130 258
imp 258 1130
imp 1212 89
imp 1211 1213
imp 1214 89
imp 1210 1215
all 1216
spec 1085 17 1113
spec 1217 5 1218
spec 1207 1 1219
= 70 142
imp 1221 89
all 1222
imp 1223 89
mp 518 1113 1113
intro 1225
intro 1226
mp 520 1113 1227
intro 1228
dne 1229
spec 517 1 1230
mp 258 1231 1113
mp 260 1232 1113
subst 784 1 5 1233 1113
mp 1224 1113 1234
intro 1235
dne 1236
intro 1237
intro 1238
gen 1239
mp 1077 1220 1240
mp 1078 1113 1113
intro 1242
intro 1243
mp 1081 1241 1244
intro 1245
dne 1246
mp 1065 1247 1113
mp 258 1201 1248
mp 259 1198 1249
mp 89 1113 1250
intro 1251
imp 784 1075
spec 1253 1 1113
mp 661 1254 1113
mp 510 1255 1113
mp 259 1198 1256
mp 89 1113 1257
intro 1258
mp 511 1252 1259
intro 1260
dne 1261
intro 1262
intro 1263
intro 1264
gen 1265
mp 1175 1181 1266
intro 1267
intro 1268
gen 1269
gen 1270
gen 1271
mp 1098 1171 1272
intro 1273
imp 1019 258
imp 258 1019
imp 1276 89
imp 1275 1277
* 127 142
= 59 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 510
imp 510 1283
imp 1285 89
imp 1284 1286
imp 1287 89
imp 1142 1288
= 59 161
imp 1290 89
all 1291
imp 1292 89
imp 1293 661
imp 661 1293
imp 1295 89
imp 1294 1296
imp 1297 89
imp 1061 1298
all 1299
spec 1073 5 1113
spec 1300 17 1301
spec 1289 1 1302
mp 1077 1303 1113
mp 1275 1113 1113
intro 1305
intro 1306
mp 1278 1304 1307
intro 1308
dne 1309
* 5 17
* 1 127
= 330 1312
spec 66 17 1113
spec 1313 5 1314
subst 291 69 1311 1315 1113
mp 1019 1310 1316
intro 1317
mp 1078 1113 1318
= 1 813
refl 69
law 1321
subst 1320 69 1311 1315 1322
= 70 127
imp 1324 89
all 1325
imp 1326 89
= 70 163
imp 1328 89
all 1329
imp 1330 89
imp 1327 1331
spec 1057 1 1113
spec 1056 5 1333
spec 1332 17 1334
mp 258 1335 1113
subst 291 1311 69 1323 1336
intro 1337
mp 1079 1319 1338
intro 1339
intro 1340
gen 1341
gen 1342
gen 1343
mp 1086 1274 1344
intro 1345
* 17 51
spec 53 17 1113
= 59 163
imp 1349 89
all 1350
imp 1351 89
imp 510 1038
imp 258 1353
all 1354
imp 1355 89
imp 1034 1356
imp 1357 89
imp 1358 89
imp 97 1359
imp 1360 89
= 55 127
imp 1362 89
all 1363
imp 1364 89
imp 661 1038
imp 510 1366
all 1367
imp 1368 89
imp 1365 1369
imp 1370 89
imp 1371 89
imp 1034 1372
imp 1373 89
* 142 51
= 59 1375
imp 1376 89
all 1377
imp 1378 89
imp 1105 1379
imp 1293 1380
imp 1374 1381
= 55 142
imp 1383 89
all 1384
imp 1385 89
imp 784 1038
imp 661 1387
all 1388
imp 1389 89
imp 1386 1390
imp 1391 89
imp 1392 89
imp 1365 1393
imp 1394 89
= 59 1347
imp 1396 89
all 1397
imp 1398 89
imp 1014 1399
imp 1019 1400
imp 1395 1401
all 1402
imp 995 661
imp 784 1404
all 1405
imp 1406 89
imp 986 1407
imp 1408 89
imp 1409 89
imp 990 1410
imp 1411 89
imp 1009 1019
imp 1014 1413
imp 1412 1414
all 1415
all 1416
spec 1026 1 1113
spec 1025 5 1418
spec 1417 51 1419
spec 1403 17 1420
spec 1382 1 1421
spec 1049 1 1113
spec 1048 5 1423
mp 1061 1424 1113
mp 1361 1422 1425
* 1 17
= 1427 70
spec 1350 17 1113
= 1 163
spec 1313 1 1314
refl 70
law 1432
subst 1430 70 1427 1431 1433
mp 1428 1429 1434
intro 1435
mp 1352 1426 1436
mp 1065 1437 1113
subst 291 1347 17 1348 1438
intro 1439
mp 1066 1113 1440
= 70 744
imp 1442 89
all 1443
imp 1444 89
imp 1224 1445
spec 1056 17 1333
spec 1446 5 1447
mp 510 1448 1113
intro 1449
mp 1067 1441 1450
intro 1451
intro 1452
gen 1453
gen 1454
gen 1455
mp 1074 1346 1456
intro 1457
= 746 813
imp 1459 89
all 1460
imp 1461 89
* 127 64
= 1463 69
spec 1460 64 1113
* 142 1311
= 1466 1
* 330 5
* 744 17
= 1469 1427
refl 1468
law 1471
subst 1470 330 17 1113 1472
= 1 1469
* 744 1
* 142 59
= 1475 1476
* 711 1
* 710 59
= 1478 1479
all 1480
spec 86 127 1113
spec 1481 1 1482
spec 1477 5 1483
subst 1474 1468 1463 1484 1472
subst 1467 1468 69 1473 1485
mp 1464 1465 1486
intro 1487
mp 1462 1113 1488
intro 1489
gen 1490
mp 333 1113 1491
intro 1492
dne 1493
intro 1494
gen 1495
gen 1496
gen 1497
mp 1058 1458 1498
intro 1499
spec 97 5 1113
mp 1034 1113 1501
spec 97 1 1113
mp 97 1113 1503
spec 1029 1 1113
spec 1028 51 1505
mp 259 1506 1163
intro 1507
intro 1508
gen 1509
mp 1041 1504 1510
intro 1511
mp 1044 1502 1512
intro 1513
intro 1514
gen 1515
gen 1516
mp 1050 1500 1517
intro 1518
spec 92 5 1113
subst 338 5 1 1113 1520
intro 1521
gen 1522
gen 1523
mp 1030 1519 1524
intro 1525
* 127 991
= 59 1527
imp 1528 89
all 1529
imp 1530 89
* 127 710
= 59 1532
imp 1533 89
all 1534
imp 1535 89
v n7
* 142 1537
= 59 1538
imp 1539 89
all 1540
imp 1541 89
* 142 991
= 59 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 258
imp 1542 1548
all 1549
imp 1550 89
imp 1536 1551
imp 1552 89
imp 1553 89
imp 1531 1554
imp 1555 89
imp 1556 89
all 1557
v n8
* 710 1559
= 59 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 662
all 1565
imp 1566 89
imp 258 1567
imp 1568 89
imp 1569 89
imp 1542 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
* 5 127
* 5 142
spec 966 1577 1113
spec 1575 1576 1578
= 70 1279
imp 1580 89
all 1581
imp 1582 89
= 330 1532
imp 1584 89
all 1585
imp 1586 89
= 330 1527
imp 1588 89
all 1589
imp 1590 89
mp 1553 1113 1113
intro 1592
intro 1593
mp 1555 1113 1594
intro 1595
dne 1596
mp 1550 1113 1113
intro 1598
intro 1599
mp 1552 1597 1600
intro 1601
dne 1602
spec 1549 17 1603
= 1005 1005
spec 1589 710 1113
refl 1005
law 1607
mp 1605 1606 1608
intro 1609
mp 1591 1604 1610
= 1010 1010
spec 1585 142 1113
refl 1010
law 1614
mp 1612 1613 1615
intro 1616
mp 1587 1611 1617
* 142 710
= 330 1619
imp 1620 89
all 1621
imp 1622 89
= 70 1619
imp 1624 89
all 1625
imp 1626 89
= 746 5
imp 1628 89
all 1629
imp 1630 89
imp 338 1631
imp 771 1632
= 713 17
imp 1634 89
all 1635
imp 1636 89
= 713 5
imp 1638 89
all 1639
imp 1640 89
imp 291 1641
imp 1637 1642
all 1643
spec 342 17 1113
spec 1644 5 1645
spec 1633 1279 1646
= 330 1543
imp 1648 89
all 1649
imp 1650 89
= 330 1538
imp 1652 89
all 1653
imp 1654 89
* 710 1537
= 59 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 510
imp 1564 1661
= 70 1543
imp 1663 89
all 1664
imp 1665 89
all 1662
imp 1667 89
imp 1666 1668
= 70 1538
imp 1670 89
all 1671
imp 1672 89
imp 1669 89
imp 1674 89
imp 1673 1675
mp 1674 1113 1113
intro 1677
intro 1678
mp 1676 1113 1679
intro 1680
dne 1681
mp 1667 1113 1113
intro 1683
intro 1684
mp 1669 1682 1685
intro 1686
dne 1687
spec 1662 17 1688
mp 1655 1689 1113
mp 1651 1690 1113
mp 334 1647 1691
* 710 991
= 59 1693
imp 1694 89
all 1695
imp 1696 89
* 1126 1
= 1698 711
imp 1699 89
all 1700
imp 1701 89
imp 291 1702
* 991 17
* 1704 1
* 991 5
= 1705 1706
imp 1707 89
all 1708
imp 1709 89
imp 291 1710
all 1711
spec 975 127 1113
spec 1712 1 1713
spec 1703 142 1714
= 59 1537
imp 1716 89
all 1717
imp 1718 89
= 59 1559
imp 1720 89
all 1721
imp 1722 89
imp 1719 995
imp 1723 1724
= 713 991
imp 1726 89
all 1727
imp 1728 89
all 1725
imp 1730 89
imp 1729 1731
= 713 1537
imp 1733 89
all 1734
imp 1735 89
imp 1732 89
imp 1737 89
imp 1736 1738
mp 1737 1113 1113
intro 1740
intro 1741
mp 1739 1113 1742
intro 1743
dne 1744
mp 1730 1113 1113
intro 1746
intro 1747
mp 1732 1745 1748
intro 1749
dne 1750
spec 1725 1 1751
= 1475 1538
imp 1753 89
all 1754
imp 1755 89
imp 918 89
= 142 0
imp 1758 89
imp 1702 291
imp 1759 1760
= 710 0
imp 1762 89
imp 1710 291
imp 1763 1764
all 1765
spec 981 127 1113
spec 1766 1 1767
spec 1761 991 1768
mp 1757 1769 1113
= 1 744
refl 330
law 1772
subst 1771 330 5 1113 1773
mp 1673 1113 1113
intro 1775
intro 1776
mp 1676 1113 1777
intro 1778
dne 1779
subst 1564 5 330 1774 1780
mp 1756 1770 1781
mp 1719 1752 1782
= 1475 1543
imp 1784 89
all 1785
imp 1786 89
spec 1761 710 1768
mp 1757 1788 1113
mp 1666 1113 1113
intro 1790
intro 1791
mp 1669 1682 1792
intro 1793
dne 1794
subst 1660 5 330 1774 1795
mp 1787 1789 1796
mp 995 1783 1797
mp 784 1715 1798
subst 1697 330 5 1113 1799
mp 1627 1692 1800
mp 1623 1113 1801
intro 1802
gen 1803
mp 337 1618 1804
intro 1805
dne 1806
mp 1583 1113 1807
intro 1808
gen 1809
mp 1558 1579 1810
intro 1811
dne 1812
mp 1019 1113 1813
intro 1814
= 1 1015
= 1312 0
refl 5
law 1818
subst 515 5 0 1113 1819
spec 49 17 1113
subst 1817 0 5 1820 1821
refl 1311
law 1823
subst 1816 1311 0 1822 1824
spec 102 1 1113
subst 291 0 1311 1825 1826
mp 1019 1113 1827
intro 1828
mp 293 1815 1829
intro 1830
dne 1831
intro 1832
intro 1833
intro 1834
gen 1835
gen 1836
gen 1837
gen 1838
gen 1839
mp 1027 1526 1840
intro 1841
spec 332 1 1113
= 142 208
imp 1844 89
all 1845
spec 213 127 1113
mp 1757 1847 1113
= 163 17
* 163 208
= 1850 235
* 161 208
* 127 208
= 1852 1853
= 161 127
imp 1854 1855
* 710 127
* 1857 208
= 1858 236
= 1857 5
imp 1859 1860
all 1861
spec 244 163 1113
spec 1862 17 1863
spec 1856 1 1864
* 161 1
= 1866 330
* 161 710
= 1868 1
* 865 5
* 710 142
* 1871 17
= 1872 1
* 1 710
= 713 1874
spec 66 142 1113
spec 1875 17 1876
subst 1873 161 1010 1877 1113
* 5 1279
= 1 1872
* 1279 5
* 1619 17
= 1882 1
* 127 1577
* 142 1005
= 1885 1
* 1576 142
* 1010 1
* 17 746
= 1888 1889
* 163 1
* 127 59
= 1891 1892
all 1893
spec 86 5 1113
spec 1894 127 1895
spec 1890 142 1896
* 163 142
= 1868 1874
* 1 142
= 746 1900
spec 66 127 1113
spec 1901 5 1902
refl 1898
law 1904
subst 1899 163 1576 1903 1905
= 1 1868
* 142 70
= 1866 1908
spec 1481 5 1482
spec 1909 142 1910
subst 1907 1898 1884 1911 1905
subst 1886 1898 1887 1906 1912
subst 1886 1887 1879 1897 1913
* 127 744
* 142 1126
= 1916 746
spec 1875 5 1876
refl 1915
law 1919
subst 1917 744 1577 1918 1920
* 1619 1
* 142 713
= 1922 1923
spec 1481 142 1482
spec 1924 5 1925
subst 1883 1915 1884 1921 1926
subst 1883 1884 1879 1914 1927
= 1872 1427
spec 1875 127 1876
refl 1870
law 1931
subst 1929 865 1279 1930 1932
subst 1873 1881 1879 1928 1933
subst 1880 1870 1879 1934 1932
subst 1869 1887 1879 1897 1906
subst 1869 1879 1870 1935 1936
subst 1869 1870 1010 1878 1937
subst 1867 142 208 1113 1938
mp 1851 1865 1939
mp 1849 1113 1940
intro 1941
gen 1942
mp 1846 1848 1943
intro 1944
dne 1945
mp 288 1843 1946
intro 1947
mp 334 1113 1948
intro 1949
gen 1950
mp 971 1113 1951
intro 1952
dne 1953
intro 1954
intro 1955
gen 1956
gen 1957
gen 1958
mp 982 1842 1959
intro 1960
* 865 1
= 1962 161
imp 1963 89
all 1964
imp 1965 89
spec 1964 1 1113
= 1870 1
* 127 70
* 142 163
= 1970 746
refl 1969
law 1972
subst 1971 70 5 1113 1973
* 1 1015
= 1 1970
= 1970 1
* 127 1427
* 142 1576
= 1979 1
* 1 813
* 5 865
= 1982 59
spec 1901 17 1902
refl 1981
law 1985
subst 1983 813 1015 1984 1986
* 1312 17
* 1577 1
* 5 746
= 1989 1990
spec 86 1 1113
spec 85 127 1992
spec 1991 17 1993
* 330 17
* 744 127
= 1996 1312
spec 1901 1 1902
refl 1995
law 1999
subst 1997 330 1312 1998 2000
= 1 1996
spec 1477 17 1483
subst 2002 1995 1978 2003 2000
subst 1980 1995 1988 2001 2004
subst 1980 1988 1981 1994 2005
subst 1980 1981 1975 1987 2006
subst 1971 70 1427 1431 1973
subst 1977 1978 1975 2007 2008
subst 1976 1969 1975 2009 1973
* 1015 1
= 1881 1
* 17 1312
= 1884 1
* 1427 127
* 1576 1
* 5 330
= 2016 2017
spec 85 17 1992
spec 2018 127 2019
* 70 127
= 1898 1900
refl 2021
law 2023
subst 2022 70 1427 1431 2024
= 1 1898
all 1477
spec 86 17 1113
spec 2027 1 2028
spec 1893 127 2029
subst 2026 2021 2013 2030 2024
subst 2014 2021 2015 2025 2031
subst 2014 2015 1975 2020 2032
* 17 330
= 1915 330
refl 2034
law 2036
subst 2035 330 1312 1998 2037
* 1279 1
* 127 746
= 2039 2040
spec 2027 127 2028
spec 2041 1 2042
subst 2012 2034 2013 2038 2043
subst 2012 2013 1975 2033 2044
= 1870 64
refl 968
law 2047
subst 2046 813 1015 1984 2048
subst 1968 2011 1975 2045 2049
subst 1968 1975 1969 2010 2050
subst 1968 1969 163 1974 2051
mp 969 1967 2052
intro 2053
mp 1966 1113 2054
intro 2055
gen 2056
mp 290 1113 2057
intro 2058
dne 2059
intro 2060
gen 2061
gen 2062
gen 2063
mp 976 1961 2064
intro 2065
= 25 17
imp 2067 89
all 2068
imp 2069 89
= 128 127
imp 2071 89
all 2072
imp 2073 89
imp 784 662
all 2075
imp 2076 89
imp 258 2077
imp 2078 89
imp 2079 89
imp 661 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2074 2085
= 25 142
imp 2087 89
all 2088
imp 2089 89
imp 2090 961
all 2091
spec 964 5 1113
spec 2092 5 2093
spec 2086 1 2094
spec 107 5 1113
mp 2070 2095 2096
gen 2097
gen 2098
mp 967 2066 2099
intro 2100
= 25 394
imp 2102 89
all 2103
imp 2104 89
imp 2105 961
all 2106
all 2107
imp 964 2108
all 2109
= 25 0
imp 2111 89
all 2112
imp 2113 89
imp 2114 961
all 2115
all 2116
ind 964
imp 510 563
all 2119
imp 2120 89
imp 92 2121
imp 2122 89
imp 2123 89
imp 258 2124
imp 2125 89
spec 959 1 1113
= 70 17
imp 2128 89
all 2129
imp 2130 89
imp 510 510
imp 258 2132
all 2133
imp 2134 89
imp 2131 2135
imp 2136 89
imp 2137 89
imp 291 2138
imp 2139 89
spec 561 5 1113
mp 2114 2141 1113
subst 515 5 0 2142 1819
spec 571 1 1113
subst 2140 0 5 2143 2144
mp 2126 2127 2145
intro 2146
intro 2147
gen 2148
gen 2149
mp 2117 2118 2150
imp 616 261
= 623 17
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 601 2157
imp 2158 89
imp 622 2159
imp 2160 89
imp 2152 2161
imp 2162 89
imp 2163 89
all 2164
spec 656 1 1113
spec 655 5 2166
imp 948 89
all 2168
imp 2169 89
imp 801 89
all 2171
= 8 142
imp 2173 89
all 2174
imp 2175 89
= 25 710
imp 2177 89
all 2178
imp 2179 89
imp 2180 961
= 25 991
imp 2182 89
all 2183
imp 2184 89
imp 2185 961
all 2186
spec 2187 1 1113
spec 2181 17 2188
= 7 434
imp 2190 89
all 2191
imp 2192 89
spec 247 1 1113
spec 246 127 2194
= 128 434
imp 2196 89
all 2197
imp 2198 89
= 143 5
imp 2200 89
all 2201
imp 2202 89
imp 2203 201
imp 928 2204
= 480 17
imp 2206 89
all 2207
imp 2208 89
= 480 5
imp 2210 89
all 2211
imp 2212 89
imp 123 2213
imp 2209 2214
all 2215
spec 140 208 1113
spec 2216 17 2217
spec 2205 394 2218
mp 2160 1113 1113
intro 2220
intro 2221
mp 2162 1113 2222
intro 2223
dne 2224
= 0 17
imp 2226 89
= 2 127
imp 2228 89
all 2229
imp 2230 89
= 0 1
imp 2232 89
imp 2233 302
imp 112 2234
spec 225 0 1113
spec 2235 17 2236
spec 112 17 1113
mp 2231 2237 2238
refl 0
law 2240
subst 206 0 17 1113 2241
mp 616 1113 2242
intro 2243
mp 2227 2239 2244
mp 622 2225 2245
mp 601 1113 1113
intro 2247
intro 2248
mp 2158 2246 2249
intro 2250
dne 2251
mp 601 2219 2252
mp 2199 2253 1113
mp 2193 2195 2254
mp 2176 2189 2255
imp 995 785
all 2257
imp 2258 89
imp 661 2259
imp 2260 89
imp 2261 89
imp 784 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
spec 2265 1 1113
= 17 127
imp 1758 2269
= 298 710
imp 2271 89
all 2272
imp 2273 89
+ 713 127
= 2275 142
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 864 2280
imp 2281 89
imp 2274 2282
imp 2283 89
imp 2270 2284
imp 2285 89
imp 995 258
imp 661 2287
all 2288
imp 2289 89
imp 784 2290
imp 2291 89
imp 2292 89
imp 510 2293
imp 2294 89
imp 2295 2264
imp 2286 2296
= 5 142
imp 1762 2298
= 298 991
imp 2300 89
all 2301
imp 2302 89
= 184 991
imp 2304 89
all 2305
imp 2306 89
* 991 1
+ 2308 17
= 2309 710
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
imp 2303 2316
imp 2317 89
imp 2299 2318
imp 2319 89
imp 1719 258
imp 510 2321
all 2322
imp 2323 89
imp 995 2324
imp 2325 89
imp 2326 89
imp 258 2327
imp 2328 89
imp 1719 2287
all 2330
imp 2331 89
imp 784 2332
imp 2333 89
imp 2334 89
imp 995 2335
imp 2336 89
imp 2329 2337
imp 2320 2338
all 2339
= 991 0
imp 2341 919
= 298 1537
imp 2343 89
all 2344
imp 2345 89
= 184 1537
imp 2347 89
all 2348
imp 2349 89
* 1537 1
+ 2351 17
= 2352 127
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
imp 2346 2359
imp 2360 89
imp 2342 2361
imp 2362 89
imp 1723 258
imp 510 2364
all 2365
imp 2366 89
imp 1719 2367
imp 2368 89
imp 2369 89
imp 258 2370
imp 2371 89
imp 1723 671
all 2373
imp 2374 89
imp 510 2375
imp 2376 89
imp 2377 89
imp 1719 2378
imp 2379 89
imp 2372 2380
imp 2363 2381
all 2382
all 2383
spec 953 127 1113
spec 2384 17 2385
spec 2340 5 2386
spec 2297 1 2387
mp 940 2388 1113
mp 801 2389 1113
mp 948 2268 2390
intro 2391
mp 2267 1113 2392
intro 2393
gen 2394
mp 2172 2256 2395
intro 2396
dne 2397
mp 2170 1113 2398
intro 2399
gen 2400
mp 2165 2167 2401
intro 2402
dne 2403
mp 961 1113 2404
intro 2405
subst 2140 0 5 1820 2144
mp 2126 2127 2407
intro 2408
mp 961 1113 2409
intro 2410
mp 293 2406 2411
intro 2412
dne 2413
intro 2414
gen 2415
gen 2416
intro 2417
gen 2418
mp 2110 2151 2419
mp 965 2101 2420
intro 2421
imp 784 2287
all 2423
imp 2424 89
imp 784 2425
imp 2426 89
imp 2427 89
imp 661 2428
imp 2429 89
imp 2430 2264
imp 995 662
all 2432
imp 2433 89
imp 258 2434
imp 2435 89
imp 2436 89
imp 784 2437
imp 2438 89
imp 510 2287
all 2440
imp 2441 89
imp 784 2442
imp 2443 89
imp 2444 89
imp 258 2445
imp 2446 89
imp 2439 2447
all 2448
spec 682 17 1113
spec 2449 127 2450
spec 2431 1 2451
+ 142 713
= 722 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
+ 142 1706
+ 710 2308
= 2461 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2295 2430
imp 2469 2470
* 1537 5
+ 710 2472
+ 127 2351
= 2473 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 784 2321
all 2482
imp 2483 89
imp 995 2484
imp 2485 89
imp 2486 89
imp 661 2487
imp 2488 89
imp 2489 2329
imp 2481 2490
all 2491
* 1559 5
+ 142 2493
* 1559 1
+ 127 2495
= 2494 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 661 2364
all 2504
imp 2505 89
imp 1719 2506
imp 2507 89
imp 2508 89
imp 510 2509
imp 2510 89
imp 2511 2372
imp 2503 2512
all 2513
all 2514
spec 806 127 1113
spec 2515 5 2516
spec 2492 17 2517
spec 2471 1 2518
imp 1758 617
+ 713 5
= 2521 142
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 874 2526
imp 2527 89
imp 2274 2528
imp 2529 89
imp 2520 2530
imp 2531 89
+ 17 1706
= 2533 2462
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2532 2540
= 1 142
imp 292 2542
= 641 710
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 317 2548
imp 2549 89
imp 443 2550
imp 2551 89
imp 2543 2552
imp 2553 89
+ 991 330
= 698 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2554 2562
all 2563
spec 916 17 1113
spec 2564 127 2565
spec 2541 5 2566
mp 940 2567 1113
mp 2460 2519 2568
mp 801 2569 1113
mp 793 2452 2570
intro 2571
intro 2572
gen 2573
gen 2574
gen 2575
gen 2576
mp 954 2422 2577
intro 2578
imp 616 206
+ 163 1
= 2581 142
imp 2582 89
imp 812 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 622 2588
imp 2589 89
imp 2580 2590
imp 2591 89
imp 2592 89
all 2593
= 602 710
imp 2595 89
imp 601 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 443 2601
imp 2602 89
imp 831 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
spec 839 17 1113
spec 2608 5 2609
+ 710 746
= 745 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
spec 2616 1 1113
+ 5 70
* 17 0
+ 127 2621
= 2620 2622
spec 908 0 1113
= 698 1
+ 163 17
= 2626 1
* 127 0
+ 142 2628
= 1 2629
= 2629 1
+ 127 0
add0 127
law 2633
= 2629 143
mul0 17
law 2636
refl 2622
law 2638
subst 2635 2621 0 2637 2639
subst 2631 2632 127 2634 2640
subst 2630 2622 127 2641 2639
= 5 127
imp 616 2643
= 184 127
imp 2645 89
all 2646
imp 2647 89
+ 330 17
= 2649 142
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2648 2654
imp 2655 89
imp 622 2656
imp 2657 89
imp 2644 2658
imp 2659 89
imp 918 292
= 162 710
imp 2662 89
imp 874 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 924 2668
imp 2669 89
imp 2661 2670
imp 2671 89
imp 918 2542
+ 746 5
= 2674 710
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 812 2679
imp 2680 89
imp 924 2681
imp 2682 89
imp 2673 2683
imp 2684 89
imp 2685 2582
imp 2672 2686
imp 1758 292
= 7 991
imp 2689 89
all 2690
imp 2691 89
+ 1126 1
= 2693 991
imp 2694 89
imp 2692 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2274 2700
imp 2701 89
imp 2688 2702
imp 2703 89
= 1 710
imp 1758 2705
= 2521 991
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 874 2711
imp 2712 89
imp 2274 2713
imp 2714 89
imp 2706 2715
imp 2716 89
imp 2717 876
imp 2704 2718
all 2719
= 814 1537
imp 2721 89
imp 812 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 622 2727
imp 2728 89
imp 808 2729
imp 2730 89
= 1 991
imp 616 2732
= 623 1537
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 601 2738
imp 2739 89
imp 622 2740
imp 2741 89
imp 2733 2742
imp 2743 89
= 602 991
imp 2744 2745
imp 2731 2746
all 2747
all 2748
spec 904 127 1113
spec 2749 17 2750
spec 2720 1 2751
spec 2687 5 2752
mp 2592 2753 1113
mp 2660 2754 1113
subst 2627 127 2622 2642 2755
+ 1427 5
= 1 2626
= 2626 42
refl 641
law 2760
subst 2759 70 1427 1431 2761
subst 2758 641 2757 2762 2761
+ 5 1427
= 25 42
spec 15 5 1113
spec 2765 1427 2766
= 698 25
refl 2620
law 2769
subst 2768 70 1427 1431 2770
subst 2625 2764 2757 2767 2771
subst 2625 2757 641 2763 2772
subst 2625 641 2622 2756 2773
mp 2623 2624 2774
intro 2775
mp 910 2619 2776
intro 2777
mp 2618 1113 2778
intro 2779
gen 2780
mp 2594 2610 2781
intro 2782
dne 2783
intro 2784
gen 2785
gen 2786
gen 2787
mp 917 2579 2788
intro 2789
imp 918 616
+ 865 1
= 2792 710
imp 2793 89
imp 874 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 924 2799
imp 2800 89
imp 2791 2801
imp 2802 89
imp 2685 818
imp 2803 2804
imp 924 2805
imp 2717 879
imp 2704 2807
imp 2274 2808
all 2809
imp 2745 89
imp 601 2811
imp 2812 89
imp 2744 2813
imp 2731 2814
imp 622 2815
all 2816
all 2817
spec 898 127 1113
spec 2818 17 2819
spec 2810 5 2820
spec 2806 1 2821
mp 622 2822 2245
mp 825 2823 1113
mp 634 2824 1113
mp 603 1113 1113
intro 2826
intro 2827
mp 605 2825 2828
intro 2829
dne 2830
mp 603 1113 2831
intro 2832
+ 813 5
= 2834 1
mp 618 1113 1113
intro 2836
intro 2837
mp 633 1113 2838
intro 2839
dne 2840
mp 616 2841 1113
spec 3 1 1113
= 2834 13
= 813 1
* 0 5
spec 49 5 1113
= 813 1427
subst 2848 17 0 1113 1322
subst 2845 2846 0 2847 2849
refl 602
law 2851
subst 2844 69 0 2850 2852
subst 2835 2 1 2843 2853
subst 2835 1 127 2842 2854
mp 603 1113 2855
intro 2856
mp 977 2833 2857
intro 2858
dne 2859
intro 2860
intro 2861
gen 2862
gen 2863
gen 2864
gen 2865
mp 905 2790 2866
intro 2867
mp 822 1113 1113
intro 2869
intro 2870
mp 824 1113 2871
intro 2872
dne 2873
mp 622 2874 1113
= 2834 142
imp 2876 89
imp 928 2877
imp 2878 89
= 929 710
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 928 2884
imp 2885 89
imp 864 2881
imp 2887 89
+ 1871 1
= 2889 991
imp 2890 89
imp 2692 2891
imp 2892 89
= 127 1
imp 919 89
imp 2894 2895
= 184 710
imp 2897 89
all 2898
imp 2899 89
+ 865 5
= 2901 710
imp 2902 89
imp 2900 2903
imp 2904 89
= 480 991
imp 2906 89
all 2907
imp 2908 89
+ 1871 17
= 2910 991
imp 2911 89
imp 2909 2912
imp 2913 89
+ 711 1
= 2915 991
imp 2916 89
imp 2692 2917
imp 2918 89
= 142 5
imp 2920 882
imp 2921 89
imp 2919 2922
imp 2914 2923
= 435 1537
imp 2925 89
all 2926
imp 2927 89
* 991 710
+ 2929 127
= 2930 1537
imp 2931 89
imp 2928 2932
imp 2933 89
= 7 1537
imp 2935 89
all 2936
imp 2937 89
+ 1706 1
= 2939 1537
imp 2940 89
imp 2938 2941
imp 2942 89
= 710 5
imp 2894 89
imp 2944 2945
imp 2946 89
imp 2943 2947
imp 2934 2948
all 2949
= 480 1559
imp 2951 89
all 2952
imp 2953 89
* 1537 991
+ 2955 17
= 2956 1559
imp 2957 89
imp 2954 2958
imp 2959 89
= 7 1559
imp 2961 89
all 2962
imp 2963 89
+ 2472 1
= 2965 1559
imp 2966 89
imp 2964 2967
imp 2968 89
= 991 5
imp 2970 882
imp 2971 89
imp 2969 2972
imp 2960 2973
all 2974
all 2975
v n9
= 480 2977
imp 2978 89
all 2979
imp 2980 89
* 1559 127
+ 2982 17
= 2983 2977
imp 2984 89
imp 2981 2985
imp 2986 89
= 7 2977
imp 2988 89
all 2989
imp 2990 89
+ 2493 1
= 2992 2977
imp 2993 89
imp 2991 2994
imp 2995 89
imp 2996 884
imp 2987 2997
all 2998
all 2999
all 3000
v n10
= 866 3002
imp 3003 89
imp 864 3004
imp 3005 89
= 875 3002
imp 3007 89
imp 874 3008
imp 3009 89
imp 3010 884
imp 3006 3011
all 3012
all 3013
all 3014
all 3015
spec 891 710 1113
spec 3016 142 3017
spec 3001 127 3018
spec 2976 5 3019
spec 2950 1 3020
spec 2924 17 3021
mp 2905 3022 1113
mp 2888 3023 1113
mp 919 1113 1113
intro 3025
intro 3026
mp 2896 3024 3027
intro 3028
dne 3029
subst 2893 5 17 3030 1113
intro 3031
mp 864 1113 1113
mp 2880 3033 1113
intro 3034
mp 2888 3032 3035
mp 870 1113 3036
intro 3037
gen 3038
mp 2882 1113 3039
intro 3040
dne 3041
intro 3042
mp 2883 1113 1113
intro 3044
intro 3045
mp 2885 1113 3046
intro 3047
dne 3048
mp 2883 3043 3049
intro 3050
mp 928 1113 1113
intro 3052
intro 3053
mp 2885 1113 3054
intro 3055
dne 3056
mp 928 3051 3057
intro 3058
imp 918 2298
imp 924 2886
imp 3061 89
imp 3060 3062
mp 3061 1113 1113
intro 3064
intro 3065
mp 3063 1113 3066
intro 3067
dne 3068
mp 924 3069 1113
mp 2886 3059 3070
intro 3071
mp 815 1113 1113
intro 3073
intro 3074
mp 817 1113 3075
intro 3076
dne 3077
mp 815 3072 3078
intro 3079
mp 812 1113 1113
intro 3081
intro 3082
mp 817 1113 3083
intro 3084
dne 3085
mp 812 3080 3086
intro 3087
mp 818 3088 1113
mp 2879 1113 3089
intro 3090
gen 3091
mp 820 2875 3092
intro 3093
dne 3094
intro 3095
intro 3096
intro 3097
gen 3098
gen 3099
gen 3100
gen 3101
mp 899 2868 3102
intro 3103
= 710 208
imp 3105 89
all 3106
spec 573 142 1113
= 298 394
imp 3109 89
all 3110
imp 3111 89
= 298 434
imp 3113 89
all 3114
imp 3115 89
= 435 5
imp 3117 89
all 3118
imp 3119 89
imp 3120 302
imp 3116 3121
imp 123 302
imp 443 3123
all 3124
spec 140 51 1113
spec 3125 183 3126
spec 3122 142 3127
imp 112 578
spec 190 0 1113
spec 3129 17 3130
mp 2231 3131 2238
mp 3112 3128 3132
intro 3033
intro 3134
mp 869 1113 3135
intro 3136
dne 3137
mp 864 3133 3138
mp 2274 3108 3139
= 142 17
imp 880 89
imp 3141 3142
imp 3143 89
= 435 6
imp 3145 89
all 3146
imp 3147 89
* 208 142
+ 3149 127
= 3150 991
imp 3151 89
imp 3148 3152
imp 3153 89
* 208 17
+ 3155 5
= 3156 991
imp 3157 89
imp 188 3158
imp 3159 89
= 128 710
imp 3161 89
all 3162
imp 3163 89
+ 710 1
= 3165 127
imp 3166 89
all 3167
imp 3168 89
+ 991 1
= 3170 5
imp 3171 89
all 3172
imp 3173 89
= 8 991
imp 3175 89
all 3176
imp 3177 89
= 710 1
imp 3178 3179
imp 3174 3180
spec 229 142 1113
spec 3181 17 3182
= 480 183
imp 3184 89
all 3185
imp 3186 89
* 6 127
+ 3188 17
= 3189 1537
+ 58 142
= 3191 1537
imp 3192 2176
imp 3190 3193
imp 3187 3194
= 435 394
imp 3196 89
all 3197
imp 3198 89
* 183 5
+ 3200 127
= 3201 1559
* 183 1
+ 3203 710
= 3204 1559
imp 3205 219
imp 3202 3206
imp 3199 3207
all 3208
+ 841 1
= 3210 434
imp 3211 89
all 3212
imp 3213 89
* 394 5
+ 3215 142
= 3216 2977
+ 584 17
= 3218 2977
imp 3219 219
imp 3217 3220
imp 3214 3221
all 3222
all 3223
= 847 3002
= 850 3002
imp 3226 219
imp 3225 3227
imp 845 3228
all 3229
all 3230
all 3231
v n11
= 847 3233
= 850 3233
imp 3235 219
imp 3234 3236
imp 845 3237
all 3238
all 3239
all 3240
all 3241
spec 859 991 1113
spec 3242 1 3243
spec 3232 5 3244
spec 3224 127 3245
spec 3209 17 3246
spec 3195 142 3247
mp 188 3248 1113
mp 3157 3249 1113
mp 3151 3250 1113
mp 3169 3183 3251
= 3210 183
imp 3253 89
all 3254
imp 3255 89
* 6 710
+ 3257 142
= 3258 1537
+ 58 17
= 3260 1537
imp 3261 3178
imp 3259 3262
imp 3256 3263
s 991
+ 3265 1
= 3266 394
imp 3267 89
all 3268
imp 3269 89
+ 3200 710
= 3271 1559
+ 3203 127
= 3273 1559
imp 3274 219
imp 3272 3275
imp 3270 3276
all 3277
s 1537
+ 3279 1
= 3280 434
imp 3281 89
all 3282
imp 3283 89
+ 3215 991
= 3285 2977
imp 3286 3220
imp 3284 3287
all 3288
all 3289
spec 3232 127 3244
spec 3290 5 3291
spec 3278 142 3292
spec 3264 17 3293
mp 3148 3294 1113
mp 3151 3295 1113
mp 3157 3296 1113
mp 3164 3252 3297
mp 3141 1113 3298
+ 3149 5
= 3150 3300
+ 1 142
= 3302 42
imp 3303 3141
+ 1 710
= 3305 13
imp 3306 2944
all 3307
spec 46 127 1113
spec 3308 5 3309
spec 3304 3149 3310
= 3258 1
= 1537 1
= 3189 3260
refl 142
law 3315
subst 2705 142 17 3298 3316
refl 3156
law 3318
subst 3314 17 142 3317 3319
= 1 3189
subst 3321 3156 991 1113 3319
subst 3313 3156 3300 3320 3322
subst 3312 991 3300 3323 1113
mp 3301 3311 3324
mp 880 3299 3325
intro 3326
intro 3327
mp 3157 1113 1113
intro 3329
intro 3330
mp 3159 1113 3331
intro 3332
dne 3333
mp 3157 3328 3334
intro 3335
mp 188 1113 1113
intro 3337
intro 3338
mp 3159 1113 3339
intro 3340
dne 3341
mp 188 3336 3342
intro 3343
+ 1312 17
= 3345 1537
imp 3346 89
imp 2213 3347
imp 3348 89
subst 3349 710 208 1113 1113
mp 3160 3344 3350
intro 3351
mp 3151 1113 1113
intro 3353
intro 3354
mp 3153 1113 3355
intro 3356
dne 3357
mp 3151 3352 3358
intro 3359
mp 3148 1113 1113
intro 3361
intro 3362
mp 3153 1113 3363
intro 3364
dne 3365
mp 3148 3360 3366
intro 3367
= 3210 5
imp 3369 89
all 3370
imp 3371 89
+ 1874 142
= 3373 1537
imp 3374 89
imp 3372 3375
imp 3376 89
subst 3377 710 208 1113 1113
mp 3154 3368 3378
mp 3144 1113 3379
intro 3380
gen 3381
mp 3107 3140 3382
intro 3383
dne 3384
intro 3385
intro 3386
gen 3387
gen 3388
gen 3389
gen 3390
gen 3391
gen 3392
mp 892 3104 3393
intro 3394
* 841 17
+ 3396 142
s 3397
+ 3398 1
= 3399 3397
imp 3400 89
all 3401
imp 3402 89
spec 196 847 1113
* 841 5
+ 3405 127
+ 3406 1
= 3407 3397
imp 3408 89
all 3409
imp 3410 89
= 3399 3406
imp 3412 89
all 3413
imp 3414 89
* 3265 127
+ 3416 710
s 3417
+ 3418 1
* 3265 17
+ 3420 142
= 3419 3421
imp 3422 89
all 3423
imp 3424 89
+ 3421 1
= 3426 5
imp 3427 89
all 3428
imp 3429 89
= 3419 5
imp 3431 89
all 3432
imp 3433 89
imp 3430 3434
imp 3425 3435
* 3279 142
+ 3437 991
s 3438
+ 3439 1
= 3440 17
imp 3441 89
all 3442
imp 3443 89
= 3440 5
imp 3445 89
all 3446
imp 3447 89
imp 123 3448
imp 3444 3449
all 3450
s 847
spec 140 3452 1113
spec 3451 850 3453
spec 3436 847 3454
+ 3396 841
+ 3456 1
= 3457 3406
imp 3458 89
all 3459
imp 3460 89
= 3399 3456
imp 3462 89
all 3463
imp 3464 89
+ 3416 3265
= 3419 3466
imp 3467 89
all 3468
imp 3469 89
+ 3466 1
= 3471 5
imp 3472 89
all 3473
imp 3474 89
imp 3475 3434
imp 3470 3476
+ 846 434
spec 3451 3478 3453
spec 3477 850 3479
+ 3396 434
+ 3481 1
= 3482 3456
imp 3483 89
all 3484
imp 3485 89
= 3399 3481
imp 3487 89
all 3488
imp 3489 89
+ 3416 841
= 3419 3491
imp 3492 89
all 3493
imp 3494 89
+ 3491 1
= 3496 5
imp 3497 89
all 3498
imp 3499 89
imp 3500 3434
imp 3495 3501
+ 846 394
spec 3451 3503 3453
spec 3502 3478 3504
= 3452 3503
= 3398 1
imp 3507 3434
spec 125 3452 1113
spec 3508 3503 3509
= 1 3481
addS 846 127
law 3512
refl 3503
law 3514
subst 3511 3503 3452 3513 3515
mp 3506 3510 3516
mp 3490 3505 3517
+ 3396 1
= 3519 3396
imp 3520 89
all 3521
imp 3522 89
+ 3416 1
= 3524 3416
imp 3525 89
all 3526
imp 3527 89
+ 3416 5
= 3496 3529
imp 3530 89
all 3531
imp 3532 89
imp 3372 3533
imp 3528 3534
+ 3437 1
= 3536 3437
imp 3537 89
all 3538
imp 3539 89
+ 3437 17
+ 3541 1
+ 3437 5
= 3542 3543
imp 3544 89
all 3545
imp 3546 89
imp 123 3547
imp 3540 3548
all 3549
s 1559
* 3551 710
+ 3552 1
= 3553 127
imp 3554 89
all 3555
imp 3556 89
+ 3552 17
+ 3558 1
= 3559 150
imp 3560 89
all 3561
imp 3562 89
imp 123 3563
imp 3557 3564
all 3565
all 3566
spec 159 846 1113
spec 3567 846 3568
spec 3550 394 3569
spec 3535 434 3570
spec 107 846 1113
mp 3523 3571 3572
mp 845 3573 1113
mp 3486 3518 3574
mp 3465 3480 3575
+ 3405 1
= 3577 3406
imp 3578 89
all 3579
imp 3580 89
= 3457 3405
imp 3582 89
all 3583
imp 3584 89
= 3471 3420
imp 3586 89
all 3587
imp 3588 89
+ 3420 1
= 3590 5
imp 3591 89
all 3592
imp 3593 89
imp 3594 3475
imp 3589 3595
+ 3437 3279
+ 3597 1
= 3598 17
imp 3599 89
all 3600
imp 3601 89
= 3598 5
imp 3603 89
all 3604
imp 3605 89
imp 123 3606
imp 3602 3607
all 3608
spec 140 3478 1113
spec 3609 849 3610
spec 3596 850 3611
* 841 183
+ 3613 1
= 3614 3405
imp 3615 89
all 3616
imp 3617 89
= 3457 3613
imp 3619 89
all 3620
imp 3621 89
* 3265 394
= 3471 3623
imp 3624 89
all 3625
imp 3626 89
+ 3623 1
= 3628 5
imp 3629 89
all 3630
imp 3631 89
imp 3632 3475
imp 3627 3633
* 434 6
spec 3609 3635 3610
spec 3634 849 3636
= 3478 3635
= 3456 1
imp 3639 3475
spec 125 3478 1113
spec 3640 3635 3641
= 1 3613
mulS 434 5
law 3644
refl 3635
law 3646
subst 3643 3635 3478 3645 3647
mp 3638 3642 3648
mp 3622 3637 3649
= 3210 841
imp 3651 89
all 3652
imp 3653 89
= 3266 3265
imp 3655 89
all 3656
imp 3657 89
* 3265 5
= 3628 3659
imp 3660 89
all 3661
imp 3662 89
imp 2213 3663
imp 3658 3664
= 3280 3279
imp 3666 89
all 3667
imp 3668 89
* 3279 17
+ 3670 1
* 3279 5
= 3671 3672
imp 3673 89
all 3674
imp 3675 89
imp 123 3676
imp 3669 3677
all 3678
+ 3551 1
= 3680 127
imp 3681 89
all 3682
imp 3683 89
* 3551 17
+ 3685 1
= 3686 163
imp 3687 89
all 3688
imp 3689 89
imp 123 3690
imp 3684 3691
all 3692
all 3693
spec 172 434 1113
spec 3694 434 3695
spec 3679 6 3696
spec 3665 1 3697
spec 107 434 1113
mp 3654 3698 3699
mp 201 3700 1113
mp 3618 3650 3701
mp 3585 3612 3702
= 850 850
spec 3579 17 1113
refl 850
law 3706
mp 3704 3705 3707
intro 3708
mp 3581 3703 3709
mp 3461 3576 3710
mp 3415 3455 3711
= 850 847
= 3406 1
imp 3714 3430
spec 125 850 1113
spec 3715 847 3716
= 1 3397
refl 847
law 3719
subst 3718 847 710 1113 3720
subst 3714 710 847 3721 1113
mp 3713 3717 3722
mp 3411 3712 3723
mp 3403 3404 3724
intro 3725
imp 219 89
spec 359 1 1113
spec 358 5 3728
mp 3727 3729 1113
mp 201 3726 3730
intro 3731
dne 3732
intro 3733
intro 3734
intro 3735
gen 3736
gen 3737
gen 3738
gen 3739
gen 3740
gen 3741
mp 860 3395 3742
intro 3743
= 602 142
imp 3745 89
imp 601 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 302 3754
spec 614 5 1113
spec 3755 1 3756
spec 2235 1 2236
spec 112 1 1113
mp 112 3758 3759
subst 206 0 1 1113 2241
mp 206 1113 3761
intro 3762
mp 2233 3760 3763
mp 302 3757 3764
imp 2594 89
imp 918 206
imp 879 89
all 3768
imp 3769 89
imp 924 3770
imp 3771 89
imp 3767 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
spec 3775 5 1113
imp 818 2803
imp 879 2704
all 3780
imp 2813 2731
all 3782
all 3783
spec 829 127 1113
spec 3784 17 3785
spec 3781 5 3786
spec 3779 1 3787
mp 606 3788 1113
mp 825 3778 3789
intro 3790
mp 3777 1113 3791
intro 3792
gen 3793
mp 608 1113 3794
intro 3795
dne 3796
mp 3766 1113 3797
intro 3798
gen 3799
mp 611 3765 3800
intro 3801
dne 3802
mp 838 1113 3803
intro 3804
= 0 0
imp 206 3806
* 5 0
+ 3808 1
= 3809 17
imp 3810 89
imp 317 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 302 3816
imp 3817 89
imp 3807 3818
imp 3819 89
spec 836 0 1113
intro 2241
mp 3807 1113 3822
imp 302 2233
spec 204 0 1113
spec 3824 1 3825
mp 302 3826 1113
subst 261 1 0 1113 1195
mp 2232 3827 3828
intro 3829
dne 3830
intro 3831
mp 3817 3823 3832
intro 3833
mp 3820 3821 3834
intro 3835
mp 838 1113 3836
intro 3837
mp 207 3805 3838
intro 3839
dne 3840
gen 3841
gen 3842
mp 840 3744 3843
intro 3844
spec 3824 17 3825
= 298 183
imp 3847 89
all 3848
imp 3849 89
imp 201 302
imp 3850 3851
spec 3125 208 3126
spec 3852 17 3853
spec 3129 1 3130
mp 112 3855 3759
mp 578 3854 3856
mp 605 1113 2249
intro 3858
dne 3859
mp 601 3857 3860
mp 622 3846 3861
refl 17
law 3863
subst 617 17 0 1113 3864
mp 2226 3862 3865
intro 3866
dne 3867
intro 3868
mp 808 1113 3869
spec 819 1 1113
mp 606 3871 1113
intro 3872
intro 3873
mp 822 3870 3874
intro 3875
intro 3876
gen 3877
gen 3878
gen 3879
gen 3880
mp 830 3845 3881
intro 3882
+ 127 69
+ 0 70
= 3884 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
spec 708 1 1113
spec 707 5 3893
+ 142 69
= 3895 3885
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
+ 142 70
= 3884 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
+ 142 163
+ 710 330
= 3911 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
+ 710 163
+ 17 330
= 3920 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
= 3911 3921
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3928 3935
imp 3919 3936
+ 710 744
= 3938 756
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
= 3938 747
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 754 3952
imp 3945 3953
all 3954
spec 742 1 1113
spec 741 5 3956
spec 3955 17 3957
spec 3937 0 3958
+ 127 70
= 3895 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
= 698 3912
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3928 3974
spec 766 1 1113
spec 765 17 3976
spec 3975 5 3977
= 70 710
imp 3979 89
all 3980
imp 3981 89
+ 710 1706
+ 17 2308
= 3983 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 3928
imp 3982 3992
= 330 991
imp 3994 89
all 3995
imp 3996 89
+ 127 2472
+ 17 2351
= 3998 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 754
imp 3997 4007
all 4008
spec 776 1 1113
spec 775 127 4010
spec 4009 17 4011
spec 3993 5 4012
mp 790 1113 1113
intro 4014
intro 4015
mp 792 1113 4016
intro 4017
dne 4018
mp 661 1113 1113
intro 4020
intro 4021
mp 789 4019 4022
intro 4023
dne 4024
mp 661 4013 4025
mp 721 4026 1113
mp 3967 3978 4027
mp 3910 3959 4028
spec 779 1 1113
spec 778 17 4030
mp 510 1113 1113
intro 4032
intro 4033
mp 792 1113 4034
intro 4035
dne 4036
mp 510 4031 4037
mp 3902 4029 4038
mp 3892 3894 4039
mp 258 1113 4040
mp 661 1113 4025
imp 995 510
imp 784 4043
all 4044
imp 4045 89
imp 3982 4046
imp 4047 89
imp 4048 89
imp 1224 4049
mp 4048 1113 1113
intro 4051
intro 4052
mp 4050 1113 4053
intro 4054
dne 4055
mp 4045 1113 1113
intro 4057
intro 4058
mp 4047 4056 4059
intro 4060
dne 4061
spec 4044 1 4062
+ 710 69
= 4064 3885
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
spec 707 127 3893
= 4064 3903
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
+ 991 163
= 4080 3912
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
= 4080 3921
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 3928 4094
imp 4087 4095
+ 1537 744
= 4097 756
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
= 4097 747
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 754 4111
imp 4104 4112
all 4113
spec 741 127 3956
spec 4114 17 4115
spec 4096 0 4116
+ 710 70
= 3895 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
spec 3975 127 3977
= 70 991
imp 4127 89
all 4128
imp 4129 89
= 2473 3999
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 3928
imp 4130 4138
= 330 1537
imp 4140 89
all 4141
imp 4142 89
+ 127 2493
+ 17 2495
= 4144 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 754
imp 4143 4153
all 4154
spec 775 142 4010
spec 4155 17 4156
spec 4139 127 4157
mp 784 4158 1113
+ 142 2308
= 3983 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
+ 991 2472
= 4168 3999
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
+ 17 2472
+ 991 2351
= 4176 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4175 4184
+ 17 2493
= 4186 2496
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4152 4193
all 4194
spec 766 142 1113
spec 4195 127 4196
spec 4185 17 4197
mp 4167 4198 1113
mp 2469 4159 4199
mp 4125 4126 4200
mp 4079 4117 4201
mp 510 4031 1113
mp 3902 4202 4203
mp 4071 4072 4204
mp 661 4063 4205
mp 784 4206 1113
intro 4207
intro 4208
gen 4209
mp 795 4042 4210
intro 4211
mp 798 4041 4212
intro 4213
intro 4214
intro 4215
gen 4216
gen 4217
gen 4218
gen 4219
mp 807 3883 4220
intro 4221
+ 0 746
= 745 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
+ 17 2628
= 4231 699
imp 4232 89
all 4233
imp 4234 89
spec 4228 0 1113
+ 5 2621
= 4237 3885
spec 4233 1 1113
= 4231 1
= 163 1
+ 0 163
= 1 4242
= 4242 1
+ 0 1427
spec 3 1427 1113
= 4242 2
refl 3885
law 4248
subst 4247 70 1427 1431 4249
subst 4244 4245 1427 4246 4250
subst 4243 3885 1427 4251 4249
subst 4241 1427 3885 4252 1431
subst 1430 70 5 1113 1433
subst 881 70 3885 4253 4254
+ 5 0
add0 5
law 4257
= 4231 25
refl 4237
law 4260
subst 4259 2621 0 2637 4261
subst 4240 4256 5 4258 4262
subst 4240 5 3885 4255 4263
mp 4238 4239 4264
intro 4265
mp 4235 4236 4266
intro 4267
mp 4230 1113 4268
intro 4269
gen 4270
mp 290 1113 4271
intro 4272
dne 4273
intro 4274
gen 4275
gen 4276
mp 780 4222 4277
intro 4278
+ 127 2308
= 2461 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
+ 142 2351
= 2473 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
+ 991 2493
+ 710 2495
= 4296 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
* 1537 813
+ 710 4305
= 4306 4288
imp 4307 89
all 4308
imp 4309 89
spec 4302 69 1113
* 991 69
+ 142 4312
* 991 70
+ 127 4314
= 4313 4315
spec 4308 70 1113
= 4306 1
* 1704 5
+ 142 4319
* 1537 127
* 4321 17
+ 710 4322
= 4323 1
+ 710 1704
= 4325 1
= 2461 1
+ 127 1705
* 4321 5
+ 142 4329
= 4330 1
* 17 991
* 1 4332
+ 4333 127
* 1537 163
+ 142 4335
= 1 4336
= 4336 1
+ 127 4333
= 143 3302
spec 15 127 1113
spec 4340 4333 4341
= 4336 143
= 4335 1
* 991 1427
* 1537 1576
= 4346 1
* 1 1704
* 5 4321
= 4349 59
* 1 1537
= 2351 4351
spec 66 991 1113
spec 4352 17 4353
refl 4348
law 4355
subst 4350 1704 4332 4354 4356
* 1 991
* 4358 17
* 5 1537
* 4360 1
* 5 2351
= 4361 4362
spec 85 991 1992
spec 4363 17 4364
* 2308 17
* 2472 127
= 4367 1312
spec 4352 1 4353
refl 4366
law 4370
subst 4368 2308 4358 4369 4371
= 1 4367
* 2472 1
* 1537 59
= 4374 4375
* 2493 1
* 1559 59
= 4377 4378
all 4379
spec 86 991 1113
spec 4380 1 4381
spec 4376 17 4382
subst 4373 4366 4345 4383 4371
subst 4347 4366 4359 4372 4384
subst 4347 4359 4348 4365 4385
subst 4347 4348 4333 4357 4386
= 4335 2351
refl 4314
law 4389
subst 4388 70 1427 1431 4390
subst 4344 4345 4333 4387 4391
refl 4315
law 4393
subst 4343 4314 4333 4392 4394
subst 4338 4339 4334 4342 4395
subst 4337 4315 4334 4396 4394
= 4330 143
= 4329 1
* 4332 1
* 127 1537
* 4401 5
= 4402 1
* 17 4358
* 127 4360
= 4405 1
* 1427 991
spec 2018 991 2019
* 70 991
* 163 1537
= 4410 4351
refl 4409
law 4412
subst 4411 70 1427 1431 4413
= 1 4410
spec 1893 991 2029
subst 4415 4409 4404 4416 4413
subst 4406 4409 4407 4414 4417
subst 4406 4407 4333 4408 4418
* 17 2308
* 127 2472
= 4421 330
refl 4420
law 4423
subst 4422 2308 4358 4369 4424
* 4401 1
* 127 2351
= 4426 4427
spec 2027 991 2028
spec 4428 1 4429
subst 4403 4420 4404 4425 4430
subst 4403 4404 4333 4419 4431
= 4329 64
refl 1705
law 4434
subst 4433 1704 4332 4354 4435
subst 4399 4400 4333 4432 4436
refl 4328
law 4438
subst 4398 1705 4333 4437 4439
subst 4331 4339 4334 4342 4440
subst 4331 4334 4315 4397 4441
+ 142 64
= 2461 4443
= 1 4321
refl 1704
law 4446
subst 4445 1704 710 1113 4447
refl 714
law 4449
subst 4444 710 1704 4448 4450
subst 4327 4328 4315 4442 4451
subst 4326 714 4315 4452 1113
+ 710 1427
= 4323 4454
refl 4320
law 4456
subst 4455 1704 710 1113 4457
subst 4324 712 4315 4453 4458
* 5 4332
+ 4460 142
= 1 4323
+ 142 4460
= 3165 3305
spec 15 142 1113
spec 4464 4460 4465
= 4323 3165
= 4322 1
* 4332 5
* 4401 17
= 4470 1
* 5 991
* 17 4472
* 17 1537
* 127 4474
= 4475 1
* 1311 991
= 2011 2034
spec 1894 17 1895
spec 4478 991 4479
* 69 991
* 813 1537
= 4482 4351
refl 4481
law 4484
subst 4483 69 1311 1315 4485
= 1 4482
= 968 1969
spec 2027 5 2028
spec 4488 991 4489
subst 4487 4481 4473 4490 4485
subst 4476 4481 4477 4486 4491
subst 4476 4477 4460 4480 4492
* 17 1706
* 1537 17
* 127 4495
= 4496 330
spec 4352 5 4353
refl 4494
law 4499
subst 4497 1706 4472 4498 4500
spec 4428 5 4429
subst 4471 4494 4473 4501 4502
subst 4471 4473 4460 4493 4503
= 4322 1427
refl 4319
law 4506
subst 4505 1704 4332 4354 4507
subst 4468 4469 4460 4504 4508
subst 4467 4319 4460 4509 4457
subst 4324 4463 4461 4466 4510
subst 4462 4320 4461 4511 4457
= 4306 3165
= 4305 1
* 991 1311
* 1537 1015
= 4516 1
* 5 1704
* 17 4321
= 4519 70
refl 4518
law 4521
subst 4520 1704 4332 4354 4522
* 4472 17
* 4474 1
* 17 2351
= 4525 4526
spec 1894 991 1895
spec 4527 17 4528
* 1706 17
* 4495 127
= 4531 1312
refl 4530
law 4533
subst 4532 1706 4472 4498 4534
= 1 4531
* 4495 1
* 1537 70
= 4537 4538
spec 4380 5 4381
spec 4539 17 4540
subst 4536 4530 4515 4541 4534
subst 4517 4530 4524 4535 4542
subst 4517 4524 4518 4529 4543
subst 4517 4518 4460 4523 4544
= 4305 2351
refl 4312
law 4547
subst 4546 69 1311 1315 4548
subst 4514 4515 4460 4545 4549
refl 4313
law 4551
subst 4513 4312 4460 4550 4552
subst 4318 4463 4461 4466 4553
subst 4318 4461 4320 4512 4554
subst 4318 4320 4315 4459 4555
mp 4316 4317 4556
intro 4557
mp 4310 4311 4558
intro 4559
mp 4304 1113 4560
intro 4561
gen 4562
mp 717 1113 4563
intro 4564
dne 4565
mp 4295 1113 4566
intro 4567
gen 4568
mp 720 1113 4569
intro 4570
dne 4571
mp 4287 1113 4572
intro 4573
gen 4574
mp 770 1113 4575
intro 4576
dne 4577
intro 4578
intro 4579
gen 4580
gen 4581
gen 4582
gen 4583
mp 777 4279 4584
intro 4585
spec 2467 1 1113
= 747 745
spec 2455 5 1113
+ 142 1126
= 1 4590
refl 745
law 4592
subst 4591 745 747 1113 4593
mp 4588 4589 4594
intro 4595
mp 2457 4587 4596
intro 4597
mp 2469 1113 4598
intro 4599
gen 4600
mp 750 1113 4601
intro 4602
dne 4603
mp 2460 1113 4604
intro 4605
gen 4606
mp 753 1113 4607
intro 4608
dne 4609
intro 4610
gen 4611
gen 4612
gen 4613
mp 767 4586 4614
intro 4615
= 3983 4280
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
= 4168 4288
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
+ 1537 2493
= 4631 4297
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
* 2977 5
+ 1559 4639
* 2977 1
+ 991 4641
= 4640 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
* 1559 148
+ 1537 4650
= 4651 4297
imp 4652 89
all 4653
imp 4654 89
spec 4647 150 1113
* 1537 150
+ 991 4657
* 1537 25
+ 142 4659
= 4658 4660
spec 4653 25 1113
= 4651 1
+ 991 4321
+ 4664 2472
* 1559 142
+ 1537 4666
* 1559 17
+ 4667 4668
= 4669 1
+ 710 4495
+ 4671 2472
+ 991 2982
+ 4673 4668
= 4674 1
+ 2473 4495
+ 991 4668
+ 4677 2982
= 4678 1
+ 4288 4495
+ 710 2493
+ 4681 2982
= 4682 1
+ 4474 142
+ 4351 4684
* 1559 150
+ 710 4686
= 1 4687
= 4687 1
+ 4351 4474
+ 142 4690
* 5 1559
* 127 1559
+ 4692 4693
+ 710 4694
= 4695 1
+ 142 4474
+ 4351 4697
+ 710 4693
+ 4692 4699
+ 4692 1
= 4700 4701
spec 4464 4474 4465
refl 4698
law 4704
subst 4702 4697 4684 4703 4705
+ 710 4701
+ 4692 3165
= 4707 4708
+ 991 8
+ 5 3170
= 4710 4711
all 4712
spec 34 142 1113
spec 4713 4351 4714
spec 4709 4474 4715
subst 4696 4698 4685 4706 4716
= 4687 3165
= 4686 1
* 1537 42
+ 5 127
* 1559 4721
= 4722 1
+ 2351 4495
+ 2493 2982
= 4725 1
+ 4351 4495
+ 4692 2982
= 4728 4701
* 1 1559
= 2495 4730
spec 66 1537 1113
spec 4731 17 4732
refl 4727
law 4734
subst 4729 4495 4474 4733 4735
+ 1 2982
= 4725 4737
spec 4731 1 4732
refl 4724
law 4740
subst 4738 2351 4351 4739 4741
subst 4726 4727 4690 4736 4742
* 1559 8
+ 2493 2495
= 4744 4745
* 2977 8
+ 4639 4641
= 4747 4748
all 4749
spec 74 1537 1113
spec 4750 1 4751
spec 4746 17 4752
subst 4723 4724 4690 4743 4753
= 4686 2495
+ 1 127
= 128 4756
spec 15 17 1113
spec 4757 1 4758
refl 4659
law 4760
subst 4755 25 42 4759 4761
subst 4719 4720 4690 4754 4762
refl 4660
law 4764
subst 4718 4659 4690 4763 4765
subst 4689 4691 4685 4717 4766
subst 4688 4660 4685 4767 4765
+ 4351 142
+ 4769 4474
+ 4692 710
+ 4771 4693
= 4772 1
+ 4771 1
= 4774 4708
* 17 2977
+ 4776 5
+ 4777 1
+ 4776 8
= 4778 4779
all 4780
spec 23 4351 1113
spec 4781 142 4782
spec 4775 4474 4783
subst 4773 4698 4685 4706 4784
+ 4769 4495
+ 4771 2982
= 4787 4774
refl 4786
law 4789
subst 4788 4495 4474 4733 4790
= 4682 4737
= 4681 1
+ 142 4351
spec 4464 4351 4465
= 4681 3165
refl 4288
law 4797
subst 4796 2351 4351 4739 4798
subst 4793 4794 4769 4795 4799
refl 4680
law 4801
subst 4792 4288 4769 4800 4802
subst 4683 4786 4770 4791 4803
subst 4683 4770 4685 4785 4804
subst 4683 4685 4660 4768 4805
= 4678 4737
refl 4676
law 4808
subst 4807 2473 4288 1113 4809
subst 4679 4680 4660 4806 4810
+ 4474 710
+ 4360 4812
= 1 4678
+ 4360 710
+ 4815 4474
* 17 1559
+ 4817 991
+ 4818 4693
= 4819 1
+ 710 4474
+ 4360 4821
+ 991 4693
+ 4817 4823
+ 4817 1
= 4824 4825
+ 1 991
= 3170 4827
spec 15 710 1113
spec 4828 4474 4829
refl 4822
law 4831
subst 4826 4821 4812 4830 4832
+ 4818 1
+ 4817 3170
= 4834 4835
* 127 2977
+ 4837 5
+ 4838 1
+ 4837 8
= 4839 4840
all 4841
spec 23 4360 1113
spec 4842 710 4843
spec 4836 4474 4844
subst 4820 4822 4813 4833 4845
+ 4815 4495
+ 4818 2982
= 4848 4834
refl 4847
law 4850
subst 4849 4495 4474 4733 4851
= 4677 1
+ 710 4360
spec 4828 4360 4829
= 4677 3170
spec 4731 5 4732
refl 2473
law 4858
subst 4856 2472 4360 4857 4859
subst 4853 4854 4815 4855 4860
subst 4807 2473 4815 4861 4809
subst 4679 4847 4816 4852 4862
subst 4679 4816 4813 4846 4863
subst 4814 4676 4813 4864 4809
+ 4812 4360
+ 4693 991
+ 4867 4817
= 4868 1
+ 4474 4815
+ 4693 4825
+ 4693 1
+ 4817 4872
= 4871 4873
* 142 2977
+ 4875 8
+ 4875 1
+ 5 4877
= 4876 4878
all 4879
spec 34 4474 1113
spec 4880 4360 4881
spec 4874 710 4882
+ 4474 4854
+ 991 4817
+ 4693 4885
= 4886 4872
refl 4884
law 4888
subst 4887 4854 4815 4855 4889
+ 4867 1
+ 4693 3170
= 4891 4892
+ 4875 5
+ 4894 1
= 4895 4876
all 4896
spec 23 4474 1113
spec 4897 710 4898
spec 4893 4360 4899
subst 4869 4884 4870 4890 4900
subst 4869 4870 4813 4883 4901
+ 4812 2472
+ 4867 4668
= 4904 4891
refl 4903
law 4906
subst 4905 2472 4360 4857 4907
+ 1 4668
= 4674 4909
= 4673 1
= 4673 3170
refl 4671
law 4913
subst 4912 4495 4474 4733 4914
subst 4911 4821 4812 4830 4915
refl 4672
law 4917
subst 4910 4671 4812 4916 4918
subst 4675 4903 4866 4908 4919
subst 4675 4866 4813 4902 4920
subst 4675 4813 4676 4865 4921
subst 4675 4676 4660 4811 4922
= 4669 4909
refl 4665
law 4925
subst 4924 4664 4671 1113 4926
subst 4670 4672 4660 4923 4927
+ 4401 991
+ 4360 4929
= 1 4669
+ 4929 4360
* 142 1559
+ 4933 1537
+ 4934 4817
= 4935 1
+ 4360 991
+ 4401 4937
+ 4933 4825
+ 4933 1
+ 4817 4940
= 4939 4941
* 710 2977
+ 4943 8
+ 4943 1
+ 5 4945
= 4944 4946
all 4947
spec 34 4401 1113
spec 4948 4360 4949
spec 4942 991 4950
+ 991 4360
+ 4401 4952
+ 1537 4817
+ 4933 4954
= 4955 4940
+ 1537 1
+ 1 1537
= 4957 4958
spec 15 991 1113
spec 4959 4360 4960
refl 4953
law 4962
subst 4956 4952 4937 4961 4963
+ 4934 1
+ 4933 4957
= 4965 4966
+ 4943 5
+ 4968 1
= 4969 4944
all 4970
spec 23 4401 1113
spec 4971 991 4972
spec 4967 4360 4973
subst 4936 4953 4938 4964 4974
subst 4936 4938 4930 4951 4975
+ 4929 2472
+ 4934 4668
= 4978 4965
refl 4977
law 4980
subst 4979 2472 4360 4857 4981
= 4667 1
+ 991 4401
spec 4959 4401 4960
= 4667 4957
spec 4731 127 4732
refl 4664
law 4988
subst 4986 4321 4401 4987 4989
subst 4983 4984 4929 4985 4990
subst 4924 4664 4929 4991 4926
subst 4670 4977 4932 4982 4992
subst 4670 4932 4930 4976 4993
subst 4931 4665 4930 4994 4926
+ 4360 4401
+ 991 4996
+ 4817 4933
+ 1537 4998
= 4999 1
+ 4360 4984
+ 1537 4933
+ 4817 5002
= 5003 4825
refl 5001
law 5005
subst 5004 4984 4929 4985 5006
+ 1537 4825
+ 4817 4957
= 5008 5009
+ 1559 8
+ 1559 1
+ 5 5012
= 5011 5013
all 5014
spec 34 991 1113
spec 5015 4360 5016
spec 5010 4401 5017
subst 5000 5001 4930 5007 5018
= 4651 4957
= 4650 1
* 1537 4721
+ 17 142
* 1559 5023
= 5024 1
+ 2472 4321
+ 4668 4666
= 5027 1
+ 4360 4321
+ 4817 4666
= 5030 4825
refl 5029
law 5032
subst 5031 4321 4401 4987 5033
+ 1 4666
= 5027 5035
refl 5026
law 5037
subst 5036 2472 4360 4857 5038
subst 5028 5029 4996 5034 5039
* 1559 25
+ 4668 2495
= 5041 5042
spec 4750 5 4751
spec 5043 127 5044
subst 5025 5026 4996 5040 5045
= 4650 2495
spec 4340 5 4341
refl 4657
law 5049
subst 5047 150 4721 5048 5050
subst 5021 5022 4996 5046 5051
refl 4658
law 5053
subst 5020 4657 4996 5052 5054
subst 4663 4997 4930 5019 5055
subst 4663 4930 4665 4995 5056
subst 4663 4665 4660 4928 5057
mp 4661 4662 5058
intro 5059
mp 4655 4656 5060
intro 5061
mp 4649 1113 5062
intro 5063
gen 5064
mp 4291 1113 5065
intro 5066
dne 5067
mp 4638 1113 5068
intro 5069
gen 5070
mp 4294 1113 5071
intro 5072
dne 5073
mp 4630 1113 5074
intro 5075
gen 5076
mp 717 1113 5077
intro 5078
dne 5079
mp 4623 1113 5080
intro 5081
gen 5082
mp 720 1113 5083
intro 5084
dne 5085
intro 5086
intro 5087
gen 5088
gen 5089
gen 5090
gen 5091
mp 743 4616 5092
intro 5093
+ 127 161
= 746 5095
imp 5096 89
all 5097
imp 5098 89
= 746 161
imp 5100 89
all 5101
imp 5102 89
+ 142 5
= 713 5104
imp 5105 89
all 5106
imp 5107 89
= 713 142
imp 5109 89
all 5110
imp 5111 89
imp 5108 5112
imp 1641 5113
= 2308 5
imp 5115 89
all 5116
imp 5117 89
= 2308 18
imp 5119 89
all 5120
imp 5121 89
= 2308 17
imp 5123 89
all 5124
imp 5125 89
imp 5122 5126
imp 5118 5127
all 5128
spec 696 127 1113
spec 5129 17 5130
spec 5114 163 5131
= 163 163
spec 5101 5 1113
refl 163
law 5135
mp 5133 5134 5136
intro 5137
mp 5103 5132 5138
= 330 698
spec 5097 1 1113
= 744 1
= 1 5095
refl 698
law 5144
subst 5143 698 699 1113 5145
+ 0 744
= 1 5147
= 5147 1
+ 0 1312
spec 3 1312 1113
= 5147 2
refl 699
law 5153
subst 5152 330 1312 1998 5154
subst 5149 5150 1312 5151 5155
subst 5148 699 1312 5156 5154
subst 5142 1312 699 5157 1998
subst 5142 699 698 5146 5158
mp 5140 5141 5159
intro 5160
mp 5099 5139 5161
mp 771 1113 5162
intro 5163
gen 5164
mp 702 1113 5165
intro 5166
dne 5167
mp 334 1113 5168
intro 5169
gen 5170
mp 705 1113 5171
intro 5172
dne 5173
intro 5174
gen 5175
gen 5176
mp 709 5094 5177
intro 5178
+ 5 17
= 330 5180
imp 5181 89
all 5182
imp 5183 89
= 746 17
imp 5185 89
all 5186
imp 5187 89
= 746 18
imp 5189 89
all 5190
imp 5191 89
imp 5192 1631
imp 5188 5193
= 713 18
imp 5195 89
all 5196
imp 5197 89
imp 5198 1641
imp 1637 5199
all 5200
spec 691 17 1113
spec 5201 1 5202
spec 5194 5 5203
mp 338 5204 1113
spec 2765 1 2766
subst 1631 8 13 5206 1113
mp 5184 5205 5207
intro 5208
intro 5209
gen 5210
gen 5211
gen 5212
mp 697 5179 5213
intro 5214
+ 127 17
= 746 5216
imp 5217 89
all 5218
= 713 127
imp 5220 89
all 5221
imp 5222 89
+ 142 127
+ 5224 1
= 5225 142
imp 5226 89
all 5227
imp 5228 89
spec 102 142 1113
subst 5118 0 17 3865 5230
intro 5231
= 128 0
imp 5233 89
all 5234
imp 5235 89
spec 561 17 1113
+ 127 142
+ 5238 1
+ 0 142
= 5239 5240
imp 5241 89
all 5242
imp 5243 89
+ 5104 1
+ 0 5
= 5245 5246
imp 5247 89
all 5248
imp 5249 89
= 143 0
imp 5251 89
all 5252
imp 5253 89
imp 5250 5254
+ 710 5
+ 5256 1
= 5257 18
imp 5258 89
all 5259
imp 5260 89
= 3165 17
imp 5262 89
all 5263
imp 5264 89
imp 5261 5265
all 5266
spec 181 17 1113
spec 5267 0 5268
spec 5255 127 5269
= 5225 5240
imp 5271 89
all 5272
imp 5273 89
= 5239 5224
imp 5275 89
all 5276
imp 5277 89
+ 142 710
+ 5279 1
+ 710 142
= 5280 5281
imp 5282 89
all 5283
imp 5284 89
+ 5281 1
= 5286 5
imp 5287 89
all 5288
imp 5289 89
= 5280 5
imp 5291 89
all 5292
imp 5293 89
imp 5290 5294
imp 5285 5295
+ 0 127
+ 710 991
+ 5298 1
= 5299 17
imp 5300 89
all 5301
imp 5302 89
= 5299 5
imp 5304 89
all 5305
imp 5306 89
imp 123 5307
imp 5303 5308
all 5309
+ 17 127
spec 140 5311 1113
spec 5310 5216 5312
spec 5296 5297 5313
= 5311 5216
= 5238 1
imp 5316 5294
spec 125 5311 1113
spec 5317 5216 5318
= 1 5224
spec 4340 17 4341
refl 5216
law 5322
subst 5320 5216 5311 5321 5323
mp 5315 5319 5324
mp 5278 5314 5325
= 143 5240
imp 5327 89
all 5328
imp 5329 89
= 5286 710
imp 5331 89
all 5332
imp 5333 89
= 3165 5
imp 5335 89
all 5336
imp 5337 89
imp 5338 5290
imp 5334 5339
+ 991 710
+ 5341 1
= 5342 17
imp 5343 89
all 5344
imp 5345 89
= 5342 5
imp 5347 89
all 5348
imp 5349 89
imp 123 5350
imp 5346 5351
all 5352
spec 140 5216 1113
spec 5353 127 5354
spec 5340 5297 5355
mp 5229 5356 1113
= 127 5297
= 142 1
imp 5359 5338
spec 125 127 1113
spec 5360 5297 5361
= 1 5240
spec 3 127 1113
refl 5297
law 5365
subst 5363 5297 127 5364 5366
mp 5358 5362 5367
mp 5330 5357 5368
mp 5274 5326 5369
mp 5244 5270 5370
mp 5236 5237 5371
mp 616 5232 5372
intro 5373
= 2915 142
imp 5375 89
all 5376
imp 5377 89
= 5225 711
imp 5379 89
all 5380
imp 5381 89
= 5286 1704
imp 5383 89
all 5384
imp 5385 89
+ 1704 1
= 5387 5
imp 5388 89
all 5389
imp 5390 89
imp 5391 5290
imp 5386 5392
spec 5353 746 5354
spec 5393 127 5394
= 5216 746
= 5224 1
imp 5397 5290
spec 125 5216 1113
spec 5398 746 5399
= 1 711
refl 746
law 5402
subst 5401 746 5216 1113 5403
mp 5396 5400 5404
mp 5382 5395 5405
= 2693 142
imp 5407 89
all 5408
imp 5409 89
= 2915 1126
imp 5411 89
all 5412
imp 5413 89
* 991 127
= 5387 5415
imp 5416 89
all 5417
imp 5418 89
+ 5415 1
= 5420 5
imp 5421 89
all 5422
imp 5423 89
imp 5424 5391
imp 5419 5425
+ 4321 1
= 5427 17
imp 5428 89
all 5429
imp 5430 89
= 5427 5
imp 5432 89
all 5433
imp 5434 89
imp 123 5435
imp 5431 5436
all 5437
spec 140 746 1113
spec 5438 744 5439
spec 5426 127 5440
= 3165 710
imp 5442 89
all 5443
imp 5444 89
= 3170 991
imp 5446 89
all 5447
imp 5448 89
= 5387 1706
imp 5450 89
all 5451
imp 5452 89
imp 123 5453
imp 5449 5454
= 4957 1537
imp 5456 89
all 5457
imp 5458 89
+ 4495 1
= 5460 2472
imp 5461 89
all 5462
imp 5463 89
imp 123 5464
imp 5459 5465
all 5466
= 5012 127
imp 5468 89
all 5469
imp 5470 89
+ 4668 1
= 5472 163
imp 5473 89
all 5474
imp 5475 89
imp 123 5476
imp 5471 5477
all 5478
all 5479
spec 172 142 1113
spec 5480 142 5481
spec 5467 1 5482
spec 5455 5 5483
spec 107 142 1113
mp 5445 5484 5485
imp 136 89
= 8 127
imp 5488 89
all 5489
imp 5490 89
imp 5487 5491
spec 221 5 1113
spec 5492 1 5493
mp 215 5494 1113
mp 219 5486 5495
mp 5414 5441 5496
= 744 127
= 1126 1
imp 5499 5424
spec 125 744 1113
spec 5500 127 5501
mp 5498 5502 1113
mp 5410 5497 5503
mp 5378 5406 5504
mp 5229 5374 5505
mp 5223 1113 5506
intro 5507
= 2308 142
imp 5509 89
all 5510
imp 5511 89
spec 5510 1 1113
= 2453 5224
+ 1 1706
= 5515 3302
= 1706 142
imp 5516 5517
+ 1 4495
= 5519 13
= 4495 5
imp 5520 5521
all 5522
spec 46 713 1113
spec 5523 127 5524
spec 5518 142 5525
= 3983 1
+ 1126 713
+ 5415 1706
= 5529 1
* 710 25
* 991 150
= 5532 1
= 5532 2308
refl 5531
law 5535
subst 5534 25 5 1113 5536
subst 5533 711 5224 1113 5537
= 1 5532
* 991 128
+ 5415 2308
= 5540 5541
* 1537 8
+ 2472 2351
= 5543 5544
all 5545
spec 74 710 1113
spec 5546 17 5547
spec 5542 1 5548
subst 5539 5531 5528 5549 5536
subst 5530 5531 5224 5538 5550
= 3983 5515
= 1 5415
refl 1126
law 5554
subst 5553 1126 142 1113 5555
refl 2453
law 5557
subst 5552 142 1126 5556 5558
subst 5527 5528 5224 5551 5559
mp 5514 5526 5560
mp 5220 5513 5561
intro 5562
mp 5512 1113 5563
intro 5564
gen 5565
mp 122 1113 5566
intro 5567
dne 5568
mp 5223 1113 5569
intro 5570
mp 215 5508 5571
intro 5572
dne 5573
mp 5223 1113 5574
intro 5575
gen 5576
mp 5219 1113 5577
intro 5578
dne 5579
mp 5188 1113 5580
intro 5581
gen 5582
mp 333 1113 5583
intro 5584
dne 5585
intro 5586
intro 5587
gen 5588
gen 5589
gen 5590
mp 692 5215 5591
intro 5592
mp 667 1113 1113
intro 5594
intro 5595
mp 669 1113 5596
intro 5597
dne 5598
mp 258 1113 1113
intro 5600
intro 5601
mp 666 5599 5602
intro 5603
dne 5604
mp 258 1113 5605
mp 669 1113 4034
intro 5607
dne 5608
mp 510 1113 5609
imp 661 510
imp 784 5611
all 5612
imp 5613 89
imp 1327 5614
imp 5615 89
imp 5616 89
imp 1224 5617
mp 5616 1113 1113
intro 5619
intro 5620
mp 5618 1113 5621
intro 5622
dne 5623
mp 5613 1113 1113
intro 5625
intro 5626
mp 5615 5624 5627
intro 5628
dne 5629
spec 5612 1 5630
mp 661 5631 1113
mp 510 5632 1113
intro 5633
intro 5634
gen 5635
mp 673 5610 5636
intro 5637
mp 676 5606 5638
intro 5639
intro 5640
gen 5641
gen 5642
gen 5643
mp 683 5593 5644
intro 5645
imp 634 89
all 5647
imp 5648 89
imp 2685 89
all 5650
imp 5651 89
spec 5650 1 1113
imp 818 2685
imp 879 2717
all 5655
imp 2813 2744
all 5657
all 5658
spec 638 127 1113
spec 5659 17 5660
spec 5656 5 5661
spec 5654 1 5662
mp 606 5663 1113
mp 634 5653 5664
intro 5665
mp 5652 1113 5666
intro 5667
gen 5668
mp 608 1113 5669
intro 5670
dne 5671
mp 5649 1113 5672
intro 5673
gen 5674
mp 611 3765 5675
intro 5676
dne 5677
mp 655 1113 5678
intro 5679
= 5 5
imp 206 5681
+ 59 17
= 5683 17
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 201 5688
imp 5689 89
imp 302 5690
imp 5691 89
imp 5682 5692
imp 5693 89
spec 653 5 1113
intro 1819
mp 5682 1113 5696
mp 5691 5697 3832
intro 5698
mp 5694 5695 5699
intro 5700
mp 655 1113 5701
intro 5702
mp 207 5680 5703
intro 5704
dne 5705
gen 5706
gen 5707
mp 657 5646 5708
intro 5709
mp 618 1113 3869
mp 601 1113 3860
spec 625 5 1113
mp 605 1113 2828
intro 5714
dne 5715
mp 603 5713 5716
intro 5717
mp 627 5712 5718
intro 5719
intro 5720
mp 631 5711 5721
intro 5722
intro 5723
gen 5724
gen 5725
gen 5726
gen 5727
mp 639 5710 5728
intro 5729
spec 573 1 1113
mp 302 5731 1113
imp 2588 89
all 5733
imp 5734 89
imp 2601 89
all 5736
imp 5737 89
subst 515 5 208 1113 1819
= 7 183
imp 5740 89
all 5741
imp 5742 89
+ 3203 5
= 5744 142
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 89
all 5752
spec 596 1 1113
spec 595 17 5754
+ 3215 1
= 5756 710
imp 5757 89
imp 2193 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
= 7 841
imp 5767 89
all 5768
imp 5769 89
+ 846 1
= 5771 991
imp 5772 89
imp 5770 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
spec 5779 1 1113
= 184 394
imp 5783 89
all 5784
imp 5785 89
imp 5786 5746
imp 5787 89
spec 5761 5 1113
mp 5786 1113 1113
mp 5745 5790 1113
intro 5791
mp 5788 5789 5792
intro 5793
mp 5763 5782 5794
intro 5795
mp 5781 1113 5796
intro 5797
gen 5798
mp 5747 1113 5799
intro 5800
dne 5801
intro 5802
mp 5748 1113 1113
intro 5804
intro 5805
mp 5750 1113 5806
intro 5807
dne 5808
mp 5748 5803 5809
intro 5810
mp 5743 1113 1113
intro 5812
intro 5813
mp 5750 1113 5814
intro 5815
dne 5816
mp 5743 5811 5817
intro 5818
mp 5751 5819 1113
mp 5766 1113 5820
intro 5821
gen 5822
mp 5753 5755 5823
intro 5824
dne 5825
subst 5738 208 5 5739 5826
mp 5735 1113 5827
intro 5828
gen 5829
mp 211 5732 5830
intro 5831
dne 5832
intro 5833
gen 5834
gen 5835
mp 615 5730 5836
intro 5837
= 585 183
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 583 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 595 5848
all 5849
= 5744 0
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5743 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
ind 595
+ 58 0
= 5862 0
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 578 5867
imp 5868 89
spec 5858 0 1113
spec 578 1 1113
mp 578 1113 5871
* 208 0
+ 5873 0
= 5874 0
spec 5864 0 1113
* 6 0
+ 5877 0
= 5878 1
mul0 208
law 5880
add0 5873
law 5882
subst 5879 5873 0 5881 5883
mp 5875 5876 5884
intro 5885
mp 5866 5872 5886
intro 5887
mp 5869 5870 5888
intro 5889
mp 5860 5861 5890
+ 849 5
= 5892 394
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 2193 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
mp 589 1113 1113
intro 5903
intro 5904
mp 591 1113 5905
intro 5906
dne 5907
* 841 1
+ 5909 5
= 5910 434
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5770 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
= 6 394
imp 5921 89
s 183
+ 5923 1
= 5924 434
imp 5925 89
all 5926
imp 5927 89
+ 849 183
= 5929 394
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5928 5934
imp 5935 89
spec 5918 6 1113
= 184 434
imp 5938 89
all 5939
imp 5940 89
= 183 1
imp 5942 89
= 400 5
imp 5944 89
all 5945
imp 5946 89
imp 5943 5947
imp 2213 5948
spec 225 6 1113
spec 5949 394 5950
mp 5941 5951 1113
mp 5922 5952 1113
mp 5928 1113 5953
+ 584 6
= 5955 183
spec 5931 1 1113
+ 846 183
= 5958 1
s 585
+ 846 17
s 5961
= 5962 208
refl 5960
law 5964
subst 5963 585 17 1113 5965
addS 584 5
law 5967
subst 5959 5960 183 5966 5968
mp 5956 5957 5969
intro 5970
mp 5933 5954 5971
intro 5972
mp 5936 5937 5973
intro 5974
mp 5920 1113 5975
intro 5976
+ 849 0
= 5978 394
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 3116 5983
imp 5984 89
spec 5918 0 1113
spec 578 127 1113
mp 3116 1113 5987
* 394 208
+ 5989 0
= 5990 183
spec 5980 208 1113
+ 3635 0
= 5993 1
+ 584 394
= 3478 1
+ 64 1
+ 64 183
= 5997 5998
= 1 434
= 1 183
refl 6
law 6002
subst 6001 6 394 1113 6003
refl 394
law 6005
subst 6000 394 6 6004 6006
+ 58 6
refl 6008
law 6009
subst 5999 6 394 6007 6010
subst 5996 5955 183 5969 6011
mulS 394 1
law 6013
add0 5989
law 6015
subst 5994 5989 5995 6014 6016
subst 5994 5995 183 6012 6017
mp 5991 5992 6018
intro 6019
mp 5982 5988 6020
intro 6021
mp 5985 5986 6022
intro 6023
mp 5920 1113 6024
intro 6025
mp 5922 5977 6026
intro 6027
dne 6028
mp 5920 1113 6029
intro 6030
gen 6031
mp 588 5908 6032
intro 6033
dne 6034
intro 6035
mp 583 1113 1113
intro 6037
intro 6038
mp 591 1113 6039
intro 6040
dne 6041
mp 583 6036 6042
mp 5902 1113 6043
intro 6044
gen 6045
mp 594 1113 6046
intro 6047
dne 6048
intro 6049
gen 6050
mp 5850 5891 6051
gen 6052
mp 597 5838 6053
intro 6054
gen 3856
mp 579 6055 6056
intro 6057
spec 213 1 1113
mp 207 6059 3830
intro 6060
gen 6061
mp 574 6058 6062
intro 6063
mp 102 1113 1826
spec 92 1 1113
mp 92 1113 6066
intro 1113
intro 6068
gen 6069
mp 565 6067 6070
intro 6071
mp 568 6065 6072
intro 6073
gen 6074
mp 572 6064 6075
intro 6076
spec 229 1 1113
spec 228 0 6078
mp 560 6079 1113
mp 112 6080 3759
intro 6081
gen 6082
mp 562 6077 6083
intro 6084
spec 547 1 1113
mp 260 6086 1113
imp 661 89
imp 784 6088
imp 267 6089
spec 6090 1 1113
mp 267 6091 1113
imp 338 291
imp 1327 6093
spec 342 1 1113
spec 341 5 6095
spec 6094 127 6096
mp 258 6097 1113
mp 1224 6098 1113
mp 661 6092 6099
spec 6094 17 6096
mp 258 6101 1113
mp 1327 6102 1113
mp 510 6100 6103
intro 6104
mp 542 1113 5602
intro 6106
dne 6107
mp 258 6105 6108
intro 6109
mp 267 1113 1113
intro 6111
intro 6112
mp 542 1113 6113
intro 6114
dne 6115
mp 267 6110 6116
intro 6117
mp 543 6118 1113
mp 89 1113 6119
intro 6120
gen 6121
mp 545 6087 6122
intro 6123
dne 6124
intro 6125
dne 6126
intro 6127
intro 6128
gen 6129
intro 6130
gen 6131
gen 6132
mp 557 6085 6133
intro 6134
imp 317 547
all 6136
all 6137
= 7 6
imp 6139 89
all 6140
imp 6141 89
imp 5743 547
spec 6137 208 1113
spec 6143 1 6144
spec 107 208 1113
mp 6142 6145 6146
gen 6147
intro 6148
all 6143
imp 6137 6150
all 6151
= 7 0
imp 6153 89
all 6154
imp 6155 89
imp 6156 547
all 6157
ind 6137
spec 196 1 1113
= 184 0
imp 6161 89
all 6162
imp 6163 89
imp 112 201
imp 6164 6165
spec 2216 0 2217
spec 6166 1 6167
mp 6156 6168 1113
mp 112 6169 3759
mp 195 6160 6170
intro 6171
dne 6172
intro 6173
gen 6174
mp 6158 6159 6175
spec 328 1 1113
imp 1183 254
imp 302 6178
spec 225 51 1113
spec 6179 1 6180
mp 302 6181 3764
refl 51
law 6183
subst 259 51 1 1113 6184
mp 259 1113 6185
intro 6186
mp 1183 6182 6187
mp 254 6177 6188
mp 268 6189 1113
imp 267 511
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 601 547
spec 6196 1 1113
mp 317 6197 1113
mp 254 1186 1113
mp 1182 6199 1196
intro 6200
mp 260 6198 6201
imp 267 6088
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
spec 6205 1 1113
mp 510 6111 6103
intro 6209
mp 6192 6208 6210
intro 6211
intro 6212
mp 258 6213 6108
intro 6214
mp 267 6215 6116
intro 6216
mp 543 6217 1113
mp 6207 1113 6218
intro 6219
gen 6220
mp 545 6202 6221
intro 6222
dne 6223
intro 6224
mp 317 1113 1113
intro 6226
intro 6227
mp 319 1113 6228
intro 6229
dne 6230
mp 317 6225 6231
intro 6232
mp 319 1113 1189
intro 6234
dne 6235
mp 254 6233 6236
intro 6237
mp 320 1113 1113
intro 6239
intro 6240
mp 322 1113 6241
intro 6242
dne 6243
mp 320 6238 6244
intro 6245
mp 322 1113 5602
intro 6247
dne 6248
mp 258 6246 6249
intro 6250
mp 323 6251 1113
mp 6195 1113 6252
intro 6253
gen 6254
mp 325 6190 6255
intro 6256
dne 6257
mp 546 1113 6258
intro 6259
imp 92 89
imp 267 6261
imp 6262 89
spec 544 1 1113
mp 92 6111 6066
intro 6265
mp 6263 6264 6266
intro 6267
mp 546 1113 6268
intro 6269
mp 268 6260 6270
intro 6271
dne 6272
mp 546 1113 6273
intro 6274
* 249 1
= 6276 5
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 541 6281
imp 6282 89
spec 544 249 1113
mp 541 1113 1113
spec 102 249 1113
subst 6280 0 1 3828 6286
mp 6280 6285 6287
intro 6288
mp 6283 6284 6289
intro 6290
mp 546 1113 6291
intro 6292
mp 207 6275 6293
intro 6294
dne 6295
intro 6296
intro 6297
imp 812 547
spec 6299 1 1113
imp 136 201
imp 2648 6301
spec 2216 5 2217
spec 6302 17 6303
mp 317 6304 1113
= 480 6
imp 6306 89
all 6307
imp 6308 89
imp 6309 136
spec 247 5 1113
spec 6310 17 6311
mp 5786 6312 1113
mp 958 6305 6313
mp 601 6300 6314
intro 6315
gen 6316
mp 6137 6298 6317
intro 6318
gen 6319
intro 6320
gen 6321
mp 6152 6176 6322
mp 6138 6149 6323
mp 548 6135 6324
intro 6325
= 8 51
imp 6327 89
all 6328
imp 6329 89
imp 534 89
imp 6330 6331
imp 254 6332
all 6333
s 249
+ 6335 1
* 249 249
= 6336 6337
imp 6338 89
all 6339
imp 6340 89
= 6336 368
imp 6342 89
all 6343
imp 6344 89
imp 219 6331
imp 254 6346
all 6347
imp 6348 541
imp 6345 6349
imp 530 6350
spec 525 249 1113
spec 6351 51 6352
+ 249 0
= 6354 249
spec 528 0 1113
= 6354 1
+ 51 51
= 1 6358
= 6358 1
+ 51 0
s 6361
= 6362 208
add0 51
law 6364
refl 6362
law 6366
subst 6363 6361 51 6365 6367
addS 51 0
law 6369
subst 6360 6362 249 6368 6370
refl 6358
law 6372
subst 6359 6358 249 6371 6373
refl 249
law 6375
subst 535 249 6358 6374 6376
+ 6358 0
add0 6358
law 6379
+ 1 0
= 6354 6381
refl 6354
law 6383
subst 6382 249 6358 6374 6384
subst 6357 6378 6358 6380 6385
subst 6357 6358 249 6377 6386
mp 6355 6356 6387
intro 6388
mp 530 6353 6389
+ 6335 51
= 6391 6337
spec 6339 51 1113
= 6391 1
+ 51 6358
+ 51 6395
= 1 6337
= 6337 1
* 6358 6358
= 6399 1
+ 6358 6358
+ 6358 1
+ 51 298
= 6402 6403
+ 51 5
+ 6405 1
+ 51 8
= 6406 6407
all 6408
spec 23 51 1113
spec 6409 51 6410
spec 6404 6358 6411
* 51 6358
+ 6413 6413
= 6414 1
+ 6358 6413
= 6416 6402
= 6413 1
+ 350 350
= 6419 1
+ 51 350
= 6421 298
spec 56 51 1113
refl 6421
law 6424
subst 6422 350 51 6423 6425
+ 1 350
= 6419 6427
refl 6419
law 6429
subst 6428 350 51 6423 6430
subst 6420 6421 6358 6426 6431
* 51 298
+ 350 55
= 6433 6434
* 51 8
* 51 5
+ 6437 55
= 6436 6438
all 6439
spec 74 51 1113
spec 6440 51 6441
spec 6435 51 6442
subst 6418 6419 6358 6432 6443
refl 6416
law 6445
subst 6417 6413 6358 6444 6446
+ 1 6413
= 6414 6448
refl 6414
law 6450
subst 6449 6413 6358 6444 6451
subst 6415 6416 6401 6447 6452
* 6358 1
+ 55 55
= 6454 6455
* 6405 1
+ 55 59
= 6457 6458
all 6459
spec 80 51 1113
spec 6460 51 6461
spec 6456 6358 6462
subst 6400 6414 6401 6453 6463
subst 6400 6401 6396 6412 6464
* 6358 249
= 6466 6454
refl 6466
law 6468
subst 6467 249 6358 6374 6469
* 1 249
= 6337 6471
refl 6337
law 6473
subst 6472 249 6358 6374 6474
subst 6398 6466 6399 6470 6475
subst 6398 6399 6396 6465 6476
subst 6397 6337 6396 6477 6474
+ 6395 51
= 6479 1
+ 6358 51
+ 51 6481
= 6482 298
spec 6404 51 6411
refl 6482
law 6485
subst 6483 6481 6395 6484 6486
+ 6395 1
+ 51 6402
= 6488 6489
spec 6409 6358 6410
spec 6490 51 6491
subst 6480 6482 6396 6487 6492
+ 1 51
= 6391 6494
= 6335 1
s 6358
= 1 6481
= 6481 1
s 6378
= 6500 208
refl 6500
law 6502
subst 6501 6378 6358 6380 6503
addS 6358 0
law 6505
subst 6499 6500 6497 6504 6506
refl 6481
law 6508
subst 6498 6481 6497 6507 6509
= 6335 208
refl 6335
law 6512
subst 6511 249 6358 6374 6513
subst 6496 6497 6481 6510 6514
subst 6496 6481 6395 6484 6515
refl 6391
law 6517
subst 6495 6335 6395 6516 6518
subst 6394 6479 6396 6493 6519
subst 6394 6396 6337 6478 6520
mp 6392 6393 6521
intro 6522
mp 6341 6390 6523
= 250 51
imp 6525 89
all 6526
imp 6527 89
spec 196 51 1113
imp 123 254
imp 428 6530
all 6531
spec 140 249 1113
spec 6532 1 6533
spec 6531 51 6534
mp 254 6535 1113
mp 6330 6536 1113
mp 6528 6529 6537
intro 6538
intro 6539
intro 6540
gen 6541
mp 6334 6524 6542
mp 541 6326 6543
intro 6544
= 374 142
imp 6546 89
all 6547
imp 6548 89
= 435 368
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6549 6554
imp 6555 89
imp 6556 123
all 6557
imp 6558 511
imp 254 6559
all 6560
imp 6561 89
imp 428 6562
imp 6563 89
imp 521 6564
imp 6564 521
imp 6566 89
imp 6565 6567
spec 505 5 1113
mp 6566 1113 1113
intro 6570
intro 6571
mp 6568 6569 6572
intro 6573
dne 6574
mp 428 1113 1113
imp 5491 6088
imp 254 6577
spec 6578 1 1113
mp 254 6579 1113
imp 2213 89
imp 6581 5491
spec 363 5 1113
spec 6582 1 6583
imp 6556 89
all 6585
spec 416 17 1113
= 435 142
imp 6588 89
all 6589
imp 6590 89
spec 196 127 1113
* 394 394
+ 6593 1
= 6594 142
imp 6595 89
all 6596
imp 6597 89
= 435 6593
imp 6599 89
all 6600
imp 6601 89
* 434 434
= 3210 6603
imp 6604 89
all 6605
imp 6606 89
+ 6603 1
= 6608 5
imp 6609 89
all 6610
imp 6611 89
imp 6612 3372
imp 6607 6613
= 3266 17
imp 6615 89
all 6616
imp 6617 89
= 3266 5
imp 6619 89
all 6620
imp 6621 89
imp 123 6622
imp 6618 6623
all 6624
* 183 183
spec 140 394 1113
spec 6625 6626 6627
spec 6614 127 6628
mp 6602 6629 1113
= 6594 365
imp 6631 89
all 6632
imp 6633 89
= 6608 470
imp 6635 89
all 6636
imp 6637 89
= 471 5
imp 6639 89
all 6640
imp 6641 89
imp 6642 6612
imp 6638 6643
* 841 841
+ 6645 1
= 6646 17
imp 6647 89
all 6648
imp 6649 89
= 6646 5
imp 6651 89
all 6652
imp 6653 89
imp 123 6654
imp 6650 6655
all 6656
* 1 1
spec 140 6626 1113
spec 6657 6658 6659
spec 6644 127 6660
= 435 17
imp 6662 89
all 6663
imp 6664 89
= 6608 69
imp 6666 89
all 6667
imp 6668 89
imp 3120 6669
imp 6665 6670
= 3210 127
imp 6672 89
all 6673
imp 6674 89
= 3519 163
imp 6676 89
all 6677
imp 6678 89
imp 123 6679
imp 6675 6680
all 6681
= 3266 127
imp 6683 89
all 6684
imp 6685 89
= 3590 163
imp 6687 89
all 6688
imp 6689 89
imp 123 6690
imp 6686 6691
all 6692
all 6693
spec 172 183 1113
spec 6694 1 6695
spec 6682 183 6696
spec 6671 1 6697
imp 136 3120
imp 439 6699
= 3210 17
imp 6701 89
all 6702
imp 6703 89
imp 123 3372
imp 6704 6705
all 6706
spec 140 183 1113
spec 6707 5 6708
spec 6700 1 6709
mp 2209 6710 1113
= 374 710
imp 6712 89
all 6713
imp 6714 89
= 3210 368
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6715 6720
imp 6721 89
imp 6722 136
spec 6723 1 1113
mp 6556 6724 1113
mp 123 6711 6725
mp 2213 6698 6726
mp 2213 6727 6726
mp 6634 6661 6728
mp 6549 1113 1113
intro 6730
intro 6731
mp 6555 1113 6732
intro 6733
dne 6734
mp 6549 6729 6735
mp 6598 6630 6736
mp 6591 6592 6737
mp 89 1113 6738
intro 6739
gen 6740
mp 6586 6587 6741
intro 6742
dne 6743
intro 6744
mp 361 6584 6745
mp 219 6580 6746
mp 510 6747 1113
intro 6748
intro 6749
intro 6750
gen 6751
mp 6561 6576 6752
intro 6753
mp 6564 6575 6754
intro 6755
intro 6756
intro 6757
gen 6758
gen 6759
mp 526 6545 6760
intro 6761
mp 254 1113 1192
imp 487 89
all 6764
spec 416 5 1113
= 250 127
imp 6767 89
all 6768
imp 6769 89
imp 260 617
imp 661 6771
all 6772
imp 6773 89
imp 6770 6774
imp 6775 89
imp 2213 268
imp 6770 6777
imp 338 6778
spec 432 5 1113
spec 6779 17 6780
mp 1327 6781 1113
mp 428 6782 1113
imp 201 2213
imp 3187 6784
imp 123 3120
imp 6665 6786
all 6787
spec 140 6 1113
spec 6788 208 6789
spec 6785 17 6790
imp 136 6309
spec 190 5 1113
spec 6792 1 6793
imp 6556 136
spec 6795 1 1113
mp 487 6796 1113
mp 123 6794 6797
mp 188 6791 6798
imp 6556 812
spec 468 17 1113
mp 6770 1113 1113
intro 6802
intro 6803
mp 6775 1113 6804
intro 6805
dne 6806
mp 6770 6801 6807
spec 6800 1 6808
mp 487 6809 1113
mp 601 6799 6810
mp 2648 6783 6811
mp 6776 6812 1113
mp 89 1113 6813
intro 6814
gen 6815
mp 6765 6766 6816
intro 6817
dne 6818
intro 6819
intro 6820
intro 6821
gen 6822
mp 497 6763 6823
intro 6824
intro 6825
mp 501 1113 6826
mp 254 6177 1113
mp 268 6828 1113
imp 6722 123
all 6830
imp 6831 6088
imp 254 6832
spec 6833 1 1113
spec 296 1 1113
spec 295 17 6835
= 64 17
spec 508 5 1113
= 1311 1
= 1 69
= 70 1427
spec 66 5 1113
spec 6841 1 6842
refl 59
law 6844
subst 6840 59 64 6843 6845
subst 6839 59 17 1113 6846
mp 6837 6838 6847
intro 6848
mp 510 6836 6849
= 298 249
imp 6851 89
all 6852
imp 6853 89
imp 254 302
imp 6854 6855
spec 3125 249 3126
spec 6856 17 6857
spec 117 51 1113
mp 6854 6858 6859
mp 6770 6860 1113
mp 622 3846 6861
mp 2226 6862 3865
intro 6863
mp 977 6850 6864
mp 206 6865 3761
intro 6866
mp 2233 3760 6867
mp 302 6181 6868
imp 2213 882
spec 204 5 1113
spec 6870 17 6871
mp 2648 6872 1113
spec 53 5 1113
subst 2128 51 1 1196 6874
subst 6840 59 5 6875 6845
subst 881 59 17 1113 6876
mp 919 6873 6877
intro 6878
mp 259 6879 6185
intro 6880
mp 1183 6869 6881
mp 254 6834 6882
= 471 142
imp 6884 89
all 6885
imp 6886 89
* 127 127
+ 6888 1
= 6889 710
imp 6890 89
all 6891
imp 6892 89
imp 6893 6723
= 471 991
imp 6895 89
all 6896
imp 6897 89
= 374 991
imp 6899 89
all 6900
imp 6901 89
= 3266 368
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6902 6907
imp 6908 89
imp 6909 123
imp 6898 6910
all 6911
spec 491 127 1113
spec 6912 5 6913
spec 6894 1 6914
all 816
imp 6916 89
= 471 813
imp 6918 89
all 6919
imp 6920 89
= 6889 865
imp 6922 89
all 6923
imp 6924 89
= 2792 5
imp 6926 89
all 6927
imp 6928 89
= 6889 5
imp 6930 89
all 6931
imp 6932 89
imp 6929 6933
imp 6925 6934
* 142 142
+ 6936 1
= 6937 17
imp 6938 89
all 6939
imp 6940 89
= 6937 5
imp 6942 89
all 6943
imp 6944 89
imp 123 6945
imp 6941 6946
all 6947
spec 140 365 1113
spec 6948 69 6949
spec 6935 127 6950
= 128 142
imp 6952 89
all 6953
imp 6954 89
= 6889 744
imp 6956 89
all 6957
imp 6958 89
imp 136 6959
imp 6955 6960
= 143 710
imp 6962 89
all 6963
imp 6964 89
= 162 711
imp 6966 89
all 6967
imp 6968 89
imp 123 6969
imp 6965 6970
all 6971
= 2693 163
imp 6973 89
all 6974
imp 6975 89
imp 123 6976
imp 3169 6977
all 6978
all 6979
spec 172 5 1113
spec 6980 17 6981
spec 6972 5 6982
spec 6961 5 6983
imp 132 89
imp 2203 89
imp 6986 2176
spec 221 17 1113
spec 6987 5 6988
mp 6985 6989 1113
mp 958 6984 6990
mp 2070 6991 2096
mp 6921 6951 6992
= 69 127
imp 2845 6929
spec 125 69 1113
spec 6995 127 6996
mp 6994 6997 1113
mp 6917 6993 6998
mp 6887 6915 6999
mp 6556 7000 1113
intro 7001
gen 7002
mp 6558 6883 7003
mp 510 7004 6849
mp 89 1113 7005
intro 7006
all 6795
spec 6833 5 1113
mp 428 7009 1113
= 6889 142
imp 7011 89
all 7012
imp 7013 89
= 6937 710
imp 7015 89
all 7016
imp 7017 89
imp 6722 2203
imp 7018 7019
spec 6912 17 6913
spec 7020 1 7021
= 6889 813
imp 7023 89
all 7024
imp 7025 89
= 6937 865
imp 7027 89
all 7028
imp 7029 89
imp 6929 6945
imp 7030 7031
* 710 710
+ 7033 1
= 7034 17
imp 7035 89
all 7036
imp 7037 89
= 7034 5
imp 7039 89
all 7040
imp 7041 89
imp 123 7042
imp 7038 7043
all 7044
spec 140 470 1113
spec 7045 69 7046
spec 7032 127 7047
= 143 142
imp 7049 89
all 7050
imp 7051 89
= 6937 744
imp 7053 89
all 7054
imp 7055 89
imp 2203 7056
imp 7052 7057
= 2693 711
imp 7059 89
all 7060
imp 7061 89
imp 123 7062
imp 5445 7063
all 7064
= 3170 127
imp 7066 89
all 7067
imp 7068 89
= 5387 163
imp 7070 89
all 7071
imp 7072 89
imp 123 7073
imp 7069 7074
all 7075
all 7076
spec 172 17 1113
spec 7077 17 7078
spec 7065 17 7079
spec 7058 5 7080
spec 107 17 1113
mp 2074 7081 7082
mp 132 7083 1113
mp 7026 7048 7084
mp 6917 7085 6998
mp 7014 7022 7086
mp 6556 7087 1113
intro 7088
gen 7089
mp 7008 7010 7090
mp 1327 7091 1113
mp 89 1113 7092
intro 7093
mp 215 7007 7094
intro 7095
dne 7096
mp 89 1113 7097
intro 7098
gen 7099
mp 257 1113 7100
intro 7101
dne 7102
intro 7103
mp 317 7104 6231
intro 7105
mp 254 7106 6236
intro 7107
mp 320 7108 6244
intro 7109
mp 258 7110 6249
intro 7111
mp 323 7112 1113
mp 89 1113 7113
intro 7114
gen 7115
mp 325 6829 7116
intro 7117
dne 7118
intro 7119
dne 7120
intro 7121
mp 497 1113 1113
intro 7123
intro 7124
mp 499 1113 7125
intro 7126
dne 7127
mp 497 7122 7128
intro 7129
mp 499 1113 1189
intro 7131
dne 7132
mp 254 7130 7133
intro 7134
mp 500 7135 1113
intro 7136
mp 502 6827 7137
intro 7138
gen 7139
mp 506 6762 7140
intro 7141
spec 363 1 1113
spec 362 5 7143
= 480 127
imp 7145 89
all 7146
imp 7147 89
spec 196 17 1113
+ 368 1
= 7150 127
imp 7151 89
all 7152
imp 7153 89
= 435 6626
imp 7155 89
all 7156
imp 7157 89
+ 6626 1
= 7159 5
imp 7160 89
all 7161
imp 7162 89
imp 7163 3120
imp 7158 7164
* 208 208
spec 6707 7166 6708
spec 7165 17 7167
mp 484 1113 1113
intro 7169
intro 7170
mp 486 1113 7171
intro 7172
dne 7173
mp 484 7168 7174
= 7150 470
imp 7176 89
all 7177
imp 7178 89
= 7159 6888
imp 7180 89
all 7181
imp 7182 89
imp 6933 7163
imp 7183 7184
= 6594 17
imp 7186 89
all 7187
imp 7188 89
= 6594 5
imp 7190 89
all 7191
imp 7192 89
imp 123 7193
imp 7189 7194
all 7195
spec 140 7166 1113
spec 7196 365 7197
spec 7185 17 7198
= 7159 163
imp 7200 89
all 7201
imp 7202 89
imp 201 7203
imp 2648 7204
= 480 142
imp 7206 89
all 7207
imp 7208 89
* 394 17
+ 7210 1
= 7211 744
imp 7212 89
all 7213
imp 7214 89
imp 123 7215
imp 7209 7216
all 7217
* 434 17
+ 7219 1
= 7220 163
imp 7221 89
all 7222
imp 7223 89
imp 123 7224
imp 439 7225
all 7226
all 7227
spec 172 208 1113
spec 7228 5 7229
spec 7218 208 7230
spec 7205 5 7231
mp 317 7232 1113
mp 317 7233 1113
mp 7179 7199 7234
mp 475 7235 1113
mp 7154 7175 7236
mp 7148 7149 7237
intro 7238
mp 318 7144 7239
intro 7240
intro 7241
gen 7242
gen 7243
gen 7244
mp 492 7142 7245
intro 7246
imp 487 601
imp 6770 7248
spec 465 5 1113
spec 7249 1 7250
mp 428 7251 1113
mp 393 7252 1113
intro 7253
gen 7254
intro 7255
gen 7256
mp 469 7247 7257
intro 7258
imp 5487 601
spec 359 5 1113
spec 7260 1 7261
= 184 17
imp 7263 89
all 7264
imp 7265 89
spec 196 5 1113
= 471 17
imp 7268 89
all 7269
imp 7270 89
= 184 470
imp 7272 89
all 7273
imp 7274 89
= 480 6888
imp 7276 89
all 7277
imp 7278 89
imp 6933 2213
imp 7279 7280
spec 6788 365 6789
spec 7281 5 7282
spec 461 5 1113
mp 428 7284 1113
mp 7275 7283 7285
= 471 365
imp 7287 89
all 7288
imp 7289 89
= 6889 470
imp 7291 89
all 7292
imp 7293 89
imp 6642 6933
imp 7294 7295
spec 6948 6658 6949
spec 7296 5 7297
= 6889 69
imp 7299 89
all 7300
imp 7301 89
imp 136 7302
imp 132 7303
spec 6980 1 6981
spec 170 5 7305
spec 7304 1 7306
mp 123 7307 1113
mp 123 7308 1113
mp 7290 7298 7309
mp 386 1113 1113
intro 7311
intro 7312
mp 392 1113 7313
intro 7314
dne 7315
mp 386 7310 7316
mp 7271 7286 7317
mp 7266 7267 7318
intro 7319
mp 215 7262 7320
intro 7321
intro 7322
gen 7323
gen 7324
mp 466 7259 7325
intro 7326
s 6437
+ 7328 1
= 7329 365
imp 7330 89
all 7331
imp 7332 89
= 7 7328
imp 7334 89
all 7335
imp 7336 89
* 51 17
s 7338
= 184 7339
imp 7340 89
all 7341
imp 7342 89
+ 7339 1
= 7344 5
imp 7345 89
all 7346
imp 7347 89
imp 7348 201
imp 7343 7349
s 55
spec 2216 7351 2217
spec 7350 6658 7352
= 208 7351
= 6 1
imp 7355 201
spec 125 208 1113
spec 7356 7351 7357
= 1 7328
= 7328 1
spec 15 1 1113
spec 14 51 7361
+ 5 51
= 1 7363
= 7363 1
s 6381
s 4256
= 7367 208
add0 1
law 7369
refl 7366
law 7371
subst 7368 6381 1 7370 7372
addS 1 0
law 7374
subst 7365 7366 208 7373 7375
refl 6494
law 7377
subst 7364 6494 208 7376 7378
= 7328 208
spec 56 1 1113
refl 7351
law 7382
subst 7380 55 1 7381 7383
subst 7360 208 6494 7379 7384
subst 7360 6494 298 7362 7385
subst 7359 7351 298 7386 7383
subst 7355 6494 298 7362 7379
subst 7355 298 7351 7387 7388
mp 7354 7358 7389
mp 7337 7353 7390
= 7344 470
imp 7392 89
all 7393
imp 7394 89
imp 6642 7348
imp 7395 7396
* 51 127
s 7398
+ 7399 1
= 7400 17
imp 7401 89
all 7402
imp 7403 89
= 7400 5
imp 7405 89
all 7406
imp 7407 89
imp 123 7408
imp 7404 7409
all 7410
spec 140 7351 1113
spec 7411 6658 7412
spec 7397 6658 7413
= 7344 69
imp 7415 89
all 7416
imp 7417 89
imp 123 7418
imp 443 7419
imp 428 7420
= 7344 163
imp 7422 89
all 7423
imp 7424 89
imp 123 7425
imp 443 7426
imp 6770 7427
all 7428
all 7429
spec 455 51 1113
spec 7430 1 7431
spec 7429 1 7432
spec 7421 1 7433
mp 254 7434 1113
spec 6856 1 6857
mp 6854 7436 6859
mp 254 7437 1113
mp 302 7435 7438
spec 107 1 1113
mp 107 7439 7440
mp 7333 7414 7441
= 6658 6658
= 365 1
imp 7444 6642
spec 125 6658 1113
spec 7445 6658 7446
refl 6658
law 7448
mp 7443 7447 7449
mp 378 7442 7450
mp 7333 7391 7451
intro 7452
gen 7453
mp 462 7327 7454
intro 7455
= 445 7219
imp 7457 89
all 7458
imp 7459 89
s 1857
+ 7461 1
* 841 127
= 7462 7463
imp 7464 89
all 7465
imp 7466 89
+ 7463 1
= 7468 5
imp 7469 89
all 7470
imp 7471 89
= 7462 5
imp 7473 89
all 7474
imp 7475 89
imp 7472 7476
imp 7467 7477
* 991 142
s 7479
+ 7480 1
= 7481 17
imp 7482 89
all 7483
imp 7484 89
= 7481 5
imp 7486 89
all 7487
imp 7488 89
imp 123 7489
imp 7485 7490
all 7491
s 163
spec 140 7493 1113
spec 7492 3215 7494
spec 7478 70 7495
+ 161 51
+ 7497 1
= 7498 7219
imp 7499 89
all 7500
imp 7501 89
= 445 7497
imp 7503 89
all 7504
imp 7505 89
+ 1857 51
= 7462 7507
imp 7508 89
all 7509
imp 7510 89
+ 7507 1
= 7512 5
imp 7513 89
all 7514
imp 7515 89
imp 7516 7476
imp 7511 7517
+ 163 51
spec 7492 7519 7494
spec 7518 3215 7520
= 7493 7519
= 444 1
imp 7523 7476
spec 125 7493 1113
spec 7524 7519 7525
+ 51 1576
= 1 7497
= 7497 1
+ 1576 51
+ 1010 1
+ 1 1010
= 7531 7532
spec 15 1576 1113
spec 7533 51 7534
= 7497 6494
refl 7519
law 7537
subst 7536 163 1576 1903 7538
subst 7529 7530 7527 7535 7539
subst 7528 7519 7527 7540 7538
s 1576
+ 1010 51
= 1 7543
= 7543 1
+ 1576 0
s 7546
+ 1010 0
s 7548
= 7549 208
add0 1576
law 7551
refl 7547
law 7553
subst 7550 7546 1576 7552 7554
addS 1576 0
law 7556
subst 7545 7547 7542 7555 7557
refl 7530
law 7559
subst 7544 7530 7542 7558 7560
= 444 208
refl 7493
law 7563
subst 7562 163 1576 1903 7564
subst 7523 7542 7530 7561 7565
subst 7523 7530 7527 7535 7566
subst 7523 7527 7519 7541 7567
mp 7522 7526 7568
mp 7506 7521 7569
+ 161 17
+ 7571 1
= 7572 7219
imp 7573 89
all 7574
imp 7575 89
= 7498 7571
imp 7577 89
all 7578
imp 7579 89
+ 1857 127
= 7512 7581
imp 7582 89
all 7583
imp 7584 89
+ 7581 1
= 7586 5
imp 7587 89
all 7588
imp 7589 89
imp 7590 7516
imp 7585 7591
+ 7479 51
+ 7593 1
= 7594 17
imp 7595 89
all 7596
imp 7597 89
= 7594 5
imp 7599 89
all 7600
imp 7601 89
imp 123 7602
imp 7598 7603
all 7604
+ 163 5
spec 140 7519 1113
spec 7605 7606 7607
spec 7592 3215 7608
= 162 161
imp 7610 89
all 7611
imp 7612 89
+ 1857 1
= 7614 1857
imp 7615 89
all 7616
imp 7617 89
+ 1857 5
= 7512 7619
imp 7620 89
all 7621
imp 7622 89
imp 302 7623
imp 7618 7624
+ 7479 1
= 7626 7479
imp 7627 89
all 7628
imp 7629 89
+ 7479 17
+ 7631 1
+ 7479 5
= 7632 7633
imp 7634 89
all 7635
imp 7636 89
imp 123 7637
imp 7630 7638
all 7639
* 1537 710
+ 7641 1
= 7642 127
imp 7643 89
all 7644
imp 7645 89
+ 7641 17
+ 7647 1
= 7648 150
imp 7649 89
all 7650
imp 7651 89
imp 123 7652
imp 7646 7653
all 7654
all 7655
spec 159 163 1113
spec 7656 163 7657
spec 7640 51 7658
spec 7625 5 7659
spec 107 163 1113
mp 7613 7660 7661
mp 443 7662 1113
mp 7580 7609 7663
= 7606 3215
= 7571 1
imp 7666 7590
spec 125 7606 1113
spec 7667 3215 7668
+ 5 1576
= 1 7219
= 7219 1
+ 51 127
* 7673 5
+ 51 142
* 7675 17
= 7676 1
+ 6437 163
+ 7338 161
= 7679 1
+ 5 163
+ 17 161
= 7682 25
refl 7681
law 7684
subst 7683 163 1576 1903 7685
+ 1 161
= 7679 7687
spec 56 5 1113
refl 7678
law 7690
subst 7688 6437 5 7689 7691
subst 7680 7681 7670 7686 7692
* 7675 1
+ 55 746
= 7694 7695
spec 6460 127 6461
spec 7696 5 7697
subst 7677 7678 7670 7693 7698
= 7219 1427
= 434 1
+ 127 51
spec 4340 51 4341
+ 142 51
= 1 7704
= 7704 1
s 2632
+ 142 0
s 7708
= 7709 208
refl 7707
law 7711
subst 7710 2632 127 2634 7712
addS 127 0
law 7714
subst 7706 7707 394 7713 7715
refl 7702
law 7717
subst 7705 7702 394 7716 7718
subst 7701 7702 7673 7703 7719
refl 3215
law 7721
subst 7700 394 7673 7720 7722
subst 7672 7674 7670 7699 7723
subst 7671 3215 7670 7724 7722
+ 1576 5
spec 7533 5 7534
= 7571 42
refl 7606
law 7729
subst 7728 163 1576 1903 7730
subst 7666 7726 7670 7727 7731
subst 7666 7670 3215 7725 7732
mp 7665 7669 7733
mp 7576 7664 7734
mp 7502 7570 7735
mp 7460 7496 7736
= 3210 142
imp 7738 89
all 7739
imp 7740 89
= 7468 744
imp 7742 89
all 7743
imp 7744 89
imp 136 7745
imp 7741 7746
= 3266 710
imp 7748 89
all 7749
imp 7750 89
= 3590 711
imp 7752 89
all 7753
imp 7754 89
imp 123 7755
imp 7751 7756
all 7757
= 3280 127
imp 7759 89
all 7760
imp 7761 89
= 3671 163
imp 7763 89
all 7764
imp 7765 89
imp 123 7766
imp 7762 7767
all 7768
all 7769
spec 172 394 1113
spec 7770 17 7771
spec 7758 5 7772
spec 7747 1 7773
mp 439 7774 1113
mp 123 7775 1113
mp 7224 7737 7776
intro 7777
intro 7778
intro 7779
gen 7780
gen 7781
gen 7782
gen 7783
mp 456 7456 7784
intro 7785
= 17 51
imp 7787 89
imp 882 268
imp 7788 7789
imp 338 7790
spec 423 5 1113
spec 7791 1 7792
mp 291 7793 1113
= 51 5
spec 1184 5 1185
mp 428 7796 1113
subst 515 5 51 1113 1819
mp 7795 7797 7798
intro 7799
mp 419 7794 7800
spec 6870 1 6871
mp 201 7802 1113
mp 202 7801 7803
intro 7804
intro 7805
intro 7806
gen 7807
gen 7808
mp 433 7786 7809
intro 7810
mp 264 1113 1113
intro 7812
intro 7813
mp 266 1113 7814
intro 7815
dne 7816
spec 263 5 7817
mp 291 7818 1113
mp 419 7819 1113
mp 119 1113 7820
intro 7821
intro 7822
intro 7823
intro 7824
gen 7825
gen 7826
mp 424 7811 7827
intro 7828
= 374 183
imp 7830 89
all 7831
imp 7832 89
= 5924 368
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7833 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 416 7843
all 7844
= 374 0
imp 7846 89
all 7847
imp 7848 89
= 298 368
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7849 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
ind 416
spec 7857 0 1113
mp 357 7861 1113
intro 7862
mp 7859 7860 7863
= 374 434
imp 7865 89
all 7866
imp 7867 89
s 434
+ 7869 1
= 7870 368
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 487 7880
spec 412 5 1113
spec 7881 1 7882
mp 393 7883 1113
mp 410 1113 7884
intro 7885
gen 7886
mp 415 1113 7887
intro 7888
dne 7889
intro 7890
gen 7891
mp 7845 7864 7892
mp 417 7829 7893
intro 7894
= 7150 183
imp 7896 89
all 7897
imp 7898 89
s 6
* 7900 7900
= 5924 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 7899 7906
imp 7907 89
spec 408 208 1113
* 5923 5923
= 7 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7163 7915
imp 7916 89
= 8 6626
imp 7918 89
all 7919
imp 7920 89
= 368 1
imp 7921 7922
imp 7163 7923
spec 229 7166 1113
spec 7924 6 7925
imp 5947 89
= 8 394
imp 7928 89
all 7929
imp 7930 89
imp 7927 7931
spec 363 6 1113
spec 7932 7166 7933
mp 7838 7934 1113
mp 7899 7926 7935
mp 390 1113 1113
intro 7937
intro 7938
mp 392 1113 7939
intro 7940
dne 7941
mp 390 7936 7942
spec 381 208 1113
subst 7917 7166 6 7943 7944
mp 7908 7909 7945
intro 7946
mp 410 1113 7947
intro 7948
spec 408 1 1113
= 25 183
imp 7951 89
all 7952
imp 7953 89
imp 136 6642
imp 475 7955
= 6889 17
imp 7957 89
all 7958
imp 7959 89
imp 123 6933
imp 7960 7961
all 7962
spec 140 6658 1113
spec 7963 5 7964
spec 7956 6 7965
mp 386 7966 7316
spec 117 5 1113
mp 7954 7967 7968
mp 7833 1113 7969
mp 7837 7970 1113
intro 7971
mp 7840 7950 7972
intro 7973
mp 410 1113 7974
intro 7975
mp 7838 7949 7976
intro 7977
dne 7978
intro 7979
gen 7980
gen 7981
mp 413 7895 7982
intro 7983
spec 107 6658 1113
mp 378 1113 7985
spec 372 1 1113
mp 372 7986 7987
intro 7988
gen 7989
mp 382 7984 7990
intro 7991
s 6658
+ 1 1
+ 7993 7994
= 7995 7166
spec 370 7994 1113
+ 5 5
+ 366 7998
= 7999 1
+ 1 6658
+ 1 8001
+ 51 8002
= 1 368
* 298 298
* 6405 6405
= 8006 1
+ 298 8001
spec 6409 1 6410
spec 6408 8001 8009
* 1 298
+ 6433 8011
* 51 6405
* 5 6405
+ 8013 8014
= 8015 1
+ 298 8011
+ 6405 8014
= 8018 6406
= 8014 1
+ 52 6658
* 5 51
+ 8022 365
+ 1 365
= 8023 8024
spec 53 1 1113
refl 8021
law 8027
subst 8025 52 1 8026 8028
* 5 298
+ 8022 59
= 8030 8031
spec 74 1 1113
spec 73 51 8033
spec 8032 1 8034
subst 8020 8021 8001 8029 8035
refl 8017
law 8037
subst 8019 8011 8001 8036 8038
+ 1 8014
= 8015 8040
= 8013 1
+ 350 6437
= 8043 1
+ 51 55
+ 51 6437
= 8046 298
refl 8045
law 8048
subst 8047 55 1 7381 8049
+ 1 6437
= 8043 8051
refl 6434
law 8053
subst 8052 350 51 6423 8054
subst 8044 8045 298 8050 8055
spec 6435 1 6442
subst 8042 6434 298 8056 8057
refl 8012
law 8059
subst 8041 6433 298 8058 8060
subst 8016 8017 8008 8039 8061
spec 6460 1 6461
spec 6459 298 8063
subst 8007 8012 8008 8062 8064
subst 8007 8008 8003 8010 8065
* 298 208
* 6405 6
= 8068 6457
refl 8067
law 8070
subst 8069 208 298 7388 8071
* 1 6
= 368 8073
refl 7166
law 8075
subst 8074 208 298 7388 8076
subst 7922 8067 8005 8072 8077
subst 7922 8005 8003 8066 8078
subst 8004 7166 8003 8079 8076
+ 51 6658
+ 8081 7994
+ 51 365
+ 8083 7998
= 8084 1
+ 6658 7994
+ 51 8086
+ 365 7998
+ 51 8088
= 8089 298
= 8088 1
+ 6658 1
+ 1 8092
+ 365 5
+ 5 8094
= 8095 8
= 374 8024
spec 15 6658 1113
spec 8097 1 8098
refl 8093
law 8100
subst 8096 8092 8001 8099 8101
+ 365 8
+ 5 374
= 8103 8104
+ 470 8
+ 5 471
= 8106 8107
all 8108
spec 34 6658 1113
spec 8109 1 8110
spec 8105 1 8111
subst 8091 8093 8002 8102 8112
refl 8087
law 8114
subst 8090 8086 8002 8113 8115
+ 8083 1
+ 51 374
= 8117 8118
spec 6409 6658 6410
spec 8119 7994 8120
subst 8085 8087 8003 8116 8121
+ 1 7998
= 7999 8123
= 366 1
+ 6658 51
spec 8097 51 8098
+ 365 51
= 1 8128
= 8128 1
+ 6658 0
s 8131
+ 365 0
s 8133
= 8134 208
add0 6658
law 8136
refl 8132
law 8138
subst 8135 8131 6658 8137 8139
addS 6658 0
law 8141
subst 8130 8132 7993 8140 8142
refl 8126
law 8144
subst 8129 8126 7993 8143 8145
subst 8125 8126 8081 8127 8146
refl 7995
law 8148
subst 8124 7993 8081 8147 8149
subst 8000 8082 8003 8122 8150
subst 8000 8003 7166 8080 8151
mp 7996 7997 8152
intro 8153
gen 8154
mp 373 7992 8155
intro 8156
mp 201 1113 3730
intro 8158
dne 8159
intro 8160
gen 8161
gen 8162
mp 364 8157 8163
intro 8164
spec 225 1 1113
spec 224 5 8166
mp 219 8167 5495
imp 881 136
spec 125 5 1113
spec 8169 1 8170
subst 261 1 5 1113 1195
mp 119 8171 8172
mp 123 1113 8173
intro 8174
mp 269 8168 8175
intro 8176
gen 8177
gen 8178
mp 360 8165 8179
intro 8180
+ 344 0
= 8182 0
spec 347 0 1113
= 8182 1
+ 0 0
add0 0
law 8187
= 8182 6381
mul0 0
law 8190
refl 8182
law 8192
subst 8189 344 0 8191 8193
subst 8185 8186 0 8188 8194
mp 8183 8184 8195
intro 8196
mp 349 1113 8197
= 6361 350
spec 352 0 1113
= 6361 1
= 1 350
refl 350
law 8203
subst 8202 350 51 6423 8204
subst 8201 51 350 8205 6365
mp 8199 8200 8206
intro 8207
mp 354 8198 8208
intro 8209
mp 357 8181 8210
intro 8211
= 1476 17
spec 5221 59 1113
* 710 69
= 8215 1
* 1126 5
= 8217 1
= 8217 64
refl 1475
law 8220
subst 8219 744 127 1113 8221
subst 8218 330 17 1113 8222
= 1 8217
* 710 70
= 1698 8225
* 1706 1
* 991 59
= 8227 8228
all 8229
spec 86 142 1113
spec 8230 5 8231
spec 8226 1 8232
subst 8224 1475 1476 8233 8221
subst 8216 1475 17 8223 8234
mp 8213 8214 8235
intro 8236
mp 5223 1113 8237
intro 8238
gen 8239
mp 333 1113 8240
intro 8241
dne 8242
mp 5188 1113 8243
intro 8244
gen 8245
mp 333 1113 8246
intro 8247
dne 8248
intro 8249
intro 8250
gen 8251
gen 8252
gen 8253
mp 343 8212 8254
intro 8255
spec 280 1 1113
mp 254 8257 1113
mp 268 8258 1113
imp 601 89
imp 254 8260
imp 8261 89
imp 8262 89
imp 510 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
spec 8266 1 1113
spec 295 5 6835
mp 258 8270 1113
= 0 5
spec 3824 5 3825
spec 6856 5 6857
mp 6854 8274 6859
mp 428 8275 1113
mp 443 8273 8276
mp 8272 8277 1820
intro 8278
mp 293 8271 8279
mp 206 8280 3761
intro 8281
mp 2233 3760 8282
mp 302 6181 8283
mp 1183 8284 6187
mp 254 1113 8285
spec 312 1 1113
spec 311 5 8287
mp 258 8288 1113
mp 293 8289 8279
mp 219 8167 8290
mp 269 8291 1113
mp 317 8286 8292
intro 8293
mp 320 5600 8294
intro 8295
mp 323 8269 8296
intro 8297
intro 8298
mp 269 1113 1113
intro 8300
intro 8301
mp 271 1113 8302
intro 8303
dne 8304
mp 269 8299 8305
intro 8306
mp 260 1113 1113
intro 8308
intro 8309
mp 271 1113 8310
intro 8311
dne 8312
mp 260 8307 8313
intro 8314
mp 272 1113 1113
intro 8316
intro 8317
mp 274 1113 8318
intro 8319
dne 8320
mp 272 8315 8321
intro 8322
mp 274 1113 5602
intro 8324
dne 8325
mp 258 8323 8326
intro 8327
mp 275 8328 1113
mp 8268 1113 8329
intro 8330
gen 8331
mp 277 8259 8332
intro 8333
dne 8334
intro 8335
intro 8336
gen 8337
mp 329 8256 8338
intro 8339
= 2581 17
imp 8341 89
all 8342
imp 8343 89
= 128 163
imp 8345 89
all 8346
imp 8347 89
= 143 161
imp 8349 89
all 8350
imp 8351 89
= 162 5
imp 8353 89
all 8354
imp 8355 89
imp 8356 2203
imp 8352 8357
imp 123 5338
imp 5265 8359
all 8360
spec 140 17 1113
spec 8361 70 8362
spec 8358 5 8363
= 143 744
imp 8365 89
all 8366
imp 8367 89
imp 302 8368
spec 308 17 1113
spec 8369 1 8370
mp 302 8371 3764
mp 8348 8364 8372
imp 4241 8356
spec 125 70 1113
spec 8374 5 8375
mp 288 8376 1113
mp 8344 8373 8377
intro 8378
= 163 330
subst 8380 1 0 1113 1433
subst 4241 2621 0 2637 8381
subst 881 70 0 8382 4254
mp 292 1113 8383
intro 8384
mp 207 8379 8385
mp 132 1113 8386
intro 8387
gen 8388
mp 290 1113 8389
intro 8390
dne 8391
intro 8392
intro 8393
gen 8394
gen 8395
mp 313 8340 8396
intro 8397
+ 1347 1
= 8399 69
imp 8400 89
all 8401
imp 8402 89
= 25 1347
imp 8404 89
all 8405
imp 8406 89
* 127 51
= 128 8408
imp 8409 89
all 8410
imp 8411 89
+ 8408 1
= 8413 5
imp 8414 89
all 8415
imp 8416 89
imp 8417 136
imp 8412 8418
= 143 17
imp 8420 89
all 8421
imp 8422 89
imp 123 2203
imp 8423 8424
all 8425
spec 140 5 1113
spec 8426 8022 8427
spec 8419 59 8428
= 5 8022
spec 8169 8022 8170
= 1 1347
refl 8022
law 8433
subst 8432 8022 5 6874 8434
mp 8430 8431 8435
mp 8407 8429 8436
= 8413 163
imp 8438 89
all 8439
imp 8440 89
imp 302 8441
imp 2074 8442
= 162 744
imp 8444 89
all 8445
imp 8446 89
imp 123 8447
imp 7052 8448
all 8449
spec 6980 5 6981
spec 8450 51 8451
spec 8443 1 8452
mp 2070 8453 2096
mp 302 8454 1113
mp 8403 8437 8455
intro 8456
gen 8457
gen 8458
mp 309 8398 8459
intro 8460
spec 286 1 1113
subst 258 5 0 1113 1113
mp 285 8462 8463
mp 206 1113 8464
intro 8465
intro 8466
intro 8467
gen 8468
gen 8469
mp 297 8461 8470
intro 8471
spec 49 1 1113
= 1 2846
refl 48
law 8475
subst 8474 48 5 1113 8476
subst 881 48 0 8473 8477
mp 292 1113 8478
intro 8479
gen 8480
mp 284 1113 8481
intro 8482
dne 8483
intro 8484
gen 8485
mp 287 8472 8486
intro 8487
imp 515 89
imp 8489 89
imp 260 8490
imp 8491 89
imp 8492 89
imp 510 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
spec 8496 1 1113
mp 269 8308 1113
intro 8500
mp 272 5600 8501
intro 8502
mp 275 8499 8503
intro 8504
mp 8498 1113 8505
intro 8506
dne 8507
intro 8508
intro 8509
gen 8510
mp 264 1187 8511
intro 8512
mp 267 1113 8513
intro 8514
dne 8515
intro 8516
intro 8517
gen 8518
mp 281 8488 8519
intro 8520
+ 17 51
+ 8522 1
= 8523 7363
imp 8524 89
all 8525
imp 8526 89
= 5245 18
imp 8528 89
all 8529
imp 8530 89
imp 8531 8423
all 8532
spec 181 5 1113
spec 8533 1 8534
spec 179 51 8535
= 184 7363
imp 8537 89
all 8538
imp 8539 89
= 8523 183
imp 8541 89
all 8542
imp 8543 89
+ 7702 1
= 8545 394
imp 8546 89
all 8547
imp 8548 89
= 8545 5
imp 8550 89
all 8551
imp 8552 89
imp 2213 8553
imp 8549 8554
+ 7704 1
= 8556 17
imp 8557 89
all 8558
imp 8559 89
= 8556 5
imp 8561 89
all 8562
imp 8563 89
imp 123 8564
imp 8560 8565
all 8566
spec 140 7363 1113
spec 8567 6 8568
spec 8555 6494 8569
= 7363 6
= 8522 1
imp 8572 8553
spec 125 7363 1113
spec 8573 6 8574
spec 2765 51 2766
= 1 8522
+ 17 0
s 8578
= 8579 208
refl 7367
law 8581
subst 8580 4256 5 4258 8582
addS 5 0
law 8584
subst 8572 7367 6 8583 8585
refl 7363
law 8587
subst 8577 7363 6 8586 8588
subst 5942 7363 6405 8576 8589
subst 6001 6 6405 8590 6003
subst 8572 6405 6 8591 8576
mp 8571 8575 8592
mp 8544 8570 8593
= 7 7363
imp 8595 89
all 8596
imp 8597 89
spec 6785 6494 6790
mp 188 8599 1113
= 208 6494
spec 7356 6494 7357
subst 7364 6494 298 7362 7378
subst 7355 298 6494 8603 7388
mp 8601 8602 8604
mp 8598 8600 8605
mp 8540 8594 8606
mp 8527 8536 8607
intro 8608
gen 8609
gen 8610
mp 248 8521 8611
intro 8612
= 236 235
= 235 1853
imp 8615 2269
imp 6955 8616
= 1853 236
imp 8618 880
imp 8423 8619
all 8620
spec 241 5 1113
spec 8621 17 8622
spec 8617 1 8623
mp 958 8624 6990
* 127 6
= 1 8626
refl 235
law 8628
subst 8627 235 236 1113 8629
mp 8614 8625 8630
subst 515 5 17 8631 1819
mp 37 1113 8632
intro 8633
= 1853 235
= 127 17
imp 8635 8636
imp 147 8637
* 142 208
= 8639 236
imp 8640 2920
imp 5265 8641
all 8642
spec 241 17 1113
spec 8643 5 8644
spec 8638 1 8645
mp 132 8646 1113
mp 237 8647 1113
mp 37 1113 8648
intro 8649
mp 6985 8634 8650
intro 8651
dne 8652
intro 8653
gen 8654
gen 8655
gen 8656
mp 245 8613 8657
intro 8658
= 8073 0
= 142 143
= 1 7708
refl 2632
law 8663
subst 8662 2632 127 2634 8664
subst 8661 0 1 3828 8665
subst 5359 128 17 1113 8666
intro 8667
= 5997 0
+ 1311 1
= 8670 0
imp 8671 206
spec 233 64 1113
spec 8672 1 8673
+ 1311 5
= 8675 1
* 5 183
= 1 8677
mulS 1 5
law 8679
refl 8073
law 8681
subst 8678 8073 5997 8680 8682
subst 8676 8073 0 1113 8683
mp 8669 8674 8684
mp 206 8668 8685
intro 8686
+ 8626 8073
+ 8626 0
= 8688 8689
+ 1 8677
= 8691 6381
= 8677 0
imp 8692 8693
* 17 394
+ 1 8695
= 8696 13
= 8695 5
imp 8697 8698
all 8699
spec 46 8073 1113
spec 8700 0 8701
spec 8694 8626 8702
* 142 183
+ 8704 8677
= 8705 1
* 128 6
* 5104 183
= 8708 1
* 17 6
* 127 183
= 8711 1
+ 8704 0
= 1 8713
add0 8626
law 8715
refl 8689
law 8717
subst 8714 8689 8626 8716 8718
= 1 8704
refl 8626
law 8721
subst 8720 8626 8710 1113 8722
subst 8712 8626 8689 8719 8723
* 1 183
= 8708 8725
refl 8707
law 8727
subst 8726 128 17 1113 8728
subst 8709 8710 8689 8724 8729
+ 1576 127
+ 64 8731
+ 1 8732
= 1 8708
* 4756 6405
+ 5 142
+ 51 17
* 8736 8737
= 8738 1
+ 1 64
+ 8740 8731
+ 5 1311
+ 8742 1
+ 5 8670
= 8743 8744
spec 23 1 1113
spec 22 64 8746
spec 8745 8731 8747
* 1 6405
* 127 6405
+ 8749 8750
* 5 8737
* 142 8737
+ 8752 8753
= 8754 1
+ 8740 8750
+ 8742 8753
= 8757 8743
= 8753 1
+ 127 1576
spec 4340 1576 4341
+ 8408 163
+ 1375 161
= 8763 1
+ 127 163
+ 142 161
= 8766 143
refl 8765
law 8768
subst 8767 163 1576 1903 8769
= 8763 7687
spec 53 127 1113
refl 8762
law 8773
subst 8771 8408 127 8772 8774
subst 8764 8765 8760 8770 8775
* 142 298
+ 1375 746
= 8777 8778
* 710 8
+ 711 713
= 8780 8781
all 8782
spec 74 127 1113
spec 8783 51 8784
spec 8779 5 8785
subst 8759 8762 8760 8776 8786
subst 8759 8760 8731 8761 8787
refl 8756
law 8789
subst 8758 8750 8731 8788 8790
+ 1 8753
= 8754 8792
= 8752 1
+ 52 64
+ 8022 1311
+ 1 1311
= 8796 8797
refl 8795
law 8799
subst 8798 52 1 8026 8800
spec 8032 5 8034
subst 8794 8795 8740 8801 8802
refl 8751
law 8804
subst 8793 8749 8740 8803 8805
subst 8755 8756 8741 8791 8806
* 8736 1
+ 59 746
= 8808 8809
spec 80 1 1113
spec 79 127 8811
spec 8810 6405 8812
subst 8739 8751 8741 8807 8813
subst 8739 8741 8733 8748 8814
* 4756 6
* 8736 183
= 8817 8808
refl 8816
law 8819
subst 8818 6 6405 8590 8820
spec 4340 1 4341
subst 8726 128 4756 8822 8728
subst 8709 8816 8735 8821 8823
subst 8709 8735 8733 8815 8824
subst 8734 8707 8733 8825 8728
+ 8731 8740
+ 1010 142
+ 8828 8742
= 8829 1
+ 64 127
+ 1 8831
+ 1576 8832
+ 1311 142
+ 5 8834
+ 1010 8835
= 8836 1
+ 1576 8831
+ 1 8838
+ 1010 8834
+ 5 8840
= 8841 8
+ 1010 8670
+ 1311 7531
= 8843 8844
+ 1532 8
+ 1532 1
+ 5 8847
= 8846 8848
all 8849
spec 34 1576 1113
spec 8850 64 8851
spec 8845 127 8852
refl 8839
law 8854
subst 8842 8838 8732 8853 8855
+ 1010 8
+ 5 7531
= 8857 8858
spec 8850 1 8851
spec 8859 8831 8860
subst 8837 8839 8733 8856 8861
+ 127 8740
+ 1576 8863
+ 142 8742
+ 1010 8865
= 8866 7531
= 8865 1
+ 127 64
+ 1 8869
+ 142 1311
+ 5 8871
= 8872 8
spec 4340 64 4341
refl 8870
law 8875
subst 8873 8869 8831 8874 8876
+ 142 8
+ 5 143
= 8878 8879
+ 710 8
+ 5 3165
= 8881 8882
all 8883
spec 34 127 1113
spec 8884 1 8885
spec 8880 64 8886
subst 8868 8870 8832 8877 8887
refl 8864
law 8889
subst 8867 8863 8832 8888 8890
+ 8828 1
+ 1010 143
= 8892 8893
+ 1532 5
+ 8895 1
= 8896 8846
all 8897
spec 23 1576 1113
spec 8898 127 8899
spec 8894 8740 8900
subst 8830 8864 8833 8891 8901
subst 8830 8833 8733 8862 8902
+ 8731 8073
+ 8828 8677
= 8905 8892
= 8677 1
= 8677 59
subst 8908 6 6405 8590 8682
subst 8907 8749 8740 8803 8909
refl 8904
law 8911
subst 8906 8073 8740 8910 8912
= 8705 8691
= 8704 1
= 8704 746
subst 8916 6 6405 8590 8722
subst 8915 8750 8731 8788 8917
refl 8688
law 8919
subst 8914 8626 8731 8918 8920
subst 8706 8904 8827 8913 8921
subst 8706 8827 8733 8903 8922
subst 8706 8733 8707 8826 8923
subst 8706 8707 8689 8730 8924
mp 8690 8703 8925
mp 8660 8687 8926
mp 8636 1113 8927
intro 8928
gen 8929
mp 131 1113 8930
intro 8931
dne 8932
intro 8933
intro 8934
gen 8935
gen 8936
gen 8937
mp 242 8659 8938
intro 8939
+ 5 208
= 8941 0
= 208 0
imp 8942 8943
imp 232 8944
all 8945
= 6381 0
imp 8947 3806
ind 232
mp 8948 8949 3822
= 9 0
nz 8
law 8952
s 18
= 8954 1
+ 17 6
= 1 8956
addS 5 1
law 8958
refl 8941
law 8960
subst 8957 8941 9 8959 8961
subst 8955 8941 0 1113 8962
mp 8951 8953 8963
intro 8964
dne 8965
intro 8966
intro 8967
gen 8968
mp 8946 8950 8969
gen 8970
mp 234 8940 8971
intro 8972
spec 6788 1 6789
spec 2215 5 8974
imp 882 2213
imp 136 8976
spec 225 5 1113
spec 8977 1 8978
mp 123 8979 1113
mp 202 8980 1113
mp 201 8975 8981
mp 219 8982 1113
mp 7266 7267 8983
intro 8984
dne 8985
intro 8986
intro 8987
gen 8988
gen 8989
mp 230 8973 8990
intro 8991
mp 207 6059 1113
spec 437 1 1113
+ 434 5
= 8995 1
= 1 148
refl 150
law 8998
subst 8997 150 17 1113 8999
subst 617 17 150 9000 3864
= 8995 143
+ 51 4756
+ 127 208
+ 142 6
= 1 9005
= 9005 1
+ 127 298
+ 142 6405
= 9009 1
+ 51 128
+ 51 5104
= 9012 298
refl 9011
law 9014
subst 9013 128 4756 8822 9015
+ 142 298
+ 51 143
= 9017 9018
spec 8884 51 8885
spec 9019 1 9020
subst 9010 9011 9003 9016 9021
= 9005 143
refl 9004
law 9024
subst 9023 208 298 7388 9025
subst 9007 9008 9003 9022 9026
subst 9006 9004 9003 9027 9025
+ 7673 1
+ 7675 5
= 9030 1
+ 7675 1
= 9032 9018
spec 6409 127 6410
spec 9033 1 9034
subst 9031 9011 9003 9016 9035
= 8995 13
refl 480
law 9038
subst 9037 394 7673 7720 9039
subst 8996 9029 9003 9036 9040
subst 8996 9003 9004 9028 9041
subst 9002 208 5 5739 9042
subst 8996 150 17 9001 9043
mp 2206 8994 9044
intro 9045
mp 439 1113 9046
intro 9047
gen 9048
mp 211 8993 9049
intro 9050
dne 9051
mp 2209 1113 9052
intro 9053
= 127 128
= 1 2632
add0 17
law 9057
refl 8578
law 9059
subst 9056 8578 17 9058 9060
subst 9055 0 1 3828 9061
subst 2894 25 5 1113 9062
mp 37 1113 9063
intro 9064
dne 9065
mp 2209 1113 9066
intro 9067
mp 207 9054 9068
intro 9069
dne 9070
mp 2209 1113 9071
intro 9072
gen 9073
mp 122 1113 9074
intro 9075
dne 9076
intro 9077
intro 9078
gen 9079
gen 9080
mp 226 8992 9081
intro 9082
= 8 183
imp 9084 89
all 9085
imp 9086 89
imp 361 9087
all 9088
imp 221 9089
all 9090
imp 112 89
imp 9092 560
all 9093
ind 221
mp 112 1113 3759
intro 9096
dne 9097
intro 9098
gen 9099
mp 9094 9095 9100
= 8 434
imp 9102 89
all 9103
imp 9104 89
spec 190 1 1113
spec 189 17 9106
spec 6987 1 1113
imp 2203 3148
spec 190 17 1113
spec 9109 1 9110
mp 136 9111 1113
subst 3120 208 5 5739 9112
mp 2209 1113 9113
intro 9114
mp 5487 9108 9115
mp 5491 9107 9116
subst 9105 208 5 5739 9117
mp 2105 1113 9118
intro 9119
gen 9120
mp 211 8993 9121
intro 9122
dne 9123
mp 9087 1113 9124
intro 9125
spec 112 6 1113
subst 7931 0 1 3828 9127
mp 9087 1113 9128
intro 9129
mp 207 9126 9130
intro 9131
dne 9132
intro 9133
gen 9134
intro 9135
gen 9136
mp 9091 9101 9137
mp 222 9083 9138
intro 9139
imp 8943 89
= 6 208
imp 9142 89
all 9143
imp 9144 89
imp 9141 9145
imp 213 9146
all 9147
imp 3806 89
= 0 208
imp 9150 89
all 9151
imp 9152 89
imp 9149 9153
ind 213
mp 3806 1113 2241
intro 9156
dne 9157
intro 9158
mp 9154 9155 9159
= 208 208
spec 9143 1 1113
refl 208
law 9163
mp 9161 9162 9164
intro 9165
intro 9166
intro 9167
gen 9168
mp 9148 9160 9169
mp 214 9140 9170
intro 9171
mp 201 8975 1113
spec 125 1 1113
spec 124 5 9174
subst 515 5 1 1113 1819
mp 261 9175 9176
mp 219 9173 9177
mp 7266 7267 9178
intro 9179
intro 9180
gen 9181
gen 9182
mp 205 9172 9183
intro 9184
nz 1
law 9186
= 8941 4256
+ 1 6
= 9189 6381
= 6 0
imp 9190 9191
+ 1 183
= 9193 13
= 183 5
imp 9194 9195
all 9196
spec 46 208 1113
spec 9197 0 9198
spec 9192 5 9199
= 8956 1
+ 183 5
= 9202 1
= 1 8578
refl 4256
law 9205
subst 9204 4256 5 4258 9206
subst 9203 5 4256 9207 1113
+ 51 13
= 1 9202
+ 8737 5
= 9211 1
+ 51 18
= 9213 298
refl 6407
law 9215
subst 9214 8 13 5206 9216
+ 8737 1
+ 51 25
= 9218 9219
spec 6409 5 6410
spec 9220 1 9221
subst 9212 6407 9209 9217 9222
= 9202 13
refl 7
law 9225
subst 9224 6 6405 8590 9226
subst 9203 6406 9209 9223 9227
subst 9210 7 9209 9228 9226
+ 5 298
+ 17 6405
= 9231 1
+ 17 298
= 9233 9219
+ 127 8
+ 5 128
= 9235 9236
all 9237
spec 34 5 1113
spec 9238 51 9239
spec 9234 1 9240
subst 9232 6407 9209 9217 9241
= 8956 25
subst 9243 208 298 7388 8961
subst 9201 9230 9209 9242 9244
subst 9201 9209 7 9229 9245
subst 9201 7 4256 9208 9246
mp 9188 9200 9247
mp 8943 9187 9248
mp 89 1113 9249
intro 9250
gen 9251
mp 194 1113 9252
intro 9253
dne 9254
intro 9255
gen 9256
mp 197 9185 9257
intro 9258
spec 3185 1 1113
+ 394 5
= 9261 208
= 1 150
refl 25
law 9264
subst 9263 25 5 1113 9265
subst 515 5 25 9266 1819
= 9261 1
+ 51 42
s 25
s 150
= 1 9271
= 9271 1
+ 42 51
+ 4721 51
= 9275 1
+ 1 8737
= 9230 6407
spec 34 1 1113
spec 33 51 9279
spec 9278 17 9280
+ 1 8522
+ 5 7702
= 9283 8
spec 4757 51 4758
refl 9282
law 9286
subst 9284 8522 8737 9285 9287
+ 4721 1
= 9289 9236
spec 22 17 8746
spec 9290 51 9291
subst 9276 9282 9277 9288 9292
subst 9276 9277 9269 9281 9293
s 42
= 1 9275
+ 42 0
s 9297
+ 4721 0
s 9299
= 9300 208
add0 42
law 9302
refl 9298
law 9304
subst 9301 9297 42 9303 9305
addS 42 0
law 9307
subst 9276 9298 9295 9306 9308
refl 9274
law 9310
subst 9296 9274 9295 9309 9311
= 9271 208
refl 9270
law 9314
subst 9313 25 42 4759 9315
subst 9273 9295 9274 9312 9316
subst 9273 9274 9269 9294 9317
subst 9272 9270 9269 9318 9315
+ 7673 5
= 9320 1
+ 51 150
= 9322 298
refl 9219
law 9324
subst 9323 25 42 4759 9325
= 9029 9011
spec 6409 17 6410
spec 9327 1 9328
subst 9321 9219 9269 9326 9329
= 9261 13
= 394 1
= 1 7702
= 7702 1
= 7707 208
refl 8579
law 9336
subst 9335 8578 17 9058 9337
addS 17 0
law 9339
subst 9334 8579 183 9338 9340
refl 8522
law 9342
subst 9333 8522 183 9341 9343
subst 9332 8522 8737 9285 9344
refl 184
law 9346
subst 9331 183 8737 9345 9347
subst 9268 9218 9269 9330 9348
subst 9268 9269 9270 9319 9349
subst 9262 25 5 9267 9350
mp 185 9260 9351
intro 9352
mp 3187 1113 9353
intro 9354
gen 9355
mp 122 1113 9356
intro 9357
dne 9358
intro 9359
gen 9360
gen 9361
mp 191 9259 9362
intro 9363
spec 145 1 1113
+ 128 5
= 9366 18
= 5245 128
= 5104 127
imp 9368 9369
+ 710 17
+ 9371 1
= 9372 8
= 9371 5
imp 9373 9374
all 9375
spec 40 128 1113
spec 9376 17 9377
spec 9370 5 9378
+ 5104 17
= 9380 1
+ 1 4721
+ 148 5
= 1 9383
= 9383 1
+ 5023 5
= 9386 1
+ 5 4756
spec 9238 1 9239
spec 32 127 9389
+ 17 5104
= 9391 25
refl 9236
law 9393
subst 9392 128 4756 8822 9394
+ 5023 1
+ 17 143
= 9396 9397
= 174 9235
all 9399
spec 23 5 1113
spec 9400 127 9401
spec 9398 1 9402
subst 9387 9236 9388 9395 9403
subst 9387 9388 9382 9390 9404
= 9383 13
refl 174
law 9407
subst 9406 150 4721 5048 9408
subst 9385 9289 9382 9405 9409
subst 9384 174 9382 9410 9408
+ 4756 5
+ 8736 17
= 9413 1
+ 1 150
+ 5 148
= 9416 8
refl 9415
law 9418
subst 9417 150 4721 5048 9419
+ 8736 1
= 9421 8879
spec 22 127 8746
spec 9422 5 9423
subst 9414 9415 9382 9420 9424
= 9380 42
refl 9366
law 9427
subst 9426 128 4756 8822 9428
subst 9381 9412 9382 9425 9429
subst 9381 9382 174 9411 9430
subst 9381 174 18 1113 9431
mp 9367 9379 9432
mp 129 9365 9433
intro 9434
mp 147 1113 9435
intro 9436
gen 9437
mp 177 1113 9438
intro 9439
dne 9440
intro 9441
gen 9442
gen 9443
gen 9444
mp 182 9364 9445
intro 9446
= 7614 161
imp 9448 89
all 9449
imp 9450 89
= 7626 1857
imp 9452 89
all 9453
imp 9454 89
+ 1576 746
+ 1857 9456
= 9457 161
spec 9453 9456 1113
+ 1010 64
+ 7479 9460
= 9461 1312
+ 991 17
= 1 9463
refl 5256
law 9465
subst 9464 5256 142 1113 9466
subst 2705 142 5256 9467 3316
* 9463 5
+ 1010 9469
+ 7479 9470
* 9463 1
= 9471 9472
= 1 5104
refl 128
law 9475
subst 9474 128 17 1113 9476
subst 617 17 128 9477 3864
= 9471 1
+ 1576 1532
+ 1874 9480
+ 64 9481
* 5256 128
* 9463 5104
= 1 9484
= 9484 1
+ 5 710
* 9487 4756
+ 17 991
* 9489 8736
= 9490 1
+ 64 1576
+ 1874 1532
+ 9492 9493
+ 1311 1010
+ 4472 1543
+ 9495 9496
= 9497 1
+ 1576 9493
+ 64 9499
+ 1010 9496
+ 1311 9501
= 9502 8670
+ 4472 1
+ 1010 9504
+ 4472 7531
= 9505 9506
spec 8850 1874 8851
spec 9507 1532 9508
refl 9500
law 9510
subst 9503 9499 9481 9509 9511
+ 9495 1
= 9513 8844
+ 1015 5
+ 9515 1
+ 1015 8
= 9516 9517
all 9518
spec 23 64 1113
spec 9519 1576 9520
spec 9514 9493 9521
subst 9498 9500 9482 9512 9522
* 5 4756
* 710 4756
+ 9524 9525
* 17 8736
* 991 8736
+ 9527 9528
= 9529 1
+ 9492 9525
+ 9495 9528
= 9532 9513
= 9528 1
+ 713 1857
+ 1706 7479
= 9536 1
+ 1874 1857
+ 4472 7479
= 9539 9504
= 2308 4358
spec 66 710 1113
spec 9541 127 9542
refl 9538
law 9544
subst 9540 1857 1532 9543 9545
+ 1 7479
= 9536 9547
spec 9541 1 9542
refl 9535
law 9550
subst 9548 713 1874 9549 9551
subst 9537 9538 9493 9546 9552
* 991 8
+ 1706 2308
= 9554 9555
spec 5546 1 5547
spec 9556 127 9557
subst 9534 9535 9493 9553 9558
refl 9531
law 9560
subst 9533 9525 9493 9559 9561
+ 1 9528
= 9529 9563
= 9527 1
+ 59 1576
+ 69 1010
= 9567 7532
refl 9566
law 9569
subst 9568 59 64 6843 9570
* 127 8
+ 163 330
= 9572 9573
all 9574
spec 74 5 1113
spec 9575 1 9576
spec 72 127 9577
subst 9565 9566 9492 9571 9578
refl 9526
law 9580
subst 9564 9524 9492 9579 9581
subst 9530 9531 9494 9562 9582
* 9489 1
+ 70 2308
= 9584 9585
* 150 1
+ 330 59
= 9587 9588
all 9589
spec 80 5 1113
spec 9590 710 9591
spec 9586 4756 9592
subst 9491 9526 9494 9583 9593
subst 9491 9494 9482 9523 9594
* 9487 128
* 9489 5104
= 9597 9584
refl 9596
law 9599
subst 9598 128 4756 8822 9600
* 1 5104
= 9484 9602
spec 4828 5 4829
refl 9483
law 9605
subst 9603 5256 9487 9604 9606
subst 9486 9596 9488 9601 9607
subst 9486 9488 9482 9595 9608
subst 9485 9483 9482 9609 9606
+ 1874 1576
+ 64 9611
+ 1532 9612
+ 4472 1010
+ 1311 9614
+ 1543 9615
= 9616 1
+ 1532 9611
+ 64 9618
+ 1543 9614
+ 1311 9620
= 9621 8670
= 9620 1
+ 1532 1576
+ 1874 9624
+ 1543 1010
+ 4472 9626
= 9627 9504
+ 1543 1
+ 1 1543
= 9629 9630
spec 15 1532 1113
spec 9631 1576 9632
refl 9625
law 9634
subst 9628 9624 9480 9633 9635
+ 1543 9504
+ 4472 9629
= 9637 9638
+ 1656 8
+ 1656 1
+ 5 9641
= 9640 9642
all 9643
spec 34 1532 1113
spec 9644 1874 9645
spec 9639 1576 9646
subst 9623 9625 9481 9636 9647
refl 9619
law 9649
subst 9622 9618 9481 9648 9650
+ 1543 8670
+ 1311 9629
= 9652 9653
spec 9644 64 9645
spec 9654 9611 9655
subst 9617 9619 9482 9651 9656
* 5256 1
+ 1576 9658
+ 1532 9659
+ 1543 9470
= 9661 9629
= 9470 1
+ 64 1874
+ 1576 9664
+ 1311 4472
+ 1010 9666
= 9667 1
+ 1576 1874
+ 64 9669
+ 1010 4472
+ 1311 9671
= 9672 8670
spec 7533 1874 7534
refl 9670
law 9675
subst 9673 9669 9611 9674 9676
spec 8845 1874 8852
subst 9668 9670 9612 9677 9678
= 9470 7531
= 9469 1
* 9487 1
* 9489 5
= 9683 1
+ 59 713
+ 69 1706
= 9686 1
+ 64 713
+ 1311 1706
= 9689 8670
refl 9688
law 9691
subst 9690 713 1874 9549 9692
= 9686 5515
refl 9685
law 9695
subst 9694 59 64 6843 9696
subst 9687 9688 9664 9693 9697
spec 9586 1 9592
subst 9684 9685 9664 9698 9699
= 9469 64
refl 9658
law 9702
subst 9701 5256 9487 9604 9703
subst 9681 9682 9664 9700 9704
refl 9659
law 9706
subst 9680 9658 9664 9705 9707
subst 9663 9665 9612 9679 9708
refl 9660
law 9710
subst 9662 9659 9612 9709 9711
+ 1 9470
= 9471 9713
+ 1857 9659
refl 9715
law 9716
subst 9714 1857 1532 9543 9717
subst 9479 9660 9613 9712 9718
subst 9479 9613 9482 9657 9719
subst 9479 9482 9483 9610 9720
subst 9473 128 17 9478 9721
subst 9462 5256 142 9468 9722
mp 9458 9459 9723
intro 9724
mp 9455 1113 9725
intro 9726
gen 9727
mp 131 1113 9728
intro 9729
dne 9730
mp 9451 1113 9731
intro 9732
gen 9733
mp 146 1113 9734
intro 9735
dne 9736
intro 9737
intro 9738
gen 9739
gen 9740
gen 9741
gen 9742
mp 173 9447 9743
intro 9744
+ 710 127
+ 9746 1
= 9747 148
imp 9748 89
all 9749
imp 9750 89
+ 991 142
+ 9752 1
= 9753 9746
imp 9754 89
all 9755
imp 9756 89
+ 9746 8
= 9758 148
spec 9755 8 1113
+ 9752 18
= 9761 4756
+ 9463 1
= 9761 9763
= 9761 1
+ 127 710
+ 5 9766
+ 1 9767
+ 5256 128
+ 9463 5104
= 1 9770
= 9770 1
+ 9487 4756
+ 9489 8736
= 9774 1
+ 1 9766
+ 5 9776
spec 32 9766 9389
+ 710 4756
+ 5 9779
+ 991 8736
+ 17 9781
= 9782 25
= 9781 1
+ 1 9746
+ 5 9752
= 9786 8
spec 4828 127 4829
refl 9785
law 9789
subst 9787 9746 9766 9788 9790
+ 1537 8
+ 5 4957
= 9792 9793
all 9794
spec 34 710 1113
spec 9795 1 9796
spec 4712 127 9797
subst 9784 9785 9776 9791 9798
refl 9780
law 9800
subst 9783 9779 9776 9799 9801
+ 9489 1
+ 17 3170
= 9803 9804
spec 9400 710 9401
spec 9805 4756 9806
subst 9775 9780 9777 9802 9807
subst 9775 9777 9768 9778 9808
+ 9487 128
+ 9489 5104
= 9811 9803
refl 9810
law 9813
subst 9812 128 4756 8822 9814
+ 1 5104
= 9770 9816
refl 9769
law 9818
subst 9817 5256 9487 9604 9819
subst 9772 9810 9773 9815 9820
subst 9772 9773 9768 9809 9821
subst 9771 9769 9768 9822 9819
+ 9766 13
+ 142 991
+ 9825 5180
= 9826 1
+ 1 9487
+ 127 9828
+ 5 9489
+ 142 9830
= 9831 1
+ 127 9487
+ 1 9833
+ 142 9489
+ 5 9835
= 9836 8
+ 142 25
= 9838 9397
spec 8884 5 8885
spec 9839 710 9840
refl 9834
law 9842
subst 9837 9833 9767 9841 9843
spec 8880 9487 8886
subst 9832 9834 9768 9844 9845
+ 710 13
+ 127 9847
+ 991 5180
+ 142 9849
= 9850 143
= 9849 1
+ 1 5256
+ 5 9463
= 9854 8
refl 9853
law 9856
subst 9855 5256 9487 9604 9857
spec 4712 5 9797
subst 9852 9853 9828 9858 9859
refl 9848
law 9861
subst 9851 9847 9828 9860 9862
+ 9825 1
+ 142 3170
= 9864 9865
= 5257 8881
all 9867
spec 23 127 1113
spec 9868 710 9869
spec 9866 13 9870
subst 9827 9848 9829 9863 9871
subst 9827 9829 9768 9846 9872
+ 9766 8
+ 9825 18
= 9875 9864
refl 9874
law 9877
subst 9876 8 13 5206 9878
+ 1 18
= 9761 9880
refl 9758
law 9882
subst 9881 9746 9766 9788 9883
subst 9765 9874 9824 9879 9884
subst 9765 9824 9768 9873 9885
subst 9765 9768 9769 9823 9886
subst 9764 128 17 9478 9887
subst 9762 5256 142 9468 9888
mp 9759 9760 9889
intro 9890
mp 9757 1113 9891
intro 9892
gen 9893
mp 131 1113 9894
intro 9895
dne 9896
mp 9751 1113 9897
intro 9898
gen 9899
mp 146 1113 9900
intro 9901
dne 9902
intro 9903
intro 9904
gen 9905
gen 9906
gen 9907
gen 9908
mp 160 9745 9909
intro 9910
= 8878 17
spec 3167 8 1113
+ 710 18
= 9914 1
= 9914 13
= 1 9371
refl 5104
law 9918
subst 9917 5104 127 1113 9919
refl 127
law 9921
subst 2542 127 5104 9920 9922
+ 1 8736
+ 9371 5
= 1 9925
= 9925 1
+ 17 710
+ 9928 5
= 9929 1
+ 5 3302
spec 32 142 9389
+ 17 5256
= 9933 25
spec 4464 1 4465
refl 8879
law 9936
subst 9934 143 3302 9935 9937
+ 9928 1
+ 17 3165
= 9939 9940
spec 9400 142 9401
spec 9941 1 9942
subst 9930 8879 9931 9938 9943
subst 9930 9931 9924 9932 9944
= 9925 13
spec 4464 5 4465
refl 5245
law 9948
subst 9946 5104 8736 9947 9949
subst 9927 9421 9924 9945 9950
subst 9926 5245 9924 9951 9949
+ 142 13
+ 710 5180
= 9954 1
+ 5 9371
= 9956 8
refl 9816
law 9958
subst 9957 5104 8736 9947 9959
spec 4713 1 4714
spec 8883 5 9961
subst 9955 9816 9924 9960 9962
= 9914 3165
refl 8878
law 9965
subst 9964 8 13 5206 9966
subst 9915 9953 9924 9963 9967
subst 9915 9924 5245 9952 9968
subst 9916 5104 127 9923 9969
subst 9915 128 17 9478 9970
mp 9912 9913 9971
intro 9972
mp 3169 1113 9973
intro 9974
gen 9975
mp 131 1113 9976
intro 9977
dne 9978
mp 8423 1113 9979
intro 9980
gen 9981
mp 131 1113 9982
intro 9983
dne 9984
intro 9985
intro 9986
gen 9987
gen 9988
gen 9989
mp 141 9911 9990
intro 9991
= 4256 1
spec 121 0 1113
= 8578 1
subst 9995 5 1 1113 4258
mp 9993 9994 9996
intro 9997
intro 9998
gen 9999
gen 10000
mp 126 9992 10001
intro 10002
= 6494 208
spec 115 51 1113
= 1 6
subst 10006 208 298 7388 9164
subst 7365 298 208 10007 7362
mp 10004 10005 10008
intro 10009
gen 10010
mp 118 10003 10011
intro 10012
spec 110 1 1113
mp 3 10014 2843
intro 10015
gen 10016
mp 113 10013 10017
intro 10018
= 6381 1
spec 105 0 1113
mp 10020 10021 7370
intro 10022
gen 10023
mp 108 10019 10024
intro 10025
* 1 0
= 10027 0
spec 100 0 1113
mul0 1
law 10030
mp 10028 10029 10031
intro 10032
gen 10033
mp 103 10026 10034
intro 10035
spec 95 1 1113
mp 56 10037 7381
intro 10038
gen 10039
mp 98 10036 10040
intro 10041
spec 90 51 1113
mp 53 10043 8026
intro 10044
gen 10045
mp 93 10042 10046
intro 10047
* 69 208
* 17 236
= 10049 10050
imp 84 10051
all 10052
* 59 0
* 5 10027
= 10054 10055
ind 84
* 69 0
= 10058 1
= 2621 70
= 1 3808
refl 10027
law 10062
subst 10061 10027 0 10031 10063
refl 3808
law 10065
subst 10060 0 10027 10064 10066
= 1 2621
mul0 5
law 10069
subst 10068 3808 0 10070 10066
subst 2232 3808 10055 10067 10071
mul0 59
law 10073
subst 10059 0 10055 10072 10074
mp 10056 10057 10075
* 813 6
= 10077 1
+ 82 69
* 813 5
+ 10080 813
= 10081 1
+ 83 69
* 127 69
+ 10084 813
= 10085 1
+ 59 5
* 17 10087
+ 69 17
* 127 10089
= 10090 330
= 1 8710
mulS 5 1
law 10093
refl 236
law 10095
subst 10092 236 10087 10094 10096
refl 10088
law 10098
subst 10091 10087 236 10097 10099
= 1 10090
* 127 602
+ 10084 330
= 10102 10103
* 142 8
+ 744 746
= 10105 10106
all 10107
spec 74 17 1113
spec 10108 59 10109
spec 10104 5 10110
subst 10101 10088 10083 10111 10099
subst 10086 10088 10050 10100 10112
+ 1 813
= 10081 10114
refl 10079
law 10116
subst 10115 82 83 1113 10117
subst 10082 10083 10050 10113 10118
mulS 69 1
law 10120
subst 10078 10079 10050 10119 10121
intro 10122
gen 10123
mp 10053 10076 10124
gen 10125
gen 10126
mp 87 10048 10127
intro 10128
* 5216 5
= 10130 1
* 1 18
* 5 5216
= 10133 1
+ 1427 64
+ 1576 1311
= 10136 1
+ 70 64
+ 163 1311
= 10139 2581
spec 66 1 1113
spec 65 5 10141
refl 10138
law 10143
subst 10140 64 59 10142 10144
= 10136 8797
spec 65 17 10141
refl 10135
law 10148
subst 10146 1427 70 10147 10149
subst 10137 10138 77 10145 10150
* 5 128
+ 1576 59
= 10152 10153
spec 73 17 8033
spec 10154 5 10155
subst 10134 10135 77 10151 10156
* 5216 1
* 1 5216
= 10158 10159
spec 66 18 1113
spec 10160 1 10161
subst 10131 10132 77 10157 10162
gen 10163
gen 10164
gen 10165
mp 81 10129 10166
intro 10167
* 17 8941
+ 69 235
= 10169 10170
imp 72 10171
all 10172
* 5 6381
+ 59 3808
= 10174 10175
ind 72
* 17 4256
= 10178 1
= 69 1
+ 59 0
+ 69 0
= 10182 602
refl 10181
law 10184
subst 10183 0 3808 10071 10185
= 1 10182
add0 59
law 10188
subst 10187 10181 59 10189 10185
subst 10180 10181 10175 10186 10190
= 10178 70
refl 10174
law 10193
subst 10192 6381 1 7370 10194
subst 10179 59 10175 10191 10195
mp 10176 10177 10196
* 127 8956
= 10198 1
* 17 9
* 127 8954
= 10201 1
+ 68 17
* 127 18
+ 10204 127
= 10205 1
+ 71 17
+ 813 163
+ 10208 127
= 10209 1
+ 70 17
+ 69 10211
+ 163 127
+ 813 10213
= 10214 814
mulS 17 1
law 10216
subst 8627 235 10211 10217 8629
refl 10212
law 10219
subst 10215 10211 235 10218 10220
+ 10208 1
+ 813 2581
= 10222 10223
+ 2901 1
+ 865 8
= 10225 10226
all 10227
spec 23 69 1113
spec 10228 70 10229
spec 10224 17 10230
subst 10210 10212 10170 10221 10231
= 10205 4756
refl 10203
law 10234
subst 10233 68 71 1113 10235
subst 10206 10207 10170 10232 10236
mulS 17 8
law 10238
subst 10202 10203 10170 10237 10239
= 10198 330
refl 10169
law 10242
subst 10241 8941 9 8959 10243
subst 10199 10200 10170 10240 10244
intro 10245
gen 10246
mp 10173 10197 10247
gen 10248
gen 10249
mp 75 10168 10250
intro 10251
* 208 5
= 236 10253
imp 65 10254
all 10255
= 10027 48
ind 65
= 3808 1
subst 8474 48 0 8473 8476
subst 10259 0 48 10260 10031
mp 10257 10258 10261
= 8710 1
= 10089 1
+ 64 5
* 6 17
= 1 10266
spec 62 1 1113
spec 61 5 10268
refl 10253
law 10270
subst 10267 10253 10265 10269 10271
= 10089 42
refl 10087
law 10274
subst 10273 59 64 1113 10275
subst 10264 10265 10253 10272 10276
subst 10263 10087 10253 10277 10094
intro 10278
gen 10279
mp 10256 10262 10280
gen 10281
mp 67 10252 10282
intro 10283
* 6 208
+ 236 208
= 10285 10286
imp 61 10287
all 10288
+ 10027 0
= 5873 10290
ind 61
= 5877 1
+ 3808 0
= 1 10294
add0 10027
law 10296
refl 10290
law 10298
subst 10295 10290 10027 10297 10299
subst 2232 10027 10290 10300 10064
subst 10293 0 10290 10301 5881
mp 10291 10292 10302
* 183 6
= 10304 1
+ 3200 183
= 10306 1
+ 60 6
+ 69 5
+ 10309 183
= 10310 1
+ 60 5
s 10312
+ 10309 17
s 10314
= 10315 1
+ 10087 1
s 10317
+ 10089 5
s 10319
= 10320 1
+ 10087 208
+ 10089 6
= 10323 9189
refl 10322
law 10325
subst 10324 10087 236 10097 10326
= 1 10323
addS 10087 1
law 10329
subst 10328 10322 10318 10330 10326
subst 10321 10322 10286 10327 10331
= 10315 208
+ 10309 1
+ 602 5
= 10334 10335
+ 2834 1
+ 814 5
= 10337 10338
all 10339
spec 29 59 1113
spec 10340 1 10341
spec 10336 5 10342
refl 10313
law 10344
subst 10333 10312 10317 10343 10345
subst 10316 10318 10286 10332 10346
addS 60 5
law 10348
subst 10311 10313 10286 10347 10349
= 10306 9193
subst 10351 58 60 1113 6010
subst 10307 10308 10286 10350 10352
mulS 6 1
law 10354
subst 10305 6008 10286 10353 10355
intro 10356
gen 10357
mp 10289 10303 10358
gen 10359
mp 63 10284 10360
intro 10361
* 51 208
= 10363 208
imp 56 10364
all 10365
* 51 0
= 10367 0
ind 56
mul0 51
law 10370
mp 10368 10369 10371
* 51 6
= 10373 1
+ 55 51
+ 6437 51
= 10376 1
+ 55 0
s 10378
+ 6437 0
s 10380
= 10381 1
subst 7380 55 1 1113 7383
= 10381 208
add0 55
law 10385
refl 10379
law 10387
subst 10384 10378 55 10386 10388
subst 10382 7351 208 10383 10389
addS 55 0
law 10391
subst 10377 10379 208 10390 10392
mulS 51 1
law 10394
subst 10374 10375 208 10393 10395
intro 10396
gen 10397
mp 10366 10372 10398
mp 57 10362 10399
intro 10400
= 8022 1
+ 10027 1
+ 3808 5
= 10404 1
= 10404 13
refl 10403
law 10407
subst 10406 10027 0 10031 10408
subst 10405 2 1 2843 10409
mulS 1 0
law 10411
subst 10402 10403 1 10410 10412
gen 10413
mp 54 10401 10414
intro 10415
* 0 208
= 10417 0
imp 49 10418
all 10419
= 344 0
ind 49
mp 10421 10422 8191
* 0 6
= 10424 1
+ 48 0
+ 2846 0
= 10427 1
add0 48
law 10429
subst 10428 48 0 1113 10430
mulS 0 1
law 10432
subst 10425 10426 0 10431 10433
intro 10434
gen 10435
mp 10420 10423 10436
mp 50 10416 10437
intro 10438
= 128 25
imp 10440 8636
= 143 8
imp 10442 2920
all 10443
spec 40 17 1113
spec 10444 5 10445
spec 10441 1 10446
= 150 1
= 4721 1
spec 14 5 7361
subst 10449 13 8 10450 1113
subst 10448 42 8 10451 4759
mp 36 10447 10452
intro 10453
gen 10454
gen 10455
gen 10456
mp 47 10439 10457
intro 10458
+ 17 208
= 10460 8941
imp 10461 37
imp 38 10462
all 10463
= 4256 6381
imp 10465 119
ind 38
subst 9995 6381 1 7370 1113
subst 881 4256 1 10468 9207
intro 10469
mp 10466 10467 10470
= 9270 9
inj 25 8
law 10473
+ 127 6
= 10475 1
subst 10476 8941 9 8959 1113
= 1 10475
addS 17 1
law 10479
refl 10460
law 10481
subst 10478 10460 9270 10480 10482
subst 9273 10460 9 10477 10483
mp 10472 10474 10484
mp 36 1113 10485
intro 10486
intro 10487
gen 10488
mp 10464 10471 10489
gen 10490
gen 10491
mp 41 10459 10492
intro 10493
+ 127 18
= 10495 1
+ 5216 5
= 10497 1
+ 5180 1
+ 5311 1
+ 17 128
= 10500 10501
spec 9400 17 9401
spec 10502 1 10503
= 10497 13
spec 4757 5 4758
refl 19
law 10507
subst 10505 18 5180 10506 10508
subst 10498 10499 31 10504 10509
= 1 10497
+ 5216 1
+ 127 25
= 10512 10513
= 5245 8878
all 10515
spec 23 17 1113
spec 10516 5 10517
spec 10514 1 10518
subst 10511 19 20 10519 10508
subst 10496 19 31 10510 10520
gen 10521
gen 10522
gen 10523
mp 35 10494 10524
intro 10525
+ 17 13
+ 150 17
= 1 10528
spec 10516 1 10517
spec 9399 5 10530
refl 26
law 10532
subst 10529 26 10527 10531 10533
= 10495 128
refl 20
law 10536
subst 10535 8 13 5206 10537
subst 10496 10527 26 10534 10538
subst 10498 20 26 10539 10519
gen 10540
gen 10541
gen 10542
mp 30 10526 10543
intro 10544
+ 18 208
+ 17 8941
= 10546 10547
imp 21 10548
all 10549
+ 8 0
+ 5 6381
= 10551 10552
ind 21
+ 18 0
= 10555 1
= 18 25
= 1 4256
refl 6381
law 10559
subst 10558 6381 1 7370 10560
refl 8
law 10562
subst 10557 1 6381 10561 10563
add0 8
law 10565
subst 10556 8 10552 10564 10566
mp 10553 10554 10567
+ 5216 6
= 10569 1
s 19
s 10497
= 10572 1
s 20
s 10495
= 10575 1
+ 17 9
+ 127 8954
= 10578 128
refl 10577
law 10580
subst 10579 9 8941 8962 10581
= 1 10578
addS 17 8
law 10584
subst 10583 10577 10574 10585 10581
subst 10576 10577 10547 10582 10586
= 10572 208
refl 10571
law 10589
subst 10588 19 20 1113 10590
subst 10573 10574 10547 10587 10591
addS 18 1
law 10593
subst 10570 10571 10547 10592 10594
intro 10595
gen 10596
mp 10550 10568 10597
gen 10598
gen 10599
mp 24 10545 10600
intro 10601
+ 208 5
= 8941 10603
imp 14 10604
all 10605
= 6381 2
ind 14
= 1 5246
refl 2
law 10610
subst 10609 2 1 2843 10611
subst 9993 1 2 10612 7370
mp 10607 10608 10613
s 13
+ 6 17
= 1 10616
spec 11 1 1113
spec 10 5 10618
refl 10603
law 10620
subst 10617 10603 10615 10619 10621
= 8954 208
refl 9
law 10624
subst 10623 8 13 1113 10625
subst 8955 10615 10603 10622 10626
subst 9201 9 10603 10627 8959
intro 10628
gen 10629
mp 10606 10614 10630
gen 10631
mp 16 10602 10632
intro 10633
+ 6 208
s 8941
= 10635 10636
imp 10 10637
all 10638
+ 208 0
= 10640 7366
ind 10
+ 6 0
= 10643 1
subst 9142 1 6381 10561 9164
add0 208
law 10646
subst 10644 208 7366 10645 10647
mp 10641 10642 10648
+ 183 6
= 10650 1
s 7
s 9202
= 10653 1
s 9
s 8954
= 10656 208
refl 10655
law 10658
subst 10657 9 8941 8962 10659
= 10653 208
refl 10652
law 10662
subst 10661 7 9 1113 10663
subst 10654 10655 10636 10660 10664
addS 6 1
law 10666
subst 10651 10652 10636 10665 10667
intro 10668
gen 10669
mp 10639 10649 10670
gen 10671
mp 12 10634 10672
intro 10673
+ 0 208
= 10675 208
imp 3 10676
all 10677
= 8186 0
ind 3
mp 10679 10680 8188
+ 0 6
= 10682 1
s 2
s 5246
= 10685 208
refl 10684
law 10687
subst 10686 2 1 1113 10688
addS 0 1
law 10690
subst 10683 10684 208 10689 10691
intro 10692
gen 10693
mp 10678 10681 10694
mp 4 10674 10695"
run_cmd CoprimeKernelMetaPA.Checked.install ``target ``certificate `CoprimeProductReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ CoprimeKernelPA.Derives .pa [] target :=
  (CoprimeKernelPA.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : CoprimeKernelPA.Env) : CoprimeKernelPA.Holds ρ target :=
  CoprimeKernelPA.accept_sound verified ρ
theorem paConsistent : ¬ CoprimeKernelPA.Derives .pa [] .bot := CoprimeKernelPA.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 * n2)) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → False)) → False) :=
  CoprimeKernelPA.export_negative verified CoprimeKernelPA.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 * n2))) → (n3 = (Nat.succ 0)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))))))))) :=
  CoprimeKernelPA.export_correct verified CoprimeKernelPA.emptyEnv em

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
end CoprimeProductReplay
