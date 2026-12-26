-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact PartDvdReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PartDvdKernelPA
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

end PartDvdKernelPA



namespace PartDvdKernelPA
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

end PartDvdKernelPA



namespace PartDvdKernelPA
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

end PartDvdKernelPA



namespace PartDvdKernelPA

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

end PartDvdKernelPA



namespace PartDvdKernelPA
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

end PartDvdKernelPA



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PartDvdKernelPA.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PartDvdKernelPA.Term.var
  | "z" => some ``PartDvdKernelPA.Term.zero
  | "s" => some ``PartDvdKernelPA.Term.succ
  | "+" => some ``PartDvdKernelPA.Term.add
  | "*" => some ``PartDvdKernelPA.Term.mul
  | "bot" => some ``PartDvdKernelPA.Form.bot
  | "=" => some ``PartDvdKernelPA.Form.eq
  | "in" => some ``PartDvdKernelPA.Form.mem
  | "imp" => some ``PartDvdKernelPA.Form.imp
  | "all" => some ``PartDvdKernelPA.Form.allN
  | "allS" => some ``PartDvdKernelPA.Form.allS
  | "refl" => some ``PartDvdKernelPA.Law.refl
  | "inj" => some ``PartDvdKernelPA.Law.injective
  | "nz" => some ``PartDvdKernelPA.Law.nonzero
  | "add0" => some ``PartDvdKernelPA.Law.addZero
  | "addS" => some ``PartDvdKernelPA.Law.addSucc
  | "mul0" => some ``PartDvdKernelPA.Law.mulZero
  | "mulS" => some ``PartDvdKernelPA.Law.mulSucc
  | "?" => some ``PartDvdKernelPA.Proof.hole
  | "hyp" => some ``PartDvdKernelPA.Proof.hyp
  | "law" => some ``PartDvdKernelPA.Proof.law
  | "intro" => some ``PartDvdKernelPA.Proof.intro
  | "mp" => some ``PartDvdKernelPA.Proof.app
  | "dne" => some ``PartDvdKernelPA.Proof.dne
  | "gen" => some ``PartDvdKernelPA.Proof.genN
  | "genS" => some ``PartDvdKernelPA.Proof.genS
  | "spec" => some ``PartDvdKernelPA.Proof.specN
  | "specS" => some ``PartDvdKernelPA.Proof.specS
  | "subst" => some ``PartDvdKernelPA.Proof.subst
  | "ind" => some ``PartDvdKernelPA.Proof.ind
  | "comp" => some ``PartDvdKernelPA.Proof.comp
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

elab "part_dvd_table% " table:str : term => readTable constructorName table.getString

end PartDvdKernelPA.Export



namespace PartDvdKernelMetaPA.Direct
open PartDvdKernelPA Lean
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
  | term (t : PartDvdKernelPA.Term)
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

def termM : PartDvdKernelPA.Term → M Expr
  | .var n => do aM ``PartDvdKernelPA.Term.var #[← natM n]
  | .zero => cM ``PartDvdKernelPA.Term.zero
  | .succ x => do aM ``PartDvdKernelPA.Term.succ #[← termM x]
  | .add x y => do aM ``PartDvdKernelPA.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PartDvdKernelPA.Term.mul #[← termM x,← termM y]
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

end PartDvdKernelMetaPA.Direct

open PartDvdKernelPA Lean
namespace PartDvdKernelMetaPA.Checked
open PartDvdKernelMetaPA.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PartDvdKernelPA.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : PartDvdKernelPA.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PartDvdKernelPA.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PartDvdKernelMetaPA.Checked

namespace PartDvdKernelMetaPA.Checked
open PartDvdKernelPA Lean Direct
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
end PartDvdKernelMetaPA.Checked



namespace PartDvdReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PartDvdKernelPA.Form :=
  part_dvd_table% "v n1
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
* 9 1
= 20 0
imp 21 5
all 22
imp 23 5
v n2
* 25 1
= 26 0
imp 27 5
all 28
imp 29 5
* 9 25
* 31 1
= 32 0
imp 33 5
all 34
imp 35 5
imp 30 36
imp 24 37
imp 19 38
all 39
all 40
all 41"
noncomputable def certificate : PartDvdKernelPA.Proof :=
  part_dvd_table% "z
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
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
hyp
* 594 1
= 814 17
imp 815 89
all 816
imp 817 89
= 469 5
imp 819 89
all 820
* 5 122
= 469 822
imp 823 89
all 824
imp 825 89
imp 821 89
imp 826 827
imp 827 826
imp 829 89
imp 828 830
imp 372 765
imp 507 832
all 833
imp 507 765
imp 249 835
all 836
imp 748 249
imp 249 748
imp 839 89
imp 838 840
imp 841 89
imp 837 842
spec 811 1 813
spec 810 17 844
spec 843 122 845
mp 834 846 813
mp 828 813 813
intro 848
intro 849
mp 831 847 850
intro 851
dne 852
= 436 5
imp 854 89
all 855
imp 856 89
* 1 17
* 1 122
= 316 859
spec 66 17 813
spec 860 1 861
= 1 158
refl 70
law 864
subst 863 70 5 813 865
subst 610 70 858 862 866
subst 857 5 858 867 813
mp 826 853 868
* 433 137
* 870 1
= 871 122
imp 872 89
all 873
imp 874 89
spec 873 1 813
* 870 5
= 877 1
* 122 469
* 137 434
= 880 1
= 880 469
refl 879
law 883
subst 882 469 5 813 884
subst 881 158 17 813 885
* 122 137
* 1 887
= 1 880
* 1 137
* 122 890
* 5 433
* 137 892
= 893 1
* 859 137
* 5 137
* 896 1
* 5 469
= 897 898
spec 86 1 813
spec 85 122 900
spec 899 137 901
* 316 137
* 467 433
* 1 433
= 904 905
= 469 890
spec 66 122 813
spec 907 1 908
refl 903
law 910
subst 906 316 859 909 911
= 1 904
* 467 1
* 137 59
= 914 915
* 434 1
* 433 59
= 917 918
all 919
spec 86 122 813
spec 920 1 921
spec 916 137 922
subst 913 903 891 923 911
subst 894 903 895 912 924
subst 894 895 888 902 925
= 436 905
spec 66 137 813
spec 927 1 928
subst 882 469 890 929 884
subst 881 891 888 926 930
subst 889 879 888 931 884
* 887 1
* 137 433
* 934 5
= 935 1
* 934 1
* 137 436
= 937 938
spec 920 137 921
spec 939 1 940
subst 936 879 891 930 941
subst 936 891 888 926 942
= 877 64
spec 927 122 928
refl 814
law 946
subst 944 594 887 945 947
subst 878 933 888 943 948
subst 878 888 879 932 949
subst 878 879 17 886 950
mp 815 876 951
intro 952
mp 875 813 953
intro 954
gen 955
mp 821 869 956
intro 957
dne 958
mp 818 813 959
intro 960
gen 961
mp 428 813 962
intro 963
dne 964
intro 965
intro 966
intro 967
gen 968
gen 969
gen 970
intro 971
* 17 51
spec 53 17 813
= 59 158
imp 975 89
all 976
imp 977 89
imp 368 776
imp 249 979
all 980
imp 981 89
imp 772 982
imp 983 89
imp 984 89
imp 97 985
imp 986 89
= 55 122
imp 988 89
all 989
imp 990 89
imp 372 776
imp 368 992
all 993
imp 994 89
imp 991 995
imp 996 89
imp 997 89
imp 772 998
imp 999 89
= 59 156
imp 1001 89
all 1002
imp 1003 89
= 59 594
imp 1005 89
all 1006
imp 1007 89
* 137 51
= 59 1009
imp 1010 89
all 1011
imp 1012 89
imp 1008 1013
imp 1004 1014
imp 1000 1015
= 55 137
imp 1017 89
all 1018
imp 1019 89
imp 507 776
imp 372 1021
all 1022
imp 1023 89
imp 1020 1024
imp 1025 89
imp 1026 89
imp 991 1027
imp 1028 89
= 59 973
imp 1030 89
all 1031
imp 1032 89
imp 748 1033
imp 753 1034
imp 1029 1035
all 1036
imp 729 372
imp 507 1038
all 1039
imp 1040 89
imp 720 1041
imp 1042 89
imp 1043 89
imp 724 1044
imp 1045 89
imp 743 753
imp 748 1047
imp 1046 1048
all 1049
all 1050
spec 760 1 813
spec 759 5 1052
spec 1051 51 1053
spec 1037 17 1054
spec 1016 1 1055
spec 787 1 813
spec 786 5 1057
mp 799 1058 813
mp 987 1056 1059
= 858 70
spec 976 17 813
subst 863 70 858 862 865
mp 1061 1062 1063
intro 1064
mp 978 1060 1065
mp 803 1066 813
subst 429 973 17 974 1067
intro 1068
mp 804 813 1069
= 70 137
imp 1071 89
all 1072
imp 1073 89
= 70 467
imp 1075 89
all 1076
imp 1077 89
imp 1074 1078
spec 795 1 813
spec 794 17 1080
spec 1079 5 1081
mp 368 1082 813
intro 1083
mp 805 1070 1084
intro 1085
intro 1086
gen 1087
gen 1088
gen 1089
mp 812 972 1090
intro 1091
= 469 536
imp 1093 89
all 1094
imp 1095 89
* 122 64
= 1097 69
spec 1094 64 813
* 5 17
* 137 1100
= 1101 1
* 316 5
* 467 17
= 1104 858
refl 1103
law 1106
subst 1105 316 17 813 1107
= 1 1104
spec 916 5 922
subst 1109 1103 1097 1110 1107
subst 1102 1103 69 1108 1111
mp 1098 1099 1112
intro 1113
mp 1096 813 1114
intro 1115
gen 1116
mp 397 813 1117
intro 1118
dne 1119
intro 1120
gen 1121
gen 1122
gen 1123
mp 796 1092 1124
intro 1125
spec 97 5 813
mp 772 813 1127
spec 97 1 813
mp 97 813 1129
spec 763 1 813
spec 762 51 1131
imp 372 797
spec 1133 1 813
mp 368 1134 813
mp 249 1135 813
mp 765 1132 1136
intro 1137
intro 1138
gen 1139
mp 779 1130 1140
intro 1141
mp 782 1128 1142
intro 1143
intro 1144
gen 1145
gen 1146
mp 788 1126 1147
intro 1148
spec 92 5 813
subst 406 5 1 813 1150
intro 1151
gen 1152
gen 1153
mp 764 1149 1154
intro 1155
imp 334 89
* 122 725
= 59 1158
imp 1159 89
all 1160
imp 1161 89
* 122 433
= 59 1163
imp 1164 89
all 1165
imp 1166 89
v n7
* 137 1168
= 59 1169
imp 1170 89
all 1171
imp 1172 89
* 137 725
= 59 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 249
imp 1173 1179
all 1180
imp 1181 89
imp 1167 1182
imp 1183 89
imp 1184 89
imp 1162 1185
imp 1186 89
imp 1187 89
all 1188
v n8
* 433 1190
= 59 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 373
all 1196
imp 1197 89
imp 249 1198
imp 1199 89
imp 1200 89
imp 1173 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
spec 695 896 813
spec 1206 822 1207
= 70 887
imp 1209 89
all 1210
imp 1211 89
= 316 1163
imp 1213 89
all 1214
imp 1215 89
= 316 1158
imp 1217 89
all 1218
imp 1219 89
mp 1184 813 813
intro 1221
intro 1222
mp 1186 813 1223
intro 1224
dne 1225
mp 1181 813 813
intro 1227
intro 1228
mp 1183 1226 1229
intro 1230
dne 1231
spec 1180 17 1232
= 739 739
spec 1218 433 813
refl 739
law 1236
mp 1234 1235 1237
intro 1238
mp 1220 1233 1239
= 744 744
spec 1214 137 813
refl 744
law 1243
mp 1241 1242 1244
intro 1245
mp 1216 1240 1246
= 316 934
imp 1248 89
all 1249
imp 1250 89
= 70 934
imp 1252 89
all 1253
imp 1254 89
imp 406 827
imp 494 1256
= 436 17
imp 1258 89
all 1259
imp 1260 89
imp 429 857
imp 1261 1262
all 1263
spec 700 17 813
spec 1264 5 1265
spec 1257 887 1266
= 316 1174
imp 1268 89
all 1269
imp 1270 89
= 316 1169
imp 1272 89
all 1273
imp 1274 89
* 433 1168
= 59 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 368
imp 1195 1281
= 70 1174
imp 1283 89
all 1284
imp 1285 89
all 1282
imp 1287 89
imp 1286 1288
= 70 1169
imp 1290 89
all 1291
imp 1292 89
imp 1289 89
imp 1294 89
imp 1293 1295
mp 1294 813 813
intro 1297
intro 1298
mp 1296 813 1299
intro 1300
dne 1301
mp 1287 813 813
intro 1303
intro 1304
mp 1289 1302 1305
intro 1306
dne 1307
spec 1282 17 1308
mp 1275 1309 813
mp 1271 1310 813
mp 398 1267 1311
* 433 725
= 59 1313
imp 1314 89
all 1315
imp 1316 89
* 433 17
* 1318 1
= 1319 434
imp 1320 89
all 1321
imp 1322 89
imp 429 1323
* 725 17
* 1325 1
* 725 5
= 1326 1327
imp 1328 89
all 1329
imp 1330 89
imp 429 1331
all 1332
spec 709 122 813
spec 1333 1 1334
spec 1324 137 1335
= 59 1168
imp 1337 89
all 1338
imp 1339 89
= 59 1190
imp 1341 89
all 1342
imp 1343 89
imp 1340 729
imp 1344 1345
= 436 725
imp 1347 89
all 1348
imp 1349 89
all 1346
imp 1351 89
imp 1350 1352
= 436 1168
imp 1354 89
all 1355
imp 1356 89
imp 1353 89
imp 1358 89
imp 1357 1359
mp 1358 813 813
intro 1361
intro 1362
mp 1360 813 1363
intro 1364
dne 1365
mp 1351 813 813
intro 1367
intro 1368
mp 1353 1366 1369
intro 1370
dne 1371
spec 1346 1 1372
= 914 1169
imp 1374 89
all 1375
imp 1376 89
imp 647 89
= 137 0
imp 1379 89
imp 1323 429
imp 1380 1381
= 433 0
imp 1383 89
imp 1331 429
imp 1384 1385
all 1386
spec 715 122 813
spec 1387 1 1388
spec 1382 725 1389
mp 1378 1390 813
= 1 467
refl 316
law 1393
subst 1392 316 5 813 1394
mp 1293 813 813
intro 1396
intro 1397
mp 1296 813 1398
intro 1399
dne 1400
subst 1195 5 316 1395 1401
mp 1377 1391 1402
mp 1340 1373 1403
= 914 1174
imp 1405 89
all 1406
imp 1407 89
spec 1382 433 1389
mp 1378 1409 813
mp 1286 813 813
intro 1411
intro 1412
mp 1289 1302 1413
intro 1414
dne 1415
subst 1280 5 316 1395 1416
mp 1408 1410 1417
mp 729 1404 1418
mp 507 1336 1419
subst 1317 316 5 813 1420
mp 1255 1312 1421
mp 1251 813 1422
intro 1423
gen 1424
mp 405 1247 1425
intro 1426
dne 1427
mp 1212 813 1428
intro 1429
gen 1430
mp 1189 1208 1431
intro 1432
dne 1433
mp 753 813 1434
intro 1435
= 1 749
= 859 0
refl 5
law 1439
subst 335 5 0 813 1440
spec 49 17 813
subst 1438 0 5 1441 1442
refl 1100
law 1444
subst 1437 1100 0 1443 1445
spec 102 1 813
subst 429 0 1100 1446 1447
mp 753 813 1448
intro 1449
mp 1157 1436 1450
intro 1451
dne 1452
intro 1453
intro 1454
intro 1455
gen 1456
gen 1457
gen 1458
gen 1459
gen 1460
mp 761 1156 1461
intro 1462
spec 396 1 813
= 137 203
imp 1465 89
all 1466
spec 208 122 813
mp 1378 1468 813
= 158 17
* 158 203
= 1471 230
* 156 203
* 122 203
= 1473 1474
= 156 122
imp 1475 1476
* 433 122
* 1478 203
= 1479 231
= 1478 5
imp 1480 1481
all 1482
spec 239 158 813
spec 1483 17 1484
spec 1477 1 1485
* 156 1
= 1487 316
* 156 433
= 1489 1
* 594 5
* 870 17
= 1492 1
spec 927 17 928
subst 1493 156 744 1494 813
* 5 887
= 1 1492
* 887 5
* 934 17
= 1499 1
* 122 896
* 137 739
= 1502 1
* 822 137
* 744 1
* 17 469
= 1505 1506
* 158 1
* 122 59
= 1508 1509
all 1510
spec 86 5 813
spec 1511 122 1512
spec 1507 137 1513
* 158 137
= 1489 905
spec 907 5 908
refl 1515
law 1518
subst 1516 158 822 1517 1519
= 1 1489
* 137 70
= 1487 1522
spec 920 5 921
spec 1523 137 1524
subst 1521 1515 1501 1525 1519
subst 1503 1515 1504 1520 1526
subst 1503 1504 1496 1514 1527
* 122 467
* 137 1318
= 1530 469
spec 927 5 928
refl 1529
law 1533
subst 1531 467 896 1532 1534
spec 939 5 940
subst 1500 1529 1501 1535 1536
subst 1500 1501 1496 1528 1537
= 1492 858
refl 1491
law 1540
subst 1539 594 887 945 1541
subst 1493 1498 1496 1538 1542
subst 1497 1491 1496 1543 1541
subst 1490 1504 1496 1514 1520
subst 1490 1496 1491 1544 1545
subst 1490 1491 744 1495 1546
subst 1488 137 203 813 1547
mp 1472 1486 1548
mp 1470 813 1549
intro 1550
gen 1551
mp 1467 1469 1552
intro 1553
dne 1554
mp 426 1464 1555
intro 1556
mp 398 813 1557
intro 1558
gen 1559
mp 705 813 1560
intro 1561
dne 1562
intro 1563
intro 1564
gen 1565
gen 1566
gen 1567
mp 716 1463 1568
intro 1569
= 814 156
imp 1571 89
all 1572
imp 1573 89
spec 1572 1 813
= 1491 1
* 122 70
* 137 158
= 1578 469
refl 1577
law 1580
subst 1579 70 5 813 1581
* 1 749
= 1 1578
= 1578 1
* 122 858
* 137 822
= 1587 1
* 1 536
* 5 594
= 1590 59
spec 907 17 908
refl 1589
law 1593
subst 1591 536 749 1592 1594
* 859 17
spec 899 17 901
* 316 17
* 467 122
= 1599 859
refl 1598
law 1601
subst 1600 316 859 909 1602
= 1 1599
spec 916 17 922
subst 1604 1598 1586 1605 1602
subst 1588 1598 1596 1603 1606
subst 1588 1596 1589 1597 1607
subst 1588 1589 1583 1595 1608
subst 1579 70 858 862 1581
subst 1585 1586 1583 1609 1610
subst 1584 1577 1583 1611 1581
* 749 1
= 1498 1
* 17 859
= 1501 1
* 858 122
* 822 1
* 5 316
= 1618 1619
spec 85 17 900
spec 1620 122 1621
* 70 122
= 1515 890
refl 1623
law 1625
subst 1624 70 858 862 1626
= 1 1515
all 916
spec 86 17 813
spec 1629 1 1630
spec 1510 122 1631
subst 1628 1623 1615 1632 1626
subst 1616 1623 1617 1627 1633
subst 1616 1617 1583 1622 1634
* 17 316
= 1529 316
refl 1636
law 1638
subst 1637 316 859 909 1639
= 933 879
spec 1629 122 1630
spec 1641 1 1642
subst 1614 1636 1615 1640 1643
subst 1614 1615 1583 1635 1644
= 1491 64
refl 702
law 1647
subst 1646 536 749 1592 1648
subst 1576 1613 1583 1645 1649
subst 1576 1583 1577 1612 1650
subst 1576 1577 158 1582 1651
mp 703 1575 1652
intro 1653
mp 1574 813 1654
intro 1655
gen 1656
mp 428 813 1657
intro 1658
dne 1659
intro 1660
gen 1661
gen 1662
gen 1663
mp 710 1570 1664
intro 1665
= 469 17
imp 1667 89
all 1668
imp 1669 89
= 436 122
imp 1671 89
all 1672
imp 1673 89
= 915 17
spec 1672 59 813
* 433 69
= 1677 1
* 1318 5
= 1679 1
= 1679 64
refl 914
law 1682
subst 1681 467 122 813 1683
subst 1680 316 17 813 1684
= 1 1679
* 433 70
= 1319 1687
* 1327 1
* 725 59
= 1689 1690
all 1691
spec 86 137 813
spec 1692 5 1693
spec 1688 1 1694
subst 1686 914 915 1695 1683
subst 1678 914 17 1685 1696
mp 1675 1676 1697
intro 1698
mp 1674 813 1699
intro 1700
gen 1701
mp 397 813 1702
intro 1703
dne 1704
mp 1670 813 1705
intro 1706
gen 1707
mp 397 813 1708
intro 1709
dne 1710
intro 1711
intro 1712
gen 1713
gen 1714
gen 1715
mp 701 1666 1716
intro 1717
= 25 17
imp 1719 89
all 1720
imp 1721 89
= 123 122
imp 1723 89
all 1724
imp 1725 89
imp 507 373
all 1727
imp 1728 89
imp 249 1729
imp 1730 89
imp 1731 89
imp 372 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1726 1737
= 25 137
imp 1739 89
all 1740
imp 1741 89
imp 1742 690
all 1743
spec 693 5 813
spec 1744 5 1745
spec 1738 1 1746
spec 107 5 813
mp 1722 1747 1748
gen 1749
gen 1750
mp 696 1718 1751
intro 1752
= 25 272
imp 1754 89
all 1755
imp 1756 89
imp 1757 690
all 1758
all 1759
imp 693 1760
all 1761
= 25 0
imp 1763 89
all 1764
imp 1765 89
imp 1766 690
all 1767
all 1768
ind 693
imp 368 250
all 1771
imp 1772 89
imp 92 1773
imp 1774 89
imp 1775 89
imp 249 1776
imp 1777 89
spec 688 1 813
= 70 17
imp 1780 89
all 1781
imp 1782 89
imp 368 368
imp 249 1784
all 1785
imp 1786 89
imp 1783 1787
imp 1788 89
imp 1789 89
imp 429 1790
imp 1791 89
spec 244 5 813
mp 1766 1793 813
subst 335 5 0 1794 1440
spec 258 1 813
subst 1792 0 5 1795 1796
mp 1778 1779 1797
intro 1798
intro 1799
gen 1800
gen 1801
mp 1769 1770 1802
= 1 5
imp 309 1804
= 317 17
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 294 1810
imp 1811 89
imp 315 1812
imp 1813 89
imp 1805 1814
imp 1815 89
imp 1816 89
all 1817
spec 360 1 813
spec 359 5 1819
imp 677 89
all 1821
imp 1822 89
imp 524 89
all 1824
= 8 137
imp 1826 89
all 1827
imp 1828 89
= 25 433
imp 1830 89
all 1831
imp 1832 89
imp 1833 690
= 25 725
imp 1835 89
all 1836
imp 1837 89
imp 1838 690
all 1839
spec 1840 1 813
spec 1834 17 1841
= 7 567
imp 1843 89
all 1844
imp 1845 89
spec 363 1 813
spec 362 122 1847
= 123 567
imp 1849 89
all 1850
imp 1851 89
= 138 5
imp 1853 89
all 1854
imp 1855 89
imp 1856 196
imp 657 1857
= 589 17
imp 1859 89
all 1860
imp 1861 89
= 589 5
imp 1863 89
all 1864
imp 1865 89
imp 118 1866
imp 1862 1867
all 1868
spec 135 203 813
spec 1869 17 1870
spec 1858 272 1871
mp 1813 813 813
intro 1873
intro 1874
mp 1815 813 1875
intro 1876
dne 1877
= 0 17
imp 1879 89
= 2 122
imp 1881 89
all 1882
imp 1883 89
= 0 1
imp 1885 89
imp 1886 264
imp 112 1887
spec 220 0 813
spec 1888 17 1889
spec 112 17 813
mp 1884 1890 1891
refl 0
law 1893
subst 201 0 17 813 1894
mp 309 813 1895
intro 1896
mp 1880 1892 1897
mp 315 1878 1898
mp 294 813 813
intro 1900
intro 1901
mp 1811 1899 1902
intro 1903
dne 1904
mp 294 1872 1905
mp 1852 1906 813
mp 1846 1848 1907
mp 1829 1842 1908
imp 729 508
all 1910
imp 1911 89
imp 372 1912
imp 1913 89
imp 1914 89
imp 507 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
spec 1918 1 813
= 17 122
imp 1379 1922
= 260 433
imp 1924 89
all 1925
imp 1926 89
+ 436 122
= 1928 137
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 593 1933
imp 1934 89
imp 1927 1935
imp 1936 89
imp 1923 1937
imp 1938 89
imp 729 249
imp 372 1940
all 1941
imp 1942 89
imp 507 1943
imp 1944 89
imp 1945 89
imp 368 1946
imp 1947 89
imp 1948 1917
imp 1939 1949
= 5 137
imp 1383 1951
= 260 725
imp 1953 89
all 1954
imp 1955 89
= 179 725
imp 1957 89
all 1958
imp 1959 89
* 725 1
+ 1961 17
= 1962 433
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1960 1967
imp 1968 89
imp 1956 1969
imp 1970 89
imp 1952 1971
imp 1972 89
imp 1340 249
imp 368 1974
all 1975
imp 1976 89
imp 729 1977
imp 1978 89
imp 1979 89
imp 249 1980
imp 1981 89
imp 1340 1940
all 1983
imp 1984 89
imp 507 1985
imp 1986 89
imp 1987 89
imp 729 1988
imp 1989 89
imp 1982 1990
imp 1973 1991
all 1992
= 725 0
imp 1994 648
= 260 1168
imp 1996 89
all 1997
imp 1998 89
= 179 1168
imp 2000 89
all 2001
imp 2002 89
* 1168 1
+ 2004 17
= 2005 122
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2003 2010
imp 2011 89
imp 1999 2012
imp 2013 89
imp 1995 2014
imp 2015 89
imp 1344 249
imp 368 2017
all 2018
imp 2019 89
imp 1340 2020
imp 2021 89
imp 2022 89
imp 249 2023
imp 2024 89
imp 1344 382
all 2026
imp 2027 89
imp 368 2028
imp 2029 89
imp 2030 89
imp 1340 2031
imp 2032 89
imp 2025 2033
imp 2016 2034
all 2035
all 2036
spec 682 122 813
spec 2037 17 2038
spec 1993 5 2039
spec 1950 1 2040
mp 669 2041 813
mp 524 2042 813
mp 677 1921 2043
intro 2044
mp 1920 813 2045
intro 2046
gen 2047
mp 1825 1909 2048
intro 2049
dne 2050
mp 1823 813 2051
intro 2052
gen 2053
mp 1818 1820 2054
intro 2055
dne 2056
mp 690 813 2057
intro 2058
subst 1792 0 5 1441 1796
mp 1778 1779 2060
intro 2061
mp 690 813 2062
intro 2063
mp 1157 2059 2064
intro 2065
dne 2066
intro 2067
gen 2068
gen 2069
intro 2070
gen 2071
mp 1762 1803 2072
mp 694 1753 2073
intro 2074
imp 507 1940
all 2076
imp 2077 89
imp 507 2078
imp 2079 89
imp 2080 89
imp 372 2081
imp 2082 89
imp 2083 1917
imp 729 373
all 2085
imp 2086 89
imp 249 2087
imp 2088 89
imp 2089 89
imp 507 2090
imp 2091 89
imp 368 1940
all 2093
imp 2094 89
imp 507 2095
imp 2096 89
imp 2097 89
imp 249 2098
imp 2099 89
imp 2092 2100
all 2101
spec 393 17 813
spec 2102 122 2103
spec 2084 1 2104
+ 137 436
= 445 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
+ 137 1327
+ 433 1961
= 2114 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 1948 2083
imp 2122 2123
* 1168 5
+ 433 2125
+ 122 2004
= 2126 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 507 1974
all 2135
imp 2136 89
imp 729 2137
imp 2138 89
imp 2139 89
imp 372 2140
imp 2141 89
imp 2142 1982
imp 2134 2143
all 2144
* 1190 5
+ 137 2146
* 1190 1
+ 122 2148
= 2147 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 372 2017
all 2157
imp 2158 89
imp 1340 2159
imp 2160 89
imp 2161 89
imp 368 2162
imp 2163 89
imp 2164 2025
imp 2156 2165
all 2166
all 2167
spec 529 122 813
spec 2168 5 2169
spec 2145 17 2170
spec 2124 1 2171
imp 1379 310
+ 436 5
= 2174 137
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 603 2179
imp 2180 89
imp 1927 2181
imp 2182 89
imp 2173 2183
imp 2184 89
+ 17 1327
= 2186 2115
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2185 2193
= 1 137
imp 334 2195
= 345 433
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 344 2201
imp 2202 89
imp 340 2203
imp 2204 89
imp 2196 2205
imp 2206 89
+ 725 316
= 417 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2207 2215
all 2216
spec 645 17 813
spec 2217 122 2218
spec 2194 5 2219
mp 669 2220 813
mp 2113 2172 2221
mp 524 2222 813
mp 516 2105 2223
intro 2224
intro 2225
gen 2226
gen 2227
gen 2228
gen 2229
mp 683 2075 2230
intro 2231
imp 309 201
+ 158 1
= 2234 137
imp 2235 89
imp 535 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 315 2241
imp 2242 89
imp 2233 2243
imp 2244 89
imp 2245 89
all 2246
= 295 433
imp 2248 89
imp 294 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 340 2254
imp 2255 89
imp 554 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
spec 562 17 813
spec 2261 5 2262
+ 433 469
= 468 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
spec 2269 1 813
+ 5 70
* 17 0
+ 122 2274
= 2273 2275
spec 637 0 813
= 417 1
+ 158 17
= 2279 1
* 122 0
+ 137 2281
= 1 2282
= 2282 1
+ 122 0
add0 122
law 2286
= 2282 138
mul0 17
law 2289
refl 2275
law 2291
subst 2288 2274 0 2290 2292
subst 2284 2285 122 2287 2293
subst 2283 2275 122 2294 2292
= 5 122
imp 309 2296
= 179 122
imp 2298 89
all 2299
imp 2300 89
+ 316 17
= 2302 137
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2301 2307
imp 2308 89
imp 315 2309
imp 2310 89
imp 2297 2311
imp 2312 89
imp 647 334
= 157 433
imp 2315 89
imp 603 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 653 2321
imp 2322 89
imp 2314 2323
imp 2324 89
imp 647 2195
+ 469 5
= 2327 433
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 535 2332
imp 2333 89
imp 653 2334
imp 2335 89
imp 2326 2336
imp 2337 89
imp 2338 2235
imp 2325 2339
imp 1379 334
= 7 725
imp 2342 89
all 2343
imp 2344 89
+ 1318 1
= 2346 725
imp 2347 89
imp 2345 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 1927 2353
imp 2354 89
imp 2341 2355
imp 2356 89
= 1 433
imp 1379 2358
= 2174 725
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 603 2364
imp 2365 89
imp 1927 2366
imp 2367 89
imp 2359 2368
imp 2369 89
imp 2370 605
imp 2357 2371
all 2372
= 537 1168
imp 2374 89
imp 535 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 315 2380
imp 2381 89
imp 531 2382
imp 2383 89
= 1 725
imp 309 2385
= 317 1168
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 294 2391
imp 2392 89
imp 315 2393
imp 2394 89
imp 2386 2395
imp 2396 89
= 295 725
imp 2397 2398
imp 2384 2399
all 2400
all 2401
spec 633 122 813
spec 2402 17 2403
spec 2373 1 2404
spec 2340 5 2405
mp 2245 2406 813
mp 2313 2407 813
subst 2280 122 2275 2295 2408
+ 858 5
= 1 2279
= 2279 42
refl 345
law 2413
subst 2412 70 858 862 2414
subst 2411 345 2410 2415 2414
+ 5 858
= 25 42
spec 15 5 813
spec 2418 858 2419
= 417 25
refl 2273
law 2422
subst 2421 70 858 862 2423
subst 2278 2417 2410 2420 2424
subst 2278 2410 345 2416 2425
subst 2278 345 2275 2409 2426
mp 2276 2277 2427
intro 2428
mp 639 2272 2429
intro 2430
mp 2271 813 2431
intro 2432
gen 2433
mp 2247 2263 2434
intro 2435
dne 2436
intro 2437
gen 2438
gen 2439
gen 2440
mp 646 2232 2441
intro 2442
imp 647 309
+ 594 1
= 2445 433
imp 2446 89
imp 603 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 653 2452
imp 2453 89
imp 2444 2454
imp 2455 89
imp 2338 541
imp 2456 2457
imp 653 2458
imp 2370 608
imp 2357 2460
imp 1927 2461
all 2462
imp 2398 89
imp 294 2464
imp 2465 89
imp 2397 2466
imp 2384 2467
imp 315 2468
all 2469
all 2470
spec 627 122 813
spec 2471 17 2472
spec 2463 5 2473
spec 2459 1 2474
mp 315 2475 1898
mp 548 2476 813
mp 328 2477 813
mp 296 813 813
intro 2479
intro 2480
mp 298 2478 2481
intro 2482
dne 2483
mp 296 813 2484
intro 2485
+ 536 5
= 2487 1
mp 311 813 813
intro 2489
intro 2490
mp 327 813 2491
intro 2492
dne 2493
mp 309 2494 813
spec 3 1 813
= 2487 13
= 536 1
* 0 5
spec 49 5 813
= 536 858
refl 69
law 2502
subst 2501 17 0 813 2503
subst 2498 2499 0 2500 2504
refl 295
law 2506
subst 2497 69 0 2505 2507
subst 2488 2 1 2496 2508
subst 2488 1 122 2495 2509
mp 296 813 2510
intro 2511
mp 711 2486 2512
intro 2513
dne 2514
intro 2515
intro 2516
gen 2517
gen 2518
gen 2519
gen 2520
mp 634 2443 2521
intro 2522
mp 545 813 813
intro 2524
intro 2525
mp 547 813 2526
intro 2527
dne 2528
mp 315 2529 813
= 2487 137
imp 2531 89
imp 657 2532
imp 2533 89
= 658 433
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 657 2539
imp 2540 89
imp 593 2536
imp 2542 89
+ 870 1
= 2544 725
imp 2545 89
imp 2345 2546
imp 2547 89
= 122 1
imp 648 89
imp 2549 2550
= 179 433
imp 2552 89
all 2553
imp 2554 89
+ 594 5
= 2556 433
imp 2557 89
imp 2555 2558
imp 2559 89
= 589 725
imp 2561 89
all 2562
imp 2563 89
+ 870 17
= 2565 725
imp 2566 89
imp 2564 2567
imp 2568 89
+ 434 1
= 2570 725
imp 2571 89
imp 2345 2572
imp 2573 89
= 137 5
imp 2575 611
imp 2576 89
imp 2574 2577
imp 2569 2578
= 568 1168
imp 2580 89
all 2581
imp 2582 89
* 725 433
+ 2584 122
= 2585 1168
imp 2586 89
imp 2583 2587
imp 2588 89
= 7 1168
imp 2590 89
all 2591
imp 2592 89
+ 1327 1
= 2594 1168
imp 2595 89
imp 2593 2596
imp 2597 89
= 433 5
imp 2549 89
imp 2599 2600
imp 2601 89
imp 2598 2602
imp 2589 2603
all 2604
= 589 1190
imp 2606 89
all 2607
imp 2608 89
* 1168 725
+ 2610 17
= 2611 1190
imp 2612 89
imp 2609 2613
imp 2614 89
= 7 1190
imp 2616 89
all 2617
imp 2618 89
+ 2125 1
= 2620 1190
imp 2621 89
imp 2619 2622
imp 2623 89
= 725 5
imp 2625 611
imp 2626 89
imp 2624 2627
imp 2615 2628
all 2629
all 2630
v n9
= 589 2632
imp 2633 89
all 2634
imp 2635 89
* 1190 122
+ 2637 17
= 2638 2632
imp 2639 89
imp 2636 2640
imp 2641 89
= 7 2632
imp 2643 89
all 2644
imp 2645 89
+ 2146 1
= 2647 2632
imp 2648 89
imp 2646 2649
imp 2650 89
imp 2651 613
imp 2642 2652
all 2653
all 2654
all 2655
v n10
= 595 2657
imp 2658 89
imp 593 2659
imp 2660 89
= 604 2657
imp 2662 89
imp 603 2663
imp 2664 89
imp 2665 613
imp 2661 2666
all 2667
all 2668
all 2669
all 2670
spec 620 433 813
spec 2671 137 2672
spec 2656 122 2673
spec 2631 5 2674
spec 2605 1 2675
spec 2579 17 2676
mp 2560 2677 813
mp 2543 2678 813
mp 648 813 813
intro 2680
intro 2681
mp 2551 2679 2682
intro 2683
dne 2684
subst 2548 5 17 2685 813
intro 2686
mp 593 813 813
mp 2535 2688 813
intro 2689
mp 2543 2687 2690
mp 599 813 2691
intro 2692
gen 2693
mp 2537 813 2694
intro 2695
dne 2696
intro 2697
mp 2538 813 813
intro 2699
intro 2700
mp 2540 813 2701
intro 2702
dne 2703
mp 2538 2698 2704
intro 2705
mp 657 813 813
intro 2707
intro 2708
mp 2540 813 2709
intro 2710
dne 2711
mp 657 2706 2712
intro 2713
imp 647 1951
imp 653 2541
imp 2716 89
imp 2715 2717
mp 2716 813 813
intro 2719
intro 2720
mp 2718 813 2721
intro 2722
dne 2723
mp 653 2724 813
mp 2541 2714 2725
intro 2726
mp 538 813 813
intro 2728
intro 2729
mp 540 813 2730
intro 2731
dne 2732
mp 538 2727 2733
intro 2734
mp 535 813 813
intro 2736
intro 2737
mp 540 813 2738
intro 2739
dne 2740
mp 535 2735 2741
intro 2742
mp 541 2743 813
mp 2534 813 2744
intro 2745
gen 2746
mp 543 2530 2747
intro 2748
dne 2749
intro 2750
intro 2751
intro 2752
gen 2753
gen 2754
gen 2755
gen 2756
mp 628 2523 2757
intro 2758
= 433 203
imp 2760 89
all 2761
spec 265 137 813
= 260 272
imp 2764 89
all 2765
imp 2766 89
= 260 567
imp 2768 89
all 2769
imp 2770 89
= 568 5
imp 2772 89
all 2773
imp 2774 89
imp 2775 264
imp 2771 2776
imp 118 264
imp 340 2778
all 2779
spec 135 51 813
spec 2780 178 2781
spec 2777 137 2782
imp 112 270
spec 185 0 813
spec 2784 17 2785
mp 1884 2786 1891
mp 2767 2783 2787
intro 2688
intro 2789
mp 598 813 2790
intro 2791
dne 2792
mp 593 2788 2793
mp 1927 2763 2794
= 137 17
imp 609 89
imp 2796 2797
imp 2798 89
= 568 6
imp 2800 89
all 2801
imp 2802 89
* 203 137
+ 2804 122
= 2805 725
imp 2806 89
imp 2803 2807
imp 2808 89
* 203 17
+ 2810 5
= 2811 725
imp 2812 89
imp 183 2813
imp 2814 89
= 123 433
imp 2816 89
all 2817
imp 2818 89
+ 433 1
= 2820 122
imp 2821 89
all 2822
imp 2823 89
+ 725 1
= 2825 5
imp 2826 89
all 2827
imp 2828 89
= 8 725
imp 2830 89
all 2831
imp 2832 89
= 433 1
imp 2833 2834
imp 2829 2835
spec 224 137 813
spec 2836 17 2837
= 589 178
imp 2839 89
all 2840
imp 2841 89
* 6 122
+ 2843 17
= 2844 1168
+ 58 137
= 2846 1168
imp 2847 1829
imp 2845 2848
imp 2842 2849
= 568 272
imp 2851 89
all 2852
imp 2853 89
* 178 5
+ 2855 122
= 2856 1190
* 178 1
+ 2858 433
= 2859 1190
imp 2860 214
imp 2857 2861
imp 2854 2862
all 2863
+ 569 1
= 2865 567
imp 2866 89
all 2867
imp 2868 89
* 272 5
+ 2870 137
= 2871 2632
+ 277 17
= 2873 2632
imp 2874 214
imp 2872 2875
imp 2869 2876
all 2877
all 2878
= 575 2657
= 578 2657
imp 2881 214
imp 2880 2882
imp 573 2883
all 2884
all 2885
all 2886
v n11
= 575 2888
= 578 2888
imp 2890 214
imp 2889 2891
imp 573 2892
all 2893
all 2894
all 2895
all 2896
spec 587 725 813
spec 2897 1 2898
spec 2887 5 2899
spec 2879 122 2900
spec 2864 17 2901
spec 2850 137 2902
mp 183 2903 813
mp 2812 2904 813
mp 2806 2905 813
mp 2824 2838 2906
= 2865 178
imp 2908 89
all 2909
imp 2910 89
* 6 433
+ 2912 137
= 2913 1168
+ 58 17
= 2915 1168
imp 2916 2833
imp 2914 2917
imp 2911 2918
s 725
+ 2920 1
= 2921 272
imp 2922 89
all 2923
imp 2924 89
+ 2855 433
= 2926 1190
+ 2858 122
= 2928 1190
imp 2929 214
imp 2927 2930
imp 2925 2931
all 2932
s 1168
+ 2934 1
= 2935 567
imp 2936 89
all 2937
imp 2938 89
+ 2870 725
= 2940 2632
imp 2941 2875
imp 2939 2942
all 2943
all 2944
spec 2887 122 2899
spec 2945 5 2946
spec 2933 137 2947
spec 2919 17 2948
mp 2803 2949 813
mp 2806 2950 813
mp 2812 2951 813
mp 2819 2907 2952
mp 2796 813 2953
+ 2804 5
= 2805 2955
+ 1 137
= 2957 42
imp 2958 2796
+ 1 433
= 2960 13
imp 2961 2599
all 2962
spec 46 122 813
spec 2963 5 2964
spec 2959 2804 2965
= 2913 1
= 1168 1
= 2844 2915
refl 137
law 2970
subst 2358 137 17 2953 2971
refl 2811
law 2973
subst 2969 17 137 2972 2974
= 1 2844
subst 2976 2811 725 813 2974
subst 2968 2811 2955 2975 2977
subst 2967 725 2955 2978 813
mp 2956 2966 2979
mp 609 2954 2980
intro 2981
intro 2982
mp 2812 813 813
intro 2984
intro 2985
mp 2814 813 2986
intro 2987
dne 2988
mp 2812 2983 2989
intro 2990
mp 183 813 813
intro 2992
intro 2993
mp 2814 813 2994
intro 2995
dne 2996
mp 183 2991 2997
intro 2998
+ 859 17
= 3000 1168
imp 3001 89
imp 1866 3002
imp 3003 89
subst 3004 433 203 813 813
mp 2815 2999 3005
intro 3006
mp 2806 813 813
intro 3008
intro 3009
mp 2808 813 3010
intro 3011
dne 3012
mp 2806 3007 3013
intro 3014
mp 2803 813 813
intro 3016
intro 3017
mp 2808 813 3018
intro 3019
dne 3020
mp 2803 3015 3021
intro 3022
= 2865 5
imp 3024 89
all 3025
imp 3026 89
+ 905 137
= 3028 1168
imp 3029 89
imp 3027 3030
imp 3031 89
subst 3032 433 203 813 813
mp 2809 3023 3033
mp 2799 813 3034
intro 3035
gen 3036
mp 2762 2795 3037
intro 3038
dne 3039
intro 3040
intro 3041
gen 3042
gen 3043
gen 3044
gen 3045
gen 3046
gen 3047
mp 621 2759 3048
intro 3049
* 569 17
+ 3051 137
s 3052
+ 3053 1
= 3054 3052
imp 3055 89
all 3056
imp 3057 89
spec 191 575 813
* 569 5
+ 3060 122
+ 3061 1
= 3062 3052
imp 3063 89
all 3064
imp 3065 89
= 3054 3061
imp 3067 89
all 3068
imp 3069 89
* 2920 122
+ 3071 433
s 3072
+ 3073 1
* 2920 17
+ 3075 137
= 3074 3076
imp 3077 89
all 3078
imp 3079 89
+ 3076 1
= 3081 5
imp 3082 89
all 3083
imp 3084 89
= 3074 5
imp 3086 89
all 3087
imp 3088 89
imp 3085 3089
imp 3080 3090
* 2934 137
+ 3092 725
s 3093
+ 3094 1
= 3095 17
imp 3096 89
all 3097
imp 3098 89
= 3095 5
imp 3100 89
all 3101
imp 3102 89
imp 118 3103
imp 3099 3104
all 3105
s 575
spec 135 3107 813
spec 3106 578 3108
spec 3091 575 3109
+ 3051 569
+ 3111 1
= 3112 3061
imp 3113 89
all 3114
imp 3115 89
= 3054 3111
imp 3117 89
all 3118
imp 3119 89
+ 3071 2920
= 3074 3121
imp 3122 89
all 3123
imp 3124 89
+ 3121 1
= 3126 5
imp 3127 89
all 3128
imp 3129 89
imp 3130 3089
imp 3125 3131
+ 574 567
spec 3106 3133 3108
spec 3132 578 3134
+ 3051 567
+ 3136 1
= 3137 3111
imp 3138 89
all 3139
imp 3140 89
= 3054 3136
imp 3142 89
all 3143
imp 3144 89
+ 3071 569
= 3074 3146
imp 3147 89
all 3148
imp 3149 89
+ 3146 1
= 3151 5
imp 3152 89
all 3153
imp 3154 89
imp 3155 3089
imp 3150 3156
+ 574 272
spec 3106 3158 3108
spec 3157 3133 3159
= 3107 3158
= 3053 1
imp 3162 3089
spec 120 3107 813
spec 3163 3158 3164
= 1 3136
addS 574 122
law 3167
refl 3158
law 3169
subst 3166 3158 3107 3168 3170
mp 3161 3165 3171
mp 3145 3160 3172
+ 3051 1
= 3174 3051
imp 3175 89
all 3176
imp 3177 89
+ 3071 1
= 3179 3071
imp 3180 89
all 3181
imp 3182 89
+ 3071 5
= 3151 3184
imp 3185 89
all 3186
imp 3187 89
imp 3027 3188
imp 3183 3189
+ 3092 1
= 3191 3092
imp 3192 89
all 3193
imp 3194 89
+ 3092 17
+ 3196 1
+ 3092 5
= 3197 3198
imp 3199 89
all 3200
imp 3201 89
imp 118 3202
imp 3195 3203
all 3204
s 1190
* 3206 433
+ 3207 1
= 3208 122
imp 3209 89
all 3210
imp 3211 89
+ 3207 17
+ 3213 1
= 3214 145
imp 3215 89
all 3216
imp 3217 89
imp 118 3218
imp 3212 3219
all 3220
all 3221
spec 154 574 813
spec 3222 574 3223
spec 3205 272 3224
spec 3190 567 3225
spec 107 574 813
mp 3178 3226 3227
mp 573 3228 813
mp 3141 3173 3229
mp 3120 3135 3230
+ 3060 1
= 3232 3061
imp 3233 89
all 3234
imp 3235 89
= 3112 3060
imp 3237 89
all 3238
imp 3239 89
= 3126 3075
imp 3241 89
all 3242
imp 3243 89
+ 3075 1
= 3245 5
imp 3246 89
all 3247
imp 3248 89
imp 3249 3130
imp 3244 3250
+ 3092 2934
+ 3252 1
= 3253 17
imp 3254 89
all 3255
imp 3256 89
= 3253 5
imp 3258 89
all 3259
imp 3260 89
imp 118 3261
imp 3257 3262
all 3263
spec 135 3133 813
spec 3264 577 3265
spec 3251 578 3266
* 569 178
+ 3268 1
= 3269 3060
imp 3270 89
all 3271
imp 3272 89
= 3112 3268
imp 3274 89
all 3275
imp 3276 89
* 2920 272
= 3126 3278
imp 3279 89
all 3280
imp 3281 89
+ 3278 1
= 3283 5
imp 3284 89
all 3285
imp 3286 89
imp 3287 3130
imp 3282 3288
* 567 6
spec 3264 3290 3265
spec 3289 577 3291
= 3133 3290
= 3111 1
imp 3294 3130
spec 120 3133 813
spec 3295 3290 3296
= 1 3268
mulS 567 5
law 3299
refl 3290
law 3301
subst 3298 3290 3133 3300 3302
mp 3293 3297 3303
mp 3277 3292 3304
= 2865 569
imp 3306 89
all 3307
imp 3308 89
= 2921 2920
imp 3310 89
all 3311
imp 3312 89
* 2920 5
= 3283 3314
imp 3315 89
all 3316
imp 3317 89
imp 1866 3318
imp 3313 3319
= 2935 2934
imp 3321 89
all 3322
imp 3323 89
* 2934 17
+ 3325 1
* 2934 5
= 3326 3327
imp 3328 89
all 3329
imp 3330 89
imp 118 3331
imp 3324 3332
all 3333
+ 3206 1
= 3335 122
imp 3336 89
all 3337
imp 3338 89
* 3206 17
+ 3340 1
= 3341 158
imp 3342 89
all 3343
imp 3344 89
imp 118 3345
imp 3339 3346
all 3347
all 3348
spec 167 567 813
spec 3349 567 3350
spec 3334 6 3351
spec 3320 1 3352
spec 107 567 813
mp 3309 3353 3354
mp 196 3355 813
mp 3273 3305 3356
mp 3240 3267 3357
= 578 578
spec 3234 17 813
refl 578
law 3361
mp 3359 3360 3362
intro 3363
mp 3236 3358 3364
mp 3116 3231 3365
mp 3070 3110 3366
= 578 575
= 3061 1
imp 3369 3085
spec 120 578 813
spec 3370 575 3371
= 1 3052
refl 575
law 3374
subst 3373 575 433 813 3375
subst 3369 433 575 3376 813
mp 3368 3372 3377
mp 3066 3367 3378
mp 3058 3059 3379
intro 3380
imp 214 89
spec 565 1 813
spec 564 5 3383
mp 3382 3384 813
mp 196 3381 3385
intro 3386
dne 3387
intro 3388
intro 3389
intro 3390
gen 3391
gen 3392
gen 3393
gen 3394
gen 3395
gen 3396
mp 588 3050 3397
intro 3398
imp 1804 89
spec 220 1 813
spec 219 5 3401
imp 131 89
= 8 122
imp 3404 89
all 3405
imp 3406 89
imp 3403 3407
spec 216 5 813
spec 3408 1 3409
mp 210 3410 813
mp 214 3402 3411
imp 610 131
spec 120 5 813
spec 3413 1 3414
refl 1
law 3416
subst 1804 1 5 813 3417
mp 114 3415 3418
mp 118 813 3419
intro 3420
mp 3400 3412 3421
intro 3422
gen 3423
gen 3424
mp 566 3399 3425
intro 3426
= 295 137
imp 3428 89
imp 294 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 264 3437
spec 307 5 813
spec 3438 1 3439
spec 1888 1 1889
spec 112 1 813
mp 112 3441 3442
subst 201 0 1 813 1894
mp 201 813 3444
intro 3445
mp 1886 3443 3446
mp 264 3440 3447
imp 2247 89
imp 647 201
imp 608 89
all 3451
imp 3452 89
imp 653 3453
imp 3454 89
imp 3450 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
spec 3458 5 813
imp 541 2456
imp 608 2357
all 3463
imp 2466 2384
all 3465
all 3466
spec 552 122 813
spec 3467 17 3468
spec 3464 5 3469
spec 3462 1 3470
mp 299 3471 813
mp 548 3461 3472
intro 3473
mp 3460 813 3474
intro 3475
gen 3476
mp 301 813 3477
intro 3478
dne 3479
mp 3449 813 3480
intro 3481
gen 3482
mp 304 3448 3483
intro 3484
dne 3485
mp 561 813 3486
intro 3487
= 0 0
imp 201 3489
* 5 0
+ 3491 1
= 3492 17
imp 3493 89
imp 344 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 264 3499
imp 3500 89
imp 3490 3501
imp 3502 89
spec 559 0 813
intro 1894
mp 3490 813 3505
imp 264 1886
spec 199 0 813
spec 3507 1 3508
mp 264 3509 813
subst 1804 1 0 813 3417
mp 1885 3510 3511
intro 3512
dne 3513
intro 3514
mp 3500 3506 3515
intro 3516
mp 3503 3504 3517
intro 3518
mp 561 813 3519
intro 3520
mp 202 3488 3521
intro 3522
dne 3523
gen 3524
gen 3525
mp 563 3427 3526
intro 3527
spec 3507 17 3508
= 260 178
imp 3530 89
all 3531
imp 3532 89
imp 196 264
imp 3533 3534
spec 2780 203 2781
spec 3535 17 3536
spec 2784 1 2785
mp 112 3538 3442
mp 270 3537 3539
mp 298 813 1902
intro 3541
dne 3542
mp 294 3540 3543
mp 315 3529 3544
refl 17
law 3546
subst 310 17 0 813 3547
mp 1879 3545 3548
intro 3549
dne 3550
intro 3551
mp 531 813 3552
spec 542 1 813
mp 299 3554 813
intro 3555
intro 3556
mp 545 3553 3557
intro 3558
intro 3559
gen 3560
gen 3561
gen 3562
gen 3563
mp 553 3528 3564
intro 3565
+ 122 69
+ 0 70
= 3567 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
spec 431 1 813
spec 430 5 3576
+ 137 69
= 3578 3568
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
+ 137 70
= 3567 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
+ 137 158
+ 433 316
= 3594 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
+ 433 158
+ 17 316
= 3603 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
= 3594 3604
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3611 3618
imp 3602 3619
+ 433 467
= 3621 479
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
= 3621 470
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 477 3635
imp 3628 3636
all 3637
spec 465 1 813
spec 464 5 3639
spec 3638 17 3640
spec 3620 0 3641
+ 122 70
= 3578 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
= 417 3595
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3611 3657
spec 489 1 813
spec 488 17 3659
spec 3658 5 3660
= 70 433
imp 3662 89
all 3663
imp 3664 89
+ 433 1327
+ 17 1961
= 3666 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 3611
imp 3665 3675
= 316 725
imp 3677 89
all 3678
imp 3679 89
+ 122 2125
+ 17 2004
= 3681 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 477
imp 3680 3690
all 3691
spec 499 1 813
spec 498 122 3693
spec 3692 17 3694
spec 3676 5 3695
mp 513 813 813
intro 3697
intro 3698
mp 515 813 3699
intro 3700
dne 3701
mp 372 813 813
intro 3703
intro 3704
mp 512 3702 3705
intro 3706
dne 3707
mp 372 3696 3708
mp 444 3709 813
mp 3650 3661 3710
mp 3593 3642 3711
spec 502 1 813
spec 501 17 3713
mp 368 813 813
intro 3715
intro 3716
mp 515 813 3717
intro 3718
dne 3719
mp 368 3714 3720
mp 3585 3712 3721
mp 3575 3577 3722
mp 249 813 3723
mp 372 813 3708
imp 729 368
imp 507 3726
all 3727
imp 3728 89
imp 3665 3729
imp 3730 89
imp 3731 89
imp 1074 3732
mp 3731 813 813
intro 3734
intro 3735
mp 3733 813 3736
intro 3737
dne 3738
mp 3728 813 813
intro 3740
intro 3741
mp 3730 3739 3742
intro 3743
dne 3744
spec 3727 1 3745
+ 433 69
= 3747 3568
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
spec 430 122 3576
= 3747 3586
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
+ 725 158
= 3763 3595
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
= 3763 3604
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3611 3777
imp 3770 3778
+ 1168 467
= 3780 479
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
= 3780 470
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 477 3794
imp 3787 3795
all 3796
spec 464 122 3639
spec 3797 17 3798
spec 3779 0 3799
+ 433 70
= 3578 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
spec 3658 122 3660
= 70 725
imp 3810 89
all 3811
imp 3812 89
= 2126 3682
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 3611
imp 3813 3821
= 316 1168
imp 3823 89
all 3824
imp 3825 89
+ 122 2146
+ 17 2148
= 3827 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 477
imp 3826 3836
all 3837
spec 498 137 3693
spec 3838 17 3839
spec 3822 122 3840
mp 507 3841 813
+ 137 1961
= 3666 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
+ 725 2125
= 3851 3682
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
+ 17 2125
+ 725 2004
= 3859 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3858 3867
+ 17 2146
= 3869 2149
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3835 3876
all 3877
spec 489 137 813
spec 3878 122 3879
spec 3868 17 3880
mp 3850 3881 813
mp 2122 3842 3882
mp 3808 3809 3883
mp 3762 3800 3884
mp 368 3714 813
mp 3585 3885 3886
mp 3754 3755 3887
mp 372 3746 3888
mp 507 3889 813
intro 3890
intro 3891
gen 3892
mp 518 3725 3893
intro 3894
mp 521 3724 3895
intro 3896
intro 3897
intro 3898
gen 3899
gen 3900
gen 3901
gen 3902
mp 530 3566 3903
intro 3904
+ 0 469
= 468 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
+ 17 2281
= 3914 418
imp 3915 89
all 3916
imp 3917 89
spec 3911 0 813
+ 5 2274
= 3920 3568
spec 3916 1 813
= 3914 1
= 158 1
+ 0 158
= 1 3925
= 3925 1
+ 0 858
spec 3 858 813
= 3925 2
refl 3568
law 3931
subst 3930 70 858 862 3932
subst 3927 3928 858 3929 3933
subst 3926 3568 858 3934 3932
subst 3924 858 3568 3935 862
subst 610 70 3568 3936 866
+ 5 0
add0 5
law 3939
= 3914 25
refl 3920
law 3942
subst 3941 2274 0 2290 3943
subst 3923 3938 5 3940 3944
subst 3923 5 3568 3937 3945
mp 3921 3922 3946
intro 3947
mp 3918 3919 3948
intro 3949
mp 3913 813 3950
intro 3951
gen 3952
mp 428 813 3953
intro 3954
dne 3955
intro 3956
gen 3957
gen 3958
mp 503 3905 3959
intro 3960
+ 122 1961
= 2114 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
+ 137 2004
= 2126 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
+ 725 2146
+ 433 2148
= 3978 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
* 1168 536
+ 433 3987
= 3988 3970
imp 3989 89
all 3990
imp 3991 89
spec 3984 69 813
* 725 69
+ 137 3994
* 725 70
+ 122 3996
= 3995 3997
spec 3990 70 813
= 3988 1
* 1325 5
+ 137 4001
* 1168 122
* 4003 17
+ 433 4004
= 4005 1
+ 433 1325
= 4007 1
= 2114 1
+ 122 1326
* 4003 5
+ 137 4011
= 4012 1
* 17 725
* 1 4014
+ 4015 122
* 1168 158
+ 137 4017
= 1 4018
= 4018 1
+ 122 4015
= 138 2957
spec 15 122 813
spec 4022 4015 4023
= 4018 138
= 4017 1
* 725 858
* 1168 822
= 4028 1
* 1 1325
* 5 4003
= 4031 59
* 1 1168
= 2004 4033
spec 66 725 813
spec 4034 17 4035
refl 4030
law 4037
subst 4032 1325 4014 4036 4038
* 1 725
* 4040 17
* 5 1168
* 4042 1
* 5 2004
= 4043 4044
spec 85 725 900
spec 4045 17 4046
* 1961 17
* 2125 122
= 4049 859
spec 4034 1 4035
refl 4048
law 4052
subst 4050 1961 4040 4051 4053
= 1 4049
* 2125 1
* 1168 59
= 4056 4057
* 2146 1
* 1190 59
= 4059 4060
all 4061
spec 86 725 813
spec 4062 1 4063
spec 4058 17 4064
subst 4055 4048 4027 4065 4053
subst 4029 4048 4041 4054 4066
subst 4029 4041 4030 4047 4067
subst 4029 4030 4015 4039 4068
= 4017 2004
refl 3996
law 4071
subst 4070 70 858 862 4072
subst 4026 4027 4015 4069 4073
refl 3997
law 4075
subst 4025 3996 4015 4074 4076
subst 4020 4021 4016 4024 4077
subst 4019 3997 4016 4078 4076
= 4012 138
= 4011 1
* 4014 1
* 122 1168
* 4083 5
= 4084 1
* 17 4040
* 122 4042
= 4087 1
* 858 725
spec 1620 725 1621
* 70 725
* 158 1168
= 4092 4033
refl 4091
law 4094
subst 4093 70 858 862 4095
= 1 4092
spec 1510 725 1631
subst 4097 4091 4086 4098 4095
subst 4088 4091 4089 4096 4099
subst 4088 4089 4015 4090 4100
* 17 1961
* 122 2125
= 4103 316
refl 4102
law 4105
subst 4104 1961 4040 4051 4106
* 4083 1
* 122 2004
= 4108 4109
spec 1629 725 1630
spec 4110 1 4111
subst 4085 4102 4086 4107 4112
subst 4085 4086 4015 4101 4113
= 4011 64
refl 1326
law 4116
subst 4115 1325 4014 4036 4117
subst 4081 4082 4015 4114 4118
refl 4010
law 4120
subst 4080 1326 4015 4119 4121
subst 4013 4021 4016 4024 4122
subst 4013 4016 3997 4079 4123
+ 137 64
= 2114 4125
= 1 4003
refl 1325
law 4128
subst 4127 1325 433 813 4129
refl 437
law 4131
subst 4126 433 1325 4130 4132
subst 4009 4010 3997 4124 4133
subst 4008 437 3997 4134 813
+ 433 858
= 4005 4136
refl 4002
law 4138
subst 4137 1325 433 813 4139
subst 4006 435 3997 4135 4140
* 5 4014
+ 4142 137
= 1 4005
+ 137 4142
= 2820 2960
spec 15 137 813
spec 4146 4142 4147
= 4005 2820
= 4004 1
* 4014 5
* 4083 17
= 4152 1
* 5 725
* 17 4154
* 17 1168
* 122 4156
= 4157 1
* 1100 725
= 1613 1636
spec 1511 17 1512
spec 4160 725 4161
* 69 725
* 536 1168
= 4164 4033
spec 860 5 861
refl 4163
law 4167
subst 4165 69 1100 4166 4168
= 1 4164
= 702 1577
spec 1629 5 1630
spec 4171 725 4172
subst 4170 4163 4155 4173 4168
subst 4158 4163 4159 4169 4174
subst 4158 4159 4142 4162 4175
* 17 1327
* 1168 17
* 122 4178
= 4179 316
spec 4034 5 4035
refl 4177
law 4182
subst 4180 1327 4154 4181 4183
spec 4110 5 4111
subst 4153 4177 4155 4184 4185
subst 4153 4155 4142 4176 4186
= 4004 858
refl 4001
law 4189
subst 4188 1325 4014 4036 4190
subst 4150 4151 4142 4187 4191
subst 4149 4001 4142 4192 4139
subst 4006 4145 4143 4148 4193
subst 4144 4002 4143 4194 4139
= 3988 2820
= 3987 1
* 725 1100
* 1168 749
= 4199 1
* 5 1325
* 17 4003
= 4202 70
refl 4201
law 4204
subst 4203 1325 4014 4036 4205
* 4154 17
* 4156 1
* 17 2004
= 4208 4209
spec 1511 725 1512
spec 4210 17 4211
* 1327 17
* 4178 122
= 4214 859
refl 4213
law 4216
subst 4215 1327 4154 4181 4217
= 1 4214
* 4178 1
* 1168 70
= 4220 4221
spec 4062 5 4063
spec 4222 17 4223
subst 4219 4213 4198 4224 4217
subst 4200 4213 4207 4218 4225
subst 4200 4207 4201 4212 4226
subst 4200 4201 4142 4206 4227
= 3987 2004
refl 3994
law 4230
subst 4229 69 1100 4166 4231
subst 4197 4198 4142 4228 4232
refl 3995
law 4234
subst 4196 3994 4142 4233 4235
subst 4000 4145 4143 4148 4236
subst 4000 4143 4002 4195 4237
subst 4000 4002 3997 4141 4238
mp 3998 3999 4239
intro 4240
mp 3992 3993 4241
intro 4242
mp 3986 813 4243
intro 4244
gen 4245
mp 440 813 4246
intro 4247
dne 4248
mp 3977 813 4249
intro 4250
gen 4251
mp 443 813 4252
intro 4253
dne 4254
mp 3969 813 4255
intro 4256
gen 4257
mp 493 813 4258
intro 4259
dne 4260
intro 4261
intro 4262
gen 4263
gen 4264
gen 4265
gen 4266
mp 500 3961 4267
intro 4268
spec 2120 1 813
= 470 468
spec 2108 5 813
+ 137 1318
= 1 4273
refl 468
law 4275
subst 4274 468 470 813 4276
mp 4271 4272 4277
intro 4278
mp 2110 4270 4279
intro 4280
mp 2122 813 4281
intro 4282
gen 4283
mp 473 813 4284
intro 4285
dne 4286
mp 2113 813 4287
intro 4288
gen 4289
mp 476 813 4290
intro 4291
dne 4292
intro 4293
gen 4294
gen 4295
gen 4296
mp 490 4269 4297
intro 4298
= 3666 3962
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
= 3851 3970
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
+ 1168 2146
= 4314 3979
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
* 2632 5
+ 1190 4322
* 2632 1
+ 725 4324
= 4323 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
* 1190 143
+ 1168 4333
= 4334 3979
imp 4335 89
all 4336
imp 4337 89
spec 4330 145 813
* 1168 145
+ 725 4340
* 1168 25
+ 137 4342
= 4341 4343
spec 4336 25 813
= 4334 1
+ 725 4003
+ 4347 2125
* 1190 137
+ 1168 4349
* 1190 17
+ 4350 4351
= 4352 1
+ 433 4178
+ 4354 2125
+ 725 2637
+ 4356 4351
= 4357 1
+ 2126 4178
+ 725 4351
+ 4360 2637
= 4361 1
+ 3970 4178
+ 433 2146
+ 4364 2637
= 4365 1
+ 4156 137
+ 4033 4367
* 1190 145
+ 433 4369
= 1 4370
= 4370 1
+ 4033 4156
+ 137 4373
* 5 1190
* 122 1190
+ 4375 4376
+ 433 4377
= 4378 1
+ 137 4156
+ 4033 4380
+ 433 4376
+ 4375 4382
+ 4375 1
= 4383 4384
spec 4146 4156 4147
refl 4381
law 4387
subst 4385 4380 4367 4386 4388
+ 433 4384
+ 4375 2820
= 4390 4391
+ 725 8
+ 5 2825
= 4393 4394
all 4395
spec 34 137 813
spec 4396 4033 4397
spec 4392 4156 4398
subst 4379 4381 4368 4389 4399
= 4370 2820
= 4369 1
* 1168 42
+ 5 122
* 1190 4404
= 4405 1
+ 2004 4178
+ 2146 2637
= 4408 1
+ 4033 4178
+ 4375 2637
= 4411 4384
* 1 1190
= 2148 4413
spec 66 1168 813
spec 4414 17 4415
refl 4410
law 4417
subst 4412 4178 4156 4416 4418
+ 1 2637
= 4408 4420
spec 4414 1 4415
refl 4407
law 4423
subst 4421 2004 4033 4422 4424
subst 4409 4410 4373 4419 4425
* 1190 8
+ 2146 2148
= 4427 4428
* 2632 8
+ 4322 4324
= 4430 4431
all 4432
spec 74 1168 813
spec 4433 1 4434
spec 4429 17 4435
subst 4406 4407 4373 4426 4436
= 4369 2148
+ 1 122
= 123 4439
spec 15 17 813
spec 4440 1 4441
refl 4342
law 4443
subst 4438 25 42 4442 4444
subst 4402 4403 4373 4437 4445
refl 4343
law 4447
subst 4401 4342 4373 4446 4448
subst 4372 4374 4368 4400 4449
subst 4371 4343 4368 4450 4448
+ 4033 137
+ 4452 4156
+ 4375 433
+ 4454 4376
= 4455 1
+ 4454 1
= 4457 4391
* 17 2632
+ 4459 5
+ 4460 1
+ 4459 8
= 4461 4462
all 4463
spec 23 4033 813
spec 4464 137 4465
spec 4458 4156 4466
subst 4456 4381 4368 4389 4467
+ 4452 4178
+ 4454 2637
= 4470 4457
refl 4469
law 4472
subst 4471 4178 4156 4416 4473
= 4365 4420
= 4364 1
+ 137 4033
spec 4146 4033 4147
= 4364 2820
refl 3970
law 4480
subst 4479 2004 4033 4422 4481
subst 4476 4477 4452 4478 4482
refl 4363
law 4484
subst 4475 3970 4452 4483 4485
subst 4366 4469 4453 4474 4486
subst 4366 4453 4368 4468 4487
subst 4366 4368 4343 4451 4488
= 4361 4420
refl 4359
law 4491
subst 4490 2126 3970 813 4492
subst 4362 4363 4343 4489 4493
+ 4156 433
+ 4042 4495
= 1 4361
+ 4042 433
+ 4498 4156
* 17 1190
+ 4500 725
+ 4501 4376
= 4502 1
+ 433 4156
+ 4042 4504
+ 725 4376
+ 4500 4506
+ 4500 1
= 4507 4508
+ 1 725
= 2825 4510
spec 15 433 813
spec 4511 4156 4512
refl 4505
law 4514
subst 4509 4504 4495 4513 4515
+ 4501 1
+ 4500 2825
= 4517 4518
* 122 2632
+ 4520 5
+ 4521 1
+ 4520 8
= 4522 4523
all 4524
spec 23 4042 813
spec 4525 433 4526
spec 4519 4156 4527
subst 4503 4505 4496 4516 4528
+ 4498 4178
+ 4501 2637
= 4531 4517
refl 4530
law 4533
subst 4532 4178 4156 4416 4534
= 4360 1
+ 433 4042
spec 4511 4042 4512
= 4360 2825
spec 4414 5 4415
refl 2126
law 4541
subst 4539 2125 4042 4540 4542
subst 4536 4537 4498 4538 4543
subst 4490 2126 4498 4544 4492
subst 4362 4530 4499 4535 4545
subst 4362 4499 4496 4529 4546
subst 4497 4359 4496 4547 4492
+ 4495 4042
+ 4376 725
+ 4550 4500
= 4551 1
+ 4156 4498
+ 4376 4508
+ 4376 1
+ 4500 4555
= 4554 4556
* 137 2632
+ 4558 8
+ 4558 1
+ 5 4560
= 4559 4561
all 4562
spec 34 4156 813
spec 4563 4042 4564
spec 4557 433 4565
+ 4156 4537
+ 725 4500
+ 4376 4568
= 4569 4555
refl 4567
law 4571
subst 4570 4537 4498 4538 4572
+ 4550 1
+ 4376 2825
= 4574 4575
+ 4558 5
+ 4577 1
= 4578 4559
all 4579
spec 23 4156 813
spec 4580 433 4581
spec 4576 4042 4582
subst 4552 4567 4553 4573 4583
subst 4552 4553 4496 4566 4584
+ 4495 2125
+ 4550 4351
= 4587 4574
refl 4586
law 4589
subst 4588 2125 4042 4540 4590
+ 1 4351
= 4357 4592
= 4356 1
= 4356 2825
refl 4354
law 4596
subst 4595 4178 4156 4416 4597
subst 4594 4504 4495 4513 4598
refl 4355
law 4600
subst 4593 4354 4495 4599 4601
subst 4358 4586 4549 4591 4602
subst 4358 4549 4496 4585 4603
subst 4358 4496 4359 4548 4604
subst 4358 4359 4343 4494 4605
= 4352 4592
refl 4348
law 4608
subst 4607 4347 4354 813 4609
subst 4353 4355 4343 4606 4610
+ 4083 725
+ 4042 4612
= 1 4352
+ 4612 4042
* 137 1190
+ 4616 1168
+ 4617 4500
= 4618 1
+ 4042 725
+ 4083 4620
+ 4616 4508
+ 4616 1
+ 4500 4623
= 4622 4624
* 433 2632
+ 4626 8
+ 4626 1
+ 5 4628
= 4627 4629
all 4630
spec 34 4083 813
spec 4631 4042 4632
spec 4625 725 4633
+ 725 4042
+ 4083 4635
+ 1168 4500
+ 4616 4637
= 4638 4623
+ 1168 1
+ 1 1168
= 4640 4641
spec 15 725 813
spec 4642 4042 4643
refl 4636
law 4645
subst 4639 4635 4620 4644 4646
+ 4617 1
+ 4616 4640
= 4648 4649
+ 4626 5
+ 4651 1
= 4652 4627
all 4653
spec 23 4083 813
spec 4654 725 4655
spec 4650 4042 4656
subst 4619 4636 4621 4647 4657
subst 4619 4621 4613 4634 4658
+ 4612 2125
+ 4617 4351
= 4661 4648
refl 4660
law 4663
subst 4662 2125 4042 4540 4664
= 4350 1
+ 725 4083
spec 4642 4083 4643
= 4350 4640
spec 4414 122 4415
refl 4347
law 4671
subst 4669 4003 4083 4670 4672
subst 4666 4667 4612 4668 4673
subst 4607 4347 4612 4674 4609
subst 4353 4660 4615 4665 4675
subst 4353 4615 4613 4659 4676
subst 4614 4348 4613 4677 4609
+ 4042 4083
+ 725 4679
+ 4500 4616
+ 1168 4681
= 4682 1
+ 4042 4667
+ 1168 4616
+ 4500 4685
= 4686 4508
refl 4684
law 4688
subst 4687 4667 4612 4668 4689
+ 1168 4508
+ 4500 4640
= 4691 4692
+ 1190 8
+ 1190 1
+ 5 4695
= 4694 4696
all 4697
spec 34 725 813
spec 4698 4042 4699
spec 4693 4083 4700
subst 4683 4684 4613 4690 4701
= 4334 4640
= 4333 1
* 1168 4404
+ 17 137
* 1190 4706
= 4707 1
+ 2125 4003
+ 4351 4349
= 4710 1
+ 4042 4003
+ 4500 4349
= 4713 4508
refl 4712
law 4715
subst 4714 4003 4083 4670 4716
+ 1 4349
= 4710 4718
refl 4709
law 4720
subst 4719 2125 4042 4540 4721
subst 4711 4712 4679 4717 4722
* 1190 25
+ 4351 2148
= 4724 4725
spec 4433 5 4434
spec 4726 122 4727
subst 4708 4709 4679 4723 4728
= 4333 2148
spec 4022 5 4023
refl 4340
law 4732
subst 4730 145 4404 4731 4733
subst 4704 4705 4679 4729 4734
refl 4341
law 4736
subst 4703 4340 4679 4735 4737
subst 4346 4680 4613 4702 4738
subst 4346 4613 4348 4678 4739
subst 4346 4348 4343 4611 4740
mp 4344 4345 4741
intro 4742
mp 4338 4339 4743
intro 4744
mp 4332 813 4745
intro 4746
gen 4747
mp 3973 813 4748
intro 4749
dne 4750
mp 4321 813 4751
intro 4752
gen 4753
mp 3976 813 4754
intro 4755
dne 4756
mp 4313 813 4757
intro 4758
gen 4759
mp 440 813 4760
intro 4761
dne 4762
mp 4306 813 4763
intro 4764
gen 4765
mp 443 813 4766
intro 4767
dne 4768
intro 4769
intro 4770
gen 4771
gen 4772
gen 4773
gen 4774
mp 466 4299 4775
intro 4776
+ 122 156
= 469 4778
imp 4779 89
all 4780
imp 4781 89
= 469 156
imp 4783 89
all 4784
imp 4785 89
+ 137 5
= 436 4787
imp 4788 89
all 4789
imp 4790 89
= 436 137
imp 4792 89
all 4793
imp 4794 89
imp 4791 4795
imp 857 4796
= 1961 5
imp 4798 89
all 4799
imp 4800 89
= 1961 18
imp 4802 89
all 4803
imp 4804 89
= 1961 17
imp 4806 89
all 4807
imp 4808 89
imp 4805 4809
imp 4801 4810
all 4811
spec 415 122 813
spec 4812 17 4813
spec 4797 158 4814
= 158 158
spec 4784 5 813
refl 158
law 4818
mp 4816 4817 4819
intro 4820
mp 4786 4815 4821
= 316 417
spec 4780 1 813
= 467 1
= 1 4778
refl 417
law 4827
subst 4826 417 418 813 4828
+ 0 467
= 1 4830
= 4830 1
+ 0 859
spec 3 859 813
= 4830 2
refl 418
law 4836
subst 4835 316 859 909 4837
subst 4832 4833 859 4834 4838
subst 4831 418 859 4839 4837
subst 4825 859 418 4840 909
subst 4825 418 417 4829 4841
mp 4823 4824 4842
intro 4843
mp 4782 4822 4844
mp 494 813 4845
intro 4846
gen 4847
mp 421 813 4848
intro 4849
dne 4850
mp 398 813 4851
intro 4852
gen 4853
mp 424 813 4854
intro 4855
dne 4856
intro 4857
gen 4858
gen 4859
mp 432 4777 4860
intro 4861
+ 5 17
= 316 4863
imp 4864 89
all 4865
imp 4866 89
= 469 18
imp 4868 89
all 4869
imp 4870 89
imp 4871 827
imp 1670 4872
= 436 18
imp 4874 89
all 4875
imp 4876 89
imp 4877 857
imp 1261 4878
all 4879
spec 410 17 813
spec 4880 1 4881
spec 4873 5 4882
mp 406 4883 813
spec 2418 1 2419
subst 827 8 13 4885 813
mp 4867 4884 4886
intro 4887
intro 4888
gen 4889
gen 4890
gen 4891
mp 416 4862 4892
intro 4893
+ 122 17
= 469 4895
imp 4896 89
all 4897
+ 137 122
+ 4899 1
= 4900 137
imp 4901 89
all 4902
imp 4903 89
spec 102 137 813
subst 4801 0 17 3548 4905
intro 4906
= 123 0
imp 4908 89
all 4909
imp 4910 89
spec 244 17 813
+ 122 137
+ 4913 1
+ 0 137
= 4914 4915
imp 4916 89
all 4917
imp 4918 89
+ 4787 1
+ 0 5
= 4920 4921
imp 4922 89
all 4923
imp 4924 89
= 138 0
imp 4926 89
all 4927
imp 4928 89
imp 4925 4929
+ 433 5
+ 4931 1
= 4932 18
imp 4933 89
all 4934
imp 4935 89
= 2820 17
imp 4937 89
all 4938
imp 4939 89
imp 4936 4940
all 4941
spec 176 17 813
spec 4942 0 4943
spec 4930 122 4944
= 4900 4915
imp 4946 89
all 4947
imp 4948 89
= 4914 4899
imp 4950 89
all 4951
imp 4952 89
+ 137 433
+ 4954 1
+ 433 137
= 4955 4956
imp 4957 89
all 4958
imp 4959 89
+ 4956 1
= 4961 5
imp 4962 89
all 4963
imp 4964 89
= 4955 5
imp 4966 89
all 4967
imp 4968 89
imp 4965 4969
imp 4960 4970
+ 0 122
+ 433 725
+ 4973 1
= 4974 17
imp 4975 89
all 4976
imp 4977 89
= 4974 5
imp 4979 89
all 4980
imp 4981 89
imp 118 4982
imp 4978 4983
all 4984
+ 17 122
spec 135 4986 813
spec 4985 4895 4987
spec 4971 4972 4988
= 4986 4895
= 4913 1
imp 4991 4969
spec 120 4986 813
spec 4992 4895 4993
= 1 4899
spec 4022 17 4023
refl 4895
law 4997
subst 4995 4895 4986 4996 4998
mp 4990 4994 4999
mp 4953 4989 5000
= 138 4915
imp 5002 89
all 5003
imp 5004 89
= 4961 433
imp 5006 89
all 5007
imp 5008 89
= 2820 5
imp 5010 89
all 5011
imp 5012 89
imp 5013 4965
imp 5009 5014
+ 725 433
+ 5016 1
= 5017 17
imp 5018 89
all 5019
imp 5020 89
= 5017 5
imp 5022 89
all 5023
imp 5024 89
imp 118 5025
imp 5021 5026
all 5027
spec 135 4895 813
spec 5028 122 5029
spec 5015 4972 5030
mp 4904 5031 813
= 122 4972
= 137 1
imp 5034 5013
spec 120 122 813
spec 5035 4972 5036
= 1 4915
spec 3 122 813
refl 4972
law 5040
subst 5038 4972 122 5039 5041
mp 5033 5037 5042
mp 5005 5032 5043
mp 4949 5001 5044
mp 4919 4945 5045
mp 4911 4912 5046
mp 309 4907 5047
intro 5048
= 2570 137
imp 5050 89
all 5051
imp 5052 89
= 4900 434
imp 5054 89
all 5055
imp 5056 89
= 4961 1325
imp 5058 89
all 5059
imp 5060 89
+ 1325 1
= 5062 5
imp 5063 89
all 5064
imp 5065 89
imp 5066 4965
imp 5061 5067
spec 5028 469 5029
spec 5068 122 5069
= 4895 469
= 4899 1
imp 5072 4965
spec 120 4895 813
spec 5073 469 5074
= 1 434
refl 469
law 5077
subst 5076 469 4895 813 5078
mp 5071 5075 5079
mp 5057 5070 5080
= 2346 137
imp 5082 89
all 5083
imp 5084 89
= 2570 1318
imp 5086 89
all 5087
imp 5088 89
* 725 122
= 5062 5090
imp 5091 89
all 5092
imp 5093 89
+ 5090 1
= 5095 5
imp 5096 89
all 5097
imp 5098 89
imp 5099 5066
imp 5094 5100
+ 4003 1
= 5102 17
imp 5103 89
all 5104
imp 5105 89
= 5102 5
imp 5107 89
all 5108
imp 5109 89
imp 118 5110
imp 5106 5111
all 5112
spec 135 469 813
spec 5113 467 5114
spec 5101 122 5115
= 2820 433
imp 5117 89
all 5118
imp 5119 89
= 2825 725
imp 5121 89
all 5122
imp 5123 89
= 5062 1327
imp 5125 89
all 5126
imp 5127 89
imp 118 5128
imp 5124 5129
= 4640 1168
imp 5131 89
all 5132
imp 5133 89
+ 4178 1
= 5135 2125
imp 5136 89
all 5137
imp 5138 89
imp 118 5139
imp 5134 5140
all 5141
= 4695 122
imp 5143 89
all 5144
imp 5145 89
+ 4351 1
= 5147 158
imp 5148 89
all 5149
imp 5150 89
imp 118 5151
imp 5146 5152
all 5153
all 5154
spec 167 137 813
spec 5155 137 5156
spec 5142 1 5157
spec 5130 5 5158
spec 107 137 813
mp 5120 5159 5160
mp 214 5161 3411
mp 5089 5116 5162
= 467 122
= 1318 1
imp 5165 5099
spec 120 467 813
spec 5166 122 5167
mp 5164 5168 813
mp 5085 5163 5169
mp 5053 5081 5170
mp 4904 5049 5171
mp 1674 813 5172
intro 5173
= 1961 137
imp 5175 89
all 5176
imp 5177 89
spec 5176 1 813
= 2106 4899
+ 1 1327
= 5181 2957
= 1327 137
imp 5182 5183
+ 1 4178
= 5185 13
= 4178 5
imp 5186 5187
all 5188
spec 46 436 813
spec 5189 122 5190
spec 5184 137 5191
= 3666 1
+ 1318 436
+ 5090 1327
= 5195 1
* 433 25
* 725 145
= 5198 1
= 5198 1961
refl 5197
law 5201
subst 5200 25 5 813 5202
subst 5199 434 4899 813 5203
= 1 5198
* 725 123
+ 5090 1961
= 5206 5207
* 1168 8
+ 2125 2004
= 5209 5210
all 5211
spec 74 433 813
spec 5212 17 5213
spec 5208 1 5214
subst 5205 5197 5194 5215 5202
subst 5196 5197 4899 5204 5216
= 3666 5181
= 1 5090
refl 1318
law 5220
subst 5219 1318 137 813 5221
refl 2106
law 5223
subst 5218 137 1318 5222 5224
subst 5193 5194 4899 5217 5225
mp 5180 5192 5226
mp 1671 5179 5227
intro 5228
mp 5178 813 5229
intro 5230
gen 5231
mp 117 813 5232
intro 5233
dne 5234
mp 1674 813 5235
intro 5236
mp 210 5174 5237
intro 5238
dne 5239
mp 1674 813 5240
intro 5241
gen 5242
mp 4898 813 5243
intro 5244
dne 5245
mp 1670 813 5246
intro 5247
gen 5248
mp 397 813 5249
intro 5250
dne 5251
intro 5252
intro 5253
gen 5254
gen 5255
gen 5256
mp 411 4894 5257
intro 5258
mp 378 813 813
intro 5260
intro 5261
mp 380 813 5262
intro 5263
dne 5264
mp 249 813 813
intro 5266
intro 5267
mp 377 5265 5268
intro 5269
dne 5270
mp 249 813 5271
mp 380 813 3717
intro 5273
dne 5274
mp 368 813 5275
imp 372 368
imp 507 5277
= 70 122
imp 5279 89
all 5280
imp 5281 89
all 5278
imp 5283 89
imp 5282 5284
imp 5285 89
imp 5286 89
imp 1074 5287
mp 5286 813 813
intro 5289
intro 5290
mp 5288 813 5291
intro 5292
dne 5293
mp 5283 813 813
intro 5295
intro 5296
mp 5285 5294 5297
intro 5298
dne 5299
spec 5278 1 5300
mp 372 5301 813
mp 368 5302 813
intro 5303
intro 5304
gen 5305
mp 384 5276 5306
intro 5307
mp 387 5272 5308
intro 5309
intro 5310
gen 5311
gen 5312
gen 5313
mp 394 5259 5314
intro 5315
+ 17 51
+ 5317 1
+ 5 51
= 5318 5319
imp 5320 89
all 5321
imp 5322 89
= 4920 18
imp 5324 89
all 5325
imp 5326 89
= 138 17
imp 5328 89
all 5329
imp 5330 89
imp 5327 5331
all 5332
spec 176 5 813
spec 5333 1 5334
spec 174 51 5335
= 179 5319
imp 5337 89
all 5338
imp 5339 89
= 5318 178
imp 5341 89
all 5342
imp 5343 89
+ 122 51
+ 5345 1
= 5346 272
imp 5347 89
all 5348
imp 5349 89
= 5346 5
imp 5351 89
all 5352
imp 5353 89
imp 1866 5354
imp 5350 5355
+ 1 51
+ 137 51
+ 5358 1
= 5359 17
imp 5360 89
all 5361
imp 5362 89
= 5359 5
imp 5364 89
all 5365
imp 5366 89
imp 118 5367
imp 5363 5368
all 5369
spec 135 5319 813
spec 5370 6 5371
spec 5356 5357 5372
= 5319 6
= 5317 1
imp 5375 5354
spec 120 5319 813
spec 5376 6 5377
+ 51 5
= 1 178
= 178 1
spec 2418 51 2419
= 1 5317
s 3938
+ 17 0
s 5385
= 5386 203
refl 5384
law 5388
subst 5387 3938 5 3940 5389
addS 5 0
law 5391
subst 5375 5384 6 5390 5392
refl 5319
law 5394
subst 5383 5319 6 5393 5395
subst 5381 5319 5379 5382 5396
refl 6
law 5398
subst 5380 6 5379 5397 5399
subst 5375 5379 6 5400 5382
mp 5374 5378 5401
mp 5344 5373 5402
= 7 5319
imp 5404 89
all 5405
imp 5406 89
imp 196 1866
imp 2842 5408
= 568 17
imp 5410 89
all 5411
imp 5412 89
imp 118 2775
imp 5413 5414
all 5415
spec 135 6 813
spec 5416 203 5417
spec 5409 5357 5418
mp 183 5419 813
= 203 5357
= 6 1
imp 5422 196
spec 120 203 813
spec 5423 5357 5424
= 1 5319
spec 15 1 813
spec 14 51 5427
refl 5357
law 5429
subst 5426 5357 260 5428 5430
= 5319 1
+ 1 0
s 5433
= 5384 203
add0 1
law 5436
refl 5434
law 5438
subst 5435 5433 1 5437 5439
addS 1 0
law 5441
subst 5432 5434 203 5440 5442
subst 5426 5357 203 5443 5430
subst 5422 5357 260 5428 5444
subst 5422 260 5357 5431 5445
mp 5421 5425 5446
mp 5407 5420 5447
mp 5340 5403 5448
mp 5323 5336 5449
intro 5450
gen 5451
gen 5452
mp 364 5316 5453
intro 5454
imp 328 89
all 5456
imp 5457 89
imp 2338 89
all 5459
imp 5460 89
spec 5459 1 813
imp 541 2338
imp 608 2370
all 5464
imp 2466 2397
all 5466
all 5467
spec 332 122 813
spec 5468 17 5469
spec 5465 5 5470
spec 5463 1 5471
mp 299 5472 813
mp 328 5462 5473
intro 5474
mp 5461 813 5475
intro 5476
gen 5477
mp 301 813 5478
intro 5479
dne 5480
mp 5458 813 5481
intro 5482
gen 5483
mp 304 3448 5484
intro 5485
dne 5486
mp 359 813 5487
intro 5488
= 5 5
imp 201 5490
+ 59 17
= 5492 17
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 196 5497
imp 5498 89
imp 264 5499
imp 5500 89
imp 5491 5501
imp 5502 89
spec 357 5 813
intro 1440
mp 5491 813 5505
mp 5500 5506 3515
intro 5507
mp 5503 5504 5508
intro 5509
mp 359 813 5510
intro 5511
mp 202 5489 5512
intro 5513
dne 5514
gen 5515
gen 5516
mp 361 5455 5517
intro 5518
mp 311 813 3552
mp 294 813 3543
spec 319 5 813
mp 298 813 2481
intro 5523
dne 5524
mp 296 5522 5525
intro 5526
mp 321 5521 5527
intro 5528
intro 5529
mp 325 5520 5530
intro 5531
intro 5532
gen 5533
gen 5534
gen 5535
gen 5536
mp 333 5519 5537
intro 5538
spec 265 1 813
mp 264 5540 813
imp 2241 89
all 5542
imp 5543 89
imp 2254 89
all 5545
imp 5546 89
subst 335 5 203 813 1440
= 7 178
imp 5549 89
all 5550
imp 5551 89
+ 2858 5
= 5553 137
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5552 5558
imp 5559 89
imp 5560 89
all 5561
spec 289 1 813
spec 288 17 5563
+ 2870 1
= 5565 433
imp 5566 89
imp 1846 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
= 7 569
imp 5576 89
all 5577
imp 5578 89
+ 574 1
= 5580 725
imp 5581 89
imp 5579 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
spec 5588 1 813
= 179 272
imp 5592 89
all 5593
imp 5594 89
imp 5595 5555
imp 5596 89
spec 5570 5 813
mp 5595 813 813
mp 5554 5599 813
intro 5600
mp 5597 5598 5601
intro 5602
mp 5572 5591 5603
intro 5604
mp 5590 813 5605
intro 5606
gen 5607
mp 5556 813 5608
intro 5609
dne 5610
intro 5611
mp 5557 813 813
intro 5613
intro 5614
mp 5559 813 5615
intro 5616
dne 5617
mp 5557 5612 5618
intro 5619
mp 5552 813 813
intro 5621
intro 5622
mp 5559 813 5623
intro 5624
dne 5625
mp 5552 5620 5626
intro 5627
mp 5560 5628 813
mp 5575 813 5629
intro 5630
gen 5631
mp 5562 5564 5632
intro 5633
dne 5634
subst 5547 203 5 5548 5635
mp 5544 813 5636
intro 5637
gen 5638
mp 206 5541 5639
intro 5640
dne 5641
intro 5642
gen 5643
gen 5644
mp 308 5539 5645
intro 5646
= 278 178
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 276 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 288 5657
all 5658
= 5553 0
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5552 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
ind 288
+ 58 0
= 5671 0
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 270 5676
imp 5677 89
spec 5667 0 813
spec 270 1 813
mp 270 813 5680
* 203 0
+ 5682 0
= 5683 0
spec 5673 0 813
* 6 0
+ 5686 0
= 5687 1
mul0 203
law 5689
add0 5682
law 5691
subst 5688 5682 0 5690 5692
mp 5684 5685 5693
intro 5694
mp 5675 5681 5695
intro 5696
mp 5678 5679 5697
intro 5698
mp 5669 5670 5699
+ 577 5
= 5701 272
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 1846 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
mp 282 813 813
intro 5712
intro 5713
mp 284 813 5714
intro 5715
dne 5716
* 569 1
+ 5718 5
= 5719 567
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5579 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
= 6 272
imp 5730 89
s 178
+ 5732 1
= 5733 567
imp 5734 89
all 5735
imp 5736 89
+ 577 178
= 5738 272
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
spec 5727 6 813
= 179 567
imp 5747 89
all 5748
imp 5749 89
imp 5381 89
s 272
+ 5752 1
= 5753 5
imp 5754 89
all 5755
imp 5756 89
imp 5751 5757
imp 1866 5758
spec 220 6 813
spec 5759 272 5760
mp 5750 5761 813
mp 5731 5762 813
mp 5737 813 5763
+ 277 6
= 5765 178
spec 5740 1 813
+ 574 178
= 5768 1
s 278
+ 574 17
s 5771
= 5772 203
refl 5770
law 5774
subst 5773 278 17 813 5775
addS 277 5
law 5777
subst 5769 5770 178 5776 5778
mp 5766 5767 5779
intro 5780
mp 5742 5764 5781
intro 5782
mp 5745 5746 5783
intro 5784
mp 5729 813 5785
intro 5786
+ 577 0
= 5788 272
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 2771 5793
imp 5794 89
spec 5727 0 813
spec 270 122 813
mp 2771 813 5797
* 272 203
+ 5799 0
= 5800 178
spec 5790 203 813
+ 3290 0
= 5803 1
+ 277 272
= 3133 1
+ 64 1
+ 64 178
= 5807 5808
= 1 567
subst 5380 6 272 813 5399
refl 272
law 5812
subst 5810 272 6 5811 5813
+ 58 6
refl 5815
law 5816
subst 5809 6 272 5814 5817
subst 5806 5765 178 5779 5818
mulS 272 1
law 5820
add0 5799
law 5822
subst 5804 5799 5805 5821 5823
subst 5804 5805 178 5819 5824
mp 5801 5802 5825
intro 5826
mp 5792 5798 5827
intro 5828
mp 5795 5796 5829
intro 5830
mp 5729 813 5831
intro 5832
mp 5731 5787 5833
intro 5834
dne 5835
mp 5729 813 5836
intro 5837
gen 5838
mp 281 5717 5839
intro 5840
dne 5841
intro 5842
mp 276 813 813
intro 5844
intro 5845
mp 284 813 5846
intro 5847
dne 5848
mp 276 5843 5849
mp 5711 813 5850
intro 5851
gen 5852
mp 287 813 5853
intro 5854
dne 5855
intro 5856
gen 5857
mp 5659 5700 5858
gen 5859
mp 290 5647 5860
intro 5861
gen 3539
mp 271 5862 5863
intro 5864
spec 208 1 813
mp 202 5866 3513
intro 5867
gen 5868
mp 266 5865 5869
intro 5870
mp 102 813 1447
spec 92 1 813
mp 92 813 5873
intro 813
intro 5875
gen 5876
mp 252 5874 5877
intro 5878
mp 255 5872 5879
intro 5880
gen 5881
mp 259 5871 5882
intro 5883
spec 224 1 813
spec 223 0 5885
mp 243 5886 813
mp 112 5887 3442
intro 5888
gen 5889
mp 245 5884 5890
intro 5891
imp 127 89
= 231 230
= 123 137
imp 5895 89
all 5896
imp 5897 89
= 230 1474
imp 5899 1922
imp 5898 5900
= 1474 231
imp 5902 609
imp 5331 5903
all 5904
spec 236 5 813
spec 5905 17 5906
spec 5901 1 5907
imp 1856 89
imp 5909 1829
spec 216 17 813
spec 5910 5 5911
mp 5893 5912 813
mp 687 5908 5913
* 122 6
= 1 5915
refl 230
law 5917
subst 5916 230 231 813 5918
mp 5894 5914 5919
subst 335 5 17 5920 1440
mp 37 813 5921
intro 5922
= 1474 230
= 122 17
imp 5924 5925
imp 142 5926
* 137 203
= 5928 231
imp 5929 2575
imp 4940 5930
all 5931
spec 236 17 813
spec 5932 5 5933
spec 5927 1 5934
mp 127 5935 813
mp 232 5936 813
mp 37 813 5937
intro 5938
mp 5893 5923 5939
intro 5940
dne 5941
intro 5942
gen 5943
gen 5944
gen 5945
mp 240 5892 5946
intro 5947
* 1 6
= 5949 0
= 137 138
+ 137 0
= 1 5952
refl 2285
law 5954
subst 5953 2285 122 2287 5955
subst 5951 0 1 3511 5956
subst 5034 123 17 813 5957
intro 5958
= 5807 0
+ 1100 1
= 5961 0
imp 5962 201
spec 228 64 813
spec 5963 1 5964
+ 1100 5
= 5966 1
* 5 178
= 1 5968
mulS 1 5
law 5970
refl 5949
law 5972
subst 5969 5949 5807 5971 5973
subst 5967 5949 0 813 5974
mp 5960 5965 5975
mp 201 5959 5976
intro 5977
+ 5915 5949
+ 5915 0
= 5979 5980
+ 1 5968
= 5982 5433
= 5968 0
imp 5983 5984
* 17 272
+ 1 5986
= 5987 13
= 5986 5
imp 5988 5989
all 5990
spec 46 5949 813
spec 5991 0 5992
spec 5985 5915 5993
* 137 178
+ 5995 5968
= 5996 1
* 123 6
* 4787 178
= 5999 1
* 17 6
* 122 178
= 6002 1
+ 5995 0
= 1 6004
add0 5915
law 6006
refl 5980
law 6008
subst 6005 5980 5915 6007 6009
= 1 5995
refl 5915
law 6012
subst 6011 5915 6001 813 6013
subst 6003 5915 5980 6010 6014
* 1 178
= 5999 6016
refl 5998
law 6018
subst 6017 123 17 813 6019
subst 6000 6001 5980 6015 6020
+ 822 122
+ 64 6022
+ 1 6023
= 1 5999
* 4439 5379
+ 5 137
+ 51 17
* 6027 6028
= 6029 1
+ 1 64
+ 6031 6022
+ 5 1100
+ 6033 1
+ 5 5961
= 6034 6035
spec 23 1 813
spec 22 64 6037
spec 6036 6022 6038
* 1 5379
* 122 5379
+ 6040 6041
* 5 6028
* 137 6028
+ 6043 6044
= 6045 1
+ 6031 6041
+ 6033 6044
= 6048 6034
= 6044 1
+ 122 822
spec 4022 822 4023
* 122 51
+ 6053 158
+ 1009 156
= 6055 1
+ 122 158
+ 137 156
= 6058 138
refl 6057
law 6060
subst 6059 158 822 1517 6061
+ 1 156
= 6055 6063
spec 53 122 813
refl 6054
law 6066
subst 6064 6053 122 6065 6067
subst 6056 6057 6051 6062 6068
* 137 260
+ 1009 469
= 6070 6071
* 433 8
+ 434 436
= 6073 6074
all 6075
spec 74 122 813
spec 6076 51 6077
spec 6072 5 6078
subst 6050 6054 6051 6069 6079
subst 6050 6051 6022 6052 6080
refl 6047
law 6082
subst 6049 6041 6022 6081 6083
+ 1 6044
= 6045 6085
= 6043 1
+ 52 64
* 5 51
+ 6089 1100
+ 1 1100
= 6090 6091
spec 53 1 813
refl 6088
law 6094
subst 6092 52 1 6093 6095
* 5 260
+ 6089 59
= 6097 6098
spec 74 1 813
spec 73 51 6100
spec 6099 5 6101
subst 6087 6088 6031 6096 6102
refl 6042
law 6104
subst 6086 6040 6031 6103 6105
subst 6046 6047 6032 6084 6106
* 6027 1
+ 59 469
= 6108 6109
spec 80 1 813
spec 79 122 6111
spec 6110 5379 6112
subst 6030 6042 6032 6107 6113
subst 6030 6032 6024 6039 6114
* 4439 6
* 6027 178
= 6117 6108
refl 6116
law 6119
subst 6118 6 5379 5397 6120
spec 4022 1 4023
subst 6017 123 4439 6122 6019
subst 6000 6116 6026 6121 6123
subst 6000 6026 6024 6115 6124
subst 6025 5998 6024 6125 6019
+ 6022 6031
+ 744 137
+ 6128 6033
= 6129 1
+ 64 122
+ 1 6131
+ 822 6132
+ 1100 137
+ 5 6134
+ 744 6135
= 6136 1
+ 822 6131
+ 1 6138
+ 744 6134
+ 5 6140
= 6141 8
+ 744 5961
+ 744 1
+ 1100 6144
= 6143 6145
+ 1163 8
+ 1163 1
+ 5 6148
= 6147 6149
all 6150
spec 34 822 813
spec 6151 64 6152
spec 6146 122 6153
refl 6139
law 6155
subst 6142 6138 6023 6154 6156
+ 744 8
+ 5 6144
= 6158 6159
spec 6151 1 6152
spec 6160 6131 6161
subst 6137 6139 6024 6157 6162
+ 122 6031
+ 822 6164
+ 137 6033
+ 744 6166
= 6167 6144
= 6166 1
+ 122 64
+ 1 6170
+ 137 1100
+ 5 6172
= 6173 8
spec 4022 64 4023
refl 6171
law 6176
subst 6174 6170 6131 6175 6177
+ 137 8
+ 5 138
= 6179 6180
+ 433 8
+ 5 2820
= 6182 6183
all 6184
spec 34 122 813
spec 6185 1 6186
spec 6181 64 6187
subst 6169 6171 6132 6178 6188
refl 6165
law 6190
subst 6168 6164 6132 6189 6191
+ 6128 1
+ 744 138
= 6193 6194
+ 1163 5
+ 6196 1
= 6197 6147
all 6198
spec 23 822 813
spec 6199 122 6200
spec 6195 6031 6201
subst 6130 6165 6133 6192 6202
subst 6130 6133 6024 6163 6203
+ 6022 5949
+ 6128 5968
= 6206 6193
= 5968 1
= 5968 59
subst 6209 6 5379 5397 5973
subst 6208 6040 6031 6103 6210
refl 6205
law 6212
subst 6207 5949 6031 6211 6213
= 5996 5982
= 5995 1
= 5995 469
subst 6217 6 5379 5397 6013
subst 6216 6041 6022 6081 6218
refl 5979
law 6220
subst 6215 5915 6022 6219 6221
subst 5997 6205 6127 6214 6222
subst 5997 6127 6024 6204 6223
subst 5997 6024 5998 6126 6224
subst 5997 5998 5980 6021 6225
mp 5981 5994 6226
mp 5950 5978 6227
mp 5925 813 6228
intro 6229
gen 6230
mp 126 813 6231
intro 6232
dne 6233
intro 6234
intro 6235
gen 6236
gen 6237
gen 6238
mp 237 5948 6239
intro 6240
+ 5 203
= 6242 0
= 203 0
imp 6243 6244
imp 227 6245
all 6246
= 5433 0
imp 6248 3489
ind 227
mp 6249 6250 3505
= 9 0
nz 8
law 6253
s 18
= 6255 1
+ 17 6
= 1 6257
addS 5 1
law 6259
refl 6242
law 6261
subst 6258 6242 9 6260 6262
subst 6256 6242 0 813 6263
mp 6252 6254 6264
intro 6265
dne 6266
intro 6267
intro 6268
gen 6269
mp 6247 6251 6270
gen 6271
mp 229 6241 6272
intro 6273
= 179 17
imp 6275 89
all 6276
imp 6277 89
spec 191 5 813
spec 5416 1 5417
spec 1868 5 6280
imp 611 1866
imp 131 6282
spec 220 5 813
spec 6283 1 6284
mp 118 6285 813
mp 197 6286 813
mp 196 6281 6287
mp 214 6288 813
mp 6278 6279 6289
intro 6290
dne 6291
intro 6292
intro 6293
gen 6294
gen 6295
mp 225 6274 6296
intro 6297
mp 202 5866 813
= 568 122
imp 6300 89
all 6301
imp 6302 89
spec 6301 1 813
+ 567 5
= 6305 1
= 1 143
refl 145
law 6308
subst 6307 145 17 813 6309
subst 310 17 145 6310 3547
= 6305 138
+ 51 4439
+ 122 203
+ 137 6
= 1 6315
= 6315 1
+ 122 260
+ 137 5379
= 6319 1
+ 51 123
+ 51 4787
= 6322 260
refl 6321
law 6324
subst 6323 123 4439 6122 6325
+ 137 260
+ 51 138
= 6327 6328
spec 6185 51 6186
spec 6329 1 6330
subst 6320 6321 6313 6326 6331
= 6315 138
refl 6314
law 6334
subst 6333 203 260 5445 6335
subst 6317 6318 6313 6332 6336
subst 6316 6314 6313 6337 6335
+ 51 122
+ 6339 1
+ 51 137
+ 6341 5
= 6342 1
+ 6341 1
= 6344 6328
+ 5379 1
+ 51 8
= 6346 6347
all 6348
spec 23 51 813
spec 6349 122 6350
spec 6345 1 6351
subst 6343 6321 6313 6326 6352
= 6305 13
= 567 1
spec 4022 51 4023
= 1 5358
= 5358 1
s 2285
s 5952
= 6360 203
refl 6359
law 6362
subst 6361 2285 122 2287 6363
addS 122 0
law 6365
subst 6358 6359 272 6364 6366
refl 5345
law 6368
subst 6357 5345 272 6367 6369
subst 6355 5345 6339 6356 6370
refl 589
law 6372
subst 6354 272 6339 6371 6373
subst 6306 6340 6313 6353 6374
subst 6306 6313 6314 6338 6375
subst 6312 203 5 5548 6376
subst 6306 145 17 6311 6377
mp 1859 6304 6378
intro 6379
mp 6303 813 6380
intro 6381
gen 6382
mp 206 6299 6383
intro 6384
dne 6385
mp 1862 813 6386
intro 6387
= 122 123
= 1 2285
add0 17
law 6391
refl 5385
law 6393
subst 6390 5385 17 6392 6394
subst 6389 0 1 3511 6395
subst 2549 25 5 813 6396
mp 37 813 6397
intro 6398
dne 6399
mp 1862 813 6400
intro 6401
mp 202 6388 6402
intro 6403
dne 6404
mp 1862 813 6405
intro 6406
gen 6407
mp 117 813 6408
intro 6409
dne 6410
intro 6411
intro 6412
gen 6413
gen 6414
mp 221 6298 6415
intro 6416
imp 196 89
= 8 178
imp 6419 89
all 6420
imp 6421 89
imp 6418 6422
all 6423
imp 216 6424
all 6425
imp 112 89
imp 6427 243
all 6428
ind 216
mp 112 813 3442
intro 6431
dne 6432
intro 6433
gen 6434
mp 6429 6430 6435
= 8 567
imp 6437 89
all 6438
imp 6439 89
spec 185 1 813
spec 184 17 6441
spec 5910 1 813
imp 1856 2803
spec 185 17 813
spec 6444 1 6445
mp 131 6446 813
subst 2775 203 5 5548 6447
mp 1862 813 6448
intro 6449
mp 3403 6443 6450
mp 3407 6442 6451
subst 6440 203 5 5548 6452
mp 1757 813 6453
intro 6454
gen 6455
mp 206 6299 6456
intro 6457
dne 6458
mp 6422 813 6459
intro 6460
= 8 272
imp 6462 89
all 6463
imp 6464 89
spec 112 6 813
subst 6465 0 1 3511 6466
mp 6422 813 6467
intro 6468
mp 202 6461 6469
intro 6470
dne 6471
intro 6472
gen 6473
intro 6474
gen 6475
mp 6426 6436 6476
mp 217 6417 6477
intro 6478
imp 6244 89
= 6 203
imp 6481 89
all 6482
imp 6483 89
imp 6480 6484
imp 208 6485
all 6486
imp 3489 89
= 0 203
imp 6489 89
all 6490
imp 6491 89
imp 6488 6492
ind 208
mp 3489 813 1894
intro 6495
dne 6496
intro 6497
mp 6493 6494 6498
= 203 203
spec 6482 1 813
refl 203
law 6502
mp 6500 6501 6503
intro 6504
intro 6505
intro 6506
gen 6507
mp 6487 6499 6508
mp 209 6479 6509
intro 6510
mp 196 6281 813
spec 120 1 813
spec 119 5 6513
subst 335 5 1 813 1440
mp 1804 6514 6515
mp 214 6512 6516
mp 6278 6279 6517
intro 6518
intro 6519
gen 6520
gen 6521
mp 200 6511 6522
intro 6523
nz 1
law 6525
= 6242 3938
+ 1 6
= 6528 5433
= 6 0
imp 6529 6530
+ 1 178
= 6532 13
= 178 5
imp 6533 6534
all 6535
spec 46 203 813
spec 6536 0 6537
spec 6531 5 6538
= 6257 1
+ 178 5
= 6541 1
= 1 5385
refl 3938
law 6544
subst 6543 3938 5 3940 6545
subst 6542 5 3938 6546 813
+ 51 13
= 1 6541
+ 6028 5
= 6550 1
+ 51 18
= 6552 260
refl 6347
law 6554
subst 6553 8 13 4885 6555
+ 6028 1
+ 51 25
= 6557 6558
spec 6349 5 6350
spec 6559 1 6560
subst 6551 6347 6548 6556 6561
= 6541 13
refl 7
law 6564
subst 6563 6 5379 5397 6565
subst 6542 6346 6548 6562 6566
subst 6549 7 6548 6567 6565
+ 5 260
+ 17 5379
= 6570 1
+ 17 260
= 6572 6558
+ 122 8
+ 5 123
= 6574 6575
all 6576
spec 34 5 813
spec 6577 51 6578
spec 6573 1 6579
subst 6571 6347 6548 6556 6580
= 6257 25
subst 6582 203 260 5445 6262
subst 6540 6569 6548 6581 6583
subst 6540 6548 7 6568 6584
subst 6540 7 3938 6547 6585
mp 6527 6539 6586
mp 6244 6526 6587
mp 89 813 6588
intro 6589
gen 6590
mp 189 813 6591
intro 6592
dne 6593
intro 6594
gen 6595
mp 192 6524 6596
intro 6597
spec 2840 1 813
+ 272 5
= 6600 203
= 1 145
refl 25
law 6603
subst 6602 25 5 813 6604
subst 335 5 25 6605 1440
= 6600 1
+ 51 42
s 25
s 145
= 1 6610
= 6610 1
+ 42 51
+ 4404 51
= 6614 1
+ 1 6028
= 6569 6347
spec 34 1 813
spec 33 51 6618
spec 6617 17 6619
+ 1 5317
+ 5 5345
= 6622 8
spec 4440 51 4441
refl 6621
law 6625
subst 6623 5317 6028 6624 6626
+ 4404 1
= 6628 6575
spec 22 17 6037
spec 6629 51 6630
subst 6615 6621 6616 6627 6631
subst 6615 6616 6608 6620 6632
s 42
= 1 6614
+ 42 0
s 6636
+ 4404 0
s 6638
= 6639 203
add0 42
law 6641
refl 6637
law 6643
subst 6640 6636 42 6642 6644
addS 42 0
law 6646
subst 6615 6637 6634 6645 6647
refl 6613
law 6649
subst 6635 6613 6634 6648 6650
= 6610 203
refl 6609
law 6653
subst 6652 25 42 4442 6654
subst 6612 6634 6613 6651 6655
subst 6612 6613 6608 6633 6656
subst 6611 6609 6608 6657 6654
+ 6339 5
= 6659 1
+ 51 145
= 6661 260
refl 6558
law 6663
subst 6662 25 42 4442 6664
= 6340 6321
spec 6349 17 6350
spec 6666 1 6667
subst 6660 6558 6608 6665 6668
= 6600 13
= 272 1
= 1 5345
= 5345 1
= 6359 203
refl 5386
law 6675
subst 6674 5385 17 6392 6676
addS 17 0
law 6678
subst 6673 5386 178 6677 6679
refl 5317
law 6681
subst 6672 5317 178 6680 6682
subst 6671 5317 6028 6624 6683
refl 179
law 6685
subst 6670 178 6028 6684 6686
subst 6607 6557 6608 6669 6687
subst 6607 6608 6609 6658 6688
subst 6601 25 5 6606 6689
mp 180 6599 6690
intro 6691
mp 2842 813 6692
intro 6693
gen 6694
mp 117 813 6695
intro 6696
dne 6697
intro 6698
gen 6699
gen 6700
mp 186 6598 6701
intro 6702
spec 140 1 813
+ 123 5
= 6705 18
= 4920 123
= 4787 122
imp 6707 6708
+ 433 17
+ 6710 1
= 6711 8
= 6710 5
imp 6712 6713
all 6714
spec 40 123 813
spec 6715 17 6716
spec 6709 5 6717
+ 4787 17
= 6719 1
+ 1 4404
+ 143 5
= 1 6722
= 6722 1
+ 4706 5
= 6725 1
+ 5 4439
spec 6577 1 6578
spec 32 122 6728
+ 17 4787
= 6730 25
refl 6575
law 6732
subst 6731 123 4439 6122 6733
+ 4706 1
+ 17 138
= 6735 6736
= 169 6574
all 6738
spec 23 5 813
spec 6739 122 6740
spec 6737 1 6741
subst 6726 6575 6727 6734 6742
subst 6726 6727 6721 6729 6743
= 6722 13
refl 169
law 6746
subst 6745 145 4404 4731 6747
subst 6724 6628 6721 6744 6748
subst 6723 169 6721 6749 6747
+ 4439 5
+ 6027 17
= 6752 1
+ 1 145
+ 5 143
= 6755 8
refl 6754
law 6757
subst 6756 145 4404 4731 6758
+ 6027 1
= 6760 6180
spec 22 122 6037
spec 6761 5 6762
subst 6753 6754 6721 6759 6763
= 6719 42
refl 6705
law 6766
subst 6765 123 4439 6122 6767
subst 6720 6751 6721 6764 6768
subst 6720 6721 169 6750 6769
subst 6720 169 18 813 6770
mp 6706 6718 6771
mp 124 6704 6772
intro 6773
mp 142 813 6774
intro 6775
gen 6776
mp 172 813 6777
intro 6778
dne 6779
intro 6780
gen 6781
gen 6782
gen 6783
mp 177 6703 6784
intro 6785
+ 1478 1
= 6787 156
imp 6788 89
all 6789
imp 6790 89
* 725 137
+ 6792 1
= 6793 1478
imp 6794 89
all 6795
imp 6796 89
+ 822 469
+ 1478 6798
= 6799 156
spec 6795 6798 813
+ 744 64
+ 6792 6802
= 6803 859
+ 725 17
= 1 6805
refl 4931
law 6807
subst 6806 4931 137 813 6808
subst 2358 137 4931 6809 2971
* 6805 5
+ 744 6811
+ 6792 6812
* 6805 1
= 6813 6814
= 1 4787
refl 123
law 6817
subst 6816 123 17 813 6818
subst 310 17 123 6819 3547
= 6813 1
+ 822 1163
+ 905 6822
+ 64 6823
* 4931 123
* 6805 4787
= 1 6826
= 6826 1
+ 5 433
* 6829 4439
+ 17 725
* 6831 6027
= 6832 1
+ 64 822
+ 905 1163
+ 6834 6835
+ 1100 744
+ 4154 1174
+ 6837 6838
= 6839 1
+ 822 6835
+ 64 6841
+ 744 6838
+ 1100 6843
= 6844 5961
+ 4154 1
+ 744 6846
+ 4154 6144
= 6847 6848
spec 6151 905 6152
spec 6849 1163 6850
refl 6842
law 6852
subst 6845 6841 6823 6851 6853
+ 6837 1
= 6855 6145
+ 749 5
+ 6857 1
+ 749 8
= 6858 6859
all 6860
spec 23 64 813
spec 6861 822 6862
spec 6856 6835 6863
subst 6840 6842 6824 6854 6864
* 5 4439
* 433 4439
+ 6866 6867
* 17 6027
* 725 6027
+ 6869 6870
= 6871 1
+ 6834 6867
+ 6837 6870
= 6874 6855
= 6870 1
+ 436 1478
+ 1327 6792
= 6878 1
+ 905 1478
+ 4154 6792
= 6881 6846
= 1961 4040
spec 66 433 813
spec 6883 122 6884
refl 6880
law 6886
subst 6882 1478 1163 6885 6887
+ 1 6792
= 6878 6889
spec 6883 1 6884
refl 6877
law 6892
subst 6890 436 905 6891 6893
subst 6879 6880 6835 6888 6894
* 725 8
+ 1327 1961
= 6896 6897
spec 5212 1 5213
spec 6898 122 6899
subst 6876 6877 6835 6895 6900
refl 6873
law 6902
subst 6875 6867 6835 6901 6903
+ 1 6870
= 6871 6905
= 6869 1
+ 59 822
+ 69 744
+ 1 744
= 6909 6910
= 70 858
spec 66 5 813
spec 6912 1 6913
refl 6908
law 6915
subst 6911 59 64 6914 6916
* 122 8
+ 158 316
= 6918 6919
all 6920
spec 74 5 813
spec 6921 1 6922
spec 72 122 6923
subst 6907 6908 6834 6917 6924
refl 6868
law 6926
subst 6906 6866 6834 6925 6927
subst 6872 6873 6836 6904 6928
* 6831 1
+ 70 1961
= 6930 6931
* 145 1
+ 316 59
= 6933 6934
all 6935
spec 80 5 813
spec 6936 433 6937
spec 6932 4439 6938
subst 6833 6868 6836 6929 6939
subst 6833 6836 6824 6865 6940
* 6829 123
* 6831 4787
= 6943 6930
refl 6942
law 6945
subst 6944 123 4439 6122 6946
* 1 4787
= 6826 6948
spec 4511 5 4512
refl 6825
law 6951
subst 6949 4931 6829 6950 6952
subst 6828 6942 6830 6947 6953
subst 6828 6830 6824 6941 6954
subst 6827 6825 6824 6955 6952
+ 905 822
+ 64 6957
+ 1163 6958
+ 4154 744
+ 1100 6960
+ 1174 6961
= 6962 1
+ 1163 6957
+ 64 6964
+ 1174 6960
+ 1100 6966
= 6967 5961
= 6966 1
+ 1163 822
+ 905 6970
+ 1174 744
+ 4154 6972
= 6973 6846
+ 1174 1
+ 1 1174
= 6975 6976
spec 15 1163 813
spec 6977 822 6978
refl 6971
law 6980
subst 6974 6970 6822 6979 6981
+ 1174 6846
+ 4154 6975
= 6983 6984
+ 1276 8
+ 1276 1
+ 5 6987
= 6986 6988
all 6989
spec 34 1163 813
spec 6990 905 6991
spec 6985 822 6992
subst 6969 6971 6823 6982 6993
refl 6965
law 6995
subst 6968 6964 6823 6994 6996
+ 1174 5961
+ 1100 6975
= 6998 6999
spec 6990 64 6991
spec 7000 6957 7001
subst 6963 6965 6824 6997 7002
* 4931 1
+ 822 7004
+ 1163 7005
+ 1174 6812
= 7007 6975
= 6812 1
+ 64 905
+ 822 7010
+ 1100 4154
+ 744 7012
= 7013 1
+ 822 905
+ 64 7015
+ 744 4154
+ 1100 7017
= 7018 5961
= 6144 6910
spec 15 822 813
spec 7020 905 7021
refl 7016
law 7023
subst 7019 7015 6957 7022 7024
spec 6146 905 6153
subst 7014 7016 6958 7025 7026
= 6812 6144
= 6811 1
* 6829 1
* 6831 5
= 7031 1
+ 59 436
+ 69 1327
= 7034 1
+ 64 436
+ 1100 1327
= 7037 5961
refl 7036
law 7039
subst 7038 436 905 6891 7040
= 7034 5181
refl 7033
law 7043
subst 7042 59 64 6914 7044
subst 7035 7036 7010 7041 7045
spec 6932 1 6938
subst 7032 7033 7010 7046 7047
= 6811 64
refl 7004
law 7050
subst 7049 4931 6829 6950 7051
subst 7029 7030 7010 7048 7052
refl 7005
law 7054
subst 7028 7004 7010 7053 7055
subst 7009 7011 6958 7027 7056
refl 7006
law 7058
subst 7008 7005 6958 7057 7059
+ 1 6812
= 6813 7061
+ 1478 7005
refl 7063
law 7064
subst 7062 1478 1163 6885 7065
subst 6821 7006 6959 7060 7066
subst 6821 6959 6824 7003 7067
subst 6821 6824 6825 6956 7068
subst 6815 123 17 6820 7069
subst 6804 4931 137 6810 7070
mp 6800 6801 7071
intro 7072
mp 6797 813 7073
intro 7074
gen 7075
mp 126 813 7076
intro 7077
dne 7078
mp 6791 813 7079
intro 7080
gen 7081
mp 141 813 7082
intro 7083
dne 7084
intro 7085
intro 7086
gen 7087
gen 7088
gen 7089
gen 7090
mp 168 6786 7091
intro 7092
+ 433 122
+ 7094 1
= 7095 143
imp 7096 89
all 7097
imp 7098 89
+ 725 137
+ 7100 1
= 7101 7094
imp 7102 89
all 7103
imp 7104 89
+ 7094 8
= 7106 143
spec 7103 8 813
+ 7100 18
= 7109 4439
+ 6805 1
= 7109 7111
= 7109 1
+ 122 433
+ 5 7114
+ 1 7115
+ 4931 123
+ 6805 4787
= 1 7118
= 7118 1
+ 6829 4439
+ 6831 6027
= 7122 1
+ 1 7114
+ 5 7124
spec 32 7114 6728
+ 433 4439
+ 5 7127
+ 725 6027
+ 17 7129
= 7130 25
= 7129 1
+ 1 7094
+ 5 7100
= 7134 8
spec 4511 122 4512
refl 7133
law 7137
subst 7135 7094 7114 7136 7138
+ 1168 8
+ 5 4640
= 7140 7141
all 7142
spec 34 433 813
spec 7143 1 7144
spec 4395 122 7145
subst 7132 7133 7124 7139 7146
refl 7128
law 7148
subst 7131 7127 7124 7147 7149
+ 6831 1
+ 17 2825
= 7151 7152
spec 6739 433 6740
spec 7153 4439 7154
subst 7123 7128 7125 7150 7155
subst 7123 7125 7116 7126 7156
+ 6829 123
+ 6831 4787
= 7159 7151
refl 7158
law 7161
subst 7160 123 4439 6122 7162
+ 1 4787
= 7118 7164
refl 7117
law 7166
subst 7165 4931 6829 6950 7167
subst 7120 7158 7121 7163 7168
subst 7120 7121 7116 7157 7169
subst 7119 7117 7116 7170 7167
+ 7114 13
+ 137 725
+ 7173 4863
= 7174 1
+ 1 6829
+ 122 7176
+ 5 6831
+ 137 7178
= 7179 1
+ 122 6829
+ 1 7181
+ 137 6831
+ 5 7183
= 7184 8
+ 137 25
= 7186 6736
spec 6185 5 6186
spec 7187 433 7188
refl 7182
law 7190
subst 7185 7181 7115 7189 7191
spec 6181 6829 6187
subst 7180 7182 7116 7192 7193
+ 433 13
+ 122 7195
+ 725 4863
+ 137 7197
= 7198 138
= 7197 1
+ 1 4931
+ 5 6805
= 7202 8
refl 7201
law 7204
subst 7203 4931 6829 6950 7205
spec 4395 5 7145
subst 7200 7201 7176 7206 7207
refl 7196
law 7209
subst 7199 7195 7176 7208 7210
+ 7173 1
+ 137 2825
= 7212 7213
= 4932 6182
all 7215
spec 23 122 813
spec 7216 433 7217
spec 7214 13 7218
subst 7175 7196 7177 7211 7219
subst 7175 7177 7116 7194 7220
+ 7114 8
+ 7173 18
= 7223 7212
refl 7222
law 7225
subst 7224 8 13 4885 7226
+ 1 18
= 7109 7228
refl 7106
law 7230
subst 7229 7094 7114 7136 7231
subst 7113 7222 7172 7227 7232
subst 7113 7172 7116 7221 7233
subst 7113 7116 7117 7171 7234
subst 7112 123 17 6820 7235
subst 7110 4931 137 6810 7236
mp 7107 7108 7237
intro 7238
mp 7105 813 7239
intro 7240
gen 7241
mp 126 813 7242
intro 7243
dne 7244
mp 7099 813 7245
intro 7246
gen 7247
mp 141 813 7248
intro 7249
dne 7250
intro 7251
intro 7252
gen 7253
gen 7254
gen 7255
gen 7256
mp 155 7093 7257
intro 7258
= 6179 17
spec 2822 8 813
+ 433 18
= 7262 1
= 7262 13
= 1 6710
refl 4787
law 7266
subst 7265 4787 122 813 7267
refl 122
law 7269
subst 2195 122 4787 7268 7270
+ 1 6027
+ 6710 5
= 1 7273
= 7273 1
+ 17 433
+ 7276 5
= 7277 1
+ 5 2957
spec 32 137 6728
+ 17 4931
= 7281 25
spec 4146 1 4147
refl 6180
law 7284
subst 7282 138 2957 7283 7285
+ 7276 1
+ 17 2820
= 7287 7288
spec 6739 137 6740
spec 7289 1 7290
subst 7278 6180 7279 7286 7291
subst 7278 7279 7272 7280 7292
= 7273 13
spec 4146 5 4147
refl 4920
law 7296
subst 7294 4787 6027 7295 7297
subst 7275 6760 7272 7293 7298
subst 7274 4920 7272 7299 7297
+ 137 13
+ 433 4863
= 7302 1
+ 5 6710
= 7304 8
refl 7164
law 7306
subst 7305 4787 6027 7295 7307
spec 4396 1 4397
spec 6184 5 7309
subst 7303 7164 7272 7308 7310
= 7262 2820
refl 6179
law 7313
subst 7312 8 13 4885 7314
subst 7263 7301 7272 7311 7315
subst 7263 7272 4920 7300 7316
subst 7264 4787 122 7271 7317
subst 7263 123 17 6820 7318
mp 7260 7261 7319
intro 7320
mp 2824 813 7321
intro 7322
gen 7323
mp 126 813 7324
intro 7325
dne 7326
mp 5331 813 7327
intro 7328
gen 7329
mp 126 813 7330
intro 7331
dne 7332
intro 7333
intro 7334
gen 7335
gen 7336
gen 7337
mp 136 7259 7338
intro 7339
= 3938 1
spec 116 0 813
= 5385 1
subst 7343 5 1 813 3940
mp 7341 7342 7344
intro 7345
intro 7346
gen 7347
gen 7348
mp 121 7340 7349
intro 7350
spec 110 1 813
mp 3 7352 2496
intro 7353
gen 7354
mp 113 7351 7355
intro 7356
= 5433 1
spec 105 0 813
mp 7358 7359 5437
intro 7360
gen 7361
mp 108 7357 7362
intro 7363
* 1 0
= 7365 0
spec 100 0 813
mul0 1
law 7368
mp 7366 7367 7369
intro 7370
gen 7371
mp 103 7364 7372
intro 7373
spec 95 1 813
spec 56 1 813
mp 56 7375 7376
intro 7377
gen 7378
mp 98 7374 7379
intro 7380
spec 90 51 813
mp 53 7382 6093
intro 7383
gen 7384
mp 93 7381 7385
intro 7386
* 69 203
* 17 231
= 7388 7389
imp 84 7390
all 7391
* 59 0
* 5 7365
= 7393 7394
ind 84
* 69 0
= 7397 1
= 2274 70
= 1 3491
refl 7365
law 7401
subst 7400 7365 0 7369 7402
refl 3491
law 7404
subst 7399 0 7365 7403 7405
= 1 2274
mul0 5
law 7408
subst 7407 3491 0 7409 7405
subst 1885 3491 7394 7406 7410
mul0 59
law 7412
subst 7398 0 7394 7411 7413
mp 7395 7396 7414
* 536 6
= 7416 1
+ 82 69
* 536 5
+ 7419 536
= 7420 1
+ 83 69
* 122 69
+ 7423 536
= 7424 1
+ 59 5
* 17 7426
+ 69 17
* 122 7428
= 7429 316
= 1 6001
mulS 5 1
law 7432
refl 231
law 7434
subst 7431 231 7426 7433 7435
refl 7427
law 7437
subst 7430 7426 231 7436 7438
= 1 7429
* 122 295
+ 7423 316
= 7441 7442
* 137 8
+ 467 469
= 7444 7445
all 7446
spec 74 17 813
spec 7447 59 7448
spec 7443 5 7449
subst 7440 7427 7422 7450 7438
subst 7425 7427 7389 7439 7451
+ 1 536
= 7420 7453
refl 7418
law 7455
subst 7454 82 83 813 7456
subst 7421 7422 7389 7452 7457
mulS 69 1
law 7459
subst 7417 7418 7389 7458 7460
intro 7461
gen 7462
mp 7392 7415 7463
gen 7464
gen 7465
mp 87 7387 7466
intro 7467
* 4895 5
= 7469 1
* 1 18
* 5 4895
= 7472 1
+ 858 64
+ 822 1100
= 7475 1
+ 70 64
+ 158 1100
= 7478 2234
spec 66 1 813
spec 65 5 7480
refl 7477
law 7482
subst 7479 64 59 7481 7483
= 7475 6091
spec 65 17 7480
refl 7474
law 7487
subst 7485 858 70 7486 7488
subst 7476 7477 77 7484 7489
* 5 123
+ 822 59
= 7491 7492
spec 73 17 6100
spec 7493 5 7494
subst 7473 7474 77 7490 7495
* 4895 1
* 1 4895
= 7497 7498
spec 66 18 813
spec 7499 1 7500
subst 7470 7471 77 7496 7501
gen 7502
gen 7503
gen 7504
mp 81 7468 7505
intro 7506
* 17 6242
+ 69 230
= 7508 7509
imp 72 7510
all 7511
* 5 5433
+ 59 3491
= 7513 7514
ind 72
* 17 3938
= 7517 1
= 69 1
+ 59 0
+ 69 0
= 7521 295
refl 7520
law 7523
subst 7522 0 3491 7410 7524
= 1 7521
add0 59
law 7527
subst 7526 7520 59 7528 7524
subst 7519 7520 7514 7525 7529
= 7517 70
refl 7513
law 7532
subst 7531 5433 1 5437 7533
subst 7518 59 7514 7530 7534
mp 7515 7516 7535
* 122 6257
= 7537 1
* 17 9
* 122 6255
= 7540 1
+ 68 17
* 122 18
+ 7543 122
= 7544 1
+ 71 17
+ 536 158
+ 7547 122
= 7548 1
+ 70 17
+ 69 7550
+ 158 122
+ 536 7552
= 7553 537
mulS 17 1
law 7555
subst 5916 230 7550 7556 5918
refl 7551
law 7558
subst 7554 7550 230 7557 7559
+ 7547 1
+ 536 2234
= 7561 7562
+ 2556 1
+ 594 8
= 7564 7565
all 7566
spec 23 69 813
spec 7567 70 7568
spec 7563 17 7569
subst 7549 7551 7509 7560 7570
= 7544 4439
refl 7542
law 7573
subst 7572 68 71 813 7574
subst 7545 7546 7509 7571 7575
mulS 17 8
law 7577
subst 7541 7542 7509 7576 7578
= 7537 316
refl 7508
law 7581
subst 7580 6242 9 6260 7582
subst 7538 7539 7509 7579 7583
intro 7584
gen 7585
mp 7512 7536 7586
gen 7587
gen 7588
mp 75 7507 7589
intro 7590
* 203 5
= 231 7592
imp 65 7593
all 7594
= 7365 48
ind 65
= 3491 1
= 1 2499
spec 49 1 813
refl 48
law 7601
subst 7599 48 0 7600 7602
subst 7598 0 48 7603 7369
mp 7596 7597 7604
= 6001 1
= 7428 1
+ 64 5
* 6 17
= 1 7609
spec 62 1 813
spec 61 5 7611
refl 7592
law 7613
subst 7610 7592 7608 7612 7614
= 7428 42
refl 7426
law 7617
subst 7616 59 64 813 7618
subst 7607 7608 7592 7615 7619
subst 7606 7426 7592 7620 7433
intro 7621
gen 7622
mp 7595 7605 7623
gen 7624
mp 67 7591 7625
intro 7626
* 6 203
+ 231 203
= 7628 7629
imp 61 7630
all 7631
+ 7365 0
= 5682 7633
ind 61
= 5686 1
+ 3491 0
= 1 7637
add0 7365
law 7639
refl 7633
law 7641
subst 7638 7633 7365 7640 7642
subst 1885 7365 7633 7643 7403
subst 7636 0 7633 7644 5690
mp 7634 7635 7645
* 178 6
= 7647 1
+ 2855 178
= 7649 1
+ 60 6
+ 69 5
+ 7652 178
= 7653 1
+ 60 5
s 7655
+ 7652 17
s 7657
= 7658 1
+ 7426 1
s 7660
+ 7428 5
s 7662
= 7663 1
+ 7426 203
+ 7428 6
= 7666 6528
refl 7665
law 7668
subst 7667 7426 231 7436 7669
= 1 7666
addS 7426 1
law 7672
subst 7671 7665 7661 7673 7669
subst 7664 7665 7629 7670 7674
= 7658 203
+ 7652 1
+ 295 5
= 7677 7678
+ 2487 1
+ 537 5
= 7680 7681
all 7682
spec 29 59 813
spec 7683 1 7684
spec 7679 5 7685
refl 7656
law 7687
subst 7676 7655 7660 7686 7688
subst 7659 7661 7629 7675 7689
addS 60 5
law 7691
subst 7654 7656 7629 7690 7692
= 7649 6532
subst 7694 58 60 813 5817
subst 7650 7651 7629 7693 7695
mulS 6 1
law 7697
subst 7648 5815 7629 7696 7698
intro 7699
gen 7700
mp 7632 7646 7701
gen 7702
mp 63 7627 7703
intro 7704
* 51 203
= 7706 203
imp 56 7707
all 7708
* 51 0
= 7710 0
ind 56
mul0 51
law 7713
mp 7711 7712 7714
* 51 6
= 7716 1
+ 55 51
* 51 5
+ 7719 51
= 7720 1
+ 55 0
s 7722
+ 7719 0
s 7724
= 7725 1
s 55
s 7719
= 7728 203
refl 7727
law 7730
subst 7729 55 1 813 7731
= 7725 203
add0 55
law 7734
refl 7723
law 7736
subst 7733 7722 55 7735 7737
subst 7726 7727 203 7732 7738
addS 55 0
law 7740
subst 7721 7723 203 7739 7741
mulS 51 1
law 7743
subst 7717 7718 203 7742 7744
intro 7745
gen 7746
mp 7709 7715 7747
mp 57 7705 7748
intro 7749
= 6089 1
+ 7365 1
+ 3491 5
= 7753 1
= 7753 13
refl 7752
law 7756
subst 7755 7365 0 7369 7757
subst 7754 2 1 2496 7758
mulS 1 0
law 7760
subst 7751 7752 1 7759 7761
gen 7762
mp 54 7750 7763
intro 7764
* 0 203
= 7766 0
imp 49 7767
all 7768
* 0 0
= 7770 0
ind 49
mul0 0
law 7773
mp 7771 7772 7774
* 0 6
= 7776 1
+ 48 0
+ 2499 0
= 7779 1
add0 48
law 7781
subst 7780 48 0 813 7782
mulS 0 1
law 7784
subst 7777 7778 0 7783 7785
intro 7786
gen 7787
mp 7769 7775 7788
mp 50 7765 7789
intro 7790
= 123 25
imp 7792 5925
= 138 8
imp 7794 2575
all 7795
spec 40 17 813
spec 7796 5 7797
spec 7793 1 7798
= 145 1
= 4404 1
spec 14 5 5427
subst 7801 13 8 7802 813
subst 7800 42 8 7803 4442
mp 36 7799 7804
intro 7805
gen 7806
gen 7807
gen 7808
mp 47 7791 7809
intro 7810
+ 17 203
= 7812 6242
imp 7813 37
imp 38 7814
all 7815
= 3938 5433
imp 7817 114
ind 38
subst 7343 5433 1 5437 813
subst 610 3938 1 7820 6546
intro 7821
mp 7818 7819 7822
= 6609 9
inj 25 8
law 7825
+ 122 6
= 7827 1
subst 7828 6242 9 6260 813
= 1 7827
addS 17 1
law 7831
refl 7812
law 7833
subst 7830 7812 6609 7832 7834
subst 6612 7812 9 7829 7835
mp 7824 7826 7836
mp 36 813 7837
intro 7838
intro 7839
gen 7840
mp 7816 7823 7841
gen 7842
gen 7843
mp 41 7811 7844
intro 7845
+ 122 18
= 7847 1
+ 4895 5
= 7849 1
+ 4863 1
+ 4986 1
+ 17 123
= 7852 7853
spec 6739 17 6740
spec 7854 1 7855
= 7849 13
spec 4440 5 4441
refl 19
law 7859
subst 7857 18 4863 7858 7860
subst 7850 7851 31 7856 7861
= 1 7849
+ 4895 1
+ 122 25
= 7864 7865
= 4920 6179
all 7867
spec 23 17 813
spec 7868 5 7869
spec 7866 1 7870
subst 7863 19 20 7871 7860
subst 7848 19 31 7862 7872
gen 7873
gen 7874
gen 7875
mp 35 7846 7876
intro 7877
+ 17 13
+ 145 17
= 1 7880
spec 7868 1 7869
spec 6738 5 7882
refl 26
law 7884
subst 7881 26 7879 7883 7885
= 7847 123
refl 20
law 7888
subst 7887 8 13 4885 7889
subst 7848 7879 26 7886 7890
subst 7850 20 26 7891 7871
gen 7892
gen 7893
gen 7894
mp 30 7878 7895
intro 7896
+ 18 203
+ 17 6242
= 7898 7899
imp 21 7900
all 7901
+ 8 0
+ 5 5433
= 7903 7904
ind 21
+ 18 0
= 7907 1
= 18 25
= 1 3938
refl 5433
law 7911
subst 7910 5433 1 5437 7912
refl 8
law 7914
subst 7909 1 5433 7913 7915
add0 8
law 7917
subst 7908 8 7904 7916 7918
mp 7905 7906 7919
+ 4895 6
= 7921 1
s 19
s 7849
= 7924 1
s 20
s 7847
= 7927 1
+ 17 9
+ 122 6255
= 7930 123
refl 7929
law 7932
subst 7931 9 6242 6263 7933
= 1 7930
addS 17 8
law 7936
subst 7935 7929 7926 7937 7933
subst 7928 7929 7899 7934 7938
= 7924 203
refl 7923
law 7941
subst 7940 19 20 813 7942
subst 7925 7926 7899 7939 7943
addS 18 1
law 7945
subst 7922 7923 7899 7944 7946
intro 7947
gen 7948
mp 7902 7920 7949
gen 7950
gen 7951
mp 24 7897 7952
intro 7953
+ 203 5
= 6242 7955
imp 14 7956
all 7957
= 5433 2
ind 14
= 1 4921
refl 2
law 7962
subst 7961 2 1 2496 7963
subst 7341 1 2 7964 5437
mp 7959 7960 7965
s 13
+ 6 17
= 1 7968
spec 11 1 813
spec 10 5 7970
refl 7955
law 7972
subst 7969 7955 7967 7971 7973
= 6255 203
refl 9
law 7976
subst 7975 8 13 813 7977
subst 6256 7967 7955 7974 7978
subst 6540 9 7955 7979 6260
intro 7980
gen 7981
mp 7958 7966 7982
gen 7983
mp 16 7954 7984
intro 7985
+ 6 203
s 6242
= 7987 7988
imp 10 7989
all 7990
+ 203 0
= 7992 5434
ind 10
+ 6 0
= 7995 1
subst 6481 1 5433 7913 6503
add0 203
law 7998
subst 7996 203 5434 7997 7999
mp 7993 7994 8000
+ 178 6
= 8002 1
s 7
s 6541
= 8005 1
s 9
s 6255
= 8008 203
refl 8007
law 8010
subst 8009 9 6242 6263 8011
= 8005 203
refl 8004
law 8014
subst 8013 7 9 813 8015
subst 8006 8007 7988 8012 8016
addS 6 1
law 8018
subst 8003 8004 7988 8017 8019
intro 8020
gen 8021
mp 7991 8001 8022
gen 8023
mp 12 7986 8024
intro 8025
+ 0 203
= 8027 203
imp 3 8028
all 8029
+ 0 0
= 8031 0
ind 3
add0 0
law 8034
mp 8032 8033 8035
+ 0 6
= 8037 1
s 2
s 4921
= 8040 203
refl 8039
law 8042
subst 8041 2 1 813 8043
addS 0 1
law 8045
subst 8038 8039 203 8044 8046
intro 8047
gen 8048
mp 8030 8036 8049
mp 4 8026 8050"
run_cmd PartDvdKernelMetaPA.Checked.install ``target ``certificate `PartDvdReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PartDvdKernelPA.Derives .pa [] target :=
  (PartDvdKernelPA.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PartDvdKernelPA.Env) : PartDvdKernelPA.Holds ρ target :=
  PartDvdKernelPA.accept_sound verified ρ
theorem paConsistent : ¬ PartDvdKernelPA.Derives .pa [] .bot := PartDvdKernelPA.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((n0 * n1) * n3) = n2) → False)) → False))))))) :=
  PartDvdKernelPA.export_negative verified PartDvdKernelPA.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, (((n0 * n1) * n3) = n2)))))))) :=
  PartDvdKernelPA.export_correct verified PartDvdKernelPA.emptyEnv em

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
end PartDvdReplay
