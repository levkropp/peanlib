-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact StrongDvdReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace StrongDvdKernel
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

end StrongDvdKernel



namespace StrongDvdKernel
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

end StrongDvdKernel



namespace StrongDvdKernel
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

end StrongDvdKernel



namespace StrongDvdKernel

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

end StrongDvdKernel



namespace StrongDvdKernel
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

end StrongDvdKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace StrongDvdKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``StrongDvdKernel.Term.var
  | "z" => some ``StrongDvdKernel.Term.zero
  | "s" => some ``StrongDvdKernel.Term.succ
  | "+" => some ``StrongDvdKernel.Term.add
  | "*" => some ``StrongDvdKernel.Term.mul
  | "bot" => some ``StrongDvdKernel.Form.bot
  | "=" => some ``StrongDvdKernel.Form.eq
  | "in" => some ``StrongDvdKernel.Form.mem
  | "imp" => some ``StrongDvdKernel.Form.imp
  | "all" => some ``StrongDvdKernel.Form.allN
  | "allS" => some ``StrongDvdKernel.Form.allS
  | "refl" => some ``StrongDvdKernel.Law.refl
  | "inj" => some ``StrongDvdKernel.Law.injective
  | "nz" => some ``StrongDvdKernel.Law.nonzero
  | "add0" => some ``StrongDvdKernel.Law.addZero
  | "addS" => some ``StrongDvdKernel.Law.addSucc
  | "mul0" => some ``StrongDvdKernel.Law.mulZero
  | "mulS" => some ``StrongDvdKernel.Law.mulSucc
  | "?" => some ``StrongDvdKernel.Proof.hole
  | "hyp" => some ``StrongDvdKernel.Proof.hyp
  | "law" => some ``StrongDvdKernel.Proof.law
  | "intro" => some ``StrongDvdKernel.Proof.intro
  | "mp" => some ``StrongDvdKernel.Proof.app
  | "dne" => some ``StrongDvdKernel.Proof.dne
  | "gen" => some ``StrongDvdKernel.Proof.genN
  | "genS" => some ``StrongDvdKernel.Proof.genS
  | "spec" => some ``StrongDvdKernel.Proof.specN
  | "specS" => some ``StrongDvdKernel.Proof.specS
  | "subst" => some ``StrongDvdKernel.Proof.subst
  | "ind" => some ``StrongDvdKernel.Proof.ind
  | "comp" => some ``StrongDvdKernel.Proof.comp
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

end StrongDvdKernel.Export



namespace StrongDvdMeta.Direct
open StrongDvdKernel Lean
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
  | term (t : StrongDvdKernel.Term)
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

def termM : StrongDvdKernel.Term → M Expr
  | .var n => do aM ``StrongDvdKernel.Term.var #[← natM n]
  | .zero => cM ``StrongDvdKernel.Term.zero
  | .succ x => do aM ``StrongDvdKernel.Term.succ #[← termM x]
  | .add x y => do aM ``StrongDvdKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``StrongDvdKernel.Term.mul #[← termM x,← termM y]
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

end StrongDvdMeta.Direct

open StrongDvdKernel Lean
namespace StrongDvdMeta.Checked
open StrongDvdMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (StrongDvdKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : StrongDvdKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : StrongDvdKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end StrongDvdMeta.Checked

namespace StrongDvdMeta.Checked
open StrongDvdKernel Lean Direct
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
end StrongDvdMeta.Checked



namespace StrongDvdReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : StrongDvdKernel.Form :=
  peanis_table% "v n1
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
v n4
= 2 14
imp 15 5
all 16
imp 17 5
imp 8 13
imp 18 19
all 20
imp 21 5
imp 13 22
imp 23 5
imp 24 5
imp 8 25
imp 26 5
* 3 1
= 28 9
imp 29 5
all 30
imp 31 5
= 1 9
imp 32 33
imp 27 34
all 35
all 36
all 37
imp 33 32
imp 27 39
all 40
all 41
all 42
= 2 0
imp 44 5
all 45
imp 46 5
imp 13 13
imp 13 48
all 49
imp 50 5
imp 47 51
imp 52 5
imp 53 5
imp 47 54
imp 55 5
all 56
* 9 1
= 58 14
imp 59 5
all 60
imp 61 5
= 58 3
imp 63 5
all 64
imp 65 5
v n5
= 2 67
imp 68 5
all 69
imp 70 5
imp 18 8
imp 71 72
all 73
imp 74 5
imp 66 75
imp 76 5
imp 77 5
imp 62 78
imp 79 5
imp 18 13
imp 71 81
all 82
imp 83 5
imp 8 84
imp 85 5
imp 86 5
imp 18 87
imp 88 5
= 0 1
imp 89 90
imp 80 91
all 92
all 93
all 94
all 95
imp 96 5
imp 57 97
imp 98 5
imp 99 5
imp 43 100
imp 101 5
imp 102 5
imp 38 103
imp 104 5"
noncomputable def certificate : StrongDvdKernel.Proof :=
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
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 104 89
s 17
+ 162 1
= 163 5
imp 164 89
all 165
imp 166 89
imp 161 167
imp 108 168
all 169
all 170
= 8 17
imp 172 89
all 173
imp 174 89
imp 175 104
imp 108 176
all 177
all 178
+ 51 1
= 180 5
imp 181 89
all 182
imp 183 89
= 25 69
imp 185 89
all 186
imp 187 89
imp 184 188
all 189
all 190
= 70 5
imp 192 89
all 193
imp 194 89
imp 153 108
imp 195 196
all 197
all 198
= 48 5
imp 200 89
all 201
imp 202 89
imp 203 152
all 204
= 59 17
imp 206 89
all 207
imp 208 89
imp 209 104
imp 195 210
all 211
all 212
= 70 127
imp 214 89
all 215
imp 216 89
= 70 112
imp 218 89
all 219
imp 220 89
v n5
= 59 222
imp 223 89
all 224
imp 225 89
= 59 127
imp 227 89
all 228
imp 229 89
= 59 112
imp 231 89
all 232
imp 233 89
imp 230 234
imp 226 235
all 236
imp 237 89
imp 221 238
imp 239 89
imp 240 89
imp 217 241
imp 242 89
imp 230 209
imp 226 244
all 245
imp 246 89
imp 234 247
imp 248 89
imp 249 89
imp 230 250
imp 251 89
imp 252 104
imp 243 253
all 254
all 255
all 256
all 257
= 70 17
imp 259 89
all 260
imp 261 89
imp 209 234
imp 234 263
all 264
imp 265 89
imp 195 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 195 271
all 272
all 273
imp 234 209
imp 230 275
all 276
imp 277 89
imp 209 278
imp 279 89
imp 280 89
imp 234 281
imp 282 89
* 112 1
= 284 17
imp 285 89
all 286
imp 287 89
= 1 17
imp 288 289
imp 283 290
all 291
all 292
all 293
imp 283 209
all 295
all 296
all 297
imp 289 288
imp 283 299
all 300
all 301
all 302
imp 209 209
imp 209 304
all 305
imp 306 89
imp 92 307
imp 308 89
imp 309 89
imp 92 310
imp 311 89
all 312
imp 258 89
imp 313 314
imp 315 89
imp 316 89
imp 303 317
imp 318 89
hyp
mp 294 320 320
mp 303 320 320
mp 313 320 320
mp 258 323 320
intro 324
mp 316 322 325
intro 326
mp 319 321 327
intro 328
intro 329
spec 92 1 320
mp 92 320 331
intro 320
intro 333
gen 334
mp 306 332 335
intro 336
mp 309 332 337
intro 338
gen 339
mp 313 330 340
intro 341
imp 252 234
v n6
= 59 344
imp 345 89
all 346
imp 347 89
imp 348 275
all 349
imp 350 89
imp 209 351
imp 352 89
imp 353 89
imp 226 354
imp 355 89
imp 356 209
all 357
spec 297 17 320
spec 358 5 359
spec 343 1 360
mp 283 361 320
subst 234 1 17 320 362
intro 363
intro 364
gen 365
gen 366
gen 367
mp 303 342 368
intro 369
mp 280 320 320
intro 371
intro 372
mp 282 320 373
intro 374
dne 375
mp 209 320 320
intro 377
intro 378
mp 279 376 379
intro 380
dne 381
intro 382
gen 383
gen 384
gen 385
mp 298 370 386
intro 387
= 284 112
imp 389 89
all 390
imp 391 89
imp 234 230
imp 230 393
all 394
imp 395 89
imp 288 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
= 70 222
imp 402 89
all 403
imp 404 89
imp 226 234
imp 348 406
all 407
imp 408 89
imp 217 409
imp 410 89
imp 411 89
imp 405 412
imp 413 89
imp 226 209
imp 348 415
all 416
imp 417 89
imp 230 418
imp 419 89
imp 420 89
imp 226 421
imp 422 89
imp 423 104
imp 414 424
all 425
= 70 344
imp 427 89
all 428
imp 429 89
v n7
= 59 431
imp 432 89
all 433
imp 434 89
imp 435 235
all 436
imp 437 89
imp 221 438
imp 439 89
imp 440 89
imp 430 441
imp 442 89
imp 435 244
all 444
imp 445 89
imp 234 446
imp 447 89
imp 448 89
imp 348 449
imp 450 89
imp 451 104
imp 443 452
all 453
all 454
spec 257 17 320
spec 455 5 456
spec 426 1 457
spec 254 17 458
mp 283 459 320
* 127 1
= 461 5
imp 462 89
all 463
imp 464 89
= 461 127
imp 466 89
all 467
imp 468 89
imp 209 226
imp 226 470
all 471
imp 472 89
imp 465 473
imp 474 89
imp 475 89
imp 469 476
imp 477 89
imp 465 478
spec 273 17 320
spec 479 5 480
mp 288 481 320
mp 401 460 482
intro 483
intro 484
gen 485
gen 486
gen 487
mp 294 388 488
intro 489
spec 92 5 320
mp 262 320 491
mp 195 320 320
mp 265 493 335
intro 494
mp 268 492 495
intro 496
intro 497
gen 498
gen 499
mp 274 490 500
intro 501
= 284 5
imp 503 89
all 504
imp 505 89
= 17 1
imp 234 507
imp 506 508
spec 212 5 320
spec 509 1 510
mp 249 320 320
intro 512
intro 513
mp 251 320 514
intro 515
dne 516
mp 246 320 320
intro 518
intro 519
mp 248 517 520
intro 521
dne 522
spec 245 5 523
mp 217 320 320
intro 525
intro 526
mp 242 320 527
intro 528
dne 529
mp 217 524 530
mp 240 320 320
intro 532
intro 533
mp 242 320 534
intro 535
dne 536
mp 221 320 320
intro 538
intro 539
mp 239 537 540
intro 541
dne 542
mp 221 531 543
mp 195 511 544
mp 237 320 320
intro 546
intro 547
mp 239 537 548
intro 549
dne 550
spec 236 1 551
mp 230 320 320
intro 553
intro 554
mp 251 320 555
intro 556
dne 557
mp 230 552 558
mp 234 320 320
intro 560
intro 561
mp 248 517 562
intro 563
dne 564
mp 234 559 565
mp 209 545 566
intro 567
intro 568
gen 569
gen 570
gen 571
gen 572
mp 258 502 573
intro 574
= 5 0
imp 576 89
= 8 112
imp 578 89
all 579
imp 580 89
imp 581 507
imp 121 582
spec 178 5 320
spec 583 1 584
imp 153 121
imp 506 586
spec 198 5 320
spec 587 1 588
mp 195 589 320
mp 153 590 320
mp 108 585 591
spec 198 1 320
spec 197 5 593
mp 209 594 320
mp 577 595 320
mp 175 592 596
mp 104 320 597
intro 598
= 1 5
refl 5
law 601
subst 289 5 0 320 602
subst 104 0 5 603 320
intro 604
= 48 17
imp 606 89
all 607
imp 608 89
spec 204 5 320
subst 234 1 0 320 320
mp 609 610 611
mp 576 605 612
refl 1
law 614
subst 600 1 5 613 615
mp 104 320 616
intro 617
mp 153 599 618
intro 619
dne 620
mp 104 320 621
intro 622
subst 600 1 0 320 615
subst 507 0 1 624 320
intro 625
spec 204 1 320
subst 209 5 0 320 320
mp 203 627 628
mp 152 626 629
mp 104 320 630
intro 631
mp 577 623 632
intro 633
dne 634
intro 635
intro 636
gen 637
gen 638
mp 213 575 639
intro 640
spec 49 1 320
* 0 5
= 1 643
refl 48
law 645
subst 644 48 5 320 646
subst 507 48 0 642 647
mp 576 320 648
intro 649
gen 650
mp 202 320 651
intro 652
dne 653
intro 654
gen 655
mp 205 641 656
intro 657
+ 135 1
= 659 17
imp 660 89
all 661
imp 662 89
= 113 135
imp 664 89
all 665
imp 666 89
= 128 133
imp 668 89
all 669
imp 670 89
= 134 5
imp 672 89
all 673
imp 674 89
= 128 5
imp 676 89
all 677
imp 678 89
imp 675 679
imp 671 680
+ 222 1
= 682 17
imp 683 89
all 684
imp 685 89
= 682 5
imp 687 89
all 688
imp 689 89
imp 108 690
imp 686 691
all 692
spec 125 17 320
spec 693 70 694
spec 681 5 695
* 127 5
= 128 697
imp 698 89
all 699
imp 700 89
imp 184 701
spec 190 17 320
spec 702 1 703
= 0 1
imp 705 89
imp 706 184
imp 102 707
spec 170 0 320
spec 708 1 709
spec 102 1 320
mp 102 710 711
refl 0
law 713
subst 152 0 1 320 714
mp 152 320 715
intro 716
mp 706 712 717
mp 184 704 718
mp 667 696 719
= 135 1
imp 721 675
spec 110 70 320
spec 722 5 723
mp 192 724 320
mp 663 720 725
intro 726
* 17 0
mul0 17
law 729
= 135 284
refl 70
law 732
subst 731 1 0 320 733
subst 721 728 0 730 734
= 1 135
subst 736 70 5 320 733
subst 507 70 0 735 737
mp 576 320 738
intro 739
mp 153 727 740
mp 117 320 741
intro 742
gen 743
mp 194 320 744
intro 745
dne 746
intro 747
intro 748
gen 749
gen 750
mp 199 658 751
intro 752
* 17 51
+ 754 1
= 755 69
imp 756 89
all 757
imp 758 89
= 25 754
imp 760 89
all 761
imp 762 89
* 112 51
= 113 764
imp 765 89
all 766
imp 767 89
+ 764 1
= 769 5
imp 770 89
all 771
imp 772 89
imp 773 121
imp 768 774
= 128 17
imp 776 89
all 777
imp 778 89
imp 108 679
imp 779 780
all 781
* 5 51
spec 125 5 320
spec 782 783 784
spec 775 59 785
= 5 783
imp 507 121
spec 110 5 320
spec 788 783 789
= 1 754
spec 53 5 320
refl 783
law 793
subst 791 783 5 792 794
mp 787 790 795
mp 763 786 796
= 25 17
imp 798 89
all 799
imp 800 89
= 113 112
imp 802 89
all 803
imp 804 89
= 769 135
imp 806 89
all 807
imp 808 89
imp 184 809
imp 805 810
= 128 127
imp 812 89
all 813
imp 814 89
= 134 697
imp 816 89
all 817
imp 818 89
imp 108 819
imp 815 820
all 821
= 682 112
imp 823 89
all 824
imp 825 89
* 222 17
+ 827 1
= 828 135
imp 829 89
all 830
imp 831 89
imp 108 832
imp 826 833
all 834
all 835
spec 144 5 320
spec 836 5 837
spec 822 51 838
spec 811 1 839
spec 97 5 320
mp 801 840 841
mp 184 842 320
mp 759 797 843
intro 844
gen 845
gen 846
mp 191 753 847
intro 848
= 163 17
imp 850 89
all 851
imp 852 89
spec 150 5 320
s 112
+ 855 1
= 856 17
imp 857 89
all 858
imp 859 89
= 856 5
imp 861 89
all 862
imp 863 89
imp 108 864
imp 860 865
s 127
+ 867 1
= 868 17
imp 869 89
all 870
imp 871 89
= 868 5
imp 873 89
all 874
imp 875 89
imp 108 876
imp 872 877
all 878
spec 125 6 320
spec 879 1 880
spec 866 5 881
imp 507 89
imp 883 864
imp 121 884
spec 170 5 320
spec 885 1 886
mp 108 887 320
mp 161 888 320
mp 167 882 889
mp 175 890 320
mp 853 854 891
intro 892
dne 893
intro 894
intro 895
gen 896
gen 897
mp 179 849 898
intro 899
spec 159 1 320
mp 153 901 320
= 868 112
imp 903 89
all 904
imp 905 89
spec 904 1 320
+ 867 5
= 908 1
+ 112 5
= 1 112
+ 127 17
= 1 912
refl 910
law 914
subst 913 910 17 320 915
refl 17
law 917
subst 911 17 910 916 918
= 908 128
subst 289 5 154 320 602
+ 1 112
+ 51 922
+ 112 154
+ 127 6
= 1 925
= 925 1
+ 112 180
+ 51 5
+ 127 929
= 930 1
+ 51 113
+ 127 5
+ 51 933
= 934 180
+ 1 127
= 128 936
spec 15 112 320
spec 937 1 938
refl 932
law 940
subst 935 113 922 939 941
+ 127 180
+ 51 128
= 943 944
+ 222 8
+ 5 682
= 946 947
all 948
spec 34 112 320
spec 949 51 950
spec 945 1 951
subst 931 932 923 942 952
= 925 128
= 6 1
+ 1 51
spec 15 1 320
spec 14 51 957
+ 5 51
= 1 959
= 959 1
+ 1 0
s 962
+ 5 0
s 964
= 965 154
add0 1
law 967
refl 963
law 969
subst 966 962 1 968 970
addS 1 0
law 972
subst 961 963 154 971 973
refl 956
law 975
subst 960 956 154 974 976
subst 955 956 180 958 977
refl 924
law 979
subst 954 154 180 978 980
subst 927 928 923 953 981
subst 926 924 923 982 980
+ 51 112
+ 984 1
+ 51 127
+ 986 5
= 987 1
+ 986 1
= 989 944
+ 929 1
+ 51 8
= 991 992
all 993
spec 23 51 320
spec 994 112 995
spec 990 1 996
subst 988 932 923 942 997
= 908 13
= 867 1
+ 112 51
spec 937 51 938
+ 127 51
= 1 1003
= 1003 1
+ 112 0
s 1006
+ 127 0
s 1008
= 1009 154
add0 112
law 1011
refl 1007
law 1013
subst 1010 1006 112 1012 1014
addS 112 0
law 1016
subst 1005 1007 855 1015 1017
refl 1001
law 1019
subst 1004 1001 855 1018 1020
subst 1000 1001 984 1002 1021
refl 856
law 1023
subst 999 855 984 1022 1024
subst 909 985 923 998 1025
subst 909 923 924 983 1026
subst 920 154 5 921 1027
subst 909 910 17 919 1028
mp 857 907 1029
intro 1030
mp 906 320 1031
intro 1032
gen 1033
mp 157 902 1034
intro 1035
dne 1036
mp 860 320 1037
intro 1038
= 112 1
= 112 113
= 1 1006
+ 17 0
add0 17
law 1044
refl 1043
law 1046
subst 1042 1043 17 1045 1047
subst 1041 0 1 624 1048
subst 1040 25 5 320 1049
mp 37 320 1050
intro 1051
dne 1052
mp 860 320 1053
intro 1054
mp 153 1039 1055
intro 1056
dne 1057
mp 860 320 1058
intro 1059
gen 1060
mp 107 320 1061
intro 1062
dne 1063
intro 1064
intro 1065
gen 1066
gen 1067
mp 171 900 1068
intro 1069
= 154 0
imp 1071 89
= 6 154
imp 1073 89
all 1074
imp 1075 89
imp 1072 1076
imp 159 1077
all 1078
= 0 0
imp 1080 89
= 0 154
imp 1082 89
all 1083
imp 1084 89
imp 1081 1085
ind 159
mp 1080 320 714
intro 1088
dne 1089
intro 1090
mp 1086 1087 1091
= 154 154
spec 1074 1 320
refl 154
law 1095
mp 1093 1094 1096
intro 1097
intro 1098
intro 1099
gen 1100
mp 1079 1092 1101
mp 160 1070 1102
intro 1103
nz 1
law 1105
+ 5 154
= 1107 964
+ 1 6
= 1109 962
= 6 0
imp 1110 1111
+ 1 162
= 1113 13
= 162 5
imp 1114 1115
all 1116
spec 46 154 320
spec 1117 0 1118
spec 1112 5 1119
+ 17 6
= 1121 1
+ 162 5
= 1123 1
= 1 1043
add0 5
law 1126
refl 964
law 1128
subst 1125 964 5 1127 1129
subst 1124 5 964 1130 320
+ 51 13
= 1 1123
+ 51 17
+ 1134 5
= 1135 1
+ 51 18
= 1137 180
= 25 42
spec 15 5 320
spec 1139 1 1140
refl 992
law 1142
subst 1138 8 13 1141 1143
+ 1134 1
+ 51 25
= 1145 1146
spec 994 5 995
spec 1147 1 1148
subst 1136 992 1132 1144 1149
= 1123 13
= 162 1
spec 1139 51 1140
+ 17 51
= 1 1154
= 1154 1
s 1043
= 1157 154
refl 965
law 1159
subst 1158 964 5 1127 1160
addS 5 0
law 1162
subst 1156 965 6 1161 1163
refl 959
law 1165
subst 1155 959 6 1164 1166
subst 1152 959 929 1153 1167
refl 7
law 1169
subst 1151 6 929 1168 1170
subst 1124 991 1132 1150 1171
subst 1133 7 1132 1172 1170
+ 5 180
+ 17 929
= 1175 1
+ 17 180
= 1177 1146
+ 112 8
+ 5 113
= 1179 1180
all 1181
spec 34 5 320
spec 1182 51 1183
spec 1178 1 1184
subst 1176 992 1132 1144 1185
= 1121 25
refl 1107
law 1188
subst 1187 154 180 978 1189
subst 1122 1174 1132 1186 1190
subst 1122 1132 7 1173 1191
subst 1122 7 964 1131 1192
mp 1108 1120 1193
mp 1071 1106 1194
mp 89 320 1195
intro 1196
gen 1197
mp 148 320 1198
intro 1199
dne 1200
intro 1201
gen 1202
mp 151 1104 1203
intro 1204
* 222 112
+ 1206 1
= 1207 133
imp 1208 89
all 1209
imp 1210 89
* 344 127
+ 1212 1
= 1213 1206
imp 1214 89
all 1215
imp 1216 89
* 5 112
+ 1218 461
+ 1206 1219
= 1220 133
spec 1215 1219 320
* 17 127
+ 1223 64
+ 1212 1224
* 1 112
= 1225 1226
+ 222 5
= 1 222
+ 344 17
= 1 1230
refl 1228
law 1232
subst 1231 1228 127 320 1233
refl 127
law 1235
subst 1229 127 1228 1234 1236
* 1230 5
+ 1223 1238
+ 1212 1239
* 1230 1
= 1240 1241
= 1 933
refl 113
law 1244
subst 1243 113 17 320 1245
subst 911 17 113 1246 918
= 1240 1
* 1 222
* 112 222
+ 1218 1250
+ 1249 1251
+ 64 1252
* 1228 113
* 1230 933
= 1 1255
= 1255 1
+ 5 222
* 1258 922
+ 17 344
+ 5 127
* 1260 1261
= 1262 1
+ 64 1218
+ 1249 1250
+ 1264 1265
* 5 17
+ 1267 1223
* 5 344
* 127 344
+ 1269 1270
+ 1268 1271
= 1272 1
+ 1218 1265
+ 64 1274
+ 1223 1271
+ 1267 1276
+ 1267 1
= 1277 1278
+ 1269 1
+ 1223 1280
+ 1223 1
+ 1269 1282
= 1281 1283
+ 1250 8
+ 1250 1
+ 5 1286
= 1285 1287
all 1288
spec 34 1218 320
spec 1289 1249 1290
spec 1284 1250 1291
refl 1275
law 1293
subst 1279 1274 1252 1292 1294
+ 1268 1
+ 1267 1282
= 1296 1297
* 17 112
+ 1299 5
+ 1300 1
+ 1299 8
= 1301 1302
all 1303
spec 23 64 320
spec 1304 1218 1305
spec 1298 1265 1306
subst 1273 1275 1253 1295 1307
* 5 922
* 222 922
+ 1309 1310
* 17 1261
* 344 1261
+ 1312 1313
= 1314 1
+ 1264 1310
+ 1268 1313
= 1317 1296
= 1313 1
* 222 1
+ 1320 1206
* 344 5
+ 1322 1212
= 1323 1
+ 1249 1206
+ 1269 1212
= 1326 1280
* 344 1
* 1 344
= 1328 1329
spec 66 222 320
spec 1330 112 1331
refl 1325
law 1333
subst 1327 1206 1250 1332 1334
+ 1 1212
= 1323 1336
spec 1330 1 1331
refl 1321
law 1339
subst 1337 1320 1249 1338 1340
subst 1324 1325 1265 1335 1341
* 344 8
+ 1322 1328
= 1343 1344
* 431 8
* 431 5
* 431 1
+ 1347 1348
= 1346 1349
all 1350
spec 74 222 320
spec 1351 1 1352
spec 1345 112 1353
subst 1319 1321 1265 1342 1354
refl 1316
law 1356
subst 1318 1310 1265 1355 1357
+ 1 1313
= 1314 1359
= 1312 1
+ 59 1218
+ 69 1223
+ 1 1223
= 1363 1364
* 1 17
= 70 1366
spec 66 5 320
spec 1367 1 1368
refl 1362
law 1370
subst 1365 59 64 1369 1371
* 112 8
+ 135 284
= 1373 1374
all 1375
spec 74 5 320
spec 1376 1 1377
spec 72 112 1378
subst 1361 1362 1264 1372 1379
refl 1311
law 1381
subst 1360 1309 1264 1380 1382
subst 1315 1316 1266 1358 1383
* 1260 1
+ 70 1328
= 1385 1386
* 910 1
+ 284 59
= 1388 1389
all 1390
spec 80 5 320
spec 1391 222 1392
spec 1387 922 1393
subst 1263 1311 1266 1384 1394
subst 1263 1266 1253 1308 1395
* 1258 113
* 1260 933
= 1398 1385
refl 1397
law 1400
subst 1399 113 922 939 1401
* 1 933
= 1255 1403
+ 344 1
+ 1 344
= 1405 1406
spec 15 222 320
spec 1407 5 1408
refl 1254
law 1410
subst 1404 1228 1258 1409 1411
subst 1257 1397 1259 1402 1412
subst 1257 1259 1253 1396 1413
subst 1256 1254 1253 1414 1411
+ 1249 1218
+ 64 1416
+ 1250 1417
+ 1269 1223
+ 1267 1419
+ 1270 1420
= 1421 1
+ 1250 1416
+ 64 1423
+ 1270 1419
+ 1267 1425
= 1426 1278
= 1425 1
+ 1250 1218
+ 1249 1429
+ 1270 1223
+ 1269 1431
= 1432 1280
+ 1270 1
+ 1 1270
= 1434 1435
spec 15 1250 320
spec 1436 1218 1437
refl 1430
law 1439
subst 1433 1429 1251 1438 1440
+ 1270 1280
+ 1269 1434
= 1442 1443
* 222 431
+ 1445 8
+ 1445 1
+ 5 1447
= 1446 1448
all 1449
spec 34 1250 320
spec 1450 1249 1451
spec 1444 1218 1452
subst 1428 1430 1252 1441 1453
refl 1424
law 1455
subst 1427 1423 1252 1454 1456
+ 1270 1278
+ 1267 1434
= 1458 1459
spec 1450 64 1451
spec 1460 1416 1461
subst 1422 1424 1253 1457 1462
* 1228 1
+ 1218 1464
+ 1250 1465
+ 1270 1239
= 1467 1434
= 1239 1
+ 64 1249
+ 1218 1470
+ 1267 1269
+ 1223 1472
= 1473 1
+ 1218 1249
+ 64 1475
+ 1223 1269
+ 1267 1477
= 1478 1278
= 1282 1364
spec 15 1218 320
spec 1480 1249 1481
refl 1476
law 1483
subst 1479 1475 1416 1482 1484
+ 1223 1278
= 1486 1297
spec 1289 64 1290
spec 1487 1249 1488
subst 1474 1476 1417 1485 1489
= 1239 1282
= 1238 1
* 1258 1
* 1260 5
= 1494 1
+ 59 1320
+ 69 1322
= 1497 1
+ 64 1320
+ 1267 1322
= 1500 1278
refl 1499
law 1502
subst 1501 1320 1249 1338 1503
+ 1 1322
= 1497 1505
refl 1496
law 1507
subst 1506 59 64 1369 1508
subst 1498 1499 1470 1504 1509
spec 1387 1 1393
subst 1495 1496 1470 1510 1511
= 1238 64
refl 1464
law 1514
subst 1513 1228 1258 1409 1515
subst 1492 1493 1470 1512 1516
refl 1465
law 1518
subst 1491 1464 1470 1517 1519
subst 1469 1471 1417 1490 1520
refl 1466
law 1522
subst 1468 1465 1417 1521 1523
+ 1 1239
= 1240 1525
+ 1206 1465
refl 1527
law 1528
subst 1526 1206 1250 1332 1529
subst 1248 1466 1418 1524 1530
subst 1248 1418 1253 1463 1531
subst 1248 1253 1254 1415 1532
subst 1242 113 17 1247 1533
subst 1227 1228 127 1237 1534
mp 1221 1222 1535
intro 1536
mp 1217 320 1537
intro 1538
gen 1539
mp 116 320 1540
intro 1541
dne 1542
mp 1211 320 1543
intro 1544
gen 1545
mp 131 320 1546
intro 1547
dne 1548
intro 1549
intro 1550
gen 1551
gen 1552
gen 1553
gen 1554
mp 145 1205 1555
intro 1556
+ 127 8
= 1558 17
spec 824 8 320
+ 222 18
= 1561 1
= 1561 13
= 1 127
+ 222 17
= 1 1565
refl 933
law 1567
subst 1566 933 112 320 1568
refl 112
law 1570
subst 1564 112 933 1569 1571
+ 1 1261
+ 933 1
+ 1565 5
= 1 1575
= 1575 1
+ 1261 1
+ 17 222
+ 1579 5
= 1580 1
+ 5 936
spec 1182 1 1183
spec 32 127 1583
+ 5 128
+ 17 1228
= 1586 25
+ 1 222
= 682 1588
spec 15 127 320
spec 1589 1 1590
refl 1585
law 1592
subst 1587 128 936 1591 1593
+ 1579 1
+ 17 682
= 1595 1596
+ 910 1
= 1598 1179
all 1599
spec 23 5 320
spec 1600 127 1601
spec 1597 1 1602
subst 1581 1585 1582 1594 1603
subst 1581 1582 1573 1584 1604
= 1575 13
spec 1589 5 1590
refl 1574
law 1608
subst 1606 933 1261 1607 1609
subst 1577 1578 1573 1605 1610
subst 1576 1574 1573 1611 1609
+ 127 13
+ 5 17
+ 222 1614
= 1615 1
+ 1 933
+ 5 1565
= 1618 8
refl 1617
law 1620
subst 1619 933 1261 1607 1621
+ 344 8
+ 5 1405
= 1623 1624
all 1625
spec 34 127 320
spec 1626 1 1627
spec 948 5 1628
subst 1616 1617 1573 1622 1629
= 1561 682
refl 1558
law 1632
subst 1631 8 13 1141 1633
subst 1562 1613 1573 1630 1634
subst 1562 1573 1574 1612 1635
subst 1563 933 112 1572 1636
subst 1562 113 17 1247 1637
mp 1559 1560 1638
intro 1639
mp 826 320 1640
intro 1641
gen 1642
mp 116 320 1643
intro 1644
dne 1645
mp 779 320 1646
intro 1647
gen 1648
mp 116 320 1649
intro 1650
dne 1651
intro 1652
intro 1653
gen 1654
gen 1655
gen 1656
mp 126 1557 1657
intro 1658
= 964 1
spec 106 0 320
= 1043 1
subst 1662 5 1 320 1127
mp 1660 1661 1663
intro 1664
intro 1665
gen 1666
gen 1667
mp 111 1659 1668
intro 1669
spec 100 1 320
spec 3 1 320
mp 3 1671 1672
intro 1673
gen 1674
mp 103 1670 1675
intro 1676
= 962 1
spec 95 0 320
mp 1678 1679 968
intro 1680
gen 1681
mp 98 1677 1682
intro 1683
spec 90 51 320
spec 53 1 320
mp 53 1685 1686
intro 1687
gen 1688
mp 93 1684 1689
intro 1690
* 69 154
* 5 154
* 17 1693
= 1692 1694
imp 84 1695
all 1696
* 59 0
* 1 0
* 5 1699
= 1698 1700
ind 84
* 69 0
= 1703 1
* 5 0
= 728 70
= 1 1705
mul0 1
law 1708
refl 1699
law 1710
subst 1707 1699 0 1709 1711
refl 1705
law 1713
subst 1706 0 1699 1712 1714
= 1 728
mul0 5
law 1717
subst 1716 1705 0 1718 1714
subst 705 1705 1700 1715 1719
mul0 59
law 1721
subst 1704 0 1700 1720 1722
mp 1701 1702 1723
* 112 17
* 1725 6
= 1726 1
+ 82 69
* 1725 5
+ 1729 1725
= 1730 1
+ 83 69
* 112 69
+ 1733 1725
= 1734 1
+ 59 5
* 17 1736
+ 69 17
* 112 1738
= 1739 284
* 17 6
= 1 1741
mulS 5 1
law 1743
refl 1693
law 1745
subst 1742 1693 1736 1744 1746
refl 1737
law 1748
subst 1740 1736 1693 1747 1749
= 1 1739
+ 69 1
* 112 1752
+ 1733 284
= 1753 1754
* 127 8
+ 697 461
= 1756 1757
all 1758
spec 74 17 320
spec 1759 59 1760
spec 1755 5 1761
subst 1751 1737 1732 1762 1749
subst 1735 1737 1694 1750 1763
+ 1 1725
= 1730 1765
refl 1728
law 1767
subst 1766 82 83 320 1768
subst 1731 1732 1694 1764 1769
mulS 69 1
law 1771
subst 1727 1728 1694 1770 1772
intro 1773
gen 1774
mp 1697 1724 1775
gen 1776
gen 1777
mp 87 1691 1778
intro 1779
+ 112 17
* 1781 5
= 1782 1
* 1 18
* 5 1781
= 1785 1
+ 1366 64
+ 1218 1267
= 1788 1
+ 70 64
+ 135 1267
= 1791 659
spec 66 1 320
spec 65 5 1793
refl 1790
law 1795
subst 1792 64 59 1794 1796
+ 1 1267
= 1788 1798
spec 65 17 1793
refl 1787
law 1801
subst 1799 1366 70 1800 1802
subst 1789 1790 77 1797 1803
* 5 113
+ 1218 59
= 1805 1806
spec 74 1 320
spec 73 17 1808
spec 1807 5 1809
subst 1786 1787 77 1804 1810
* 1781 1
* 1 1781
= 1812 1813
spec 66 18 320
spec 1814 1 1815
subst 1783 1784 77 1811 1816
gen 1817
gen 1818
gen 1819
mp 81 1780 1820
intro 1821
* 17 1107
* 17 154
+ 69 1824
= 1823 1825
imp 72 1826
all 1827
* 5 962
+ 59 1705
= 1829 1830
ind 72
* 17 964
= 1833 1
= 69 1
+ 59 0
+ 69 0
= 1837 1752
refl 1836
law 1839
subst 1838 0 1705 1719 1840
= 1 1837
add0 59
law 1843
subst 1842 1836 59 1844 1840
subst 1835 1836 1830 1841 1845
= 1833 70
refl 1829
law 1848
subst 1847 962 1 968 1849
subst 1834 59 1830 1846 1850
mp 1831 1832 1851
* 112 1121
= 1853 1
* 17 9
s 18
* 112 1856
= 1857 1
+ 68 17
* 112 18
+ 1860 112
= 1861 1
+ 71 17
+ 1725 135
+ 1864 112
= 1865 1
+ 70 17
+ 69 1867
+ 135 112
+ 1725 1869
+ 1725 1
= 1870 1871
* 112 6
= 1 1873
mulS 17 1
law 1875
refl 1824
law 1877
subst 1874 1824 1867 1876 1878
refl 1868
law 1880
subst 1872 1867 1824 1879 1881
+ 1864 1
+ 1725 659
= 1883 1884
* 127 112
+ 1886 5
+ 1887 1
+ 1886 8
= 1888 1889
all 1890
spec 23 69 320
spec 1891 70 1892
spec 1885 17 1893
subst 1866 1868 1825 1882 1894
= 1861 922
refl 1859
law 1897
subst 1896 68 71 320 1898
subst 1862 1863 1825 1895 1899
mulS 17 8
law 1901
subst 1858 1859 1825 1900 1902
= 1853 284
addS 5 1
law 1905
refl 1823
law 1907
subst 1904 1107 9 1906 1908
subst 1854 1855 1825 1903 1909
intro 1910
gen 1911
mp 1828 1852 1912
gen 1913
gen 1914
mp 75 1822 1915
intro 1916
* 154 5
= 1693 1918
imp 65 1919
all 1920
= 1699 48
ind 65
= 1705 1
subst 644 48 0 642 646
subst 1924 0 48 1925 1709
mp 1922 1923 1926
= 1741 1
= 1738 1
+ 64 5
* 6 17
= 1 1931
spec 62 1 320
spec 61 5 1933
refl 1918
law 1935
subst 1932 1918 1930 1934 1936
= 1738 42
refl 1736
law 1939
subst 1938 59 64 320 1940
subst 1929 1930 1918 1937 1941
subst 1928 1736 1918 1942 1744
intro 1943
gen 1944
mp 1921 1927 1945
gen 1946
mp 67 1917 1947
intro 1948
* 6 154
+ 1693 154
= 1950 1951
imp 61 1952
all 1953
* 154 0
+ 1699 0
= 1955 1956
ind 61
* 6 0
= 1959 1
+ 1705 0
= 1 1961
add0 1699
law 1963
refl 1956
law 1965
subst 1962 1956 1699 1964 1966
subst 705 1699 1956 1967 1712
mul0 154
law 1969
subst 1960 0 1956 1968 1970
mp 1957 1958 1971
* 162 6
= 1973 1
+ 58 6
* 162 5
+ 1976 162
= 1977 1
+ 60 6
+ 69 5
+ 1980 162
= 1981 1
+ 60 5
s 1983
+ 1980 17
s 1985
= 1986 1
+ 1736 1
s 1988
+ 1738 5
s 1990
= 1991 1
+ 1736 154
+ 1738 6
= 1994 1109
refl 1993
law 1996
subst 1995 1736 1693 1747 1997
= 1 1994
addS 1736 1
law 2000
subst 1999 1993 1989 2001 1997
subst 1992 1993 1951 1998 2002
= 1986 154
+ 1980 1
+ 1752 5
= 2005 2006
+ 1725 5
+ 2008 1
+ 1871 5
= 2009 2010
all 2011
spec 29 59 320
spec 2012 1 2013
spec 2007 5 2014
refl 1984
law 2016
subst 2004 1983 1988 2015 2017
subst 1987 1989 1951 2003 2018
addS 60 5
law 2020
subst 1982 1984 1951 2019 2021
= 1977 1113
refl 1975
law 2024
subst 2023 58 60 320 2025
subst 1978 1979 1951 2022 2026
mulS 6 1
law 2028
subst 1974 1975 1951 2027 2029
intro 2030
gen 2031
mp 1954 1972 2032
gen 2033
mp 63 1949 2034
intro 2035
* 51 154
= 2037 154
imp 56 2038
all 2039
* 51 0
= 2041 0
ind 56
mul0 51
law 2044
mp 2042 2043 2045
* 51 6
= 2047 1
+ 55 51
* 51 5
+ 2050 51
= 2051 1
+ 55 0
s 2053
+ 2050 0
s 2055
= 2056 1
s 55
s 2050
= 2059 154
refl 2058
law 2061
subst 2060 55 1 320 2062
= 2056 154
add0 55
law 2065
refl 2054
law 2067
subst 2064 2053 55 2066 2068
subst 2057 2058 154 2063 2069
addS 55 0
law 2071
subst 2052 2054 154 2070 2072
mulS 51 1
law 2074
subst 2048 2049 154 2073 2075
intro 2076
gen 2077
mp 2040 2046 2078
mp 57 2036 2079
intro 2080
= 783 1
+ 1699 1
+ 1705 5
= 2084 1
= 2084 13
refl 2083
law 2087
subst 2086 1699 0 1709 2088
subst 2085 2 1 1672 2089
mulS 1 0
law 2091
subst 2082 2083 1 2090 2092
gen 2093
mp 54 2081 2094
intro 2095
* 0 154
= 2097 0
imp 49 2098
all 2099
* 0 0
= 2101 0
ind 49
mul0 0
law 2104
mp 2102 2103 2105
* 0 6
= 2107 1
+ 48 0
+ 643 0
= 2110 1
add0 48
law 2112
subst 2111 48 0 320 2113
mulS 0 1
law 2115
subst 2108 2109 0 2114 2116
intro 2117
gen 2118
mp 2100 2106 2119
mp 50 2096 2120
intro 2121
= 113 25
= 112 17
imp 2123 2124
= 128 8
= 127 5
imp 2126 2127
all 2128
spec 40 17 320
spec 2129 5 2130
spec 2125 1 2131
= 910 1
+ 5 112
= 2134 1
spec 14 5 957
subst 2135 13 8 2136 320
= 113 922
spec 15 17 320
spec 2138 1 2139
subst 2133 42 8 2137 2140
mp 36 2132 2141
intro 2142
gen 2143
gen 2144
gen 2145
mp 47 2122 2146
intro 2147
+ 17 154
= 2149 1107
imp 2150 37
imp 38 2151
all 2152
= 964 962
imp 2154 104
ind 38
subst 1662 962 1 968 320
subst 507 964 1 2157 1130
intro 2158
mp 2155 2156 2159
s 25
= 2161 9
inj 25 8
law 2163
s 910
= 2165 1
+ 112 6
= 2167 1
subst 2168 1107 9 1906 320
= 1 2167
addS 17 1
law 2171
refl 2149
law 2173
subst 2170 2149 2161 2172 2174
subst 2166 2149 9 2169 2175
mp 2162 2164 2176
mp 36 320 2177
intro 2178
intro 2179
gen 2180
mp 2153 2160 2181
gen 2182
gen 2183
mp 41 2148 2184
intro 2185
+ 112 18
= 2187 1
+ 1781 5
= 2189 1
+ 1614 1
+ 17 112
+ 2192 1
+ 17 113
= 2193 2194
spec 1600 17 1601
spec 2195 1 2196
= 2189 13
spec 2138 5 2139
refl 19
law 2200
subst 2198 18 1614 2199 2201
subst 2190 2191 31 2197 2202
= 1 2189
+ 1781 1
+ 112 25
= 2205 2206
= 1574 1558
all 2208
spec 23 17 320
spec 2209 5 2210
spec 2207 1 2211
subst 2204 19 20 2212 2201
subst 2188 19 31 2203 2213
gen 2214
gen 2215
gen 2216
mp 35 2186 2217
intro 2218
+ 17 13
+ 910 17
= 1 2221
spec 2209 1 2210
spec 1599 5 2223
refl 26
law 2225
subst 2222 26 2220 2224 2226
= 2187 113
refl 20
law 2229
subst 2228 8 13 1141 2230
subst 2188 2220 26 2227 2231
subst 2190 20 26 2232 2212
gen 2233
gen 2234
gen 2235
mp 30 2219 2236
intro 2237
+ 18 154
+ 17 1107
= 2239 2240
imp 21 2241
all 2242
+ 8 0
+ 5 962
= 2244 2245
ind 21
+ 18 0
= 2248 1
= 18 25
= 1 964
refl 962
law 2252
subst 2251 962 1 968 2253
refl 8
law 2255
subst 2250 1 962 2254 2256
add0 8
law 2258
subst 2249 8 2245 2257 2259
mp 2246 2247 2260
+ 1781 6
= 2262 1
s 19
s 2189
= 2265 1
s 20
s 2187
= 2268 1
+ 17 9
+ 112 1856
= 2271 113
= 1 1121
subst 2273 1107 9 1906 1189
refl 2270
law 2275
subst 2272 9 1107 2274 2276
= 1 2271
addS 17 8
law 2279
subst 2278 2270 2267 2280 2276
subst 2269 2270 2240 2277 2281
= 2265 154
refl 2264
law 2284
subst 2283 19 20 320 2285
subst 2266 2267 2240 2282 2286
addS 18 1
law 2288
subst 2263 2264 2240 2287 2289
intro 2290
gen 2291
mp 2243 2261 2292
gen 2293
gen 2294
mp 24 2238 2295
intro 2296
+ 154 5
= 1107 2298
imp 14 2299
all 2300
= 962 2
ind 14
+ 0 5
= 1 2304
refl 2
law 2306
subst 2305 2 1 1672 2307
subst 1660 1 2 2308 968
mp 2302 2303 2309
= 1856 1
s 13
+ 6 17
= 1 2313
spec 11 1 320
spec 10 5 2315
refl 2298
law 2317
subst 2314 2298 2312 2316 2318
= 1856 154
refl 9
law 2321
subst 2320 8 13 320 2322
subst 2311 2312 2298 2319 2323
subst 1122 9 2298 2324 1906
intro 2325
gen 2326
mp 2301 2310 2327
gen 2328
mp 16 2297 2329
intro 2330
+ 6 154
s 1107
= 2332 2333
imp 10 2334
all 2335
+ 154 0
= 2337 963
ind 10
+ 6 0
= 2340 1
subst 1073 1 962 2254 1096
add0 154
law 2343
subst 2341 154 963 2342 2344
mp 2338 2339 2345
+ 162 6
= 2347 1
s 7
s 1123
= 2350 1
s 9
s 1856
= 2353 154
refl 2352
law 2355
subst 2354 9 1107 2274 2356
= 2350 154
refl 2349
law 2359
subst 2358 7 9 320 2360
subst 2351 2352 2333 2357 2361
addS 6 1
law 2363
subst 2348 2349 2333 2362 2364
intro 2365
gen 2366
mp 2336 2346 2367
gen 2368
mp 12 2331 2369
intro 2370
+ 0 154
= 2372 154
imp 3 2373
all 2374
+ 0 0
= 2376 0
ind 3
add0 0
law 2379
mp 2377 2378 2380
+ 0 6
= 2382 1
s 2
s 2304
= 2385 154
refl 2384
law 2387
subst 2386 2 1 320 2388
addS 0 1
law 2390
subst 2383 2384 154 2389 2391
intro 2392
gen 2393
mp 2375 2381 2394
mp 4 2371 2395"
run_cmd StrongDvdMeta.Checked.install ``target ``certificate `StrongDvdReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ StrongDvdKernel.Derives .pa [] target :=
  (StrongDvdKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : StrongDvdKernel.Env) : StrongDvdKernel.Holds ρ target :=
  StrongDvdKernel.accept_sound verified ρ
theorem paConsistent : ¬ StrongDvdKernel.Derives .pa [] .bot := StrongDvdKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((n2 = n0) → ((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False)))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (n2 = n3))))))) → False)) → False) → False)) → False) → False)) → False) :=
  StrongDvdKernel.export_negative verified StrongDvdKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → ((n2 = n0) → (∃ n3 : Nat, ((n0 * n3) = n1))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (n2 = n3)))))))))) :=
  StrongDvdKernel.export_correct verified StrongDvdKernel.emptyEnv em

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
end StrongDvdReplay
