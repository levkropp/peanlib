-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact NormBasicReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace NormBasicKernel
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

end NormBasicKernel



namespace NormBasicKernel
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

end NormBasicKernel



namespace NormBasicKernel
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

end NormBasicKernel



namespace NormBasicKernel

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

end NormBasicKernel



namespace NormBasicKernel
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

end NormBasicKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace NormBasicKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``NormBasicKernel.Term.var
  | "z" => some ``NormBasicKernel.Term.zero
  | "s" => some ``NormBasicKernel.Term.succ
  | "+" => some ``NormBasicKernel.Term.add
  | "*" => some ``NormBasicKernel.Term.mul
  | "bot" => some ``NormBasicKernel.Form.bot
  | "=" => some ``NormBasicKernel.Form.eq
  | "in" => some ``NormBasicKernel.Form.mem
  | "imp" => some ``NormBasicKernel.Form.imp
  | "all" => some ``NormBasicKernel.Form.allN
  | "allS" => some ``NormBasicKernel.Form.allS
  | "refl" => some ``NormBasicKernel.Law.refl
  | "inj" => some ``NormBasicKernel.Law.injective
  | "nz" => some ``NormBasicKernel.Law.nonzero
  | "add0" => some ``NormBasicKernel.Law.addZero
  | "addS" => some ``NormBasicKernel.Law.addSucc
  | "mul0" => some ``NormBasicKernel.Law.mulZero
  | "mulS" => some ``NormBasicKernel.Law.mulSucc
  | "?" => some ``NormBasicKernel.Proof.hole
  | "hyp" => some ``NormBasicKernel.Proof.hyp
  | "law" => some ``NormBasicKernel.Proof.law
  | "intro" => some ``NormBasicKernel.Proof.intro
  | "mp" => some ``NormBasicKernel.Proof.app
  | "dne" => some ``NormBasicKernel.Proof.dne
  | "gen" => some ``NormBasicKernel.Proof.genN
  | "genS" => some ``NormBasicKernel.Proof.genS
  | "spec" => some ``NormBasicKernel.Proof.specN
  | "specS" => some ``NormBasicKernel.Proof.specS
  | "subst" => some ``NormBasicKernel.Proof.subst
  | "ind" => some ``NormBasicKernel.Proof.ind
  | "comp" => some ``NormBasicKernel.Proof.comp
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

end NormBasicKernel.Export



namespace NormBasicMeta.Direct
open NormBasicKernel Lean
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
  | term (t : NormBasicKernel.Term)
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

def termM : NormBasicKernel.Term → M Expr
  | .var n => do aM ``NormBasicKernel.Term.var #[← natM n]
  | .zero => cM ``NormBasicKernel.Term.zero
  | .succ x => do aM ``NormBasicKernel.Term.succ #[← termM x]
  | .add x y => do aM ``NormBasicKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``NormBasicKernel.Term.mul #[← termM x,← termM y]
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

end NormBasicMeta.Direct

open NormBasicKernel Lean
namespace NormBasicMeta.Checked
open NormBasicMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (NormBasicKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : NormBasicKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : NormBasicKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end NormBasicMeta.Checked

namespace NormBasicMeta.Checked
open NormBasicKernel Lean Direct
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
end NormBasicMeta.Checked



namespace NormBasicReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : NormBasicKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
+ 32 3
= 108 1
imp 109 9
all 110
imp 111 9
= 5 0
imp 112 113
= 1 0
imp 115 113
= 24 49
imp 117 9
all 118
imp 119 9
v n8
* 5 121
s 122
+ 123 3
= 124 55
imp 125 9
all 126
imp 127 9
+ 60 122
= 39 129
imp 130 9
all 131
imp 132 9
imp 133 9
imp 128 134
imp 135 9
imp 48 136
imp 120 137
all 138
all 139
v n5
s 141
* 142 5
s 143
= 74 144
imp 145 9
all 146
imp 147 9
* 3 144
+ 149 32
= 13 150
imp 151 9
all 152
imp 153 9
imp 154 9
imp 148 155
imp 156 9
imp 157 9
imp 140 158
imp 159 9
imp 160 9
imp 22 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 166 9
all 167
imp 168 9
* 3 5
= 170 1
imp 171 9
imp 169 172
imp 173 9
imp 174 9
all 175
imp 176 9
= 4 32
imp 178 9
all 179
imp 180 9
imp 115 9
* 32 3
= 183 5
imp 184 9
all 185
imp 186 9
imp 187 9
imp 182 188
imp 181 189
imp 190 9
imp 177 191
imp 192 9
imp 193 9
imp 116 194
imp 195 9
imp 196 9
imp 114 197
imp 198 9
imp 199 9
all 200
imp 201 9
= 3 0
imp 202 203
all 204
all 205
= 4 5
imp 207 9
all 208
imp 209 9
= 13 0
imp 211 113
= 170 32
imp 213 9
imp 169 214
imp 215 9
imp 216 9
all 217
imp 218 9
imp 211 9
imp 220 188
imp 181 221
imp 222 9
imp 219 223
imp 224 9
imp 225 9
imp 212 226
imp 227 9
imp 228 9
imp 114 229
imp 230 9
imp 231 9
all 232
imp 233 9
= 3 1
imp 234 235
all 236
imp 210 237
all 238
= 4 13
imp 240 9
all 241
imp 242 9
* 5 3
= 244 32
imp 245 9
all 246
imp 247 9
imp 235 9
= 3 13
imp 249 250
imp 248 251
all 252
imp 253 9
imp 243 254
imp 255 9
= 244 13
imp 257 9
all 258
imp 259 9
= 3 5
imp 249 261
imp 260 262
all 263
imp 264 9
imp 210 265
imp 266 9
= 5 3
imp 268 9
+ 39 3
= 270 1
imp 271 9
all 272
imp 273 9
imp 274 113
v n9
* 5 276
s 277
+ 278 3
= 279 55
imp 280 9
all 281
imp 282 9
+ 60 277
= 39 284
imp 285 9
all 286
imp 287 9
imp 288 9
imp 283 289
imp 290 9
imp 48 291
imp 120 292
all 293
all 294
imp 295 158
imp 296 9
imp 297 9
imp 22 298
imp 299 9
imp 300 9
all 301
imp 302 9
imp 303 9
all 304
imp 305 9
imp 306 214
imp 307 9
imp 308 9
all 309
imp 310 9
= 4 39
imp 312 9
all 313
imp 314 9
* 39 3
= 316 5
imp 317 9
all 318
imp 319 9
imp 320 9
imp 220 321
imp 315 322
imp 323 9
imp 311 324
imp 325 9
imp 326 9
imp 212 327
imp 328 9
imp 329 9
imp 275 330
imp 331 9
imp 332 9
all 333
imp 334 9
imp 335 203
all 336
imp 269 337
imp 267 338
imp 256 339
all 340
all 341
+ 13 3
= 343 1
imp 344 9
all 345
imp 346 9
imp 347 337
all 348
all 349
+ 1 3
= 351 5
imp 352 9
all 353
imp 354 9
imp 102 355
all 356
all 357
imp 355 358
all 359
= 351 141
imp 361 9
all 362
imp 363 9
= 270 32
imp 365 9
all 366
imp 367 9
= 24 121
imp 369 9
all 370
imp 371 9
imp 372 292
all 373
all 374
+ 75 3
s 25
* 377 5
s 378
= 376 379
imp 380 9
all 381
imp 382 9
* 3 379
+ 384 39
= 13 385
imp 386 9
all 387
imp 388 9
imp 389 9
imp 383 390
imp 391 9
imp 392 9
imp 375 393
imp 394 9
imp 395 9
imp 22 396
imp 397 9
imp 398 9
all 399
imp 400 9
imp 401 9
all 402
imp 403 9
= 343 5
imp 405 9
all 406
imp 407 9
imp 306 408
imp 404 409
imp 368 410
imp 364 411
all 412
all 413
all 414
all 415
all 416
= 4 141
imp 418 9
all 419
imp 420 9
= 376 32
imp 422 9
all 423
imp 424 9
= 24 5
imp 426 9
all 427
imp 428 9
imp 306 429
imp 404 430
imp 425 431
imp 421 432
all 433
all 434
all 435
all 436
all 437
= 244 39
imp 439 9
all 440
imp 441 9
= 3 32
imp 249 443
imp 442 444
all 445
imp 446 9
imp 181 447
imp 448 9
imp 113 9
imp 29 137
all 451
all 452
imp 453 91
imp 454 9
imp 455 9
imp 22 456
imp 457 9
imp 458 9
all 459
imp 460 9
imp 461 9
all 462
imp 463 9
imp 464 248
all 465
+ 141 3
= 467 1
imp 468 9
all 469
imp 470 9
imp 471 113
= 32 0
imp 473 113
v n10
* 5 475
s 476
+ 477 3
= 478 55
imp 479 9
all 480
imp 481 9
+ 60 476
= 39 483
imp 484 9
all 485
imp 486 9
imp 487 9
imp 482 488
imp 489 9
imp 48 490
imp 120 491
all 492
all 493
imp 494 158
imp 495 9
imp 496 9
imp 22 497
imp 498 9
imp 499 9
all 500
imp 501 9
imp 502 9
all 503
imp 504 9
= 170 39
imp 506 9
imp 505 507
imp 508 9
imp 509 9
all 510
imp 511 9
imp 473 9
* 141 3
= 514 5
imp 515 9
all 516
imp 517 9
imp 518 9
imp 513 519
imp 421 520
imp 521 9
imp 512 522
imp 523 9
imp 524 9
imp 474 525
imp 526 9
imp 527 9
imp 472 528
imp 529 9
imp 530 9
all 531
imp 532 9
imp 533 408
all 534
imp 466 535
imp 535 466
imp 537 9
imp 536 538
imp 539 9
imp 450 540
imp 449 541
all 542
all 543
all 544
imp 545 9
imp 438 546
imp 547 9
imp 548 9
imp 417 549
imp 550 9
imp 551 9
imp 360 552
imp 553 9
imp 554 9
imp 350 555
imp 556 9
imp 557 9
imp 342 558
imp 559 9
imp 560 9
imp 239 561
imp 562 9
imp 563 9
imp 206 564
imp 565 9
imp 566 9
imp 107 567
imp 568 9"
noncomputable def certificate : NormBasicKernel.Proof :=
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
s 51
+ 241 1
* 51 5
s 243
= 242 244
imp 245 89
all 246
imp 247 89
* 1 244
+ 249 51
= 17 250
imp 251 89
all 252
imp 253 89
imp 254 89
imp 248 255
imp 256 89
= 179 0
imp 258 89
all 259
imp 260 89
* 178 122
s 262
= 7 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 5
= 137 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
v n5
* 5 277
s 278
+ 279 1
s 178
* 281 122
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 137 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 276 296
imp 261 297
all 298
all 299
imp 257 89
imp 300 301
imp 302 89
imp 303 89
imp 257 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
all 312
+ 51 1
= 314 6
imp 315 89
all 316
imp 317 89
all 318
= 314 17
imp 320 89
all 321
imp 322 89
= 314 5
imp 324 89
all 325
imp 326 89
= 314 69
imp 328 89
all 329
imp 330 89
imp 327 331
imp 323 332
all 333
all 334
* 122 1
= 336 17
imp 337 89
all 338
imp 339 89
= 336 69
imp 341 89
all 342
imp 343 89
imp 340 344
all 345
all 346
all 347
imp 183 118
all 349
all 350
= 25 69
imp 352 89
all 353
imp 354 89
imp 327 355
all 356
all 357
= 8 122
imp 359 89
all 360
imp 361 89
= 59 17
imp 363 89
all 364
imp 365 89
imp 362 366
imp 327 367
all 368
imp 131 89
imp 369 370
imp 371 89
imp 372 89
imp 327 373
imp 374 89
imp 375 89
all 376
imp 377 89
all 378
all 379
s 122
= 7 381
imp 382 89
all 383
imp 384 89
* 381 1
+ 386 5
= 387 17
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
imp 394 89
all 395
imp 396 89
all 397
all 398
* 263 1
+ 400 5
= 401 137
imp 402 89
all 403
imp 404 89
imp 405 89
imp 267 406
imp 407 89
imp 408 276
all 409
all 410
all 411
all 412
imp 276 89
all 414
imp 415 89
all 416
all 417
all 418
imp 327 207
all 420
* 5 5
* 5 422
s 423
= 58 424
imp 425 89
all 426
imp 427 89
imp 327 428
all 429
* 122 17
* 431 59
* 158 70
= 432 433
all 434
all 435
all 436
all 437
= 314 137
imp 439 89
all 440
imp 441 89
= 8 137
imp 443 89
all 444
imp 445 89
= 59 277
imp 447 89
all 448
imp 449 89
imp 446 450
imp 327 451
all 452
= 25 122
imp 454 89
all 455
imp 456 89
= 7 17
imp 458 89
all 459
imp 460 89
* 178 277
s 462
* 463 5
* 381 277
s 465
* 466 1
s 467
= 464 468
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 461 475
imp 457 476
imp 453 477
imp 442 478
all 479
all 480
all 481
all 482
s 70
* 5 484
+ 485 1
* 17 486
s 487
s 69
* 489 484
= 488 490
all 491
all 492
all 493
= 59 122
imp 495 89
all 496
imp 497 89
imp 214 498
imp 327 499
all 500
= 7 122
imp 502 89
all 503
imp 504 89
* 6 137
s 506
* 507 1
* 381 137
s 509
* 510 17
s 511
= 508 512
imp 513 89
all 514
imp 515 89
imp 505 516
all 517
imp 518 89
all 519
imp 520 89
imp 501 521
imp 323 522
all 523
all 524
s 386
+ 431 5
* 526 527
+ 17 528
* 1 527
+ 530 17
* 531 381
+ 532 5
= 529 533
all 534
all 535
all 536
all 537
= 179 510
imp 539 89
all 540
imp 541 89
* 1 510
+ 543 17
= 277 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 542 549
imp 550 89
* 510 1
= 552 5
imp 553 89
all 554
imp 555 89
+ 277 5
= 557 544
imp 558 89
all 559
imp 560 89
imp 561 89
imp 542 562
imp 563 89
imp 556 564
imp 551 565
all 566
all 567
all 568
all 569
all 570
= 314 122
imp 572 89
all 573
imp 574 89
= 59 137
imp 576 89
all 577
imp 578 89
imp 362 579
imp 327 580
all 581
= 5 544
imp 583 89
all 584
imp 585 89
imp 586 89
imp 542 587
imp 588 89
= 179 277
imp 590 89
all 591
imp 592 89
v n6
* 178 594
s 595
= 7 596
imp 597 89
all 598
imp 599 89
v n7
* 1 596
+ 602 5
= 601 603
imp 604 89
all 605
imp 606 89
imp 607 89
imp 600 608
imp 609 89
= 122 603
imp 611 89
all 612
imp 613 89
imp 614 89
imp 600 615
imp 616 89
imp 610 617
imp 593 618
all 619
all 620
imp 621 89
imp 589 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 362 627
imp 582 628
imp 575 629
all 630
all 631
all 632
all 633
imp 276 446
all 635
all 636
all 637
all 638
imp 210 461
all 640
all 641
s 137
+ 643 1
s 277
= 644 645
imp 646 89
all 647
imp 648 89
* 643 5
+ 650 122
= 651 277
* 643 1
+ 653 17
= 654 277
imp 655 214
imp 652 656
imp 649 657
all 658
all 659
all 660
all 661
all 662
all 663
= 179 381
imp 665 89
all 666
imp 667 89
+ 386 17
= 669 137
imp 670 89
all 671
imp 672 89
imp 673 89
imp 668 674
imp 675 89
= 387 137
imp 677 89
all 678
imp 679 89
imp 680 89
imp 385 681
imp 682 89
imp 683 114
imp 676 684
all 685
all 686
all 687
all 688
imp 276 408
all 690
all 691
all 692
all 693
= 7 510
imp 695 89
all 696
imp 697 89
+ 543 5
= 277 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 698 704
imp 705 89
imp 706 114
imp 551 707
all 708
all 709
all 710
all 711
all 712
= 138 5
imp 714 89
all 715
imp 716 89
* 178 137
s 718
= 7 719
imp 720 89
all 721
imp 722 89
* 1 719
+ 724 5
= 122 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 723 730
imp 731 89
imp 610 732
imp 593 733
all 734
all 735
imp 736 89
all 737
imp 738 89
imp 717 739
imp 369 740
imp 327 741
all 742
all 743
all 744
all 745
+ 381 1
s 650
= 747 748
imp 749 89
all 750
imp 751 89
* 1 748
+ 753 122
= 17 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 752 759
imp 760 89
= 179 594
imp 762 89
all 763
imp 764 89
* 178 601
s 766
= 7 767
imp 768 89
all 769
imp 770 89
v n8
* 1 767
+ 773 5
= 772 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 771 779
imp 780 89
imp 781 276
imp 765 782
all 783
all 784
imp 785 89
imp 761 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 89
all 792
imp 793 89
all 794
all 795
all 796
all 797
* 178 772
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n9
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 610
imp 593 815
all 816
all 817
= 179 122
imp 819 89
all 820
imp 821 89
= 277 725
imp 823 89
all 824
imp 825 89
imp 826 89
imp 723 827
imp 828 89
imp 829 610
imp 822 830
imp 818 831
all 832
all 833
all 834
all 835
all 836
all 837
all 838
* 5 601
s 840
+ 841 1
= 842 283
imp 843 89
all 844
imp 845 89
+ 288 840
= 137 847
imp 848 89
all 849
imp 850 89
imp 851 89
imp 846 852
imp 853 89
imp 276 854
imp 765 855
all 856
all 857
imp 761 89
imp 858 859
imp 860 89
imp 861 89
imp 257 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
s 594
= 179 871
imp 872 89
all 873
imp 874 89
imp 875 855
all 876
all 877
* 122 277
s 879
+ 880 1
s 643
* 882 5
s 883
= 881 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 879
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 878 898
imp 899 89
imp 900 89
imp 257 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 870 909
all 910
all 911
all 912
imp 870 89
all 914
imp 915 89
all 916
all 917
= 70 5
imp 919 89
all 920
imp 921 89
= 336 5
imp 923 89
all 924
imp 925 89
imp 922 926
imp 340 927
all 928
all 929
all 930
* 5 594
s 932
+ 933 1
= 934 283
imp 935 89
all 936
imp 937 89
+ 288 932
= 137 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 938 944
imp 945 89
imp 276 946
imp 261 947
all 948
all 949
= 747 244
imp 951 89
all 952
imp 953 89
+ 249 122
= 17 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 962 89
imp 950 963
imp 964 89
imp 965 89
imp 257 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
= 1 51
imp 974 975
all 976
all 977
= 747 884
imp 979 89
all 980
imp 981 89
+ 889 122
= 17 983
imp 984 89
all 985
imp 986 89
imp 987 89
imp 982 988
imp 989 89
imp 990 89
imp 878 991
imp 992 89
imp 993 89
imp 257 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
= 179 601
imp 1003 89
all 1004
imp 1005 89
* 5 772
s 1007
+ 1008 1
= 1009 283
imp 1010 89
all 1011
imp 1012 89
+ 288 1007
= 137 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1013 1019
imp 1020 89
imp 276 1021
imp 1006 1022
all 1023
all 1024
* 645 5
s 1026
= 747 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 122
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
imp 1040 89
imp 1025 1041
imp 1042 89
imp 1043 89
imp 257 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
* 1 122
= 5 1053
imp 1054 89
imp 1052 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1002 1060
all 1061
all 1062
all 1063
= 644 1027
imp 1065 89
all 1066
imp 1067 89
+ 1032 137
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 1025 1077
imp 1078 89
imp 1079 89
imp 257 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1052 114
imp 1088 1089
all 1090
all 1091
all 1092
all 1093
* 5 805
s 1095
+ 1096 1
= 1097 283
imp 1098 89
all 1099
imp 1100 89
+ 288 1095
= 137 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 276 1109
imp 765 1110
all 1111
all 1112
imp 1113 859
imp 1114 89
imp 1115 89
imp 257 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
+ 772 594
= 179 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 1110
all 1130
all 1131
* 277 122
s 1133
+ 1134 1
+ 594 137
s 1136
* 1137 5
s 1138
= 1135 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 1133
= 17 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
imp 1152 89
imp 1132 1153
imp 1154 89
imp 1155 89
imp 257 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1124 1164
all 1165
all 1166
imp 870 1167
all 1168
all 1169
all 1170
= 179 772
imp 1172 89
all 1173
imp 1174 89
imp 1175 1110
all 1176
all 1177
* 871 5
s 1179
= 644 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 137
= 17 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 89
imp 1178 1194
imp 1195 89
imp 1196 89
imp 257 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1006 1110
all 1206
all 1207
imp 1208 1041
imp 1209 89
imp 1210 89
imp 257 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 922
imp 1205 1220
imp 142 1221
all 1222
all 1223
all 1224
all 1225
all 1226
= 17 0
imp 1228 89
* 431 1
= 1230 158
imp 1231 89
all 1232
imp 1233 89
imp 1234 922
imp 1229 1235
all 1236
all 1237
all 1238
= 242 277
imp 1240 89
all 1241
imp 1242 89
v n10
* 5 1244
s 1245
+ 1246 1
= 1247 283
imp 1248 89
all 1249
imp 1250 89
+ 288 1245
= 137 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
imp 276 1259
imp 1006 1260
all 1261
all 1262
imp 1263 1041
imp 1264 89
imp 1265 89
imp 257 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
= 64 122
imp 1274 1275
all 1276
* 277 1
= 1278 5
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
= 179 805
imp 1284 89
all 1285
imp 1286 89
imp 1287 1260
all 1288
all 1289
s 601
* 1291 5
s 1292
= 747 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 122
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1306 89
imp 1290 1307
imp 1308 89
imp 1309 89
imp 257 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 579
all 1319
= 138 17
imp 1321 89
all 1322
imp 1323 89
imp 1320 1324
imp 1324 1320
imp 1326 89
imp 1325 1327
imp 1328 89
imp 1283 1329
imp 1277 1330
imp 1229 1331
imp 1243 1332
all 1333
all 1334
all 1335
all 1336
all 1337
+ 277 1
= 1339 51
imp 1340 89
all 1341
imp 1342 89
imp 1343 1228
= 122 0
imp 1345 1228
imp 1175 1260
all 1347
all 1348
= 747 1180
imp 1350 89
all 1351
imp 1352 89
+ 1185 122
= 17 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1353 1359
imp 1360 89
imp 1361 89
imp 1349 1362
imp 1363 89
imp 1364 89
imp 257 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
* 1 17
= 1374 137
imp 1375 89
imp 1373 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1345 89
= 1278 17
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1382 1387
imp 1243 1388
imp 1389 89
imp 1381 1390
imp 1391 89
imp 1392 89
imp 1346 1393
imp 1394 89
imp 1395 89
imp 1344 1396
imp 1397 89
imp 1219 1275
imp 1398 1399
all 1400
all 1401
all 1402
all 1403
all 1404
= 138 51
imp 1406 89
all 1407
imp 1408 89
= 5 0
imp 1409 1410
imp 1228 1410
imp 1275 89
imp 1219 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
= 242 137
imp 1419 89
all 1420
imp 1421 89
* 137 1
= 1423 5
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1229 1428
imp 1422 1429
imp 1430 89
imp 1418 1431
imp 1432 89
imp 1433 89
imp 1412 1434
imp 1435 89
imp 1436 89
imp 1411 1437
imp 1438 89
all 1399
imp 1439 1440
all 1441
all 1442
all 1443
all 1444
imp 1439 1430
all 1446
all 1447
all 1448
all 1449
imp 1219 579
all 1451
imp 1439 1452
all 1453
all 1454
all 1455
all 1456
= 123 51
imp 1458 89
all 1459
imp 1460 89
imp 1461 1410
= 0 0
imp 1463 1410
= 64 0
imp 1465 89
imp 1052 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 242 122
imp 1472 89
all 1473
imp 1474 89
imp 1463 89
imp 926 89
imp 1476 1477
imp 1475 1478
imp 1479 89
imp 1471 1480
imp 1481 89
imp 1482 89
imp 1464 1483
imp 1484 89
imp 1485 89
imp 1462 1486
imp 1487 89
imp 1488 1410
all 1489
all 1490
all 1491
imp 1439 1411
all 1493
all 1494
all 1495
all 1496
+ 594 1
= 1498 51
imp 1499 89
all 1500
imp 1501 89
imp 1502 1345
= 137 0
imp 1504 1345
v n11
* 5 1506
s 1507
+ 1508 1
= 1509 283
imp 1510 89
all 1511
imp 1512 89
+ 288 1507
= 137 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 276 1521
imp 1287 1522
all 1523
all 1524
imp 1525 1307
imp 1526 89
imp 1527 89
imp 257 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
= 1053 277
imp 1537 89
imp 1536 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 242 594
imp 1544 89
all 1545
imp 1546 89
imp 1504 89
* 594 1
= 1549 122
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1547 1555
imp 1556 89
imp 1543 1557
imp 1558 89
imp 1559 89
imp 1505 1560
imp 1561 89
imp 1562 89
imp 1503 1563
imp 1564 89
imp 1502 1410
imp 1504 1410
imp 1006 1522
all 1568
all 1569
imp 1570 1041
imp 1571 89
imp 1572 89
imp 257 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
= 64 277
imp 1582 89
imp 1581 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 1549 5
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1548 1593
imp 1547 1594
imp 1595 89
imp 1588 1596
imp 1597 89
imp 1598 89
imp 1567 1599
imp 1600 89
imp 1601 89
imp 1566 1602
imp 1603 89
= 122 5
imp 1604 1605
imp 1565 1606
all 1607
all 1608
all 1609
all 1610
all 1611
all 1612
imp 922 89
imp 1439 89
all 1615
imp 1616 89
imp 1617 201
all 1618
imp 1614 1619
all 1620
all 1621
imp 202 118
imp 922 1623
all 1624
all 1625
= 48 5
imp 1627 89
all 1628
imp 1629 89
imp 1630 201
all 1631
imp 366 114
imp 922 1633
all 1634
all 1635
= 59 51
imp 1637 89
all 1638
imp 1639 89
imp 1640 975
all 1641
= 25 51
imp 1643 89
all 1644
imp 1645 89
imp 1646 1619
all 1647
all 1648
= 51 0
imp 1650 1410
= 64 51
imp 1652 89
imp 1052 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1650 89
imp 1659 1477
imp 1475 1660
imp 1661 89
imp 1658 1662
imp 1663 89
imp 1664 89
imp 1651 1665
imp 1666 89
imp 1667 89
imp 1462 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 201
all 1674
all 1675
imp 1604 89
all 1677
imp 1678 89
= 1 17
imp 1679 1680
all 1681
imp 1439 1682
all 1683
all 1684
all 1685
all 1686
imp 870 327
all 1688
all 1689
imp 327 1690
all 1691
imp 201 1410
= 52 5
imp 1694 89
imp 1052 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
= 336 51
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 202 1705
imp 1475 1706
imp 1707 89
imp 1700 1708
imp 1709 89
imp 1710 89
imp 1693 1711
imp 1712 89
imp 1713 89
imp 1462 1714
imp 1715 89
imp 870 1716
imp 1475 1717
all 1718
all 1719
all 1720
= 242 17
imp 1722 89
all 1723
imp 1724 89
imp 1343 1410
imp 1274 1413
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1229 1283
imp 1243 1732
imp 1733 89
imp 1731 1734
imp 1735 89
imp 1736 89
imp 1412 1737
imp 1738 89
imp 1739 89
imp 1726 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 1680
imp 1088 1746
all 1747
all 1748
imp 1725 1749
all 1750
all 1751
= 179 51
imp 1753 89
all 1754
imp 1755 89
imp 1756 297
all 1757
all 1758
* 241 5
s 1760
= 747 1761
imp 1762 89
all 1763
imp 1764 89
* 1 1761
+ 1766 122
= 17 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1765 1772
imp 1773 89
imp 1774 89
imp 1759 1775
imp 1776 89
imp 1777 89
imp 257 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
all 1786
= 242 5
imp 1788 89
all 1789
imp 1790 89
imp 1052 1413
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1229 1477
imp 1475 1797
imp 1798 89
imp 1796 1799
imp 1800 89
imp 1801 89
imp 1412 1802
imp 1803 89
imp 1804 89
imp 1462 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 975
all 1811
imp 1791 1812
all 1813
imp 975 89
imp 1815 1680
imp 498 1816
all 1817
imp 1818 89
imp 1725 1819
imp 1820 89
= 1 5
imp 1815 1822
imp 366 1823
all 1824
imp 1825 89
imp 1791 1826
imp 1827 89
imp 922 114
imp 114 922
imp 1830 89
imp 1829 1831
imp 1832 89
imp 1828 1833
imp 1821 1834
all 1835
all 1836
imp 197 1619
imp 1828 1838
imp 1821 1839
all 1840
all 1841
= 314 277
imp 1843 89
all 1844
imp 1845 89
imp 1219 118
imp 1205 1847
imp 142 1848
imp 1846 1849
all 1850
all 1851
all 1852
all 1853
all 1854
= 644 122
imp 1856 89
all 1857
imp 1858 89
s 156
+ 1860 1
= 1861 158
imp 1862 89
all 1863
imp 1864 89
imp 118 1865
imp 323 1866
imp 1859 1867
all 1868
all 1869
all 1870
all 1871
imp 1219 196
imp 1205 1873
imp 1859 1874
imp 1243 1875
all 1876
all 1877
all 1878
all 1879
all 1880
imp 1617 89
all 1882
imp 1883 89
all 1884
all 1885
imp 1052 366
all 1887
imp 1745 131
all 1889
imp 1888 1890
imp 1890 1888
imp 1892 89
imp 1891 1893
imp 1894 89
imp 202 1895
imp 1475 1896
all 1897
all 1898
all 1899
= 1 122
imp 1815 1901
imp 579 1902
all 1903
imp 1904 89
imp 1475 1905
imp 1906 89
imp 1410 89
imp 765 1022
all 1909
all 1910
imp 1911 859
imp 1912 89
imp 1913 89
imp 257 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 498
all 1923
imp 1345 1410
= 64 137
imp 1926 89
imp 1274 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1382 1283
imp 1243 1933
imp 1934 89
imp 1932 1935
imp 1936 89
imp 1937 89
imp 1925 1938
imp 1939 89
imp 1940 89
imp 1726 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 118
all 1947
imp 1924 1948
imp 1948 1924
imp 1950 89
imp 1949 1951
imp 1952 89
imp 1908 1953
imp 1907 1954
all 1955
all 1956
all 1957
imp 1958 89
imp 1881 1959
imp 1960 89
imp 1961 89
imp 1855 1962
imp 1963 89
imp 1964 89
imp 1692 1965
imp 1966 89
imp 1967 89
imp 1649 1968
imp 1969 89
imp 1970 89
imp 1842 1971
imp 1972 89
imp 1973 89
imp 1814 1974
imp 1975 89
imp 1976 89
imp 1676 1977
imp 1978 89
hyp
mp 918 1980 1980
mp 1676 1980 1980
mp 1814 1980 1980
mp 1842 1980 1980
mp 1649 1980 1980
mp 1692 1980 1980
mp 1855 1980 1980
mp 1881 1980 1980
mp 1958 1988 1980
intro 1989
mp 1961 1987 1990
intro 1991
mp 1964 1986 1992
intro 1993
mp 1967 1985 1994
intro 1995
mp 1970 1984 1996
intro 1997
mp 1973 1983 1998
intro 1999
mp 1976 1982 2000
intro 2001
mp 1979 1981 2002
intro 2003
intro 2004
imp 1219 366
all 2006
imp 1581 1413
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1229 1593
imp 1547 2013
imp 2014 89
imp 2012 2015
imp 2016 89
imp 2017 89
imp 1412 2018
imp 2019 89
imp 2020 89
imp 1566 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 131
all 2027
imp 2007 2028
imp 2028 2007
imp 2030 89
imp 2029 2031
imp 2032 89
imp 202 2033
imp 1422 2034
imp 1274 366
all 2036
+ 601 1
= 2038 51
imp 2039 89
all 2040
imp 2041 89
imp 2042 1410
v n12
* 5 2044
s 2045
+ 2046 1
= 2047 283
imp 2048 89
all 2049
imp 2050 89
+ 288 2045
= 137 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2051 2057
imp 2058 89
imp 276 2059
imp 1006 2060
all 2061
all 2062
imp 2063 1041
imp 2064 89
imp 2065 89
imp 257 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 1413
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
= 242 601
imp 2080 89
all 2081
imp 2082 89
* 601 1
= 2084 5
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 1229 2089
imp 2083 2090
imp 2091 89
imp 2079 2092
imp 2093 89
imp 2094 89
imp 1412 2095
imp 2096 89
imp 2097 89
imp 2043 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 131
all 2104
imp 2037 2105
imp 2105 2037
imp 2107 89
imp 2106 2108
imp 2109 89
imp 202 2110
imp 1243 2111
all 2112
spec 1899 17 1980
spec 2113 1 2114
spec 2035 5 2115
mp 1475 1980 1980
intro 2117
intro 2118
mp 1906 1980 2119
intro 2120
dne 2121
mp 1475 2116 2122
mp 1908 2123 1980
intro 2124
intro 2125
gen 2126
gen 2127
gen 2128
mp 1958 2005 2129
intro 2130
imp 1175 1522
all 2132
all 2133
imp 2134 1362
imp 2135 89
imp 2136 89
imp 257 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 1926
all 2146
= 179 1244
imp 2148 89
all 2149
imp 2150 89
imp 2151 1522
all 2152
all 2153
s 772
* 2155 5
s 2156
= 747 2157
imp 2158 89
all 2159
imp 2160 89
* 1 2157
+ 2162 122
= 17 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2161 2168
imp 2169 89
imp 2170 89
imp 2154 2171
imp 2172 89
imp 2173 89
imp 257 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 450
all 2183
= 1339 122
imp 2185 89
all 2186
imp 2187 89
imp 2184 2188
imp 2188 2184
imp 2190 89
imp 2189 2191
imp 2192 89
imp 1593 2193
imp 2147 2194
imp 1382 2195
imp 1547 2196
imp 2074 1582
all 2198
= 179 1506
imp 2200 89
all 2201
imp 2202 89
imp 2203 2060
all 2204
all 2205
s 805
* 2207 5
s 2208
= 747 2209
imp 2210 89
all 2211
imp 2212 89
* 1 2209
+ 2214 122
= 17 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
imp 2222 89
imp 2206 2223
imp 2224 89
imp 2225 89
imp 257 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
= 59 594
imp 2235 89
all 2236
imp 2237 89
imp 2234 2238
all 2239
= 1498 17
imp 2241 89
all 2242
imp 2243 89
imp 2240 2244
imp 2244 2240
imp 2246 89
imp 2245 2247
imp 2248 89
imp 2089 2249
imp 2199 2250
imp 1548 2251
imp 2083 2252
all 2253
= 242 772
imp 2255 89
all 2256
imp 2257 89
v n13
* 5 2259
s 2260
+ 2261 1
= 2262 283
imp 2263 89
all 2264
imp 2265 89
+ 288 2260
= 137 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 276 2274
imp 1006 2275
all 2276
all 2277
imp 2278 1041
imp 2279 89
imp 2280 89
imp 257 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 1275
all 2290
* 772 1
= 2292 5
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
= 179 2044
imp 2298 89
all 2299
imp 2300 89
imp 2301 2275
all 2302
all 2303
s 1244
* 2305 5
s 2306
= 747 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 122
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
imp 2320 89
imp 2304 2321
imp 2322 89
imp 2323 89
imp 257 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 579
all 2333
= 2038 17
imp 2335 89
all 2336
imp 2337 89
imp 2334 2338
imp 2338 2334
imp 2340 89
imp 2339 2341
imp 2342 89
imp 2297 2343
imp 2291 2344
imp 1229 2345
imp 2258 2346
all 2347
all 2348
= 242 805
imp 2350 89
all 2351
imp 2352 89
v n14
* 5 2354
s 2355
+ 2356 1
= 2357 283
imp 2358 89
all 2359
imp 2360 89
+ 288 2355
= 137 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2361 2367
imp 2368 89
imp 276 2369
imp 1006 2370
all 2371
all 2372
imp 2373 1041
imp 2374 89
imp 2375 89
imp 257 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 1275
all 2385
* 805 1
= 2387 5
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 1287 2370
all 2393
all 2394
imp 2395 1307
imp 2396 89
imp 2397 89
imp 257 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 579
all 2407
imp 2408 1324
imp 1324 2408
imp 2410 89
imp 2409 2411
imp 2412 89
imp 2392 2413
imp 2386 2414
imp 1229 2415
imp 2353 2416
all 2417
all 2418
all 2419
spec 1337 137 1980
spec 2420 122 2421
spec 2349 17 2422
spec 2254 5 2423
spec 2197 1 2424
mp 1243 2425 1980
mp 1229 2426 1980
imp 1502 1228
imp 2145 1927
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 1382 1593
imp 1547 2434
imp 2435 89
imp 2433 2436
imp 2437 89
imp 2438 89
imp 1346 2439
imp 2440 89
imp 2441 89
imp 2428 2442
imp 2443 89
imp 2444 2147
imp 2074 1583
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 1548 2089
imp 2083 2451
imp 2452 89
imp 2450 2453
imp 2454 89
imp 2455 89
imp 1567 2456
imp 2457 89
imp 2458 89
imp 2043 2459
imp 2460 89
imp 2461 2199
all 2462
+ 772 1
= 2464 51
imp 2465 89
all 2466
imp 2467 89
imp 2468 1410
imp 2289 1413
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 1229 2297
imp 2258 2475
imp 2476 89
imp 2474 2477
imp 2478 89
imp 2479 89
imp 1412 2480
imp 2481 89
imp 2482 89
imp 2469 2483
imp 2484 89
imp 2485 2291
all 2486
all 2487
spec 1444 137 1980
spec 2488 17 2489
spec 2463 5 2490
spec 2445 1 2491
mp 1742 2492 1980
mp 1277 2427 2493
imp 2444 2435
imp 2461 2452
all 2496
imp 2485 2476
all 2498
all 2499
spec 1449 137 1980
spec 2500 17 2501
spec 2497 5 2502
spec 2495 1 2503
mp 1742 2504 1980
mp 1243 2505 1980
mp 1229 2506 1980
mp 1283 2494 2507
mp 1325 1980 1980
intro 2509
intro 2510
mp 1328 2508 2511
intro 2512
dne 2513
mp 1320 2514 1980
mp 1324 1980 2515
intro 2516
gen 2517
mp 1744 1980 2518
intro 2519
dne 2520
intro 2521
gen 2522
intro 2523
mp 1891 1980 2524
imp 1745 89
all 2526
imp 2026 89
all 2528
imp 2529 89
spec 1885 17 1980
spec 2530 1 2531
imp 1178 1362
imp 2533 89
imp 2534 89
imp 257 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 498
all 2544
mp 1326 1980 1980
intro 2546
intro 2547
mp 1328 2508 2548
intro 2549
dne 2550
imp 2444 89
all 2552
imp 2553 89
imp 2461 89
all 2555
imp 2556 89
= 1339 5
imp 2558 89
all 2559
imp 2560 89
imp 2557 2561
spec 2562 5 1980
spec 2552 1 1980
mp 1742 2564 1980
intro 2565
mp 2554 2563 2566
mp 1324 2551 2567
mp 1320 1980 2568
intro 2569
gen 2570
mp 1744 1980 2571
intro 2572
dne 2573
mp 2545 1980 2574
intro 2575
gen 2576
mp 2527 2532 2577
intro 2578
dne 2579
intro 2580
mp 1892 2525 2581
intro 2582
intro 2583
intro 2584
gen 2585
gen 2586
gen 2587
mp 1900 2131 2588
intro 2589
imp 2527 89
imp 461 2591
all 2592
all 2593
= 7 6
imp 2595 89
all 2596
imp 2597 89
= 7 178
imp 2599 89
all 2600
imp 2601 89
imp 2602 2591
imp 461 2530
all 2604
spec 2605 203 1980
spec 2603 1 2606
spec 102 203 1980
mp 2598 2607 2608
gen 2609
intro 2610
all 2603
imp 2593 2612
all 2613
= 7 0
imp 2615 89
all 2616
imp 2617 89
imp 2618 1884
all 2619
ind 2593
spec 191 1 1980
imp 107 196
imp 261 2623
= 747 17
imp 2625 89
all 2626
imp 2627 89
= 747 5
imp 2629 89
all 2630
imp 2631 89
imp 118 2632
imp 2628 2633
all 2634
spec 135 203 1980
spec 2635 0 2636
spec 2624 1 2637
mp 2618 2638 1980
spec 107 1 1980
mp 107 2639 2640
mp 190 2622 2641
intro 2642
dne 2643
intro 2644
gen 2645
mp 2620 2621 2646
imp 1461 89
imp 1409 1463
imp 1410 1463
imp 261 1110
all 2651
all 2652
imp 2653 963
imp 2654 89
imp 2655 89
imp 257 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 64 17
imp 2665 89
imp 2664 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 1908 1428
imp 1422 2672
imp 2673 89
imp 2671 2674
imp 2675 89
imp 2676 89
imp 2650 2677
imp 2678 89
imp 2679 89
imp 2649 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
spec 2526 0 1980
imp 1461 1463
imp 201 1463
imp 261 1022
all 2689
all 2690
imp 2691 963
imp 2692 89
imp 2693 89
imp 257 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
= 64 5
imp 2703 89
imp 2702 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 202 1477
imp 1475 2710
imp 2711 89
imp 2709 2712
imp 2713 89
imp 2714 89
imp 2688 2715
imp 2716 89
imp 2717 89
imp 2687 2718
imp 2719 89
spec 2683 1 1980
refl 0
law 2722
intro 2723
mp 2687 1980 2724
mp 2688 1980 2724
imp 261 855
all 2727
all 2728
imp 2729 301
imp 2730 89
imp 2731 89
imp 257 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 56 89
imp 2740 2741
imp 2742 89
spec 2707 51 1980
spec 312 17 1980
mp 2740 1980 2745
spec 56 1 1980
mp 56 2746 2747
intro 2748
mp 2743 2744 2749
intro 2750
mp 2709 1980 2751
intro 1980
intro 2753
mp 2711 2752 2754
intro 2755
mp 2714 2726 2756
intro 2757
mp 2717 2725 2758
intro 2759
mp 2720 2721 2760
intro 2761
mp 2685 2686 2762
intro 2763
mp 2591 1980 2764
intro 2765
imp 1581 1927
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 2436
imp 2772 89
imp 2773 89
imp 1925 2774
imp 2775 89
imp 2776 89
imp 1566 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2103 89
all 2786
imp 2787 89
imp 505 2788
spec 2789 1 1980
+ 244 1
= 2791 17
imp 2792 89
all 2793
imp 2794 89
= 7 244
imp 2796 89
all 2797
imp 2798 89
* 51 17
s 2800
= 179 2801
imp 2802 89
all 2803
imp 2804 89
+ 2801 1
= 2806 5
imp 2807 89
all 2808
imp 2809 89
imp 2810 196
imp 2805 2811
s 55
spec 2635 2813 2636
spec 2812 5 2814
= 203 2813
= 6 1
imp 2817 196
spec 120 203 1980
spec 2818 2813 2819
= 1 244
= 244 1
+ 1 51
spec 15 1 1980
spec 14 51 2824
+ 5 51
= 1 2826
= 2826 1
+ 1 0
s 2829
+ 5 0
s 2831
= 2832 203
add0 1
law 2834
refl 2830
law 2836
subst 2833 2829 1 2835 2837
addS 1 0
law 2839
subst 2828 2830 203 2838 2840
refl 2823
law 2842
subst 2827 2823 203 2841 2843
= 244 203
refl 2813
law 2846
subst 2845 55 1 2747 2847
subst 2822 203 2823 2844 2848
subst 2822 2823 314 2825 2849
subst 2821 2813 314 2850 2847
subst 2817 2823 314 2825 2844
subst 2817 314 2813 2851 2852
mp 2816 2820 2853
mp 2799 2815 2854
* 137 5
+ 2856 1
= 2857 17
imp 2858 89
all 2859
imp 2860 89
= 2791 2856
imp 2862 89
all 2863
imp 2864 89
* 277 17
= 2806 2866
imp 2867 89
all 2868
imp 2869 89
+ 2866 1
= 2871 5
imp 2872 89
all 2873
imp 2874 89
imp 2875 2810
imp 2870 2876
* 51 122
s 2878
+ 2879 1
= 2880 17
imp 2881 89
all 2882
imp 2883 89
= 2880 5
imp 2885 89
all 2886
imp 2887 89
imp 118 2888
imp 2884 2889
all 2890
spec 135 2813 1980
spec 2891 336 2892
spec 2877 5 2893
* 277 5
= 2806 2895
imp 2896 89
all 2897
imp 2898 89
imp 118 2899
imp 323 2900
imp 1243 2901
* 594 5
= 2806 2903
imp 2904 89
all 2905
imp 2906 89
imp 118 2907
imp 323 2908
imp 1547 2909
all 2910
= 2806 158
imp 2912 89
all 2913
imp 2914 89
imp 118 2915
imp 323 2916
imp 1475 2917
all 2918
all 2919
spec 1871 51 1980
spec 2920 122 2921
spec 2911 1 2922
spec 2902 1 2923
imp 1409 89
imp 2561 89
= 7 277
imp 2927 89
all 2928
imp 2929 89
imp 2926 2930
spec 641 122 1980
spec 2931 51 2932
mp 2925 2933 1980
mp 1422 2924 2934
= 0 1
imp 2936 89
imp 2937 327
imp 107 2938
spec 220 0 1980
spec 2939 1 2940
mp 107 2941 2640
= 17 1
= 1423 0
refl 1
law 2945
subst 1822 1 0 1980 2946
mul0 122
law 2948
subst 2944 0 1 2947 2949
= 1 2856
refl 336
law 2952
subst 2951 336 5 1980 2953
subst 2943 336 0 2950 2954
mp 1410 1980 2955
intro 2956
subst 201 0 1 1980 2723
mp 201 2957 2958
intro 2959
mp 2937 2942 2960
mp 327 2935 2961
spec 102 1 1980
mp 102 2962 2963
mp 2865 2894 2964
= 2856 1
imp 2966 2875
spec 120 336 1980
spec 2967 5 2968
mp 923 2969 1980
mp 2861 2965 2970
mp 2795 2855 2971
mp 461 2790 2972
imp 2557 89
all 2974
imp 2975 89
= 277 0
imp 2977 1410
= 64 594
imp 2979 89
imp 2289 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2977 89
imp 2986 2297
imp 2258 2987
imp 2988 89
imp 2985 2989
imp 2990 89
imp 2991 89
imp 2978 2992
imp 2993 89
imp 2994 89
imp 2469 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
+ 805 1
= 3004 51
imp 3005 89
all 3006
imp 3007 89
imp 3008 1410
= 594 0
imp 3010 1410
= 64 601
imp 3012 89
imp 2384 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3010 89
imp 3019 2392
imp 2353 3020
imp 3021 89
imp 3018 3022
imp 3023 89
imp 3024 89
imp 3011 3025
imp 3026 89
imp 3027 89
imp 3009 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
= 381 0
imp 2468 3037
imp 2977 3037
= 179 2207
imp 3040 89
all 3041
imp 3042 89
imp 3043 2275
all 3044
all 3045
s 1291
* 3047 5
s 3048
= 747 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 122
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 89
imp 3046 3063
imp 3064 89
imp 3065 89
imp 257 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 2980
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 2989
imp 3080 89
imp 3081 89
imp 3039 3082
imp 3083 89
imp 3084 89
imp 3038 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
spec 3034 178 1980
= 178 0
imp 2042 3092
imp 1504 3092
= 179 2155
imp 3095 89
all 3096
imp 3097 89
imp 3098 2060
all 3099
all 3100
s 871
* 3102 5
s 3103
= 747 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 122
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3101 3118
imp 3119 89
imp 3120 89
imp 257 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
= 1374 277
imp 3130 89
imp 3129 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
= 2084 17
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 1548 3141
imp 2083 3142
imp 3143 89
imp 3136 3144
imp 3145 89
imp 3146 89
imp 3094 3147
imp 3148 89
imp 3149 89
imp 3093 3150
imp 3151 89
spec 3088 5 1980
mp 2042 1980 1980
intro 3154
dne 3155
intro 3156
mp 3093 1980 3157
mp 1504 1980 1980
intro 3159
dne 3160
intro 3161
mp 3094 1980 3162
= 179 1291
imp 3164 89
all 3165
imp 3166 89
imp 3167 1522
all 3168
all 3169
* 122 805
s 3171
+ 3172 1
s 645
* 3174 5
s 3175
= 3173 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 3171
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
imp 3189 89
imp 3170 3190
imp 3191 89
imp 3192 89
imp 257 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
* 1 594
* 3202 5
= 3203 137
imp 3204 89
imp 3201 3205
imp 3206 89
spec 3134 3202 1980
imp 1175 2060
all 3209
all 3210
imp 3211 1362
imp 3212 89
imp 3213 89
imp 257 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
* 122 1244
s 3223
+ 3224 1
= 3225 3104
imp 3226 89
all 3227
imp 3228 89
+ 3109 3223
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 89
imp 3101 3238
imp 3239 89
imp 3240 89
imp 257 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3222 3249
imp 765 2275
all 3251
all 3252
imp 3253 859
imp 3254 89
imp 3255 89
imp 257 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 875 2275
all 3265
all 3266
* 122 1506
s 3268
+ 3269 1
= 3270 884
imp 3271 89
all 3272
imp 3273 89
+ 889 3268
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 3267 3283
imp 3284 89
imp 3285 89
imp 257 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3264 3294
all 3295
spec 912 594 1980
spec 3296 17 3297
spec 3250 1 3298
mp 1581 3299 1980
mp 3201 1980 3300
* 840 17
= 3302 1
* 594 64
* 5 17
* 601 3305
= 3306 1
* 594 122
= 3306 2084
refl 3304
law 3310
subst 3309 64 122 1980 3311
subst 3307 3308 137 1980 3312
* 1 932
= 1 3306
* 1 2903
* 601 17
* 5 3317
= 3318 59
* 1 601
= 2084 3320
spec 66 594 1980
spec 3321 5 3322
refl 3316
law 3324
subst 3319 2903 932 3323 3325
* 840 1
* 5 2084
= 3327 3328
spec 86 1 1980
spec 85 594 3330
spec 3329 5 3331
* 1549 5
* 601 5
* 3334 17
= 3335 1374
spec 3321 1 3322
refl 3333
law 3338
subst 3336 1549 3202 3337 3339
= 1 3335
* 3334 1
* 601 59
= 3342 3343
* 772 5
* 3345 1
* 772 59
= 3346 3347
all 3348
spec 86 594 1980
spec 3349 1 3350
spec 3344 5 3351
subst 3341 3333 3304 3352 3339
subst 3307 3333 3203 3340 3353
subst 3307 3203 3316 3332 3354
subst 3307 3316 3314 3326 3355
subst 3315 3304 3314 3356 3311
subst 3303 3316 3314 3326 3332
subst 3303 3314 3304 3357 3358
subst 3303 3304 137 3313 3359
mp 3204 3301 3360
intro 3361
mp 3207 3208 3362
intro 3363
mp 3136 1980 3364
mp 2083 1980 1980
= 277 1
= 2084 0
= 1 137
refl 122
law 3370
subst 3369 122 0 1980 3371
mul0 594
law 3373
subst 3368 0 122 3372 3374
* 601 137
= 1 3376
refl 3308
law 3378
subst 3377 3308 137 1980 3379
subst 3367 3308 0 3375 3380
mp 1504 1980 3381
intro 3382
mp 1382 3366 3383
intro 3384
intro 3385
mp 3143 3365 3386
intro 3387
mp 3146 3163 3388
intro 3389
mp 3149 3158 3390
intro 3391
mp 3152 3153 3392
intro 3393
mp 3090 3091 3394
intro 3395
intro 3396
mp 1275 1980 1980
intro 3398
intro 3399
mp 2008 1980 3400
intro 3401
dne 3402
mp 1275 3397 3403
intro 3404
mp 1581 1980 1980
intro 3406
intro 3407
mp 2008 1980 3408
intro 3409
dne 3410
mp 1581 3405 3411
intro 3412
mp 2009 3413 1980
mp 3036 1980 3414
intro 3415
gen 3416
mp 2011 1980 3417
intro 3418
dne 3419
intro 3420
mp 2014 1980 1980
intro 3422
intro 3423
mp 2016 1980 3424
intro 3425
dne 3426
mp 2014 3421 3427
intro 3428
mp 2012 1980 1980
intro 3430
intro 3431
mp 2016 1980 3432
intro 3433
dne 3434
mp 2012 3429 3435
intro 3436
mp 2017 1980 1980
intro 3438
intro 3439
mp 2019 1980 3440
intro 3441
dne 3442
mp 2017 3437 3443
intro 3444
mp 1412 1980 1980
intro 3446
intro 3447
mp 2019 1980 3448
intro 3449
dne 3450
mp 1412 3445 3451
intro 3452
mp 2020 1980 1980
intro 3454
intro 3455
mp 2022 1980 3456
intro 3457
dne 3458
mp 2020 3453 3459
intro 3460
mp 1566 1980 1980
intro 3462
intro 3463
mp 2022 1980 3464
intro 3465
dne 3466
mp 1566 3461 3467
intro 3468
mp 2023 3469 1980
mp 3003 1980 3470
intro 3471
gen 3472
mp 2025 1980 3473
intro 3474
dne 3475
mp 2976 1980 3476
intro 3477
gen 3478
mp 2529 2973 3479
intro 3480
dne 3481
mp 2785 1980 3482
intro 3483
gen 3484
mp 925 1980 3485
intro 3486
dne 3487
mp 2591 1980 3488
intro 3489
mp 1477 2766 3490
intro 3491
dne 3492
mp 2591 1980 3493
intro 3494
mp 201 1980 1980
intro 3496
dne 3497
intro 3498
intro 3499
mp 2711 2752 3500
intro 3501
mp 2714 2726 3502
intro 3503
mp 2717 2725 3504
intro 3505
mp 2720 2721 3506
intro 3507
mp 2685 2686 3508
intro 3509
mp 2591 1980 3510
intro 3511
mp 202 3495 3512
intro 3513
dne 3514
mp 2591 1980 3515
intro 3516
= 242 51
imp 3518 89
all 3519
imp 3520 89
spec 191 51 1980
imp 717 1791
imp 1422 3523
imp 118 1791
imp 1725 3525
all 3526
spec 135 241 1980
spec 3527 17 3528
spec 3524 51 3529
mp 1475 3530 1980
mp 1461 3531 1980
mp 3521 3522 3532
intro 3533
dne 3534
intro 3535
intro 3536
mp 2711 2752 3537
intro 3538
mp 2714 2726 3539
intro 3540
mp 2717 2725 3541
intro 3542
mp 2720 2721 3543
intro 3544
mp 2685 2686 3545
intro 3546
mp 2591 1980 3547
intro 3548
mp 2648 3517 3549
intro 3550
dne 3551
intro 3552
= 7 137
imp 3554 89
all 3555
imp 3556 89
imp 3557 2788
spec 3558 1 1980
imp 131 196
imp 822 3560
spec 2635 5 2636
spec 3561 17 3562
mp 461 3563 1980
= 747 6
imp 3565 89
all 3566
imp 3567 89
imp 3568 131
spec 350 5 1980
spec 3569 17 3570
mp 668 3571 1980
mp 457 3564 3572
mp 505 3559 3573
intro 3574
gen 3575
mp 2605 3553 3576
intro 3577
gen 3578
intro 3579
gen 3580
mp 2614 2647 3581
mp 2594 2611 3582
gen 3583
mp 1886 2590 3584
intro 3585
* 17 277
+ 3587 1
= 3588 5
imp 3589 89
all 3590
imp 3591 89
= 179 3587
imp 3593 89
all 3594
imp 3595 89
* 122 594
= 747 3597
imp 3598 89
all 3599
imp 3600 89
+ 3597 1
= 3602 5
imp 3603 89
all 3604
imp 3605 89
imp 3606 2632
imp 3601 3607
= 644 17
imp 3609 89
all 3610
imp 3611 89
= 644 5
imp 3613 89
all 3614
imp 3615 89
imp 118 3616
imp 3612 3617
all 3618
* 5 137
spec 135 6 1980
spec 3619 3620 3621
spec 3608 1 3622
= 2806 3587
imp 3624 89
all 3625
imp 3626 89
= 747 2879
imp 3628 89
all 3629
imp 3630 89
imp 2888 2632
imp 3631 3632
spec 3619 244 3621
spec 3633 3620 3634
= 6 244
= 178 1
imp 3637 2632
spec 120 6 1980
spec 3638 244 3639
+ 51 5
= 1 2801
= 2801 1
= 25 42
spec 15 5 1980
spec 3644 51 3645
+ 17 51
= 1 3647
= 3647 1
+ 17 0
s 3650
= 3651 203
add0 5
law 3653
refl 2832
law 3655
subst 3652 2831 5 3654 3656
addS 5 0
law 3658
subst 3649 2832 6 3657 3659
refl 2826
law 3661
subst 3648 2826 6 3660 3662
= 2801 203
spec 56 5 1980
refl 244
law 3666
subst 3664 243 5 3665 3667
subst 3643 6 2826 3663 3668
subst 3643 2826 3641 3646 3669
subst 3642 244 3641 3670 3667
subst 3637 2826 3641 3646 3663
subst 3637 3641 244 3671 3672
mp 3636 3640 3673
mp 2805 3635 3674
= 2871 3587
imp 3676 89
all 3677
imp 3678 89
= 2880 3308
imp 3680 89
all 3681
imp 3682 89
+ 3308 1
= 3684 5
imp 3685 89
all 3686
imp 3687 89
imp 3688 2888
imp 3683 3689
* 51 137
s 3691
+ 3692 1
= 3693 17
imp 3694 89
all 3695
imp 3696 89
= 3693 5
imp 3698 89
all 3699
imp 3700 89
imp 118 3701
imp 3697 3702
all 3703
spec 135 244 1980
spec 3704 2856 3705
spec 3690 3620 3706
= 25 17
imp 3708 89
all 3709
imp 3710 89
= 2880 2903
imp 3712 89
all 3713
imp 3714 89
imp 131 3715
imp 575 3716
imp 1547 3717
= 2806 3334
imp 3719 89
all 3720
imp 3721 89
imp 118 3722
imp 323 3723
imp 2083 3724
all 3725
spec 2920 137 2921
spec 3726 5 3727
spec 3718 5 3728
mp 1243 3729 1980
imp 1318 327
imp 765 1522
all 3732
all 3733
imp 3734 859
imp 3735 89
imp 3736 89
imp 257 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 327
all 3746
spec 1691 137 1980
= 314 241
imp 3749 89
all 3750
imp 3751 89
imp 1791 327
imp 3752 3753
imp 118 327
imp 323 3755
all 3756
spec 135 51 1980
spec 3757 241 3758
spec 3754 137 3759
spec 112 51 1980
mp 3752 3760 3761
mp 1243 3762 1980
mp 1846 3748 3763
spec 3747 122 3764
spec 3731 5 3765
mp 1205 3766 1980
mp 323 3730 3767
spec 102 5 1980
mp 3711 3768 3769
mp 2870 3707 3770
= 2856 3620
= 2866 1
imp 3773 3688
spec 120 2856 1980
spec 3774 3620 3775
* 1 277
= 1278 3777
spec 66 137 1980
spec 3778 5 3779
mp 3772 3776 3780
mp 3679 3771 3781
mp 3627 3675 3782
mp 3596 3623 3783
imp 3098 1110
all 3785
all 3786
* 137 601
s 3788
+ 3789 1
= 3790 3104
imp 3791 89
all 3792
imp 3793 89
+ 3109 3788
= 17 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3794 3800
imp 3801 89
imp 3802 89
imp 3787 3803
imp 3804 89
imp 3805 89
imp 257 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
= 314 594
imp 3815 89
all 3816
imp 3817 89
+ 645 1
= 3819 137
imp 3820 89
all 3821
imp 3822 89
imp 3043 1260
all 3824
all 3825
* 277 772
s 3827
+ 3828 1
= 3829 3049
imp 3830 89
all 3831
imp 3832 89
+ 3054 3827
= 17 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3833 3839
imp 3840 89
imp 3841 89
imp 3826 3842
imp 3843 89
imp 3844 89
imp 257 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 1373 3606
imp 3853 3854
imp 3823 3855
imp 3818 3856
= 314 601
imp 3858 89
all 3859
imp 3860 89
+ 871 1
= 3862 277
imp 3863 89
all 3864
imp 3865 89
= 179 2305
imp 3867 89
all 3868
imp 3869 89
imp 3870 1522
all 3871
all 3872
s 2155
* 3874 5
s 3875
= 644 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 137
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3889 89
imp 3873 3890
imp 3891 89
imp 3892 89
imp 257 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 1536 118
imp 3901 3902
imp 3866 3903
imp 3861 3904
all 3905
= 314 772
imp 3907 89
all 3908
imp 3909 89
+ 1291 1
= 3911 122
imp 3912 89
all 3913
imp 3914 89
s 1506
= 179 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 2060
all 3921
all 3922
s 2207
* 3924 5
s 3925
= 644 3926
imp 3927 89
all 3928
imp 3929 89
* 1 3926
+ 3931 137
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3930 3937
imp 3938 89
imp 3939 89
imp 3923 3940
imp 3941 89
imp 3942 89
imp 257 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 2074 118
imp 3951 3952
imp 3915 3953
imp 3910 3954
all 3955
all 3956
= 314 805
imp 3958 89
all 3959
imp 3960 89
imp 1175 2275
all 3962
all 3963
imp 3964 1194
imp 3965 89
imp 3966 89
imp 257 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 2289 118
imp 3975 3976
imp 142 3977
imp 3961 3978
all 3979
all 3980
all 3981
spec 1854 137 1980
spec 3982 381 3983
spec 3957 17 3984
spec 3906 3620 3985
spec 3857 1 3986
mp 1846 3987 3763
mp 1859 3988 1980
* 122 772
s 3990
+ 3991 1
= 3992 3049
imp 3993 89
all 3994
imp 3995 89
+ 3054 3990
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3996 4002
imp 4003 89
imp 4004 89
imp 3826 4005
imp 4006 89
imp 4007 89
imp 257 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 1318 4016
imp 875 1522
all 4018
all 4019
= 3173 884
imp 4021 89
all 4022
imp 4023 89
+ 889 3171
= 17 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4024 4030
imp 4031 89
imp 4032 89
imp 4020 4033
imp 4034 89
imp 4035 89
imp 257 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 3745 4044
all 4045
spec 912 137 1980
spec 4046 122 4047
spec 4017 5 4048
mp 1205 4049 1980
mp 3814 3989 4050
mp 1219 4051 1980
mp 3592 3784 4052
intro 4053
intro 4054
intro 4055
intro 4056
gen 4057
gen 4058
gen 4059
gen 4060
gen 4061
mp 1881 3586 4062
intro 4063
* 643 17
+ 4065 1
= 4066 158
imp 4067 89
all 4068
imp 4069 89
= 1861 4065
imp 4071 89
all 4072
imp 4073 89
* 645 122
= 1135 4075
imp 4076 89
all 4077
imp 4078 89
+ 4075 1
= 4080 5
imp 4081 89
all 4082
imp 4083 89
= 1135 5
imp 4085 89
all 4086
imp 4087 89
imp 4084 4088
imp 4079 4089
* 594 137
s 4091
+ 4092 1
= 4093 17
imp 4094 89
all 4095
imp 4096 89
= 4093 5
imp 4098 89
all 4099
imp 4100 89
imp 118 4101
imp 4097 4102
all 4103
* 381 5
s 158
spec 135 4106 1980
spec 4104 4105 4107
spec 4090 70 4108
+ 156 51
+ 4110 1
= 4111 4065
imp 4112 89
all 4113
imp 4114 89
= 1861 4110
imp 4116 89
all 4117
imp 4118 89
+ 1133 51
= 1135 4120
imp 4121 89
all 4122
imp 4123 89
+ 4120 1
= 4125 5
imp 4126 89
all 4127
imp 4128 89
imp 4129 4088
imp 4124 4130
+ 158 51
spec 4104 4132 4107
spec 4131 4105 4133
= 4106 4132
= 1860 1
imp 4136 4088
spec 120 4106 1980
spec 4137 4132 4138
* 5 122
+ 51 4140
= 1 4110
= 4110 1
+ 4140 51
* 17 137
+ 4145 1
+ 1 4145
= 4146 4147
spec 15 4140 1980
spec 4148 51 4149
= 4110 2823
* 1 137
= 1423 4152
spec 66 122 1980
spec 4153 5 4154
refl 4132
law 4156
subst 4151 158 4140 4155 4157
subst 4143 4144 4141 4150 4158
subst 4142 4132 4141 4159 4157
s 4140
+ 4145 51
= 1 4162
= 4162 1
+ 4140 0
s 4165
+ 4145 0
s 4167
= 4168 203
add0 4140
law 4170
refl 4166
law 4172
subst 4169 4165 4140 4171 4173
addS 4140 0
law 4175
subst 4164 4166 4161 4174 4176
refl 4144
law 4178
subst 4163 4144 4161 4177 4179
= 1860 203
refl 4106
law 4182
subst 4181 158 4140 4155 4183
subst 4136 4161 4144 4180 4184
subst 4136 4144 4141 4150 4185
subst 4136 4141 4132 4160 4186
mp 4135 4139 4187
mp 4119 4134 4188
+ 156 17
+ 4190 1
= 4191 4065
imp 4192 89
all 4193
imp 4194 89
= 4111 4190
imp 4196 89
all 4197
imp 4198 89
+ 1133 122
= 4125 4200
imp 4201 89
all 4202
imp 4203 89
+ 4200 1
= 4205 5
imp 4206 89
all 4207
imp 4208 89
imp 4209 4129
imp 4204 4210
+ 4091 51
+ 4212 1
= 4213 17
imp 4214 89
all 4215
imp 4216 89
= 4213 5
imp 4218 89
all 4219
imp 4220 89
imp 118 4221
imp 4217 4222
all 4223
+ 158 5
spec 135 4132 1980
spec 4224 4225 4226
spec 4211 4105 4227
= 157 156
imp 4229 89
all 4230
imp 4231 89
+ 1133 1
= 4233 1133
imp 4234 89
all 4235
imp 4236 89
+ 1133 5
= 4125 4238
imp 4239 89
all 4240
imp 4241 89
imp 327 4242
imp 4237 4243
+ 4091 1
= 4245 4091
imp 4246 89
all 4247
imp 4248 89
+ 4091 17
+ 4250 1
+ 4091 5
= 4251 4252
imp 4253 89
all 4254
imp 4255 89
imp 118 4256
imp 4249 4257
all 4258
* 601 277
+ 4260 1
= 4261 122
imp 4262 89
all 4263
imp 4264 89
+ 4260 17
+ 4266 1
= 4267 145
imp 4268 89
all 4269
imp 4270 89
imp 118 4271
imp 4265 4272
all 4273
all 4274
spec 154 158 1980
spec 4275 158 4276
spec 4259 51 4277
spec 4244 5 4278
spec 102 158 1980
mp 4232 4279 4280
mp 323 4281 1980
mp 4199 4228 4282
= 4225 4105
= 4190 1
imp 4285 4209
spec 120 4225 1980
spec 4286 4105 4287
+ 5 4140
= 1 4065
= 4065 1
+ 51 122
* 4292 5
+ 51 137
* 4294 17
= 4295 1
+ 243 158
+ 2800 156
= 4298 1
+ 5 158
+ 17 156
= 4301 25
refl 4300
law 4303
subst 4302 158 4140 4155 4304
+ 1 156
= 4298 4306
refl 4297
law 4308
subst 4307 243 5 3665 4309
subst 4299 4300 4289 4305 4310
* 4294 1
+ 55 1423
= 4312 4313
* 3641 1
+ 55 59
= 4315 4316
all 4317
spec 80 51 1980
spec 4318 122 4319
spec 4314 5 4320
subst 4296 4297 4289 4311 4321
= 4065 1374
= 643 1
+ 122 51
+ 1 137
= 138 4326
spec 15 122 1980
spec 4327 51 4328
+ 137 51
= 1 4330
= 4330 1
+ 122 0
s 4333
+ 137 0
s 4335
= 4336 203
add0 122
law 4338
refl 4334
law 4340
subst 4337 4333 122 4339 4341
addS 122 0
law 4343
subst 4332 4334 381 4342 4344
refl 4325
law 4346
subst 4331 4325 381 4345 4347
subst 4324 4325 4292 4329 4348
refl 4105
law 4350
subst 4323 381 4292 4349 4351
subst 4291 4293 4289 4322 4352
subst 4290 4105 4289 4353 4351
+ 4140 5
spec 4148 5 4149
= 4190 42
refl 4225
law 4358
subst 4357 158 4140 4155 4359
subst 4285 4355 4289 4356 4360
subst 4285 4289 4105 4354 4361
mp 4284 4288 4362
mp 4195 4283 4363
mp 4115 4189 4364
mp 4074 4109 4365
= 4080 2856
imp 4367 89
all 4368
imp 4369 89
imp 131 4370
imp 3823 4371
* 871 17
+ 4373 1
= 4374 2895
imp 4375 89
all 4376
imp 4377 89
imp 118 4378
imp 3866 4379
all 4380
* 1291 17
+ 4382 1
= 4383 158
imp 4384 89
all 4385
imp 4386 89
imp 118 4387
imp 3915 4388
all 4389
all 4390
spec 167 381 1980
spec 4391 17 4392
spec 4381 5 4393
spec 4372 1 4394
mp 1859 4395 1980
mp 118 4396 1980
mp 4070 4366 4397
intro 4398
intro 4399
intro 4400
gen 4401
gen 4402
gen 4403
gen 4404
mp 1872 4064 4405
intro 4406
imp 202 131
imp 926 4408
spec 1625 5 1980
spec 4409 1 4410
= 1339 137
imp 4412 89
all 4413
imp 4414 89
= 3819 1293
imp 4416 89
all 4417
imp 4418 89
+ 1298 277
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
imp 4427 89
imp 1290 4428
imp 4429 89
imp 4430 89
imp 257 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 1373 926
imp 4439 4440
imp 4415 4441
= 1498 277
imp 4443 89
all 4444
imp 4445 89
= 644 2157
imp 4447 89
all 4448
imp 4449 89
+ 2162 137
= 17 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
imp 4458 89
imp 2154 4459
imp 4460 89
imp 4461 89
imp 257 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 1536 922
imp 4470 4471
imp 4446 4472
all 4473
= 2038 122
imp 4475 89
all 4476
imp 4477 89
= 644 2209
imp 4479 89
all 4480
imp 4481 89
+ 2214 137
= 17 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
imp 4490 89
imp 2206 4491
imp 4492 89
imp 4493 89
imp 257 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 2074 922
imp 4502 4503
imp 4478 4504
all 4505
all 4506
imp 2289 922
imp 3975 4508
imp 142 4509
all 4510
all 4511
all 4512
spec 1226 137 1980
spec 4513 122 4514
spec 4507 17 4515
spec 4474 5 4516
spec 4442 1 4517
mp 142 4518 1980
mp 1205 4519 1980
mp 1219 4520 1980
mp 922 4411 4521
imp 327 2937
spec 199 0 1980
spec 4523 1 4524
imp 1373 327
mp 1846 3748 1980
spec 3747 17 4527
spec 4526 1 4528
mp 1219 4529 1980
mp 327 4525 4530
mp 2936 4531 2947
intro 4532
mp 202 4522 4533
intro 4534
intro 4535
intro 4536
intro 4537
gen 4538
gen 4539
gen 4540
gen 4541
gen 4542
mp 1855 4407 4543
intro 4544
imp 1745 201
all 4546
imp 1477 4547
spec 1621 5 1980
spec 4548 1 4549
imp 926 2943
imp 2943 926
imp 4552 89
imp 4551 4553
imp 4554 89
imp 1828 4555
imp 1907 4556
spec 1836 5 1980
spec 4557 1 4558
mp 1821 4559 1980
mp 1828 4560 1980
mp 1829 1980 1980
intro 4562
intro 4563
mp 1832 4561 4564
intro 4565
dne 4566
mp 922 4567 1980
mp 114 1980 4568
intro 4569
mp 1614 4550 4570
intro 4571
intro 4572
intro 4573
gen 4574
gen 4575
mp 1842 4545 4576
intro 4577
= 5 51
imp 4579 89
mp 1825 1980 1980
intro 4581
intro 4582
mp 1827 1980 4583
intro 4584
dne 4585
spec 1824 5 4586
mp 922 4587 1980
= 51 5
= 51 1
imp 4590 89
imp 1791 4591
spec 199 51 1980
spec 4592 5 4593
mp 1725 1980 1980
intro 4595
intro 4596
mp 1820 1980 4597
intro 4598
dne 4599
mp 1725 4594 4600
refl 5
law 4602
subst 1680 5 51 1980 4603
mp 4589 4601 4604
intro 4605
mp 4580 4588 4606
intro 4607
mp 1829 1980 4608
spec 92 5 1980
subst 926 5 1 1980 4610
intro 4611
mp 1830 4609 4612
intro 4613
intro 4614
intro 4615
gen 4616
gen 4617
mp 1837 4578 4618
intro 4619
imp 1756 947
all 4621
all 4622
= 644 1761
imp 4624 89
all 4625
imp 4626 89
+ 1766 137
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4627 4633
imp 4634 89
imp 4635 89
imp 4623 4636
imp 4637 89
imp 4638 89
imp 257 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 1756 855
all 4648
all 4649
= 3819 1761
imp 4651 89
all 4652
imp 4653 89
+ 1766 277
= 17 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
imp 4662 89
imp 4650 4663
imp 4664 89
imp 4665 89
imp 257 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 1219 1927
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 1382 1428
imp 1422 4680
imp 4681 89
imp 4679 4682
imp 4683 89
imp 4684 89
imp 1925 4685
imp 4686 89
imp 4687 89
imp 1411 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 975
imp 4674 4694
imp 1756 1022
all 4696
all 4697
imp 4698 4636
imp 4699 89
imp 4700 89
imp 257 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 1745 975
imp 4709 4710
all 4711
imp 1208 1077
imp 4713 89
imp 4714 89
imp 257 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 2026 1680
imp 4723 4724
all 4725
all 4726
imp 1475 4727
spec 1751 5 1980
spec 4728 51 4729
mp 1725 4730 1980
spec 4712 5 4731
spec 4695 1 4732
spec 1786 5 1980
mp 4647 4733 4734
mp 1810 4735 1980
intro 4736
gen 4737
intro 4738
gen 4739
mp 1814 4620 4740
intro 4741
imp 4623 1775
imp 4743 89
imp 4744 89
imp 257 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
* 122 137
s 4754
+ 4755 1
= 4756 1761
imp 4757 89
all 4758
imp 4759 89
+ 1766 4754
= 17 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4760 4766
imp 4767 89
imp 4768 89
imp 4623 4769
imp 4770 89
imp 4771 89
imp 257 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 974 4780
spec 912 1 1980
spec 911 0 4782
spec 4781 51 4783
spec 312 1 1980
mp 312 4784 4785
subst 4753 55 1 2747 4786
gen 4787
mp 1787 4742 4788
intro 4789
imp 2782 1901
imp 1409 1228
imp 1410 1228
= 52 17
imp 4794 89
imp 2543 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
= 1423 51
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 1908 4805
imp 1422 4806
imp 4807 89
imp 4800 4808
imp 4809 89
imp 4810 89
imp 4793 4811
imp 4812 89
imp 4813 89
imp 4792 4814
imp 4815 89
imp 1343 1345
imp 1228 1345
imp 1318 1413
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 1734
imp 4824 89
imp 4825 89
imp 4818 4826
imp 4827 89
imp 4828 89
imp 4817 4829
imp 4830 89
imp 2557 3369
all 4832
imp 4831 4833
imp 3000 1680
all 4835
imp 2779 4836
all 4837
imp 2384 1583
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 1548 2392
imp 2353 4844
imp 4845 89
imp 4843 4846
imp 4847 89
imp 4848 89
imp 1567 4849
imp 4850 89
imp 4851 89
imp 3009 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 1680
all 4858
imp 2100 4859
all 4860
all 4861
spec 1686 122 1980
spec 4862 5 4863
spec 4838 17 4864
spec 4834 51 4865
imp 201 1345
imp 1318 1695
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
= 1278 51
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 202 4877
imp 1243 4878
imp 4879 89
imp 4872 4880
imp 4881 89
imp 4882 89
imp 4867 4883
imp 4884 89
imp 4885 89
imp 4817 4886
imp 4887 89
imp 2543 4888
imp 1243 4889
imp 765 1260
all 4891
all 4892
imp 4893 859
imp 4894 89
imp 4895 89
imp 257 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 1581 1695
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
= 1549 51
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 202 4914
imp 1547 4915
imp 4916 89
imp 4909 4917
imp 4918 89
imp 4919 89
imp 1693 4920
imp 4921 89
imp 4922 89
imp 1566 4923
imp 4924 89
imp 4904 4925
imp 1547 4926
all 4927
spec 1720 122 1980
spec 4928 17 4929
spec 4890 5 4930
mp 1422 4931 1980
mp 1088 4932 1980
mp 4816 4866 4933
spec 4791 1 4934
mp 1745 4935 1980
intro 4936
intro 4937
gen 4938
gen 4939
intro 4940
gen 4941
gen 4942
mp 1752 4790 4943
intro 4944
mp 1462 1980 3536
imp 1052 327
imp 1124 327
all 4948
spec 1691 17 1980
spec 3754 17 3759
mp 3752 4951 3761
mp 1475 4952 1980
mp 575 4950 4953
spec 4949 5 4954
spec 4947 1 4955
mp 870 4956 1980
mp 327 4525 4957
mp 2936 4958 2947
intro 4959
mp 201 4960 1980
intro 4961
dne 4962
intro 4963
mp 1693 1980 4964
imp 53 89
imp 870 4966
imp 4967 89
spec 1698 1 1980
mp 870 1980 1980
spec 53 1 1980
mp 53 4970 4971
intro 4972
mp 4968 4969 4973
intro 4974
mp 1700 1980 4975
= 17 51
= 51 17
spec 4592 17 4593
mp 1475 4979 1980
refl 17
law 4981
subst 1901 17 51 1980 4982
mp 4978 4980 4983
intro 4984
spec 1641 17 1980
mp 1704 4986 1980
mp 4977 4985 4987
intro 4988
intro 4989
intro 4990
mp 1707 4976 4991
intro 4992
mp 1710 4965 4993
intro 4994
mp 1713 4946 4995
intro 4996
intro 4997
intro 4998
gen 4999
gen 5000
gen 5001
mp 1721 4945 5002
intro 5003
imp 1002 327
all 5005
imp 1689 5006
all 5007
imp 974 327
all 5009
ind 1689
imp 2729 963
imp 5012 89
imp 5013 89
imp 257 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 975
spec 977 5 1980
spec 5023 1 5024
mp 974 5025 1980
subst 1822 1 51 5026 2946
spec 102 51 1980
subst 327 51 1 5027 5028
intro 5029
gen 5030
mp 5010 5011 5031
imp 3167 1022
all 5033
all 5034
= 747 3176
imp 5036 89
all 5037
imp 5038 89
+ 3181 122
= 17 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5039 5045
imp 5046 89
imp 5047 89
imp 5035 5048
imp 5049 89
imp 5050 89
imp 257 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
= 5 4152
imp 5060 89
imp 2543 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5059 5066
imp 875 1110
all 5068
all 5069
imp 5070 991
imp 5071 89
imp 5072 89
imp 257 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
= 5 3777
imp 5082 89
imp 1274 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5081 5088
all 5089
spec 1063 17 1980
spec 5090 5 5091
spec 5067 1 5092
mp 1002 5093 1980
mp 1054 1980 1980
intro 5095
intro 5096
mp 1056 1980 5097
intro 5098
dne 5099
subst 1680 5 1053 5100 4603
spec 334 1 1980
spec 333 122 5102
imp 2543 327
spec 5104 1 1980
mp 1052 1980 1980
intro 5106
intro 5107
mp 1056 1980 5108
intro 5109
dne 5110
mp 1052 5105 5111
mp 327 5103 5112
mp 442 5113 1980
subst 327 1053 5 5101 5114
mp 323 1980 5115
intro 5116
gen 5117
mp 1059 5094 5118
intro 5119
dne 5120
intro 5121
gen 5122
intro 5123
gen 5124
mp 5008 5032 5125
intro 5126
gen 5127
mp 1692 5004 5128
intro 5129
= 5 122
imp 2042 1228
imp 2977 1228
= 1374 594
imp 5134 89
imp 3222 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 2986 3141
imp 2083 5141
imp 5142 89
imp 5140 5143
imp 5144 89
imp 5145 89
imp 5133 5146
imp 5147 89
imp 5148 89
imp 5132 5149
imp 5150 89
imp 2042 1504
imp 2977 1504
imp 2151 2060
all 5154
all 5155
imp 5156 2171
imp 5157 89
imp 5158 89
imp 257 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 2980
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 2986 2089
imp 2083 5173
imp 5174 89
imp 5172 5175
imp 5176 89
imp 5177 89
imp 5153 5178
imp 5179 89
imp 5180 89
imp 5152 5181
imp 5182 89
= 17 137
imp 5183 5184
imp 5151 5185
imp 2468 1345
imp 3010 1345
imp 1287 2275
all 5189
all 5190
imp 5191 1307
imp 5192 89
imp 5193 89
imp 257 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
= 1053 601
imp 5203 89
imp 5202 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
= 2292 122
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 3019 5214
imp 2258 5215
imp 5216 89
imp 5209 5217
imp 5218 89
imp 5219 89
imp 5188 5220
imp 5221 89
imp 5222 89
imp 5187 5223
imp 5224 89
imp 2289 3013
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 3019 2297
imp 2258 5231
imp 5232 89
imp 5230 5233
imp 5234 89
imp 5235 89
imp 3011 5236
imp 5237 89
imp 5238 89
imp 2469 5239
imp 5240 89
imp 5241 1605
imp 5225 5242
all 5243
imp 3008 1504
= 601 0
imp 5246 1504
imp 2151 2370
all 5248
all 5249
imp 5250 2171
imp 5251 89
imp 5252 89
imp 257 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
= 1053 772
imp 5262 89
imp 5261 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5246 89
= 2387 122
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5269 5274
imp 2353 5275
imp 5276 89
imp 5268 5277
imp 5278 89
imp 5279 89
imp 5247 5280
imp 5281 89
imp 5282 89
imp 5245 5283
imp 5284 89
imp 5246 1410
= 64 772
imp 5287 89
imp 2384 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5269 2392
imp 2353 5294
imp 5295 89
imp 5293 5296
imp 5297 89
imp 5298 89
imp 5286 5299
imp 5300 89
imp 5301 89
imp 3009 5302
imp 5303 89
= 137 5
imp 5304 5305
imp 5285 5306
all 5307
all 5308
+ 1244 1
= 5310 51
imp 5311 89
all 5312
imp 5313 89
imp 5314 1345
= 772 0
imp 5316 1345
v n15
* 5 5318
s 5319
+ 5320 1
= 5321 283
imp 5322 89
all 5323
imp 5324 89
+ 288 5319
= 137 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
imp 276 5333
imp 1287 5334
all 5335
all 5336
imp 5337 1307
imp 5338 89
imp 5339 89
imp 257 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
= 1053 805
imp 5349 89
imp 5348 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
= 242 1244
imp 5356 89
all 5357
imp 5358 89
imp 5316 89
* 1244 1
= 5361 122
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5360 5366
imp 5359 5367
imp 5368 89
imp 5355 5369
imp 5370 89
imp 5371 89
imp 5317 5372
imp 5373 89
imp 5374 89
imp 5315 5375
imp 5376 89
imp 5314 1410
imp 5316 1410
imp 1006 5334
all 5380
all 5381
imp 5382 1041
imp 5383 89
imp 5384 89
imp 257 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
= 64 805
imp 5394 89
imp 5393 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
= 5361 5
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5360 5405
imp 5359 5406
imp 5407 89
imp 5400 5408
imp 5409 89
imp 5410 89
imp 5379 5411
imp 5412 89
imp 5413 89
imp 5378 5414
imp 5415 89
imp 5416 1605
imp 5377 5417
all 5418
all 5419
all 5420
+ 1506 1
= 5422 51
imp 5423 89
all 5424
imp 5425 89
imp 5426 1345
v n16
* 5 5428
s 5429
+ 5430 1
= 5431 283
imp 5432 89
all 5433
imp 5434 89
+ 288 5429
= 137 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5435 5441
imp 5442 89
imp 276 5443
imp 1287 5444
all 5445
all 5446
imp 5447 1307
imp 5448 89
imp 5449 89
imp 257 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 1538
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
= 242 1506
imp 5464 89
all 5465
imp 5466 89
* 1506 1
= 5468 122
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 1548 5473
imp 5467 5474
imp 5475 89
imp 5463 5476
imp 5477 89
imp 5478 89
imp 1505 5479
imp 5480 89
imp 5481 89
imp 5427 5482
imp 5483 89
imp 5426 1410
imp 1006 5444
all 5486
all 5487
imp 5488 1041
imp 5489 89
imp 5490 89
imp 257 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 1583
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
= 5468 5
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 1548 5509
imp 5467 5510
imp 5511 89
imp 5504 5512
imp 5513 89
imp 5514 89
imp 1567 5515
imp 5516 89
imp 5517 89
imp 5485 5518
imp 5519 89
imp 5520 1605
imp 5484 5521
all 5522
all 5523
all 5524
all 5525
spec 1612 277 1980
spec 5526 137 5527
spec 5421 5 5528
spec 5309 1 5529
spec 5244 122 5530
spec 5186 17 5531
mp 1604 5532 1980
mp 1565 5533 1980
mp 5131 1980 5534
intro 5535
gen 5536
mp 1678 1980 5537
intro 5538
dne 5539
intro 5540
gen 5541
intro 5542
gen 5543
gen 5544
gen 5545
gen 5546
mp 1687 5130 5547
intro 5548
= 8 51
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 1640 89
spec 1621 1 1980
spec 1620 51 5556
spec 120 1 1980
spec 119 51 5558
spec 1641 1 1980
mp 1640 5560 1980
mp 975 5559 5561
mp 5553 1980 5562
intro 5563
mp 5555 5557 5564
mp 1675 1980 5565
intro 5566
spec 1648 1 1980
spec 1647 51 5568
mp 5553 5569 1980
mp 1675 1980 5570
intro 5571
mp 5554 5567 5572
intro 5573
dne 5574
gen 5575
mp 1676 5549 5576
intro 5577
imp 1373 1927
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 1935
imp 5584 89
imp 5585 89
imp 1346 5586
imp 5587 89
imp 5588 89
imp 1344 5589
imp 5590 89
imp 5591 1344
imp 1604 1566
all 5593
imp 2100 2043
all 5595
all 5596
spec 1496 122 1980
spec 5597 17 5598
spec 5594 5 5599
spec 5592 1 5600
mp 1439 5601 1980
mp 1409 5602 1980
mp 1410 1980 5603
intro 5604
gen 5605
mp 1616 1980 5606
intro 5607
dne 5608
intro 5609
gen 5610
intro 5611
gen 5612
gen 5613
mp 1649 5578 5614
intro 5615
spec 1635 1 1980
spec 1634 51 5617
mp 1640 5618 1980
spec 97 1 1980
mp 97 5619 5620
intro 5621
gen 5622
mp 1642 5616 5623
intro 5624
imp 362 2943
imp 131 5626
spec 224 5 1980
spec 5627 1 5628
mp 922 4411 1980
mp 202 5630 1980
mp 118 5629 5631
spec 1625 1 1980
spec 1624 5 5633
mp 366 5634 1980
mp 1908 5635 1980
mp 214 5632 5636
mp 114 1980 5637
intro 5638
subst 1680 5 0 1980 4603
subst 114 0 5 5640 1980
intro 5641
= 48 17
imp 5643 89
all 5644
imp 5645 89
spec 1631 5 1980
subst 498 1 0 1980 1980
mp 5646 5647 5648
mp 1410 5642 5649
subst 1822 1 5 5650 2946
mp 114 1980 5651
intro 5652
mp 202 5639 5653
intro 5654
dne 5655
mp 114 1980 5656
intro 5657
subst 2943 0 1 2947 1980
intro 5659
spec 1631 1 1980
subst 366 5 0 1980 1980
mp 1630 5661 5662
mp 201 5660 5663
mp 114 1980 5664
intro 5665
mp 1908 5658 5666
intro 5667
dne 5668
intro 5669
intro 5670
gen 5671
gen 5672
mp 1636 5625 5673
intro 5674
spec 49 1 1980
* 0 5
= 1 5677
refl 48
law 5679
subst 5678 48 5 1980 5680
subst 2943 48 0 5676 5681
mp 1410 1980 5682
intro 5683
gen 5684
mp 1629 1980 5685
intro 5686
dne 5687
intro 5688
gen 5689
mp 1632 5675 5690
intro 5691
+ 158 1
= 5693 17
imp 5694 89
all 5695
imp 5696 89
= 123 158
imp 5698 89
all 5699
imp 5700 89
= 138 156
imp 5702 89
all 5703
imp 5704 89
= 157 5
imp 5706 89
all 5707
imp 5708 89
imp 5709 717
imp 5705 5710
= 1339 17
imp 5712 89
all 5713
imp 5714 89
imp 118 2561
imp 5715 5716
all 5717
spec 135 17 1980
spec 5718 70 5719
spec 5711 5 5720
= 138 2856
imp 5722 89
all 5723
imp 5724 89
imp 327 5725
spec 357 17 1980
spec 5726 1 5727
mp 201 1980 2958
intro 5729
mp 2937 2942 5730
mp 327 5728 5731
mp 5701 5721 5732
= 158 1
imp 5734 5709
spec 120 70 1980
spec 5735 5 5736
mp 919 5737 1980
mp 5697 5733 5738
intro 5739
* 17 0
mul0 17
law 5742
= 158 336
refl 70
law 5745
subst 5744 1 0 1980 5746
subst 5734 5741 0 5743 5747
= 1 158
subst 5749 70 5 1980 5746
subst 2943 70 0 5748 5750
mp 1410 1980 5751
intro 5752
mp 202 5740 5753
mp 127 1980 5754
intro 5755
gen 5756
mp 921 1980 5757
intro 5758
dne 5759
intro 5760
intro 5761
gen 5762
gen 5763
mp 1626 5692 5764
intro 5765
imp 1228 1463
= 1053 122
imp 5768 89
imp 2664 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
= 1423 122
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 1229 5779
imp 1422 5780
imp 5781 89
imp 5774 5782
imp 5783 89
imp 5784 89
imp 5767 5785
imp 5786 89
imp 5787 89
imp 2649 5788
imp 5789 89
imp 1343 1463
imp 1345 1463
imp 261 1260
all 5793
all 5794
imp 5795 963
imp 5796 89
imp 5797 89
imp 257 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 1927
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 1935
imp 5812 89
imp 5813 89
imp 5792 5814
imp 5815 89
imp 5816 89
imp 5791 5817
imp 5818 89
imp 5819 1228
imp 1398 5820
= 1053 594
imp 5822 89
imp 5167 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
= 2084 122
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 2986 5833
imp 2083 5834
imp 5835 89
imp 5828 5836
imp 5837 89
imp 5838 89
imp 5153 5839
imp 5840 89
imp 5841 89
imp 5152 5842
imp 5843 89
imp 2074 2980
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 5175
imp 5850 89
imp 5851 89
imp 2978 5852
imp 5853 89
imp 5854 89
imp 2043 5855
imp 5856 89
imp 5857 5305
imp 5844 5858
all 5859
all 5860
all 5244
all 5862
imp 3008 1345
imp 2406 1538
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 1548 5274
imp 2353 5870
imp 5871 89
imp 5869 5872
imp 5873 89
imp 5874 89
imp 1505 5875
imp 5876 89
imp 5877 89
imp 5864 5878
imp 5879 89
imp 4854 1605
imp 5880 5881
all 5882
all 5883
all 5884
all 5885
spec 1612 122 1980
spec 5886 17 5887
spec 5863 5 5888
spec 5861 1 5889
spec 1608 0 5890
spec 5821 17 5891
mp 1439 5892 1980
mp 2649 1980 2724
mp 5767 1980 2724
imp 2691 301
imp 5896 89
imp 5897 89
imp 257 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
= 2800 17
imp 5907 89
imp 5906 5908
imp 5909 89
spec 5772 51 1980
spec 312 122 1980
mp 5906 1980 5912
spec 56 17 1980
mp 5907 5913 5914
intro 5915
mp 5910 5911 5916
intro 5917
mp 5774 1980 5918
mp 5781 5919 2754
intro 5920
mp 5784 5895 5921
intro 5922
mp 5787 5894 5923
intro 5924
mp 5790 5893 5925
mp 1410 1980 5926
intro 5927
gen 5928
mp 1616 1980 5929
intro 5930
dne 5931
intro 5932
gen 5933
intro 5934
gen 5935
gen 5936
mp 1622 5766 5937
intro 5938
imp 1502 89
= 25 137
imp 5941 89
all 5942
imp 5943 89
= 8 277
imp 5945 89
all 5946
imp 5947 89
= 137 1
imp 5948 5949
imp 2561 5950
spec 224 122 1980
spec 5951 5 5952
imp 1536 2238
all 5954
imp 5955 1324
imp 1324 5955
imp 5957 89
imp 5956 5958
imp 1581 1582
all 5960
imp 3222 2979
all 5962
= 59 601
imp 5964 89
all 5965
imp 5966 89
imp 5167 5967
all 5968
imp 5969 2188
imp 2188 5969
imp 5971 89
imp 5970 5972
imp 5973 89
imp 2089 5974
imp 5963 5975
imp 2986 5976
imp 2083 5977
imp 2289 3012
all 5979
imp 2203 2275
all 5981
all 5982
imp 5983 2223
imp 5984 89
imp 5985 89
imp 257 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
= 59 772
imp 5995 89
all 5996
imp 5997 89
imp 5994 5998
all 5999
imp 6000 2244
imp 2244 6000
imp 6002 89
imp 6001 6003
imp 6004 89
imp 2297 6005
imp 5980 6006
imp 3019 6007
imp 2258 6008
all 6009
imp 2301 2370
all 6011
all 6012
imp 6013 2321
imp 6014 89
imp 6015 89
imp 257 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 579
all 6025
imp 6026 2338
imp 2338 6026
imp 6028 89
imp 6027 6029
imp 6030 89
imp 2392 6031
imp 2386 6032
imp 1229 6033
imp 2353 6034
all 6035
all 6036
imp 5393 1275
all 6038
imp 5348 579
all 6040
imp 6041 1324
imp 1324 6041
imp 6043 89
imp 6042 6044
imp 6045 89
imp 5405 6046
imp 6039 6047
imp 1229 6048
imp 5359 6049
all 6050
all 6051
all 6052
spec 1337 277 1980
spec 6053 122 6054
spec 6037 137 6055
spec 6010 5 6056
spec 5978 1 6057
= 2038 5
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
= 7 601
imp 6064 89
all 6065
imp 6066 89
imp 6063 6067
spec 641 277 1980
spec 6068 51 6069
mp 5940 6070 1980
mp 1547 6058 6071
mp 1548 6072 1980
imp 3222 2980
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 5175
imp 6079 89
imp 6080 89
imp 5133 6081
imp 6082 89
imp 6083 89
imp 5132 6084
imp 6085 89
imp 6086 5963
imp 5241 5980
all 6088
imp 2384 1413
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 1229 2392
imp 2353 6095
imp 6096 89
imp 6094 6097
imp 6098 89
imp 6099 89
imp 1412 6100
imp 6101 89
imp 6102 89
imp 3009 6103
imp 6104 89
imp 6105 2386
all 6106
all 6107
spec 1444 277 1980
spec 6108 137 6109
spec 6089 5 6110
spec 6087 1 6111
mp 1604 6112 1980
mp 5961 6073 6113
imp 6086 5174
imp 5241 5232
all 6116
imp 6105 6096
all 6118
all 6119
spec 1449 277 1980
spec 6120 137 6121
spec 6117 5 6122
spec 6115 1 6123
mp 1604 6124 1980
mp 1547 6125 6071
mp 1548 6126 1980
mp 1593 6114 6127
mp 5956 1980 1980
intro 6129
intro 6130
mp 5959 6128 6131
intro 6132
dne 6133
imp 5183 5969
imp 2289 5998
all 6136
imp 5241 6137
all 6138
imp 2384 579
all 6140
imp 6105 6141
all 6142
all 6143
spec 1456 277 1980
spec 6144 137 6145
spec 6139 122 6146
spec 6135 17 6147
mp 1565 6148 1980
mp 5955 6134 6149
mp 1324 5953 6150
imp 1581 2238
all 6152
imp 6153 5944
imp 5944 6153
imp 6155 89
imp 6154 6156
imp 1536 1537
all 6158
imp 5167 2979
all 6160
imp 3222 5967
all 6162
= 123 277
imp 6164 89
all 6165
imp 6166 89
imp 6163 6167
imp 6167 6163
imp 6169 89
imp 6168 6170
imp 6171 89
imp 2089 6172
imp 6161 6173
imp 2986 6174
imp 2083 6175
imp 5202 5998
all 6177
imp 6178 1324
imp 1324 6178
imp 6180 89
imp 6179 6181
imp 6182 89
imp 2297 6183
imp 5980 6184
imp 3019 6185
imp 2258 6186
all 6187
imp 5261 579
all 6189
imp 6190 5715
imp 5715 6190
imp 6192 89
imp 6191 6193
imp 6194 89
imp 2392 6195
imp 2386 6196
imp 1229 6197
imp 2353 6198
all 6199
all 6200
spec 6053 5 6054
spec 6201 137 6202
spec 6188 122 6203
spec 6176 17 6204
mp 1547 6205 6071
mp 1548 6206 1980
imp 5183 6161
spec 6089 122 6110
spec 6208 17 6209
mp 1565 6210 1980
mp 6159 6207 6211
imp 5183 5174
spec 6117 122 6122
spec 6213 17 6214
mp 1565 6215 1980
mp 1547 6216 6071
mp 1548 6217 1980
mp 1554 6212 6218
mp 6154 1980 1980
intro 6220
intro 6221
mp 6157 6219 6222
intro 6223
dne 6224
imp 6086 6163
spec 6139 5 6146
spec 6226 1 6227
mp 1604 6228 1980
mp 6153 6225 6229
mp 5944 6151 6230
mp 1605 1980 6231
intro 6232
imp 1581 1466
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 1476 1593
imp 1547 6239
imp 6240 89
imp 6238 6241
imp 6242 89
imp 6243 89
imp 1464 6244
imp 6245 89
imp 6246 89
imp 1566 6247
imp 6248 89
imp 1463 1228
imp 3222 1466
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 1476 2089
imp 2083 6256
imp 6257 89
imp 6255 6258
imp 6259 89
imp 6260 89
imp 6250 6261
imp 6262 89
imp 6263 89
imp 5132 6264
imp 6265 89
imp 6266 1228
imp 2289 1466
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 1476 2297
imp 2258 6273
imp 6274 89
imp 6272 6275
imp 6276 89
imp 6277 89
imp 1464 6278
imp 6279 89
imp 6280 89
imp 2469 6281
imp 6282 89
imp 6283 1410
all 6284
spec 1491 277 1980
spec 6285 5 6286
spec 6267 1 6287
imp 201 1228
= 1374 5
imp 6290 89
imp 3222 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 202 3141
imp 2083 6297
imp 6298 89
imp 6296 6299
imp 6300 89
imp 6301 89
imp 6289 6302
imp 6303 89
imp 6304 89
imp 5132 6305
imp 6306 89
subst 6307 137 0 1980 1980
mp 6249 6288 6308
subst 1680 5 0 6309 4603
imp 1463 1345
= 1053 0
imp 6312 89
imp 1536 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 1476 1554
imp 1547 6319
imp 6320 89
imp 6318 6321
imp 6322 89
imp 6323 89
imp 6311 6324
imp 6325 89
imp 6326 89
imp 1503 6327
imp 6328 89
imp 1463 1504
imp 5167 1466
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 6258
imp 6336 89
imp 6337 89
imp 6330 6338
imp 6339 89
imp 6340 89
imp 5152 6341
imp 6342 89
imp 6343 1504
spec 6285 122 6286
spec 6344 17 6345
imp 201 1504
= 4152 5
imp 6348 89
imp 5167 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
= 2084 137
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 202 6359
imp 2083 6360
imp 6361 89
imp 6354 6362
imp 6363 89
imp 6364 89
imp 6347 6365
imp 6366 89
imp 6367 89
imp 5152 6368
imp 6369 89
subst 6370 137 0 1980 1980
mp 6329 6346 6371
subst 5949 0 5 6310 6372
mp 1605 1980 6373
intro 6374
mp 1548 6233 6375
intro 6376
dne 6377
mp 1605 1980 6378
intro 6379
imp 6086 5132
imp 5241 2469
all 6382
imp 6105 3009
all 6384
all 6385
spec 1496 277 1980
spec 6386 137 6387
spec 6383 5 6388
spec 6381 1 6389
mp 1604 6390 1980
mp 1502 6391 1980
subst 1680 5 0 6392 4603
imp 5183 5152
spec 6383 122 6388
spec 6394 17 6395
mp 1565 6396 1980
mp 1502 6397 1980
subst 5949 0 5 6393 6398
mp 1605 1980 6399
intro 6400
mp 5940 6380 6401
intro 6402
dne 6403
intro 6404
intro 6405
gen 6406
gen 6407
gen 6408
gen 6409
gen 6410
gen 6411
mp 1613 5939 6412
intro 6413
mp 1409 1980 1980
intro 6415
mp 1430 1980 1980
intro 6417
intro 6418
mp 1432 1980 6419
intro 6420
dne 6421
mp 1430 6416 6422
intro 6423
mp 1418 1980 1980
intro 6425
intro 6426
mp 1432 1980 6427
intro 6428
dne 6429
mp 1418 6424 6430
intro 6431
mp 1433 1980 1980
intro 6433
intro 6434
mp 1435 1980 6435
intro 6436
dne 6437
mp 1433 6432 6438
intro 6439
mp 1435 1980 3448
intro 6441
dne 6442
mp 1412 6440 6443
intro 6444
mp 1436 1980 1980
intro 6446
intro 6447
mp 1438 1980 6448
intro 6449
dne 6450
mp 1436 6445 6451
intro 6452
mp 1411 1980 1980
intro 6454
intro 6455
mp 1438 1980 6456
intro 6457
dne 6458
mp 1411 6453 6459
intro 6460
mp 1439 6461 1980
intro 6462
intro 6463
gen 6464
gen 6465
gen 6466
gen 6467
mp 1497 6414 6468
intro 6469
mp 1463 1980 2723
intro 6471
mp 1479 1980 1980
intro 6473
intro 6474
mp 1481 1980 6475
intro 6476
dne 6477
mp 1479 6472 6478
intro 6479
mp 1471 1980 1980
intro 6481
intro 6482
mp 1481 1980 6483
intro 6484
dne 6485
mp 1471 6480 6486
intro 6487
mp 1482 1980 1980
intro 6489
intro 6490
mp 1484 1980 6491
intro 6492
dne 6493
mp 1482 6488 6494
intro 6495
mp 1464 1980 1980
intro 6497
intro 6498
mp 1484 1980 6499
intro 6500
dne 6501
mp 1464 6496 6502
intro 6503
mp 1485 1980 1980
intro 6505
intro 6506
mp 1487 1980 6507
intro 6508
dne 6509
mp 1485 6504 6510
intro 6511
mp 1462 1980 1980
intro 6513
intro 6514
mp 1487 1980 6515
intro 6516
dne 6517
mp 1462 6512 6518
intro 6519
mp 1488 6520 1980
intro 6521
gen 6522
gen 6523
gen 6524
mp 1492 6470 6525
intro 6526
spec 577 5 1980
imp 1373 1375
imp 1565 6529
imp 5167 5135
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 5143
imp 6536 89
imp 6537 89
imp 5153 6538
imp 6539 89
imp 6540 89
imp 5152 6541
imp 6542 89
imp 1536 1582
imp 6543 6544
all 6545
imp 2468 1228
imp 3010 1228
imp 3964 1362
imp 6549 89
imp 6550 89
imp 257 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
= 1374 601
imp 6560 89
imp 6559 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
= 2292 17
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 3019 6571
imp 2258 6572
imp 6573 89
imp 6566 6574
imp 6575 89
imp 6576 89
imp 6548 6577
imp 6578 89
imp 6579 89
imp 6547 6580
imp 6581 89
imp 2074 2979
imp 6582 6583
all 6584
all 6585
imp 3008 1228
imp 1175 2370
all 6588
all 6589
imp 6590 1362
imp 6591 89
imp 6592 89
imp 257 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 1376
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
= 2387 17
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 1382 6611
imp 2353 6612
imp 6613 89
imp 6606 6614
imp 6615 89
imp 6616 89
imp 1346 6617
imp 6618 89
imp 6619 89
imp 6587 6620
imp 6621 89
imp 6622 2290
all 6623
all 6624
all 6625
spec 1404 137 1980
spec 6626 122 6627
spec 6586 17 6628
spec 6546 5 6629
spec 6530 1 6630
mp 1398 6631 1980
mp 1219 6632 1980
mp 1275 6528 6633
intro 6634
intro 6635
gen 6636
intro 6637
gen 6638
gen 6639
gen 6640
gen 6641
mp 1457 6527 6642
intro 6643
mp 1422 1980 1980
mp 1229 6645 1980
intro 6646
mp 1430 6647 6422
intro 6648
mp 1418 6649 6430
intro 6650
mp 1433 6651 6438
intro 6652
mp 1412 6653 6443
intro 6654
mp 1436 6655 6451
intro 6656
mp 1411 6657 6459
intro 6658
mp 1439 6659 1980
intro 6660
intro 6661
intro 6662
gen 6663
gen 6664
gen 6665
gen 6666
mp 1450 6644 6667
intro 6668
intro 6633
gen 6670
intro 6671
gen 6672
gen 6673
gen 6674
gen 6675
mp 1445 6669 6676
intro 6677
= 3305 137
imp 1349 1194
imp 6680 89
imp 6681 89
imp 257 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
= 644 1293
imp 6691 89
all 6692
imp 6693 89
+ 1298 137
= 17 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6694 6700
imp 6701 89
imp 6702 89
imp 1525 6703
imp 6704 89
imp 6705 89
imp 257 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 1536 114
imp 6714 6715
imp 5156 4459
imp 6717 89
imp 6718 89
imp 257 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 5167 114
imp 6727 6728
all 6729
imp 2278 1077
imp 6731 89
imp 6732 89
imp 257 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 2289 114
imp 6741 6742
all 6743
all 6744
spec 1093 277 1980
spec 6745 122 6746
spec 6730 1 6747
spec 6716 5 6748
mp 1373 6749 1980
mp 6690 6750 1980
subst 1537 1 5 6751 1980
intro 6752
mp 1375 1980 1980
intro 6754
intro 6755
mp 1377 1980 6756
intro 6757
dne 6758
mp 1375 6753 6759
intro 6760
mp 1373 1980 1980
intro 6762
intro 6763
mp 1377 1980 6764
intro 6765
dne 6766
mp 1373 6761 6767
intro 6768
mp 1378 6769 1980
mp 6679 1980 6770
intro 6771
gen 6772
mp 1380 1980 6773
intro 6774
dne 6775
intro 6776
mp 1389 1980 1980
intro 6778
intro 6779
mp 1391 1980 6780
intro 6781
dne 6782
mp 1389 6777 6783
intro 6784
mp 1381 1980 1980
intro 6786
intro 6787
mp 1391 1980 6788
intro 6789
dne 6790
mp 1381 6785 6791
intro 6792
mp 1392 1980 1980
intro 6794
intro 6795
mp 1394 1980 6796
intro 6797
dne 6798
mp 1392 6793 6799
intro 6800
mp 1346 1980 1980
intro 6802
intro 6803
mp 1394 1980 6804
intro 6805
dne 6806
mp 1346 6801 6807
intro 6808
mp 1395 1980 1980
intro 6810
intro 6811
mp 1397 1980 6812
intro 6813
dne 6814
mp 1395 6809 6815
intro 6816
mp 1344 1980 1980
intro 6818
intro 6819
mp 1397 1980 6820
intro 6821
dne 6822
mp 1344 6817 6823
intro 6824
mp 1398 6825 1980
intro 6826
intro 6827
gen 6828
gen 6829
gen 6830
gen 6831
gen 6832
mp 1405 6678 6833
intro 6834
imp 1274 89
all 6836
imp 3745 89
all 6838
imp 6839 89
spec 917 137 1980
spec 6840 5 6841
imp 2182 89
all 6843
imp 765 2060
all 6845
all 6846
imp 6847 859
imp 6848 89
imp 6849 89
imp 257 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
spec 917 277 1980
spec 6861 137 6862
* 17 601
* 6864 1
= 6865 277
imp 6866 89
all 6867
imp 6868 89
* 17 122
= 6865 6870
imp 6871 89
all 6872
imp 6873 89
* 3990 1
= 6875 158
imp 6876 89
all 6877
imp 6878 89
imp 6879 2296
imp 1229 6880
* 156 1
= 6882 2856
imp 6883 89
all 6884
imp 6885 89
imp 6886 922
imp 1382 6887
all 6888
spec 1238 5 1980
spec 6889 594 6890
spec 6881 17 6891
spec 49 17 1980
subst 6312 0 5 5640 6893
= 1 6870
refl 3305
law 6896
subst 6895 3305 137 1980 6897
subst 3367 3305 0 6894 6898
mp 1504 1980 6899
intro 6900
mp 1908 6892 6901
= 6875 5
imp 6903 89
all 6904
imp 6905 89
subst 6906 137 3305 6898 1980
mp 6874 6902 6907
mp 5832 1980 6908
intro 6909
= 6865 5
imp 6911 89
all 6912
imp 6913 89
= 6875 17
imp 6915 89
all 6916
imp 6917 89
imp 922 6906
imp 6918 6919
* 137 805
* 6921 1
= 6922 17
imp 6923 89
all 6924
imp 6925 89
= 6922 5
imp 6927 89
all 6928
imp 6929 89
imp 922 6930
imp 6926 6931
all 6932
spec 930 932 1980
spec 6933 1 6934
spec 6920 137 6935
imp 3098 1522
all 6937
all 6938
s 6921
+ 6940 1
= 6941 3104
imp 6942 89
all 6943
imp 6944 89
+ 3109 6921
= 17 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6945 6951
imp 6952 89
imp 6953 89
imp 6939 6954
imp 6955 89
imp 6956 89
imp 257 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
= 644 594
imp 6966 89
all 6967
imp 6968 89
= 3819 601
imp 6970 89
all 6971
imp 6972 89
imp 3043 2060
all 6974
all 6975
* 277 1244
s 6977
+ 6978 1
= 6979 3049
imp 6980 89
all 6981
imp 6982 89
+ 3054 6977
= 17 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6983 6989
imp 6990 89
imp 6991 89
imp 6976 6992
imp 6993 89
imp 6994 89
imp 257 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 2234 6906
imp 7003 7004
imp 6973 7005
= 3862 772
imp 7007 89
all 7008
imp 7009 89
imp 3870 2275
all 7011
all 7012
imp 7013 3890
imp 7014 89
imp 7015 89
imp 257 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 2332 922
imp 7024 7025
imp 7010 7026
all 7027
imp 3920 2370
all 7029
all 7030
imp 7031 3940
imp 7032 89
imp 7033 89
imp 257 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 2384 922
imp 7042 7043
imp 3915 7044
all 7045
all 7046
imp 1175 5334
all 7048
all 7049
imp 7050 1194
imp 7051 89
imp 7052 89
imp 257 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 5393 922
imp 7061 7062
imp 142 7063
all 7064
all 7065
all 7066
spec 1226 594 1980
spec 7067 381 7068
spec 7047 277 7069
spec 7028 932 7070
spec 7006 1 7071
= 1498 137
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
spec 6068 122 6069
mp 7077 7078 1980
mp 6969 7072 7079
imp 2134 1194
imp 7081 89
imp 7082 89
imp 257 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 1287 2060
all 7092
all 7093
imp 7094 1307
imp 7095 89
imp 7096 89
imp 257 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
= 3225 3049
imp 7106 89
all 7107
imp 7108 89
+ 3054 3223
= 17 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7109 7115
imp 7116 89
imp 7117 89
imp 6976 7118
imp 7119 89
imp 7120 89
imp 257 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7105 7129
spec 3296 122 3297
spec 7130 5 7131
mp 7091 7132 1980
mp 6965 7080 7133
mp 2182 7134 1980
mp 6914 6936 7135
spec 2239 1 1980
mp 2182 7137 1980
mp 450 7136 7138
mp 6869 6910 7139
intro 7140
imp 7105 1537
spec 7142 5 1980
mp 7091 7143 1980
mp 6679 7141 7144
mp 89 1980 7145
intro 7146
gen 7147
mp 6844 6863 7148
intro 7149
dne 7150
mp 89 1980 7151
intro 7152
gen 7153
mp 6837 6842 7154
intro 7155
dne 7156
intro 7157
dne 7158
intro 7159
mp 1325 1980 7160
imp 2145 89
all 7162
spec 6861 17 6862
= 70 277
imp 7165 89
all 7166
imp 7167 89
= 1423 17
imp 7169 89
all 7170
imp 7171 89
imp 922 1427
imp 7172 7173
all 7174
spec 930 5 1980
spec 7175 1 7176
spec 928 137 7177
= 2038 277
imp 7179 89
all 7180
imp 7181 89
= 3819 2209
imp 7183 89
all 7184
imp 7185 89
+ 2214 277
= 17 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7186 7192
imp 7193 89
imp 7194 89
imp 2206 7195
imp 7196 89
imp 7197 89
imp 257 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7105 926
imp 7206 7207
imp 7182 7208
= 2464 594
imp 7210 89
all 7211
imp 7212 89
= 644 2307
imp 7214 89
all 7215
imp 7216 89
+ 2312 137
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7217 7223
imp 7224 89
imp 7225 89
imp 2304 7226
imp 7227 89
imp 7228 89
imp 257 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 2151 2275
all 7238
all 7239
imp 7240 2171
imp 7241 89
imp 7242 89
imp 257 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 922
imp 7237 7252
imp 7213 7253
all 7254
= 3004 122
imp 7256 89
all 7257
imp 7258 89
= 179 2259
imp 7260 89
all 7261
imp 7262 89
imp 7263 2370
all 7264
all 7265
* 3916 5
s 7267
= 644 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 137
= 17 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
imp 7281 89
imp 7266 7282
imp 7283 89
imp 7284 89
imp 257 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 7043
imp 7259 7294
all 7295
all 7296
spec 7067 277 7068
spec 7297 122 7298
spec 7255 5 7299
spec 7209 1 7300
mp 7076 7301 1980
mp 4470 7302 1980
mp 2145 7303 1980
mp 922 7178 7304
spec 448 17 1980
spec 7142 1 1980
mp 2145 7307 1980
mp 1375 7306 7308
intro 7309
mp 450 7305 7310
mp 7168 1980 7311
intro 7312
gen 7313
mp 7163 7164 7314
intro 7315
dne 7316
intro 7317
gen 7318
intro 7319
mp 1326 7161 7320
intro 7321
intro 7322
intro 7323
intro 7324
intro 7325
gen 7326
gen 7327
gen 7328
gen 7329
gen 7330
mp 1338 6835 7331
intro 7332
spec 338 1 1980
= 137 203
imp 7335 89
all 7336
spec 208 122 1980
mp 1382 7338 1980
= 158 17
* 158 203
= 7341 230
* 156 203
* 122 203
= 7343 7344
= 156 122
imp 7345 7346
* 1133 203
= 7348 231
= 1133 5
imp 7349 7350
all 7351
spec 239 158 1980
spec 7352 17 7353
spec 7347 1 7354
= 6882 336
* 156 277
= 7357 1
* 137 122
* 7359 5
* 277 137
* 7361 17
= 7362 1
spec 3778 17 3779
subst 7363 156 4145 7364 1980
* 5 4754
= 1 7362
* 4754 5
* 137 277
* 7369 17
= 7370 1
* 122 3620
* 137 3587
= 7373 1
* 4140 137
* 4145 1
* 17 1423
= 7376 7377
* 158 1
* 122 59
= 7379 7380
all 7381
spec 86 5 1980
spec 7382 122 7383
spec 7378 137 7384
* 158 137
= 7357 3777
refl 7386
law 7388
subst 7387 158 4140 4155 7389
= 1 7357
* 137 70
= 6882 7392
* 2895 1
* 277 59
= 7394 7395
all 7396
spec 86 122 1980
spec 7397 5 7398
spec 7393 137 7399
subst 7391 7386 7372 7400 7389
subst 7374 7386 7375 7390 7401
subst 7374 7375 7366 7385 7402
* 122 2856
* 137 2866
= 7405 1423
refl 7404
law 7407
subst 7406 2856 3620 3780 7408
* 7369 1
* 137 1278
= 7410 7411
spec 7397 137 7398
spec 7412 5 7413
subst 7371 7404 7372 7409 7414
subst 7371 7372 7366 7403 7415
= 7362 1374
spec 3778 122 3779
refl 7360
law 7419
subst 7417 7359 4754 7418 7420
subst 7363 7368 7366 7416 7421
subst 7367 7360 7366 7422 7420
subst 7358 7375 7366 7385 7390
subst 7358 7366 7360 7423 7424
subst 7358 7360 4145 7365 7425
subst 7356 137 203 1980 7426
mp 7342 7355 7427
mp 7340 1980 7428
intro 7429
gen 7430
mp 7337 7339 7431
intro 7432
dne 7433
mp 919 7334 7434
intro 7435
mp 340 1980 7436
intro 7437
gen 7438
mp 1233 1980 7439
intro 7440
dne 7441
intro 7442
intro 7443
gen 7444
gen 7445
gen 7446
mp 1239 7333 7447
intro 7448
spec 6861 1 6862
imp 1525 4428
imp 7451 89
imp 7452 89
imp 257 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
s 3308
+ 7462 1
= 7463 1293
imp 7464 89
all 7465
imp 7466 89
+ 1298 3308
= 17 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7467 7473
imp 7474 89
imp 7475 89
imp 1525 7476
imp 7477 89
imp 7478 89
imp 257 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
s 3376
+ 7488 1
= 7489 2157
imp 7490 89
all 7491
imp 7492 89
+ 2162 3376
= 17 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7493 7499
imp 7500 89
imp 7501 89
imp 5156 7502
imp 7503 89
imp 7504 89
imp 257 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 5167 2966
imp 7513 7514
imp 5983 4491
imp 7516 89
imp 7517 89
imp 257 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 5994 114
imp 7526 7527
all 7528
imp 2373 1077
imp 7530 89
imp 7531 89
imp 257 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 2384 114
imp 7540 7541
all 7542
all 7543
spec 1093 594 1980
spec 7544 137 7545
spec 7529 336 7546
spec 7515 17 7547
imp 593 2060
all 7549
all 7550
s 4105
= 7489 7552
imp 7553 89
all 7554
imp 7555 89
* 1 7552
+ 7557 3376
= 17 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7556 7563
imp 7564 89
imp 7565 89
imp 7551 7566
imp 7567 89
imp 7568 89
imp 257 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
+ 1506 601
= 179 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 2060
all 7583
all 7584
* 601 122
s 7586
+ 7587 1
+ 805 277
s 7589
* 7590 5
s 7591
= 7588 7592
imp 7593 89
all 7594
imp 7595 89
* 1 7592
+ 7597 7586
= 17 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7596 7603
imp 7604 89
imp 7605 89
imp 7585 7606
imp 7607 89
imp 7608 89
imp 257 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 2074 7617
+ 2044 594
= 179 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 2275
all 7624
all 7625
* 772 122
s 7627
+ 7628 1
+ 1244 137
s 7630
* 7631 5
s 7632
= 7629 7633
imp 7634 89
all 7635
imp 7636 89
* 1 7633
+ 7638 7627
= 17 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7637 7644
imp 7645 89
imp 7646 89
imp 7626 7647
imp 7648 89
imp 7649 89
imp 257 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 3264 7658
all 7659
= 3862 2157
imp 7661 89
all 7662
imp 7663 89
+ 2162 594
= 17 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7664 7670
imp 7671 89
imp 7672 89
imp 2154 7673
imp 7674 89
imp 7675 89
imp 257 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 765 2370
all 7685
all 7686
imp 7687 859
imp 7688 89
imp 7689 89
imp 257 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
+ 2259 594
= 179 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 2370
all 7704
all 7705
+ 1506 137
s 7707
* 7708 5
s 7709
= 1135 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 1133
= 17 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
imp 7723 89
imp 7706 7724
imp 7725 89
imp 7726 89
imp 257 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7698 7735
all 7736
all 7737
imp 2234 7738
imp 765 5334
all 7740
all 7741
imp 7742 859
imp 7743 89
imp 7744 89
imp 257 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 1129 5334
all 7754
all 7755
imp 7756 1153
imp 7757 89
imp 7758 89
imp 257 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7753 7767
all 7768
all 7769
imp 3264 7770
all 7771
spec 1170 594 1980
spec 7772 277 7773
spec 7739 122 7774
mp 7684 7775 1980
spec 7660 5 7776
spec 7618 1 7777
mp 3745 7778 1980
subst 7577 557 137 1980 7779
mp 7487 7548 7780
mp 7461 7781 1980
= 336 336
= 1423 2856
imp 7784 89
spec 7785 1 1980
mp 7783 7786 2953
intro 7787
subst 1282 336 17 7782 7788
mp 5778 1980 7789
intro 7790
gen 7791
mp 6839 7450 7792
intro 7793
dne 7794
mp 340 1980 7795
intro 7796
gen 7797
mp 141 1980 7798
intro 7799
dne 7800
intro 7801
intro 7802
intro 7803
gen 7804
gen 7805
gen 7806
gen 7807
gen 7808
mp 1227 7449 7809
intro 7810
+ 772 871
= 179 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 1110
all 7817
all 7818
+ 594 643
s 7820
* 7821 5
s 7822
= 1135 7823
imp 7824 89
all 7825
imp 7826 89
* 1 7823
+ 7828 1133
= 17 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7827 7834
imp 7835 89
imp 7836 89
imp 7819 7837
imp 7838 89
imp 7839 89
imp 257 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 5081 7848
all 7849
imp 1166 7850
all 7851
+ 601 0
= 179 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 1022
all 7858
all 7859
s 7359
+ 7861 1
+ 277 0
s 7863
* 7864 5
s 7865
= 7862 7866
imp 7867 89
all 7868
imp 7869 89
* 1 7866
+ 7871 7359
= 17 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7870 7877
imp 7878 89
imp 7879 89
imp 7860 7880
imp 7881 89
imp 7882 89
imp 257 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 2702 7891
all 7892
ind 1166
+ 772 0
= 179 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 1110
all 7900
all 7901
+ 594 0
s 7903
* 7904 5
s 7905
= 747 7906
imp 7907 89
all 7908
imp 7909 89
* 1 7906
+ 7911 122
= 17 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7910 7917
imp 7918 89
imp 7919 89
imp 7902 7920
imp 7921 89
imp 7922 89
imp 257 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
= 1 69
= 70 17
imp 2664 975
spec 977 122 1980
spec 7934 1 7935
mp 2702 7936 1980
subst 1822 1 51 7937 2946
spec 53 5 1980
subst 7933 51 1 7938 7939
refl 59
law 7941
subst 7932 59 5 7940 7942
imp 593 1110
all 7944
all 7945
= 3819 7552
imp 7947 89
all 7948
imp 7949 89
+ 7557 277
= 17 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7950 7956
imp 7957 89
imp 7958 89
imp 7946 7959
imp 7960 89
imp 7961 89
imp 257 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
= 1 4333
add0 17
law 7972
refl 3650
law 7974
subst 7971 3650 17 7973 7975
subst 7970 17 3650 7976 1980
subst 7931 5 59 7943 7977
intro 7978
gen 7979
mp 7893 7894 7980
imp 3167 1260
all 7982
all 7983
imp 7984 5048
imp 7985 89
imp 7986 89
imp 257 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
= 5 3202
imp 7996 89
imp 2145 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 7995 8002
imp 4020 991
imp 8004 89
imp 8005 89
imp 257 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
= 5 3320
imp 8015 89
imp 2074 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8014 8021
all 8022
spec 1063 137 1980
spec 8023 5 8024
spec 8003 1 8025
mp 5081 8026 1980
+ 805 1291
= 179 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 1260
all 8033
all 8034
+ 601 645
s 8036
* 8037 5
s 8038
= 4093 8039
imp 8040 89
all 8041
imp 8042 89
* 1 8039
+ 8044 4091
= 17 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8043 8050
imp 8051 89
imp 8052 89
imp 8035 8053
imp 8054 89
imp 8055 89
imp 257 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
+ 1244 2155
= 179 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 1522
all 8070
all 8071
s 7812
* 8073 5
s 8074
= 747 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 122
= 17 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
imp 8088 89
imp 8072 8089
imp 8090 89
imp 8091 89
imp 257 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
* 336 277
* 2856 594
= 8102 1
* 122 3777
* 137 932
= 8105 1423
subst 1680 5 3777 1980 4603
refl 8104
law 8108
subst 8106 3777 5 8107 8109
* 1 879
= 1 8105
= 8105 1
* 1053 277
* 3620 1
* 5 1423
= 8115 8116
spec 85 122 3330
spec 8117 277 8118
= 8102 3202
spec 4153 1 4154
refl 8101
law 8122
subst 8120 336 1053 8121 8123
= 1 8102
* 2856 1
* 137 59
= 8126 8127
spec 7397 1 7398
spec 8128 277 8129
subst 8125 8101 8104 8130 8123
subst 8113 8101 8114 8124 8131
subst 8113 8114 8111 8119 8132
subst 8112 8104 8111 8133 8109
subst 8103 8114 8111 8119 8124
subst 8103 8111 8104 8134 8135
subst 8103 8104 158 8110 8136
imp 593 1522
all 8138
all 8139
* 3376 805
s 8141
+ 8142 1
= 8143 7552
imp 8144 89
all 8145
imp 8146 89
+ 7557 8141
= 17 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8147 8153
imp 8154 89
imp 8155 89
imp 8140 8156
imp 8157 89
imp 8158 89
imp 257 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
s 143
+ 137 178
+ 277 122
s 8170
= 8171 1
+ 17 137
+ 51 8173
+ 277 381
= 1 8175
= 8175 1
+ 51 17
+ 137 8178
+ 277 4292
= 8180 1
+ 51 143
+ 51 8170
= 8183 314
+ 1 277
= 1339 8185
spec 15 137 1980
spec 8186 17 8187
refl 8182
law 8189
subst 8184 143 8173 8188 8190
+ 277 314
+ 51 1339
= 8192 8193
+ 594 8
+ 5 1498
= 8195 8196
all 8197
spec 34 137 1980
spec 8198 51 8199
spec 8194 17 8200
subst 8181 8182 8174 8191 8201
= 8175 1339
= 381 1
+ 1 122
= 123 8205
spec 15 17 1980
spec 8206 51 8207
= 1 4325
= 4325 1
= 4334 203
refl 3651
law 8212
subst 8211 3650 17 7973 8213
addS 17 0
law 8215
subst 8210 3651 178 8214 8216
refl 3647
law 8218
subst 8209 3647 178 8217 8219
subst 8204 3647 8178 8208 8220
refl 8169
law 8222
subst 8203 178 8178 8221 8223
subst 8177 8179 8174 8202 8224
subst 8176 8169 8174 8225 8223
+ 8173 51
+ 122 277
+ 8228 51
= 8229 1
+ 17 4294
+ 122 314
+ 51 123
= 8232 8233
+ 137 8
+ 5 138
= 8235 8236
all 8237
spec 34 17 1980
spec 8238 51 8239
spec 8234 137 8240
+ 17 4330
+ 277 51
+ 122 8243
= 8244 123
spec 8186 51 8187
refl 8242
law 8247
subst 8245 4330 4294 8246 8248
+ 8228 1
+ 122 1339
= 8250 8251
+ 137 5
+ 8253 1
= 8254 8235
all 8255
spec 23 17 1980
spec 8256 137 8257
spec 8252 51 8258
subst 8230 8242 8231 8249 8259
subst 8230 8231 8174 8241 8260
s 8173
= 1 8229
+ 8173 0
s 8264
+ 8228 0
s 8266
= 8267 203
add0 8173
law 8269
refl 8265
law 8271
subst 8268 8264 8173 8270 8272
addS 8173 0
law 8274
subst 8230 8265 8262 8273 8275
refl 8227
law 8277
subst 8263 8227 8262 8276 8278
= 8171 203
refl 8168
law 8281
subst 8280 143 8173 8188 8282
subst 8172 8262 8227 8279 8283
subst 8172 8227 8174 8261 8284
subst 8172 8174 8169 8226 8285
+ 805 601
= 179 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 1260
all 8292
all 8293
+ 601 277
s 8295
* 8296 5
s 8297
= 7463 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 3308
= 17 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
imp 8311 89
imp 8294 8312
imp 8313 89
imp 8314 89
imp 257 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
+ 1244 772
= 179 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 1522
all 8329
all 8330
s 1125
* 8332 5
s 8333
= 747 8334
imp 8335 89
all 8336
imp 8337 89
* 1 8334
+ 8339 122
= 17 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
imp 8347 89
imp 8331 8348
imp 8349 89
imp 8350 89
imp 257 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
s 8324
= 179 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 1522
all 8365
all 8366
s 8332
* 8368 5
s 8369
= 3173 8370
imp 8371 89
all 8372
imp 8373 89
* 1 8370
+ 8375 3171
= 17 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8374 8381
imp 8382 89
imp 8383 89
imp 8367 8384
imp 8385 89
imp 8386 89
imp 257 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8359 8395
imp 875 2060
all 8397
all 8398
= 3225 884
imp 8400 89
all 8401
imp 8402 89
+ 889 3223
= 17 8404
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 8403 8409
imp 8410 89
imp 8411 89
imp 8399 8412
imp 8413 89
imp 8414 89
imp 257 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 6858 8423
all 8424
spec 912 277 1980
spec 8425 143 8426
spec 8396 336 8427
= 7588 8334
imp 8429 89
all 8430
imp 8431 89
+ 8339 7586
= 17 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8432 8438
imp 8439 89
imp 8440 89
imp 8331 8441
imp 8442 89
imp 8443 89
imp 257 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 2145 8452
spec 8453 1 1980
mp 1274 8454 1980
mp 8323 8428 8455
subst 8167 8168 8169 8286 8456
subst 8100 8101 158 8137 8457
intro 8458
mp 5082 1980 1980
intro 8460
intro 8461
mp 5084 1980 8462
intro 8463
dne 8464
mp 5082 8459 8465
intro 8466
mp 1274 1980 1980
intro 8468
intro 8469
mp 5084 1980 8470
intro 8471
dne 8472
mp 1274 8467 8473
intro 8474
mp 5085 8475 1980
mp 8064 1980 8476
intro 8477
gen 8478
mp 5087 8027 8479
intro 8480
dne 8481
intro 8482
gen 8483
intro 8484
gen 8485
mp 7852 7981 8486
intro 8487
gen 8488
gen 8489
gen 8490
mp 1171 7811 8491
intro 8492
= 644 3176
imp 8494 89
all 8495
imp 8496 89
+ 3181 137
= 17 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8497 8503
imp 8504 89
imp 8505 89
imp 5035 8506
imp 8507 89
imp 8508 89
imp 257 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 5059 114
imp 8517 8518
all 8519
all 8520
imp 1092 8521
all 8522
= 644 244
imp 8524 89
all 8525
imp 8526 89
+ 249 137
= 17 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8527 8533
imp 8534 89
imp 8535 89
imp 2729 8536
imp 8537 89
imp 8538 89
imp 257 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 5022 114
imp 8547 8548
all 8549
all 8550
ind 1092
imp 2702 975
spec 977 17 1980
spec 8553 1 8554
mp 5022 8555 1980
subst 1822 1 51 8556 2946
spec 8553 5 8554
mp 8547 8558 1980
subst 2943 51 1 8557 8559
intro 8560
intro 8561
gen 8562
gen 8563
mp 8551 8552 8564
= 17 4152
imp 8566 89
imp 2543 8567
imp 8568 89
imp 8569 89
all 8570
imp 3787 3118
imp 8572 89
imp 8573 89
imp 257 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 1318 5083
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8582 8587
imp 875 1260
all 8589
all 8590
imp 8591 991
imp 8592 89
imp 8593 89
imp 257 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 1581 7997
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8602 8607
all 8608
spec 1063 122 1980
spec 8609 17 8610
spec 8588 5 8611
mp 8517 8612 1980
= 17 3777
imp 8614 89
imp 1318 8615
imp 8616 89
imp 8617 89
all 8618
= 644 3104
imp 8620 89
all 8621
imp 8622 89
+ 3109 137
= 17 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8623 8629
imp 8630 89
imp 8631 89
imp 3787 8632
imp 8633 89
imp 8634 89
imp 257 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 3826 3063
imp 8644 89
imp 8645 89
imp 257 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 2182 7997
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8654 8659
spec 8023 122 8024
spec 8660 5 8661
mp 8643 8662 1980
= 122 17
* 17 594
= 8665 1
mp 8614 1980 1980
intro 8667
intro 8668
mp 8616 1980 8669
intro 8670
dne 8671
subst 1901 17 3777 8672 4982
= 8665 3202
imp 1290 6703
imp 8675 89
imp 8676 89
imp 257 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
= 3819 2157
imp 8686 89
all 8687
imp 8688 89
+ 2162 277
= 17 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 8697 89
imp 2154 8698
imp 8699 89
imp 8700 89
imp 257 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 2182 2943
imp 8709 8710
imp 2234 114
imp 4502 8712
all 8713
spec 8714 5 1980
spec 8711 1 8715
= 122 278
imp 8717 89
imp 8685 8718
mp 8685 1980 1980
intro 8720
intro 8721
mp 8719 1980 8722
intro 8723
dne 8724
mp 8685 8716 8725
mp 1318 1980 1980
intro 8727
intro 8728
mp 8616 1980 8729
intro 8730
dne 8731
mp 1318 8726 8732
refl 278
law 8734
subst 8674 5 1 8733 8735
subst 8666 3777 17 8673 8736
mp 8717 1980 1980
intro 8738
intro 8739
mp 8719 1980 8740
intro 8741
dne 8742
subst 5949 278 17 8737 8743
mp 8664 1980 8744
intro 8745
gen 8746
mp 8619 8663 8747
intro 8748
dne 8749
mp 37 1980 8750
intro 8751
gen 8752
mp 8571 8613 8753
intro 8754
dne 8755
intro 8756
intro 8757
gen 8758
gen 8759
intro 8760
gen 8761
mp 8523 8565 8762
gen 8763
mp 1094 8493 8764
intro 8765
imp 8571 89
= 122 3777
imp 8768 89
imp 1318 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
* 645 17
s 8775
= 7 8776
imp 8777 89
all 8778
imp 8779 89
* 1 8776
+ 8781 5
= 122 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8780 8787
imp 8788 89
imp 8789 89
all 8790
= 277 269
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 267 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
all 8801
spec 418 5 1980
spec 8802 1 8803
spec 416 122 8804
= 137 3202
imp 8806 89
imp 2182 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
spec 8810 1 1980
= 137 250
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 248 8818
imp 8819 89
= 594 269
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 267 8825
imp 8826 89
= 594 1102
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 1101 8832
imp 8833 89
imp 8827 8834
imp 1175 8835
all 8836
all 8837
= 179 1180
imp 8839 89
all 8840
imp 8841 89
+ 1185 17
= 137 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8842 8848
imp 8849 89
imp 8850 89
imp 8838 8851
imp 8852 89
imp 8853 89
imp 8820 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
spec 1316 17 1980
= 242 2801
imp 8861 89
all 8862
imp 8863 89
* 1 2801
+ 8865 51
= 122 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8864 8871
imp 8872 89
* 281 137
s 8874
= 1009 8875
imp 8876 89
all 8877
imp 8878 89
* 1 8875
+ 8880 1007
= 277 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8879 8886
imp 8887 89
imp 829 8888
imp 1006 8889
all 8890
all 8891
imp 8892 8790
imp 8893 89
imp 8894 89
imp 8873 8895
imp 8896 89
spec 8857 5 1980
mp 8873 1980 1980
= 747 2155
imp 8900 89
all 8901
imp 8902 89
= 7 466
imp 8904 89
all 8905
imp 8906 89
* 1 466
+ 8908 5
= 594 8909
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
imp 8907 8914
imp 8915 89
s 381
* 8917 277
s 8918
= 1097 8919
imp 8920 89
all 8921
imp 8922 89
* 1 8919
+ 8924 1095
= 594 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8923 8930
imp 8931 89
imp 8916 8932
imp 8903 8933
* 281 594
s 8935
= 1247 8936
imp 8937 89
all 8938
imp 8939 89
* 1 8936
+ 8941 1245
= 601 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8940 8947
imp 8948 89
imp 610 8949
imp 3043 8950
all 8951
spec 8952 5 1980
spec 8934 1 8953
= 2038 1291
imp 8955 89
all 8956
imp 8957 89
= 747 772
imp 8959 89
all 8960
imp 8961 89
= 2464 5
imp 8963 89
all 8964
imp 8965 89
imp 8966 2632
imp 8962 8967
spec 3619 594 3621
spec 8968 871 8969
mp 1006 8970 1980
spec 112 594 1980
mp 8958 8971 8972
mp 3167 8954 8973
mp 829 8974 1980
intro 8975
intro 8976
gen 8977
gen 8978
mp 8892 1980 8979
mp 8789 8980 1980
intro 8981
mp 8894 8899 8982
intro 8983
mp 8897 8898 8984
intro 8985
mp 8859 8860 8986
intro 8987
mp 1318 1980 8988
* 3174 17
s 8990
= 934 8991
imp 8992 89
all 8993
imp 8994 89
* 1 8991
+ 8996 932
= 122 8997
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 8995 9002
imp 9003 89
= 644 8991
imp 9005 89
all 9006
imp 9007 89
+ 8996 137
= 122 9009
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 9008 9014
imp 9015 89
* 3102 122
s 9017
= 3819 9018
imp 9019 89
all 9020
imp 9021 89
* 1 9018
+ 9023 277
= 137 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 9022 9029
imp 9030 89
= 7 9018
imp 9032 89
all 9033
imp 9034 89
+ 9023 5
= 137 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9035 9041
imp 9042 89
imp 9043 5949
imp 9031 9044
* 3047 137
s 9046
= 179 9047
imp 9048 89
all 9049
imp 9050 89
* 1 9047
+ 9052 17
= 277 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9051 9058
imp 9059 89
= 7 9047
imp 9061 89
all 9062
imp 9063 89
+ 9052 5
= 277 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 9064 9070
imp 9071 89
imp 9072 114
imp 9060 9073
all 9074
= 179 466
imp 9076 89
all 9077
imp 9078 89
+ 8908 17
= 594 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9079 9085
imp 9086 89
imp 8916 114
imp 9087 9088
all 9089
all 9090
= 601 544
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 542 9096
imp 9097 89
= 601 699
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
imp 698 9103
imp 9104 89
imp 9105 114
imp 9098 9106
all 9107
all 9108
all 9109
spec 712 17 1980
spec 9110 5 9111
spec 9091 643 9112
spec 9075 122 9113
spec 9045 3777 9114
mp 9016 9115 1980
= 3819 645
imp 9117 89
all 9118
imp 9119 89
= 3862 871
imp 9121 89
all 9122
imp 9123 89
* 871 122
s 9125
= 7 9126
imp 9127 89
all 9128
imp 9129 89
* 1 9126
+ 9131 5
= 137 9132
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 9130 9137
imp 9138 89
= 842 9018
imp 9140 89
all 9141
imp 9142 89
+ 9023 840
= 137 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9143 9149
imp 9150 89
imp 9139 9151
imp 9124 9152
imp 3167 8889
all 9154
spec 9155 137 1980
spec 9153 1 9156
spec 102 643 1980
mp 9120 9157 9158
mp 8789 9159 1980
mp 9004 9116 9160
mp 8768 8989 9161
intro 9162
mp 8771 8813 9163
intro 9164
mp 8812 1980 9165
intro 9166
gen 9167
mp 8791 8805 9168
intro 9169
dne 9170
intro 9171
mp 990 1980 1980
intro 9173
intro 9174
mp 992 1980 9175
intro 9176
dne 9177
mp 990 9172 9178
intro 9179
mp 878 1980 1980
intro 9181
intro 9182
mp 992 1980 9183
intro 9184
dne 9185
mp 878 9180 9186
intro 9187
mp 993 1980 1980
intro 9189
intro 9190
mp 995 1980 9191
intro 9192
dne 9193
mp 993 9188 9194
intro 9195
mp 257 1980 1980
intro 9197
intro 9198
mp 995 1980 9199
intro 9200
dne 9201
mp 257 9196 9202
intro 9203
mp 996 9204 1980
mp 8774 1980 9205
intro 9206
gen 9207
mp 998 1980 9208
intro 9209
dne 9210
mp 8767 1980 9211
intro 9212
gen 9213
mp 1001 1980 9214
intro 9215
dne 9216
intro 9217
gen 9218
gen 9219
gen 9220
mp 1064 8766 9221
intro 9222
= 644 2801
imp 9224 89
all 9225
imp 9226 89
+ 8865 137
= 122 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9227 9233
imp 9234 89
= 7 2801
imp 9236 89
all 9237
imp 9238 89
+ 8865 5
= 122 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9239 9245
imp 9246 89
= 122 1
imp 9247 9248
imp 9235 9249
= 179 2879
imp 9251 89
all 9252
imp 9253 89
* 1 2879
+ 9255 17
= 137 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 9254 9261
imp 9262 89
= 7 2879
imp 9264 89
all 9265
imp 9266 89
+ 9255 5
= 137 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9267 9273
imp 9274 89
imp 9275 114
imp 9263 9276
all 9277
= 594 544
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 542 9283
imp 9284 89
= 594 699
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 698 9290
imp 9291 89
imp 9292 114
imp 9285 9293
all 9294
all 9295
all 9296
spec 712 5 1980
spec 9297 1 9298
spec 710 0 9299
spec 9278 17 9300
spec 9250 51 9301
mp 962 9302 1980
mp 257 9303 1980
intro 9304
mp 962 1980 1980
intro 9306
intro 9307
mp 964 1980 9308
intro 9309
dne 9310
mp 962 9305 9311
intro 9312
mp 950 1980 1980
intro 9314
intro 9315
mp 964 1980 9316
intro 9317
dne 9318
mp 950 9313 9319
intro 9320
mp 965 1980 1980
intro 9322
intro 9323
mp 967 1980 9324
intro 9325
dne 9326
mp 965 9321 9327
intro 9328
mp 967 1980 9199
intro 9330
dne 9331
mp 257 9329 9332
intro 9333
mp 968 9334 1980
mp 4977 1980 9335
intro 9336
gen 9337
mp 970 1980 9338
intro 9339
dne 9340
mp 4579 1980 9341
intro 9342
gen 9343
mp 973 1980 9344
intro 9345
dne 9346
intro 9347
gen 9348
gen 9349
mp 978 9223 9350
intro 9351
= 1278 122
imp 9353 89
all 9354
imp 9355 89
= 8127 17
spec 9354 59 1980
* 277 69
= 9359 1
* 2866 5
= 9361 1
= 9361 64
refl 8126
law 9364
subst 9363 2856 122 1980 9365
subst 9362 336 17 1980 9366
= 1 9361
* 2866 1
* 277 70
= 9369 9370
* 2903 1
* 594 59
= 9372 9373
all 9374
spec 86 137 1980
spec 9375 5 9376
spec 9371 1 9377
subst 9368 8126 8127 9378 9365
subst 9360 8126 17 9367 9379
mp 9357 9358 9380
intro 9381
mp 9356 1980 9382
intro 9383
gen 9384
mp 339 1980 9385
intro 9386
dne 9387
mp 7172 1980 9388
intro 9389
gen 9390
mp 339 1980 9391
intro 9392
dne 9393
intro 9394
intro 9395
gen 9396
gen 9397
gen 9398
mp 931 9352 9399
intro 9400
imp 1002 89
all 9402
imp 9403 89
imp 916 9404
all 9405
imp 974 89
all 9407
imp 9408 89
ind 916
spec 9407 51 1980
mp 312 9411 4785
intro 9412
mp 9409 9410 9413
imp 5059 89
all 9415
imp 9416 89
spec 9415 1374 1980
s 3597
+ 9419 1
= 9420 3176
imp 9421 89
all 9422
imp 9423 89
+ 3181 3597
= 17 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
imp 9424 9430
imp 9431 89
imp 9432 89
imp 5035 9433
imp 9434 89
imp 9435 89
imp 257 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 1052 9444
* 122 601
s 9446
+ 9447 1
= 9448 884
imp 9449 89
all 9450
imp 9451 89
+ 889 9446
= 17 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9452 9458
imp 9459 89
imp 9460 89
imp 5070 9461
imp 9462 89
imp 9463 89
imp 257 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 1124 9472
all 9473
spec 912 17 1980
spec 9474 5 9475
spec 9445 1 9476
mp 870 9477 1980
mp 909 9418 9478
intro 9479
mp 9417 1980 9480
intro 9481
gen 9482
mp 915 1980 9483
intro 9484
dne 9485
intro 9486
gen 9487
mp 9406 9414 9488
gen 9489
mp 918 9401 9490
intro 9491
* 137 594
s 9493
+ 9494 1
= 9495 3176
imp 9496 89
all 9497
imp 9498 89
+ 3181 9493
= 17 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9499 9505
imp 9506 89
imp 9507 89
imp 5035 9508
imp 9509 89
imp 9510 89
imp 257 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
* 277 601
s 9520
+ 9521 1
= 9522 3104
imp 9523 89
all 9524
imp 9525 89
+ 3109 9520
= 17 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9526 9532
imp 9533 89
imp 9534 89
imp 3787 9535
imp 9536 89
imp 9537 89
imp 257 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
= 7 463
imp 9547 89
all 9548
imp 9549 89
* 1 463
+ 9551 5
= 594 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9550 9557
imp 9558 89
imp 9559 276
imp 3098 9560
all 9561
all 9562
imp 9563 89
imp 9534 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
all 9570
imp 610 276
imp 3043 9572
all 9573
all 9574
imp 9575 89
imp 3062 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
= 805 774
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 771 9589
imp 9590 89
imp 9591 276
imp 765 9592
all 9593
all 9594
imp 9595 89
imp 761 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
all 9604
all 9605
spec 797 5 1980
spec 9606 1 9607
spec 795 381 9608
spec 9584 4145 9609
* 594 772
s 9611
+ 9612 1
= 9613 3049
imp 9614 89
all 9615
imp 9616 89
+ 3054 9611
= 17 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9617 9623
imp 9624 89
imp 9625 89
imp 3826 9626
imp 9627 89
imp 9628 89
imp 257 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
* 601 805
s 9638
+ 9639 1
= 9640 3876
imp 9641 89
all 9642
imp 9643 89
+ 3881 9638
= 17 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9644 9650
imp 9651 89
imp 9652 89
imp 3873 9653
imp 9654 89
imp 9655 89
imp 257 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
= 122 250
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 248 9669
imp 9670 89
= 277 1252
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 1251 9676
imp 9677 89
imp 8798 9678
imp 3043 9679
all 9680
all 9681
= 122 9618
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 9617 9687
imp 9688 89
imp 9689 89
imp 9682 9690
imp 9691 89
imp 9692 89
imp 9671 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
spec 9662 5 1980
spec 9696 1 1980
= 242 2879
imp 9701 89
all 9702
imp 9703 89
+ 9255 51
= 137 9705
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
imp 9704 9710
imp 9711 89
= 314 871
imp 9713 89
all 9714
imp 9715 89
= 314 1291
imp 9717 89
all 9718
imp 9719 89
= 7 3692
imp 9721 89
all 9722
imp 9723 89
* 1 3692
+ 9725 5
= 277 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9724 9731
imp 9732 89
imp 9733 9247
imp 9720 9734
spec 9562 0 1980
spec 9735 51 9736
spec 318 277 1980
mp 9716 9737 9738
mp 9712 9739 1980
mp 257 1980 9740
= 5 601
imp 9742 89
* 281 277
s 9744
= 1097 9745
imp 9746 89
all 9747
imp 9748 89
* 1 9745
+ 9750 1095
= 594 9751
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9749 9756
imp 9757 89
+ 281 1
= 9759 2155
imp 9760 89
all 9761
imp 9762 89
+ 8917 1
= 9764 2207
imp 9765 89
all 9766
imp 9767 89
* 8917 594
s 9769
= 7 9770
imp 9771 89
all 9772
imp 9773 89
* 1 9770
+ 9775 5
= 601 9776
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 9774 9781
imp 9782 89
* 8917 137
s 9784
= 7 9785
imp 9786 89
all 9787
imp 9788 89
* 1 9785
+ 9790 5
= 277 9791
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
imp 9789 9796
imp 9797 89
imp 9783 9798
imp 9768 9799
* 1 772
imp 781 9559
imp 3870 9802
all 9803
spec 9804 6 1980
spec 9800 9801 9805
= 9764 6
imp 9807 89
all 9808
imp 9809 89
imp 2632 9810
spec 185 6 1980
spec 9811 601 9812
mp 1175 9813 1980
mp 9763 9806 9814
= 747 805
imp 9816 89
all 9817
imp 9818 89
* 381 594
s 9820
= 7 9821
imp 9822 89
all 9823
imp 9824 89
* 1 9821
+ 9826 5
= 601 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 9825 9832
imp 9833 89
= 1247 9770
imp 9835 89
all 9836
imp 9837 89
+ 9775 1245
= 601 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9838 9844
imp 9845 89
imp 9834 9846
imp 9819 9847
* 281 601
s 9849
= 1509 9850
imp 9851 89
all 9852
imp 9853 89
* 1 9850
+ 9855 1507
= 772 9856
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 9854 9861
imp 9862 89
imp 781 9863
imp 2151 9864
all 9865
spec 9866 5 1980
spec 9848 1 9867
mp 1175 9868 1980
all 9804
imp 3920 815
all 9871
all 9872
= 747 2207
imp 9874 89
all 9875
imp 9876 89
imp 706 9834
imp 9877 9878
imp 9873 9879
s 2044
= 179 9881
imp 9882 89
all 9883
imp 9884 89
* 178 805
s 9886
= 7 9887
imp 9888 89
all 9889
imp 9890 89
* 1 9887
+ 9892 5
= 1244 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9891 9898
imp 9899 89
imp 9900 781
imp 9885 9901
all 9902
all 9903
imp 9559 781
imp 3870 9905
imp 9904 9906
all 9907
* 178 1244
s 9909
= 7 9910
imp 9911 89
all 9912
imp 9913 89
* 1 9910
+ 9915 5
= 1506 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9914 9921
imp 9922 89
imp 9923 814
imp 593 9924
all 9925
all 9926
imp 610 814
imp 822 9928
imp 9927 9929
all 9930
all 9931
* 178 1506
s 9933
= 7 9934
imp 9935 89
all 9936
imp 9937 89
* 1 9934
+ 9939 5
= 2044 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9938 9945
imp 9946 89
= 1244 603
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 600 9952
imp 9953 89
imp 9947 9954
imp 593 9955
all 9956
all 9957
= 772 725
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 723 9963
imp 9964 89
imp 9965 9900
imp 822 9966
imp 9958 9967
all 9968
all 9969
all 9970
* 178 2044
s 9972
= 7 9973
imp 9974 89
all 9975
imp 9976 89
* 1 9973
+ 9978 5
= 2259 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9977 9984
imp 9985 89
imp 9986 610
imp 593 9987
all 9988
all 9989
imp 829 9923
imp 822 9991
imp 9990 9992
all 9993
all 9994
all 9995
all 9996
= 2354 807
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 804 10002
imp 10003 89
imp 10004 610
imp 593 10005
all 10006
all 10007
= 2044 603
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 600 10013
imp 10014 89
imp 829 10015
imp 822 10016
imp 10008 10017
all 10018
all 10019
all 10020
all 10021
all 10022
spec 838 277 1980
spec 10023 137 10024
spec 9997 122 10025
spec 9971 17 10026
spec 9932 1291 10027
spec 9908 5 10028
spec 9880 1 10029
mp 9870 10030 1980
mp 3098 10031 1980
mp 276 10032 1980
mp 9559 9869 10033
mp 9758 9815 10034
intro 10035
= 25 772
imp 10037 89
all 10038
imp 10039 89
imp 2943 89
imp 10041 2632
imp 131 10042
spec 220 5 1980
spec 10043 601 10044
spec 3569 601 3570
mp 3098 10046 1980
mp 10040 10045 10047
mp 9743 10048 1980
mp 1175 10036 10049
mp 1109 1980 10050
intro 10051
* 17 1244
s 10053
+ 10054 1
s 6
* 10056 137
s 10057
= 10055 10058
imp 10059 89
all 10060
imp 10061 89
* 1 10058
+ 10063 10053
= 277 10064
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
imp 10062 10069
imp 10070 89
subst 1680 5 601 1980 4603
* 3924 137
s 10073
= 1247 10074
imp 10075 89
all 10076
imp 10077 89
* 1 10074
+ 10079 1245
= 277 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 10078 10085
imp 10086 89
* 2155 122
s 10088
= 7 10089
imp 10090 89
all 10091
imp 10092 89
* 1 10089
+ 10094 5
= 137 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10093 10100
imp 10101 89
= 3911 10089
imp 10103 89
all 10104
imp 10105 89
+ 10094 601
= 137 10107
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
imp 10106 10112
imp 10113 89
+ 2155 1
* 2207 137
s 10116
= 10115 10117
imp 10118 89
all 10119
imp 10120 89
* 1 10117
+ 10122 772
= 277 10123
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 10121 10128
imp 10129 89
= 7 10117
imp 10131 89
all 10132
imp 10133 89
+ 10122 5
= 277 10135
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 10134 10140
imp 10141 89
= 601 1
imp 10142 10143
imp 10130 10144
* 2305 277
s 10146
= 179 10147
imp 10148 89
all 10149
imp 10150 89
* 1 10147
+ 10152 17
= 594 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10151 10158
imp 10159 89
= 7 10147
imp 10161 89
all 10162
imp 10163 89
+ 10152 5
= 594 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10164 10170
imp 10171 89
imp 10172 114
imp 10160 10173
all 10174
= 179 9821
imp 10176 89
all 10177
imp 10178 89
+ 9826 17
= 601 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10179 10185
imp 10186 89
imp 9834 114
imp 10187 10188
all 10189
all 10190
= 772 544
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 542 10196
imp 10197 89
= 772 699
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 698 10203
imp 10204 89
imp 10205 114
imp 10198 10206
all 10207
all 10208
all 10209
spec 712 122 1980
spec 10210 17 10211
spec 10191 601 10212
spec 10175 594 10213
spec 10145 1 10214
* 2155 277
s 10216
= 3911 10217
imp 10218 89
all 10219
imp 10220 89
* 1 10217
+ 10222 601
= 594 10223
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
imp 10221 10228
imp 10229 89
= 10115 2155
imp 10231 89
all 10232
imp 10233 89
+ 2207 1
= 10235 2207
imp 10236 89
all 10237
imp 10238 89
* 2207 594
s 10240
= 7 10241
imp 10242 89
all 10243
imp 10244 89
* 1 10241
+ 10246 5
= 601 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 10245 10252
imp 10253 89
imp 10254 10142
imp 10239 10255
spec 9804 601 1980
spec 10256 594 10257
spec 102 1291 1980
mp 10234 10258 10259
mp 10230 10260 1980
mp 10114 10215 10261
= 179 507
imp 10263 89
all 10264
imp 10265 89
* 1 507
+ 10267 17
= 277 10268
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 10266 10273
imp 10274 89
subst 10275 5 601 1980 1980
mp 10102 10262 10276
subst 10087 594 1 10277 1980
subst 10071 601 5 10072 10278
mp 1109 1980 10279
intro 10280
mp 9743 10052 10281
intro 10282
dne 10283
intro 10284
intro 10285
gen 10286
gen 10287
mp 3787 1980 10288
mp 9534 10289 1980
intro 10290
mp 9537 9741 10291
intro 10292
mp 9540 9700 10293
intro 10294
mp 9698 9699 10295
intro 10296
intro 10297
mp 9563 1980 1980
intro 10299
intro 10300
mp 9565 1980 10301
intro 10302
dne 10303
mp 9563 10298 10304
intro 10305
mp 9534 1980 1980
intro 10307
intro 10308
mp 9565 1980 10309
intro 10310
dne 10311
mp 9534 10306 10312
intro 10313
mp 9566 10314 1980
mp 9664 1980 10315
intro 10316
gen 10317
mp 9568 1980 10318
intro 10319
dne 10320
mp 9637 1980 10321
intro 10322
gen 10323
mp 9571 9610 10324
intro 10325
dne 10326
intro 10327
mp 761 1980 1980
intro 10329
intro 10330
mp 860 1980 10331
intro 10332
dne 10333
mp 761 10328 10334
intro 10335
mp 858 1980 1980
intro 10337
intro 10338
mp 860 1980 10339
intro 10340
dne 10341
mp 858 10336 10342
intro 10343
mp 861 1980 1980
intro 10345
intro 10346
mp 863 1980 10347
intro 10348
dne 10349
mp 861 10344 10350
intro 10351
mp 863 1980 9199
intro 10353
dne 10354
mp 257 10352 10355
intro 10356
mp 864 10357 1980
mp 9546 1980 10358
intro 10359
gen 10360
mp 866 1980 10361
intro 10362
dne 10363
mp 9519 1980 10364
intro 10365
gen 10366
mp 869 1980 10367
intro 10368
dne 10369
intro 10370
gen 10371
gen 10372
gen 10373
mp 913 9492 10374
intro 10375
* 381 601
s 10377
= 7 10378
imp 10379 89
all 10380
imp 10381 89
* 1 10378
+ 10383 5
= 772 10384
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10382 10389
imp 10390 89
imp 10391 89
all 10392
imp 814 89
all 10394
imp 10395 89
= 1244 269
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 267 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
all 10406
spec 418 594 1980
spec 10407 277 10408
spec 10396 5 10409
= 179 10378
imp 10411 89
all 10412
imp 10413 89
+ 10383 17
= 772 10415
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 10414 10420
imp 10421 89
* 643 772
s 10423
= 7 10424
imp 10425 89
all 10426
imp 10427 89
* 1 10424
+ 10429 5
= 805 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10428 10435
imp 10436 89
* 643 594
s 10438
= 179 10439
imp 10440 89
all 10441
imp 10442 89
* 1 10439
+ 10444 17
= 601 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10443 10450
imp 10451 89
= 7 10439
imp 10453 89
all 10454
imp 10455 89
+ 10444 5
= 601 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 10456 10462
imp 10463 89
imp 10464 114
imp 10452 10465
* 645 601
s 10467
= 179 10468
imp 10469 89
all 10470
imp 10471 89
* 1 10468
+ 10473 17
= 772 10474
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 10472 10479
imp 10480 89
= 7 10468
imp 10482 89
all 10483
imp 10484 89
+ 10473 5
= 772 10486
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 10485 10491
imp 10492 89
imp 10493 114
imp 10481 10494
all 10495
* 381 772
s 10497
= 179 10498
imp 10499 89
all 10500
imp 10501 89
* 1 10498
+ 10503 17
= 805 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10502 10509
imp 10510 89
= 7 10498
imp 10512 89
all 10513
imp 10514 89
+ 10503 5
= 805 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 10515 10521
imp 10522 89
imp 10523 114
imp 10511 10524
all 10525
all 10526
= 1244 544
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 542 10532
imp 10533 89
= 1244 699
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 698 10539
imp 10540 89
imp 10541 114
imp 10534 10542
all 10543
all 10544
all 10545
spec 712 277 1980
spec 10546 137 10547
spec 10527 17 10548
spec 10496 1 10549
spec 10466 5 10550
= 747 137
imp 10552 89
all 10553
imp 10554 89
= 644 277
imp 10556 89
all 10557
imp 10558 89
imp 10437 10464
imp 10559 10560
imp 765 9901
all 10562
spec 10563 17 1980
spec 10561 1 10564
mp 10555 10565 1980
mp 10391 10566 1980
mp 8916 10551 10567
mp 9087 10568 1980
subst 10437 1 5 10569 1980
mp 10422 1980 10570
intro 10571
gen 10572
mp 10393 10410 10573
intro 10574
dne 10575
intro 10576
intro 10577
intro 10578
gen 10579
gen 10580
gen 10581
gen 10582
gen 10583
gen 10584
gen 10585
mp 839 10376 10586
intro 10587
imp 446 366
imp 327 10589
all 10590
+ 277 17
+ 10592 1
= 10593 5
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 10591 10598
imp 10599 89
imp 10600 89
imp 327 10601
imp 10602 89
imp 10603 89
all 10604
+ 594 122
+ 10606 1
= 10607 5
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 369 10612
imp 10613 89
imp 10614 89
imp 327 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
spec 379 123 1980
spec 10620 5 10621
imp 814 276
imp 1006 10623
all 10624
all 10625
imp 10626 89
imp 1076 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 781 732
imp 765 10636
all 10637
all 10638
imp 10639 89
all 10640
imp 5948 366
imp 327 10642
all 10643
= 1498 5
imp 10645 89
all 10646
imp 10647 89
imp 814 732
imp 1006 10649
all 10650
all 10651
imp 10652 89
all 10653
imp 10654 89
imp 10648 10655
imp 10644 10656
imp 327 10657
imp 9900 732
imp 593 10659
all 10660
all 10661
imp 10662 89
all 10663
imp 10664 89
imp 6062 10665
imp 369 10666
imp 327 10667
all 10668
= 1506 603
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 600 10674
imp 10675 89
imp 10676 732
imp 593 10677
all 10678
all 10679
imp 10680 89
all 10681
imp 10682 89
imp 8966 10683
imp 369 10684
imp 327 10685
all 10686
all 10687
spec 745 137 1980
spec 10688 122 10689
spec 10669 17 10690
spec 10658 1 10691
mp 327 10692 1980
mp 10591 10693 1980
= 1339 10592
imp 10695 89
all 10696
imp 10697 89
= 1498 10606
imp 10699 89
all 10700
imp 10701 89
imp 10611 10648
imp 10702 10703
imp 118 6062
imp 2338 10705
all 10706
spec 135 137 1980
spec 10707 8253 10708
spec 10704 1 10709
= 8253 8253
spec 10696 5 1980
refl 8253
law 10713
mp 10711 10712 10714
intro 10715
mp 10698 10710 10716
mp 10597 10717 1980
mp 2561 10694 10718
= 3819 1180
imp 10720 89
all 10721
imp 10722 89
+ 1185 277
= 17 10724
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 10723 10729
imp 10730 89
imp 9900 276
imp 1175 10732
all 10733
all 10734
imp 10735 89
imp 10731 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
s 4075
= 644 10745
imp 10746 89
all 10747
imp 10748 89
* 1 10745
+ 10750 137
= 5 10751
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 10749 10756
imp 10757 89
= 137 9552
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 9550 10763
imp 10764 89
= 122 9552
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 9550 10770
imp 10771 89
imp 10765 10772
imp 1006 10773
all 10774
all 10775
imp 10776 89
imp 10758 10777
imp 10778 89
imp 10779 89
all 10780
imp 5948 498
imp 327 10782
all 10783
= 8 594
imp 10785 89
all 10786
imp 10787 89
imp 10788 579
imp 327 10789
all 10790
* 871 137
s 10792
= 179 10793
imp 10794 89
all 10795
imp 10796 89
* 1 10793
+ 10798 17
= 5 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10797 10804
imp 10805 89
= 277 603
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 600 10811
imp 10812 89
imp 10813 617
imp 1175 10814
all 10815
all 10816
imp 10817 89
imp 10806 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 362 10823
imp 10791 10824
imp 575 10825
imp 362 450
imp 327 10827
all 10828
= 5 9080
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 9079 10834
imp 10835 89
= 594 774
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 771 10841
imp 10842 89
= 122 774
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 771 10848
imp 10849 89
imp 10843 10850
imp 593 10851
all 10852
all 10853
imp 10854 89
imp 10836 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 446 10860
imp 10829 10861
imp 442 10862
all 10863
spec 633 1 1980
spec 632 5 10865
spec 10864 122 10866
spec 10826 17 10867
mp 323 10868 1980
mp 10784 10869 1980
= 10607 17
imp 10871 89
all 10872
imp 10873 89
= 123 10606
imp 10875 89
all 10876
imp 10877 89
+ 601 137
= 138 10879
imp 10880 89
all 10881
imp 10882 89
+ 10879 1
= 10884 5
imp 10885 89
all 10886
imp 10887 89
imp 10888 717
imp 10883 10889
spec 5718 10592 5719
spec 10890 5 10891
+ 17 277
= 10893 10592
spec 10876 277 1980
spec 8206 277 8207
mp 10894 10895 10896
intro 10897
mp 10878 10892 10898
mp 10874 10899 1980
mp 127 10870 10900
= 3862 1293
imp 10902 89
all 10903
imp 10904 89
+ 1298 594
= 17 10906
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 10905 10911
imp 10912 89
imp 9923 276
imp 1287 10914
all 10915
all 10916
imp 10917 89
imp 10913 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
spec 10924 1 1980
imp 814 10772
imp 1006 10928
all 10929
all 10930
imp 10931 89
imp 10758 10932
imp 10933 89
spec 10739 17 1980
mp 10758 1980 1980
= 277 9827
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
imp 9825 10941
imp 10942 89
= 137 9827
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 9825 10948
imp 10949 89
imp 10943 10950
imp 8962 10951
= 277 774
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 771 10957
imp 10958 89
imp 10843 10959
imp 1287 10960
all 10961
spec 10962 5 1980
spec 10952 1 10963
mp 1006 10964 1980
* 381 805
s 10966
= 7 10967
imp 10968 89
all 10969
imp 10970 89
* 1 10967
+ 10972 5
= 1244 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10971 10978
imp 10979 89
imp 10980 10943
imp 8962 10981
imp 9923 10843
imp 1287 10983
all 10984
spec 10985 5 1980
spec 10982 1 10986
mp 1006 10987 1980
mp 814 10988 1980
mp 10765 10965 10989
intro 10990
intro 10991
gen 10992
gen 10993
mp 10931 10936 10994
intro 10995
mp 10934 10935 10996
intro 10997
mp 10741 10927 10998
intro 10999
intro 11000
mp 10776 1980 1980
intro 11002
intro 11003
mp 10778 1980 11004
intro 11005
dne 11006
mp 10776 11001 11007
intro 11008
intro 10936
intro 11010
mp 10778 1980 11011
intro 11012
dne 11013
mp 10758 11009 11014
intro 11015
mp 10779 11016 1980
mp 10926 1980 11017
intro 11018
gen 11019
mp 10781 10901 11020
intro 11021
dne 11022
mp 10744 1980 11023
intro 11024
gen 11025
mp 10641 10719 11026
intro 11027
dne 11028
intro 11029
mp 10597 1980 1980
intro 11031
intro 11032
mp 10599 1980 11033
intro 11034
dne 11035
mp 10597 11030 11036
intro 11037
mp 10591 1980 1980
intro 11039
intro 11040
mp 10599 1980 11041
intro 11042
dne 11043
mp 10591 11038 11044
intro 11045
mp 10600 1980 1980
intro 11047
intro 11048
mp 10602 1980 11049
intro 11050
dne 11051
mp 10600 11046 11052
intro 11053
mp 327 1980 1980
intro 11055
intro 11056
mp 10602 1980 11057
intro 11058
dne 11059
mp 327 11054 11060
intro 11061
mp 10603 11062 1980
mp 10635 1980 11063
intro 11064
gen 11065
mp 10605 10622 11066
intro 11067
dne 11068
gen 11069
gen 11070
gen 11071
gen 11072
mp 798 10588 11073
intro 11074
= 179 137
imp 11076 89
all 11077
imp 11078 89
imp 781 10772
imp 11079 11080
all 11081
all 11082
imp 11083 89
all 11084
imp 11085 89
imp 362 11086
all 11087
spec 11087 5 1980
mp 3711 11089 3769
intro 11090
= 179 643
imp 11092 89
all 11093
imp 11094 89
imp 11095 11080
all 11096
all 11097
imp 11098 89
all 11099
imp 11100 89
imp 505 11101
imp 11087 11102
all 11103
= 2 17
imp 11105 89
all 11106
imp 11107 89
imp 261 733
all 11109
all 11110
imp 11111 89
all 11112
imp 11113 89
imp 11108 11114
ind 11087
= 0 269
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 267 11121
imp 11122 89
imp 9559 11123
imp 261 11124
all 11125
all 11126
spec 11112 0 1980
= 179 17
imp 11129 89
all 11130
imp 11131 89
spec 191 5 1980
= 747 0
imp 11134 89
all 11135
imp 11136 89
imp 107 2632
imp 11137 11138
spec 3619 0 3621
spec 11139 5 11140
mp 261 11141 1980
spec 107 5 1980
mp 11108 11142 11143
mp 11132 11133 11144
intro 11145
dne 11146
intro 11147
intro 11148
gen 11149
gen 11150
mp 11127 11128 11151
intro 11152
intro 11153
mp 11115 11116 11154
mp 362 1980 1980
= 179 645
imp 11157 89
all 11158
imp 11159 89
imp 814 617
imp 11160 11161
all 11162
all 11163
imp 11164 89
all 11165
imp 11166 89
imp 9834 89
all 11168
imp 781 89
all 11170
imp 11171 89
= 805 269
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 267 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
all 11182
spec 418 277 1980
spec 11183 137 11184
spec 11172 5 11185
imp 9900 10850
imp 875 11187
all 11188
all 11189
imp 11190 89
all 11191
imp 11192 89
* 643 277
s 11194
= 179 11195
imp 11196 89
all 11197
imp 11198 89
* 1 11195
+ 11200 17
= 5 11201
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
imp 11199 11206
imp 11207 89
imp 10959 10850
imp 765 11209
all 11210
all 11211
imp 11212 89
imp 11208 11213
imp 11214 89
imp 11215 89
all 11216
imp 5948 2238
imp 327 11218
all 11219
* 645 594
s 11221
= 179 11222
imp 11223 89
all 11224
imp 11225 89
* 1 11222
+ 11227 17
= 5 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11226 11233
imp 11234 89
= 594 807
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 804 11240
imp 11241 89
= 122 807
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 804 11247
imp 11248 89
imp 11242 11249
imp 1006 11250
all 11251
all 11252
imp 11253 89
imp 11235 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 5948 11259
imp 11220 11260
imp 1846 11261
imp 362 5967
imp 327 11263
all 11264
= 5 10415
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 10414 11270
imp 11271 89
= 601 9893
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
imp 9891 11277
imp 11278 89
= 122 9893
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 9891 11284
imp 11285 89
imp 11279 11286
imp 593 11287
all 11288
all 11289
imp 11290 89
imp 11272 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 10788 11296
imp 11265 11297
imp 3818 11298
all 11299
= 772 603
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 600 11305
imp 11306 89
imp 11307 617
imp 593 11308
all 11309
all 11310
imp 11311 89
imp 589 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 362 11317
imp 582 11318
imp 575 11319
all 11320
all 11321
spec 633 5 1980
spec 11322 122 11323
spec 11300 17 11324
spec 11262 1 11325
mp 442 11326 1980
= 8 601
imp 11328 89
all 11329
imp 11330 89
imp 11331 2238
imp 327 11332
spec 11333 1 1980
mp 327 11334 1980
= 138 594
imp 11336 89
all 11337
imp 11338 89
= 25 277
imp 11340 89
all 11341
imp 11342 89
imp 2561 118
imp 11343 11344
spec 135 1 1980
spec 134 122 11346
spec 11345 277 11347
mp 446 11348 1980
mp 11339 11349 1980
mp 10788 11335 11350
intro 11351
intro 11352
gen 11353
mp 453 11327 11354
= 2038 137
imp 11356 89
all 11357
imp 11358 89
imp 8966 118
imp 10040 11360
spec 134 594 11346
spec 11361 122 11362
* 643 601
s 11364
= 7 11365
imp 11366 89
all 11367
imp 11368 89
* 1 11365
+ 11370 5
= 772 11371
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
imp 11369 11376
imp 11377 89
= 8 772
imp 11379 89
all 11380
imp 11381 89
imp 11378 11382
= 8 805
imp 11384 89
all 11385
imp 11386 89
imp 814 11387
all 11388
= 8 1244
imp 11390 89
all 11391
imp 11392 89
imp 10403 11393
all 11394
all 11395
spec 638 594 1980
spec 11396 277 11397
spec 11389 17 11398
spec 11383 1 11399
mp 9834 11400 1980
mp 11331 11363 11401
mp 11359 11402 1980
mp 446 11355 11403
imp 9923 11249
imp 3167 11405
all 11406
all 11407
imp 11408 89
all 11409
imp 11410 89
spec 11409 1 1980
= 5 277
imp 11413 89
= 747 601
imp 11415 89
all 11416
imp 11417 89
= 594 10516
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 10515 11423
imp 11424 89
= 137 10516
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 10515 11430
imp 11431 89
imp 11425 11432
imp 11418 11433
= 277 9893
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 9891 11439
imp 11440 89
imp 11279 11441
imp 1175 11442
all 11443
spec 11444 5 1980
spec 11434 1 11445
mp 765 11446 1980
* 381 1244
s 11448
= 7 11449
imp 11450 89
all 11451
imp 11452 89
* 1 11449
+ 11454 5
= 1506 11455
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11453 11460
imp 11461 89
imp 11462 11425
imp 11418 11463
imp 9947 11279
imp 1175 11465
all 11466
spec 11467 5 1980
spec 11464 1 11468
mp 765 11469 1980
mp 9900 11470 1980
mp 10959 11447 11471
intro 11472
= 25 594
imp 11474 89
all 11475
imp 11476 89
spec 10043 277 10044
spec 3569 277 3570
mp 875 11479 1980
mp 11477 11478 11480
mp 11414 11481 1980
mp 765 11473 11482
mp 10850 1980 11483
intro 11484
* 6 772
s 11486
= 179 11487
imp 11488 89
all 11489
imp 11490 89
* 1 11487
+ 11492 17
= 137 11493
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 11491 11498
imp 11499 89
subst 1680 5 277 1980 4603
* 871 805
s 11502
= 7 11503
imp 11504 89
all 11505
imp 11506 89
* 1 11503
+ 11508 5
= 1244 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11507 11514
imp 11515 89
* 1291 772
s 11517
= 7 11518
imp 11519 89
all 11520
imp 11521 89
* 1 11518
+ 11523 5
= 137 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11522 11529
imp 11530 89
= 644 11503
imp 11532 89
all 11533
imp 11534 89
+ 11508 137
= 1244 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 11535 11541
imp 11542 89
* 1291 1244
s 11544
= 3819 11545
imp 11546 89
all 11547
imp 11548 89
* 1 11545
+ 11550 277
= 1506 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 11549 11556
imp 11557 89
= 7 11545
imp 11559 89
all 11560
imp 11561 89
+ 11550 5
= 1506 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 11562 11568
imp 11569 89
imp 11570 5949
imp 11558 11571
* 2155 1506
s 11573
= 179 11574
imp 11575 89
all 11576
imp 11577 89
* 1 11574
+ 11579 17
= 2044 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11578 11585
imp 11586 89
= 7 11574
imp 11588 89
all 11589
imp 11590 89
+ 11579 5
= 2044 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11591 11597
imp 11598 89
imp 11599 114
imp 11587 11600
all 11601
* 381 2044
s 11603
= 179 11604
imp 11605 89
all 11606
imp 11607 89
* 1 11604
+ 11609 17
= 2259 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 11608 11615
imp 11616 89
= 7 11604
imp 11618 89
all 11619
imp 11620 89
+ 11609 5
= 2259 11622
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 11621 11627
imp 11628 89
imp 11629 114
imp 11617 11630
all 11631
all 11632
= 2354 544
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 542 11638
imp 11639 89
= 2354 699
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 698 11645
imp 11646 89
imp 11647 114
imp 11640 11648
all 11649
all 11650
all 11651
spec 712 805 1980
spec 11652 772 11653
spec 11633 277 11654
spec 11602 122 11655
spec 11572 1 11656
mp 11543 11657 1980
mp 11516 11658 1980
subst 11531 122 1 11659 1980
intro 11660
* 6 1244
s 11662
= 179 11663
imp 11664 89
all 11665
imp 11666 89
* 1 11663
+ 11668 17
= 1506 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11667 11674
imp 11675 89
= 1 594
refl 277
law 11678
subst 11677 277 5 11501 11679
subst 11676 5 277 11680 1980
mp 11516 11661 11681
subst 11500 277 5 11501 11682
mp 10850 1980 11683
intro 11684
mp 11414 11485 11685
intro 11686
dne 11687
intro 11688
intro 11689
gen 11690
gen 11691
mp 11190 11412 11692
intro 11693
intro 11694
mp 11212 1980 1980
intro 11696
intro 11697
mp 11214 1980 11698
intro 11699
dne 11700
mp 11212 11695 11701
intro 11702
mp 11208 1980 1980
intro 11704
intro 11705
mp 11214 1980 11706
intro 11707
dne 11708
mp 11208 11703 11709
intro 11710
mp 11215 11711 1980
mp 11411 1980 11712
intro 11713
gen 11714
mp 11217 11404 11715
intro 11716
dne 11717
mp 11193 1980 11718
intro 11719
gen 11720
mp 11169 11186 11721
intro 11722
dne 11723
mp 11167 1980 11724
intro 11725
gen 11726
mp 11085 11156 11727
intro 11728
dne 11729
intro 11730
= 25 178
imp 11732 89
all 11733
imp 11734 89
imp 196 118
imp 11735 11736
spec 134 203 11346
spec 11737 17 11738
spec 112 1 1980
mp 112 11739 11740
mp 505 11741 1980
mp 362 11731 11742
intro 11743
intro 11744
gen 11745
mp 11104 11155 11746
mp 11088 11091 11747
intro 11748
intro 11749
intro 11750
gen 11751
gen 11752
gen 11753
gen 11754
mp 746 11075 11755
intro 11756
+ 552 5
= 11758 277
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 698 11763
imp 11764 89
+ 552 17
= 11766 277
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 542 11771
imp 11772 89
= 747 11195
imp 11774 89
all 11775
imp 11776 89
* 11195 1
+ 11778 122
= 11779 594
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 11777 11784
imp 11785 89
= 7 11195
imp 11787 89
all 11788
imp 11789 89
+ 11778 5
= 11791 594
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 11790 11796
imp 11797 89
imp 11798 2943
imp 11786 11799
* 11222 1
+ 11801 17
= 11802 601
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11226 11807
imp 11808 89
= 7 11222
imp 11810 89
all 11811
imp 11812 89
+ 11801 5
= 11814 601
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
imp 11821 114
imp 11809 11822
all 11823
= 669 772
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
imp 668 11829
imp 11830 89
= 387 772
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 385 11836
imp 11837 89
imp 11838 114
imp 11831 11839
all 11840
all 11841
spec 688 137 1980
spec 11842 262 11843
spec 11824 5 11844
spec 11800 1 11845
+ 11200 5
= 594 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11790 11852
imp 11853 89
imp 11854 11798
* 596 1
+ 11856 5
= 11857 601
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 600 11862
imp 11863 89
imp 610 11864
all 11865
= 772 269
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 267 11871
imp 11872 89
= 401 772
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 267 11878
imp 11879 89
imp 11873 11880
all 11881
all 11882
spec 693 137 1980
spec 11883 122 11884
spec 11866 17 11885
spec 11855 5 11886
mp 551 11887 1980
mp 11773 11846 11888
spec 11855 1 11886
mp 706 11890 1980
mp 11765 11889 11891
intro 11892
intro 11893
gen 11894
gen 11895
gen 11896
gen 11897
gen 11898
mp 713 11757 11899
intro 11900
mp 267 1980 1980
intro 11902
intro 11903
mp 275 1980 11904
intro 11905
dne 11906
mp 267 1980 11907
mp 273 1980 1980
intro 11909
intro 11910
mp 275 1980 11911
intro 11912
dne 11913
spec 11768 1 1980
* 510 5
+ 11916 17
= 11917 1
= 1 277
refl 137
law 11920
subst 11919 137 269 1980 11921
= 11917 42
= 552 543
spec 66 263 1980
spec 11924 1 11925
refl 401
law 11927
subst 11923 400 268 11926 11928
subst 11918 269 137 11922 11929
mp 402 11915 11930
intro 11931
mp 11770 1980 11932
intro 11933
gen 11934
mp 272 11914 11935
intro 11936
dne 11937
mp 405 11908 11938
intro 11939
intro 11940
gen 11941
gen 11942
gen 11943
gen 11944
mp 694 11901 11945
intro 11946
imp 655 89
all 11948
+ 650 17
= 651 11950
= 4326 8205
= 137 122
imp 11952 11953
= 8185 13
= 277 5
imp 11955 11956
all 11957
spec 46 122 1980
spec 11958 17 11959
spec 11954 650 11960
+ 8775 137
= 11962 1
= 594 1
* 645 1
+ 11965 122
+ 8775 122
= 11966 11967
= 747 645
imp 11969 89
all 11970
imp 11971 89
= 644 871
imp 11973 89
all 11974
imp 11975 89
+ 1026 122
= 11977 594
+ 11965 137
= 11979 594
imp 11980 214
imp 11978 11981
imp 11976 11982
= 3819 1291
imp 11984 89
all 11985
imp 11986 89
+ 1179 137
= 11988 601
* 871 1
+ 11990 277
= 11991 601
imp 11992 214
imp 11989 11993
imp 11987 11994
all 11995
= 3862 2155
imp 11997 89
all 11998
imp 11999 89
+ 1292 277
= 12001 772
* 1291 1
+ 12003 17
= 12004 772
imp 12005 214
imp 12002 12006
imp 12000 12007
all 12008
all 12009
= 644 2207
imp 12011 89
all 12012
imp 12013 89
+ 2156 122
= 12015 805
* 2155 1
+ 12017 17
= 12018 805
imp 12019 214
imp 12016 12020
imp 12014 12021
all 12022
all 12023
all 12024
= 651 1244
= 654 1244
imp 12027 214
imp 12026 12028
imp 649 12029
all 12030
all 12031
all 12032
all 12033
spec 663 277 1980
spec 12034 137 12035
spec 12025 17 12036
spec 12010 122 12037
spec 11996 1 12038
spec 11983 5 12039
mp 11972 12040 1980
mp 655 12041 1980
mp 652 12042 1980
mp 118 5629 12043
= 3819 871
imp 12045 89
all 12046
imp 12047 89
= 11962 594
= 11966 594
imp 12050 362
imp 12049 12051
imp 12048 12052
= 3862 1291
imp 12054 89
all 12055
imp 12056 89
+ 1179 277
= 12058 601
+ 11990 137
= 12060 601
imp 12061 214
imp 12059 12062
imp 12057 12063
all 12064
= 3911 2155
imp 12066 89
all 12067
imp 12068 89
+ 1292 594
= 12070 772
imp 12071 12006
imp 12069 12072
all 12073
all 12074
spec 12025 122 12036
spec 12075 17 12076
spec 12065 5 12077
spec 12053 1 12078
mp 649 12079 1980
mp 652 12080 1980
mp 655 12081 1980
mp 214 12044 12082
subst 1680 5 1 12083 4603
subst 1822 1 5 12084 2946
refl 11950
law 12086
subst 11968 5 1 12085 12087
= 1 11977
refl 654
law 12090
subst 12089 654 277 1980 12091
subst 11964 654 11950 12088 12092
subst 11963 277 11950 12093 1980
mp 11951 11961 12094
mp 8664 1980 12095
intro 12096
gen 12097
mp 11949 1980 12098
intro 12099
dne 12100
mp 37 1980 12101
intro 12102
gen 12103
mp 672 1980 12104
intro 12105
dne 12106
intro 12107
mp 680 1980 1980
intro 12109
intro 12110
mp 682 1980 12111
intro 12112
dne 12113
mp 680 12108 12114
intro 12115
mp 385 1980 1980
intro 12117
intro 12118
mp 682 1980 12119
intro 12120
dne 12121
mp 385 12116 12122
intro 12123
mp 683 12124 1980
intro 12125
mp 673 1980 1980
intro 12127
intro 12128
mp 675 1980 12129
intro 12130
dne 12131
mp 673 12126 12132
intro 12133
mp 668 1980 1980
intro 12135
intro 12136
mp 675 1980 12137
intro 12138
dne 12139
mp 668 12134 12140
intro 12141
mp 676 12142 1980
intro 12143
intro 12144
gen 12145
gen 12146
gen 12147
gen 12148
mp 689 11947 12149
intro 12150
s 11962
+ 12152 1
= 12153 11962
imp 12154 89
all 12155
imp 12156 89
spec 191 651 1980
+ 11977 1
= 12159 11962
imp 12160 89
all 12161
imp 12162 89
= 12153 11977
imp 12164 89
all 12165
imp 12166 89
+ 9125 277
s 12168
+ 12169 1
+ 4373 137
= 12170 12171
imp 12172 89
all 12173
imp 12174 89
+ 12171 1
= 12176 5
imp 12177 89
all 12178
imp 12179 89
= 12170 5
imp 12181 89
all 12182
imp 12183 89
imp 12180 12184
imp 12175 12185
* 1291 137
+ 12187 594
s 12188
+ 12189 1
= 12190 17
imp 12191 89
all 12192
imp 12193 89
= 12190 5
imp 12195 89
all 12196
imp 12197 89
imp 118 12198
imp 12194 12199
all 12200
s 651
spec 135 12202 1980
spec 12201 654 12203
spec 12186 651 12204
+ 8775 645
+ 12206 1
= 12207 11977
imp 12208 89
all 12209
imp 12210 89
= 12153 12206
imp 12212 89
all 12213
imp 12214 89
+ 9125 871
= 12170 12216
imp 12217 89
all 12218
imp 12219 89
+ 12216 1
= 12221 5
imp 12222 89
all 12223
imp 12224 89
imp 12225 12184
imp 12220 12226
+ 650 643
spec 12201 12228 12203
spec 12227 654 12229
+ 8775 643
+ 12231 1
= 12232 12206
imp 12233 89
all 12234
imp 12235 89
= 12153 12231
imp 12237 89
all 12238
imp 12239 89
+ 9125 645
= 12170 12241
imp 12242 89
all 12243
imp 12244 89
+ 12241 1
= 12246 5
imp 12247 89
all 12248
imp 12249 89
imp 12250 12184
imp 12245 12251
+ 650 381
spec 12201 12253 12203
spec 12252 12228 12254
= 12202 12253
= 12152 1
imp 12257 12184
spec 120 12202 1980
spec 12258 12253 12259
= 1 12231
addS 650 122
law 12262
refl 12253
law 12264
subst 12261 12253 12202 12263 12265
mp 12256 12260 12266
mp 12240 12255 12267
+ 8775 1
= 12269 8775
imp 12270 89
all 12271
imp 12272 89
+ 9125 1
= 12274 9125
imp 12275 89
all 12276
imp 12277 89
= 3819 5
imp 12279 89
all 12280
imp 12281 89
+ 9125 5
= 12246 12283
imp 12284 89
all 12285
imp 12286 89
imp 12282 12287
imp 12278 12288
+ 12187 1
= 12290 12187
imp 12291 89
all 12292
imp 12293 89
+ 12187 17
+ 12295 1
+ 12187 5
= 12296 12297
imp 12298 89
all 12299
imp 12300 89
imp 118 12301
imp 12294 12302
all 12303
+ 10216 1
= 12305 122
imp 12306 89
all 12307
imp 12308 89
+ 10216 17
+ 12310 1
= 12311 145
imp 12312 89
all 12313
imp 12314 89
imp 118 12315
imp 12309 12316
all 12317
all 12318
spec 154 650 1980
spec 12319 650 12320
spec 12304 381 12321
spec 12289 643 12322
spec 102 650 1980
mp 12273 12323 12324
mp 649 12325 1980
mp 12236 12268 12326
mp 12215 12230 12327
+ 1026 1
= 12329 11977
imp 12330 89
all 12331
imp 12332 89
= 12207 1026
imp 12334 89
all 12335
imp 12336 89
= 12221 4373
imp 12338 89
all 12339
imp 12340 89
= 4374 5
imp 12342 89
all 12343
imp 12344 89
imp 12345 12225
imp 12341 12346
+ 12187 1291
+ 12348 1
= 12349 17
imp 12350 89
all 12351
imp 12352 89
= 12349 5
imp 12354 89
all 12355
imp 12356 89
imp 118 12357
imp 12353 12358
all 12359
spec 135 12228 1980
spec 12360 653 12361
spec 12347 654 12362
* 645 178
+ 12364 1
= 12365 1026
imp 12366 89
all 12367
imp 12368 89
= 12207 12364
imp 12370 89
all 12371
imp 12372 89
* 871 381
= 12221 12374
imp 12375 89
all 12376
imp 12377 89
+ 12374 1
= 12379 5
imp 12380 89
all 12381
imp 12382 89
imp 12383 12225
imp 12378 12384
* 643 6
spec 12360 12386 12361
spec 12385 653 12387
= 12228 12386
= 12206 1
imp 12390 12225
spec 120 12228 1980
spec 12391 12386 12392
= 1 12364
mulS 643 5
law 12395
refl 12386
law 12397
subst 12394 12386 12228 12396 12398
mp 12389 12393 12399
mp 12373 12388 12400
= 12379 1179
imp 12402 89
all 12403
imp 12404 89
imp 2632 12405
imp 9124 12406
= 3911 1291
imp 12408 89
all 12409
imp 12410 89
= 4383 1292
imp 12412 89
all 12413
imp 12414 89
imp 118 12415
imp 12411 12416
all 12417
= 10115 122
imp 12419 89
all 12420
imp 12421 89
* 2155 17
+ 12423 1
= 12424 158
imp 12425 89
all 12426
imp 12427 89
imp 118 12428
imp 12422 12429
all 12430
all 12431
spec 167 643 1980
spec 12432 643 12433
spec 12418 6 12434
spec 12407 1 12435
mp 9120 12436 9158
mp 196 12437 1980
mp 12369 12401 12438
mp 12337 12363 12439
= 654 654
spec 12331 17 1980
mp 12441 12442 12091
intro 12443
mp 12333 12440 12444
mp 12211 12328 12445
mp 12167 12205 12446
= 654 651
= 11977 1
imp 12449 12180
spec 120 654 1980
spec 12450 651 12451
= 1 11962
refl 651
law 12454
subst 12453 651 277 1980 12455
subst 12449 277 651 12456 1980
mp 12448 12452 12457
mp 12163 12447 12458
mp 12157 12158 12459
intro 12460
imp 214 89
spec 641 1 1980
spec 640 5 12463
mp 12462 12464 1980
mp 196 12461 12465
intro 12466
dne 12467
intro 12468
intro 12469
intro 12470
gen 12471
gen 12472
gen 12473
gen 12474
gen 12475
gen 12476
mp 664 12151 12477
intro 12478
imp 1822 89
spec 220 1 1980
spec 219 5 12481
imp 370 362
spec 216 5 1980
spec 12483 1 12484
mp 210 12485 1980
mp 214 12482 12486
imp 2943 131
spec 120 5 1980
spec 12488 1 12489
subst 1822 1 5 1980 2946
mp 114 12490 12491
mp 118 1980 12492
intro 12493
mp 12480 12487 12494
intro 12495
gen 12496
gen 12497
mp 642 12479 12498
intro 12499
+ 5 268
= 12501 137
spec 11341 268 1980
* 5 510
+ 17 12504
= 12505 1
spec 3644 268 3645
subst 12506 269 137 11922 12507
mp 12502 12503 12508
intro 12509
mp 11343 1980 12510
intro 12511
gen 12512
mp 272 11914 12513
intro 12514
dne 12515
intro 12516
gen 12517
gen 12518
gen 12519
gen 12520
mp 639 12500 12521
intro 12522
* 6 277
s 12524
* 12525 1
* 11195 17
s 12527
= 12526 12528
imp 12529 89
all 12530
imp 12531 89
imp 3557 12532
all 12533
imp 12534 89
all 12535
imp 214 450
imp 327 12537
all 12538
* 6 594
s 12540
* 12541 1
* 9821 17
s 12543
= 12542 12544
imp 12545 89
all 12546
imp 12547 89
imp 505 12548
all 12549
imp 12550 89
all 12551
imp 12552 89
imp 12539 12553
imp 442 12554
spec 524 17 1980
spec 12555 5 12556
mp 575 12557 1980
mp 582 12558 1980
+ 11200 122
= 5 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 11777 12565
imp 12566 89
imp 781 10850
imp 765 12568
all 12569
all 12570
imp 12571 89
imp 12567 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
s 11916
* 509 277
+ 12579 17
* 12578 12580
+ 277 12581
= 12582 544
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 542 12587
imp 12588 89
* 11222 122
s 12590
* 11221 601
+ 12592 137
* 12591 12593
+ 601 12594
= 12595 603
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 600 12600
imp 12601 89
imp 610 12602
imp 593 12603
all 12604
all 12605
imp 12606 89
imp 12589 12607
imp 12608 89
s 400
* 262 137
+ 12611 5
* 12610 12612
+ 137 12613
spec 12575 12614 1980
= 25 509
imp 12616 89
all 12617
imp 12618 89
imp 131 3568
spec 185 5 1980
spec 12620 262 12621
= 138 509
imp 12623 89
all 12624
imp 12625 89
imp 2561 131
imp 6167 12627
imp 118 717
imp 1324 12629
all 12630
spec 135 5 1980
spec 12631 122 12632
spec 12628 262 12633
mp 5944 12634 1980
+ 3691 1
= 12636 509
imp 12637 89
all 12638
imp 12639 89
= 138 3691
imp 12641 89
all 12642
imp 12643 89
* 51 277
= 1339 12645
imp 12646 89
all 12647
imp 12648 89
+ 12645 1
= 12650 5
imp 12651 89
all 12652
imp 12653 89
imp 12654 2561
imp 12649 12655
imp 118 10648
imp 2244 12657
all 12658
spec 135 122 1980
spec 12659 2878 12660
spec 12656 262 12661
= 122 2878
imp 5949 2561
spec 120 122 1980
spec 12664 2878 12665
= 1 3691
spec 56 122 1980
refl 2878
law 12669
subst 12667 2878 122 12668 12670
mp 12663 12666 12671
mp 12644 12662 12672
= 138 137
imp 12674 89
all 12675
imp 12676 89
= 314 381
imp 12678 89
all 12679
imp 12680 89
= 314 643
imp 12682 89
all 12683
imp 12684 89
= 12650 650
imp 12686 89
all 12687
imp 12688 89
imp 2561 12689
imp 12685 12690
= 314 645
imp 12692 89
all 12693
imp 12694 89
+ 2800 1
= 12696 1026
imp 12697 89
all 12698
imp 12699 89
imp 118 12700
imp 12695 12701
all 12702
= 12696 158
imp 12704 89
all 12705
imp 12706 89
imp 118 12707
imp 575 12708
all 12709
all 12710
spec 167 51 1980
spec 12711 178 12712
spec 12703 122 12713
spec 12691 122 12714
spec 318 17 1980
mp 12681 12715 12716
spec 102 122 1980
mp 12677 12717 12718
mp 12640 12673 12719
mp 12626 12635 12720
mp 12619 12622 12721
mp 542 1980 12722
* 1 12612
+ 12724 137
* 12725 263
+ 12726 5
= 12614 12727
spec 12584 12725 1980
s 552
* 12730 12580
+ 277 12731
* 1 12580
+ 12733 277
* 12734 510
+ 12735 17
= 12732 12736
s 11778
* 11194 594
+ 12739 5
* 12738 12740
+ 594 12741
* 1 12740
+ 12743 594
* 12744 11195
+ 12745 5
= 12742 12746
all 12747
s 11801
* 11221 17
+ 12750 5
* 12749 12751
+ 17 12752
* 1 12751
+ 12754 17
* 12755 11222
+ 12756 5
= 12753 12757
all 12758
all 12759
spec 537 262 1980
spec 12760 137 12761
spec 12748 5 12762
spec 12737 1 12763
mp 12728 12729 12764
intro 12765
mp 12586 12723 12766
intro 12767
mp 12589 1980 12768
= 11856 12594
imp 12770 89
all 12771
imp 12772 89
* 10378 1
= 12774 5
imp 12775 89
all 12776
imp 12777 89
+ 772 5
= 12779 10415
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 10414 12784
imp 12785 89
imp 12778 12786
imp 10422 12787
+ 12739 122
* 12528 12789
= 179 10424
imp 12791 89
all 12792
imp 12793 89
+ 10429 17
= 805 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 12794 12800
imp 12801 89
* 10424 1
= 12803 5
imp 12804 89
all 12805
imp 12806 89
+ 805 5
= 12808 12795
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 12794 12813
imp 12814 89
imp 12807 12815
imp 12802 12816
all 12817
= 179 10967
imp 12819 89
all 12820
imp 12821 89
+ 10972 17
= 1244 12823
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 12822 12828
imp 12829 89
* 10967 1
= 12831 5
imp 12832 89
all 12833
imp 12834 89
+ 1244 5
= 12836 12823
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12822 12841
imp 12842 89
imp 12835 12843
imp 12830 12844
all 12845
all 12846
= 1506 544
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 542 12852
imp 12853 89
+ 1506 5
= 12855 544
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 542 12860
imp 12861 89
imp 556 12862
imp 12854 12863
all 12864
all 12865
all 12866
spec 570 594 1980
spec 12867 277 12868
spec 12847 5 12869
spec 12818 1 12870
spec 12788 12790 12871
mp 610 12872 1980
= 11856 12591
imp 12874 89
all 12875
imp 12876 89
* 871 601
s 12878
* 12879 137
s 12880
= 12774 12881
imp 12882 89
all 12883
imp 12884 89
* 12881 5
= 12774 12886
imp 12887 89
all 12888
imp 12889 89
imp 12885 12890
= 12803 17
imp 12892 89
all 12893
imp 12894 89
= 12803 69
imp 12896 89
all 12897
imp 12898 89
imp 12895 12899
all 12900
spec 347 12525 1980
spec 12901 12528 12902
spec 12891 12789 12903
= 7 594
imp 12905 89
all 12906
imp 12907 89
* 6 601
s 12909
* 12910 1
= 12911 12881
imp 12912 89
all 12913
imp 12914 89
imp 12908 12915
spec 12916 5 1980
mp 593 12917 1980
mp 12877 12904 12918
mp 12773 12873 12919
intro 12920
intro 12921
gen 12922
gen 12923
mp 12606 12769 12924
intro 12925
mp 12609 12615 12926
intro 12927
mp 12577 1980 12928
intro 12929
gen 12930
mp 12536 12559 12931
intro 12932
dne 12933
intro 12934
intro 12935
intro 12936
gen 12937
gen 12938
gen 12939
gen 12940
mp 634 12523 12941
intro 12942
mp 542 1980 1980
intro 12944
intro 12945
mp 550 1980 12946
intro 12947
dne 12948
mp 542 1980 12949
mp 548 1980 1980
intro 12951
intro 12952
mp 550 1980 12953
intro 12954
dne 12955
+ 594 17
= 12957 12560
imp 12958 89
all 12959
imp 12960 89
= 11778 17
imp 12962 89
all 12963
+ 601 122
+ 11227 137
= 12965 12966
imp 12967 89
all 12968
imp 12969 89
* 8 11195
+ 12971 122
= 12957 12972
spec 12968 8 1980
* 18 11222
+ 12975 137
= 8205 12976
* 5 11195
+ 12978 122
= 1 601
refl 594
law 12981
subst 12980 594 12979 1980 12982
* 17 11222
+ 12984 137
+ 12985 1
= 12986 12976
* 11222 5
= 1 12988
refl 11778
law 12990
subst 12989 11778 17 1980 12991
subst 1901 17 11778 12992 4982
+ 12985 12988
= 12994 1
* 1 7369
* 5 7369
+ 278 122
+ 12997 12998
+ 5 12999
+ 3777 13000
+ 12996 13001
+ 1 13002
= 1 12976
= 12976 1
+ 12997 278
+ 5 13006
+ 3777 13007
+ 12996 13008
+ 1 13009
+ 13010 122
* 277 594
* 5 13012
* 17 13012
+ 13014 8665
+ 17 13015
+ 932 13016
+ 13013 13017
+ 5 13018
+ 13019 137
= 13020 1
+ 13009 122
+ 1 13022
+ 13018 137
+ 5 13024
= 13025 8
= 13024 1
+ 13008 122
+ 12996 13028
+ 13017 137
+ 13013 13030
+ 13013 1
= 13031 13032
= 13030 1
+ 13007 122
+ 3777 13035
+ 13016 137
+ 932 13037
+ 932 1
= 13038 13039
= 13037 1
+ 13006 122
+ 5 13042
+ 13015 137
+ 17 13044
= 13045 25
+ 13015 1
+ 8665 1
+ 13014 13048
= 13047 13049
* 594 601
* 122 13051
+ 13052 5
+ 13053 1
+ 13052 8
= 13054 13055
all 13056
spec 23 12997 1980
spec 13057 278 13058
spec 13050 122 13059
refl 13043
law 13061
subst 13046 13042 12999 13060 13062
+ 13016 1
+ 17 13047
= 13064 13065
+ 122 8
= 169 13067
all 13068
spec 23 5 1980
spec 13069 13006 13070
spec 13066 122 13071
subst 13041 13043 13000 13063 13072
refl 13036
law 13074
subst 13040 13035 13000 13073 13075
+ 13017 1
+ 932 13064
= 13077 13078
+ 6864 5
+ 13080 1
+ 6864 8
= 13081 13082
all 13083
spec 23 3777 1980
spec 13084 13007 13085
spec 13079 122 13086
subst 13034 13036 13001 13076 13087
refl 13029
law 13089
subst 13033 13028 13001 13088 13090
+ 13018 1
+ 13013 13077
= 13092 13093
* 17 13051
+ 13095 5
+ 13096 1
+ 13095 8
= 13097 13098
all 13099
spec 23 12996 1980
spec 13100 13008 13101
spec 13094 122 13102
subst 13027 13029 13002 13091 13103
refl 13023
law 13105
subst 13026 13022 13002 13104 13106
+ 13019 1
+ 5 13092
= 13108 13109
spec 23 1 1980
spec 22 13009 13111
spec 13110 122 13112
subst 13021 13023 13003 13107 13113
= 12976 4326
= 12975 1
+ 7369 277
+ 51 13117
* 13 13118
+ 5 17
+ 13012 594
+ 51 13121
* 13120 13122
= 13123 1
+ 12996 3777
+ 1 13125
+ 13126 13007
+ 13013 932
+ 5 13128
+ 13129 13016
= 13130 1
+ 13125 13007
+ 1 13132
+ 13128 13016
+ 5 13134
= 13135 8
+ 13128 1
+ 13013 13039
= 13137 13138
spec 13100 3777 13101
spec 13139 13007 13140
refl 13133
law 13142
subst 13136 13132 13009 13141 13143
+ 13129 1
+ 5 13137
= 13145 13146
spec 22 13125 13111
spec 13147 13007 13148
subst 13131 13133 13010 13144 13149
* 1 13118
* 5 13118
+ 13151 13152
* 5 13122
* 17 13122
+ 13154 13155
= 13156 1
+ 13126 13152
+ 13129 13155
= 13159 13145
= 13155 1
* 5 51
* 5 13117
+ 13162 13163
* 17 51
* 17 13121
+ 13165 13166
= 13167 1
+ 5 13163
+ 17 13166
= 13170 25
+ 13012 1
* 17 13172
+ 13014 70
= 13173 13174
* 122 8
+ 158 336
= 13176 13177
all 13178
spec 74 5 1980
spec 13179 7369 13180
spec 13175 277 13181
refl 13169
law 13183
subst 13171 13163 13006 13182 13184
+ 1 13166
= 13167 13186
refl 13164
law 13188
subst 13187 13162 5 7939 13189
subst 13168 13169 13007 13185 13190
* 17 314
+ 13165 70
= 13192 13193
spec 13179 51 13180
spec 13194 13117 13195
subst 13161 13164 13007 13191 13196
refl 13158
law 13198
subst 13160 13152 13007 13197 13199
+ 1 13155
= 13156 13201
= 13154 1
* 1 13117
+ 52 13204
* 5 13121
+ 13162 13206
= 13207 1
+ 1 13204
+ 5 13206
= 13210 8
* 5 13172
+ 13013 59
= 13212 13213
spec 74 1 1980
spec 73 7369 13215
spec 13214 277 13216
refl 13209
law 13218
subst 13211 13204 13125 13217 13219
+ 1 13206
= 13207 13221
refl 13205
law 13223
subst 13222 52 1 4971 13224
subst 13208 13209 13126 13220 13225
* 5 314
+ 13162 59
= 13227 13228
spec 73 51 13215
spec 13229 13117 13230
subst 13203 13205 13126 13226 13231
refl 13153
law 13233
subst 13202 13151 13126 13232 13234
subst 13157 13158 13127 13200 13235
* 13120 1
+ 59 70
= 13237 13238
spec 80 1 1980
spec 79 5 13240
spec 13239 13118 13241
subst 13124 13153 13127 13236 13242
subst 13124 13127 13010 13150 13243
* 13 11195
* 13120 11222
= 13246 13237
= 11222 1
+ 13117 51
+ 13121 51
= 13250 1
+ 51 277
+ 7369 13252
+ 13012 314
+ 51 13172
= 13254 13255
+ 13051 8
+ 13051 1
+ 5 13258
= 13257 13259
all 13260
spec 34 7369 1980
spec 13261 51 13262
spec 13256 277 13263
+ 7369 8243
+ 594 51
+ 13012 13266
= 13267 13172
+ 1 594
= 1498 13269
spec 15 277 1980
spec 13270 51 13271
refl 13265
law 13273
subst 13268 8243 13252 13272 13274
+ 13121 1
+ 13012 1498
= 13276 13277
+ 13051 5
+ 13279 1
= 13280 13257
all 13281
spec 23 7369 1980
spec 13282 277 13283
spec 13278 51 13284
subst 13251 13265 13253 13275 13285
subst 13251 13253 13118 13264 13286
s 13117
= 1 13250
+ 13117 0
s 13290
+ 13121 0
s 13292
= 13293 203
add0 13117
law 13295
refl 13291
law 13297
subst 13294 13290 13117 13296 13298
addS 13117 0
law 13300
subst 13251 13291 13288 13299 13301
refl 13249
law 13303
subst 13289 13249 13288 13302 13304
= 11222 203
= 11221 1
* 4294 277
* 13252 594
= 13309 1
+ 277 7369
spec 13270 7369 13271
+ 12645 7369
* 51 594
+ 13314 13012
+ 1 13012
= 13315 13316
spec 56 277 1980
refl 13313
law 13319
subst 13317 12645 277 13318 13320
* 13252 1
+ 55 1278
= 13322 13323
spec 4318 137 4319
spec 13324 277 13325
subst 13310 13313 13311 13321 13326
subst 13310 13311 13117 13312 13327
= 11221 3202
= 645 1
= 1 8243
= 8243 1
= 7864 203
add0 137
law 13334
refl 4336
law 13336
subst 13333 4335 137 13335 13337
addS 137 0
law 13339
subst 13332 4336 643 13338 13340
refl 4330
law 13342
subst 13331 4330 643 13341 13343
subst 13330 4330 4294 8246 13344
refl 11194
law 13346
subst 13329 643 4294 13345 13347
subst 13307 13308 13117 13328 13348
refl 11195
law 13350
subst 13306 11194 13117 13349 13351
subst 13248 13288 13249 13305 13352
subst 13248 13249 13118 13287 13353
refl 13245
law 13355
subst 13247 11195 13118 13354 13356
= 12975 11227
spec 3644 1 3645
refl 12971
law 13360
subst 13358 8 13 13359 13361
subst 13116 13245 13119 13357 13362
subst 13116 13119 13010 13244 13363
refl 12972
law 13365
subst 13115 12971 13010 13364 13366
subst 13005 13011 13003 13114 13367
subst 13004 12972 13003 13368 13366
+ 13000 13126
+ 8665 137
+ 13014 13371
+ 17 13372
+ 13373 13129
= 13374 1
+ 3777 12999
+ 12996 13376
+ 1 13377
+ 5 13378
+ 932 13372
+ 13013 13380
+ 5 13381
+ 17 13382
= 13383 1
+ 5 13377
+ 1 13385
+ 17 13381
+ 5 13387
= 13388 8
= 13387 1
+ 5 13376
+ 12996 13391
+ 17 13380
+ 13013 13393
= 13394 13032
+ 17 13039
+ 932 25
= 13396 13397
+ 5 123
= 13067 13399
all 13400
spec 34 5 1980
spec 13401 3777 13402
spec 13398 12999 13403
refl 13392
law 13405
subst 13395 13391 13001 13404 13406
+ 17 13032
+ 13013 25
= 13408 13409
spec 13401 12996 13402
spec 13410 13376 13411
subst 13390 13392 13002 13407 13412
refl 13386
law 13414
subst 13389 13385 13002 13413 13415
spec 13401 1 13402
spec 32 13377 13417
subst 13384 13386 13003 13416 13418
+ 12999 13126
+ 5 13420
+ 13372 13129
+ 17 13422
= 13423 25
= 13422 1
+ 3777 12998
+ 12996 13426
+ 1 13427
+ 12997 13428
+ 932 13371
+ 13013 13430
+ 5 13431
+ 13014 13432
= 13433 1
+ 12997 13427
+ 1 13435
+ 13014 13431
+ 5 13437
= 13438 8
= 13437 1
+ 12997 13426
+ 12996 13441
+ 13014 13430
+ 13013 13443
= 13444 13032
+ 13014 13039
+ 13014 1
+ 932 13447
= 13446 13448
+ 13052 1
+ 5 13450
= 13055 13451
all 13452
spec 34 12997 1980
spec 13453 3777 13454
spec 13449 12998 13455
refl 13442
law 13457
subst 13445 13441 13376 13456 13458
+ 13014 13032
+ 13013 13447
= 13460 13461
spec 13453 12996 13454
spec 13462 13426 13463
subst 13440 13442 13377 13459 13464
refl 13436
law 13466
subst 13439 13435 13377 13465 13467
+ 13014 8
+ 5 13447
= 13469 13470
spec 13453 1 13454
spec 13471 13427 13472
subst 13434 13436 13378 13468 13473
+ 12998 13126
+ 12997 13475
+ 13371 13129
+ 13014 13477
= 13478 13447
= 13477 1
+ 3777 122
+ 12996 13481
+ 1 13482
+ 278 13483
+ 932 137
+ 13013 13485
+ 5 13486
+ 8665 13487
= 13488 1
+ 278 13482
+ 1 13490
+ 8665 13486
+ 5 13492
= 13493 8
= 13492 1
+ 278 13481
+ 12996 13496
+ 8665 13485
+ 13013 13498
= 13499 13032
+ 8665 13039
+ 932 13048
= 13501 13502
+ 9446 8
+ 9446 1
+ 5 13505
= 13504 13506
all 13507
spec 34 278 1980
spec 13508 3777 13509
spec 13503 122 13510
refl 13497
law 13512
subst 13500 13496 13426 13511 13513
+ 8665 13032
+ 13013 13048
= 13515 13516
spec 13508 12996 13509
spec 13517 13481 13518
subst 13495 13497 13427 13514 13519
refl 13491
law 13521
subst 13494 13490 13427 13520 13522
+ 8665 8
+ 5 13048
= 13524 13525
spec 13508 1 13509
spec 13526 13482 13527
subst 13489 13491 13428 13523 13528
+ 122 13126
+ 278 13530
+ 137 13129
+ 8665 13532
= 13533 13048
= 13532 1
+ 122 13125
+ 1 13536
+ 137 13128
+ 5 13538
= 13539 8
= 13538 1
+ 122 3777
+ 12996 13542
+ 137 932
+ 13013 13544
= 13545 13032
spec 4327 3777 4328
refl 13543
law 13548
subst 13546 13542 13481 13547 13549
+ 137 13032
+ 13013 138
= 13551 13552
+ 277 8
+ 5 1339
= 13554 13555
all 13556
spec 34 122 1980
spec 13557 12996 13558
spec 13553 3777 13559
subst 13541 13543 13482 13550 13560
refl 13537
law 13562
subst 13540 13536 13482 13561 13563
spec 13557 1 13558
spec 8237 13125 13565
subst 13535 13537 13483 13564 13566
refl 13531
law 13568
subst 13534 13530 13483 13567 13569
+ 13371 1
+ 8665 138
= 13571 13572
+ 9446 5
+ 13574 1
= 13575 13504
all 13576
spec 23 278 1980
spec 13577 122 13578
spec 13573 13126 13579
subst 13480 13531 13484 13570 13580
subst 13480 13484 13428 13529 13581
refl 13476
law 13583
subst 13479 13475 13428 13582 13584
+ 13372 1
+ 13014 13571
= 13586 13587
spec 13057 12998 13058
spec 13588 13126 13589
subst 13425 13476 13429 13585 13590
subst 13425 13429 13378 13474 13591
refl 13421
law 13593
subst 13424 13420 13378 13592 13594
+ 13373 1
+ 17 13586
= 13596 13597
spec 13069 12999 13070
spec 13598 13126 13599
subst 13375 13421 13379 13595 13600
subst 13375 13379 13003 13419 13601
+ 13000 11778
+ 13373 12988
= 13604 13596
= 12988 1
* 13118 1
* 13122 5
= 13608 1
* 13117 1
+ 55 13610
* 13121 5
+ 243 13612
= 13613 1
+ 1 13610
+ 5 13612
= 13616 8
= 13612 1
+ 7410 1278
* 13012 5
+ 13620 2903
= 13621 1
+ 12996 1278
+ 13013 2903
= 13624 13032
= 1549 3202
spec 66 277 1980
spec 13626 1 13627
refl 13623
law 13629
subst 13625 1278 3777 13628 13630
+ 1 2903
= 13621 13632
= 13620 1
* 137 3777
* 277 932
= 13636 1
* 4152 277
* 278 1
* 5 1278
= 13639 13640
spec 85 137 3330
spec 13641 277 13642
* 1423 277
* 2895 594
= 13645 3202
spec 3778 1 3779
refl 13644
law 13648
subst 13646 1423 4152 13647 13649
= 1 13645
spec 9375 1 9376
spec 7396 277 13652
subst 13651 13644 13635 13653 13649
subst 13637 13644 13638 13650 13654
subst 13637 13638 12996 13643 13655
* 277 2903
= 13657 1278
refl 7411
law 13659
subst 13658 1278 3777 13628 13660
* 13012 1
* 277 1549
= 13662 13663
spec 9375 277 9376
spec 13664 1 13665
subst 13634 7411 13635 13661 13666
subst 13634 13635 12996 13656 13667
refl 13619
law 13669
subst 13633 7410 12996 13668 13670
subst 13622 13623 13125 13631 13671
* 13121 1
+ 13662 1549
= 13673 13674
* 13279 1
* 13051 1
+ 13677 59
= 13676 13678
all 13679
spec 80 7369 1980
spec 13680 277 13681
spec 13675 1 13682
subst 13618 13619 13125 13672 13683
refl 13615
law 13685
subst 13617 13610 13125 13684 13686
+ 1 13612
= 13613 13688
refl 13611
law 13690
subst 13689 55 1 2747 13691
subst 13614 13615 13126 13687 13692
* 13122 1
+ 55 13673
= 13694 13695
spec 4318 13117 4319
spec 13696 1 13697
subst 13609 13611 13126 13693 13698
= 12988 64
subst 13700 11195 13118 13354 12991
subst 13606 13607 13126 13699 13701
refl 13603
law 13703
subst 13605 11778 13126 13702 13704
+ 1 12988
= 12994 13706
= 12985 1
= 12985 4326
= 12984 1
= 12984 70
refl 12978
law 13712
subst 13711 11195 13118 13354 13713
subst 13710 13152 13007 13197 13714
refl 12979
law 13716
subst 13709 12978 13007 13715 13717
subst 13708 13035 13000 13073 13718
+ 12979 11778
refl 13720
law 13721
subst 13707 12979 13000 13719 13722
subst 12995 13603 13370 13705 13723
subst 12995 13370 13003 13602 13724
subst 12995 13003 12972 13369 13725
subst 12987 11778 17 12993 13726
subst 12977 12979 594 12983 13727
mp 12973 12974 13728
intro 13729
mp 12970 1980 13730
intro 13731
gen 13732
mp 12964 1980 13733
intro 13734
dne 13735
mp 12961 1980 13736
intro 13737
gen 13738
mp 547 12956 13739
intro 13740
dne 13741
mp 561 12950 13742
intro 13743
intro 13744
intro 13745
gen 13746
gen 13747
gen 13748
gen 13749
gen 13750
mp 571 12943 13751
intro 13752
+ 7359 17
* 748 13754
+ 122 13755
= 13756 1
* 1 4140
* 1 6870
* 122 122
* 17 13760
* 1 13761
+ 17 6870
+ 5 13763
+ 13762 13764
+ 13759 13765
+ 13758 13766
+ 64 13767
* 5 13754
+ 13769 122
* 13770 643
+ 13771 17
= 1 13772
= 13772 1
+ 13762 13763
+ 13759 13775
+ 13758 13776
+ 64 13777
+ 13778 5
* 5 4145
* 137 137
* 122 13781
* 5 13782
+ 122 4754
+ 13783 13784
+ 7366 13785
+ 13780 13786
+ 3305 13787
+ 13788 17
= 13789 1
+ 13777 5
+ 64 13791
+ 13787 17
+ 3305 13793
+ 3305 1
= 13794 13795
= 13793 1
+ 13776 5
+ 13758 13798
+ 13786 17
+ 13780 13800
+ 13780 1
= 13801 13802
= 13800 1
+ 13775 5
+ 13759 13805
+ 13785 17
+ 7366 13807
+ 7366 1
= 13808 13809
= 13807 1
+ 13763 5
+ 13762 13812
+ 13784 17
+ 13783 13814
+ 13783 1
= 13815 13816
= 13814 1
+ 5 6870
+ 17 13819
+ 122 25
+ 17 123
= 13821 13822
spec 8238 5 8239
spec 13823 6870 13824
+ 6870 5
+ 17 13826
+ 4754 17
+ 122 13828
= 13829 123
+ 4754 1
+ 1 4754
= 13831 13832
spec 15 6870 1980
spec 13833 5 13834
refl 13827
law 13836
subst 13830 13826 13819 13835 13837
+ 13784 1
+ 122 13831
= 13839 13840
spec 8256 6870 8257
spec 13841 5 13842
subst 13818 13827 13820 13838 13843
subst 13818 13820 13764 13825 13844
refl 13813
law 13846
subst 13817 13812 13764 13845 13847
+ 13785 1
+ 13783 13839
= 13849 13850
* 277 277
* 137 13852
* 17 13853
+ 13854 5
+ 13855 1
+ 13854 8
= 13856 13857
all 13858
spec 23 13762 1980
spec 13859 13763 13860
spec 13851 5 13861
subst 13811 13813 13765 13848 13862
refl 13806
law 13864
subst 13810 13805 13765 13863 13865
+ 13786 1
+ 7366 13849
= 13867 13868
* 17 7369
+ 13870 5
+ 13871 1
+ 13870 8
= 13872 13873
all 13874
spec 23 13759 1980
spec 13875 13775 13876
spec 13869 5 13877
subst 13804 13806 13766 13866 13878
refl 13799
law 13880
subst 13803 13798 13766 13879 13881
+ 13787 1
+ 13780 13867
= 13883 13884
* 17 879
+ 13886 5
+ 13887 1
+ 13886 8
= 13888 13889
all 13890
spec 23 13758 1980
spec 13891 13776 13892
spec 13885 5 13893
subst 13797 13799 13767 13882 13894
refl 13792
law 13896
subst 13796 13791 13767 13895 13897
+ 13788 1
+ 3305 13883
= 13899 13900
+ 13826 1
+ 6870 8
= 13902 13903
all 13904
spec 23 64 1980
spec 13905 13777 13906
spec 13901 5 13907
subst 13790 13792 13768 13898 13908
= 13772 42
= 13771 1
+ 13759 17
+ 64 13912
* 13913 4292
+ 7366 122
+ 3305 13915
* 13916 4294
= 13917 1
+ 64 13758
+ 13919 13776
+ 3305 13780
+ 13921 1
+ 3305 13802
= 13922 13923
spec 13905 13758 13906
spec 13924 13776 13925
* 64 4292
* 13912 4292
+ 13927 13928
* 3305 4294
* 13915 4294
+ 13930 13931
= 13932 1
+ 13919 13928
+ 13921 13931
= 13935 13922
= 13931 1
+ 13759 13762
+ 13938 13763
+ 7366 13783
+ 13940 1
+ 7366 13816
= 13941 13942
spec 13875 13762 13876
spec 13943 13763 13944
* 13759 4292
* 17 4292
+ 13946 13947
* 7366 4294
* 122 4294
+ 13949 13950
= 13951 1
+ 13938 13947
+ 13940 13950
= 13954 13941
= 13950 1
+ 13165 6870
* 122 51
+ 13958 4754
= 13959 13832
spec 53 17 1980
refl 13957
law 13962
subst 13960 13165 17 13961 13963
* 122 314
+ 13958 336
= 13965 13966
* 137 8
+ 2856 1423
= 13968 13969
all 13970
spec 74 17 1980
spec 13971 51 13972
spec 13967 122 13973
subst 13956 13957 13763 13964 13974
refl 13953
law 13976
subst 13955 13947 13763 13975 13977
+ 1 13950
= 13951 13979
= 13949 1
* 13759 51
* 13759 122
+ 13982 13983
* 7366 51
* 7366 137
+ 13985 13986
= 13987 1
+ 13759 13983
+ 7366 13986
= 13990 13809
= 13986 1
* 6870 122
* 1 13993
* 4754 137
* 5 13995
= 13996 59
* 4754 1
* 122 1423
= 13998 13999
all 8128
spec 86 17 1980
spec 14001 122 14002
spec 14000 122 14003
refl 13994
law 14005
subst 13997 13993 13761 14004 14006
* 7366 1
* 5 13998
= 14008 14009
spec 85 6870 3330
spec 14010 122 14011
subst 13992 13994 13762 14007 14012
refl 13989
law 14014
subst 13991 13983 13762 14013 14015
+ 1 13986
= 13987 14017
spec 53 13759 1980
refl 13984
law 14020
subst 14018 13982 13759 14019 14021
subst 13988 13989 13938 14016 14022
* 7366 314
+ 13985 14008
= 14024 14025
* 13870 8
* 13870 5
* 13870 1
+ 14028 14029
= 14027 14030
all 14031
spec 74 13759 1980
spec 14032 51 14033
spec 14026 122 14034
subst 13981 13984 13938 14023 14035
refl 13948
law 14037
subst 13980 13946 13938 14036 14038
subst 13952 13953 13939 13978 14039
* 13915 1
+ 14008 336
= 14041 14042
* 13871 1
+ 14029 59
= 14044 14045
all 14046
spec 80 13759 1980
spec 14047 17 14048
spec 14043 4292 14049
subst 13937 13948 13939 14040 14050
subst 13937 13939 13776 13945 14051
refl 13934
law 14053
subst 13936 13928 13776 14052 14054
+ 1 13931
= 13932 14056
= 13930 1
* 64 51
* 64 122
+ 14059 14060
* 3305 51
* 3305 137
+ 14062 14063
= 14064 1
+ 64 14060
+ 3305 14063
= 14067 13795
* 3305 1
* 5 70
= 14069 14070
spec 85 5 3330
spec 14071 122 14072
refl 14066
law 14074
subst 14068 14060 13758 14073 14075
+ 1 14063
= 14064 14077
spec 53 64 1980
refl 14061
law 14080
subst 14078 14059 64 14079 14081
subst 14065 14066 13919 14076 14082
* 3305 314
+ 14062 14069
= 14084 14085
* 6870 8
* 6870 5
* 6870 1
+ 14088 14089
= 14087 14090
all 14091
spec 74 64 1980
spec 14092 51 14093
spec 14086 122 14094
subst 14058 14061 13919 14083 14095
refl 13929
law 14097
subst 14057 13927 13919 14096 14098
subst 13933 13934 13920 14055 14099
* 13916 1
+ 14069 14041
= 14101 14102
* 13826 1
+ 14089 59
= 14104 14105
all 14106
spec 80 64 1980
spec 14107 13912 14108
spec 14103 4292 14109
subst 13918 13929 13920 14100 14110
subst 13918 13920 13778 13926 14111
* 13913 381
* 13916 643
= 14114 14101
refl 14113
law 14116
subst 14115 381 4292 4349 14117
* 1 643
= 13771 14119
= 13770 1
+ 64 13759
+ 14122 17
+ 3305 7366
+ 14124 1
+ 3305 13809
= 14125 14126
spec 13905 13759 13906
spec 14127 17 14128
= 13770 8205
= 13769 1
* 1 13819
* 5 25
+ 3305 59
= 14133 14134
spec 73 5 13215
spec 14135 6870 14136
= 13769 59
= 13754 1
= 13754 42
spec 4153 17 4154
refl 527
law 14142
subst 14140 431 6870 14141 14143
subst 14139 13826 13819 13835 14144
refl 530
law 14146
subst 14138 527 13819 14145 14147
subst 14131 14132 14122 14137 14148
refl 531
law 14150
subst 14130 530 14122 14149 14151
subst 14121 14123 13913 14129 14152
refl 532
law 14154
subst 14120 531 13913 14153 14155
subst 13911 14113 13914 14118 14156
subst 13911 13914 13778 14112 14157
refl 533
law 14159
subst 13910 532 13778 14158 14160
subst 13774 13779 13768 13909 14161
subst 13773 533 13768 14162 14160
+ 13762 13819
+ 13759 14164
+ 13758 14165
+ 64 14166
+ 17 14167
+ 17 4754
+ 13783 14169
+ 7366 14170
+ 13780 14171
+ 3305 14172
+ 122 14173
= 14174 1
+ 17 14166
+ 64 14176
+ 122 14172
+ 3305 14178
= 14179 13795
= 14178 1
+ 17 14165
+ 13758 14182
+ 122 14171
+ 13780 14184
= 14185 13802
= 14184 1
+ 17 14164
+ 13759 14188
+ 122 14170
+ 7366 14190
= 14191 13809
= 14190 1
+ 13762 13820
+ 122 14169
+ 13783 14195
= 14196 13816
refl 14194
law 14198
subst 14197 13820 13764 13825 14199
+ 122 13816
+ 13783 123
= 14201 14202
spec 8238 13762 8239
spec 14203 13819 14204
subst 14193 14194 13765 14200 14205
refl 14189
law 14207
subst 14192 14188 13765 14206 14208
+ 122 13809
+ 7366 123
= 14210 14211
spec 8238 13759 8239
spec 14212 14164 14213
subst 14187 14189 13766 14209 14214
refl 14183
law 14216
subst 14186 14182 13766 14215 14217
+ 122 13802
+ 13780 123
= 14219 14220
spec 8238 13758 8239
spec 14221 14165 14222
subst 14181 14183 13767 14218 14223
refl 14177
law 14225
subst 14180 14176 13767 14224 14226
+ 122 13795
+ 3305 123
= 14228 14229
spec 8238 64 8239
spec 14230 14166 14231
subst 14175 14177 13768 14227 14232
= 13756 123
= 13755 1
+ 1 1053
+ 51 14236
* 14237 13819
+ 5 3620
+ 51 14239
* 14240 14169
= 14241 1
+ 13758 13938
+ 64 14243
+ 13819 14244
+ 13780 13940
+ 3305 14246
+ 14169 14247
= 14248 1
+ 13762 6870
+ 13759 14250
+ 13758 14251
+ 64 14252
+ 5 14253
+ 13783 4754
+ 7366 14255
+ 13780 14256
+ 3305 14257
+ 17 14258
= 14259 1
+ 5 14252
+ 64 14261
+ 17 14257
+ 3305 14263
= 14264 13795
= 14263 1
+ 5 14251
+ 13758 14267
+ 17 14256
+ 13780 14269
= 14270 13802
= 14269 1
+ 5 14250
+ 13759 14273
+ 17 14255
+ 7366 14275
= 14276 13809
+ 17 13816
+ 13783 25
= 14278 14279
spec 13401 13762 13402
spec 14280 6870 14281
refl 14274
law 14283
subst 14277 14273 14164 14282 14284
+ 17 13809
+ 7366 25
= 14286 14287
spec 13401 13759 13402
spec 14288 14250 14289
subst 14272 14274 14165 14285 14290
refl 14268
law 14292
subst 14271 14267 14165 14291 14293
+ 17 13802
+ 13780 25
= 14295 14296
spec 13401 13758 13402
spec 14297 14251 14298
subst 14266 14268 14166 14294 14299
refl 14262
law 14301
subst 14265 14261 14166 14300 14302
+ 17 13795
+ 3305 25
= 14304 14305
spec 13401 64 13402
spec 14306 14252 14307
subst 14260 14262 14167 14303 14308
+ 6870 14244
+ 5 14310
+ 4754 14247
+ 17 14312
= 14313 25
= 14312 1
+ 6870 14243
+ 64 14316
+ 4754 14246
+ 3305 14318
= 14319 13795
= 14318 1
+ 6870 13938
+ 13758 14322
+ 4754 13940
+ 13780 14324
= 14325 13802
= 14324 1
+ 6870 13762
+ 13759 14328
+ 4754 13783
+ 7366 14330
= 14331 13809
spec 13833 13762 13834
refl 14329
law 14334
subst 14332 14328 14250 14333 14335
+ 4754 13809
+ 7366 13831
= 14337 14338
+ 7369 8
+ 7369 1
+ 5 14341
= 14340 14342
all 14343
spec 34 6870 1980
spec 14344 13759 14345
spec 14339 13762 14346
subst 14327 14329 14251 14336 14347
refl 14323
law 14349
subst 14326 14322 14251 14348 14350
+ 4754 13802
+ 13780 13831
= 14352 14353
spec 14344 13758 14345
spec 14354 13938 14355
subst 14321 14323 14252 14351 14356
refl 14317
law 14358
subst 14320 14316 14252 14357 14359
+ 4754 13795
+ 3305 13831
= 14361 14362
spec 14344 64 14345
spec 14363 14243 14364
subst 14315 14317 14253 14360 14365
refl 14311
law 14367
subst 14314 14310 14253 14366 14368
+ 14169 1
+ 17 13831
= 14370 14371
spec 13069 6870 13070
spec 14372 14244 14373
subst 14249 14311 14254 14369 14374
subst 14249 14254 14167 14309 14375
* 51 13819
* 14236 13819
+ 14377 14378
* 51 14169
* 14239 14169
+ 14380 14381
= 14382 1
+ 13819 14378
+ 14169 14381
= 14385 14370
= 14381 1
+ 13758 13762
+ 14122 14388
+ 13780 13783
+ 14124 14390
= 14391 1
+ 13759 14388
+ 64 14393
+ 7366 14390
+ 3305 14395
= 14396 13795
+ 7366 13802
+ 13780 13809
= 14398 14399
+ 13870 1
+ 5 14401
= 13873 14402
all 14403
spec 34 13759 1980
spec 14404 13758 14405
spec 14400 13762 14406
refl 14394
law 14408
subst 14397 14393 14243 14407 14409
spec 14127 14388 14128
subst 14392 14394 14244 14410 14411
* 1053 13819
+ 14132 14413
* 5 14169
* 3620 14169
+ 14415 14416
= 14417 1
+ 14122 14413
+ 14124 14416
= 14420 14125
= 14416 1
* 1053 5
* 1053 6870
+ 14423 14424
* 3620 17
* 3620 4754
+ 14426 14427
= 14428 1
+ 13758 14424
+ 13780 14427
= 14431 13802
= 14427 1
* 122 6870
* 1 14434
* 137 4754
* 5 14436
= 14437 59
= 14436 1
* 431 122
* 7359 137
= 14441 4152
refl 14440
law 14443
subst 14442 431 6870 14141 14444
= 1 14441
* 7359 1
* 137 336
= 14447 14448
spec 7397 17 7398
spec 14449 122 14450
subst 14446 14440 14434 14451 14444
subst 14439 14440 13993 14445 14452
subst 14439 13993 13761 14004 14453
refl 14435
law 14455
subst 14438 14434 13761 14454 14456
spec 8117 6870 8118
subst 14433 14435 13762 14457 14458
refl 14430
law 14460
subst 14432 14424 13762 14459 14461
+ 1 14427
= 14428 14463
= 14426 1
* 1 158
* 5 156
= 14467 59
refl 14466
law 14469
subst 14468 158 4140 4155 14470
spec 8117 5 8118
subst 14465 14466 13758 14471 14472
refl 14425
law 14474
subst 14464 14423 13758 14473 14475
subst 14429 14430 14388 14462 14476
* 3620 25
+ 14426 8115
= 14478 14479
* 3587 8
* 3587 5
* 3587 1
+ 14482 14483
= 14481 14484
all 14485
spec 74 1053 1980
spec 14486 5 14487
spec 14480 6870 14488
subst 14422 14425 14388 14477 14489
refl 14419
law 14491
subst 14421 14413 14388 14490 14492
+ 1 14416
= 14417 14494
refl 14414
law 14496
subst 14495 14132 14122 14137 14497
subst 14418 14419 14389 14493 14498
* 14239 1
+ 59 8115
= 14500 14501
spec 79 1053 13240
spec 14502 13819 14503
subst 14387 14414 14389 14499 14504
subst 14387 14389 14244 14412 14505
refl 14384
law 14507
subst 14386 14378 14244 14506 14508
+ 1 14381
= 14382 14510
= 14380 1
* 51 6870
+ 243 14513
* 51 4754
+ 2800 14515
= 14516 1
+ 5 14513
+ 17 14515
= 14519 25
spec 56 6870 1980
refl 14518
law 14522
subst 14520 14513 6870 14521 14523
+ 1 14515
= 14516 14525
refl 14514
law 14527
subst 14526 243 5 3665 14528
subst 14517 14518 13819 14524 14529
* 51 25
+ 2800 55
= 14531 14532
* 51 8
+ 243 55
= 14534 14535
all 14536
spec 74 51 1980
spec 14537 5 14538
spec 14533 6870 14539
subst 14512 14514 13819 14530 14540
refl 14379
law 14542
subst 14511 14377 13819 14541 14543
subst 14383 14384 14245 14509 14544
* 14240 1
+ 55 14500
= 14546 14547
spec 4318 14236 4319
spec 14548 13819 14549
subst 14242 14379 14245 14545 14550
subst 14242 14245 14167 14376 14551
* 14237 527
* 14240 13754
= 14554 14546
refl 14553
law 14556
subst 14555 527 13819 14145 14557
* 1 13754
= 13755 14559
= 748 1
+ 14236 51
+ 14239 51
= 14563 1
+ 51 1053
+ 1 14565
+ 5 314
+ 51 8
= 14567 14568
spec 34 1 1980
spec 33 51 14570
spec 14569 1053 14571
+ 1053 51
+ 1 14573
+ 3620 51
+ 5 14575
= 14576 8
+ 3620 1
+ 1 3620
= 14578 14579
spec 15 1053 1980
spec 14580 51 14581
refl 14574
law 14583
subst 14577 14573 14565 14582 14584
+ 14239 1
+ 5 14578
= 14586 14587
spec 22 1053 13111
spec 14588 51 14589
subst 14564 14574 14566 14585 14590
subst 14564 14566 14237 14572 14591
s 14236
= 1 14563
+ 14236 0
s 14595
+ 14239 0
s 14597
= 14598 203
add0 14236
law 14600
refl 14596
law 14602
subst 14599 14595 14236 14601 14603
addS 14236 0
law 14605
subst 14564 14596 14593 14604 14606
refl 14562
law 14608
subst 14594 14562 14593 14607 14609
= 748 203
= 650 1
* 4292 1
* 4294 5
= 14614 1
+ 55 336
+ 243 2856
= 14617 1
+ 1 336
+ 5 2856
= 14620 8
refl 14619
law 14622
subst 14621 336 1053 8121 14623
+ 1 2856
= 14617 14625
refl 14616
law 14627
subst 14626 55 1 2747 14628
subst 14618 14619 14236 14624 14629
spec 4314 1 4320
subst 14615 14616 14236 14630 14631
= 650 64
refl 386
law 14634
subst 14633 381 4292 4349 14635
subst 14612 14613 14236 14632 14636
refl 526
law 14638
subst 14611 386 14236 14637 14639
subst 14561 14593 14562 14610 14640
subst 14561 14562 14237 14592 14641
refl 528
law 14643
subst 14560 526 14237 14642 14644
subst 14235 14553 14238 14558 14645
subst 14235 14238 14167 14552 14646
refl 529
law 14648
subst 14234 528 14167 14647 14649
subst 13757 14168 13768 14233 14650
subst 13757 13768 533 14163 14651
gen 14652
gen 14653
gen 14654
gen 14655
mp 538 13753 14656
intro 14657
imp 505 12532
all 14659
imp 14660 89
all 14661
imp 14662 89
imp 214 14663
all 14664
spec 14664 1 1980
mp 102 14666 2963
intro 14667
imp 385 12532
all 14669
imp 14670 89
all 14671
imp 14672 89
imp 461 14673
imp 14664 14674
all 14675
imp 2618 516
all 14677
imp 14678 89
all 14679
imp 14680 89
imp 107 14681
ind 14664
* 6 122
s 14684
* 14685 1
* 263 0
s 14687
= 14686 14688
imp 14689 89
all 14690
imp 14691 89
imp 2618 14692
all 14693
spec 14679 0 1980
mp 14694 14695 2646
intro 14696
intro 14697
mp 14682 14683 14698
spec 11737 5 11738
mp 112 14700 11740
mp 461 14701 1980
mp 214 1980 14702
= 7 643
imp 14704 89
all 14705
imp 14706 89
* 11222 17
s 14708
= 12542 14709
imp 14710 89
all 14711
imp 14712 89
imp 14707 14713
all 14714
imp 14715 89
all 14716
imp 14717 89
* 466 5
= 14719 12738
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
= 123 122
imp 14726 89
all 14727
imp 14728 89
* 596 5
= 14730 12749
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 3557 14737
imp 12677 14738
imp 11220 14739
imp 1846 14740
imp 10788 5967
imp 327 14742
all 14743
* 767 5
s 12774
= 14745 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 461 14753
imp 11343 14754
imp 14744 14755
imp 3818 14756
all 14757
imp 446 5998
imp 327 14759
all 14760
* 800 5
* 10498 1
s 14763
= 14762 14764
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 461 14771
imp 457 14772
imp 14761 14773
imp 3861 14774
all 14775
all 14776
spec 482 122 1980
spec 14777 17 14778
spec 14758 17 14779
spec 14741 5 14780
mp 442 14781 1980
mp 453 14782 1980
spec 102 17 1980
mp 14729 14783 14784
mp 822 14785 1980
= 7 645
imp 14787 89
all 14788
imp 14789 89
* 12879 17
s 14791
= 12911 14792
imp 14793 89
all 14794
imp 14795 89
imp 14790 14796
all 14797
imp 14798 89
all 14799
imp 14800 89
= 7 871
imp 14802 89
all 14803
imp 14804 89
* 11487 1
* 11518 17
s 14807
= 14806 14808
imp 14809 89
all 14810
imp 14811 89
imp 14805 14812
all 14813
imp 14814 89
all 14815
imp 14816 89
* 137 14792
+ 14818 17
* 12879 14819
s 14820
= 12911 14821
imp 14822 89
all 14823
imp 14824 89
imp 14790 14825
all 14826
* 17 12738
+ 14828 1
spec 14815 14829 1980
* 800 1
= 14831 5
imp 14832 89
all 14833
imp 14834 89
s 12988
* 12591 14836
* 122 14836
+ 14838 5
* 11222 14839
s 14840
= 1 14821
* 12879 1
s 14843
* 137 14844
+ 14845 1
* 12879 14846
s 14847
* 12881 14844
= 14848 14849
* 11518 1
s 14851
* 5 14852
+ 14853 1
* 11518 14854
s 14855
* 11518 5
s 14857
* 14858 14852
= 14856 14859
all 14860
spec 493 11222 1980
spec 14861 122 14862
spec 14850 5 14863
refl 14841
law 14865
subst 14842 14841 14837 14864 14866
imp 3369 89
* 12881 14792
= 12911 14869
imp 14870 89
all 14871
imp 14872 89
* 11518 277
s 14874
= 14831 14875
imp 14876 89
all 14877
imp 14878 89
* 14875 5
= 14831 14880
imp 14881 89
all 14882
imp 14883 89
imp 14879 14884
= 12831 17
imp 14886 89
all 14887
imp 14888 89
= 12831 69
imp 14890 89
all 14891
imp 14892 89
imp 14889 14893
all 14894
* 203 594
s 14896
spec 347 14897 1980
spec 14895 12591 14898
spec 14885 14836 14899
= 14806 14875
imp 14901 89
all 14902
imp 14903 89
imp 12908 14904
spec 14905 1 1980
spec 219 137 12481
spec 350 1 1980
spec 349 137 14908
mp 14790 14909 1980
mp 5948 14907 14910
mp 14868 14911 1980
mp 2930 14906 14912
mp 12915 14900 14913
mp 14873 1980 14914
intro 14915
* 11518 122
s 14917
* 14875 14918
= 14806 14919
imp 14920 89
all 14921
imp 14922 89
subst 1822 1 137 1980 2946
* 871 772
s 14925
* 14926 1
= 14927 5
imp 14928 89
all 14929
imp 14930 89
* 14836 12591
= 1 14869
* 12881 1
* 1 12881
= 14934 14935
spec 66 12591 1980
spec 14936 14836 14937
refl 14837
law 14939
subst 14933 14837 14932 14938 14940
* 10468 1
= 14942 14792
imp 14943 89
all 14944
imp 14945 89
= 14927 14918
imp 14947 89
all 14948
imp 14949 89
* 14918 5
= 14927 14951
imp 14952 89
all 14953
imp 14954 89
imp 14950 14955
* 1291 805
s 14957
* 14958 1
= 14959 17
imp 14960 89
all 14961
imp 14962 89
= 14959 69
imp 14964 89
all 14965
imp 14966 89
imp 14963 14967
all 14968
spec 347 10439 1980
spec 14969 14836 14970
spec 14956 12591 14971
* 10439 17
= 14973 14836
spec 14944 17 1980
mp 14974 14975 1980
intro 14976
mp 14946 14972 14977
subst 14931 14932 14837 14941 14978
subst 14923 137 1 14924 14979
mp 14873 1980 14980
intro 14981
mp 14868 14916 14982
intro 14983
dne 14984
subst 14835 14837 14841 14867 14985
intro 14986
gen 14987
mp 14827 14830 14988
intro 14989
mp 14817 1980 14990
intro 14991
gen 14992
mp 14722 1980 14993
intro 14994
dne 14995
mp 14801 1980 14996
intro 14997
gen 14998
mp 14725 14786 14999
intro 15000
dne 15001
mp 14718 1980 15002
intro 15003
gen 15004
mp 14662 14703 15005
intro 15006
dne 15007
intro 15008
intro 15009
gen 15010
mp 14676 14699 15011
mp 14665 14668 15012
intro 15013
intro 15014
gen 15015
gen 15016
mp 525 14658 15017
intro 15018
* 17 4106
+ 15020 5
* 122 15021
s 15022
= 15023 1
* 17 17
* 5 15025
* 1 15026
+ 1374 3305
+ 15027 15028
+ 51 15029
s 431
* 15031 4106
= 1 15032
= 15032 1
+ 51 3305
+ 51 1374
* 15035 15036
+ 51 6870
* 15038 4141
= 15039 1
+ 15027 3305
+ 15036 15041
* 5 13761
+ 15043 6870
+ 4141 15044
= 15045 1
+ 1374 15041
+ 51 15047
+ 4140 15044
+ 51 15049
= 15050 314
+ 15043 1
+ 4140 15052
+ 4140 1
+ 15043 15054
= 15053 15055
+ 4145 8
+ 5 4146
= 15057 15058
all 15059
spec 34 1374 1980
spec 15060 15027 15061
spec 15056 3305 15062
refl 15048
law 15064
subst 15051 15047 15029 15063 15065
+ 4141 1
+ 51 15054
= 15067 15068
+ 3641 1
= 15070 14568
all 15071
spec 23 51 1980
spec 15072 1374 15073
spec 15069 15041 15074
subst 15046 15048 15030 15066 15075
* 51 15036
* 3305 15036
+ 15077 15078
* 51 4141
* 6870 4141
+ 15080 15081
= 15082 1
+ 15036 15078
+ 4141 15081
= 15085 15067
= 15081 1
+ 3305 15027
+ 6870 1
+ 1 6870
= 15089 15090
spec 15 3305 1980
spec 15091 15027 15092
* 3305 1374
+ 14062 15094
* 6870 51
* 6870 4140
+ 15096 15097
= 15098 1
+ 3305 15094
+ 6870 15097
= 15101 15089
= 15097 1
* 1 15025
* 5 15104
* 5 13760
* 17 15106
= 15107 1
* 64 15025
spec 14071 15025 14072
* 59 15025
* 69 13760
* 1 13760
= 15112 15113
= 70 1374
spec 66 5 1980
spec 15115 1 15116
refl 15111
law 15118
subst 15114 59 64 15117 15119
= 1 15112
spec 7382 1 7383
spec 84 15025 15122
subst 15121 15111 15105 15123 15119
subst 15108 15111 15109 15120 15124
subst 15108 15109 15027 15110 15125
* 17 1374
* 5 15127
* 122 4140
* 17 15129
= 15130 70
= 15129 1
* 1374 17
* 4140 1
* 5 336
= 15134 15135
spec 85 17 3330
spec 15136 17 15137
* 70 17
* 158 122
= 15140 1053
= 336 1053
spec 66 17 1980
spec 15142 1 15143
refl 15139
law 15145
subst 15141 70 1374 15144 15146
= 1 15140
spec 14001 1 14002
spec 7381 17 15149
subst 15148 15139 15127 15150 15146
subst 15132 15139 15133 15147 15151
subst 15132 15133 15104 15138 15152
refl 15128
law 15154
subst 15131 15127 15104 15153 15155
* 17 336
= 14089 15157
spec 7382 17 7383
spec 15158 1374 15159
subst 15103 15128 15105 15156 15160
subst 15103 15105 15027 15126 15161
refl 15100
law 15163
subst 15102 15094 15027 15162 15164
+ 1 15097
= 15098 15166
spec 53 3305 1980
refl 15095
law 15169
subst 15167 14062 3305 15168 15170
subst 15099 15100 15088 15165 15171
* 6870 314
+ 15096 14089
= 15173 15174
* 4754 8
+ 7368 13998
= 15176 15177
all 15178
spec 74 3305 1980
spec 15179 51 15180
spec 15175 1374 15181
subst 15087 15095 15088 15172 15182
subst 15087 15088 15041 15093 15183
refl 15084
law 15185
subst 15086 15078 15041 15184 15186
+ 1 15081
= 15082 15188
= 15080 1
* 51 51
* 51 1374
+ 15191 15192
* 51 4140
+ 15191 15194
= 15195 1
+ 51 15192
+ 51 15194
= 15198 314
spec 56 1374 1980
refl 15197
law 15201
subst 15199 15192 1374 15200 15202
+ 1 15194
= 15195 15204
spec 56 51 1980
refl 15193
law 15207
subst 15205 15191 51 15206 15208
subst 15196 15197 15036 15203 15209
* 51 314
+ 15191 55
= 15211 15212
spec 14537 51 14538
spec 15213 1374 15214
subst 15190 15193 15036 15210 15215
refl 15079
law 15217
subst 15189 15077 15036 15216 15218
subst 15083 15084 15042 15187 15219
* 15038 1
+ 55 14089
= 15221 15222
spec 4318 3305 4319
spec 15223 15036 15224
subst 15040 15079 15042 15220 15225
subst 15040 15042 15030 15076 15226
* 15035 484
* 15038 4106
= 15229 15221
= 4106 1
+ 1374 51
+ 1 4140
= 15054 15233
spec 15 1374 1980
spec 15234 51 15235
s 1374
= 1 4144
= 4144 1
+ 1374 0
s 15240
= 4166 203
add0 1374
law 15243
refl 15241
law 15245
subst 15242 15240 1374 15244 15246
addS 1374 0
law 15248
subst 15239 15241 15237 15247 15249
refl 15232
law 15251
subst 15238 15232 15237 15250 15252
= 4106 203
refl 484
law 15255
subst 15254 70 1374 15144 15256
subst 15231 15237 15232 15253 15257
subst 15231 15232 15036 15236 15258
refl 15228
law 15260
subst 15230 484 15036 15259 15261
* 1 4106
= 15032 15263
= 15031 1
+ 3305 51
spec 15091 51 15092
s 3305
+ 6870 51
= 1 15269
= 15269 1
+ 3305 0
s 15272
+ 6870 0
s 15274
= 15275 203
add0 3305
law 15277
refl 15273
law 15279
subst 15276 15272 3305 15278 15280
addS 3305 0
law 15282
subst 15271 15273 15268 15281 15283
refl 15266
law 15285
subst 15270 15266 15268 15284 15286
= 15031 203
spec 15142 5 15143
refl 489
law 15290
subst 15288 69 3305 15289 15291
subst 15265 15268 15266 15287 15292
subst 15265 15266 15035 15267 15293
refl 490
law 15295
subst 15264 489 15035 15294 15296
subst 15034 15228 15037 15262 15297
subst 15034 15037 15030 15227 15298
subst 15033 490 15030 15299 15296
+ 15029 51
+ 4140 6870
+ 15043 15302
+ 15303 51
= 15304 1
+ 51 15028
+ 15027 15306
+ 15043 314
+ 51 15052
= 15308 15309
* 17 13782
+ 15311 8
+ 15311 1
+ 5 15313
= 15312 15314
all 15315
spec 34 15027 1980
spec 15316 51 15317
spec 15310 15028 15318
+ 15028 51
+ 15027 15320
+ 15302 51
+ 15043 15322
= 15323 15052
= 15322 1
+ 1374 15035
+ 4140 314
= 15327 15068
spec 15060 51 15061
spec 15328 3305 15329
+ 1374 15266
+ 4140 15269
= 15332 15054
refl 15331
law 15334
subst 15333 15266 15035 15267 15335
+ 15302 1
+ 4140 15089
= 15337 15338
+ 4145 5
+ 15340 1
= 15341 15057
all 15342
spec 23 1374 1980
spec 15343 3305 15344
spec 15339 51 15345
subst 15325 15331 15326 15336 15346
subst 15325 15326 15306 15330 15347
refl 15321
law 15349
subst 15324 15320 15306 15348 15350
+ 15303 1
+ 15043 15337
= 15352 15353
+ 15311 5
+ 15355 1
= 15356 15312
all 15357
spec 23 15027 1980
spec 15358 15028 15359
spec 15354 51 15360
subst 15305 15321 15307 15351 15361
subst 15305 15307 15030 15319 15362
s 15029
= 1 15304
+ 15029 0
s 15366
+ 15303 0
s 15368
= 15369 203
add0 15029
law 15371
refl 15367
law 15373
subst 15370 15366 15029 15372 15374
addS 15029 0
law 15376
subst 15305 15367 15364 15375 15377
refl 15301
law 15379
subst 15365 15301 15364 15378 15380
= 15023 203
= 15022 1
* 1 3305
+ 15384 5
+ 1 15385
* 17 15386
* 5 6870
+ 15388 17
+ 5 15389
* 122 15390
= 15391 1
* 17 15385
+ 70 15393
* 122 15389
+ 158 15395
= 15396 1
+ 1374 15393
+ 4140 15395
= 15399 15054
= 15395 1
* 17 15384
+ 15402 69
* 122 15388
+ 15404 431
= 15405 1
+ 15027 69
+ 15043 431
= 15408 15052
refl 15407
law 15410
subst 15409 69 3305 15289 15411
+ 1 431
= 15405 15413
= 15404 1
* 17 3305
* 1 15416
* 5 14434
= 15418 59
= 14434 1
* 3305 17
spec 15158 17 15159
* 69 17
= 14440 1053
refl 15423
law 15425
subst 15424 69 3305 15289 15426
= 1 14440
* 122 70
= 1230 15429
spec 14001 5 14002
spec 15430 17 15431
subst 15428 15423 15416 15432 15426
subst 15420 15423 15421 15427 15433
subst 15420 15421 15026 15422 15434
refl 15417
law 15436
subst 15419 15416 15026 15435 15437
* 1374 3305
spec 15136 3305 15137
* 70 3305
* 158 6870
= 15442 13759
refl 15441
law 15444
subst 15443 70 1374 15144 15445
= 1 15442
spec 7381 3305 15149
subst 15447 15441 15402 15448 15445
subst 15415 15441 15439 15446 15449
subst 15415 15439 15417 15440 15450
subst 15415 15417 15027 15438 15451
refl 15403
law 15453
subst 15414 15402 15027 15452 15454
subst 15406 15407 15041 15412 15455
+ 15388 1
* 122 15457
+ 15404 336
= 15458 15459
spec 13971 15384 13972
spec 15460 5 15461
subst 15401 15403 15041 15456 15462
refl 15398
law 15464
subst 15400 15393 15041 15463 15465
+ 1 15395
= 15396 15467
refl 15394
law 15469
subst 15468 70 1374 15144 15470
subst 15397 15398 15047 15466 15471
spec 13971 1 13972
spec 13178 15385 15473
subst 15392 15394 15047 15472 15474
subst 15392 15047 15029 15063 15475
= 15022 336
= 15021 1
+ 15385 1
+ 15389 5
= 15480 1
+ 15384 13
+ 15388 8
+ 5 15457
= 15483 15484
* 17 4754
+ 15486 8
+ 15486 1
+ 5 15488
= 15487 15489
all 15490
spec 34 15384 1980
spec 15491 1 15492
spec 15485 5 15493
+ 15384 8
+ 15388 18
= 15496 15457
refl 15495
law 15498
subst 15497 8 13 13359 15499
+ 15389 1
+ 15388 25
= 15501 15502
+ 15486 5
+ 15504 1
= 15505 15487
all 15506
spec 23 15384 1980
spec 15507 5 15508
spec 15503 1 15509
subst 15481 15495 15482 15500 15510
subst 15481 15482 15386 15494 15511
= 15021 13
= 15020 1
* 5 15036
* 17 4141
= 15516 1
+ 5 15384
spec 3644 15384 3645
* 5 1374
+ 13162 15520
* 17 4140
+ 13165 15522
= 15523 1
+ 5 15520
+ 17 15522
= 15526 25
= 15522 1
* 64 17
spec 14071 17 14072
* 59 17
* 69 122
= 15532 1053
refl 15531
law 15534
subst 15533 59 64 15117 15535
= 1 15532
spec 84 17 15122
subst 15537 15531 15520 15538 15535
subst 15528 15531 15529 15536 15539
subst 15528 15529 15384 15530 15540
refl 15525
law 15542
subst 15527 15520 15384 15541 15543
+ 1 15522
= 15523 15545
refl 15521
law 15547
subst 15546 13162 5 7939 15548
subst 15524 15525 15518 15544 15549
spec 13194 1374 13195
subst 15517 15521 15518 15550 15551
subst 15517 15518 15385 15519 15552
= 15020 70
refl 485
law 15555
subst 15554 484 15036 15259 15556
subst 15514 15515 15385 15553 15557
refl 486
law 15559
subst 15513 485 15385 15558 15560
subst 15478 15479 15386 15512 15561
refl 487
law 15563
subst 15477 486 15386 15562 15564
subst 15383 15387 15029 15476 15565
refl 488
law 15567
subst 15382 487 15029 15566 15568
subst 15024 15364 15301 15381 15569
subst 15024 15301 15030 15363 15570
subst 15024 15030 490 15300 15571
gen 15572
gen 15573
gen 15574
mp 494 15019 15575
intro 15576
* 9821 5
* 10439 1
s 15579
= 15578 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
= 58 277
imp 15588 89
all 15589
spec 11219 203 1980
spec 318 1 1980
mp 318 15591 15592
= 123 137
imp 15594 89
all 15595
imp 15596 89
imp 717 196
imp 11079 15598
spec 2635 17 2636
spec 15599 122 15600
+ 203 5
= 15602 17
spec 503 5 1980
+ 6 17
= 15605 1
+ 51 13
+ 178 5
= 1 15608
= 15608 1
+ 8178 5
= 15611 1
+ 51 18
= 15613 314
refl 14568
law 15615
subst 15614 8 13 13359 15616
+ 8178 1
+ 51 25
= 15618 15619
spec 15072 5 15073
spec 15620 1 15621
subst 15612 14568 15607 15617 15622
= 15608 13
refl 7
law 15625
subst 15624 6 3641 3672 15626
subst 15610 15070 15607 15623 15627
subst 15609 7 15607 15628 15626
+ 314 5
spec 15072 1 15073
spec 15071 5 15631
= 15605 42
refl 15602
law 15634
subst 15633 203 314 2852 15635
subst 15606 15630 15607 15632 15636
subst 15606 15607 7 15629 15637
subst 15606 7 17 1980 15638
mp 15603 15604 15639
intro 15640
mp 505 15601 15641
mp 15597 15642 1980
mp 3557 15593 15643
* 11365 5
s 14942
= 15645 15646
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
* 9821 1
* 9820 9820
* 9820 15655
s 15656
= 15654 15657
imp 15658 89
all 15659
= 314 9820
imp 15661 89
all 15662
imp 15663 89
spec 429 462 1980
= 314 650
imp 15666 89
all 15667
imp 15668 89
imp 327 15669
imp 12685 15670
spec 334 178 1980
spec 15671 277 15672
mp 12681 15673 12716
mp 3818 15674 1980
mp 15664 15665 15675
* 645 772
s 15677
* 15678 5
s 14927
= 15679 15680
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
* 643 11364
* 4065 15688
+ 15689 5
* 11365 15690
= 15691 15646
imp 15692 89
all 15693
imp 15694 89
* 381 9820
* 4105 15696
+ 15697 1
spec 15685 15698 1980
* 9821 15698
* 10439 15697
s 15701
= 15700 15702
spec 15693 15697 1980
= 15691 1
* 9821 15697
+ 15706 15654
* 11365 15689
+ 15708 15645
= 15709 1
+ 15706 15657
* 11364 11364
* 11364 15712
s 15713
+ 15708 15714
= 15715 1
* 595 15697
s 15717
+ 15706 15718
* 10377 15689
s 15720
+ 15708 15721
= 15722 1
+ 9821 595
* 15724 15697
s 15725
+ 11365 10377
* 15727 15689
s 15728
* 1 15689
s 15730
= 15729 15731
= 1 10468
= 10468 1
+ 381 178
* 15735 594
s 15736
+ 643 381
* 15738 601
s 15739
= 15740 1
+ 9820 595
s 15742
= 1 15727
+ 11365 1
+ 11364 1
s 15746
= 15745 15747
spec 11 9820 1980
spec 15748 595 15749
refl 15724
law 15751
subst 15744 15724 15743 15750 15752
= 15740 203
* 15738 1
+ 653 386
= 15755 15756
+ 645 5
* 15758 1
+ 11965 59
= 15759 15760
all 15761
spec 80 381 1980
spec 15762 178 15763
spec 15757 594 15764
refl 15737
law 15766
subst 15754 15736 15742 15765 15767
subst 15741 15743 15724 15753 15768
s 3320
= 10468 15770
+ 381 17
s 15772
= 1 15738
addS 381 17
law 15775
refl 15735
law 15777
subst 15774 15735 15773 15776 15778
= 645 203
+ 643 122
= 1 15781
refl 15772
law 15783
subst 15782 15772 137 1980 15784
refl 643
law 15786
subst 15780 137 15772 15785 15787
subst 13330 15773 15735 15779 15788
refl 10439
law 15790
subst 15771 643 15735 15789 15791
subst 15734 15737 15724 15769 15792
subst 15733 10439 15724 15793 15791
refl 15726
law 15795
subst 15732 15724 10439 15794 15796
+ 15706 15717
s 15798
+ 15708 15720
s 15800
= 15801 203
= 1 15728
* 15727 1
* 11365 1
* 10377 1
+ 15805 15806
= 15804 15807
+ 15678 5
* 15809 1
* 15678 1
+ 15811 59
= 15810 15812
all 15813
spec 80 9821 1980
spec 15814 595 15815
spec 15808 15697 15816
refl 15725
law 15818
subst 15803 15725 15798 15817 15819
refl 15799
law 15821
subst 15802 15798 15725 15820 15822
addS 15706 15717
law 15824
subst 15723 15799 15726 15823 15825
subst 15723 15726 15702 15797 15826
+ 15708 203
= 15715 15828
= 1 15720
= 15720 1
* 178 4105
* 594 15696
* 15832 15833
* 601 15688
* 1 15835
= 15836 15713
* 381 4065
= 1 15838
= 15838 1
* 178 5
* 381 15841
* 381 17
* 643 15843
= 15844 653
refl 15842
law 15846
subst 15845 15841 594 1980 15847
+ 15388 4140
+ 3305 15849
+ 5 15850
= 1 15844
= 15844 1
+ 5 3305
* 4292 15854
* 4294 13763
= 15856 1
+ 15854 15849
+ 13763 1
+ 17 15089
= 15859 15860
spec 13069 3305 13070
spec 15861 15849 15862
* 51 15854
* 122 15854
+ 15864 15865
* 51 13763
* 137 13763
+ 15867 15868
= 15869 1
+ 15854 15865
+ 13763 15868
= 15872 15859
= 15868 1
+ 4140 15388
spec 4148 15388 4149
* 122 3305
+ 158 15877
* 137 6870
+ 156 15879
= 15880 1
+ 4140 15877
+ 4145 15879
= 15883 4146
= 15879 1
* 5 431
* 17 7359
= 15887 70
refl 15886
law 15889
subst 15888 431 6870 14141 15890
* 4140 17
spec 7378 17 7384
* 158 17
* 156 122
= 15895 1053
refl 15894
law 15897
subst 15896 158 4140 4155 15898
= 1 15895
spec 7393 17 7399
subst 15900 15894 15877 15901 15898
subst 15885 15894 15892 15899 15902
subst 15885 15892 15886 15893 15903
subst 15885 15886 15388 15891 15904
refl 15882
law 15906
subst 15884 15877 15388 15905 15907
+ 1 15879
= 15880 15909
refl 15878
law 15911
subst 15910 158 4140 4155 15912
subst 15881 15882 15875 15908 15913
* 137 25
+ 156 1423
= 15915 15916
* 277 8
+ 2895 1278
= 15918 15919
all 15920
spec 74 122 1980
spec 15921 5 15922
spec 15917 3305 15923
subst 15874 15878 15875 15914 15924
subst 15874 15875 15849 15876 15925
refl 15871
law 15927
subst 15873 15865 15849 15926 15928
+ 1 15868
= 15869 15930
= 15867 1
* 51 3305
+ 243 15933
+ 2800 14513
= 15935 1
+ 5 15933
+ 17 14513
= 15938 25
spec 56 3305 1980
refl 15937
law 15941
subst 15939 15933 3305 15940 15942
+ 1 14513
= 15935 15944
refl 15934
law 15946
subst 15945 243 5 3665 15947
subst 15936 15937 15854 15943 15948
spec 14533 3305 14539
subst 15932 15934 15854 15949 15950
refl 15866
law 15952
subst 15931 15864 15854 15951 15953
subst 15870 15871 15858 15929 15954
spec 4314 15854 4320
subst 15857 15866 15858 15955 15956
subst 15857 15858 15851 15863 15957
* 4292 15841
* 4294 15843
= 15960 4312
= 15843 1
* 8178 5
* 4292 17
= 15964 1
+ 243 69
+ 2800 431
= 15967 1
+ 5 69
+ 17 431
= 15970 25
refl 15969
law 15972
subst 15971 69 3305 15289 15973
= 15967 15413
refl 15966
law 15976
subst 15975 243 5 3665 15977
subst 15968 15969 15854 15974 15978
= 14613 14616
spec 4318 17 4319
spec 15980 5 15981
subst 15965 15966 15854 15979 15982
= 15843 1374
refl 15841
law 15985
subst 15984 178 8178 8221 15986
subst 15962 15963 15854 15983 15987
refl 15959
law 15989
subst 15961 15841 15854 15988 15990
* 1 15843
= 15844 15992
subst 15993 381 4292 4349 15847
subst 15853 15959 15855 15991 15994
subst 15853 15855 15851 15958 15995
subst 15852 15842 15851 15996 15847
* 8178 4289
+ 17 4145
* 4292 15999
= 16000 1
+ 3305 15388
+ 4289 16002
+ 6870 15486
+ 15999 16004
= 16005 1
+ 4140 16002
+ 5 16007
+ 4145 16004
+ 17 16009
= 16010 25
= 16009 1
+ 3305 15875
+ 4145 15486
+ 6870 16014
= 16015 15089
refl 16013
law 16017
subst 16016 15875 15849 15876 16018
+ 4145 15089
+ 6870 4146
= 16020 16021
+ 879 8
+ 879 1
+ 5 16024
= 16023 16025
all 16026
spec 34 4140 1980
spec 16027 3305 16028
spec 16022 15388 16029
subst 16012 16013 15850 16019 16030
refl 16008
law 16032
subst 16011 16007 15850 16031 16033
+ 15999 1
+ 17 4146
= 16035 16036
spec 13069 4140 13070
spec 16037 16002 16038
subst 16006 16008 15851 16034 16039
* 51 4289
* 17 4289
+ 16041 16042
* 51 15999
* 122 15999
+ 16044 16045
= 16046 1
+ 4289 16042
+ 15999 16045
= 16049 16035
= 16045 1
+ 69 15522
* 122 4145
+ 431 16053
= 16054 1
+ 3305 15522
+ 6870 16053
= 16057 15089
= 16053 1
* 3305 122
spec 15158 122 15159
* 431 137
= 16062 4152
refl 15532
law 16064
subst 16063 69 3305 15289 16065
= 1 16062
spec 15430 122 15431
subst 16067 15532 15522 16068 16065
subst 16059 15532 16060 16066 16069
subst 16059 16060 15388 16061 16070
refl 16056
law 16072
subst 16058 15522 15388 16071 16073
+ 1 16053
= 16054 16075
refl 16052
law 16077
subst 16076 69 3305 15289 16078
subst 16055 16056 16002 16074 16079
* 122 25
+ 431 336
= 16081 16082
spec 13971 5 13972
spec 16083 4140 16084
subst 16051 16052 16002 16080 16085
refl 16048
law 16087
subst 16050 16042 16002 16086 16088
+ 1 16045
= 16046 16090
= 16044 1
+ 243 15194
* 51 4145
+ 2800 16094
= 16095 1
+ 5 15194
+ 17 16094
= 16098 25
spec 56 4140 1980
refl 16097
law 16101
subst 16099 15194 4140 16100 16102
+ 1 16094
= 16095 16104
refl 16093
law 16106
subst 16105 243 5 3665 16107
subst 16096 16097 4289 16103 16108
spec 14533 4140 14539
subst 16092 16093 4289 16109 16110
refl 16043
law 16112
subst 16091 16041 4289 16111 16113
subst 16047 16048 16003 16089 16114
spec 15980 4289 15981
subst 16001 16043 16003 16115 16116
subst 16001 16003 15851 16040 16117
* 8178 4105
* 4292 4065
= 16120 14613
refl 16119
law 16122
subst 16121 4105 4289 4353 16123
* 1 4065
= 15838 16125
refl 15832
law 16127
subst 16126 178 8178 8221 16128
subst 15840 16119 15998 16124 16129
subst 15840 15998 15851 16118 16130
subst 15840 15851 15842 15997 16131
subst 15840 15842 9820 15848 16132
subst 15839 15832 9820 16133 16128
* 11364 1
= 16135 15713
= 1 15835
= 15835 1
* 594 381
* 16139 9820
* 601 643
* 16141 11364
* 1 11364
= 16142 16143
spec 3321 381 3322
refl 16140
law 16146
subst 16144 16139 9820 16145 16147
= 1 16142
* 16141 1
* 601 653
= 16150 16151
spec 3349 381 3350
spec 16152 9820 16153
subst 16149 16140 15833 16154 16147
subst 16138 16140 15655 16148 16155
refl 15833
law 16157
subst 16137 15833 15655 16156 16158
refl 15656
law 16160
subst 16136 15655 15833 16159 16161
subst 15837 9820 15832 16134 16162
* 4065 1
* 10377 16164
* 15838 2084
= 16165 16166
* 10423 59
* 650 2292
= 16168 16169
all 16170
* 8775 59
* 1026 70
= 16172 16173
all 16174
all 16175
spec 437 178 1980
spec 16176 594 16177
spec 16171 4105 16178
spec 16167 15696 16179
subst 15831 15834 15656 16163 16180
refl 15717
law 16182
subst 15830 15717 15656 16181 16183
refl 15711
law 16185
subst 15829 15656 15717 16184 16186
subst 15716 15719 15702 15827 16187
+ 15708 1
= 15709 16189
refl 15707
law 16191
subst 16190 15654 15657 1980 16192
subst 15710 15711 15702 16188 16193
+ 15689 1
* 11365 16195
+ 15708 15805
= 16196 16197
* 15678 8
+ 15679 15811
= 16199 16200
all 16201
spec 74 9821 1980
spec 16202 15697 16203
spec 16198 1 16204
subst 15705 15707 15702 16194 16205
mp 15703 15704 16206
intro 16207
mp 15695 15699 16208
intro 16209
mp 15687 1980 16210
intro 16211
gen 16212
mp 15660 15676 16213
intro 16214
dne 16215
mp 15653 1980 16216
intro 16217
gen 16218
mp 15590 15644 16219
intro 16220
dne 16221
mp 15587 1980 16222
intro 16223
gen 16224
mp 460 1980 16225
intro 16226
dne 16227
intro 16228
intro 16229
intro 16230
intro 16231
gen 16232
gen 16233
gen 16234
gen 16235
mp 483 15577 16236
intro 16237
* 7359 69
= 16239 1
* 122 83
* 122 69
* 137 16242
= 16243 1
* 122 14070
* 156 158
= 1 16246
spec 7393 70 7399
refl 433
law 16249
subst 16247 433 16245 16248 16250
= 16243 1423
= 16242 1
* 17 158
= 1 16254
= 16254 1
= 16254 70
refl 14070
law 16258
subst 16257 70 1374 15144 16259
subst 16256 15520 15384 15541 16260
subst 16255 14070 15384 16261 16259
* 17 64
= 15877 1
* 1 69
= 15886 59
refl 16265
law 16267
subst 16266 69 3305 15289 16268
* 1374 5
spec 15136 5 15137
* 70 5
= 15894 1374
refl 16272
law 16274
subst 16273 70 1374 15144 16275
= 1 15894
spec 7381 5 15149
subst 16277 16272 16263 16278 16275
subst 16264 16272 16270 16276 16279
subst 16264 16270 16265 16271 16280
subst 16264 16265 15384 16269 16281
= 16242 336
refl 83
law 16284
subst 16283 59 64 15117 16285
subst 16253 16263 15384 16282 16286
subst 16253 15384 14070 16262 16287
refl 16241
law 16289
subst 16252 83 14070 16288 16290
subst 16244 16245 433 16251 16291
spec 14449 59 14450
subst 16240 16241 433 16292 16293
gen 16294
gen 16295
gen 16296
gen 16297
mp 438 16238 16298
intro 16299
spec 420 1 1980
mp 327 16301 1980
* 178 1
* 17 15025
s 16304
= 16303 16305
imp 16306 89
all 16307
imp 16308 89
s 59
* 6 16310
= 16311 424
spec 16307 16310 1980
s 64
* 203 16314
* 1 1
* 1 16316
s 16317
= 16315 16318
subst 1680 5 203 1980 4603
* 6 5
s 16321
* 10056 16322
= 16323 1
+ 16316 16317
+ 16316 16325
+ 16316 16326
+ 1 16327
+ 1 16328
+ 1 16329
+ 51 16330
+ 51 16331
* 203 203
* 203 16333
s 16334
* 6 6
* 6 16336
s 16337
= 1 16338
= 16338 1
+ 16331 51
+ 422 423
+ 422 16342
+ 422 16343
+ 5 16344
+ 5 16345
+ 5 16346
+ 51 16347
+ 16348 51
= 16349 1
+ 16330 51
+ 51 16351
+ 16347 51
+ 51 16353
= 16354 314
= 16353 1
+ 51 16329
+ 1 16357
spec 14569 16329 14571
+ 16329 51
+ 1 16360
+ 16346 51
+ 5 16362
= 16363 8
= 16362 1
+ 51 16328
+ 1 16366
spec 14569 16328 14571
+ 16328 51
+ 1 16369
+ 16345 51
+ 5 16371
= 16372 8
= 16371 1
+ 51 16327
+ 1 16375
spec 14569 16327 14571
+ 16327 51
+ 1 16378
+ 16344 51
+ 5 16380
= 16381 8
= 16380 1
+ 51 16326
+ 16316 16384
+ 422 314
+ 422 1
+ 51 16387
= 16386 16388
+ 15025 8
+ 15025 1
+ 5 16391
= 16390 16392
all 16393
spec 34 16316 1980
spec 16394 51 16395
spec 16389 16326 16396
+ 16326 51
+ 16316 16398
+ 16343 51
+ 422 16400
= 16401 16387
= 16400 1
+ 51 16325
+ 16316 16404
spec 16389 16325 16396
+ 16325 51
+ 16316 16407
+ 16342 51
+ 422 16409
= 16410 16387
= 16409 1
+ 51 16317
+ 16316 16413
spec 16389 16317 16396
+ 16317 51
+ 16316 16416
+ 423 51
+ 422 16418
= 16419 16387
+ 423 1
+ 1 423
= 16421 16422
spec 15 16317 1980
spec 16423 51 16424
refl 16417
law 16426
subst 16420 16416 16413 16425 16427
+ 16342 1
+ 422 16421
= 16429 16430
+ 15025 5
+ 16432 1
= 16433 16390
all 16434
spec 23 16316 1980
spec 16435 16317 16436
spec 16431 51 16437
subst 16412 16417 16414 16428 16438
subst 16412 16414 16404 16415 16439
refl 16408
law 16441
subst 16411 16407 16404 16440 16442
+ 16343 1
+ 422 16429
= 16444 16445
spec 16435 16325 16436
spec 16446 51 16447
subst 16403 16408 16405 16443 16448
subst 16403 16405 16384 16406 16449
refl 16399
law 16451
subst 16402 16398 16384 16450 16452
+ 16344 1
+ 422 16444
= 16454 16455
spec 16435 16326 16436
spec 16456 51 16457
subst 16383 16399 16385 16453 16458
subst 16383 16385 16375 16397 16459
refl 16379
law 16461
subst 16382 16378 16375 16460 16462
+ 16345 1
+ 5 16454
= 16464 16465
spec 22 16327 13111
spec 16466 51 16467
subst 16374 16379 16376 16463 16468
subst 16374 16376 16366 16377 16469
refl 16370
law 16471
subst 16373 16369 16366 16470 16472
+ 16346 1
+ 5 16464
= 16474 16475
spec 22 16328 13111
spec 16476 51 16477
subst 16365 16370 16367 16473 16478
subst 16365 16367 16357 16368 16479
refl 16361
law 16481
subst 16364 16360 16357 16480 16482
+ 16347 1
+ 5 16474
= 16484 16485
spec 22 16329 13111
spec 16486 51 16487
subst 16356 16361 16358 16483 16488
subst 16356 16358 16331 16359 16489
refl 16352
law 16491
subst 16355 16351 16331 16490 16492
+ 16348 1
+ 51 16484
= 16494 16495
spec 15072 16330 15073
spec 16496 51 16497
subst 16350 16352 16332 16493 16498
s 16331
= 1 16349
+ 16331 0
s 16502
+ 16348 0
s 16504
= 16505 203
add0 16331
law 16507
refl 16503
law 16509
subst 16506 16502 16331 16508 16510
addS 16331 0
law 16512
subst 16350 16503 16500 16511 16513
refl 16341
law 16515
subst 16501 16341 16500 16514 16516
= 16338 203
= 16337 1
+ 1 16316
+ 1 16520
+ 51 16521
* 314 16522
+ 5 422
+ 5 16524
+ 51 16525
* 3641 16526
= 16527 1
+ 1 16326
+ 16522 16529
+ 5 16343
+ 16526 16531
= 16532 1
+ 16521 16529
+ 51 16534
+ 16525 16531
+ 51 16536
= 16537 314
= 16536 1
+ 16520 16529
+ 1 16540
+ 16524 16531
+ 5 16542
= 16543 8
= 16542 1
+ 16316 16529
+ 1 16546
+ 422 16531
+ 5 16548
= 16549 8
+ 422 8
+ 5 16387
= 16551 16552
spec 16394 1 16395
spec 16553 16326 16554
refl 16547
law 16556
subst 16550 16546 16328 16555 16557
+ 16524 1
= 16559 16552
spec 22 16316 13111
spec 16560 16529 16561
subst 16545 16547 16329 16558 16562
refl 16541
law 16564
subst 16544 16540 16329 16563 16565
+ 16525 1
+ 5 16559
= 16567 16568
spec 22 16520 13111
spec 16569 16529 16570
subst 16539 16541 16330 16566 16571
refl 16535
law 16573
subst 16538 16534 16330 16572 16574
+ 16526 1
+ 51 16567
= 16576 16577
spec 15072 16521 15073
spec 16578 16529 16579
subst 16533 16535 16331 16575 16580
* 51 16522
* 1 16522
+ 16582 16583
* 51 16526
* 5 16526
+ 16585 16586
= 16587 1
+ 16522 16583
+ 16526 16586
= 16590 16576
= 16586 1
* 1 16521
+ 52 16593
* 5 16525
+ 13162 16595
= 16596 1
+ 1 16593
+ 5 16595
= 16599 8
= 16595 1
* 1 16520
+ 16316 16602
* 5 16524
+ 422 16604
= 16605 16387
* 5 8
+ 422 59
= 16607 16608
spec 73 1 13215
spec 16609 16316 16610
refl 16603
law 16612
subst 16606 16602 16325 16611 16613
spec 16609 16520 16610
subst 16601 16603 16326 16614 16615
refl 16598
law 16617
subst 16600 16593 16326 16616 16618
+ 1 16595
= 16596 16620
refl 16594
law 16622
subst 16621 52 1 4971 16623
subst 16597 16598 16529 16619 16624
spec 13229 16521 13230
subst 16592 16594 16529 16625 16626
refl 16589
law 16628
subst 16591 16583 16529 16627 16629
+ 1 16586
= 16587 16631
= 16585 1
* 51 16521
+ 15191 16634
* 51 16525
+ 15191 16636
= 16637 1
+ 51 16634
+ 51 16636
= 16640 314
= 16636 1
* 51 16520
+ 55 16643
* 51 16524
+ 243 16645
= 16646 1
+ 1 16643
+ 5 16645
= 16649 8
= 16645 1
* 51 16316
+ 55 16652
* 51 422
+ 243 16654
= 16655 1
+ 1 16652
+ 5 16654
= 16658 8
spec 56 16316 1980
refl 16657
law 16661
subst 16659 16652 16316 16660 16662
+ 1 16654
= 16655 16664
refl 16653
law 16666
subst 16665 55 1 2747 16667
subst 16656 16657 16520 16663 16668
spec 14537 1 14538
spec 14536 16316 16670
subst 16651 16653 16520 16669 16671
refl 16648
law 16673
subst 16650 16643 16520 16672 16674
+ 1 16645
= 16646 16676
refl 16644
law 16678
subst 16677 55 1 2747 16679
subst 16647 16648 16521 16675 16680
spec 14536 16520 16670
subst 16642 16644 16521 16681 16682
refl 16639
law 16684
subst 16641 16634 16521 16683 16685
+ 1 16636
= 16637 16687
refl 16635
law 16689
subst 16688 15191 51 15206 16690
subst 16638 16639 16522 16686 16691
spec 15213 16521 15214
subst 16633 16635 16522 16692 16693
refl 16584
law 16695
subst 16632 16582 16522 16694 16696
subst 16588 16589 16530 16630 16697
spec 4318 1 4319
spec 4317 16522 16699
subst 16528 16584 16530 16698 16700
subst 16528 16530 16331 16581 16701
* 314 16333
* 3641 16336
= 16704 4315
= 16336 1
* 314 314
* 3641 3641
= 16708 1
+ 314 16520
spec 15071 16520 15631
* 1 314
+ 15211 16712
* 51 3641
* 5 3641
+ 16714 16715
= 16716 1
+ 314 16712
+ 3641 16715
= 16719 15070
= 16715 1
+ 52 16316
+ 13162 422
+ 1 422
= 16723 16724
refl 16722
law 16726
subst 16725 52 1 4971 16727
spec 13229 1 13230
subst 16721 16722 16520 16728 16729
refl 16718
law 16731
subst 16720 16712 16520 16730 16732
+ 1 16715
= 16716 16734
= 16714 1
+ 15191 243
= 16737 1
+ 51 55
+ 51 243
= 16740 314
refl 16739
law 16742
subst 16741 55 1 2747 16743
+ 1 243
= 16737 16745
refl 15212
law 16747
subst 16746 15191 51 15206 16748
subst 16738 16739 314 16744 16749
spec 15213 1 15214
subst 16736 15212 314 16750 16751
refl 16713
law 16753
subst 16735 15211 314 16752 16754
subst 16717 16718 16710 16733 16755
spec 4317 314 16699
subst 16709 16713 16710 16756 16757
subst 16709 16710 16522 16711 16758
* 314 203
* 3641 6
= 16761 4315
refl 16760
law 16763
subst 16762 203 314 2852 16764
* 1 6
= 16336 16766
refl 16333
law 16768
subst 16767 203 314 2852 16769
subst 16706 16760 16707 16765 16770
subst 16706 16707 16522 16759 16771
refl 16703
law 16773
subst 16705 16333 16522 16772 16774
* 1 16336
= 16337 16776
refl 16334
law 16778
subst 16777 203 314 2852 16779
subst 16519 16703 16523 16775 16780
subst 16519 16523 16331 16702 16781
refl 16335
law 16783
subst 16518 16334 16331 16782 16784
subst 16340 16500 16341 16517 16785
subst 16340 16341 16332 16499 16786
subst 16339 16335 16332 16787 16784
+ 51 314
+ 51 16520
* 16789 16790
+ 51 3641
+ 51 16524
* 16792 16793
= 16794 1
+ 1 16529
+ 51 16796
+ 16790 16797
+ 5 16531
+ 51 16799
+ 16793 16800
= 16801 1
+ 16520 16797
+ 51 16803
+ 16524 16800
+ 51 16805
= 16806 314
= 16805 1
+ 16316 16797
+ 1 16809
+ 422 16800
+ 5 16811
= 16812 8
= 16811 1
+ 16316 16796
+ 51 16815
+ 422 16799
+ 51 16817
= 16818 314
= 16817 1
spec 16553 16529 16554
subst 16820 16547 16329 16558 16821
refl 16816
law 16823
subst 16819 16815 16329 16822 16824
spec 16389 16796 16396
subst 16814 16816 16357 16825 16826
refl 16810
law 16828
subst 16813 16809 16357 16827 16829
spec 16560 16797 16561
subst 16808 16810 16358 16830 16831
subst 16808 16358 16331 16359 16832
refl 16804
law 16834
subst 16807 16803 16331 16833 16835
+ 16793 1
+ 51 16559
= 16837 16838
spec 15072 16520 15073
spec 16839 16797 16840
subst 16802 16804 16332 16836 16841
* 51 16790
* 314 16790
+ 16843 16844
* 51 16793
* 3641 16793
+ 16846 16847
= 16848 1
+ 16790 16844
+ 16793 16847
= 16851 16837
= 16847 1
+ 1 16325
+ 16790 16854
+ 5 16342
+ 16793 16856
= 16857 1
+ 16520 16854
+ 51 16859
+ 16524 16856
+ 51 16861
= 16862 314
= 16861 1
+ 16316 16854
+ 1 16865
+ 422 16856
+ 5 16867
= 16868 8
spec 16553 16325 16554
refl 16866
law 16871
subst 16869 16865 16529 16870 16872
spec 16560 16854 16561
subst 16864 16866 16796 16873 16874
refl 16860
law 16876
subst 16863 16859 16796 16875 16877
spec 16839 16854 16840
subst 16858 16860 16797 16878 16879
* 1 16790
+ 16843 16881
* 5 16793
+ 16846 16883
= 16884 1
+ 16790 16881
+ 16793 16883
= 16887 16837
= 16883 1
+ 52 16602
+ 13162 16604
= 16891 1
+ 1 16602
+ 5 16604
= 16894 8
refl 16893
law 16896
subst 16895 16602 16325 16611 16897
+ 1 16604
= 16891 16899
refl 16890
law 16901
subst 16900 52 1 4971 16902
subst 16892 16893 16854 16898 16903
spec 13229 16520 13230
subst 16889 16890 16854 16904 16905
refl 16886
law 16907
subst 16888 16881 16854 16906 16908
+ 1 16883
= 16884 16910
= 16846 1
+ 15191 16643
+ 15191 16645
= 16914 1
+ 51 16643
+ 51 16645
= 16917 314
refl 16916
law 16919
subst 16918 16643 16520 16672 16920
= 16914 16676
refl 16913
law 16923
subst 16922 15191 51 15206 16924
subst 16915 16916 16790 16921 16925
spec 15213 16520 15214
subst 16912 16913 16790 16926 16927
refl 16882
law 16929
subst 16911 16843 16790 16928 16930
subst 16885 16886 16855 16909 16931
spec 4317 16790 16699
subst 16853 16882 16855 16932 16933
subst 16853 16855 16797 16880 16934
refl 16850
law 16936
subst 16852 16844 16797 16935 16937
+ 1 16847
= 16848 16939
refl 16845
law 16941
subst 16940 16843 16790 16928 16942
subst 16849 16850 16798 16938 16943
* 16792 1
+ 55 4315
= 16945 16946
spec 4318 314 4319
spec 16947 16790 16948
subst 16795 16845 16798 16944 16949
subst 16795 16798 16332 16842 16950
* 203 1
s 16952
* 16789 16953
* 16792 16322
= 16955 16945
= 16322 1
+ 16520 51
+ 16524 51
= 16959 1
+ 51 16316
+ 1 16961
spec 14569 16316 14571
+ 16316 51
+ 1 16964
+ 422 51
+ 5 16966
= 16967 8
= 16387 16724
spec 15 16316 1980
spec 16969 51 16970
refl 16965
law 16972
subst 16968 16964 16961 16971 16973
spec 16560 51 16561
subst 16960 16965 16962 16974 16975
subst 16960 16962 16790 16963 16976
s 16520
= 1 16959
+ 16520 0
s 16980
+ 16524 0
s 16982
= 16983 203
add0 16520
law 16985
refl 16981
law 16987
subst 16984 16980 16520 16986 16988
addS 16520 0
law 16990
subst 16960 16981 16978 16989 16991
refl 16958
law 16993
subst 16979 16958 16978 16992 16994
= 16322 203
= 16321 1
* 314 1
* 3641 5
= 16999 1
+ 55 16316
+ 243 422
= 17002 16724
refl 17001
law 17004
subst 17003 55 1 2747 17005
spec 4317 1 16699
subst 17000 17001 16520 17006 17007
= 16321 64
refl 16952
law 17010
subst 17009 203 314 2852 17011
subst 16997 16998 16520 17008 17012
refl 16953
law 17014
subst 16996 16952 16520 17013 17015
subst 16957 16978 16958 16995 17016
subst 16957 16958 16790 16977 17017
refl 16954
law 17019
subst 16956 16953 16790 17018 17020
* 1 16322
= 16323 17022
s 203
= 10056 1
+ 314 51
+ 3641 51
= 17027 1
+ 51 2823
+ 51 2826
= 17030 314
refl 17029
law 17032
subst 17031 2823 314 2825 17033
spec 15071 51 15631
subst 17028 17029 16789 17034 17035
s 314
= 1 17027
+ 314 0
s 17039
+ 3641 0
s 17041
= 17042 203
add0 314
law 17044
refl 17040
law 17046
subst 17043 17039 314 17045 17047
addS 314 0
law 17049
subst 17028 17040 17037 17048 17050
refl 17026
law 17052
subst 17038 17026 17037 17051 17053
= 10056 203
refl 17024
law 17056
subst 17055 203 314 2852 17057
subst 17025 17037 17026 17054 17058
subst 17025 17026 16789 17036 17059
* 17024 16953
refl 17061
law 17062
subst 17023 17024 16789 17060 17063
subst 16324 16954 16791 17021 17064
subst 16324 16791 16332 16951 17065
subst 16324 16332 16335 16788 17066
subst 16319 203 5 16320 17067
mp 16312 16313 17068
intro 17069
mp 16309 1980 17070
intro 17071
gen 17072
mp 206 16302 17073
intro 17074
dne 17075
intro 17076
gen 17077
mp 430 16300 17078
intro 17079
spec 208 1 1980
mp 327 4525 1980
mp 2936 17082 2947
intro 17083
mp 202 17081 17084
intro 17085
gen 17086
mp 421 17080 17087
intro 17088
imp 408 89
all 17090
= 11758 17
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 698 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
* 203 5
spec 398 17102 1980
spec 17101 17 17103
imp 706 89
all 17105
imp 17106 89
spec 17105 1 1980
imp 11765 706
* 463 1
+ 17110 5
= 17111 594
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
imp 9550 17116
imp 17117 89
imp 17118 9559
all 17119
= 401 601
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
imp 267 17125
imp 17126 89
= 601 269
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
imp 267 17132
imp 17133 89
imp 17127 17134
all 17135
all 17136
spec 412 122 1980
spec 17137 17 17138
spec 17120 5 17139
spec 17109 1 17140
mp 408 17141 1980
mp 276 17108 17142
intro 17143
mp 17107 1980 17144
intro 17145
gen 17146
mp 17091 17104 17147
intro 17148
dne 17149
gen 17150
gen 17151
gen 17152
mp 419 17089 17153
intro 17154
mp 407 1980 11904
intro 17156
dne 17157
mp 267 1980 17158
mp 405 1980 1980
intro 17160
intro 17161
mp 407 1980 17162
intro 17163
dne 17164
spec 546 1 1980
= 1 11917
subst 17167 401 137 1980 11928
subst 3367 401 269 11929 17168
mp 270 17166 17169
intro 17170
mp 548 1980 17171
intro 17172
gen 17173
mp 404 17165 17174
intro 17175
dne 17176
mp 273 17159 17177
intro 17178
intro 17179
gen 17180
gen 17181
gen 17182
gen 17183
mp 413 17155 17184
intro 17185
= 387 178
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
imp 385 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 397 17196
all 17197
+ 16303 5
= 17199 0
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 2602 17204
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
ind 397
+ 58 0
= 17211 0
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
imp 318 17216
imp 17217 89
spec 17207 0 1980
mp 318 1980 15592
* 203 0
+ 17221 0
= 17222 0
spec 17213 0 1980
* 6 0
+ 17225 0
= 17226 1
mul0 203
law 17228
add0 17221
law 17230
subst 17227 17221 0 17229 17231
mp 17223 17224 17232
intro 17233
mp 17215 17220 17234
intro 17235
mp 17218 17219 17236
intro 17237
mp 17209 17210 17238
+ 653 5
= 17240 381
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
imp 14707 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
mp 391 1980 1980
intro 17251
intro 17252
mp 393 1980 17253
intro 17254
dne 17255
+ 11965 5
= 17257 643
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
imp 14790 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
= 6 381
imp 17268 89
= 9759 643
imp 17270 89
all 17271
imp 17272 89
+ 653 178
= 17274 381
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 17273 17279
imp 17280 89
spec 17265 6 1980
imp 3637 89
= 9764 5
imp 17284 89
all 17285
imp 17286 89
imp 17283 17287
imp 2632 17288
spec 220 6 1980
spec 17289 381 17290
mp 11095 17291 1980
mp 17269 17292 1980
mp 17273 1980 17293
+ 386 6
= 17295 178
spec 17276 1 1980
+ 650 178
= 17298 1
s 387
s 11950
= 17301 203
refl 17300
law 17303
subst 17302 387 17 1980 17304
addS 386 5
law 17306
subst 17299 17300 178 17305 17307
mp 17296 17297 17308
intro 17309
mp 17278 17294 17310
intro 17311
mp 17281 17282 17312
intro 17313
mp 17267 1980 17314
intro 17315
+ 653 0
= 17317 381
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 12685 17322
imp 17323 89
spec 17265 0 1980
spec 318 122 1980
mp 12685 1980 17326
* 381 203
+ 17328 0
= 17329 178
spec 17319 203 1980
+ 12386 0
= 17332 1
+ 386 381
= 12228 1
+ 64 1
+ 64 178
= 17336 17337
= 1 643
= 1 178
refl 6
law 17341
subst 17340 6 381 1980 17342
refl 381
law 17344
subst 17339 381 6 17343 17345
+ 58 6
refl 17347
law 17348
subst 17338 6 381 17346 17349
subst 17335 17295 178 17308 17350
mulS 381 1
law 17352
add0 17328
law 17354
subst 17333 17328 17334 17353 17355
subst 17333 17334 178 17351 17356
mp 17330 17331 17357
intro 17358
mp 17321 17327 17359
intro 17360
mp 17324 17325 17361
intro 17362
mp 17267 1980 17363
intro 17364
mp 17269 17316 17365
intro 17366
dne 17367
mp 17267 1980 17368
intro 17369
gen 17370
mp 390 17256 17371
intro 17372
dne 17373
intro 17374
mp 393 1980 12119
intro 17376
dne 17377
mp 385 17375 17378
mp 17250 1980 17379
intro 17380
gen 17381
mp 396 1980 17382
intro 17383
dne 17384
intro 17385
gen 17386
mp 17198 17239 17387
gen 17388
mp 399 17186 17389
intro 17390
= 8 381
imp 17392 89
all 17393
imp 17394 89
imp 17395 366
imp 327 17396
all 17397
imp 17398 370
imp 17399 89
imp 17400 89
imp 327 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 378 17406
all 17407
imp 226 89
all 17409
imp 17410 89
imp 17411 366
imp 327 17412
all 17413
imp 17414 210
imp 17415 89
imp 17416 89
imp 327 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
ind 378
= 59 178
imp 17424 89
all 17425
imp 17426 89
imp 17411 17427
imp 327 17428
all 17429
imp 112 89
imp 17430 17431
imp 17432 89
imp 17433 89
imp 318 17434
imp 17435 89
spec 17420 203 1980
= 314 0
imp 17438 89
all 17439
imp 17440 89
spec 191 0 1980
spec 3757 1 3758
spec 3756 0 17443
mp 327 17444 1980
mp 17411 17445 1980
mp 17441 17442 17446
intro 17447
dne 17448
intro 17449
intro 17450
gen 17451
mp 17430 1980 17452
mp 112 17453 11740
intro 17454
mp 17433 17220 17455
intro 17456
mp 17436 17437 17457
intro 17458
mp 17422 17423 17459
= 8 643
imp 17461 89
all 17462
imp 17463 89
imp 17464 366
imp 327 17465
all 17466
imp 717 89
imp 17467 17468
imp 17469 89
imp 17470 89
imp 327 17471
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
* 5 178
= 314 17477
imp 17478 89
all 17479
imp 17480 89
* 17 381
= 59 17482
imp 17483 89
all 17484
imp 17485 89
imp 17395 17486
imp 327 17487
all 17488
= 123 17477
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
imp 17489 17494
imp 17495 89
imp 17496 89
imp 17481 17497
imp 17498 89
spec 17474 16766 1980
= 314 178
imp 17501 89
all 17502
imp 17503 89
spec 333 6 5102
mp 327 17505 1980
spec 318 5 1980
mp 17504 17506 17507
mp 17481 1980 17508
imp 17340 89
= 70 122
imp 17511 89
all 17512
imp 17513 89
= 70 158
imp 17515 89
all 17516
imp 17517 89
imp 17514 17518
spec 347 1 1980
spec 346 5 17520
spec 17519 178 17521
imp 446 498
imp 327 17523
spec 17524 1 1980
mp 327 17525 1980
spec 349 17 14908
spec 219 178 12481
mp 17395 17528 1980
mp 17510 17529 1980
mp 385 17527 17530
mp 362 17526 17531
mp 366 17522 17532
mp 17486 1980 17533
intro 17534
= 64 17477
spec 17484 5 1980
= 1374 17482
subst 1822 1 178 1980 2946
* 1 381
= 386 17540
spec 66 178 1980
spec 17541 5 17542
subst 17538 178 1 17539 17543
mp 17536 17537 17544
intro 17545
mp 17486 1980 17546
intro 17547
mp 17510 17535 17548
intro 17549
dne 17550
intro 17551
intro 17552
gen 17553
mp 17489 1980 17554
= 8 17477
imp 17556 89
all 17557
imp 17558 89
spec 5718 1 5719
spec 12630 16766 17560
mp 131 17561 1980
spec 357 1 1980
spec 356 6 17563
mp 17504 17564 17507
mp 17559 17562 17565
mp 17493 17555 17566
intro 17567
mp 17496 17509 17568
intro 17569
mp 17499 17500 17570
intro 17571
intro 17572
mp 131 1980 1980
intro 17574
intro 17575
mp 371 1980 17576
intro 17577
dne 17578
mp 131 17573 17579
intro 17580
mp 369 1980 1980
intro 17582
intro 17583
mp 371 1980 17584
intro 17585
dne 17586
mp 369 17581 17587
intro 17588
mp 372 1980 1980
intro 17590
intro 17591
mp 374 1980 17592
intro 17593
dne 17594
mp 372 17589 17595
intro 17596
mp 374 1980 11057
intro 17598
dne 17599
mp 327 17597 17600
intro 17601
mp 375 17602 1980
mp 17476 1980 17603
intro 17604
gen 17605
mp 377 1980 17606
intro 17607
dne 17608
intro 17609
gen 17610
mp 17408 17460 17611
gen 17612
mp 380 17391 17613
intro 17614
+ 13165 1
= 17616 69
imp 17617 89
all 17618
imp 17619 89
= 25 13165
imp 17621 89
all 17622
imp 17623 89
= 123 13958
imp 17625 89
all 17626
imp 17627 89
+ 13958 1
= 17629 5
imp 17630 89
all 17631
imp 17632 89
imp 17633 131
imp 17628 17634
spec 12631 13162 12632
spec 17635 59 17636
= 5 13162
spec 12488 13162 12489
= 1 13165
refl 13162
law 17641
subst 17640 13162 5 7939 17642
mp 17638 17639 17643
mp 17624 17637 17644
= 17629 158
imp 17646 89
all 17647
imp 17648 89
imp 327 17649
imp 14729 17650
= 157 2856
imp 17652 89
all 17653
imp 17654 89
imp 118 17655
imp 12677 17656
all 17657
= 2871 158
imp 17659 89
all 17660
imp 17661 89
imp 118 17662
imp 2188 17663
all 17664
all 17665
spec 167 5 1980
spec 17666 5 17667
spec 17658 51 17668
spec 17651 1 17669
mp 3711 17670 3769
mp 327 17671 1980
mp 17620 17645 17672
intro 17673
gen 17674
gen 17675
mp 358 17615 17676
intro 17677
+ 3647 1
= 17679 2826
imp 17680 89
all 17681
imp 17682 89
= 8254 18
imp 17684 89
all 17685
imp 17686 89
imp 17687 1324
all 17688
spec 176 5 1980
spec 17689 1 17690
spec 174 51 17691
= 179 2826
imp 17693 89
all 17694
imp 17695 89
= 17679 178
imp 17697 89
all 17698
imp 17699 89
+ 4325 1
= 17701 381
imp 17702 89
all 17703
imp 17704 89
= 17701 5
imp 17706 89
all 17707
imp 17708 89
imp 2632 17709
imp 17705 17710
+ 4330 1
= 17712 17
imp 17713 89
all 17714
imp 17715 89
= 17712 5
imp 17717 89
all 17718
imp 17719 89
imp 118 17720
imp 17716 17721
all 17722
spec 135 2826 1980
spec 17723 6 17724
spec 17711 2823 17725
= 2826 6
imp 3649 17709
spec 120 2826 1980
spec 17728 6 17729
subst 17340 6 3641 3672 17342
subst 3649 3641 6 17731 3646
mp 17727 17730 17732
mp 17700 17726 17733
= 7 2826
imp 17735 89
all 17736
imp 17737 89
= 747 178
imp 17739 89
all 17740
imp 17741 89
imp 196 2632
imp 17742 17743
spec 3619 203 3621
spec 17744 2823 17745
mp 183 17746 1980
= 203 2823
spec 2818 2823 2819
subst 2827 2823 314 2825 2843
subst 2817 314 2823 17750 2852
mp 17748 17749 17751
mp 17738 17747 17752
mp 17696 17734 17753
mp 17683 17692 17754
intro 17755
gen 17756
gen 17757
mp 351 17678 17758
intro 17759
= 1423 431
imp 17761 89
all 17762
imp 17763 89
* 122 64
= 17765 69
spec 17762 64 1980
* 137 3305
= 17768 1
* 336 5
* 2856 17
= 17771 1374
refl 17770
law 17773
subst 17772 336 17 1980 17774
= 1 17771
spec 8128 5 8129
subst 17776 17770 17765 17777 17774
subst 17769 17770 69 17775 17778
mp 17766 17767 17779
intro 17780
mp 17764 1980 17781
intro 17782
gen 17783
mp 339 1980 17784
intro 17785
dne 17786
intro 17787
gen 17788
gen 17789
gen 17790
mp 348 17760 17791
intro 17792
+ 15191 1
= 17794 69
imp 17795 89
all 17796
imp 17797 89
= 314 15191
imp 17799 89
all 17800
imp 17801 89
= 17794 5
imp 17803 89
all 17804
imp 17805 89
imp 17806 327
imp 17802 17807
spec 3757 15191 3758
spec 17808 59 17809
= 51 15191
imp 4590 327
spec 120 51 1980
spec 17812 15191 17813
= 1 15191
refl 15191
law 17816
subst 17815 15191 51 15206 17817
mp 17811 17814 17818
mp 17802 17810 17819
= 17794 158
imp 17821 89
all 17822
imp 17823 89
imp 327 17824
imp 575 17825
= 12696 2856
imp 17827 89
all 17828
imp 17829 89
imp 118 17830
imp 442 17831
all 17832
spec 12711 5 12712
spec 17833 51 17834
spec 17826 1 17835
mp 323 17836 1980
mp 327 17837 1980
mp 17798 17820 17838
intro 17839
intro 17840
gen 17841
gen 17842
mp 335 17793 17843
intro 17844
imp 107 318
spec 185 0 1980
spec 17846 1 17847
mp 107 17848 2640
gen 17849
mp 319 17845 17850
intro 17851
= 51 250
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 248 17857
imp 17858 89
= 51 269
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 267 17864
imp 17865 89
s 3620
+ 17867 1
= 17868 283
imp 17869 89
all 17870
imp 17871 89
+ 288 3620
= 51 17873
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
imp 17872 17878
imp 17879 89
imp 17866 17880
imp 261 17881
all 17882
all 17883
imp 17859 89
imp 17884 17885
imp 17886 89
imp 17887 89
imp 17859 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
spec 310 51 1980
s 15191
= 242 17895
imp 17896 89
all 17897
imp 17898 89
* 1 17895
+ 17900 51
= 51 17901
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 17899 17906
imp 17907 89
* 178 51
s 17909
= 7 17910
imp 17911 89
all 17912
imp 17913 89
* 1 17910
+ 17915 5
= 51 17916
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
imp 17914 17921
imp 17922 89
+ 4161 1
* 281 51
s 17925
= 17924 17926
imp 17927 89
all 17928
imp 17929 89
* 1 17926
+ 17931 4140
= 51 17932
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
imp 17930 17937
imp 17938 89
imp 17923 17939
imp 261 17940
all 17941
all 17942
imp 17908 89
imp 17943 17944
imp 17945 89
imp 17946 89
imp 17908 17947
imp 17948 89
spec 17891 51 1980
+ 241 0
= 17951 17895
spec 17897 0 1980
= 17951 1
+ 51 51
= 1 17895
= 17895 1
= 1 17955
= 17955 1
+ 51 0
s 17960
= 17961 203
add0 51
law 17963
refl 17961
law 17965
subst 17962 17960 51 17964 17966
addS 51 0
law 17968
subst 17959 17961 241 17967 17969
refl 17955
law 17971
subst 17958 17955 241 17970 17972
= 17895 203
refl 17895
law 17975
subst 17974 15191 51 15206 17976
subst 17957 241 17955 17973 17977
subst 17956 17895 17955 17978 17976
+ 17955 0
add0 17955
law 17981
= 17951 2829
refl 17951
law 17984
subst 17983 241 17955 17973 17985
subst 17954 17980 17955 17982 17986
subst 17954 17955 17895 17979 17987
mp 17952 17953 17988
intro 17989
mp 17899 1980 17990
* 0 17895
+ 17992 51
= 51 17993
spec 17903 0 1980
= 1 17993
= 17993 1
+ 0 51
spec 3 51 1980
= 17993 2823
= 17992 1
* 0 17955
spec 49 17955 1980
= 17992 48
refl 17992
law 18005
subst 18004 17895 17955 17978 18006
subst 18001 18002 0 18003 18007
refl 17993
law 18009
subst 18000 17992 0 18008 18010
subst 17997 17998 51 17999 18011
subst 17996 17993 51 18012 18010
mp 17994 17995 18013
intro 18014
mp 17905 17991 18015
intro 18016
mp 17908 1980 18017
mp 17943 1980 11151
mp 17908 18019 18017
intro 18020
mp 17946 18018 18021
intro 18022
mp 17949 17950 18023
intro 18024
mp 17893 17894 18025
intro 18026
gen 18027
mp 313 17852 18028
intro 18029
imp 127 89
= 231 230
= 230 7344
= 17 122
imp 18033 18034
imp 15597 18035
= 7344 231
imp 18037 1605
imp 1324 18038
all 18039
spec 236 5 1980
spec 18040 17 18041
spec 18036 1 18042
imp 17468 446
spec 216 17 1980
spec 18044 5 18045
mp 18031 18046 1980
mp 457 18043 18047
* 122 6
= 1 18049
refl 230
law 18051
subst 18050 230 231 1980 18052
mp 18032 18048 18053
subst 1680 5 17 18054 4603
mp 37 1980 18055
intro 18056
= 7344 230
imp 18058 8664
imp 142 18059
* 137 203
= 18061 231
imp 18062 5305
imp 5715 18063
all 18064
spec 236 17 1980
spec 18065 5 18066
spec 18060 1 18067
mp 127 18068 1980
mp 232 18069 1980
mp 37 1980 18070
intro 18071
mp 18031 18057 18072
intro 18073
dne 18074
intro 18075
gen 18076
gen 18077
gen 18078
mp 240 18030 18079
intro 18080
= 16766 0
= 137 138
= 1 4335
refl 4333
law 18085
subst 18084 4333 122 4339 18086
subst 18083 0 1 2947 18087
subst 5949 123 17 1980 18088
intro 18089
= 17336 0
= 13795 0
imp 18092 201
spec 228 64 1980
spec 18093 1 18094
+ 3305 5
= 18096 1
= 1 17477
mulS 1 5
law 18099
refl 16766
law 18101
subst 18098 16766 17336 18100 18102
subst 18097 16766 0 1980 18103
mp 18091 18095 18104
mp 201 18090 18105
intro 18106
+ 18049 16766
+ 18049 0
= 18108 18109
+ 1 17477
= 18111 2829
= 17477 0
imp 18112 18113
+ 1 17482
= 18115 13
= 17482 5
imp 18116 18117
all 18118
spec 46 16766 1980
spec 18119 0 18120
spec 18114 18049 18121
* 137 178
+ 18123 17477
= 18124 1
* 123 6
* 8253 178
= 18127 1
* 17 6
* 122 178
= 18130 1
+ 18123 0
= 1 18132
add0 18049
law 18134
refl 18109
law 18136
subst 18133 18109 18049 18135 18137
= 1 18123
refl 18049
law 18140
subst 18139 18049 18129 1980 18141
subst 18131 18049 18109 18138 18142
* 1 178
= 18127 18144
refl 18126
law 18146
subst 18145 123 17 1980 18147
subst 18128 18129 18109 18143 18148
+ 4140 122
+ 64 18150
+ 1 18151
= 1 18127
* 8205 3641
+ 5 137
* 18155 8178
= 18156 1
+ 1 64
+ 18158 18150
+ 15854 1
+ 5 13795
= 18160 18161
spec 22 64 13111
spec 18162 18150 18163
* 1 3641
* 122 3641
+ 18165 18166
* 5 8178
* 137 8178
+ 18168 18169
= 18170 1
+ 18158 18166
+ 15854 18169
= 18173 18160
= 18169 1
+ 122 4140
spec 4327 4140 4328
+ 13958 158
* 137 51
+ 18179 156
= 18180 1
+ 122 158
+ 137 156
= 18183 138
refl 18182
law 18185
subst 18184 158 4140 4155 18186
= 18180 4306
spec 53 122 1980
refl 18178
law 18190
subst 18188 13958 122 18189 18191
subst 18181 18182 18176 18187 18192
* 137 314
+ 18179 1423
= 18194 18195
spec 15921 51 15922
spec 18196 5 18197
subst 18175 18178 18176 18193 18198
subst 18175 18176 18150 18177 18199
refl 18172
law 18201
subst 18174 18166 18150 18200 18202
+ 1 18169
= 18170 18204
= 18168 1
+ 52 64
+ 13162 3305
+ 1 3305
= 18208 18209
refl 18207
law 18211
subst 18210 52 1 4971 18212
spec 13229 5 13230
subst 18206 18207 18158 18213 18214
refl 18167
law 18216
subst 18205 18165 18158 18215 18217
subst 18171 18172 18159 18203 18218
* 18155 1
+ 59 1423
= 18220 18221
spec 79 122 13240
spec 18222 3641 18223
subst 18157 18167 18159 18219 18224
subst 18157 18159 18152 18164 18225
* 8205 6
* 18155 178
= 18228 18220
refl 18227
law 18230
subst 18229 6 3641 3672 18231
spec 4327 1 4328
subst 18145 123 8205 18233 18147
subst 18128 18227 18154 18232 18234
subst 18128 18154 18152 18226 18235
subst 18153 18126 18152 18236 18147
+ 18150 18158
+ 4145 137
+ 18239 15854
= 18240 1
+ 64 122
+ 1 18242
+ 4140 18243
+ 3305 137
+ 5 18245
+ 4145 18246
= 18247 1
+ 4140 18242
+ 1 18249
+ 4145 18245
+ 5 18251
= 18252 8
+ 4145 13795
+ 3305 4146
= 18254 18255
spec 16027 64 16028
spec 18256 122 18257
refl 18250
law 18259
subst 18253 18249 18151 18258 18260
spec 16027 1 16028
spec 15059 18242 18262
subst 18248 18250 18152 18261 18263
+ 122 18158
+ 4140 18265
+ 137 15854
+ 4145 18267
= 18268 4146
= 18267 1
+ 122 64
+ 1 18271
+ 137 3305
+ 5 18273
= 18274 8
spec 4327 64 4328
refl 18272
law 18277
subst 18275 18271 18242 18276 18278
spec 8237 64 13565
subst 18270 18272 18243 18279 18280
refl 18266
law 18282
subst 18269 18265 18243 18281 18283
+ 18239 1
+ 4145 138
= 18285 18286
+ 879 5
+ 18288 1
= 18289 16023
all 18290
spec 23 4140 1980
spec 18291 122 18292
spec 18287 18158 18293
subst 18241 18266 18244 18284 18294
subst 18241 18244 18152 18264 18295
+ 18150 16766
+ 18239 17477
= 18298 18285
= 17477 1
= 17477 59
subst 18301 6 3641 3672 18102
subst 18300 18165 18158 18215 18302
refl 18297
law 18304
subst 18299 16766 18158 18303 18305
= 18124 18111
= 18123 1
= 18123 1423
subst 18309 6 3641 3672 18141
subst 18308 18166 18150 18200 18310
refl 18108
law 18312
subst 18307 18049 18150 18311 18313
subst 18125 18297 18238 18306 18314
subst 18125 18238 18152 18296 18315
subst 18125 18152 18126 18237 18316
subst 18125 18126 18109 18149 18317
mp 18110 18122 18318
mp 18082 18107 18319
mp 8664 1980 18320
intro 18321
gen 18322
mp 126 1980 18323
intro 18324
dne 18325
intro 18326
intro 18327
gen 18328
gen 18329
gen 18330
mp 237 18081 18331
intro 18332
+ 5 203
= 18334 0
= 203 0
imp 18335 18336
imp 227 18337
all 18338
= 2829 0
imp 18340 1463
ind 227
mp 18341 18342 2724
= 9 0
nz 8
law 18345
s 18
= 18347 1
+ 17 6
= 1 18349
addS 5 1
law 18351
refl 18334
law 18353
subst 18350 18334 9 18352 18354
subst 18348 18334 0 1980 18355
mp 18344 18346 18356
intro 18357
dne 18358
intro 18359
intro 18360
gen 18361
mp 18339 18343 18362
gen 18363
mp 229 18333 18364
intro 18365
spec 3619 1 3621
spec 2634 5 18367
spec 10043 1 10044
mp 118 18369 1980
mp 197 18370 1980
mp 196 18368 18371
mp 214 18372 1980
mp 11132 11133 18373
intro 18374
dne 18375
intro 18376
intro 18377
gen 18378
gen 18379
mp 225 18366 18380
intro 18381
mp 202 17081 1980
spec 1857 1 1980
+ 643 5
= 18385 1
= 1 143
refl 145
law 18388
subst 18387 145 17 1980 18389
subst 1901 17 145 18390 4982
= 18385 138
+ 51 8205
+ 122 203
+ 137 6
= 1 18395
= 18395 1
+ 137 3641
= 18398 1
+ 51 8253
= 18400 314
refl 8233
law 18402
subst 18401 123 8205 18233 18403
+ 137 314
+ 51 138
= 18405 18406
spec 13557 51 13558
spec 18407 1 18408
subst 18399 8233 18393 18404 18409
= 18395 138
refl 18394
law 18412
subst 18411 203 314 2852 18413
subst 18397 8232 18393 18410 18414
subst 18396 18394 18393 18415 18413
+ 4292 1
+ 4294 5
= 18418 1
+ 4294 1
= 18420 18406
spec 15072 122 15073
spec 18421 1 18422
subst 18419 8233 18393 18404 18423
= 18385 13
refl 747
law 18426
subst 18425 381 4292 4349 18427
subst 18386 18417 18393 18424 18428
subst 18386 18393 18394 18416 18429
subst 18392 203 5 16320 18430
subst 18386 145 17 18391 18431
mp 2625 18384 18432
intro 18433
mp 1859 1980 18434
intro 18435
gen 18436
mp 206 18383 18437
intro 18438
dne 18439
mp 2628 1980 18440
intro 18441
= 122 123
subst 18443 0 1 2947 7976
subst 9248 25 5 1980 18444
mp 37 1980 18445
intro 18446
dne 18447
mp 2628 1980 18448
intro 18449
mp 202 18442 18450
intro 18451
dne 18452
mp 2628 1980 18453
intro 18454
gen 18455
mp 117 1980 18456
intro 18457
dne 18458
intro 18459
intro 18460
gen 18461
gen 18462
mp 221 18382 18463
intro 18464
imp 196 89
= 8 178
imp 18467 89
all 18468
imp 18469 89
imp 18466 18470
all 18471
imp 216 18472
all 18473
imp 107 89
imp 18475 17411
all 18476
ind 216
mp 107 1980 2640
intro 18479
dne 18480
intro 18481
gen 18482
mp 18477 18478 18483
= 25 381
imp 18485 89
all 18486
imp 18487 89
spec 185 1 1980
spec 184 17 18489
spec 18044 1 1980
= 644 6
imp 18492 89
all 18493
imp 18494 89
imp 717 18495
spec 185 17 1980
spec 18496 1 18497
mp 131 18498 1980
subst 3616 203 5 16320 18499
mp 2628 1980 18500
intro 18501
mp 370 18491 18502
mp 362 18490 18503
subst 17464 203 5 16320 18504
mp 18488 1980 18505
intro 18506
gen 18507
mp 206 18383 18508
intro 18509
dne 18510
mp 18470 1980 18511
intro 18512
spec 107 6 1980
subst 17395 0 1 2947 18514
mp 18470 1980 18515
intro 18516
mp 202 18513 18517
intro 18518
dne 18519
intro 18520
gen 18521
intro 18522
gen 18523
mp 18474 18484 18524
mp 217 18465 18525
intro 18526
imp 18336 89
= 6 203
imp 18529 89
all 18530
imp 18531 89
imp 18528 18532
imp 208 18533
all 18534
= 0 203
imp 18536 89
all 18537
imp 18538 89
imp 1476 18539
ind 208
dne 6472
intro 18542
mp 18540 18541 18543
= 203 203
spec 18530 1 1980
refl 203
law 18547
mp 18545 18546 18548
intro 18549
intro 18550
intro 18551
gen 18552
mp 18535 18544 18553
mp 209 18527 18554
intro 18555
mp 196 18368 1980
spec 119 5 5558
subst 1680 5 1 1980 4603
mp 1822 18558 18559
mp 214 18557 18560
mp 11132 11133 18561
intro 18562
intro 18563
gen 18564
gen 18565
mp 200 18556 18566
intro 18567
nz 1
law 18569
= 18334 2831
+ 1 6
= 18572 2829
= 6 0
imp 18573 18574
+ 1 178
= 18576 13
= 178 5
imp 18577 18578
all 18579
spec 46 203 1980
spec 18580 0 18581
spec 18575 5 18582
= 18349 1
= 1 3650
refl 2831
law 18586
subst 18585 2831 5 3654 18587
subst 15610 5 2831 18588 1980
+ 17 3641
= 18590 1
+ 17 314
= 18592 15619
spec 13401 51 13402
spec 18593 1 18594
subst 18591 14568 15607 15617 18595
= 18349 25
subst 18597 203 314 2852 18354
subst 18584 14567 15607 18596 18598
subst 18584 15607 7 15629 18599
subst 18584 7 2831 18589 18600
mp 18571 18583 18601
mp 18336 18570 18602
mp 89 1980 18603
intro 18604
gen 18605
mp 189 1980 18606
intro 18607
dne 18608
intro 18609
gen 18610
mp 192 18568 18611
intro 18612
spec 17740 1 1980
+ 381 5
= 18615 203
= 1 145
refl 25
law 18618
subst 18617 25 5 1980 18619
subst 1680 5 25 18620 4603
= 18615 1
+ 51 42
s 25
s 145
= 1 18625
= 18625 1
+ 42 51
+ 5 122
+ 18629 51
= 18630 1
+ 1 8178
spec 14569 17 14571
+ 1 3647
+ 5 4325
= 18635 8
refl 18634
law 18637
subst 18636 3647 8178 8208 18638
+ 18629 1
= 18640 13399
spec 22 17 13111
spec 18641 51 18642
subst 18631 18634 18632 18639 18643
subst 18631 18632 18623 18633 18644
s 42
= 1 18630
+ 42 0
s 18648
+ 18629 0
s 18650
= 18651 203
add0 42
law 18653
refl 18649
law 18655
subst 18652 18648 42 18654 18656
addS 42 0
law 18658
subst 18631 18649 18646 18657 18659
refl 18628
law 18661
subst 18647 18628 18646 18660 18662
= 18625 203
spec 8206 1 8207
refl 18624
law 18666
subst 18664 25 42 18665 18667
subst 18627 18646 18628 18663 18668
subst 18627 18628 18623 18645 18669
subst 18626 18624 18623 18670 18667
+ 4292 5
= 18672 1
+ 51 145
= 18674 314
refl 15619
law 18676
subst 18675 25 42 18665 18677
= 18417 8233
spec 15072 17 15073
spec 18679 1 18680
subst 18673 15619 18623 18678 18681
= 18615 13
refl 179
law 18684
subst 18683 178 8178 8221 18685
subst 18622 15618 18623 18682 18686
subst 18622 18623 18624 18671 18687
subst 18616 25 5 18621 18688
mp 180 18614 18689
intro 18690
mp 17742 1980 18691
intro 18692
gen 18693
mp 117 1980 18694
intro 18695
dne 18696
intro 18697
gen 18698
gen 18699
mp 186 18613 18700
intro 18701
spec 140 1 1980
+ 123 5
= 18704 18
= 8254 123
= 8253 122
imp 18706 18707
= 10593 8
= 10592 5
imp 18709 18710
all 18711
spec 40 123 1980
spec 18712 17 18713
spec 18708 5 18714
+ 8253 17
= 18716 1
+ 1 18629
+ 143 5
= 1 18719
= 18719 1
+ 8173 5
= 18722 1
+ 5 8205
spec 32 122 13417
+ 17 8253
= 18726 25
refl 13399
law 18728
subst 18727 123 8205 18233 18729
+ 8173 1
+ 17 138
= 18731 18732
spec 13069 122 13070
spec 18733 1 18734
subst 18723 13399 18724 18730 18735
subst 18723 18724 18718 18725 18736
= 18719 13
spec 4327 5 4328
refl 169
law 18740
subst 18738 145 18629 18739 18741
subst 18721 18640 18718 18737 18742
subst 18720 169 18718 18743 18741
+ 8205 5
+ 18155 17
= 18746 1
+ 1 145
+ 5 143
= 18749 8
refl 18748
law 18751
subst 18750 145 18629 18739 18752
+ 18155 1
= 18754 8236
spec 22 122 13111
spec 18755 5 18756
subst 18747 18748 18718 18753 18757
= 18716 42
refl 18704
law 18760
subst 18759 123 8205 18233 18761
subst 18717 18745 18718 18758 18762
subst 18717 18718 169 18744 18763
subst 18717 169 18 1980 18764
mp 18705 18715 18765
mp 124 18703 18766
intro 18767
mp 142 1980 18768
intro 18769
gen 18770
mp 172 1980 18771
intro 18772
dne 18773
intro 18774
gen 18775
gen 18776
gen 18777
mp 177 18702 18778
intro 18779
= 4233 156
imp 18781 89
all 18782
imp 18783 89
= 4245 1133
imp 18785 89
all 18786
imp 18787 89
+ 4140 1423
+ 1133 18789
= 18790 156
spec 18786 18789 1980
+ 4145 64
+ 4091 18793
= 18794 1053
= 1 12957
refl 557
law 18797
subst 18796 557 137 1980 18798
subst 11919 137 557 18799 11921
* 12957 5
+ 4145 18801
+ 4091 18802
* 12957 1
= 18803 18804
= 1 8253
refl 123
law 18807
subst 18806 123 17 1980 18808
subst 1901 17 123 18809 4982
= 18803 1
+ 4140 879
+ 3777 18812
+ 64 18813
* 557 123
* 12957 8253
= 1 18816
= 18816 1
+ 5 277
* 18819 8205
+ 17 594
* 18821 18155
= 18822 1
+ 64 4140
+ 3777 879
+ 18824 18825
+ 3305 4145
+ 932 9493
+ 18827 18828
= 18829 1
+ 4140 18825
+ 64 18831
+ 4145 18828
+ 3305 18833
= 18834 13795
+ 4145 13039
+ 932 4146
= 18836 18837
spec 16027 3777 16028
spec 18838 879 18839
refl 18832
law 18841
subst 18835 18831 18813 18840 18842
+ 18827 1
= 18844 18255
spec 13905 4140 13906
spec 18845 18825 18846
subst 18830 18832 18814 18843 18847
* 5 8205
* 277 8205
+ 18849 18850
* 17 18155
* 594 18155
+ 18852 18853
= 18854 1
+ 18824 18850
+ 18827 18853
= 18857 18844
= 18853 1
+ 1278 1133
+ 2903 4091
= 18861 1
+ 3777 1133
+ 932 4091
= 18864 13039
spec 13626 122 13627
refl 18863
law 18867
subst 18865 1133 879 18866 18868
+ 1 4091
= 18861 18870
refl 18860
law 18872
subst 18871 1278 3777 13628 18873
subst 18862 18863 18825 18869 18874
* 594 8
+ 2903 1549
= 18876 18877
* 601 8
+ 3334 2084
= 18879 18880
all 18881
spec 74 277 1980
spec 18882 1 18883
spec 18878 122 18884
subst 18859 18860 18825 18875 18885
refl 18856
law 18887
subst 18858 18850 18825 18886 18888
+ 1 18853
= 18854 18890
= 18852 1
+ 59 4140
+ 69 4145
= 18894 4147
refl 18893
law 18896
subst 18895 59 64 15117 18897
spec 13179 1 13180
spec 72 122 18899
subst 18892 18893 18824 18898 18900
refl 18851
law 18902
subst 18891 18849 18824 18901 18903
subst 18855 18856 18826 18889 18904
* 18821 1
+ 70 1549
= 18906 18907
* 145 1
+ 336 59
= 18909 18910
all 18911
spec 80 5 1980
spec 18912 277 18913
spec 18908 8205 18914
subst 18823 18851 18826 18905 18915
subst 18823 18826 18814 18848 18916
* 18819 123
* 18821 8253
= 18919 18906
refl 18918
law 18921
subst 18920 123 8205 18233 18922
* 1 8253
= 18816 18924
spec 13270 5 13271
refl 18815
law 18927
subst 18925 557 18819 18926 18928
subst 18818 18918 18820 18923 18929
subst 18818 18820 18814 18917 18930
subst 18817 18815 18814 18931 18928
+ 3777 4140
+ 64 18933
+ 879 18934
+ 932 4145
+ 3305 18936
+ 9493 18937
= 18938 1
+ 879 18933
+ 64 18940
+ 9493 18936
+ 3305 18942
= 18943 13795
= 18942 1
+ 879 4140
+ 3777 18946
+ 9493 4145
+ 932 18948
= 18949 13039
+ 9493 1
+ 1 9493
= 18951 18952
spec 15 879 1980
spec 18953 4140 18954
refl 18947
law 18956
subst 18950 18946 18812 18955 18957
+ 9493 13039
+ 932 18951
= 18959 18960
+ 9520 8
+ 9520 1
+ 5 18963
= 18962 18964
all 18965
spec 34 879 1980
spec 18966 3777 18967
spec 18961 4140 18968
subst 18945 18947 18813 18958 18969
refl 18941
law 18971
subst 18944 18940 18813 18970 18972
+ 9493 13795
+ 3305 18951
= 18974 18975
spec 18966 64 18967
spec 18976 18933 18977
subst 18939 18941 18814 18973 18978
* 557 1
+ 4140 18980
+ 879 18981
+ 9493 18802
= 18983 18951
= 18802 1
+ 64 3777
+ 4140 18986
+ 3305 932
+ 4145 18988
= 18989 1
+ 4140 3777
+ 64 18991
+ 4145 932
+ 3305 18993
= 18994 13795
spec 4148 3777 4149
refl 18992
law 18997
subst 18995 18991 18933 18996 18998
spec 18256 3777 18257
subst 18990 18992 18934 18999 19000
= 18802 4146
= 18801 1
* 18819 1
* 18821 5
= 19005 1
+ 59 1278
+ 69 2903
= 19008 1
+ 64 1278
+ 3305 2903
= 19011 13795
refl 19010
law 19013
subst 19012 1278 3777 13628 19014
= 19008 13632
refl 19007
law 19017
subst 19016 59 64 15117 19018
subst 19009 19010 18986 19015 19019
spec 18908 1 18914
subst 19006 19007 18986 19020 19021
= 18801 64
refl 18980
law 19024
subst 19023 557 18819 18926 19025
subst 19003 19004 18986 19022 19026
refl 18981
law 19028
subst 19002 18980 18986 19027 19029
subst 18985 18987 18934 19001 19030
refl 18982
law 19032
subst 18984 18981 18934 19031 19033
+ 1 18802
= 18803 19035
+ 1133 18981
refl 19037
law 19038
subst 19036 1133 879 18866 19039
subst 18811 18982 18935 19034 19040
subst 18811 18935 18814 18979 19041
subst 18811 18814 18815 18932 19042
subst 18805 123 17 18810 19043
subst 18795 557 137 18800 19044
mp 18791 18792 19045
intro 19046
mp 18788 1980 19047
intro 19048
gen 19049
mp 126 1980 19050
intro 19051
dne 19052
mp 18784 1980 19053
intro 19054
gen 19055
mp 141 1980 19056
intro 19057
dne 19058
intro 19059
intro 19060
gen 19061
gen 19062
gen 19063
gen 19064
mp 168 18780 19065
intro 19066
+ 8170 1
= 19068 143
imp 19069 89
all 19070
imp 19071 89
+ 1136 1
= 19073 8170
imp 19074 89
all 19075
imp 19076 89
+ 8170 8
= 19078 143
spec 19075 8 1980
+ 1136 18
= 19081 8205
+ 12957 1
= 19081 19083
= 19081 1
+ 5 8228
+ 1 19086
+ 557 123
+ 12957 8253
= 1 19089
= 19089 1
+ 18819 8205
+ 18821 18155
= 19093 1
+ 1 8228
+ 5 19095
spec 32 8228 13417
+ 277 8205
+ 5 19098
+ 594 18155
+ 17 19100
= 19101 25
= 19100 1
+ 1 8170
+ 5 1136
= 19105 8
spec 13270 122 13271
refl 19104
law 19108
subst 19106 8170 8228 19107 19109
+ 601 8
+ 5 2038
= 19111 19112
all 19113
spec 34 277 1980
spec 19114 1 19115
spec 8197 122 19116
subst 19103 19104 19095 19110 19117
refl 19099
law 19119
subst 19102 19098 19095 19118 19120
+ 18821 1
+ 17 1498
= 19122 19123
spec 13069 277 13070
spec 19124 8205 19125
subst 19094 19099 19096 19121 19126
subst 19094 19096 19087 19097 19127
+ 18819 123
+ 18821 8253
= 19130 19122
refl 19129
law 19132
subst 19131 123 8205 18233 19133
+ 1 8253
= 19089 19135
refl 19088
law 19137
subst 19136 557 18819 18926 19138
subst 19091 19129 19092 19134 19139
subst 19091 19092 19087 19128 19140
subst 19090 19088 19087 19141 19138
+ 8228 13
+ 137 594
+ 19144 13120
= 19145 1
+ 1 18819
+ 122 19147
+ 5 18821
+ 137 19149
= 19150 1
+ 122 18819
+ 1 19152
+ 137 18821
+ 5 19154
= 19155 8
+ 137 25
= 19157 18732
spec 13557 5 13558
spec 19158 277 19159
refl 19153
law 19161
subst 19156 19152 19086 19160 19162
spec 8237 18819 13565
subst 19151 19153 19087 19163 19164
+ 277 13
+ 122 19166
+ 594 13120
+ 137 19168
= 19169 138
= 19168 1
+ 1 557
+ 5 12957
= 19173 8
refl 19172
law 19175
subst 19174 557 18819 18926 19176
spec 8197 5 19116
subst 19171 19172 19147 19177 19178
refl 19167
law 19180
subst 19170 19166 19147 19179 19181
+ 19144 1
+ 137 1498
= 19183 19184
+ 557 1
= 19186 13554
all 19187
spec 23 122 1980
spec 19188 277 19189
spec 19185 13 19190
subst 19146 19167 19148 19182 19191
subst 19146 19148 19087 19165 19192
+ 8228 8
+ 19144 18
= 19195 19183
refl 19194
law 19197
subst 19196 8 13 13359 19198
+ 1 18
= 19081 19200
refl 19078
law 19202
subst 19201 8170 8228 19107 19203
subst 19085 19194 19143 19199 19204
subst 19085 19143 19087 19193 19205
subst 19085 19087 19088 19142 19206
subst 19084 123 17 18810 19207
subst 19082 557 137 18800 19208
mp 19079 19080 19209
intro 19210
mp 19077 1980 19211
intro 19212
gen 19213
mp 126 1980 19214
intro 19215
dne 19216
mp 19072 1980 19217
intro 19218
gen 19219
mp 141 1980 19220
intro 19221
dne 19222
intro 19223
intro 19224
gen 19225
gen 19226
gen 19227
gen 19228
mp 155 19067 19229
intro 19230
= 8235 17
spec 2186 8 1980
+ 277 18
= 19234 1
= 19234 13
= 1 10592
subst 19237 8253 122 1980 10714
subst 3369 122 8253 19238 3371
+ 1 18155
+ 10592 5
= 1 19241
= 19241 1
+ 10893 5
= 19244 1
+ 5 4326
spec 32 137 13417
+ 17 557
= 19248 25
spec 8186 1 8187
refl 8236
law 19251
subst 19249 138 4326 19250 19252
+ 10893 1
+ 17 1339
= 19254 19255
spec 13069 137 13070
spec 19256 1 19257
subst 19245 8236 19246 19253 19258
subst 19245 19246 19240 19247 19259
= 19241 13
spec 8186 5 8187
refl 8254
law 19263
subst 19261 8253 18155 19262 19264
subst 19243 18754 19240 19260 19265
subst 19242 8254 19240 19266 19264
+ 137 13
+ 277 13120
= 19269 1
+ 5 10592
= 19271 8
refl 19135
law 19273
subst 19272 8253 18155 19262 19274
spec 8198 1 8199
spec 13556 5 19276
subst 19270 19135 19240 19275 19277
= 19234 1339
refl 8235
law 19280
subst 19279 8 13 13359 19281
subst 19235 19268 19240 19278 19282
subst 19235 19240 8254 19267 19283
subst 19236 8253 122 19239 19284
subst 19235 123 17 18810 19285
mp 19232 19233 19286
intro 19287
mp 2188 1980 19288
intro 19289
gen 19290
mp 126 1980 19291
intro 19292
dne 19293
mp 1324 1980 19294
intro 19295
gen 19296
mp 126 1980 19297
intro 19298
dne 19299
intro 19300
intro 19301
gen 19302
gen 19303
gen 19304
mp 136 19231 19305
intro 19306
= 2831 1
spec 116 0 1980
= 3650 1
subst 19310 5 1 1980 3654
mp 19308 19309 19311
intro 19312
intro 19313
gen 19314
gen 19315
mp 121 19307 19316
intro 19317
= 2823 203
spec 110 51 1980
= 1 6
subst 19321 203 314 2852 18548
subst 2828 314 203 19322 2825
mp 19319 19320 19323
intro 19324
gen 19325
mp 113 19318 19326
intro 19327
spec 105 1 1980
spec 3 1 1980
mp 3 19329 19330
intro 19331
gen 19332
mp 108 19328 19333
intro 19334
= 2829 1
spec 100 0 1980
mp 19336 19337 2835
intro 19338
gen 19339
mp 103 19335 19340
intro 19341
spec 95 1 1980
mp 56 19343 2747
intro 19344
gen 19345
mp 98 19342 19346
intro 19347
spec 90 51 1980
mp 53 19349 4971
intro 19350
gen 19351
mp 93 19348 19352
intro 19353
* 69 203
* 17 231
= 19355 19356
imp 84 19357
all 19358
* 59 0
* 1 0
* 5 19361
= 19360 19362
ind 84
* 69 0
= 19365 1
* 5 0
= 5741 70
= 1 19367
mul0 1
law 19370
refl 19361
law 19372
subst 19369 19361 0 19371 19373
refl 19367
law 19375
subst 19368 0 19361 19374 19376
= 1 5741
mul0 5
law 19379
subst 19378 19367 0 19380 19376
subst 2936 19367 19362 19377 19381
mul0 59
law 19383
subst 19366 0 19362 19382 19384
mp 19363 19364 19385
* 431 6
= 19387 1
+ 82 69
* 431 5
+ 19390 431
= 19391 1
+ 83 69
+ 16242 431
= 19394 1
+ 59 5
* 17 19396
+ 69 17
* 122 19398
= 19399 336
= 1 18129
mulS 5 1
law 19402
refl 231
law 19404
subst 19401 231 19396 19403 19405
refl 19397
law 19407
subst 19400 19396 231 19406 19408
= 1 19399
+ 69 1
* 122 19411
+ 16242 336
= 19412 19413
spec 13971 59 13972
spec 19414 5 19415
subst 19410 19397 19393 19416 19408
subst 19395 19397 19356 19409 19417
= 19391 15413
refl 19389
law 19420
subst 19419 82 83 1980 19421
subst 19392 19393 19356 19418 19422
mulS 69 1
law 19424
subst 19388 19389 19356 19423 19425
intro 19426
gen 19427
mp 19359 19386 19428
gen 19429
gen 19430
mp 87 19354 19431
intro 19432
+ 122 17
* 19434 5
= 19435 1
* 1 18
* 5 19434
= 19438 1
+ 1374 64
+ 4140 3305
= 19441 1
+ 70 64
+ 158 3305
= 19444 5693
spec 66 1 1980
spec 65 5 19446
refl 19443
law 19448
subst 19445 64 59 19447 19449
= 19441 18209
spec 65 17 19446
refl 19440
law 19453
subst 19451 1374 70 19452 19454
subst 19442 19443 77 19450 19455
* 5 123
+ 4140 59
= 19457 19458
spec 73 17 13215
spec 19459 5 19460
subst 19439 19440 77 19456 19461
* 19434 1
* 1 19434
= 19463 19464
spec 66 18 1980
spec 19465 1 19466
subst 19436 19437 77 19462 19467
gen 19468
gen 19469
gen 19470
mp 81 19433 19471
intro 19472
* 17 18334
+ 69 230
= 19474 19475
imp 72 19476
all 19477
* 5 2829
+ 59 19367
= 19479 19480
ind 72
* 17 2831
= 19483 1
= 69 1
+ 59 0
+ 69 0
= 19487 19411
refl 19486
law 19489
subst 19488 0 19367 19381 19490
= 1 19487
add0 59
law 19493
subst 19492 19486 59 19494 19490
subst 19485 19486 19480 19491 19495
= 19483 70
refl 19479
law 19498
subst 19497 2829 1 2835 19499
subst 19484 59 19480 19496 19500
mp 19481 19482 19501
* 122 18349
= 19503 1
* 17 9
* 122 18347
= 19506 1
+ 68 17
* 122 18
+ 19509 122
= 19510 1
+ 71 17
+ 431 158
+ 19513 122
= 19514 1
+ 70 17
+ 69 19516
+ 158 122
+ 431 19518
+ 431 1
= 19519 19520
mulS 17 1
law 19522
subst 18050 230 19516 19523 18052
refl 19517
law 19525
subst 19521 19516 230 19524 19526
+ 19513 1
+ 431 5693
= 19528 19529
+ 7359 5
+ 19531 1
+ 7359 8
= 19532 19533
all 19534
spec 23 69 1980
spec 19535 70 19536
spec 19530 17 19537
subst 19515 19517 19475 19527 19538
= 19510 8205
refl 19508
law 19541
subst 19540 68 71 1980 19542
subst 19511 19512 19475 19539 19543
mulS 17 8
law 19545
subst 19507 19508 19475 19544 19546
= 19503 336
refl 19474
law 19549
subst 19548 18334 9 18352 19550
subst 19504 19505 19475 19547 19551
intro 19552
gen 19553
mp 19478 19502 19554
gen 19555
gen 19556
mp 75 19473 19557
intro 19558
= 231 17102
imp 65 19560
all 19561
= 19361 48
ind 65
= 19367 1
subst 5678 48 0 5676 5680
subst 19565 0 48 19566 19371
mp 19563 19564 19567
= 18129 1
= 19398 1
+ 64 5
* 6 17
= 1 19572
spec 62 1 1980
spec 61 5 19574
refl 17102
law 19576
subst 19573 17102 19571 19575 19577
= 19398 42
refl 19396
law 19580
subst 19579 59 64 1980 19581
subst 19570 19571 17102 19578 19582
subst 19569 19396 17102 19583 19403
intro 19584
gen 19585
mp 19562 19568 19586
gen 19587
mp 67 19559 19588
intro 19589
* 6 203
+ 231 203
= 19591 19592
imp 61 19593
all 19594
+ 19361 0
= 17221 19596
ind 61
= 17225 1
+ 19367 0
= 1 19600
add0 19361
law 19602
refl 19596
law 19604
subst 19601 19596 19361 19603 19605
subst 2936 19361 19596 19606 19374
subst 19599 0 19596 19607 17229
mp 19597 19598 19608
* 178 6
= 19610 1
+ 15841 178
= 19612 1
+ 60 6
+ 69 5
+ 19615 178
= 19616 1
+ 60 5
s 19618
+ 19615 17
s 19620
= 19621 1
+ 19396 1
s 19623
+ 19398 5
s 19625
= 19626 1
+ 19396 203
+ 19398 6
= 19629 18572
refl 19628
law 19631
subst 19630 19396 231 19406 19632
= 1 19629
addS 19396 1
law 19635
subst 19634 19628 19624 19636 19632
subst 19627 19628 19592 19633 19637
= 19621 203
+ 19615 1
+ 19411 5
= 19640 19641
+ 527 1
+ 19520 5
= 19643 19644
all 19645
spec 29 59 1980
spec 19646 1 19647
spec 19642 5 19648
refl 19619
law 19650
subst 19639 19618 19623 19649 19651
subst 19622 19624 19592 19638 19652
addS 60 5
law 19654
subst 19617 19619 19592 19653 19655
= 19612 18576
subst 19657 58 60 1980 17349
subst 19613 19614 19592 19656 19658
mulS 6 1
law 19660
subst 19611 17347 19592 19659 19661
intro 19662
gen 19663
mp 19595 19609 19664
gen 19665
mp 63 19590 19666
intro 19667
* 51 203
= 19669 203
imp 56 19670
all 19671
* 51 0
= 19673 0
ind 56
mul0 51
law 19676
mp 19674 19675 19677
* 51 6
= 19679 1
+ 55 51
+ 243 51
= 19682 1
+ 55 0
s 19684
+ 243 0
s 19686
= 19687 1
subst 2845 55 1 1980 2847
= 19687 203
add0 55
law 19691
refl 19685
law 19693
subst 19690 19684 55 19692 19694
subst 19688 2813 203 19689 19695
addS 55 0
law 19697
subst 19683 19685 203 19696 19698
mulS 51 1
law 19700
subst 19680 19681 203 19699 19701
intro 19702
gen 19703
mp 19672 19678 19704
mp 57 19668 19705
intro 19706
= 13162 1
+ 19361 1
+ 19367 5
= 19710 1
= 19710 13
refl 19709
law 19713
subst 19712 19361 0 19371 19714
subst 19711 2 1 19330 19715
mulS 1 0
law 19717
subst 19708 19709 1 19716 19718
gen 19719
mp 54 19707 19720
intro 19721
* 0 203
= 19723 0
imp 49 19724
all 19725
* 0 0
= 19727 0
ind 49
mul0 0
law 19730
mp 19728 19729 19731
* 0 6
= 19733 1
+ 48 0
+ 5677 0
= 19736 1
add0 48
law 19738
subst 19737 48 0 1980 19739
mulS 0 1
law 19741
subst 19734 19735 0 19740 19742
intro 19743
gen 19744
mp 19726 19732 19745
mp 50 19722 19746
intro 19747
= 123 25
imp 19749 8664
= 138 8
imp 19751 5305
all 19752
spec 40 17 1980
spec 19753 5 19754
spec 19750 1 19755
= 145 1
= 18629 1
spec 14 5 2824
subst 19758 13 8 19759 1980
subst 19757 42 8 19760 18665
mp 36 19756 19761
intro 19762
gen 19763
gen 19764
gen 19765
mp 47 19748 19766
intro 19767
+ 17 203
= 19769 18334
imp 19770 37
imp 38 19771
all 19772
= 2831 2829
imp 19774 114
ind 38
subst 19310 2829 1 2835 1980
subst 2943 2831 1 19777 18588
intro 19778
mp 19775 19776 19779
= 18624 9
inj 25 8
law 19782
+ 122 6
= 19784 1
subst 19785 18334 9 18352 1980
= 1 19784
addS 17 1
law 19788
refl 19769
law 19790
subst 19787 19769 18624 19789 19791
subst 18627 19769 9 19786 19792
mp 19781 19783 19793
mp 36 1980 19794
intro 19795
intro 19796
gen 19797
mp 19773 19780 19798
gen 19799
gen 19800
mp 41 19768 19801
intro 19802
+ 122 18
= 19804 1
+ 19434 5
= 19806 1
+ 13120 1
+ 17 122
+ 19809 1
= 19810 13822
spec 13069 17 13070
spec 19811 1 19812
= 19806 13
spec 8206 5 8207
refl 19
law 19816
subst 19814 18 13120 19815 19817
subst 19807 19808 31 19813 19818
= 1 19806
+ 19434 1
= 19821 13821
spec 8256 5 8257
spec 19822 1 19823
subst 19820 19 20 19824 19817
subst 19805 19 31 19819 19825
gen 19826
gen 19827
gen 19828
mp 35 19803 19829
intro 19830
+ 17 13
+ 145 17
= 1 19833
spec 8256 1 8257
spec 13068 5 19835
refl 26
law 19837
subst 19834 26 19832 19836 19838
= 19804 123
refl 20
law 19841
subst 19840 8 13 13359 19842
subst 19805 19832 26 19839 19843
subst 19807 20 26 19844 19824
gen 19845
gen 19846
gen 19847
mp 30 19831 19848
intro 19849
+ 18 203
+ 17 18334
= 19851 19852
imp 21 19853
all 19854
+ 8 0
+ 5 2829
= 19856 19857
ind 21
+ 18 0
= 19860 1
= 18 25
= 1 2831
refl 2829
law 19864
subst 19863 2829 1 2835 19865
refl 8
law 19867
subst 19862 1 2829 19866 19868
add0 8
law 19870
subst 19861 8 19857 19869 19871
mp 19858 19859 19872
+ 19434 6
= 19874 1
s 19
s 19806
= 19877 1
s 20
s 19804
= 19880 1
+ 17 9
+ 122 18347
= 19883 123
refl 19882
law 19885
subst 19884 9 18334 18355 19886
= 1 19883
addS 17 8
law 19889
subst 19888 19882 19879 19890 19886
subst 19881 19882 19852 19887 19891
= 19877 203
refl 19876
law 19894
subst 19893 19 20 1980 19895
subst 19878 19879 19852 19892 19896
addS 18 1
law 19898
subst 19875 19876 19852 19897 19899
intro 19900
gen 19901
mp 19855 19873 19902
gen 19903
gen 19904
mp 24 19850 19905
intro 19906
= 18334 15602
imp 14 19908
all 19909
= 2829 2
ind 14
+ 0 5
= 1 19913
refl 2
law 19915
subst 19914 2 1 19330 19916
subst 19308 1 2 19917 2835
mp 19911 19912 19918
s 13
= 1 15605
spec 11 1 1980
spec 10 5 19922
subst 19921 15602 19920 19923 15635
= 18347 203
refl 9
law 19926
subst 19925 8 13 1980 19927
subst 18348 19920 15602 19924 19928
subst 18584 9 15602 19929 18352
intro 19930
gen 19931
mp 19910 19919 19932
gen 19933
mp 16 19907 19934
intro 19935
+ 6 203
s 18334
= 19937 19938
imp 10 19939
all 19940
+ 203 0
= 19942 2830
ind 10
+ 6 0
= 19945 1
subst 18529 1 2829 19866 18548
add0 203
law 19948
subst 19946 203 2830 19947 19949
mp 19943 19944 19950
+ 178 6
= 19952 1
s 7
s 15608
= 19955 1
s 9
s 18347
= 19958 203
refl 19957
law 19960
subst 19959 9 18334 18355 19961
= 19955 203
refl 19954
law 19964
subst 19963 7 9 1980 19965
subst 19956 19957 19938 19962 19966
addS 6 1
law 19968
subst 19953 19954 19938 19967 19969
intro 19970
gen 19971
mp 19941 19951 19972
gen 19973
mp 12 19936 19974
intro 19975
+ 0 203
= 19977 203
imp 3 19978
all 19979
+ 0 0
= 19981 0
ind 3
add0 0
law 19984
mp 19982 19983 19985
+ 0 6
= 19987 1
s 2
s 19913
= 19990 203
refl 19989
law 19992
subst 19991 2 1 1980 19993
addS 0 1
law 19995
subst 19988 19989 203 19994 19996
intro 19997
gen 19998
mp 19980 19986 19999
mp 4 19976 20000"
run_cmd NormBasicMeta.Checked.install ``target ``certificate `NormBasicReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ NormBasicKernel.Derives .pa [] target :=
  (NormBasicKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : NormBasicKernel.Env) : NormBasicKernel.Holds ρ target :=
  NormBasicKernel.accept_sound verified ρ
theorem paConsistent : ¬ NormBasicKernel.Derives .pa [] .bot := NormBasicKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((((Nat.succ 0) = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n0 = n1) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n1 = 0) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False)))) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  NormBasicKernel.export_negative verified NormBasicKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n0 = n1) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (n2 = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (n2 = 0)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n1 = 0) → False) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1))))))))))))))))))) :=
  NormBasicKernel.export_correct verified NormBasicKernel.emptyEnv em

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
end NormBasicReplay
