-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact InfSubsetReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace InfSubsetKernel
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

end InfSubsetKernel



namespace InfSubsetKernel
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

end InfSubsetKernel



namespace InfSubsetKernel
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

end InfSubsetKernel



namespace InfSubsetKernel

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

end InfSubsetKernel



namespace InfSubsetKernel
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

end InfSubsetKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace InfSubsetKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``InfSubsetKernel.Term.var
  | "z" => some ``InfSubsetKernel.Term.zero
  | "s" => some ``InfSubsetKernel.Term.succ
  | "+" => some ``InfSubsetKernel.Term.add
  | "*" => some ``InfSubsetKernel.Term.mul
  | "bot" => some ``InfSubsetKernel.Form.bot
  | "=" => some ``InfSubsetKernel.Form.eq
  | "in" => some ``InfSubsetKernel.Form.mem
  | "imp" => some ``InfSubsetKernel.Form.imp
  | "all" => some ``InfSubsetKernel.Form.allN
  | "allS" => some ``InfSubsetKernel.Form.allS
  | "refl" => some ``InfSubsetKernel.Law.refl
  | "inj" => some ``InfSubsetKernel.Law.injective
  | "nz" => some ``InfSubsetKernel.Law.nonzero
  | "add0" => some ``InfSubsetKernel.Law.addZero
  | "addS" => some ``InfSubsetKernel.Law.addSucc
  | "mul0" => some ``InfSubsetKernel.Law.mulZero
  | "mulS" => some ``InfSubsetKernel.Law.mulSucc
  | "?" => some ``InfSubsetKernel.Proof.hole
  | "hyp" => some ``InfSubsetKernel.Proof.hyp
  | "law" => some ``InfSubsetKernel.Proof.law
  | "intro" => some ``InfSubsetKernel.Proof.intro
  | "mp" => some ``InfSubsetKernel.Proof.app
  | "dne" => some ``InfSubsetKernel.Proof.dne
  | "gen" => some ``InfSubsetKernel.Proof.genN
  | "genS" => some ``InfSubsetKernel.Proof.genS
  | "spec" => some ``InfSubsetKernel.Proof.specN
  | "specS" => some ``InfSubsetKernel.Proof.specS
  | "subst" => some ``InfSubsetKernel.Proof.subst
  | "ind" => some ``InfSubsetKernel.Proof.ind
  | "comp" => some ``InfSubsetKernel.Proof.comp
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

end InfSubsetKernel.Export



namespace InfSubsetMeta.Direct
open InfSubsetKernel Lean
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
  | term (t : InfSubsetKernel.Term)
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

def termM : InfSubsetKernel.Term → M Expr
  | .var n => do aM ``InfSubsetKernel.Term.var #[← natM n]
  | .zero => cM ``InfSubsetKernel.Term.zero
  | .succ x => do aM ``InfSubsetKernel.Term.succ #[← termM x]
  | .add x y => do aM ``InfSubsetKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``InfSubsetKernel.Term.mul #[← termM x,← termM y]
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

end InfSubsetMeta.Direct

open InfSubsetKernel Lean
namespace InfSubsetMeta.Checked
open InfSubsetMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (InfSubsetKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : InfSubsetKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : InfSubsetKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end InfSubsetMeta.Checked

namespace InfSubsetMeta.Checked
open InfSubsetKernel Lean Direct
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
end InfSubsetMeta.Checked



namespace InfSubsetReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : InfSubsetKernel.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
v n7
= 24 25
imp 26 8
all 27
imp 28 8
s 12
+ 30 2
v n4
* 23 32
s 33
= 31 34
imp 35 8
all 36
imp 37 8
v n5
* 2 34
+ 40 12
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
s 4
+ 49 2
s 23
* 51 32
s 52
= 50 53
imp 54 8
all 55
imp 56 8
* 2 53
+ 58 4
= 39 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 57 64
imp 65 8
= 3 22
imp 67 8
all 68
imp 69 8
* 22 2
= 71 25
imp 72 8
all 73
imp 74 8
imp 75 8
imp 70 76
imp 77 8
+ 4 12
= 2 79
imp 78 80
imp 78 8
= 2 4
imp 82 83
imp 84 8
imp 81 85
imp 86 8
imp 66 87
imp 48 88
imp 29 89
all 90
all 91
all 92
s 32
* 94 4
s 95
= 24 96
imp 97 8
all 98
imp 99 8
* 2 96
+ 101 22
= 12 102
imp 103 8
all 104
imp 105 8
imp 106 8
imp 100 107
imp 108 8
imp 109 8
imp 93 110
imp 111 8
imp 112 8
imp 21 113
imp 114 8
imp 115 8
all 116
imp 117 8
imp 118 8
all 119
imp 120 8
imp 121 8
all 122
imp 123 8
all 124
= 31 4
imp 126 8
all 127
imp 128 8
= 50 12
imp 130 8
all 131
imp 132 8
imp 133 8
imp 121 134
imp 135 8
imp 136 8
all 137
imp 138 8
imp 139 8
imp 129 140
imp 141 8
imp 142 8
all 143
imp 144 8
all 145
s 1
* 147 2
+ 148 1
= 4 149
imp 150 8
all 151
imp 152 8
imp 153 140
imp 154 8
imp 155 8
imp 129 156
imp 157 8
imp 158 8
all 159
imp 160 8
all 161
v n6
= 31 163
imp 164 8
all 165
imp 166 8
* 30 25
s 168
= 50 169
imp 170 8
all 171
imp 172 8
v n8
* 2 169
+ 175 4
= 174 176
imp 177 8
all 178
imp 179 8
imp 180 8
imp 173 181
imp 182 8
* 30 22
s 184
= 50 185
imp 186 8
all 187
imp 188 8
* 2 185
+ 190 4
= 32 191
imp 192 8
all 193
imp 194 8
imp 195 8
imp 189 196
imp 197 8
imp 183 198
imp 167 199
all 200
all 201
imp 202 8
imp 109 203
imp 204 8
imp 205 8
all 206
imp 207 8
imp 208 8
all 209
imp 210 8
all 211
all 212
all 213
all 214
imp 215 8
imp 162 216
imp 217 8
imp 218 8
imp 146 219
imp 220 8
imp 221 8
imp 125 222
imp 223 8"
noncomputable def certificate : InfSubsetKernel.Proof :=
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
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
= 231 17
imp 266 89
all 267
imp 268 89
v n5
= 70 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 269 275
imp 276 89
+ 5 17
s 278
+ 279 1
s 183
* 281 127
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 142 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 277 89
= 7 283
imp 299 89
all 300
imp 301 89
+ 288 5
= 142 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 302 308
imp 309 89
imp 298 310
imp 311 89
imp 297 312
imp 313 89
imp 265 314
imp 250 315
all 316
all 317
imp 246 89
imp 318 319
imp 320 89
imp 321 89
imp 246 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
all 330
= 231 6
imp 332 89
all 333
imp 334 89
all 335
= 231 5
imp 337 89
all 338
imp 339 89
= 231 69
imp 341 89
all 342
imp 343 89
imp 340 344
imp 269 345
all 346
all 347
* 127 1
= 349 17
imp 350 89
all 351
imp 352 89
= 349 69
imp 354 89
all 355
imp 356 89
imp 353 357
all 358
all 359
all 360
imp 188 123
all 362
all 363
= 25 69
imp 365 89
all 366
imp 367 89
imp 340 368
all 369
all 370
= 8 127
imp 372 89
all 373
imp 374 89
= 59 17
imp 376 89
all 377
imp 378 89
imp 375 379
imp 340 380
all 381
imp 136 89
imp 382 383
imp 384 89
imp 385 89
imp 340 386
imp 387 89
imp 388 89
all 389
imp 390 89
all 391
all 392
s 127
= 7 394
imp 395 89
all 396
imp 397 89
* 394 1
+ 399 5
= 400 17
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
* 252 1
+ 413 5
= 414 142
imp 415 89
all 416
imp 417 89
imp 418 89
imp 256 419
imp 420 89
imp 421 265
all 422
all 423
all 424
all 425
imp 265 89
all 427
imp 428 89
all 429
all 430
all 431
imp 340 212
all 433
* 5 5
* 5 435
s 436
= 58 437
imp 438 89
all 439
imp 440 89
imp 340 441
all 442
* 127 17
* 444 59
* 163 70
= 445 446
all 447
all 448
all 449
all 450
= 231 142
imp 452 89
all 453
imp 454 89
= 8 142
imp 456 89
all 457
imp 458 89
= 59 270
imp 460 89
all 461
imp 462 89
imp 459 463
imp 340 464
all 465
= 25 127
imp 467 89
all 468
imp 469 89
= 7 17
imp 471 89
all 472
imp 473 89
* 183 270
s 475
* 476 5
* 394 270
s 478
* 479 1
s 480
= 477 481
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 474 488
imp 470 489
imp 466 490
imp 455 491
all 492
all 493
all 494
all 495
s 70
* 5 497
+ 498 1
* 17 499
s 500
s 69
* 502 497
= 501 503
all 504
all 505
all 506
= 59 127
imp 508 89
all 509
imp 510 89
imp 219 511
imp 340 512
all 513
= 7 127
imp 515 89
all 516
imp 517 89
* 6 142
s 519
* 520 1
* 394 142
s 522
* 523 17
s 524
= 521 525
imp 526 89
all 527
imp 528 89
imp 518 529
all 530
imp 531 89
all 532
imp 533 89
imp 514 534
imp 269 535
all 536
all 537
s 399
+ 444 5
* 539 540
+ 17 541
* 1 540
+ 543 17
* 544 394
+ 545 5
= 542 546
all 547
all 548
all 549
all 550
= 184 523
imp 552 89
all 553
imp 554 89
* 1 523
+ 556 17
= 270 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 555 562
imp 563 89
* 523 1
= 565 5
imp 566 89
all 567
imp 568 89
+ 270 5
= 570 557
imp 571 89
all 572
imp 573 89
imp 574 89
imp 555 575
imp 576 89
imp 569 577
imp 564 578
all 579
all 580
all 581
all 582
all 583
= 231 127
imp 585 89
all 586
imp 587 89
= 59 142
imp 589 89
all 590
imp 591 89
imp 375 592
imp 340 593
all 594
= 5 557
imp 596 89
all 597
imp 598 89
imp 599 89
imp 555 600
imp 601 89
= 184 270
imp 603 89
all 604
imp 605 89
v n6
* 183 607
s 608
= 7 609
imp 610 89
all 611
imp 612 89
v n7
* 1 609
+ 615 5
= 614 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 613 621
imp 622 89
= 127 616
imp 624 89
all 625
imp 626 89
imp 627 89
imp 613 628
imp 629 89
imp 623 630
imp 606 631
all 632
all 633
imp 634 89
imp 602 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 375 640
imp 595 641
imp 588 642
all 643
all 644
all 645
all 646
imp 265 459
all 648
all 649
all 650
all 651
imp 215 474
all 653
all 654
s 142
+ 656 1
s 270
= 657 658
imp 659 89
all 660
imp 661 89
* 656 5
+ 663 127
= 664 270
* 656 1
+ 666 17
= 667 270
imp 668 219
imp 665 669
imp 662 670
all 671
all 672
all 673
all 674
all 675
all 676
= 184 394
imp 678 89
all 679
imp 680 89
+ 399 17
= 682 142
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
= 400 142
imp 690 89
all 691
imp 692 89
imp 693 89
imp 398 694
imp 695 89
imp 696 119
imp 689 697
all 698
all 699
all 700
all 701
imp 265 421
all 703
all 704
all 705
all 706
= 7 523
imp 708 89
all 709
imp 710 89
+ 556 5
= 270 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 711 717
imp 718 89
imp 719 119
imp 564 720
all 721
all 722
all 723
all 724
all 725
= 143 5
imp 727 89
all 728
imp 729 89
* 183 142
s 731
= 7 732
imp 733 89
all 734
imp 735 89
* 1 732
+ 737 5
= 127 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 736 743
imp 744 89
imp 623 745
imp 606 746
all 747
all 748
imp 749 89
all 750
imp 751 89
imp 730 752
imp 382 753
imp 340 754
all 755
all 756
all 757
all 758
+ 394 1
s 663
= 760 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 127
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
= 184 607
imp 775 89
all 776
imp 777 89
* 183 614
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n8
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 265
imp 778 795
all 796
all 797
imp 798 89
imp 774 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
all 807
all 808
all 809
all 810
* 183 785
s 812
= 7 813
imp 814 89
all 815
imp 816 89
v n9
* 1 813
+ 819 5
= 818 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 817 825
imp 826 89
imp 827 623
imp 606 828
all 829
all 830
= 184 127
imp 832 89
all 833
imp 834 89
= 270 738
imp 836 89
all 837
imp 838 89
imp 839 89
imp 736 840
imp 841 89
imp 842 623
imp 835 843
imp 831 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
= 70 614
imp 853 89
all 854
imp 855 89
imp 856 89
imp 269 857
imp 858 89
imp 859 296
imp 859 89
imp 861 310
imp 862 89
imp 860 863
imp 864 89
imp 265 865
imp 778 866
all 867
all 868
imp 774 89
imp 869 870
imp 871 89
imp 872 89
imp 246 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 878 89
all 879
imp 880 89
= 70 127
imp 882 89
all 883
imp 884 89
imp 885 89
imp 269 886
imp 887 89
imp 888 89
s 607
= 184 890
imp 891 89
all 892
imp 893 89
imp 894 866
all 895
all 896
s 656
* 898 5
s 899
= 760 900
imp 901 89
all 902
imp 903 89
* 1 900
+ 905 127
= 17 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 904 911
imp 912 89
imp 913 89
imp 897 914
imp 915 89
imp 916 89
imp 246 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 889 925
imp 881 926
all 927
all 928
all 929
+ 127 142
s 931
+ 932 1
= 933 900
imp 934 89
all 935
imp 936 89
+ 905 931
= 17 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 937 943
imp 944 89
imp 945 89
imp 897 946
imp 947 89
imp 948 89
imp 246 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 888 957
imp 881 958
all 959
all 960
all 961
imp 881 89
all 963
imp 964 89
all 965
all 966
= 70 607
imp 968 89
all 969
imp 970 89
imp 971 89
imp 269 972
imp 973 89
imp 974 296
imp 974 89
imp 976 310
imp 977 89
imp 975 978
imp 979 89
imp 265 980
imp 778 981
all 982
all 983
imp 984 870
imp 985 89
imp 986 89
imp 246 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
= 760 614
imp 996 89
all 997
imp 998 89
s 394
* 1000 142
s 1001
= 7 1002
imp 1003 89
all 1004
imp 1005 89
* 1 1002
+ 1007 5
= 270 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1006 1013
imp 1014 89
= 349 614
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 588 1020
imp 1021 89
= 1 278
imp 1022 1023
imp 1022 89
= 1 5
imp 1025 1026
imp 1027 89
imp 1024 1028
imp 1029 89
imp 1015 1030
imp 564 1031
imp 999 1032
all 1033
all 1034
all 1035
imp 1036 870
imp 1037 89
imp 1038 89
imp 246 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 995 1047
all 1048
all 1049
imp 1047 89
all 1051
imp 1052 89
all 1053
s 51
+ 1055 1
= 1056 233
imp 1057 89
all 1058
imp 1059 89
+ 238 51
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 183 5
s 1069
+ 1070 1
= 1071 283
imp 1072 89
all 1073
imp 1074 89
+ 288 1069
= 142 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1075 1081
imp 1082 89
imp 265 1083
imp 250 1084
all 1085
all 1086
imp 1068 89
imp 1087 1088
imp 1089 89
imp 1090 89
imp 1068 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 778 1084
all 1100
all 1101
imp 1102 870
imp 1103 89
imp 1104 89
imp 1068 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 894 1084
all 1114
all 1115
* 656 127
s 1117
+ 1118 1
= 1119 900
imp 1120 89
all 1121
imp 1122 89
+ 905 1117
= 17 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1123 1129
imp 1130 89
imp 1131 89
imp 1116 1132
imp 1133 89
imp 1134 89
imp 1068 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1113 1143
all 1144
all 1145
imp 1113 89
all 1147
imp 1148 89
all 1149
= 1056 5
imp 1151 89
all 1152
imp 1153 89
= 1 51
imp 1155 89
imp 1156 1026
imp 379 1157
all 1158
imp 1159 89
imp 1154 1160
imp 1161 89
imp 1162 89
imp 1026 89
imp 1164 89
imp 1156 1165
imp 1166 89
imp 1167 89
imp 379 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1163 1173
imp 1154 1174
all 1175
= 48 5
imp 1177 89
all 1178
imp 1179 89
imp 1180 206
all 1181
= 70 5
imp 1183 89
all 1184
imp 1185 89
= 5 0
imp 1187 89
imp 207 1188
imp 1186 1189
all 1190
all 1191
imp 207 123
imp 1186 1193
all 1194
all 1195
imp 474 89
imp 1154 1197
imp 1198 89
imp 1199 89
imp 379 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1163 1205
imp 1154 1206
all 1207
= 349 5
imp 1209 89
all 1210
imp 1211 89
imp 1186 1212
imp 353 1213
all 1214
all 1215
all 1216
* 0 0
+ 1218 1
= 1219 0
imp 1220 89
all 1221
imp 1222 89
* 51 51
= 231 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 201 89
imp 1232 219
all 1233
all 1234
s 435
+ 1236 1
* 6 6
= 1237 1238
imp 1239 89
all 1240
imp 1241 89
all 1242
+ 435 1
= 1244 435
imp 1245 89
all 1246
imp 1247 89
imp 1242 89
imp 1248 1249
imp 1250 89
all 1251
= 1244 17
imp 1253 89
all 1254
imp 1255 89
= 184 1238
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1256 1261
imp 1262 89
= 1244 394
imp 1264 89
all 1265
imp 1266 89
+ 1000 1
= 1268 1238
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1263 1278
all 1279
all 1280
imp 1263 89
all 1282
imp 1283 89
all 1284
= 5 51
imp 1286 89
imp 202 1163
imp 1287 1288
imp 1186 1289
all 1290
all 1291
= 1056 17
imp 1293 89
all 1294
imp 1295 89
imp 201 1163
imp 1296 1297
imp 1186 1298
all 1299
all 1300
= 657 127
imp 1302 89
all 1303
imp 1304 89
s 161
+ 1306 1
= 1307 163
imp 1308 89
all 1309
imp 1310 89
imp 123 1311
imp 269 1312
imp 1305 1313
all 1314
all 1315
all 1316
all 1317
= 7 435
imp 1319 89
all 1320
imp 1321 89
imp 1154 1322
all 1323
imp 1263 474
imp 1296 1325
all 1326
all 1327
all 1325
imp 1154 1329
all 1330
* 17 17
+ 1332 1
= 1333 127
imp 1334 89
all 1335
imp 1336 89
= 1244 127
imp 1338 89
all 1339
imp 1340 89
= 760 1238
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1341 1346
imp 1347 89
imp 1348 123
imp 1337 1349
all 1350
all 1351
all 1352
all 1349
imp 379 89
imp 1354 1355
imp 1154 1356
all 1357
imp 1358 89
imp 1154 1359
imp 1360 89
imp 1162 1361
imp 1361 1162
imp 1363 89
imp 1362 1364
imp 1365 89
all 1366
imp 511 89
imp 219 1368
imp 1154 1369
all 1370
= 1 17
imp 1156 1372
imp 511 1373
all 1374
imp 1375 89
imp 1296 1376
imp 1377 89
imp 1371 1378
imp 1260 1379
imp 1296 1380
all 1381
all 1382
= 1056 1055
imp 1384 89
all 1385
imp 1386 89
= 59 1055
imp 1388 89
all 1389
imp 1390 89
= 1 1055
imp 1156 1392
imp 1391 1393
all 1394
imp 1395 89
imp 1387 1396
imp 1397 89
imp 1162 1355
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1156 1403
all 1404
= 760 233
imp 1406 89
all 1407
imp 1408 89
+ 238 127
= 17 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1409 1415
imp 1416 89
imp 1417 89
imp 1087 1418
imp 1419 89
imp 1420 89
imp 1068 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 1155
all 1430
imp 1116 914
imp 1432 89
imp 1433 89
imp 1068 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
= 184 614
imp 1443 89
all 1444
imp 1445 89
imp 1446 1084
all 1447
all 1448
* 658 5
s 1450
= 760 1451
imp 1452 89
all 1453
imp 1454 89
* 1 1451
+ 1456 127
= 17 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1455 1462
imp 1463 89
imp 1464 89
imp 1449 1465
imp 1466 89
imp 1467 89
imp 1068 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
* 183 1
= 5 1477
imp 1478 89
imp 1476 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1442 1484
all 1485
all 1486
imp 1113 340
all 1488
all 1489
imp 379 119
imp 1186 1491
all 1492
all 1493
= 59 51
imp 1495 89
all 1496
imp 1497 89
imp 1498 1155
all 1499
imp 1498 89
imp 1162 1501
all 1502
= 8 0
imp 1504 89
all 1505
imp 1506 89
imp 1507 206
all 1508
= 349 18
imp 1510 89
all 1511
imp 1512 89
imp 1513 1212
imp 353 1514
all 1515
all 1516
all 1517
imp 1113 1186
imp 269 1519
all 1520
all 1521
imp 119 1186
all 1523
all 1524
= 657 1451
imp 1526 89
all 1527
imp 1528 89
+ 1456 142
= 17 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
imp 1537 89
imp 1449 1538
imp 1539 89
imp 1540 89
imp 1068 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1476 119
imp 1549 1550
all 1551
all 1552
all 1553
+ 785 607
= 184 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 1084
all 1560
all 1561
+ 607 142
s 1563
* 1564 5
s 1565
= 760 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 127
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 89
imp 1562 1580
imp 1581 89
imp 1582 89
imp 1068 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 1212
all 1592
all 1593
imp 1113 1594
all 1595
all 1596
= 184 785
imp 1598 89
all 1599
imp 1600 89
imp 1601 1084
all 1602
all 1603
* 890 5
s 1605
= 657 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 142
= 17 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
imp 1619 89
imp 1604 1620
imp 1621 89
imp 1622 89
imp 1068 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1476 1186
imp 1631 1632
all 1633
all 1634
imp 123 1635
all 1636
all 1637
imp 1113 1212
all 1639
imp 123 1640
imp 269 1641
all 1642
all 1643
imp 123 1163
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
all 1649
= 1056 127
imp 1651 89
all 1652
imp 1653 89
= 1 127
imp 1156 1655
imp 592 1656
all 1657
imp 1658 89
imp 1654 1659
imp 1660 89
= 760 607
imp 1662 89
all 1663
imp 1664 89
= 349 607
imp 1666 89
all 1667
imp 1668 89
imp 1023 89
imp 1669 1670
imp 1671 89
imp 1672 89
imp 588 1673
imp 1674 89
imp 1164 1675
imp 1015 1676
imp 564 1677
imp 1665 1678
all 1679
all 1680
all 1681
= 25 270
imp 1683 89
all 1684
imp 1685 89
= 8 51
imp 1687 89
all 1688
imp 1689 89
= 25 51
imp 1691 89
all 1692
imp 1693 89
imp 1694 206
imp 1695 89
imp 1690 1696
imp 1697 89
imp 265 1698
imp 1686 1699
all 1700
all 1701
imp 1682 1702
imp 246 1703
imp 1661 1704
all 1705
all 1706
all 1707
imp 1019 1670
imp 1709 89
imp 1710 89
imp 588 1711
imp 1712 89
imp 1164 1713
imp 1015 1714
imp 564 1715
imp 999 1716
all 1717
all 1718
all 1719
imp 1720 870
imp 1721 89
imp 1722 89
imp 246 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1690
imp 1378 1732
all 1733
all 1734
imp 1669 89
imp 588 1736
imp 1737 89
imp 1738 1023
imp 1738 89
imp 1740 1026
imp 1741 89
imp 1739 1742
imp 1743 89
imp 1015 1744
imp 564 1745
imp 1665 1746
all 1747
all 1748
all 1749
imp 1750 1682
all 1751
all 1752
all 1753
imp 1047 1731
all 1755
all 1756
imp 1047 1197
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1162 1762
all 1763
imp 1762 89
imp 201 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
all 1770
+ 69 1
= 1772 127
imp 1773 89
imp 518 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 340 1782
all 1783
all 1784
= 17 0
imp 1786 1187
= 7 142
imp 1788 89
all 1789
imp 1790 89
+ 444 1
= 1792 142
imp 1793 89
imp 1791 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 588 1799
imp 1800 89
imp 1787 1801
imp 1802 89
imp 1776 1803
all 1804
all 1805
all 1806
all 1807
imp 1187 206
imp 269 1779
imp 1810 89
imp 1809 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
all 1816
all 1817
imp 1786 1655
+ 349 5
= 1820 142
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 518 1825
imp 1826 89
imp 588 1827
imp 1828 89
imp 1819 1829
imp 1830 89
imp 1776 1831
all 1832
all 1833
all 1834
all 1835
imp 1187 1372
+ 70 5
= 1838 127
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 474 1843
imp 1844 89
imp 269 1845
imp 1846 89
imp 1837 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
all 1852
all 1853
= 1055 0
imp 1855 1026
= 231 1055
imp 1857 89
all 1858
imp 1859 89
= 7 1055
imp 1861 89
all 1862
imp 1863 89
* 1055 1
+ 1865 5
= 1866 17
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1860 1873
imp 1874 89
imp 1856 1875
imp 1876 89
imp 207 1155
imp 1877 1878
all 1879
all 1880
+ 1 1
= 5 1882
imp 1883 89
all 1884
imp 1885 89
= 1865 5
imp 1887 89
all 1888
imp 1889 89
imp 1886 1890
imp 1890 1886
imp 1892 89
imp 1891 1893
imp 1894 89
all 1895
imp 1513 353
imp 1212 1897
all 1898
all 1899
all 1900
+ 17 163
+ 0 349
= 1902 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 1186
all 1911
all 1912
* 142 5
+ 127 1914
* 142 1
+ 17 1916
= 1915 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
+ 17 1914
+ 127 1916
= 1925 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1924 1933
all 1934
all 1935
all 1936
= 760 270
imp 1938 89
all 1939
imp 1940 89
* 142 127
+ 1942 17
= 1943 270
imp 1944 89
imp 1941 1945
imp 1946 89
= 7 270
imp 1948 89
all 1949
imp 1950 89
+ 1914 1
= 1952 270
imp 1953 89
imp 1951 1954
imp 1955 89
= 127 5
= 17 1
imp 1958 89
imp 1957 1959
imp 1960 89
imp 1956 1961
imp 1947 1962
all 1963
all 1964
all 1965
all 1966
all 1967
all 1968
imp 1831 1776
imp 1803 1970
imp 588 1971
all 1972
all 1973
all 1974
all 1975
imp 1831 1773
imp 1803 1977
all 1978
all 1979
all 1980
all 1981
+ 142 349
= 1902 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1849 1990
all 1991
all 1992
all 1993
+ 17 142
* 270 5
+ 1995 1996
+ 17 127
* 270 1
+ 1998 1999
= 1997 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
+ 142 1996
+ 127 1999
= 2008 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2007 2016
all 2017
all 2018
all 2019
all 2020
imp 2016 2007
all 2022
all 2023
all 2024
all 2025
imp 1186 1910
all 2027
all 2028
+ 127 17
+ 2030 1916
= 1915 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 1212
imp 1212 2038
imp 2040 89
imp 2039 2041
imp 2042 89
all 2043
all 2044
all 2045
+ 1998 1
= 2047 5
imp 2048 89
all 2049
imp 2050 89
imp 201 2051
imp 1924 2052
all 2053
all 2054
all 2055
+ 5 127
= 184 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 123
imp 1924 2062
all 2063
all 2064
all 2065
imp 518 119
imp 835 2067
imp 1924 2068
all 2069
all 2070
all 2071
+ 127 1996
+ 17 1999
= 2073 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
= 2008 2074
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2081 2088
imp 2016 2089
all 2090
all 2091
all 2092
all 2093
+ 17 349
= 1902 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
all 2102
all 2103
* 0 5
+ 127 2105
+ 17 48
= 2106 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 119
imp 119 2114
imp 2116 89
imp 2115 2117
imp 2118 89
all 2119
all 2120
= 142 0
= 5 127
imp 2122 2123
= 231 270
imp 2125 89
all 2126
imp 2127 89
+ 1999 17
= 2129 142
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 606 2134
imp 2135 89
imp 2128 2136
imp 2137 89
imp 2124 2138
imp 2139 89
imp 2122 1372
+ 1999 5
= 2142 127
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 1951 2147
imp 2148 89
imp 2128 2149
imp 2150 89
imp 2141 2151
imp 2152 89
* 607 5
+ 270 2154
* 607 1
+ 142 2156
= 2155 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 119
imp 119 2164
imp 2166 89
imp 2165 2167
imp 2168 89
imp 2153 2169
imp 2140 2170
all 2171
all 2172
all 2173
all 2174
all 2175
imp 1786 2123
+ 349 17
= 2178 142
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 835 2183
imp 2184 89
imp 588 2185
imp 2186 89
imp 2177 2187
imp 2188 89
imp 1831 119
imp 2189 2190
all 2191
all 2192
all 2193
all 2194
= 1838 0
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 474 2200
imp 2201 89
imp 269 2202
imp 2203 89
imp 1809 2204
imp 2205 89
imp 2206 206
all 2207
all 2208
imp 206 885
imp 885 206
imp 2211 89
imp 2210 2212
imp 2213 89
imp 1849 2214
all 2215
all 2216
all 2217
+ 142 69
+ 127 70
= 2219 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 1187 1655
= 1838 142
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 474 2233
imp 2234 89
imp 269 2235
imp 2236 89
imp 2228 2237
imp 2238 89
imp 2239 1372
all 2240
imp 201 2241
imp 2227 2242
all 2243
all 2244
all 2245
imp 1877 206
all 2247
imp 1886 2248
imp 2248 1886
imp 2250 89
imp 2249 2251
imp 2252 89
all 2253
imp 1886 89
imp 1877 1155
all 2256
imp 2255 2257
imp 2257 2255
imp 2259 89
imp 2258 2260
imp 2261 89
all 2262
* 1055 5
+ 2264 51
= 1865 2265
imp 2266 89
all 2267
all 2268
imp 2268 89
imp 2270 89
all 2271
= 2265 1882
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
+ 1865 51
= 5 2279
imp 2280 89
all 2281
imp 2282 89
imp 2255 2283
imp 2283 2255
imp 2285 89
imp 2284 2286
imp 2287 89
all 2288
imp 1392 89
imp 2290 2283
imp 1162 2291
all 2292
imp 2283 1765
imp 2294 89
imp 2295 89
imp 201 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
all 2301
imp 811 89
imp 2302 2303
imp 2304 89
imp 2305 89
imp 1771 2306
imp 2307 89
hyp
mp 1054 2309 2309
mp 1771 2309 2309
mp 2302 2309 2309
mp 811 2312 2309
intro 2313
mp 2305 2311 2314
intro 2315
mp 2308 2310 2316
intro 2317
intro 2318
s 1055
+ 17 2320
+ 2321 1
= 2322 5
imp 2323 89
all 2324
imp 2325 89
imp 2326 1163
imp 2327 89
imp 2328 89
all 2329
+ 1 2320
spec 1649 2331 2309
= 760 5
imp 2333 89
all 2334
imp 2335 89
imp 2336 2296
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
spec 2339 1 2309
= 184 2321
imp 2343 89
all 2344
imp 2345 89
+ 127 2320
= 760 2347
imp 2348 89
all 2349
imp 2350 89
+ 2347 1
= 2352 5
imp 2353 89
all 2354
imp 2355 89
imp 2356 2336
imp 2351 2357
= 657 17
imp 2359 89
all 2360
imp 2361 89
= 657 5
imp 2363 89
all 2364
imp 2365 89
imp 123 2366
imp 2362 2367
all 2368
+ 5 2320
spec 140 6 2309
spec 2369 2370 2371
spec 2358 1 2372
+ 6 1055
= 2374 2370
spec 2344 1055 2309
+ 183 1055
= 2377 1
+ 51 5
+ 51 2379
+ 51 2380
= 1 2321
= 2321 1
+ 51 51
+ 51 2384
+ 5 2385
+ 17 2385
= 2387 1
+ 5 2384
+ 51 2389
+ 17 2384
+ 51 2391
= 2392 231
= 2391 1
+ 5 51
+ 51 2395
+ 17 51
+ 51 2397
= 2398 231
= 25 42
spec 15 5 2309
spec 2400 51 2401
refl 2396
law 2403
subst 2399 2395 2379 2402 2404
+ 17 231
+ 51 25
= 2406 2407
+ 127 8
+ 5 128
= 2409 2410
all 2411
spec 34 5 2309
spec 2412 51 2413
spec 2408 51 2414
subst 2394 2396 2380 2405 2415
refl 2390
law 2417
subst 2393 2389 2380 2416 2418
spec 2408 2384 2414
subst 2388 2390 2381 2419 2420
= 2321 25
= 2320 1
+ 2384 51
+ 2384 1
+ 51 231
= 2425 2426
+ 2379 1
+ 51 8
= 2428 2429
all 2430
spec 23 51 2309
spec 2431 51 2432
spec 2427 51 2433
s 2384
= 1 2424
= 2424 1
+ 2384 0
s 2438
= 2439 208
add0 2384
law 2441
refl 2439
law 2443
subst 2440 2438 2384 2442 2444
addS 2384 0
law 2446
subst 2437 2439 2435 2445 2447
refl 2424
law 2449
subst 2436 2424 2435 2448 2450
= 2320 208
= 1 2384
= 2384 1
+ 51 0
s 2455
= 2456 208
add0 51
law 2458
refl 2456
law 2460
subst 2457 2455 51 2459 2461
addS 51 0
law 2463
subst 2454 2456 1055 2462 2464
refl 2384
law 2466
subst 2453 2384 1055 2465 2467
refl 2320
law 2469
subst 2452 1055 2384 2468 2470
subst 2423 2435 2424 2451 2471
subst 2423 2424 2385 2434 2472
refl 2370
law 2474
subst 2422 2320 2385 2473 2475
subst 2383 2386 2381 2421 2476
subst 2382 2370 2381 2477 2475
+ 2379 2384
+ 51 17
+ 2480 2384
= 2481 1
+ 2480 1
= 2483 2407
spec 2431 5 2432
spec 2484 2384 2485
subst 2482 2390 2381 2419 2486
+ 2379 1055
+ 2480 1055
= 2489 2483
refl 2488
law 2491
subst 2490 1055 2384 2468 2492
+ 1 1055
= 2377 2494
= 183 1
= 1 2397
= 2397 1
+ 5 0
s 2499
+ 17 0
s 2501
= 2502 208
add0 5
law 2504
refl 2500
law 2506
subst 2503 2499 5 2505 2507
addS 5 0
law 2509
subst 2498 2500 6 2508 2510
refl 2395
law 2512
subst 2497 2395 6 2511 2513
subst 2496 2395 2379 2402 2514
refl 2374
law 2516
subst 2495 6 2379 2515 2517
subst 2378 2488 2479 2493 2518
subst 2378 2479 2381 2487 2519
subst 2378 2381 2370 2478 2520
mp 2375 2376 2521
intro 2522
mp 2346 2373 2523
mp 2326 2524 2309
mp 201 2309 2525
spec 2292 1 2309
mp 1162 2527 2309
= 1055 1
+ 2320 1
= 2530 5
imp 2531 89
all 2532
imp 2533 89
imp 2529 89
imp 2534 2535
spec 204 1055 2309
spec 2536 1 2537
= 2530 2321
imp 2539 89
all 2540
imp 2541 89
= 2530 2347
imp 2543 89
all 2544
imp 2545 89
imp 2356 2534
imp 2546 2547
= 2530 17
imp 2549 89
all 2550
imp 2551 89
imp 123 2534
imp 2552 2553
all 2554
spec 140 2320 2309
spec 2555 2370 2556
spec 2548 1 2557
+ 2320 5
= 2559 2370
spec 2540 5 2309
+ 2320 17
= 2562 1
+ 2385 5
+ 2385 17
= 2565 1
+ 2384 5
+ 51 2567
+ 2384 17
+ 51 2569
= 2570 231
spec 2427 5 2433
refl 2568
law 2573
subst 2571 2567 2380 2572 2574
+ 2385 1
+ 51 2425
= 2576 2577
spec 2431 2384 2432
spec 2578 5 2579
subst 2566 2568 2381 2575 2580
= 2562 42
refl 2559
law 2583
subst 2582 2320 2385 2473 2584
subst 2563 2564 2381 2581 2585
subst 2563 2381 2370 2478 2586
mp 2560 2561 2587
intro 2588
mp 2542 2558 2589
mp 2326 2590 2309
mp 2534 2538 2591
refl 1
law 2593
subst 1026 1 1055 2309 2594
mp 2529 2592 2595
intro 2596
mp 2290 2528 2597
mp 2283 2309 2598
spec 1763 1 2309
mp 1162 2600 2309
mp 1762 2599 2601
intro 2602
mp 2295 2526 2603
intro 2604
mp 2298 2342 2605
intro 2606
intro 2607
mp 1162 2309 2309
intro 2609
intro 2610
mp 2327 2309 2611
intro 2612
dne 2613
mp 1162 2608 2614
intro 2615
mp 2326 2309 2309
intro 2617
intro 2618
mp 2327 2309 2619
intro 2620
dne 2621
mp 2326 2616 2622
intro 2623
mp 2328 2624 2309
mp 2341 2309 2625
intro 2626
gen 2627
mp 2330 2332 2628
intro 2629
dne 2630
gen 2631
mp 2302 2319 2632
intro 2633
spec 2288 1 2309
mp 2284 2309 2309
intro 2636
intro 2637
mp 2287 2635 2638
intro 2639
dne 2640
= 1055 51
imp 2642 89
mp 1159 2309 2309
intro 2644
intro 2645
mp 1161 2309 2646
intro 2647
dne 2648
spec 1158 1055 2649
spec 1895 1 2309
mp 1891 2309 2309
intro 2652
intro 2653
mp 1894 2651 2654
intro 2655
dne 2656
mp 1886 2657 2309
mp 1890 2650 2658
= 51 1055
= 51 1
imp 2661 89
imp 1154 2662
spec 204 51 2309
spec 2663 1055 2664
mp 1387 2309 2309
intro 2666
intro 2667
mp 1397 2309 2668
intro 2669
dne 2670
mp 1387 2665 2671
refl 1055
law 2673
subst 1392 1055 51 2309 2674
mp 2660 2672 2675
intro 2676
mp 2643 2659 2677
subst 1392 1055 1 2678 2674
mp 1392 2309 2679
intro 2680
mp 2255 2641 2681
intro 2682
intro 2683
gen 2684
mp 2293 2634 2685
intro 2686
imp 1855 206
+ 2264 1
= 2689 17
imp 2690 89
imp 1864 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 1860 2696
imp 2697 89
imp 2688 2698
imp 2699 89
imp 2700 89
all 2701
spec 1817 1 2309
spec 1816 1055 2703
= 17 2279
imp 2705 89
all 2706
imp 2707 89
imp 1855 1372
= 1866 127
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 1864 2714
imp 2715 89
imp 1860 2716
imp 2717 89
imp 2709 2718
imp 2719 89
imp 2720 89
all 2721
imp 2239 89
all 2723
imp 2724 89
spec 1853 5 2309
spec 2725 1055 2726
= 127 2279
imp 2728 89
all 2729
imp 2730 89
= 17 2265
spec 2729 5 2309
* 1055 17
+ 2734 51
= 1 2735
= 2735 1
imp 1855 1187
+ 2734 1
= 2739 127
imp 2740 89
imp 1864 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 1860 2746
imp 2747 89
imp 2738 2748
imp 2749 89
imp 1855 1786
* 1055 127
+ 2752 1
= 2753 142
imp 2754 89
imp 1864 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 1860 2760
imp 2761 89
imp 2751 2762
imp 2763 89
imp 1855 1655
= 1866 142
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 1864 2770
imp 2771 89
imp 1860 2772
imp 2773 89
imp 2765 2774
imp 2775 89
imp 2776 2740
imp 2764 2777
= 2739 270
imp 2779 89
imp 1864 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 1860 2785
imp 2786 89
imp 2738 2787
imp 2788 89
= 1 142
imp 1855 2790
= 1866 270
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 1864 2796
imp 2797 89
imp 1860 2798
imp 2799 89
imp 2791 2800
imp 2801 89
= 2689 142
imp 2802 2803
imp 2789 2804
all 2805
= 1792 607
imp 2807 89
imp 1791 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 588 2813
imp 2814 89
imp 1787 2815
imp 2816 89
= 1 270
imp 1786 2818
= 1820 607
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 518 2824
imp 2825 89
imp 588 2826
imp 2827 89
imp 2819 2828
imp 2829 89
= 1772 270
imp 2830 2831
imp 2817 2832
all 2833
all 2834
spec 1981 17 2309
spec 2835 1055 2836
spec 2806 5 2837
spec 2778 1 2838
mp 2750 2839 2309
mp 2720 2840 2309
= 2735 2739
imp 2776 1155
= 127 1882
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2843
imp 2848 2849
imp 2849 2848
imp 2851 89
imp 2850 2852
spec 2262 17 2309
mp 2850 2309 2309
intro 2855
intro 2856
mp 2853 2854 2857
intro 2858
dne 2859
mp 2848 2860 2309
spec 2843 1 2861
mp 2720 2862 2309
subst 1026 1 51 2863 2594
refl 2265
law 2865
subst 2842 51 1 2864 2866
subst 2737 2689 17 2841 2867
subst 2736 2265 17 2868 2866
mp 2732 2733 2869
intro 2870
mp 2731 2309 2871
intro 2872
gen 2873
mp 2722 2727 2874
intro 2875
dne 2876
mp 2708 2309 2877
intro 2878
gen 2879
mp 2702 2704 2880
intro 2881
dne 2882
intro 2883
mp 2284 2309 2884
= 17 1882
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
refl 5
law 2891
subst 1372 5 2279 2309 2892
spec 2277 1 2309
subst 2255 2279 5 2893 2894
mp 2890 2309 2895
intro 2896
gen 2897
mp 2282 2309 2898
intro 2899
dne 2900
intro 2901
mp 2285 2885 2902
intro 2903
gen 2904
mp 2289 2687 2905
intro 2906
spec 2271 1 2309
imp 2276 2270
imp 2270 2276
imp 2910 89
imp 2909 2911
spec 1895 2279 2309
mp 2909 2309 2309
intro 2914
intro 2915
mp 2912 2913 2916
intro 2917
dne 2918
mp 2276 2919 2309
mp 2270 2908 2920
intro 2921
gen 2922
mp 2278 2907 2923
intro 2924
= 1865 2735
imp 2926 89
spec 2268 5 2309
spec 2927 1 2928
mp 2266 2929 2309
mp 89 2309 2930
intro 2931
gen 2932
mp 2268 2309 2933
intro 2934
dne 2935
intro 2936
gen 2937
mp 2272 2925 2938
intro 2939
imp 219 89
s 2735
+ 2942 1
= 2943 2735
imp 2944 89
all 2945
imp 2946 89
spec 196 2265 2309
+ 2735 1
= 2949 2735
imp 2950 89
all 2951
imp 2952 89
+ 2752 51
s 2954
+ 2955 1
= 2956 2954
imp 2957 89
all 2958
imp 2959 89
+ 2954 1
= 2961 5
imp 2962 89
all 2963
imp 2964 89
= 2956 5
imp 2966 89
all 2967
imp 2968 89
imp 2965 2969
imp 2960 2970
* 1055 142
+ 2972 51
s 2973
+ 2974 1
= 2975 17
imp 2976 89
all 2977
imp 2978 89
= 2975 5
imp 2980 89
all 2981
imp 2982 89
imp 123 2983
imp 2979 2984
all 2985
s 2265
spec 140 2987 2309
spec 2986 2265 2988
spec 2971 2265 2989
* 1055 183
+ 2991 1
= 2992 2735
imp 2993 89
all 2994
imp 2995 89
= 2943 2991
imp 2997 89
all 2998
imp 2999 89
* 1055 394
= 2956 3001
imp 3002 89
all 3003
imp 3004 89
+ 3001 1
= 3006 5
imp 3007 89
all 3008
imp 3009 89
imp 3010 2969
imp 3005 3011
* 1055 6
spec 2986 3013 2988
spec 3012 2265 3014
= 2987 3013
= 2942 1
imp 3017 2969
spec 125 2987 2309
spec 3018 3013 3019
+ 5 5
+ 51 3021
+ 51 3022
= 1 2991
= 2991 1
* 2384 2379
* 2384 2480
= 3027 1
+ 2379 2379
+ 2480 2480
= 3030 1
+ 5 2379
+ 51 3032
+ 17 2480
+ 51 3034
= 3035 231
spec 2408 5 2414
refl 3033
law 3038
subst 3036 3032 3022 3037 3039
spec 2484 2379 2485
subst 3031 3033 3023 3040 3041
* 51 2379
+ 3043 3043
* 51 2480
+ 3045 3045
= 3046 1
+ 2379 3043
+ 2480 3045
= 3049 2483
= 3045 1
+ 1224 232
* 51 17
+ 1224 3053
= 3054 1
+ 51 232
+ 51 3053
= 3057 231
spec 56 5 2309
refl 3056
law 3060
subst 3058 232 5 3059 3061
+ 1 3053
= 3054 3063
spec 56 51 2309
refl 3052
law 3066
subst 3064 1224 51 3065 3067
subst 3055 3056 2379 3062 3068
* 51 231
+ 1224 55
= 3070 3071
* 51 8
+ 232 55
= 3073 3074
all 3075
spec 74 51 2309
spec 3076 51 3077
spec 3072 5 3078
subst 3051 3052 2379 3069 3079
refl 3048
law 3081
subst 3050 3043 2379 3080 3082
+ 1 3045
= 3046 3084
refl 3044
law 3086
subst 3085 3043 2379 3080 3087
subst 3047 3048 3029 3083 3088
* 2384 1
+ 55 55
= 3090 3091
* 2379 1
+ 55 59
= 3093 3094
all 3095
spec 80 51 2309
spec 3096 51 3097
spec 3092 2379 3098
subst 3028 3044 3029 3089 3099
subst 3028 3029 3023 3042 3100
* 2384 6
* 2384 183
= 3103 3090
refl 3102
law 3105
subst 3104 6 2379 2515 3106
* 1 183
= 2991 3108
refl 3013
law 3110
subst 3109 1055 2384 2468 3111
subst 3025 3102 3026 3107 3112
subst 3025 3026 3023 3101 3113
subst 3024 3013 3023 3114 3111
+ 3022 51
+ 17 17
+ 51 3117
+ 3118 51
= 3119 1
+ 3021 51
+ 51 3121
+ 3117 51
+ 51 3123
= 3124 231
= 3123 1
+ 5 2395
+ 17 2397
= 3128 25
refl 3127
law 3130
subst 3129 2395 2379 2402 3131
+ 3117 1
+ 17 25
= 3133 3134
= 174 2409
all 3136
spec 23 5 2309
spec 3137 5 3138
spec 3135 51 3139
subst 3126 3127 3032 3132 3140
subst 3126 3032 3022 3037 3141
refl 3122
law 3143
subst 3125 3121 3022 3142 3144
+ 3118 1
+ 51 3133
= 3146 3147
spec 2431 3021 2432
spec 3148 51 3149
subst 3120 3122 3023 3145 3150
s 3022
= 1 3119
+ 3022 0
s 3154
+ 3118 0
s 3156
= 3157 208
add0 3022
law 3159
refl 3155
law 3161
subst 3158 3154 3022 3160 3162
addS 3022 0
law 3164
subst 3120 3155 3152 3163 3165
refl 3116
law 3167
subst 3153 3116 3152 3166 3168
= 2942 208
+ 1 51
= 2735 3171
= 2734 1
* 2384 5
* 2384 17
= 3175 1
+ 232 232
+ 3053 3053
= 3178 1
+ 5 232
+ 17 3053
= 3181 25
refl 3180
law 3183
subst 3182 232 5 3059 3184
= 3178 3063
refl 3177
law 3187
subst 3186 232 5 3059 3188
subst 3179 3180 3021 3185 3189
spec 3092 5 3098
subst 3176 3177 3021 3190 3191
* 1 17
= 2734 3193
refl 2264
law 3195
subst 3194 1055 2384 2468 3196
subst 3173 3174 3021 3192 3197
subst 3172 2264 3021 3198 2866
subst 2737 3121 3022 3142 3199
refl 2987
law 3201
subst 3170 2265 3022 3200 3202
subst 3017 3152 3116 3169 3203
subst 3017 3116 3023 3151 3204
subst 3017 3023 3013 3115 3205
mp 3016 3020 3206
mp 3000 3015 3207
= 2689 2735
imp 3209 89
all 3210
imp 3211 89
= 2992 2264
imp 3213 89
all 3214
imp 3215 89
= 3006 2734
imp 3217 89
all 3218
imp 3219 89
= 2739 5
imp 3221 89
all 3222
imp 3223 89
imp 3224 3010
imp 3220 3225
* 1055 656
+ 3227 1
= 3228 17
imp 3229 89
all 3230
imp 3231 89
= 3228 5
imp 3233 89
all 3234
imp 3235 89
imp 123 3236
imp 3232 3237
all 3238
spec 140 3013 2309
spec 3239 1865 3240
spec 3226 2265 3241
= 3006 2264
imp 3243 89
all 3244
imp 3245 89
imp 2336 3246
imp 1387 3247
= 2739 2264
imp 3249 89
all 3250
imp 3251 89
imp 123 3252
imp 1387 3253
all 3254
= 2739 163
imp 3256 89
all 3257
imp 3258 89
imp 123 3259
imp 1654 3260
all 3261
all 3262
spec 172 1055 2309
spec 3263 1055 3264
spec 3255 6 3265
spec 3248 1 3266
spec 107 1055 2309
mp 1387 3267 3268
spec 654 1 2309
spec 653 5 3270
mp 2941 3271 2309
mp 201 3269 3272
mp 3216 3242 3273
= 2264 1
imp 3275 3224
spec 125 1865 2309
spec 3276 2265 3277
mp 2266 3278 2309
mp 3212 3274 3279
mp 2996 3208 3280
mp 2947 2990 3281
spec 107 2265 2309
mp 2953 3282 3283
mp 2947 2948 3284
mp 89 2309 3285
intro 3286
s 2734
+ 3288 1
= 3289 2734
imp 3290 89
all 3291
imp 3292 89
spec 196 2264 2309
= 2739 2734
imp 3295 89
all 3296
imp 3297 89
s 2752
+ 3299 1
= 3300 2752
imp 3301 89
all 3302
imp 3303 89
= 2753 5
imp 3305 89
all 3306
imp 3307 89
= 3300 5
imp 3309 89
all 3310
imp 3311 89
imp 3308 3312
imp 3304 3313
s 2972
+ 3315 1
= 3316 17
imp 3317 89
all 3318
imp 3319 89
= 3316 5
imp 3321 89
all 3322
imp 3323 89
imp 123 3324
imp 3320 3325
all 3326
s 2264
spec 140 3328 2309
spec 3327 2264 3329
spec 3314 2264 3330
= 2689 2734
imp 3332 89
all 3333
imp 3334 89
= 3289 2264
imp 3336 89
all 3337
imp 3338 89
= 3300 2734
imp 3340 89
all 3341
imp 3342 89
imp 3224 3312
imp 3343 3344
spec 3327 1865 3329
spec 3345 2264 3346
= 3328 1865
= 3288 1
imp 3349 3312
spec 125 3328 2309
spec 3350 1865 3351
= 1 2264
refl 1865
law 3354
subst 3353 1865 2265 2309 3355
subst 2736 2265 3022 3200 2866
s 3021
= 1 3123
+ 3021 0
s 3360
+ 3117 0
s 3362
= 3363 208
add0 3021
law 3365
refl 3361
law 3367
subst 3364 3360 3021 3366 3368
addS 3021 0
law 3370
subst 3126 3361 3358 3369 3371
refl 3121
law 3373
subst 3359 3121 3358 3372 3374
= 3288 208
refl 3328
law 3377
subst 3376 2264 3021 3198 3378
subst 3349 3358 3121 3375 3379
subst 3349 3121 3022 3142 3380
subst 3349 3022 2265 3357 3381
subst 3349 2265 1865 3356 3382
mp 3348 3352 3383
mp 3339 3347 3384
spec 3255 1 3265
spec 3254 5 3386
mp 1387 3387 3268
mp 219 3388 2309
mp 3335 3385 3389
mp 3293 3331 3390
spec 107 2264 2309
mp 3298 3391 3392
mp 3293 3294 3393
mp 89 2309 3394
intro 3395
mp 2941 3287 3396
intro 3397
dne 3398
intro 3399
gen 3400
gen 3401
mp 2269 2940 3402
intro 3403
imp 2720 1878
spec 1880 5 2309
spec 3405 1 3406
mp 1877 3407 2309
= 1865 17
imp 3409 89
all 3410
imp 3411 89
imp 2889 3412
imp 3412 2889
imp 3414 89
imp 3413 3415
spec 1895 5 2309
mp 3414 2309 2309
intro 3418
intro 3419
mp 3416 3417 3420
intro 3421
dne 3422
imp 206 3412
imp 3412 206
imp 3425 89
imp 3424 3426
= 1865 127
imp 3428 89
all 3429
imp 3430 89
imp 206 3431
imp 3431 206
imp 3433 89
imp 3432 3434
imp 3435 89
imp 2720 3436
= 70 142
imp 3438 89
all 3439
imp 3440 89
imp 206 3441
imp 3441 206
imp 3443 89
imp 3442 3444
imp 3445 89
imp 2239 3446
all 3447
spec 2217 5 2309
spec 3448 1055 3449
spec 3437 1 3450
mp 1877 3451 2309
mp 3424 2309 2309
intro 3453
intro 3454
mp 3427 3452 3455
intro 3456
dne 3457
mp 206 3458 2309
mp 3412 3423 3459
mp 2889 2309 3460
intro 3461
mp 207 3408 3462
intro 3463
gen 3464
intro 3465
mp 2258 2309 3466
imp 1877 89
all 3468
spec 1853 1 2309
spec 1852 1055 3470
= 0 51
= 231 51
imp 3473 89
all 3474
imp 3475 89
= 0 1
imp 3477 89
imp 340 3478
spec 204 0 2309
spec 3479 51 3480
spec 335 0 2309
mp 3476 3481 3482
imp 2720 1155
spec 3484 1 2309
mp 1877 3485 2309
imp 2720 206
all 3487
imp 2889 3488
imp 3488 2889
imp 3490 89
imp 3489 3491
spec 2253 5 2309
mp 3489 2309 2309
intro 3494
intro 3495
mp 3492 3493 3496
intro 3497
dne 3498
mp 2889 3499 2309
spec 3487 1 3500
mp 1877 3501 2309
subst 1026 1 0 3502 2594
subst 3477 1 51 3486 3503
mp 3472 3483 3504
mp 89 2309 3505
intro 3506
gen 3507
mp 3469 3471 3508
intro 3509
dne 3510
intro 3511
intro 3512
mp 2259 3467 3513
intro 3514
gen 3515
mp 2263 3404 3516
intro 3517
+ 17 2264
+ 0 1865
= 3519 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
+ 127 69
+ 0 70
= 3528 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 1849 206
all 3537
imp 340 3538
imp 3536 3539
spec 2245 1 2309
spec 2244 0 3541
spec 3540 1055 3542
imp 1890 3527
spec 2028 1055 2309
spec 3544 1 3545
mp 1890 3546 2658
mp 3527 3543 3547
= 2384 1055
spec 1858 51 2309
subst 1392 1055 2384 2468 2674
mp 3549 3550 3551
intro 3552
mp 1860 3548 3553
intro 3554
mp 2249 2309 3555
mp 1892 2309 2309
intro 3557
intro 3558
mp 1894 2651 3559
intro 3560
dne 3561
imp 3527 1890
spec 1912 1055 2309
spec 3563 1 3564
+ 127 2264
= 3566 3520
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
+ 142 2264
+ 17 1865
= 3574 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
spec 3487 1 2309
mp 1877 3583 2309
+ 127 1865
= 3519 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
= 3566 3575
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 3592
all 3600
spec 1936 1055 2309
spec 3601 1 3602
spec 3600 5 3603
+ 142 1865
= 3519 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 2720 3612
+ 270 349
= 1902 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 2239 3621
all 3622
spec 1993 5 2309
spec 3623 1055 3624
spec 3613 1 3625
mp 1877 3626 2309
mp 3592 3604 3627
subst 3582 1 0 3584 3628
mp 3573 2309 3629
intro 3630
gen 3631
mp 3469 3471 3632
intro 3633
dne 3634
mp 3527 3565 3635
mp 1890 3562 3636
intro 3637
mp 2250 3556 3638
intro 3639
gen 3640
mp 2254 3518 3641
intro 3642
= 760 17
imp 3644 89
all 3645
imp 3646 89
= 184 142
imp 3648 89
all 3649
imp 3650 89
imp 1791 119
imp 3651 3652
imp 2081 3653
all 3654
spec 2071 5 2309
spec 3655 1 3656
spec 2069 17 3657
+ 270 163
= 3659 1983
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
+ 607 1916
= 1915 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
+ 607 1914
= 3675 1917
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 1924
imp 3674 3683
+ 142 2154
+ 127 2156
= 3685 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
+ 127 2154
+ 17 2156
= 3694 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
= 3685 3695
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3702 3709
imp 3693 3710
all 3711
all 3712
spec 2093 5 2309
spec 3713 1 3714
spec 2091 127 3715
spec 3684 17 3716
imp 1786 2790
= 1820 270
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 518 3723
imp 3724 89
imp 588 3725
imp 3726 89
imp 3718 3727
imp 3728 89
= 1925 3667
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3729 3736
imp 1187 2818
= 1838 607
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 474 3743
imp 3744 89
imp 269 3745
imp 3746 89
imp 3738 3747
imp 3748 89
+ 614 349
= 1902 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3749 3757
all 3758
spec 1993 127 2309
spec 3759 5 3760
spec 3737 1 3761
mp 2239 3762 2309
mp 3621 3717 3763
mp 3666 3764 2309
mp 1990 3658 3765
mp 2236 2309 2309
intro 3767
intro 3768
mp 2238 2309 3769
intro 3770
dne 3771
= 231 394
imp 3773 89
all 3774
imp 3775 89
= 231 656
imp 3777 89
all 3778
imp 3779 89
imp 2366 340
imp 3780 3781
imp 123 340
imp 269 3783
all 3784
spec 140 51 2309
spec 3785 183 3786
spec 3782 5 3787
= 2 127
imp 3789 89
all 3790
imp 3791 89
imp 112 335
spec 190 0 2309
spec 3793 17 3794
spec 112 17 2309
mp 3792 3795 3796
mp 3776 3788 3797
mp 3647 3798 2309
mp 269 3772 3799
mp 474 2309 2309
intro 3801
intro 3802
mp 2234 3800 3803
intro 3804
dne 3805
mp 474 3766 3806
mp 3647 3807 2309
intro 3808
gen 3809
intro 3810
intro 3811
gen 3812
gen 3813
gen 3814
mp 2246 3643 3815
intro 3816
+ 142 163
= 3818 1903
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
+ 0 1916
= 1925 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 1212
spec 1912 5 2309
spec 3834 17 3835
+ 270 1914
= 3837 1917
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
+ 17 1996
= 3845 2009
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 2081 3852
all 3853
spec 1936 5 2309
spec 3854 1 3855
spec 1934 17 3856
+ 270 1916
= 1925 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 1831 3865
imp 1187 2790
= 1838 270
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 474 3872
imp 3873 89
imp 269 3874
imp 3875 89
imp 3867 3876
imp 3877 89
+ 607 349
= 1902 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3878 3886
all 3887
spec 1993 17 2309
spec 3888 5 3889
spec 3866 1 3890
mp 1849 3891 2309
mp 1990 3857 3892
subst 3844 1 0 2309 3893
mp 3825 3836 3894
intro 3895
mp 2210 2309 3896
imp 1786 206
= 1820 0
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 518 3903
imp 3904 89
imp 588 3905
imp 3906 89
imp 3898 3907
imp 3908 89
imp 3909 89
all 3910
imp 2206 89
all 3912
imp 3913 89
spec 1853 0 2309
spec 3914 5 3915
= 127 0
imp 3917 206
+ 1916 5
= 3919 0
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 1791 3924
imp 3925 89
imp 455 3926
imp 3927 89
imp 3918 3928
imp 3929 89
imp 3930 206
spec 2208 17 2309
spec 3931 1 3932
mp 3909 3933 2309
= 3837 3826
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 119
imp 119 3941
imp 3943 89
imp 3942 3944
= 17 142
imp 3917 3946
= 760 142
imp 3948 89
all 3949
imp 3950 89
+ 1916 127
= 3952 270
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 455 3959
imp 3960 89
imp 3947 3961
imp 3962 89
+ 607 1996
+ 0 1999
= 3964 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 1958
imp 1958 3972
imp 3974 89
imp 3973 3975
imp 3976 89
imp 3930 3977
imp 3963 3978
= 5 270
imp 2122 3980
= 2129 607
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 606 3986
imp 3987 89
imp 2128 3988
imp 3989 89
imp 3981 3990
imp 3991 89
imp 2122 206
= 2142 0
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 1951 3998
imp 3999 89
imp 2128 4000
imp 4001 89
imp 3993 4002
imp 4003 89
+ 614 2154
+ 0 2156
= 4005 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 119
imp 119 4013
imp 4015 89
imp 4014 4016
imp 4017 89
imp 4004 4018
imp 3992 4019
all 4020
= 270 0
= 5 607
imp 4022 4023
= 231 607
imp 4025 89
all 4026
imp 4027 89
+ 2156 17
= 4029 614
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 778 4034
imp 4035 89
imp 4028 4036
imp 4037 89
imp 4024 4038
imp 4039 89
imp 4022 1372
= 7 607
imp 4042 89
all 4043
imp 4044 89
+ 2156 5
= 4046 127
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4028 4053
imp 4054 89
imp 4041 4055
imp 4056 89
* 614 5
+ 785 4058
* 614 1
+ 142 4060
= 4059 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 119
imp 119 4068
imp 4070 89
imp 4069 4071
imp 4072 89
imp 4057 4073
imp 4040 4074
all 4075
all 4076
= 607 0
imp 4078 2123
= 231 614
imp 4080 89
all 4081
imp 4082 89
+ 4060 17
= 4084 142
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 1446 4089
imp 4090 89
imp 4083 4091
imp 4092 89
imp 4079 4093
imp 4094 89
imp 4078 1372
= 7 614
imp 4097 89
all 4098
imp 4099 89
+ 4060 5
= 4101 127
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4100 4106
imp 4107 89
imp 4083 4108
imp 4109 89
imp 4096 4110
imp 4111 89
* 785 5
+ 270 4113
* 785 1
+ 142 4115
= 4114 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 119
imp 119 4123
imp 4125 89
imp 4124 4126
imp 4127 89
imp 4112 4128
imp 4095 4129
all 4130
all 4131
all 4132
spec 2175 17 2309
spec 4133 127 4134
spec 4077 0 4135
spec 4021 5 4136
spec 3979 1 4137
mp 2189 4138 2309
mp 3909 4139 2309
mp 3942 2309 2309
intro 4141
intro 4142
mp 3945 4140 4143
intro 4144
dne 4145
= 349 142
imp 4147 89
all 4148
imp 4149 89
= 1916 5
imp 4151 89
all 4152
imp 4153 89
= 3845 3965
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4154 4161
spec 2028 17 2309
spec 4162 127 4163
mp 4150 4164 2309
mp 3941 4146 4165
subst 1958 1 0 3934 4166
mp 1187 2309 4167
intro 4168
gen 4169
mp 3911 3916 4170
intro 4171
dne 4172
intro 4173
mp 2211 3897 4174
intro 4175
intro 4176
gen 4177
gen 4178
gen 4179
mp 2218 3817 4180
intro 4181
= 0 0
imp 1187 4183
+ 70 0
= 4185 0
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 269 4190
imp 4191 89
imp 269 4192
imp 4193 89
imp 4184 4194
imp 4195 89
= 2178 0
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 835 4201
imp 4202 89
imp 588 4203
imp 4204 89
imp 1787 4205
imp 4206 89
imp 3909 119
imp 4207 4208
imp 3917 1187
+ 1916 17
= 4211 0
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 3651 4216
imp 4217 89
imp 455 4218
imp 4219 89
imp 4210 4220
imp 4221 89
imp 3930 119
imp 4222 4223
all 4224
all 4209
all 4226
spec 2194 0 2309
spec 4227 5 4228
spec 4225 1 4229
spec 4209 0 4230
mp 2206 4231 2309
refl 0
law 4233
intro 4234
mp 4184 2309 4235
mp 269 2309 2309
* 5 0
+ 4238 0
= 4239 0
spec 4187 0 2309
* 17 0
+ 4242 0
= 4243 1
+ 0 0
add0 0
law 4246
+ 1 0
= 4243 4248
mul0 5
law 4250
refl 4239
law 4252
subst 4249 4238 0 4251 4253
subst 4244 4245 0 4247 4254
mp 4240 4241 4255
intro 4256
mp 4189 4237 4257
intro 4258
intro 4259
mp 4193 4236 4260
intro 4261
mp 4196 4232 4262
intro 4263
gen 4264
gen 4265
mp 2209 4182 4266
intro 4267
imp 1786 89
imp 3951 2180
imp 4270 89
= 4211 270
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 3651 4276
imp 4277 89
= 127 17
imp 1941 4273
imp 4280 89
imp 4279 89
imp 119 4282
= 657 270
imp 4284 89
all 4285
imp 4286 89
+ 1914 127
= 4288 270
imp 4289 89
imp 4287 4290
imp 4291 89
+ 658 1
= 4293 607
imp 4294 89
all 4295
imp 4296 89
* 270 17
+ 4298 142
= 4299 607
imp 4300 89
imp 4297 4301
imp 4302 89
+ 1996 1
= 4304 607
imp 4305 89
imp 4045 4306
imp 4307 89
= 142 1
imp 4309 89
imp 37 4310
imp 4311 89
imp 4308 4312
imp 4303 4313
+ 890 1
= 4315 614
imp 4316 89
all 4317
imp 4318 89
* 607 127
+ 4320 270
= 4321 614
imp 4322 89
imp 4319 4323
imp 4324 89
+ 2154 1
= 4326 614
imp 4327 89
imp 4100 4328
imp 4329 89
= 270 1
imp 4331 89
imp 1957 4332
imp 4333 89
imp 4330 4334
imp 4325 4335
all 4336
= 760 785
imp 4338 89
all 4339
imp 4340 89
* 614 142
+ 4342 17
= 4343 785
imp 4344 89
imp 4341 4345
imp 4346 89
= 7 785
imp 4348 89
all 4349
imp 4350 89
+ 4058 1
= 4352 785
imp 4353 89
imp 4351 4354
imp 4355 89
= 142 5
imp 4357 1959
imp 4358 89
imp 4356 4359
imp 4347 4360
all 4361
all 4362
= 760 818
imp 4364 89
all 4365
imp 4366 89
* 785 127
+ 4368 17
= 4369 818
imp 4370 89
imp 4367 4371
imp 4372 89
= 7 818
imp 4374 89
all 4375
imp 4376 89
+ 4113 1
= 4378 818
imp 4379 89
imp 4377 4380
imp 4381 89
imp 4382 1961
imp 4373 4383
all 4384
all 4385
all 4386
v n10
= 1943 4388
imp 4389 89
imp 1941 4390
imp 4391 89
= 1952 4388
imp 4393 89
imp 1951 4394
imp 4395 89
imp 4396 1961
imp 4392 4397
all 4398
all 4399
all 4400
all 4401
spec 1968 270 2309
spec 4402 142 4403
spec 4387 5 4404
spec 4363 127 4405
spec 4337 1 4406
spec 4314 17 4407
mp 4292 4408 2309
mp 4281 4409 2309
mp 4279 2309 2309
intro 4411
intro 4412
mp 4283 4410 4413
intro 4414
dne 4415
intro 4416
mp 1941 2309 2309
mp 4272 4418 2309
intro 4419
mp 4281 4417 4420
mp 4279 2309 4421
intro 4422
gen 4423
mp 4274 2309 4424
intro 4425
dne 4426
intro 4427
mp 4275 2309 2309
intro 4429
intro 4430
mp 4277 2309 4431
intro 4432
dne 4433
mp 4275 4428 4434
intro 4435
mp 3651 2309 2309
intro 4437
intro 4438
mp 4277 2309 4439
intro 4440
dne 4441
mp 3651 4436 4442
intro 4443
= 5 142
imp 3917 4445
imp 455 4278
imp 4447 89
imp 4446 4448
mp 4447 2309 2309
intro 4450
intro 4451
mp 4449 2309 4452
intro 4453
dne 4454
= 0 127
imp 4456 89
= 2 142
imp 4458 89
all 4459
imp 4460 89
imp 3478 340
imp 112 4462
spec 225 0 2309
spec 4463 127 4464
spec 112 127 2309
mp 4461 4465 4466
subst 206 0 127 2309 4234
mp 3917 2309 4468
intro 4469
mp 4457 4467 4470
mp 455 4455 4471
mp 4278 4444 4472
intro 4473
mp 3951 2309 2309
mp 2179 4475 2309
intro 4476
mp 4271 4474 4477
mp 37 2309 4478
intro 4479
gen 4480
mp 2181 2309 4481
intro 4482
dne 4483
intro 4484
mp 2182 2309 2309
intro 4486
intro 4487
mp 2184 2309 4488
intro 4489
dne 4490
mp 2182 4485 4491
intro 4492
mp 835 2309 2309
intro 4494
intro 4495
mp 2184 2309 4496
intro 4497
dne 4498
mp 835 4493 4499
intro 4500
mp 2186 2309 2309
intro 4502
intro 4503
mp 2188 2309 4504
intro 4505
dne 4506
= 0 17
imp 4508 89
spec 4463 17 4464
mp 3792 4510 3796
subst 206 0 17 2309 4234
mp 1786 2309 4512
intro 4513
mp 4509 4511 4514
mp 588 4507 4515
mp 2185 4501 4516
mp 119 2309 4517
intro 4518
mp 1819 2309 2309
intro 4520
intro 4521
mp 1830 2309 4522
intro 4523
dne 4524
mp 1786 4525 2309
subst 1026 1 127 4526 2594
mp 2177 2309 2309
intro 4528
intro 4529
mp 2188 2309 4530
intro 4531
dne 4532
mp 1786 4533 2309
subst 1958 127 1 4527 4534
mp 119 2309 4535
intro 4536
mp 4269 4519 4537
intro 4538
dne 4539
intro 4540
intro 4541
gen 4542
gen 4543
gen 4544
gen 4545
mp 2195 4268 4546
intro 4547
imp 2122 89
+ 142 4058
+ 17 4060
= 4550 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4045 1958
imp 1665 4559
imp 4558 4560
+ 127 4113
+ 17 4115
= 4562 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4100 119
imp 1446 4571
imp 4570 4572
all 4573
spec 2071 142 2309
spec 4574 5 4575
spec 4561 1 4576
= 2155 3695
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
+ 270 2156
= 3694 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
+ 607 4060
= 4550 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
+ 607 4058
= 4601 4551
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 4558
imp 4600 4609
+ 127 4115
= 4114 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
= 4114 4563
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4570 4625
imp 4618 4626
all 4627
* 818 5
+ 142 4629
* 818 1
+ 127 4631
= 4630 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
+ 127 4629
+ 17 4631
= 4640 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
= 4630 4641
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4648 4655
imp 4639 4656
all 4657
all 4658
spec 2093 142 2309
spec 4659 5 4660
spec 4628 127 4661
spec 4610 1 4662
imp 4022 2790
= 4046 270
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4045 4669
imp 4670 89
imp 4028 4671
imp 4672 89
imp 4664 4673
imp 4674 89
+ 17 4058
= 4676 4593
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4675 4683
spec 3759 142 3760
spec 4684 5 4685
mp 2140 4686 2309
mp 4592 4663 4687
+ 270 4060
= 4601 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
+ 270 4058
= 4697 4551
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 4608
imp 4696 4705
+ 614 4113
= 4707 4611
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
= 4707 4563
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4570 4721
imp 4714 4722
all 4723
spec 4659 127 4660
spec 4724 17 4725
spec 4706 1 4726
mp 2164 4727 2309
+ 17 2154
= 4729 2157
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
+ 127 4058
= 4737 4551
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
+ 127 4060
= 4676 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4744 4752
+ 17 4113
= 4754 4611
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4570 4761
all 4762
spec 1936 142 2309
spec 4763 1 4764
spec 4753 17 4765
imp 4022 1655
= 4046 142
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4045 4772
imp 4773 89
imp 4028 4774
imp 4775 89
imp 4767 4776
imp 4777 89
= 4676 4689
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4778 4785
spec 3888 142 3889
spec 4786 1 4787
mp 2153 4788 2309
mp 4736 4766 4789
mp 3709 4728 4790
mp 4584 4688 4791
mp 3702 4577 4792
mp 2137 2309 2309
intro 4794
intro 4795
mp 2139 2309 4796
intro 4797
dne 4798
= 0 142
imp 4800 89
= 2 270
imp 4802 89
all 4803
imp 4804 89
spec 4463 142 4464
spec 112 142 2309
mp 4805 4806 4807
subst 206 0 142 2309 4234
mp 2122 2309 4809
intro 4810
mp 4801 4808 4811
mp 2128 4799 4812
mp 606 2309 2309
intro 4814
intro 4815
mp 2135 4813 4816
intro 4817
dne 4818
mp 606 4793 4819
mp 2150 2309 2309
intro 4821
intro 4822
mp 2152 2309 4823
intro 4824
dne 4825
mp 2128 4826 4812
mp 1951 2309 2309
intro 4828
intro 4829
mp 2148 4827 4830
intro 4831
dne 4832
mp 1951 4820 4833
mp 119 2309 4834
intro 4835
mp 2141 2309 2309
intro 4837
intro 4838
mp 2152 2309 4839
intro 4840
dne 4841
mp 2122 4842 2309
subst 1026 1 17 4843 2594
+ 270 2105
+ 142 48
= 4845 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 4279
imp 4279 4853
imp 4855 89
imp 4854 4856
+ 607 2105
= 4858 2107
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 4309
imp 4309 4865
imp 4867 89
imp 4866 4868
imp 4869 89
spec 2120 127 2309
spec 4870 17 4871
mp 4854 2309 2309
intro 4873
intro 4874
mp 4857 4872 4875
intro 4876
dne 4877
+ 607 69
+ 270 70
= 4879 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
subst 4887 142 0 2309 2309
mp 4853 4878 4888
subst 4309 17 1 4844 4889
mp 2124 2309 2309
intro 4891
intro 4892
mp 2139 2309 4893
intro 4894
dne 4895
mp 2122 4896 2309
subst 1958 127 1 4890 4897
mp 119 2309 4898
intro 4899
mp 4549 4836 4900
intro 4901
dne 4902
intro 4903
mp 2165 2309 4904
= 3694 2157
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
= 2155 3686
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
= 4601 4061
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4558 4608
imp 4926 4927
spec 4724 5 4725
spec 4928 17 4929
= 4676 4061
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4558 4937
spec 4763 5 4764
spec 4938 127 4939
mp 4592 4940 4687
mp 4919 4930 4941
subst 1372 5 1 2309 2892
subst 4785 1 5 4943 4789
mp 4912 4942 4944
intro 4945
mp 2166 4905 4946
intro 4947
intro 4948
intro 4949
gen 4950
gen 4951
gen 4952
gen 4953
gen 4954
mp 2176 4548 4955
intro 4956
* 0 17
+ 142 4958
= 4959 1
= 2106 1
add0 17
law 4962
= 2106 128
spec 49 1 2309
refl 2107
law 4966
subst 4964 48 0 4965 4967
subst 4961 2501 17 4963 4968
subst 4960 2107 17 4969 2309
= 1 4959
+ 127 0
add0 127
law 4973
= 4959 143
spec 49 5 2309
refl 2106
law 4977
subst 4975 2105 0 4976 4978
subst 4960 4972 127 4974 4979
subst 4971 2106 127 4980 4978
subst 4309 2106 17 4970 4981
mp 4279 2309 4982
intro 4983
gen 4984
mp 2110 2309 4985
intro 4986
dne 4987
mp 37 2309 4988
intro 4989
gen 4990
mp 2113 2309 4991
intro 4992
dne 4993
intro 4994
mp 2115 2309 4995
+ 142 2105
= 4997 2107
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
+ 17 2105
= 5005 2107
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
spec 2103 0 2309
spec 5012 5 5013
subst 5004 5 1 2309 5014
intro 5015
mp 2116 4996 5016
intro 5017
gen 5018
gen 5019
mp 2121 4957 5020
intro 5021
+ 5 4242
+ 5 70
= 5023 5024
imp 5025 89
all 5026
imp 5027 89
spec 2100 0 2309
+ 1 4238
= 5030 5030
spec 5026 0 2309
refl 5030
law 5033
mp 5031 5032 5034
intro 5035
mp 5028 5029 5036
intro 5037
gen 5038
gen 5039
mp 2104 5022 5040
intro 5041
= 4697 4061
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
+ 270 4115
= 4707 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
+ 785 4629
+ 607 4631
= 5057 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
* 785 148
+ 614 5066
= 5067 5049
imp 5068 89
all 5069
imp 5070 89
spec 5063 150 2309
* 614 150
+ 607 5073
* 614 25
+ 142 5075
= 5074 5076
spec 5069 25 2309
= 5067 1
* 614 127
+ 607 5080
+ 5081 4058
* 785 142
+ 614 5083
* 785 17
+ 5084 5085
= 5086 1
* 614 17
+ 270 5088
+ 5089 4058
+ 607 4368
+ 5091 5085
= 5092 1
+ 4697 5088
+ 607 5085
+ 5095 4368
= 5096 1
+ 4061 5088
+ 4114 4368
= 5099 1
* 1 614
* 17 614
+ 5102 142
+ 5101 5103
* 785 150
+ 270 5105
= 1 5106
= 5106 1
+ 5101 5102
+ 142 5109
* 5 785
* 127 785
+ 5111 5112
+ 270 5113
= 5114 1
+ 142 5102
+ 5101 5116
+ 270 5112
+ 5111 5118
+ 5111 1
= 5119 5120
+ 270 1
+ 1 270
= 5122 5123
spec 15 142 2309
spec 5124 5102 5125
refl 5117
law 5127
subst 5121 5116 5103 5126 5128
+ 270 5120
+ 5111 5122
= 5130 5131
+ 607 8
+ 607 1
+ 5 5134
= 5133 5135
all 5136
spec 34 142 2309
spec 5137 5101 5138
spec 5132 5102 5139
subst 5115 5117 5104 5129 5140
= 5106 5122
= 5105 1
* 614 42
* 785 2057
= 5145 1
+ 4060 5088
+ 4113 4368
= 5148 1
+ 5101 5088
+ 5111 4368
= 5151 5120
* 1 785
= 4115 5153
spec 66 614 2309
spec 5154 17 5155
refl 5150
law 5157
subst 5152 5088 5102 5156 5158
+ 1 4368
= 5148 5160
spec 5154 1 5155
refl 5147
law 5163
subst 5161 4060 5101 5162 5164
subst 5149 5150 5109 5159 5165
* 785 8
+ 4113 4115
= 5167 5168
* 818 8
+ 4629 4631
= 5170 5171
all 5172
spec 74 614 2309
spec 5173 1 5174
spec 5169 17 5175
subst 5146 5147 5109 5166 5176
= 5105 4115
+ 1 127
= 128 5179
spec 15 17 2309
spec 5180 1 5181
refl 5075
law 5183
subst 5178 25 42 5182 5184
subst 5143 5144 5109 5177 5185
refl 5076
law 5187
subst 5142 5075 5109 5186 5188
subst 5108 5110 5104 5141 5189
subst 5107 5076 5104 5190 5188
+ 5101 142
+ 5192 5102
+ 5111 270
+ 5194 5112
= 5195 1
+ 5194 1
= 5197 5131
* 17 818
+ 5199 5
+ 5200 1
+ 5199 8
= 5201 5202
all 5203
spec 23 5101 2309
spec 5204 142 5205
spec 5198 5102 5206
subst 5196 5117 5104 5129 5207
+ 5192 5088
+ 5194 4368
= 5210 5197
refl 5209
law 5212
subst 5211 5088 5102 5156 5213
= 5099 5160
= 4114 1
+ 142 5101
spec 5124 5101 5125
= 4114 5122
refl 4061
law 5220
subst 5219 4060 5101 5162 5221
subst 5216 5217 5192 5218 5222
refl 5098
law 5224
subst 5215 4061 5192 5223 5225
subst 5100 5209 5193 5214 5226
subst 5100 5193 5104 5208 5227
subst 5100 5104 5076 5191 5228
= 5096 5160
refl 5094
law 5231
subst 5230 4697 4061 2309 5232
subst 5097 5098 5076 5229 5233
* 5 614
+ 5102 270
+ 5235 5236
= 1 5096
+ 5235 270
+ 5239 5102
* 17 785
+ 5241 607
+ 5242 5112
= 5243 1
+ 270 5102
+ 5235 5245
+ 607 5112
+ 5241 5247
+ 5241 1
= 5248 5249
+ 1 607
= 5134 5251
spec 15 270 2309
spec 5252 5102 5253
refl 5246
law 5255
subst 5250 5245 5236 5254 5256
+ 5242 1
+ 5241 5134
= 5258 5259
* 127 818
+ 5261 5
+ 5262 1
+ 5261 8
= 5263 5264
all 5265
spec 23 5235 2309
spec 5266 270 5267
spec 5260 5102 5268
subst 5244 5246 5237 5257 5269
+ 5239 5088
+ 5242 4368
= 5272 5258
refl 5271
law 5274
subst 5273 5088 5102 5156 5275
= 5095 1
+ 270 5235
spec 5252 5235 5253
= 5095 5134
spec 5154 5 5155
refl 4697
law 5282
subst 5280 4058 5235 5281 5283
subst 5277 5278 5239 5279 5284
subst 5230 4697 5239 5285 5232
subst 5097 5271 5240 5276 5286
subst 5097 5240 5237 5270 5287
subst 5238 5094 5237 5288 5232
+ 5236 5235
+ 5112 607
+ 5291 5241
= 5292 1
+ 5102 5239
+ 5112 5249
+ 5112 1
+ 5241 5296
= 5295 5297
* 142 818
+ 5299 8
+ 5299 1
+ 5 5301
= 5300 5302
all 5303
spec 34 5102 2309
spec 5304 5235 5305
spec 5298 270 5306
+ 5102 5278
+ 607 5241
+ 5112 5309
= 5310 5296
refl 5308
law 5312
subst 5311 5278 5239 5279 5313
+ 5291 1
+ 5112 5134
= 5315 5316
+ 5299 5
+ 5318 1
= 5319 5300
all 5320
spec 23 5102 2309
spec 5321 270 5322
spec 5317 5235 5323
subst 5293 5308 5294 5314 5324
subst 5293 5294 5237 5307 5325
+ 5236 4058
+ 5291 5085
= 5328 5315
refl 5327
law 5330
subst 5329 4058 5235 5281 5331
+ 1 5085
= 5092 5333
= 5091 1
= 5091 5134
refl 5089
law 5337
subst 5336 5088 5102 5156 5338
subst 5335 5245 5236 5254 5339
refl 5090
law 5341
subst 5334 5089 5236 5340 5342
subst 5093 5327 5290 5332 5343
subst 5093 5290 5237 5326 5344
subst 5093 5237 5094 5289 5345
subst 5093 5094 5076 5234 5346
= 5086 5333
refl 5082
law 5349
subst 5348 5081 5089 2309 5350
subst 5087 5090 5076 5347 5351
* 127 614
+ 5353 607
+ 5235 5354
= 1 5086
+ 5354 5235
* 142 785
+ 5358 614
+ 5359 5241
= 5360 1
+ 5235 607
+ 5353 5362
+ 5358 5249
+ 5358 1
+ 5241 5365
= 5364 5366
* 270 818
+ 5368 8
+ 5368 1
+ 5 5370
= 5369 5371
all 5372
spec 34 5353 2309
spec 5373 5235 5374
spec 5367 607 5375
+ 607 5235
+ 5353 5377
+ 614 5241
+ 5358 5379
= 5380 5365
+ 614 1
+ 1 614
= 5382 5383
spec 15 607 2309
spec 5384 5235 5385
refl 5378
law 5387
subst 5381 5377 5362 5386 5388
+ 5359 1
+ 5358 5382
= 5390 5391
+ 5368 5
+ 5393 1
= 5394 5369
all 5395
spec 23 5353 2309
spec 5396 607 5397
spec 5392 5235 5398
subst 5361 5378 5363 5389 5399
subst 5361 5363 5355 5376 5400
+ 5354 4058
+ 5359 5085
= 5403 5390
refl 5402
law 5405
subst 5404 4058 5235 5281 5406
= 5084 1
+ 607 5353
spec 5384 5353 5385
= 5084 5382
spec 5154 127 5155
refl 5081
law 5413
subst 5411 5080 5353 5412 5414
subst 5408 5409 5354 5410 5415
subst 5348 5081 5354 5416 5350
subst 5087 5402 5357 5407 5417
subst 5087 5357 5355 5401 5418
subst 5356 5082 5355 5419 5350
+ 5235 5353
+ 607 5421
+ 5241 5358
+ 614 5423
= 5424 1
+ 5235 5409
+ 614 5358
+ 5241 5427
= 5428 5249
refl 5426
law 5430
subst 5429 5409 5354 5410 5431
+ 614 5249
+ 5241 5382
= 5433 5434
+ 785 8
+ 785 1
+ 5 5437
= 5436 5438
all 5439
spec 34 607 2309
spec 5440 5235 5441
spec 5435 5353 5442
subst 5425 5426 5355 5432 5443
= 5067 5382
= 5066 1
* 614 2057
* 785 1995
= 5448 1
+ 4058 5080
+ 5085 5083
= 5451 1
+ 5235 5080
+ 5241 5083
= 5454 5249
refl 5453
law 5456
subst 5455 5080 5353 5412 5457
+ 1 5083
= 5451 5459
refl 5450
law 5461
subst 5460 4058 5235 5281 5462
subst 5452 5453 5421 5458 5463
* 785 25
+ 5085 4115
= 5465 5466
spec 5173 5 5174
spec 5467 127 5468
subst 5449 5450 5421 5464 5469
= 5066 4115
+ 1 142
= 143 5472
spec 15 127 2309
spec 5473 5 5474
refl 5073
law 5476
subst 5471 150 2057 5475 5477
subst 5446 5447 5421 5470 5478
refl 5074
law 5480
subst 5445 5073 5421 5479 5481
subst 5079 5422 5355 5444 5482
subst 5079 5355 5082 5420 5483
subst 5079 5082 5076 5352 5484
mp 5077 5078 5485
intro 5486
mp 5071 5072 5487
intro 5488
mp 5065 2309 5489
intro 5490
gen 5491
mp 5045 2309 5492
intro 5493
dne 5494
mp 5056 2309 5495
intro 5496
gen 5497
mp 5048 2309 5498
intro 5499
dne 5500
mp 4926 2309 5501
intro 5502
gen 5503
mp 2012 2309 5504
intro 5505
dne 5506
mp 4919 2309 5507
intro 5508
gen 5509
mp 2015 2309 5510
intro 5511
dne 5512
intro 5513
intro 5514
gen 5515
gen 5516
gen 5517
gen 5518
mp 2094 5042 5519
intro 5520
imp 375 1958
imp 136 5522
spec 229 5 2309
spec 5523 1 5524
+ 5 142
= 760 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 136
imp 2088 5531
+ 5 270
= 184 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 123
imp 3702 5538
all 5539
spec 2065 17 2309
spec 5540 5 5541
spec 5532 1 5542
mp 1924 5543 2309
= 128 2057
imp 5545 89
all 5546
imp 5547 89
imp 730 2336
imp 3951 5549
spec 2369 17 2371
spec 5550 42 5551
mp 835 5552 2309
spec 5546 1 2309
mp 2400 5554 5182
intro 5555
mp 5548 5553 5556
mp 2061 5544 5557
mp 123 5525 5558
= 7 1998
imp 5560 89
all 5561
imp 5562 89
= 184 5526
imp 5564 89
all 5565
imp 5566 89
imp 5567 123
imp 2081 5568
spec 5540 1 5541
spec 5569 5 5570
+ 142 1999
= 3845 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 2088 5579
= 4729 3686
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 3702 5587
all 5588
spec 1936 17 2309
spec 5589 5 5590
spec 5580 1 5591
mp 1924 5592 2309
mp 1933 5571 5593
= 128 1998
imp 5595 89
all 5596
imp 5597 89
imp 730 201
imp 3651 5599
imp 123 2336
imp 3647 5601
all 5602
spec 140 208 2309
spec 5603 17 5604
spec 5600 278 5605
mp 518 5606 2309
= 18 278
spec 5596 5 2309
spec 5180 5 5181
mp 5608 5609 5610
intro 5611
mp 5598 5607 5612
mp 5563 5594 5613
mp 219 5559 5614
intro 5615
intro 5616
intro 5617
gen 5618
gen 5619
gen 5620
mp 2072 5521 5621
intro 5622
= 184 17
imp 5624 89
all 5625
imp 5626 89
spec 196 5 2309
+ 2057 1
= 5629 17
imp 5630 89
all 5631
imp 5632 89
= 760 1995
imp 5634 89
all 5635
imp 5636 89
+ 1995 1
= 5638 5
imp 5639 89
all 5640
imp 5641 89
imp 5642 2336
imp 5637 5643
spec 2369 42 2371
spec 5644 5 5645
mp 2061 5646 2309
imp 201 5642
imp 2081 5648
+ 17 270
+ 5650 1
= 5651 5
imp 5652 89
all 5653
imp 5654 89
imp 201 5655
imp 3702 5656
all 5657
spec 2055 17 2309
spec 5658 1 5659
spec 5649 5 5660
mp 1933 5661 5593
imp 383 518
spec 654 5 2309
spec 5663 1 5664
mp 215 5665 2309
mp 474 5662 5666
mp 5633 5647 5667
mp 5627 5628 5668
intro 5669
dne 5670
intro 5671
intro 5672
gen 5673
gen 5674
gen 5675
mp 2066 5623 5676
intro 5677
= 25 183
imp 5679 89
all 5680
imp 5681 89
= 128 394
imp 5683 89
all 5684
imp 5685 89
imp 2336 136
imp 5686 5687
= 143 17
imp 5689 89
all 5690
imp 5691 89
imp 123 730
imp 5692 5693
all 5694
spec 140 5 2309
spec 5695 6 5696
spec 5688 1 5697
spec 117 5 2309
mp 5682 5698 5699
mp 201 5700 2309
+ 931 1
= 5702 17
imp 5703 89
all 5704
imp 5705 89
= 174 17
imp 5707 89
all 5708
imp 5709 89
= 5702 150
imp 5711 89
all 5712
imp 5713 89
+ 142 270
+ 5715 1
= 5716 148
imp 5717 89
all 5718
imp 5719 89
= 149 5
imp 5721 89
all 5722
imp 5723 89
= 5716 5
imp 5725 89
all 5726
imp 5727 89
imp 5724 5728
imp 5720 5729
+ 270 607
+ 5731 1
= 5732 17
imp 5733 89
all 5734
imp 5735 89
= 5732 5
imp 5737 89
all 5738
imp 5739 89
imp 123 5740
imp 5736 5741
all 5742
spec 140 1998 2309
spec 5743 25 5744
spec 5730 5 5745
= 128 127
imp 5747 89
all 5748
imp 5749 89
= 143 142
imp 5751 89
all 5752
imp 5753 89
= 5122 5
imp 5755 89
all 5756
imp 5757 89
+ 142 5
= 5716 5759
imp 5760 89
all 5761
imp 5762 89
imp 5758 5763
imp 5754 5764
= 5122 270
imp 5766 89
all 5767
imp 5768 89
+ 270 17
+ 5770 1
= 5771 570
imp 5772 89
all 5773
imp 5774 89
imp 123 5775
imp 5769 5776
all 5777
= 5134 127
imp 5779 89
all 5780
imp 5781 89
+ 607 17
+ 5783 1
= 5784 150
imp 5785 89
all 5786
imp 5787 89
imp 123 5788
imp 5782 5789
all 5790
all 5791
spec 159 17 2309
spec 5792 17 5793
spec 5778 127 5794
spec 5765 1 5795
spec 107 17 2309
mp 5750 5796 5797
= 1999 5
imp 5799 89
all 5800
imp 5801 89
imp 207 5758
imp 5802 5803
spec 1195 127 2309
spec 5804 1 5805
+ 148 1999
= 2008 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 4154
imp 4154 5814
imp 5816 89
imp 5815 5817
+ 5770 2156
= 2155 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 5802
imp 5802 5826
imp 5828 89
imp 5827 5829
imp 5830 89
+ 2030 4060
= 4737 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
= 2156 5
imp 5840 89
all 5841
imp 5842 89
imp 5839 5843
imp 5843 5839
imp 5845 89
imp 5844 5846
imp 5847 89
all 5848
spec 2045 127 2309
spec 5849 17 5850
spec 5831 1 5851
mp 5815 2309 2309
intro 5853
intro 5854
mp 5818 5852 5855
intro 5856
dne 5857
= 1 150
refl 25
law 5860
subst 5859 25 5 2309 5861
subst 4584 5 25 5862 2309
mp 5814 5858 5863
mp 4154 5806 5864
mp 207 5865 2309
mp 730 5798 5866
mp 5714 5746 5867
= 150 1
imp 5869 5724
spec 125 25 2309
spec 5870 5 5871
mp 120 5872 2309
mp 5710 5868 5873
intro 5874
= 127 1
imp 5876 89
imp 2366 5877
spec 204 17 2309
spec 5878 5 5879
mp 3647 5880 2309
= 4972 1
= 4972 128
subst 1026 1 0 2309 2594
refl 2501
law 5885
subst 5883 0 1 5884 5886
subst 5882 25 5 2309 5887
= 1 4972
subst 5889 2501 17 4963 5886
subst 5876 2501 5 5888 5890
mp 37 5881 5891
intro 5892
mp 207 5875 5893
mp 5706 2309 5894
intro 5895
gen 5896
mp 122 5701 5897
intro 5898
dne 5899
intro 5900
intro 5901
gen 5902
gen 5903
gen 5904
mp 2056 5678 5905
intro 5906
imp 4161 4154
spec 1912 17 2309
spec 5908 1 5909
+ 2030 1914
+ 4972 1916
= 5911 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
+ 1998 1996
+ 2501 1999
= 5920 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
= 2073 3965
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5928 5935
+ 1995 2154
+ 1998 2156
= 5937 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 3693
all 5946
+ 1995 4058
+ 1998 4060
= 5948 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
= 4550 4745
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5956 5963
all 5964
all 5965
spec 2020 17 2309
spec 5966 1 5967
spec 5947 0 5968
spec 5936 5 5969
+ 142 127
+ 5971 1996
= 5972 2074
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
= 1 2501
refl 2499
law 5981
subst 5980 2499 5 2505 5982
refl 8
law 5984
spec 5580 8 5591
mp 2038 5986 2309
subst 5579 8 8 5985 5987
subst 5979 5 2499 5983 5988
mp 5919 5970 5989
mp 3833 5910 5990
intro 5991
mp 2039 2309 5992
= 5911 1926
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
+ 5971 1999
= 3845 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 5979 6008
spec 5589 8 5590
spec 6009 5 6010
+ 142 0
+ 6012 1999
= 3845 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 5935 5928
imp 3693 5945
all 6022
imp 5963 5956
all 6024
all 6025
spec 2025 17 2309
spec 6026 1 6027
spec 6023 0 6028
spec 6021 5 6029
spec 4162 1 4163
mp 1212 6031 2309
mp 3833 6030 6032
subst 6020 8 8 5985 6033
subst 5979 2499 5 2505 6034
mp 6000 6011 6035
intro 6036
mp 2040 5993 6037
intro 6038
gen 6039
gen 6040
gen 6041
mp 2046 5907 6042
intro 6043
= 1915 3826
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
* 127 0
+ 17 6052
= 6053 1903
imp 6054 89
all 6055
imp 6056 89
spec 6049 0 2309
= 5023 3529
spec 6055 1 2309
= 6053 1
= 163 1
+ 0 163
= 1 6063
= 6063 1
+ 0 3193
spec 3 3193 2309
= 6063 2
* 1 127
= 349 6069
spec 66 17 2309
spec 6070 1 6071
refl 3529
law 6073
subst 6068 70 3193 6072 6074
subst 6065 6066 3193 6067 6075
subst 6064 3529 3193 6076 6074
subst 6062 3193 3529 6077 6072
= 1 163
refl 70
law 6080
subst 6079 70 5 2309 6081
subst 1958 70 3529 6078 6082
= 6053 25
mul0 17
law 6085
refl 5023
law 6087
subst 6084 4242 0 6086 6088
subst 6061 2499 5 2505 6089
subst 6061 5 3529 6083 6090
mp 6059 6060 6091
intro 6092
mp 6057 6058 6093
intro 6094
mp 6051 2309 6095
intro 6096
gen 6097
mp 1185 2309 6098
intro 6099
dne 6100
intro 6101
gen 6102
gen 6103
mp 2029 6044 6104
intro 6105
+ 127 270
+ 6107 2154
+ 931 2156
= 6108 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
+ 142 607
+ 6117 4058
+ 5715 4060
= 6118 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
* 607 17
+ 6107 6127
= 6128 6109
imp 6129 89
all 6130
imp 6131 89
spec 6124 5 2309
spec 6130 1 2309
= 6128 1
+ 17 2008
+ 270 6127
+ 127 6137
= 6138 1
+ 17 2009
+ 127 3685
= 6141 1
* 1 270
+ 6143 1998
+ 931 2154
= 1 6145
= 6145 1
+ 1998 6143
* 5 607
+ 931 6149
= 6150 1
+ 6143 127
+ 17 6152
+ 6149 1
+ 127 6154
+ 6149 128
= 6155 6156
+ 142 8
+ 5 143
= 6158 6159
all 6160
spec 34 17 2309
spec 6161 6143 6162
spec 6157 127 6163
+ 127 6143
+ 17 6165
+ 142 6149
+ 127 6167
= 6168 128
spec 5473 6143 5474
refl 6166
law 6171
subst 6169 6165 6152 6170 6172
+ 127 143
= 5702 6174
+ 5759 1
= 6176 6158
all 6177
spec 23 17 2309
spec 6178 127 6179
spec 6175 6143 6180
subst 6151 6166 6153 6173 6181
subst 6151 6153 6144 6164 6182
= 6145 5702
* 1 607
= 2156 6185
spec 66 270 2309
spec 6186 1 6187
refl 2000
law 6189
subst 6184 1999 6143 6188 6190
subst 6147 6148 6144 6183 6191
subst 6146 2000 6144 6192 6190
= 6141 128
= 3685 1
= 3685 143
refl 2009
law 6197
subst 6196 1999 6143 6188 6198
subst 6195 6165 6152 6170 6199
refl 6140
law 6201
subst 6194 2009 6152 6200 6202
subst 6142 6153 6144 6164 6203
subst 6142 6144 2000 6193 6204
= 6138 128
refl 6136
law 6207
subst 6206 2008 2009 2309 6208
subst 6139 6140 2000 6205 6209
* 5 270
+ 6211 1995
= 1 6138
+ 6211 142
+ 17 6214
* 17 607
+ 6216 1
+ 127 6217
+ 6216 128
= 6218 6219
spec 6161 6211 6162
spec 6220 142 6221
= 6137 1
+ 142 6211
spec 5124 6211 5125
= 6137 5122
spec 6186 5 6187
refl 2008
law 6228
subst 6226 1996 6211 6227 6229
subst 6223 6224 6214 6225 6230
subst 6206 2008 6214 6231 6208
subst 6139 6215 6212 6222 6232
subst 6213 6136 6212 6233 6208
+ 1995 6211
+ 6107 6216
= 6236 1
+ 17 6224
+ 270 6216
+ 127 6239
= 6240 128
refl 6238
law 6242
subst 6241 6224 6214 6225 6243
+ 6107 1
+ 127 5122
= 6245 6246
spec 6178 142 6179
spec 6247 6211 6248
subst 6237 6238 6215 6244 6249
subst 6237 6215 6212 6222 6250
= 6128 6245
refl 1997
law 6253
subst 6252 1996 6211 6227 6254
subst 6135 6235 6212 6251 6255
subst 6135 6212 6136 6234 6256
subst 6135 6136 2000 6210 6257
mp 2001 6134 6258
intro 6259
mp 6132 6133 6260
intro 6261
mp 6126 2309 6262
intro 6263
gen 6264
mp 2012 2309 6265
intro 6266
dne 6267
mp 6116 2309 6268
intro 6269
gen 6270
mp 2015 2309 6271
intro 6272
dne 6273
intro 6274
gen 6275
gen 6276
gen 6277
gen 6278
mp 2026 6106 6279
intro 6280
= 6137 2157
imp 6282 89
all 6283
imp 6284 89
spec 4694 5 2309
spec 6283 1 2309
= 6136 6140
+ 1 6137
+ 1 3685
= 6289 6290
= 6137 3685
imp 6291 6292
+ 1 5081
= 6294 13
= 5081 5
imp 6295 6296
all 6297
spec 46 2008 2309
spec 6298 2009 6299
spec 6293 17 6300
= 1 6141
subst 6302 6140 6144 6204 6202
subst 6147 6144 6140 6303 6192
subst 6135 2000 6140 6304 2309
= 1 6128
subst 6306 1997 6212 6256 6254
subst 6139 6212 1997 6307 6233
subst 6139 1997 6140 6305 6308
mp 6288 6301 6309
mp 2010 6287 6310
intro 6311
mp 6285 6286 6312
intro 6313
mp 4696 2309 6314
intro 6315
gen 6316
mp 2003 2309 6317
intro 6318
dne 6319
mp 2164 2309 6320
intro 6321
gen 6322
mp 2006 2309 6323
intro 6324
dne 6325
intro 6326
gen 6327
gen 6328
gen 6329
gen 6330
mp 2021 6281 6331
intro 6332
+ 163 1
= 6334 142
imp 6335 89
imp 1791 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 588 6341
imp 6342 89
imp 3898 6343
imp 6344 89
imp 6345 89
all 6346
imp 2831 89
imp 518 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 269 6353
imp 6354 89
imp 1809 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
spec 1817 17 2309
spec 6360 5 6361
= 1915 3858
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
spec 6367 1 2309
+ 127 4242
= 5024 6371
spec 1985 0 2309
= 1902 1
+ 163 17
= 6375 1
+ 142 6052
= 1 6377
= 6377 1
= 6377 143
refl 6371
law 6381
subst 6380 4242 0 6086 6382
subst 6379 4972 127 4974 6383
subst 6378 6371 127 6384 6382
= 162 270
imp 6386 89
imp 1951 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 455 6392
imp 6393 89
imp 4210 6394
imp 6395 89
imp 3917 2790
= 3919 270
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 1791 6402
imp 6403 89
imp 455 6404
imp 6405 89
imp 6397 6406
imp 6407 89
imp 6408 6335
imp 6396 6409
imp 2122 1187
+ 4298 1
= 6412 607
imp 6413 89
imp 4045 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 2128 6419
imp 6420 89
imp 6411 6421
imp 6422 89
imp 2122 2818
= 2142 607
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 1951 6429
imp 6430 89
imp 2128 6431
imp 6432 89
imp 6424 6433
imp 6434 89
imp 6435 1953
imp 6423 6436
all 6437
= 1792 614
imp 6439 89
imp 1791 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 588 6445
imp 6446 89
imp 1787 6447
imp 6448 89
= 1 607
imp 1786 6450
= 1820 614
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 518 6456
imp 6457 89
imp 588 6458
imp 6459 89
imp 6451 6460
imp 6461 89
= 1772 607
imp 6462 6463
imp 6449 6464
all 6465
all 6466
spec 1981 127 2309
spec 6467 17 6468
spec 6438 1 6469
spec 6410 5 6470
mp 6345 6471 2309
mp 2189 6472 2309
subst 6376 127 6371 6385 6473
+ 3193 5
= 1 6375
= 6375 42
refl 1838
law 6478
subst 6477 70 3193 6072 6479
subst 6476 1838 6475 6480 6479
+ 5 3193
spec 2400 3193 2401
= 1902 25
refl 5024
law 6485
subst 6484 70 3193 6072 6486
subst 6374 6482 6475 6483 6487
subst 6374 6475 1838 6481 6488
subst 6374 1838 6371 6474 6489
mp 6372 6373 6490
intro 6491
mp 1987 6370 6492
intro 6493
mp 6369 2309 6494
intro 6495
gen 6496
mp 6347 6362 6497
intro 6498
dne 6499
intro 6500
gen 6501
gen 6502
gen 6503
mp 1994 6333 6504
intro 6505
imp 3917 1786
+ 1942 1
= 6508 270
imp 6509 89
imp 1951 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 455 6515
imp 6516 89
imp 6507 6517
imp 6518 89
imp 6408 1796
imp 6519 6520
imp 455 6521
imp 6435 1956
imp 6423 6523
imp 2128 6524
all 6525
imp 6463 89
imp 518 6527
imp 6528 89
imp 6462 6529
imp 6449 6530
imp 588 6531
all 6532
all 6533
spec 1975 127 2309
spec 6534 17 6535
spec 6526 5 6536
spec 6522 1 6537
mp 588 6538 4515
mp 1803 6539 2309
mp 1831 6540 2309
mp 1773 2309 2309
intro 6542
intro 6543
mp 1775 6541 6544
intro 6545
dne 6546
mp 1773 2309 6547
intro 6548
= 540 1
spec 3 1 2309
= 540 13
= 444 1
= 444 3193
refl 69
law 6555
subst 6554 17 0 2309 6556
subst 6553 2105 0 4976 6557
refl 1772
law 6559
subst 6552 69 0 6558 6560
subst 6550 2 1 6551 6561
subst 6550 1 127 4526 6562
mp 1773 2309 6563
intro 6564
mp 4269 6549 6565
intro 6566
dne 6567
intro 6568
intro 6569
gen 6570
gen 6571
gen 6572
gen 6573
mp 1982 6506 6574
intro 6575
mp 1800 2309 2309
intro 6577
intro 6578
mp 1802 2309 6579
intro 6580
dne 6581
mp 588 6582 2309
= 540 142
imp 6584 89
imp 3651 6585
imp 6586 89
* 270 142
+ 6588 1
= 6589 607
imp 6590 89
imp 4045 6591
imp 6592 89
= 5 17
imp 6594 89
imp 5876 6595
+ 1942 5
= 6597 270
imp 6598 89
imp 606 6599
imp 6600 89
+ 6588 17
= 6602 607
imp 6603 89
imp 1665 6604
imp 6605 89
imp 4308 4359
imp 6606 6607
= 657 614
imp 6609 89
all 6610
imp 6611 89
* 607 270
+ 6613 127
= 6614 614
imp 6615 89
imp 6612 6616
imp 6617 89
= 270 5
imp 6619 5877
imp 6620 89
imp 4330 6621
imp 6618 6622
all 6623
* 614 607
+ 6625 17
= 6626 785
imp 6627 89
imp 4341 6628
imp 6629 89
= 607 5
imp 6631 1959
imp 6632 89
imp 4356 6633
imp 6630 6634
all 6635
all 6636
spec 4387 127 4404
spec 6637 5 6638
spec 6624 1 6639
spec 6608 17 6640
mp 6601 6641 2309
mp 4281 6642 2309
mp 6594 2309 2309
intro 6644
intro 6645
mp 6596 6643 6646
intro 6647
dne 6648
subst 6593 5 17 6649 2309
intro 6650
mp 4281 6651 4420
mp 1947 2309 6652
intro 6653
gen 6654
mp 4274 2309 6655
intro 6656
dne 6657
intro 6658
mp 4275 6659 4434
intro 6660
mp 3651 6661 4442
intro 6662
mp 455 4455 2309
mp 4278 6663 6664
intro 6665
mp 1793 2309 2309
intro 6667
intro 6668
mp 1795 2309 6669
intro 6670
dne 6671
mp 1793 6666 6672
intro 6673
mp 1791 2309 2309
intro 6675
intro 6676
mp 1795 2309 6677
intro 6678
dne 6679
mp 1791 6674 6680
intro 6681
mp 1796 6682 2309
mp 6587 2309 6683
intro 6684
gen 6685
mp 1798 6583 6686
intro 6687
dne 6688
intro 6689
intro 6690
intro 6691
gen 6692
gen 6693
gen 6694
gen 6695
mp 1976 6576 6696
intro 6697
= 270 208
imp 6699 89
all 6700
spec 433 142 2309
spec 3782 142 3787
mp 3776 6703 3797
intro 4418
intro 6705
mp 1946 2309 6706
intro 6707
dne 6708
mp 1941 6704 6709
mp 2128 6702 6710
= 142 17
imp 1957 89
imp 6712 6713
imp 6714 89
= 657 6
imp 6716 89
all 6717
imp 6718 89
* 208 142
+ 6720 127
= 6721 607
imp 6722 89
imp 6719 6723
imp 6724 89
* 208 17
+ 6726 5
= 6727 607
imp 6728 89
imp 188 6729
imp 6730 89
= 128 270
imp 6732 89
all 6733
imp 6734 89
= 5122 127
imp 6736 89
all 6737
imp 6738 89
= 5134 5
imp 6740 89
all 6741
imp 6742 89
= 8 607
imp 6744 89
all 6745
imp 6746 89
imp 6747 4331
imp 6743 6748
spec 229 142 2309
spec 6749 17 6750
= 760 183
imp 6752 89
all 6753
imp 6754 89
* 6 127
+ 6756 17
= 6757 614
+ 58 142
= 6759 614
imp 6760 459
imp 6758 6761
imp 6755 6762
= 657 394
imp 6764 89
all 6765
imp 6766 89
+ 1069 127
= 6768 785
+ 1477 270
= 6770 785
imp 6771 219
imp 6769 6772
imp 6767 6773
all 6774
= 4293 656
imp 6776 89
all 6777
imp 6778 89
* 394 5
+ 6780 142
= 6781 818
= 682 818
imp 6783 219
imp 6782 6784
imp 6779 6785
all 6786
all 6787
= 664 4388
= 667 4388
imp 6790 219
imp 6789 6791
imp 662 6792
all 6793
all 6794
all 6795
v n11
= 664 6797
= 667 6797
imp 6799 219
imp 6798 6800
imp 662 6801
all 6802
all 6803
all 6804
all 6805
spec 676 607 2309
spec 6806 1 6807
spec 6796 5 6808
spec 6788 127 6809
spec 6775 17 6810
spec 6763 142 6811
mp 188 6812 2309
mp 6728 6813 2309
mp 6722 6814 2309
mp 6739 6751 6815
= 4293 183
imp 6817 89
all 6818
imp 6819 89
* 6 270
+ 6821 142
= 6822 614
+ 58 17
= 6824 614
imp 6825 6747
imp 6823 6826
imp 6820 6827
= 4315 394
imp 6829 89
all 6830
imp 6831 89
+ 1069 270
= 6833 785
+ 1477 127
= 6835 785
imp 6836 219
imp 6834 6837
imp 6832 6838
all 6839
s 614
+ 6841 1
= 6842 656
imp 6843 89
all 6844
imp 6845 89
+ 6780 607
= 6847 818
imp 6848 6784
imp 6846 6849
all 6850
all 6851
spec 6796 127 6808
spec 6852 5 6853
spec 6840 142 6854
spec 6828 17 6855
mp 6719 6856 2309
mp 6722 6857 2309
mp 6728 6858 2309
mp 6735 6816 6859
mp 6712 2309 6860
+ 6720 5
= 6721 6862
= 5472 42
imp 6864 6712
= 5123 13
imp 6866 6619
all 6867
spec 46 127 2309
spec 6868 5 6869
spec 6865 6720 6870
= 6822 1
= 614 1
= 6757 6824
refl 142
law 6875
subst 2818 142 17 6860 6876
refl 6727
law 6878
subst 6874 17 142 6877 6879
= 1 6757
subst 6881 6727 607 2309 6879
subst 6873 6727 6862 6880 6882
subst 6872 607 6862 6883 2309
mp 6863 6871 6884
mp 1957 6861 6885
intro 6886
intro 6887
mp 6728 2309 2309
intro 6889
intro 6890
mp 6730 2309 6891
intro 6892
dne 6893
mp 6728 6888 6894
intro 6895
mp 188 2309 2309
intro 6897
intro 6898
mp 6730 2309 6899
intro 6900
dne 6901
mp 188 6896 6902
intro 6903
+ 6069 17
= 6905 614
imp 6906 89
imp 2336 6907
imp 6908 89
subst 6909 270 208 2309 2309
mp 6731 6904 6910
intro 6911
mp 6722 2309 2309
intro 6913
intro 6914
mp 6724 2309 6915
intro 6916
dne 6917
mp 6722 6912 6918
intro 6919
mp 6719 2309 2309
intro 6921
intro 6922
mp 6724 2309 6923
intro 6924
dne 6925
mp 6719 6920 6926
intro 6927
= 4293 5
imp 6929 89
all 6930
imp 6931 89
+ 6143 142
= 6933 614
imp 6934 89
imp 6932 6935
imp 6936 89
subst 6937 270 208 2309 2309
mp 6725 6928 6938
mp 6715 2309 6939
intro 6940
gen 6941
mp 6701 6711 6942
intro 6943
dne 6944
intro 6945
intro 6946
gen 6947
gen 6948
gen 6949
gen 6950
gen 6951
gen 6952
mp 1969 6698 6953
intro 6954
= 2073 5572
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
= 3685 4585
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
spec 6967 1 2309
= 1917 1915
spec 6957 5 2309
+ 142 4298
= 1 6973
refl 1915
law 6975
subst 6974 1915 1917 2309 6976
mp 6971 6972 6977
intro 6978
mp 6959 6970 6979
intro 6980
mp 6969 2309 6981
intro 6982
gen 6983
mp 1920 2309 6984
intro 6985
dne 6986
mp 6962 2309 6987
intro 6988
gen 6989
mp 1923 2309 6990
intro 6991
dne 6992
intro 6993
gen 6994
gen 6995
gen 6996
mp 1937 6955 6997
intro 6998
= 1916 127
imp 7000 89
all 7001
imp 7002 89
+ 127 161
= 1916 7004
imp 7005 89
all 7006
imp 7007 89
= 1916 161
imp 7009 89
all 7010
imp 7011 89
= 1999 5759
imp 7013 89
all 7014
imp 7015 89
= 1999 142
imp 7017 89
all 7018
imp 7019 89
imp 7016 7020
imp 5802 7021
= 2156 18
imp 7023 89
all 7024
imp 7025 89
= 2156 17
imp 7027 89
all 7028
imp 7029 89
imp 7026 7030
imp 5843 7031
all 7032
spec 1900 127 2309
spec 7033 17 7034
spec 7022 163 7035
= 163 163
spec 7010 5 2309
refl 163
law 7039
mp 7037 7038 7040
intro 7041
mp 7012 7036 7042
= 349 1902
spec 7006 1 2309
= 1914 1
= 1 7004
refl 1902
law 7048
subst 7047 1902 1903 2309 7049
+ 0 1914
= 1 7051
= 7051 1
+ 0 6069
spec 3 6069 2309
= 7051 2
* 1 142
= 1916 7057
spec 66 127 2309
spec 7058 1 7059
refl 1903
law 7061
subst 7056 349 6069 7060 7062
subst 7053 7054 6069 7055 7063
subst 7052 1903 6069 7064 7062
subst 7046 6069 1903 7065 7060
subst 7046 1903 1902 7050 7066
mp 7044 7045 7067
intro 7068
mp 7008 7043 7069
mp 7003 2309 7070
intro 7071
gen 7072
mp 1906 2309 7073
intro 7074
dne 7075
mp 353 2309 7076
intro 7077
gen 7078
mp 1909 2309 7079
intro 7080
dne 7081
intro 7082
gen 7083
gen 7084
mp 1913 6999 7085
intro 7086
= 349 278
imp 7088 89
all 7089
imp 7090 89
= 1916 17
imp 7092 89
all 7093
imp 7094 89
= 1916 18
imp 7096 89
all 7097
imp 7098 89
imp 7099 4154
imp 7095 7100
= 1999 17
imp 7102 89
all 7103
imp 7104 89
= 1999 18
imp 7106 89
all 7107
imp 7108 89
imp 7109 5802
imp 7105 7110
all 7111
spec 1517 17 2309
spec 7112 1 7113
spec 7101 5 7114
mp 1212 7115 2309
spec 2400 1 2401
subst 4154 8 13 7117 2309
mp 7091 7116 7118
intro 7119
intro 7120
gen 7121
gen 7122
gen 7123
mp 1901 7087 7124
intro 7125
spec 3410 1 2309
subst 1372 5 1882 2309 2892
= 3174 1
= 3177 1
+ 1 55
= 3180 8
spec 56 1 2309
refl 7131
law 7134
subst 7132 55 1 7133 7135
+ 1 232
= 3177 7137
refl 3091
law 7139
subst 7138 55 1 7133 7140
subst 7130 7131 1882 7136 7141
spec 3092 1 3098
subst 7129 3091 1882 7142 7143
= 2264 64
subst 7145 1055 2384 2468 3355
subst 3275 3090 1882 7144 7146
subst 3275 1882 5 7128 7147
mp 1887 7127 7148
intro 7149
mp 3412 2309 7150
intro 7151
gen 7152
mp 1885 2309 7153
intro 7154
dne 7155
intro 7156
mp 1891 2309 7157
spec 2887 1 2309
subst 3353 1865 5 2309 3355
subst 1958 1865 1882 7147 7160
mp 1883 7159 7161
intro 7162
mp 2889 2309 7163
intro 7164
gen 7165
mp 1889 2309 7166
intro 7167
dne 7168
intro 7169
mp 1892 7158 7170
intro 7171
gen 7172
mp 1896 7126 7173
intro 7174
spec 229 1 2309
spec 228 51 7176
spec 363 1 2309
spec 362 51 7178
mp 1874 2309 2309
intro 7180
intro 7181
mp 1876 2309 7182
intro 7183
dne 7184
spec 335 51 2309
mp 1860 7185 7186
mp 1864 2309 2309
intro 7188
intro 7189
mp 1872 7187 7190
intro 7191
dne 7192
mp 1864 7179 7193
mp 1690 7177 7194
spec 4463 1 4464
spec 112 1 2309
mp 112 7196 7197
subst 206 0 1 2309 4234
mp 206 2309 7199
intro 7200
mp 3478 7198 7201
mp 340 7195 7202
intro 7203
intro 7204
gen 7205
gen 7206
mp 1881 7175 7207
intro 7208
= 1772 142
imp 7210 89
imp 518 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 340 7219
spec 1784 5 2309
spec 7220 1 7221
mp 340 7222 7202
imp 1831 89
all 7224
imp 7225 89
imp 6408 89
all 7227
imp 7228 89
spec 7227 1 2309
imp 1796 6408
imp 1956 6435
all 7232
imp 6529 6462
all 7234
all 7235
spec 1835 127 2309
spec 7236 17 7237
spec 7233 5 7238
spec 7231 1 7239
mp 1776 7240 2309
mp 1831 7230 7241
intro 7242
mp 7229 2309 7243
intro 7244
gen 7245
mp 1778 2309 7246
intro 7247
dne 7248
mp 7226 2309 7249
intro 7250
gen 7251
mp 1781 7223 7252
intro 7253
dne 7254
mp 1852 2309 7255
intro 7256
= 5 5
imp 206 7258
+ 59 17
= 7260 17
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 201 7265
imp 7266 89
imp 340 7267
imp 7268 89
imp 7259 7269
imp 7270 89
spec 1850 5 2309
intro 2892
mp 7259 2309 7273
spec 3479 1 3480
mp 340 7275 2309
mp 3477 7276 5884
intro 7277
dne 7278
intro 7279
mp 7268 7274 7280
intro 7281
mp 7271 7272 7282
intro 7283
mp 1852 2309 7284
intro 7285
mp 207 7257 7286
intro 7287
dne 7288
gen 7289
gen 7290
mp 1854 7209 7291
intro 7292
spec 3479 17 3480
= 231 183
imp 7295 89
all 7296
imp 7297 89
imp 201 340
imp 7298 7299
spec 3785 208 3786
spec 7300 17 7301
spec 3793 1 3794
mp 112 7303 7197
mp 335 7302 7304
mp 518 2309 2309
intro 7306
intro 7307
mp 1775 2309 7308
intro 7309
dne 7310
mp 518 7305 7311
mp 588 7294 7312
refl 17
law 7314
subst 1655 17 0 2309 7315
mp 4508 7313 7316
intro 7317
dne 7318
intro 7319
mp 1819 2309 7320
mp 518 2309 7311
spec 1822 5 2309
mp 1775 2309 6544
intro 7324
dne 7325
mp 1773 7323 7326
intro 7327
mp 1824 7322 7328
intro 7329
intro 7330
mp 1828 7321 7331
intro 7332
intro 7333
gen 7334
gen 7335
gen 7336
gen 7337
mp 1836 7293 7338
intro 7339
imp 6347 89
imp 1956 89
all 7342
imp 7343 89
imp 455 7344
imp 7345 89
imp 3918 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
spec 7349 5 2309
imp 1796 6519
imp 1956 6423
all 7354
imp 6529 6449
all 7356
all 7357
spec 1807 127 2309
spec 7358 17 7359
spec 7355 5 7360
spec 7353 1 7361
mp 1776 7362 2309
mp 1803 7352 7363
intro 7364
mp 7351 2309 7365
intro 7366
gen 7367
mp 1778 2309 7368
intro 7369
dne 7370
mp 7341 2309 7371
intro 7372
gen 7373
mp 1781 7223 7374
intro 7375
dne 7376
mp 1816 2309 7377
intro 7378
imp 206 4183
+ 4238 1
= 7381 17
imp 7382 89
imp 474 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 340 7388
imp 7389 89
imp 7380 7390
imp 7391 89
spec 1814 0 2309
mp 7380 2309 4235
mp 7389 7394 7280
intro 7395
mp 7392 7393 7396
intro 7397
mp 1816 2309 7398
intro 7399
mp 207 7379 7400
intro 7401
dne 7402
gen 7403
gen 7404
mp 1818 7340 7405
intro 7406
mp 1787 2309 7320
spec 1797 1 2309
mp 1776 7409 2309
intro 7410
intro 7411
mp 1800 7408 7412
intro 7413
intro 7414
gen 7415
gen 7416
gen 7417
gen 7418
mp 1808 7407 7419
intro 7420
spec 433 1 2309
mp 340 7422 2309
imp 6341 89
all 7424
imp 7425 89
imp 6353 89
all 7427
imp 7428 89
subst 1372 5 208 2309 2892
= 7 183
imp 7431 89
all 7432
imp 7433 89
+ 1477 5
= 7435 142
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7434 7440
imp 7441 89
imp 7442 89
all 7443
spec 411 1 2309
spec 410 17 7445
= 7 656
imp 7447 89
all 7448
imp 7449 89
+ 6780 1
= 7451 270
imp 7452 89
imp 7450 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
= 7 658
imp 7462 89
all 7463
imp 7464 89
+ 663 1
= 7466 607
imp 7467 89
imp 7465 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
spec 7474 1 2309
imp 681 7437
imp 7478 89
spec 7456 5 2309
mp 681 2309 2309
mp 7436 7481 2309
intro 7482
mp 7479 7480 7483
intro 7484
mp 7458 7477 7485
intro 7486
mp 7476 2309 7487
intro 7488
gen 7489
mp 7438 2309 7490
intro 7491
dne 7492
intro 7493
mp 7439 2309 2309
intro 7495
intro 7496
mp 7441 2309 7497
intro 7498
dne 7499
mp 7439 7494 7500
intro 7501
mp 7434 2309 2309
intro 7503
intro 7504
mp 7441 2309 7505
intro 7506
dne 7507
mp 7434 7502 7508
intro 7509
mp 7442 7510 2309
mp 7461 2309 7511
intro 7512
gen 7513
mp 7444 7446 7514
intro 7515
dne 7516
subst 7429 208 5 7430 7517
mp 7426 2309 7518
intro 7519
gen 7520
mp 211 7423 7521
intro 7522
dne 7523
intro 7524
gen 7525
gen 7526
mp 1785 7421 7527
intro 7528
imp 2336 1765
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
spec 7532 1 2309
mp 1762 2526 2601
intro 7536
mp 1767 7535 7537
intro 7538
intro 7539
mp 1162 7540 2614
intro 7541
mp 2326 7542 2622
intro 7543
mp 2328 7544 2309
mp 7534 2309 7545
intro 7546
gen 7547
mp 2330 2332 7548
intro 7549
dne 7550
gen 7551
mp 1771 7529 7552
intro 7553
spec 1053 1 2309
= 349 785
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 588 7560
imp 7561 89
imp 7562 1023
imp 7562 89
imp 7564 1026
imp 7565 89
imp 7563 7566
imp 7567 89
imp 1015 7568
imp 564 7569
imp 4341 7570
all 7571
all 7572
all 7573
imp 7574 1465
imp 7575 89
imp 7576 89
imp 246 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 518 89
imp 7585 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
spec 7589 1 2309
mp 1047 2309 2309
= 184 1055
imp 7594 89
all 7595
imp 7596 89
imp 1154 201
imp 7597 7598
spec 5603 1055 5604
spec 7599 5 7600
spec 190 1 2309
spec 189 51 7602
imp 7559 1670
imp 7604 89
imp 7605 89
imp 588 7606
imp 7607 89
imp 1164 7608
imp 1015 7609
imp 564 7610
imp 4341 7611
all 7612
all 7613
all 7614
imp 7615 1465
imp 7616 89
imp 7617 89
imp 246 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 1690
imp 1661 7627
spec 1734 5 2309
spec 7628 1 7629
mp 1378 7630 2309
imp 7585 7626
spec 1756 5 2309
spec 7632 1 7633
mp 1047 7634 2309
mp 1731 7631 7635
mp 1690 7603 7636
mp 1864 7601 7637
mp 1296 2309 2309
intro 7639
intro 7640
mp 1377 2309 7641
intro 7642
dne 7643
mp 1296 7638 7644
mp 474 7593 7645
intro 7646
mp 1759 7592 7647
intro 7648
mp 7591 2309 7649
intro 7650
gen 7651
mp 1052 7555 7652
intro 7653
dne 7654
intro 7655
gen 7656
mp 1764 7554 7657
intro 7658
imp 7615 1538
imp 7660 89
imp 7661 89
imp 246 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
= 349 818
imp 7671 89
all 7672
imp 7673 89
imp 7674 1670
imp 7675 89
imp 7676 89
imp 588 7677
imp 7678 89
imp 1164 7679
imp 1015 7680
imp 564 7681
imp 4367 7682
all 7683
all 7684
all 7685
= 4293 1606
imp 7687 89
all 7688
imp 7689 89
+ 1611 270
= 17 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7690 7696
imp 7697 89
imp 7698 89
imp 7686 7699
imp 7700 89
imp 7701 89
imp 246 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
= 127 239
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 237 7715
imp 7716 89
= 607 557
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 555 7722
imp 7723 89
= 607 1008
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 1006 7729
imp 7730 89
imp 7731 7609
imp 7724 7732
imp 4341 7733
all 7734
all 7735
all 7736
= 127 1530
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 1529 7742
imp 7743 89
imp 7744 89
imp 7737 7745
imp 7746 89
imp 7747 89
imp 7717 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
spec 7708 5 2309
spec 7751 1 2309
mp 246 2309 2309
imp 7731 7568
imp 7724 7757
imp 4341 7758
all 7759
all 7760
all 7761
imp 7762 7737
imp 7674 89
imp 588 7764
imp 7765 89
imp 7766 1023
imp 7766 89
imp 7768 1026
imp 7769 89
imp 7767 7770
imp 7771 89
imp 1015 7772
imp 564 7773
imp 4367 7774
all 7775
all 7776
all 7777
imp 7778 7686
all 7779
spec 1753 127 2309
spec 7780 5 7781
spec 7763 1 7782
mp 1036 7783 2309
mp 1720 2309 7784
mp 774 7785 2309
intro 7786
mp 1722 7756 7787
intro 7788
mp 1725 7755 7789
intro 7790
mp 7753 7754 7791
intro 7792
intro 7793
mp 774 2309 2309
intro 7795
intro 7796
mp 1037 2309 7797
intro 7798
dne 7799
mp 774 7794 7800
intro 7801
mp 1036 2309 2309
intro 7803
intro 7804
mp 1037 2309 7805
intro 7806
dne 7807
mp 1036 7802 7808
intro 7809
mp 1038 2309 2309
intro 7811
intro 7812
mp 1040 2309 7813
intro 7814
dne 7815
mp 1038 7810 7816
intro 7817
intro 7756
intro 7819
mp 1040 2309 7820
intro 7821
dne 7822
mp 246 7818 7823
intro 7824
mp 1041 7825 2309
mp 7710 2309 7826
intro 7827
gen 7828
mp 1043 2309 7829
intro 7830
dne 7831
mp 7670 2309 7832
intro 7833
gen 7834
mp 1046 2309 7835
intro 7836
dne 7837
intro 7838
gen 7839
gen 7840
mp 1757 7659 7841
intro 7842
mp 1741 2309 2309
intro 7844
intro 7845
mp 1743 2309 7846
intro 7847
dne 7848
mp 1740 7849 2309
mp 1026 2309 7850
intro 7851
dne 7852
mp 1675 2309 7853
intro 7854
mp 588 2309 2309
mp 1669 2309 2309
mp 1739 2309 2309
intro 7858
intro 7859
mp 1743 2309 7860
intro 7861
dne 7862
mp 1738 7863 2309
mp 1023 7857 7864
intro 7865
mp 1672 7856 7866
intro 7867
intro 7868
intro 7857
intro 7870
mp 1737 2309 7871
intro 7872
dne 7873
mp 1669 7869 7874
intro 7875
intro 7856
intro 7877
mp 1737 2309 7878
intro 7879
dne 7880
mp 588 7876 7881
intro 7882
mp 1738 7883 2309
mp 1675 2309 7884
intro 7885
mp 1740 7855 7886
intro 7887
dne 7888
intro 7889
intro 7890
* 656 270
s 7892
= 760 7893
imp 7894 89
all 7895
imp 7896 89
* 1 7893
+ 7898 127
= 607 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7897 7904
imp 7905 89
* 898 270
s 7907
= 7 7908
imp 7909 89
all 7910
imp 7911 89
* 1 7908
+ 7913 5
= 607 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7912 7919
imp 7920 89
= 1916 614
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 455 7926
imp 7927 89
= 1 1998
imp 7928 7929
imp 7928 89
imp 7931 1372
imp 7932 89
imp 7930 7933
imp 7934 89
imp 7921 7935
imp 7906 7936
imp 6612 7937
= 4293 785
imp 7939 89
all 7940
imp 7941 89
* 658 607
s 7943
= 184 7944
imp 7945 89
all 7946
imp 7947 89
* 1 7944
+ 7949 17
= 614 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7948 7955
imp 7956 89
s 658
* 7958 607
s 7959
= 7 7960
imp 7961 89
all 7962
imp 7963 89
* 1 7960
+ 7965 5
= 614 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7964 7971
imp 7972 89
= 1999 785
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 2128 7978
imp 7979 89
= 1 5526
imp 7980 7981
imp 7980 89
imp 7983 1026
imp 7984 89
imp 7982 7985
imp 7986 89
imp 7973 7987
imp 7957 7988
imp 7942 7989
all 7990
* 394 614
s 7992
= 184 7993
imp 7994 89
all 7995
imp 7996 89
* 1 7993
+ 7998 17
= 785 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7997 8004
imp 8005 89
* 1000 614
s 8007
= 7 8008
imp 8009 89
all 8010
imp 8011 89
* 1 8008
+ 8013 5
= 785 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
imp 8021 7772
imp 8006 8022
imp 4367 8023
all 8024
all 8025
spec 8026 17 2309
spec 7991 5 8027
spec 7938 1 8028
mp 1665 8029 2309
mp 564 8030 2309
mp 1015 8031 2309
mp 1744 7891 8032
intro 8033
intro 8034
intro 8035
gen 8036
gen 8037
gen 8038
intro 8039
gen 8040
gen 8041
gen 8042
mp 1754 7843 8043
intro 8044
= 128 51
imp 8046 89
all 8047
imp 8048 89
= 143 51
imp 8050 89
all 8051
imp 8052 89
imp 8053 1786
imp 8054 89
imp 8049 8055
* 658 17
s 8057
= 7 8058
imp 8059 89
all 8060
imp 8061 89
* 1 8058
+ 8063 5
= 127 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8062 8069
imp 8070 89
= 5122 51
imp 8072 89
all 8073
imp 8074 89
imp 8075 206
imp 8076 89
imp 1690 8077
imp 8078 89
imp 8071 8079
imp 5769 8080
= 25 607
imp 8082 89
all 8083
imp 8084 89
imp 8085 1699
all 8086
= 1056 142
imp 8088 89
all 8089
imp 8090 89
imp 1156 2790
imp 463 8092
all 8093
imp 8094 89
imp 8091 8095
imp 8096 89
= 1056 270
imp 8098 89
all 8099
imp 8100 89
= 59 607
imp 8102 89
all 8103
imp 8104 89
imp 1156 2818
imp 8105 8106
all 8107
imp 8108 89
imp 8101 8109
imp 8110 89
= 25 614
imp 8112 89
all 8113
imp 8114 89
= 270 258
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 256 8120
imp 8121 89
imp 8122 1698
imp 8115 8123
all 8124
all 8125
imp 7737 8126
imp 7717 8127
imp 8111 8128
= 1056 607
imp 8130 89
all 8131
imp 8132 89
= 59 614
imp 8134 89
all 8135
imp 8136 89
imp 1156 6450
imp 8137 8138
all 8139
imp 8140 89
imp 8133 8141
imp 8142 89
= 25 785
imp 8144 89
all 8145
imp 8146 89
imp 8147 1699
all 8148
all 8149
imp 7686 8150
imp 246 8151
imp 8143 8152
all 8153
spec 1707 127 2309
spec 8154 5 8155
spec 8129 1 8156
mp 8097 8157 2309
mp 246 8158 2309
mp 1720 8159 2309
spec 8087 127 8160
spec 8081 17 8161
spec 107 127 2309
mp 5754 8162 8163
mp 774 8164 2309
mp 8049 2309 2309
intro 8166
intro 8167
mp 8056 8165 8168
intro 8169
dne 8170
intro 8171
mp 1721 2309 7797
intro 8173
dne 8174
mp 774 8172 8175
intro 8176
mp 1720 2309 2309
intro 8178
intro 8179
mp 1721 2309 8180
intro 8181
dne 8182
mp 1720 8177 8183
intro 8184
mp 1722 2309 2309
intro 8186
intro 8187
mp 1724 2309 8188
intro 8189
dne 8190
mp 1722 8185 8191
intro 8192
mp 1724 2309 7820
intro 8194
dne 8195
mp 246 8193 8196
intro 8197
mp 1725 8198 2309
mp 8049 2309 8199
intro 8200
gen 8201
mp 1727 2309 8202
intro 8203
dne 8204
mp 1694 2309 8205
intro 8206
gen 8207
mp 1730 2309 8208
intro 8209
dne 8210
intro 8211
intro 8212
gen 8213
gen 8214
mp 1735 8045 8215
intro 8216
= 184 51
imp 8218 89
all 8219
imp 8220 89
imp 8221 206
imp 8222 89
imp 1690 8223
imp 8224 89
imp 310 8225
imp 606 8226
all 8227
imp 1701 8228
all 8229
s 3053
= 7 8231
imp 8232 89
all 8233
imp 8234 89
* 1 8231
+ 8236 5
= 127 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8235 8242
imp 8243 89
= 2 51
imp 8245 89
all 8246
imp 8247 89
imp 8248 206
imp 8249 89
imp 1690 8250
imp 8251 89
imp 8244 8252
imp 4461 8253
all 8254
ind 1701
spec 112 51 2309
subst 1690 0 1 5884 8257
mp 1690 2309 8258
intro 2309
mp 8249 8259 8260
intro 8261
intro 8262
= 231 8231
imp 8264 89
all 8265
imp 8266 89
+ 8236 0
= 127 8268
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 8267 8273
imp 8274 89
* 51 127
s 8276
= 184 8277
imp 8278 89
all 8279
imp 8280 89
* 1 8277
+ 8282 17
= 142 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8281 8288
imp 8289 89
= 7 8277
imp 8291 89
all 8292
imp 8293 89
+ 8282 5
= 142 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8294 8300
imp 8301 89
imp 8302 119
imp 8290 8303
* 51 142
s 8305
= 184 8306
imp 8307 89
all 8308
imp 8309 89
* 1 8306
+ 8311 17
= 270 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8310 8317
imp 8318 89
= 7 8306
imp 8320 89
all 8321
imp 8322 89
+ 8311 5
= 270 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8323 8329
imp 8330 89
imp 8331 119
imp 8319 8332
all 8333
= 184 479
imp 8335 89
all 8336
imp 8337 89
* 1 479
+ 8339 17
= 607 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
= 7 479
imp 8348 89
all 8349
imp 8350 89
+ 8339 5
= 607 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
imp 8359 119
imp 8347 8360
all 8361
all 8362
= 614 557
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 555 8368
imp 8369 89
= 614 712
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 711 8375
imp 8376 89
imp 8377 119
imp 8370 8378
all 8379
all 8380
all 8381
spec 725 17 2309
spec 8382 5 8383
spec 8363 0 8384
spec 8334 1 8385
spec 8304 0 8386
mp 8244 8387 2309
mp 8275 8388 2309
mp 206 8263 8389
intro 8390
intro 8391
gen 8392
mp 8255 8256 8393
imp 719 89
all 8395
= 7 476
imp 8397 89
all 8398
imp 8399 89
* 1 476
+ 8401 5
= 607 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
= 614 258
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 256 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
all 8422
spec 431 127 2309
spec 8423 17 8424
spec 8412 5 8425
= 760 51
imp 8427 89
all 8428
imp 8429 89
imp 8430 1187
imp 8431 89
imp 1694 8432
imp 8433 89
imp 8049 206
imp 8435 89
imp 1690 8436
imp 8437 89
= 5 42
imp 8439 89
imp 1669 8440
imp 8441 89
imp 8442 89
imp 588 8443
imp 8444 89
imp 202 8445
= 17 51
imp 1958 136
spec 125 5 2309
spec 8448 51 8449
mp 1286 8450 2309
mp 1694 2309 8451
= 1056 51
imp 8453 89
all 8454
imp 8455 89
spec 196 51 2309
imp 340 1154
imp 8456 8458
imp 123 1154
imp 1296 8460
all 8461
spec 140 1055 2309
spec 8462 51 8463
spec 8459 51 8464
= 7 51
imp 8466 89
all 8467
imp 8468 89
subst 8469 17 51 2309 2309
mp 8456 8465 8470
spec 107 51 2309
mp 3476 8471 8472
mp 8456 8457 8473
intro 8474
dne 8475
intro 8476
mp 8431 8452 8477
intro 8478
intro 8479
= 2057 1
+ 0 17
+ 0 127
= 8483 1
spec 3 17 2309
subst 8484 17 51 2309 8485
= 2057 5179
refl 42
law 8488
subst 8487 1 0 2309 8489
subst 8481 8482 51 8486 8490
subst 1958 42 51 8491 2309
mp 1286 8480 8492
intro 8493
imp 5876 730
spec 125 17 2309
spec 8495 51 8496
mp 8447 8497 2309
mp 8049 2309 8498
mp 206 8494 8499
intro 8500
= 17 270
spec 5878 270 5879
mp 1665 8503 2309
imp 8447 89
mp 8140 2309 2309
intro 8506
intro 8507
mp 8142 2309 8508
intro 8509
dne 8510
spec 8139 17 8511
mp 1669 8512 2309
mp 8505 8513 2309
mp 8502 8504 8514
intro 8515
dne 8516
mp 8447 8501 8517
intro 8518
mp 8439 2309 2309
intro 8520
intro 8521
mp 8441 2309 8522
intro 8523
dne 8524
mp 8439 8519 8525
intro 8526
mp 8441 2309 7871
intro 8528
dne 8529
mp 1669 8527 8530
intro 8531
mp 8442 2309 2309
intro 8533
intro 8534
mp 8444 2309 8535
intro 8536
dne 8537
mp 8442 8532 8538
intro 8539
mp 8444 2309 7878
intro 8541
dne 8542
mp 588 8540 8543
intro 8544
mp 202 2309 2309
mp 8445 8545 8546
mp 8434 2309 8547
intro 8548
= 657 51
imp 8550 89
all 8551
imp 8552 89
imp 8553 206
imp 8554 89
imp 1690 8555
imp 8556 89
imp 8430 206
mp 1690 2309 2309
= 143 656
imp 8560 89
all 8561
imp 8562 89
imp 2366 730
imp 8563 8564
= 5122 17
imp 8566 89
all 8567
imp 8568 89
imp 123 5758
imp 8569 8570
all 8571
spec 140 17 2309
spec 8572 183 8573
spec 8565 51 8574
spec 117 17 2309
mp 5686 8575 8576
mp 8430 8577 2309
mp 8049 2309 8578
intro 8579
mp 8558 8559 8580
intro 8581
subst 8557 1 5 4943 8582
mp 8434 2309 8583
intro 8584
mp 202 8549 8585
intro 8586
dne 8587
intro 8588
= 184 1002
imp 8590 89
all 8591
imp 8592 89
+ 1007 17
= 270 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8593 8599
imp 8600 89
= 184 7893
imp 8602 89
all 8603
imp 8604 89
+ 7898 17
= 607 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8605 8611
imp 8612 89
= 1 2057
imp 8614 89
imp 7925 8615
imp 8616 89
imp 8617 89
imp 455 8618
imp 8619 89
imp 1164 8620
imp 7921 8621
imp 8613 8622
imp 6612 8623
imp 7981 89
imp 7977 8625
imp 8626 89
imp 8627 89
imp 2128 8628
imp 8629 89
imp 1164 8630
imp 7973 8631
imp 7957 8632
imp 7942 8633
all 8634
imp 8021 7680
imp 8006 8636
imp 4367 8637
all 8638
all 8639
spec 8640 17 2309
spec 8635 1 8641
spec 8624 5 8642
mp 1665 8643 2309
mp 719 8644 2309
mp 8601 8645 2309
mp 8446 8589 8646
intro 8647
mp 8435 2309 2309
intro 8649
intro 8650
mp 8437 2309 8651
intro 8652
dne 8653
mp 8435 8648 8654
intro 8655
intro 8559
intro 8657
mp 8437 2309 8658
intro 8659
dne 8660
mp 1690 8656 8661
intro 8662
= 128 607
imp 8664 89
all 8665
imp 8666 89
= 143 614
imp 8668 89
all 8669
imp 8670 89
= 7 7893
imp 8672 89
all 8673
imp 8674 89
+ 7898 5
= 607 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8675 8681
imp 8682 89
imp 8053 206
imp 8684 89
imp 1690 8685
imp 8686 89
imp 8683 8687
imp 8671 8688
spec 8689 1 2309
spec 8565 270 8574
mp 5686 8691 8576
mp 1665 8692 2309
mp 8667 8690 8693
mp 719 8694 2309
mp 8438 8663 8695
mp 8434 2309 8696
intro 8697
gen 8698
mp 8396 8426 8699
intro 8700
dne 8701
intro 8702
mp 606 8703 2309
intro 8704
intro 8705
gen 8706
intro 8707
gen 8708
mp 8230 8394 8709
intro 8710
intro 8711
intro 8712
gen 8713
gen 8714
gen 8715
mp 1708 8217 8716
intro 8717
spec 1149 1 2309
imp 136 1163
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
= 59 2397
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 1162 8729
imp 8730 89
imp 8731 89
all 8732
= 3171 51
imp 8734 89
spec 1404 3171 2309
imp 1476 340
spec 1489 5 2309
spec 8737 1 8738
mp 1113 8739 2309
mp 340 7275 8740
mp 3477 8741 5884
intro 8742
+ 0 51
= 3171 8744
= 8 2
imp 8746 1187
spec 40 1 2309
spec 39 0 8748
spec 8747 51 8749
= 2395 1
= 1 8744
spec 3 51 2309
refl 8744
law 8754
subst 8752 8744 51 8753 8755
subst 8751 51 8744 8756 2309
mp 8745 8750 8757
mp 206 8743 8758
intro 8759
mp 8735 8736 8760
imp 730 1163
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
spec 8764 1 2309
imp 375 89
spec 221 1 2309
spec 220 17 8769
spec 1502 1 2309
mp 1162 8771 2309
= 70 150
imp 8773 89
all 8774
imp 8775 89
imp 8776 1186
imp 885 8777
spec 1517 1 2309
spec 1516 5 8779
spec 8778 51 8780
= 760 1606
imp 8782 89
all 8783
imp 8784 89
+ 1611 127
= 17 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8785 8791
imp 8792 89
imp 8793 89
imp 1604 8794
imp 8795 89
imp 8796 89
imp 1068 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 8805 1186
spec 1643 1 2309
spec 1642 17 8807
imp 1154 340
imp 1860 8809
spec 3785 1055 3786
spec 8810 1 8811
spec 117 51 2309
mp 1860 8812 8813
mp 1154 2309 2309
intro 8815
intro 8816
mp 1161 2309 8817
intro 8818
dne 8819
mp 1154 8814 8820
mp 340 8808 8821
mp 375 8822 2309
spec 8806 5 8823
mp 1549 8824 2309
mp 379 8781 8825
mp 8728 8826 2309
mp 1498 8772 8827
intro 8828
mp 8768 8770 8829
mp 136 2309 8830
mp 1162 8831 2309
intro 8832
mp 8721 8767 8833
intro 8834
intro 8835
mp 8728 2309 2309
intro 8837
intro 8838
mp 8730 2309 8839
intro 8840
dne 8841
mp 8728 8836 8842
intro 8843
mp 8730 2309 2611
intro 8845
dne 8846
mp 1162 8844 8847
intro 8848
mp 8731 8849 2309
mp 8766 2309 8850
intro 8851
gen 8852
mp 8733 8761 8853
intro 8854
dne 8855
mp 8724 2309 8856
intro 8857
gen 8858
mp 1148 8719 8859
intro 8860
dne 8861
gen 8862
mp 1650 8718 8863
intro 8864
imp 8805 89
all 8866
spec 1149 17 2309
imp 1186 5802
imp 7105 8869
imp 1186 5843
imp 7030 8871
all 8872
spec 1216 127 2309
spec 8873 1 8874
spec 8870 5 8875
= 184 818
imp 8877 89
all 8878
imp 8879 89
imp 8880 1084
all 8881
all 8882
* 6841 5
s 8884
= 760 8885
imp 8886 89
all 8887
imp 8888 89
* 1 8885
+ 8890 127
= 17 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8889 8896
imp 8897 89
imp 8898 89
imp 8883 8899
imp 8900 89
imp 8901 89
imp 1068 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8910 5802
imp 2128 8911
spec 1521 127 2309
spec 8912 1 8913
mp 455 8914 2309
mp 8805 8915 2309
mp 4154 8876 8916
= 657 8885
imp 8918 89
all 8919
imp 8920 89
+ 8890 142
= 17 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 8921 8927
imp 8928 89
imp 8929 89
imp 8883 8930
imp 8931 89
imp 8932 89
imp 1068 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 8806
= 184 4388
imp 8943 89
all 8944
imp 8945 89
imp 8946 1084
all 8947
all 8948
s 785
* 8950 5
s 8951
= 657 8952
imp 8953 89
all 8954
imp 8955 89
* 1 8952
+ 8957 142
= 17 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8956 8963
imp 8964 89
imp 8965 89
imp 8949 8966
imp 8967 89
imp 8968 89
imp 1068 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8910 1186
imp 8977 8978
all 8979
= 184 6797
imp 8981 89
all 8982
imp 8983 89
imp 8984 1084
all 8985
all 8986
s 818
* 8988 5
s 8989
= 657 8990
imp 8991 89
all 8992
imp 8993 89
* 1 8990
+ 8995 142
= 17 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8994 9001
imp 9002 89
imp 9003 89
imp 8987 9004
imp 9005 89
imp 9006 89
imp 1068 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 1632
all 9016
all 9017
imp 5758 9018
spec 1637 127 2309
spec 9019 17 9020
mp 147 9021 2309
spec 8980 1 9022
spec 8942 5 9023
mp 8805 9024 2309
mp 1549 9025 2309
mp 379 8917 9026
mp 7095 2309 9027
intro 9028
gen 9029
mp 8867 8868 9030
intro 9031
dne 9032
intro 9033
gen 9034
intro 9035
intro 9036
gen 9037
gen 9038
mp 1644 8865 9039
intro 9040
+ 818 270
= 184 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 1084
all 9047
all 9048
+ 614 127
s 9050
* 9051 5
s 9052
= 657 9053
imp 9054 89
all 9055
imp 9056 89
* 1 9053
+ 9058 142
= 17 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9057 9064
imp 9065 89
imp 9066 89
imp 9049 9067
imp 9068 89
imp 9069 89
imp 1068 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
+ 4388 607
= 184 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 1084
all 9084
all 9085
+ 785 142
s 9087
* 9088 5
s 9089
= 760 9090
imp 9091 89
all 9092
imp 9093 89
* 1 9090
+ 9095 127
= 17 9096
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
imp 9094 9101
imp 9102 89
imp 9103 89
imp 9086 9104
imp 9105 89
imp 9106 89
imp 1068 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 4154
+ 6797 607
= 184 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 1084
all 9122
all 9123
+ 818 142
s 9125
* 9126 5
s 9127
= 760 9128
imp 9129 89
all 9130
imp 9131 89
* 1 9128
+ 9133 127
= 17 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9132 9139
imp 9140 89
imp 9141 89
imp 9124 9142
imp 9143 89
imp 9144 89
imp 1068 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 5802
all 9154
= 4293 8885
imp 9156 89
all 9157
imp 9158 89
+ 8890 270
= 17 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9159 9165
imp 9166 89
imp 9167 89
imp 8883 9168
imp 9169 89
imp 9170 89
imp 1068 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
= 760 8952
imp 9180 89
all 9181
imp 9182 89
+ 8957 127
= 17 9184
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 9183 9189
imp 9190 89
imp 9191 89
imp 8949 9192
imp 9193 89
imp 9194 89
imp 1068 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
v n12
+ 9204 607
= 184 9205
imp 9206 89
all 9207
imp 9208 89
imp 9209 1084
all 9210
all 9211
+ 4388 142
s 9213
* 9214 5
s 9215
= 760 9216
imp 9217 89
all 9218
imp 9219 89
* 1 9216
+ 9221 127
= 17 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9220 9227
imp 9228 89
imp 9229 89
imp 9212 9230
imp 9231 89
imp 9232 89
imp 1068 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 1212
all 9242
all 9243
imp 9203 9244
spec 1596 142 2309
spec 9245 17 9246
mp 9179 9247 2309
spec 9155 1 9248
spec 9116 5 9249
imp 606 1084
all 9251
all 9252
s 6780
= 4293 9254
imp 9255 89
all 9256
imp 9257 89
* 1 9254
+ 9259 270
= 17 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9258 9265
imp 9266 89
imp 9267 89
imp 9253 9268
imp 9269 89
imp 9270 89
imp 1068 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
= 1 570
refl 143
law 9281
subst 9280 143 127 2309 9282
subst 9279 127 143 9283 2309
mp 9078 9250 9284
mp 353 2309 9285
intro 9286
gen 9287
mp 146 2309 9288
intro 9289
dne 9290
intro 9291
intro 9292
gen 9293
gen 9294
intro 9295
gen 9296
gen 9297
mp 1638 9041 9298
intro 9299
+ 785 890
= 184 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 1084
all 9306
all 9307
+ 607 656
s 9309
* 9310 5
s 9311
= 760 9312
imp 9313 89
all 9314
imp 9315 89
* 1 9312
+ 9317 127
= 17 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9316 9323
imp 9324 89
imp 9325 89
imp 9308 9326
imp 9327 89
imp 9328 89
imp 1068 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 1212
all 9338
imp 1593 9339
all 9340
+ 614 0
= 184 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 1084
all 9347
all 9348
+ 270 0
s 9350
* 9351 5
s 9352
= 760 9353
imp 9354 89
all 9355
imp 9356 89
* 1 9353
+ 9358 127
= 17 9359
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 9357 9364
imp 9365 89
imp 9366 89
imp 9349 9367
imp 9368 89
imp 9369 89
imp 1068 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 1186
all 9379
ind 1593
imp 1958 1212
spec 1524 5 2309
spec 9382 1 9383
imp 1604 7699
imp 9385 89
imp 9386 89
imp 1068 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 8805 1958
imp 9395 9396
imp 8910 119
imp 8941 9398
all 9399
spec 1553 17 2309
spec 9400 5 9401
spec 9397 1 9402
mp 1549 9403 2309
= 657 9254
imp 9405 89
all 9406
imp 9407 89
+ 9259 142
= 17 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 9408 9414
imp 9415 89
imp 9416 89
imp 9253 9417
imp 9418 89
imp 9419 89
imp 1068 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
subst 9428 2501 17 4963 2309
mp 1476 9404 9429
mp 119 9384 9430
intro 9431
gen 9432
mp 9380 9381 9433
+ 818 614
= 184 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 1084
all 9440
all 9441
+ 614 270
s 9443
* 9444 5
s 9445
= 760 9446
imp 9447 89
all 9448
imp 9449 89
* 1 9446
+ 9451 127
= 17 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9450 9457
imp 9458 89
imp 9459 89
imp 9442 9460
imp 9461 89
imp 9462 89
imp 1068 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
s 148
* 9472 1
= 5 9473
imp 9474 89
imp 9471 9475
imp 9476 89
imp 9477 89
all 9478
s 1555
= 184 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 1084
all 9485
all 9486
s 1564
* 9488 5
s 9489
= 760 9490
imp 9491 89
all 9492
imp 9493 89
* 1 9490
+ 9495 127
= 17 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9494 9501
imp 9502 89
imp 9503 89
imp 9487 9504
imp 9505 89
imp 9506 89
imp 1068 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
s 9435
= 184 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 1084
all 9521
all 9522
s 9444
* 9524 5
s 9525
= 760 9526
imp 9527 89
all 9528
imp 9529 89
* 1 9526
+ 9531 127
= 17 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9530 9537
imp 9538 89
imp 9539 89
imp 9523 9540
imp 9541 89
imp 9542 89
imp 1068 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
+ 4388 785
= 184 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 1084
all 9557
all 9558
* 9480 5
s 9560
= 760 9561
imp 9562 89
all 9563
imp 9564 89
* 1 9561
+ 9566 127
= 17 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9565 9572
imp 9573 89
imp 9574 89
imp 9559 9575
imp 9576 89
imp 9577 89
imp 1068 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
+ 270 127
s 9587
* 9588 1
= 5 9589
imp 9590 89
imp 9586 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9551 9596
spec 1486 150 2309
spec 9597 1 9598
+ 127 6
s 150
+ 142 183
= 9602 1
+ 51 2057
= 1 9472
= 9472 1
+ 2057 51
+ 1995 51
= 9608 1
+ 51 127
+ 5 9610
spec 2408 127 2414
+ 127 51
+ 5 9613
+ 142 51
+ 17 9615
= 9616 25
spec 5473 51 5474
refl 9614
law 9619
subst 9617 9613 9610 9618 9620
+ 17 143
= 5638 9622
spec 3137 127 3138
spec 9623 51 9624
subst 9609 9614 9611 9621 9625
subst 9609 9611 9604 9612 9626
s 2057
= 1 9608
+ 2057 0
s 9630
+ 1995 0
s 9632
= 9633 208
add0 2057
law 9635
refl 9631
law 9637
subst 9634 9630 2057 9636 9638
addS 2057 0
law 9640
subst 9609 9631 9628 9639 9641
refl 9607
law 9643
subst 9629 9607 9628 9642 9644
= 9472 208
refl 9601
law 9647
subst 9646 150 2057 5475 9648
subst 9606 9628 9607 9645 9649
subst 9606 9607 9604 9627 9650
subst 9605 9601 9604 9651 9648
+ 127 2379
+ 142 2480
= 9654 1
+ 51 150
+ 51 148
= 9657 231
refl 9656
law 9659
subst 9658 150 2057 5475 9660
+ 142 231
+ 51 143
= 9662 9663
+ 270 8
+ 5 5122
= 9665 9666
all 9667
spec 34 127 2309
spec 9668 51 9669
spec 9664 5 9670
subst 9655 9656 9604 9661 9671
= 9602 143
refl 9600
law 9674
subst 9673 6 2379 2515 9675
subst 9603 9653 9604 9672 9676
subst 9603 9604 9601 9652 9677
subst 9428 9600 9601 9678 2309
mp 9515 9599 9679
subst 1372 5 9473 2309 2892
* 1 9472
* 5 9588
= 9683 1
+ 3193 7057
+ 1 9685
* 9588 5
= 1 9687
= 9687 1
+ 51 1995
* 9690 1
+ 51 6107
* 9692 5
= 9693 1
* 1995 1
+ 55 9695
* 6107 5
+ 232 9697
= 9698 1
+ 1 9695
+ 5 9697
= 9701 8
= 9697 1
+ 70 1916
+ 163 1996
= 9705 1
+ 3193 1916
* 5 127
+ 9708 1996
+ 9708 1
= 9709 9710
= 1999 6143
spec 66 142 2309
spec 9712 1 9713
refl 9707
law 9715
subst 9711 1916 7057 9714 9716
+ 1 1996
= 9705 9718
refl 9704
law 9720
subst 9719 70 3193 6072 9721
subst 9706 9707 9685 9717 9722
* 6107 1
+ 349 1999
= 9724 9725
* 5759 1
+ 1916 59
= 9727 9728
all 9729
spec 80 17 2309
spec 9730 142 9731
spec 9726 1 9732
subst 9703 9704 9685 9723 9733
refl 9700
law 9735
subst 9702 9695 9685 9734 9736
+ 1 9697
= 9698 9738
refl 9696
law 9740
subst 9739 55 1 7133 9741
subst 9699 9700 9686 9737 9742
* 9692 1
+ 55 9724
= 9744 9745
spec 3096 1995 3097
spec 9746 1 9747
subst 9694 9696 9686 9743 9748
= 9687 64
= 9588 1
+ 6107 51
= 9752 1
+ 51 142
+ 17 9754
+ 127 231
+ 51 128
= 9756 9757
spec 6161 51 6162
spec 9758 142 9759
+ 270 51
+ 127 9761
= 9762 128
spec 5124 51 5125
refl 9616
law 9765
subst 9763 9615 9754 9764 9766
spec 6247 51 6248
subst 9753 9616 9755 9767 9768
subst 9753 9755 9690 9760 9769
s 1995
= 1 9752
+ 6107 0
s 9773
= 9774 208
add0 1995
law 9776
refl 9633
law 9778
subst 9775 9632 1995 9777 9779
addS 1995 0
law 9781
subst 9753 9633 9771 9780 9782
refl 9608
law 9784
subst 9772 9608 9771 9783 9785
= 9588 208
spec 5124 17 5125
refl 9472
law 9789
subst 9787 148 1995 9788 9790
subst 9751 9771 9608 9786 9791
subst 9751 9608 9690 9770 9792
refl 9473
law 9794
subst 9750 9472 9690 9793 9795
subst 9689 9691 9686 9749 9796
subst 9688 9473 9686 9797 9795
* 1 9690
* 5 9692
= 9800 1
* 1 1995
+ 52 9802
* 5 51
* 5 6107
+ 9804 9805
= 9806 1
+ 1 9802
+ 5 9805
= 9809 8
* 5 128
+ 9708 59
= 9811 9812
spec 74 1 2309
spec 73 17 9814
spec 9813 142 9815
refl 9808
law 9817
subst 9810 9802 9685 9816 9818
+ 1 9805
= 9806 9820
spec 53 1 2309
refl 9803
law 9823
subst 9821 52 1 9822 9824
subst 9807 9808 9686 9819 9825
* 5 231
+ 9804 59
= 9827 9828
spec 73 51 9814
spec 9829 1995 9830
subst 9801 9803 9686 9826 9831
= 9683 59
refl 9682
law 9834
subst 9833 9472 9690 9793 9835
subst 9684 9799 9686 9832 9836
subst 9684 9686 9473 9798 9837
= 1999 69
imp 9839 89
all 9840
imp 9841 89
imp 7105 9842
= 2156 69
imp 9844 89
all 9845
imp 9846 89
imp 7030 9847
all 9848
spec 360 127 2309
spec 9849 1 9850
spec 9843 9472 9851
imp 9586 5802
spec 9853 1 2309
mp 9471 9854 2309
mp 4154 9852 9855
subst 5802 9682 9473 9838 9856
subst 5802 9473 5 9681 9857
intro 9858
mp 9474 2309 2309
intro 9860
intro 9861
mp 9476 2309 9862
intro 9863
dne 9864
mp 9474 9859 9865
intro 9866
mp 9471 2309 2309
intro 9868
intro 9869
mp 9476 2309 9870
intro 9871
dne 9872
mp 9471 9867 9873
intro 9874
mp 9477 9875 2309
mp 7095 2309 9876
intro 9877
gen 9878
mp 9479 9680 9879
intro 9880
dne 9881
intro 9882
gen 9883
intro 9884
gen 9885
mp 9341 9434 9886
intro 9887
gen 9888
gen 9889
mp 1597 9300 9890
intro 9891
= 184 6841
imp 9893 89
all 9894
imp 9895 89
imp 9896 1084
all 9897
all 9898
* 7958 5
s 9900
= 657 9901
imp 9902 89
all 9903
imp 9904 89
* 1 9901
+ 9906 142
= 17 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9905 9912
imp 9913 89
imp 9914 89
imp 9899 9915
imp 9916 89
imp 9917 89
imp 1068 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
= 760 9901
imp 9927 89
all 9928
imp 9929 89
+ 9906 127
= 17 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 89
imp 9899 9939
imp 9940 89
imp 9941 89
imp 1068 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 119
imp 9926 9951
all 9952
all 9953
imp 1553 9954
all 9955
= 657 233
imp 9957 89
all 9958
imp 9959 89
+ 238 142
= 17 9961
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 9960 9966
imp 9967 89
imp 9968 89
imp 1087 9969
imp 9970 89
imp 9971 89
imp 1068 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 1429 119
imp 9980 9981
all 9982
all 9983
ind 1553
spec 1430 1 2309
mp 1429 9986 2309
subst 1026 1 51 9987 2594
spec 1430 5 2309
mp 9980 9989 2309
subst 1958 51 1 9988 9990
intro 9991
intro 9992
gen 9993
gen 9994
mp 9984 9985 9995
= 17 399
imp 9997 89
imp 8805 9998
imp 9999 89
imp 10000 89
all 10001
= 184 8950
imp 10003 89
all 10004
imp 10005 89
imp 10006 1084
all 10007
all 10008
s 890
* 10010 5
s 10011
= 760 10012
imp 10013 89
all 10014
imp 10015 89
* 1 10012
+ 10017 127
= 17 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10016 10023
imp 10024 89
imp 10025 89
imp 10009 10026
imp 10027 89
imp 10028 89
imp 1068 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
= 5 666
imp 10038 89
imp 8910 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10037 10044
spec 1486 17 2309
spec 10045 5 10046
mp 9926 10047 2309
= 17 666
imp 10049 89
imp 8910 10050
imp 10051 89
imp 10052 89
all 10053
= 657 10012
imp 10055 89
all 10056
imp 10057 89
+ 10017 142
= 17 10059
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 10058 10064
imp 10065 89
imp 10066 89
imp 10009 10067
imp 10068 89
imp 10069 89
imp 1068 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
= 184 8988
imp 10079 89
all 10080
imp 10081 89
imp 10082 1084
all 10083
all 10084
s 6841
* 10086 5
s 10087
= 760 10088
imp 10089 89
all 10090
imp 10091 89
* 1 10088
+ 10093 127
= 17 10094
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 10092 10099
imp 10100 89
imp 10101 89
imp 10085 10102
imp 10103 89
imp 10104 89
imp 1068 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
* 658 1
= 5 10114
imp 10115 89
imp 9203 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10113 10121
spec 1486 127 2309
spec 10122 5 10123
mp 10078 10124 2309
= 8057 1
mp 10049 2309 2309
intro 10127
intro 10128
mp 10051 2309 10129
intro 10130
dne 10131
subst 1655 17 666 10132 7315
= 8057 10114
= 4293 8952
imp 10135 89
all 10136
imp 10137 89
+ 8957 270
= 17 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10138 10144
imp 10145 89
imp 10146 89
imp 8949 10147
imp 10148 89
imp 10149 89
imp 1068 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 9203 1958
imp 10158 10159
= 760 8990
imp 10161 89
all 10162
imp 10163 89
+ 8995 127
= 17 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10164 10170
imp 10171 89
imp 10172 89
imp 8987 10173
imp 10174 89
imp 10175 89
imp 1068 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 119
imp 9015 10185
all 10186
spec 10187 5 2309
spec 10160 1 10188
= 127 663
imp 10190 89
imp 8941 10191
mp 8941 2309 2309
intro 10193
intro 10194
mp 10192 2309 10195
intro 10196
dne 10197
mp 8941 10189 10198
mp 8910 2309 2309
intro 10200
intro 10201
mp 10051 2309 10202
intro 10203
dne 10204
mp 8910 10199 10205
refl 663
law 10207
subst 10134 5 1 10206 10208
subst 10126 666 17 10133 10209
mp 10190 2309 2309
intro 10211
intro 10212
mp 10192 2309 10213
intro 10214
dne 10215
subst 4309 663 17 10210 10216
mp 4279 2309 10217
intro 10218
gen 10219
mp 10054 10125 10220
intro 10221
dne 10222
mp 37 2309 10223
intro 10224
gen 10225
mp 10002 10048 10226
intro 10227
dne 10228
intro 10229
intro 10230
gen 10231
gen 10232
intro 10233
gen 10234
mp 9956 9996 10235
mp 1554 9892 10236
intro 10237
spec 92 5 2309
subst 1212 5 1 2309 10239
intro 10240
gen 10241
gen 10242
mp 1525 10238 10243
intro 10244
= 17 208
imp 10246 89
all 10247
spec 433 5 2309
mp 269 10249 2309
= 17 58
imp 10251 89
imp 1113 10252
imp 10253 89
imp 10254 89
all 10255
= 184 658
imp 10257 89
all 10258
imp 10259 89
imp 10260 1084
all 10261
all 10262
* 1000 5
s 10264
= 657 10265
imp 10266 89
all 10267
imp 10268 89
* 1 10265
+ 10270 142
= 17 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 10269 10276
imp 10277 89
imp 10278 89
imp 10263 10279
imp 10280 89
imp 10281 89
imp 1068 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
spec 1486 1 2309
spec 1485 5 10291
subst 9279 17 208 2309 2309
mp 10290 10292 10293
spec 7001 1 2309
subst 1655 17 58 2309 7315
= 1914 64
refl 349
law 10298
subst 10297 127 6 2309 10299
subst 7046 58 17 10296 10300
mp 350 10295 10301
intro 10302
intro 10303
mp 10251 2309 2309
intro 10305
intro 10306
mp 10253 2309 10307
intro 10308
dne 10309
mp 10251 10304 10310
intro 10311
mp 1113 2309 2309
intro 10313
intro 10314
mp 10253 2309 10315
intro 10316
dne 10317
mp 1113 10312 10318
intro 10319
mp 10254 10320 2309
mp 7003 2309 10321
intro 10322
gen 10323
mp 10256 10294 10324
intro 10325
dne 10326
mp 353 2309 10327
intro 10328
gen 10329
mp 10248 10250 10330
intro 10331
dne 10332
intro 10333
intro 10334
gen 10335
gen 10336
mp 1522 10245 10337
intro 10338
= 1916 2030
imp 10340 89
all 10341
= 1999 127
imp 10343 89
all 10344
imp 10345 89
+ 5971 1
= 10347 142
imp 10348 89
all 10349
imp 10350 89
spec 102 142 2309
subst 5843 0 17 7316 10352
intro 10353
= 128 0
imp 10355 89
all 10356
imp 10357 89
spec 1508 17 2309
+ 0 142
= 5702 10360
imp 10361 89
all 10362
imp 10363 89
+ 0 5
= 6176 10365
imp 10366 89
all 10367
imp 10368 89
= 143 0
imp 10370 89
all 10371
imp 10372 89
imp 10369 10373
+ 570 1
= 10375 18
imp 10376 89
all 10377
imp 10378 89
imp 10379 8569
all 10380
spec 181 17 2309
spec 10381 0 10382
spec 10374 127 10383
= 10347 10360
imp 10385 89
all 10386
imp 10387 89
= 5702 5971
imp 10389 89
all 10390
imp 10391 89
+ 270 142
= 5716 10393
imp 10394 89
all 10395
imp 10396 89
+ 10393 1
= 10398 5
imp 10399 89
all 10400
imp 10401 89
imp 10402 5728
imp 10397 10403
spec 5743 2030 5744
spec 10404 8483 10405
= 1998 2030
= 931 1
imp 10408 5728
spec 125 1998 2309
spec 10409 2030 10410
= 1 5971
spec 5473 17 5474
refl 2030
law 10414
subst 10412 2030 1998 10413 10415
mp 10407 10411 10416
mp 10392 10406 10417
= 143 10360
imp 10419 89
all 10420
imp 10421 89
= 10398 270
imp 10423 89
all 10424
imp 10425 89
imp 5758 10402
imp 10426 10427
+ 607 270
+ 10429 1
= 10430 17
imp 10431 89
all 10432
imp 10433 89
= 10430 5
imp 10435 89
all 10436
imp 10437 89
imp 123 10438
imp 10434 10439
all 10440
spec 140 2030 2309
spec 10441 127 10442
spec 10428 8483 10443
mp 10351 10444 2309
= 127 8483
imp 4309 5758
spec 125 127 2309
spec 10447 8483 10448
= 1 10360
spec 3 127 2309
refl 8483
law 10452
subst 10450 8483 127 10451 10453
mp 10446 10449 10454
mp 10422 10445 10455
mp 10388 10418 10456
mp 10364 10384 10457
mp 10358 10359 10458
mp 1786 10354 10459
intro 10460
= 4304 142
imp 10462 89
all 10463
imp 10464 89
= 10347 1996
imp 10466 89
all 10467
imp 10468 89
= 10398 6127
imp 10470 89
all 10471
imp 10472 89
+ 6127 1
= 10474 5
imp 10475 89
all 10476
imp 10477 89
imp 10478 10402
imp 10473 10479
spec 10441 1916 10442
spec 10480 127 10481
= 2030 1916
= 5971 1
imp 10484 10402
spec 125 2030 2309
spec 10485 1916 10486
= 1 1996
refl 1916
law 10489
subst 10488 1916 2030 2309 10490
mp 10483 10487 10491
mp 10469 10482 10492
= 6412 142
imp 10494 89
all 10495
imp 10496 89
= 4304 4298
imp 10498 89
all 10499
imp 10500 89
= 10474 4320
imp 10502 89
all 10503
imp 10504 89
+ 4320 1
= 10506 5
imp 10507 89
all 10508
imp 10509 89
imp 10510 10478
imp 10505 10511
+ 5080 1
= 10513 17
imp 10514 89
all 10515
imp 10516 89
= 10513 5
imp 10518 89
all 10519
imp 10520 89
imp 123 10521
imp 10517 10522
all 10523
spec 140 1916 2309
spec 10524 1914 10525
spec 10512 127 10526
= 5134 607
imp 10528 89
all 10529
imp 10530 89
= 10474 2154
imp 10532 89
all 10533
imp 10534 89
imp 123 10535
imp 10531 10536
= 5382 614
imp 10538 89
all 10539
imp 10540 89
+ 5088 1
= 10542 4058
imp 10543 89
all 10544
imp 10545 89
imp 123 10546
imp 10541 10547
all 10548
= 5437 127
imp 10550 89
all 10551
imp 10552 89
+ 5085 1
= 10554 163
imp 10555 89
all 10556
imp 10557 89
imp 123 10558
imp 10553 10559
all 10560
all 10561
spec 172 142 2309
spec 10562 142 10563
spec 10549 1 10564
spec 10537 5 10565
spec 107 142 2309
mp 5769 10566 10567
imp 383 375
spec 221 5 2309
spec 10569 1 10570
mp 215 10571 2309
mp 219 10568 10572
mp 10501 10527 10573
= 1914 127
= 4298 1
imp 10576 10510
spec 125 1914 2309
spec 10577 127 10578
mp 10575 10579 2309
mp 10497 10574 10580
mp 10465 10493 10581
mp 10351 10461 10582
mp 10346 2309 10583
intro 10584
= 2156 142
imp 10586 89
all 10587
imp 10588 89
spec 10587 1 2309
= 5572 5971
+ 1 2154
= 10592 5472
= 2154 142
imp 10593 10594
+ 1 5088
= 10596 13
= 5088 5
imp 10597 10598
all 10599
spec 46 1999 2309
spec 10600 127 10601
spec 10595 142 10602
= 2155 1
+ 4298 1999
+ 4320 2154
= 10606 1
* 270 25
* 607 150
= 10609 1
= 10609 2156
refl 10608
law 10612
subst 10611 25 5 2309 10613
subst 10610 1996 5971 2309 10614
= 1 10609
* 607 128
+ 4320 2156
= 10617 10618
* 614 8
+ 4058 4060
= 10620 10621
all 10622
spec 74 270 2309
spec 10623 17 10624
spec 10619 1 10625
subst 10616 10608 10605 10626 10613
subst 10607 10608 5971 10615 10627
= 2155 10592
= 1 4320
refl 4298
law 10631
subst 10630 4298 142 2309 10632
refl 5572
law 10634
subst 10629 142 4298 10633 10635
subst 10604 10605 5971 10628 10636
mp 10591 10603 10637
mp 10343 10590 10638
intro 10639
mp 10589 2309 10640
intro 10641
gen 10642
mp 122 2309 10643
intro 10644
dne 10645
mp 10346 2309 10646
intro 10647
mp 215 10585 10648
intro 10649
dne 10650
mp 10346 2309 10651
intro 10652
gen 10653
mp 10342 2309 10654
intro 10655
dne 10656
mp 7095 2309 10657
intro 10658
gen 10659
mp 352 2309 10660
intro 10661
dne 10662
intro 10663
intro 10664
gen 10665
gen 10666
gen 10667
mp 1518 10339 10668
intro 10669
spec 228 0 7176
mp 1507 10671 2309
mp 112 10672 7197
intro 10673
gen 10674
mp 1509 10670 10675
intro 10676
spec 2663 1 2664
mp 1154 10678 8820
subst 1026 1 51 2309 2594
mp 2661 10679 10680
intro 10681
spec 1499 1 2309
mp 1498 10683 2309
mp 1155 10682 10684
intro 10685
intro 10686
gen 10687
mp 1503 10677 10688
intro 10689
spec 1493 1 2309
spec 1492 51 10691
mp 1498 10692 2309
spec 97 1 2309
mp 97 10693 10694
intro 10695
gen 10696
mp 1500 10690 10697
intro 10698
imp 207 136
imp 1212 10700
spec 1195 5 2309
spec 10701 1 10702
mp 1186 10703 2309
mp 207 10704 2309
mp 123 5525 10705
spec 1195 1 2309
spec 1194 5 10707
mp 379 10708 2309
mp 1188 10709 2309
mp 219 10706 10710
mp 119 2309 10711
intro 10712
subst 1372 5 0 2309 2892
subst 119 0 5 10714 2309
intro 10715
= 48 17
imp 10717 89
all 10718
imp 10719 89
spec 1181 5 2309
subst 511 1 0 2309 2309
mp 10720 10721 10722
mp 1187 10716 10723
subst 1026 1 5 10724 2594
mp 119 2309 10725
intro 10726
mp 207 10713 10727
intro 10728
dne 10729
mp 119 2309 10730
intro 10731
subst 1958 0 1 5884 2309
intro 10733
spec 1181 1 2309
subst 379 5 0 2309 2309
mp 1180 10735 10736
mp 206 10734 10737
mp 119 2309 10738
intro 10739
mp 1188 10732 10740
intro 10741
dne 10742
intro 10743
intro 10744
gen 10745
gen 10746
mp 1494 10699 10747
intro 10748
imp 1442 340
all 10750
imp 1489 10751
all 10752
imp 1429 340
all 10754
ind 1489
subst 340 51 1 9988 3482
intro 10757
gen 10758
mp 10755 10756 10759
= 5 399
imp 10761 89
imp 8805 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 9950 10767
spec 1486 5 2309
spec 10768 1 10769
mp 1442 10770 2309
subst 1372 5 1477 2309 2892
= 231 663
imp 10773 89
all 10774
imp 10775 89
imp 340 10776
imp 3780 10777
spec 347 183 2309
spec 10778 1 10779
spec 335 17 2309
mp 3776 10780 10781
imp 8805 340
spec 10783 1 2309
mp 1476 10784 2309
mp 340 10782 10785
subst 340 1477 5 10772 10786
intro 10787
mp 1478 2309 2309
intro 10789
intro 10790
mp 1480 2309 10791
intro 10792
dne 10793
mp 1478 10788 10794
intro 10795
mp 1476 2309 2309
intro 10797
intro 10798
mp 1480 2309 10799
intro 10800
dne 10801
mp 1476 10796 10802
intro 10803
mp 1481 10804 2309
mp 269 2309 10805
intro 10806
gen 10807
mp 1483 10771 10808
intro 10809
dne 10810
intro 10811
gen 10812
intro 10813
gen 10814
mp 10753 10760 10815
mp 1490 10749 10816
intro 10817
imp 10002 89
= 127 666
imp 10820 89
imp 8910 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 8071 89
all 10827
imp 8122 89
all 10829
imp 10830 89
all 10831
spec 431 5 2309
spec 10832 1 10833
spec 429 127 10834
= 142 10114
imp 10836 89
imp 9203 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
spec 10840 1 2309
= 142 1061
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 1060 10848
imp 10849 89
= 607 258
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 256 10855
imp 10856 89
= 607 1076
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 1075 10862
imp 10863 89
imp 10857 10864
imp 1601 10865
all 10866
all 10867
= 184 1606
imp 10869 89
all 10870
imp 10871 89
+ 1611 17
= 142 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 10872 10878
imp 10879 89
imp 10880 89
imp 10868 10881
imp 10882 89
imp 10883 89
imp 10850 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
spec 8908 17 2309
= 1056 8231
imp 10891 89
all 10892
imp 10893 89
+ 8236 51
= 127 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10894 10900
imp 10901 89
* 281 142
s 10903
= 1071 10904
imp 10905 89
all 10906
imp 10907 89
* 1 10904
+ 10909 1069
= 270 10910
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10908 10915
imp 10916 89
imp 842 10917
imp 1446 10918
all 10919
all 10920
imp 10921 10827
imp 10922 89
imp 10923 89
imp 10902 10924
imp 10925 89
spec 10887 5 2309
mp 10902 2309 2309
= 760 8950
imp 10929 89
all 10930
imp 10931 89
+ 9254 1
* 1000 270
s 10934
= 10933 10935
imp 10936 89
all 10937
imp 10938 89
* 1 10935
+ 10940 6780
= 607 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10939 10946
imp 10947 89
imp 8359 10948
imp 10932 10949
* 281 607
s 10951
= 1071 10952
imp 10953 89
all 10954
imp 10955 89
* 1 10952
+ 10957 1069
= 614 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 10956 10963
imp 10964 89
imp 623 10965
imp 10082 10966
all 10967
spec 10968 5 2309
spec 10950 1 10969
= 5382 6841
imp 10971 89
all 10972
imp 10973 89
= 5437 5
imp 10975 89
all 10976
imp 10977 89
imp 10978 2336
imp 4341 10979
spec 2369 607 2371
spec 10980 890 10981
mp 1446 10982 2309
spec 117 607 2309
mp 10974 10983 10984
mp 9896 10970 10985
mp 842 10986 2309
intro 10987
intro 10988
gen 10989
gen 10990
mp 10921 2309 10991
mp 8071 10992 2309
intro 10993
mp 10923 10928 10994
intro 10995
mp 10926 10927 10996
intro 10997
mp 10889 10890 10998
intro 10999
mp 8910 2309 11000
+ 1451 1
* 7958 17
s 11003
= 11002 11004
imp 11005 89
all 11006
imp 11007 89
* 1 11004
+ 11009 1450
= 127 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 11008 11015
imp 11016 89
= 657 11004
imp 11018 89
all 11019
imp 11020 89
+ 11009 142
= 127 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
imp 11021 11027
imp 11028 89
* 10010 127
s 11030
= 4293 11031
imp 11032 89
all 11033
imp 11034 89
* 1 11031
+ 11036 270
= 142 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11035 11042
imp 11043 89
= 7 11031
imp 11045 89
all 11046
imp 11047 89
+ 11036 5
= 142 11049
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 11048 11054
imp 11055 89
imp 11056 4309
imp 11044 11057
* 10086 142
s 11059
= 184 11060
imp 11061 89
all 11062
imp 11063 89
* 1 11060
+ 11065 17
= 270 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11064 11071
imp 11072 89
= 7 11060
imp 11074 89
all 11075
imp 11076 89
+ 11065 5
= 270 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11077 11083
imp 11084 89
imp 11085 119
imp 11073 11086
all 11087
spec 8363 656 8384
spec 11088 127 11089
spec 11058 666 11090
mp 11029 11091 2309
= 4293 658
imp 11093 89
all 11094
imp 11095 89
= 4315 890
imp 11097 89
all 11098
imp 11099 89
* 890 127
s 11101
= 7 11102
imp 11103 89
all 11104
imp 11105 89
* 1 11102
+ 11107 5
= 142 11108
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
imp 11106 11113
imp 11114 89
+ 1606 1
= 11116 11031
imp 11117 89
all 11118
imp 11119 89
+ 11036 1605
= 142 11121
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
imp 11120 11126
imp 11127 89
imp 11115 11128
imp 11100 11129
imp 9896 10918
all 11131
spec 11132 142 2309
spec 11130 1 11133
spec 107 656 2309
mp 11096 11134 11135
mp 8071 11136 2309
mp 11017 11092 11137
mp 10820 11001 11138
intro 11139
mp 10823 10843 11140
intro 11141
mp 10842 2309 11142
intro 11143
gen 11144
mp 10828 10835 11145
intro 11146
dne 11147
intro 11148
mp 913 2309 2309
intro 11150
intro 11151
mp 1432 2309 11152
intro 11153
dne 11154
mp 913 11149 11155
intro 11156
mp 1116 2309 2309
intro 11158
intro 11159
mp 1432 2309 11160
intro 11161
dne 11162
mp 1116 11157 11163
intro 11164
mp 1433 2309 2309
intro 11166
intro 11167
mp 1435 2309 11168
intro 11169
dne 11170
mp 1433 11165 11171
intro 11172
mp 1068 2309 2309
intro 11174
intro 11175
mp 1435 2309 11176
intro 11177
dne 11178
mp 1068 11173 11179
intro 11180
mp 1436 11181 2309
mp 10826 2309 11182
intro 11183
gen 11184
mp 1438 2309 11185
intro 11186
dne 11187
mp 10819 2309 11188
intro 11189
gen 11190
mp 1441 2309 11191
intro 11192
dne 11193
intro 11194
gen 11195
gen 11196
mp 1487 10818 11197
intro 11198
= 657 8231
imp 11200 89
all 11201
imp 11202 89
+ 8236 142
= 127 11204
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 11203 11209
imp 11210 89
imp 8244 5876
imp 11211 11212
all 8304
= 607 712
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 711 11219
imp 11220 89
imp 11221 119
imp 7724 11222
all 11223
all 11224
all 11225
spec 725 5 2309
spec 11226 1 11227
spec 723 0 11228
spec 11214 17 11229
spec 11213 51 11230
mp 1417 11231 2309
mp 1068 11232 2309
intro 11233
mp 1417 2309 2309
intro 11235
intro 11236
mp 1419 2309 11237
intro 11238
dne 11239
mp 1417 11234 11240
intro 11241
mp 1087 2309 2309
intro 11243
intro 11244
mp 1419 2309 11245
intro 11246
dne 11247
mp 1087 11242 11248
intro 11249
mp 1420 2309 2309
intro 11251
intro 11252
mp 1422 2309 11253
intro 11254
dne 11255
mp 1420 11250 11256
intro 11257
mp 1422 2309 11176
intro 11259
dne 11260
mp 1068 11258 11261
intro 11262
mp 1423 11263 2309
mp 8447 2309 11264
intro 11265
gen 11266
mp 1425 2309 11267
intro 11268
dne 11269
mp 1286 2309 11270
intro 11271
gen 11272
mp 1428 2309 11273
intro 11274
dne 11275
intro 11276
gen 11277
mp 1431 11199 11278
intro 11279
imp 474 1404
all 11281
all 11282
= 7 6
imp 11284 89
all 11285
imp 11286 89
imp 7434 1404
spec 11282 208 2309
spec 11288 1 11289
spec 107 208 2309
mp 11287 11290 11291
gen 11292
intro 11293
all 11288
imp 11282 11295
all 11296
= 7 0
imp 11298 89
all 11299
imp 11300 89
imp 11301 1404
all 11302
ind 11282
spec 196 1 2309
imp 112 201
imp 250 11306
spec 5603 0 5604
spec 11307 1 11308
mp 11301 11309 2309
mp 112 11310 7197
mp 195 11305 11311
intro 11312
dne 11313
intro 11314
gen 11315
mp 11303 11304 11316
spec 1207 1 2309
imp 2662 1154
imp 340 11319
spec 225 51 2309
spec 11320 1 11321
mp 340 11322 7202
refl 51
law 11324
subst 1155 51 1 2309 11325
mp 1155 2309 11326
intro 11327
mp 2662 11323 11328
mp 1154 11318 11329
mp 1163 11330 2309
imp 1162 1368
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 518 1404
spec 11337 1 2309
mp 474 11338 2309
mp 1154 10678 2309
mp 2661 11340 10680
intro 11341
mp 1156 11339 11342
imp 592 89
imp 1162 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
spec 11347 1 2309
imp 1212 1186
imp 885 11351
spec 1216 1 2309
spec 1215 5 11353
spec 11352 17 11354
mp 379 11355 2309
mp 885 11356 2309
mp 511 2609 11357
intro 11358
mp 11333 11350 11359
intro 11360
intro 11361
mp 379 2309 2309
intro 11363
intro 11364
mp 1399 2309 11365
intro 11366
dne 11367
mp 379 11362 11368
intro 11369
mp 1399 2309 2611
intro 11371
dne 11372
mp 1162 11370 11373
intro 11374
mp 1400 11375 2309
mp 11349 2309 11376
intro 11377
gen 11378
mp 1402 11343 11379
intro 11380
dne 11381
intro 11382
mp 1198 2309 3803
intro 11384
dne 11385
mp 474 11383 11386
intro 11387
mp 1198 2309 8817
intro 11389
dne 11390
mp 1154 11388 11391
intro 11392
mp 1199 2309 2309
intro 11394
intro 11395
mp 1201 2309 11396
intro 11397
dne 11398
mp 1199 11393 11399
intro 11400
mp 1201 2309 11365
intro 11402
dne 11403
mp 379 11401 11404
intro 11405
mp 1202 11406 2309
mp 11336 2309 11407
intro 11408
gen 11409
mp 1204 11331 11410
intro 11411
dne 11412
mp 1403 2309 11413
intro 11414
imp 92 89
imp 1162 11416
imp 11417 89
spec 1401 1 2309
spec 92 1 2309
mp 92 2609 11420
intro 11421
mp 11418 11419 11422
intro 11423
mp 1403 2309 11424
intro 11425
mp 1163 11415 11426
intro 11427
dne 11428
mp 1403 2309 11429
intro 11430
imp 1890 89
imp 1398 11432
imp 11433 89
spec 1401 1055 2309
mp 1398 2309 2309
spec 102 1055 2309
subst 1890 0 1 5884 11437
mp 1890 11436 11438
intro 11439
mp 11434 11435 11440
intro 11441
mp 1403 2309 11442
intro 11443
mp 207 11431 11444
intro 11445
dne 11446
intro 11447
intro 11448
imp 1791 1404
spec 11450 1 2309
imp 136 201
imp 835 11452
spec 5603 5 5604
spec 11453 17 11454
mp 474 11455 2309
= 760 6
imp 11457 89
all 11458
imp 11459 89
imp 11460 136
spec 363 5 2309
spec 11461 17 11462
mp 681 11463 2309
mp 470 11456 11464
mp 518 11451 11465
intro 11466
gen 11467
mp 11282 11449 11468
intro 11469
gen 11470
intro 11471
gen 11472
mp 11297 11317 11473
mp 11283 11294 11474
mp 1405 11280 11475
intro 11476
imp 1391 89
imp 1690 11478
imp 1154 11479
all 11480
* 1055 1055
= 2530 11482
imp 11483 89
all 11484
imp 11485 89
= 2530 1238
imp 11487 89
all 11488
imp 11489 89
imp 219 11478
imp 1154 11491
all 11492
imp 11493 1398
imp 11490 11494
imp 1387 11495
spec 1382 1055 2309
spec 11496 51 11497
+ 1055 0
= 11499 1055
spec 1385 0 2309
= 11499 1
= 11499 4248
refl 11499
law 11504
subst 11503 1055 2384 2468 11505
subst 11502 2438 2384 2442 11506
subst 11502 2384 1055 3551 11507
mp 11500 11501 11508
intro 11509
mp 1387 11498 11510
+ 2320 51
= 11512 11482
spec 11484 51 2309
= 11512 1
+ 51 2385
= 1 11482
= 11482 1
* 2384 2384
= 11519 1
+ 2384 2384
spec 2427 2384 2433
* 51 2384
+ 11523 11523
= 11524 1
+ 2384 11523
= 11526 2425
= 11523 1
+ 1224 1224
= 11529 1
+ 51 1224
= 11531 231
refl 11531
law 11533
subst 11532 1224 51 3065 11534
+ 1 1224
= 11529 11536
refl 11529
law 11538
subst 11537 1224 51 3065 11539
subst 11530 11531 2384 11535 11540
spec 3072 51 3078
subst 11528 11529 2384 11541 11542
refl 11526
law 11544
subst 11527 11523 2384 11543 11545
+ 1 11523
= 11524 11547
refl 11524
law 11549
subst 11548 11523 2384 11543 11550
subst 11525 11526 11521 11546 11551
spec 3092 2384 3098
subst 11520 11524 11521 11552 11553
subst 11520 11521 11516 11522 11554
* 2384 1055
= 11556 3090
refl 11556
law 11558
subst 11557 1055 2384 2468 11559
* 1 1055
= 11482 11561
refl 11482
law 11563
subst 11562 1055 2384 2468 11564
subst 11518 11556 11519 11560 11565
subst 11518 11519 11516 11555 11566
subst 11517 11482 11516 11567 11564
+ 2385 51
= 11569 1
+ 51 2424
= 11571 231
refl 11571
law 11573
subst 11572 2424 2385 2434 11574
spec 2578 51 2579
subst 11570 11571 11516 11575 11576
= 11512 3171
refl 11512
law 11579
subst 11578 2320 2385 2473 11580
subst 11515 11569 11516 11577 11581
subst 11515 11516 11482 11568 11582
mp 11513 11514 11583
intro 11584
mp 11486 11511 11585
spec 8462 1 8463
spec 8461 51 11587
mp 1154 11588 2309
mp 1690 11589 2309
mp 8456 8457 11590
intro 11591
intro 11592
intro 11593
gen 11594
mp 11481 11586 11595
mp 1398 11477 11596
intro 11597
= 1244 142
imp 11599 89
all 11600
imp 11601 89
= 657 1238
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 11602 11607
imp 11608 89
imp 11609 123
all 11610
imp 11611 1368
imp 1154 11612
all 11613
imp 11614 89
imp 1296 11615
imp 11616 89
imp 1378 11617
imp 11617 1378
imp 11619 89
imp 11618 11620
spec 1366 5 2309
mp 11619 2309 2309
intro 11623
intro 11624
mp 11621 11622 11625
intro 11626
dne 11627
imp 375 11344
imp 1154 11629
spec 11630 1 2309
mp 1154 11631 2309
imp 2336 89
imp 11633 375
spec 1234 5 2309
spec 11634 1 11635
imp 11609 89
all 11637
spec 1284 17 2309
= 657 142
imp 11640 89
all 11641
imp 11642 89
spec 196 127 2309
* 394 394
+ 11645 1
= 11646 142
imp 11647 89
all 11648
imp 11649 89
= 657 11645
imp 11651 89
all 11652
imp 11653 89
* 656 656
= 4293 11655
imp 11656 89
all 11657
imp 11658 89
+ 11655 1
= 11660 5
imp 11661 89
all 11662
imp 11663 89
imp 11664 6932
imp 11659 11665
= 4315 17
imp 11667 89
all 11668
imp 11669 89
= 4315 5
imp 11671 89
all 11672
imp 11673 89
imp 123 11674
imp 11670 11675
all 11676
* 183 183
spec 140 394 2309
spec 11677 11678 11679
spec 11666 127 11680
mp 11654 11681 2309
= 11646 435
imp 11683 89
all 11684
imp 11685 89
= 11660 1332
imp 11687 89
all 11688
imp 11689 89
= 1333 5
imp 11691 89
all 11692
imp 11693 89
imp 11694 11664
imp 11690 11695
* 658 658
+ 11697 1
= 11698 17
imp 11699 89
all 11700
imp 11701 89
= 11698 5
imp 11703 89
all 11704
imp 11705 89
imp 123 11706
imp 11702 11707
all 11708
* 1 1
spec 140 11678 2309
spec 11709 11710 11711
spec 11696 127 11712
= 11660 69
imp 11714 89
all 11715
imp 11716 89
imp 2366 11717
imp 2362 11718
= 4293 127
imp 11720 89
all 11721
imp 11722 89
+ 8057 1
= 11724 163
imp 11725 89
all 11726
imp 11727 89
imp 123 11728
imp 11723 11729
all 11730
= 4315 127
imp 11732 89
all 11733
imp 11734 89
* 890 17
+ 11736 1
= 11737 163
imp 11738 89
all 11739
imp 11740 89
imp 123 11741
imp 11735 11742
all 11743
all 11744
spec 172 183 2309
spec 11745 1 11746
spec 11731 183 11747
spec 11719 1 11748
imp 136 2366
imp 1305 11750
= 4293 17
imp 11752 89
all 11753
imp 11754 89
imp 123 6932
imp 11755 11756
all 11757
spec 140 183 2309
spec 11758 5 11759
spec 11751 1 11760
mp 3647 11761 2309
= 1244 270
imp 11763 89
all 11764
imp 11765 89
= 4293 1238
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 11766 11771
imp 11772 89
imp 11773 136
spec 11774 1 2309
mp 11609 11775 2309
mp 123 11762 11776
mp 2336 11749 11777
mp 2336 11778 11777
mp 11686 11713 11779
mp 11602 2309 2309
intro 11781
intro 11782
mp 11608 2309 11783
intro 11784
dne 11785
mp 11602 11780 11786
mp 11650 11682 11787
mp 11643 11644 11788
mp 89 2309 11789
intro 11790
gen 11791
mp 11638 11639 11792
intro 11793
dne 11794
intro 11795
mp 1232 11636 11796
mp 219 11632 11797
mp 511 11798 2309
intro 11799
intro 11800
intro 11801
gen 11802
mp 11614 7639 11803
intro 11804
mp 11617 11628 11805
intro 11806
intro 11807
intro 11808
gen 11809
gen 11810
mp 1383 11598 11811
intro 11812
mp 1154 2309 8820
imp 1348 89
all 11815
spec 1284 5 2309
imp 2336 1163
imp 1654 11818
imp 1212 11819
spec 1300 5 2309
spec 11820 17 11821
mp 885 11822 2309
mp 1296 11823 2309
imp 201 2336
imp 6755 11825
spec 2369 208 2371
spec 11826 17 11827
imp 136 11460
spec 190 5 2309
spec 11829 1 11830
imp 11609 136
spec 11832 1 2309
mp 1348 11833 2309
mp 123 11831 11834
mp 188 11828 11835
imp 11609 1791
spec 1330 17 2309
mp 1654 2309 2309
intro 11839
intro 11840
mp 1660 2309 11841
intro 11842
dne 11843
mp 1654 11838 11844
spec 11837 1 11845
mp 1348 11846 2309
mp 518 11836 11847
mp 835 11824 11848
mp 1661 11849 2309
mp 89 2309 11850
intro 11851
gen 11852
mp 11816 11817 11853
intro 11854
dne 11855
intro 11856
intro 11857
intro 11858
gen 11859
mp 1358 11814 11860
intro 11861
intro 11862
mp 1362 2309 11863
mp 1154 11318 2309
mp 1163 11865 2309
imp 11773 123
all 11867
imp 11868 11344
imp 1154 11869
spec 11870 1 2309
spec 1191 1 2309
spec 1190 17 11872
= 64 17
spec 509 5 2309
* 5 17
= 11876 1
= 1 69
= 70 3193
spec 66 5 2309
spec 11879 1 11880
refl 59
law 11882
subst 11878 59 64 11881 11883
subst 11877 59 17 2309 11884
mp 11874 11875 11885
intro 11886
mp 511 11873 11887
spec 8810 17 8811
mp 1860 11889 8813
mp 1654 11890 2309
mp 588 7294 11891
mp 4508 11892 7316
intro 11893
mp 4269 11888 11894
mp 206 11895 7199
intro 11896
mp 3478 7198 11897
mp 340 11322 11898
imp 2336 1959
spec 204 5 2309
spec 11900 17 11901
mp 835 11902 2309
= 70 17
spec 53 5 2309
subst 11904 51 1 10680 11905
subst 11878 59 5 11906 11883
subst 1958 59 17 2309 11907
mp 6594 11903 11908
intro 11909
mp 1155 11910 11326
intro 11911
mp 2662 11899 11912
mp 1154 11871 11913
= 1333 142
imp 11915 89
all 11916
imp 11917 89
* 127 127
+ 11919 1
= 11920 270
imp 11921 89
all 11922
imp 11923 89
imp 11924 11774
= 1333 607
imp 11926 89
all 11927
imp 11928 89
= 1244 607
imp 11930 89
all 11931
imp 11932 89
= 4315 1238
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 11933 11938
imp 11939 89
imp 11940 123
imp 11929 11941
all 11942
spec 1352 127 2309
spec 11943 5 11944
spec 11925 1 11945
all 1794
imp 11947 89
= 1333 444
imp 11949 89
all 11950
imp 11951 89
= 11920 1942
imp 11953 89
all 11954
imp 11955 89
= 6508 5
imp 11957 89
all 11958
imp 11959 89
= 11920 5
imp 11961 89
all 11962
imp 11963 89
imp 11960 11964
imp 11956 11965
* 142 142
+ 11967 1
= 11968 17
imp 11969 89
all 11970
imp 11971 89
= 11968 5
imp 11973 89
all 11974
imp 11975 89
imp 123 11976
imp 11972 11977
all 11978
spec 140 435 2309
spec 11979 69 11980
spec 11966 127 11981
= 25 17
imp 11983 89
all 11984
imp 11985 89
= 128 142
imp 11987 89
all 11988
imp 11989 89
= 11920 1914
imp 11991 89
all 11992
imp 11993 89
imp 136 11994
imp 11990 11995
= 143 270
imp 11997 89
all 11998
imp 11999 89
= 162 1996
imp 12001 89
all 12002
imp 12003 89
imp 123 12004
imp 12000 12005
all 12006
= 6412 163
imp 12008 89
all 12009
imp 12010 89
imp 123 12011
imp 6739 12012
all 12013
all 12014
spec 172 5 2309
spec 12015 17 12016
spec 12007 5 12017
spec 11996 5 12018
imp 132 89
imp 730 89
imp 12021 459
spec 221 17 2309
spec 12022 5 12023
mp 12020 12024 2309
mp 470 12019 12025
spec 107 5 2309
mp 11986 12026 12027
mp 11952 11982 12028
= 69 127
imp 6553 11960
spec 125 69 2309
spec 12031 127 12032
mp 12030 12033 2309
mp 11948 12029 12034
mp 11918 11946 12035
mp 11609 12036 2309
intro 12037
gen 12038
mp 11611 11914 12039
mp 511 12040 11887
mp 89 2309 12041
intro 12042
all 11832
spec 11870 5 2309
mp 1296 12045 2309
= 11920 142
imp 12047 89
all 12048
imp 12049 89
= 11968 270
imp 12051 89
all 12052
imp 12053 89
imp 11773 730
imp 12054 12055
spec 11943 17 11944
spec 12056 1 12057
= 11920 444
imp 12059 89
all 12060
imp 12061 89
= 11968 1942
imp 12063 89
all 12064
imp 12065 89
imp 11960 11976
imp 12066 12067
* 270 270
+ 12069 1
= 12070 17
imp 12071 89
all 12072
imp 12073 89
= 12070 5
imp 12075 89
all 12076
imp 12077 89
imp 123 12078
imp 12074 12079
all 12080
spec 140 1332 2309
spec 12081 69 12082
spec 12068 127 12083
= 11968 1914
imp 12085 89
all 12086
imp 12087 89
imp 730 12088
imp 5754 12089
= 6412 1996
imp 12091 89
all 12092
imp 12093 89
imp 123 12094
imp 5769 12095
all 12096
= 10474 163
imp 12098 89
all 12099
imp 12100 89
imp 123 12101
imp 5782 12102
all 12103
all 12104
spec 172 17 2309
spec 12105 17 12106
spec 12097 17 12107
spec 12090 5 12108
mp 5750 12109 5797
mp 132 12110 2309
mp 12062 12084 12111
mp 11948 12112 12034
mp 12050 12058 12113
mp 11609 12114 2309
intro 12115
gen 12116
mp 12044 12046 12117
mp 885 12118 2309
mp 89 2309 12119
intro 12120
mp 215 12043 12121
intro 12122
dne 12123
mp 89 2309 12124
intro 12125
gen 12126
mp 378 2309 12127
intro 12128
dne 12129
intro 12130
mp 474 12131 11386
intro 12132
mp 1154 12133 11391
intro 12134
mp 1199 12135 11399
intro 12136
mp 379 12137 11404
intro 12138
mp 1202 12139 2309
mp 89 2309 12140
intro 12141
gen 12142
mp 1204 11866 12143
intro 12144
dne 12145
intro 12146
dne 12147
intro 12148
mp 1358 2309 2309
intro 12150
intro 12151
mp 1360 2309 12152
intro 12153
dne 12154
mp 1358 12149 12155
intro 12156
mp 1360 2309 8817
intro 12158
dne 12159
mp 1154 12157 12160
intro 12161
mp 1361 12162 2309
intro 12163
mp 1363 11864 12164
intro 12165
gen 12166
mp 1367 11813 12167
intro 12168
spec 1234 1 2309
spec 1233 5 12170
= 760 127
imp 12172 89
all 12173
imp 12174 89
spec 196 17 2309
+ 1238 1
= 12177 127
imp 12178 89
all 12179
imp 12180 89
= 657 11678
imp 12182 89
all 12183
imp 12184 89
+ 11678 1
= 12186 5
imp 12187 89
all 12188
imp 12189 89
imp 12190 2366
imp 12185 12191
* 208 208
spec 11758 12193 11759
spec 12192 17 12194
mp 1345 2309 2309
intro 12196
intro 12197
mp 1347 2309 12198
intro 12199
dne 12200
mp 1345 12195 12201
= 12177 1332
imp 12203 89
all 12204
imp 12205 89
= 12186 11919
imp 12207 89
all 12208
imp 12209 89
imp 11964 12190
imp 12210 12211
= 11646 17
imp 12213 89
all 12214
imp 12215 89
= 11646 5
imp 12217 89
all 12218
imp 12219 89
imp 123 12220
imp 12216 12221
all 12222
spec 140 12193 2309
spec 12223 435 12224
spec 12212 17 12225
= 12186 163
imp 12227 89
all 12228
imp 12229 89
imp 201 12230
imp 835 12231
* 394 17
+ 12233 1
= 12234 1914
imp 12235 89
all 12236
imp 12237 89
imp 123 12238
imp 3951 12239
all 12240
* 656 17
+ 12242 1
= 12243 163
imp 12244 89
all 12245
imp 12246 89
imp 123 12247
imp 1305 12248
all 12249
all 12250
spec 172 208 2309
spec 12251 5 12252
spec 12241 208 12253
spec 12232 5 12254
mp 474 12255 2309
mp 474 12256 2309
mp 12206 12226 12257
mp 1337 12258 2309
mp 12181 12202 12259
mp 12175 12176 12260
intro 12261
mp 1197 12171 12262
intro 12263
intro 12264
gen 12265
gen 12266
gen 12267
mp 1353 12169 12268
intro 12269
imp 1348 518
imp 1654 12271
spec 1327 5 2309
spec 12272 1 12273
mp 1296 12274 2309
mp 1263 12275 2309
intro 12276
gen 12277
intro 12278
gen 12279
mp 1331 12270 12280
intro 12281
= 1333 17
imp 12283 89
all 12284
imp 12285 89
= 184 1332
imp 12287 89
all 12288
imp 12289 89
= 760 11919
imp 12291 89
all 12292
imp 12293 89
imp 11964 2336
imp 12294 12295
spec 2369 435 2371
spec 12296 5 12297
spec 1323 5 2309
mp 1296 12299 2309
mp 12290 12298 12300
= 1333 435
imp 12302 89
all 12303
imp 12304 89
= 11920 1332
imp 12306 89
all 12307
imp 12308 89
imp 11694 11964
imp 12309 12310
spec 11979 11710 11980
spec 12311 5 12312
= 11920 69
imp 12314 89
all 12315
imp 12316 89
imp 136 12317
imp 132 12318
spec 12015 1 12016
spec 170 5 12320
spec 12319 1 12321
mp 123 12322 2309
mp 123 12323 2309
mp 12305 12313 12324
mp 1256 2309 2309
intro 12326
intro 12327
mp 1262 2309 12328
intro 12329
dne 12330
mp 1256 12325 12331
mp 12286 12301 12332
mp 5627 5628 12333
intro 12334
mp 215 5665 12335
intro 12336
intro 12337
gen 12338
gen 12339
mp 1328 12282 12340
intro 12341
+ 233 1
= 12343 435
imp 12344 89
all 12345
imp 12346 89
= 7 233
imp 12348 89
all 12349
imp 12350 89
= 184 8231
imp 12352 89
all 12353
imp 12354 89
+ 8231 1
= 12356 5
imp 12357 89
all 12358
imp 12359 89
imp 12360 201
imp 12355 12361
s 55
spec 5603 12363 5604
spec 12362 11710 12364
= 208 12363
= 6 1
imp 12367 201
spec 125 208 2309
spec 12368 12363 12369
= 1 233
= 233 1
spec 15 1 2309
spec 14 51 12373
= 1 2395
s 4248
= 2500 208
add0 1
law 12378
refl 12376
law 12380
subst 12377 4248 1 12379 12381
addS 1 0
law 12383
subst 8751 12376 208 12382 12384
refl 3171
law 12386
subst 12375 3171 208 12385 12387
= 233 208
refl 12363
law 12390
subst 12389 55 1 7133 12391
subst 12372 208 3171 12388 12392
subst 12372 3171 231 12374 12393
subst 12371 12363 231 12394 12391
subst 12367 3171 231 12374 12388
subst 12367 231 12363 12395 12396
mp 12366 12370 12397
mp 12351 12365 12398
= 12356 1332
imp 12400 89
all 12401
imp 12402 89
imp 11694 12360
imp 12403 12404
+ 8277 1
= 12406 17
imp 12407 89
all 12408
imp 12409 89
= 12406 5
imp 12411 89
all 12412
imp 12413 89
imp 123 12414
imp 12410 12415
all 12416
spec 140 12363 2309
spec 12417 11710 12418
spec 12405 11710 12419
= 12356 69
imp 12421 89
all 12422
imp 12423 89
imp 123 12424
imp 269 12425
imp 1296 12426
= 12356 163
imp 12428 89
all 12429
imp 12430 89
imp 123 12431
imp 269 12432
imp 1654 12433
all 12434
all 12435
spec 1317 51 2309
spec 12436 1 12437
spec 12435 1 12438
spec 12427 1 12439
mp 1154 12440 2309
mp 1154 8814 2309
mp 340 12441 12442
spec 107 1 2309
mp 107 12443 12444
mp 12347 12420 12445
= 11710 11710
= 435 1
imp 12448 11694
spec 125 11710 2309
spec 12449 11710 12450
refl 11710
law 12452
mp 12447 12451 12453
mp 1248 12446 12454
mp 12347 12399 12455
intro 12456
gen 12457
mp 1324 12342 12458
intro 12459
= 1307 12242
imp 12461 89
all 12462
imp 12463 89
* 270 127
s 12465
+ 12466 1
* 658 127
= 12467 12468
imp 12469 89
all 12470
imp 12471 89
+ 12468 1
= 12473 5
imp 12474 89
all 12475
imp 12476 89
= 12467 5
imp 12478 89
all 12479
imp 12480 89
imp 12477 12481
imp 12472 12482
* 607 142
s 12484
+ 12485 1
= 12486 17
imp 12487 89
all 12488
imp 12489 89
= 12486 5
imp 12491 89
all 12492
imp 12493 89
imp 123 12494
imp 12490 12495
all 12496
s 163
spec 140 12498 2309
spec 12497 6780 12499
spec 12483 70 12500
+ 161 51
+ 12502 1
= 12503 12242
imp 12504 89
all 12505
imp 12506 89
= 1307 12502
imp 12508 89
all 12509
imp 12510 89
+ 12465 51
= 12467 12512
imp 12513 89
all 12514
imp 12515 89
+ 12512 1
= 12517 5
imp 12518 89
all 12519
imp 12520 89
imp 12521 12481
imp 12516 12522
+ 163 51
spec 12497 12524 12499
spec 12523 6780 12525
= 12498 12524
= 1306 1
imp 12528 12481
spec 125 12498 2309
spec 12529 12524 12530
+ 51 9708
= 1 12502
= 12502 1
+ 9708 51
* 17 142
+ 12536 1
+ 1 12536
= 12537 12538
spec 15 9708 2309
spec 12539 51 12540
= 12502 3171
spec 7058 5 7059
refl 12524
law 12544
subst 12542 163 9708 12543 12545
subst 12534 12535 12532 12541 12546
subst 12533 12524 12532 12547 12545
s 9708
+ 12536 51
= 1 12550
= 12550 1
+ 9708 0
s 12553
+ 12536 0
s 12555
= 12556 208
add0 9708
law 12558
refl 12554
law 12560
subst 12557 12553 9708 12559 12561
addS 9708 0
law 12563
subst 12552 12554 12549 12562 12564
refl 12535
law 12566
subst 12551 12535 12549 12565 12567
= 1306 208
refl 12498
law 12570
subst 12569 163 9708 12543 12571
subst 12528 12549 12535 12568 12572
subst 12528 12535 12532 12541 12573
subst 12528 12532 12524 12548 12574
mp 12527 12531 12575
mp 12511 12526 12576
+ 161 17
+ 12578 1
= 12579 12242
imp 12580 89
all 12581
imp 12582 89
= 12503 12578
imp 12584 89
all 12585
imp 12586 89
+ 12465 127
= 12517 12588
imp 12589 89
all 12590
imp 12591 89
+ 12588 1
= 12593 5
imp 12594 89
all 12595
imp 12596 89
imp 12597 12521
imp 12592 12598
+ 12484 51
+ 12600 1
= 12601 17
imp 12602 89
all 12603
imp 12604 89
= 12601 5
imp 12606 89
all 12607
imp 12608 89
imp 123 12609
imp 12605 12610
all 12611
+ 163 5
spec 140 12524 2309
spec 12612 12613 12614
spec 12599 6780 12615
= 162 161
imp 12617 89
all 12618
imp 12619 89
+ 12465 1
= 12621 12465
imp 12622 89
all 12623
imp 12624 89
+ 12465 5
= 12517 12626
imp 12627 89
all 12628
imp 12629 89
imp 340 12630
imp 12625 12631
+ 12484 1
= 12633 12484
imp 12634 89
all 12635
imp 12636 89
+ 12484 17
+ 12638 1
+ 12484 5
= 12639 12640
imp 12641 89
all 12642
imp 12643 89
imp 123 12644
imp 12637 12645
all 12646
* 614 270
+ 12648 1
= 12649 127
imp 12650 89
all 12651
imp 12652 89
+ 12648 17
+ 12654 1
= 12655 150
imp 12656 89
all 12657
imp 12658 89
imp 123 12659
imp 12653 12660
all 12661
all 12662
spec 159 163 2309
spec 12663 163 12664
spec 12647 51 12665
spec 12632 5 12666
spec 107 163 2309
mp 12620 12667 12668
mp 269 12669 2309
mp 12587 12616 12670
= 12613 6780
= 12578 1
imp 12673 12597
spec 125 12613 2309
spec 12674 6780 12675
+ 5 9708
= 1 12242
= 12242 1
* 9610 5
* 9754 17
= 12681 1
+ 232 163
+ 3053 161
= 12684 1
+ 5 163
+ 17 161
= 12687 25
refl 12686
law 12689
subst 12688 163 9708 12543 12690
+ 1 161
= 12684 12692
refl 12683
law 12694
subst 12693 232 5 3059 12695
subst 12685 12686 12677 12691 12696
* 9754 1
+ 55 1916
= 12698 12699
spec 3096 127 3097
spec 12700 5 12701
subst 12682 12683 12677 12697 12702
= 12242 3193
= 656 1
= 1 9615
= 9615 1
s 4972
s 6012
= 12709 208
refl 12708
law 12711
subst 12710 4972 127 4974 12712
addS 127 0
law 12714
subst 12707 12708 394 12713 12715
refl 9613
law 12717
subst 12706 9613 394 12716 12718
subst 12705 9613 9610 9618 12719
refl 6780
law 12721
subst 12704 394 9610 12720 12722
subst 12679 12680 12677 12703 12723
subst 12678 6780 12677 12724 12722
+ 9708 5
spec 12539 5 12540
= 12578 42
refl 12613
law 12729
subst 12728 163 9708 12543 12730
subst 12673 12726 12677 12727 12731
subst 12673 12677 6780 12725 12732
mp 12672 12676 12733
mp 12583 12671 12734
mp 12507 12577 12735
mp 12464 12501 12736
= 4293 142
imp 12738 89
all 12739
imp 12740 89
= 12473 1914
imp 12742 89
all 12743
imp 12744 89
imp 136 12745
imp 12741 12746
= 4315 270
imp 12748 89
all 12749
imp 12750 89
= 11737 1996
imp 12752 89
all 12753
imp 12754 89
imp 123 12755
imp 12751 12756
all 12757
= 6842 127
imp 12759 89
all 12760
imp 12761 89
* 6841 17
+ 12763 1
= 12764 163
imp 12765 89
all 12766
imp 12767 89
imp 123 12768
imp 12762 12769
all 12770
all 12771
spec 172 394 2309
spec 12772 17 12773
spec 12758 5 12774
spec 12747 1 12775
mp 1305 12776 2309
mp 123 12777 2309
mp 12247 12737 12778
intro 12779
intro 12780
intro 12781
gen 12782
gen 12783
gen 12784
gen 12785
mp 1318 12460 12786
intro 12787
imp 1959 1163
imp 8505 12789
imp 1212 12790
spec 1291 5 2309
spec 12791 1 12792
mp 1186 12793 2309
= 51 5
spec 2663 5 2664
mp 1296 12796 2309
subst 1372 5 51 2309 2892
mp 12795 12797 12798
intro 12799
mp 1287 12794 12800
spec 11900 1 11901
mp 201 12802 2309
mp 202 12801 12803
intro 12804
intro 12805
intro 12806
gen 12807
gen 12808
mp 1301 12788 12809
intro 12810
spec 1158 5 2649
mp 1186 12812 2309
mp 1287 12813 2309
mp 119 2309 12814
intro 12815
intro 12816
intro 12817
intro 12818
gen 12819
gen 12820
mp 1292 12811 12821
intro 12822
= 1244 183
imp 12824 89
all 12825
imp 12826 89
+ 281 1
= 12828 1238
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
imp 12827 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 1284 12838
all 12839
= 1244 0
imp 12841 89
all 12842
imp 12843 89
= 231 1238
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
imp 12844 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
ind 1284
spec 12852 0 2309
mp 1231 12856 2309
intro 12857
mp 12854 12855 12858
= 1244 656
imp 12860 89
all 12861
imp 12862 89
+ 898 1
= 12864 1238
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 1348 12874
spec 1280 5 2309
spec 12875 1 12876
mp 1263 12877 2309
mp 1278 2309 12878
intro 12879
gen 12880
mp 1283 2309 12881
intro 12882
dne 12883
intro 12884
gen 12885
mp 12840 12859 12886
mp 1285 12823 12887
intro 12888
= 12177 183
imp 12890 89
all 12891
imp 12892 89
s 6
* 12894 12894
= 12828 12895
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
imp 12893 12900
imp 12901 89
spec 1276 208 2309
* 281 281
= 7 12904
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 12190 12909
imp 12910 89
= 8 11678
imp 12912 89
all 12913
imp 12914 89
= 1238 1
imp 12915 12916
imp 12190 12917
spec 229 12193 2309
spec 12918 6 12919
= 1268 5
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
= 8 394
imp 12926 89
all 12927
imp 12928 89
imp 12925 12929
spec 1234 6 2309
spec 12930 12193 12931
mp 12833 12932 2309
mp 12893 12920 12933
mp 1260 2309 2309
intro 12935
intro 12936
mp 1262 2309 12937
intro 12938
dne 12939
mp 1260 12934 12940
spec 1251 208 2309
subst 12911 12193 6 12941 12942
mp 12902 12903 12943
intro 12944
mp 1278 2309 12945
intro 12946
spec 1276 1 2309
imp 136 11694
imp 1337 12949
= 11920 17
imp 12951 89
all 12952
imp 12953 89
imp 123 11964
imp 12954 12955
all 12956
spec 140 11710 2309
spec 12957 5 12958
spec 12950 6 12959
mp 1256 12960 12331
mp 5682 12961 5699
mp 12827 2309 12962
mp 12832 12963 2309
intro 12964
mp 12835 12948 12965
intro 12966
mp 1278 2309 12967
intro 12968
mp 12833 12947 12969
intro 12970
dne 12971
intro 12972
gen 12973
gen 12974
mp 1281 12889 12975
intro 12976
spec 107 11710 2309
mp 1248 2309 12978
spec 1242 1 2309
mp 1242 12979 12980
intro 12981
gen 12982
mp 1252 12977 12983
intro 12984
s 11710
+ 12986 1882
= 12987 12193
spec 1240 1882 2309
+ 1236 3021
= 12990 1
+ 1 11710
+ 1 12992
+ 51 12993
= 1 1238
* 231 231
* 2379 2379
= 12997 1
+ 231 12992
spec 2431 1 2432
spec 2430 12992 13000
* 1 231
+ 3070 13002
* 5 2379
+ 3043 13004
= 13005 1
+ 231 13002
+ 2379 13004
= 13008 2428
= 13004 1
+ 52 11710
+ 9804 435
+ 1 435
= 13012 13013
refl 13011
law 13015
subst 13014 52 1 9822 13016
spec 9829 1 9830
subst 13010 13011 12992 13017 13018
refl 13007
law 13020
subst 13009 13002 12992 13019 13021
+ 1 13004
= 13005 13023
= 3043 1
= 3052 1
+ 51 55
= 3056 231
refl 13027
law 13029
subst 13028 55 1 7133 13030
= 3052 7137
refl 3071
law 13033
subst 13032 1224 51 3065 13034
subst 13026 13027 231 13031 13035
spec 3072 1 3078
subst 13025 3071 231 13036 13037
refl 13003
law 13039
subst 13024 3070 231 13038 13040
subst 13006 13007 12999 13022 13041
spec 3096 1 3097
spec 3095 231 13043
subst 12998 13003 12999 13042 13044
subst 12998 12999 12994 13001 13045
* 231 208
* 2379 6
= 13048 3093
refl 13047
law 13050
subst 13049 208 231 12396 13051
* 1 6
= 1238 13053
refl 12193
law 13055
subst 13054 208 231 12396 13056
subst 12916 13047 12996 13052 13057
subst 12916 12996 12994 13046 13058
subst 12995 12193 12994 13059 13056
+ 51 11710
+ 13061 1882
+ 51 435
+ 13063 3021
= 13064 1
+ 11710 1882
+ 51 13066
+ 435 3021
+ 51 13068
= 13069 231
= 13068 1
+ 11710 1
+ 1 13072
+ 435 5
+ 5 13074
= 13075 8
= 1244 13013
spec 15 11710 2309
spec 13077 1 13078
refl 13073
law 13080
subst 13076 13072 12992 13079 13081
+ 435 8
+ 5 1244
= 13083 13084
+ 1332 8
+ 5 1333
= 13086 13087
all 13088
spec 34 11710 2309
spec 13089 1 13090
spec 13085 1 13091
subst 13071 13073 12993 13082 13092
refl 13067
law 13094
subst 13070 13066 12993 13093 13095
+ 13063 1
+ 51 1244
= 13097 13098
spec 2431 11710 2432
spec 13099 1882 13100
subst 13065 13067 12994 13096 13101
+ 1 3021
= 12990 13103
= 1236 1
+ 11710 51
spec 13077 51 13078
+ 435 51
= 1 13108
= 13108 1
+ 11710 0
s 13111
+ 435 0
s 13113
= 13114 208
add0 11710
law 13116
refl 13112
law 13118
subst 13115 13111 11710 13117 13119
addS 11710 0
law 13121
subst 13110 13112 12986 13120 13122
refl 13106
law 13124
subst 13109 13106 12986 13123 13125
subst 13105 13106 13061 13107 13126
refl 12987
law 13128
subst 13104 12986 13061 13127 13129
subst 12991 13062 12994 13102 13130
subst 12991 12994 12193 13060 13131
mp 12988 12989 13132
intro 13133
gen 13134
mp 1243 12985 13135
intro 13136
mp 201 2309 3272
intro 13138
dne 13139
intro 13140
gen 13141
gen 13142
mp 1235 13137 13143
intro 13144
+ 1218 0
= 13146 0
spec 1221 0 2309
= 13146 1
= 13146 4248
mul0 0
law 13151
refl 13146
law 13153
subst 13150 1218 0 13152 13154
subst 13149 4245 0 4247 13155
mp 13147 13148 13156
intro 13157
mp 1223 2309 13158
= 2455 1224
spec 1226 0 2309
= 2455 1
= 1 1224
refl 1224
law 13164
subst 13163 1224 51 3065 13165
subst 13162 51 1224 13166 2459
mp 13160 13161 13167
intro 13168
mp 1228 13159 13169
intro 13170
mp 1231 13145 13171
intro 13172
* 142 59
= 13174 17
spec 10344 59 2309
* 270 69
= 13177 1
* 1914 1
* 4298 5
= 13180 1
= 13180 64
refl 13179
law 13183
subst 13182 1914 127 2309 13184
subst 13181 349 17 2309 13185
= 1 13180
* 4298 1
* 270 70
= 13188 13189
* 2154 1
* 607 59
= 13191 13192
all 13193
spec 86 142 2309
spec 13194 5 13195
spec 13190 1 13196
subst 13187 13179 13174 13197 13184
subst 13178 13179 17 13186 13198
mp 13175 13176 13199
intro 13200
mp 10346 2309 13201
intro 13202
gen 13203
mp 352 2309 13204
intro 13205
dne 13206
mp 7095 2309 13207
intro 13208
gen 13209
mp 352 2309 13210
intro 13211
dne 13212
intro 13213
intro 13214
gen 13215
gen 13216
gen 13217
mp 1217 13173 13218
intro 13219
spec 1175 1 2309
mp 1154 13221 2309
mp 1163 13222 2309
imp 1154 7586
imp 13224 89
imp 13225 89
imp 511 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
spec 13229 1 2309
spec 1190 5 11872
mp 379 13233 2309
= 0 5
spec 3479 5 3480
spec 8810 5 8811
mp 1860 13237 8813
mp 1296 13238 2309
mp 269 13236 13239
mp 13235 13240 10714
intro 13241
mp 1188 13234 13242
mp 206 13243 7199
intro 13244
mp 3478 7198 13245
mp 340 11322 13246
mp 2662 13247 11328
mp 1154 2309 13248
spec 225 1 2309
spec 224 5 13250
mp 1188 10709 13242
mp 219 13251 13252
mp 1164 13253 2309
mp 474 13249 13254
intro 13255
mp 1199 11363 13256
intro 13257
mp 1202 13232 13258
intro 13259
intro 13260
mp 1164 2309 2309
intro 13262
intro 13263
mp 1166 2309 13264
intro 13265
dne 13266
mp 1164 13261 13267
intro 13268
mp 1156 2309 2309
intro 13270
intro 13271
mp 1166 2309 13272
intro 13273
dne 13274
mp 1156 13269 13275
intro 13276
mp 1167 2309 2309
intro 13278
intro 13279
mp 1169 2309 13280
intro 13281
dne 13282
mp 1167 13277 13283
intro 13284
mp 1169 2309 11365
intro 13286
dne 13287
mp 379 13285 13288
intro 13289
mp 1170 13290 2309
mp 13231 2309 13291
intro 13292
gen 13293
mp 1172 13223 13294
intro 13295
dne 13296
intro 13297
intro 13298
gen 13299
mp 1208 13220 13300
intro 13301
= 6334 17
imp 13303 89
all 13304
imp 13305 89
= 128 163
imp 13307 89
all 13308
imp 13309 89
= 143 161
imp 13311 89
all 13312
imp 13313 89
= 162 5
imp 13315 89
all 13316
imp 13317 89
imp 13318 730
imp 13314 13319
spec 8572 70 8573
spec 13320 5 13321
= 143 1914
imp 13323 89
all 13324
imp 13325 89
imp 340 13326
spec 370 17 2309
spec 13327 1 13328
mp 340 13329 7202
mp 13310 13322 13330
imp 6062 13318
spec 125 70 2309
spec 13332 5 13333
mp 1183 13334 2309
mp 13306 13331 13335
intro 13336
= 163 349
subst 13338 1 0 2309 6081
subst 6062 4242 0 6086 13339
subst 1958 70 0 13340 6082
mp 1187 2309 13341
intro 13342
mp 207 13337 13343
mp 132 2309 13344
intro 13345
gen 13346
mp 1185 2309 13347
intro 13348
dne 13349
intro 13350
intro 13351
gen 13352
gen 13353
mp 1196 13302 13354
intro 13355
mp 206 2309 10737
intro 13357
intro 13358
intro 13359
gen 13360
gen 13361
mp 1192 13356 13362
intro 13363
= 1 2105
refl 48
law 13366
subst 13365 48 5 2309 13367
subst 1958 48 0 4965 13368
mp 1187 2309 13369
intro 13370
gen 13371
mp 1179 2309 13372
intro 13373
dne 13374
intro 13375
gen 13376
mp 1182 13364 13377
intro 13378
imp 1372 89
imp 13380 89
imp 1156 13381
imp 13382 89
imp 13383 89
imp 511 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
spec 13387 1 2309
mp 1164 13270 2309
intro 13391
mp 1167 11363 13392
intro 13393
mp 1170 13390 13394
intro 13395
mp 13389 2309 13396
intro 13397
dne 13398
intro 13399
intro 13400
gen 13401
mp 1159 8815 13402
intro 13403
mp 1162 2309 13404
intro 13405
dne 13406
intro 13407
intro 13408
gen 13409
mp 1176 13379 13410
intro 13411
imp 1442 89
all 13413
imp 13414 89
imp 1149 13415
all 13416
imp 1429 89
all 13418
imp 13419 89
ind 1149
spec 13418 51 2309
mp 1099 13422 2309
intro 13423
mp 13420 13421 13424
imp 9950 89
all 13426
imp 13427 89
spec 13426 58 2309
s 12468
+ 13430 1
= 13431 9901
imp 13432 89
all 13433
imp 13434 89
+ 9906 12468
= 17 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13435 13441
imp 13442 89
imp 13443 89
imp 9899 13444
imp 13445 89
imp 13446 89
imp 1068 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 1476 13455
spec 1145 5 2309
spec 13456 1 13457
mp 1113 13458 2309
mp 1143 13429 13459
intro 13460
mp 13428 2309 13461
intro 13462
gen 13463
mp 1148 2309 13464
intro 13465
dne 13466
intro 13467
gen 13468
mp 13417 13425 13469
mp 1150 13412 13470
intro 13471
* 658 142
s 13473
+ 13474 1
= 13475 9901
imp 13476 89
all 13477
imp 13478 89
+ 9906 13473
= 17 13480
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 13479 13485
imp 13486 89
imp 13487 89
imp 9899 13488
imp 13489 89
imp 13490 89
imp 1068 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
* 890 270
s 13500
+ 13501 1
= 13502 10012
imp 13503 89
all 13504
imp 13505 89
+ 10017 13500
= 17 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13506 13512
imp 13513 89
imp 13514 89
imp 10009 13515
imp 13516 89
imp 13517 89
imp 1068 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 8409 265
imp 10006 13527
all 13528
all 13529
imp 13530 89
imp 13514 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
all 13537
imp 623 265
imp 10082 13539
all 13540
all 13541
imp 13542 89
imp 10101 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
= 818 787
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 784 13556
imp 13557 89
imp 13558 265
imp 778 13559
all 13560
all 13561
imp 13562 89
imp 774 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
all 13571
all 13572
spec 810 5 2309
spec 13573 1 13574
spec 808 394 13575
spec 13551 12233 13576
* 6841 607
s 13578
+ 13579 1
= 13580 10088
imp 13581 89
all 13582
imp 13583 89
+ 10093 13578
= 17 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 13584 13590
imp 13591 89
imp 13592 89
imp 10085 13593
imp 13594 89
imp 13595 89
imp 1068 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
s 4388
= 184 13605
imp 13606 89
all 13607
imp 13608 89
imp 13609 1084
all 13610
all 13611
* 8950 614
s 13613
+ 13614 1
s 8950
* 13616 5
s 13617
= 13615 13618
imp 13619 89
all 13620
imp 13621 89
* 1 13618
+ 13623 13613
= 17 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
imp 13622 13629
imp 13630 89
imp 13631 89
imp 13612 13632
imp 13633 89
imp 13634 89
imp 1068 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
= 127 1061
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 1060 13648
imp 13649 89
= 270 1076
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 1075 13655
imp 13656 89
imp 8122 13657
imp 10082 13658
all 13659
all 13660
= 127 13585
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 13584 13666
imp 13667 89
imp 13668 89
imp 13661 13669
imp 13670 89
imp 13671 89
imp 13650 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
spec 13641 5 2309
spec 13675 1 2309
= 1056 8277
imp 13680 89
all 13681
imp 13682 89
+ 8282 51
= 142 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13683 13689
imp 13690 89
= 231 890
imp 13692 89
all 13693
imp 13694 89
= 231 6841
imp 13696 89
all 13697
imp 13698 89
imp 8331 8244
imp 13699 13700
spec 13529 0 2309
spec 13701 51 13702
spec 335 270 2309
mp 13695 13703 13704
mp 13691 13705 2309
mp 1068 2309 13706
= 5 614
imp 13708 89
* 281 270
s 13710
= 1071 13711
imp 13712 89
all 13713
imp 13714 89
* 1 13711
+ 13716 1069
= 607 13717
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13715 13722
imp 13723 89
= 12828 8950
imp 13725 89
all 13726
imp 13727 89
= 1268 8988
imp 13729 89
all 13730
imp 13731 89
* 1000 607
s 13733
= 7 13734
imp 13735 89
all 13736
imp 13737 89
* 1 13734
+ 13739 5
= 614 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13738 13745
imp 13746 89
imp 13747 1015
imp 13732 13748
imp 794 8409
imp 13609 13750
all 13751
spec 13752 6 2309
spec 13749 58 13753
= 1268 6
imp 13755 89
all 13756
imp 13757 89
imp 2336 13758
spec 190 6 2309
spec 13759 614 13760
mp 1601 13761 2309
mp 13728 13754 13762
* 394 607
s 13764
= 7 13765
imp 13766 89
all 13767
imp 13768 89
* 1 13765
+ 13770 5
= 614 13771
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13769 13776
imp 13777 89
= 10933 13734
imp 13779 89
all 13780
imp 13781 89
+ 13739 6780
= 614 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13782 13788
imp 13789 89
imp 13778 13790
imp 4367 13791
* 281 614
s 13793
= 1071 13794
imp 13795 89
all 13796
imp 13797 89
* 1 13794
+ 13799 1069
= 785 13800
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13798 13805
imp 13806 89
imp 794 13807
imp 8946 13808
all 13809
spec 13810 5 2309
spec 13792 1 13811
mp 1601 13812 2309
all 13752
s 6797
= 184 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 828
all 13820
all 13821
= 760 8988
imp 13823 89
all 13824
imp 13825 89
imp 719 13778
imp 13826 13827
imp 13822 13828
s 9204
= 184 13830
imp 13831 89
all 13832
imp 13833 89
* 183 818
s 13835
= 7 13836
imp 13837 89
all 13838
imp 13839 89
* 1 13836
+ 13841 5
= 4388 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13840 13847
imp 13848 89
imp 13849 794
imp 13834 13850
all 13851
all 13852
imp 8409 794
imp 13609 13854
imp 13853 13855
all 13856
* 183 4388
s 13858
= 7 13859
imp 13860 89
all 13861
imp 13862 89
* 1 13859
+ 13864 5
= 6797 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13863 13870
imp 13871 89
imp 13872 827
imp 606 13873
all 13874
all 13875
imp 623 827
imp 835 13877
imp 13876 13878
all 13879
all 13880
* 183 6797
s 13882
= 7 13883
imp 13884 89
all 13885
imp 13886 89
* 1 13883
+ 13888 5
= 9204 13889
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 13887 13894
imp 13895 89
= 4388 616
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 613 13901
imp 13902 89
imp 13896 13903
imp 606 13904
all 13905
all 13906
= 785 738
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 736 13912
imp 13913 89
imp 13914 13849
imp 835 13915
imp 13907 13916
all 13917
all 13918
all 13919
* 183 9204
s 13921
= 7 13922
imp 13923 89
all 13924
imp 13925 89
v n13
* 1 13922
+ 13928 5
= 13927 13929
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 13926 13934
imp 13935 89
imp 13936 623
imp 606 13937
all 13938
all 13939
imp 842 13872
imp 835 13941
imp 13940 13942
all 13943
all 13944
all 13945
all 13946
v n14
= 13948 820
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 817 13953
imp 13954 89
imp 13955 623
imp 606 13956
all 13957
all 13958
= 9204 616
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 613 13964
imp 13965 89
imp 842 13966
imp 835 13967
imp 13959 13968
all 13969
all 13970
all 13971
all 13972
all 13973
spec 851 270 2309
spec 13974 142 13975
spec 13947 127 13976
spec 13920 17 13977
spec 13881 6841 13978
spec 13857 5 13979
spec 13829 1 13980
mp 13814 13981 2309
mp 10006 13982 2309
mp 265 13983 2309
mp 8409 13813 13984
mp 13724 13763 13985
intro 13986
imp 1959 2336
imp 136 13988
spec 225 5 2309
spec 13989 614 13990
spec 11461 614 11462
mp 10006 13992 2309
mp 8147 13991 13993
mp 13709 13994 2309
mp 1601 13987 13995
mp 1083 2309 13996
intro 13997
* 6 17
s 13999
+ 14000 1
* 12894 142
s 14002
= 14001 14003
imp 14004 89
all 14005
imp 14006 89
* 1 14003
+ 14008 13999
= 270 14009
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
imp 14007 14014
imp 14015 89
subst 1372 5 614 2309 2892
+ 8990 1
s 8988
* 14019 142
s 14020
= 14018 14021
imp 14022 89
all 14023
imp 14024 89
* 1 14021
+ 14026 8989
= 270 14027
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 14025 14032
imp 14033 89
* 8950 127
s 14035
= 7 14036
imp 14037 89
all 14038
imp 14039 89
* 1 14036
+ 14041 5
= 142 14042
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
imp 14040 14047
imp 14048 89
= 6842 14036
imp 14050 89
all 14051
imp 14052 89
+ 14041 614
= 142 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 14053 14059
imp 14060 89
+ 8950 1
* 8988 142
s 14063
= 14062 14064
imp 14065 89
all 14066
imp 14067 89
* 1 14064
+ 14069 785
= 270 14070
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
imp 14068 14075
imp 14076 89
= 7 14064
imp 14078 89
all 14079
imp 14080 89
+ 14069 5
= 270 14082
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 14081 14087
imp 14088 89
imp 14089 6873
imp 14077 14090
* 13605 270
s 14092
= 184 14093
imp 14094 89
all 14095
imp 14096 89
* 1 14093
+ 14098 17
= 607 14099
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 14097 14104
imp 14105 89
= 7 14093
imp 14107 89
all 14108
imp 14109 89
+ 14098 5
= 607 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 14110 14116
imp 14117 89
imp 14118 119
imp 14106 14119
all 14120
= 184 13765
imp 14122 89
all 14123
imp 14124 89
+ 13770 17
= 614 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14125 14131
imp 14132 89
imp 13778 119
imp 14133 14134
all 14135
all 14136
= 785 557
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 555 14142
imp 14143 89
= 785 712
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
imp 711 14149
imp 14150 89
imp 14151 119
imp 14144 14152
all 14153
all 14154
all 14155
spec 725 127 2309
spec 14156 17 14157
spec 14137 614 14158
spec 14121 607 14159
spec 14091 1 14160
* 8950 270
s 14162
= 6842 14163
imp 14164 89
all 14165
imp 14166 89
* 1 14163
+ 14168 614
= 607 14169
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 14167 14174
imp 14175 89
= 14062 8950
imp 14177 89
all 14178
imp 14179 89
+ 8988 1
= 14181 8988
imp 14182 89
all 14183
imp 14184 89
* 8988 607
s 14186
= 7 14187
imp 14188 89
all 14189
imp 14190 89
* 1 14187
+ 14192 5
= 614 14193
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 14191 14198
imp 14199 89
imp 14200 14089
imp 14185 14201
spec 13752 614 2309
spec 14202 607 14203
spec 107 6841 2309
mp 14180 14204 14205
mp 14176 14206 2309
mp 14061 14161 14207
= 184 520
imp 14209 89
all 14210
imp 14211 89
* 1 520
+ 14213 17
= 270 14214
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14212 14219
imp 14220 89
subst 14221 5 614 2309 2309
mp 14049 14208 14222
subst 14034 607 1 14223 2309
subst 14016 614 5 14017 14224
mp 1083 2309 14225
intro 14226
mp 13709 13998 14227
intro 14228
dne 14229
intro 14230
intro 14231
gen 14232
gen 14233
mp 10009 2309 14234
mp 13514 14235 2309
intro 14236
mp 13517 13707 14237
intro 14238
mp 13520 13679 14239
intro 14240
mp 13677 13678 14241
intro 14242
intro 14243
mp 13530 2309 2309
intro 14245
intro 14246
mp 13532 2309 14247
intro 14248
dne 14249
mp 13530 14244 14250
intro 14251
mp 13514 2309 2309
intro 14253
intro 14254
mp 13532 2309 14255
intro 14256
dne 14257
mp 13514 14252 14258
intro 14259
mp 13533 14260 2309
mp 13643 2309 14261
intro 14262
gen 14263
mp 13535 2309 14264
intro 14265
dne 14266
mp 13604 2309 14267
intro 14268
gen 14269
mp 13538 13577 14270
intro 14271
dne 14272
intro 14273
mp 1103 2309 7797
intro 14275
dne 14276
mp 774 14274 14277
intro 14278
mp 1102 2309 2309
intro 14280
intro 14281
mp 1103 2309 14282
intro 14283
dne 14284
mp 1102 14279 14285
intro 14286
mp 1104 2309 2309
intro 14288
intro 14289
mp 1106 2309 14290
intro 14291
dne 14292
mp 1104 14287 14293
intro 14294
mp 1106 2309 11176
intro 14296
dne 14297
mp 1068 14295 14298
intro 14299
mp 1107 14300 2309
mp 13526 2309 14301
intro 14302
gen 14303
mp 1109 2309 14304
intro 14305
dne 14306
mp 13499 2309 14307
intro 14308
gen 14309
mp 1112 2309 14310
intro 14311
dne 14312
intro 14313
gen 14314
gen 14315
mp 1146 13472 14316
intro 14317
= 51 1061
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 1060 14323
imp 14324 89
= 51 258
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 256 14330
imp 14331 89
= 51 1076
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 1075 14337
imp 14338 89
imp 14332 14339
imp 250 14340
all 14341
all 14342
imp 14325 89
imp 14343 14344
imp 14345 89
imp 14346 89
imp 14325 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
spec 1097 51 2309
s 1224
= 1056 14354
imp 14355 89
all 14356
imp 14357 89
* 1 14354
+ 14359 51
= 51 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 14358 14365
imp 14366 89
* 183 51
s 14368
= 7 14369
imp 14370 89
all 14371
imp 14372 89
* 1 14369
+ 14374 5
= 51 14375
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 14373 14380
imp 14381 89
* 281 51
s 14383
= 1071 14384
imp 14385 89
all 14386
imp 14387 89
* 1 14384
+ 14389 1069
= 51 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 14388 14395
imp 14396 89
imp 14382 14397
imp 250 14398
all 14399
all 14400
imp 14367 89
imp 14401 14402
imp 14403 89
imp 14404 89
imp 14367 14405
imp 14406 89
spec 14350 51 2309
= 11499 14354
spec 14356 0 2309
= 1 14354
= 14354 1
= 14354 208
refl 14354
law 14414
subst 14413 1224 51 3065 14415
subst 14412 1055 2384 2468 14416
subst 14411 14354 2384 14417 14415
subst 11502 2384 14354 14418 11507
mp 14409 14410 14419
intro 14420
mp 14358 2309 14421
* 0 14354
+ 14423 51
= 51 14424
spec 14362 0 2309
= 1 14424
= 14424 1
= 14424 3171
= 14423 1
* 0 2384
spec 49 2384 2309
= 14423 48
refl 14423
law 14434
subst 14433 14354 2384 14417 14435
subst 14430 14431 0 14432 14436
refl 14424
law 14438
subst 14429 14423 0 14437 14439
subst 14428 8744 51 8753 14440
subst 14427 14424 51 14441 14439
mp 14425 14426 14442
intro 14443
mp 14364 14422 14444
intro 14445
mp 14367 2309 14446
= 2 17
imp 14448 89
all 14449
imp 14450 89
= 760 0
imp 14452 89
all 14453
imp 14454 89
imp 112 2336
imp 14455 14456
spec 2369 0 2371
spec 14457 5 14458
mp 250 14459 2309
spec 112 5 2309
mp 14451 14460 14461
mp 5627 5628 14462
intro 14463
dne 14464
intro 14465
intro 14466
gen 14467
gen 14468
mp 14401 2309 14469
mp 14367 14470 14446
intro 14471
mp 14404 14447 14472
intro 14473
mp 14407 14408 14474
intro 14475
mp 14352 14353 14476
intro 14477
mp 1099 14318 14478
intro 14479
imp 995 89
all 14481
spec 966 1 2309
spec 965 1 14483
imp 7585 89
all 14485
imp 14486 89
spec 14485 1 2309
imp 1446 866
all 14489
all 14490
imp 14491 1465
imp 14492 89
imp 14493 89
imp 246 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 7585
spec 1049 5 2309
spec 14503 1 14504
mp 995 14505 2309
mp 1047 14488 14506
intro 14507
mp 14487 2309 14508
intro 14509
gen 14510
mp 14482 14484 14511
intro 14512
dne 14513
gen 14514
mp 1054 14480 14515
intro 14516
imp 7574 1538
imp 14518 89
imp 14519 89
imp 246 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 7778 7699
imp 14529 89
imp 14530 89
imp 246 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 7762 7745
imp 14540 89
imp 14541 89
imp 7717 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
spec 14537 5 2309
spec 14545 1 2309
s 1998
+ 14550 1
= 14551 1002
imp 14552 89
all 14553
imp 14554 89
+ 1007 1998
= 270 14556
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 14555 14561
imp 14562 89
imp 1022 14563
imp 1025 8601
imp 14565 89
imp 14564 14566
imp 14567 89
= 184 7908
imp 14569 89
all 14570
imp 14571 89
+ 7913 17
= 607 14573
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 14572 14578
imp 14579 89
imp 7921 119
imp 14580 14581
= 184 7960
imp 14583 89
all 14584
imp 14585 89
+ 7965 17
= 614 14587
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 14586 14592
imp 14593 89
imp 7973 119
imp 14594 14595
all 14596
= 7 7993
imp 14598 89
all 14599
imp 14600 89
+ 7998 5
= 785 14602
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 14601 14607
imp 14608 89
imp 14609 119
imp 8006 14610
all 14611
all 14612
= 818 557
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 555 14618
imp 14619 89
= 818 712
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 711 14625
imp 14626 89
imp 14627 119
imp 14620 14628
all 14629
all 14630
all 14631
spec 725 142 2309
spec 14632 127 14633
spec 14613 183 14634
spec 14597 1 14635
spec 14582 278 14636
mp 1015 14637 2309
mp 14564 2309 2309
intro 14639
intro 14640
mp 14567 2309 14641
intro 14642
dne 14643
mp 1022 14644 2309
mp 14563 14638 14645
intro 14646
mp 1024 2309 14647
spec 14582 5 14636
mp 1015 14649 2309
mp 14565 2309 2309
intro 14651
intro 14652
mp 14567 2309 14653
intro 14654
dne 14655
mp 1025 14656 2309
mp 8601 14650 14657
intro 14658
mp 1027 14648 14659
intro 14660
intro 14661
= 657 785
imp 14663 89
all 14664
imp 14665 89
= 1916 785
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 455 14671
imp 14672 89
s 5526
+ 14674 1
= 14675 7908
imp 14676 89
all 14677
imp 14678 89
+ 7913 5526
= 607 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14679 14685
imp 14686 89
imp 14673 14687
imp 14673 89
imp 14689 7921
imp 14690 89
imp 14688 14691
imp 14692 89
imp 8683 14693
imp 14666 14694
= 70 818
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 269 14700
imp 14701 89
= 280 10952
imp 14703 89
all 14704
imp 14705 89
+ 10957 278
= 614 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14706 14712
imp 14713 89
imp 14702 14714
imp 14702 89
= 7 10952
imp 14717 89
all 14718
imp 14719 89
+ 10957 5
= 614 14721
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 14720 14726
imp 14727 89
imp 14716 14728
imp 14729 89
imp 14715 14730
imp 14731 89
imp 623 14732
imp 8880 14733
all 14734
spec 14735 17 2309
spec 14695 5 14736
mp 999 14737 2309
mp 564 14738 2309
mp 14568 14662 14739
intro 14740
intro 14741
intro 14742
gen 14743
gen 14744
gen 14745
mp 1036 2309 14746
mp 774 14747 2309
intro 14748
mp 1038 7756 14749
intro 14750
mp 1041 14549 14751
intro 14752
mp 14547 14548 14753
intro 14754
intro 14755
mp 985 2309 7797
intro 14757
dne 14758
mp 774 14756 14759
intro 14760
mp 984 2309 2309
intro 14762
intro 14763
mp 985 2309 14764
intro 14765
dne 14766
mp 984 14761 14767
intro 14768
mp 986 2309 2309
intro 14770
intro 14771
mp 988 2309 14772
intro 14773
dne 14774
mp 986 14769 14775
intro 14776
mp 988 2309 7820
intro 14778
dne 14779
mp 246 14777 14780
intro 14781
mp 989 14782 2309
mp 14539 2309 14783
intro 14784
gen 14785
mp 991 2309 14786
intro 14787
dne 14788
mp 14528 2309 14789
intro 14790
gen 14791
mp 994 2309 14792
intro 14793
dne 14794
intro 14795
gen 14796
gen 14797
mp 1050 14517 14798
intro 14799
imp 925 89
all 14801
imp 14802 89
imp 965 14803
all 14804
imp 250 981
all 14806
all 14807
imp 14808 1418
imp 14809 89
imp 14810 89
imp 246 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
ind 965
spec 14820 0 2309
spec 330 1 2309
mp 330 14824 14825
intro 14826
mp 14822 14823 14827
= 70 785
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 269 14833
imp 14834 89
imp 14835 296
imp 14835 89
imp 14837 310
imp 14838 89
imp 14836 14839
imp 14840 89
imp 265 14841
imp 9896 14842
all 14843
all 14844
imp 14845 9939
imp 14846 89
imp 14847 89
imp 246 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
spec 14857 1 2309
imp 1446 14842
all 14861
all 14862
imp 14863 1465
imp 14864 89
imp 14865 89
imp 246 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 4150 89
imp 588 14875
imp 14876 89
imp 14877 89
imp 14878 14856
imp 14874 14879
imp 14702 296
imp 14716 310
imp 14882 89
imp 14881 14883
imp 14884 89
imp 265 14885
imp 778 14886
all 14887
all 14888
imp 14889 870
imp 14890 89
imp 14891 89
imp 246 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 894 14886
all 14901
all 14902
imp 14903 914
imp 14904 89
imp 14905 89
imp 246 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 298 14914
imp 14900 14915
all 14916
spec 929 17 2309
spec 14917 5 14918
spec 14880 1 14919
mp 881 14920 2309
mp 889 14921 2309
mp 925 14860 14922
intro 14923
mp 14859 2309 14924
intro 14925
spec 14857 13 2309
s 6107
+ 14928 1
= 14929 9901
imp 14930 89
all 14931
imp 14932 89
+ 9906 6107
= 17 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14933 14939
imp 14940 89
imp 14941 89
imp 14845 14942
imp 14943 89
imp 14944 89
imp 246 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14877 14953
imp 14874 14954
imp 14903 946
imp 14956 89
imp 14957 89
imp 246 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 277 14966
imp 14900 14967
all 14968
spec 961 17 2309
spec 14969 5 14970
spec 14955 1 14971
mp 881 14972 2309
mp 888 14973 2309
mp 957 14927 14974
intro 14975
mp 14859 2309 14976
intro 14977
mp 889 14926 14978
intro 14979
dne 14980
mp 14859 2309 14981
intro 14982
gen 14983
mp 964 2309 14984
intro 14985
dne 14986
intro 14987
gen 14988
mp 14805 14828 14989
gen 14990
mp 967 14800 14991
intro 14992
s 5715
+ 14994 1
= 14995 9901
imp 14996 89
all 14997
imp 14998 89
+ 9906 5715
= 17 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14999 15005
imp 15006 89
imp 15007 89
imp 14845 15008
imp 15009 89
imp 15010 89
imp 246 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 10006 14886
all 15020
all 15021
s 5731
+ 15023 1
= 15024 10012
imp 15025 89
all 15026
imp 15027 89
+ 10017 5731
= 17 15029
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 15028 15034
imp 15035 89
imp 15036 89
imp 15022 15037
imp 15038 89
imp 15039 89
imp 246 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15036 13531
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
all 15054
spec 13551 1998 13576
= 70 4388
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
imp 269 15061
imp 15062 89
imp 15063 296
imp 15063 89
imp 15065 310
imp 15066 89
imp 15064 15067
imp 15068 89
imp 265 15069
imp 10082 15070
all 15071
all 15072
+ 607 614
s 15074
+ 15075 1
= 15076 10088
imp 15077 89
all 15078
imp 15079 89
+ 10093 15074
= 17 15081
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15080 15086
imp 15087 89
imp 15088 89
imp 15073 15089
imp 15090 89
imp 15091 89
imp 246 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
= 70 6797
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 269 15105
imp 15106 89
imp 15107 296
imp 15107 89
imp 15109 310
imp 15110 89
imp 15108 15111
imp 15112 89
imp 265 15113
imp 13609 15114
all 15115
all 15116
+ 614 785
s 15118
+ 15119 1
= 15120 13618
imp 15121 89
all 15122
imp 15123 89
+ 13623 15118
= 17 15125
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 15124 15130
imp 15131 89
imp 15132 89
imp 15117 15133
imp 15134 89
imp 15135 89
imp 246 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
= 270 289
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 287 15149
imp 15150 89
imp 15063 15151
= 270 303
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 302 15157
imp 15158 89
imp 15065 15159
imp 15160 89
imp 15152 15161
imp 15162 89
imp 8122 15163
imp 10082 15164
all 15165
all 15166
= 127 15081
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15080 15172
imp 15173 89
imp 15174 89
imp 15167 15175
imp 15176 89
imp 15177 89
imp 7717 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
spec 15142 5 2309
spec 15181 1 2309
= 231 8277
imp 15186 89
all 15187
imp 15188 89
+ 8282 0
= 142 15190
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
imp 15189 15195
imp 15196 89
spec 13701 0 13702
mp 13695 15198 13704
mp 15197 15199 2309
mp 246 2309 15200
= 280 13711
imp 15202 89
all 15203
imp 15204 89
+ 13716 278
= 607 15206
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 15205 15211
imp 15212 89
imp 14702 15213
= 7 13711
imp 15215 89
all 15216
imp 15217 89
+ 13716 5
= 607 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15218 15224
imp 15225 89
imp 14716 15226
imp 15227 89
imp 15214 15228
imp 15229 89
spec 13749 13 13753
mp 13728 15231 13762
mp 15214 2309 2309
intro 15233
intro 15234
mp 15229 2309 15235
intro 15236
dne 15237
mp 14702 15238 2309
mp 15213 15232 15239
intro 15240
mp 14881 2309 15241
spec 13749 1 13753
mp 13728 15243 13762
mp 15227 2309 2309
intro 15245
intro 15246
mp 15229 2309 15247
intro 15248
dne 15249
mp 14716 15250 2309
mp 15226 15244 15251
intro 15252
mp 14882 15242 15253
intro 15254
intro 15255
= 349 4388
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
imp 588 15261
imp 15262 89
+ 9628 1
= 15264 13734
imp 15265 89
all 15266
imp 15267 89
+ 13739 2057
= 614 15269
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 15268 15274
imp 15275 89
imp 15263 15276
imp 15263 89
imp 15278 13747
imp 15279 89
imp 15277 15280
imp 15281 89
imp 13778 15282
imp 4367 15283
= 280 13794
imp 15285 89
all 15286
imp 15287 89
+ 13799 278
= 785 15289
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
imp 15288 15294
imp 15295 89
imp 15107 15296
= 7 13794
imp 15298 89
all 15299
imp 15300 89
+ 13799 5
= 785 15302
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
imp 15301 15307
imp 15308 89
imp 15109 15309
imp 15310 89
imp 15297 15311
imp 15312 89
imp 794 15313
imp 8946 15314
all 15315
spec 15316 5 2309
spec 15284 1 15317
mp 1601 15318 2309
mp 8409 15319 13984
mp 15230 15256 15320
intro 15321
mp 1601 15322 13995
mp 14885 2309 15323
intro 15324
= 59 4388
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
imp 340 15330
imp 15331 89
s 18
+ 15333 1
= 15334 14003
imp 15335 89
all 15336
imp 15337 89
+ 14008 18
= 270 15339
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
imp 15338 15344
imp 15345 89
imp 15332 15346
imp 15332 89
= 184 14003
imp 15349 89
all 15350
imp 15351 89
+ 14008 17
= 270 15353
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 15352 15358
imp 15359 89
imp 15348 15360
imp 15361 89
imp 15347 15362
imp 15363 89
= 231 818
imp 15365 89
all 15366
imp 15367 89
= 4631 4388
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
imp 15368 15373
imp 15374 89
+ 5 818
s 15376
+ 15377 1
= 15378 14021
imp 15379 89
all 15380
imp 15381 89
+ 14026 15376
= 270 15383
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
imp 15382 15388
imp 15389 89
imp 15375 15390
imp 15375 89
= 7 14021
imp 15393 89
all 15394
imp 15395 89
+ 14026 5
= 270 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 15396 15402
imp 15403 89
imp 15392 15404
imp 15405 89
imp 15391 15406
imp 15407 89
= 231 785
imp 15409 89
all 15410
imp 15411 89
= 4115 818
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 15412 15417
imp 15418 89
imp 15419 89
* 13616 127
s 15421
= 6842 15422
imp 15423 89
all 15424
imp 15425 89
* 1 15422
+ 15427 614
= 142 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 15426 15433
imp 15434 89
imp 15420 15435
= 15120 15422
imp 15437 89
all 15438
imp 15439 89
+ 15427 15118
= 142 15441
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
imp 15440 15446
imp 15447 89
imp 15419 15448
mp 15449 2309 8260
mp 15419 2309 2309
intro 15451
dne 15452
intro 15453
mp 15436 15450 15454
intro 15455
subst 15408 607 1 14223 15456
subst 15364 614 5 14017 15457
mp 14885 2309 15458
intro 15459
mp 13709 15325 15460
intro 15461
dne 15462
intro 15463
intro 15464
gen 15465
gen 15466
mp 15022 2309 15467
mp 15036 15468 2309
intro 15469
mp 15039 15201 15470
intro 15471
mp 15042 15185 15472
intro 15473
mp 15183 15184 15474
intro 15475
intro 15476
mp 15049 2309 14247
intro 15478
dne 15479
mp 13530 15477 15480
intro 15481
mp 15036 2309 2309
intro 15483
intro 15484
mp 15049 2309 15485
intro 15486
dne 15487
mp 15036 15482 15488
intro 15489
mp 15050 15490 2309
mp 15144 2309 15491
intro 15492
gen 15493
mp 15052 2309 15494
intro 15495
dne 15496
mp 15100 2309 15497
intro 15498
gen 15499
mp 15055 15056 15500
intro 15501
dne 15502
intro 15503
mp 871 2309 7797
intro 15505
dne 15506
mp 774 15504 15507
intro 15508
mp 869 2309 2309
intro 15510
intro 15511
mp 871 2309 15512
intro 15513
dne 15514
mp 869 15509 15515
intro 15516
mp 872 2309 2309
intro 15518
intro 15519
mp 874 2309 15520
intro 15521
dne 15522
mp 872 15517 15523
intro 15524
mp 874 2309 7820
intro 15526
dne 15527
mp 246 15525 15528
intro 15529
mp 875 15530 2309
mp 15048 2309 15531
intro 15532
gen 15533
mp 877 2309 15534
intro 15535
dne 15536
mp 15019 2309 15537
intro 15538
gen 15539
mp 880 2309 15540
intro 15541
dne 15542
intro 15543
intro 15544
gen 15545
gen 15546
gen 15547
mp 962 14993 15548
intro 15549
imp 14845 9915
imp 15551 89
imp 15552 89
imp 246 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
= 4293 10012
imp 15562 89
all 15563
imp 15564 89
+ 10017 270
= 17 15566
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 15565 15571
imp 15572 89
imp 15573 89
imp 15022 15574
imp 15575 89
imp 15576 89
imp 246 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15573 13531
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
all 15591
spec 13551 17 13576
= 4315 10088
imp 15594 89
all 15595
imp 15596 89
+ 10093 607
= 17 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15597 15603
imp 15604 89
imp 15605 89
imp 15073 15606
imp 15607 89
imp 15608 89
imp 246 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
= 6842 13618
imp 15618 89
all 15619
imp 15620 89
+ 13623 614
= 17 15622
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
imp 15621 15627
imp 15628 89
imp 15629 89
imp 15117 15630
imp 15631 89
imp 15632 89
imp 246 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
= 127 15598
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15597 15646
imp 15647 89
imp 15648 89
imp 15167 15649
imp 15650 89
imp 15651 89
imp 7717 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
spec 15639 5 2309
spec 15655 1 2309
mp 15449 2309 15454
mp 15436 15660 8260
intro 15661
subst 15408 607 1 14223 15662
subst 15364 614 5 14017 15663
mp 14885 2309 15664
intro 15665
mp 13709 15325 15666
intro 15667
dne 15668
intro 15669
intro 15670
gen 15671
gen 15672
mp 15022 2309 15673
mp 15573 15674 2309
intro 15675
mp 15576 15201 15676
intro 15677
mp 15579 15659 15678
intro 15679
mp 15657 15658 15680
intro 15681
intro 15682
mp 15586 2309 14247
intro 15684
dne 15685
mp 13530 15683 15686
intro 15687
mp 15573 2309 2309
intro 15689
intro 15690
mp 15586 2309 15691
intro 15692
dne 15693
mp 15573 15688 15694
intro 15695
mp 15587 15696 2309
mp 15641 2309 15697
intro 15698
gen 15699
mp 15589 2309 15700
intro 15701
dne 15702
mp 15617 2309 15703
intro 15704
gen 15705
mp 15592 15593 15706
intro 15707
dne 15708
intro 15709
mp 774 15710 15507
intro 15711
mp 869 15712 15515
intro 15713
mp 872 15714 15523
intro 15715
mp 246 15716 15528
intro 15717
mp 875 15718 2309
mp 15585 2309 15719
intro 15720
gen 15721
mp 877 2309 15722
intro 15723
dne 15724
mp 15561 2309 15725
intro 15726
gen 15727
mp 880 2309 15728
intro 15729
dne 15730
intro 15731
intro 15732
gen 15733
gen 15734
gen 15735
mp 930 15550 15736
intro 15737
imp 14609 89
all 15739
imp 827 89
all 15741
imp 15742 89
= 4388 258
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 256 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
all 15753
spec 431 607 2309
spec 15754 270 15755
spec 15743 5 15756
* 656 785
s 15758
= 7 15759
imp 15760 89
all 15761
imp 15762 89
* 1 15759
+ 15764 5
= 818 15765
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 15763 15770
imp 15771 89
* 656 607
s 15773
= 184 15774
imp 15775 89
all 15776
imp 15777 89
* 1 15774
+ 15779 17
= 614 15780
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
imp 15778 15785
imp 15786 89
= 7 15774
imp 15788 89
all 15789
imp 15790 89
+ 15779 5
= 614 15792
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 15791 15797
imp 15798 89
imp 15799 119
imp 15787 15800
* 658 614
s 15802
= 184 15803
imp 15804 89
all 15805
imp 15806 89
* 1 15803
+ 15808 17
= 785 15809
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 15807 15814
imp 15815 89
= 7 15803
imp 15817 89
all 15818
imp 15819 89
+ 15808 5
= 785 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 15820 15826
imp 15827 89
imp 15828 119
imp 15816 15829
all 15830
* 394 785
s 15832
= 184 15833
imp 15834 89
all 15835
imp 15836 89
* 1 15833
+ 15838 17
= 818 15839
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 15837 15844
imp 15845 89
= 7 15833
imp 15847 89
all 15848
imp 15849 89
+ 15838 5
= 818 15851
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 15850 15856
imp 15857 89
imp 15858 119
imp 15846 15859
all 15860
all 15861
= 4388 557
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 555 15867
imp 15868 89
= 4388 712
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
imp 711 15874
imp 15875 89
imp 15876 119
imp 15869 15877
all 15878
all 15879
all 15880
spec 725 270 2309
spec 15881 142 15882
spec 15862 17 15883
spec 15831 1 15884
spec 15801 5 15885
imp 15772 15799
imp 4287 15887
imp 778 13850
all 15889
spec 15890 17 2309
spec 15888 1 15891
mp 3951 15892 2309
mp 14609 15893 2309
mp 8359 15886 15894
mp 8347 15895 2309
subst 15772 1 5 15896 2309
mp 8006 2309 15897
intro 15898
gen 15899
mp 15740 15757 15900
intro 15901
dne 15902
intro 15903
intro 15904
intro 15905
gen 15906
gen 15907
gen 15908
gen 15909
gen 15910
gen 15911
gen 15912
mp 852 15738 15913
intro 15914
imp 459 379
imp 340 15916
all 15917
= 5771 5
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 15918 15923
imp 15924 89
imp 15925 89
imp 340 15926
imp 15927 89
imp 15928 89
all 15929
+ 607 127
+ 15931 1
= 15932 5
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 382 15937
imp 15938 89
imp 15939 89
imp 340 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
spec 392 128 2309
spec 15945 5 15946
imp 827 265
imp 1446 15948
all 15949
all 15950
imp 15951 89
imp 1537 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 794 745
imp 778 15961
all 15962
all 15963
imp 15964 89
all 15965
= 8 270
imp 15967 89
all 15968
imp 15969 89
imp 15970 379
imp 340 15971
all 15972
imp 827 745
imp 1446 15974
all 15975
all 15976
imp 15977 89
all 15978
imp 15979 89
imp 6743 15980
imp 15973 15981
imp 340 15982
= 5382 5
imp 15984 89
all 15985
imp 15986 89
imp 13849 745
imp 606 15988
all 15989
all 15990
imp 15991 89
all 15992
imp 15993 89
imp 15987 15994
imp 382 15995
imp 340 15996
all 15997
= 6797 616
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 613 16003
imp 16004 89
imp 16005 745
imp 606 16006
all 16007
all 16008
imp 16009 89
all 16010
imp 16011 89
imp 10978 16012
imp 382 16013
imp 340 16014
all 16015
all 16016
spec 758 142 2309
spec 16017 127 16018
spec 15998 17 16019
spec 15983 1 16020
mp 340 16021 2309
mp 15918 16022 2309
= 5122 5770
imp 16024 89
all 16025
imp 16026 89
= 5134 15931
imp 16028 89
all 16029
imp 16030 89
imp 15936 6743
imp 16031 16032
= 5382 17
imp 16034 89
all 16035
imp 16036 89
imp 123 15987
imp 16037 16038
all 16039
spec 140 142 2309
spec 16040 5759 16041
spec 16033 1 16042
= 5759 5759
spec 16025 5 2309
refl 5759
law 16046
mp 16044 16045 16047
intro 16048
mp 16027 16043 16049
mp 15922 16050 2309
mp 5758 16023 16051
imp 13849 265
imp 1601 16053
all 16054
all 16055
imp 16056 89
imp 7698 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
= 657 13430
imp 16066 89
all 16067
imp 16068 89
* 1 13430
+ 16070 142
= 5 16071
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 16069 16076
imp 16077 89
= 142 8402
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
imp 8400 16083
imp 16084 89
= 127 8402
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 8400 16090
imp 16091 89
imp 16085 16092
imp 1446 16093
all 16094
all 16095
imp 16096 89
imp 16078 16097
imp 16098 89
imp 16099 89
all 16100
imp 15970 511
imp 340 16102
all 16103
imp 6747 592
imp 340 16105
all 16106
* 890 142
s 16108
= 184 16109
imp 16110 89
all 16111
imp 16112 89
* 1 16109
+ 16114 17
= 5 16115
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 16113 16120
imp 16121 89
= 270 616
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 613 16127
imp 16128 89
imp 16129 630
imp 1601 16130
all 16131
all 16132
imp 16133 89
imp 16122 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 375 16139
imp 16107 16140
imp 588 16141
imp 375 463
imp 340 16143
all 16144
= 5 8340
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 8338 16150
imp 16151 89
= 607 787
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 784 16157
imp 16158 89
= 127 787
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 784 16164
imp 16165 89
imp 16159 16166
imp 606 16167
all 16168
all 16169
imp 16170 89
imp 16152 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 459 16176
imp 16145 16177
imp 455 16178
all 16179
spec 646 1 2309
spec 645 5 16181
spec 16180 127 16182
spec 16142 17 16183
mp 269 16184 2309
mp 16104 16185 2309
= 15932 17
imp 16187 89
all 16188
imp 16189 89
= 128 15931
imp 16191 89
all 16192
imp 16193 89
+ 614 142
= 143 16195
imp 16196 89
all 16197
imp 16198 89
+ 16195 1
= 16200 5
imp 16201 89
all 16202
imp 16203 89
imp 16204 730
imp 16199 16205
spec 8572 5770 8573
spec 16206 5 16207
= 5650 5770
spec 16192 270 2309
spec 5180 270 5181
mp 16209 16210 16211
intro 16212
mp 16194 16208 16213
mp 16190 16214 2309
mp 132 16186 16215
= 4315 8885
imp 16217 89
all 16218
imp 16219 89
+ 8890 607
= 17 16221
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
imp 16220 16226
imp 16227 89
imp 13872 265
imp 8880 16229
all 16230
all 16231
imp 16232 89
imp 16228 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
spec 16239 1 2309
imp 827 16092
imp 1446 16243
all 16244
all 16245
imp 16246 89
imp 16078 16247
imp 16248 89
spec 16060 17 2309
mp 16078 2309 2309
= 270 13771
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
imp 13769 16256
imp 16257 89
= 142 13771
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
imp 13769 16263
imp 16264 89
imp 16258 16265
imp 4341 16266
= 270 787
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
imp 784 16272
imp 16273 89
imp 16159 16274
imp 8880 16275
all 16276
spec 16277 5 2309
spec 16267 1 16278
mp 1446 16279 2309
* 394 818
s 16281
= 7 16282
imp 16283 89
all 16284
imp 16285 89
* 1 16282
+ 16287 5
= 4388 16288
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
imp 16286 16293
imp 16294 89
imp 16295 16258
imp 4341 16296
imp 13872 16159
imp 8880 16298
all 16299
spec 16300 5 2309
spec 16297 1 16301
mp 1446 16302 2309
mp 827 16303 2309
mp 16085 16280 16304
intro 16305
intro 16306
gen 16307
gen 16308
mp 16246 16251 16309
intro 16310
mp 16249 16250 16311
intro 16312
mp 16062 16242 16313
intro 16314
intro 16315
mp 16096 2309 2309
intro 16317
intro 16318
mp 16098 2309 16319
intro 16320
dne 16321
mp 16096 16316 16322
intro 16323
intro 16251
intro 16325
mp 16098 2309 16326
intro 16327
dne 16328
mp 16078 16324 16329
intro 16330
mp 16099 16331 2309
mp 16241 2309 16332
intro 16333
gen 16334
mp 16101 16216 16335
intro 16336
dne 16337
mp 16065 2309 16338
intro 16339
gen 16340
mp 15966 16052 16341
intro 16342
dne 16343
intro 16344
mp 15922 2309 2309
intro 16346
intro 16347
mp 15924 2309 16348
intro 16349
dne 16350
mp 15922 16345 16351
intro 16352
mp 15918 2309 2309
intro 16354
intro 16355
mp 15924 2309 16356
intro 16357
dne 16358
mp 15918 16353 16359
intro 16360
mp 15925 2309 2309
intro 16362
intro 16363
mp 15927 2309 16364
intro 16365
dne 16366
mp 15925 16361 16367
intro 16368
mp 340 2309 2309
intro 16370
intro 16371
mp 15927 2309 16372
intro 16373
dne 16374
mp 340 16369 16375
intro 16376
mp 15928 16377 2309
mp 15960 2309 16378
intro 16379
gen 16380
mp 15930 15947 16381
intro 16382
dne 16383
gen 16384
gen 16385
gen 16386
gen 16387
mp 811 15915 16388
intro 16389
imp 794 16092
imp 3651 16391
all 16392
all 16393
imp 16394 89
all 16395
imp 16396 89
imp 375 16397
all 16398
spec 16398 5 2309
mp 11986 16400 12027
intro 16401
= 184 656
imp 16403 89
all 16404
imp 16405 89
imp 16406 16391
all 16407
all 16408
imp 16409 89
all 16410
imp 16411 89
imp 518 16412
imp 16398 16413
all 16414
imp 250 746
all 16416
all 16417
imp 16418 89
all 16419
imp 16420 89
imp 14451 16421
ind 16398
= 0 258
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
imp 256 16428
imp 16429 89
imp 8409 16430
imp 250 16431
all 16432
all 16433
spec 16419 0 2309
mp 16434 16435 14469
intro 16436
intro 16437
mp 16422 16423 16438
mp 375 2309 2309
imp 827 630
imp 10260 16441
all 16442
all 16443
imp 16444 89
all 16445
imp 16446 89
imp 13778 89
all 16448
imp 794 89
all 16450
imp 16451 89
= 818 258
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
imp 256 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
all 16462
spec 431 270 2309
spec 16463 142 16464
spec 16452 5 16465
imp 13849 16166
imp 894 16467
all 16468
all 16469
imp 16470 89
all 16471
imp 16472 89
= 5 8606
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 8605 16478
imp 16479 89
imp 16274 16166
imp 778 16481
all 16482
all 16483
imp 16484 89
imp 16480 16485
imp 16486 89
imp 16487 89
all 16488
imp 15970 8105
imp 340 16490
all 16491
= 5 7950
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
imp 7948 16497
imp 16498 89
= 607 820
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
imp 817 16504
imp 16505 89
= 127 820
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 817 16511
imp 16512 89
imp 16506 16513
imp 1446 16514
all 16515
all 16516
imp 16517 89
imp 16499 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 15970 16523
imp 16492 16524
imp 2128 16525
imp 375 8137
imp 340 16527
all 16528
= 5 7999
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 7997 16534
imp 16535 89
= 614 13842
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 13840 16541
imp 16542 89
= 127 13842
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
imp 13840 16548
imp 16549 89
imp 16543 16550
imp 606 16551
all 16552
all 16553
imp 16554 89
imp 16536 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 6747 16560
imp 16529 16561
imp 4028 16562
all 16563
= 785 616
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
imp 613 16569
imp 16570 89
imp 16571 630
imp 606 16572
all 16573
all 16574
imp 16575 89
imp 602 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 375 16581
imp 595 16582
imp 588 16583
all 16584
all 16585
spec 646 5 2309
spec 16586 127 16587
spec 16564 17 16588
spec 16526 1 16589
mp 455 16590 2309
= 8 614
imp 16592 89
all 16593
imp 16594 89
imp 16595 8105
imp 340 16596
spec 16597 1 2309
mp 340 16598 2309
= 143 607
imp 16600 89
all 16601
imp 16602 89
imp 5758 123
imp 1686 16604
spec 140 1 2309
spec 139 127 16606
spec 16605 270 16607
mp 459 16608 2309
mp 16603 16609 2309
mp 6747 16599 16610
intro 16611
intro 16612
gen 16613
mp 466 16591 16614
= 5382 142
imp 16616 89
all 16617
imp 16618 89
imp 10978 123
imp 8147 16620
spec 139 607 16606
spec 16621 127 16622
* 656 614
s 16624
= 7 16625
imp 16626 89
all 16627
imp 16628 89
* 1 16625
+ 16630 5
= 785 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16629 16636
imp 16637 89
= 8 785
imp 16639 89
all 16640
imp 16641 89
imp 16638 16642
= 8 818
imp 16644 89
all 16645
imp 16646 89
imp 827 16647
all 16648
= 8 4388
imp 16650 89
all 16651
imp 16652 89
imp 15750 16653
all 16654
all 16655
spec 651 607 2309
spec 16656 270 16657
spec 16649 17 16658
spec 16643 1 16659
mp 13778 16660 2309
mp 16595 16623 16661
mp 16619 16662 2309
mp 459 16615 16663
imp 13872 16513
imp 9896 16665
all 16666
all 16667
imp 16668 89
all 16669
imp 16670 89
spec 16669 1 2309
imp 3980 89
= 607 15851
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
imp 15850 16678
imp 16679 89
= 142 15851
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 15850 16685
imp 16686 89
imp 16680 16687
imp 999 16688
= 270 13842
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 13840 16694
imp 16695 89
imp 16543 16696
imp 1601 16697
all 16698
spec 16699 5 2309
spec 16689 1 16700
mp 778 16701 2309
* 394 4388
s 16703
= 7 16704
imp 16705 89
all 16706
imp 16707 89
* 1 16704
+ 16709 5
= 6797 16710
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
imp 16708 16715
imp 16716 89
imp 16717 16680
imp 999 16718
imp 13896 16543
imp 1601 16720
all 16721
spec 16722 5 2309
spec 16719 1 16723
mp 778 16724 2309
mp 13849 16725 2309
mp 16274 16702 16726
intro 16727
spec 13989 270 13990
spec 11461 270 11462
mp 894 16730 2309
mp 8085 16729 16731
mp 16673 16732 2309
mp 778 16728 16733
mp 16166 2309 16734
intro 16735
* 6 785
s 16737
= 184 16738
imp 16739 89
all 16740
imp 16741 89
* 1 16738
+ 16743 17
= 142 16744
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
imp 16742 16749
imp 16750 89
subst 1372 5 270 2309 2892
* 890 818
s 16753
= 7 16754
imp 16755 89
all 16756
imp 16757 89
* 1 16754
+ 16759 5
= 4388 16760
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 16758 16765
imp 16766 89
* 6841 785
s 16768
= 7 16769
imp 16770 89
all 16771
imp 16772 89
* 1 16769
+ 16774 5
= 142 16775
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
imp 16773 16780
imp 16781 89
= 657 16754
imp 16783 89
all 16784
imp 16785 89
+ 16759 142
= 4388 16787
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16786 16792
imp 16793 89
* 6841 4388
s 16795
= 4293 16796
imp 16797 89
all 16798
imp 16799 89
* 1 16796
+ 16801 270
= 6797 16802
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 16800 16807
imp 16808 89
= 7 16796
imp 16810 89
all 16811
imp 16812 89
+ 16801 5
= 6797 16814
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 16813 16819
imp 16820 89
imp 16821 4309
imp 16809 16822
* 8950 6797
s 16824
= 184 16825
imp 16826 89
all 16827
imp 16828 89
* 1 16825
+ 16830 17
= 9204 16831
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 16829 16836
imp 16837 89
= 7 16825
imp 16839 89
all 16840
imp 16841 89
+ 16830 5
= 9204 16843
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
imp 16842 16848
imp 16849 89
imp 16850 119
imp 16838 16851
all 16852
* 394 9204
s 16854
= 184 16855
imp 16856 89
all 16857
imp 16858 89
* 1 16855
+ 16860 17
= 13927 16861
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 16859 16866
imp 16867 89
= 7 16855
imp 16869 89
all 16870
imp 16871 89
+ 16860 5
= 13927 16873
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
imp 16872 16878
imp 16879 89
imp 16880 119
imp 16868 16881
all 16882
all 16883
= 13948 557
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
imp 555 16889
imp 16890 89
= 13948 712
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
imp 711 16896
imp 16897 89
imp 16898 119
imp 16891 16899
all 16900
all 16901
all 16902
spec 725 818 2309
spec 16903 785 16904
spec 16884 270 16905
spec 16853 127 16906
spec 16823 1 16907
mp 16794 16908 2309
mp 16767 16909 2309
subst 16782 127 1 16910 2309
intro 16911
* 6 4388
s 16913
= 184 16914
imp 16915 89
all 16916
imp 16917 89
* 1 16914
+ 16919 17
= 6797 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 16918 16925
imp 16926 89
refl 270
law 16928
subst 6450 270 5 16752 16929
subst 16927 5 270 16930 2309
mp 16767 16912 16931
subst 16751 270 5 16752 16932
mp 16166 2309 16933
intro 16934
mp 16673 16736 16935
intro 16936
dne 16937
intro 16938
intro 16939
gen 16940
gen 16941
mp 16470 16672 16942
intro 16943
intro 16944
mp 16484 2309 2309
intro 16946
intro 16947
mp 16486 2309 16948
intro 16949
dne 16950
mp 16484 16945 16951
intro 16952
mp 16480 2309 2309
intro 16954
intro 16955
mp 16486 2309 16956
intro 16957
dne 16958
mp 16480 16953 16959
intro 16960
mp 16487 16961 2309
mp 16671 2309 16962
intro 16963
gen 16964
mp 16489 16664 16965
intro 16966
dne 16967
mp 16473 2309 16968
intro 16969
gen 16970
mp 16449 16466 16971
intro 16972
dne 16973
mp 16447 2309 16974
intro 16975
gen 16976
mp 16396 16440 16977
intro 16978
dne 16979
intro 16980
imp 201 123
imp 5682 16982
spec 139 208 16606
spec 16983 17 16984
spec 117 1 2309
mp 117 16985 16986
mp 518 16987 2309
mp 375 16981 16988
intro 16989
intro 16990
gen 16991
mp 16415 16439 16992
mp 16399 16402 16993
intro 16994
intro 16995
intro 16996
gen 16997
gen 16998
gen 16999
gen 17000
mp 759 16390 17001
intro 17002
+ 565 5
= 17004 270
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
imp 711 17009
imp 17010 89
+ 565 17
= 17012 270
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 555 17017
imp 17018 89
* 7893 1
+ 17020 127
= 17021 607
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
imp 7897 17026
imp 17027 89
+ 17020 5
= 17029 607
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 8675 17034
imp 17035 89
imp 17036 1958
imp 17028 17037
* 7944 1
+ 17039 17
= 17040 614
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 7948 17045
imp 17046 89
= 7 7944
imp 17048 89
all 17049
imp 17050 89
+ 17039 5
= 17052 614
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 17051 17057
imp 17058 89
imp 17059 119
imp 17047 17060
all 17061
= 682 785
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
imp 681 17067
imp 17068 89
= 400 785
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
imp 398 17074
imp 17075 89
imp 17076 119
imp 17069 17077
all 17078
all 17079
spec 701 142 2309
spec 17080 251 17081
spec 17062 5 17082
spec 17038 1 17083
imp 8683 17036
* 609 1
+ 17086 5
= 17087 614
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 613 17092
imp 17093 89
imp 623 17094
all 17095
= 785 258
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
imp 256 17101
imp 17102 89
= 414 785
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
imp 256 17108
imp 17109 89
imp 17103 17110
all 17111
all 17112
spec 706 142 2309
spec 17113 127 17114
spec 17096 17 17115
spec 17085 5 17116
mp 564 17117 2309
mp 17019 17084 17118
spec 17085 1 17116
mp 719 17120 2309
mp 17011 17119 17121
intro 17122
intro 17123
gen 17124
gen 17125
gen 17126
gen 17127
gen 17128
mp 726 17003 17129
intro 17130
mp 256 2309 2309
intro 17132
intro 17133
mp 264 2309 17134
intro 17135
dne 17136
mp 256 2309 17137
mp 262 2309 2309
intro 17139
intro 17140
mp 264 2309 17141
intro 17142
dne 17143
spec 17014 1 2309
* 523 5
+ 17146 17
= 17147 1
subst 2818 142 258 2309 6876
= 17147 42
= 565 556
spec 66 252 2309
spec 17151 1 17152
refl 414
law 17154
subst 17150 413 257 17153 17155
subst 17148 258 142 17149 17156
mp 415 17145 17157
intro 17158
mp 17016 2309 17159
intro 17160
gen 17161
mp 261 17144 17162
intro 17163
dne 17164
mp 418 17138 17165
intro 17166
intro 17167
gen 17168
gen 17169
gen 17170
gen 17171
mp 707 17131 17172
intro 17173
imp 668 89
all 17175
+ 663 17
= 664 17177
= 5472 5179
= 142 127
imp 17179 17180
spec 6868 17 6869
spec 17181 663 17182
+ 8057 142
= 17184 1
= 607 1
+ 10114 127
+ 8057 127
= 17187 17188
= 760 658
imp 17190 89
all 17191
imp 17192 89
= 657 890
imp 17194 89
all 17195
imp 17196 89
+ 1450 127
= 17198 607
+ 10114 142
= 17200 607
imp 17201 219
imp 17199 17202
imp 17197 17203
= 4293 6841
imp 17205 89
all 17206
imp 17207 89
+ 1605 142
= 17209 614
* 890 1
+ 17211 270
= 17212 614
imp 17213 219
imp 17210 17214
imp 17208 17215
all 17216
= 4315 8950
imp 17218 89
all 17219
imp 17220 89
+ 8884 270
= 17222 785
* 6841 1
+ 17224 17
= 17225 785
imp 17226 219
imp 17223 17227
imp 17221 17228
all 17229
all 17230
= 657 8988
imp 17232 89
all 17233
imp 17234 89
+ 8951 127
= 17236 818
* 8950 1
+ 17238 17
= 17239 818
imp 17240 219
imp 17237 17241
imp 17235 17242
all 17243
all 17244
all 17245
all 6796
spec 676 270 2309
spec 17247 142 17248
spec 17246 17 17249
spec 17231 127 17250
spec 17217 1 17251
spec 17204 5 17252
mp 17193 17253 2309
mp 668 17254 2309
mp 665 17255 2309
mp 123 5525 17256
= 4293 890
imp 17258 89
all 17259
imp 17260 89
= 17184 607
= 17187 607
imp 17263 375
imp 17262 17264
imp 17261 17265
= 4315 6841
imp 17267 89
all 17268
imp 17269 89
+ 1605 270
= 17271 614
+ 17211 142
= 17273 614
imp 17274 219
imp 17272 17275
imp 17270 17276
all 17277
= 6842 8950
imp 17279 89
all 17280
imp 17281 89
+ 8884 607
= 17283 785
imp 17284 17227
imp 17282 17285
all 17286
all 17287
spec 17246 127 17249
spec 17288 17 17289
spec 17278 5 17290
spec 17266 1 17291
mp 662 17292 2309
mp 665 17293 2309
mp 668 17294 2309
mp 219 17257 17295
subst 1372 5 1 17296 2892
subst 1026 1 5 17297 2594
refl 17177
law 17299
subst 17189 5 1 17298 17300
= 1 17198
refl 667
law 17303
subst 17302 667 270 2309 17304
subst 17186 667 17177 17301 17305
subst 17185 270 17177 17306 2309
mp 17178 17183 17307
mp 4279 2309 17308
intro 17309
gen 17310
mp 17176 2309 17311
intro 17312
dne 17313
mp 37 2309 17314
intro 17315
gen 17316
mp 685 2309 17317
intro 17318
dne 17319
intro 17320
mp 693 2309 2309
intro 17322
intro 17323
mp 695 2309 17324
intro 17325
dne 17326
mp 693 17321 17327
intro 17328
mp 398 2309 2309
intro 17330
intro 17331
mp 695 2309 17332
intro 17333
dne 17334
mp 398 17329 17335
intro 17336
mp 696 17337 2309
intro 17338
mp 686 2309 2309
intro 17340
intro 17341
mp 688 2309 17342
intro 17343
dne 17344
mp 686 17339 17345
intro 17346
intro 7481
intro 17348
mp 688 2309 17349
intro 17350
dne 17351
mp 681 17347 17352
intro 17353
mp 689 17354 2309
intro 17355
intro 17356
gen 17357
gen 17358
gen 17359
gen 17360
mp 702 17174 17361
intro 17362
s 17184
+ 17364 1
= 17365 17184
imp 17366 89
all 17367
imp 17368 89
spec 196 664 2309
+ 17198 1
= 17371 17184
imp 17372 89
all 17373
imp 17374 89
= 17365 17198
imp 17376 89
all 17377
imp 17378 89
+ 11101 270
s 17380
+ 17381 1
+ 11736 142
= 17382 17383
imp 17384 89
all 17385
imp 17386 89
+ 17383 1
= 17388 5
imp 17389 89
all 17390
imp 17391 89
= 17382 5
imp 17393 89
all 17394
imp 17395 89
imp 17392 17396
imp 17387 17397
* 6841 142
+ 17399 607
s 17400
+ 17401 1
= 17402 17
imp 17403 89
all 17404
imp 17405 89
= 17402 5
imp 17407 89
all 17408
imp 17409 89
imp 123 17410
imp 17406 17411
all 17412
s 664
spec 140 17414 2309
spec 17413 667 17415
spec 17398 664 17416
+ 8057 658
+ 17418 1
= 17419 17198
imp 17420 89
all 17421
imp 17422 89
= 17365 17418
imp 17424 89
all 17425
imp 17426 89
+ 11101 890
= 17382 17428
imp 17429 89
all 17430
imp 17431 89
+ 17428 1
= 17433 5
imp 17434 89
all 17435
imp 17436 89
imp 17437 17396
imp 17432 17438
+ 663 656
spec 17413 17440 17415
spec 17439 667 17441
+ 8057 656
+ 17443 1
= 17444 17418
imp 17445 89
all 17446
imp 17447 89
= 17365 17443
imp 17449 89
all 17450
imp 17451 89
+ 11101 658
= 17382 17453
imp 17454 89
all 17455
imp 17456 89
+ 17453 1
= 17458 5
imp 17459 89
all 17460
imp 17461 89
imp 17462 17396
imp 17457 17463
+ 663 394
spec 17413 17465 17415
spec 17464 17440 17466
= 17414 17465
= 17364 1
imp 17469 17396
spec 125 17414 2309
spec 17470 17465 17471
= 1 17443
addS 663 127
law 17474
refl 17465
law 17476
subst 17473 17465 17414 17475 17477
mp 17468 17472 17478
mp 17452 17467 17479
= 11724 8057
imp 17481 89
all 17482
imp 17483 89
+ 11101 1
= 17485 11101
imp 17486 89
all 17487
imp 17488 89
+ 11101 5
= 17458 17490
imp 17491 89
all 17492
imp 17493 89
imp 6932 17494
imp 17489 17495
+ 17399 1
= 17497 17399
imp 17498 89
all 17499
imp 17500 89
+ 17399 17
+ 17502 1
+ 17399 5
= 17503 17504
imp 17505 89
all 17506
imp 17507 89
imp 123 17508
imp 17501 17509
all 17510
+ 14162 1
= 17512 127
imp 17513 89
all 17514
imp 17515 89
+ 14162 17
+ 17517 1
= 17518 150
imp 17519 89
all 17520
imp 17521 89
imp 123 17522
imp 17516 17523
all 17524
all 17525
spec 159 663 2309
spec 17526 663 17527
spec 17511 394 17528
spec 17496 656 17529
spec 107 663 2309
mp 17484 17530 17531
mp 662 17532 2309
mp 17448 17480 17533
mp 17427 17442 17534
+ 1450 1
= 17536 17198
imp 17537 89
all 17538
imp 17539 89
= 17419 1450
imp 17541 89
all 17542
imp 17543 89
= 17433 11736
imp 17545 89
all 17546
imp 17547 89
= 11737 5
imp 17549 89
all 17550
imp 17551 89
imp 17552 17437
imp 17548 17553
+ 17399 6841
+ 17555 1
= 17556 17
imp 17557 89
all 17558
imp 17559 89
= 17556 5
imp 17561 89
all 17562
imp 17563 89
imp 123 17564
imp 17560 17565
all 17566
spec 140 17440 2309
spec 17567 666 17568
spec 17554 667 17569
* 658 183
+ 17571 1
= 17572 1450
imp 17573 89
all 17574
imp 17575 89
= 17419 17571
imp 17577 89
all 17578
imp 17579 89
* 890 394
= 17433 17581
imp 17582 89
all 17583
imp 17584 89
+ 17581 1
= 17586 5
imp 17587 89
all 17588
imp 17589 89
imp 17590 17437
imp 17585 17591
* 656 6
spec 17567 17593 17568
spec 17592 666 17594
= 17440 17593
= 17418 1
imp 17597 17437
spec 125 17440 2309
spec 17598 17593 17599
= 1 17571
mulS 656 5
law 17602
refl 17593
law 17604
subst 17601 17593 17440 17603 17605
mp 17596 17600 17606
mp 17580 17595 17607
= 17586 1605
imp 17609 89
all 17610
imp 17611 89
imp 2336 17612
imp 11100 17613
= 6842 6841
imp 17615 89
all 17616
imp 17617 89
= 12764 8884
imp 17619 89
all 17620
imp 17621 89
imp 123 17622
imp 17618 17623
all 17624
= 14062 127
imp 17626 89
all 17627
imp 17628 89
* 8950 17
+ 17630 1
= 17631 163
imp 17632 89
all 17633
imp 17634 89
imp 123 17635
imp 17629 17636
all 17637
all 17638
spec 172 656 2309
spec 17639 656 17640
spec 17625 6 17641
spec 17614 1 17642
mp 11096 17643 11135
mp 201 17644 2309
mp 17576 17608 17645
mp 17544 17570 17646
= 667 667
spec 17538 17 2309
mp 17648 17649 17304
intro 17650
mp 17540 17647 17651
mp 17423 17535 17652
mp 17379 17417 17653
= 667 664
= 17198 1
imp 17656 17392
spec 125 667 2309
spec 17657 664 17658
= 1 17184
refl 664
law 17661
subst 17660 664 270 2309 17662
subst 17656 270 664 17663 2309
mp 17655 17659 17664
mp 17375 17654 17665
mp 17369 17370 17666
intro 17667
mp 201 17668 3272
intro 17669
dne 17670
intro 17671
intro 17672
intro 17673
gen 17674
gen 17675
gen 17676
gen 17677
gen 17678
gen 17679
mp 677 17363 17680
intro 17681
mp 219 13251 10572
spec 8448 1 8449
subst 1026 1 5 2309 2594
mp 119 17684 17685
mp 123 2309 17686
intro 17687
mp 1164 17683 17688
intro 17689
gen 17690
gen 17691
mp 655 17682 17692
intro 17693
+ 5 257
= 17695 142
spec 1684 257 2309
* 5 523
+ 17 17698
= 17699 1
spec 2400 257 2401
subst 17700 258 142 17149 17701
mp 17696 17697 17702
intro 17703
mp 1686 2309 17704
intro 17705
gen 17706
mp 261 17144 17707
intro 17708
dne 17709
intro 17710
gen 17711
gen 17712
gen 17713
gen 17714
mp 652 17694 17715
intro 17716
s 6821
* 17718 1
* 7893 17
s 17720
= 17719 17721
imp 17722 89
all 17723
imp 17724 89
imp 1791 17725
all 17726
imp 17727 89
all 17728
imp 219 463
imp 340 17730
all 17731
* 6 607
s 17733
* 17734 1
* 13765 17
s 17736
= 17735 17737
imp 17738 89
all 17739
imp 17740 89
imp 518 17741
all 17742
imp 17743 89
all 17744
imp 17745 89
imp 17732 17746
imp 455 17747
spec 537 17 2309
spec 17748 5 17749
mp 588 17750 2309
mp 595 17751 2309
= 5 7899
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
imp 7897 17757
imp 17758 89
imp 794 16166
imp 778 17760
all 17761
all 17762
imp 17763 89
imp 17759 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
s 17146
* 522 270
+ 17771 17
* 17770 17772
+ 270 17773
= 17774 557
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
imp 555 17779
imp 17780 89
* 7944 127
s 17782
* 7943 614
+ 17784 142
* 17783 17785
+ 614 17786
= 17787 616
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 613 17792
imp 17793 89
imp 623 17794
imp 606 17795
all 17796
all 17797
imp 17798 89
imp 17781 17799
imp 17800 89
s 413
* 251 142
+ 17803 5
* 17802 17804
+ 142 17805
spec 17767 17806 2309
= 25 522
imp 17808 89
all 17809
imp 17810 89
spec 11829 251 11830
= 143 522
imp 17813 89
all 17814
imp 17815 89
= 25 142
imp 17817 89
all 17818
imp 17819 89
imp 5758 136
imp 6735 17821
spec 5695 127 5696
spec 17822 251 17823
mp 17820 17824 2309
+ 8305 1
= 17826 522
imp 17827 89
all 17828
imp 17829 89
= 143 8305
imp 17831 89
all 17832
imp 17833 89
* 51 270
= 5122 17835
imp 17836 89
all 17837
imp 17838 89
+ 17835 1
= 17840 5
imp 17841 89
all 17842
imp 17843 89
imp 17844 5758
imp 17839 17845
= 5134 17
imp 17847 89
all 17848
imp 17849 89
imp 123 6743
imp 17850 17851
all 17852
spec 140 127 2309
spec 17853 8276 17854
spec 17846 251 17855
= 127 8276
spec 10447 8276 10448
= 1 8305
spec 56 127 2309
refl 8276
law 17861
subst 17859 8276 127 17860 17862
mp 17857 17858 17863
mp 17834 17856 17864
= 17840 663
imp 17866 89
all 17867
imp 17868 89
imp 5758 17869
imp 3780 17870
= 231 658
imp 17872 89
all 17873
imp 17874 89
+ 3053 1
= 17876 1450
imp 17877 89
all 17878
imp 17879 89
imp 123 17880
imp 17875 17881
all 17882
= 17876 163
imp 17884 89
all 17885
imp 17886 89
imp 123 17887
imp 588 17888
all 17889
all 17890
spec 172 51 2309
spec 17891 183 17892
spec 17883 127 17893
spec 17871 127 17894
mp 3776 17895 10781
mp 5754 17896 8163
mp 17830 17865 17897
mp 17816 17825 17898
mp 17811 17812 17899
mp 555 2309 17900
* 1 17804
+ 17902 142
* 17903 252
+ 17904 5
= 17806 17905
spec 17776 17903 2309
s 565
* 17908 17772
+ 270 17909
* 1 17772
+ 17911 270
* 17912 523
+ 17913 17
= 17910 17914
s 17020
* 7892 607
+ 17917 5
* 17916 17918
+ 607 17919
* 1 17918
+ 17921 607
* 17922 7893
+ 17923 5
= 17920 17924
all 17925
s 17039
* 7943 17
+ 17928 5
* 17927 17929
+ 17 17930
* 1 17929
+ 17932 17
* 17933 7944
+ 17934 5
= 17931 17935
all 17936
all 17937
spec 550 251 2309
spec 17938 142 17939
spec 17926 5 17940
spec 17915 1 17941
mp 17906 17907 17942
intro 17943
mp 17778 17901 17944
intro 17945
mp 17781 2309 17946
= 17086 17786
imp 17948 89
all 17949
imp 17950 89
* 7993 1
= 17952 5
imp 17953 89
all 17954
imp 17955 89
+ 785 5
= 17957 7999
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 7997 17962
imp 17963 89
imp 17956 17964
imp 8006 17965
+ 17917 127
* 17721 17967
= 184 15759
imp 17969 89
all 17970
imp 17971 89
+ 15764 17
= 818 17973
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
imp 17972 17978
imp 17979 89
* 15759 1
= 17981 5
imp 17982 89
all 17983
imp 17984 89
+ 818 5
= 17986 17973
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
imp 17972 17991
imp 17992 89
imp 17985 17993
imp 17980 17994
all 17995
= 184 16282
imp 17997 89
all 17998
imp 17999 89
+ 16287 17
= 4388 18001
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
imp 18000 18006
imp 18007 89
* 16282 1
= 18009 5
imp 18010 89
all 18011
imp 18012 89
+ 4388 5
= 18014 18001
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
imp 18000 18019
imp 18020 89
imp 18013 18021
imp 18008 18022
all 18023
all 18024
= 6797 557
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 555 18030
imp 18031 89
+ 6797 5
= 18033 557
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 555 18038
imp 18039 89
imp 569 18040
imp 18032 18041
all 18042
all 18043
all 18044
spec 583 607 2309
spec 18045 270 18046
spec 18025 5 18047
spec 17996 1 18048
spec 17966 17968 18049
mp 623 18050 2309
= 17086 17783
imp 18052 89
all 18053
imp 18054 89
* 890 614
s 18056
* 18057 142
s 18058
= 17952 18059
imp 18060 89
all 18061
imp 18062 89
* 18059 5
= 17952 18064
imp 18065 89
all 18066
imp 18067 89
imp 18063 18068
= 17981 17
imp 18070 89
all 18071
imp 18072 89
= 17981 69
imp 18074 89
all 18075
imp 18076 89
imp 18073 18077
all 18078
spec 360 17718 2309
spec 18079 17721 18080
spec 18069 17967 18081
* 6 614
s 18083
* 18084 1
= 18085 18059
imp 18086 89
all 18087
imp 18088 89
imp 4045 18089
spec 18090 5 2309
mp 606 18091 2309
mp 18055 18082 18092
mp 17951 18051 18093
intro 18094
intro 18095
gen 18096
gen 18097
mp 17798 17947 18098
intro 18099
mp 17801 17807 18100
intro 18101
mp 17769 2309 18102
intro 18103
gen 18104
mp 17729 17752 18105
intro 18106
dne 18107
intro 18108
intro 18109
intro 18110
gen 18111
gen 18112
gen 18113
gen 18114
mp 647 17717 18115
intro 18116
mp 555 2309 2309
intro 18118
intro 18119
mp 563 2309 18120
intro 18121
dne 18122
mp 555 2309 18123
mp 561 2309 2309
intro 18125
intro 18126
mp 563 2309 18127
intro 18128
dne 18129
= 5783 7899
imp 18131 89
all 18132
imp 18133 89
= 17020 17
imp 18135 89
all 18136
+ 7949 142
= 9050 18138
imp 18139 89
all 18140
imp 18141 89
* 8 7893
+ 18143 127
= 5783 18144
spec 18140 8 2309
* 18 7944
+ 18147 142
= 5179 18148
* 5 7893
+ 18150 127
= 1 614
refl 607
law 18153
subst 18152 607 18151 2309 18154
* 17 7944
+ 18156 142
+ 18157 1
= 18158 18148
* 7944 5
= 1 18160
refl 17020
law 18162
subst 18161 17020 17 2309 18163
subst 1655 17 17020 18164 7315
+ 18157 18160
= 18166 1
* 142 270
* 1 18168
* 5 18168
+ 6211 127
+ 18170 18171
+ 5 18172
+ 6143 18173
+ 18169 18174
+ 1 18175
= 1 18148
= 18148 1
+ 18170 6211
+ 5 18179
+ 6143 18180
+ 18169 18181
+ 1 18182
+ 18183 127
* 270 607
* 5 18185
* 17 18185
+ 18187 6216
+ 17 18188
+ 6149 18189
+ 18186 18190
+ 5 18191
+ 18192 142
= 18193 1
+ 18182 127
+ 1 18195
+ 18191 142
+ 5 18197
= 18198 8
= 18197 1
+ 18181 127
+ 18169 18201
+ 18190 142
+ 18186 18203
+ 18186 1
= 18204 18205
= 18203 1
+ 18180 127
+ 6143 18208
+ 18189 142
+ 6149 18210
= 18211 6154
= 18210 1
+ 18179 127
+ 5 18214
+ 18188 142
+ 17 18216
= 18217 25
+ 18188 1
+ 18187 6217
= 18219 18220
* 607 614
* 127 18222
+ 18223 5
+ 18224 1
+ 18223 8
= 18225 18226
all 18227
spec 23 18170 2309
spec 18228 6211 18229
spec 18221 127 18230
refl 18215
law 18232
subst 18218 18214 18172 18231 18233
+ 18189 1
+ 17 18219
= 18235 18236
spec 3137 18179 3138
spec 18237 127 18238
subst 18213 18215 18173 18234 18239
refl 18209
law 18241
subst 18212 18208 18173 18240 18242
+ 18190 1
+ 6149 18235
= 18244 18245
+ 5102 5
+ 18247 1
+ 5102 8
= 18248 18249
all 18250
spec 23 6143 2309
spec 18251 18180 18252
spec 18246 127 18253
subst 18207 18209 18174 18243 18254
refl 18202
law 18256
subst 18206 18201 18174 18255 18257
+ 18191 1
+ 18186 18244
= 18259 18260
* 17 18222
+ 18262 5
+ 18263 1
+ 18262 8
= 18264 18265
all 18266
spec 23 18169 2309
spec 18267 18181 18268
spec 18261 127 18269
subst 18200 18202 18175 18258 18270
refl 18196
law 18272
subst 18199 18195 18175 18271 18273
+ 18192 1
+ 5 18259
= 18275 18276
spec 23 1 2309
spec 22 18182 18278
spec 18277 127 18279
subst 18194 18196 18176 18274 18280
= 18148 5472
= 18147 1
+ 18168 270
+ 51 18284
* 13 18285
+ 18185 607
+ 51 18287
* 278 18288
= 18289 1
+ 18169 6143
+ 1 18291
+ 18292 18180
+ 18186 6149
+ 5 18294
+ 18295 18189
= 18296 1
+ 18291 18180
+ 1 18298
+ 18294 18189
+ 5 18300
= 18301 8
+ 18294 1
+ 18186 6154
= 18303 18304
spec 18267 6143 18268
spec 18305 18180 18306
refl 18299
law 18308
subst 18302 18298 18182 18307 18309
+ 18295 1
+ 5 18303
= 18311 18312
spec 22 18291 18278
spec 18313 18180 18314
subst 18297 18299 18183 18310 18315
* 1 18285
* 5 18285
+ 18317 18318
* 5 18288
* 17 18288
+ 18320 18321
= 18322 1
+ 18292 18318
+ 18295 18321
= 18325 18311
= 18321 1
* 5 18284
+ 9804 18328
* 17 51
* 17 18287
+ 18330 18331
= 18332 1
+ 5 18328
+ 17 18331
= 18335 25
+ 18185 1
* 17 18337
+ 18187 70
= 18338 18339
* 127 8
+ 163 349
= 18341 18342
all 18343
spec 74 5 2309
spec 18344 18168 18345
spec 18340 270 18346
refl 18334
law 18348
subst 18336 18328 18179 18347 18349
+ 1 18331
= 18332 18351
refl 18329
law 18353
subst 18352 9804 5 11905 18354
subst 18333 18334 18180 18350 18355
* 17 231
+ 18330 70
= 18357 18358
spec 18344 51 18345
spec 18359 18284 18360
subst 18327 18329 18180 18356 18361
refl 18324
law 18363
subst 18326 18318 18180 18362 18364
+ 1 18321
= 18322 18366
= 18320 1
* 1 18284
+ 52 18369
* 5 18287
+ 9804 18371
= 18372 1
+ 1 18369
+ 5 18371
= 18375 8
* 5 18337
+ 18186 59
= 18377 18378
spec 73 18168 9814
spec 18379 270 18380
refl 18374
law 18382
subst 18376 18369 18291 18381 18383
+ 1 18371
= 18372 18385
refl 18370
law 18387
subst 18386 52 1 9822 18388
subst 18373 18374 18292 18384 18389
spec 9829 18284 9830
subst 18368 18370 18292 18390 18391
refl 18319
law 18393
subst 18367 18317 18292 18392 18394
subst 18323 18324 18293 18365 18395
* 278 1
+ 59 70
= 18397 18398
spec 80 1 2309
spec 79 5 18400
spec 18399 18285 18401
subst 18290 18319 18293 18396 18402
subst 18290 18293 18183 18316 18403
* 13 7893
* 278 7944
= 18406 18397
= 7944 1
+ 18284 51
+ 18287 51
= 18410 1
+ 51 270
+ 18168 18412
+ 18185 231
+ 51 18337
= 18414 18415
+ 18222 8
+ 18222 1
+ 5 18418
= 18417 18419
all 18420
spec 34 18168 2309
spec 18421 51 18422
spec 18416 270 18423
+ 18168 9761
+ 607 51
+ 18185 18426
= 18427 18337
spec 5252 51 5253
refl 18425
law 18430
subst 18428 9761 18412 18429 18431
+ 18287 1
+ 18185 5134
= 18433 18434
+ 18222 5
+ 18436 1
= 18437 18417
all 18438
spec 23 18168 2309
spec 18439 270 18440
spec 18435 51 18441
subst 18411 18425 18413 18432 18442
subst 18411 18413 18285 18424 18443
s 18284
= 1 18410
+ 18284 0
s 18447
+ 18287 0
s 18449
= 18450 208
add0 18284
law 18452
refl 18448
law 18454
subst 18451 18447 18284 18453 18455
addS 18284 0
law 18457
subst 18411 18448 18445 18456 18458
refl 18409
law 18460
subst 18446 18409 18445 18459 18461
= 7944 208
= 7943 1
* 9754 270
* 18412 607
= 18466 1
+ 270 18168
spec 5252 18168 5253
+ 17835 18168
* 51 607
+ 18471 18185
+ 1 18185
= 18472 18473
spec 56 270 2309
refl 18470
law 18476
subst 18474 17835 270 18475 18477
* 18412 1
+ 55 1999
= 18479 18480
spec 3096 142 3097
spec 18481 270 18482
subst 18467 18470 18468 18478 18483
subst 18467 18468 18284 18469 18484
= 7943 6185
= 658 1
= 1 9761
= 9761 1
= 9351 208
add0 142
law 18491
refl 12709
law 18493
subst 18490 6012 142 18492 18494
addS 142 0
law 18496
subst 18489 12709 656 18495 18497
refl 9615
law 18499
subst 18488 9615 656 18498 18500
subst 18487 9615 9754 9764 18501
refl 7892
law 18503
subst 18486 656 9754 18502 18504
subst 18464 18465 18284 18485 18505
refl 7893
law 18507
subst 18463 7892 18284 18506 18508
subst 18408 18445 18409 18462 18509
subst 18408 18409 18285 18444 18510
refl 18405
law 18512
subst 18407 7893 18285 18511 18513
= 18147 7949
refl 18143
law 18516
subst 18515 8 13 7117 18517
subst 18283 18405 18286 18514 18518
subst 18283 18286 18183 18404 18519
refl 18144
law 18521
subst 18282 18143 18183 18520 18522
subst 18178 18184 18176 18281 18523
subst 18177 18144 18176 18524 18522
+ 18173 18292
+ 6216 142
+ 18187 18527
+ 17 18528
+ 18529 18295
= 18530 1
+ 6143 18172
+ 18169 18532
+ 1 18533
+ 5 18534
+ 6149 18528
+ 18186 18536
+ 5 18537
+ 17 18538
= 18539 1
+ 5 18533
+ 1 18541
+ 17 18537
+ 5 18543
= 18544 8
= 18543 1
+ 5 18532
+ 18169 18547
+ 17 18536
+ 18186 18549
= 18550 18205
+ 17 6154
+ 6149 25
= 18552 18553
spec 2412 6143 2413
spec 18554 18172 18555
refl 18548
law 18557
subst 18551 18547 18174 18556 18558
+ 17 18205
+ 18186 25
= 18560 18561
spec 2412 18169 2413
spec 18562 18532 18563
subst 18546 18548 18175 18559 18564
refl 18542
law 18566
subst 18545 18541 18175 18565 18567
spec 2412 1 2413
spec 32 18533 18569
subst 18540 18542 18176 18568 18570
+ 18172 18292
+ 5 18572
+ 18528 18295
+ 17 18574
= 18575 25
= 18574 1
+ 6143 18171
+ 18169 18578
+ 1 18579
+ 18170 18580
+ 6149 18527
+ 18186 18582
+ 5 18583
+ 18187 18584
= 18585 1
+ 18170 18579
+ 1 18587
+ 18187 18583
+ 5 18589
= 18590 8
= 18589 1
+ 18170 18578
+ 18169 18593
+ 18187 18582
+ 18186 18595
= 18596 18205
+ 18187 6154
+ 18187 1
+ 6149 18599
= 18598 18600
+ 18223 1
+ 5 18602
= 18226 18603
all 18604
spec 34 18170 2309
spec 18605 6143 18606
spec 18601 18171 18607
refl 18594
law 18609
subst 18597 18593 18532 18608 18610
+ 18187 18205
+ 18186 18599
= 18612 18613
spec 18605 18169 18606
spec 18614 18578 18615
subst 18592 18594 18533 18611 18616
refl 18588
law 18618
subst 18591 18587 18533 18617 18619
+ 18187 8
+ 5 18599
= 18621 18622
spec 18605 1 18606
spec 18623 18579 18624
subst 18586 18588 18534 18620 18625
+ 18171 18292
+ 18170 18627
+ 18527 18295
+ 18187 18629
= 18630 18599
= 18629 1
+ 18169 6152
+ 1 18633
+ 6211 18634
+ 6149 142
+ 18186 18636
+ 5 18637
+ 6216 18638
= 18639 1
+ 6211 18633
+ 1 18641
+ 6216 18637
+ 5 18643
= 18644 8
= 18643 1
+ 6211 6152
+ 18169 18647
+ 6216 18636
+ 18186 18649
= 18650 18205
+ 6216 6154
+ 6149 6217
= 18652 18653
+ 5353 8
+ 5353 1
+ 5 18656
= 18655 18657
all 18658
spec 34 6211 2309
spec 18659 6143 18660
spec 18654 127 18661
refl 18648
law 18663
subst 18651 18647 18578 18662 18664
+ 6216 18205
+ 18186 6217
= 18666 18667
spec 18659 18169 18660
spec 18668 6152 18669
subst 18646 18648 18579 18665 18670
refl 18642
law 18672
subst 18645 18641 18579 18671 18673
+ 6216 8
+ 5 6217
= 18675 18676
spec 18659 1 18660
spec 18677 18633 18678
subst 18640 18642 18580 18674 18679
+ 127 18292
+ 6211 18681
+ 142 18295
+ 6216 18683
= 18684 6217
= 18683 1
+ 127 18291
+ 1 18687
+ 142 18294
+ 5 18689
= 18690 8
= 18689 1
+ 18169 6165
+ 18186 6167
= 18694 18205
refl 18693
law 18696
subst 18695 6165 6152 6170 18697
+ 142 18205
+ 18186 143
= 18699 18700
spec 9668 18169 9669
spec 18701 6143 18702
subst 18692 18693 18633 18698 18703
refl 18688
law 18705
subst 18691 18687 18633 18704 18706
spec 9668 1 9669
spec 6160 18291 18708
subst 18686 18688 18634 18707 18709
refl 18682
law 18711
subst 18685 18681 18634 18710 18712
+ 18527 1
+ 6216 143
= 18714 18715
+ 5353 5
+ 18717 1
= 18718 18655
all 18719
spec 23 6211 2309
spec 18720 127 18721
spec 18716 18292 18722
subst 18632 18682 18635 18713 18723
subst 18632 18635 18580 18680 18724
refl 18628
law 18726
subst 18631 18627 18580 18725 18727
+ 18528 1
+ 18187 18714
= 18729 18730
spec 18228 18171 18229
spec 18731 18292 18732
subst 18577 18628 18581 18728 18733
subst 18577 18581 18534 18626 18734
refl 18573
law 18736
subst 18576 18572 18534 18735 18737
+ 18529 1
+ 17 18729
= 18739 18740
spec 3137 18172 3138
spec 18741 18292 18742
subst 18531 18573 18535 18738 18743
subst 18531 18535 18176 18571 18744
+ 18173 17020
+ 18529 18160
= 18747 18739
= 18160 1
* 18285 1
* 18288 5
= 18751 1
* 18284 1
+ 55 18753
* 18287 5
+ 232 18755
= 18756 1
+ 1 18753
+ 5 18755
= 18759 8
= 18755 1
* 18168 1
+ 18762 1999
* 18185 5
+ 18764 2154
= 18765 1
+ 18169 1999
+ 18186 2154
= 18768 18205
refl 18767
law 18770
subst 18769 1999 6143 6188 18771
= 18765 10592
= 18764 1
* 142 6143
* 270 6149
= 18776 1
* 7057 270
* 6211 1
* 5 1999
= 18779 18780
spec 86 1 2309
spec 85 142 18782
spec 18781 270 18783
* 1916 270
* 1996 607
= 18786 6185
refl 18785
law 18788
subst 18787 1916 7057 9714 18789
= 1 18786
* 1996 1
* 270 59
= 18792 18793
spec 13194 1 13195
spec 18794 270 18795
subst 18791 18785 18775 18796 18789
subst 18777 18785 18778 18790 18797
subst 18777 18778 18169 18784 18798
* 142 1999
* 270 2154
= 18801 1999
refl 18800
law 18803
subst 18802 1999 6143 6188 18804
* 18185 1
* 270 2156
= 18806 18807
spec 13194 270 13195
spec 18808 1 18809
subst 18774 18800 18775 18805 18810
subst 18774 18775 18169 18799 18811
refl 18763
law 18813
subst 18773 18762 18169 18812 18814
subst 18766 18767 18291 18772 18815
* 18287 1
+ 18806 2156
= 18817 18818
* 18436 1
* 18222 1
+ 18821 59
= 18820 18822
all 18823
spec 80 18168 2309
spec 18824 270 18825
spec 18819 1 18826
subst 18761 18763 18291 18816 18827
refl 18758
law 18829
subst 18760 18753 18291 18828 18830
+ 1 18755
= 18756 18832
refl 18754
law 18834
subst 18833 55 1 7133 18835
subst 18757 18758 18292 18831 18836
* 18288 1
+ 55 18817
= 18838 18839
spec 3096 18284 3097
spec 18840 1 18841
subst 18752 18754 18292 18837 18842
= 18160 64
subst 18844 7893 18285 18511 18163
subst 18749 18750 18292 18843 18845
refl 18746
law 18847
subst 18748 17020 18292 18846 18848
+ 1 18160
= 18166 18850
= 18157 1
= 18157 5472
= 18156 1
= 18156 70
refl 18150
law 18856
subst 18855 7893 18285 18511 18857
subst 18854 18318 18180 18362 18858
refl 18151
law 18860
subst 18853 18150 18180 18859 18861
subst 18852 18208 18173 18240 18862
+ 18151 17020
refl 18864
law 18865
subst 18851 18151 18173 18863 18866
subst 18167 18746 18526 18849 18867
subst 18167 18526 18176 18745 18868
subst 18167 18176 18144 18525 18869
subst 18159 17020 17 18165 18870
subst 18149 18151 607 18155 18871
mp 18145 18146 18872
intro 18873
mp 18142 2309 18874
intro 18875
gen 18876
mp 18137 2309 18877
intro 18878
dne 18879
mp 18134 2309 18880
intro 18881
gen 18882
mp 560 18130 18883
intro 18884
dne 18885
mp 574 18124 18886
intro 18887
intro 18888
intro 18889
gen 18890
gen 18891
gen 18892
gen 18893
gen 18894
mp 584 18117 18895
intro 18896
* 761 1943
+ 127 18898
= 18899 1
* 1 9708
* 17 127
* 1 18902
* 17 11919
* 1 18904
+ 17 18902
+ 5 18906
+ 18905 18907
+ 18903 18908
+ 18901 18909
+ 64 18910
* 5 1943
+ 18912 127
* 18913 656
+ 18914 17
= 1 18915
= 18915 1
+ 18905 18906
+ 18903 18918
+ 18901 18919
+ 64 18920
+ 18921 5
* 5 12536
* 127 142
* 5 18924
* 127 11967
* 5 18926
+ 127 18924
+ 18927 18928
+ 18925 18929
+ 18923 18930
+ 11876 18931
+ 18932 17
= 18933 1
+ 18920 5
+ 64 18935
+ 18931 17
+ 11876 18937
+ 11876 1
= 18938 18939
= 18937 1
+ 18919 5
+ 18901 18942
+ 18930 17
+ 18923 18944
+ 18923 1
= 18945 18946
= 18944 1
+ 18918 5
+ 18903 18949
+ 18929 17
+ 18925 18951
+ 18925 1
= 18952 18953
= 18951 1
+ 18906 5
+ 18905 18956
+ 18928 17
+ 18927 18958
+ 18927 1
= 18959 18960
= 18958 1
+ 5 18902
+ 17 18963
+ 127 25
+ 17 128
= 18965 18966
spec 6161 5 6162
spec 18967 18902 18968
+ 18902 5
+ 17 18970
+ 18924 17
+ 127 18972
= 18973 128
+ 18924 1
+ 1 18924
= 18975 18976
spec 15 18902 2309
spec 18977 5 18978
refl 18971
law 18980
subst 18974 18970 18963 18979 18981
+ 18928 1
+ 127 18975
= 18983 18984
spec 6178 18902 6179
spec 18985 5 18986
subst 18962 18971 18964 18982 18987
subst 18962 18964 18907 18969 18988
refl 18957
law 18990
subst 18961 18956 18907 18989 18991
+ 18929 1
+ 18927 18983
= 18993 18994
* 142 12069
* 17 18996
+ 18997 5
+ 18998 1
+ 18997 8
= 18999 19000
all 19001
spec 23 18905 2309
spec 19002 18906 19003
spec 18995 5 19004
subst 18955 18957 18908 18992 19005
refl 18950
law 19007
subst 18954 18949 18908 19006 19008
+ 18930 1
+ 18925 18993
= 19010 19011
* 17 18168
+ 19013 5
+ 19014 1
+ 19013 8
= 19015 19016
all 19017
spec 23 18903 2309
spec 19018 18918 19019
spec 19012 5 19020
subst 18948 18950 18909 19009 19021
refl 18943
law 19023
subst 18947 18942 18909 19022 19024
+ 18931 1
+ 18923 19010
= 19026 19027
* 127 270
* 17 19029
+ 19030 5
+ 19031 1
+ 19030 8
= 19032 19033
all 19034
spec 23 18901 2309
spec 19035 18919 19036
spec 19028 5 19037
subst 18941 18943 18910 19025 19038
refl 18936
law 19040
subst 18940 18935 18910 19039 19041
+ 18932 1
+ 11876 19026
= 19043 19044
+ 18970 1
+ 18902 8
= 19046 19047
all 19048
spec 23 64 2309
spec 19049 18920 19050
spec 19045 5 19051
subst 18934 18936 18911 19042 19052
= 18915 42
= 18914 1
+ 18903 17
+ 64 19056
* 19057 9610
+ 18925 127
+ 11876 19059
* 19060 9754
= 19061 1
+ 64 18901
+ 19063 18919
+ 11876 18923
+ 19065 1
+ 11876 18946
= 19066 19067
spec 19049 18901 19050
spec 19068 18919 19069
* 64 9610
* 19056 9610
+ 19071 19072
* 11876 9754
* 19059 9754
+ 19074 19075
= 19076 1
+ 19063 19072
+ 19065 19075
= 19079 19066
= 19075 1
+ 18903 18905
+ 19082 18906
+ 18925 18927
+ 19084 1
+ 18925 18960
= 19085 19086
spec 19018 18905 19019
spec 19087 18906 19088
* 18903 9610
* 17 9610
+ 19090 19091
* 18925 9754
* 127 9754
+ 19093 19094
= 19095 1
+ 19082 19091
+ 19084 19094
= 19098 19085
= 19094 1
+ 18330 18902
* 127 51
+ 19102 18924
= 19103 18976
spec 53 17 2309
refl 19101
law 19106
subst 19104 18330 17 19105 19107
* 127 231
+ 19102 349
= 19109 19110
* 142 8
+ 1914 1916
= 19112 19113
all 19114
spec 74 17 2309
spec 19115 51 19116
spec 19111 127 19117
subst 19100 19101 18906 19108 19118
refl 19097
law 19120
subst 19099 19091 18906 19119 19121
+ 1 19094
= 19095 19123
= 19093 1
* 18903 51
* 18903 127
+ 19126 19127
* 18925 51
* 18925 142
+ 19129 19130
= 19131 1
+ 18903 19127
+ 18925 19130
= 19134 18953
= 19130 1
* 18902 127
* 1 19137
* 18924 142
* 5 19139
= 19140 59
* 18924 1
* 127 1916
= 19142 19143
= 13179 13174
all 19145
spec 86 17 2309
spec 19146 127 19147
spec 19144 127 19148
refl 19138
law 19150
subst 19141 19137 18904 19149 19151
* 18925 1
* 5 19142
= 19153 19154
spec 85 18902 18782
spec 19155 127 19156
subst 19136 19138 18905 19152 19157
refl 19133
law 19159
subst 19135 19127 18905 19158 19160
+ 1 19130
= 19131 19162
spec 53 18903 2309
refl 19128
law 19165
subst 19163 19126 18903 19164 19166
subst 19132 19133 19082 19161 19167
* 18925 231
+ 19129 19153
= 19169 19170
* 19013 8
* 19013 5
* 19013 1
+ 19173 19174
= 19172 19175
all 19176
spec 74 18903 2309
spec 19177 51 19178
spec 19171 127 19179
subst 19125 19128 19082 19168 19180
refl 19092
law 19182
subst 19124 19090 19082 19181 19183
subst 19096 19097 19083 19122 19184
* 19059 1
+ 19153 349
= 19186 19187
* 19014 1
+ 19174 59
= 19189 19190
all 19191
spec 80 18903 2309
spec 19192 17 19193
spec 19188 9610 19194
subst 19081 19092 19083 19185 19195
subst 19081 19083 18919 19089 19196
refl 19078
law 19198
subst 19080 19072 18919 19197 19199
+ 1 19075
= 19076 19201
= 19074 1
* 64 51
* 64 127
+ 19204 19205
* 11876 51
* 11876 142
+ 19207 19208
= 19209 1
+ 64 19205
+ 11876 19208
= 19212 18939
* 11876 1
* 5 70
= 19214 19215
spec 85 5 18782
spec 19216 127 19217
refl 19211
law 19219
subst 19213 19205 18901 19218 19220
+ 1 19208
= 19209 19222
spec 53 64 2309
refl 19206
law 19225
subst 19223 19204 64 19224 19226
subst 19210 19211 19063 19221 19227
* 11876 231
+ 19207 19214
= 19229 19230
* 18902 8
* 18902 5
* 18902 1
+ 19233 19234
= 19232 19235
all 19236
spec 74 64 2309
spec 19237 51 19238
spec 19231 127 19239
subst 19203 19206 19063 19228 19240
refl 19073
law 19242
subst 19202 19071 19063 19241 19243
subst 19077 19078 19064 19200 19244
* 19060 1
+ 19214 19186
= 19246 19247
* 18970 1
+ 19234 59
= 19249 19250
all 19251
spec 80 64 2309
spec 19252 19056 19253
spec 19248 9610 19254
subst 19062 19073 19064 19245 19255
subst 19062 19064 18921 19070 19256
* 19057 394
* 19060 656
= 19259 19246
refl 19258
law 19261
subst 19260 394 9610 12720 19262
* 1 656
= 18914 19264
= 18913 1
+ 64 18903
+ 19267 17
+ 11876 18925
+ 19269 1
+ 11876 18953
= 19270 19271
spec 19049 18903 19050
spec 19272 17 19273
= 18913 5179
= 18912 1
* 1 18963
* 5 25
+ 11876 59
= 19278 19279
spec 73 5 9814
spec 19280 18902 19281
= 18912 59
= 1943 1
= 1943 42
spec 7058 17 7059
refl 540
law 19287
subst 19285 444 18902 19286 19288
subst 19284 18970 18963 18979 19289
refl 543
law 19291
subst 19283 540 18963 19290 19292
subst 19276 19277 19267 19282 19293
refl 544
law 19295
subst 19275 543 19267 19294 19296
subst 19266 19268 19057 19274 19297
refl 545
law 19299
subst 19265 544 19057 19298 19300
subst 19055 19258 19058 19263 19301
subst 19055 19058 18921 19257 19302
refl 546
law 19304
subst 19054 545 18921 19303 19305
subst 18917 18922 18911 19053 19306
subst 18916 546 18911 19307 19305
+ 18905 18963
+ 18903 19309
+ 18901 19310
+ 64 19311
+ 17 19312
+ 17 18924
+ 18927 19314
+ 18925 19315
+ 18923 19316
+ 11876 19317
+ 127 19318
= 19319 1
+ 17 19311
+ 64 19321
+ 127 19317
+ 11876 19323
= 19324 18939
= 19323 1
+ 17 19310
+ 18901 19327
+ 127 19316
+ 18923 19329
= 19330 18946
= 19329 1
+ 17 19309
+ 18903 19333
+ 127 19315
+ 18925 19335
= 19336 18953
= 19335 1
+ 18905 18964
+ 127 19314
+ 18927 19340
= 19341 18960
refl 19339
law 19343
subst 19342 18964 18907 18969 19344
+ 127 18960
+ 18927 128
= 19346 19347
spec 6161 18905 6162
spec 19348 18963 19349
subst 19338 19339 18908 19345 19350
refl 19334
law 19352
subst 19337 19333 18908 19351 19353
+ 127 18953
+ 18925 128
= 19355 19356
spec 6161 18903 6162
spec 19357 19309 19358
subst 19332 19334 18909 19354 19359
refl 19328
law 19361
subst 19331 19327 18909 19360 19362
+ 127 18946
+ 18923 128
= 19364 19365
spec 6161 18901 6162
spec 19366 19310 19367
subst 19326 19328 18910 19363 19368
refl 19322
law 19370
subst 19325 19321 18910 19369 19371
+ 127 18939
+ 11876 128
= 19373 19374
spec 6161 64 6162
spec 19375 19311 19376
subst 19320 19322 18911 19372 19377
= 18899 128
= 18898 1
+ 1 6069
+ 51 19381
* 19382 18963
* 5 142
+ 5 19384
+ 51 19385
* 19386 19314
= 19387 1
+ 18901 19082
+ 64 19389
+ 18963 19390
+ 18923 19084
+ 11876 19392
+ 19314 19393
= 19394 1
+ 18905 18902
+ 18903 19396
+ 18901 19397
+ 64 19398
+ 5 19399
+ 18927 18924
+ 18925 19401
+ 18923 19402
+ 11876 19403
+ 17 19404
= 19405 1
+ 5 19398
+ 64 19407
+ 17 19403
+ 11876 19409
= 19410 18939
= 19409 1
+ 5 19397
+ 18901 19413
+ 17 19402
+ 18923 19415
= 19416 18946
= 19415 1
+ 5 19396
+ 18903 19419
+ 17 19401
+ 18925 19421
= 19422 18953
+ 17 18960
+ 18927 25
= 19424 19425
spec 2412 18905 2413
spec 19426 18902 19427
refl 19420
law 19429
subst 19423 19419 19309 19428 19430
+ 17 18953
+ 18925 25
= 19432 19433
spec 2412 18903 2413
spec 19434 19396 19435
subst 19418 19420 19310 19431 19436
refl 19414
law 19438
subst 19417 19413 19310 19437 19439
+ 17 18946
+ 18923 25
= 19441 19442
spec 2412 18901 2413
spec 19443 19397 19444
subst 19412 19414 19311 19440 19445
refl 19408
law 19447
subst 19411 19407 19311 19446 19448
+ 17 18939
+ 11876 25
= 19450 19451
spec 2412 64 2413
spec 19452 19398 19453
subst 19406 19408 19312 19449 19454
+ 18902 19390
+ 5 19456
+ 18924 19393
+ 17 19458
= 19459 25
= 19458 1
+ 18902 19389
+ 64 19462
+ 18924 19392
+ 11876 19464
= 19465 18939
= 19464 1
+ 18902 19082
+ 18901 19468
+ 18924 19084
+ 18923 19470
= 19471 18946
= 19470 1
+ 18902 18905
+ 18903 19474
+ 18924 18927
+ 18925 19476
= 19477 18953
spec 18977 18905 18978
refl 19475
law 19480
subst 19478 19474 19396 19479 19481
+ 18924 18953
+ 18925 18975
= 19483 19484
+ 18168 8
+ 18168 1
+ 5 19487
= 19486 19488
all 19489
spec 34 18902 2309
spec 19490 18903 19491
spec 19485 18905 19492
subst 19473 19475 19397 19482 19493
refl 19469
law 19495
subst 19472 19468 19397 19494 19496
+ 18924 18946
+ 18923 18975
= 19498 19499
spec 19490 18901 19491
spec 19500 19082 19501
subst 19467 19469 19398 19497 19502
refl 19463
law 19504
subst 19466 19462 19398 19503 19505
+ 18924 18939
+ 11876 18975
= 19507 19508
spec 19490 64 19491
spec 19509 19389 19510
subst 19461 19463 19399 19506 19511
refl 19457
law 19513
subst 19460 19456 19399 19512 19514
+ 19314 1
+ 17 18975
= 19516 19517
spec 3137 18902 3138
spec 19518 19390 19519
subst 19395 19457 19400 19515 19520
subst 19395 19400 19312 19455 19521
* 51 18963
* 19381 18963
+ 19523 19524
* 51 19314
* 19385 19314
+ 19526 19527
= 19528 1
+ 18963 19524
+ 19314 19527
= 19531 19516
= 19527 1
+ 18901 18905
+ 19267 19534
+ 18923 18927
+ 19269 19536
= 19537 1
+ 18903 19534
+ 64 19539
+ 18925 19536
+ 11876 19541
= 19542 18939
+ 18925 18946
+ 18923 18953
= 19544 19545
+ 19013 1
+ 5 19547
= 19016 19548
all 19549
spec 34 18903 2309
spec 19550 18901 19551
spec 19546 18905 19552
refl 19540
law 19554
subst 19543 19539 19389 19553 19555
spec 19272 19534 19273
subst 19538 19540 19390 19556 19557
* 6069 18963
+ 19277 19559
* 5 19314
* 19384 19314
+ 19561 19562
= 19563 1
+ 19267 19559
+ 19269 19562
= 19566 19270
= 19562 1
* 6069 5
* 6069 18902
+ 19569 19570
* 19384 17
* 19384 18924
+ 19572 19573
= 19574 1
+ 18901 19570
+ 18923 19573
= 19577 18946
= 19573 1
* 127 18902
* 1 19580
* 142 18924
* 5 19582
= 19583 59
= 19582 1
* 444 127
* 1942 142
= 19587 7057
refl 19586
law 19589
subst 19588 444 18902 19286 19590
= 1 19587
* 1942 1
* 142 349
= 19593 19594
all 18794
spec 86 127 2309
spec 19596 17 19597
spec 19595 127 19598
subst 19592 19586 19580 19599 19590
subst 19585 19586 19137 19591 19600
subst 19585 19137 18904 19149 19601
refl 19581
law 19603
subst 19584 19580 18904 19602 19604
* 19384 1
* 5 1916
= 19606 19607
spec 85 127 18782
spec 19608 18902 19609
subst 19579 19581 18905 19605 19610
refl 19576
law 19612
subst 19578 19570 18905 19611 19613
+ 1 19573
= 19574 19615
= 19572 1
* 1 163
* 5 161
= 19619 59
refl 19618
law 19621
subst 19620 163 9708 12543 19622
spec 19608 5 19609
subst 19617 19618 18901 19623 19624
refl 19571
law 19626
subst 19616 19569 18901 19625 19627
subst 19575 19576 19534 19614 19628
* 19384 25
+ 19572 19606
= 19630 19631
* 17 270
* 19633 8
* 19633 5
* 19633 1
+ 19635 19636
= 19634 19637
all 19638
spec 74 6069 2309
spec 19639 5 19640
spec 19632 18902 19641
subst 19568 19571 19534 19629 19642
refl 19565
law 19644
subst 19567 19559 19534 19643 19645
+ 1 19562
= 19563 19647
refl 19560
law 19649
subst 19648 19277 19267 19282 19650
subst 19564 19565 19535 19646 19651
* 19385 1
+ 59 19606
= 19653 19654
spec 79 6069 18400
spec 19655 18963 19656
subst 19533 19560 19535 19652 19657
subst 19533 19535 19390 19558 19658
refl 19530
law 19660
subst 19532 19524 19390 19659 19661
+ 1 19527
= 19528 19663
= 19526 1
* 51 18902
+ 232 19666
* 51 18924
+ 3053 19668
= 19669 1
+ 5 19666
+ 17 19668
= 19672 25
spec 56 18902 2309
refl 19671
law 19675
subst 19673 19666 18902 19674 19676
+ 1 19668
= 19669 19678
refl 19667
law 19680
subst 19679 232 5 3059 19681
subst 19670 19671 18963 19677 19682
* 51 25
+ 3053 55
= 19684 19685
spec 3076 5 3077
spec 19686 18902 19687
subst 19665 19667 18963 19683 19688
refl 19525
law 19690
subst 19664 19523 18963 19689 19691
subst 19529 19530 19391 19662 19692
* 19386 1
+ 55 19653
= 19694 19695
spec 3096 19381 3097
spec 19696 18963 19697
subst 19388 19525 19391 19693 19698
subst 19388 19391 19312 19522 19699
* 19382 540
* 19386 1943
= 19702 19694
refl 19701
law 19704
subst 19703 540 18963 19290 19705
* 1 1943
= 18898 19707
= 761 1
+ 19381 51
+ 19385 51
= 19711 1
+ 51 6069
+ 1 19713
+ 5 231
= 19715 2429
spec 34 1 2309
spec 33 51 19717
spec 19716 6069 19718
+ 6069 51
+ 1 19720
+ 19384 51
+ 5 19722
= 19723 8
+ 19384 1
+ 1 19384
= 19725 19726
spec 15 6069 2309
spec 19727 51 19728
refl 19721
law 19730
subst 19724 19720 19713 19729 19731
+ 19385 1
+ 5 19725
= 19733 19734
spec 22 6069 18278
spec 19735 51 19736
subst 19712 19721 19714 19732 19737
subst 19712 19714 19382 19719 19738
s 19381
= 1 19711
+ 19381 0
s 19742
+ 19385 0
s 19744
= 19745 208
add0 19381
law 19747
refl 19743
law 19749
subst 19746 19742 19381 19748 19750
addS 19381 0
law 19752
subst 19712 19743 19740 19751 19753
refl 19710
law 19755
subst 19741 19710 19740 19754 19756
= 761 208
= 663 1
* 9610 1
* 9754 5
= 19761 1
+ 55 349
+ 232 1914
= 19764 1
+ 1 349
+ 5 1914
= 19767 8
refl 19766
law 19769
subst 19768 349 6069 7060 19770
+ 1 1914
= 19764 19772
refl 19763
law 19774
subst 19773 55 1 7133 19775
subst 19765 19766 19381 19771 19776
spec 12700 1 12701
subst 19762 19763 19381 19777 19778
= 663 64
refl 399
law 19781
subst 19780 394 9610 12720 19782
subst 19759 19760 19381 19779 19783
refl 539
law 19785
subst 19758 399 19381 19784 19786
subst 19709 19740 19710 19757 19787
subst 19709 19710 19382 19739 19788
refl 541
law 19790
subst 19708 539 19382 19789 19791
subst 19380 19701 19383 19706 19792
subst 19380 19383 19312 19700 19793
refl 542
law 19795
subst 19379 541 19312 19794 19796
subst 18900 19313 18911 19378 19797
subst 18900 18911 546 19308 19798
gen 19799
gen 19800
gen 19801
gen 19802
mp 551 18897 19803
intro 19804
imp 518 17725
all 19806
imp 19807 89
all 19808
imp 19809 89
imp 219 19810
all 19811
spec 19811 1 2309
mp 107 19813 12444
intro 19814
imp 398 17725
all 19816
imp 19817 89
all 19818
imp 19819 89
imp 474 19820
imp 19811 19821
all 19822
imp 11301 529
all 19824
imp 19825 89
all 19826
imp 19827 89
imp 112 19828
ind 19811
s 6756
* 19831 1
* 252 0
s 19833
= 19832 19834
imp 19835 89
all 19836
imp 19837 89
imp 11301 19838
all 19839
spec 19826 0 2309
mp 19840 19841 11316
intro 19842
intro 19843
mp 19829 19830 19844
spec 16983 5 16984
mp 117 19846 16986
mp 474 19847 2309
mp 219 2309 19848
* 7944 17
s 19850
= 17735 19851
imp 19852 89
all 19853
imp 19854 89
imp 7450 19855
all 19856
imp 19857 89
all 19858
imp 19859 89
* 479 5
= 19861 17916
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
all 19866
* 609 5
= 19868 17927
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 1791 19875
imp 5754 19876
imp 16492 19877
imp 2128 19878
imp 6747 8137
imp 340 19880
all 19881
* 780 5
s 17952
= 19883 19884
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
all 19889
imp 19890 89
imp 474 19891
imp 1686 19892
imp 19882 19893
imp 4028 19894
all 19895
= 59 785
imp 19897 89
all 19898
imp 19899 89
imp 459 19900
imp 340 19901
all 19902
* 813 5
* 15833 1
s 19905
= 19904 19906
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
imp 474 19913
imp 470 19914
imp 19903 19915
imp 4083 19916
all 19917
all 19918
spec 495 127 2309
spec 19919 17 19920
spec 19896 17 19921
spec 19879 5 19922
mp 455 19923 2309
mp 466 19924 2309
mp 5750 19925 5797
mp 835 19926 2309
* 18057 17
s 19928
= 18085 19929
imp 19930 89
all 19931
imp 19932 89
imp 7465 19933
all 19934
imp 19935 89
all 19936
imp 19937 89
= 7 890
imp 19939 89
all 19940
imp 19941 89
* 16738 1
* 16769 17
s 19944
= 19943 19945
imp 19946 89
all 19947
imp 19948 89
imp 19942 19949
all 19950
imp 19951 89
all 19952
imp 19953 89
* 142 19929
+ 19955 17
* 18057 19956
s 19957
= 18085 19958
imp 19959 89
all 19960
imp 19961 89
imp 7465 19962
all 19963
* 17 17916
+ 19965 1
spec 19952 19966 2309
* 813 1
= 19968 5
imp 19969 89
all 19970
imp 19971 89
s 18160
* 17783 19973
* 127 19973
+ 19975 5
* 7944 19976
s 19977
= 1 19958
* 18057 1
s 19980
* 142 19981
+ 19982 1
* 18057 19983
s 19984
* 18059 19981
= 19985 19986
* 16769 1
s 19988
* 5 19989
+ 19990 1
* 16769 19991
s 19992
* 16769 5
s 19994
* 19995 19989
= 19993 19996
all 19997
spec 506 7944 2309
spec 19998 127 19999
spec 19987 5 20000
refl 19978
law 20002
subst 19979 19978 19974 20001 20003
imp 2790 89
* 18059 19929
= 18085 20006
imp 20007 89
all 20008
imp 20009 89
* 16769 270
s 20011
= 19968 20012
imp 20013 89
all 20014
imp 20015 89
* 20012 5
= 19968 20017
imp 20018 89
all 20019
imp 20020 89
imp 20016 20021
= 18009 17
imp 20023 89
all 20024
imp 20025 89
= 18009 69
imp 20027 89
all 20028
imp 20029 89
imp 20026 20030
all 20031
* 208 607
s 20033
spec 360 20034 2309
spec 20032 17783 20035
spec 20022 19973 20036
= 19943 20012
imp 20038 89
all 20039
imp 20040 89
imp 4045 20041
spec 20042 1 2309
spec 224 142 13250
spec 362 142 7178
mp 7465 20045 2309
mp 15970 20044 20046
mp 20005 20047 2309
mp 1951 20043 20048
mp 18089 20037 20049
mp 20010 2309 20050
intro 20051
* 16769 127
s 20053
* 20012 20054
= 19943 20055
imp 20056 89
all 20057
imp 20058 89
subst 1026 1 142 2309 2594
* 890 785
s 20061
* 20062 1
= 20063 5
imp 20064 89
all 20065
imp 20066 89
* 19973 17783
= 1 20006
* 18059 1
* 1 18059
= 20070 20071
spec 66 17783 2309
spec 20072 19973 20073
refl 19974
law 20075
subst 20069 19974 20068 20074 20076
* 15803 1
= 20078 19929
imp 20079 89
all 20080
imp 20081 89
= 20063 20054
imp 20083 89
all 20084
imp 20085 89
* 20054 5
= 20063 20087
imp 20088 89
all 20089
imp 20090 89
imp 20086 20091
* 6841 818
s 20093
* 20094 1
= 20095 17
imp 20096 89
all 20097
imp 20098 89
= 20095 69
imp 20100 89
all 20101
imp 20102 89
imp 20099 20103
all 20104
spec 360 15774 2309
spec 20105 19973 20106
spec 20092 17783 20107
* 15774 17
= 20109 19973
spec 20080 17 2309
mp 20110 20111 2309
intro 20112
mp 20082 20108 20113
subst 20067 20068 19974 20077 20114
subst 20059 142 1 20060 20115
mp 20010 2309 20116
intro 20117
mp 20005 20052 20118
intro 20119
dne 20120
subst 19972 19974 19978 20004 20121
intro 20122
gen 20123
mp 19964 19967 20124
intro 20125
mp 19954 2309 20126
intro 20127
gen 20128
mp 19864 2309 20129
intro 20130
dne 20131
mp 19938 2309 20132
intro 20133
gen 20134
mp 19867 19927 20135
intro 20136
dne 20137
mp 19860 2309 20138
intro 20139
gen 20140
mp 19809 19849 20141
intro 20142
dne 20143
intro 20144
intro 20145
gen 20146
mp 19823 19845 20147
mp 19812 19815 20148
intro 20149
intro 20150
gen 20151
gen 20152
mp 538 19805 20153
intro 20154
* 17 12498
+ 20156 5
* 127 20157
s 20158
= 20159 1
* 5 1332
* 1 20161
+ 3193 11876
+ 20162 20163
+ 51 20164
s 444
* 20166 12498
= 1 20167
= 20167 1
+ 51 11876
+ 51 3193
* 20170 20171
+ 51 18902
* 20173 12532
= 20174 1
+ 20162 11876
+ 20171 20176
* 5 18904
+ 20178 18902
+ 12532 20179
= 20180 1
+ 3193 20176
+ 51 20182
+ 9708 20179
+ 51 20184
= 20185 231
+ 20178 1
+ 9708 20187
+ 20178 9710
= 20188 20189
+ 12536 8
+ 5 12537
= 20191 20192
all 20193
spec 34 3193 2309
spec 20194 20162 20195
spec 20190 11876 20196
refl 20183
law 20198
subst 20186 20182 20164 20197 20199
+ 12532 1
+ 51 9710
= 20201 20202
spec 2431 3193 2432
spec 20203 20176 20204
subst 20181 20183 20165 20200 20205
* 51 20171
* 11876 20171
+ 20207 20208
* 51 12532
* 18902 12532
+ 20210 20211
= 20212 1
+ 20171 20208
+ 12532 20211
= 20215 20201
= 20211 1
+ 11876 20162
+ 18902 1
+ 1 18902
= 20219 20220
spec 15 11876 2309
spec 20221 20162 20222
* 11876 3193
+ 19207 20224
* 18902 51
* 18902 9708
+ 20226 20227
= 20228 1
+ 11876 20224
+ 18902 20227
= 20231 20219
= 20227 1
* 1 1332
* 5 20234
* 5 11919
* 17 20236
= 20237 1
* 64 1332
spec 19216 1332 19217
* 59 1332
* 69 11919
* 1 11919
= 20242 20243
refl 20241
law 20245
subst 20244 59 64 11881 20246
= 1 20242
* 163 1
* 127 59
= 20249 20250
all 20251
spec 86 5 2309
spec 20252 1 20253
spec 84 1332 20254
subst 20248 20241 20235 20255 20246
subst 20238 20241 20239 20247 20256
subst 20238 20239 20162 20240 20257
* 17 3193
* 5 20259
* 127 9708
* 17 20261
= 20262 70
= 20261 1
* 3193 17
* 9708 1
* 5 349
= 20266 20267
spec 85 17 18782
spec 20268 17 20269
* 70 17
* 163 127
= 20272 6069
refl 20271
law 20274
subst 20273 70 3193 6072 20275
= 1 20272
spec 19146 1 19147
spec 20251 17 20278
subst 20277 20271 20259 20279 20275
subst 20264 20271 20265 20276 20280
subst 20264 20265 20234 20270 20281
refl 20260
law 20283
subst 20263 20259 20234 20282 20284
* 17 349
= 19234 20286
spec 20252 17 20253
spec 20287 3193 20288
subst 20233 20260 20235 20285 20289
subst 20233 20235 20162 20258 20290
refl 20230
law 20292
subst 20232 20224 20162 20291 20293
+ 1 20227
= 20228 20295
spec 53 11876 2309
refl 20225
law 20298
subst 20296 19207 11876 20297 20299
subst 20229 20230 20218 20294 20300
* 18902 231
+ 20226 19234
= 20302 20303
* 18924 8
* 18924 5
+ 20306 19142
= 20305 20307
all 20308
spec 74 11876 2309
spec 20309 51 20310
spec 20304 3193 20311
subst 20217 20225 20218 20301 20312
subst 20217 20218 20176 20223 20313
refl 20214
law 20315
subst 20216 20208 20176 20314 20316
+ 1 20211
= 20212 20318
= 20210 1
* 51 3193
+ 1224 20321
* 51 9708
+ 1224 20323
= 20324 1
+ 51 20321
+ 51 20323
= 20327 231
spec 56 3193 2309
refl 20326
law 20330
subst 20328 20321 3193 20329 20331
+ 1 20323
= 20324 20333
refl 20322
law 20335
subst 20334 1224 51 3065 20336
subst 20325 20326 20171 20332 20337
spec 3072 3193 3078
subst 20320 20322 20171 20338 20339
refl 20209
law 20341
subst 20319 20207 20171 20340 20342
subst 20213 20214 20177 20317 20343
* 20173 1
+ 55 19234
= 20345 20346
spec 3096 11876 3097
spec 20347 20171 20348
subst 20175 20209 20177 20344 20349
subst 20175 20177 20165 20206 20350
* 20170 497
* 20173 12498
= 20353 20345
= 12498 1
+ 3193 51
+ 1 9708
= 9710 20357
spec 15 3193 2309
spec 20358 51 20359
s 3193
= 1 12535
= 12535 1
+ 3193 0
s 20364
= 12554 208
add0 3193
law 20367
refl 20365
law 20369
subst 20366 20364 3193 20368 20370
addS 3193 0
law 20372
subst 20363 20365 20361 20371 20373
refl 20356
law 20375
subst 20362 20356 20361 20374 20376
= 12498 208
refl 497
law 20379
subst 20378 70 3193 6072 20380
subst 20355 20361 20356 20377 20381
subst 20355 20356 20171 20360 20382
refl 20352
law 20384
subst 20354 497 20171 20383 20385
* 1 12498
= 20167 20387
= 20166 1
+ 11876 51
spec 20221 51 20222
s 11876
+ 18902 51
= 1 20393
= 20393 1
+ 11876 0
s 20396
+ 18902 0
s 20398
= 20399 208
add0 11876
law 20401
refl 20397
law 20403
subst 20400 20396 11876 20402 20404
addS 11876 0
law 20406
subst 20395 20397 20392 20405 20407
refl 20390
law 20409
subst 20394 20390 20392 20408 20410
= 20166 208
spec 6070 5 6071
refl 502
law 20414
subst 20412 69 11876 20413 20415
subst 20389 20392 20390 20411 20416
subst 20389 20390 20170 20391 20417
refl 503
law 20419
subst 20388 502 20170 20418 20420
subst 20169 20352 20172 20386 20421
subst 20169 20172 20165 20351 20422
subst 20168 503 20165 20423 20420
+ 20164 51
+ 9708 18902
+ 20178 20426
+ 20427 51
= 20428 1
+ 51 20163
+ 20162 20430
+ 20178 231
+ 51 20187
= 20432 20433
* 17 18926
+ 20435 8
+ 20435 1
+ 5 20437
= 20436 20438
all 20439
spec 34 20162 2309
spec 20440 51 20441
spec 20434 20163 20442
+ 20163 51
+ 20162 20444
+ 20426 51
+ 20178 20446
= 20447 20187
= 20446 1
+ 3193 20170
+ 9708 231
= 20451 20202
spec 20194 51 20195
spec 20452 11876 20453
+ 3193 20390
+ 9708 20393
= 20456 9710
refl 20455
law 20458
subst 20457 20390 20170 20391 20459
+ 20426 1
+ 9708 20219
= 20461 20462
+ 12536 5
+ 20464 1
= 20465 20191
all 20466
spec 23 3193 2309
spec 20467 11876 20468
spec 20463 51 20469
subst 20449 20455 20450 20460 20470
subst 20449 20450 20430 20454 20471
refl 20445
law 20473
subst 20448 20444 20430 20472 20474
+ 20427 1
+ 20178 20461
= 20476 20477
+ 20435 5
+ 20479 1
= 20480 20436
all 20481
spec 23 20162 2309
spec 20482 20163 20483
spec 20478 51 20484
subst 20429 20445 20431 20475 20485
subst 20429 20431 20165 20443 20486
s 20164
= 1 20428
+ 20164 0
s 20490
+ 20427 0
s 20492
= 20493 208
add0 20164
law 20495
refl 20491
law 20497
subst 20494 20490 20164 20496 20498
addS 20164 0
law 20500
subst 20429 20491 20488 20499 20501
refl 20425
law 20503
subst 20489 20425 20488 20502 20504
= 20159 208
= 20158 1
* 1 11876
+ 20508 5
+ 1 20509
* 17 20510
* 5 18902
+ 20512 17
+ 5 20513
* 127 20514
= 20515 1
* 17 20509
+ 70 20517
* 127 20513
+ 163 20519
= 20520 1
+ 3193 20517
+ 9708 20519
= 20523 9710
= 20519 1
* 17 20508
+ 20526 69
* 127 20512
+ 20528 444
= 20529 1
+ 20162 69
+ 20178 444
= 20532 20187
refl 20531
law 20534
subst 20533 69 11876 20413 20535
+ 1 444
= 20529 20537
= 20528 1
* 17 11876
* 1 20540
* 5 19580
= 20542 59
= 19580 1
* 11876 17
spec 20287 17 20288
* 69 17
= 19586 6069
refl 20547
law 20549
subst 20548 69 11876 20413 20550
= 1 19586
* 444 1
* 127 70
= 20553 20554
spec 19146 5 19147
spec 20555 17 20556
subst 20552 20547 20540 20557 20550
subst 20544 20547 20545 20551 20558
subst 20544 20545 20161 20546 20559
refl 20541
law 20561
subst 20543 20540 20161 20560 20562
* 3193 11876
spec 20268 11876 20269
* 70 11876
* 163 18902
= 20567 18903
refl 20566
law 20569
subst 20568 70 3193 6072 20570
= 1 20567
spec 20251 11876 20278
subst 20572 20566 20526 20573 20570
subst 20539 20566 20564 20571 20574
subst 20539 20564 20541 20565 20575
subst 20539 20541 20162 20563 20576
refl 20527
law 20578
subst 20538 20526 20162 20577 20579
subst 20530 20531 20176 20536 20580
+ 20512 1
* 127 20582
+ 20528 349
= 20583 20584
spec 19115 20508 19116
spec 20585 5 20586
subst 20525 20527 20176 20581 20587
refl 20522
law 20589
subst 20524 20517 20176 20588 20590
+ 1 20519
= 20520 20592
refl 20518
law 20594
subst 20593 70 3193 6072 20595
subst 20521 20522 20182 20591 20596
spec 19115 1 19116
spec 18343 20509 20598
subst 20516 20518 20182 20597 20599
subst 20516 20182 20164 20197 20600
= 20158 349
= 20157 1
+ 20509 1
+ 20513 5
= 20605 1
+ 20508 13
+ 20512 8
+ 5 20582
= 20608 20609
* 17 18924
+ 20611 8
+ 20611 1
+ 5 20613
= 20612 20614
all 20615
spec 34 20508 2309
spec 20616 1 20617
spec 20610 5 20618
+ 20508 8
+ 20512 18
= 20621 20582
refl 20620
law 20623
subst 20622 8 13 7117 20624
+ 20513 1
+ 20512 25
= 20626 20627
+ 20611 5
+ 20629 1
= 20630 20612
all 20631
spec 23 20508 2309
spec 20632 5 20633
spec 20628 1 20634
subst 20606 20620 20607 20625 20635
subst 20606 20607 20510 20619 20636
= 20157 13
= 20156 1
* 5 20171
* 17 12532
= 20641 1
+ 5 20508
spec 2400 20508 2401
* 5 3193
+ 9804 20645
* 17 9708
+ 18330 20647
= 20648 1
+ 5 20645
+ 17 20647
= 20651 25
= 20647 1
* 64 17
spec 19216 17 19217
* 59 17
* 69 127
= 20657 6069
refl 20656
law 20659
subst 20658 59 64 11881 20660
= 1 20657
spec 84 17 20254
subst 20662 20656 20645 20663 20660
subst 20653 20656 20654 20661 20664
subst 20653 20654 20508 20655 20665
refl 20650
law 20667
subst 20652 20645 20508 20666 20668
+ 1 20647
= 20648 20670
refl 20646
law 20672
subst 20671 9804 5 11905 20673
subst 20649 20650 20643 20669 20674
spec 18359 3193 18360
subst 20642 20646 20643 20675 20676
subst 20642 20643 20509 20644 20677
= 20156 70
refl 498
law 20680
subst 20679 497 20171 20383 20681
subst 20639 20640 20509 20678 20682
refl 499
law 20684
subst 20638 498 20509 20683 20685
subst 20603 20604 20510 20637 20686
refl 500
law 20688
subst 20602 499 20510 20687 20689
subst 20507 20511 20164 20601 20690
refl 501
law 20692
subst 20506 500 20164 20691 20693
subst 20160 20488 20425 20505 20694
subst 20160 20425 20165 20487 20695
subst 20160 20165 503 20424 20696
gen 20697
gen 20698
gen 20699
mp 507 20155 20700
intro 20701
* 13765 5
* 15774 1
s 20704
= 20703 20705
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
= 58 270
imp 20713 89
all 20714
spec 16491 208 2309
spec 335 1 2309
mp 335 20716 20717
spec 5600 127 5605
+ 208 5
= 20720 17
spec 516 5 2309
+ 6 17
= 20723 1
+ 51 13
+ 183 5
= 1 20726
= 20726 1
+ 2480 5
= 20729 1
+ 51 18
= 20731 231
refl 2429
law 20733
subst 20732 8 13 7117 20734
spec 2484 1 2485
subst 20730 2429 20725 20735 20736
= 20726 13
refl 7
law 20739
subst 20738 6 2379 2515 20740
subst 20728 2428 20725 20737 20741
subst 20727 7 20725 20742 20740
+ 231 5
spec 2430 5 13000
= 20723 42
refl 20720
law 20747
subst 20746 208 231 12396 20748
subst 20724 20744 20725 20745 20749
subst 20724 20725 7 20743 20750
subst 20724 7 17 2309 20751
mp 20721 20722 20752
intro 20753
mp 518 20719 20754
mp 11990 20755 2309
mp 1791 20718 20756
* 16625 5
s 20078
= 20758 20759
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
* 13765 1
* 13764 13764
* 13764 20768
s 20769
= 20767 20770
imp 20771 89
all 20772
= 231 13764
imp 20774 89
all 20775
imp 20776 89
spec 442 475 2309
spec 10778 270 10779
mp 3776 20779 10781
mp 4028 20780 2309
mp 20777 20778 20781
* 658 785
s 20783
* 20784 5
s 20063
= 20785 20786
imp 20787 89
all 20788
imp 20789 89
imp 20790 89
all 20791
imp 20792 89
* 656 16624
* 12242 20794
+ 20795 5
* 16625 20796
= 20797 20759
imp 20798 89
all 20799
imp 20800 89
* 394 13764
* 6780 20802
+ 20803 1
spec 20791 20804 2309
* 13765 20804
* 15774 20803
s 20807
= 20806 20808
spec 20799 20803 2309
= 20797 1
* 13765 20803
+ 20812 20767
* 16625 20795
+ 20814 20758
= 20815 1
+ 20812 20770
* 16624 16624
* 16624 20818
s 20819
+ 20814 20820
= 20821 1
* 608 20803
s 20823
+ 20812 20824
* 7992 20795
s 20826
+ 20814 20827
= 20828 1
+ 13765 608
* 20830 20803
s 20831
+ 16625 7992
* 20833 20795
s 20834
* 1 20795
s 20836
= 20835 20837
= 1 15803
= 15803 1
+ 394 183
* 20841 607
s 20842
+ 656 394
* 20844 614
s 20845
= 20846 1
+ 13764 608
s 20848
= 1 20833
+ 16625 1
+ 16624 1
s 20852
= 20851 20853
spec 11 13764 2309
spec 20854 608 20855
refl 20830
law 20857
subst 20850 20830 20849 20856 20858
= 20846 208
* 20844 1
+ 666 399
= 20861 20862
+ 658 5
* 20864 1
+ 10114 59
= 20865 20866
all 20867
spec 80 394 2309
spec 20868 183 20869
spec 20863 607 20870
refl 20843
law 20872
subst 20860 20842 20848 20871 20873
subst 20847 20849 20830 20859 20874
s 5101
= 15803 20876
+ 394 17
s 20878
= 1 20844
addS 394 17
law 20881
refl 20841
law 20883
subst 20880 20841 20879 20882 20884
= 658 208
+ 656 127
= 1 20887
refl 20878
law 20889
subst 20888 20878 142 2309 20890
refl 656
law 20892
subst 20886 142 20878 20891 20893
subst 18487 20879 20841 20885 20894
refl 15774
law 20896
subst 20877 656 20841 20895 20897
subst 20840 20843 20830 20875 20898
subst 20839 15774 20830 20899 20897
refl 20832
law 20901
subst 20838 20830 15774 20900 20902
+ 20812 20823
s 20904
+ 20814 20826
s 20906
= 20907 208
= 1 20834
* 20833 1
* 16625 1
* 7992 1
+ 20911 20912
= 20910 20913
+ 20784 5
* 20915 1
* 20784 1
+ 20917 59
= 20916 20918
all 20919
spec 80 13765 2309
spec 20920 608 20921
spec 20914 20803 20922
refl 20831
law 20924
subst 20909 20831 20904 20923 20925
refl 20905
law 20927
subst 20908 20904 20831 20926 20928
addS 20812 20823
law 20930
subst 20829 20905 20832 20929 20931
subst 20829 20832 20808 20903 20932
+ 20814 208
= 20821 20934
= 1 20826
= 20826 1
* 183 6780
* 607 20802
* 20938 20939
* 614 20794
* 1 20941
= 20942 20819
* 394 12242
= 1 20944
= 20944 1
* 394 1069
* 656 12233
= 20948 666
refl 20947
law 20950
subst 20949 1069 607 2309 20951
+ 20512 9708
+ 11876 20953
+ 5 20954
= 1 20948
= 20948 1
+ 5 11876
* 9610 20958
* 9754 18906
= 20960 1
+ 20958 20953
+ 18906 1
+ 17 20219
= 20963 20964
spec 3137 11876 3138
spec 20965 20953 20966
* 51 20958
* 127 20958
+ 20968 20969
* 51 18906
* 142 18906
+ 20971 20972
= 20973 1
+ 20958 20969
+ 18906 20972
= 20976 20963
= 20972 1
+ 9708 20512
spec 12539 20512 12540
* 127 11876
+ 163 20981
* 142 18902
+ 161 20983
= 20984 1
+ 9708 20981
+ 12536 20983
= 20987 12537
= 20983 1
* 5 444
* 17 1942
= 20991 70
refl 20990
law 20993
subst 20992 444 18902 19286 20994
* 9708 17
* 12536 1
* 17 1916
= 20997 20998
spec 20252 127 20253
spec 20999 17 21000
* 163 17
* 161 127
= 21003 6069
refl 21002
law 21005
subst 21004 163 9708 12543 21006
= 1 21003
* 161 1
* 142 70
= 21009 21010
spec 19596 5 19597
spec 21011 17 21012
subst 21008 21002 20981 21013 21006
subst 20989 21002 20996 21007 21014
subst 20989 20996 20990 21001 21015
subst 20989 20990 20512 20995 21016
refl 20986
law 21018
subst 20988 20981 20512 21017 21019
+ 1 20983
= 20984 21021
refl 20982
law 21023
subst 21022 163 9708 12543 21024
subst 20985 20986 20979 21020 21025
* 142 25
+ 161 1916
= 21027 21028
* 270 8
+ 1996 1999
= 21030 21031
all 21032
spec 74 127 2309
spec 21033 5 21034
spec 21029 11876 21035
subst 20978 20982 20979 21026 21036
subst 20978 20979 20953 20980 21037
refl 20975
law 21039
subst 20977 20969 20953 21038 21040
+ 1 20972
= 20973 21042
= 20971 1
* 51 11876
+ 232 21045
+ 3053 19666
= 21047 1
+ 5 21045
+ 17 19666
= 21050 25
spec 56 11876 2309
refl 21049
law 21053
subst 21051 21045 11876 21052 21054
+ 1 19666
= 21047 21056
refl 21046
law 21058
subst 21057 232 5 3059 21059
subst 21048 21049 20958 21055 21060
spec 19686 11876 19687
subst 21044 21046 20958 21061 21062
refl 20970
law 21064
subst 21043 20968 20958 21063 21065
subst 20974 20975 20962 21041 21066
spec 12700 20958 12701
subst 20961 20970 20962 21067 21068
subst 20961 20962 20955 20967 21069
* 9610 1069
* 9754 12233
= 21072 12698
= 12233 1
* 2480 5
* 9610 17
= 21076 1
+ 232 69
+ 3053 444
= 21079 1
+ 5 69
+ 17 444
= 21082 25
refl 21081
law 21084
subst 21083 69 11876 20413 21085
= 21079 20537
refl 21078
law 21088
subst 21087 232 5 3059 21089
subst 21080 21081 20958 21086 21090
= 19760 19763
spec 3096 17 3097
spec 21092 5 21093
subst 21077 21078 20958 21091 21094
= 12233 3193
= 394 1
spec 5180 51 5181
= 1 9613
= 9613 1
= 12708 208
refl 2502
law 21102
subst 21101 2501 17 4963 21103
addS 17 0
law 21105
subst 21100 2502 183 21104 21106
refl 2397
law 21108
subst 21099 2397 183 21107 21109
subst 21097 2397 2480 21098 21110
refl 1069
law 21112
subst 21096 183 2480 21111 21113
subst 21074 21075 20958 21095 21114
refl 21071
law 21116
subst 21073 1069 20958 21115 21117
* 1 12233
= 20948 21119
subst 21120 394 9610 12720 20951
subst 20957 21071 20959 21118 21121
subst 20957 20959 20955 21070 21122
subst 20956 20947 20955 21123 20951
* 2480 12677
+ 17 12536
* 9610 21126
= 21127 1
+ 11876 20512
+ 12677 21129
+ 18902 20611
+ 21126 21131
= 21132 1
+ 9708 21129
+ 5 21134
+ 12536 21131
+ 17 21136
= 21137 25
= 21136 1
+ 11876 20979
+ 12536 20611
+ 18902 21141
= 21142 20219
refl 21140
law 21144
subst 21143 20979 20953 20980 21145
+ 12536 20219
+ 18902 12537
= 21147 21148
+ 19029 8
+ 19029 1
+ 5 21151
= 21150 21152
all 21153
spec 34 9708 2309
spec 21154 11876 21155
spec 21149 20512 21156
subst 21139 21140 20954 21146 21157
refl 21135
law 21159
subst 21138 21134 20954 21158 21160
+ 21126 1
+ 17 12537
= 21162 21163
spec 3137 9708 3138
spec 21164 21129 21165
subst 21133 21135 20955 21161 21166
* 51 12677
* 17 12677
+ 21168 21169
* 51 21126
* 127 21126
+ 21171 21172
= 21173 1
+ 12677 21169
+ 21126 21172
= 21176 21162
= 21172 1
+ 69 20647
* 127 12536
+ 444 21180
= 21181 1
+ 11876 20647
+ 18902 21180
= 21184 20219
= 21180 1
* 11876 127
spec 20287 127 20288
* 444 142
= 21189 7057
refl 20657
law 21191
subst 21190 69 11876 20413 21192
= 1 21189
spec 20555 127 20556
subst 21194 20657 20647 21195 21192
subst 21186 20657 21187 21193 21196
subst 21186 21187 20512 21188 21197
refl 21183
law 21199
subst 21185 20647 20512 21198 21200
+ 1 21180
= 21181 21202
refl 21179
law 21204
subst 21203 69 11876 20413 21205
subst 21182 21183 21129 21201 21206
* 127 25
+ 444 349
= 21208 21209
spec 19115 5 19116
spec 21210 9708 21211
subst 21178 21179 21129 21207 21212
refl 21175
law 21214
subst 21177 21169 21129 21213 21215
+ 1 21172
= 21173 21217
= 21171 1
+ 232 20323
* 51 12536
+ 3053 21221
= 21222 1
+ 5 20323
+ 17 21221
= 21225 25
spec 56 9708 2309
refl 21224
law 21228
subst 21226 20323 9708 21227 21229
+ 1 21221
= 21222 21231
refl 21220
law 21233
subst 21232 232 5 3059 21234
subst 21223 21224 12677 21230 21235
spec 19686 9708 19687
subst 21219 21220 12677 21236 21237
refl 21170
law 21239
subst 21218 21168 12677 21238 21240
subst 21174 21175 21130 21216 21241
spec 21092 12677 21093
subst 21128 21170 21130 21242 21243
subst 21128 21130 20955 21167 21244
* 2480 6780
* 9610 12242
= 21247 19760
refl 21246
law 21249
subst 21248 6780 12677 12724 21250
* 1 12242
= 20944 21252
refl 20938
law 21254
subst 21253 183 2480 21111 21255
subst 20946 21246 21125 21251 21256
subst 20946 21125 20955 21245 21257
subst 20946 20955 20947 21124 21258
subst 20946 20947 13764 20952 21259
subst 20945 20938 13764 21260 21255
* 16624 1
= 21262 20819
= 1 20941
= 20941 1
* 607 394
* 21266 13764
* 614 656
* 21268 16624
* 1 16624
= 21269 21270
= 4060 5101
spec 66 607 2309
spec 21272 394 21273
refl 21267
law 21275
subst 21271 21266 13764 21274 21276
= 1 21269
* 21268 1
* 614 666
= 21279 21280
* 4113 1
* 785 59
= 21282 21283
all 21284
spec 86 607 2309
spec 21285 394 21286
spec 21281 13764 21287
subst 21278 21267 20939 21288 21276
subst 21265 21267 20768 21277 21289
refl 20939
law 21291
subst 21264 20939 20768 21290 21292
refl 20769
law 21294
subst 21263 20768 20939 21293 21295
subst 20943 13764 20938 21261 21296
* 12242 1
* 7992 21298
* 20944 4060
= 21299 21300
* 15758 59
* 663 4115
= 21302 21303
all 21304
* 8057 59
* 1450 70
= 21306 21307
all 21308
all 21309
spec 450 183 2309
spec 21310 607 21311
spec 21305 6780 21312
spec 21301 20802 21313
subst 20937 20940 20769 21297 21314
refl 20823
law 21316
subst 20936 20823 20769 21315 21317
refl 20817
law 21319
subst 20935 20769 20823 21318 21320
subst 20822 20825 20808 20933 21321
+ 20814 1
= 20815 21323
refl 20813
law 21325
subst 21324 20767 20770 2309 21326
subst 20816 20817 20808 21322 21327
+ 20795 1
* 16625 21329
+ 20814 20911
= 21330 21331
* 20784 8
+ 20785 20917
= 21333 21334
all 21335
spec 74 13765 2309
spec 21336 20803 21337
spec 21332 1 21338
subst 20811 20813 20808 21328 21339
mp 20809 20810 21340
intro 21341
mp 20801 20805 21342
intro 21343
mp 20793 2309 21344
intro 21345
gen 21346
mp 20773 20782 21347
intro 21348
dne 21349
mp 20766 2309 21350
intro 21351
gen 21352
mp 20715 20757 21353
intro 21354
dne 21355
mp 20712 2309 21356
intro 21357
gen 21358
mp 473 2309 21359
intro 21360
dne 21361
intro 21362
intro 21363
intro 21364
intro 21365
gen 21366
gen 21367
gen 21368
gen 21369
mp 496 20702 21370
intro 21371
* 1942 69
= 21373 1
* 127 83
* 127 69
* 142 21376
= 21377 1
* 127 19215
* 161 163
= 1 21380
spec 21011 70 21012
refl 446
law 21383
subst 21381 446 21379 21382 21384
= 21377 1916
= 21376 1
* 17 163
= 1 21388
= 21388 1
= 21388 70
refl 19215
law 21392
subst 21391 70 3193 6072 21393
subst 21390 20645 20508 20666 21394
subst 21389 19215 20508 21395 21393
* 17 64
= 20981 1
* 1 69
= 20990 59
refl 21399
law 21401
subst 21400 69 11876 20413 21402
* 3193 5
spec 20268 5 20269
* 70 5
= 21002 3193
refl 21406
law 21408
subst 21407 70 3193 6072 21409
= 1 21002
spec 20251 5 20278
subst 21411 21406 21397 21412 21409
subst 21398 21406 21404 21410 21413
subst 21398 21404 21399 21405 21414
subst 21398 21399 20508 21403 21415
= 21376 349
refl 83
law 21418
subst 21417 59 64 11881 21419
subst 21387 21397 20508 21416 21420
subst 21387 20508 19215 21396 21421
refl 21375
law 21423
subst 21386 83 19215 21422 21424
subst 21378 21379 446 21385 21425
spec 19595 59 19598
subst 21374 21375 446 21426 21427
gen 21428
gen 21429
gen 21430
gen 21431
mp 451 21372 21432
intro 21433
* 17 1332
s 21435
= 1477 21436
imp 21437 89
all 21438
imp 21439 89
s 59
* 6 21441
= 21442 437
spec 21438 21441 2309
s 64
* 208 21445
* 1 11710
s 21447
= 21446 21448
* 6 5
s 21450
* 12894 21451
= 21452 1
+ 11710 21447
+ 11710 21454
+ 11710 21455
+ 1 21456
+ 1 21457
+ 1 21458
+ 51 21459
+ 51 21460
* 208 12193
s 21462
* 6 1238
s 21464
= 1 21465
= 21465 1
+ 21460 51
+ 435 436
+ 435 21469
+ 435 21470
+ 5 21471
+ 5 21472
+ 5 21473
+ 51 21474
+ 21475 51
= 21476 1
+ 21459 51
+ 51 21478
+ 21474 51
+ 51 21480
= 21481 231
= 21480 1
+ 51 21458
+ 1 21484
spec 19716 21458 19718
+ 21458 51
+ 1 21487
+ 21473 51
+ 5 21489
= 21490 8
= 21489 1
+ 51 21457
+ 1 21493
spec 19716 21457 19718
+ 21457 51
+ 1 21496
+ 21472 51
+ 5 21498
= 21499 8
= 21498 1
+ 51 21456
+ 1 21502
spec 19716 21456 19718
+ 21456 51
+ 1 21505
+ 21471 51
+ 5 21507
= 21508 8
= 21507 1
+ 51 21455
+ 11710 21511
+ 435 231
= 21513 13098
spec 13089 51 13090
spec 21514 21455 21515
+ 21455 51
+ 11710 21517
+ 21470 51
+ 435 21519
= 21520 1244
= 21519 1
+ 51 21454
+ 11710 21523
spec 21514 21454 21515
+ 21454 51
+ 11710 21526
+ 21469 51
+ 435 21528
= 21529 1244
= 21528 1
+ 51 21447
+ 11710 21532
spec 21514 21447 21515
+ 21447 51
+ 11710 21535
+ 436 51
+ 435 21537
= 21538 1244
+ 436 1
+ 1 436
= 21540 21541
spec 15 21447 2309
spec 21542 51 21543
refl 21536
law 21545
subst 21539 21535 21532 21544 21546
+ 21469 1
+ 435 21540
= 21548 21549
+ 1332 5
+ 21551 1
= 21552 13086
all 21553
spec 23 11710 2309
spec 21554 21447 21555
spec 21550 51 21556
subst 21531 21536 21533 21547 21557
subst 21531 21533 21523 21534 21558
refl 21527
law 21560
subst 21530 21526 21523 21559 21561
+ 21470 1
+ 435 21548
= 21563 21564
spec 21554 21454 21555
spec 21565 51 21566
subst 21522 21527 21524 21562 21567
subst 21522 21524 21511 21525 21568
refl 21518
law 21570
subst 21521 21517 21511 21569 21571
+ 21471 1
+ 435 21563
= 21573 21574
spec 21554 21455 21555
spec 21575 51 21576
subst 21510 21518 21512 21572 21577
subst 21510 21512 21502 21516 21578
refl 21506
law 21580
subst 21509 21505 21502 21579 21581
+ 21472 1
+ 5 21573
= 21583 21584
spec 22 21456 18278
spec 21585 51 21586
subst 21501 21506 21503 21582 21587
subst 21501 21503 21493 21504 21588
refl 21497
law 21590
subst 21500 21496 21493 21589 21591
+ 21473 1
+ 5 21583
= 21593 21594
spec 22 21457 18278
spec 21595 51 21596
subst 21492 21497 21494 21592 21597
subst 21492 21494 21484 21495 21598
refl 21488
law 21600
subst 21491 21487 21484 21599 21601
+ 21474 1
+ 5 21593
= 21603 21604
spec 22 21458 18278
spec 21605 51 21606
subst 21483 21488 21485 21602 21607
subst 21483 21485 21460 21486 21608
refl 21479
law 21610
subst 21482 21478 21460 21609 21611
+ 21475 1
+ 51 21603
= 21613 21614
spec 2431 21459 2432
spec 21615 51 21616
subst 21477 21479 21461 21612 21617
s 21460
= 1 21476
+ 21460 0
s 21621
+ 21475 0
s 21623
= 21624 208
add0 21460
law 21626
refl 21622
law 21628
subst 21625 21621 21460 21627 21629
addS 21460 0
law 21631
subst 21477 21622 21619 21630 21632
refl 21468
law 21634
subst 21620 21468 21619 21633 21635
= 21465 208
= 21464 1
* 231 12994
+ 5 435
+ 5 21640
+ 51 21641
* 2379 21642
= 21643 1
+ 1 21455
+ 12994 21645
+ 5 21470
+ 21642 21647
= 21648 1
+ 12993 21645
+ 51 21650
+ 21641 21647
+ 51 21652
= 21653 231
= 21652 1
+ 12992 21645
+ 1 21656
+ 21640 21647
+ 5 21658
= 21659 8
= 21658 1
+ 11710 21645
+ 1 21662
+ 435 21647
+ 5 21664
= 21665 8
spec 13085 21455 13091
refl 21663
law 21668
subst 21666 21662 21457 21667 21669
+ 21640 1
= 21671 13084
spec 22 11710 18278
spec 21672 21645 21673
subst 21661 21663 21458 21670 21674
refl 21657
law 21676
subst 21660 21656 21458 21675 21677
+ 21641 1
+ 5 21671
= 21679 21680
spec 22 12992 18278
spec 21681 21645 21682
subst 21655 21657 21459 21678 21683
refl 21651
law 21685
subst 21654 21650 21459 21684 21686
+ 21642 1
+ 51 21679
= 21688 21689
spec 2431 12993 2432
spec 21690 21645 21691
subst 21649 21651 21460 21687 21692
* 51 12994
* 1 12994
+ 21694 21695
* 51 21642
* 5 21642
+ 21697 21698
= 21699 1
+ 12994 21695
+ 21642 21698
= 21702 21688
= 21698 1
* 1 12993
+ 52 21705
* 5 21641
+ 9804 21707
= 21708 1
+ 1 21705
+ 5 21707
= 21711 8
= 21707 1
* 1 12992
+ 11710 21714
* 5 21640
+ 435 21716
= 21717 1244
* 5 8
+ 435 59
= 21719 21720
spec 73 1 9814
spec 21721 11710 21722
refl 21715
law 21724
subst 21718 21714 21454 21723 21725
spec 21721 12992 21722
subst 21713 21715 21455 21726 21727
refl 21710
law 21729
subst 21712 21705 21455 21728 21730
+ 1 21707
= 21708 21732
refl 21706
law 21734
subst 21733 52 1 9822 21735
subst 21709 21710 21645 21731 21736
spec 9829 12993 9830
subst 21704 21706 21645 21737 21738
refl 21701
law 21740
subst 21703 21695 21645 21739 21741
+ 1 21698
= 21699 21743
= 21697 1
* 51 12993
+ 1224 21746
* 51 21641
+ 1224 21748
= 21749 1
+ 51 21746
+ 51 21748
= 21752 231
= 21748 1
* 51 12992
+ 55 21755
* 51 21640
+ 232 21757
= 21758 1
+ 1 21755
+ 5 21757
= 21761 8
= 21757 1
* 51 11710
+ 55 21764
* 51 435
+ 232 21766
= 21767 1
+ 1 21764
+ 5 21766
= 21770 8
spec 56 11710 2309
refl 21769
law 21773
subst 21771 21764 11710 21772 21774
+ 1 21766
= 21767 21776
refl 21765
law 21778
subst 21777 55 1 7133 21779
subst 21768 21769 12992 21775 21780
spec 3076 1 3077
spec 3075 11710 21782
subst 21763 21765 12992 21781 21783
refl 21760
law 21785
subst 21762 21755 12992 21784 21786
+ 1 21757
= 21758 21788
refl 21756
law 21790
subst 21789 55 1 7133 21791
subst 21759 21760 12993 21787 21792
spec 3075 12992 21782
subst 21754 21756 12993 21793 21794
refl 21751
law 21796
subst 21753 21746 12993 21795 21797
+ 1 21748
= 21749 21799
refl 21747
law 21801
subst 21800 1224 51 3065 21802
subst 21750 21751 12994 21798 21803
spec 3072 12993 3078
subst 21745 21747 12994 21804 21805
refl 21696
law 21807
subst 21744 21694 12994 21806 21808
subst 21700 21701 21646 21742 21809
spec 3095 12994 13043
subst 21644 21696 21646 21810 21811
subst 21644 21646 21460 21693 21812
* 231 12193
* 2379 1238
= 21815 3093
refl 21814
law 21817
subst 21816 12193 12994 13059 21818
* 1 1238
= 21464 21820
refl 21462
law 21822
subst 21821 208 231 12396 21823
subst 21638 21814 21639 21819 21824
subst 21638 21639 21460 21813 21825
refl 21463
law 21827
subst 21637 21462 21460 21826 21828
subst 21467 21619 21468 21636 21829
subst 21467 21468 21461 21618 21830
subst 21466 21463 21461 21831 21828
+ 51 12992
* 2426 21833
+ 51 21640
* 2380 21835
= 21836 1
+ 1 21645
+ 51 21838
+ 21833 21839
+ 5 21647
+ 51 21841
+ 21835 21842
= 21843 1
+ 12992 21839
+ 51 21845
+ 21640 21842
+ 51 21847
= 21848 231
= 21847 1
+ 11710 21839
+ 1 21851
+ 435 21842
+ 5 21853
= 21854 8
= 21853 1
+ 11710 21838
+ 51 21857
+ 435 21841
+ 51 21859
= 21860 231
= 21859 1
spec 13085 21645 13091
subst 21862 21663 21458 21670 21863
refl 21858
law 21865
subst 21861 21857 21458 21864 21866
spec 21514 21838 21515
subst 21856 21858 21484 21867 21868
refl 21852
law 21870
subst 21855 21851 21484 21869 21871
spec 21672 21839 21673
subst 21850 21852 21485 21872 21873
subst 21850 21485 21460 21486 21874
refl 21846
law 21876
subst 21849 21845 21460 21875 21877
+ 21835 1
+ 51 21671
= 21879 21880
spec 2431 12992 2432
spec 21881 21839 21882
subst 21844 21846 21461 21878 21883
* 51 21833
* 231 21833
+ 21885 21886
* 51 21835
* 2379 21835
+ 21888 21889
= 21890 1
+ 21833 21886
+ 21835 21889
= 21893 21879
= 21889 1
+ 1 21454
+ 21833 21896
+ 5 21469
+ 21835 21898
= 21899 1
+ 12992 21896
+ 51 21901
+ 21640 21898
+ 51 21903
= 21904 231
= 21903 1
+ 11710 21896
+ 1 21907
+ 435 21898
+ 5 21909
= 21910 8
spec 13085 21454 13091
refl 21908
law 21913
subst 21911 21907 21645 21912 21914
spec 21672 21896 21673
subst 21906 21908 21838 21915 21916
refl 21902
law 21918
subst 21905 21901 21838 21917 21919
spec 21881 21896 21882
subst 21900 21902 21839 21920 21921
* 1 21833
+ 21885 21923
* 5 21835
+ 21888 21925
= 21926 1
+ 21833 21923
+ 21835 21925
= 21929 21879
= 21925 1
+ 52 21714
+ 9804 21716
= 21933 1
+ 1 21714
+ 5 21716
= 21936 8
refl 21935
law 21938
subst 21937 21714 21454 21723 21939
+ 1 21716
= 21933 21941
refl 21932
law 21943
subst 21942 52 1 9822 21944
subst 21934 21935 21896 21940 21945
spec 9829 12992 9830
subst 21931 21932 21896 21946 21947
refl 21928
law 21949
subst 21930 21923 21896 21948 21950
+ 1 21925
= 21926 21952
= 21888 1
+ 1224 21755
+ 1224 21757
= 21956 1
+ 51 21755
+ 51 21757
= 21959 231
refl 21958
law 21961
subst 21960 21755 12992 21784 21962
= 21956 21788
refl 21955
law 21965
subst 21964 1224 51 3065 21966
subst 21957 21958 21833 21963 21967
spec 3072 12992 3078
subst 21954 21955 21833 21968 21969
refl 21924
law 21971
subst 21953 21885 21833 21970 21972
subst 21927 21928 21897 21951 21973
spec 3095 21833 13043
subst 21895 21924 21897 21974 21975
subst 21895 21897 21839 21922 21976
refl 21892
law 21978
subst 21894 21886 21839 21977 21979
+ 1 21889
= 21890 21981
refl 21887
law 21983
subst 21982 21885 21833 21970 21984
subst 21891 21892 21840 21980 21985
* 2380 1
+ 55 3093
= 21987 21988
spec 3096 231 3097
spec 21989 21833 21990
subst 21837 21887 21840 21986 21991
subst 21837 21840 21461 21884 21992
* 208 1
s 21994
* 2426 21995
* 2380 21451
= 21997 21987
= 21451 1
+ 12992 51
+ 21640 51
= 22001 1
+ 1 13061
spec 19716 11710 19718
+ 1 13106
+ 5 13108
= 22006 8
refl 22005
law 22008
subst 22007 13106 13061 13107 22009
spec 21672 51 21673
subst 22002 22005 22003 22010 22011
subst 22002 22003 21833 22004 22012
s 12992
= 1 22001
+ 12992 0
s 22016
+ 21640 0
s 22018
= 22019 208
add0 12992
law 22021
refl 22017
law 22023
subst 22020 22016 12992 22022 22024
addS 12992 0
law 22026
subst 22002 22017 22014 22025 22027
refl 22000
law 22029
subst 22015 22000 22014 22028 22030
= 21451 208
= 21450 1
* 231 1
* 2379 5
= 22035 1
+ 55 11710
+ 232 435
= 22038 13013
refl 22037
law 22040
subst 22039 55 1 7133 22041
spec 3095 1 13043
subst 22036 22037 12992 22042 22043
= 21450 64
refl 21994
law 22046
subst 22045 208 231 12396 22047
subst 22033 22034 12992 22044 22048
refl 21995
law 22050
subst 22032 21994 12992 22049 22051
subst 21999 22014 22000 22031 22052
subst 21999 22000 21833 22013 22053
refl 21996
law 22055
subst 21998 21995 21833 22054 22056
* 1 21451
= 21452 22058
s 208
= 12894 1
+ 231 51
+ 2379 51
= 22063 1
+ 51 3171
= 2396 231
refl 22065
law 22067
subst 22066 3171 231 12374 22068
spec 2430 51 13000
subst 22064 22065 2426 22069 22070
s 231
= 1 22063
+ 231 0
s 22074
+ 2379 0
s 22076
= 22077 208
add0 231
law 22079
refl 22075
law 22081
subst 22078 22074 231 22080 22082
addS 231 0
law 22084
subst 22064 22075 22072 22083 22085
refl 22062
law 22087
subst 22073 22062 22072 22086 22088
= 12894 208
refl 22060
law 22091
subst 22090 208 231 12396 22092
subst 22061 22072 22062 22089 22093
subst 22061 22062 2426 22071 22094
* 22060 21995
refl 22096
law 22097
subst 22059 22060 2426 22095 22098
subst 21453 21996 21834 22057 22099
subst 21453 21834 21461 21993 22100
subst 21453 21461 21463 21832 22101
subst 21449 208 5 7430 22102
mp 21443 21444 22103
intro 22104
mp 21440 2309 22105
intro 22106
gen 22107
mp 211 7423 22108
intro 22109
dne 22110
intro 22111
gen 22112
mp 443 21434 22113
intro 22114
spec 213 1 2309
mp 207 22116 7278
intro 22117
gen 22118
mp 434 22115 22119
intro 22120
imp 421 89
all 22122
= 17004 17
imp 22124 89
all 22125
imp 22126 89
imp 22127 89
imp 711 22128
imp 22129 89
imp 22130 89
all 22131
imp 22132 89
* 208 5
spec 411 22134 2309
spec 22133 17 22135
imp 8396 89
spec 8395 1 2309
imp 17011 719
* 476 1
+ 22140 5
= 22141 607
imp 22142 89
all 22143
imp 22144 89
imp 22145 89
imp 8400 22146
imp 22147 89
imp 22148 8409
all 22149
= 414 614
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
imp 256 22155
imp 22156 89
imp 22157 8419
all 22158
all 22159
spec 425 127 2309
spec 22160 17 22161
spec 22150 5 22162
spec 22139 1 22163
mp 421 22164 2309
mp 265 22138 22165
intro 22166
mp 22137 2309 22167
intro 22168
gen 22169
mp 22123 22136 22170
intro 22171
dne 22172
gen 22173
gen 22174
gen 22175
mp 432 22121 22176
intro 22177
mp 420 2309 17134
intro 22179
dne 22180
mp 256 2309 22181
mp 418 2309 2309
intro 22183
intro 22184
mp 420 2309 22185
intro 22186
dne 22187
spec 559 1 2309
= 1 17147
subst 22190 414 142 2309 17155
subst 4331 414 258 17156 22191
mp 259 22189 22192
intro 22193
mp 561 2309 22194
intro 22195
gen 22196
mp 417 22188 22197
intro 22198
dne 22199
mp 262 22182 22200
intro 22201
intro 22202
gen 22203
gen 22204
gen 22205
gen 22206
mp 426 22178 22207
intro 22208
= 400 183
imp 22210 89
all 22211
imp 22212 89
imp 22213 89
imp 398 22214
imp 22215 89
imp 22216 89
all 22217
imp 22218 89
imp 410 22219
all 22220
= 7435 0
imp 22222 89
all 22223
imp 22224 89
imp 22225 89
imp 7434 22226
imp 22227 89
imp 22228 89
all 22229
imp 22230 89
ind 410
+ 58 0
= 22233 0
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
imp 335 22238
imp 22239 89
spec 22229 0 2309
mp 335 2309 20717
* 208 0
+ 22243 0
= 22244 0
spec 22235 0 2309
* 6 0
+ 22247 0
= 22248 1
mul0 208
law 22250
add0 22243
law 22252
subst 22249 22243 0 22251 22253
mp 22245 22246 22254
intro 22255
mp 22237 22242 22256
intro 22257
mp 22240 22241 22258
intro 22259
mp 22231 22232 22260
+ 666 5
= 22262 394
imp 22263 89
all 22264
imp 22265 89
imp 22266 89
imp 7450 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
mp 404 2309 2309
intro 22273
intro 22274
mp 406 2309 22275
intro 22276
dne 22277
+ 10114 5
= 22279 656
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
imp 7465 22284
imp 22285 89
imp 22286 89
all 22287
imp 22288 89
= 6 394
imp 22290 89
= 12828 656
imp 22292 89
all 22293
imp 22294 89
+ 666 183
= 22296 394
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
imp 22295 22301
imp 22302 89
spec 22287 6 2309
imp 2496 89
imp 22305 12924
imp 2336 22306
spec 225 6 2309
spec 22307 394 22308
mp 16406 22309 2309
mp 22291 22310 2309
mp 22295 2309 22311
+ 399 6
= 22313 183
spec 22298 1 2309
+ 663 183
= 22316 1
s 400
s 17177
= 22319 208
refl 22318
law 22321
subst 22320 400 17 2309 22322
addS 399 5
law 22324
subst 22317 22318 183 22323 22325
mp 22314 22315 22326
intro 22327
mp 22300 22312 22328
intro 22329
mp 22303 22304 22330
intro 22331
mp 22289 2309 22332
intro 22333
+ 666 0
= 22335 394
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
imp 3780 22340
imp 22341 89
spec 22287 0 2309
spec 335 127 2309
mp 3780 2309 22344
* 394 208
+ 22346 0
= 22347 183
spec 22337 208 2309
+ 17593 0
= 22350 1
+ 399 394
= 17440 1
+ 64 1
+ 64 183
= 22354 22355
= 1 656
= 1 183
refl 6
law 22359
subst 22358 6 394 2309 22360
refl 394
law 22362
subst 22357 394 6 22361 22363
+ 58 6
refl 22365
law 22366
subst 22356 6 394 22364 22367
subst 22353 22313 183 22326 22368
mulS 394 1
law 22370
add0 22346
law 22372
subst 22351 22346 22352 22371 22373
subst 22351 22352 183 22369 22374
mp 22348 22349 22375
intro 22376
mp 22339 22345 22377
intro 22378
mp 22342 22343 22379
intro 22380
mp 22289 2309 22381
intro 22382
mp 22291 22334 22383
intro 22384
dne 22385
mp 22289 2309 22386
intro 22387
gen 22388
mp 403 22278 22389
intro 22390
dne 22391
intro 22392
mp 406 2309 17332
intro 22394
dne 22395
mp 398 22393 22396
mp 22272 2309 22397
intro 22398
gen 22399
mp 409 2309 22400
intro 22401
dne 22402
intro 22403
gen 22404
mp 22221 22261 22405
gen 22406
mp 412 22209 22407
intro 22408
imp 12929 379
imp 340 22410
all 22411
imp 22412 383
imp 22413 89
imp 22414 89
imp 340 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 391 22420
all 22421
imp 1507 379
imp 340 22423
all 22424
imp 22425 215
imp 22426 89
imp 22427 89
imp 340 22428
imp 22429 89
imp 22430 89
all 22431
imp 22432 89
ind 391
= 59 183
imp 22435 89
all 22436
imp 22437 89
imp 1507 22438
imp 340 22439
all 22440
imp 117 89
imp 22441 22442
imp 22443 89
imp 22444 89
imp 335 22445
imp 22446 89
spec 22431 208 2309
= 231 0
imp 22449 89
all 22450
imp 22451 89
spec 196 0 2309
spec 3785 1 3786
spec 3784 0 22454
mp 340 22455 2309
mp 1507 22456 2309
mp 22452 22453 22457
intro 22458
dne 22459
intro 22460
intro 22461
gen 22462
mp 22441 2309 22463
mp 117 22464 16986
intro 22465
mp 22444 22242 22466
intro 22467
mp 22447 22448 22468
intro 22469
mp 22433 22434 22470
= 8 656
imp 22472 89
all 22473
imp 22474 89
imp 22475 379
imp 340 22476
all 22477
imp 22478 12021
imp 22479 89
imp 22480 89
imp 340 22481
imp 22482 89
imp 22483 89
all 22484
imp 22485 89
* 5 183
= 231 22487
imp 22488 89
all 22489
imp 22490 89
* 17 394
= 59 22492
imp 22493 89
all 22494
imp 22495 89
imp 12929 22496
imp 340 22497
all 22498
= 128 22487
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
imp 22499 22504
imp 22505 89
imp 22506 89
imp 22491 22507
imp 22508 89
spec 22484 13053 2309
spec 347 1 2309
spec 346 6 22511
mp 340 22512 2309
spec 335 5 2309
mp 7298 22513 22514
mp 22491 2309 22515
imp 22358 89
= 70 163
imp 22518 89
all 22519
imp 22520 89
imp 885 22521
spec 360 1 2309
spec 359 5 22523
spec 22522 183 22524
imp 459 511
imp 340 22526
spec 22527 1 2309
mp 340 22528 2309
spec 362 17 7178
spec 224 183 13250
mp 12929 22531 2309
mp 22517 22532 2309
mp 398 22530 22533
mp 375 22529 22534
mp 379 22525 22535
mp 22496 2309 22536
intro 22537
= 64 22487
spec 22494 5 2309
= 3193 22492
subst 1026 1 183 2309 2594
* 1 394
= 399 22543
spec 66 183 2309
spec 22544 5 22545
subst 22541 183 1 22542 22546
mp 22539 22540 22547
intro 22548
mp 22496 2309 22549
intro 22550
mp 22517 22538 22551
intro 22552
dne 22553
intro 22554
intro 22555
gen 22556
mp 22499 2309 22557
= 8 22487
imp 22559 89
all 22560
imp 22561 89
spec 8572 1 8573
spec 5694 13053 22563
mp 136 22564 2309
spec 370 1 2309
spec 369 6 22566
mp 7298 22567 22514
mp 22562 22565 22568
mp 22503 22558 22569
intro 22570
mp 22506 22516 22571
intro 22572
mp 22509 22510 22573
intro 22574
intro 22575
mp 136 2309 2309
intro 22577
intro 22578
mp 384 2309 22579
intro 22580
dne 22581
mp 136 22576 22582
intro 22583
mp 382 2309 2309
intro 22585
intro 22586
mp 384 2309 22587
intro 22588
dne 22589
mp 382 22584 22590
intro 22591
mp 385 2309 2309
intro 22593
intro 22594
mp 387 2309 22595
intro 22596
dne 22597
mp 385 22592 22598
intro 22599
mp 387 2309 16372
intro 22601
dne 22602
mp 340 22600 22603
intro 22604
mp 388 22605 2309
mp 22486 2309 22606
intro 22607
gen 22608
mp 390 2309 22609
intro 22610
dne 22611
intro 22612
gen 22613
mp 22422 22471 22614
gen 22615
mp 393 22409 22616
intro 22617
+ 18330 1
= 22619 69
imp 22620 89
all 22621
imp 22622 89
= 25 18330
imp 22624 89
all 22625
imp 22626 89
= 128 19102
imp 22628 89
all 22629
imp 22630 89
+ 19102 1
= 22632 5
imp 22633 89
all 22634
imp 22635 89
imp 22636 136
imp 22631 22637
spec 5695 9804 5696
spec 22638 59 22639
= 5 9804
spec 8448 9804 8449
= 1 18330
refl 9804
law 22644
subst 22643 9804 5 11905 22645
mp 22641 22642 22646
mp 22627 22640 22647
= 22632 163
imp 22649 89
all 22650
imp 22651 89
imp 340 22652
imp 5750 22653
= 162 1914
imp 22655 89
all 22656
imp 22657 89
imp 123 22658
imp 5754 22659
all 22660
spec 12015 5 12016
spec 22661 51 22662
spec 22654 1 22663
mp 11986 22664 12027
mp 340 22665 2309
mp 22623 22648 22666
intro 22667
gen 22668
gen 22669
mp 371 22618 22670
intro 22671
+ 2397 1
= 22673 2395
imp 22674 89
all 22675
imp 22676 89
= 6176 18
imp 22678 89
all 22679
imp 22680 89
imp 22681 5692
all 22682
spec 181 5 2309
spec 22683 1 22684
spec 179 51 22685
= 184 2395
imp 22687 89
all 22688
imp 22689 89
= 22673 183
imp 22691 89
all 22692
imp 22693 89
+ 9613 1
= 22695 394
imp 22696 89
all 22697
imp 22698 89
= 22695 5
imp 22700 89
all 22701
imp 22702 89
imp 2336 22703
imp 22699 22704
+ 9615 1
= 22706 17
imp 22707 89
all 22708
imp 22709 89
= 22706 5
imp 22711 89
all 22712
imp 22713 89
imp 123 22714
imp 22710 22715
all 22716
spec 140 2395 2309
spec 22717 6 22718
spec 22705 3171 22719
= 2395 6
imp 2498 22703
spec 125 2395 2309
spec 22722 6 22723
subst 22358 6 2379 2515 22360
subst 2498 2379 6 22725 2402
mp 22721 22724 22726
mp 22694 22720 22727
= 7 2395
imp 22729 89
all 22730
imp 22731 89
spec 11826 3171 11827
mp 188 22733 2309
= 208 3171
spec 12368 3171 12369
subst 12375 3171 231 12374 12387
subst 12367 231 3171 22737 12396
mp 22735 22736 22738
mp 22732 22734 22739
mp 22690 22728 22740
mp 22677 22686 22741
intro 22742
gen 22743
gen 22744
mp 364 22672 22745
intro 22746
= 1916 444
imp 22748 89
all 22749
imp 22750 89
* 127 64
= 22752 69
spec 22749 64 2309
* 142 11876
= 22755 1
* 349 5
* 1914 17
= 22758 3193
refl 22757
law 22760
subst 22759 349 17 2309 22761
= 1 22758
spec 19596 1 19597
spec 19145 5 22764
subst 22763 22757 22752 22765 22761
subst 22756 22757 69 22762 22766
mp 22753 22754 22767
intro 22768
mp 22751 2309 22769
intro 22770
gen 22771
mp 352 2309 22772
intro 22773
dne 22774
intro 22775
gen 22776
gen 22777
gen 22778
mp 361 22747 22779
intro 22780
+ 1224 1
= 22782 69
imp 22783 89
all 22784
imp 22785 89
= 22782 5
imp 22787 89
all 22788
imp 22789 89
imp 22790 340
imp 1228 22791
spec 3785 1224 3786
spec 22792 59 22793
= 51 1224
imp 2661 340
spec 125 51 2309
spec 22796 1224 22797
mp 22795 22798 13166
mp 1228 22794 22799
= 22782 163
imp 22801 89
all 22802
imp 22803 89
imp 340 22804
imp 588 22805
= 17876 1914
imp 22807 89
all 22808
imp 22809 89
imp 123 22810
imp 455 22811
all 22812
spec 17891 5 17892
spec 22813 51 22814
spec 22806 1 22815
mp 269 22816 2309
mp 340 22817 2309
mp 22786 22800 22818
intro 22819
intro 22820
gen 22821
gen 22822
mp 348 22781 22823
intro 22824
gen 7304
mp 336 22825 22826
intro 22827
= 0 239
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
imp 237 22833
imp 22834 89
imp 3441 89
imp 269 22836
imp 22837 89
= 0 289
imp 22839 89
all 22840
imp 22841 89
imp 22842 89
imp 287 22843
imp 22844 89
imp 22838 22845
imp 22838 89
= 0 303
imp 22848 89
all 22849
imp 22850 89
imp 22851 89
imp 302 22852
imp 22853 89
imp 22847 22854
imp 22855 89
imp 22846 22856
imp 22857 89
imp 16430 22858
imp 250 22859
all 22860
all 22861
imp 22835 89
imp 22862 22863
imp 22864 89
imp 22865 89
imp 22835 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
spec 328 0 2309
* 51 0
s 22873
= 231 22874
imp 22875 89
all 22876
imp 22877 89
* 1 22874
+ 22879 0
= 0 22880
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 22878 22885
imp 22886 89
* 183 0
s 22888
= 7 22889
imp 22890 89
all 22891
imp 22892 89
* 1 22889
+ 22894 5
= 0 22895
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
imp 22893 22900
imp 22901 89
* 281 0
s 22903
= 280 22904
imp 22905 89
all 22906
imp 22907 89
* 1 22904
+ 22909 278
= 0 22910
imp 22911 89
all 22912
imp 22913 89
imp 22914 89
imp 22908 22915
imp 22916 89
imp 888 22917
= 7 22904
imp 22919 89
all 22920
imp 22921 89
+ 22909 5
= 0 22923
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
imp 22922 22928
imp 22929 89
imp 889 22930
imp 22931 89
imp 22918 22932
imp 22933 89
imp 22902 22934
imp 250 22935
all 22936
all 22937
imp 22887 89
imp 22938 22939
imp 22940 89
imp 22941 89
imp 22887 22942
imp 22943 89
spec 22869 0 2309
= 2455 22874
spec 22876 0 2309
= 1 22874
= 22874 208
mul0 51
law 22950
refl 22874
law 22952
subst 22949 22873 0 22951 22953
subst 22948 22874 51 22954 22953
subst 13162 51 22874 22955 2459
mp 22946 22947 22956
intro 22957
mp 22878 2309 22958
* 0 22874
+ 22960 0
= 0 22961
spec 22882 0 2309
= 1 22961
= 22961 1
= 22961 4248
= 22960 1
* 0 51
spec 49 51 2309
= 22960 48
refl 22960
law 22971
subst 22970 22874 51 22954 22972
subst 22967 22968 0 22969 22973
refl 22961
law 22975
subst 22966 22960 0 22974 22976
subst 22965 4245 0 4247 22977
subst 22964 22961 0 22978 22976
mp 22962 22963 22979
intro 22980
mp 22884 22959 22981
intro 22982
mp 22887 2309 22983
mp 22938 2309 14469
mp 22887 22985 22983
intro 22986
mp 22941 22984 22987
intro 22988
mp 22944 22945 22989
intro 22990
mp 22871 22872 22991
intro 22992
gen 22993
mp 331 22828 22994
intro 22995
spec 2369 1 2371
spec 5602 5 22997
spec 13989 1 13990
mp 123 22999 2309
mp 202 23000 2309
mp 201 22998 23001
mp 219 23002 2309
mp 5627 5628 23003
intro 23004
dne 23005
intro 23006
intro 23007
gen 23008
gen 23009
mp 230 22996 23010
intro 23011
mp 207 22116 2309
spec 1303 1 2309
+ 656 5
= 23015 1
= 1 148
refl 150
law 23018
subst 23017 150 17 2309 23019
subst 1655 17 150 23020 7315
= 23015 143
+ 51 5179
+ 127 208
+ 142 6
= 1 23025
= 23025 1
+ 142 2379
= 23028 1
+ 51 5759
= 23030 231
spec 5473 1 5474
refl 9757
law 23033
subst 23031 128 5179 23032 23034
spec 9664 1 9670
subst 23029 9757 23023 23035 23036
= 23025 143
refl 23024
law 23039
subst 23038 208 231 12396 23040
subst 23027 9756 23023 23037 23041
subst 23026 23024 23023 23042 23040
+ 9610 1
+ 9754 5
= 23045 1
+ 9754 1
= 23047 9663
spec 2431 127 2432
spec 23048 1 23049
subst 23046 9757 23023 23035 23050
= 23015 13
refl 760
law 23053
subst 23052 394 9610 12720 23054
subst 23016 23044 23023 23051 23055
subst 23016 23023 23024 23043 23056
subst 23022 208 5 7430 23057
subst 23016 150 17 23021 23058
mp 3644 23014 23059
intro 23060
mp 1305 2309 23061
intro 23062
gen 23063
mp 211 23013 23064
intro 23065
dne 23066
mp 3647 2309 23067
intro 23068
= 127 128
subst 23070 0 1 5884 5890
subst 5876 25 5 2309 23071
mp 37 2309 23072
intro 23073
dne 23074
mp 3647 2309 23075
intro 23076
mp 207 23069 23077
intro 23078
dne 23079
mp 3647 2309 23080
intro 23081
gen 23082
mp 122 2309 23083
intro 23084
dne 23085
intro 23086
intro 23087
gen 23088
gen 23089
mp 226 23012 23090
intro 23091
= 8 183
imp 23093 89
all 23094
imp 23095 89
imp 1232 23096
all 23097
imp 221 23098
all 23099
imp 112 89
imp 23101 1507
all 23102
ind 221
mp 112 2309 7197
intro 23105
dne 23106
intro 23107
gen 23108
mp 23103 23104 23109
= 25 394
imp 23111 89
all 23112
imp 23113 89
spec 189 17 7602
spec 12022 1 2309
imp 730 6719
spec 190 17 2309
spec 23117 1 23118
mp 136 23119 2309
subst 2366 208 5 7430 23120
mp 3647 2309 23121
intro 23122
mp 383 23116 23123
mp 375 23115 23124
subst 22475 208 5 7430 23125
mp 23114 2309 23126
intro 23127
gen 23128
mp 211 23013 23129
intro 23130
dne 23131
mp 23096 2309 23132
intro 23133
spec 112 6 2309
subst 12929 0 1 5884 23135
mp 23096 2309 23136
intro 23137
mp 207 23134 23138
intro 23139
dne 23140
intro 23141
gen 23142
intro 23143
gen 23144
mp 23100 23110 23145
mp 222 23092 23146
intro 23147
= 208 0
imp 23149 89
= 6 208
imp 23151 89
all 23152
imp 23153 89
imp 23150 23154
imp 213 23155
all 23156
imp 4183 89
= 0 208
imp 23159 89
all 23160
imp 23161 89
imp 23158 23162
ind 213
mp 4183 2309 4234
intro 23165
dne 23166
intro 23167
mp 23163 23164 23168
= 208 208
spec 23152 1 2309
refl 208
law 23172
mp 23170 23171 23173
intro 23174
intro 23175
intro 23176
gen 23177
mp 23157 23169 23178
mp 214 23148 23179
intro 23180
mp 201 22998 2309
spec 125 1 2309
spec 124 5 23183
mp 1026 23184 4943
mp 219 23182 23185
mp 5627 5628 23186
intro 23187
intro 23188
gen 23189
gen 23190
mp 205 23181 23191
intro 23192
nz 1
law 23194
+ 5 208
= 23196 2499
+ 1 6
= 23198 4248
= 6 0
imp 23199 23200
+ 1 183
= 23202 13
= 183 5
imp 23203 23204
all 23205
spec 46 208 2309
spec 23206 0 23207
spec 23201 5 23208
+ 17 6
= 23210 1
subst 20728 5 2499 5983 2309
+ 17 2379
= 23213 1
spec 2408 1 2414
subst 23214 2429 20725 20735 23215
= 23210 25
refl 23196
law 23218
subst 23217 208 231 12396 23219
subst 23211 19715 20725 23216 23220
subst 23211 20725 7 20743 23221
subst 23211 7 2499 23212 23222
mp 23197 23209 23223
mp 23149 23195 23224
mp 89 2309 23225
intro 23226
gen 23227
mp 194 2309 23228
intro 23229
dne 23230
intro 23231
gen 23232
mp 197 23193 23233
intro 23234
spec 6753 1 2309
+ 394 5
= 23237 208
subst 1372 5 25 5862 2892
= 23237 1
+ 51 42
s 25
= 1 9601
= 9601 1
+ 42 51
= 9607 1
+ 1 2480
spec 19716 17 19718
+ 1 2397
= 9614 8
refl 23249
law 23251
subst 23250 2397 2480 21098 23252
= 5629 2410
spec 22 17 18278
spec 23254 51 23255
subst 23246 23249 23247 23253 23256
subst 23246 23247 23241 23248 23257
s 42
= 1 9607
+ 42 0
s 23261
= 9631 208
add0 42
law 23264
refl 23262
law 23266
subst 23263 23261 42 23265 23267
addS 42 0
law 23269
subst 23246 23262 23259 23268 23270
refl 23245
law 23272
subst 23260 23245 23259 23271 23273
= 9601 208
refl 23242
law 23276
subst 23275 25 42 5182 23277
subst 23244 23259 23245 23274 23278
subst 23244 23245 23241 23258 23279
subst 23243 23242 23241 23280 23277
+ 9610 5
= 23282 1
= 9656 231
refl 2407
law 23285
subst 23284 25 42 5182 23286
= 23044 9757
spec 2431 17 2432
spec 23288 1 23289
subst 23283 2407 23241 23287 23290
= 23237 13
refl 184
law 23293
subst 23292 183 2480 21111 23294
subst 23240 2483 23241 23291 23295
subst 23240 23241 23242 23281 23296
subst 23238 25 5 23239 23297
mp 185 23236 23298
intro 23299
mp 6755 2309 23300
intro 23301
gen 23302
mp 122 2309 23303
intro 23304
dne 23305
intro 23306
gen 23307
gen 23308
mp 191 23235 23309
intro 23310
spec 145 1 2309
+ 128 5
= 23313 18
= 6176 128
= 5759 127
imp 23315 23316
= 5771 8
= 5770 5
imp 23318 23319
all 23320
spec 40 128 2309
spec 23321 17 23322
spec 23317 5 23323
+ 5759 17
= 23325 1
+ 1 2057
+ 148 5
= 1 23328
= 23328 1
+ 1995 5
= 23331 1
+ 5 5179
spec 32 127 18569
+ 17 5759
= 23335 25
refl 2410
law 23337
subst 23336 128 5179 23032 23338
spec 9623 1 9624
subst 23332 2410 23333 23339 23340
subst 23332 23333 23327 23334 23341
= 23328 13
refl 174
law 23344
subst 23343 150 2057 5475 23345
subst 23330 5629 23327 23342 23346
subst 23329 174 23327 23347 23345
+ 5179 5
+ 5526 17
= 23350 1
+ 1 150
+ 5 148
= 23353 8
refl 23352
law 23355
subst 23354 150 2057 5475 23356
+ 5526 1
= 23358 6159
spec 22 127 18278
spec 23359 5 23360
subst 23351 23352 23327 23357 23361
= 23325 42
refl 23313
law 23364
subst 23363 128 5179 23032 23365
subst 23326 23349 23327 23362 23366
subst 23326 23327 174 23348 23367
subst 23326 174 18 2309 23368
mp 23314 23324 23369
mp 129 23312 23370
intro 23371
mp 147 2309 23372
intro 23373
gen 23374
mp 177 2309 23375
intro 23376
dne 23377
intro 23378
gen 23379
gen 23380
gen 23381
mp 182 23311 23382
intro 23383
= 12621 161
imp 23385 89
all 23386
imp 23387 89
= 12633 12465
imp 23389 89
all 23390
imp 23391 89
+ 9708 1916
+ 12465 23393
= 23394 161
spec 23390 23393 2309
+ 12536 64
+ 12484 23397
= 23398 6069
= 1 5783
refl 570
law 23401
subst 23400 570 142 2309 23402
subst 2818 142 570 23403 6876
* 5783 5
+ 12536 23405
+ 12484 23406
* 5783 1
= 23407 23408
= 1 5759
refl 128
law 23411
subst 23410 128 17 2309 23412
subst 1655 17 128 23413 7315
= 23407 1
+ 9708 19029
+ 6143 23416
+ 64 23417
* 570 128
* 5783 5759
= 1 23420
= 23420 1
* 5533 5179
+ 17 607
* 23424 5526
= 23425 1
+ 64 9708
+ 6143 19029
+ 23427 23428
+ 11876 12536
* 142 607
+ 6149 23431
+ 23430 23432
= 23433 1
+ 9708 23428
+ 64 23435
+ 12536 23432
+ 11876 23437
= 23438 18939
+ 12536 6154
+ 6149 12537
= 23440 23441
spec 21154 6143 21155
spec 23442 19029 23443
refl 23436
law 23445
subst 23439 23435 23417 23444 23446
+ 23430 1
+ 11876 12537
= 23448 23449
spec 19049 9708 19050
spec 23450 23428 23451
subst 23434 23436 23418 23447 23452
* 5 5179
* 270 5179
+ 23454 23455
* 17 5526
* 607 5526
+ 23457 23458
= 23459 1
+ 23427 23455
+ 23430 23458
= 23462 23448
= 23458 1
+ 1999 12465
+ 2154 12484
= 23466 1
+ 6143 12465
+ 6149 12484
= 23469 6154
spec 6186 127 6187
refl 23468
law 23472
subst 23470 12465 19029 23471 23473
+ 1 12484
= 23466 23475
refl 23465
law 23477
subst 23476 1999 6143 6188 23478
subst 23467 23468 23428 23474 23479
* 607 8
+ 2154 2156
= 23481 23482
spec 10623 1 10624
spec 23483 127 23484
subst 23464 23465 23428 23480 23485
refl 23461
law 23487
subst 23463 23455 23428 23486 23488
+ 1 23458
= 23459 23490
= 23457 1
+ 59 9708
+ 69 12536
= 23494 12538
refl 23493
law 23496
subst 23495 59 64 11881 23497
spec 18344 1 18345
spec 72 127 23499
subst 23492 23493 23427 23498 23500
refl 23456
law 23502
subst 23491 23454 23427 23501 23503
subst 23460 23461 23429 23489 23504
* 23424 1
+ 70 2156
= 23506 23507
* 150 1
+ 349 59
= 23509 23510
all 23511
spec 80 5 2309
spec 23512 270 23513
spec 23508 5179 23514
subst 23426 23456 23429 23505 23515
subst 23426 23429 23418 23453 23516
* 5533 128
* 23424 5759
= 23519 23506
refl 23518
law 23521
subst 23520 128 5179 23032 23522
* 1 5759
= 23420 23524
spec 5252 5 5253
refl 23419
law 23527
subst 23525 570 5533 23526 23528
subst 23422 23518 23423 23523 23529
subst 23422 23423 23418 23517 23530
subst 23421 23419 23418 23531 23528
+ 6143 9708
+ 64 23533
+ 19029 23534
+ 6149 12536
+ 11876 23536
+ 23431 23537
= 23538 1
+ 19029 23533
+ 64 23540
+ 23431 23536
+ 11876 23542
= 23543 18939
= 23542 1
+ 19029 9708
+ 6143 23546
+ 23431 12536
+ 6149 23548
= 23549 6154
+ 23431 1
+ 1 23431
= 23551 23552
spec 15 19029 2309
spec 23553 9708 23554
refl 23547
law 23556
subst 23550 23546 23416 23555 23557
+ 23431 6154
+ 6149 23551
= 23559 23560
* 270 614
+ 23562 8
+ 23562 1
+ 5 23564
= 23563 23565
all 23566
spec 34 19029 2309
spec 23567 6143 23568
spec 23561 9708 23569
subst 23545 23547 23417 23558 23570
refl 23541
law 23572
subst 23544 23540 23417 23571 23573
+ 23431 18939
+ 11876 23551
= 23575 23576
spec 23567 64 23568
spec 23577 23533 23578
subst 23539 23541 23418 23574 23579
* 570 1
+ 9708 23581
+ 19029 23582
+ 23431 23406
= 23584 23551
= 23406 1
+ 64 6143
+ 9708 23587
+ 11876 6149
+ 12536 23589
= 23590 1
+ 9708 6143
+ 64 23592
+ 12536 6149
+ 11876 23594
= 23595 18939
spec 12539 6143 12540
refl 23593
law 23598
subst 23596 23592 23533 23597 23599
+ 12536 18939
= 23601 23449
spec 21154 64 21155
spec 23602 6143 23603
subst 23591 23593 23534 23600 23604
= 23406 12537
= 23405 1
* 5533 1
* 23424 5
= 23609 1
+ 59 1999
+ 69 2154
= 23612 1
+ 64 1999
+ 11876 2154
= 23615 18939
refl 23614
law 23617
subst 23616 1999 6143 6188 23618
= 23612 10592
refl 23611
law 23621
subst 23620 59 64 11881 23622
subst 23613 23614 23587 23619 23623
spec 23508 1 23514
subst 23610 23611 23587 23624 23625
= 23405 64
refl 23581
law 23628
subst 23627 570 5533 23526 23629
subst 23607 23608 23587 23626 23630
refl 23582
law 23632
subst 23606 23581 23587 23631 23633
subst 23586 23588 23534 23605 23634
refl 23583
law 23636
subst 23585 23582 23534 23635 23637
+ 1 23406
= 23407 23639
+ 12465 23582
refl 23641
law 23642
subst 23640 12465 19029 23471 23643
subst 23415 23583 23535 23638 23644
subst 23415 23535 23418 23580 23645
subst 23415 23418 23419 23532 23646
subst 23409 128 17 23414 23647
subst 23399 570 142 23404 23648
mp 23395 23396 23649
intro 23650
mp 23392 2309 23651
intro 23652
gen 23653
mp 131 2309 23654
intro 23655
dne 23656
mp 23388 2309 23657
intro 23658
gen 23659
mp 146 2309 23660
intro 23661
dne 23662
intro 23663
intro 23664
gen 23665
gen 23666
gen 23667
gen 23668
mp 173 23384 23669
intro 23670
+ 9587 1
= 23672 148
imp 23673 89
all 23674
imp 23675 89
+ 1563 1
= 23677 9587
imp 23678 89
all 23679
imp 23680 89
+ 9587 8
= 23682 148
spec 23679 8 2309
+ 1563 18
= 23685 5179
= 23685 5784
= 23685 1
+ 5 6107
+ 1 23689
+ 570 128
+ 5783 5759
= 1 23692
= 23692 1
+ 5533 5179
+ 23424 5526
= 23696 1
+ 1 6107
+ 5 23698
spec 32 6107 18569
+ 270 5179
+ 5 23701
+ 607 5526
+ 17 23703
= 23704 25
= 23703 1
+ 1 9587
+ 5 1563
= 23708 8
spec 5252 127 5253
refl 23707
law 23711
subst 23709 9587 6107 23710 23712
+ 614 8
+ 5 5382
= 23714 23715
all 23716
spec 34 270 2309
spec 23717 1 23718
spec 5136 127 23719
subst 23706 23707 23698 23713 23720
refl 23702
law 23722
subst 23705 23701 23698 23721 23723
+ 23424 1
+ 17 5134
= 23725 23726
spec 3137 270 3138
spec 23727 5179 23728
subst 23697 23702 23699 23724 23729
subst 23697 23699 23690 23700 23730
+ 5533 128
+ 23424 5759
= 23733 23725
refl 23732
law 23735
subst 23734 128 5179 23032 23736
+ 1 5759
= 23692 23738
refl 23691
law 23740
subst 23739 570 5533 23526 23741
subst 23694 23732 23695 23737 23742
subst 23694 23695 23690 23731 23743
subst 23693 23691 23690 23744 23741
+ 6107 13
+ 6117 278
= 23747 1
+ 1 5533
+ 127 23749
+ 5 23424
+ 142 23751
= 23752 1
+ 127 5533
+ 1 23754
+ 142 23424
+ 5 23756
= 23757 8
+ 142 25
= 23759 9622
spec 9668 5 9669
spec 23760 270 23761
refl 23755
law 23763
subst 23758 23754 23689 23762 23764
spec 6160 5533 18708
subst 23753 23755 23690 23765 23766
+ 270 13
+ 127 23768
+ 607 278
+ 142 23770
= 23771 143
= 23770 1
+ 1 570
+ 5 5783
= 23775 8
refl 23774
law 23777
subst 23776 570 5533 23526 23778
spec 5136 5 23719
subst 23773 23774 23749 23779 23780
refl 23769
law 23782
subst 23772 23768 23749 23781 23783
+ 6117 1
+ 142 5134
= 23785 23786
= 10375 9665
all 23788
spec 23 127 2309
spec 23789 270 23790
spec 23787 13 23791
subst 23748 23769 23750 23784 23792
subst 23748 23750 23690 23767 23793
+ 6107 8
+ 6117 18
= 23796 23785
refl 23795
law 23798
subst 23797 8 13 7117 23799
+ 1 18
= 23685 23801
refl 23682
law 23803
subst 23802 9587 6107 23710 23804
subst 23688 23795 23746 23800 23805
subst 23688 23746 23690 23794 23806
subst 23688 23690 23691 23745 23807
subst 23687 128 17 23414 23808
subst 23686 570 142 23404 23809
mp 23683 23684 23810
intro 23811
mp 23681 2309 23812
intro 23813
gen 23814
mp 131 2309 23815
intro 23816
dne 23817
mp 23676 2309 23818
intro 23819
gen 23820
mp 146 2309 23821
intro 23822
dne 23823
intro 23824
intro 23825
gen 23826
gen 23827
gen 23828
gen 23829
mp 160 23671 23830
intro 23831
= 6158 17
spec 6737 8 2309
+ 270 18
= 23835 1
= 23835 13
= 1 5770
subst 23838 5759 127 2309 16047
refl 127
law 23840
subst 2790 127 5759 23839 23841
+ 1 5526
+ 5770 5
= 1 23844
= 23844 1
+ 5650 5
= 23847 1
+ 5 5472
spec 32 142 18569
+ 17 570
= 23851 25
spec 5124 1 5125
refl 6159
law 23854
subst 23852 143 5472 23853 23855
+ 17 5122
= 5651 23857
spec 3137 142 3138
spec 23858 1 23859
subst 23848 6159 23849 23856 23860
subst 23848 23849 23843 23850 23861
= 23844 13
spec 5124 5 5125
refl 6176
law 23865
subst 23863 5759 5526 23864 23866
subst 23846 23358 23843 23862 23867
subst 23845 6176 23843 23868 23866
+ 142 13
+ 270 278
= 23871 1
+ 5 5770
= 23873 8
refl 23738
law 23875
subst 23874 5759 5526 23864 23876
spec 5137 1 5138
spec 9667 5 23878
subst 23872 23738 23843 23877 23879
= 23835 5122
refl 6158
law 23882
subst 23881 8 13 7117 23883
subst 23836 23870 23843 23880 23884
subst 23836 23843 6176 23869 23885
subst 23837 5759 127 23842 23886
subst 23836 128 17 23414 23887
mp 23833 23834 23888
intro 23889
mp 6739 2309 23890
intro 23891
gen 23892
mp 131 2309 23893
intro 23894
dne 23895
mp 5692 2309 23896
intro 23897
gen 23898
mp 131 2309 23899
intro 23900
dne 23901
intro 23902
intro 23903
gen 23904
gen 23905
gen 23906
mp 141 23832 23907
intro 23908
= 2499 1
spec 121 0 2309
= 2501 1
subst 23912 5 1 2309 2505
mp 23910 23911 23913
intro 23914
intro 23915
gen 23916
gen 23917
mp 126 23909 23918
intro 23919
= 3171 208
spec 115 51 2309
= 1 6
subst 23923 208 231 12396 23173
subst 8751 231 208 23924 12374
mp 23921 23922 23925
intro 23926
gen 23927
mp 118 23920 23928
intro 23929
spec 110 1 2309
mp 3 23931 6551
intro 23932
gen 23933
mp 113 23930 23934
intro 23935
= 4248 1
spec 105 0 2309
mp 23937 23938 12379
intro 23939
gen 23940
mp 108 23936 23941
intro 23942
* 1 0
= 23944 0
spec 100 0 2309
mul0 1
law 23947
mp 23945 23946 23948
intro 23949
gen 23950
mp 103 23943 23951
intro 23952
spec 95 1 2309
mp 56 23954 7133
intro 23955
gen 23956
mp 98 23953 23957
intro 23958
spec 90 51 2309
mp 53 23960 9822
intro 23961
gen 23962
mp 93 23959 23963
intro 23964
* 69 208
* 5 208
* 17 23967
= 23966 23968
imp 84 23969
all 23970
* 59 0
* 5 23944
= 23972 23973
ind 84
* 69 0
= 23976 1
= 4242 70
= 1 4238
refl 23944
law 23980
subst 23979 23944 0 23948 23981
refl 4238
law 23983
subst 23978 0 23944 23982 23984
= 1 4242
subst 23986 4238 0 4251 23984
subst 3477 4238 23973 23985 23987
mul0 59
law 23989
subst 23977 0 23973 23988 23990
mp 23974 23975 23991
* 444 6
= 23993 1
+ 82 69
* 444 5
+ 23996 444
= 23997 1
+ 83 69
+ 21376 444
= 24000 1
+ 59 5
* 17 24002
+ 69 17
* 127 24004
= 24005 349
* 17 6
= 1 24007
mulS 5 1
law 24009
refl 23967
law 24011
subst 24008 23967 24002 24010 24012
refl 24003
law 24014
subst 24006 24002 23967 24013 24015
= 1 24005
* 127 1772
+ 21376 349
= 24018 24019
spec 19115 59 19116
spec 24020 5 24021
subst 24017 24003 23999 24022 24015
subst 24001 24003 23968 24016 24023
= 23997 20537
refl 23995
law 24026
subst 24025 82 83 2309 24027
subst 23998 23999 23968 24024 24028
mulS 69 1
law 24030
subst 23994 23995 23968 24029 24031
intro 24032
gen 24033
mp 23971 23992 24034
gen 24035
gen 24036
mp 87 23965 24037
intro 24038
* 2030 5
= 24040 1
* 1 18
* 5 2030
= 24043 1
+ 3193 64
+ 9708 11876
= 24046 1
+ 70 64
+ 163 11876
= 24049 6334
spec 66 1 2309
spec 65 5 24051
refl 24048
law 24053
subst 24050 64 59 24052 24054
+ 1 11876
= 24046 24056
spec 65 17 24051
refl 24045
law 24059
subst 24057 3193 70 24058 24060
subst 24047 24048 77 24055 24061
spec 9813 5 9815
subst 24044 24045 77 24062 24063
* 2030 1
* 1 2030
= 24065 24066
spec 66 18 2309
spec 24067 1 24068
subst 24041 24042 77 24064 24069
gen 24070
gen 24071
gen 24072
mp 81 24039 24073
intro 24074
* 17 23196
* 17 208
+ 69 24077
= 24076 24078
imp 72 24079
all 24080
* 5 4248
+ 59 4238
= 24082 24083
ind 72
* 17 2499
= 24086 1
= 69 1
+ 59 0
+ 69 0
= 24090 1772
refl 24089
law 24092
subst 24091 0 4238 23987 24093
= 1 24090
add0 59
law 24096
subst 24095 24089 59 24097 24093
subst 24088 24089 24083 24094 24098
= 24086 70
refl 24082
law 24101
subst 24100 4248 1 12379 24102
subst 24087 59 24083 24099 24103
mp 24084 24085 24104
* 127 23210
= 24106 1
* 17 9
* 127 15333
= 24109 1
+ 68 17
* 127 18
+ 24112 127
= 24113 1
+ 71 17
+ 444 163
+ 24116 127
= 24117 1
+ 70 17
+ 69 24119
+ 163 127
+ 444 24121
= 24122 1792
* 127 6
= 1 24124
mulS 17 1
law 24126
refl 24077
law 24128
subst 24125 24077 24119 24127 24129
refl 24120
law 24131
subst 24123 24119 24077 24130 24132
+ 24116 1
+ 444 6334
= 24134 24135
+ 6597 1
+ 1942 8
= 24137 24138
all 24139
spec 23 69 2309
spec 24140 70 24141
spec 24136 17 24142
subst 24118 24120 24078 24133 24143
= 24113 5179
refl 24111
law 24146
subst 24145 68 71 2309 24147
subst 24114 24115 24078 24144 24148
mulS 17 8
law 24150
subst 24110 24111 24078 24149 24151
= 24106 349
addS 5 1
law 24154
refl 24076
law 24156
subst 24153 23196 9 24155 24157
subst 24107 24108 24078 24152 24158
intro 24159
gen 24160
mp 24081 24105 24161
gen 24162
gen 24163
mp 75 24075 24164
intro 24165
= 23967 22134
imp 65 24167
all 24168
= 23944 48
ind 65
= 4238 1
subst 13365 48 0 4965 13367
subst 24172 0 48 24173 23948
mp 24170 24171 24174
= 24007 1
= 24004 1
+ 64 5
= 1 13999
spec 62 1 2309
spec 61 5 24180
refl 22134
law 24182
subst 24179 22134 24178 24181 24183
= 24004 42
refl 24002
law 24186
subst 24185 59 64 2309 24187
subst 24177 24178 22134 24184 24188
subst 24176 24002 22134 24189 24010
intro 24190
gen 24191
mp 24169 24175 24192
gen 24193
mp 67 24166 24194
intro 24195
* 6 208
+ 23967 208
= 24197 24198
imp 61 24199
all 24200
+ 23944 0
= 22243 24202
ind 61
= 22247 1
= 1 4239
add0 23944
law 24207
refl 24202
law 24209
subst 24206 24202 23944 24208 24210
subst 3477 23944 24202 24211 23982
subst 24205 0 24202 24212 22251
mp 24203 24204 24213
* 183 6
= 24215 1
+ 1069 183
= 24217 1
+ 60 6
+ 69 5
+ 24220 183
= 24221 1
+ 60 5
s 24223
+ 24220 17
s 24225
= 24226 1
+ 24002 1
s 24228
+ 24004 5
s 24230
= 24231 1
+ 24002 208
+ 24004 6
= 24234 23198
refl 24233
law 24236
subst 24235 24002 23967 24013 24237
= 1 24234
addS 24002 1
law 24240
subst 24239 24233 24229 24241 24237
subst 24232 24233 24198 24238 24242
= 24226 208
+ 24220 1
+ 1772 5
= 24245 24246
+ 540 1
+ 1792 5
= 24248 24249
all 24250
spec 29 59 2309
spec 24251 1 24252
spec 24247 5 24253
refl 24224
law 24255
subst 24244 24223 24228 24254 24256
subst 24227 24229 24198 24243 24257
addS 60 5
law 24259
subst 24222 24224 24198 24258 24260
= 24217 23202
subst 24262 58 60 2309 22367
subst 24218 24219 24198 24261 24263
mulS 6 1
law 24265
subst 24216 22365 24198 24264 24266
intro 24267
gen 24268
mp 24201 24214 24269
gen 24270
mp 63 24196 24271
intro 24272
* 51 208
= 24274 208
imp 56 24275
all 24276
= 22873 0
ind 56
mp 24278 24279 22951
* 51 6
= 24281 1
+ 55 51
+ 232 51
= 24284 1
+ 55 0
s 24286
+ 232 0
s 24288
= 24289 1
subst 12389 55 1 2309 12391
= 24289 208
add0 55
law 24293
refl 24287
law 24295
subst 24292 24286 55 24294 24296
subst 24290 12363 208 24291 24297
addS 55 0
law 24299
subst 24285 24287 208 24298 24300
mulS 51 1
law 24302
subst 24282 24283 208 24301 24303
intro 24304
gen 24305
mp 24277 24280 24306
mp 57 24273 24307
intro 24308
= 9804 1
+ 23944 1
+ 4238 5
= 24312 1
= 24312 13
refl 24311
law 24315
subst 24314 23944 0 23948 24316
subst 24313 2 1 6551 24317
mulS 1 0
law 24319
subst 24310 24311 1 24318 24320
gen 24321
mp 54 24309 24322
intro 24323
* 0 208
= 24325 0
imp 49 24326
all 24327
= 1218 0
ind 49
mp 24329 24330 13152
* 0 6
= 24332 1
+ 48 0
+ 2105 0
= 24335 1
add0 48
law 24337
subst 24336 48 0 2309 24338
mulS 0 1
law 24340
subst 24333 24334 0 24339 24341
intro 24342
gen 24343
mp 24328 24331 24344
mp 50 24324 24345
intro 24346
= 128 25
imp 24348 4279
= 143 8
imp 24350 4357
all 24351
spec 40 17 2309
spec 24352 5 24353
spec 24349 1 24354
spec 14 5 12373
subst 8481 13 8 24356 2309
subst 5869 42 8 24357 5182
mp 36 24355 24358
intro 24359
gen 24360
gen 24361
gen 24362
mp 47 24347 24363
intro 24364
+ 17 208
= 24366 23196
imp 24367 37
imp 38 24368
all 24369
= 2499 4248
imp 24371 119
ind 38
subst 23912 4248 1 12379 2309
subst 1958 2499 1 24374 5983
intro 24375
mp 24372 24373 24376
= 23242 9
inj 25 8
law 24379
= 9600 1
subst 24381 23196 9 24155 2309
= 1 9600
addS 17 1
law 24384
refl 24366
law 24386
subst 24383 24366 23242 24385 24387
subst 23244 24366 9 24382 24388
mp 24378 24380 24389
mp 36 2309 24390
intro 24391
intro 24392
gen 24393
mp 24370 24377 24394
gen 24395
gen 24396
mp 41 24365 24397
intro 24398
+ 127 18
= 24400 1
+ 2030 5
= 24402 1
+ 278 1
= 2047 18966
spec 3137 17 3138
spec 24405 1 24406
= 24402 13
refl 19
law 24409
subst 24408 18 278 5610 24410
subst 24403 24404 31 24407 24411
= 1 24402
+ 2030 1
= 24414 18965
spec 6178 5 6179
spec 24415 1 24416
subst 24413 19 20 24417 24410
subst 24401 19 31 24412 24418
gen 24419
gen 24420
gen 24421
mp 35 24399 24422
intro 24423
+ 17 13
+ 150 17
= 1 24426
spec 6178 1 6179
spec 3136 5 24428
refl 26
law 24430
subst 24427 26 24425 24429 24431
= 24400 128
refl 20
law 24434
subst 24433 8 13 7117 24435
subst 24401 24425 26 24432 24436
subst 24403 20 26 24437 24417
gen 24438
gen 24439
gen 24440
mp 30 24424 24441
intro 24442
+ 18 208
+ 17 23196
= 24444 24445
imp 21 24446
all 24447
+ 8 0
+ 5 4248
= 24449 24450
ind 21
+ 18 0
= 24453 1
= 18 25
= 1 2499
refl 4248
law 24457
subst 24456 4248 1 12379 24458
subst 24455 1 4248 24459 5985
add0 8
law 24461
subst 24454 8 24450 24460 24462
mp 24451 24452 24463
+ 2030 6
= 24465 1
s 19
s 24402
= 24468 1
s 20
s 24400
= 24471 1
+ 17 9
+ 127 15333
= 24474 128
= 1 23210
subst 24476 23196 9 24155 23219
refl 24473
law 24478
subst 24475 9 23196 24477 24479
= 1 24474
addS 17 8
law 24482
subst 24481 24473 24470 24483 24479
subst 24472 24473 24445 24480 24484
= 24468 208
refl 24467
law 24487
subst 24486 19 20 2309 24488
subst 24469 24470 24445 24485 24489
addS 18 1
law 24491
subst 24466 24467 24445 24490 24492
intro 24493
gen 24494
mp 24448 24464 24495
gen 24496
gen 24497
mp 24 24443 24498
intro 24499
= 23196 20720
imp 14 24501
all 24502
= 4248 2
ind 14
= 1 10365
refl 2
law 24507
subst 24506 2 1 6551 24508
subst 23910 1 2 24509 12379
mp 24504 24505 24510
= 15333 1
s 13
= 1 20723
spec 11 1 2309
spec 10 5 24515
subst 24514 20720 24513 24516 20748
= 15333 208
refl 9
law 24519
subst 24518 8 13 2309 24520
subst 24512 24513 20720 24517 24521
subst 23211 9 20720 24522 24155
intro 24523
gen 24524
mp 24503 24511 24525
gen 24526
mp 16 24500 24527
intro 24528
+ 6 208
s 23196
= 24530 24531
imp 10 24532
all 24533
+ 208 0
= 24535 12376
ind 10
+ 6 0
= 24538 1
subst 23151 1 4248 24459 23173
add0 208
law 24541
subst 24539 208 12376 24540 24542
mp 24536 24537 24543
+ 183 6
= 24545 1
s 7
s 20726
= 24548 1
s 9
s 15333
= 24551 208
refl 24550
law 24553
subst 24552 9 23196 24477 24554
= 24548 208
refl 24547
law 24557
subst 24556 7 9 2309 24558
subst 24549 24550 24531 24555 24559
addS 6 1
law 24561
subst 24546 24547 24531 24560 24562
intro 24563
gen 24564
mp 24534 24544 24565
gen 24566
mp 12 24529 24567
intro 24568
+ 0 208
= 24570 208
imp 3 24571
all 24572
= 4245 0
ind 3
mp 24574 24575 4247
+ 0 6
= 24577 1
s 2
s 10365
= 24580 208
refl 24579
law 24582
subst 24581 2 1 2309 24583
addS 0 1
law 24585
subst 24578 24579 208 24584 24586
intro 24587
gen 24588
mp 24573 24576 24589
mp 4 24569 24590"
run_cmd InfSubsetMeta.Checked.install ``target ``certificate `InfSubsetReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ InfSubsetKernel.Derives .pa [] target :=
  (InfSubsetKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : InfSubsetKernel.Env) : InfSubsetKernel.Holds ρ target :=
  InfSubsetKernel.accept_sound verified ρ
theorem paConsistent : ¬ InfSubsetKernel.Derives .pa [] .bot := InfSubsetKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → (n6 = (n5 + n4))) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → (n7 = (n6 + n5))) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → (n7 = (n6 + n5))) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) :=
  InfSubsetKernel.export_negative verified InfSubsetKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → (n6 = (n5 + n4))) ∧ ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → False) → (n6 = n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → (n7 = (n6 + n5))) ∧ ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → False) → (n7 = n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → (n7 = (n6 + n5))) ∧ ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → False) → (n7 = n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))))))))))))))))) :=
  InfSubsetKernel.export_correct verified InfSubsetKernel.emptyEnv em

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
end InfSubsetReplay
