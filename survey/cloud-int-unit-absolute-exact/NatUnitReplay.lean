-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact NatUnitReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PeanisUnitPA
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

end PeanisUnitPA



namespace PeanisUnitPA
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

end PeanisUnitPA



namespace PeanisUnitPA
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

end PeanisUnitPA



namespace PeanisUnitPA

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

end PeanisUnitPA



namespace PeanisUnitPA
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

end PeanisUnitPA



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PeanisUnitPA.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PeanisUnitPA.Term.var
  | "z" => some ``PeanisUnitPA.Term.zero
  | "s" => some ``PeanisUnitPA.Term.succ
  | "+" => some ``PeanisUnitPA.Term.add
  | "*" => some ``PeanisUnitPA.Term.mul
  | "bot" => some ``PeanisUnitPA.Form.bot
  | "=" => some ``PeanisUnitPA.Form.eq
  | "in" => some ``PeanisUnitPA.Form.mem
  | "imp" => some ``PeanisUnitPA.Form.imp
  | "all" => some ``PeanisUnitPA.Form.allN
  | "allS" => some ``PeanisUnitPA.Form.allS
  | "refl" => some ``PeanisUnitPA.Law.refl
  | "inj" => some ``PeanisUnitPA.Law.injective
  | "nz" => some ``PeanisUnitPA.Law.nonzero
  | "add0" => some ``PeanisUnitPA.Law.addZero
  | "addS" => some ``PeanisUnitPA.Law.addSucc
  | "mul0" => some ``PeanisUnitPA.Law.mulZero
  | "mulS" => some ``PeanisUnitPA.Law.mulSucc
  | "?" => some ``PeanisUnitPA.Proof.hole
  | "hyp" => some ``PeanisUnitPA.Proof.hyp
  | "law" => some ``PeanisUnitPA.Proof.law
  | "intro" => some ``PeanisUnitPA.Proof.intro
  | "mp" => some ``PeanisUnitPA.Proof.app
  | "dne" => some ``PeanisUnitPA.Proof.dne
  | "gen" => some ``PeanisUnitPA.Proof.genN
  | "genS" => some ``PeanisUnitPA.Proof.genS
  | "spec" => some ``PeanisUnitPA.Proof.specN
  | "specS" => some ``PeanisUnitPA.Proof.specS
  | "subst" => some ``PeanisUnitPA.Proof.subst
  | "ind" => some ``PeanisUnitPA.Proof.ind
  | "comp" => some ``PeanisUnitPA.Proof.comp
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

end PeanisUnitPA.Export



namespace PeanisUnitMeta.Direct
open PeanisUnitPA Lean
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
  | term (t : PeanisUnitPA.Term)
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

def termM : PeanisUnitPA.Term → M Expr
  | .var n => do aM ``PeanisUnitPA.Term.var #[← natM n]
  | .zero => cM ``PeanisUnitPA.Term.zero
  | .succ x => do aM ``PeanisUnitPA.Term.succ #[← termM x]
  | .add x y => do aM ``PeanisUnitPA.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PeanisUnitPA.Term.mul #[← termM x,← termM y]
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

end PeanisUnitMeta.Direct

open PeanisUnitPA Lean
namespace PeanisUnitMeta.Checked
open PeanisUnitMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PeanisUnitPA.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : PeanisUnitPA.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PeanisUnitPA.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PeanisUnitMeta.Checked

namespace PeanisUnitMeta.Checked
open PeanisUnitPA Lean Direct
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
end PeanisUnitMeta.Checked



namespace NatUnitReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PeanisUnitPA.Form :=
  peanis_table% "v n1
v n0
* 0 1
z
s 3
= 2 4
= 0 4
= 1 4
bot
imp 7 8
imp 6 9
imp 10 8
imp 5 11
all 12
all 13
+ 0 1
= 15 3
= 0 3
= 1 3
imp 18 8
imp 17 19
imp 20 8
imp 16 21
all 22
all 23
imp 5 8
all 25
imp 26 8
imp 27 7
imp 7 27
imp 29 8
imp 28 30
imp 31 8
all 32
imp 16 8
all 34
imp 35 8
imp 36 18
imp 18 36
imp 38 8
imp 37 39
imp 40 8
all 41
v n3
* 0 43
v n2
* 1 45
+ 44 46
= 47 4
imp 48 8
all 49
imp 50 8
imp 51 8
all 52
imp 53 8
imp 6 8
imp 55 7
imp 54 56
imp 56 54
imp 58 8
imp 57 59
imp 60 8
all 61
all 62
imp 63 8
imp 42 64
imp 65 8
imp 66 8
imp 33 67
imp 68 8
imp 69 8
imp 24 70
imp 71 8
imp 72 8
imp 14 73
imp 74 8"
noncomputable def certificate : PeanisUnitPA.Proof :=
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
= 55 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
* 121 17
+ 127 1
* 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
= 7 5
imp 140 83
all 141
imp 142 83
imp 143 83
all 144
= 1 0
imp 146 83
s 1
= 5 148
imp 149 83
all 150
imp 151 83
imp 147 152
all 153
imp 98 83
s 17
+ 156 1
= 157 5
imp 158 83
all 159
imp 160 83
imp 155 161
imp 102 162
all 163
all 164
= 8 17
imp 166 83
all 167
imp 168 83
imp 169 98
imp 102 170
all 171
all 172
+ 51 1
= 174 5
imp 175 83
all 176
imp 177 83
= 25 69
imp 179 83
all 180
imp 181 83
imp 178 182
all 183
all 184
= 70 5
imp 186 83
all 187
imp 188 83
imp 147 102
imp 189 190
all 191
all 192
= 48 5
imp 194 83
all 195
imp 196 83
imp 197 146
all 198
= 59 17
imp 200 83
all 201
imp 202 83
imp 203 98
imp 189 204
all 205
all 206
= 59 51
imp 208 83
all 209
imp 210 83
= 1 51
imp 211 212
all 213
= 5 51
imp 212 83
imp 215 216
imp 217 83
imp 208 218
all 219
all 220
= 8 0
imp 222 83
all 223
imp 224 83
imp 225 146
all 226
= 5 0
imp 228 147
imp 229 83
imp 222 230
all 231
all 232
imp 212 211
imp 234 83
imp 213 235
imp 236 83
all 237
imp 146 225
imp 239 83
imp 226 240
imp 241 83
all 242
* 5 106
* 1 17
+ 244 245
= 246 51
= 106 51
imp 248 83
= 17 51
imp 249 250
imp 247 251
all 252
all 253
all 254
all 255
imp 247 83
all 257
imp 258 83
imp 259 83
all 260
imp 261 83
imp 215 83
imp 263 212
imp 262 264
imp 264 262
imp 266 83
imp 265 267
imp 268 83
all 269
all 270
imp 271 83
imp 243 272
imp 273 83
imp 274 83
imp 238 275
imp 276 83
imp 277 83
imp 233 278
imp 279 83
hyp
mp 221 281 281
mp 233 281 281
mp 238 281 281
mp 243 281 281
mp 271 285 281
intro 286
mp 274 284 287
intro 288
mp 277 283 289
intro 290
mp 280 282 291
intro 292
intro 293
imp 250 83
imp 295 215
* 17 121
* 1 106
+ 297 298
= 299 51
= 121 51
imp 301 83
imp 302 248
imp 300 303
v n5
* 5 305
* 1 121
+ 306 307
= 308 51
= 305 51
imp 310 83
imp 311 301
imp 309 312
all 313
v n6
* 5 315
+ 316 245
= 317 51
= 315 51
imp 319 83
imp 320 250
imp 318 321
all 322
all 323
spec 255 106 281
spec 324 17 325
spec 314 5 326
spec 304 1 327
mp 247 328 281
mp 251 281 329
intro 330
gen 331
mp 258 281 332
intro 333
dne 334
mp 296 281 335
intro 336
gen 337
mp 261 281 338
intro 339
dne 340
intro 341
mp 265 281 342
* 0 17
+ 344 64
= 345 51
imp 346 83
all 347
imp 348 83
spec 260 0 281
* 0 5
+ 351 55
= 352 51
spec 347 51 281
* 51 5
+ 344 355
= 356 1
spec 3 1 281
+ 0 55
+ 0 355
= 360 2
spec 56 1 281
refl 359
law 363
subst 361 55 1 362 364
+ 1 355
= 356 366
spec 49 5 281
refl 352
law 369
subst 367 351 0 368 370
subst 357 359 2 365 371
subst 357 2 1 358 372
subst 357 1 51 281 373
mp 353 354 374
intro 375
mp 349 350 376
intro 377
intro 378
mp 263 281 281
mp 212 379 380
mp 262 281 381
intro 382
* 51 17
+ 384 64
= 385 51
imp 386 83
all 387
imp 388 83
spec 260 51 281
+ 355 48
= 391 51
spec 387 0 281
+ 384 351
= 394 1
+ 5 0
add0 5
law 397
+ 5 48
+ 17 351
= 400 25
spec 49 1 281
refl 399
law 403
subst 401 48 0 402 404
+ 1 351
= 394 406
spec 56 5 281
refl 391
law 409
subst 407 355 5 408 410
subst 395 399 396 405 411
subst 395 396 5 398 412
subst 395 5 51 281 413
mp 392 393 414
intro 415
mp 389 390 416
intro 417
mp 262 281 418
intro 419
mp 263 383 420
intro 421
dne 422
intro 423
mp 266 343 424
intro 425
gen 426
gen 427
mp 271 294 428
intro 429
= 244 0
imp 431 83
= 244 51
* 121 1
= 434 51
imp 435 83
all 436
imp 437 83
spec 213 106 281
= 129 51
spec 436 5 281
= 127 1
= 434 307
spec 66 106 281
spec 443 5 444
subst 442 244 51 281 445
mp 440 441 446
intro 447
mp 438 439 448
mp 248 281 449
intro 450
dne 451
intro 452
= 174 297
imp 454 83
all 455
imp 456 83
+ 297 1
= 458 51
imp 459 83
all 460
imp 461 83
* 106 305
+ 463 1
= 464 5
imp 465 83
all 466
imp 467 83
= 8 463
imp 469 83
all 470
imp 471 83
= 297 1
imp 472 473
imp 468 474
spec 172 244 281
spec 475 51 476
spec 460 245 281
mp 247 478 281
intro 479
mp 462 477 480
= 0 244
imp 482 83
= 2 297
imp 484 83
all 485
imp 486 83
= 0 1
imp 488 83
imp 489 178
imp 96 490
spec 164 0 281
spec 491 244 492
spec 96 244 281
mp 487 493 494
refl 0
law 496
subst 146 0 244 281 497
mp 431 281 498
intro 499
mp 483 495 500
mp 457 481 501
mp 433 453 502
mp 250 281 503
intro 504
* 106 1
= 506 51
imp 507 83
all 508
imp 509 83
spec 213 17 281
= 70 51
spec 508 1 281
= 129 1
= 244 1
+ 0 245
+ 0 244
+ 1 244
= 517 518
= 1 297
refl 244
law 521
subst 520 244 0 281 522
refl 516
law 524
subst 519 0 244 523 525
= 1 517
spec 3 245 281
subst 527 516 245 528 525
subst 515 516 246 526 529
subst 515 246 51 281 530
= 506 298
spec 66 17 281
spec 532 1 533
subst 514 245 51 531 534
mp 512 513 535
intro 536
mp 510 511 537
mp 250 281 538
intro 539
mp 432 505 540
intro 541
dne 542
intro 543
intro 544
gen 545
gen 546
gen 547
gen 548
mp 256 430 549
intro 550
= 25 0
= 17 0
imp 553 147
imp 554 83
imp 552 555
spec 232 5 281
spec 556 1 557
mp 222 558 281
mp 228 281 281
intro 560
intro 561
mp 229 559 562
intro 563
dne 564
mp 228 281 565
intro 566
gen 567
mp 224 281 568
intro 569
dne 570
intro 571
mp 226 281 572
+ 1 0
= 574 0
spec 223 0 281
= 396 1
add0 1
law 578
subst 577 1 0 281 579
mp 575 576 580
intro 581
intro 582
mp 239 573 583
intro 584
gen 585
mp 243 551 586
intro 587
imp 250 216
imp 589 83
imp 512 590
spec 220 5 281
spec 591 1 592
mp 208 593 281
mp 215 281 281
intro 595
intro 596
mp 217 594 597
intro 598
dne 599
mp 215 281 600
intro 601
gen 602
mp 210 281 603
intro 604
dne 605
intro 606
mp 213 281 607
= 52 51
spec 209 51 281
* 5 51
= 611 1
spec 53 1 281
subst 612 1 51 281 613
mp 609 610 614
intro 615
intro 616
mp 234 608 617
intro 618
gen 619
mp 238 588 620
intro 621
imp 552 83
all 623
imp 624 83
spec 226 5 281
spec 623 1 281
mp 222 627 281
intro 628
mp 625 626 629
mp 228 281 630
spec 226 1 281
= 13 0
spec 223 5 281
+ 5 17
= 635 1
= 1 18
= 25 42
spec 15 5 281
spec 638 1 639
refl 8
law 641
subst 637 8 13 640 642
subst 636 8 0 281 643
mp 633 634 644
intro 645
mp 225 632 646
mp 146 631 647
intro 648
intro 649
gen 650
gen 651
mp 233 622 652
intro 653
spec 172 1 281
spec 171 0 655
mp 225 656 281
spec 96 1 281
mp 96 657 658
intro 659
gen 660
mp 227 654 661
intro 662
imp 512 83
all 664
imp 665 83
spec 213 5 281
spec 664 1 281
mp 208 668 281
intro 669
mp 666 667 670
mp 215 281 671
spec 213 1 281
= 64 51
spec 209 5 281
* 5 17
= 676 1
= 1 69
= 70 245
spec 66 5 281
spec 679 1 680
refl 59
law 682
subst 678 59 64 681 683
subst 677 59 51 281 684
mp 674 675 685
intro 686
mp 211 673 687
mp 212 672 688
intro 689
intro 690
gen 691
gen 692
mp 221 663 693
intro 694
spec 206 1 281
spec 205 51 696
mp 211 697 281
spec 86 1 281
mp 86 698 699
intro 700
gen 701
mp 214 695 702
intro 703
imp 228 83
= 8 106
imp 706 83
all 707
imp 708 83
= 17 1
imp 709 710
imp 115 711
spec 172 5 281
spec 712 1 713
= 506 5
imp 715 83
all 716
imp 717 83
imp 147 115
imp 718 719
spec 192 5 281
spec 720 1 721
mp 189 722 281
mp 147 723 281
mp 102 714 724
spec 192 1 281
spec 191 5 726
mp 203 727 281
mp 705 728 281
mp 169 725 729
mp 98 281 730
intro 731
= 1 5
= 1 17
refl 5
law 735
subst 734 5 0 281 736
subst 98 0 5 737 281
intro 738
= 48 17
imp 740 83
all 741
imp 742 83
spec 198 5 281
= 59 106
imp 745 83
all 746
imp 747 83
subst 748 1 0 281 281
mp 743 744 749
mp 228 739 750
refl 1
law 752
subst 733 1 5 751 753
mp 98 281 754
intro 755
mp 147 732 756
intro 757
dne 758
mp 98 281 759
intro 760
subst 733 1 0 281 753
subst 710 0 1 762 281
intro 763
spec 198 1 281
subst 203 5 0 281 281
mp 197 765 766
mp 146 764 767
mp 98 281 768
intro 769
mp 705 761 770
intro 771
dne 772
intro 773
intro 774
gen 775
gen 776
mp 207 704 777
intro 778
= 1 351
refl 48
law 781
subst 780 48 5 281 782
subst 710 48 0 402 783
mp 228 281 784
intro 785
gen 786
mp 196 281 787
intro 788
dne 789
intro 790
gen 791
mp 199 779 792
intro 793
+ 129 1
= 795 17
imp 796 83
all 797
imp 798 83
= 107 129
imp 800 83
all 801
imp 802 83
= 122 127
imp 804 83
all 805
imp 806 83
= 128 5
imp 808 83
all 809
imp 810 83
= 122 5
imp 812 83
all 813
imp 814 83
imp 811 815
imp 807 816
+ 305 1
= 818 17
imp 819 83
all 820
imp 821 83
= 818 5
imp 823 83
all 824
imp 825 83
imp 102 826
imp 822 827
all 828
spec 119 17 281
spec 829 70 830
spec 817 5 831
* 121 5
= 122 833
imp 834 83
all 835
imp 836 83
imp 178 837
spec 184 17 281
spec 838 1 839
spec 491 1 492
mp 96 841 658
subst 146 0 1 281 497
mp 146 281 843
intro 844
mp 489 842 845
mp 178 840 846
mp 803 832 847
imp 514 811
spec 104 70 281
spec 849 5 850
mp 186 851 281
mp 799 848 852
intro 853
* 17 0
mul0 17
law 856
= 129 506
refl 70
law 859
subst 858 1 0 281 860
subst 514 855 0 857 861
= 1 129
subst 863 70 5 281 860
subst 710 70 0 862 864
mp 228 281 865
intro 866
mp 147 854 867
mp 111 281 868
intro 869
gen 870
mp 188 281 871
intro 872
dne 873
intro 874
intro 875
gen 876
gen 877
mp 193 794 878
intro 879
* 17 51
+ 881 1
= 882 69
imp 883 83
all 884
imp 885 83
= 25 881
imp 887 83
all 888
imp 889 83
* 106 51
= 107 891
imp 892 83
all 893
imp 894 83
+ 891 1
= 896 5
imp 897 83
all 898
imp 899 83
imp 900 115
imp 895 901
= 122 17
imp 903 83
all 904
imp 905 83
imp 102 815
imp 906 907
all 908
spec 119 5 281
spec 909 611 910
spec 902 59 911
= 5 611
imp 710 115
spec 104 5 281
spec 914 611 915
= 1 881
spec 53 5 281
refl 611
law 919
subst 917 611 5 918 920
mp 913 916 921
mp 890 912 922
= 25 17
imp 924 83
all 925
imp 926 83
= 107 106
imp 928 83
all 929
imp 930 83
= 896 129
imp 932 83
all 933
imp 934 83
imp 178 935
imp 931 936
= 122 121
imp 938 83
all 939
imp 940 83
= 128 833
imp 942 83
all 943
imp 944 83
imp 102 945
imp 941 946
all 947
= 818 106
imp 949 83
all 950
imp 951 83
* 305 17
+ 953 1
= 954 129
imp 955 83
all 956
imp 957 83
imp 102 958
imp 952 959
all 960
all 961
spec 138 5 281
spec 962 5 963
spec 948 51 964
spec 937 1 965
spec 91 5 281
mp 927 966 967
mp 178 968 281
mp 886 923 969
intro 970
gen 971
gen 972
mp 185 880 973
intro 974
= 157 17
imp 976 83
all 977
imp 978 83
spec 144 5 281
s 106
+ 981 1
= 982 17
imp 983 83
all 984
imp 985 83
= 982 5
imp 987 83
all 988
imp 989 83
imp 102 990
imp 986 991
s 121
+ 993 1
= 994 17
imp 995 83
all 996
imp 997 83
= 994 5
imp 999 83
all 1000
imp 1001 83
imp 102 1002
imp 998 1003
all 1004
spec 119 6 281
spec 1005 1 1006
spec 992 5 1007
imp 710 83
imp 1009 990
imp 115 1010
spec 164 5 281
spec 1011 1 1012
mp 102 1013 281
mp 155 1014 281
mp 161 1008 1015
mp 169 1016 281
mp 979 980 1017
intro 1018
dne 1019
intro 1020
intro 1021
gen 1022
gen 1023
mp 173 975 1024
intro 1025
spec 153 1 281
mp 147 1027 281
= 994 106
imp 1029 83
all 1030
imp 1031 83
spec 1030 1 281
+ 993 5
= 1034 1
+ 106 5
= 1 106
+ 121 17
= 1 1038
refl 1036
law 1040
subst 1039 1036 17 281 1041
refl 17
law 1043
subst 1037 17 1036 1042 1044
= 1034 122
subst 734 5 148 281 736
+ 1 106
+ 51 1048
+ 106 148
+ 121 6
= 1 1051
= 1051 1
+ 106 174
+ 51 5
+ 121 1055
= 1056 1
+ 51 107
+ 121 5
+ 51 1059
= 1060 174
+ 1 121
= 122 1062
spec 15 106 281
spec 1063 1 1064
refl 1058
law 1066
subst 1061 107 1048 1065 1067
+ 121 174
+ 51 122
= 1069 1070
+ 305 8
+ 5 818
= 1072 1073
all 1074
spec 34 106 281
spec 1075 51 1076
spec 1071 1 1077
subst 1057 1058 1049 1068 1078
= 1051 122
= 6 1
+ 1 51
spec 15 1 281
spec 14 51 1083
+ 5 51
= 1 1085
= 1085 1
s 574
s 396
= 1089 148
refl 1088
law 1091
subst 1090 574 1 579 1092
addS 1 0
law 1094
subst 1087 1088 148 1093 1095
refl 1082
law 1097
subst 1086 1082 148 1096 1098
subst 1081 1082 174 1084 1099
refl 1050
law 1101
subst 1080 148 174 1100 1102
subst 1053 1054 1049 1079 1103
subst 1052 1050 1049 1104 1102
+ 51 106
+ 1106 1
+ 51 121
+ 1108 5
= 1109 1
+ 1108 1
= 1111 1070
+ 1055 1
+ 51 8
= 1113 1114
all 1115
spec 23 51 281
spec 1116 106 1117
spec 1112 1 1118
subst 1110 1058 1049 1068 1119
= 1034 13
= 993 1
+ 106 51
spec 1063 51 1064
+ 121 51
= 1 1125
= 1125 1
+ 106 0
s 1128
+ 121 0
s 1130
= 1131 148
add0 106
law 1133
refl 1129
law 1135
subst 1132 1128 106 1134 1136
addS 106 0
law 1138
subst 1127 1129 981 1137 1139
refl 1123
law 1141
subst 1126 1123 981 1140 1142
subst 1122 1123 1106 1124 1143
refl 982
law 1145
subst 1121 981 1106 1144 1146
subst 1035 1107 1049 1120 1147
subst 1035 1049 1050 1105 1148
subst 1046 148 5 1047 1149
subst 1035 1036 17 1045 1150
mp 983 1033 1151
intro 1152
mp 1032 281 1153
intro 1154
gen 1155
mp 151 1028 1156
intro 1157
dne 1158
mp 986 281 1159
intro 1160
= 106 1
= 106 107
= 1 1128
+ 17 0
add0 17
law 1166
refl 1165
law 1168
subst 1164 1165 17 1167 1169
subst 1163 0 1 762 1170
subst 1162 25 5 281 1171
mp 37 281 1172
intro 1173
dne 1174
mp 986 281 1175
intro 1176
mp 147 1161 1177
intro 1178
dne 1179
mp 986 281 1180
intro 1181
gen 1182
mp 101 281 1183
intro 1184
dne 1185
intro 1186
intro 1187
gen 1188
gen 1189
mp 165 1026 1190
intro 1191
= 148 0
imp 1193 83
= 6 148
imp 1195 83
all 1196
imp 1197 83
imp 1194 1198
imp 153 1199
all 1200
= 0 0
imp 1202 83
= 0 148
imp 1204 83
all 1205
imp 1206 83
imp 1203 1207
ind 153
mp 1202 281 497
intro 1210
dne 1211
intro 1212
mp 1208 1209 1213
= 148 148
spec 1196 1 281
refl 148
law 1217
mp 1215 1216 1218
intro 1219
intro 1220
intro 1221
gen 1222
mp 1201 1214 1223
mp 154 1192 1224
intro 1225
nz 1
law 1227
+ 5 148
= 1229 396
+ 1 6
= 1231 574
= 6 0
imp 1232 1233
+ 1 156
= 1235 13
= 156 5
imp 1236 1237
all 1238
spec 46 148 281
spec 1239 0 1240
spec 1234 5 1241
+ 17 6
= 1243 1
+ 156 5
= 1245 1
= 1 1165
refl 396
law 1248
subst 1247 396 5 398 1249
subst 1246 5 396 1250 281
+ 51 13
= 1 1245
+ 51 17
+ 1254 5
= 1255 1
+ 51 18
= 1257 174
refl 1114
law 1259
subst 1258 8 13 640 1260
+ 1254 1
+ 51 25
= 1262 1263
spec 1116 5 1117
spec 1264 1 1265
subst 1256 1114 1252 1261 1266
= 1245 13
= 156 1
spec 638 51 639
+ 17 51
= 1 1271
= 1271 1
s 1165
= 1274 148
refl 1089
law 1276
subst 1275 396 5 398 1277
addS 5 0
law 1279
subst 1273 1089 6 1278 1280
refl 1085
law 1282
subst 1272 1085 6 1281 1283
subst 1269 1085 1055 1270 1284
refl 7
law 1286
subst 1268 6 1055 1285 1287
subst 1246 1113 1252 1267 1288
subst 1253 7 1252 1289 1287
+ 5 174
+ 17 1055
= 1292 1
+ 17 174
= 1294 1263
+ 106 8
+ 5 107
= 1296 1297
all 1298
spec 34 5 281
spec 1299 51 1300
spec 1295 1 1301
subst 1293 1114 1252 1261 1302
= 1243 25
refl 1229
law 1305
subst 1304 148 174 1100 1306
subst 1244 1291 1252 1303 1307
subst 1244 1252 7 1290 1308
subst 1244 7 396 1251 1309
mp 1230 1242 1310
mp 1193 1228 1311
mp 83 281 1312
intro 1313
gen 1314
mp 142 281 1315
intro 1316
dne 1317
intro 1318
gen 1319
mp 145 1226 1320
intro 1321
* 305 106
+ 1323 1
= 1324 127
imp 1325 83
all 1326
imp 1327 83
* 315 121
+ 1329 1
= 1330 1323
imp 1331 83
all 1332
imp 1333 83
+ 244 434
+ 1323 1335
= 1336 127
spec 1332 1335 281
+ 297 64
+ 1329 1339
= 1340 298
+ 305 5
= 1 305
+ 315 17
= 1 1344
refl 1342
law 1346
subst 1345 1342 121 281 1347
refl 121
law 1349
subst 1343 121 1342 1348 1350
* 1344 5
+ 297 1352
+ 1329 1353
* 1344 1
= 1354 1355
= 1 1059
refl 107
law 1358
subst 1357 107 17 281 1359
subst 1037 17 107 1360 1044
= 1354 1
* 1 305
+ 244 463
+ 1363 1364
+ 64 1365
* 1342 107
* 1344 1059
= 1 1368
= 1368 1
+ 5 305
* 1371 1048
+ 17 315
+ 5 121
* 1373 1374
= 1375 1
+ 64 244
+ 1363 463
+ 1377 1378
+ 676 297
* 121 315
+ 316 1381
+ 1380 1382
= 1383 1
+ 244 1378
+ 64 1385
+ 297 1382
+ 676 1387
+ 676 1
= 1388 1389
+ 316 1
+ 297 1391
+ 316 458
= 1392 1393
+ 463 8
+ 5 464
= 1395 1396
all 1397
spec 34 244 281
spec 1398 1363 1399
spec 1394 463 1400
refl 1386
law 1402
subst 1390 1385 1365 1401 1403
+ 1380 1
+ 676 458
= 1405 1406
* 17 106
+ 1408 5
+ 1409 1
+ 1408 8
= 1410 1411
all 1412
spec 23 64 281
spec 1413 244 1414
spec 1407 1378 1415
subst 1384 1386 1366 1404 1416
* 5 1048
* 305 1048
+ 1418 1419
* 17 1374
* 315 1374
+ 1421 1422
= 1423 1
+ 1377 1419
+ 1380 1422
= 1426 1405
= 1422 1
* 305 1
+ 1429 1323
* 315 5
+ 1431 1329
= 1432 1
+ 1363 1323
+ 316 1329
= 1435 1391
* 315 1
* 1 315
= 1437 1438
spec 66 305 281
spec 1439 106 1440
refl 1434
law 1442
subst 1436 1323 463 1441 1443
+ 1 1329
= 1432 1445
spec 1439 1 1440
refl 1430
law 1448
subst 1446 1429 1363 1447 1449
subst 1433 1434 1378 1444 1450
* 315 8
+ 1431 1437
= 1452 1453
v n7
* 1455 8
* 1455 5
* 1455 1
+ 1457 1458
= 1456 1459
all 1460
spec 74 305 281
spec 1461 1 1462
spec 1454 106 1463
subst 1428 1430 1378 1451 1464
refl 1425
law 1466
subst 1427 1419 1378 1465 1467
+ 1 1422
= 1423 1469
= 1421 1
+ 59 244
+ 69 297
+ 1 297
= 1473 1474
refl 1472
law 1476
subst 1475 59 64 681 1477
* 106 8
+ 129 506
= 1479 1480
all 1481
spec 74 5 281
spec 1482 1 1483
spec 72 106 1484
subst 1471 1472 1377 1478 1485
refl 1420
law 1487
subst 1470 1418 1377 1486 1488
subst 1424 1425 1379 1468 1489
* 1373 1
+ 70 1437
= 1491 1492
* 1036 1
+ 506 59
= 1494 1495
all 1496
spec 80 5 281
spec 1497 305 1498
spec 1493 1048 1499
subst 1376 1420 1379 1490 1500
subst 1376 1379 1366 1417 1501
* 1371 107
* 1373 1059
= 1504 1491
refl 1503
law 1506
subst 1505 107 1048 1065 1507
* 1 1059
= 1368 1509
+ 315 1
+ 1 315
= 1511 1512
spec 15 305 281
spec 1513 5 1514
refl 1367
law 1516
subst 1510 1342 1371 1515 1517
subst 1370 1503 1372 1508 1518
subst 1370 1372 1366 1502 1519
subst 1369 1367 1366 1520 1517
+ 1363 244
+ 64 1522
+ 463 1523
+ 316 297
+ 676 1525
+ 1381 1526
= 1527 1
+ 463 1522
+ 64 1529
+ 1381 1525
+ 676 1531
= 1532 1389
= 1531 1
+ 463 244
+ 1363 1535
+ 1381 297
+ 316 1537
= 1538 1391
+ 1381 1
+ 1 1381
= 1540 1541
spec 15 463 281
spec 1542 244 1543
refl 1536
law 1545
subst 1539 1535 1364 1544 1546
+ 1381 1391
+ 316 1540
= 1548 1549
* 305 1455
+ 1551 8
+ 1551 1
+ 5 1553
= 1552 1554
all 1555
spec 34 463 281
spec 1556 1363 1557
spec 1550 244 1558
subst 1534 1536 1365 1547 1559
refl 1530
law 1561
subst 1533 1529 1365 1560 1562
+ 1381 1389
+ 676 1540
= 1564 1565
spec 1556 64 1557
spec 1566 1522 1567
subst 1528 1530 1366 1563 1568
* 1342 1
+ 244 1570
+ 463 1571
+ 1381 1353
= 1573 1540
= 1353 1
+ 64 1363
+ 244 1576
+ 676 316
+ 297 1578
= 1579 1
+ 244 1363
+ 64 1581
+ 297 316
+ 676 1583
= 1584 1389
= 458 1474
spec 15 244 281
spec 1586 1363 1587
refl 1582
law 1589
subst 1585 1581 1522 1588 1590
+ 297 1389
= 1592 1406
spec 1398 64 1399
spec 1593 1363 1594
subst 1580 1582 1523 1591 1595
= 1353 458
= 1352 1
* 1371 1
* 1373 5
= 1600 1
+ 59 1429
+ 69 1431
= 1603 1
+ 64 1429
+ 676 1431
= 1606 1389
refl 1605
law 1608
subst 1607 1429 1363 1447 1609
+ 1 1431
= 1603 1611
refl 1602
law 1613
subst 1612 59 64 681 1614
subst 1604 1605 1576 1610 1615
spec 1493 1 1499
subst 1601 1602 1576 1616 1617
= 1352 64
refl 1570
law 1620
subst 1619 1342 1371 1515 1621
subst 1598 1599 1576 1618 1622
refl 1571
law 1624
subst 1597 1570 1576 1623 1625
subst 1575 1577 1523 1596 1626
refl 1572
law 1628
subst 1574 1571 1523 1627 1629
+ 1 1353
= 1354 1631
+ 1323 1571
refl 1633
law 1634
subst 1632 1323 463 1441 1635
subst 1362 1572 1524 1630 1636
subst 1362 1524 1366 1569 1637
subst 1362 1366 1367 1521 1638
subst 1356 107 17 1361 1639
subst 1341 1342 121 1351 1640
mp 1337 1338 1641
intro 1642
mp 1334 281 1643
intro 1644
gen 1645
mp 110 281 1646
intro 1647
dne 1648
mp 1328 281 1649
intro 1650
gen 1651
mp 125 281 1652
intro 1653
dne 1654
intro 1655
intro 1656
gen 1657
gen 1658
gen 1659
gen 1660
mp 139 1322 1661
intro 1662
+ 121 8
= 1664 17
spec 950 8 281
+ 305 18
= 1667 1
= 1667 13
= 1 121
+ 305 17
= 1 1671
refl 1059
law 1673
subst 1672 1059 106 281 1674
refl 106
law 1676
subst 1670 106 1059 1675 1677
+ 1 1374
+ 1059 1
+ 1671 5
= 1 1681
= 1681 1
+ 1374 1
+ 17 305
+ 1685 5
= 1686 1
+ 5 1062
spec 1299 1 1300
spec 32 121 1689
+ 5 122
+ 17 1342
= 1692 25
+ 1 305
= 818 1694
spec 15 121 281
spec 1695 1 1696
refl 1691
law 1698
subst 1693 122 1062 1697 1699
+ 1685 1
+ 17 818
= 1701 1702
+ 1036 1
= 1704 1296
all 1705
spec 23 5 281
spec 1706 121 1707
spec 1703 1 1708
subst 1687 1691 1688 1700 1709
subst 1687 1688 1679 1690 1710
= 1681 13
spec 1695 5 1696
refl 1680
law 1714
subst 1712 1059 1374 1713 1715
subst 1683 1684 1679 1711 1716
subst 1682 1680 1679 1717 1715
+ 121 13
+ 305 635
= 1720 1
+ 1 1059
+ 5 1671
= 1723 8
refl 1722
law 1725
subst 1724 1059 1374 1713 1726
+ 315 8
+ 5 1511
= 1728 1729
all 1730
spec 34 121 281
spec 1731 1 1732
spec 1074 5 1733
subst 1721 1722 1679 1727 1734
= 1667 818
refl 1664
law 1737
subst 1736 8 13 640 1738
subst 1668 1719 1679 1735 1739
subst 1668 1679 1680 1718 1740
subst 1669 1059 106 1678 1741
subst 1668 107 17 1361 1742
mp 1665 1666 1743
intro 1744
mp 952 281 1745
intro 1746
gen 1747
mp 110 281 1748
intro 1749
dne 1750
mp 906 281 1751
intro 1752
gen 1753
mp 110 281 1754
intro 1755
dne 1756
intro 1757
intro 1758
gen 1759
gen 1760
gen 1761
mp 120 1663 1762
intro 1763
spec 100 0 281
= 1165 1
subst 1766 5 1 281 398
mp 577 1765 1767
intro 1768
intro 1769
gen 1770
gen 1771
mp 105 1764 1772
intro 1773
spec 94 1 281
mp 3 1775 358
intro 1776
gen 1777
mp 97 1774 1778
intro 1779
= 574 1
spec 89 0 281
mp 1781 1782 579
intro 1783
gen 1784
mp 92 1780 1785
intro 1786
spec 84 1 281
mp 56 1788 362
intro 1789
gen 1790
mp 87 1787 1791
intro 1792
+ 106 17
* 1794 5
= 1795 1
* 1 18
* 5 1794
= 1798 1
+ 245 64
+ 244 676
= 1801 1
+ 70 64
+ 129 676
= 1804 795
spec 66 1 281
spec 65 5 1806
refl 1803
law 1808
subst 1805 64 59 1807 1809
+ 1 676
= 1801 1811
spec 65 17 1806
refl 1800
law 1814
subst 1812 245 70 1813 1815
subst 1802 1803 77 1810 1816
* 5 107
+ 244 59
= 1818 1819
spec 74 1 281
spec 73 17 1821
spec 1820 5 1822
subst 1799 1800 77 1817 1823
* 1794 1
* 1 1794
= 1825 1826
spec 66 18 281
spec 1827 1 1828
subst 1796 1797 77 1824 1829
gen 1830
gen 1831
gen 1832
mp 81 1793 1833
intro 1834
* 17 1229
* 17 148
+ 69 1837
= 1836 1838
imp 72 1839
all 1840
* 5 574
* 5 0
+ 59 1843
= 1842 1844
ind 72
* 17 396
= 1847 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1851 1852
= 1 855
mul0 5
law 1855
refl 1843
law 1857
subst 1854 1843 0 1856 1858
refl 1850
law 1860
subst 1853 0 1843 1859 1861
= 1 1851
add0 59
law 1864
subst 1863 1850 59 1865 1861
subst 1849 1850 1844 1862 1866
= 1847 70
refl 1842
law 1869
subst 1868 574 1 579 1870
subst 1848 59 1844 1867 1871
mp 1845 1846 1872
* 106 1243
= 1874 1
* 17 9
s 18
* 106 1877
= 1878 1
+ 68 17
* 106 18
+ 1881 106
= 1882 1
+ 71 17
* 106 17
+ 1885 129
+ 1886 106
= 1887 1
+ 70 17
+ 69 1889
+ 129 106
+ 1885 1891
+ 1885 1
= 1892 1893
* 106 6
= 1 1895
mulS 17 1
law 1897
refl 1837
law 1899
subst 1896 1837 1889 1898 1900
refl 1890
law 1902
subst 1894 1889 1837 1901 1903
+ 1886 1
+ 1885 795
= 1905 1906
* 121 106
+ 1908 5
+ 1909 1
+ 1908 8
= 1910 1911
all 1912
spec 23 69 281
spec 1913 70 1914
spec 1907 17 1915
subst 1888 1890 1838 1904 1916
= 1882 1048
refl 1880
law 1919
subst 1918 68 71 281 1920
subst 1883 1884 1838 1917 1921
mulS 17 8
law 1923
subst 1879 1880 1838 1922 1924
= 1874 506
addS 5 1
law 1927
refl 1836
law 1929
subst 1926 1229 9 1928 1930
subst 1875 1876 1838 1925 1931
intro 1932
gen 1933
mp 1841 1873 1934
gen 1935
gen 1936
mp 75 1835 1937
intro 1938
* 5 148
* 148 5
= 1940 1941
imp 65 1942
all 1943
* 1 0
= 1945 48
ind 65
= 1843 1
subst 780 48 0 402 782
mul0 1
law 1950
subst 1948 0 48 1949 1951
mp 1946 1947 1952
* 17 6
= 1954 1
+ 59 5
+ 69 17
= 1957 1
+ 64 5
* 6 17
= 1 1960
spec 62 1 281
spec 61 5 1962
refl 1941
law 1964
subst 1961 1941 1959 1963 1965
= 1957 42
refl 1956
law 1968
subst 1967 59 64 281 1969
subst 1958 1959 1941 1966 1970
mulS 5 1
law 1972
subst 1955 1956 1941 1971 1973
intro 1974
gen 1975
mp 1944 1953 1976
gen 1977
mp 67 1939 1978
intro 1979
* 6 148
+ 1940 148
= 1981 1982
imp 61 1983
all 1984
* 148 0
+ 1945 0
= 1986 1987
ind 61
* 6 0
= 1990 1
+ 1843 0
= 1 1992
add0 1945
law 1994
refl 1987
law 1996
subst 1993 1987 1945 1995 1997
= 1 1843
refl 1945
law 2000
subst 1999 1945 0 1951 2001
subst 488 1945 1987 1998 2002
mul0 148
law 2004
subst 1991 0 1987 2003 2005
mp 1988 1989 2006
* 156 6
= 2008 1
+ 58 6
* 156 5
+ 2011 156
= 2012 1
+ 60 6
+ 69 5
+ 2015 156
= 2016 1
+ 60 5
s 2018
+ 2015 17
s 2020
= 2021 1
+ 1956 1
s 2023
+ 1957 5
s 2025
= 2026 1
+ 1956 148
+ 1957 6
= 2029 1231
= 1 1954
refl 1940
law 2032
subst 2031 1940 1956 1973 2033
refl 2028
law 2035
subst 2030 1956 1940 2034 2036
= 1 2029
addS 1956 1
law 2039
subst 2038 2028 2024 2040 2036
subst 2027 2028 1982 2037 2041
= 2021 148
+ 2015 1
+ 1852 5
= 2044 2045
+ 1885 5
+ 2047 1
+ 1893 5
= 2048 2049
all 2050
spec 29 59 281
spec 2051 1 2052
spec 2046 5 2053
refl 2019
law 2055
subst 2043 2018 2023 2054 2056
subst 2022 2024 1982 2042 2057
addS 60 5
law 2059
subst 2017 2019 1982 2058 2060
= 2012 1235
refl 2010
law 2063
subst 2062 58 60 281 2064
subst 2013 2014 1982 2061 2065
mulS 6 1
law 2067
subst 2009 2010 1982 2066 2068
intro 2069
gen 2070
mp 1985 2007 2071
gen 2072
mp 63 1980 2073
intro 2074
* 51 148
= 2076 148
imp 56 2077
all 2078
* 51 0
= 2080 0
ind 56
mul0 51
law 2083
mp 2081 2082 2084
* 51 6
= 2086 1
+ 55 51
+ 355 51
= 2089 1
+ 55 0
s 2091
+ 355 0
s 2093
= 2094 1
s 55
s 355
= 2097 148
refl 2096
law 2099
subst 2098 55 1 281 2100
= 2094 148
add0 55
law 2103
refl 2092
law 2105
subst 2102 2091 55 2104 2106
subst 2095 2096 148 2101 2107
addS 55 0
law 2109
subst 2090 2092 148 2108 2110
mulS 51 1
law 2112
subst 2087 2088 148 2111 2113
intro 2114
gen 2115
mp 2079 2085 2116
mp 57 2075 2117
intro 2118
+ 1945 1
+ 1843 5
= 2121 1
= 2121 13
refl 2120
law 2124
subst 2123 1945 0 1951 2125
subst 2122 2 1 358 2126
mulS 1 0
law 2128
subst 612 2120 1 2127 2129
gen 2130
mp 54 2119 2131
intro 2132
* 0 148
= 2134 0
imp 49 2135
all 2136
* 0 0
= 2138 0
ind 49
mul0 0
law 2141
mp 2139 2140 2142
* 0 6
= 2144 1
+ 48 0
+ 351 0
= 2147 1
add0 48
law 2149
subst 2148 48 0 281 2150
mulS 0 1
law 2152
subst 2145 2146 0 2151 2153
intro 2154
gen 2155
mp 2137 2143 2156
mp 50 2133 2157
intro 2158
= 107 25
= 106 17
imp 2160 2161
= 122 8
= 121 5
imp 2163 2164
all 2165
spec 40 17 281
spec 2166 5 2167
spec 2162 1 2168
= 1036 1
+ 5 106
= 2171 1
spec 14 5 1083
subst 2172 13 8 2173 281
= 107 1048
spec 15 17 281
spec 2175 1 2176
subst 2170 42 8 2174 2177
mp 36 2169 2178
intro 2179
gen 2180
gen 2181
gen 2182
mp 47 2159 2183
intro 2184
+ 17 148
= 2186 1229
imp 2187 37
imp 38 2188
all 2189
= 396 574
imp 2191 98
ind 38
subst 1766 574 1 579 281
subst 710 396 1 2194 1250
intro 2195
mp 2192 2193 2196
s 25
= 2198 9
inj 25 8
law 2200
s 1036
= 2202 1
+ 106 6
= 2204 1
subst 2205 1229 9 1928 281
= 1 2204
addS 17 1
law 2208
refl 2186
law 2210
subst 2207 2186 2198 2209 2211
subst 2203 2186 9 2206 2212
mp 2199 2201 2213
mp 36 281 2214
intro 2215
intro 2216
gen 2217
mp 2190 2197 2218
gen 2219
gen 2220
mp 41 2185 2221
intro 2222
+ 106 18
= 2224 1
+ 1794 5
= 2226 1
+ 635 1
+ 17 106
+ 2229 1
+ 17 107
= 2230 2231
spec 1706 17 1707
spec 2232 1 2233
= 2226 13
spec 2175 5 2176
refl 19
law 2237
subst 2235 18 635 2236 2238
subst 2227 2228 31 2234 2239
= 1 2226
+ 1794 1
+ 106 25
= 2242 2243
= 1680 1664
all 2245
spec 23 17 281
spec 2246 5 2247
spec 2244 1 2248
subst 2241 19 20 2249 2238
subst 2225 19 31 2240 2250
gen 2251
gen 2252
gen 2253
mp 35 2223 2254
intro 2255
+ 17 13
+ 1036 17
= 1 2258
spec 2246 1 2247
spec 1705 5 2260
refl 26
law 2262
subst 2259 26 2257 2261 2263
= 2224 107
refl 20
law 2266
subst 2265 8 13 640 2267
subst 2225 2257 26 2264 2268
subst 2227 20 26 2269 2249
gen 2270
gen 2271
gen 2272
mp 30 2256 2273
intro 2274
+ 18 148
+ 17 1229
= 2276 2277
imp 21 2278
all 2279
+ 8 0
+ 5 574
= 2281 2282
ind 21
+ 18 0
= 2285 1
= 18 25
= 1 396
refl 574
law 2289
subst 2288 574 1 579 2290
subst 2287 1 574 2291 642
add0 8
law 2293
subst 2286 8 2282 2292 2294
mp 2283 2284 2295
+ 1794 6
= 2297 1
s 19
s 2226
= 2300 1
s 20
s 2224
= 2303 1
+ 17 9
+ 106 1877
= 2306 107
= 1 1243
subst 2308 1229 9 1928 1306
refl 2305
law 2310
subst 2307 9 1229 2309 2311
= 1 2306
addS 17 8
law 2314
subst 2313 2305 2302 2315 2311
subst 2304 2305 2277 2312 2316
= 2300 148
refl 2299
law 2319
subst 2318 19 20 281 2320
subst 2301 2302 2277 2317 2321
addS 18 1
law 2323
subst 2298 2299 2277 2322 2324
intro 2325
gen 2326
mp 2280 2296 2327
gen 2328
gen 2329
mp 24 2275 2330
intro 2331
+ 148 5
= 1229 2333
imp 14 2334
all 2335
= 574 2
ind 14
+ 0 5
= 1 2339
refl 2
law 2341
subst 2340 2 1 358 2342
subst 577 1 2 2343 579
mp 2337 2338 2344
= 1877 1
s 13
+ 6 17
= 1 2348
spec 11 1 281
spec 10 5 2350
refl 2333
law 2352
subst 2349 2333 2347 2351 2353
= 1877 148
refl 9
law 2356
subst 2355 8 13 281 2357
subst 2346 2347 2333 2354 2358
subst 1244 9 2333 2359 1928
intro 2360
gen 2361
mp 2336 2345 2362
gen 2363
mp 16 2332 2364
intro 2365
+ 6 148
s 1229
= 2367 2368
imp 10 2369
all 2370
+ 148 0
= 2372 1088
ind 10
+ 6 0
= 2375 1
subst 1195 1 574 2291 1218
add0 148
law 2378
subst 2376 148 1088 2377 2379
mp 2373 2374 2380
+ 156 6
= 2382 1
s 7
s 1245
= 2385 1
s 9
s 1877
= 2388 148
refl 2387
law 2390
subst 2389 9 1229 2309 2391
= 2385 148
refl 2384
law 2394
subst 2393 7 9 281 2395
subst 2386 2387 2368 2392 2396
addS 6 1
law 2398
subst 2383 2384 2368 2397 2399
intro 2400
gen 2401
mp 2371 2381 2402
gen 2403
mp 12 2366 2404
intro 2405
+ 0 148
= 2407 148
imp 3 2408
all 2409
+ 0 0
= 2411 0
ind 3
add0 0
law 2414
mp 2412 2413 2415
+ 0 6
= 2417 1
s 2
s 2339
= 2420 148
refl 2419
law 2422
subst 2421 2 1 281 2423
addS 0 1
law 2425
subst 2418 2419 148 2424 2426
intro 2427
gen 2428
mp 2410 2416 2429
mp 4 2406 2430"
run_cmd PeanisUnitMeta.Checked.install ``target ``certificate `NatUnitReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PeanisUnitPA.Derives .pa [] target :=
  (PeanisUnitPA.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PeanisUnitPA.Env) : PeanisUnitPA.Holds ρ target :=
  PeanisUnitPA.accept_sound verified ρ
theorem paConsistent : ¬ PeanisUnitPA.Derives .pa [] .bot := PeanisUnitPA.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → (((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ 0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) = 0) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → False)) → False) → (n0 = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → ((∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0)) → (((n0 = 0) → ((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, ((((n2 * n0) + (n3 * n1)) = (Nat.succ 0)) → False)) → False) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n1 = (Nat.succ 0)))) → (((((n0 = (Nat.succ 0)) → False) → (n1 = (Nat.succ 0))) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((n2 * n0) + (n3 * n1)) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  PeanisUnitPA.export_negative verified PeanisUnitPA.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → ((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) = 0) → ((n0 = 0) ∧ (n1 = 0))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, ((n0 * n1) = (Nat.succ 0))) → (n0 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ 0)) → (∃ n1 : Nat, ((n0 * n1) = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0)) ∧ ((n0 = 0) → (∃ n1 : Nat, ((n0 + n1) = 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, (((n2 * n0) + (n3 * n1)) = (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n1 = (Nat.succ 0)))) ∧ ((((n0 = (Nat.succ 0)) → False) → (n1 = (Nat.succ 0))) → (∃ n2 : Nat, (∃ n3 : Nat, (((n2 * n0) + (n3 * n1)) = (Nat.succ 0)))))))))))) :=
  PeanisUnitPA.export_correct verified PeanisUnitPA.emptyEnv em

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
end NatUnitReplay
