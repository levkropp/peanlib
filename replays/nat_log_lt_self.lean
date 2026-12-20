-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis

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

end Peanis



namespace Peanis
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

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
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

end Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n3
+ 5 0
s 1
= 6 7
imp 8 3
all 9
imp 10 3
imp 11 2
v n1
= 13 1
imp 14 2
s 7
+ 16 0
= 17 5
imp 18 3
all 19
imp 20 3
+ 7 0
v n2
= 22 23
imp 24 3
all 25
imp 26 3
* 7 13
s 28
= 17 29
imp 30 3
all 31
imp 32 3
* 0 29
+ 34 7
= 23 35
imp 36 3
all 37
imp 38 3
imp 39 3
imp 33 40
imp 41 3
s 23
+ 43 0
v n6
= 44 45
imp 46 3
all 47
imp 48 3
s 13
+ 50 0
* 43 5
s 52
= 51 53
imp 54 3
all 55
imp 56 3
v n4
* 0 53
+ 59 13
= 58 60
imp 61 3
all 62
imp 63 3
imp 64 3
imp 57 65
imp 66 3
v n8
* 13 68
s 69
+ 70 0
s 43
* 72 5
s 73
= 71 74
imp 75 3
all 76
imp 77 3
* 0 74
+ 79 69
= 58 80
imp 81 3
all 82
imp 83 3
imp 84 3
imp 78 85
imp 86 3
imp 67 87
imp 49 88
all 89
all 90
s 5
+ 92 0
s 58
* 94 13
s 95
= 93 96
imp 97 3
all 98
imp 99 3
* 0 96
+ 101 5
= 23 102
imp 103 3
all 104
imp 105 3
imp 106 3
imp 100 107
imp 108 3
imp 109 3
imp 91 110
imp 111 3
imp 112 3
imp 42 113
imp 114 3
imp 115 3
all 116
imp 117 3
imp 118 3
all 119
imp 120 3
+ 13 0
= 122 5
imp 123 3
all 124
imp 125 3
* 13 58
= 93 127
imp 128 3
all 129
imp 130 3
imp 131 3
imp 126 132
imp 133 3
imp 134 3
imp 121 135
imp 136 3
imp 137 3
all 138
imp 139 3
imp 27 140
imp 21 141
imp 142 3
imp 15 143
imp 144 3
imp 145 3
imp 12 146
imp 147 3
= 51 23
imp 149 3
all 150
imp 151 3
imp 148 152
all 153
imp 4 154
all 155
all 156"
noncomputable def certificate : Peanis.Proof :=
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
= 217 112
imp 894 89
all 895
imp 896 89
= 113 51
imp 898 89
all 899
imp 900 89
imp 901 191
= 5 0
imp 903 191
* 5 747
s 905
+ 906 1
= 907 258
imp 908 89
all 909
imp 910 89
+ 263 905
= 127 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 251 919
imp 740 920
all 921
all 922
imp 923 834
imp 924 89
imp 925 89
imp 232 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
* 5 127
= 722 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 337 940
imp 941 89
imp 942 89
imp 934 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 298 948
imp 897 949
imp 950 89
imp 904 951
imp 952 89
imp 953 89
imp 902 954
imp 955 89
imp 956 948
imp 298 957
imp 897 958
all 959
all 960
all 961
= 70 5
imp 963 89
all 964
imp 965 89
imp 192 108
imp 966 967
all 968
all 969
* 5 569
s 971
+ 972 1
= 973 258
imp 974 89
all 975
imp 976 89
+ 263 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 251 985
imp 236 986
all 987
all 988
= 722 219
imp 990 89
all 991
imp 992 89
+ 224 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 89
imp 989 1002
imp 1003 89
imp 1004 89
imp 232 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 1 51
imp 1013 1014
all 1015
all 1016
= 722 859
imp 1018 89
all 1019
imp 1020 89
+ 864 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 853 1030
imp 1031 89
imp 1032 89
imp 232 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 576
imp 1042 89
all 1043
imp 1044 89
imp 1045 920
all 1046
all 1047
* 620 5
s 1049
= 722 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 232 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
* 1 112
= 5 1076
imp 1077 89
imp 1075 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1041 1083
all 1084
all 1085
all 1086
= 619 1050
imp 1088 89
all 1089
imp 1090 89
+ 1055 127
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1048 1100
imp 1101 89
imp 1102 89
imp 232 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1075 104
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
* 5 780
s 1118
+ 1119 1
= 1120 258
imp 1121 89
all 1122
imp 1123 89
+ 263 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 251 1132
imp 740 1133
all 1134
all 1135
imp 1136 834
imp 1137 89
imp 1138 89
imp 232 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 747 569
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 252 112
s 1156
+ 1157 1
+ 569 127
s 1159
* 1160 5
s 1161
= 1158 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1156
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1155 1176
imp 1177 89
imp 1178 89
imp 232 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1147 1187
all 1188
all 1189
imp 845 1190
all 1191
all 1192
all 1193
= 169 747
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 846 5
s 1202
= 619 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 127
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
imp 1216 89
imp 1201 1217
imp 1218 89
imp 1219 89
imp 232 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1045 1133
all 1229
all 1230
imp 1231 1064
imp 1232 89
imp 1233 89
imp 232 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 966
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 845 302
all 1251
all 1252
imp 302 1253
all 1254
= 289 252
imp 1256 89
all 1257
imp 1258 89
imp 1242 108
imp 1228 1260
imp 132 1261
imp 1259 1262
all 1263
all 1264
all 1265
all 1266
all 1267
= 217 252
imp 1269 89
all 1270
imp 1271 89
+ 252 1
= 1273 51
imp 1274 89
all 1275
imp 1276 89
= 17 0
imp 1277 1278
= 112 0
imp 1280 1278
v n10
* 5 1282
s 1283
+ 1284 1
= 1285 258
imp 1286 89
all 1287
imp 1288 89
+ 263 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 251 1297
imp 1198 1298
all 1299
all 1300
= 722 1203
imp 1302 89
all 1303
imp 1304 89
+ 1208 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1301 1314
imp 1315 89
imp 1316 89
imp 232 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 252
imp 1326 89
all 1327
imp 1328 89
+ 620 1
= 1330 971
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 417 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
imp 1147 421
imp 432 1352
imp 1351 1353
imp 417 1354
imp 1272 1355
all 1356
all 1357
all 1358
all 1359
all 1360
= 8 0
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
all 1366
imp 956 191
imp 901 1368
all 1369
all 1370
all 1371
all 1355
all 1373
all 1374
all 1375
all 1376
= 619 5
imp 1378 89
all 1379
imp 1380 89
= 722 17
imp 1382 89
all 1383
imp 1384 89
imp 1381 1385
imp 1147 1386
imp 1351 1387
imp 417 1388
all 1389
all 1390
all 1391
all 1392
all 1393
= 619 112
imp 1395 89
all 1396
imp 1397 89
s 146
+ 1399 1
= 1400 148
imp 1401 89
all 1402
imp 1403 89
imp 108 1404
imp 298 1405
imp 1398 1406
all 1407
all 1408
all 1409
all 1410
imp 1242 186
imp 1228 1412
imp 1398 1413
imp 1272 1414
all 1415
all 1416
all 1417
all 1418
all 1419
= 217 5
imp 1421 89
all 1422
imp 1423 89
imp 845 186
all 1425
all 1426
imp 1424 1427
all 1428
imp 956 436
imp 298 1430
all 1431
all 1432
all 1433
= 128 51
imp 1435 89
all 1436
imp 1437 89
imp 1438 191
imp 1278 191
= 217 127
imp 1441 89
all 1442
imp 1443 89
= 619 253
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 421 1449
imp 1450 89
imp 1451 89
imp 1147 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 550 1457
imp 1444 1458
imp 1459 89
imp 1440 1460
imp 1461 89
imp 1462 89
imp 1439 1463
imp 1464 89
imp 1465 480
imp 550 1466
imp 1277 191
imp 740 1298
all 1469
all 1470
imp 1471 834
imp 1472 89
imp 1473 89
imp 232 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
= 722 971
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 337 1487
imp 1488 89
imp 1489 89
imp 1482 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 298 1495
imp 1272 1496
imp 1497 89
imp 904 1498
imp 1499 89
imp 1500 89
imp 1468 1501
imp 1502 89
imp 1503 436
imp 298 1504
all 1505
hyp
spec 1433 17 1507
spec 1506 5 1508
spec 1467 1 1509
= 0 5
imp 1511 89
= 2 17
imp 1513 89
all 1514
imp 1515 89
= 0 1
imp 1517 89
imp 1518 302
imp 97 1519
spec 210 0 1507
spec 1520 5 1521
spec 97 5 1507
mp 1516 1522 1523
refl 0
law 1525
subst 191 0 5 1507 1526
mp 903 1507 1527
intro 1528
mp 1512 1524 1529
mp 298 1510 1530
mp 956 1531 1507
intro 1532
gen 1533
intro 1534
gen 1535
gen 1536
intro 1537
imp 901 89
imp 1075 89
all 1540
imp 1147 89
all 1542
imp 1543 89
spec 892 17 1507
spec 1544 5 1545
= 722 5
imp 1547 89
all 1548
imp 1549 89
imp 1438 903
imp 1278 903
imp 1242 1452
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 550 1557
imp 1444 1558
imp 1559 89
imp 1552 1560
imp 1561 89
imp 1562 89
imp 1551 1563
imp 1564 89
imp 1201 1314
imp 1566 89
imp 1567 89
imp 232 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 722 127
imp 1577 89
all 1578
imp 1579 89
imp 1381 1580
imp 1576 1581
imp 1351 1582
imp 417 1583
+ 569 1
= 1585 51
imp 1586 89
all 1587
imp 1588 89
imp 1589 1280
= 127 0
imp 1591 1280
= 217 569
imp 1593 89
all 1594
imp 1595 89
= 169 780
imp 1597 89
all 1598
imp 1599 89
v n11
* 5 1601
s 1602
+ 1603 1
= 1604 258
imp 1605 89
all 1606
imp 1607 89
+ 263 1602
= 127 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 251 1616
imp 1600 1617
all 1618
all 1619
s 576
* 1621 5
s 1622
= 722 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 112
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1620 1637
imp 1638 89
imp 1639 89
imp 232 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
= 8 569
imp 1649 89
all 1650
imp 1651 89
+ 846 1
= 1653 815
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1648 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1259 1666
imp 1596 1667
imp 1668 89
imp 1592 1669
imp 1670 89
imp 1671 89
imp 1590 1672
imp 1673 89
= 1330 5
imp 1675 89
all 1676
imp 1677 89
= 619 17
imp 1679 89
all 1680
imp 1681 89
imp 1678 1682
imp 1482 1683
imp 1674 1684
imp 1259 1685
all 1686
= 289 569
imp 1688 89
all 1689
imp 1690 89
+ 576 1
= 1692 51
imp 1693 89
all 1694
imp 1695 89
imp 1696 1278
= 252 0
imp 1698 1278
= 217 576
imp 1700 89
all 1701
imp 1702 89
v n12
* 5 1704
s 1705
+ 1706 1
= 1707 258
imp 1708 89
all 1709
imp 1710 89
+ 263 1705
= 127 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 251 1719
imp 1198 1720
all 1721
all 1722
imp 1723 1314
imp 1724 89
imp 1725 89
imp 232 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
= 8 576
imp 1735 89
all 1736
imp 1737 89
+ 1621 1
= 1739 905
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1738 1744
imp 1745 89
imp 1746 89
imp 1734 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1691 1752
imp 1703 1753
imp 1754 89
imp 1699 1755
imp 1756 89
imp 1757 89
imp 1697 1758
imp 1759 89
imp 740 1617
all 1761
all 1762
imp 1763 834
imp 1764 89
imp 1765 89
imp 232 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
= 1653 5
imp 1775 89
all 1776
imp 1777 89
imp 1778 1385
imp 1774 1779
imp 1760 1780
imp 1691 1781
all 1782
all 1783
+ 747 1
= 1785 51
imp 1786 89
all 1787
imp 1788 89
imp 1789 1278
= 217 747
imp 1791 89
all 1792
imp 1793 89
v n13
* 5 1795
s 1796
+ 1797 1
= 1798 258
imp 1799 89
all 1800
imp 1801 89
+ 263 1796
= 127 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
imp 251 1810
imp 1198 1811
all 1812
all 1813
imp 1814 1314
imp 1815 89
imp 1816 89
imp 232 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
= 1330 1118
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1329 1830
imp 1831 89
imp 1832 89
imp 1825 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 417 1838
imp 1794 1839
imp 1840 89
imp 1281 1841
imp 1842 89
imp 1843 89
imp 1790 1844
imp 1845 89
imp 740 1720
all 1847
all 1848
imp 1849 834
imp 1850 89
imp 1851 89
imp 232 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 1386
imp 1846 1861
imp 417 1862
all 1863
all 1864
all 1865
spec 1393 112 1507
spec 1866 17 1867
spec 1784 5 1868
spec 1687 17 1869
spec 1584 1 1870
mp 550 1871 1507
mp 1565 1872 1507
mp 1075 1873 1507
imp 1576 1381
imp 1482 186
all 1876
spec 1428 112 1507
imp 1438 89
= 1273 5
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
= 7 252
imp 1885 89
all 1886
imp 1887 89
imp 1884 1888
spec 616 112 1507
spec 1889 51 1890
mp 1879 1891 1507
mp 1444 1878 1892
spec 1877 17 1893
spec 1875 1 1894
mp 1075 1895 1507
mp 1550 1874 1896
mp 797 1507 1897
intro 1898
gen 1899
mp 1541 1546 1900
intro 1901
dne 1902
mp 436 1507 1903
intro 1904
= 1 5
imp 1465 191
imp 1438 1907
imp 1503 191
imp 1277 1909
all 1910
spec 1371 17 1507
spec 1911 5 1912
spec 1908 1 1913
mp 901 1914 1507
mp 956 1915 1507
refl 1
law 1917
subst 1906 1 0 1916 1918
subst 480 0 1 1919 1507
mp 436 1507 1920
intro 1921
mp 1539 1905 1922
intro 1923
dne 1924
intro 1925
intro 1926
gen 1927
gen 1928
gen 1929
mp 1434 1538 1930
intro 1931
+ 256 1
= 1933 5
imp 1934 89
all 1935
imp 1936 89
imp 1041 1937
all 1938
imp 1426 1939
all 1940
imp 1013 302
all 1942
ind 1426
imp 236 830
all 1945
all 1946
imp 1947 1002
imp 1948 89
imp 1949 89
imp 232 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1014
spec 1016 5 1507
spec 1959 1 1960
mp 1013 1961 1507
subst 1906 1 51 1962 1918
spec 92 51 1507
subst 302 51 1 1963 1964
intro 1965
gen 1966
mp 1943 1944 1967
s 356
+ 1969 1
= 1970 17
imp 1971 89
all 1972
imp 1973 89
= 1970 6
imp 1975 89
all 1976
imp 1977 89
+ 857 1
= 1979 168
imp 1980 89
all 1981
imp 1982 89
= 1979 5
imp 1984 89
all 1985
imp 1986 89
imp 186 1987
imp 1983 1988
s 620
+ 1990 1
= 1991 17
imp 1992 89
all 1993
imp 1994 89
= 1991 5
imp 1996 89
all 1997
imp 1998 89
imp 108 1999
imp 1995 2000
all 2001
spec 125 256 1507
spec 2002 193 2003
spec 1989 5 2004
= 1979 6
imp 2006 89
all 2007
imp 2008 89
imp 1381 2009
spec 175 168 1507
spec 2010 1 2011
spec 1875 1 1507
mp 1075 2013 1507
mp 1550 2012 2014
mp 1978 2005 2015
= 169 1621
imp 2017 89
all 2018
imp 2019 89
imp 2020 920
all 2021
all 2022
* 1990 5
s 2024
= 619 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 127
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
imp 2038 89
imp 2023 2039
imp 2040 89
imp 2041 89
imp 232 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
= 722 356
imp 2051 89
all 2052
imp 2053 89
= 619 618
imp 2055 89
all 2056
imp 2057 89
s 747
= 169 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 1133
all 2064
all 2065
s 846
* 2067 5
s 2068
= 722 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 112
= 17 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
imp 2082 89
imp 2066 2083
imp 2084 89
imp 2085 89
imp 232 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 186
imp 1228 2095
imp 2058 2096
imp 1272 2097
= 1330 620
imp 2099 89
all 2100
imp 2101 89
imp 1600 1298
all 2103
all 2104
= 619 1623
imp 2106 89
all 2107
imp 2108 89
+ 1628 127
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 89
imp 2105 2118
imp 2119 89
imp 2120 89
imp 232 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
s 780
= 169 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 1298
all 2135
all 2136
s 1621
* 2138 5
s 2139
= 722 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 112
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
imp 2153 89
imp 2137 2154
imp 2155 89
imp 2156 89
imp 232 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 186
imp 2129 2166
imp 2102 2167
imp 1596 2168
all 2169
= 1653 112
imp 2171 89
all 2172
imp 2173 89
= 169 1282
imp 2175 89
all 2176
imp 2177 89
imp 2178 1617
all 2179
all 2180
* 2059 5
s 2182
= 619 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 127
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
imp 2196 89
imp 2181 2197
imp 2198 89
imp 2199 89
imp 232 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 1045 1617
all 2209
all 2210
imp 2211 1064
imp 2212 89
imp 2213 89
imp 232 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 186
imp 2208 2223
imp 2174 2224
imp 1703 2225
all 2226
all 2227
imp 1723 1217
imp 2229 89
imp 2230 89
imp 232 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 1045 1720
all 2240
all 2241
imp 2242 1064
imp 2243 89
imp 2244 89
imp 232 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 186
imp 2239 2254
imp 1398 2255
imp 1794 2256
all 2257
all 2258
all 2259
spec 1419 112 1507
spec 2260 17 2261
spec 2228 168 2262
spec 2170 1 2263
spec 2098 5 2264
mp 1444 2265 1507
spec 92 168 1507
mp 2054 2266 2267
mp 1075 2268 1507
mp 2050 2269 1507
mp 436 2016 2270
mp 1974 1507 2271
intro 2272
gen 2273
mp 1541 1546 2274
intro 2275
dne 2276
intro 2277
gen 2278
intro 2279
gen 2280
mp 1941 1968 2281
intro 2282
gen 2283
mp 1429 1932 2284
intro 2285
* 17 252
+ 2287 1
= 2288 5
imp 2289 89
all 2290
imp 2291 89
= 169 2287
imp 2293 89
all 2294
imp 2295 89
* 112 569
= 722 2297
imp 2298 89
all 2299
imp 2300 89
+ 2297 1
= 2302 5
imp 2303 89
all 2304
imp 2305 89
imp 2306 1550
imp 2301 2307
imp 108 1381
imp 1682 2309
all 2310
spec 125 6 1507
spec 2311 935 2312
spec 2308 1 2313
* 51 17
s 2315
+ 2316 1
= 2317 2287
imp 2318 89
all 2319
imp 2320 89
= 169 2316
imp 2322 89
all 2323
imp 2324 89
* 51 112
s 2326
= 722 2327
imp 2328 89
all 2329
imp 2330 89
+ 2327 1
= 2332 5
imp 2333 89
all 2334
imp 2335 89
imp 2336 1550
imp 2331 2337
spec 2311 219 2312
spec 2338 935 2339
= 6 219
= 168 1
imp 2342 1550
spec 110 6 1507
spec 2343 219 2344
+ 51 5
= 1 2316
= 2316 1
+ 5 51
= 25 42
spec 15 5 1507
spec 2350 51 2351
+ 17 51
= 1 2353
= 2353 1
+ 5 0
s 2356
+ 17 0
s 2358
= 2359 193
add0 5
law 2361
refl 2357
law 2363
subst 2360 2356 5 2362 2364
addS 5 0
law 2366
subst 2355 2357 6 2365 2367
refl 2349
law 2369
subst 2354 2349 6 2368 2370
= 2316 193
spec 56 5 1507
refl 219
law 2374
subst 2372 218 5 2373 2375
subst 2348 6 2349 2371 2376
subst 2348 2349 2346 2352 2377
subst 2347 219 2346 2378 2375
subst 2342 2349 2346 2352 2371
subst 2342 2346 219 2379 2380
mp 2341 2345 2381
mp 2325 2340 2382
* 252 17
+ 2384 1
= 2385 2287
imp 2386 89
all 2387
imp 2388 89
= 2317 2384
imp 2390 89
all 2391
imp 2392 89
* 569 112
= 2332 2394
imp 2395 89
all 2396
imp 2397 89
+ 2394 1
= 2399 5
imp 2400 89
all 2401
imp 2402 89
imp 2403 2336
imp 2398 2404
* 51 127
s 2406
+ 2407 1
= 2408 17
imp 2409 89
all 2410
imp 2411 89
= 2408 5
imp 2413 89
all 2414
imp 2415 89
imp 108 2416
imp 2412 2417
all 2418
* 127 5
spec 125 219 1507
spec 2419 2420 2421
spec 2405 935 2422
= 25 17
imp 2424 89
all 2425
imp 2426 89
* 569 5
= 2332 2428
imp 2429 89
all 2430
imp 2431 89
imp 121 2432
imp 550 2433
imp 1596 2434
* 576 5
= 2317 2436
imp 2437 89
all 2438
imp 2439 89
imp 108 2440
imp 298 2441
imp 1703 2442
all 2443
= 2317 148
imp 2445 89
all 2446
imp 2447 89
imp 108 2448
imp 298 2449
imp 897 2450
all 2451
all 2452
spec 1410 51 1507
spec 2453 127 2454
spec 2444 5 2455
spec 2435 5 2456
mp 1272 2457 1507
imp 2105 1637
imp 2459 89
imp 2460 89
imp 232 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 302
imp 1774 302
all 2471
spec 1254 127 1507
= 289 216
imp 2474 89
all 2475
imp 2476 89
imp 1424 302
imp 2477 2478
imp 108 302
imp 298 2480
all 2481
spec 125 51 1507
spec 2482 216 2483
spec 2479 127 2484
spec 102 51 1507
mp 2477 2485 2486
mp 1272 2487 1507
mp 1259 2473 2488
spec 2472 112 2489
spec 2470 5 2490
mp 1228 2491 1507
mp 298 2458 2492
spec 92 5 1507
mp 2427 2493 2494
mp 2393 2423 2495
= 2420 935
= 2384 1
imp 2498 2403
spec 110 2420 1507
spec 2499 935 2500
* 252 1
* 1 252
= 2502 2503
spec 66 127 1507
spec 2504 5 2505
mp 2497 2501 2506
mp 2389 2496 2507
mp 2321 2383 2508
mp 2296 2314 2509
* 127 576
s 2511
+ 2512 1
= 2513 2069
imp 2514 89
all 2515
imp 2516 89
+ 2074 2511
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2517 2523
imp 2524 89
imp 2525 89
imp 2066 2526
imp 2527 89
imp 2528 89
imp 232 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
= 1330 127
imp 2538 89
all 2539
imp 2540 89
* 252 747
s 2542
+ 2543 1
= 2544 2140
imp 2545 89
all 2546
imp 2547 89
+ 2145 2542
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2556 89
imp 2137 2557
imp 2558 89
imp 2559 89
imp 232 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 1325 2306
imp 2568 2569
imp 2541 2570
imp 1691 2571
= 289 576
imp 2573 89
all 2574
imp 2575 89
= 1653 252
imp 2577 89
all 2578
imp 2579 89
s 1282
= 169 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 1617
all 2586
all 2587
s 2059
* 2589 5
s 2590
= 619 2591
imp 2592 89
all 2593
imp 2594 89
* 1 2591
+ 2596 127
= 17 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
imp 2604 89
imp 2588 2605
imp 2606 89
imp 2607 89
imp 232 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 1648 108
imp 2616 2617
imp 2580 2618
imp 2576 2619
all 2620
= 289 747
imp 2622 89
all 2623
imp 2624 89
= 1739 112
imp 2626 89
all 2627
imp 2628 89
s 1601
= 169 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 1720
all 2635
all 2636
s 2130
* 2638 5
s 2639
= 619 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 127
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
imp 2653 89
imp 2637 2654
imp 2655 89
imp 2656 89
imp 232 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2253 108
imp 2665 2666
imp 2629 2667
imp 2625 2668
all 2669
all 2670
= 289 780
imp 2672 89
all 2673
imp 2674 89
imp 1814 1217
imp 2676 89
imp 2677 89
imp 232 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 1045 1811
all 2687
all 2688
imp 2689 1064
imp 2690 89
imp 2691 89
imp 232 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 108
imp 2686 2701
imp 132 2702
imp 2675 2703
all 2704
all 2705
all 2706
spec 1267 127 1507
spec 2707 356 2708
spec 2671 17 2709
spec 2621 935 2710
spec 2572 1 2711
mp 1259 2712 2488
mp 1398 2713 1507
* 112 747
s 2715
+ 2716 1
= 2717 2140
imp 2718 89
all 2719
imp 2720 89
+ 2145 2715
= 17 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 2729 89
imp 2137 2730
imp 2731 89
imp 2732 89
imp 232 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2469 2741
imp 850 1617
all 2743
all 2744
* 112 780
s 2746
+ 2747 1
= 2748 859
imp 2749 89
all 2750
imp 2751 89
+ 864 2746
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2752 2758
imp 2759 89
imp 2760 89
imp 2745 2761
imp 2762 89
imp 2763 89
imp 232 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 1774 2772
all 2773
spec 887 127 1507
spec 2774 112 2775
spec 2742 5 2776
mp 1228 2777 1507
mp 2537 2714 2778
mp 1242 2779 1507
mp 2292 2510 2780
intro 2781
intro 2782
intro 2783
intro 2784
gen 2785
gen 2786
gen 2787
gen 2788
gen 2789
mp 1420 2286 2790
intro 2791
* 618 17
+ 2793 1
= 2794 148
imp 2795 89
all 2796
imp 2797 89
= 1400 2793
imp 2799 89
all 2800
imp 2801 89
* 620 112
= 1158 2803
imp 2804 89
all 2805
imp 2806 89
+ 2803 1
= 2808 5
imp 2809 89
all 2810
imp 2811 89
= 1158 5
imp 2813 89
all 2814
imp 2815 89
imp 2812 2816
imp 2807 2817
* 569 127
s 2819
+ 2820 1
= 2821 17
imp 2822 89
all 2823
imp 2824 89
= 2821 5
imp 2826 89
all 2827
imp 2828 89
imp 108 2829
imp 2825 2830
all 2831
* 356 5
s 148
spec 125 2834 1507
spec 2832 2833 2835
spec 2818 70 2836
+ 146 51
+ 2838 1
= 2839 2793
imp 2840 89
all 2841
imp 2842 89
= 1400 2838
imp 2844 89
all 2845
imp 2846 89
+ 1156 51
= 1158 2848
imp 2849 89
all 2850
imp 2851 89
+ 2848 1
= 2853 5
imp 2854 89
all 2855
imp 2856 89
imp 2857 2816
imp 2852 2858
+ 148 51
spec 2832 2860 2835
spec 2859 2833 2861
= 2834 2860
= 1399 1
imp 2864 2816
spec 110 2834 1507
spec 2865 2860 2866
* 5 112
+ 51 2868
= 1 2838
= 2838 1
+ 2868 51
* 17 127
+ 2873 1
+ 1 2873
= 2874 2875
spec 15 2868 1507
spec 2876 51 2877
+ 1 51
= 2838 2879
* 127 1
* 1 127
= 2881 2882
spec 66 112 1507
spec 2883 5 2884
refl 2860
law 2886
subst 2880 148 2868 2885 2887
subst 2871 2872 2869 2878 2888
subst 2870 2860 2869 2889 2887
s 2868
+ 2873 51
= 1 2892
= 2892 1
+ 2868 0
s 2895
+ 2873 0
s 2897
= 2898 193
add0 2868
law 2900
refl 2896
law 2902
subst 2899 2895 2868 2901 2903
addS 2868 0
law 2905
subst 2894 2896 2891 2904 2906
refl 2872
law 2908
subst 2893 2872 2891 2907 2909
= 1399 193
refl 2834
law 2912
subst 2911 148 2868 2885 2913
subst 2864 2891 2872 2910 2914
subst 2864 2872 2869 2878 2915
subst 2864 2869 2860 2890 2916
mp 2863 2867 2917
mp 2847 2862 2918
+ 146 17
+ 2920 1
= 2921 2793
imp 2922 89
all 2923
imp 2924 89
= 2839 2920
imp 2926 89
all 2927
imp 2928 89
+ 1156 112
= 2853 2930
imp 2931 89
all 2932
imp 2933 89
+ 2930 1
= 2935 5
imp 2936 89
all 2937
imp 2938 89
imp 2939 2857
imp 2934 2940
+ 2819 51
+ 2942 1
= 2943 17
imp 2944 89
all 2945
imp 2946 89
= 2943 5
imp 2948 89
all 2949
imp 2950 89
imp 108 2951
imp 2947 2952
all 2953
+ 148 5
spec 125 2860 1507
spec 2954 2955 2956
spec 2941 2833 2957
= 147 146
imp 2959 89
all 2960
imp 2961 89
+ 1156 1
= 2963 1156
imp 2964 89
all 2965
imp 2966 89
+ 1156 5
= 2853 2968
imp 2969 89
all 2970
imp 2971 89
imp 302 2972
imp 2967 2973
+ 2819 1
= 2975 2819
imp 2976 89
all 2977
imp 2978 89
+ 2819 17
+ 2980 1
+ 2819 5
= 2981 2982
imp 2983 89
all 2984
imp 2985 89
imp 108 2986
imp 2979 2987
all 2988
* 576 252
+ 2990 1
= 2991 112
imp 2992 89
all 2993
imp 2994 89
+ 2990 17
+ 2996 1
= 2997 135
imp 2998 89
all 2999
imp 3000 89
imp 108 3001
imp 2995 3002
all 3003
all 3004
spec 144 148 1507
spec 3005 148 3006
spec 2989 51 3007
spec 2974 5 3008
spec 92 148 1507
mp 2962 3009 3010
mp 298 3011 1507
mp 2929 2958 3012
= 2955 2833
= 2920 1
imp 3015 2939
spec 110 2955 1507
spec 3016 2833 3017
+ 5 2868
= 1 2793
= 2793 1
+ 51 112
* 3022 5
+ 51 127
* 3024 17
= 3025 1
+ 218 148
+ 2315 146
= 3028 1
+ 5 148
+ 17 146
= 3031 25
refl 3030
law 3033
subst 3032 148 2868 2885 3034
+ 1 146
= 3028 3036
refl 3027
law 3038
subst 3037 218 5 2373 3039
subst 3029 3030 3019 3035 3040
* 3024 1
+ 55 2881
= 3042 3043
* 2346 1
+ 55 59
= 3045 3046
all 3047
spec 80 51 1507
spec 3048 112 3049
spec 3044 5 3050
subst 3026 3027 3019 3041 3051
* 1 17
= 2793 3053
= 618 1
+ 112 51
+ 1 127
= 128 3057
spec 15 112 1507
spec 3058 51 3059
+ 127 51
= 1 3061
= 3061 1
+ 112 0
s 3064
+ 127 0
s 3066
= 3067 193
add0 112
law 3069
refl 3065
law 3071
subst 3068 3064 112 3070 3072
addS 112 0
law 3074
subst 3063 3065 356 3073 3075
refl 3056
law 3077
subst 3062 3056 356 3076 3078
subst 3055 3056 3022 3060 3079
refl 2833
law 3081
subst 3054 356 3022 3080 3082
subst 3021 3023 3019 3052 3083
subst 3020 2833 3019 3084 3082
+ 2868 5
spec 2876 5 2877
= 2920 42
refl 2955
law 3089
subst 3088 148 2868 2885 3090
subst 3015 3086 3019 3087 3091
subst 3015 3019 2833 3085 3092
mp 3014 3018 3093
mp 2925 3013 3094
mp 2843 2919 3095
mp 2802 2837 3096
= 2808 2420
imp 3098 89
all 3099
imp 3100 89
imp 121 3101
imp 2541 3102
* 846 17
+ 3104 1
* 252 5
= 3105 3106
imp 3107 89
all 3108
imp 3109 89
imp 108 3110
imp 2580 3111
all 3112
* 1621 17
+ 3114 1
= 3115 148
imp 3116 89
all 3117
imp 3118 89
imp 108 3119
imp 2629 3120
all 3121
all 3122
spec 157 356 1507
spec 3123 17 3124
spec 3113 5 3125
spec 3103 1 3126
mp 1398 3127 1507
mp 108 3128 1507
mp 2798 3097 3129
intro 3130
intro 3131
intro 3132
gen 3133
gen 3134
gen 3135
gen 3136
mp 1411 2792 3137
intro 3138
imp 432 89
imp 345 480
spec 616 5 1507
spec 3141 17 3142
= 619 127
imp 3144 89
all 3145
imp 3146 89
spec 181 112 1507
= 1330 17
imp 3149 89
all 3150
imp 3151 89
imp 108 1678
imp 3152 3153
= 1653 17
imp 3155 89
all 3156
imp 3157 89
imp 108 1778
imp 3158 3159
all 3160
spec 125 356 1507
spec 3161 1 3162
spec 3154 112 3163
mp 1381 3164 1507
= 113 127
imp 3166 89
all 3167
imp 3168 89
imp 1045 1298
all 3170
all 3171
imp 3172 1064
imp 3173 89
imp 3174 89
imp 232 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 1329
imp 3169 3184
imp 1674 3185
imp 1259 3186
imp 1696 1591
imp 1698 1591
imp 2178 1720
all 3190
all 3191
= 722 2183
imp 3193 89
all 3194
imp 3195 89
+ 2188 112
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3196 3202
imp 3203 89
imp 3204 89
imp 3192 3205
imp 3206 89
imp 3207 89
imp 232 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 1747
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 1691 3221
imp 1703 3222
imp 3223 89
imp 3189 3224
imp 3225 89
imp 3226 89
imp 3188 3227
imp 3228 89
= 25 252
imp 3230 89
all 3231
imp 3232 89
imp 1774 1652
imp 3233 3234
imp 3229 3235
imp 1691 3236
all 3237
= 569 0
imp 3239 1278
= 8 747
imp 3241 89
all 3242
imp 3243 89
+ 2059 1
= 3245 1118
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 3252 89
imp 1825 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 2576 3258
imp 1794 3259
imp 3260 89
imp 3240 3261
imp 3262 89
imp 3263 89
imp 1790 3264
imp 3265 89
imp 1860 1738
imp 432 3267
imp 3266 3268
imp 2576 3269
all 3270
all 3271
+ 780 1
= 3273 51
imp 3274 89
all 3275
imp 3276 89
imp 3277 1278
= 217 780
imp 3279 89
all 3280
imp 3281 89
v n14
* 5 3283
s 3284
+ 3285 1
= 3286 258
imp 3287 89
all 3288
imp 3289 89
+ 263 3284
= 127 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 251 3298
imp 1198 3299
all 3300
all 3301
imp 3302 1314
imp 3303 89
imp 3304 89
imp 232 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
= 1330 1283
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 1329 3318
imp 3319 89
imp 3320 89
imp 3313 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 417 3326
imp 3282 3327
imp 3328 89
imp 1281 3329
imp 3330 89
imp 3331 89
imp 3278 3332
imp 3333 89
imp 740 1811
all 3335
all 3336
imp 3337 834
imp 3338 89
imp 3339 89
imp 232 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 421
imp 432 3349
imp 3334 3350
imp 417 3351
all 3352
all 3353
all 3354
spec 1376 127 1507
spec 3355 112 3356
spec 3272 17 3357
spec 3238 5 3358
spec 3187 1 3359
mp 417 3360 1507
mp 1351 3361 1507
mp 432 3362 1507
mp 1147 3363 1507
mp 421 3165 3364
mp 3147 3148 3365
intro 3366
mp 3140 3143 3367
intro 3368
intro 3369
intro 3370
intro 3371
gen 3372
gen 3373
gen 3374
gen 3375
gen 3376
mp 1394 3139 3377
intro 3378
imp 1277 89
imp 1596 3187
imp 1703 3237
all 3382
imp 1794 3270
all 3384
all 3385
imp 3282 3352
all 3387
all 3388
all 3389
spec 1360 127 1507
spec 3390 112 3391
spec 3386 17 3392
spec 3383 5 3393
spec 3381 1 3394
= 1585 5
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
= 7 569
imp 3401 89
all 3402
imp 3403 89
imp 3400 3404
spec 616 127 1507
spec 3405 51 3406
mp 3380 3407 1507
mp 1272 3395 3408
mp 417 3409 1507
mp 1351 3410 1507
mp 432 3411 1507
mp 1147 3412 1507
mp 421 1507 3413
intro 3414
imp 236 1133
all 3416
all 3417
imp 3418 1002
imp 3419 89
imp 3420 89
imp 232 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 236 1298
all 3430
all 3431
imp 3432 1002
imp 3433 89
imp 3434 89
imp 232 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 1014
spec 1016 127 1507
spec 3444 1 3445
imp 568 1298
all 3447
all 3448
s 2833
= 619 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 127
= 17 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
imp 3463 89
imp 3449 3464
imp 3465 89
imp 3466 89
imp 232 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
= 25 0
imp 3476 89
all 3477
imp 3478 89
spec 1366 5 1507
imp 1589 191
imp 1591 191
imp 1774 1661
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 1259 3487
imp 1596 3488
imp 3489 89
imp 3482 3490
imp 3491 89
imp 3492 89
imp 3481 3493
imp 3494 89
imp 3495 191
imp 1589 3496
imp 1696 191
= 722 905
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 337 3503
imp 3504 89
imp 3505 89
imp 1860 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 298 3511
imp 1703 3512
imp 3513 89
imp 904 3514
imp 3515 89
imp 3516 89
imp 3498 3517
imp 3518 89
imp 3519 191
imp 1696 3520
all 3521
spec 1371 127 1507
spec 3522 112 3523
spec 3497 17 3524
mp 1277 3525 1507
mp 1351 3526 1507
subst 121 17 0 3527 1507
mp 3479 3480 3528
subst 3475 5 0 3529 1507
mp 3429 3446 3530
subst 1906 1 51 3531 1918
subst 1329 51 1 3532 1507
mp 421 1507 3533
intro 3534
mp 3380 3415 3535
intro 3536
dne 3537
intro 3538
intro 3539
intro 3540
intro 3541
gen 3542
gen 3543
gen 3544
gen 3545
gen 3546
mp 1377 3379 3547
intro 3548
mp 902 1507 1507
intro 3550
intro 3551
mp 955 1507 3552
intro 3553
dne 3554
mp 901 3555 1507
intro 3556
intro 3557
gen 3558
gen 3559
gen 3560
mp 1372 3549 3561
intro 3562
spec 214 1 1507
spec 213 0 3564
mp 1365 3565 1507
spec 97 1 1507
mp 97 3566 3567
intro 3568
gen 3569
mp 1367 3563 3570
intro 3571
imp 3495 3487
imp 1259 3573
imp 1596 3574
imp 3519 3511
imp 298 3576
imp 1703 3577
all 3578
spec 961 127 1507
spec 3579 112 3580
spec 3575 17 3581
mp 1272 3582 1507
mp 417 3583 1507
mp 1351 3584 1507
= 128 17
imp 3586 89
all 3587
imp 3588 89
imp 108 692
imp 3589 3590
all 3591
spec 125 5 1507
spec 3592 1 3593
spec 123 127 3594
imp 3172 1100
imp 3596 89
imp 3597 89
imp 232 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
= 128 252
imp 3607 89
all 3608
imp 3609 89
imp 1198 1617
all 3611
all 3612
= 1330 1203
imp 3614 89
all 3615
imp 3616 89
+ 1208 252
= 17 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3617 3623
imp 3624 89
imp 3625 89
imp 3613 3626
imp 3627 89
imp 3628 89
imp 232 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 1648 121
imp 3637 3638
imp 3610 3639
imp 2576 3640
= 1273 569
imp 3642 89
all 3643
imp 3644 89
imp 1600 1720
all 3646
all 3647
imp 3648 2118
imp 3649 89
imp 3650 89
imp 232 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3216 108
imp 3659 3660
imp 3645 3661
imp 2625 3662
all 3663
= 1585 112
imp 3665 89
all 3666
imp 3667 89
imp 2178 1811
all 3669
all 3670
imp 3671 2197
imp 3672 89
imp 3673 89
imp 232 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 2701
imp 3668 3683
imp 2675 3684
all 3685
all 3686
= 289 1282
imp 3688 89
all 3689
imp 3690 89
imp 3302 1217
imp 3692 89
imp 3693 89
imp 232 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 1045 3299
all 3703
all 3704
imp 3705 1064
imp 3706 89
imp 3707 89
imp 232 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 108
imp 3702 3717
imp 132 3718
imp 3691 3719
all 3720
all 3721
all 3722
spec 1267 252 1507
spec 3723 17 3724
spec 3687 112 3725
spec 3664 5 3726
spec 3641 1 3727
spec 2479 252 2484
mp 2477 3729 2486
mp 1596 3730 1507
mp 1691 3728 3731
mp 3169 3732 1507
mp 3606 3733 1507
mp 1325 3734 1507
mp 108 3595 3735
mp 1329 3736 1507
intro 3737
mp 1334 1507 1507
intro 3739
intro 3740
mp 1336 1507 3741
intro 3742
dne 3743
mp 1334 3738 3744
intro 3745
mp 1329 1507 1507
intro 3747
intro 3748
mp 1336 1507 3749
intro 3750
dne 3751
mp 1329 3746 3752
intro 3753
mp 1337 1507 1507
intro 3755
intro 3756
mp 1339 1507 3757
intro 3758
dne 3759
mp 1337 3754 3760
intro 3761
mp 1325 1507 1507
intro 3763
intro 3764
mp 1339 1507 3765
intro 3766
dne 3767
mp 1325 3762 3768
intro 3769
mp 1340 3770 1507
mp 3233 1507 3771
intro 3772
gen 3773
mp 1342 3585 3774
intro 3775
dne 3776
intro 3777
intro 3778
intro 3779
intro 3780
intro 3781
gen 3782
gen 3783
gen 3784
gen 3785
gen 3786
mp 1361 3572 3787
intro 3788
= 311 5
imp 3790 89
all 3791
imp 3792 89
imp 192 121
imp 3793 3794
spec 969 5 1507
spec 3795 1 3796
= 1273 127
imp 3798 89
all 3799
imp 3800 89
= 1330 1623
imp 3802 89
all 3803
imp 3804 89
+ 1628 252
= 17 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3805 3811
imp 3812 89
imp 3813 89
imp 2105 3814
imp 3815 89
imp 3816 89
imp 232 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 1325 3793
imp 3825 3826
imp 3801 3827
= 1585 252
imp 3829 89
all 3830
imp 3831 89
imp 1648 966
imp 2208 3833
imp 3832 3834
all 3835
= 1692 112
imp 3837 89
all 3838
imp 3839 89
= 169 1601
imp 3841 89
all 3842
imp 3843 89
imp 3844 1720
all 3845
all 3846
* 2130 5
s 3848
= 619 3849
imp 3850 89
all 3851
imp 3852 89
* 1 3849
+ 3854 127
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3853 3860
imp 3861 89
imp 3862 89
imp 3847 3863
imp 3864 89
imp 3865 89
imp 232 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 2253 966
imp 3874 3875
imp 3840 3876
all 3877
all 3878
imp 2700 966
imp 2686 3880
imp 132 3881
all 3882
all 3883
all 3884
spec 1249 127 1507
spec 3885 112 3886
spec 3879 17 3887
spec 3836 5 3888
spec 3828 1 3889
mp 132 3890 1507
mp 1228 3891 1507
mp 1242 3892 1507
mp 966 3797 3893
imp 302 1518
spec 189 0 1507
spec 3895 1 3896
imp 1325 302
mp 1259 2473 1507
spec 2472 17 3899
spec 3898 1 3900
mp 1242 3901 1507
mp 302 3897 3902
subst 1906 1 0 1507 1918
mp 1517 3903 3904
intro 3905
mp 192 3894 3906
intro 3907
intro 3908
intro 3909
intro 3910
gen 3911
gen 3912
gen 3913
gen 3914
gen 3915
mp 1268 3789 3916
intro 3917
imp 1041 302
all 3919
imp 1252 3920
all 3921
ind 1252
mp 1943 3923 1967
= 722 2025
imp 3925 89
all 3926
imp 3927 89
+ 2030 112
= 17 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
imp 3936 89
imp 2023 3937
imp 3938 89
imp 3939 89
imp 232 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
= 5 2882
imp 3949 89
imp 1576 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3948 3955
imp 850 1133
all 3957
all 3958
imp 3959 1030
imp 3960 89
imp 3961 89
imp 232 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
= 5 2503
imp 3971 89
imp 3183 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3970 3977
all 3978
spec 1086 17 1507
spec 3979 5 3980
spec 3956 1 3981
mp 1041 3982 1507
= 1 17
mp 1077 1507 1507
intro 3985
intro 3986
mp 1079 1507 3987
intro 3988
dne 3989
refl 5
law 3991
subst 3984 5 1076 3990 3992
spec 309 1 1507
spec 308 112 3994
imp 1576 302
spec 3996 1 1507
mp 1075 1507 1507
intro 3998
intro 3999
mp 1079 1507 4000
intro 4001
dne 4002
mp 1075 3997 4003
mp 302 3995 4004
mp 417 4005 1507
subst 302 1076 5 3993 4006
mp 298 1507 4007
intro 4008
gen 4009
mp 1082 3983 4010
intro 4011
dne 4012
intro 4013
gen 4014
intro 4015
gen 4016
mp 3922 3924 4017
intro 4018
gen 4019
mp 1255 3918 4020
intro 4021
imp 1774 89
all 4023
imp 1860 89
all 4025
imp 4026 89
spec 892 252 1507
spec 4027 1 4028
= 2881 112
imp 4030 89
all 4031
imp 4032 89
= 2502 5
imp 4034 89
all 4035
imp 4036 89
imp 1620 3814
imp 4038 89
imp 4039 89
imp 232 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
s 2394
+ 4049 1
= 4050 1623
imp 4051 89
all 4052
imp 4053 89
+ 1628 2394
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4054 4060
imp 4061 89
imp 4062 89
imp 1620 4063
imp 4064 89
imp 4065 89
imp 232 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
* 576 127
s 4075
+ 4076 1
= 4077 2183
imp 4078 89
all 4079
imp 4080 89
+ 2188 4075
= 17 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4081 4087
imp 4088 89
imp 4089 89
imp 3192 4090
imp 4091 89
imp 4092 89
imp 232 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
= 2420 1
imp 3216 4102
imp 4101 4103
imp 3844 1811
all 4105
all 4106
imp 4107 3863
imp 4108 89
imp 4109 89
imp 232 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
= 722 3849
imp 4119 89
all 4120
imp 4121 89
+ 3854 112
= 17 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4122 4128
imp 4129 89
imp 4130 89
imp 4107 4131
imp 4132 89
imp 4133 89
imp 232 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 104
imp 4118 4143
all 4144
imp 3705 1100
imp 4146 89
imp 4147 89
imp 232 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 3716 104
imp 4156 4157
all 4158
all 4159
spec 1116 569 1507
spec 4160 127 4161
spec 4145 311 4162
spec 4104 17 4163
imp 568 1720
all 4165
all 4166
= 4077 3450
imp 4168 89
all 4169
imp 4170 89
+ 3455 4075
= 17 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4171 4177
imp 4178 89
imp 4179 89
imp 4167 4180
imp 4181 89
imp 4182 89
imp 232 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
+ 1601 576
= 169 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 1720
all 4197
all 4198
* 576 112
s 4200
+ 4201 1
+ 780 252
s 4203
* 4204 5
s 4205
= 4202 4206
imp 4207 89
all 4208
imp 4209 89
* 1 4206
+ 4211 4200
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4210 4217
imp 4218 89
imp 4219 89
imp 4199 4220
imp 4221 89
imp 4222 89
imp 232 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 2253 4231
+ 1704 569
= 169 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 1811
all 4238
all 4239
* 747 112
s 4241
+ 4242 1
+ 1282 127
s 4244
* 4245 5
s 4246
= 4243 4247
imp 4248 89
all 4249
imp 4250 89
* 1 4247
+ 4252 4241
= 17 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4251 4258
imp 4259 89
imp 4260 89
imp 4240 4261
imp 4262 89
imp 4263 89
imp 232 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 3348 4272
all 4273
= 1653 2183
imp 4275 89
all 4276
imp 4277 89
+ 2188 569
= 17 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4278 4284
imp 4285 89
imp 4286 89
imp 2181 4287
imp 4288 89
imp 4289 89
imp 232 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 3847 4131
imp 4299 89
imp 4300 89
imp 232 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 740 3299
all 4310
all 4311
imp 4312 834
imp 4313 89
imp 4314 89
imp 232 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
+ 1795 569
= 169 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 3299
all 4329
all 4330
+ 1601 127
s 4332
* 4333 5
s 4334
= 1158 4335
imp 4336 89
all 4337
imp 4338 89
* 1 4335
+ 4340 1156
= 17 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4339 4346
imp 4347 89
imp 4348 89
imp 4331 4349
imp 4350 89
imp 4351 89
imp 232 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4323 4360
all 4361
all 4362
imp 4309 4363
v n15
* 5 4365
s 4366
+ 4367 1
= 4368 258
imp 4369 89
all 4370
imp 4371 89
+ 263 4366
= 127 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4372 4378
imp 4379 89
imp 251 4380
imp 740 4381
all 4382
all 4383
imp 4384 834
imp 4385 89
imp 4386 89
imp 232 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 1152 4381
all 4396
all 4397
imp 4398 1176
imp 4399 89
imp 4400 89
imp 232 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4395 4409
all 4410
all 4411
imp 3348 4412
all 4413
spec 1193 569 1507
spec 4414 252 4415
spec 4364 112 4416
mp 4298 4417 1507
spec 4274 5 4418
spec 4232 1 4419
mp 1774 4420 1507
subst 4191 532 127 1507 4421
mp 4074 4164 4422
mp 4048 4423 1507
= 311 311
= 2881 2420
imp 4426 89
spec 4427 1 1507
refl 311
law 4429
mp 4425 4428 4430
intro 4431
subst 4037 311 17 4424 4432
mp 4033 1507 4433
intro 4434
gen 4435
mp 4024 4029 4436
intro 4437
dne 4438
mp 315 1507 4439
intro 4440
gen 4441
mp 131 1507 4442
intro 4443
dne 4444
intro 4445
intro 4446
intro 4447
gen 4448
gen 4449
gen 4450
gen 4451
gen 4452
mp 1250 4022 4453
intro 4454
+ 747 846
= 169 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 1133
all 4461
all 4462
+ 569 618
s 4464
* 4465 5
s 4466
= 1158 4467
imp 4468 89
all 4469
imp 4470 89
* 1 4467
+ 4472 1156
= 17 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4471 4478
imp 4479 89
imp 4480 89
imp 4463 4481
imp 4482 89
imp 4483 89
imp 232 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 3970 4492
all 4493
imp 1189 4494
all 4495
imp 236 920
all 4497
all 4498
imp 4499 1002
imp 4500 89
imp 4501 89
imp 232 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
+ 576 0
= 169 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 920
all 4516
all 4517
* 127 112
s 4519
+ 4520 1
+ 252 0
s 4522
* 4523 5
s 4524
= 4521 4525
imp 4526 89
all 4527
imp 4528 89
* 1 4525
+ 4530 4519
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4529 4536
imp 4537 89
imp 4538 89
imp 4518 4539
imp 4540 89
imp 4541 89
imp 232 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4510 4550
all 4551
ind 1189
+ 747 0
= 169 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 1133
all 4559
all 4560
+ 569 0
s 4562
* 4563 5
s 4564
= 722 4565
imp 4566 89
all 4567
imp 4568 89
* 1 4565
+ 4570 112
= 17 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
imp 4578 89
imp 4561 4579
imp 4580 89
imp 4581 89
imp 232 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
= 1 69
= 70 17
imp 3429 1014
spec 1016 112 1507
spec 4593 1 4594
mp 4510 4595 1507
subst 1906 1 51 4596 1918
spec 53 5 1507
subst 4592 51 1 4597 4598
refl 59
law 4600
subst 4591 59 5 4599 4601
imp 568 1133
all 4603
all 4604
= 1330 3450
imp 4606 89
all 4607
imp 4608 89
+ 3455 252
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 89
imp 4605 4618
imp 4619 89
imp 4620 89
imp 232 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
= 1 3064
add0 17
law 4631
refl 2358
law 4633
subst 4630 2358 17 4632 4634
subst 4629 17 2358 4635 1507
subst 4590 5 59 4602 4636
intro 4637
gen 4638
mp 4552 4553 4639
imp 2020 1298
all 4641
all 4642
imp 4643 3937
imp 4644 89
imp 4645 89
imp 232 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 3613 1314
imp 4655 89
imp 4656 89
imp 232 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
* 1 569
= 5 4666
imp 4667 89
imp 4665 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4654 4673
imp 2745 1030
imp 4675 89
imp 4676 89
imp 232 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
* 1 576
= 5 4686
imp 4687 89
imp 2253 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4685 4693
all 4694
spec 1086 127 1507
spec 4695 5 4696
spec 4674 1 4697
mp 3970 4698 1507
+ 780 1621
= 169 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 1298
all 4705
all 4706
+ 576 620
s 4708
* 4709 5
s 4710
= 2821 4711
imp 4712 89
all 4713
imp 4714 89
* 1 4711
+ 4716 2819
= 17 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
imp 4724 89
imp 4707 4725
imp 4726 89
imp 4727 89
imp 232 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
+ 1282 2059
= 169 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 1617
all 4742
all 4743
s 4456
* 4745 5
s 4746
= 722 4747
imp 4748 89
all 4749
imp 4750 89
* 1 4747
+ 4752 112
= 17 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
imp 4760 89
imp 4744 4761
imp 4762 89
imp 4763 89
imp 232 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
* 311 252
* 2420 569
= 4774 1
* 112 2503
* 127 971
= 4777 2881
subst 3984 5 2503 1507 3992
refl 4776
law 4780
subst 4778 2503 5 4779 4781
* 1 854
= 1 4777
= 4777 1
* 1076 252
* 935 1
* 5 2881
= 4787 4788
spec 86 1 1507
spec 85 112 4790
spec 4789 252 4791
= 4774 4666
spec 2883 1 2884
refl 4773
law 4795
subst 4793 311 1076 4794 4796
= 1 4774
* 2420 1
* 127 59
= 4799 4800
* 3106 1
* 252 59
= 4802 4803
all 4804
spec 86 112 1507
spec 4805 1 4806
spec 4801 252 4807
subst 4798 4773 4776 4808 4796
subst 4785 4773 4786 4797 4809
subst 4785 4786 4783 4792 4810
subst 4784 4776 4783 4811 4781
subst 4775 4786 4783 4792 4797
subst 4775 4783 4776 4812 4813
subst 4775 4776 148 4782 4814
imp 568 1617
all 4816
all 4817
* 4075 780
s 4819
+ 4820 1
= 4821 3450
imp 4822 89
all 4823
imp 4824 89
+ 3455 4819
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 4833 89
imp 4818 4834
imp 4835 89
imp 4836 89
imp 232 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
s 133
+ 127 168
+ 252 112
s 4848
= 4849 1
+ 17 127
+ 51 4851
+ 252 356
= 1 4853
= 4853 1
+ 51 17
+ 127 4856
+ 252 3022
= 4858 1
+ 51 133
+ 51 4848
= 4861 289
+ 1 252
= 1273 4863
spec 15 127 1507
spec 4864 17 4865
refl 4860
law 4867
subst 4862 133 4851 4866 4868
+ 252 289
+ 51 1273
= 4870 4871
+ 569 8
+ 5 1585
= 4873 4874
all 4875
spec 34 127 1507
spec 4876 51 4877
spec 4872 17 4878
subst 4859 4860 4852 4869 4879
= 4853 1273
= 356 1
+ 1 112
= 113 4883
spec 15 17 1507
spec 4884 51 4885
= 1 3056
= 3056 1
= 3065 193
refl 2359
law 4890
subst 4889 2358 17 4632 4891
addS 17 0
law 4893
subst 4888 2359 168 4892 4894
refl 2353
law 4896
subst 4887 2353 168 4895 4897
subst 4882 2353 4856 4886 4898
refl 4847
law 4900
subst 4881 168 4856 4899 4901
subst 4855 4857 4852 4880 4902
subst 4854 4847 4852 4903 4901
+ 4851 51
+ 112 252
+ 4906 51
= 4907 1
+ 17 3024
+ 112 289
+ 51 113
= 4910 4911
+ 127 8
+ 5 128
= 4913 4914
all 4915
spec 34 17 1507
spec 4916 51 4917
spec 4912 127 4918
+ 17 3061
+ 252 51
+ 112 4921
= 4922 113
spec 4864 51 4865
refl 4920
law 4925
subst 4923 3061 3024 4924 4926
+ 4906 1
+ 112 1273
= 4928 4929
+ 127 5
+ 4931 1
= 4932 4913
all 4933
spec 23 17 1507
spec 4934 127 4935
spec 4930 51 4936
subst 4908 4920 4909 4927 4937
subst 4908 4909 4852 4919 4938
s 4851
= 1 4907
+ 4851 0
s 4942
+ 4906 0
s 4944
= 4945 193
add0 4851
law 4947
refl 4943
law 4949
subst 4946 4942 4851 4948 4950
addS 4851 0
law 4952
subst 4908 4943 4940 4951 4953
refl 4905
law 4955
subst 4941 4905 4940 4954 4956
= 4849 193
refl 4846
law 4959
subst 4958 133 4851 4866 4960
subst 4850 4940 4905 4957 4961
subst 4850 4905 4852 4939 4962
subst 4850 4852 4847 4904 4963
+ 780 576
= 169 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 1298
all 4970
all 4971
+ 576 252
s 4973
* 4974 5
s 4975
= 4050 4976
imp 4977 89
all 4978
imp 4979 89
* 1 4976
+ 4981 2394
= 17 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4980 4987
imp 4988 89
imp 4989 89
imp 4972 4990
imp 4991 89
imp 4992 89
imp 232 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
+ 1282 747
= 169 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 1617
all 5007
all 5008
s 1148
* 5010 5
s 5011
= 722 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 112
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
imp 5025 89
imp 5009 5026
imp 5027 89
imp 5028 89
imp 232 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
s 5002
= 169 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 1617
all 5043
all 5044
s 5010
* 5046 5
s 5047
= 2748 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 2746
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
imp 5061 89
imp 5045 5062
imp 5063 89
imp 5064 89
imp 232 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5037 5073
imp 850 1720
all 5075
all 5076
* 112 1282
s 5078
+ 5079 1
= 5080 859
imp 5081 89
all 5082
imp 5083 89
+ 864 5078
= 17 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 89
imp 5077 5093
imp 5094 89
imp 5095 89
imp 232 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 1860 5104
all 5105
spec 887 252 1507
spec 5106 133 5107
spec 5074 311 5108
= 4202 5012
imp 5110 89
all 5111
imp 5112 89
+ 5017 4200
= 17 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 5121 89
imp 5009 5122
imp 5123 89
imp 5124 89
imp 232 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 4665 5133
spec 5134 1 1507
mp 3183 5135 1507
mp 5001 5109 5136
subst 4845 4846 4847 4964 5137
subst 4772 4773 148 4815 5138
intro 5139
mp 3971 1507 1507
intro 5141
intro 5142
mp 3973 1507 5143
intro 5144
dne 5145
mp 3971 5140 5146
intro 5147
mp 3183 1507 1507
intro 5149
intro 5150
mp 3973 1507 5151
intro 5152
dne 5153
mp 3183 5148 5154
intro 5155
mp 3974 5156 1507
mp 4736 1507 5157
intro 5158
gen 5159
mp 3976 4699 5160
intro 5161
dne 5162
intro 5163
gen 5164
intro 5165
gen 5166
mp 4496 4640 5167
intro 5168
gen 5169
gen 5170
gen 5171
mp 1194 4455 5172
intro 5173
imp 3948 104
imp 2050 5175
all 5176
all 5177
imp 1115 5178
all 5179
= 619 219
imp 5181 89
all 5182
imp 5183 89
+ 224 127
= 17 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
imp 5192 89
imp 1947 5193
imp 5194 89
imp 5195 89
imp 232 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 1958 104
imp 5204 5205
all 5206
all 5207
ind 1115
= 17 1
imp 4510 1014
spec 1016 17 1507
spec 5211 1 5212
mp 1958 5213 1507
subst 1906 1 51 5214 1918
spec 5211 5 5212
mp 5204 5216 1507
subst 5210 51 1 5215 5217
intro 5218
intro 5219
gen 5220
gen 5221
mp 5208 5209 5222
= 17 2882
imp 5224 89
imp 1576 5225
imp 5226 89
imp 5227 89
all 5228
imp 2469 3972
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 2094 5234
imp 850 1298
all 5236
all 5237
imp 5238 1030
imp 5239 89
imp 5240 89
imp 232 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 2222 4668
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5249 5254
all 5255
spec 1086 112 1507
spec 5256 17 5257
spec 5235 5 5258
mp 2050 5259 1507
= 17 2503
imp 5261 89
imp 2469 5262
imp 5263 89
imp 5264 89
all 5265
= 619 2069
imp 5267 89
all 5268
imp 5269 89
+ 2074 127
= 17 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5270 5276
imp 5277 89
imp 5278 89
imp 2066 5279
imp 5280 89
imp 5281 89
imp 232 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 2181 3205
imp 5291 89
imp 5292 89
imp 232 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 4668
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 2165 5306
spec 4695 112 4696
spec 5307 5 5308
mp 5290 5309 1507
= 112 17
= 127 1
* 17 569
= 5313 1
= 1 112
mp 5261 1507 1507
intro 5316
intro 5317
mp 5263 1507 5318
intro 5319
dne 5320
refl 17
law 5322
subst 5315 17 2503 5321 5323
= 5313 4666
= 1330 2183
imp 5326 89
all 5327
imp 5328 89
+ 2188 252
= 17 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5329 5335
imp 5336 89
imp 5337 89
imp 2181 5338
imp 5339 89
imp 5340 89
imp 232 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5301 5210
imp 5349 5350
imp 4309 104
imp 3874 5352
all 5353
spec 5354 5 1507
spec 5351 1 5355
= 112 253
imp 5357 89
imp 2129 5358
mp 2129 1507 1507
intro 5360
intro 5361
mp 5359 1507 5362
intro 5363
dne 5364
mp 2129 5356 5365
mp 2469 1507 1507
intro 5367
intro 5368
mp 5263 1507 5369
intro 5370
dne 5371
mp 2469 5366 5372
refl 253
law 5374
subst 5325 5 1 5373 5375
subst 5314 2503 17 5324 5376
mp 5357 1507 1507
intro 5378
intro 5379
mp 5359 1507 5380
intro 5381
dne 5382
subst 5312 253 17 5377 5383
mp 5311 1507 5384
intro 5385
gen 5386
mp 5266 5310 5387
intro 5388
dne 5389
mp 37 1507 5390
intro 5391
gen 5392
mp 5229 5260 5393
intro 5394
dne 5395
intro 5396
intro 5397
gen 5398
gen 5399
intro 5400
gen 5401
mp 5180 5223 5402
gen 5403
mp 1117 5174 5404
intro 5405
imp 5229 89
= 112 2503
imp 5408 89
imp 2469 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
* 620 17
s 5415
= 7 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 5
= 112 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
imp 5429 89
all 5430
= 252 244
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 242 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
all 5441
spec 393 5 1507
spec 5442 1 5443
spec 391 112 5444
= 127 4666
imp 5446 89
imp 5301 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
spec 5450 1 1507
= 127 225
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 223 5458
imp 5459 89
= 569 244
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 242 5465
imp 5466 89
= 569 1125
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 1124 5472
imp 5473 89
imp 5467 5474
imp 1198 5475
all 5476
all 5477
= 169 1203
imp 5479 89
all 5480
imp 5481 89
+ 1208 17
= 127 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 89
imp 5478 5491
imp 5492 89
imp 5493 89
imp 5460 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
spec 2467 17 1507
= 217 2316
imp 5501 89
all 5502
imp 5503 89
* 1 2316
+ 5505 51
= 112 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5504 5511
imp 5512 89
* 256 127
s 5514
= 907 5515
imp 5516 89
all 5517
imp 5518 89
* 1 5515
+ 5520 905
= 252 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5519 5526
imp 5527 89
imp 804 5528
imp 1045 5529
all 5530
all 5531
imp 5532 5430
imp 5533 89
imp 5534 89
imp 5513 5535
imp 5536 89
spec 5497 5 1507
mp 5513 1507 1507
= 722 2059
imp 5540 89
all 5541
imp 5542 89
= 7 441
imp 5544 89
all 5545
imp 5546 89
* 1 441
+ 5548 5
= 569 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5547 5554
imp 5555 89
* 1969 252
s 5557
= 1120 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 1118
= 569 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
imp 5556 5571
imp 5543 5572
* 256 569
s 5574
= 1285 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 1283
= 576 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
imp 585 5588
imp 2134 5589
all 5590
spec 5591 5 1507
spec 5573 1 5592
= 1692 1621
imp 5594 89
all 5595
imp 5596 89
= 722 747
imp 5598 89
all 5599
imp 5600 89
= 1785 5
imp 5602 89
all 5603
imp 5604 89
imp 5605 1550
imp 5601 5606
spec 2311 569 2312
spec 5607 846 5608
mp 1045 5609 1507
spec 102 569 1507
mp 5597 5610 5611
mp 2020 5593 5612
mp 804 5613 1507
intro 5614
intro 5615
gen 5616
gen 5617
mp 5532 1507 5618
mp 5429 5619 1507
intro 5620
mp 5534 5539 5621
intro 5622
mp 5537 5538 5623
intro 5624
mp 5499 5500 5625
intro 5626
mp 2469 1507 5627
* 1990 17
s 5629
= 973 5630
imp 5631 89
all 5632
imp 5633 89
* 1 5630
+ 5635 971
= 112 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5634 5641
imp 5642 89
= 619 5630
imp 5644 89
all 5645
imp 5646 89
+ 5635 127
= 112 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5647 5653
imp 5654 89
* 2067 112
s 5656
= 1330 5657
imp 5658 89
all 5659
imp 5660 89
* 1 5657
+ 5662 252
= 127 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5661 5668
imp 5669 89
= 7 5657
imp 5671 89
all 5672
imp 5673 89
+ 5662 5
= 127 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
imp 5682 5312
imp 5670 5683
* 2138 127
s 5685
= 169 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 17
= 252 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
= 7 5686
imp 5700 89
all 5701
imp 5702 89
+ 5691 5
= 252 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5703 5709
imp 5710 89
imp 5711 104
imp 5699 5712
all 5713
= 169 441
imp 5715 89
all 5716
imp 5717 89
+ 5548 17
= 569 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5718 5724
imp 5725 89
imp 5556 104
imp 5726 5727
all 5728
all 5729
= 576 519
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 517 5735
imp 5736 89
= 576 674
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 673 5742
imp 5743 89
imp 5744 104
imp 5737 5745
all 5746
all 5747
all 5748
spec 687 17 1507
spec 5749 5 5750
spec 5730 618 5751
spec 5714 112 5752
spec 5684 2503 5753
mp 5655 5754 1507
= 1653 846
imp 5756 89
all 5757
imp 5758 89
* 846 112
s 5760
= 7 5761
imp 5762 89
all 5763
imp 5764 89
* 1 5761
+ 5766 5
= 127 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5765 5772
imp 5773 89
= 817 5657
imp 5775 89
all 5776
imp 5777 89
+ 5662 815
= 127 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5778 5784
imp 5785 89
imp 5774 5786
imp 5759 5787
imp 2020 5529
all 5789
spec 5790 127 1507
spec 5788 1 5791
spec 92 618 1507
mp 2102 5792 5793
mp 5429 5794 1507
mp 5643 5755 5795
mp 5408 5628 5796
intro 5797
mp 5411 5453 5798
intro 5799
mp 5452 1507 5800
intro 5801
gen 5802
mp 5431 5445 5803
intro 5804
dne 5805
intro 5806
mp 1029 1507 1507
intro 5808
intro 5809
mp 1031 1507 5810
intro 5811
dne 5812
mp 1029 5807 5813
intro 5814
mp 853 1507 1507
intro 5816
intro 5817
mp 1031 1507 5818
intro 5819
dne 5820
mp 853 5815 5821
intro 5822
mp 1032 1507 1507
intro 5824
intro 5825
mp 1034 1507 5826
intro 5827
dne 5828
mp 1032 5823 5829
intro 5830
mp 232 1507 1507
intro 5832
intro 5833
mp 1034 1507 5834
intro 5835
dne 5836
mp 232 5831 5837
intro 5838
mp 1035 5839 1507
mp 5414 1507 5840
intro 5841
gen 5842
mp 1037 1507 5843
intro 5844
dne 5845
mp 5407 1507 5846
intro 5847
gen 5848
mp 1040 1507 5849
intro 5850
dne 5851
intro 5852
gen 5853
gen 5854
gen 5855
mp 1087 5406 5856
intro 5857
= 5 51
= 17 51
= 619 2316
imp 5861 89
all 5862
imp 5863 89
+ 5505 127
= 112 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
= 7 2316
imp 5873 89
all 5874
imp 5875 89
+ 5505 5
= 112 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5876 5882
imp 5883 89
= 112 1
imp 5884 5885
imp 5872 5886
= 169 2327
imp 5888 89
all 5889
imp 5890 89
* 1 2327
+ 5892 17
= 127 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5891 5898
imp 5899 89
= 7 2327
imp 5901 89
all 5902
imp 5903 89
+ 5892 5
= 127 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5904 5910
imp 5911 89
imp 5912 104
imp 5900 5913
all 5914
= 569 519
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 517 5920
imp 5921 89
= 569 674
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 673 5927
imp 5928 89
imp 5929 104
imp 5922 5930
all 5931
all 5932
all 5933
spec 687 5 1507
spec 5934 1 5935
spec 685 0 5936
spec 5915 17 5937
spec 5887 51 5938
mp 1001 5939 1507
mp 232 5940 1507
intro 5941
mp 1001 1507 1507
intro 5943
intro 5944
mp 1003 1507 5945
intro 5946
dne 5947
mp 1001 5942 5948
intro 5949
mp 989 1507 1507
intro 5951
intro 5952
mp 1003 1507 5953
intro 5954
dne 5955
mp 989 5950 5956
intro 5957
mp 1004 1507 1507
intro 5959
intro 5960
mp 1006 1507 5961
intro 5962
dne 5963
mp 1004 5958 5964
intro 5965
mp 1006 1507 5834
intro 5967
dne 5968
mp 232 5966 5969
intro 5970
mp 1007 5971 1507
mp 5860 1507 5972
intro 5973
gen 5974
mp 1009 1507 5975
intro 5976
dne 5977
mp 5859 1507 5978
intro 5979
gen 5980
mp 1012 1507 5981
intro 5982
dne 5983
intro 5984
gen 5985
gen 5986
mp 1017 5858 5987
intro 5988
+ 148 1
= 5990 17
imp 5991 89
all 5992
imp 5993 89
= 113 148
imp 5995 89
all 5996
imp 5997 89
= 128 146
imp 5999 89
all 6000
imp 6001 89
= 147 5
imp 6003 89
all 6004
imp 6005 89
imp 6006 692
imp 6002 6007
= 1273 17
imp 6009 89
all 6010
imp 6011 89
imp 108 1883
imp 6012 6013
all 6014
spec 125 17 1507
spec 6015 70 6016
spec 6008 5 6017
= 128 2420
imp 6019 89
all 6020
imp 6021 89
imp 302 6022
spec 332 17 1507
spec 6023 1 6024
spec 1520 1 1521
mp 97 6026 3567
subst 191 0 1 1507 1526
mp 191 1507 6028
intro 6029
mp 1518 6027 6030
mp 302 6025 6031
mp 5998 6018 6032
= 148 1
imp 6034 6006
spec 110 70 1507
spec 6035 5 6036
mp 963 6037 1507
mp 5994 6033 6038
intro 6039
* 17 0
mul0 17
law 6042
= 148 311
refl 70
law 6045
subst 6044 1 0 1507 6046
subst 6034 6041 0 6043 6047
= 1 148
subst 6049 70 5 1507 6046
subst 5210 70 0 6048 6050
mp 903 1507 6051
intro 6052
mp 192 6040 6053
mp 117 1507 6054
intro 6055
gen 6056
mp 965 1507 6057
intro 6058
dne 6059
intro 6060
intro 6061
gen 6062
gen 6063
mp 970 5989 6064
intro 6065
mp 953 1507 1507
intro 6067
intro 6068
mp 955 1507 6069
intro 6070
dne 6071
mp 950 1507 1507
intro 6073
intro 6074
mp 952 6072 6075
intro 6076
dne 6077
mp 897 6078 1507
mp 298 6079 1507
intro 6080
intro 6081
intro 6082
gen 6083
gen 6084
gen 6085
mp 962 6066 6086
intro 6087
imp 1041 89
all 6089
imp 6090 89
imp 891 6091
all 6092
imp 1013 89
all 6094
imp 6095 89
ind 891
spec 6094 51 1507
spec 287 1 1507
mp 287 6098 6099
intro 6100
mp 6096 6097 6101
imp 3948 89
all 6103
imp 6104 89
spec 6103 3053 1507
s 2297
+ 6107 1
= 6108 2025
imp 6109 89
all 6110
imp 6111 89
+ 2030 2297
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
imp 2023 6121
imp 6122 89
imp 6123 89
imp 232 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 1075 6132
* 112 576
s 6134
+ 6135 1
= 6136 859
imp 6137 89
all 6138
imp 6139 89
+ 864 6134
= 17 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6140 6146
imp 6147 89
imp 6148 89
imp 3959 6149
imp 6150 89
imp 6151 89
imp 232 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 1147 6160
all 6161
spec 887 17 1507
spec 6162 5 6163
spec 6133 1 6164
mp 845 6165 1507
mp 884 6106 6166
intro 6167
mp 6105 1507 6168
intro 6169
gen 6170
mp 890 1507 6171
intro 6172
dne 6173
intro 6174
gen 6175
mp 6093 6102 6176
gen 6177
mp 893 6088 6178
intro 6179
* 127 569
s 6181
+ 6182 1
= 6183 2025
imp 6184 89
all 6185
imp 6186 89
+ 2030 6181
= 17 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6187 6193
imp 6194 89
imp 6195 89
imp 2023 6196
imp 6197 89
imp 6198 89
imp 232 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
* 252 576
s 6208
+ 6209 1
= 6210 2069
imp 6211 89
all 6212
imp 6213 89
+ 2074 6208
= 17 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 6214 6220
imp 6221 89
imp 6222 89
imp 2066 6223
imp 6224 89
imp 6225 89
imp 232 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
= 7 438
imp 6235 89
all 6236
imp 6237 89
* 1 438
+ 6239 5
= 569 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6238 6245
imp 6246 89
imp 6247 251
imp 2063 6248
all 6249
all 6250
imp 6251 89
imp 6222 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 585 251
imp 2134 6260
all 6261
all 6262
imp 6263 89
imp 2153 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
= 780 749
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 746 6277
imp 6278 89
imp 6279 251
imp 740 6280
all 6281
all 6282
imp 6283 89
imp 736 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
all 6292
all 6293
spec 772 5 1507
spec 6294 1 6295
spec 770 356 6296
spec 6272 2873 6297
* 569 747
s 6299
+ 6300 1
= 6301 2140
imp 6302 89
all 6303
imp 6304 89
+ 2145 6299
= 17 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 6305 6311
imp 6312 89
imp 6313 89
imp 2137 6314
imp 6315 89
imp 6316 89
imp 232 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
* 576 780
s 6326
+ 6327 1
= 6328 2591
imp 6329 89
all 6330
imp 6331 89
+ 2596 6326
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6332 6338
imp 6339 89
imp 6340 89
imp 2588 6341
imp 6342 89
imp 6343 89
imp 232 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
= 112 225
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 223 6357
imp 6358 89
= 252 1290
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 1289 6364
imp 6365 89
imp 5438 6366
imp 2134 6367
all 6368
all 6369
= 112 6306
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6305 6375
imp 6376 89
imp 6377 89
imp 6370 6378
imp 6379 89
imp 6380 89
imp 6359 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
spec 6350 5 1507
spec 6384 1 1507
= 217 2327
imp 6389 89
all 6390
imp 6391 89
+ 5892 51
= 127 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6392 6398
imp 6399 89
= 289 846
imp 6401 89
all 6402
imp 6403 89
= 289 1621
imp 6405 89
all 6406
imp 6407 89
= 7 2407
imp 6409 89
all 6410
imp 6411 89
* 1 2407
+ 6413 5
= 252 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6421 5884
imp 6408 6422
spec 6250 0 1507
spec 6423 51 6424
spec 293 252 1507
mp 6404 6425 6426
mp 6400 6427 1507
mp 232 1507 6428
= 5 576
imp 6430 89
* 256 252
s 6432
= 1120 6433
imp 6434 89
all 6435
imp 6436 89
* 1 6433
+ 6438 1118
= 569 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6437 6444
imp 6445 89
= 1933 2059
imp 6447 89
all 6448
imp 6449 89
= 1970 2130
imp 6451 89
all 6452
imp 6453 89
* 1969 569
s 6455
= 7 6456
imp 6457 89
all 6458
imp 6459 89
* 1 6456
+ 6461 5
= 576 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6460 6467
imp 6468 89
* 1969 127
s 6470
= 7 6471
imp 6472 89
all 6473
imp 6474 89
* 1 6471
+ 6476 5
= 252 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6475 6482
imp 6483 89
imp 6469 6484
imp 6454 6485
* 1 747
imp 756 6247
imp 2585 6488
all 6489
spec 6490 6 1507
spec 6486 6487 6491
imp 1550 1978
spec 175 6 1507
spec 6493 576 6494
mp 1198 6495 1507
mp 6450 6492 6496
= 722 780
imp 6498 89
all 6499
imp 6500 89
* 356 569
s 6502
= 7 6503
imp 6504 89
all 6505
imp 6506 89
* 1 6503
+ 6508 5
= 576 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6507 6514
imp 6515 89
= 1285 6456
imp 6517 89
all 6518
imp 6519 89
+ 6461 1283
= 576 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6520 6526
imp 6527 89
imp 6516 6528
imp 6501 6529
* 256 576
s 6531
= 1604 6532
imp 6533 89
all 6534
imp 6535 89
* 1 6532
+ 6537 1602
= 747 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6536 6543
imp 6544 89
imp 756 6545
imp 2178 6546
all 6547
spec 6548 5 1507
spec 6530 1 6549
mp 1198 6550 1507
all 6490
imp 2634 790
all 6553
all 6554
= 722 2130
imp 6556 89
all 6557
imp 6558 89
imp 681 6516
imp 6559 6560
imp 6555 6561
s 1704
= 169 6563
imp 6564 89
all 6565
imp 6566 89
* 168 780
s 6568
= 7 6569
imp 6570 89
all 6571
imp 6572 89
* 1 6569
+ 6574 5
= 1282 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
imp 6582 756
imp 6567 6583
all 6584
all 6585
imp 6247 756
imp 2585 6587
imp 6586 6588
all 6589
* 168 1282
s 6591
= 7 6592
imp 6593 89
all 6594
imp 6595 89
* 1 6592
+ 6597 5
= 1601 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6596 6603
imp 6604 89
imp 6605 789
imp 568 6606
all 6607
all 6608
imp 585 789
imp 797 6610
imp 6609 6611
all 6612
all 6613
* 168 1601
s 6615
= 7 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 5
= 1704 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
= 1282 578
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 575 6634
imp 6635 89
imp 6629 6636
imp 568 6637
all 6638
all 6639
= 747 700
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 698 6645
imp 6646 89
imp 6647 6582
imp 797 6648
imp 6640 6649
all 6650
all 6651
all 6652
* 168 1704
s 6654
= 7 6655
imp 6656 89
all 6657
imp 6658 89
* 1 6655
+ 6660 5
= 1795 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6659 6666
imp 6667 89
imp 6668 585
imp 568 6669
all 6670
all 6671
imp 804 6605
imp 797 6673
imp 6672 6674
all 6675
all 6676
all 6677
all 6678
= 3283 782
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 779 6684
imp 6685 89
imp 6686 585
imp 568 6687
all 6688
all 6689
= 1704 578
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 575 6695
imp 6696 89
imp 804 6697
imp 797 6698
imp 6690 6699
all 6700
all 6701
all 6702
all 6703
all 6704
spec 813 252 1507
spec 6705 127 6706
spec 6679 112 6707
spec 6653 17 6708
spec 6614 1621 6709
spec 6590 5 6710
spec 6562 1 6711
mp 6552 6712 1507
mp 2063 6713 1507
mp 251 6714 1507
mp 6247 6551 6715
mp 6446 6497 6716
intro 6717
= 25 747
imp 6719 89
all 6720
imp 6721 89
imp 5210 89
imp 6723 1550
imp 121 6724
spec 210 5 1507
spec 6725 576 6726
= 722 6
imp 6728 89
all 6729
imp 6730 89
imp 6731 121
spec 325 5 1507
spec 6732 576 6733
mp 2063 6734 1507
mp 6722 6727 6735
mp 6431 6736 1507
mp 1198 6718 6737
mp 1132 1507 6738
intro 6739
* 17 1282
s 6741
+ 6742 1
s 6
* 6744 127
s 6745
= 6743 6746
imp 6747 89
all 6748
imp 6749 89
* 1 6746
+ 6751 6741
= 252 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 6750 6757
imp 6758 89
subst 3984 5 576 1507 3992
* 2638 127
s 6761
= 1285 6762
imp 6763 89
all 6764
imp 6765 89
* 1 6762
+ 6767 1283
= 252 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6766 6773
imp 6774 89
* 2059 112
s 6776
= 7 6777
imp 6778 89
all 6779
imp 6780 89
* 1 6777
+ 6782 5
= 127 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6781 6788
imp 6789 89
= 1739 6777
imp 6791 89
all 6792
imp 6793 89
+ 6782 576
= 127 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
* 2130 127
s 6803
= 3245 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 747
= 252 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
= 7 6804
imp 6818 89
all 6819
imp 6820 89
+ 6809 5
= 252 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
= 576 1
imp 6829 6830
imp 6817 6831
* 2581 252
s 6833
= 169 6834
imp 6835 89
all 6836
imp 6837 89
* 1 6834
+ 6839 17
= 569 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6838 6845
imp 6846 89
= 7 6834
imp 6848 89
all 6849
imp 6850 89
+ 6839 5
= 569 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6851 6857
imp 6858 89
imp 6859 104
imp 6847 6860
all 6861
= 169 6503
imp 6863 89
all 6864
imp 6865 89
+ 6508 17
= 576 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6866 6872
imp 6873 89
imp 6516 104
imp 6874 6875
all 6876
all 6877
= 747 519
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 517 6883
imp 6884 89
= 747 674
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 673 6890
imp 6891 89
imp 6892 104
imp 6885 6893
all 6894
all 6895
all 6896
spec 687 112 1507
spec 6897 17 6898
spec 6878 576 6899
spec 6862 569 6900
spec 6832 1 6901
* 2059 252
s 6903
= 1739 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 576
= 569 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
= 3245 2059
imp 6918 89
all 6919
imp 6920 89
+ 2130 1
= 6922 2130
imp 6923 89
all 6924
imp 6925 89
* 2130 569
s 6927
= 7 6928
imp 6929 89
all 6930
imp 6931 89
* 1 6928
+ 6933 5
= 576 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6932 6939
imp 6940 89
imp 6941 6829
imp 6926 6942
spec 6490 576 1507
spec 6943 569 6944
spec 92 1621 1507
mp 6921 6945 6946
mp 6917 6947 1507
mp 6802 6902 6948
= 169 482
imp 6950 89
all 6951
imp 6952 89
* 1 482
+ 6954 17
= 252 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6953 6960
imp 6961 89
subst 6962 5 576 1507 1507
mp 6790 6949 6963
subst 6775 569 1 6964 1507
subst 6759 576 5 6760 6965
mp 1132 1507 6966
intro 6967
mp 6431 6740 6968
intro 6969
dne 6970
intro 6971
intro 6972
gen 6973
gen 6974
mp 2066 1507 6975
mp 6222 6976 1507
intro 6977
mp 6225 6429 6978
intro 6979
mp 6228 6388 6980
intro 6981
mp 6386 6387 6982
intro 6983
intro 6984
mp 6251 1507 1507
intro 6986
intro 6987
mp 6253 1507 6988
intro 6989
dne 6990
mp 6251 6985 6991
intro 6992
mp 6222 1507 1507
intro 6994
intro 6995
mp 6253 1507 6996
intro 6997
dne 6998
mp 6222 6993 6999
intro 7000
mp 6254 7001 1507
mp 6352 1507 7002
intro 7003
gen 7004
mp 6256 1507 7005
intro 7006
dne 7007
mp 6325 1507 7008
intro 7009
gen 7010
mp 6259 6298 7011
intro 7012
dne 7013
intro 7014
mp 736 1507 1507
intro 7016
intro 7017
mp 835 1507 7018
intro 7019
dne 7020
mp 736 7015 7021
intro 7022
mp 833 1507 1507
intro 7024
intro 7025
mp 835 1507 7026
intro 7027
dne 7028
mp 833 7023 7029
intro 7030
mp 836 1507 1507
intro 7032
intro 7033
mp 838 1507 7034
intro 7035
dne 7036
mp 836 7031 7037
intro 7038
mp 838 1507 5834
intro 7040
dne 7041
mp 232 7039 7042
intro 7043
mp 839 7044 1507
mp 6234 1507 7045
intro 7046
gen 7047
mp 841 1507 7048
intro 7049
dne 7050
mp 6207 1507 7051
intro 7052
gen 7053
mp 844 1507 7054
intro 7055
dne 7056
intro 7057
gen 7058
gen 7059
gen 7060
mp 888 6180 7061
intro 7062
* 356 576
s 7064
= 7 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 5
= 747 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
imp 7078 89
all 7079
imp 789 89
all 7081
imp 7082 89
= 1282 244
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 242 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
all 7093
spec 393 569 1507
spec 7094 252 7095
spec 7083 5 7096
= 169 7065
imp 7098 89
all 7099
imp 7100 89
+ 7070 17
= 747 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7101 7107
imp 7108 89
* 618 747
s 7110
= 7 7111
imp 7112 89
all 7113
imp 7114 89
* 1 7111
+ 7116 5
= 780 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7115 7122
imp 7123 89
* 618 569
s 7125
= 169 7126
imp 7127 89
all 7128
imp 7129 89
* 1 7126
+ 7131 17
= 576 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7130 7137
imp 7138 89
= 7 7126
imp 7140 89
all 7141
imp 7142 89
+ 7131 5
= 576 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7143 7149
imp 7150 89
imp 7151 104
imp 7139 7152
* 620 576
s 7154
= 169 7155
imp 7156 89
all 7157
imp 7158 89
* 1 7155
+ 7160 17
= 747 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 7159 7166
imp 7167 89
= 7 7155
imp 7169 89
all 7170
imp 7171 89
+ 7160 5
= 747 7173
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7172 7178
imp 7179 89
imp 7180 104
imp 7168 7181
all 7182
* 356 747
s 7184
= 169 7185
imp 7186 89
all 7187
imp 7188 89
* 1 7185
+ 7190 17
= 780 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7189 7196
imp 7197 89
= 7 7185
imp 7199 89
all 7200
imp 7201 89
+ 7190 5
= 780 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7202 7208
imp 7209 89
imp 7210 104
imp 7198 7211
all 7212
all 7213
= 1282 519
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 517 7219
imp 7220 89
= 1282 674
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 673 7226
imp 7227 89
imp 7228 104
imp 7221 7229
all 7230
all 7231
all 7232
spec 687 252 1507
spec 7233 127 7234
spec 7214 17 7235
spec 7183 1 7236
spec 7153 5 7237
= 619 252
imp 7239 89
all 7240
imp 7241 89
imp 7124 7151
imp 7242 7243
imp 740 6583
all 7245
spec 7246 17 1507
spec 7244 1 7247
mp 1580 7248 1507
mp 7078 7249 1507
mp 5556 7238 7250
mp 5726 7251 1507
subst 7124 1 5 7252 1507
mp 7109 1507 7253
intro 7254
gen 7255
mp 7080 7097 7256
intro 7257
dne 7258
intro 7259
intro 7260
intro 7261
gen 7262
gen 7263
gen 7264
gen 7265
gen 7266
gen 7267
gen 7268
mp 814 7063 7269
intro 7270
imp 421 341
imp 302 7272
all 7273
+ 252 17
+ 7275 1
= 7276 5
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7274 7281
imp 7282 89
imp 7283 89
imp 302 7284
imp 7285 89
imp 7286 89
all 7287
+ 569 112
+ 7289 1
= 7290 5
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 344 7295
imp 7296 89
imp 7297 89
imp 302 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
spec 354 113 1507
spec 7303 5 7304
imp 789 251
imp 1045 7306
all 7307
all 7308
imp 7309 89
imp 1099 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 756 707
imp 740 7319
all 7320
all 7321
imp 7322 89
all 7323
imp 1329 341
imp 302 7325
all 7326
imp 789 707
imp 1045 7328
all 7329
all 7330
imp 7331 89
all 7332
imp 7333 89
imp 3399 7334
imp 7327 7335
imp 302 7336
= 1692 5
imp 7338 89
all 7339
imp 7340 89
imp 6582 707
imp 568 7342
all 7343
all 7344
imp 7345 89
all 7346
imp 7347 89
imp 7341 7348
imp 344 7349
imp 302 7350
all 7351
= 1601 578
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 575 7357
imp 7358 89
imp 7359 707
imp 568 7360
all 7361
all 7362
imp 7363 89
all 7364
imp 7365 89
imp 5605 7366
imp 344 7367
imp 302 7368
all 7369
all 7370
spec 720 127 1507
spec 7371 112 7372
spec 7352 17 7373
spec 7337 1 7374
mp 302 7375 1507
mp 7274 7376 1507
= 1273 7275
imp 7378 89
all 7379
imp 7380 89
= 1585 7289
imp 7382 89
all 7383
imp 7384 89
imp 7294 3399
imp 7385 7386
= 1692 17
imp 7388 89
all 7389
imp 7390 89
imp 108 7341
imp 7391 7392
all 7393
spec 125 127 1507
spec 7394 4931 7395
spec 7387 1 7396
= 4931 4931
spec 7379 5 1507
refl 4931
law 7400
mp 7398 7399 7401
intro 7402
mp 7381 7397 7403
mp 7280 7404 1507
mp 1883 7377 7405
imp 6582 251
imp 1198 7407
all 7408
all 7409
imp 7410 89
imp 3625 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
s 2803
= 619 7420
imp 7421 89
all 7422
imp 7423 89
* 1 7420
+ 7425 127
= 5 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7424 7431
imp 7432 89
= 127 6240
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 6238 7438
imp 7439 89
= 112 6240
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 6238 7445
imp 7446 89
imp 7440 7447
imp 1045 7448
all 7449
all 7450
imp 7451 89
imp 7433 7452
imp 7453 89
imp 7454 89
all 7455
imp 1329 473
imp 302 7457
all 7458
imp 1652 554
imp 302 7460
all 7461
* 846 127
s 7463
= 169 7464
imp 7465 89
all 7466
imp 7467 89
* 1 7464
+ 7469 17
= 5 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7468 7475
imp 7476 89
= 252 578
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 575 7482
imp 7483 89
imp 7484 592
imp 1198 7485
all 7486
all 7487
imp 7488 89
imp 7477 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 337 7494
imp 7462 7495
imp 550 7496
imp 337 425
imp 302 7498
all 7499
= 5 5719
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 5718 7505
imp 7506 89
= 569 749
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 746 7512
imp 7513 89
= 112 749
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 746 7519
imp 7520 89
imp 7514 7521
imp 568 7522
all 7523
all 7524
imp 7525 89
imp 7507 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 421 7531
imp 7500 7532
imp 417 7533
all 7534
spec 608 1 1507
spec 607 5 7536
spec 7535 112 7537
spec 7497 17 7538
mp 298 7539 1507
mp 7459 7540 1507
= 7290 17
imp 7542 89
all 7543
imp 7544 89
= 113 7289
imp 7546 89
all 7547
imp 7548 89
+ 576 127
= 128 7550
imp 7551 89
all 7552
imp 7553 89
+ 7550 1
= 7555 5
imp 7556 89
all 7557
imp 7558 89
imp 7559 692
imp 7554 7560
spec 6015 7275 6016
spec 7561 5 7562
+ 17 252
= 7564 7275
spec 7547 252 1507
spec 4884 252 4885
mp 7565 7566 7567
intro 7568
mp 7549 7563 7569
mp 7545 7570 1507
mp 117 7541 7571
= 1653 1623
imp 7573 89
all 7574
imp 7575 89
+ 1628 569
= 17 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7576 7582
imp 7583 89
imp 6605 251
imp 1600 7585
all 7586
all 7587
imp 7588 89
imp 7584 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
spec 7595 1 1507
imp 789 7447
imp 1045 7599
all 7600
all 7601
imp 7602 89
imp 7433 7603
imp 7604 89
spec 7414 17 1507
mp 7433 1507 1507
= 252 6509
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 6507 7612
imp 7613 89
= 127 6509
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 6507 7619
imp 7620 89
imp 7614 7621
imp 5601 7622
= 252 749
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 746 7628
imp 7629 89
imp 7514 7630
imp 1600 7631
all 7632
spec 7633 5 1507
spec 7623 1 7634
mp 1045 7635 1507
* 356 780
s 7637
= 7 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 5
= 1282 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
imp 7651 7614
imp 5601 7652
imp 6605 7514
imp 1600 7654
all 7655
spec 7656 5 1507
spec 7653 1 7657
mp 1045 7658 1507
mp 789 7659 1507
mp 7440 7636 7660
intro 7661
intro 7662
gen 7663
gen 7664
mp 7602 7607 7665
intro 7666
mp 7605 7606 7667
intro 7668
mp 7416 7598 7669
intro 7670
intro 7671
mp 7451 1507 1507
intro 7673
intro 7674
mp 7453 1507 7675
intro 7676
dne 7677
mp 7451 7672 7678
intro 7679
intro 7607
intro 7681
mp 7453 1507 7682
intro 7683
dne 7684
mp 7433 7680 7685
intro 7686
mp 7454 7687 1507
mp 7597 1507 7688
intro 7689
gen 7690
mp 7456 7572 7691
intro 7692
dne 7693
mp 7419 1507 7694
intro 7695
gen 7696
mp 7324 7406 7697
intro 7698
dne 7699
intro 7700
mp 7280 1507 1507
intro 7702
intro 7703
mp 7282 1507 7704
intro 7705
dne 7706
mp 7280 7701 7707
intro 7708
mp 7274 1507 1507
intro 7710
intro 7711
mp 7282 1507 7712
intro 7713
dne 7714
mp 7274 7709 7715
intro 7716
mp 7283 1507 1507
intro 7718
intro 7719
mp 7285 1507 7720
intro 7721
dne 7722
mp 7283 7717 7723
intro 7724
mp 302 1507 1507
intro 7726
intro 7727
mp 7285 1507 7728
intro 7729
dne 7730
mp 302 7725 7731
intro 7732
mp 7286 7733 1507
mp 7318 1507 7734
intro 7735
gen 7736
mp 7288 7305 7737
intro 7738
dne 7739
gen 7740
gen 7741
gen 7742
gen 7743
mp 773 7271 7744
intro 7745
= 169 127
imp 7747 89
all 7748
imp 7749 89
imp 756 7447
imp 7750 7751
all 7752
all 7753
imp 7754 89
all 7755
imp 7756 89
imp 337 7757
all 7758
spec 7758 5 1507
mp 2427 7760 2494
intro 7761
= 169 618
imp 7763 89
all 7764
imp 7765 89
imp 7766 7751
all 7767
all 7768
imp 7769 89
all 7770
imp 7771 89
imp 480 7772
imp 7758 7773
all 7774
imp 236 708
all 7776
all 7777
imp 7778 89
all 7779
imp 7780 89
imp 1516 7781
ind 7758
= 0 244
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 242 7788
imp 7789 89
imp 6247 7790
imp 236 7791
all 7792
all 7793
spec 7779 0 1507
= 169 17
imp 7796 89
all 7797
imp 7798 89
spec 181 5 1507
= 722 0
imp 7801 89
all 7802
imp 7803 89
imp 97 1550
imp 7804 7805
spec 2311 0 2312
spec 7806 5 7807
mp 236 7808 1507
mp 1516 7809 1523
mp 7799 7800 7810
intro 7811
dne 7812
intro 7813
intro 7814
gen 7815
gen 7816
mp 7794 7795 7817
intro 7818
intro 7819
mp 7782 7783 7820
mp 337 1507 1507
= 169 620
imp 7823 89
all 7824
imp 7825 89
imp 789 592
imp 7826 7827
all 7828
all 7829
imp 7830 89
all 7831
imp 7832 89
imp 6516 89
all 7834
imp 756 89
all 7836
imp 7837 89
= 780 244
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 242 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
all 7848
spec 393 252 1507
spec 7849 127 7850
spec 7838 5 7851
imp 6582 7521
imp 850 7853
all 7854
all 7855
imp 7856 89
all 7857
imp 7858 89
* 618 252
s 7860
= 169 7861
imp 7862 89
all 7863
imp 7864 89
* 1 7861
+ 7866 17
= 5 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7865 7872
imp 7873 89
imp 7630 7521
imp 740 7875
all 7876
all 7877
imp 7878 89
imp 7874 7879
imp 7880 89
imp 7881 89
all 7882
= 59 569
imp 7884 89
all 7885
imp 7886 89
imp 1329 7887
imp 302 7888
all 7889
* 620 569
s 7891
= 169 7892
imp 7893 89
all 7894
imp 7895 89
* 1 7892
+ 7897 17
= 5 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7896 7903
imp 7904 89
= 569 782
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 779 7910
imp 7911 89
= 112 782
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 779 7917
imp 7918 89
imp 7912 7919
imp 1045 7920
all 7921
all 7922
imp 7923 89
imp 7905 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 1329 7929
imp 7890 7930
imp 1259 7931
= 59 576
imp 7933 89
all 7934
imp 7935 89
imp 337 7936
imp 302 7937
all 7938
= 5 7102
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7101 7944
imp 7945 89
= 576 6575
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 6573 7951
imp 7952 89
= 112 6575
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 6573 7958
imp 7959 89
imp 7953 7960
imp 568 7961
all 7962
all 7963
imp 7964 89
imp 7946 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 1652 7970
imp 7939 7971
imp 1691 7972
all 7973
= 747 578
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 575 7979
imp 7980 89
imp 7981 592
imp 568 7982
all 7983
all 7984
imp 7985 89
imp 564 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 337 7991
imp 557 7992
imp 550 7993
all 7994
all 7995
spec 608 5 1507
spec 7996 112 7997
spec 7974 17 7998
spec 7932 1 7999
mp 417 8000 1507
imp 1738 7887
imp 302 8002
spec 8003 1 1507
mp 302 8004 1507
= 128 569
imp 8006 89
all 8007
imp 8008 89
imp 1883 108
imp 3233 8010
spec 125 1 1507
spec 124 112 8012
spec 8011 252 8013
mp 421 8014 1507
mp 8009 8015 1507
mp 1652 8005 8016
intro 8017
intro 8018
gen 8019
mp 428 8001 8020
= 1692 127
imp 8022 89
all 8023
imp 8024 89
imp 5605 108
imp 6722 8026
spec 124 569 8012
spec 8027 112 8028
* 618 576
s 8030
= 7 8031
imp 8032 89
all 8033
imp 8034 89
* 1 8031
+ 8036 5
= 747 8037
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 8035 8042
imp 8043 89
imp 8044 3244
= 8 780
imp 8046 89
all 8047
imp 8048 89
imp 789 8049
all 8050
= 8 1282
imp 8052 89
all 8053
imp 8054 89
imp 7090 8055
all 8056
all 8057
spec 613 569 1507
spec 8058 252 8059
spec 8051 17 8060
spec 8045 1 8061
mp 6516 8062 1507
mp 1738 8029 8063
mp 8025 8064 1507
mp 421 8021 8065
imp 6605 7919
imp 2020 8067
all 8068
all 8069
imp 8070 89
all 8071
imp 8072 89
spec 8071 1 1507
= 5 252
imp 8075 89
= 722 576
imp 8077 89
all 8078
imp 8079 89
= 569 7203
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 7202 8085
imp 8086 89
= 127 7203
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 7202 8092
imp 8093 89
imp 8087 8094
imp 8080 8095
= 252 6575
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 6573 8101
imp 8102 89
imp 7953 8103
imp 1198 8104
all 8105
spec 8106 5 1507
spec 8096 1 8107
mp 740 8108 1507
* 356 1282
s 8110
= 7 8111
imp 8112 89
all 8113
imp 8114 89
* 1 8111
+ 8116 5
= 1601 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8115 8122
imp 8123 89
imp 8124 8087
imp 8080 8125
imp 6629 7953
imp 1198 8127
all 8128
spec 8129 5 1507
spec 8126 1 8130
mp 740 8131 1507
mp 6582 8132 1507
mp 7630 8109 8133
intro 8134
= 25 569
imp 8136 89
all 8137
imp 8138 89
spec 6725 252 6726
spec 6732 252 6733
mp 850 8141 1507
mp 8139 8140 8142
mp 8076 8143 1507
mp 740 8135 8144
mp 7521 1507 8145
intro 8146
* 6 747
s 8148
= 169 8149
imp 8150 89
all 8151
imp 8152 89
* 1 8149
+ 8154 17
= 127 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8153 8160
imp 8161 89
subst 3984 5 252 1507 3992
* 846 780
s 8164
= 7 8165
imp 8166 89
all 8167
imp 8168 89
* 1 8165
+ 8170 5
= 1282 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8169 8176
imp 8177 89
* 1621 747
s 8179
= 7 8180
imp 8181 89
all 8182
imp 8183 89
* 1 8180
+ 8185 5
= 127 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8184 8191
imp 8192 89
= 619 8165
imp 8194 89
all 8195
imp 8196 89
+ 8170 127
= 1282 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8197 8203
imp 8204 89
* 1621 1282
s 8206
= 1330 8207
imp 8208 89
all 8209
imp 8210 89
* 1 8207
+ 8212 252
= 1601 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8211 8218
imp 8219 89
= 7 8207
imp 8221 89
all 8222
imp 8223 89
+ 8212 5
= 1601 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8224 8230
imp 8231 89
imp 8232 5312
imp 8220 8233
* 2059 1601
s 8235
= 169 8236
imp 8237 89
all 8238
imp 8239 89
* 1 8236
+ 8241 17
= 1704 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8240 8247
imp 8248 89
= 7 8236
imp 8250 89
all 8251
imp 8252 89
+ 8241 5
= 1704 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8253 8259
imp 8260 89
imp 8261 104
imp 8249 8262
all 8263
* 356 1704
s 8265
= 169 8266
imp 8267 89
all 8268
imp 8269 89
* 1 8266
+ 8271 17
= 1795 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8270 8277
imp 8278 89
= 7 8266
imp 8280 89
all 8281
imp 8282 89
+ 8271 5
= 1795 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8283 8289
imp 8290 89
imp 8291 104
imp 8279 8292
all 8293
all 8294
= 3283 519
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 517 8300
imp 8301 89
= 3283 674
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 673 8307
imp 8308 89
imp 8309 104
imp 8302 8310
all 8311
all 8312
all 8313
spec 687 780 1507
spec 8314 747 8315
spec 8295 252 8316
spec 8264 112 8317
spec 8234 1 8318
mp 8205 8319 1507
mp 8178 8320 1507
subst 8193 112 1 8321 1507
intro 8322
* 6 1282
s 8324
= 169 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 17
= 1601 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
= 1 569
refl 252
law 8340
subst 8339 252 5 8163 8341
subst 8338 5 252 8342 1507
mp 8178 8323 8343
subst 8162 252 5 8163 8344
mp 7521 1507 8345
intro 8346
mp 8076 8147 8347
intro 8348
dne 8349
intro 8350
intro 8351
gen 8352
gen 8353
mp 7856 8074 8354
intro 8355
intro 8356
mp 7878 1507 1507
intro 8358
intro 8359
mp 7880 1507 8360
intro 8361
dne 8362
mp 7878 8357 8363
intro 8364
mp 7874 1507 1507
intro 8366
intro 8367
mp 7880 1507 8368
intro 8369
dne 8370
mp 7874 8365 8371
intro 8372
mp 7881 8373 1507
mp 8073 1507 8374
intro 8375
gen 8376
mp 7883 8066 8377
intro 8378
dne 8379
mp 7859 1507 8380
intro 8381
gen 8382
mp 7835 7852 8383
intro 8384
dne 8385
mp 7833 1507 8386
intro 8387
gen 8388
mp 7756 7822 8389
intro 8390
dne 8391
intro 8392
= 25 168
imp 8394 89
all 8395
imp 8396 89
imp 186 108
imp 8397 8398
spec 124 193 8012
spec 8399 17 8400
spec 102 1 1507
mp 102 8401 8402
mp 480 8403 1507
mp 337 8393 8404
intro 8405
intro 8406
gen 8407
mp 7775 7821 8408
mp 7759 7762 8409
intro 8410
intro 8411
intro 8412
gen 8413
gen 8414
gen 8415
gen 8416
mp 721 7746 8417
intro 8418
+ 527 5
= 8420 252
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 673 8425
imp 8426 89
+ 527 17
= 8428 252
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 517 8433
imp 8434 89
= 722 7861
imp 8436 89
all 8437
imp 8438 89
* 7861 1
+ 8440 112
= 8441 569
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
= 7 7861
imp 8449 89
all 8450
imp 8451 89
+ 8440 5
= 8453 569
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8452 8458
imp 8459 89
imp 8460 5210
imp 8448 8461
* 7892 1
+ 8463 17
= 8464 576
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 7896 8469
imp 8470 89
= 7 7892
imp 8472 89
all 8473
imp 8474 89
+ 8463 5
= 8476 576
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 8475 8481
imp 8482 89
imp 8483 104
imp 8471 8484
all 8485
= 644 747
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 643 8491
imp 8492 89
= 362 747
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 360 8498
imp 8499 89
imp 8500 104
imp 8493 8501
all 8502
all 8503
spec 663 127 1507
spec 8504 237 8505
spec 8486 5 8506
spec 8462 1 8507
+ 7866 5
= 569 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 8452 8514
imp 8515 89
imp 8516 8460
* 571 1
+ 8518 5
= 8519 576
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 575 8524
imp 8525 89
imp 585 8526
all 8527
= 747 244
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 242 8533
imp 8534 89
= 376 747
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 242 8540
imp 8541 89
imp 8535 8542
all 8543
all 8544
spec 668 127 1507
spec 8545 112 8546
spec 8528 17 8547
spec 8517 5 8548
mp 526 8549 1507
mp 8435 8508 8550
spec 8517 1 8548
mp 681 8552 1507
mp 8427 8551 8553
intro 8554
intro 8555
gen 8556
gen 8557
gen 8558
gen 8559
gen 8560
mp 688 8419 8561
intro 8562
mp 242 1507 1507
intro 8564
intro 8565
mp 250 1507 8566
intro 8567
dne 8568
mp 242 1507 8569
mp 248 1507 1507
intro 8571
intro 8572
mp 250 1507 8573
intro 8574
dne 8575
spec 8430 1 1507
* 485 5
+ 8578 17
= 8579 1
= 1 252
refl 127
law 8582
subst 8581 127 244 1507 8583
= 8579 42
= 527 518
spec 66 238 1507
spec 8586 1 8587
refl 376
law 8589
subst 8585 375 243 8588 8590
subst 8580 244 127 8584 8591
mp 377 8577 8592
intro 8593
mp 8432 1507 8594
intro 8595
gen 8596
mp 247 8576 8597
intro 8598
dne 8599
mp 380 8570 8600
intro 8601
intro 8602
gen 8603
gen 8604
gen 8605
gen 8606
mp 669 8563 8607
intro 8608
imp 630 89
all 8610
+ 625 17
= 626 8612
= 3057 4883
= 127 112
imp 8614 8615
= 4863 13
= 252 5
imp 8617 8618
all 8619
spec 46 112 1507
spec 8620 17 8621
spec 8616 625 8622
+ 5415 127
= 8624 1
= 569 1
* 620 1
+ 8627 112
+ 5415 112
= 8628 8629
imp 337 5210
imp 121 8631
spec 214 5 1507
spec 8632 1 8633
= 722 620
imp 8635 89
all 8636
imp 8637 89
= 619 846
imp 8639 89
all 8640
imp 8641 89
+ 1049 112
= 8643 569
+ 8627 127
= 8645 569
imp 8646 204
imp 8644 8647
imp 8642 8648
= 1330 1621
imp 8650 89
all 8651
imp 8652 89
+ 1202 127
= 8654 576
* 846 1
+ 8656 252
= 8657 576
imp 8658 204
imp 8655 8659
imp 8653 8660
all 8661
= 1653 2059
imp 8663 89
all 8664
imp 8665 89
+ 1622 252
= 8667 747
* 1621 1
+ 8669 17
= 8670 747
imp 8671 204
imp 8668 8672
imp 8666 8673
all 8674
all 8675
= 619 2130
imp 8677 89
all 8678
imp 8679 89
+ 2182 112
= 8681 780
* 2059 1
+ 8683 17
= 8684 780
imp 8685 204
imp 8682 8686
imp 8680 8687
all 8688
all 8689
all 8690
= 626 1282
= 629 1282
imp 8693 204
imp 8692 8694
imp 624 8695
all 8696
all 8697
all 8698
all 8699
spec 638 252 1507
spec 8700 127 8701
spec 8691 17 8702
spec 8676 112 8703
spec 8662 1 8704
spec 8649 5 8705
mp 8638 8706 1507
mp 630 8707 1507
mp 627 8708 1507
mp 108 8634 8709
= 1330 846
imp 8711 89
all 8712
imp 8713 89
= 8624 569
= 8628 569
imp 8716 337
imp 8715 8717
imp 8714 8718
= 1653 1621
imp 8720 89
all 8721
imp 8722 89
+ 1202 252
= 8724 576
+ 8656 127
= 8726 576
imp 8727 204
imp 8725 8728
imp 8723 8729
all 8730
= 1739 2059
imp 8732 89
all 8733
imp 8734 89
+ 1622 569
= 8736 747
imp 8737 8672
imp 8735 8738
all 8739
all 8740
spec 8691 112 8702
spec 8741 17 8742
spec 8731 5 8743
spec 8719 1 8744
mp 624 8745 1507
mp 627 8746 1507
mp 630 8747 1507
mp 204 8710 8748
subst 3984 5 1 8749 3992
subst 1906 1 5 8750 1918
refl 8612
law 8752
subst 8630 5 1 8751 8753
= 1 8643
refl 629
law 8756
subst 8755 629 252 1507 8757
subst 8626 629 8612 8754 8758
subst 8625 252 8612 8759 1507
mp 8613 8623 8760
mp 5311 1507 8761
intro 8762
gen 8763
mp 8611 1507 8764
intro 8765
dne 8766
mp 37 1507 8767
intro 8768
gen 8769
mp 647 1507 8770
intro 8771
dne 8772
intro 8773
mp 655 1507 1507
intro 8775
intro 8776
mp 657 1507 8777
intro 8778
dne 8779
mp 655 8774 8780
intro 8781
mp 360 1507 1507
intro 8783
intro 8784
mp 657 1507 8785
intro 8786
dne 8787
mp 360 8782 8788
intro 8789
mp 658 8790 1507
intro 8791
mp 648 1507 1507
intro 8793
intro 8794
mp 650 1507 8795
intro 8796
dne 8797
mp 648 8792 8798
intro 8799
mp 643 1507 1507
intro 8801
intro 8802
mp 650 1507 8803
intro 8804
dne 8805
mp 643 8800 8806
intro 8807
mp 651 8808 1507
intro 8809
intro 8810
gen 8811
gen 8812
gen 8813
gen 8814
mp 664 8609 8815
intro 8816
s 8624
+ 8818 1
= 8819 8624
imp 8820 89
all 8821
imp 8822 89
spec 181 626 1507
+ 8643 1
= 8825 8624
imp 8826 89
all 8827
imp 8828 89
= 8819 8643
imp 8830 89
all 8831
imp 8832 89
+ 5760 252
s 8834
+ 8835 1
+ 3104 127
= 8836 8837
imp 8838 89
all 8839
imp 8840 89
+ 8837 1
= 8842 5
imp 8843 89
all 8844
imp 8845 89
= 8836 5
imp 8847 89
all 8848
imp 8849 89
imp 8846 8850
imp 8841 8851
* 1621 127
+ 8853 569
s 8854
+ 8855 1
= 8856 17
imp 8857 89
all 8858
imp 8859 89
= 8856 5
imp 8861 89
all 8862
imp 8863 89
imp 108 8864
imp 8860 8865
all 8866
s 626
spec 125 8868 1507
spec 8867 629 8869
spec 8852 626 8870
+ 5415 620
+ 8872 1
= 8873 8643
imp 8874 89
all 8875
imp 8876 89
= 8819 8872
imp 8878 89
all 8879
imp 8880 89
+ 5760 846
= 8836 8882
imp 8883 89
all 8884
imp 8885 89
+ 8882 1
= 8887 5
imp 8888 89
all 8889
imp 8890 89
imp 8891 8850
imp 8886 8892
+ 625 618
spec 8867 8894 8869
spec 8893 629 8895
+ 5415 618
+ 8897 1
= 8898 8872
imp 8899 89
all 8900
imp 8901 89
= 8819 8897
imp 8903 89
all 8904
imp 8905 89
+ 5760 620
= 8836 8907
imp 8908 89
all 8909
imp 8910 89
+ 8907 1
= 8912 5
imp 8913 89
all 8914
imp 8915 89
imp 8916 8850
imp 8911 8917
+ 625 356
spec 8867 8919 8869
spec 8918 8894 8920
= 8868 8919
= 8818 1
imp 8923 8850
spec 110 8868 1507
spec 8924 8919 8925
= 1 8897
addS 625 112
law 8928
refl 8919
law 8930
subst 8927 8919 8868 8929 8931
mp 8922 8926 8932
mp 8906 8921 8933
+ 5415 1
= 8935 5415
imp 8936 89
all 8937
imp 8938 89
+ 5760 1
= 8940 5760
imp 8941 89
all 8942
imp 8943 89
+ 5760 5
= 8912 8945
imp 8946 89
all 8947
imp 8948 89
imp 1678 8949
imp 8944 8950
+ 8853 1
= 8952 8853
imp 8953 89
all 8954
imp 8955 89
+ 8853 17
+ 8957 1
+ 8853 5
= 8958 8959
imp 8960 89
all 8961
imp 8962 89
imp 108 8963
imp 8956 8964
all 8965
+ 6903 1
= 8967 112
imp 8968 89
all 8969
imp 8970 89
+ 6903 17
+ 8972 1
= 8973 135
imp 8974 89
all 8975
imp 8976 89
imp 108 8977
imp 8971 8978
all 8979
all 8980
spec 144 625 1507
spec 8981 625 8982
spec 8966 356 8983
spec 8951 618 8984
spec 92 625 1507
mp 8939 8985 8986
mp 624 8987 1507
mp 8902 8934 8988
mp 8881 8896 8989
+ 1049 1
= 8991 8643
imp 8992 89
all 8993
imp 8994 89
= 8873 1049
imp 8996 89
all 8997
imp 8998 89
= 8887 3104
imp 9000 89
all 9001
imp 9002 89
= 3105 5
imp 9004 89
all 9005
imp 9006 89
imp 9007 8891
imp 9003 9008
+ 8853 1621
+ 9010 1
= 9011 17
imp 9012 89
all 9013
imp 9014 89
= 9011 5
imp 9016 89
all 9017
imp 9018 89
imp 108 9019
imp 9015 9020
all 9021
spec 125 8894 1507
spec 9022 628 9023
spec 9009 629 9024
* 620 168
+ 9026 1
= 9027 1049
imp 9028 89
all 9029
imp 9030 89
= 8873 9026
imp 9032 89
all 9033
imp 9034 89
* 846 356
= 8887 9036
imp 9037 89
all 9038
imp 9039 89
+ 9036 1
= 9041 5
imp 9042 89
all 9043
imp 9044 89
imp 9045 8891
imp 9040 9046
* 618 6
spec 9022 9048 9023
spec 9047 628 9049
= 8894 9048
= 8872 1
imp 9052 8891
spec 110 8894 1507
spec 9053 9048 9054
= 1 9026
mulS 618 5
law 9057
refl 9048
law 9059
subst 9056 9048 8894 9058 9060
mp 9051 9055 9061
mp 9035 9050 9062
= 9041 1202
imp 9064 89
all 9065
imp 9066 89
imp 1550 9067
imp 5759 9068
= 1739 1621
imp 9070 89
all 9071
imp 9072 89
= 3115 1622
imp 9074 89
all 9075
imp 9076 89
imp 108 9077
imp 9073 9078
all 9079
= 3245 112
imp 9081 89
all 9082
imp 9083 89
* 2059 17
+ 9085 1
= 9086 148
imp 9087 89
all 9088
imp 9089 89
imp 108 9090
imp 9084 9091
all 9092
all 9093
spec 157 618 1507
spec 9094 618 9095
spec 9080 6 9096
spec 9069 1 9097
mp 2102 9098 5793
mp 186 9099 1507
mp 9031 9063 9100
mp 8999 9025 9101
= 629 629
spec 8993 17 1507
mp 9103 9104 8757
intro 9105
mp 8995 9102 9106
mp 8877 8990 9107
mp 8833 8871 9108
= 629 626
= 8643 1
imp 9111 8846
spec 110 629 1507
spec 9112 626 9113
= 1 8624
refl 626
law 9116
subst 9115 626 252 1507 9117
subst 9111 252 626 9118 1507
mp 9110 9114 9119
mp 8829 9109 9120
mp 8823 8824 9121
intro 9122
imp 204 89
spec 616 1 1507
spec 615 5 9125
mp 9124 9126 1507
mp 186 9123 9127
intro 9128
dne 9129
intro 9130
intro 9131
intro 9132
gen 9133
gen 9134
gen 9135
gen 9136
gen 9137
gen 9138
mp 639 8817 9139
intro 9140
imp 1906 89
spec 210 1 1507
spec 209 5 9143
imp 345 337
spec 206 5 1507
spec 9145 1 9146
mp 200 9147 1507
mp 204 9144 9148
imp 5210 121
spec 110 5 1507
spec 9150 1 9151
subst 1906 1 5 1507 1918
mp 104 9152 9153
mp 108 1507 9154
intro 9155
mp 9142 9149 9156
intro 9157
gen 9158
gen 9159
mp 617 9141 9160
intro 9161
+ 5 243
= 9163 127
spec 3231 243 1507
* 5 485
+ 17 9166
= 9167 1
spec 2350 243 2351
subst 9168 244 127 8584 9169
mp 9164 9165 9170
intro 9171
mp 3233 1507 9172
intro 9173
gen 9174
mp 247 8576 9175
intro 9176
dne 9177
intro 9178
gen 9179
gen 9180
gen 9181
gen 9182
mp 614 9162 9183
intro 9184
= 7 127
imp 9186 89
all 9187
imp 9188 89
* 6 252
s 9190
* 9191 1
* 7861 17
s 9193
= 9192 9194
imp 9195 89
all 9196
imp 9197 89
imp 9189 9198
all 9199
imp 9200 89
all 9201
imp 204 425
imp 302 9203
all 9204
* 6 569
s 9206
* 9207 1
* 6503 17
s 9209
= 9208 9210
imp 9211 89
all 9212
imp 9213 89
imp 480 9214
all 9215
imp 9216 89
all 9217
imp 9218 89
imp 9205 9219
imp 417 9220
spec 499 17 1507
spec 9221 5 9222
mp 550 9223 1507
mp 557 9224 1507
+ 7866 112
= 5 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 8439 9231
imp 9232 89
imp 756 7521
imp 740 9234
all 9235
all 9236
imp 9237 89
imp 9233 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
s 8578
* 484 252
+ 9245 17
* 9244 9246
+ 252 9247
= 9248 519
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 517 9253
imp 9254 89
* 7892 112
s 9256
* 7891 576
+ 9258 127
* 9257 9259
+ 576 9260
= 9261 578
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 575 9266
imp 9267 89
imp 585 9268
imp 568 9269
all 9270
all 9271
imp 9272 89
imp 9255 9273
imp 9274 89
s 375
* 237 127
+ 9277 5
* 9276 9278
+ 127 9279
spec 9241 9280 1507
= 25 484
imp 9282 89
all 9283
imp 9284 89
imp 121 6731
spec 175 5 1507
spec 9286 237 9287
= 128 484
imp 9289 89
all 9290
imp 9291 89
= 25 127
imp 9293 89
all 9294
imp 9295 89
= 113 252
imp 9297 89
all 9298
imp 9299 89
imp 1883 121
imp 9300 9301
spec 3592 112 3593
spec 9302 237 9303
mp 9296 9304 1507
+ 2406 1
= 9306 484
imp 9307 89
all 9308
imp 9309 89
= 128 2406
imp 9311 89
all 9312
imp 9313 89
* 51 252
= 1273 9315
imp 9316 89
all 9317
imp 9318 89
+ 9315 1
= 9320 5
imp 9321 89
all 9322
imp 9323 89
imp 9324 1883
imp 9319 9325
= 1585 17
imp 9327 89
all 9328
imp 9329 89
imp 108 3399
imp 9330 9331
all 9332
spec 125 112 1507
spec 9333 2326 9334
spec 9326 237 9335
= 112 2326
imp 5312 1883
spec 110 112 1507
spec 9338 2326 9339
= 1 2406
spec 56 112 1507
refl 2326
law 9343
subst 9341 2326 112 9342 9344
mp 9337 9340 9345
mp 9314 9336 9346
= 128 127
imp 9348 89
all 9349
imp 9350 89
= 289 356
imp 9352 89
all 9353
imp 9354 89
= 289 618
imp 9356 89
all 9357
imp 9358 89
= 9320 625
imp 9360 89
all 9361
imp 9362 89
imp 1883 9363
imp 9359 9364
= 289 620
imp 9366 89
all 9367
imp 9368 89
+ 2315 1
= 9370 1049
imp 9371 89
all 9372
imp 9373 89
imp 108 9374
imp 9369 9375
all 9376
= 9370 148
imp 9378 89
all 9379
imp 9380 89
imp 108 9381
imp 550 9382
all 9383
all 9384
spec 157 51 1507
spec 9385 168 9386
spec 9377 112 9387
spec 9365 112 9388
spec 293 17 1507
mp 9355 9389 9390
spec 92 112 1507
mp 9351 9391 9392
mp 9310 9347 9393
mp 9292 9305 9394
mp 9285 9288 9395
mp 517 1507 9396
* 1 9278
+ 9398 127
* 9399 238
+ 9400 5
= 9280 9401
spec 9250 9399 1507
s 527
* 9404 9246
+ 252 9405
* 1 9246
+ 9407 252
* 9408 485
+ 9409 17
= 9406 9410
s 8440
* 7860 569
+ 9413 5
* 9412 9414
+ 569 9415
* 1 9414
+ 9417 569
* 9418 7861
+ 9419 5
= 9416 9420
all 9421
s 8463
* 7891 17
+ 9424 5
* 9423 9425
+ 17 9426
* 1 9425
+ 9428 17
* 9429 7892
+ 9430 5
= 9427 9431
all 9432
all 9433
spec 512 237 1507
spec 9434 127 9435
spec 9422 5 9436
spec 9411 1 9437
mp 9402 9403 9438
intro 9439
mp 9252 9397 9440
intro 9441
mp 9255 1507 9442
= 8518 9260
imp 9444 89
all 9445
imp 9446 89
* 7065 1
= 9448 5
imp 9449 89
all 9450
imp 9451 89
+ 747 5
= 9453 7102
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 7101 9458
imp 9459 89
imp 9452 9460
imp 7109 9461
+ 9413 112
* 9194 9463
= 169 7111
imp 9465 89
all 9466
imp 9467 89
+ 7116 17
= 780 9469
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 9468 9474
imp 9475 89
* 7111 1
= 9477 5
imp 9478 89
all 9479
imp 9480 89
+ 780 5
= 9482 9469
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9468 9487
imp 9488 89
imp 9481 9489
imp 9476 9490
all 9491
= 169 7638
imp 9493 89
all 9494
imp 9495 89
+ 7643 17
= 1282 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9496 9502
imp 9503 89
* 7638 1
= 9505 5
imp 9506 89
all 9507
imp 9508 89
+ 1282 5
= 9510 9497
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9496 9515
imp 9516 89
imp 9509 9517
imp 9504 9518
all 9519
all 9520
= 1601 519
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 517 9526
imp 9527 89
+ 1601 5
= 9529 519
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 517 9534
imp 9535 89
imp 531 9536
imp 9528 9537
all 9538
all 9539
all 9540
spec 545 569 1507
spec 9541 252 9542
spec 9521 5 9543
spec 9492 1 9544
spec 9462 9464 9545
mp 585 9546 1507
= 8518 9257
imp 9548 89
all 9549
imp 9550 89
* 846 576
s 9552
* 9553 127
s 9554
= 9448 9555
imp 9556 89
all 9557
imp 9558 89
* 9555 5
= 9448 9560
imp 9561 89
all 9562
imp 9563 89
imp 9559 9564
= 9477 17
imp 9566 89
all 9567
imp 9568 89
= 9477 69
imp 9570 89
all 9571
imp 9572 89
imp 9569 9573
all 9574
spec 322 9191 1507
spec 9575 9194 9576
spec 9565 9463 9577
* 6 576
s 9579
* 9580 1
= 9581 9555
imp 9582 89
all 9583
imp 9584 89
imp 3404 9585
spec 9586 5 1507
mp 568 9587 1507
mp 9551 9578 9588
mp 9447 9547 9589
intro 9590
intro 9591
gen 9592
gen 9593
mp 9272 9443 9594
intro 9595
mp 9275 9281 9596
intro 9597
mp 9243 1507 9598
intro 9599
gen 9600
mp 9202 9225 9601
intro 9602
dne 9603
intro 9604
intro 9605
intro 9606
gen 9607
gen 9608
gen 9609
gen 9610
mp 609 9185 9611
intro 9612
mp 517 1507 1507
intro 9614
intro 9615
mp 525 1507 9616
intro 9617
dne 9618
mp 517 1507 9619
mp 523 1507 1507
intro 9621
intro 9622
mp 525 1507 9623
intro 9624
dne 9625
+ 569 17
= 9627 9226
imp 9628 89
all 9629
imp 9630 89
= 8440 17
imp 9632 89
all 9633
+ 576 112
+ 7897 127
= 9635 9636
imp 9637 89
all 9638
imp 9639 89
* 8 7861
+ 9641 112
= 9627 9642
spec 9638 8 1507
* 18 7892
+ 9645 127
= 4883 9646
* 5 7861
+ 9648 112
= 1 576
refl 569
law 9651
subst 9650 569 9649 1507 9652
* 17 7892
+ 9654 127
+ 9655 1
= 9656 9646
* 7892 5
= 1 9658
refl 8440
law 9660
subst 9659 8440 17 1507 9661
subst 5315 17 8440 9662 5323
+ 9655 9658
= 9664 1
* 127 252
* 1 9666
* 5 9666
+ 253 112
+ 9668 9669
+ 5 9670
+ 2503 9671
+ 9667 9672
+ 1 9673
= 1 9646
= 9646 1
+ 9668 253
+ 5 9677
+ 2503 9678
+ 9667 9679
+ 1 9680
+ 9681 112
* 252 569
* 5 9683
* 17 9683
+ 9685 5313
+ 17 9686
+ 971 9687
+ 9684 9688
+ 5 9689
+ 9690 127
= 9691 1
+ 9680 112
+ 1 9693
+ 9689 127
+ 5 9695
= 9696 8
= 9695 1
+ 9679 112
+ 9667 9699
+ 9688 127
+ 9684 9701
+ 9684 1
= 9702 9703
= 9701 1
+ 9678 112
+ 2503 9706
+ 9687 127
+ 971 9708
+ 971 1
= 9709 9710
= 9708 1
+ 9677 112
+ 5 9713
+ 9686 127
+ 17 9715
= 9716 25
+ 9686 1
+ 5313 1
+ 9685 9719
= 9718 9720
* 569 576
* 112 9722
+ 9723 5
+ 9724 1
+ 9723 8
= 9725 9726
all 9727
spec 23 9668 1507
spec 9728 253 9729
spec 9721 112 9730
refl 9714
law 9732
subst 9717 9713 9670 9731 9733
+ 9687 1
+ 17 9718
= 9735 9736
+ 112 8
= 159 9738
all 9739
spec 23 5 1507
spec 9740 9677 9741
spec 9737 112 9742
subst 9712 9714 9671 9734 9743
refl 9707
law 9745
subst 9711 9706 9671 9744 9746
+ 9688 1
+ 971 9735
= 9748 9749
* 17 576
+ 9751 5
+ 9752 1
+ 9751 8
= 9753 9754
all 9755
spec 23 2503 1507
spec 9756 9678 9757
spec 9750 112 9758
subst 9705 9707 9672 9747 9759
refl 9700
law 9761
subst 9704 9699 9672 9760 9762
+ 9689 1
+ 9684 9748
= 9764 9765
* 17 9722
+ 9767 5
+ 9768 1
+ 9767 8
= 9769 9770
all 9771
spec 23 9667 1507
spec 9772 9679 9773
spec 9766 112 9774
subst 9698 9700 9673 9763 9775
refl 9694
law 9777
subst 9697 9693 9673 9776 9778
+ 9690 1
+ 5 9764
= 9780 9781
spec 23 1 1507
spec 22 9680 9783
spec 9782 112 9784
subst 9692 9694 9674 9779 9785
= 9646 3057
= 9645 1
+ 9666 252
+ 51 9789
* 13 9790
+ 5 17
+ 9683 569
+ 51 9793
* 9792 9794
= 9795 1
+ 9667 2503
+ 1 9797
+ 9798 9678
+ 9684 971
+ 5 9800
+ 9801 9687
= 9802 1
+ 9797 9678
+ 1 9804
+ 9800 9687
+ 5 9806
= 9807 8
+ 9800 1
+ 9684 9710
= 9809 9810
spec 9772 2503 9773
spec 9811 9678 9812
refl 9805
law 9814
subst 9808 9804 9680 9813 9815
+ 9801 1
+ 5 9809
= 9817 9818
spec 22 9797 9783
spec 9819 9678 9820
subst 9803 9805 9681 9816 9821
* 1 9790
* 5 9790
+ 9823 9824
* 5 9794
* 17 9794
+ 9826 9827
= 9828 1
+ 9798 9824
+ 9801 9827
= 9831 9817
= 9827 1
* 5 51
* 5 9789
+ 9834 9835
* 17 51
* 17 9793
+ 9837 9838
= 9839 1
+ 5 9835
+ 17 9838
= 9842 25
+ 9683 1
* 17 9844
+ 9685 70
= 9845 9846
* 112 8
+ 148 311
= 9848 9849
all 9850
spec 74 5 1507
spec 9851 9666 9852
spec 9847 252 9853
refl 9841
law 9855
subst 9843 9835 9677 9854 9856
+ 1 9838
= 9839 9858
refl 9836
law 9860
subst 9859 9834 5 4598 9861
subst 9840 9841 9678 9857 9862
* 17 289
+ 9837 70
= 9864 9865
spec 9851 51 9852
spec 9866 9789 9867
subst 9833 9836 9678 9863 9868
refl 9830
law 9870
subst 9832 9824 9678 9869 9871
+ 1 9827
= 9828 9873
= 9826 1
* 1 9789
+ 52 9876
* 5 9793
+ 9834 9878
= 9879 1
+ 1 9876
+ 5 9878
= 9882 8
* 5 9844
+ 9684 59
= 9884 9885
spec 74 1 1507
spec 73 9666 9887
spec 9886 252 9888
refl 9881
law 9890
subst 9883 9876 9797 9889 9891
+ 1 9878
= 9879 9893
spec 53 1 1507
refl 9877
law 9896
subst 9894 52 1 9895 9897
subst 9880 9881 9798 9892 9898
* 5 289
+ 9834 59
= 9900 9901
spec 73 51 9887
spec 9902 9789 9903
subst 9875 9877 9798 9899 9904
refl 9825
law 9906
subst 9874 9823 9798 9905 9907
subst 9829 9830 9799 9872 9908
* 9792 1
+ 59 70
= 9910 9911
spec 80 1 1507
spec 79 5 9913
spec 9912 9790 9914
subst 9796 9825 9799 9909 9915
subst 9796 9799 9681 9822 9916
* 13 7861
* 9792 7892
= 9919 9910
= 7892 1
+ 9789 51
+ 9793 51
= 9923 1
+ 51 252
+ 9666 9925
+ 9683 289
+ 51 9844
= 9927 9928
+ 9722 8
+ 9722 1
+ 5 9931
= 9930 9932
all 9933
spec 34 9666 1507
spec 9934 51 9935
spec 9929 252 9936
+ 9666 4921
+ 569 51
+ 9683 9939
= 9940 9844
+ 1 569
= 1585 9942
spec 15 252 1507
spec 9943 51 9944
refl 9938
law 9946
subst 9941 4921 9925 9945 9947
+ 9793 1
+ 9683 1585
= 9949 9950
+ 9722 5
+ 9952 1
= 9953 9930
all 9954
spec 23 9666 1507
spec 9955 252 9956
spec 9951 51 9957
subst 9924 9938 9926 9948 9958
subst 9924 9926 9790 9937 9959
s 9789
= 1 9923
+ 9789 0
s 9963
+ 9793 0
s 9965
= 9966 193
add0 9789
law 9968
refl 9964
law 9970
subst 9967 9963 9789 9969 9971
addS 9789 0
law 9973
subst 9924 9964 9961 9972 9974
refl 9922
law 9976
subst 9962 9922 9961 9975 9977
= 7892 193
= 7891 1
* 3024 252
* 9925 569
= 9982 1
+ 252 9666
spec 9943 9666 9944
+ 9315 9666
* 51 569
+ 9987 9683
+ 1 9683
= 9988 9989
spec 56 252 1507
refl 9986
law 9992
subst 9990 9315 252 9991 9993
* 9925 1
+ 55 2502
= 9995 9996
spec 3048 127 3049
spec 9997 252 9998
subst 9983 9986 9984 9994 9999
subst 9983 9984 9789 9985 10000
= 7891 4666
= 620 1
= 1 4921
= 4921 1
= 4523 193
add0 127
law 10007
refl 3067
law 10009
subst 10006 3066 127 10008 10010
addS 127 0
law 10012
subst 10005 3067 618 10011 10013
refl 3061
law 10015
subst 10004 3061 618 10014 10016
subst 10003 3061 3024 4924 10017
refl 7860
law 10019
subst 10002 618 3024 10018 10020
subst 9980 9981 9789 10001 10021
refl 7861
law 10023
subst 9979 7860 9789 10022 10024
subst 9921 9961 9922 9978 10025
subst 9921 9922 9790 9960 10026
refl 9918
law 10028
subst 9920 7861 9790 10027 10029
= 9645 7897
spec 2350 1 2351
refl 9641
law 10033
subst 10031 8 13 10032 10034
subst 9788 9918 9791 10030 10035
subst 9788 9791 9681 9917 10036
refl 9642
law 10038
subst 9787 9641 9681 10037 10039
subst 9676 9682 9674 9786 10040
subst 9675 9642 9674 10041 10039
+ 9671 9798
+ 5313 127
+ 9685 10044
+ 17 10045
+ 10046 9801
= 10047 1
+ 2503 9670
+ 9667 10049
+ 1 10050
+ 5 10051
+ 971 10045
+ 9684 10053
+ 5 10054
+ 17 10055
= 10056 1
+ 5 10050
+ 1 10058
+ 17 10054
+ 5 10060
= 10061 8
= 10060 1
+ 5 10049
+ 9667 10064
+ 17 10053
+ 9684 10066
= 10067 9703
+ 17 9710
+ 971 25
= 10069 10070
+ 5 113
= 9738 10072
all 10073
spec 34 5 1507
spec 10074 2503 10075
spec 10071 9670 10076
refl 10065
law 10078
subst 10068 10064 9672 10077 10079
+ 17 9703
+ 9684 25
= 10081 10082
spec 10074 9667 10075
spec 10083 10049 10084
subst 10063 10065 9673 10080 10085
refl 10059
law 10087
subst 10062 10058 9673 10086 10088
spec 10074 1 10075
spec 32 10050 10090
subst 10057 10059 9674 10089 10091
+ 9670 9798
+ 5 10093
+ 10045 9801
+ 17 10095
= 10096 25
= 10095 1
+ 2503 9669
+ 9667 10099
+ 1 10100
+ 9668 10101
+ 971 10044
+ 9684 10103
+ 5 10104
+ 9685 10105
= 10106 1
+ 9668 10100
+ 1 10108
+ 9685 10104
+ 5 10110
= 10111 8
= 10110 1
+ 9668 10099
+ 9667 10114
+ 9685 10103
+ 9684 10116
= 10117 9703
+ 9685 9710
+ 9685 1
+ 971 10120
= 10119 10121
+ 9723 1
+ 5 10123
= 9726 10124
all 10125
spec 34 9668 1507
spec 10126 2503 10127
spec 10122 9669 10128
refl 10115
law 10130
subst 10118 10114 10049 10129 10131
+ 9685 9703
+ 9684 10120
= 10133 10134
spec 10126 9667 10127
spec 10135 10099 10136
subst 10113 10115 10050 10132 10137
refl 10109
law 10139
subst 10112 10108 10050 10138 10140
+ 9685 8
+ 5 10120
= 10142 10143
spec 10126 1 10127
spec 10144 10100 10145
subst 10107 10109 10051 10141 10146
+ 9669 9798
+ 9668 10148
+ 10044 9801
+ 9685 10150
= 10151 10120
= 10150 1
+ 2503 112
+ 9667 10154
+ 1 10155
+ 253 10156
+ 971 127
+ 9684 10158
+ 5 10159
+ 5313 10160
= 10161 1
+ 253 10155
+ 1 10163
+ 5313 10159
+ 5 10165
= 10166 8
= 10165 1
+ 253 10154
+ 9667 10169
+ 5313 10158
+ 9684 10171
= 10172 9703
+ 5313 9710
+ 971 9719
= 10174 10175
+ 6134 8
+ 6134 1
+ 5 10178
= 10177 10179
all 10180
spec 34 253 1507
spec 10181 2503 10182
spec 10176 112 10183
refl 10170
law 10185
subst 10173 10169 10099 10184 10186
+ 5313 9703
+ 9684 9719
= 10188 10189
spec 10181 9667 10182
spec 10190 10154 10191
subst 10168 10170 10100 10187 10192
refl 10164
law 10194
subst 10167 10163 10100 10193 10195
+ 5313 8
+ 5 9719
= 10197 10198
spec 10181 1 10182
spec 10199 10155 10200
subst 10162 10164 10101 10196 10201
+ 112 9798
+ 253 10203
+ 127 9801
+ 5313 10205
= 10206 9719
= 10205 1
+ 112 9797
+ 1 10209
+ 127 9800
+ 5 10211
= 10212 8
= 10211 1
+ 112 2503
+ 9667 10215
+ 127 971
+ 9684 10217
= 10218 9703
spec 3058 2503 3059
refl 10216
law 10221
subst 10219 10215 10154 10220 10222
+ 127 9703
+ 9684 128
= 10224 10225
+ 252 8
+ 5 1273
= 10227 10228
all 10229
spec 34 112 1507
spec 10230 9667 10231
spec 10226 2503 10232
subst 10214 10216 10155 10223 10233
refl 10210
law 10235
subst 10213 10209 10155 10234 10236
spec 10230 1 10231
spec 4915 9797 10238
subst 10208 10210 10156 10237 10239
refl 10204
law 10241
subst 10207 10203 10156 10240 10242
+ 10044 1
+ 5313 128
= 10244 10245
+ 6134 5
+ 10247 1
= 10248 10177
all 10249
spec 23 253 1507
spec 10250 112 10251
spec 10246 9798 10252
subst 10153 10204 10157 10243 10253
subst 10153 10157 10101 10202 10254
refl 10149
law 10256
subst 10152 10148 10101 10255 10257
+ 10045 1
+ 9685 10244
= 10259 10260
spec 9728 9669 9729
spec 10261 9798 10262
subst 10098 10149 10102 10258 10263
subst 10098 10102 10051 10147 10264
refl 10094
law 10266
subst 10097 10093 10051 10265 10267
+ 10046 1
+ 17 10259
= 10269 10270
spec 9740 9670 9741
spec 10271 9798 10272
subst 10048 10094 10052 10268 10273
subst 10048 10052 9674 10092 10274
+ 9671 8440
+ 10046 9658
= 10277 10269
= 9658 1
* 9790 1
* 9794 5
= 10281 1
* 9789 1
+ 55 10283
* 9793 5
+ 218 10285
= 10286 1
+ 1 10283
+ 5 10285
= 10289 8
= 10285 1
* 9666 1
+ 10292 2502
* 9683 5
+ 10294 2428
= 10295 1
+ 9667 2502
+ 9684 2428
= 10298 9703
* 569 1
= 10300 4666
spec 66 252 1507
spec 10301 1 10302
refl 10297
law 10304
subst 10299 2502 2503 10303 10305
+ 1 2428
= 10295 10307
= 10294 1
* 127 2503
* 252 971
= 10311 1
* 2882 252
* 253 1
* 5 2502
= 10314 10315
spec 85 127 4790
spec 10316 252 10317
* 2881 252
* 3106 569
= 10320 4666
spec 2504 1 2505
refl 10319
law 10323
subst 10321 2881 2882 10322 10324
= 1 10320
* 2428 1
* 569 59
= 10327 10328
all 10329
spec 86 127 1507
spec 10330 1 10331
spec 4804 252 10332
subst 10326 10319 10310 10333 10324
subst 10312 10319 10313 10325 10334
subst 10312 10313 9667 10318 10335
* 127 2502
* 252 2428
= 10338 2502
refl 10337
law 10340
subst 10339 2502 2503 10303 10341
* 9683 1
* 252 10300
= 10343 10344
spec 10330 252 10331
spec 10345 1 10346
subst 10309 10337 10310 10342 10347
subst 10309 10310 9667 10336 10348
refl 10293
law 10350
subst 10308 10292 9667 10349 10351
subst 10296 10297 9797 10306 10352
* 9793 1
+ 10343 10300
= 10354 10355
* 9952 1
* 9722 1
+ 10358 59
= 10357 10359
all 10360
spec 80 9666 1507
spec 10361 252 10362
spec 10356 1 10363
subst 10291 10293 9797 10353 10364
refl 10288
law 10366
subst 10290 10283 9797 10365 10367
+ 1 10285
= 10286 10369
spec 56 1 1507
refl 10284
law 10372
subst 10370 55 1 10371 10373
subst 10287 10288 9798 10368 10374
* 9794 1
+ 55 10354
= 10376 10377
spec 3048 9789 3049
spec 10378 1 10379
subst 10282 10284 9798 10375 10380
= 9658 64
subst 10382 7861 9790 10027 9661
subst 10279 10280 9798 10381 10383
refl 10276
law 10385
subst 10278 8440 9798 10384 10386
+ 1 9658
= 9664 10388
= 9655 1
= 9655 3057
= 9654 1
= 9654 70
refl 9648
law 10394
subst 10393 7861 9790 10027 10395
subst 10392 9824 9678 9869 10396
refl 9649
law 10398
subst 10391 9648 9678 10397 10399
subst 10390 9706 9671 9744 10400
+ 9649 8440
refl 10402
law 10403
subst 10389 9649 9671 10401 10404
subst 9665 10276 10043 10387 10405
subst 9665 10043 9674 10275 10406
subst 9665 9674 9642 10042 10407
subst 9657 8440 17 9663 10408
subst 9647 9649 569 9653 10409
mp 9643 9644 10410
intro 10411
mp 9640 1507 10412
intro 10413
gen 10414
mp 9634 1507 10415
intro 10416
dne 10417
mp 9631 1507 10418
intro 10419
gen 10420
mp 522 9626 10421
intro 10422
dne 10423
mp 536 9620 10424
intro 10425
intro 10426
intro 10427
gen 10428
gen 10429
gen 10430
gen 10431
gen 10432
mp 546 9613 10433
intro 10434
+ 4519 17
* 723 10436
+ 112 10437
= 10438 1
* 1 2868
* 17 112
* 1 10441
* 112 112
* 17 10443
* 1 10444
+ 17 10441
+ 5 10446
+ 10445 10447
+ 10442 10448
+ 10440 10449
+ 64 10450
* 5 10436
+ 10452 112
* 10453 618
+ 10454 17
= 1 10455
= 10455 1
+ 10445 10446
+ 10442 10458
+ 10440 10459
+ 64 10460
+ 10461 5
* 5 17
* 5 2873
* 112 127
* 5 10465
* 127 127
* 112 10467
* 5 10468
+ 112 10465
+ 10469 10470
+ 10466 10471
+ 10464 10472
+ 10463 10473
+ 10474 17
= 10475 1
+ 10460 5
+ 64 10477
+ 10473 17
+ 10463 10479
+ 10463 1
= 10480 10481
= 10479 1
+ 10459 5
+ 10440 10484
+ 10472 17
+ 10464 10486
+ 10464 1
= 10487 10488
= 10486 1
+ 10458 5
+ 10442 10491
+ 10471 17
+ 10466 10493
+ 10466 1
= 10494 10495
= 10493 1
+ 10446 5
+ 10445 10498
+ 10470 17
+ 10469 10500
+ 10469 1
= 10501 10502
= 10500 1
+ 5 10441
+ 17 10505
+ 112 25
+ 17 113
= 10507 10508
spec 4916 5 4917
spec 10509 10441 10510
+ 10441 5
+ 17 10512
+ 10465 17
+ 112 10514
= 10515 113
+ 10465 1
+ 1 10465
= 10517 10518
spec 15 10441 1507
spec 10519 5 10520
refl 10513
law 10522
subst 10516 10512 10505 10521 10523
+ 10470 1
+ 112 10517
= 10525 10526
spec 4934 10441 4935
spec 10527 5 10528
subst 10504 10513 10506 10524 10529
subst 10504 10506 10447 10511 10530
refl 10499
law 10532
subst 10503 10498 10447 10531 10533
+ 10471 1
+ 10469 10525
= 10535 10536
* 252 252
* 127 10538
* 17 10539
+ 10540 5
+ 10541 1
+ 10540 8
= 10542 10543
all 10544
spec 23 10445 1507
spec 10545 10446 10546
spec 10537 5 10547
subst 10497 10499 10448 10534 10548
refl 10492
law 10550
subst 10496 10491 10448 10549 10551
+ 10472 1
+ 10466 10535
= 10553 10554
* 17 9666
+ 10556 5
+ 10557 1
+ 10556 8
= 10558 10559
all 10560
spec 23 10442 1507
spec 10561 10458 10562
spec 10555 5 10563
subst 10490 10492 10449 10552 10564
refl 10485
law 10566
subst 10489 10484 10449 10565 10567
+ 10473 1
+ 10464 10553
= 10569 10570
* 17 854
+ 10572 5
+ 10573 1
+ 10572 8
= 10574 10575
all 10576
spec 23 10440 1507
spec 10577 10459 10578
spec 10571 5 10579
subst 10483 10485 10450 10568 10580
refl 10478
law 10582
subst 10482 10477 10450 10581 10583
+ 10474 1
+ 10463 10569
= 10585 10586
+ 10512 1
+ 10441 8
= 10588 10589
all 10590
spec 23 64 1507
spec 10591 10460 10592
spec 10587 5 10593
subst 10476 10478 10451 10584 10594
= 10455 42
= 10454 1
+ 10442 17
+ 64 10598
* 10599 3022
+ 10466 112
+ 10463 10601
* 10602 3024
= 10603 1
+ 64 10440
+ 10605 10459
+ 10463 10464
+ 10607 1
+ 10463 10488
= 10608 10609
spec 10591 10440 10592
spec 10610 10459 10611
* 64 3022
* 10598 3022
+ 10613 10614
* 10463 3024
* 10601 3024
+ 10616 10617
= 10618 1
+ 10605 10614
+ 10607 10617
= 10621 10608
= 10617 1
+ 10442 10445
+ 10624 10446
+ 10466 10469
+ 10626 1
+ 10466 10502
= 10627 10628
spec 10561 10445 10562
spec 10629 10446 10630
* 10442 3022
* 17 3022
+ 10632 10633
* 10466 3024
* 112 3024
+ 10635 10636
= 10637 1
+ 10624 10633
+ 10626 10636
= 10640 10627
= 10636 1
+ 9837 10441
* 112 51
+ 10644 10465
= 10645 10518
spec 53 17 1507
refl 10643
law 10648
subst 10646 9837 17 10647 10649
* 112 289
+ 10644 311
= 10651 10652
* 127 8
+ 2420 2881
= 10654 10655
all 10656
spec 74 17 1507
spec 10657 51 10658
spec 10653 112 10659
subst 10642 10643 10446 10650 10660
refl 10639
law 10662
subst 10641 10633 10446 10661 10663
+ 1 10636
= 10637 10665
= 10635 1
* 10442 51
* 10442 112
+ 10668 10669
* 10466 51
* 10466 127
+ 10671 10672
= 10673 1
+ 10442 10669
+ 10466 10672
= 10676 10495
= 10672 1
* 10441 112
* 1 10679
* 10465 127
* 5 10681
= 10682 59
* 10465 1
* 112 2881
= 10684 10685
all 4801
spec 86 17 1507
spec 10687 112 10688
spec 10686 112 10689
refl 10680
law 10691
subst 10683 10679 10444 10690 10692
* 10466 1
* 5 10684
= 10694 10695
spec 85 10441 4790
spec 10696 112 10697
subst 10678 10680 10445 10693 10698
refl 10675
law 10700
subst 10677 10669 10445 10699 10701
+ 1 10672
= 10673 10703
spec 53 10442 1507
refl 10670
law 10706
subst 10704 10668 10442 10705 10707
subst 10674 10675 10624 10702 10708
* 10466 289
+ 10671 10694
= 10710 10711
* 10556 8
* 10556 5
* 10556 1
+ 10714 10715
= 10713 10716
all 10717
spec 74 10442 1507
spec 10718 51 10719
spec 10712 112 10720
subst 10667 10670 10624 10709 10721
refl 10634
law 10723
subst 10666 10632 10624 10722 10724
subst 10638 10639 10625 10664 10725
* 10601 1
+ 10694 311
= 10727 10728
* 10557 1
+ 10715 59
= 10730 10731
all 10732
spec 80 10442 1507
spec 10733 17 10734
spec 10729 3022 10735
subst 10623 10634 10625 10726 10736
subst 10623 10625 10459 10631 10737
refl 10620
law 10739
subst 10622 10614 10459 10738 10740
+ 1 10617
= 10618 10742
= 10616 1
* 64 51
* 64 112
+ 10745 10746
* 10463 51
* 10463 127
+ 10748 10749
= 10750 1
+ 64 10746
+ 10463 10749
= 10753 10481
* 10463 1
* 5 70
= 10755 10756
spec 85 5 4790
spec 10757 112 10758
refl 10752
law 10760
subst 10754 10746 10440 10759 10761
+ 1 10749
= 10750 10763
spec 53 64 1507
refl 10747
law 10766
subst 10764 10745 64 10765 10767
subst 10751 10752 10605 10762 10768
* 10463 289
+ 10748 10755
= 10770 10771
* 10441 8
* 10441 5
* 10441 1
+ 10774 10775
= 10773 10776
all 10777
spec 74 64 1507
spec 10778 51 10779
spec 10772 112 10780
subst 10744 10747 10605 10769 10781
refl 10615
law 10783
subst 10743 10613 10605 10782 10784
subst 10619 10620 10606 10741 10785
* 10602 1
+ 10755 10727
= 10787 10788
* 10512 1
+ 10775 59
= 10790 10791
all 10792
spec 80 64 1507
spec 10793 10598 10794
spec 10789 3022 10795
subst 10604 10615 10606 10786 10796
subst 10604 10606 10461 10612 10797
* 10599 356
* 10602 618
= 10800 10787
refl 10799
law 10802
subst 10801 356 3022 3080 10803
* 1 618
= 10454 10805
= 10453 1
+ 64 10442
+ 10808 17
+ 10463 10466
+ 10810 1
+ 10463 10495
= 10811 10812
spec 10591 10442 10592
spec 10813 17 10814
= 10453 4883
= 10452 1
* 1 10505
* 5 25
+ 10463 59
= 10819 10820
spec 73 5 9887
spec 10821 10441 10822
= 10452 59
= 10436 1
= 10436 42
spec 2883 17 2884
refl 502
law 10828
subst 10826 406 10441 10827 10829
subst 10825 10512 10505 10521 10830
refl 505
law 10832
subst 10824 502 10505 10831 10833
subst 10817 10818 10808 10823 10834
refl 506
law 10836
subst 10816 505 10808 10835 10837
subst 10807 10809 10599 10815 10838
refl 507
law 10840
subst 10806 506 10599 10839 10841
subst 10597 10799 10600 10804 10842
subst 10597 10600 10461 10798 10843
refl 508
law 10845
subst 10596 507 10461 10844 10846
subst 10457 10462 10451 10595 10847
subst 10456 508 10451 10848 10846
+ 10445 10505
+ 10442 10850
+ 10440 10851
+ 64 10852
+ 17 10853
+ 17 10465
+ 10469 10855
+ 10466 10856
+ 10464 10857
+ 10463 10858
+ 112 10859
= 10860 1
+ 17 10852
+ 64 10862
+ 112 10858
+ 10463 10864
= 10865 10481
= 10864 1
+ 17 10851
+ 10440 10868
+ 112 10857
+ 10464 10870
= 10871 10488
= 10870 1
+ 17 10850
+ 10442 10874
+ 112 10856
+ 10466 10876
= 10877 10495
= 10876 1
+ 10445 10506
+ 112 10855
+ 10469 10881
= 10882 10502
refl 10880
law 10884
subst 10883 10506 10447 10511 10885
+ 112 10502
+ 10469 113
= 10887 10888
spec 4916 10445 4917
spec 10889 10505 10890
subst 10879 10880 10448 10886 10891
refl 10875
law 10893
subst 10878 10874 10448 10892 10894
+ 112 10495
+ 10466 113
= 10896 10897
spec 4916 10442 4917
spec 10898 10850 10899
subst 10873 10875 10449 10895 10900
refl 10869
law 10902
subst 10872 10868 10449 10901 10903
+ 112 10488
+ 10464 113
= 10905 10906
spec 4916 10440 4917
spec 10907 10851 10908
subst 10867 10869 10450 10904 10909
refl 10863
law 10911
subst 10866 10862 10450 10910 10912
+ 112 10481
+ 10463 113
= 10914 10915
spec 4916 64 4917
spec 10916 10852 10917
subst 10861 10863 10451 10913 10918
= 10438 113
= 10437 1
+ 1 1076
+ 51 10922
* 10923 10505
+ 5 935
+ 51 10925
* 10926 10855
= 10927 1
+ 10440 10624
+ 64 10929
+ 10505 10930
+ 10464 10626
+ 10463 10932
+ 10855 10933
= 10934 1
+ 10445 10441
+ 10442 10936
+ 10440 10937
+ 64 10938
+ 5 10939
+ 10469 10465
+ 10466 10941
+ 10464 10942
+ 10463 10943
+ 17 10944
= 10945 1
+ 5 10938
+ 64 10947
+ 17 10943
+ 10463 10949
= 10950 10481
= 10949 1
+ 5 10937
+ 10440 10953
+ 17 10942
+ 10464 10955
= 10956 10488
= 10955 1
+ 5 10936
+ 10442 10959
+ 17 10941
+ 10466 10961
= 10962 10495
+ 17 10502
+ 10469 25
= 10964 10965
spec 10074 10445 10075
spec 10966 10441 10967
refl 10960
law 10969
subst 10963 10959 10850 10968 10970
+ 17 10495
+ 10466 25
= 10972 10973
spec 10074 10442 10075
spec 10974 10936 10975
subst 10958 10960 10851 10971 10976
refl 10954
law 10978
subst 10957 10953 10851 10977 10979
+ 17 10488
+ 10464 25
= 10981 10982
spec 10074 10440 10075
spec 10983 10937 10984
subst 10952 10954 10852 10980 10985
refl 10948
law 10987
subst 10951 10947 10852 10986 10988
+ 17 10481
+ 10463 25
= 10990 10991
spec 10074 64 10075
spec 10992 10938 10993
subst 10946 10948 10853 10989 10994
+ 10441 10930
+ 5 10996
+ 10465 10933
+ 17 10998
= 10999 25
= 10998 1
+ 10441 10929
+ 64 11002
+ 10465 10932
+ 10463 11004
= 11005 10481
= 11004 1
+ 10441 10624
+ 10440 11008
+ 10465 10626
+ 10464 11010
= 11011 10488
= 11010 1
+ 10441 10445
+ 10442 11014
+ 10465 10469
+ 10466 11016
= 11017 10495
spec 10519 10445 10520
refl 11015
law 11020
subst 11018 11014 10936 11019 11021
+ 10465 10495
+ 10466 10517
= 11023 11024
+ 9666 8
+ 9666 1
+ 5 11027
= 11026 11028
all 11029
spec 34 10441 1507
spec 11030 10442 11031
spec 11025 10445 11032
subst 11013 11015 10937 11022 11033
refl 11009
law 11035
subst 11012 11008 10937 11034 11036
+ 10465 10488
+ 10464 10517
= 11038 11039
spec 11030 10440 11031
spec 11040 10624 11041
subst 11007 11009 10938 11037 11042
refl 11003
law 11044
subst 11006 11002 10938 11043 11045
+ 10465 10481
+ 10463 10517
= 11047 11048
spec 11030 64 11031
spec 11049 10929 11050
subst 11001 11003 10939 11046 11051
refl 10997
law 11053
subst 11000 10996 10939 11052 11054
+ 10855 1
+ 17 10517
= 11056 11057
spec 9740 10441 9741
spec 11058 10930 11059
subst 10935 10997 10940 11055 11060
subst 10935 10940 10853 10995 11061
* 51 10505
* 10922 10505
+ 11063 11064
* 51 10855
* 10925 10855
+ 11066 11067
= 11068 1
+ 10505 11064
+ 10855 11067
= 11071 11056
= 11067 1
+ 10440 10445
+ 10808 11074
+ 10464 10469
+ 10810 11076
= 11077 1
+ 10442 11074
+ 64 11079
+ 10466 11076
+ 10463 11081
= 11082 10481
+ 10466 10488
+ 10464 10495
= 11084 11085
+ 10556 1
+ 5 11087
= 10559 11088
all 11089
spec 34 10442 1507
spec 11090 10440 11091
spec 11086 10445 11092
refl 11080
law 11094
subst 11083 11079 10929 11093 11095
spec 10813 11074 10814
subst 11078 11080 10930 11096 11097
* 1076 10505
+ 10818 11099
* 5 10855
* 935 10855
+ 11101 11102
= 11103 1
+ 10808 11099
+ 10810 11102
= 11106 10811
= 11102 1
* 1076 5
* 1076 10441
+ 11109 11110
* 935 17
* 935 10465
+ 11112 11113
= 11114 1
+ 10440 11110
+ 10464 11113
= 11117 10488
= 11113 1
* 112 10441
* 1 11120
* 127 10465
* 5 11122
= 11123 59
= 11122 1
* 406 112
* 4519 127
= 11127 2882
refl 11126
law 11129
subst 11128 406 10441 10827 11130
= 1 11127
* 4519 1
* 127 311
= 11133 11134
spec 4805 17 4806
spec 11135 112 11136
subst 11132 11126 11120 11137 11130
subst 11125 11126 10679 11131 11138
subst 11125 10679 10444 10690 11139
refl 11121
law 11141
subst 11124 11120 10444 11140 11142
spec 4789 10441 4791
subst 11119 11121 10445 11143 11144
refl 11116
law 11146
subst 11118 11110 10445 11145 11147
+ 1 11113
= 11114 11149
= 11112 1
* 1 148
* 5 146
= 11153 59
refl 11152
law 11155
subst 11154 148 2868 2885 11156
spec 4789 5 4791
subst 11151 11152 10440 11157 11158
refl 11111
law 11160
subst 11150 11109 10440 11159 11161
subst 11115 11116 11074 11148 11162
* 935 25
+ 11112 4787
= 11164 11165
* 2287 8
* 2287 5
* 2287 1
+ 11168 11169
= 11167 11170
all 11171
spec 74 1076 1507
spec 11172 5 11173
spec 11166 10441 11174
subst 11108 11111 11074 11163 11175
refl 11105
law 11177
subst 11107 11099 11074 11176 11178
+ 1 11102
= 11103 11180
refl 11100
law 11182
subst 11181 10818 10808 10823 11183
subst 11104 11105 11075 11179 11184
* 10925 1
+ 59 4787
= 11186 11187
spec 79 1076 9913
spec 11188 10505 11189
subst 11073 11100 11075 11185 11190
subst 11073 11075 10930 11098 11191
refl 11070
law 11193
subst 11072 11064 10930 11192 11194
+ 1 11067
= 11068 11196
= 11066 1
* 51 10441
+ 218 11199
* 51 10465
+ 2315 11201
= 11202 1
+ 5 11199
+ 17 11201
= 11205 25
spec 56 10441 1507
refl 11204
law 11208
subst 11206 11199 10441 11207 11209
+ 1 11201
= 11202 11211
refl 11200
law 11213
subst 11212 218 5 2373 11214
subst 11203 11204 10505 11210 11215
* 51 25
+ 2315 55
= 11217 11218
* 51 8
+ 218 55
= 11220 11221
all 11222
spec 74 51 1507
spec 11223 5 11224
spec 11219 10441 11225
subst 11198 11200 10505 11216 11226
refl 11065
law 11228
subst 11197 11063 10505 11227 11229
subst 11069 11070 10931 11195 11230
* 10926 1
+ 55 11186
= 11232 11233
spec 3048 10922 3049
spec 11234 10505 11235
subst 10928 11065 10931 11231 11236
subst 10928 10931 10853 11062 11237
* 10923 502
* 10926 10436
= 11240 11232
refl 11239
law 11242
subst 11241 502 10505 10831 11243
* 1 10436
= 10437 11245
= 723 1
+ 10922 51
+ 10925 51
= 11249 1
+ 51 1076
+ 1 11251
+ 5 289
+ 51 8
= 11253 11254
spec 34 1 1507
spec 33 51 11256
spec 11255 1076 11257
+ 1076 51
+ 1 11259
+ 935 51
+ 5 11261
= 11262 8
+ 935 1
+ 1 935
= 11264 11265
spec 15 1076 1507
spec 11266 51 11267
refl 11260
law 11269
subst 11263 11259 11251 11268 11270
+ 10925 1
+ 5 11264
= 11272 11273
spec 22 1076 9783
spec 11274 51 11275
subst 11250 11260 11252 11271 11276
subst 11250 11252 10923 11258 11277
s 10922
= 1 11249
+ 10922 0
s 11281
+ 10925 0
s 11283
= 11284 193
add0 10922
law 11286
refl 11282
law 11288
subst 11285 11281 10922 11287 11289
addS 10922 0
law 11291
subst 11250 11282 11279 11290 11292
refl 11248
law 11294
subst 11280 11248 11279 11293 11295
= 723 193
= 625 1
* 3022 1
* 3024 5
= 11300 1
+ 55 311
+ 218 2420
= 11303 1
+ 1 311
+ 5 2420
= 11306 8
refl 11305
law 11308
subst 11307 311 1076 4794 11309
+ 1 2420
= 11303 11311
refl 11302
law 11313
subst 11312 55 1 10371 11314
subst 11304 11305 10922 11310 11315
spec 3044 1 3050
subst 11301 11302 10922 11316 11317
= 625 64
refl 361
law 11320
subst 11319 356 3022 3080 11321
subst 11298 11299 10922 11318 11322
refl 501
law 11324
subst 11297 361 10922 11323 11325
subst 11247 11279 11248 11296 11326
subst 11247 11248 10923 11278 11327
refl 503
law 11329
subst 11246 501 10923 11328 11330
subst 10921 11239 10924 11244 11331
subst 10921 10924 10853 11238 11332
refl 504
law 11334
subst 10920 503 10853 11333 11335
subst 10439 10854 10451 10919 11336
subst 10439 10451 508 10849 11337
gen 11338
gen 11339
gen 11340
gen 11341
mp 513 10435 11342
intro 11343
imp 480 9198
all 11345
imp 11346 89
all 11347
imp 11348 89
imp 204 11349
all 11350
spec 11350 1 1507
spec 92 1 1507
mp 92 11352 11353
intro 11354
imp 360 9198
all 11356
imp 11357 89
all 11358
imp 11359 89
imp 436 11360
imp 11350 11361
all 11362
= 7 0
imp 11364 89
all 11365
imp 11366 89
imp 11367 491
all 11368
imp 11369 89
all 11370
imp 11371 89
imp 97 11372
ind 11350
* 6 112
s 11375
* 11376 1
* 238 0
s 11378
= 11377 11379
imp 11380 89
all 11381
imp 11382 89
imp 11367 11383
all 11384
spec 11370 0 1507
spec 181 1 1507
imp 97 186
imp 236 11388
imp 108 1550
imp 1385 11390
all 11391
spec 125 193 1507
spec 11392 0 11393
spec 11389 1 11394
mp 11367 11395 1507
mp 97 11396 3567
mp 180 11387 11397
intro 11398
dne 11399
intro 11400
gen 11401
mp 11385 11386 11402
intro 11403
intro 11404
mp 11373 11374 11405
spec 8399 5 8400
mp 102 11407 8402
mp 436 11408 1507
mp 204 1507 11409
= 7 618
imp 11411 89
all 11412
imp 11413 89
* 7892 17
s 11415
= 9208 11416
imp 11417 89
all 11418
imp 11419 89
imp 11414 11420
all 11421
imp 11422 89
all 11423
imp 11424 89
* 441 5
= 11426 9412
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
= 113 112
imp 11433 89
all 11434
imp 11435 89
* 571 5
= 11437 9423
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 9189 11444
imp 9351 11445
imp 7890 11446
imp 1259 11447
imp 1652 7936
imp 302 11449
all 11450
* 742 5
s 9448
= 11452 11453
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 436 11460
imp 3233 11461
imp 11451 11462
imp 1691 11463
all 11464
= 59 747
imp 11466 89
all 11467
imp 11468 89
imp 421 11469
imp 302 11470
all 11471
* 775 5
* 7185 1
s 11474
= 11473 11475
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 436 11482
imp 432 11483
imp 11472 11484
imp 2576 11485
all 11486
all 11487
spec 457 112 1507
spec 11488 17 11489
spec 11465 17 11490
spec 11448 5 11491
mp 417 11492 1507
mp 428 11493 1507
spec 92 17 1507
mp 11436 11494 11495
mp 797 11496 1507
= 7 620
imp 11498 89
all 11499
imp 11500 89
* 9553 17
s 11502
= 9581 11503
imp 11504 89
all 11505
imp 11506 89
imp 11501 11507
all 11508
imp 11509 89
all 11510
imp 11511 89
= 7 846
imp 11513 89
all 11514
imp 11515 89
* 8149 1
* 8180 17
s 11518
= 11517 11519
imp 11520 89
all 11521
imp 11522 89
imp 11516 11523
all 11524
imp 11525 89
all 11526
imp 11527 89
* 127 11503
+ 11529 17
* 9553 11530
s 11531
= 9581 11532
imp 11533 89
all 11534
imp 11535 89
imp 11501 11536
all 11537
* 17 9412
+ 11539 1
spec 11526 11540 1507
* 775 1
= 11542 5
imp 11543 89
all 11544
imp 11545 89
s 9658
* 9257 11547
* 112 11547
+ 11549 5
* 7892 11550
s 11551
= 1 11532
* 9553 1
s 11554
* 127 11555
+ 11556 1
* 9553 11557
s 11558
* 9555 11555
= 11559 11560
* 8180 1
s 11562
* 5 11563
+ 11564 1
* 8180 11565
s 11566
* 8180 5
s 11568
* 11569 11563
= 11567 11570
all 11571
spec 468 7892 1507
spec 11572 112 11573
spec 11561 5 11574
refl 11552
law 11576
subst 11553 11552 11548 11575 11577
= 1 127
imp 11579 89
* 9555 11503
= 9581 11581
imp 11582 89
all 11583
imp 11584 89
* 8180 252
s 11586
= 11542 11587
imp 11588 89
all 11589
imp 11590 89
* 11587 5
= 11542 11592
imp 11593 89
all 11594
imp 11595 89
imp 11591 11596
= 9505 17
imp 11598 89
all 11599
imp 11600 89
= 9505 69
imp 11602 89
all 11603
imp 11604 89
imp 11601 11605
all 11606
* 193 569
s 11608
spec 322 11609 1507
spec 11607 9257 11610
spec 11597 11547 11611
= 11517 11587
imp 11613 89
all 11614
imp 11615 89
imp 3404 11616
spec 11617 1 1507
spec 209 127 9143
spec 325 1 1507
spec 324 127 11620
mp 11501 11621 1507
mp 1329 11619 11622
mp 11580 11623 1507
mp 1888 11618 11624
mp 9585 11612 11625
mp 11585 1507 11626
intro 11627
* 8180 112
s 11629
* 11587 11630
= 11517 11631
imp 11632 89
all 11633
imp 11634 89
subst 1906 1 127 1507 1918
* 846 747
s 11637
* 11638 1
= 11639 5
imp 11640 89
all 11641
imp 11642 89
* 11547 9257
= 1 11581
* 9555 1
* 1 9555
= 11646 11647
spec 66 9257 1507
spec 11648 11547 11649
refl 11548
law 11651
subst 11645 11548 11644 11650 11652
* 7155 1
= 11654 11503
imp 11655 89
all 11656
imp 11657 89
= 11639 11630
imp 11659 89
all 11660
imp 11661 89
* 11630 5
= 11639 11663
imp 11664 89
all 11665
imp 11666 89
imp 11662 11667
* 1621 780
s 11669
* 11670 1
= 11671 17
imp 11672 89
all 11673
imp 11674 89
= 11671 69
imp 11676 89
all 11677
imp 11678 89
imp 11675 11679
all 11680
spec 322 7126 1507
spec 11681 11547 11682
spec 11668 9257 11683
* 7126 17
= 11685 11547
spec 11656 17 1507
mp 11686 11687 1507
intro 11688
mp 11658 11684 11689
subst 11643 11644 11548 11653 11690
subst 11635 127 1 11636 11691
mp 11585 1507 11692
intro 11693
mp 11580 11628 11694
intro 11695
dne 11696
subst 11546 11548 11552 11578 11697
intro 11698
gen 11699
mp 11538 11541 11700
intro 11701
mp 11528 1507 11702
intro 11703
gen 11704
mp 11429 1507 11705
intro 11706
dne 11707
mp 11512 1507 11708
intro 11709
gen 11710
mp 11432 11497 11711
intro 11712
dne 11713
mp 11425 1507 11714
intro 11715
gen 11716
mp 11348 11410 11717
intro 11718
dne 11719
intro 11720
intro 11721
gen 11722
mp 11363 11406 11723
mp 11351 11355 11724
intro 11725
intro 11726
gen 11727
gen 11728
mp 500 11344 11729
intro 11730
* 17 2834
+ 11732 5
* 112 11733
s 11734
= 11735 1
* 17 17
* 5 11737
* 1 11738
+ 3053 10463
+ 11739 11740
+ 51 11741
s 406
* 11743 2834
= 1 11744
= 11744 1
+ 51 10463
+ 51 3053
* 11747 11748
+ 51 10441
* 11750 2869
= 11751 1
+ 11739 10463
+ 11748 11753
* 5 10444
+ 11755 10441
+ 2869 11756
= 11757 1
+ 3053 11753
+ 51 11759
+ 2868 11756
+ 51 11761
= 11762 289
+ 11755 1
+ 2868 11764
+ 2868 1
+ 11755 11766
= 11765 11767
+ 2873 8
+ 5 2874
= 11769 11770
all 11771
spec 34 3053 1507
spec 11772 11739 11773
spec 11768 10463 11774
refl 11760
law 11776
subst 11763 11759 11741 11775 11777
+ 2869 1
+ 51 11766
= 11779 11780
+ 2346 1
= 11782 11254
all 11783
spec 23 51 1507
spec 11784 3053 11785
spec 11781 11753 11786
subst 11758 11760 11742 11778 11787
* 51 11748
* 10463 11748
+ 11789 11790
* 51 2869
* 10441 2869
+ 11792 11793
= 11794 1
+ 11748 11790
+ 2869 11793
= 11797 11779
= 11793 1
+ 10463 11739
+ 10441 1
+ 1 10441
= 11801 11802
spec 15 10463 1507
spec 11803 11739 11804
* 10463 3053
+ 10748 11806
* 10441 51
* 10441 2868
+ 11808 11809
= 11810 1
+ 10463 11806
+ 10441 11809
= 11813 11801
= 11809 1
* 1 11737
* 5 11816
* 5 10443
* 17 11818
= 11819 1
* 64 11737
spec 10757 11737 10758
* 59 11737
* 69 10443
* 1 10443
= 11824 11825
= 70 3053
spec 66 5 1507
spec 11827 1 11828
refl 11823
law 11830
subst 11826 59 64 11829 11831
= 1 11824
* 148 1
* 112 59
= 11834 11835
all 11836
spec 86 5 1507
spec 11837 1 11838
spec 84 11737 11839
subst 11833 11823 11817 11840 11831
subst 11820 11823 11821 11832 11841
subst 11820 11821 11739 11822 11842
* 17 3053
* 5 11844
* 112 2868
* 17 11846
= 11847 70
= 11846 1
* 3053 17
* 2868 1
* 5 311
= 11851 11852
spec 85 17 4790
spec 11853 17 11854
* 70 17
* 148 112
= 11857 1076
= 311 1076
spec 66 17 1507
spec 11859 1 11860
refl 11856
law 11862
subst 11858 70 3053 11861 11863
= 1 11857
spec 10687 1 10688
spec 11836 17 11866
subst 11865 11856 11844 11867 11863
subst 11849 11856 11850 11864 11868
subst 11849 11850 11816 11855 11869
refl 11845
law 11871
subst 11848 11844 11816 11870 11872
* 17 311
= 10775 11874
spec 11837 17 11838
spec 11875 3053 11876
subst 11815 11845 11817 11873 11877
subst 11815 11817 11739 11843 11878
refl 11812
law 11880
subst 11814 11806 11739 11879 11881
+ 1 11809
= 11810 11883
spec 53 10463 1507
refl 11807
law 11886
subst 11884 10748 10463 11885 11887
subst 11811 11812 11800 11882 11888
* 10441 289
+ 11808 10775
= 11890 11891
* 10465 8
* 10465 5
+ 11894 10684
= 11893 11895
all 11896
spec 74 10463 1507
spec 11897 51 11898
spec 11892 3053 11899
subst 11799 11807 11800 11889 11900
subst 11799 11800 11753 11805 11901
refl 11796
law 11903
subst 11798 11790 11753 11902 11904
+ 1 11793
= 11794 11906
= 11792 1
* 51 51
* 51 3053
+ 11909 11910
* 51 2868
+ 11909 11912
= 11913 1
+ 51 11910
+ 51 11912
= 11916 289
spec 56 3053 1507
refl 11915
law 11919
subst 11917 11910 3053 11918 11920
+ 1 11912
= 11913 11922
spec 56 51 1507
refl 11911
law 11925
subst 11923 11909 51 11924 11926
subst 11914 11915 11748 11921 11927
* 51 289
+ 11909 55
= 11929 11930
spec 11223 51 11224
spec 11931 3053 11932
subst 11908 11911 11748 11928 11933
refl 11791
law 11935
subst 11907 11789 11748 11934 11936
subst 11795 11796 11754 11905 11937
* 11750 1
+ 55 10775
= 11939 11940
spec 3048 10463 3049
spec 11941 11748 11942
subst 11752 11791 11754 11938 11943
subst 11752 11754 11742 11788 11944
* 11747 459
* 11750 2834
= 11947 11939
= 2834 1
+ 3053 51
+ 1 2868
= 11766 11951
spec 15 3053 1507
spec 11952 51 11953
s 3053
= 1 2872
= 2872 1
+ 3053 0
s 11958
= 2896 193
add0 3053
law 11961
refl 11959
law 11963
subst 11960 11958 3053 11962 11964
addS 3053 0
law 11966
subst 11957 11959 11955 11965 11967
refl 11950
law 11969
subst 11956 11950 11955 11968 11970
= 2834 193
refl 459
law 11973
subst 11972 70 3053 11861 11974
subst 11949 11955 11950 11971 11975
subst 11949 11950 11748 11954 11976
refl 11946
law 11978
subst 11948 459 11748 11977 11979
* 1 2834
= 11744 11981
= 11743 1
+ 10463 51
spec 11803 51 11804
s 10463
+ 10441 51
= 1 11987
= 11987 1
+ 10463 0
s 11990
+ 10441 0
s 11992
= 11993 193
add0 10463
law 11995
refl 11991
law 11997
subst 11994 11990 10463 11996 11998
addS 10463 0
law 12000
subst 11989 11991 11986 11999 12001
refl 11984
law 12003
subst 11988 11984 11986 12002 12004
= 11743 193
spec 11859 5 11860
refl 464
law 12008
subst 12006 69 10463 12007 12009
subst 11983 11986 11984 12005 12010
subst 11983 11984 11747 11985 12011
refl 465
law 12013
subst 11982 464 11747 12012 12014
subst 11746 11946 11749 11980 12015
subst 11746 11749 11742 11945 12016
subst 11745 465 11742 12017 12014
+ 11741 51
+ 2868 10441
+ 11755 12020
+ 12021 51
= 12022 1
+ 51 11740
+ 11739 12024
+ 11755 289
+ 51 11764
= 12026 12027
* 17 10468
+ 12029 8
+ 12029 1
+ 5 12031
= 12030 12032
all 12033
spec 34 11739 1507
spec 12034 51 12035
spec 12028 11740 12036
+ 11740 51
+ 11739 12038
+ 12020 51
+ 11755 12040
= 12041 11764
= 12040 1
+ 3053 11747
+ 2868 289
= 12045 11780
spec 11772 51 11773
spec 12046 10463 12047
+ 3053 11984
+ 2868 11987
= 12050 11766
refl 12049
law 12052
subst 12051 11984 11747 11985 12053
+ 12020 1
+ 2868 11801
= 12055 12056
+ 2873 5
+ 12058 1
= 12059 11769
all 12060
spec 23 3053 1507
spec 12061 10463 12062
spec 12057 51 12063
subst 12043 12049 12044 12054 12064
subst 12043 12044 12024 12048 12065
refl 12039
law 12067
subst 12042 12038 12024 12066 12068
+ 12021 1
+ 11755 12055
= 12070 12071
+ 12029 5
+ 12073 1
= 12074 12030
all 12075
spec 23 11739 1507
spec 12076 11740 12077
spec 12072 51 12078
subst 12023 12039 12025 12069 12079
subst 12023 12025 11742 12037 12080
s 11741
= 1 12022
+ 11741 0
s 12084
+ 12021 0
s 12086
= 12087 193
add0 11741
law 12089
refl 12085
law 12091
subst 12088 12084 11741 12090 12092
addS 11741 0
law 12094
subst 12023 12085 12082 12093 12095
refl 12019
law 12097
subst 12083 12019 12082 12096 12098
= 11735 193
= 11734 1
* 1 10463
+ 12102 5
+ 1 12103
* 17 12104
* 5 10441
+ 12106 17
+ 5 12107
* 112 12108
= 12109 1
* 17 12103
+ 70 12111
* 112 12107
+ 148 12113
= 12114 1
+ 3053 12111
+ 2868 12113
= 12117 11766
= 12113 1
* 17 12102
+ 12120 69
* 112 12106
+ 12122 406
= 12123 1
+ 11739 69
+ 11755 406
= 12126 11764
refl 12125
law 12128
subst 12127 69 10463 12007 12129
+ 1 406
= 12123 12131
= 12122 1
* 17 10463
* 1 12134
* 5 11120
= 12136 59
= 11120 1
* 10463 17
spec 11875 17 11876
* 69 17
= 11126 1076
refl 12141
law 12143
subst 12142 69 10463 12007 12144
= 1 11126
* 406 1
* 112 70
= 12147 12148
spec 10687 5 10688
spec 12149 17 12150
subst 12146 12141 12134 12151 12144
subst 12138 12141 12139 12145 12152
subst 12138 12139 11738 12140 12153
refl 12135
law 12155
subst 12137 12134 11738 12154 12156
* 3053 10463
spec 11853 10463 11854
* 70 10463
* 148 10441
= 12161 10442
refl 12160
law 12163
subst 12162 70 3053 11861 12164
= 1 12161
spec 11836 10463 11866
subst 12166 12160 12120 12167 12164
subst 12133 12160 12158 12165 12168
subst 12133 12158 12135 12159 12169
subst 12133 12135 11739 12157 12170
refl 12121
law 12172
subst 12132 12120 11739 12171 12173
subst 12124 12125 11753 12130 12174
+ 12106 1
* 112 12176
+ 12122 311
= 12177 12178
spec 10657 12102 10658
spec 12179 5 12180
subst 12119 12121 11753 12175 12181
refl 12116
law 12183
subst 12118 12111 11753 12182 12184
+ 1 12113
= 12114 12186
refl 12112
law 12188
subst 12187 70 3053 11861 12189
subst 12115 12116 11759 12185 12190
spec 10657 1 10658
spec 9850 12103 12192
subst 12110 12112 11759 12191 12193
subst 12110 11759 11741 11775 12194
= 11734 311
= 11733 1
+ 12103 1
+ 12107 5
= 12199 1
+ 12102 13
+ 12106 8
+ 5 12176
= 12202 12203
* 17 10465
+ 12205 8
+ 12205 1
+ 5 12207
= 12206 12208
all 12209
spec 34 12102 1507
spec 12210 1 12211
spec 12204 5 12212
+ 12102 8
+ 12106 18
= 12215 12176
refl 12214
law 12217
subst 12216 8 13 10032 12218
+ 12107 1
+ 12106 25
= 12220 12221
+ 12205 5
+ 12223 1
= 12224 12206
all 12225
spec 23 12102 1507
spec 12226 5 12227
spec 12222 1 12228
subst 12200 12214 12201 12219 12229
subst 12200 12201 12104 12213 12230
= 11733 13
= 11732 1
* 5 11748
* 17 2869
= 12235 1
+ 5 12102
spec 2350 12102 2351
* 5 3053
+ 9834 12239
* 17 2868
+ 9837 12241
= 12242 1
+ 5 12239
+ 17 12241
= 12245 25
= 12241 1
* 64 17
spec 10757 17 10758
* 59 17
* 69 112
= 12251 1076
refl 12250
law 12253
subst 12252 59 64 11829 12254
= 1 12251
spec 84 17 11839
subst 12256 12250 12239 12257 12254
subst 12247 12250 12248 12255 12258
subst 12247 12248 12102 12249 12259
refl 12244
law 12261
subst 12246 12239 12102 12260 12262
+ 1 12241
= 12242 12264
refl 12240
law 12266
subst 12265 9834 5 4598 12267
subst 12243 12244 12237 12263 12268
spec 9866 3053 9867
subst 12236 12240 12237 12269 12270
subst 12236 12237 12103 12238 12271
= 11732 70
refl 460
law 12274
subst 12273 459 11748 11977 12275
subst 12233 12234 12103 12272 12276
refl 461
law 12278
subst 12232 460 12103 12277 12279
subst 12197 12198 12104 12231 12280
refl 462
law 12282
subst 12196 461 12104 12281 12283
subst 12101 12105 11741 12195 12284
refl 463
law 12286
subst 12100 462 11741 12285 12287
subst 11736 12082 12019 12099 12288
subst 11736 12019 11742 12081 12289
subst 11736 11742 465 12018 12290
gen 12291
gen 12292
gen 12293
mp 469 11731 12294
intro 12295
* 6503 5
* 7126 1
s 12298
= 12297 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
= 58 252
imp 12307 89
all 12308
spec 7889 193 1507
spec 293 1 1507
mp 293 12310 12311
imp 692 186
imp 7750 12313
spec 11392 17 11393
spec 12314 112 12315
+ 193 5
= 12317 17
spec 478 5 1507
+ 6 17
= 12320 1
+ 51 13
+ 168 5
= 1 12323
= 12323 1
+ 4856 5
= 12326 1
+ 51 18
= 12328 289
refl 11254
law 12330
subst 12329 8 13 10032 12331
+ 4856 1
+ 51 25
= 12333 12334
spec 11784 5 11785
spec 12335 1 12336
subst 12327 11254 12322 12332 12337
= 12323 13
refl 7
law 12340
subst 12339 6 2346 2380 12341
subst 12325 11782 12322 12338 12342
subst 12324 7 12322 12343 12341
+ 289 5
spec 11784 1 11785
spec 11783 5 12346
= 12320 42
= 6 1
spec 15 1 1507
spec 14 51 12350
= 1 2349
= 2349 1
+ 1 0
s 12354
= 2357 193
add0 1
law 12357
refl 12355
law 12359
subst 12356 12354 1 12358 12360
addS 1 0
law 12362
subst 12353 12355 193 12361 12363
refl 2879
law 12365
subst 12352 2879 193 12364 12366
subst 12349 2879 289 12351 12367
refl 12317
law 12369
subst 12348 193 289 12368 12370
subst 12321 12345 12322 12347 12371
subst 12321 12322 7 12344 12372
subst 12321 7 17 1507 12373
mp 12318 12319 12374
intro 12375
mp 480 12316 12376
mp 3169 12377 1507
mp 9189 12312 12378
* 8031 5
s 11654
= 12380 12381
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
* 6503 1
* 6502 6502
* 6502 12390
s 12391
= 12389 12392
imp 12393 89
all 12394
= 289 6502
imp 12396 89
all 12397
imp 12398 89
spec 404 437 1507
= 289 625
imp 12401 89
all 12402
imp 12403 89
imp 302 12404
imp 9359 12405
spec 309 168 1507
spec 12406 252 12407
mp 9355 12408 9390
mp 1691 12409 1507
mp 12399 12400 12410
* 620 747
s 12412
* 12413 5
s 11639
= 12414 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
* 618 8030
* 2793 12423
+ 12424 5
* 8031 12425
= 12426 12381
imp 12427 89
all 12428
imp 12429 89
* 356 6502
* 2833 12431
+ 12432 1
spec 12420 12433 1507
* 6503 12433
* 7126 12432
s 12436
= 12435 12437
spec 12428 12432 1507
= 12426 1
* 6503 12432
+ 12441 12389
* 8031 12424
+ 12443 12380
= 12444 1
+ 12441 12392
* 8030 8030
* 8030 12447
s 12448
+ 12443 12449
= 12450 1
* 570 12432
s 12452
+ 12441 12453
* 7064 12424
s 12455
+ 12443 12456
= 12457 1
+ 6503 570
* 12459 12432
s 12460
+ 8031 7064
* 12462 12424
s 12463
* 1 12424
s 12465
= 12464 12466
= 1 7155
= 7155 1
+ 356 168
* 12470 569
s 12471
+ 618 356
* 12473 576
s 12474
= 12475 1
+ 6502 570
s 12477
= 1 12462
+ 8031 1
+ 8030 1
s 12481
= 12480 12482
spec 11 6502 1507
spec 12483 570 12484
refl 12459
law 12486
subst 12479 12459 12478 12485 12487
= 12475 193
* 12473 1
+ 628 361
= 12490 12491
+ 620 5
* 12493 1
+ 8627 59
= 12494 12495
all 12496
spec 80 356 1507
spec 12497 168 12498
spec 12492 569 12499
refl 12472
law 12501
subst 12489 12471 12477 12500 12502
subst 12476 12478 12459 12488 12503
s 4686
= 7155 12505
+ 356 17
s 12507
= 1 12473
addS 356 17
law 12510
refl 12470
law 12512
subst 12509 12470 12508 12511 12513
= 620 193
+ 618 112
= 1 12516
refl 12507
law 12518
subst 12517 12507 127 1507 12519
refl 618
law 12521
subst 12515 127 12507 12520 12522
subst 10003 12508 12470 12514 12523
refl 7126
law 12525
subst 12506 618 12470 12524 12526
subst 12469 12472 12459 12504 12527
subst 12468 7126 12459 12528 12526
refl 12461
law 12530
subst 12467 12459 7126 12529 12531
+ 12441 12452
s 12533
+ 12443 12455
s 12535
= 12536 193
= 1 12463
* 12462 1
* 8031 1
* 7064 1
+ 12540 12541
= 12539 12542
+ 12413 5
* 12544 1
* 12413 1
+ 12546 59
= 12545 12547
all 12548
spec 80 6503 1507
spec 12549 570 12550
spec 12543 12432 12551
refl 12460
law 12553
subst 12538 12460 12533 12552 12554
refl 12534
law 12556
subst 12537 12533 12460 12555 12557
addS 12441 12452
law 12559
subst 12458 12534 12461 12558 12560
subst 12458 12461 12437 12532 12561
+ 12443 193
= 12450 12563
= 1 12455
= 12455 1
* 168 2833
* 569 12431
* 12567 12568
* 576 12423
* 1 12570
= 12571 12448
* 356 2793
= 1 12573
= 12573 1
* 168 5
* 356 12576
* 356 17
* 618 12578
= 12579 628
refl 12577
law 12581
subst 12580 12576 569 1507 12582
+ 12106 2868
+ 10463 12584
+ 5 12585
= 1 12579
= 12579 1
+ 5 10463
* 3022 12589
* 3024 10446
= 12591 1
+ 12589 12584
+ 10446 1
+ 17 11801
= 12594 12595
spec 9740 10463 9741
spec 12596 12584 12597
* 51 12589
* 112 12589
+ 12599 12600
* 51 10446
* 127 10446
+ 12602 12603
= 12604 1
+ 12589 12600
+ 10446 12603
= 12607 12594
= 12603 1
+ 2868 12106
spec 2876 12106 2877
* 112 10463
+ 148 12612
* 127 10441
+ 146 12614
= 12615 1
+ 2868 12612
+ 2873 12614
= 12618 2874
= 12614 1
* 5 406
* 17 4519
= 12622 70
refl 12621
law 12624
subst 12623 406 10441 10827 12625
* 2868 17
* 2873 1
* 17 2881
= 12628 12629
spec 11837 112 11838
spec 12630 17 12631
* 148 17
* 146 112
= 12634 1076
refl 12633
law 12636
subst 12635 148 2868 2885 12637
= 1 12634
* 146 1
* 127 70
= 12640 12641
spec 4805 5 4806
spec 12642 17 12643
subst 12639 12633 12612 12644 12637
subst 12620 12633 12627 12638 12645
subst 12620 12627 12621 12632 12646
subst 12620 12621 12106 12626 12647
refl 12617
law 12649
subst 12619 12612 12106 12648 12650
+ 1 12614
= 12615 12652
refl 12613
law 12654
subst 12653 148 2868 2885 12655
subst 12616 12617 12610 12651 12656
* 127 25
+ 146 2881
= 12658 12659
* 252 8
+ 3106 2502
= 12661 12662
all 12663
spec 74 112 1507
spec 12664 5 12665
spec 12660 10463 12666
subst 12609 12613 12610 12657 12667
subst 12609 12610 12584 12611 12668
refl 12606
law 12670
subst 12608 12600 12584 12669 12671
+ 1 12603
= 12604 12673
= 12602 1
* 51 10463
+ 218 12676
+ 2315 11199
= 12678 1
+ 5 12676
+ 17 11199
= 12681 25
spec 56 10463 1507
refl 12680
law 12684
subst 12682 12676 10463 12683 12685
+ 1 11199
= 12678 12687
refl 12677
law 12689
subst 12688 218 5 2373 12690
subst 12679 12680 12589 12686 12691
spec 11219 10463 11225
subst 12675 12677 12589 12692 12693
refl 12601
law 12695
subst 12674 12599 12589 12694 12696
subst 12605 12606 12593 12672 12697
spec 3044 12589 3050
subst 12592 12601 12593 12698 12699
subst 12592 12593 12586 12598 12700
* 3022 12576
* 3024 12578
= 12703 3042
= 12578 1
* 4856 5
* 3022 17
= 12707 1
+ 218 69
+ 2315 406
= 12710 1
+ 5 69
+ 17 406
= 12713 25
refl 12712
law 12715
subst 12714 69 10463 12007 12716
= 12710 12131
refl 12709
law 12719
subst 12718 218 5 2373 12720
subst 12711 12712 12589 12717 12721
= 11299 11302
spec 3048 17 3049
spec 12723 5 12724
subst 12708 12709 12589 12722 12725
= 12578 3053
refl 12576
law 12728
subst 12727 168 4856 4899 12729
subst 12705 12706 12589 12726 12730
refl 12702
law 12732
subst 12704 12576 12589 12731 12733
* 1 12578
= 12579 12735
subst 12736 356 3022 3080 12582
subst 12588 12702 12590 12734 12737
subst 12588 12590 12586 12701 12738
subst 12587 12577 12586 12739 12582
* 4856 3019
+ 17 2873
* 3022 12742
= 12743 1
+ 10463 12106
+ 3019 12745
+ 10441 12205
+ 12742 12747
= 12748 1
+ 2868 12745
+ 5 12750
+ 2873 12747
+ 17 12752
= 12753 25
= 12752 1
+ 10463 12610
+ 2873 12205
+ 10441 12757
= 12758 11801
refl 12756
law 12760
subst 12759 12610 12584 12611 12761
+ 2873 11801
+ 10441 2874
= 12763 12764
+ 854 8
+ 854 1
+ 5 12767
= 12766 12768
all 12769
spec 34 2868 1507
spec 12770 10463 12771
spec 12765 12106 12772
subst 12755 12756 12585 12762 12773
refl 12751
law 12775
subst 12754 12750 12585 12774 12776
+ 12742 1
+ 17 2874
= 12778 12779
spec 9740 2868 9741
spec 12780 12745 12781
subst 12749 12751 12586 12777 12782
* 51 3019
* 17 3019
+ 12784 12785
* 51 12742
* 112 12742
+ 12787 12788
= 12789 1
+ 3019 12785
+ 12742 12788
= 12792 12778
= 12788 1
+ 69 12241
* 112 2873
+ 406 12796
= 12797 1
+ 10463 12241
+ 10441 12796
= 12800 11801
= 12796 1
* 10463 112
spec 11875 112 11876
* 406 127
= 12805 2882
refl 12251
law 12807
subst 12806 69 10463 12007 12808
= 1 12805
spec 12149 112 12150
subst 12810 12251 12241 12811 12808
subst 12802 12251 12803 12809 12812
subst 12802 12803 12106 12804 12813
refl 12799
law 12815
subst 12801 12241 12106 12814 12816
+ 1 12796
= 12797 12818
refl 12795
law 12820
subst 12819 69 10463 12007 12821
subst 12798 12799 12745 12817 12822
* 112 25
+ 406 311
= 12824 12825
spec 10657 5 10658
spec 12826 2868 12827
subst 12794 12795 12745 12823 12828
refl 12791
law 12830
subst 12793 12785 12745 12829 12831
+ 1 12788
= 12789 12833
= 12787 1
+ 218 11912
* 51 2873
+ 2315 12837
= 12838 1
+ 5 11912
+ 17 12837
= 12841 25
spec 56 2868 1507
refl 12840
law 12844
subst 12842 11912 2868 12843 12845
+ 1 12837
= 12838 12847
refl 12836
law 12849
subst 12848 218 5 2373 12850
subst 12839 12840 3019 12846 12851
spec 11219 2868 11225
subst 12835 12836 3019 12852 12853
refl 12786
law 12855
subst 12834 12784 3019 12854 12856
subst 12790 12791 12746 12832 12857
spec 12723 3019 12724
subst 12744 12786 12746 12858 12859
subst 12744 12746 12586 12783 12860
* 4856 2833
* 3022 2793
= 12863 11299
refl 12862
law 12865
subst 12864 2833 3019 3084 12866
* 1 2793
= 12573 12868
refl 12567
law 12870
subst 12869 168 4856 4899 12871
subst 12575 12862 12741 12867 12872
subst 12575 12741 12586 12861 12873
subst 12575 12586 12577 12740 12874
subst 12575 12577 6502 12583 12875
subst 12574 12567 6502 12876 12871
* 8030 1
= 12878 12448
= 1 12570
= 12570 1
* 569 356
* 12882 6502
* 576 618
* 12884 8030
* 1 8030
= 12885 12886
* 576 1
= 12888 4686
spec 66 569 1507
spec 12889 356 12890
refl 12883
law 12892
subst 12887 12882 6502 12891 12893
= 1 12885
* 12884 1
* 576 628
= 12896 12897
* 747 5
* 12899 1
* 747 59
= 12900 12901
all 12902
spec 86 569 1507
spec 12903 356 12904
spec 12898 6502 12905
subst 12895 12883 12568 12906 12893
subst 12881 12883 12390 12894 12907
refl 12568
law 12909
subst 12880 12568 12390 12908 12910
refl 12391
law 12912
subst 12879 12390 12568 12911 12913
subst 12572 6502 12567 12877 12914
* 2793 1
* 7064 12916
* 12573 12888
= 12917 12918
* 7110 59
* 747 1
* 625 12921
= 12920 12922
all 12923
* 5415 59
* 1049 70
= 12925 12926
all 12927
all 12928
spec 412 168 1507
spec 12929 569 12930
spec 12924 2833 12931
spec 12919 12431 12932
subst 12566 12569 12391 12915 12933
refl 12452
law 12935
subst 12565 12452 12391 12934 12936
refl 12446
law 12938
subst 12564 12391 12452 12937 12939
subst 12451 12454 12437 12562 12940
+ 12443 1
= 12444 12942
refl 12442
law 12944
subst 12943 12389 12392 1507 12945
subst 12445 12446 12437 12941 12946
+ 12424 1
* 8031 12948
+ 12443 12540
= 12949 12950
* 12413 8
+ 12414 12546
= 12952 12953
all 12954
spec 74 6503 1507
spec 12955 12432 12956
spec 12951 1 12957
subst 12440 12442 12437 12947 12958
mp 12438 12439 12959
intro 12960
mp 12430 12434 12961
intro 12962
mp 12422 1507 12963
intro 12964
gen 12965
mp 12395 12411 12966
intro 12967
dne 12968
mp 12388 1507 12969
intro 12970
gen 12971
mp 12309 12379 12972
intro 12973
dne 12974
mp 12306 1507 12975
intro 12976
gen 12977
mp 435 1507 12978
intro 12979
dne 12980
intro 12981
intro 12982
intro 12983
intro 12984
gen 12985
gen 12986
gen 12987
gen 12988
mp 458 12296 12989
intro 12990
* 4519 69
= 12992 1
* 112 83
* 112 69
* 127 12995
= 12996 1
* 112 10756
* 146 148
= 1 12999
spec 12642 70 12643
refl 408
law 13002
subst 13000 408 12998 13001 13003
= 12996 2881
= 12995 1
* 17 148
= 1 13007
= 13007 1
= 13007 70
refl 10756
law 13011
subst 13010 70 3053 11861 13012
subst 13009 12239 12102 12260 13013
subst 13008 10756 12102 13014 13012
* 17 64
= 12612 1
* 1 69
= 12621 59
refl 13018
law 13020
subst 13019 69 10463 12007 13021
* 3053 5
spec 11853 5 11854
* 70 5
= 12633 3053
refl 13025
law 13027
subst 13026 70 3053 11861 13028
= 1 12633
spec 11836 5 11866
subst 13030 13025 13016 13031 13028
subst 13017 13025 13023 13029 13032
subst 13017 13023 13018 13024 13033
subst 13017 13018 12102 13022 13034
= 12995 311
refl 83
law 13037
subst 13036 59 64 11829 13038
subst 13006 13016 12102 13035 13039
subst 13006 12102 10756 13015 13040
refl 12994
law 13042
subst 13005 83 10756 13041 13043
subst 12997 12998 408 13004 13044
spec 11135 59 11136
subst 12993 12994 408 13045 13046
gen 13047
gen 13048
gen 13049
gen 13050
mp 413 12991 13051
intro 13052
spec 395 1 1507
mp 302 13054 1507
* 168 1
* 17 11737
s 13057
= 13056 13058
imp 13059 89
all 13060
imp 13061 89
s 59
* 6 13063
= 13064 399
spec 13060 13063 1507
s 64
* 193 13067
* 1 1
* 1 13069
s 13070
= 13068 13071
subst 3984 5 193 1507 3992
* 6 5
s 13074
* 6744 13075
= 13076 1
+ 13069 13070
+ 13069 13078
+ 13069 13079
+ 1 13080
+ 1 13081
+ 1 13082
+ 51 13083
+ 51 13084
* 193 193
* 193 13086
s 13087
* 6 6
* 6 13089
s 13090
= 1 13091
= 13091 1
+ 13084 51
+ 397 398
+ 397 13095
+ 397 13096
+ 5 13097
+ 5 13098
+ 5 13099
+ 51 13100
+ 13101 51
= 13102 1
+ 13083 51
+ 51 13104
+ 13100 51
+ 51 13106
= 13107 289
= 13106 1
+ 51 13082
+ 1 13110
spec 11255 13082 11257
+ 13082 51
+ 1 13113
+ 13099 51
+ 5 13115
= 13116 8
= 13115 1
+ 51 13081
+ 1 13119
spec 11255 13081 11257
+ 13081 51
+ 1 13122
+ 13098 51
+ 5 13124
= 13125 8
= 13124 1
+ 51 13080
+ 1 13128
spec 11255 13080 11257
+ 13080 51
+ 1 13131
+ 13097 51
+ 5 13133
= 13134 8
= 13133 1
+ 51 13079
+ 13069 13137
+ 397 289
+ 397 1
+ 51 13140
= 13139 13141
+ 11737 8
+ 11737 1
+ 5 13144
= 13143 13145
all 13146
spec 34 13069 1507
spec 13147 51 13148
spec 13142 13079 13149
+ 13079 51
+ 13069 13151
+ 13096 51
+ 397 13153
= 13154 13140
= 13153 1
+ 51 13078
+ 13069 13157
spec 13142 13078 13149
+ 13078 51
+ 13069 13160
+ 13095 51
+ 397 13162
= 13163 13140
= 13162 1
+ 51 13070
+ 13069 13166
spec 13142 13070 13149
+ 13070 51
+ 13069 13169
+ 398 51
+ 397 13171
= 13172 13140
+ 398 1
+ 1 398
= 13174 13175
spec 15 13070 1507
spec 13176 51 13177
refl 13170
law 13179
subst 13173 13169 13166 13178 13180
+ 13095 1
+ 397 13174
= 13182 13183
+ 11737 5
+ 13185 1
= 13186 13143
all 13187
spec 23 13069 1507
spec 13188 13070 13189
spec 13184 51 13190
subst 13165 13170 13167 13181 13191
subst 13165 13167 13157 13168 13192
refl 13161
law 13194
subst 13164 13160 13157 13193 13195
+ 13096 1
+ 397 13182
= 13197 13198
spec 13188 13078 13189
spec 13199 51 13200
subst 13156 13161 13158 13196 13201
subst 13156 13158 13137 13159 13202
refl 13152
law 13204
subst 13155 13151 13137 13203 13205
+ 13097 1
+ 397 13197
= 13207 13208
spec 13188 13079 13189
spec 13209 51 13210
subst 13136 13152 13138 13206 13211
subst 13136 13138 13128 13150 13212
refl 13132
law 13214
subst 13135 13131 13128 13213 13215
+ 13098 1
+ 5 13207
= 13217 13218
spec 22 13080 9783
spec 13219 51 13220
subst 13127 13132 13129 13216 13221
subst 13127 13129 13119 13130 13222
refl 13123
law 13224
subst 13126 13122 13119 13223 13225
+ 13099 1
+ 5 13217
= 13227 13228
spec 22 13081 9783
spec 13229 51 13230
subst 13118 13123 13120 13226 13231
subst 13118 13120 13110 13121 13232
refl 13114
law 13234
subst 13117 13113 13110 13233 13235
+ 13100 1
+ 5 13227
= 13237 13238
spec 22 13082 9783
spec 13239 51 13240
subst 13109 13114 13111 13236 13241
subst 13109 13111 13084 13112 13242
refl 13105
law 13244
subst 13108 13104 13084 13243 13245
+ 13101 1
+ 51 13237
= 13247 13248
spec 11784 13083 11785
spec 13249 51 13250
subst 13103 13105 13085 13246 13251
s 13084
= 1 13102
+ 13084 0
s 13255
+ 13101 0
s 13257
= 13258 193
add0 13084
law 13260
refl 13256
law 13262
subst 13259 13255 13084 13261 13263
addS 13084 0
law 13265
subst 13103 13256 13253 13264 13266
refl 13094
law 13268
subst 13254 13094 13253 13267 13269
= 13091 193
= 13090 1
+ 1 13069
+ 1 13273
+ 51 13274
* 289 13275
+ 5 397
+ 5 13277
+ 51 13278
* 2346 13279
= 13280 1
+ 1 13079
+ 13275 13282
+ 5 13096
+ 13279 13284
= 13285 1
+ 13274 13282
+ 51 13287
+ 13278 13284
+ 51 13289
= 13290 289
= 13289 1
+ 13273 13282
+ 1 13293
+ 13277 13284
+ 5 13295
= 13296 8
= 13295 1
+ 13069 13282
+ 1 13299
+ 397 13284
+ 5 13301
= 13302 8
+ 397 8
+ 5 13140
= 13304 13305
spec 13147 1 13148
spec 13306 13079 13307
refl 13300
law 13309
subst 13303 13299 13081 13308 13310
+ 13277 1
= 13312 13305
spec 22 13069 9783
spec 13313 13282 13314
subst 13298 13300 13082 13311 13315
refl 13294
law 13317
subst 13297 13293 13082 13316 13318
+ 13278 1
+ 5 13312
= 13320 13321
spec 22 13273 9783
spec 13322 13282 13323
subst 13292 13294 13083 13319 13324
refl 13288
law 13326
subst 13291 13287 13083 13325 13327
+ 13279 1
+ 51 13320
= 13329 13330
spec 11784 13274 11785
spec 13331 13282 13332
subst 13286 13288 13084 13328 13333
* 51 13275
* 1 13275
+ 13335 13336
* 51 13279
* 5 13279
+ 13338 13339
= 13340 1
+ 13275 13336
+ 13279 13339
= 13343 13329
= 13339 1
* 1 13274
+ 52 13346
* 5 13278
+ 9834 13348
= 13349 1
+ 1 13346
+ 5 13348
= 13352 8
= 13348 1
* 1 13273
+ 13069 13355
* 5 13277
+ 397 13357
= 13358 13140
* 5 8
+ 397 59
= 13360 13361
spec 73 1 9887
spec 13362 13069 13363
refl 13356
law 13365
subst 13359 13355 13078 13364 13366
spec 13362 13273 13363
subst 13354 13356 13079 13367 13368
refl 13351
law 13370
subst 13353 13346 13079 13369 13371
+ 1 13348
= 13349 13373
refl 13347
law 13375
subst 13374 52 1 9895 13376
subst 13350 13351 13282 13372 13377
spec 9902 13274 9903
subst 13345 13347 13282 13378 13379
refl 13342
law 13381
subst 13344 13336 13282 13380 13382
+ 1 13339
= 13340 13384
= 13338 1
* 51 13274
+ 11909 13387
* 51 13278
+ 11909 13389
= 13390 1
+ 51 13387
+ 51 13389
= 13393 289
= 13389 1
* 51 13273
+ 55 13396
* 51 13277
+ 218 13398
= 13399 1
+ 1 13396
+ 5 13398
= 13402 8
= 13398 1
* 51 13069
+ 55 13405
* 51 397
+ 218 13407
= 13408 1
+ 1 13405
+ 5 13407
= 13411 8
spec 56 13069 1507
refl 13410
law 13414
subst 13412 13405 13069 13413 13415
+ 1 13407
= 13408 13417
refl 13406
law 13419
subst 13418 55 1 10371 13420
subst 13409 13410 13273 13416 13421
spec 11223 1 11224
spec 11222 13069 13423
subst 13404 13406 13273 13422 13424
refl 13401
law 13426
subst 13403 13396 13273 13425 13427
+ 1 13398
= 13399 13429
refl 13397
law 13431
subst 13430 55 1 10371 13432
subst 13400 13401 13274 13428 13433
spec 11222 13273 13423
subst 13395 13397 13274 13434 13435
refl 13392
law 13437
subst 13394 13387 13274 13436 13438
+ 1 13389
= 13390 13440
refl 13388
law 13442
subst 13441 11909 51 11924 13443
subst 13391 13392 13275 13439 13444
spec 11931 13274 11932
subst 13386 13388 13275 13445 13446
refl 13337
law 13448
subst 13385 13335 13275 13447 13449
subst 13341 13342 13283 13383 13450
spec 3048 1 3049
spec 3047 13275 13452
subst 13281 13337 13283 13451 13453
subst 13281 13283 13084 13334 13454
* 289 13086
* 2346 13089
= 13457 3045
= 13089 1
* 289 289
* 2346 2346
= 13461 1
+ 289 13273
spec 11783 13273 12346
* 1 289
+ 11929 13465
* 51 2346
* 5 2346
+ 13467 13468
= 13469 1
+ 289 13465
+ 2346 13468
= 13472 11782
= 13468 1
+ 52 13069
+ 9834 397
+ 1 397
= 13476 13477
refl 13475
law 13479
subst 13478 52 1 9895 13480
spec 9902 1 9903
subst 13474 13475 13273 13481 13482
refl 13471
law 13484
subst 13473 13465 13273 13483 13485
+ 1 13468
= 13469 13487
= 13467 1
+ 11909 218
= 13490 1
+ 51 55
+ 51 218
= 13493 289
refl 13492
law 13495
subst 13494 55 1 10371 13496
+ 1 218
= 13490 13498
refl 11930
law 13500
subst 13499 11909 51 11924 13501
subst 13491 13492 289 13497 13502
spec 11931 1 11932
subst 13489 11930 289 13503 13504
refl 13466
law 13506
subst 13488 11929 289 13505 13507
subst 13470 13471 13463 13486 13508
spec 3047 289 13452
subst 13462 13466 13463 13509 13510
subst 13462 13463 13275 13464 13511
* 289 193
* 2346 6
= 13514 3045
refl 13513
law 13516
subst 13515 193 289 12368 13517
* 1 6
= 13089 13519
refl 13086
law 13521
subst 13520 193 289 12368 13522
subst 13459 13513 13460 13518 13523
subst 13459 13460 13275 13512 13524
refl 13456
law 13526
subst 13458 13086 13275 13525 13527
* 1 13089
= 13090 13529
refl 13087
law 13531
subst 13530 193 289 12368 13532
subst 13272 13456 13276 13528 13533
subst 13272 13276 13084 13455 13534
refl 13088
law 13536
subst 13271 13087 13084 13535 13537
subst 13093 13253 13094 13270 13538
subst 13093 13094 13085 13252 13539
subst 13092 13088 13085 13540 13537
+ 51 289
+ 51 13273
* 13542 13543
+ 51 2346
+ 51 13277
* 13545 13546
= 13547 1
+ 1 13282
+ 51 13549
+ 13543 13550
+ 5 13284
+ 51 13552
+ 13546 13553
= 13554 1
+ 13273 13550
+ 51 13556
+ 13277 13553
+ 51 13558
= 13559 289
= 13558 1
+ 13069 13550
+ 1 13562
+ 397 13553
+ 5 13564
= 13565 8
= 13564 1
+ 13069 13549
+ 51 13568
+ 397 13552
+ 51 13570
= 13571 289
= 13570 1
spec 13306 13282 13307
subst 13573 13300 13082 13311 13574
refl 13569
law 13576
subst 13572 13568 13082 13575 13577
spec 13142 13549 13149
subst 13567 13569 13110 13578 13579
refl 13563
law 13581
subst 13566 13562 13110 13580 13582
spec 13313 13550 13314
subst 13561 13563 13111 13583 13584
subst 13561 13111 13084 13112 13585
refl 13557
law 13587
subst 13560 13556 13084 13586 13588
+ 13546 1
+ 51 13312
= 13590 13591
spec 11784 13273 11785
spec 13592 13550 13593
subst 13555 13557 13085 13589 13594
* 51 13543
* 289 13543
+ 13596 13597
* 51 13546
* 2346 13546
+ 13599 13600
= 13601 1
+ 13543 13597
+ 13546 13600
= 13604 13590
= 13600 1
+ 1 13078
+ 13543 13607
+ 5 13095
+ 13546 13609
= 13610 1
+ 13273 13607
+ 51 13612
+ 13277 13609
+ 51 13614
= 13615 289
= 13614 1
+ 13069 13607
+ 1 13618
+ 397 13609
+ 5 13620
= 13621 8
spec 13306 13078 13307
refl 13619
law 13624
subst 13622 13618 13282 13623 13625
spec 13313 13607 13314
subst 13617 13619 13549 13626 13627
refl 13613
law 13629
subst 13616 13612 13549 13628 13630
spec 13592 13607 13593
subst 13611 13613 13550 13631 13632
* 1 13543
+ 13596 13634
* 5 13546
+ 13599 13636
= 13637 1
+ 13543 13634
+ 13546 13636
= 13640 13590
= 13636 1
+ 52 13355
+ 9834 13357
= 13644 1
+ 1 13355
+ 5 13357
= 13647 8
refl 13646
law 13649
subst 13648 13355 13078 13364 13650
+ 1 13357
= 13644 13652
refl 13643
law 13654
subst 13653 52 1 9895 13655
subst 13645 13646 13607 13651 13656
spec 9902 13273 9903
subst 13642 13643 13607 13657 13658
refl 13639
law 13660
subst 13641 13634 13607 13659 13661
+ 1 13636
= 13637 13663
= 13599 1
+ 11909 13396
+ 11909 13398
= 13667 1
+ 51 13396
+ 51 13398
= 13670 289
refl 13669
law 13672
subst 13671 13396 13273 13425 13673
= 13667 13429
refl 13666
law 13676
subst 13675 11909 51 11924 13677
subst 13668 13669 13543 13674 13678
spec 11931 13273 11932
subst 13665 13666 13543 13679 13680
refl 13635
law 13682
subst 13664 13596 13543 13681 13683
subst 13638 13639 13608 13662 13684
spec 3047 13543 13452
subst 13606 13635 13608 13685 13686
subst 13606 13608 13550 13633 13687
refl 13603
law 13689
subst 13605 13597 13550 13688 13690
+ 1 13600
= 13601 13692
refl 13598
law 13694
subst 13693 13596 13543 13681 13695
subst 13602 13603 13551 13691 13696
* 13545 1
+ 55 3045
= 13698 13699
spec 3048 289 3049
spec 13700 13543 13701
subst 13548 13598 13551 13697 13702
subst 13548 13551 13085 13595 13703
* 193 1
s 13705
* 13542 13706
* 13545 13075
= 13708 13698
= 13075 1
+ 13273 51
+ 13277 51
= 13712 1
+ 51 13069
+ 1 13714
spec 11255 13069 11257
+ 13069 51
+ 1 13717
+ 397 51
+ 5 13719
= 13720 8
= 13140 13477
spec 15 13069 1507
spec 13722 51 13723
refl 13718
law 13725
subst 13721 13717 13714 13724 13726
spec 13313 51 13314
subst 13713 13718 13715 13727 13728
subst 13713 13715 13543 13716 13729
s 13273
= 1 13712
+ 13273 0
s 13733
+ 13277 0
s 13735
= 13736 193
add0 13273
law 13738
refl 13734
law 13740
subst 13737 13733 13273 13739 13741
addS 13273 0
law 13743
subst 13713 13734 13731 13742 13744
refl 13711
law 13746
subst 13732 13711 13731 13745 13747
= 13075 193
= 13074 1
* 289 1
* 2346 5
= 13752 1
+ 55 13069
+ 218 397
= 13755 13477
refl 13754
law 13757
subst 13756 55 1 10371 13758
spec 3047 1 13452
subst 13753 13754 13273 13759 13760
= 13074 64
refl 13705
law 13763
subst 13762 193 289 12368 13764
subst 13750 13751 13273 13761 13765
refl 13706
law 13767
subst 13749 13705 13273 13766 13768
subst 13710 13731 13711 13748 13769
subst 13710 13711 13543 13730 13770
refl 13707
law 13772
subst 13709 13706 13543 13771 13773
* 1 13075
= 13076 13775
s 193
= 6744 1
+ 289 51
+ 2346 51
= 13780 1
+ 51 2879
+ 51 2349
= 13783 289
refl 13782
law 13785
subst 13784 2879 289 12351 13786
spec 11783 51 12346
subst 13781 13782 13542 13787 13788
s 289
= 1 13780
+ 289 0
s 13792
+ 2346 0
s 13794
= 13795 193
add0 289
law 13797
refl 13793
law 13799
subst 13796 13792 289 13798 13800
addS 289 0
law 13802
subst 13781 13793 13790 13801 13803
refl 13779
law 13805
subst 13791 13779 13790 13804 13806
= 6744 193
refl 13777
law 13809
subst 13808 193 289 12368 13810
subst 13778 13790 13779 13807 13811
subst 13778 13779 13542 13789 13812
* 13777 13706
refl 13814
law 13815
subst 13776 13777 13542 13813 13816
subst 13077 13707 13544 13774 13817
subst 13077 13544 13085 13704 13818
subst 13077 13085 13088 13541 13819
subst 13072 193 5 13073 13820
mp 13065 13066 13821
intro 13822
mp 13062 1507 13823
intro 13824
gen 13825
mp 196 13055 13826
intro 13827
dne 13828
intro 13829
gen 13830
mp 405 13053 13831
intro 13832
spec 198 1 1507
mp 302 3897 1507
mp 1517 13835 3904
intro 13836
mp 192 13834 13837
intro 13838
gen 13839
mp 396 13833 13840
intro 13841
imp 383 89
all 13843
= 8420 17
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 673 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
* 193 5
spec 373 13855 1507
spec 13854 17 13856
imp 681 89
all 13858
imp 13859 89
spec 13858 1 1507
imp 8427 681
* 438 1
+ 13863 5
= 13864 569
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
imp 6238 13869
imp 13870 89
imp 13871 6247
all 13872
= 376 576
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
imp 242 13878
imp 13879 89
= 576 244
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 242 13885
imp 13886 89
imp 13880 13887
all 13888
all 13889
spec 387 112 1507
spec 13890 17 13891
spec 13873 5 13892
spec 13862 1 13893
mp 383 13894 1507
mp 251 13861 13895
intro 13896
mp 13860 1507 13897
intro 13898
gen 13899
mp 13844 13857 13900
intro 13901
dne 13902
gen 13903
gen 13904
gen 13905
mp 394 13842 13906
intro 13907
mp 382 1507 8566
intro 13909
dne 13910
mp 242 1507 13911
mp 380 1507 1507
intro 13913
intro 13914
mp 382 1507 13915
intro 13916
dne 13917
spec 521 1 1507
= 252 1
= 1 8579
subst 13921 376 127 1507 8590
subst 13920 376 244 8591 13922
mp 245 13919 13923
intro 13924
mp 523 1507 13925
intro 13926
gen 13927
mp 379 13918 13928
intro 13929
dne 13930
mp 248 13912 13931
intro 13932
intro 13933
gen 13934
gen 13935
gen 13936
gen 13937
mp 388 13908 13938
intro 13939
= 362 168
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
imp 360 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 372 13950
all 13951
= 7 168
imp 13953 89
all 13954
imp 13955 89
+ 13056 5
= 13957 0
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
imp 13956 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
ind 372
+ 58 0
= 13969 0
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 293 13974
imp 13975 89
spec 13965 0 1507
mp 293 1507 12311
* 193 0
+ 13979 0
= 13980 0
spec 13971 0 1507
* 6 0
+ 13983 0
= 13984 1
mul0 193
law 13986
add0 13979
law 13988
subst 13985 13979 0 13987 13989
mp 13981 13982 13990
intro 13991
mp 13973 13978 13992
intro 13993
mp 13976 13977 13994
intro 13995
mp 13967 13968 13996
+ 628 5
= 13998 356
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 11414 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
mp 366 1507 1507
intro 14009
intro 14010
mp 368 1507 14011
intro 14012
dne 14013
+ 8627 5
= 14015 618
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 11501 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
= 6 356
imp 14026 89
= 1933 618
imp 14028 89
all 14029
imp 14030 89
+ 628 168
= 14032 356
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 14031 14037
imp 14038 89
spec 14023 6 1507
imp 2342 89
= 1970 5
imp 14042 89
all 14043
imp 14044 89
imp 14041 14045
imp 1550 14046
spec 210 6 1507
spec 14047 356 14048
mp 7766 14049 1507
mp 14027 14050 1507
mp 14031 1507 14051
+ 361 6
= 14053 168
spec 14034 1 1507
+ 625 168
= 14056 1
s 362
s 8612
= 14059 193
refl 14058
law 14061
subst 14060 362 17 1507 14062
addS 361 5
law 14064
subst 14057 14058 168 14063 14065
mp 14054 14055 14066
intro 14067
mp 14036 14052 14068
intro 14069
mp 14039 14040 14070
intro 14071
mp 14025 1507 14072
intro 14073
+ 628 0
= 14075 356
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 9359 14080
imp 14081 89
spec 14023 0 1507
spec 293 112 1507
mp 9359 1507 14084
* 356 193
+ 14086 0
= 14087 168
spec 14077 193 1507
+ 9048 0
= 14090 1
+ 361 356
= 8894 1
+ 64 1
+ 64 168
= 14094 14095
= 1 618
= 1 168
refl 6
law 14099
subst 14098 6 356 1507 14100
refl 356
law 14102
subst 14097 356 6 14101 14103
+ 58 6
refl 14105
law 14106
subst 14096 6 356 14104 14107
subst 14093 14053 168 14066 14108
mulS 356 1
law 14110
add0 14086
law 14112
subst 14091 14086 14092 14111 14113
subst 14091 14092 168 14109 14114
mp 14088 14089 14115
intro 14116
mp 14079 14085 14117
intro 14118
mp 14082 14083 14119
intro 14120
mp 14025 1507 14121
intro 14122
mp 14027 14074 14123
intro 14124
dne 14125
mp 14025 1507 14126
intro 14127
gen 14128
mp 365 14014 14129
intro 14130
dne 14131
intro 14132
mp 368 1507 8785
intro 14134
dne 14135
mp 360 14133 14136
mp 14008 1507 14137
intro 14138
gen 14139
mp 371 1507 14140
intro 14141
dne 14142
intro 14143
gen 14144
mp 13952 13997 14145
gen 14146
mp 374 13940 14147
intro 14148
= 8 356
imp 14150 89
all 14151
imp 14152 89
imp 14153 341
imp 302 14154
all 14155
imp 14156 345
imp 14157 89
imp 14158 89
imp 302 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 353 14164
all 14165
imp 1365 341
imp 302 14167
all 14168
imp 14169 200
imp 14170 89
imp 14171 89
imp 302 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
ind 353
= 59 168
imp 14179 89
all 14180
imp 14181 89
imp 1365 14182
imp 302 14183
all 14184
imp 102 89
imp 14185 14186
imp 14187 89
imp 14188 89
imp 293 14189
imp 14190 89
spec 14175 193 1507
= 289 0
imp 14193 89
all 14194
imp 14195 89
spec 181 0 1507
spec 2482 1 2483
spec 2481 0 14198
mp 302 14199 1507
mp 1365 14200 1507
mp 14196 14197 14201
intro 14202
dne 14203
intro 14204
intro 14205
gen 14206
mp 14185 1507 14207
mp 102 14208 8402
intro 14209
mp 14188 13978 14210
intro 14211
mp 14191 14192 14212
intro 14213
mp 14177 14178 14214
= 8 618
imp 14216 89
all 14217
imp 14218 89
imp 14219 341
imp 302 14220
all 14221
imp 692 89
imp 14222 14223
imp 14224 89
imp 14225 89
imp 302 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
* 5 168
= 289 14232
imp 14233 89
all 14234
imp 14235 89
* 17 356
= 59 14237
imp 14238 89
all 14239
imp 14240 89
imp 14153 14241
imp 302 14242
all 14243
= 113 14232
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 14244 14249
imp 14250 89
imp 14251 89
imp 14236 14252
imp 14253 89
spec 14229 13519 1507
= 289 168
imp 14256 89
all 14257
imp 14258 89
spec 308 6 3994
mp 302 14260 1507
spec 293 5 1507
mp 14259 14261 14262
mp 14236 1507 14263
imp 14098 89
= 70 112
imp 14266 89
all 14267
imp 14268 89
= 70 148
imp 14270 89
all 14271
imp 14272 89
imp 14269 14273
spec 322 1 1507
spec 321 5 14275
spec 14274 168 14276
imp 421 473
imp 302 14278
spec 14279 1 1507
mp 302 14280 1507
spec 324 17 11620
spec 209 168 9143
mp 14153 14283 1507
mp 14265 14284 1507
mp 360 14282 14285
mp 337 14281 14286
mp 341 14277 14287
mp 14241 1507 14288
intro 14289
= 64 14232
spec 14239 5 1507
= 3053 14237
subst 1906 1 168 1507 1918
* 1 356
= 361 14295
spec 66 168 1507
spec 14296 5 14297
subst 14293 168 1 14294 14298
mp 14291 14292 14299
intro 14300
mp 14241 1507 14301
intro 14302
mp 14265 14290 14303
intro 14304
dne 14305
intro 14306
intro 14307
gen 14308
mp 14244 1507 14309
= 8 14232
imp 14311 89
all 14312
imp 14313 89
spec 6015 1 6016
spec 3591 13519 14315
mp 121 14316 1507
spec 332 1 1507
spec 331 6 14318
mp 14259 14319 14262
mp 14314 14317 14320
mp 14248 14310 14321
intro 14322
mp 14251 14264 14323
intro 14324
mp 14254 14255 14325
intro 14326
intro 14327
mp 121 1507 1507
intro 14329
intro 14330
mp 346 1507 14331
intro 14332
dne 14333
mp 121 14328 14334
intro 14335
mp 344 1507 1507
intro 14337
intro 14338
mp 346 1507 14339
intro 14340
dne 14341
mp 344 14336 14342
intro 14343
mp 347 1507 1507
intro 14345
intro 14346
mp 349 1507 14347
intro 14348
dne 14349
mp 347 14344 14350
intro 14351
mp 349 1507 7728
intro 14353
dne 14354
mp 302 14352 14355
intro 14356
mp 350 14357 1507
mp 14231 1507 14358
intro 14359
gen 14360
mp 352 1507 14361
intro 14362
dne 14363
intro 14364
gen 14365
mp 14166 14215 14366
gen 14367
mp 355 14149 14368
intro 14369
+ 9837 1
= 14371 69
imp 14372 89
all 14373
imp 14374 89
= 25 9837
imp 14376 89
all 14377
imp 14378 89
= 113 10644
imp 14380 89
all 14381
imp 14382 89
+ 10644 1
= 14384 5
imp 14385 89
all 14386
imp 14387 89
imp 14388 121
imp 14383 14389
spec 3592 9834 3593
spec 14390 59 14391
= 5 9834
spec 9150 9834 9151
= 1 9837
refl 9834
law 14396
subst 14395 9834 5 4598 14397
mp 14393 14394 14398
mp 14379 14392 14399
= 14384 148
imp 14401 89
all 14402
imp 14403 89
imp 302 14404
imp 11436 14405
= 147 2420
imp 14407 89
all 14408
imp 14409 89
imp 108 14410
imp 9351 14411
all 14412
= 1273 112
imp 14414 89
all 14415
imp 14416 89
= 2385 148
imp 14418 89
all 14419
imp 14420 89
imp 108 14421
imp 14417 14422
all 14423
all 14424
spec 157 5 1507
spec 14425 5 14426
spec 14413 51 14427
spec 14406 1 14428
mp 2427 14429 2494
mp 302 14430 1507
mp 14375 14400 14431
intro 14432
gen 14433
gen 14434
mp 333 14370 14435
intro 14436
+ 2353 1
= 14438 2349
imp 14439 89
all 14440
imp 14441 89
= 4932 18
imp 14443 89
all 14444
imp 14445 89
imp 14446 3589
all 14447
spec 166 5 1507
spec 14448 1 14449
spec 164 51 14450
= 169 2349
imp 14452 89
all 14453
imp 14454 89
= 14438 168
imp 14456 89
all 14457
imp 14458 89
+ 3056 1
= 14460 356
imp 14461 89
all 14462
imp 14463 89
= 14460 5
imp 14465 89
all 14466
imp 14467 89
imp 1550 14468
imp 14464 14469
+ 3061 1
= 14471 17
imp 14472 89
all 14473
imp 14474 89
= 14471 5
imp 14476 89
all 14477
imp 14478 89
imp 108 14479
imp 14475 14480
all 14481
spec 125 2349 1507
spec 14482 6 14483
spec 14470 2879 14484
= 2349 6
imp 2355 14468
spec 110 2349 1507
spec 14487 6 14488
subst 14098 6 2346 2380 14100
subst 2355 2346 6 14490 2352
mp 14486 14489 14491
mp 14459 14485 14492
= 7 2349
imp 14494 89
all 14495
imp 14496 89
= 722 168
imp 14498 89
all 14499
imp 14500 89
imp 186 1550
imp 14501 14502
spec 2311 193 2312
spec 14503 2879 14504
mp 173 14505 1507
= 193 2879
imp 12349 186
spec 110 193 1507
spec 14508 2879 14509
subst 12352 2879 289 12351 12366
subst 12349 289 2879 14511 12368
mp 14507 14510 14512
mp 14497 14506 14513
mp 14455 14493 14514
mp 14442 14451 14515
intro 14516
gen 14517
gen 14518
mp 326 14437 14519
intro 14520
= 2881 406
imp 14522 89
all 14523
imp 14524 89
* 112 64
= 14526 69
spec 14523 64 1507
* 127 10463
= 14529 1
* 311 5
* 2420 17
= 14532 3053
refl 14531
law 14534
subst 14533 311 17 1507 14535
= 1 14532
spec 4801 5 4807
subst 14537 14531 14526 14538 14535
subst 14530 14531 69 14536 14539
mp 14527 14528 14540
intro 14541
mp 14525 1507 14542
intro 14543
gen 14544
mp 314 1507 14545
intro 14546
dne 14547
intro 14548
gen 14549
gen 14550
gen 14551
mp 323 14521 14552
intro 14553
+ 11909 1
= 14555 69
imp 14556 89
all 14557
imp 14558 89
= 289 11909
imp 14560 89
all 14561
imp 14562 89
= 14555 5
imp 14564 89
all 14565
imp 14566 89
imp 14567 302
imp 14563 14568
spec 2482 11909 2483
spec 14569 59 14570
= 51 11909
= 51 1
imp 14573 302
spec 110 51 1507
spec 14574 11909 14575
= 1 11909
refl 11909
law 14578
subst 14577 11909 51 11924 14579
mp 14572 14576 14580
mp 14563 14571 14581
= 14555 148
imp 14583 89
all 14584
imp 14585 89
imp 302 14586
imp 550 14587
= 9370 2420
imp 14589 89
all 14590
imp 14591 89
imp 108 14592
imp 417 14593
all 14594
spec 9385 5 9386
spec 14595 51 14596
spec 14588 1 14597
mp 298 14598 1507
mp 302 14599 1507
mp 14559 14582 14600
intro 14601
intro 14602
gen 14603
gen 14604
mp 310 14554 14605
intro 14606
imp 97 293
spec 175 0 1507
spec 14608 1 14609
mp 97 14610 3567
gen 14611
mp 294 14607 14612
intro 14613
= 51 225
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 223 14619
imp 14620 89
= 51 244
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 242 14626
imp 14627 89
s 935
+ 14629 1
= 14630 258
imp 14631 89
all 14632
imp 14633 89
+ 263 935
= 51 14635
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 14634 14640
imp 14641 89
imp 14628 14642
imp 236 14643
all 14644
all 14645
imp 14621 89
imp 14646 14647
imp 14648 89
imp 14649 89
imp 14621 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
spec 285 51 1507
s 11909
= 217 14657
imp 14658 89
all 14659
imp 14660 89
* 1 14657
+ 14662 51
= 51 14663
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
imp 14661 14668
imp 14669 89
* 168 51
s 14671
= 7 14672
imp 14673 89
all 14674
imp 14675 89
* 1 14672
+ 14677 5
= 51 14678
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
imp 14676 14683
imp 14684 89
+ 2891 1
* 256 51
s 14687
= 14686 14688
imp 14689 89
all 14690
imp 14691 89
* 1 14688
+ 14693 2868
= 51 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14692 14699
imp 14700 89
imp 14685 14701
imp 236 14702
all 14703
all 14704
imp 14670 89
imp 14705 14706
imp 14707 89
imp 14708 89
imp 14670 14709
imp 14710 89
spec 14653 51 1507
+ 216 0
= 14713 14657
spec 14659 0 1507
= 14713 1
+ 51 51
= 1 14657
= 14657 1
= 1 14717
= 14717 1
+ 51 0
s 14722
= 14723 193
add0 51
law 14725
refl 14723
law 14727
subst 14724 14722 51 14726 14728
addS 51 0
law 14730
subst 14721 14723 216 14729 14731
refl 14717
law 14733
subst 14720 14717 216 14732 14734
= 14657 193
refl 14657
law 14737
subst 14736 11909 51 11924 14738
subst 14719 216 14717 14735 14739
subst 14718 14657 14717 14740 14738
+ 14717 0
add0 14717
law 14743
= 14713 12354
refl 14713
law 14746
subst 14745 216 14717 14735 14747
subst 14716 14742 14717 14744 14748
subst 14716 14717 14657 14741 14749
mp 14714 14715 14750
intro 14751
mp 14661 1507 14752
* 0 14657
+ 14754 51
= 51 14755
spec 14665 0 1507
= 1 14755
= 14755 1
+ 0 51
spec 3 51 1507
= 14755 2879
= 14754 1
* 0 14717
spec 49 14717 1507
= 14754 48
refl 14754
law 14767
subst 14766 14657 14717 14740 14768
subst 14763 14764 0 14765 14769
refl 14755
law 14771
subst 14762 14754 0 14770 14772
subst 14759 14760 51 14761 14773
subst 14758 14755 51 14774 14772
mp 14756 14757 14775
intro 14776
mp 14667 14753 14777
intro 14778
mp 14670 1507 14779
mp 14705 1507 7817
mp 14670 14781 14779
intro 14782
mp 14708 14780 14783
intro 14784
mp 14711 14712 14785
intro 14786
mp 14655 14656 14787
intro 14788
gen 14789
mp 288 14614 14790
intro 14791
spec 2311 1 2312
spec 11391 5 14793
spec 6725 1 6726
mp 108 14795 1507
mp 187 14796 1507
mp 186 14794 14797
mp 204 14798 1507
mp 7799 7800 14799
intro 14800
dne 14801
intro 14802
intro 14803
gen 14804
gen 14805
mp 215 14792 14806
intro 14807
mp 192 13834 1507
spec 1396 1 1507
+ 618 5
= 14811 1
= 1 133
refl 135
law 14814
subst 14813 135 17 1507 14815
subst 5315 17 135 14816 5323
= 14811 128
+ 51 4883
+ 112 193
+ 127 6
= 1 14821
= 14821 1
+ 127 2346
= 14824 1
+ 51 4931
= 14826 289
spec 3058 1 3059
refl 4911
law 14829
subst 14827 113 4883 14828 14830
+ 127 289
+ 51 128
= 14832 14833
spec 10230 51 10231
spec 14834 1 14835
subst 14825 4911 14819 14831 14836
= 14821 128
refl 14820
law 14839
subst 14838 193 289 12368 14840
subst 14823 4910 14819 14837 14841
subst 14822 14820 14819 14842 14840
+ 3022 1
+ 3024 5
= 14845 1
+ 3024 1
= 14847 14833
spec 11784 112 11785
spec 14848 1 14849
subst 14846 4911 14819 14831 14850
= 14811 13
refl 722
law 14853
subst 14852 356 3022 3080 14854
subst 14812 14844 14819 14851 14855
subst 14812 14819 14820 14843 14856
subst 14818 193 5 13073 14857
subst 14812 135 17 14817 14858
mp 1382 14810 14859
intro 14860
mp 1398 1507 14861
intro 14862
gen 14863
mp 196 14809 14864
intro 14865
dne 14866
mp 1385 1507 14867
intro 14868
= 112 113
subst 14870 0 1 3904 4635
subst 5885 25 5 1507 14871
mp 37 1507 14872
intro 14873
dne 14874
mp 1385 1507 14875
intro 14876
mp 192 14869 14877
intro 14878
dne 14879
mp 1385 1507 14880
intro 14881
gen 14882
mp 107 1507 14883
intro 14884
dne 14885
intro 14886
intro 14887
gen 14888
gen 14889
mp 211 14808 14890
intro 14891
imp 186 89
= 8 168
imp 14894 89
all 14895
imp 14896 89
imp 14893 14897
all 14898
imp 206 14899
all 14900
imp 97 89
imp 14902 1365
all 14903
ind 206
mp 97 1507 3567
intro 14906
dne 14907
intro 14908
gen 14909
mp 14904 14905 14910
= 25 356
imp 14912 89
all 14913
imp 14914 89
spec 175 1 1507
spec 174 17 14916
imp 14223 421
spec 14918 1 1507
= 619 6
imp 14920 89
all 14921
imp 14922 89
imp 692 14923
spec 175 17 1507
spec 14924 1 14925
mp 121 14926 1507
subst 1381 193 5 13073 14927
mp 1385 1507 14928
intro 14929
mp 345 14919 14930
mp 337 14917 14931
subst 14219 193 5 13073 14932
mp 14915 1507 14933
intro 14934
gen 14935
mp 196 14809 14936
intro 14937
dne 14938
mp 14897 1507 14939
intro 14940
spec 97 6 1507
subst 14153 0 1 3904 14942
mp 14897 1507 14943
intro 14944
mp 192 14941 14945
intro 14946
dne 14947
intro 14948
gen 14949
intro 14950
gen 14951
mp 14901 14911 14952
mp 207 14892 14953
intro 14954
= 193 0
imp 14956 89
= 6 193
imp 14958 89
all 14959
imp 14960 89
imp 14957 14961
imp 198 14962
all 14963
= 0 0
imp 14965 89
= 0 193
imp 14967 89
all 14968
imp 14969 89
imp 14966 14970
ind 198
mp 14965 1507 1526
intro 14973
dne 14974
intro 14975
mp 14971 14972 14976
= 193 193
spec 14959 1 1507
refl 193
law 14980
mp 14978 14979 14981
intro 14982
intro 14983
intro 14984
gen 14985
mp 14964 14977 14986
mp 199 14955 14987
intro 14988
mp 186 14794 1507
spec 110 1 1507
spec 109 5 14991
subst 3984 5 1 1507 3992
mp 1906 14992 14993
mp 204 14990 14994
mp 7799 7800 14995
intro 14996
intro 14997
gen 14998
gen 14999
mp 190 14989 15000
intro 15001
nz 1
law 15003
+ 5 193
= 15005 2356
+ 1 6
= 15007 12354
= 6 0
imp 15008 15009
+ 1 168
= 15011 13
= 168 5
imp 15012 15013
all 15014
spec 46 193 1507
spec 15015 0 15016
spec 15010 5 15017
+ 17 6
= 15019 1
= 1 2358
refl 2356
law 15022
subst 15021 2356 5 2362 15023
subst 12325 5 2356 15024 1507
+ 17 2346
= 15026 1
+ 17 289
= 15028 12334
spec 10074 51 10075
spec 15029 1 15030
subst 15027 11254 12322 12332 15031
= 15019 25
refl 15005
law 15034
subst 15033 193 289 12368 15035
subst 15020 11253 12322 15032 15036
subst 15020 12322 7 12344 15037
subst 15020 7 2356 15025 15038
mp 15006 15018 15039
mp 14956 15004 15040
mp 89 1507 15041
intro 15042
gen 15043
mp 179 1507 15044
intro 15045
dne 15046
intro 15047
gen 15048
mp 182 15002 15049
intro 15050
spec 14499 1 1507
+ 356 5
= 15053 193
= 1 135
refl 25
law 15056
subst 15055 25 5 1507 15057
subst 3984 5 25 15058 3992
= 15053 1
+ 51 42
s 25
s 135
= 1 15063
= 15063 1
+ 42 51
+ 5 112
+ 15067 51
= 15068 1
+ 1 4856
spec 11255 17 11257
+ 1 2353
+ 5 3056
= 15073 8
refl 15072
law 15075
subst 15074 2353 4856 4886 15076
+ 15067 1
= 15078 10072
spec 22 17 9783
spec 15079 51 15080
subst 15069 15072 15070 15077 15081
subst 15069 15070 15061 15071 15082
s 42
= 1 15068
+ 42 0
s 15086
+ 15067 0
s 15088
= 15089 193
add0 42
law 15091
refl 15087
law 15093
subst 15090 15086 42 15092 15094
addS 42 0
law 15096
subst 15069 15087 15084 15095 15097
refl 15066
law 15099
subst 15085 15066 15084 15098 15100
= 15063 193
spec 4884 1 4885
refl 15062
law 15104
subst 15102 25 42 15103 15105
subst 15065 15084 15066 15101 15106
subst 15065 15066 15061 15083 15107
subst 15064 15062 15061 15108 15105
+ 3022 5
= 15110 1
+ 51 135
= 15112 289
refl 12334
law 15114
subst 15113 25 42 15103 15115
= 14844 4911
spec 11784 17 11785
spec 15117 1 15118
subst 15111 12334 15061 15116 15119
= 15053 13
refl 169
law 15122
subst 15121 168 4856 4899 15123
subst 15060 12333 15061 15120 15124
subst 15060 15061 15062 15109 15125
subst 15054 25 5 15059 15126
mp 170 15052 15127
intro 15128
mp 14501 1507 15129
intro 15130
gen 15131
mp 107 1507 15132
intro 15133
dne 15134
intro 15135
gen 15136
gen 15137
mp 176 15051 15138
intro 15139
spec 130 1 1507
+ 113 5
= 15142 18
= 4932 113
= 4931 112
imp 15144 15145
= 7276 8
= 7275 5
imp 15147 15148
all 15149
spec 40 113 1507
spec 15150 17 15151
spec 15146 5 15152
+ 4931 17
= 15154 1
+ 1 15067
+ 133 5
= 1 15157
= 15157 1
+ 4851 5
= 15160 1
+ 5 4883
spec 32 112 10090
+ 17 4931
= 15164 25
refl 10072
law 15166
subst 15165 113 4883 14828 15167
+ 4851 1
+ 17 128
= 15169 15170
spec 9740 112 9741
spec 15171 1 15172
subst 15161 10072 15162 15168 15173
subst 15161 15162 15156 15163 15174
= 15157 13
spec 3058 5 3059
refl 159
law 15178
subst 15176 135 15067 15177 15179
subst 15159 15078 15156 15175 15180
subst 15158 159 15156 15181 15179
+ 4883 5
+ 5 127
+ 15184 17
= 15185 1
+ 1 135
+ 5 133
= 15188 8
refl 15187
law 15190
subst 15189 135 15067 15177 15191
+ 15184 1
= 15193 4914
spec 22 112 9783
spec 15194 5 15195
subst 15186 15187 15156 15192 15196
= 15154 42
refl 15142
law 15199
subst 15198 113 4883 14828 15200
subst 15155 15183 15156 15197 15201
subst 15155 15156 159 15182 15202
subst 15155 159 18 1507 15203
mp 15143 15153 15204
mp 114 15141 15205
intro 15206
mp 132 1507 15207
intro 15208
gen 15209
mp 162 1507 15210
intro 15211
dne 15212
intro 15213
gen 15214
gen 15215
gen 15216
mp 167 15140 15217
intro 15218
= 2963 146
imp 15220 89
all 15221
imp 15222 89
= 2975 1156
imp 15224 89
all 15225
imp 15226 89
+ 2868 2881
+ 1156 15228
= 15229 146
spec 15225 15228 1507
+ 2873 64
+ 2819 15232
= 15233 1076
= 1 9627
refl 532
law 15236
subst 15235 532 127 1507 15237
subst 8581 127 532 15238 8583
* 9627 5
+ 2873 15240
+ 2819 15241
* 9627 1
= 15242 15243
= 1 4931
refl 113
law 15246
subst 15245 113 17 1507 15247
subst 5315 17 113 15248 5323
= 15242 1
+ 2868 854
+ 2503 15251
+ 64 15252
* 532 113
* 9627 4931
= 1 15255
= 15255 1
+ 5 252
* 15258 4883
+ 17 569
* 15260 15184
= 15261 1
+ 64 2868
+ 2503 854
+ 15263 15264
+ 10463 2873
+ 971 6181
+ 15266 15267
= 15268 1
+ 2868 15264
+ 64 15270
+ 2873 15267
+ 10463 15272
= 15273 10481
+ 2873 9710
+ 971 2874
= 15275 15276
spec 12770 2503 12771
spec 15277 854 15278
refl 15271
law 15280
subst 15274 15270 15252 15279 15281
+ 15266 1
+ 10463 2874
= 15283 15284
spec 10591 2868 10592
spec 15285 15264 15286
subst 15269 15271 15253 15282 15287
* 5 4883
* 252 4883
+ 15289 15290
* 17 15184
* 569 15184
+ 15292 15293
= 15294 1
+ 15263 15290
+ 15266 15293
= 15297 15283
= 15293 1
+ 2502 1156
+ 2428 2819
= 15301 1
+ 2503 1156
+ 971 2819
= 15304 9710
spec 10301 112 10302
refl 15303
law 15307
subst 15305 1156 854 15306 15308
+ 1 2819
= 15301 15310
refl 15300
law 15312
subst 15311 2502 2503 10303 15313
subst 15302 15303 15264 15309 15314
* 569 8
+ 2428 10300
= 15316 15317
* 576 8
+ 2436 12888
= 15319 15320
all 15321
spec 74 252 1507
spec 15322 1 15323
spec 15318 112 15324
subst 15299 15300 15264 15315 15325
refl 15296
law 15327
subst 15298 15290 15264 15326 15328
+ 1 15293
= 15294 15330
= 15292 1
+ 59 2868
+ 69 2873
= 15334 2875
refl 15333
law 15336
subst 15335 59 64 11829 15337
spec 9851 1 9852
spec 72 112 15339
subst 15332 15333 15263 15338 15340
refl 15291
law 15342
subst 15331 15289 15263 15341 15343
subst 15295 15296 15265 15329 15344
* 15260 1
+ 70 10300
= 15346 15347
* 135 1
+ 311 59
= 15349 15350
all 15351
spec 80 5 1507
spec 15352 252 15353
spec 15348 4883 15354
subst 15262 15291 15265 15345 15355
subst 15262 15265 15253 15288 15356
* 15258 113
* 15260 4931
= 15359 15346
refl 15358
law 15361
subst 15360 113 4883 14828 15362
* 1 4931
= 15255 15364
spec 9943 5 9944
refl 15254
law 15367
subst 15365 532 15258 15366 15368
subst 15257 15358 15259 15363 15369
subst 15257 15259 15253 15357 15370
subst 15256 15254 15253 15371 15368
+ 2503 2868
+ 64 15373
+ 854 15374
+ 971 2873
+ 10463 15376
+ 6181 15377
= 15378 1
+ 854 15373
+ 64 15380
+ 6181 15376
+ 10463 15382
= 15383 10481
= 15382 1
+ 854 2868
+ 2503 15386
+ 6181 2873
+ 971 15388
= 15389 9710
+ 6181 1
+ 1 6181
= 15391 15392
spec 15 854 1507
spec 15393 2868 15394
refl 15387
law 15396
subst 15390 15386 15251 15395 15397
+ 6181 9710
+ 971 15391
= 15399 15400
+ 6208 8
+ 6208 1
+ 5 15403
= 15402 15404
all 15405
spec 34 854 1507
spec 15406 2503 15407
spec 15401 2868 15408
subst 15385 15387 15252 15398 15409
refl 15381
law 15411
subst 15384 15380 15252 15410 15412
+ 6181 10481
+ 10463 15391
= 15414 15415
spec 15406 64 15407
spec 15416 15373 15417
subst 15379 15381 15253 15413 15418
* 532 1
+ 2868 15420
+ 854 15421
+ 6181 15241
= 15423 15391
= 15241 1
+ 64 2503
+ 2868 15426
+ 10463 971
+ 2873 15428
= 15429 1
+ 2868 2503
+ 64 15431
+ 2873 971
+ 10463 15433
= 15434 10481
spec 2876 2503 2877
refl 15432
law 15437
subst 15435 15431 15373 15436 15438
+ 2873 10481
= 15440 15284
spec 12770 64 12771
spec 15441 2503 15442
subst 15430 15432 15374 15439 15443
= 15241 2874
= 15240 1
* 15258 1
* 15260 5
= 15448 1
+ 59 2502
+ 69 2428
= 15451 1
+ 64 2502
+ 10463 2428
= 15454 10481
refl 15453
law 15456
subst 15455 2502 2503 10303 15457
= 15451 10307
refl 15450
law 15460
subst 15459 59 64 11829 15461
subst 15452 15453 15426 15458 15462
spec 15348 1 15354
subst 15449 15450 15426 15463 15464
= 15240 64
refl 15420
law 15467
subst 15466 532 15258 15366 15468
subst 15446 15447 15426 15465 15469
refl 15421
law 15471
subst 15445 15420 15426 15470 15472
subst 15425 15427 15374 15444 15473
refl 15422
law 15475
subst 15424 15421 15374 15474 15476
+ 1 15241
= 15242 15478
+ 1156 15421
refl 15480
law 15481
subst 15479 1156 854 15306 15482
subst 15250 15422 15375 15477 15483
subst 15250 15375 15253 15419 15484
subst 15250 15253 15254 15372 15485
subst 15244 113 17 15249 15486
subst 15234 532 127 15239 15487
mp 15230 15231 15488
intro 15489
mp 15227 1507 15490
intro 15491
gen 15492
mp 116 1507 15493
intro 15494
dne 15495
mp 15223 1507 15496
intro 15497
gen 15498
mp 131 1507 15499
intro 15500
dne 15501
intro 15502
intro 15503
gen 15504
gen 15505
gen 15506
gen 15507
mp 158 15219 15508
intro 15509
+ 4848 1
= 15511 133
imp 15512 89
all 15513
imp 15514 89
+ 1159 1
= 15516 4848
imp 15517 89
all 15518
imp 15519 89
+ 4848 8
= 15521 133
spec 15518 8 1507
+ 1159 18
= 15524 4883
+ 9627 1
= 15524 15526
= 15524 1
+ 5 4906
+ 1 15529
+ 532 113
+ 9627 4931
= 1 15532
= 15532 1
+ 15258 4883
+ 15260 15184
= 15536 1
+ 1 4906
+ 5 15538
spec 32 4906 10090
+ 252 4883
+ 5 15541
+ 569 15184
+ 17 15543
= 15544 25
= 15543 1
+ 1 4848
+ 5 1159
= 15548 8
spec 9943 112 9944
refl 15547
law 15551
subst 15549 4848 4906 15550 15552
+ 576 8
+ 5 1692
= 15554 15555
all 15556
spec 34 252 1507
spec 15557 1 15558
spec 4875 112 15559
subst 15546 15547 15538 15553 15560
refl 15542
law 15562
subst 15545 15541 15538 15561 15563
+ 15260 1
+ 17 1585
= 15565 15566
spec 9740 252 9741
spec 15567 4883 15568
subst 15537 15542 15539 15564 15569
subst 15537 15539 15530 15540 15570
+ 15258 113
+ 15260 4931
= 15573 15565
refl 15572
law 15575
subst 15574 113 4883 14828 15576
+ 1 4931
= 15532 15578
refl 15531
law 15580
subst 15579 532 15258 15366 15581
subst 15534 15572 15535 15577 15582
subst 15534 15535 15530 15571 15583
subst 15533 15531 15530 15584 15581
+ 4906 13
+ 127 569
+ 15587 9792
= 15588 1
+ 1 15258
+ 112 15590
+ 5 15260
+ 127 15592
= 15593 1
+ 112 15258
+ 1 15595
+ 127 15260
+ 5 15597
= 15598 8
+ 127 25
= 15600 15170
spec 10230 5 10231
spec 15601 252 15602
refl 15596
law 15604
subst 15599 15595 15529 15603 15605
spec 4915 15258 10238
subst 15594 15596 15530 15606 15607
+ 252 13
+ 112 15609
+ 569 9792
+ 127 15611
= 15612 128
= 15611 1
+ 1 532
+ 5 9627
= 15616 8
refl 15615
law 15618
subst 15617 532 15258 15366 15619
spec 4875 5 15559
subst 15614 15615 15590 15620 15621
refl 15610
law 15623
subst 15613 15609 15590 15622 15624
+ 15587 1
+ 127 1585
= 15626 15627
+ 532 1
= 15629 10227
all 15630
spec 23 112 1507
spec 15631 252 15632
spec 15628 13 15633
subst 15589 15610 15591 15625 15634
subst 15589 15591 15530 15608 15635
+ 4906 8
+ 15587 18
= 15638 15626
refl 15637
law 15640
subst 15639 8 13 10032 15641
+ 1 18
= 15524 15643
refl 15521
law 15645
subst 15644 4848 4906 15550 15646
subst 15528 15637 15586 15642 15647
subst 15528 15586 15530 15636 15648
subst 15528 15530 15531 15585 15649
subst 15527 113 17 15249 15650
subst 15525 532 127 15239 15651
mp 15522 15523 15652
intro 15653
mp 15520 1507 15654
intro 15655
gen 15656
mp 116 1507 15657
intro 15658
dne 15659
mp 15515 1507 15660
intro 15661
gen 15662
mp 131 1507 15663
intro 15664
dne 15665
intro 15666
intro 15667
gen 15668
gen 15669
gen 15670
gen 15671
mp 145 15510 15672
intro 15673
= 4913 17
spec 14415 8 1507
+ 252 18
= 15677 1
= 15677 13
= 1 7275
subst 15680 4931 112 1507 7401
refl 112
law 15682
subst 11579 112 4931 15681 15683
+ 1 15184
+ 7275 5
= 1 15686
= 15686 1
+ 7564 5
= 15689 1
+ 5 3057
spec 32 127 10090
+ 17 532
= 15693 25
spec 4864 1 4865
refl 4914
law 15696
subst 15694 128 3057 15695 15697
+ 7564 1
+ 17 1273
= 15699 15700
spec 9740 127 9741
spec 15701 1 15702
subst 15690 4914 15691 15698 15703
subst 15690 15691 15685 15692 15704
= 15686 13
spec 4864 5 4865
refl 4932
law 15708
subst 15706 4931 15184 15707 15709
subst 15688 15193 15685 15705 15710
subst 15687 4932 15685 15711 15709
+ 127 13
+ 252 9792
= 15714 1
+ 5 7275
= 15716 8
refl 15578
law 15718
subst 15717 4931 15184 15707 15719
spec 4876 1 4877
spec 10229 5 15721
subst 15715 15578 15685 15720 15722
= 15677 1273
refl 4913
law 15725
subst 15724 8 13 10032 15726
subst 15678 15713 15685 15723 15727
subst 15678 15685 4932 15712 15728
subst 15679 4931 112 15684 15729
subst 15678 113 17 15249 15730
mp 15675 15676 15731
intro 15732
mp 14417 1507 15733
intro 15734
gen 15735
mp 116 1507 15736
intro 15737
dne 15738
mp 3589 1507 15739
intro 15740
gen 15741
mp 116 1507 15742
intro 15743
dne 15744
intro 15745
intro 15746
gen 15747
gen 15748
gen 15749
mp 126 15674 15750
intro 15751
= 2356 1
spec 106 0 1507
= 2358 1
subst 15755 5 1 1507 2362
mp 15753 15754 15756
intro 15757
intro 15758
gen 15759
gen 15760
mp 111 15752 15761
intro 15762
= 2879 193
spec 100 51 1507
= 1 6
subst 15766 193 289 12368 14981
subst 12353 289 193 15767 12351
mp 15764 15765 15768
intro 15769
gen 15770
mp 103 15763 15771
intro 15772
spec 95 1 1507
spec 3 1 1507
mp 3 15774 15775
intro 15776
gen 15777
mp 98 15773 15778
intro 15779
= 12354 1
spec 90 0 1507
mp 15781 15782 12358
intro 15783
gen 15784
mp 93 15780 15785
intro 15786
* 69 193
* 5 193
* 17 15789
= 15788 15790
imp 84 15791
all 15792
* 59 0
* 1 0
* 5 15795
= 15794 15796
ind 84
* 69 0
= 15799 1
* 5 0
= 6041 70
= 1 15801
mul0 1
law 15804
refl 15795
law 15806
subst 15803 15795 0 15805 15807
refl 15801
law 15809
subst 15802 0 15795 15808 15810
= 1 6041
mul0 5
law 15813
subst 15812 15801 0 15814 15810
subst 1517 15801 15796 15811 15815
mul0 59
law 15817
subst 15800 0 15796 15816 15818
mp 15797 15798 15819
* 406 6
= 15821 1
+ 82 69
* 406 5
+ 15824 406
= 15825 1
+ 83 69
+ 12995 406
= 15828 1
+ 59 5
* 17 15830
+ 69 17
* 112 15832
= 15833 311
* 17 6
= 1 15835
mulS 5 1
law 15837
refl 15789
law 15839
subst 15836 15789 15830 15838 15840
refl 15831
law 15842
subst 15834 15830 15789 15841 15843
= 1 15833
+ 69 1
* 112 15846
+ 12995 311
= 15847 15848
spec 10657 59 10658
spec 15849 5 15850
subst 15845 15831 15827 15851 15843
subst 15829 15831 15790 15844 15852
= 15825 12131
refl 15823
law 15855
subst 15854 82 83 1507 15856
subst 15826 15827 15790 15853 15857
mulS 69 1
law 15859
subst 15822 15823 15790 15858 15860
intro 15861
gen 15862
mp 15793 15820 15863
gen 15864
gen 15865
mp 87 15787 15866
intro 15867
+ 112 17
* 15869 5
= 15870 1
* 1 18
* 5 15869
= 15873 1
+ 3053 64
+ 2868 10463
= 15876 1
+ 70 64
+ 148 10463
= 15879 5990
spec 66 1 1507
spec 65 5 15881
refl 15878
law 15883
subst 15880 64 59 15882 15884
+ 1 10463
= 15876 15886
spec 65 17 15881
refl 15875
law 15889
subst 15887 3053 70 15888 15890
subst 15877 15878 77 15885 15891
* 5 113
+ 2868 59
= 15893 15894
spec 73 17 9887
spec 15895 5 15896
subst 15874 15875 77 15892 15897
* 15869 1
* 1 15869
= 15899 15900
spec 66 18 1507
spec 15901 1 15902
subst 15871 15872 77 15898 15903
gen 15904
gen 15905
gen 15906
mp 81 15868 15907
intro 15908
* 17 15005
* 17 193
+ 69 15911
= 15910 15912
imp 72 15913
all 15914
* 5 12354
+ 59 15801
= 15916 15917
ind 72
* 17 2356
= 15920 1
= 69 1
+ 59 0
+ 69 0
= 15924 15846
refl 15923
law 15926
subst 15925 0 15801 15815 15927
= 1 15924
add0 59
law 15930
subst 15929 15923 59 15931 15927
subst 15922 15923 15917 15928 15932
= 15920 70
refl 15916
law 15935
subst 15934 12354 1 12358 15936
subst 15921 59 15917 15933 15937
mp 15918 15919 15938
* 112 15019
= 15940 1
* 17 9
s 18
* 112 15943
= 15944 1
+ 68 17
* 112 18
+ 15947 112
= 15948 1
+ 71 17
+ 406 148
+ 15951 112
= 15952 1
+ 70 17
+ 69 15954
+ 148 112
+ 406 15956
+ 406 1
= 15957 15958
* 112 6
= 1 15960
mulS 17 1
law 15962
refl 15911
law 15964
subst 15961 15911 15954 15963 15965
refl 15955
law 15967
subst 15959 15954 15911 15966 15968
+ 15951 1
+ 406 5990
= 15970 15971
+ 4519 5
+ 15973 1
+ 4519 8
= 15974 15975
all 15976
spec 23 69 1507
spec 15977 70 15978
spec 15972 17 15979
subst 15953 15955 15912 15969 15980
= 15948 4883
refl 15946
law 15983
subst 15982 68 71 1507 15984
subst 15949 15950 15912 15981 15985
mulS 17 8
law 15987
subst 15945 15946 15912 15986 15988
= 15940 311
addS 5 1
law 15991
refl 15910
law 15993
subst 15990 15005 9 15992 15994
subst 15941 15942 15912 15989 15995
intro 15996
gen 15997
mp 15915 15939 15998
gen 15999
gen 16000
mp 75 15909 16001
intro 16002
= 15789 13855
imp 65 16004
all 16005
= 15795 48
ind 65
= 15801 1
* 0 5
= 1 16010
spec 49 1 1507
refl 48
law 16013
subst 16011 48 0 16012 16014
subst 16009 0 48 16015 15805
mp 16007 16008 16016
= 15835 1
= 15832 1
+ 64 5
* 6 17
= 1 16021
spec 62 1 1507
spec 61 5 16023
refl 13855
law 16025
subst 16022 13855 16020 16024 16026
= 15832 42
refl 15830
law 16029
subst 16028 59 64 1507 16030
subst 16019 16020 13855 16027 16031
subst 16018 15830 13855 16032 15838
intro 16033
gen 16034
mp 16006 16017 16035
gen 16036
mp 67 16003 16037
intro 16038
* 6 193
+ 15789 193
= 16040 16041
imp 61 16042
all 16043
+ 15795 0
= 13979 16045
ind 61
= 13983 1
+ 15801 0
= 1 16049
add0 15795
law 16051
refl 16045
law 16053
subst 16050 16045 15795 16052 16054
subst 1517 15795 16045 16055 15808
subst 16048 0 16045 16056 13987
mp 16046 16047 16057
* 168 6
= 16059 1
+ 12576 168
= 16061 1
+ 60 6
+ 69 5
+ 16064 168
= 16065 1
+ 60 5
s 16067
+ 16064 17
s 16069
= 16070 1
+ 15830 1
s 16072
+ 15832 5
s 16074
= 16075 1
+ 15830 193
+ 15832 6
= 16078 15007
refl 16077
law 16080
subst 16079 15830 15789 15841 16081
= 1 16078
addS 15830 1
law 16084
subst 16083 16077 16073 16085 16081
subst 16076 16077 16041 16082 16086
= 16070 193
+ 16064 1
+ 15846 5
= 16089 16090
+ 502 1
+ 15958 5
= 16092 16093
all 16094
spec 29 59 1507
spec 16095 1 16096
spec 16091 5 16097
refl 16068
law 16099
subst 16088 16067 16072 16098 16100
subst 16071 16073 16041 16087 16101
addS 60 5
law 16103
subst 16066 16068 16041 16102 16104
= 16061 15011
subst 16106 58 60 1507 14107
subst 16062 16063 16041 16105 16107
mulS 6 1
law 16109
subst 16060 14105 16041 16108 16110
intro 16111
gen 16112
mp 16044 16058 16113
gen 16114
mp 63 16039 16115
intro 16116
* 51 193
= 16118 193
imp 56 16119
all 16120
* 51 0
= 16122 0
ind 56
mul0 51
law 16125
mp 16123 16124 16126
* 51 6
= 16128 1
+ 55 51
+ 218 51
= 16131 1
+ 55 0
s 16133
+ 218 0
s 16135
= 16136 1
s 55
= 219 193
refl 16138
law 16140
subst 16139 55 1 1507 16141
= 16136 193
add0 55
law 16144
refl 16134
law 16146
subst 16143 16133 55 16145 16147
subst 16137 16138 193 16142 16148
addS 55 0
law 16150
subst 16132 16134 193 16149 16151
mulS 51 1
law 16153
subst 16129 16130 193 16152 16154
intro 16155
gen 16156
mp 16121 16127 16157
mp 57 16117 16158
intro 16159
= 9834 1
+ 15795 1
+ 15801 5
= 16163 1
= 16163 13
refl 16162
law 16166
subst 16165 15795 0 15805 16167
subst 16164 2 1 15775 16168
mulS 1 0
law 16170
subst 16161 16162 1 16169 16171
gen 16172
mp 54 16160 16173
intro 16174
* 0 193
= 16176 0
imp 49 16177
all 16178
* 0 0
= 16180 0
ind 49
mul0 0
law 16183
mp 16181 16182 16184
* 0 6
= 16186 1
+ 48 0
+ 16010 0
= 16189 1
add0 48
law 16191
subst 16190 48 0 1507 16192
mulS 0 1
law 16194
subst 16187 16188 0 16193 16195
intro 16196
gen 16197
mp 16179 16185 16198
mp 50 16175 16199
intro 16200
= 113 25
imp 16202 5311
= 128 8
= 127 5
imp 16204 16205
all 16206
spec 40 17 1507
spec 16207 5 16208
spec 16203 1 16209
= 135 1
= 15067 1
spec 14 5 12350
subst 16212 13 8 16213 1507
subst 16211 42 8 16214 15103
mp 36 16210 16215
intro 16216
gen 16217
gen 16218
gen 16219
mp 47 16201 16220
intro 16221
+ 17 193
= 16223 15005
imp 16224 37
imp 38 16225
all 16226
= 2356 12354
imp 16228 104
ind 38
subst 15755 12354 1 12358 1507
subst 5210 2356 1 16231 15024
intro 16232
mp 16229 16230 16233
= 15062 9
inj 25 8
law 16236
+ 112 6
= 16238 1
subst 16239 15005 9 15992 1507
= 1 16238
addS 17 1
law 16242
refl 16223
law 16244
subst 16241 16223 15062 16243 16245
subst 15065 16223 9 16240 16246
mp 16235 16237 16247
mp 36 1507 16248
intro 16249
intro 16250
gen 16251
mp 16227 16234 16252
gen 16253
gen 16254
mp 41 16222 16255
intro 16256
+ 112 18
= 16258 1
+ 15869 5
= 16260 1
+ 9792 1
+ 17 112
+ 16263 1
= 16264 10508
spec 9740 17 9741
spec 16265 1 16266
= 16260 13
spec 4884 5 4885
refl 19
law 16270
subst 16268 18 9792 16269 16271
subst 16261 16262 31 16267 16272
= 1 16260
+ 15869 1
= 16275 10507
spec 4934 5 4935
spec 16276 1 16277
subst 16274 19 20 16278 16271
subst 16259 19 31 16273 16279
gen 16280
gen 16281
gen 16282
mp 35 16257 16283
intro 16284
+ 17 13
+ 135 17
= 1 16287
spec 4934 1 4935
spec 9739 5 16289
refl 26
law 16291
subst 16288 26 16286 16290 16292
= 16258 113
refl 20
law 16295
subst 16294 8 13 10032 16296
subst 16259 16286 26 16293 16297
subst 16261 20 26 16298 16278
gen 16299
gen 16300
gen 16301
mp 30 16285 16302
intro 16303
+ 18 193
+ 17 15005
= 16305 16306
imp 21 16307
all 16308
+ 8 0
+ 5 12354
= 16310 16311
ind 21
+ 18 0
= 16314 1
= 18 25
= 1 2356
refl 12354
law 16318
subst 16317 12354 1 12358 16319
refl 8
law 16321
subst 16316 1 12354 16320 16322
add0 8
law 16324
subst 16315 8 16311 16323 16325
mp 16312 16313 16326
+ 15869 6
= 16328 1
s 19
s 16260
= 16331 1
s 20
s 16258
= 16334 1
+ 17 9
+ 112 15943
= 16337 113
= 1 15019
subst 16339 15005 9 15992 15035
refl 16336
law 16341
subst 16338 9 15005 16340 16342
= 1 16337
addS 17 8
law 16345
subst 16344 16336 16333 16346 16342
subst 16335 16336 16306 16343 16347
= 16331 193
refl 16330
law 16350
subst 16349 19 20 1507 16351
subst 16332 16333 16306 16348 16352
addS 18 1
law 16354
subst 16329 16330 16306 16353 16355
intro 16356
gen 16357
mp 16309 16327 16358
gen 16359
gen 16360
mp 24 16304 16361
intro 16362
= 15005 12317
imp 14 16364
all 16365
= 12354 2
ind 14
+ 0 5
= 1 16369
refl 2
law 16371
subst 16370 2 1 15775 16372
subst 15753 1 2 16373 12358
mp 16367 16368 16374
= 15943 1
s 13
= 1 12320
spec 11 1 1507
spec 10 5 16379
subst 16378 12317 16377 16380 12370
= 15943 193
refl 9
law 16383
subst 16382 8 13 1507 16384
subst 16376 16377 12317 16381 16385
subst 15020 9 12317 16386 15992
intro 16387
gen 16388
mp 16366 16375 16389
gen 16390
mp 16 16363 16391
intro 16392
+ 6 193
s 15005
= 16394 16395
imp 10 16396
all 16397
+ 193 0
= 16399 12355
ind 10
+ 6 0
= 16402 1
subst 14958 1 12354 16320 14981
add0 193
law 16405
subst 16403 193 12355 16404 16406
mp 16400 16401 16407
+ 168 6
= 16409 1
s 7
s 12323
= 16412 1
s 9
s 15943
= 16415 193
refl 16414
law 16417
subst 16416 9 15005 16340 16418
= 16412 193
refl 16411
law 16421
subst 16420 7 9 1507 16422
subst 16413 16414 16395 16419 16423
addS 6 1
law 16425
subst 16410 16411 16395 16424 16426
intro 16427
gen 16428
mp 16398 16408 16429
gen 16430
mp 12 16393 16431
intro 16432
+ 0 193
= 16434 193
imp 3 16435
all 16436
+ 0 0
= 16438 0
ind 3
add0 0
law 16441
mp 16439 16440 16442
+ 0 6
= 16444 1
s 2
s 16369
= 16447 193
refl 16446
law 16449
subst 16448 2 1 1507 16450
addS 0 1
law 16452
subst 16445 16446 193 16451 16453
intro 16454
gen 16455
mp 16437 16443 16456
mp 4 16433 16457"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∃ n4 : Nat, (((Nat.succ n1) + n4) = (n3 * n0)))))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Replay
