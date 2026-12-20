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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
= 3 0
imp 11 7
v n4
+ 13 3
= 14 1
imp 15 7
all 16
imp 17 7
v n1
= 19 0
imp 18 20
v n3
* 5 22
= 23 0
imp 24 20
= 4 13
imp 26 7
all 27
imp 28 7
+ 1 3
* 22 13
= 30 31
imp 32 7
all 33
imp 34 7
* 1 19
s 36
= 4 37
imp 38 7
all 39
imp 40 7
* 3 37
+ 42 1
= 5 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
s 5
+ 51 3
v n7
= 52 53
imp 54 7
all 55
imp 56 7
s 19
+ 58 3
* 51 22
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 19
= 13 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
v n9
* 19 75
s 76
+ 77 3
s 51
* 79 22
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 76
= 13 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 74 94
imp 57 95
all 96
all 97
s 22
+ 99 3
v n5
s 101
* 102 19
s 103
= 100 104
imp 105 7
all 106
imp 107 7
* 3 104
+ 109 22
= 5 110
imp 111 7
all 112
imp 113 7
imp 114 7
imp 108 115
imp 116 7
imp 117 7
imp 98 118
imp 119 7
imp 120 7
imp 50 121
imp 122 7
imp 123 7
all 124
imp 125 7
imp 126 7
all 127
imp 128 7
+ 19 3
* 13 101
= 130 131
imp 132 7
all 133
imp 134 7
s 131
+ 136 3
* 19 101
= 137 138
imp 139 7
all 140
imp 141 7
imp 142 7
imp 135 143
imp 144 7
imp 145 7
imp 129 146
imp 147 7
imp 148 7
all 149
imp 150 7
imp 35 151
imp 29 152
imp 153 7
imp 25 154
imp 155 7
imp 156 7
imp 21 157
imp 158 7
imp 18 11
= 5 0
imp 161 11
= 30 22
imp 163 7
all 164
imp 165 7
v n6
= 52 167
imp 168 7
all 169
imp 170 7
imp 171 95
all 172
all 173
s 13
* 175 19
s 176
= 100 177
imp 178 7
all 179
imp 180 7
* 3 177
+ 182 22
= 5 183
imp 184 7
all 185
imp 186 7
imp 187 7
imp 181 188
imp 189 7
imp 190 7
imp 174 191
imp 192 7
imp 193 7
imp 50 194
imp 195 7
imp 196 7
all 197
imp 198 7
imp 199 7
all 200
imp 201 7
= 130 13
imp 203 7
all 204
imp 205 7
+ 175 3
= 207 138
imp 208 7
all 209
imp 210 7
imp 211 7
imp 206 212
imp 213 7
imp 214 7
imp 202 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 166 220
imp 29 221
imp 222 7
imp 162 223
imp 224 7
imp 225 7
imp 160 226
imp 227 7
+ 3 1
= 19 229
imp 228 230
imp 159 231
all 232
all 233
imp 12 234
imp 10 235
all 236
all 237"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
+ 51 1
= 233 17
imp 234 89
all 235
imp 236 89
= 113 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 5 0
imp 243 191
* 51 5
s 245
= 228 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n6
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
v n8
* 5 280
s 281
+ 282 1
s 168
* 284 112
s 285
= 283 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 281
= 127 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
imp 279 299
imp 264 300
all 301
all 302
s 112
+ 304 1
s 127
* 306 5
s 307
= 305 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 112
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 303 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
= 8 112
imp 334 89
all 335
imp 336 89
* 5 127
= 305 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
imp 345 89
imp 333 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 237 351
imp 232 352
imp 353 89
imp 244 354
imp 355 89
imp 356 89
imp 242 357
imp 358 89
imp 359 351
imp 237 360
imp 232 361
all 362
all 363
all 364
= 233 5
imp 366 89
all 367
imp 368 89
= 25 69
imp 370 89
all 371
imp 372 89
imp 369 373
all 374
all 375
= 70 5
imp 377 89
all 378
imp 379 89
imp 192 108
imp 380 381
all 382
all 383
= 169 0
imp 385 89
all 386
imp 387 89
v n5
* 5 389
s 390
+ 391 1
= 392 286
imp 393 89
all 394
imp 395 89
+ 291 390
= 127 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 396 402
imp 403 89
imp 279 404
imp 388 405
all 406
all 407
imp 259 89
imp 408 409
imp 410 89
imp 411 89
imp 259 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 417 89
all 418
imp 419 89
all 420
= 233 6
imp 422 89
all 423
imp 424 89
all 425
= 233 69
imp 427 89
all 428
imp 429 89
imp 369 430
imp 237 431
all 432
all 433
* 112 1
= 435 17
imp 436 89
all 437
imp 438 89
= 435 69
imp 440 89
all 441
imp 442 89
imp 439 443
all 444
all 445
all 446
imp 173 108
all 448
all 449
= 59 17
imp 451 89
all 452
imp 453 89
imp 337 454
imp 369 455
all 456
imp 121 89
imp 457 458
imp 459 89
imp 460 89
imp 369 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
= 7 304
imp 469 89
all 470
imp 471 89
* 304 1
+ 473 5
= 474 17
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
all 482
imp 483 89
all 484
all 485
* 266 1
+ 487 5
= 488 127
imp 489 89
all 490
imp 491 89
imp 492 89
imp 270 493
imp 494 89
imp 495 279
all 496
all 497
all 498
all 499
imp 279 89
all 501
imp 502 89
all 503
all 504
all 505
imp 369 197
all 507
* 5 5
* 5 509
s 510
= 58 511
imp 512 89
all 513
imp 514 89
imp 369 515
all 516
* 112 17
* 518 59
* 148 70
= 519 520
all 521
all 522
all 523
all 524
= 233 127
imp 526 89
all 527
imp 528 89
= 8 127
imp 530 89
all 531
imp 532 89
= 59 389
imp 534 89
all 535
imp 536 89
imp 533 537
imp 369 538
all 539
= 25 112
imp 541 89
all 542
imp 543 89
* 168 389
s 545
* 546 5
* 304 389
s 548
* 549 1
s 550
= 547 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 219 558
imp 544 559
imp 540 560
imp 529 561
all 562
all 563
all 564
all 565
s 70
* 5 567
+ 568 1
* 17 569
s 570
s 69
* 572 567
= 571 573
all 574
all 575
all 576
= 59 112
imp 578 89
all 579
imp 580 89
imp 204 581
imp 369 582
all 583
= 7 112
imp 585 89
all 586
imp 587 89
* 6 127
s 589
* 590 1
* 304 127
s 592
* 593 17
s 594
= 591 595
imp 596 89
all 597
imp 598 89
imp 588 599
all 600
imp 601 89
all 602
imp 603 89
imp 584 604
imp 237 605
all 606
all 607
s 473
+ 518 5
* 609 610
+ 17 611
* 1 610
+ 613 17
* 614 304
+ 615 5
= 612 616
all 617
all 618
all 619
all 620
= 169 593
imp 622 89
all 623
imp 624 89
* 1 593
+ 626 17
= 389 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 625 632
imp 633 89
* 593 1
= 635 5
imp 636 89
all 637
imp 638 89
+ 389 5
= 640 627
imp 641 89
all 642
imp 643 89
imp 644 89
imp 625 645
imp 646 89
imp 639 647
imp 634 648
all 649
all 650
all 651
all 652
all 653
= 233 112
imp 655 89
all 656
imp 657 89
= 59 127
imp 659 89
all 660
imp 661 89
imp 337 662
imp 369 663
all 664
= 5 627
imp 666 89
all 667
imp 668 89
imp 669 89
imp 625 670
imp 671 89
= 169 389
imp 673 89
all 674
imp 675 89
* 168 260
s 677
= 7 678
imp 679 89
all 680
imp 681 89
v n7
* 1 678
+ 684 5
= 683 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 682 690
imp 691 89
= 112 685
imp 693 89
all 694
imp 695 89
imp 696 89
imp 682 697
imp 698 89
imp 692 699
imp 676 700
all 701
all 702
imp 703 89
imp 672 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 337 709
imp 665 710
imp 658 711
all 712
all 713
all 714
all 715
imp 279 533
all 717
all 718
all 719
all 720
+ 306 1
s 389
= 722 723
imp 724 89
all 725
imp 726 89
+ 307 112
= 728 389
* 306 1
+ 730 17
= 731 389
imp 732 204
imp 729 733
imp 727 734
all 735
all 736
all 737
all 738
all 739
all 740
= 169 304
imp 742 89
all 743
imp 744 89
+ 473 17
= 746 127
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
= 474 127
imp 754 89
all 755
imp 756 89
imp 757 89
imp 472 758
imp 759 89
imp 760 104
imp 753 761
all 762
all 763
all 764
all 765
imp 279 495
all 767
all 768
all 769
all 770
= 7 593
imp 772 89
all 773
imp 774 89
+ 626 5
= 389 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 775 781
imp 782 89
imp 783 104
imp 634 784
all 785
all 786
all 787
all 788
all 789
= 128 5
imp 791 89
all 792
imp 793 89
* 168 127
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 112 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 692 809
imp 676 810
all 811
all 812
imp 813 89
all 814
imp 815 89
imp 794 816
imp 457 817
imp 369 818
all 819
all 820
all 821
all 822
* 168 683
s 824
= 7 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 5
= 280 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 838 279
imp 264 839
all 840
all 841
imp 842 89
imp 321 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
all 851
all 852
all 853
all 854
* 168 280
s 856
= 7 857
imp 858 89
all 859
imp 860 89
v n9
* 1 857
+ 863 5
= 862 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 861 869
imp 870 89
imp 871 692
imp 676 872
all 873
all 874
= 169 112
imp 876 89
all 877
imp 878 89
= 389 802
imp 880 89
all 881
imp 882 89
imp 883 89
imp 800 884
imp 885 89
imp 886 692
imp 879 887
imp 875 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
* 5 683
s 897
+ 898 1
= 899 286
imp 900 89
all 901
imp 902 89
+ 291 897
= 127 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 903 909
imp 910 89
imp 279 911
imp 264 912
all 913
all 914
imp 915 322
imp 916 89
imp 917 89
imp 259 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
s 260
= 169 927
imp 928 89
all 929
imp 930 89
imp 931 912
all 932
all 933
* 112 389
s 935
+ 936 1
s 306
* 938 5
s 939
= 937 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 935
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 934 954
imp 955 89
imp 956 89
imp 259 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 926 965
all 966
all 967
all 968
imp 926 89
all 970
imp 971 89
all 972
all 973
* 5 260
s 975
+ 976 1
= 977 286
imp 978 89
all 979
imp 980 89
+ 291 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 279 989
imp 388 990
all 991
all 992
= 305 246
imp 994 89
all 995
imp 996 89
+ 251 112
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 993 1006
imp 1007 89
imp 1008 89
imp 259 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
= 1 51
imp 1017 1018
all 1019
all 1020
= 305 940
imp 1022 89
all 1023
imp 1024 89
+ 945 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 934 1034
imp 1035 89
imp 1036 89
imp 259 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 683
imp 1046 89
all 1047
imp 1048 89
imp 1049 300
all 1050
all 1051
* 723 5
s 1053
= 305 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 112
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
imp 1067 89
imp 1052 1068
imp 1069 89
imp 1070 89
imp 259 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
* 1 112
= 5 1080
imp 1081 89
imp 1079 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1045 1087
all 1088
all 1089
all 1090
= 722 1054
imp 1092 89
all 1093
imp 1094 89
+ 1059 127
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 1052 1104
imp 1105 89
imp 1106 89
imp 259 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1079 104
imp 1115 1116
all 1117
all 1118
all 1119
all 1120
* 5 862
s 1122
+ 1123 1
= 1124 286
imp 1125 89
all 1126
imp 1127 89
+ 291 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 279 1136
imp 264 1137
all 1138
all 1139
imp 1140 322
imp 1141 89
imp 1142 89
imp 259 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 280 260
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 389 112
s 1160
+ 1161 1
+ 260 127
s 1163
* 1164 5
s 1165
= 1162 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 1160
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1159 1180
imp 1181 89
imp 1182 89
imp 259 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1151 1191
all 1192
all 1193
imp 926 1194
all 1195
all 1196
all 1197
= 169 280
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 927 5
s 1206
= 722 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 259 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1049 1137
all 1233
all 1234
imp 1235 1068
imp 1236 89
imp 1237 89
imp 259 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 380
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 926 369
all 1255
all 1256
imp 369 1257
all 1258
= 233 389
imp 1260 89
all 1261
imp 1262 89
imp 1246 108
imp 1232 1264
imp 132 1265
imp 1263 1266
all 1267
all 1268
all 1269
all 1270
all 1271
= 228 389
imp 1273 89
all 1274
imp 1275 89
+ 389 1
= 1277 51
imp 1278 89
all 1279
imp 1280 89
= 17 0
imp 1281 1282
= 112 0
imp 1284 1282
v n10
* 5 1286
s 1287
+ 1288 1
= 1289 286
imp 1290 89
all 1291
imp 1292 89
+ 291 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 279 1301
imp 1202 1302
all 1303
all 1304
= 305 1207
imp 1306 89
all 1307
imp 1308 89
+ 1212 112
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 89
imp 1305 1318
imp 1319 89
imp 1320 89
imp 259 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 389
imp 1330 89
all 1331
imp 1332 89
+ 723 1
= 1334 975
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
imp 1341 89
imp 1329 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 529 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 305 17
imp 1356 89
all 1357
imp 1358 89
= 722 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 529 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
= 25 51
imp 1374 89
all 1375
imp 1376 89
imp 1377 191
= 0 0
imp 1379 191
= 228 17
imp 1381 89
all 1382
imp 1383 89
= 233 0
imp 1385 89
all 1386
imp 1387 89
= 8 0
imp 1389 89
all 1390
imp 1391 89
* 5 112
= 233 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 926 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1388 1406
imp 1384 1407
imp 1408 89
imp 1380 1409
imp 1410 89
imp 1411 89
imp 1378 1412
imp 1413 89
imp 1414 191
all 1415
all 1416
imp 359 191
imp 241 1418
all 1419
all 1420
all 1421
= 128 51
imp 1423 89
all 1424
imp 1425 89
imp 1426 243
imp 1282 243
= 228 127
imp 1429 89
all 1430
imp 1431 89
= 722 390
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 533 1437
imp 1438 89
imp 1439 89
imp 1246 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 658 1445
imp 1432 1446
imp 1447 89
imp 1428 1448
imp 1449 89
imp 1450 89
imp 1427 1451
imp 1452 89
imp 1426 191
imp 1282 191
imp 1151 1440
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 658 1460
imp 1432 1461
imp 1462 89
imp 1455 1463
imp 1464 89
imp 1465 89
imp 1454 1466
imp 1467 89
imp 1468 104
imp 1453 1469
all 1470
all 1471
all 1472
all 1473
= 169 1393
imp 1475 89
all 1476
imp 1477 89
imp 1478 232
imp 204 1479
all 1480
all 1481
all 1482
imp 342 1453
imp 337 1484
imp 333 1485
imp 658 1486
imp 1432 1487
all 1488
all 1489
all 1490
all 1491
all 1486
all 1493
all 1494
all 1495
= 722 112
imp 1497 89
all 1498
imp 1499 89
s 146
+ 1501 1
= 1502 148
imp 1503 89
all 1504
imp 1505 89
imp 108 1506
imp 237 1507
imp 1500 1508
all 1509
all 1510
all 1511
all 1512
= 193 0
imp 241 1514
* 5 17
= 1516 0
imp 1517 1514
* 17 112
= 233 1519
imp 1520 89
all 1521
imp 1522 89
imp 931 300
all 1524
all 1525
imp 1526 1034
imp 1527 89
imp 1528 89
imp 259 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
* 112 127
= 8 1538
imp 1539 89
all 1540
imp 1541 89
s 1538
+ 1543 1
= 1544 338
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 89
imp 1537 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1523 1557
imp 232 1558
imp 1559 89
imp 1518 1560
imp 1561 89
imp 1562 89
imp 1515 1563
imp 1564 89
imp 359 1565
imp 237 1566
imp 232 1567
all 1568
all 1569
all 1570
= 17 1
+ 1 51
= 6 1
+ 5 51
= 1 1575
hyp
spec 15 1 1577
spec 14 51 1578
refl 1573
law 1580
subst 1576 1573 233 1579 1581
= 1575 1
+ 1 0
s 1584
+ 5 0
s 1586
= 1587 193
add0 1
law 1589
refl 1585
law 1591
subst 1588 1584 1 1590 1592
addS 1 0
law 1594
subst 1583 1585 193 1593 1595
subst 1576 1573 193 1596 1581
subst 1574 1573 233 1579 1597
subst 1574 233 1573 1582 1598
imp 1426 1514
= 1519 0
imp 1601 1514
= 233 1538
imp 1603 89
all 1604
imp 1605 89
imp 931 1137
all 1607
all 1608
imp 1609 1034
imp 1610 89
imp 1611 89
imp 259 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
* 127 389
= 8 1621
imp 1622 89
all 1623
imp 1624 89
s 1621
+ 1626 1
= 1627 390
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1620 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1606 1640
imp 1432 1641
imp 1642 89
imp 1602 1643
imp 1644 89
imp 1645 89
imp 1600 1646
imp 1647 89
imp 1601 243
imp 1246 1635
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1606 1654
imp 1432 1655
imp 1656 89
imp 1649 1657
imp 1658 89
imp 1659 89
imp 1427 1660
imp 1661 89
= 1538 0
imp 1663 1282
= 233 1621
imp 1665 89
all 1666
imp 1667 89
* 389 260
= 8 1669
imp 1670 89
all 1671
imp 1672 89
s 1669
+ 1674 1
= 1675 975
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1673 1680
imp 1681 89
imp 1682 89
imp 1329 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1668 1688
imp 1276 1689
imp 1690 89
imp 1664 1691
imp 1692 89
imp 1693 89
imp 1283 1694
imp 1695 89
imp 1281 191
imp 1663 191
imp 264 1302
all 1699
all 1700
imp 1701 322
imp 1702 89
imp 1703 89
imp 259 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 1683
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1668 1717
imp 1276 1718
imp 1719 89
imp 1698 1720
imp 1721 89
imp 1722 89
imp 1697 1723
imp 1724 89
imp 1725 1572
imp 1696 1726
+ 260 1
= 1728 51
imp 1729 89
all 1730
imp 1731 89
imp 1732 243
= 1621 0
imp 1734 243
= 228 260
imp 1736 89
all 1737
imp 1738 89
= 233 1669
imp 1740 89
all 1741
imp 1742 89
v n11
* 5 1744
s 1745
+ 1746 1
= 1747 286
imp 1748 89
all 1749
imp 1750 89
+ 291 1745
= 127 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1751 1757
imp 1758 89
imp 279 1759
imp 1049 1760
all 1761
all 1762
imp 1763 1068
imp 1764 89
imp 1765 89
imp 259 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
* 260 683
= 8 1775
imp 1776 89
all 1777
imp 1778 89
s 1775
+ 1780 1
= 1781 897
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1779 1786
imp 1787 89
imp 1788 89
imp 1774 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1743 1794
imp 1739 1795
imp 1796 89
imp 1735 1797
imp 1798 89
imp 1799 89
imp 1733 1800
imp 1801 89
imp 1732 191
imp 1734 191
imp 264 1760
all 1805
all 1806
imp 1807 322
imp 1808 89
imp 1809 89
imp 259 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 1789
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1743 1823
imp 1739 1824
imp 1825 89
imp 1804 1826
imp 1827 89
imp 1828 89
imp 1803 1829
imp 1830 89
imp 1831 104
imp 1802 1832
all 1833
+ 683 1
= 1835 51
imp 1836 89
all 1837
imp 1838 89
imp 1839 243
= 228 683
imp 1841 89
all 1842
imp 1843 89
v n12
* 5 1845
s 1846
+ 1847 1
= 1848 286
imp 1849 89
all 1850
imp 1851 89
+ 291 1846
= 127 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
imp 279 1860
imp 1049 1861
all 1862
all 1863
imp 1864 1068
imp 1865 89
imp 1866 89
imp 259 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 722 281
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 533 1880
imp 1881 89
imp 1882 89
imp 1875 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 658 1888
imp 1844 1889
imp 1890 89
imp 1428 1891
imp 1892 89
imp 1893 89
imp 1840 1894
imp 1895 89
imp 1839 191
imp 264 1861
all 1898
all 1899
imp 1900 322
imp 1901 89
imp 1902 89
imp 259 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 1883
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 658 1916
imp 1844 1917
imp 1918 89
imp 1455 1919
imp 1920 89
imp 1921 89
imp 1897 1922
imp 1923 89
imp 1924 104
imp 1896 1925
all 1926
all 1927
spec 1473 112 1577
spec 1928 1519 1929
spec 1834 5 1930
spec 1727 193 1931
mp 1662 1932 1577
imp 1284 191
imp 1712 1342
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 529 1939
imp 1276 1940
imp 1941 89
imp 1934 1942
imp 1943 89
imp 1944 89
imp 1697 1945
imp 1946 89
imp 1281 1514
imp 1663 1514
imp 931 1302
all 1950
all 1951
imp 1952 1034
imp 1953 89
imp 1954 89
imp 259 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 1683
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1668 1968
imp 1276 1969
imp 1970 89
imp 1949 1971
imp 1972 89
imp 1973 89
imp 1948 1974
imp 1975 89
imp 1947 1976
imp 529 1977
imp 1276 1978
= 305 897
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 337 1984
imp 1985 89
imp 1986 89
imp 1818 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 237 1992
imp 1739 1993
imp 1994 89
imp 244 1995
imp 1996 89
imp 1997 89
imp 1803 1998
imp 1999 89
imp 1732 1514
= 390 0
imp 2002 1514
* 17 260
= 233 2004
imp 2005 89
all 2006
imp 2007 89
imp 931 1760
all 2009
all 2010
imp 2011 1034
imp 2012 89
imp 2013 89
imp 259 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
* 112 683
= 8 2023
imp 2024 89
all 2025
imp 2026 89
s 2023
+ 2028 1
= 2029 897
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2022 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2008 2042
imp 1739 2043
imp 2044 89
imp 2003 2045
imp 2046 89
imp 2047 89
imp 2001 2048
imp 2049 89
imp 2000 2050
imp 237 2051
imp 1739 2052
all 2053
spec 1570 112 1577
spec 2054 17 2055
spec 1979 1 2056
mp 1432 2057 1577
= 0 17
imp 2059 89
= 2 112
imp 2061 89
all 2062
imp 2063 89
= 0 1
imp 2065 89
imp 2066 369
imp 97 2067
spec 210 0 1577
spec 2068 17 2069
spec 97 17 1577
mp 2064 2070 2071
refl 0
law 2073
subst 191 0 17 1577 2074
mp 1282 1577 2075
intro 2076
mp 2060 2072 2077
mp 658 2058 2078
mp 1468 2079 1577
mp 1648 1933 2080
subst 1572 193 1573 1599 2081
intro 2082
intro 2083
gen 2084
gen 2085
intro 2086
intro 2087
gen 2088
gen 2089
intro 2090
imp 1468 1460
imp 658 2092
imp 1432 2093
= 305 975
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 337 2099
imp 2100 89
imp 2101 89
imp 1712 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 237 2107
imp 1276 2108
imp 2109 89
imp 244 2110
imp 2111 89
imp 2112 89
imp 1697 2113
imp 2114 89
imp 2115 2107
imp 237 2116
imp 1276 2117
all 2118
spec 364 17 1577
spec 2119 5 2120
spec 2094 1 2121
mp 232 2122 1577
mp 237 2123 1577
mp 359 2124 1577
= 6 0
imp 1426 2126
imp 1601 2126
s 683
= 169 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 1137
all 2134
all 2135
s 723
* 2137 5
s 2138
= 305 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 112
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
imp 2152 89
imp 2136 2153
imp 2154 89
imp 2155 89
imp 259 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 1635
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 1606 2169
imp 1432 2170
imp 2171 89
imp 2128 2172
imp 2173 89
imp 2174 89
imp 2127 2175
imp 2176 89
* 338 127
= 1544 2178
imp 2179 89
all 2180
imp 2181 89
+ 338 1
= 2183 1538
imp 2184 89
all 2185
imp 2186 89
* 112 260
s 2188
+ 2189 1
= 2190 940
imp 2191 89
all 2192
imp 2193 89
+ 945 2188
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 2202 89
imp 1526 2203
imp 2204 89
imp 2205 89
imp 259 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
= 168 0
imp 1281 2215
imp 1663 2215
s 280
= 169 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 1302
all 2223
all 2224
s 927
* 2226 5
s 2227
= 305 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 112
= 17 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 2241 89
imp 2225 2242
imp 2243 89
imp 2244 89
imp 259 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 1683
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 1668 2258
imp 1276 2259
imp 2260 89
imp 2217 2261
imp 2262 89
imp 2263 89
imp 2216 2264
imp 2265 89
imp 1631 2266
imp 1625 2267
imp 2164 2268
imp 1679 1802
imp 1673 2270
imp 1712 2271
all 2272
imp 1983 1896
imp 337 2274
imp 1818 2275
all 2276
all 2277
spec 1495 112 1577
spec 2278 1519 2279
spec 2273 6 2280
spec 2269 1080 2281
= 2029 2139
imp 2283 89
all 2284
imp 2285 89
+ 2144 2023
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2286 2292
imp 2293 89
imp 2294 89
imp 2136 2295
imp 2296 89
imp 2297 89
imp 259 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 1246 2306
* 112 280
s 2308
+ 2309 1
= 2310 940
imp 2311 89
all 2312
imp 2313 89
+ 945 2308
= 17 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2314 2320
imp 2321 89
imp 2322 89
imp 1952 2323
imp 2324 89
imp 2325 89
imp 259 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 1712 2334
all 2335
spec 968 112 1577
spec 2336 5 2337
spec 2307 1 2338
mp 333 2339 1577
mp 2214 2282 2340
= 128 127
imp 2342 89
all 2343
imp 2344 89
= 25 127
imp 2346 89
all 2347
imp 2348 89
= 1277 5
imp 2350 89
all 2351
imp 2352 89
* 17 389
+ 2354 1
* 127 5
= 2355 2356
imp 2357 89
all 2358
imp 2359 89
imp 2353 2360
imp 2349 2361
= 113 389
imp 2363 89
all 2364
imp 2365 89
+ 518 1
* 389 5
= 2367 2368
imp 2369 89
all 2370
imp 2371 89
imp 108 2372
imp 2366 2373
all 2374
spec 157 1 1577
spec 156 17 2376
spec 2375 112 2377
spec 2362 112 2378
mp 337 2379 1577
spec 92 112 1577
mp 2345 2380 2381
mp 2187 2341 2382
= 722 2354
imp 2384 89
all 2385
imp 2386 89
* 2354 5
= 1627 2388
imp 2389 89
all 2390
imp 2391 89
imp 2353 2392
imp 1263 2393
imp 2387 2394
= 1334 2188
imp 2396 89
all 2397
imp 2398 89
* 389 17
s 2400
+ 2401 1
* 2188 5
= 2402 2403
imp 2404 89
all 2405
imp 2406 89
imp 108 2407
imp 237 2408
imp 2399 2409
all 2410
+ 927 1
= 2412 112
imp 2413 89
all 2414
imp 2415 89
* 260 17
s 2417
+ 2418 1
= 2419 148
imp 2420 89
all 2421
imp 2422 89
imp 108 2423
imp 237 2424
imp 2416 2425
all 2426
all 2427
spec 1512 17 1577
spec 2428 1080 2429
spec 2411 112 2430
spec 2395 112 2431
mp 342 2432 1577
= 233 227
imp 2434 89
all 2435
imp 2436 89
= 228 5
imp 2438 89
all 2439
imp 2440 89
imp 2441 369
imp 2437 2442
imp 108 369
imp 237 2444
all 2445
spec 125 51 1577
spec 2446 227 2447
spec 2443 112 2448
spec 102 51 1577
mp 2437 2449 2450
mp 1432 2451 1577
mp 529 2433 2452
mp 2345 2453 2381
mp 2182 2383 2454
intro 2455
mp 342 1577 1577
intro 2457
intro 2458
mp 344 1577 2459
intro 2460
dne 2461
mp 342 2456 2462
intro 2463
mp 337 1577 1577
intro 2465
intro 2466
mp 344 1577 2467
intro 2468
dne 2469
mp 337 2464 2470
intro 2471
mp 345 1577 1577
intro 2473
intro 2474
mp 347 1577 2475
intro 2476
dne 2477
mp 345 2472 2478
intro 2479
mp 333 1577 1577
intro 2481
intro 2482
mp 347 1577 2483
intro 2484
dne 2485
mp 333 2480 2486
intro 2487
mp 348 2488 1577
mp 2177 1577 2489
intro 2490
gen 2491
mp 350 2125 2492
intro 2493
dne 2494
intro 2495
intro 2496
intro 2497
gen 2498
gen 2499
gen 2500
mp 1571 2091 2501
intro 2502
* 306 17
+ 2504 1
= 2505 148
imp 2506 89
all 2507
imp 2508 89
= 1502 2504
imp 2510 89
all 2511
imp 2512 89
* 723 112
= 1162 2514
imp 2515 89
all 2516
imp 2517 89
+ 2514 1
= 2519 5
imp 2520 89
all 2521
imp 2522 89
= 1162 5
imp 2524 89
all 2525
imp 2526 89
imp 2523 2527
imp 2518 2528
* 260 127
s 2530
+ 2531 1
= 2532 17
imp 2533 89
all 2534
imp 2535 89
= 2532 5
imp 2537 89
all 2538
imp 2539 89
imp 108 2540
imp 2536 2541
all 2542
* 304 5
s 148
spec 125 2545 1577
spec 2543 2544 2546
spec 2529 70 2547
+ 146 51
+ 2549 1
= 2550 2504
imp 2551 89
all 2552
imp 2553 89
= 1502 2549
imp 2555 89
all 2556
imp 2557 89
+ 1160 51
= 1162 2559
imp 2560 89
all 2561
imp 2562 89
+ 2559 1
= 2564 5
imp 2565 89
all 2566
imp 2567 89
imp 2568 2527
imp 2563 2569
+ 148 51
spec 2543 2571 2546
spec 2570 2544 2572
= 2545 2571
= 1501 1
imp 2575 2527
spec 110 2545 1577
spec 2576 2571 2577
+ 51 1393
= 1 2549
= 2549 1
+ 1393 51
* 17 127
+ 2583 1
+ 1 2583
= 2584 2585
spec 15 1393 1577
spec 2586 51 2587
= 2549 1573
* 127 1
* 1 127
= 2590 2591
spec 66 112 1577
spec 2592 5 2593
refl 2571
law 2595
subst 2589 148 1393 2594 2596
subst 2581 2582 2579 2588 2597
subst 2580 2571 2579 2598 2596
s 1393
+ 2583 51
= 1 2601
= 2601 1
+ 1393 0
s 2604
+ 2583 0
s 2606
= 2607 193
add0 1393
law 2609
refl 2605
law 2611
subst 2608 2604 1393 2610 2612
addS 1393 0
law 2614
subst 2603 2605 2600 2613 2615
refl 2582
law 2617
subst 2602 2582 2600 2616 2618
= 1501 193
refl 2545
law 2621
subst 2620 148 1393 2594 2622
subst 2575 2600 2582 2619 2623
subst 2575 2582 2579 2588 2624
subst 2575 2579 2571 2599 2625
mp 2574 2578 2626
mp 2558 2573 2627
+ 146 17
+ 2629 1
= 2630 2504
imp 2631 89
all 2632
imp 2633 89
= 2550 2629
imp 2635 89
all 2636
imp 2637 89
+ 1160 112
= 2564 2639
imp 2640 89
all 2641
imp 2642 89
+ 2639 1
= 2644 5
imp 2645 89
all 2646
imp 2647 89
imp 2648 2568
imp 2643 2649
+ 2530 51
+ 2651 1
= 2652 17
imp 2653 89
all 2654
imp 2655 89
= 2652 5
imp 2657 89
all 2658
imp 2659 89
imp 108 2660
imp 2656 2661
all 2662
+ 148 5
spec 125 2571 1577
spec 2663 2664 2665
spec 2650 2544 2666
= 147 146
imp 2668 89
all 2669
imp 2670 89
+ 1160 1
= 2672 1160
imp 2673 89
all 2674
imp 2675 89
+ 1160 5
= 2564 2677
imp 2678 89
all 2679
imp 2680 89
imp 369 2681
imp 2676 2682
+ 2530 1
= 2684 2530
imp 2685 89
all 2686
imp 2687 89
+ 2530 17
+ 2689 1
+ 2530 5
= 2690 2691
imp 2692 89
all 2693
imp 2694 89
imp 108 2695
imp 2688 2696
all 2697
* 683 389
+ 2699 1
= 2700 112
imp 2701 89
all 2702
imp 2703 89
+ 2699 17
+ 2705 1
= 2706 135
imp 2707 89
all 2708
imp 2709 89
imp 108 2710
imp 2704 2711
all 2712
all 2713
spec 144 148 1577
spec 2714 148 2715
spec 2698 51 2716
spec 2683 5 2717
spec 92 148 1577
mp 2671 2718 2719
mp 237 2720 1577
mp 2638 2667 2721
= 2664 2544
= 2629 1
imp 2724 2648
spec 110 2664 1577
spec 2725 2544 2726
+ 5 1393
= 1 2504
= 2504 1
+ 51 112
* 2731 5
+ 51 127
* 2733 17
= 2734 1
+ 245 148
* 51 17
+ 2737 146
= 2738 1
+ 5 148
+ 17 146
= 2741 25
refl 2740
law 2743
subst 2742 148 1393 2594 2744
+ 1 146
= 2738 2746
spec 56 5 1577
refl 2736
law 2749
subst 2747 245 5 2748 2750
subst 2739 2740 2728 2745 2751
* 2733 1
+ 55 2590
= 2753 2754
+ 51 5
* 2756 1
+ 55 59
= 2757 2758
all 2759
spec 80 51 1577
spec 2760 112 2761
spec 2755 5 2762
subst 2735 2736 2728 2752 2763
* 1 17
= 2504 2765
= 306 1
+ 112 51
+ 1 127
= 128 2769
spec 15 112 1577
spec 2770 51 2771
+ 127 51
= 1 2773
= 2773 1
+ 112 0
s 2776
+ 127 0
s 2778
= 2779 193
add0 112
law 2781
refl 2777
law 2783
subst 2780 2776 112 2782 2784
addS 112 0
law 2786
subst 2775 2777 304 2785 2787
refl 2768
law 2789
subst 2774 2768 304 2788 2790
subst 2767 2768 2731 2772 2791
refl 2544
law 2793
subst 2766 304 2731 2792 2794
subst 2730 2732 2728 2764 2795
subst 2729 2544 2728 2796 2794
+ 1393 5
spec 2586 5 2587
= 2629 42
refl 2664
law 2801
subst 2800 148 1393 2594 2802
subst 2724 2798 2728 2799 2803
subst 2724 2728 2544 2797 2804
mp 2723 2727 2805
mp 2634 2722 2806
mp 2554 2628 2807
mp 2513 2548 2808
= 1334 127
imp 2810 89
all 2811
imp 2812 89
= 2519 2356
imp 2814 89
all 2815
imp 2816 89
imp 121 2817
imp 2813 2818
= 2412 389
imp 2820 89
all 2821
imp 2822 89
* 927 17
+ 2824 1
= 2825 2368
imp 2826 89
all 2827
imp 2828 89
imp 108 2829
imp 2823 2830
all 2831
+ 2129 1
= 2833 112
imp 2834 89
all 2835
imp 2836 89
* 2129 17
+ 2838 1
= 2839 148
imp 2840 89
all 2841
imp 2842 89
imp 108 2843
imp 2837 2844
all 2845
all 2846
spec 157 304 1577
spec 2847 17 2848
spec 2832 5 2849
spec 2819 1 2850
mp 1500 2851 1577
mp 108 2852 1577
mp 2509 2809 2853
intro 2854
intro 2855
intro 2856
gen 2857
gen 2858
gen 2859
gen 2860
mp 1513 2503 2861
intro 2862
imp 1436 1355
imp 533 2864
imp 1246 2865
imp 529 2866
imp 1276 2867
= 127 0
imp 2869 243
= 8 260
imp 2871 89
all 2872
imp 2873 89
= 2412 897
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2874 2879
imp 2880 89
imp 2881 89
imp 1774 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 1263 2887
imp 1739 2888
imp 2889 89
imp 2870 2890
imp 2891 89
imp 2892 89
imp 1733 2893
imp 2894 89
imp 1338 2895
imp 1333 2896
imp 1712 2897
imp 1263 2898
imp 1739 2899
all 2900
imp 658 2276
imp 1844 2902
all 2903
all 2904
spec 1491 112 1577
spec 2905 17 2906
spec 2901 5 2907
spec 2868 1 2908
mp 1432 2909 1577
spec 2446 1 2447
spec 2445 17 2911
imp 1246 369
imp 1712 369
all 2914
spec 1258 112 1577
mp 529 2916 2452
spec 2915 5 2917
spec 2913 1 2918
mp 333 2919 1577
mp 369 2912 2920
mp 337 2921 1577
mp 658 2910 2922
mp 333 2923 1577
mp 337 2924 1577
mp 342 2925 1577
intro 2926
imp 1436 1276
imp 533 2928
= 169 975
imp 2930 89
all 2931
imp 2932 89
imp 2933 1739
imp 204 2934
all 2935
spec 1482 112 1577
spec 2936 17 2937
spec 2929 1 2938
mp 337 2939 1577
mp 342 2940 1577
mp 1432 2927 2941
intro 2942
intro 2943
intro 2944
gen 2945
gen 2946
gen 2947
gen 2948
mp 1496 2863 2949
intro 2950
= 228 51
imp 2952 89
all 2953
imp 2954 89
spec 181 51 1577
imp 2353 2441
imp 1276 2957
imp 108 2441
imp 1384 2959
all 2960
spec 125 227 1577
spec 2961 112 2962
spec 2958 51 2963
mp 1432 2964 1577
mp 1426 2965 1577
mp 2955 2956 2966
intro 2967
dne 2968
intro 2969
mp 1427 1577 2970
spec 181 0 1577
= 113 0
imp 2973 89
all 2974
imp 2975 89
imp 794 369
imp 529 2977
spec 2446 17 2447
spec 2978 0 2979
mp 658 2980 1577
= 112 1
imp 2982 794
spec 110 17 1577
spec 2983 0 2984
mp 1282 2985 1577
mp 2976 2981 2986
mp 1388 2972 2987
intro 2988
dne 2989
intro 2990
mp 1428 1577 2991
spec 1443 1 1577
mp 342 2465 1577
intro 2994
mp 345 2481 2995
intro 2996
mp 348 2993 2997
intro 2998
intro 2999
intro 3000
mp 1447 2992 3001
intro 3002
mp 1450 2971 3003
intro 3004
intro 3005
intro 3006
intro 3007
intro 3008
intro 3009
gen 3010
gen 3011
gen 3012
gen 3013
mp 1492 2951 3014
intro 3015
imp 241 89
imp 794 89
= 7 127
imp 3019 89
all 3020
imp 3021 89
imp 3018 3022
spec 221 17 1577
spec 3023 51 3024
= 169 17
imp 3026 89
all 3027
imp 3028 89
spec 181 5 1577
+ 1393 1
= 3031 17
imp 3032 89
all 3033
imp 3034 89
= 305 2583
imp 3036 89
all 3037
imp 3038 89
= 2584 5
imp 3040 89
all 3041
imp 3042 89
= 305 5
imp 3044 89
all 3045
imp 3046 89
imp 3043 3047
imp 3039 3048
= 722 17
imp 3050 89
all 3051
imp 3052 89
imp 108 1363
imp 3053 3054
all 3055
spec 125 6 1577
spec 3056 2765 3057
spec 3049 5 3058
mp 1478 3059 1577
= 3031 5
imp 3061 89
all 3062
imp 3063 89
= 2584 17
imp 3065 89
all 3066
imp 3067 89
imp 108 3043
imp 3068 3069
+ 935 1
= 3071 17
imp 3072 89
all 3073
imp 3074 89
= 3071 5
imp 3076 89
all 3077
imp 3078 89
imp 108 3079
imp 3075 3080
all 3081
spec 125 2765 1577
spec 3082 1 3083
spec 3070 5 3084
= 3031 1393
imp 3086 89
all 3087
imp 3088 89
= 2584 2583
imp 3090 89
all 3091
imp 3092 89
imp 3043 3043
imp 3093 3094
spec 3082 2765 3083
spec 3095 1 3096
= 2765 2765
= 1393 1
imp 3099 3043
spec 110 2765 1577
spec 3100 2765 3101
refl 2765
law 3103
mp 3098 3102 3104
mp 3089 3097 3105
* 5 51
+ 3107 1
= 3108 5
imp 3109 89
all 3110
imp 3111 89
= 3031 3107
imp 3113 89
all 3114
imp 3115 89
* 17 51
= 2584 3117
imp 3118 89
all 3119
imp 3120 89
+ 3117 1
= 3122 5
imp 3123 89
all 3124
imp 3125 89
imp 3126 3043
imp 3121 3127
spec 3082 52 3083
spec 3128 1 3129
= 25 17
imp 3131 89
all 3132
imp 3133 89
= 2584 69
imp 3135 89
all 3136
imp 3137 89
imp 794 3138
imp 3134 3139
= 113 112
imp 3141 89
all 3142
imp 3143 89
= 2367 148
imp 3145 89
all 3146
imp 3147 89
imp 108 3148
imp 3144 3149
all 3150
spec 156 1 2376
spec 3151 17 3152
spec 3140 51 3153
spec 92 1 1577
mp 92 3154 3155
mp 241 3156 1577
mp 3116 3130 3157
= 3107 1
imp 3159 3126
spec 110 52 1577
spec 3160 1 3161
spec 53 1 1577
mp 53 3162 3163
mp 3112 3158 3164
mp 3064 3106 3165
mp 3064 3085 3166
mp 204 3167 1577
mp 3035 3060 3168
mp 3029 3030 3169
intro 3170
mp 3017 3025 3171
intro 3172
intro 3173
gen 3174
gen 3175
gen 3176
mp 1483 3016 3177
intro 3178
imp 1426 89
imp 1282 89
imp 337 1572
imp 121 3182
spec 214 5 1577
spec 3183 1 3184
imp 219 89
spec 225 1 1577
spec 224 5 3187
imp 1947 1939
imp 529 3189
imp 1276 3190
imp 2000 1992
imp 237 3192
imp 1739 3193
all 3194
spec 364 112 1577
spec 3195 17 3196
spec 3191 5 3197
mp 1432 3198 1577
mp 658 3199 1577
mp 1453 3200 1577
= 722 127
imp 3202 89
all 3203
imp 3204 89
spec 181 112 1577
= 1334 17
imp 3207 89
all 3208
imp 3209 89
= 1334 5
imp 3211 89
all 3212
imp 3213 89
imp 108 3214
imp 3210 3215
= 2412 17
imp 3217 89
all 3218
imp 3219 89
= 2412 5
imp 3221 89
all 3222
imp 3223 89
imp 108 3224
imp 3220 3225
all 3226
spec 125 304 1577
spec 3227 1 3228
spec 3216 112 3229
imp 1281 243
imp 1284 243
imp 1049 1302
all 3233
all 3234
imp 3235 1068
imp 3236 89
imp 3237 89
imp 259 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 1342
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 529 3251
imp 1276 3252
imp 3253 89
imp 3232 3254
imp 3255 89
imp 3256 89
imp 3231 3257
imp 3258 89
imp 1732 1282
imp 2869 1282
imp 1202 1760
all 3262
all 3263
imp 3264 1318
imp 3265 89
imp 3266 89
imp 259 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 2882
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 1263 3280
imp 1739 3281
imp 3282 89
imp 3261 3283
imp 3284 89
imp 3285 89
imp 3260 3286
imp 3287 89
= 305 127
imp 3289 89
all 3290
imp 3291 89
imp 1329 3214
imp 3292 3293
imp 3288 3294
imp 1263 3295
imp 1739 3296
= 233 260
imp 3298 89
all 3299
imp 3300 89
imp 1839 1284
= 389 0
imp 3303 1284
= 169 862
imp 3305 89
all 3306
imp 3307 89
imp 3308 1861
all 3309
all 3310
* 2129 5
s 3312
= 305 3313
imp 3314 89
all 3315
imp 3316 89
* 1 3313
+ 3318 112
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3317 3324
imp 3325 89
imp 3326 89
imp 3311 3327
imp 3328 89
imp 3329 89
imp 259 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
= 8 683
imp 3339 89
all 3340
imp 3341 89
= 2833 281
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3342 3347
imp 3348 89
imp 3349 89
imp 3338 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3301 3355
imp 1844 3356
imp 3357 89
imp 3304 3358
imp 3359 89
imp 3360 89
imp 3302 3361
imp 3362 89
imp 1818 3224
imp 3053 3364
imp 3363 3365
imp 3301 3366
imp 1844 3367
all 3368
= 228 280
imp 3370 89
all 3371
imp 3372 89
= 233 683
imp 3374 89
all 3375
imp 3376 89
+ 280 1
= 3378 51
imp 3379 89
all 3380
imp 3381 89
imp 3382 1282
= 260 0
imp 3384 1282
v n13
* 5 3386
s 3387
+ 3388 1
= 3389 286
imp 3390 89
all 3391
imp 3392 89
+ 291 3387
= 127 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
imp 279 3401
imp 1202 3402
all 3403
all 3404
imp 3405 1318
imp 3406 89
imp 3407 89
imp 259 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
= 8 280
imp 3417 89
all 3418
imp 3419 89
+ 2218 1
= 3421 1122
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
imp 3428 89
imp 3416 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3377 3434
imp 3373 3435
imp 3436 89
imp 3385 3437
imp 3438 89
imp 3439 89
imp 3383 3440
imp 3441 89
= 2833 5
imp 3443 89
all 3444
imp 3445 89
imp 1911 3446
imp 1359 3447
imp 3442 3448
imp 3377 3449
imp 3373 3450
all 3451
all 3452
= 228 862
imp 3454 89
all 3455
imp 3456 89
+ 862 1
= 3458 51
imp 3459 89
all 3460
imp 3461 89
imp 3462 1282
v n14
* 5 3464
s 3465
+ 3466 1
= 3467 286
imp 3468 89
all 3469
imp 3470 89
+ 291 3465
= 127 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 279 3479
imp 1202 3480
all 3481
all 3482
imp 3483 1318
imp 3484 89
imp 3485 89
imp 259 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
= 1334 1287
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 1333 3499
imp 3500 89
imp 3501 89
imp 3494 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 529 3507
imp 3457 3508
imp 3509 89
imp 1285 3510
imp 3511 89
imp 3512 89
imp 3463 3513
imp 3514 89
imp 264 3402
all 3516
all 3517
imp 3518 322
imp 3519 89
imp 3520 89
imp 259 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 1363
imp 1359 3530
imp 3515 3531
imp 529 3532
imp 3457 3533
all 3534
all 3535
all 3536
spec 1372 127 1577
spec 3537 112 3538
spec 3453 5 3539
spec 3369 17 3540
spec 3297 1 3541
mp 1276 3542 1577
mp 529 3543 1577
mp 3259 3544 1577
mp 879 3545 1577
mp 1246 3546 1577
mp 1363 3230 3547
mp 533 3548 1577
mp 3205 3206 3549
intro 3550
mp 1436 1577 1577
intro 3552
intro 3553
mp 1438 1577 3554
intro 3555
dne 3556
mp 1436 3551 3557
intro 3558
mp 533 1577 1577
intro 3560
intro 3561
mp 1438 1577 3562
intro 3563
dne 3564
mp 533 3559 3565
intro 3566
mp 1439 1577 1577
intro 3568
intro 3569
mp 1441 1577 3570
intro 3571
dne 3572
mp 1439 3567 3573
intro 3574
mp 1246 1577 1577
intro 3576
intro 3577
mp 1441 1577 3578
intro 3579
dne 3580
mp 1246 3575 3581
intro 3582
mp 1442 3583 1577
mp 89 1577 3584
intro 3585
gen 3586
mp 1444 3201 3587
intro 3588
dne 3589
intro 3590
mp 3186 3188 3591
mp 108 3185 3592
imp 3047 89
imp 3594 337
spec 225 5 1577
spec 3595 1 3596
spec 3191 1 3197
mp 1432 3598 1577
mp 658 3599 1577
mp 1468 3600 1577
imp 1732 1284
imp 2869 1284
imp 3308 1760
all 3604
all 3605
imp 3606 3327
imp 3607 89
imp 3608 89
imp 259 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 2882
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 1263 3622
imp 1739 3623
imp 3624 89
imp 3603 3625
imp 3626 89
imp 3627 89
imp 3602 3628
imp 3629 89
imp 3246 3214
imp 1500 3631
imp 3630 3632
imp 1263 3633
imp 1739 3634
imp 1839 2869
imp 3303 2869
= 169 1286
imp 3638 89
all 3639
imp 3640 89
imp 3641 1861
all 3642
all 3643
* 2218 5
s 3645
= 305 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 112
= 17 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
imp 3659 89
imp 3644 3660
imp 3661 89
imp 3662 89
imp 259 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 3350
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3301 3676
imp 1844 3677
imp 3678 89
imp 3637 3679
imp 3680 89
imp 3681 89
imp 3636 3682
imp 3683 89
imp 3210 3364
imp 3684 3685
imp 3301 3686
imp 1844 3687
all 3688
spec 3453 17 3539
spec 3689 5 3690
spec 3635 1 3691
mp 1276 3692 1577
mp 529 3693 1577
mp 1355 3694 1577
mp 1359 3695 1577
mp 1151 3696 1577
mp 1363 3230 3697
mp 533 3698 1577
mp 3205 3206 3699
intro 3700
mp 1436 3701 3557
intro 3702
mp 533 3703 3565
intro 3704
mp 1456 1577 3570
intro 3706
dne 3707
mp 1439 3705 3708
intro 3709
mp 1151 1577 1577
intro 3711
intro 3712
mp 1456 1577 3713
intro 3714
dne 3715
mp 1151 3710 3716
intro 3717
mp 1457 3718 1577
mp 89 1577 3719
intro 3720
gen 3721
mp 1459 3601 3722
intro 3723
dne 3724
intro 3725
mp 223 3597 3726
mp 204 3593 3727
intro 3728
mp 658 3729 2078
intro 3730
imp 2353 89
= 7 389
imp 3733 89
all 3734
imp 3735 89
imp 3732 3736
spec 221 112 1577
spec 3737 51 3738
mp 3180 3739 1577
mp 1432 3731 3740
mp 104 1577 3741
intro 3742
= 1 5
= 233 390
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 1392 3749
imp 3750 89
imp 3751 89
imp 1151 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 1388 3757
imp 1432 3758
imp 3759 89
imp 1380 3760
imp 3761 89
imp 3762 89
imp 1454 3763
imp 3764 89
= 233 975
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 1392 3770
imp 3771 89
imp 3772 89
imp 1712 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 1388 3778
imp 1276 3779
imp 3780 89
imp 1380 3781
imp 3782 89
imp 3783 89
imp 1697 3784
imp 3785 89
imp 3786 191
spec 1416 112 1577
spec 3787 1 3788
imp 191 243
imp 2933 89
imp 204 3791
imp 3792 89
imp 3793 89
imp 3246 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 369 3799
imp 1276 3800
imp 3801 89
imp 3790 3802
imp 3803 89
imp 3804 89
imp 3231 3805
imp 3806 89
subst 3807 17 0 1577 1577
mp 3765 3789 3808
refl 1
law 3810
subst 3744 1 0 3809 3811
imp 1379 243
imp 1246 3752
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 1388 3818
imp 1432 3819
imp 3820 89
imp 3813 3821
imp 3822 89
imp 3823 89
imp 1427 3824
imp 3825 89
spec 3787 5 3788
imp 191 1282
imp 1329 3794
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 369 3833
imp 1276 3834
imp 3835 89
imp 3828 3836
imp 3837 89
imp 3838 89
imp 1283 3839
imp 3840 89
subst 3841 17 0 1577 1577
mp 3826 3827 3842
subst 1572 0 1 3812 3843
mp 104 1577 3844
intro 3845
mp 3181 3743 3846
intro 3847
dne 3848
mp 104 1577 3849
intro 3850
imp 1947 191
imp 1281 3852
imp 2000 191
imp 1732 3854
all 3855
spec 1421 112 1577
spec 3856 17 3857
spec 3853 1 3858
mp 1426 3859 1577
mp 1468 3860 1577
subst 3744 1 0 3861 3811
spec 3853 5 3858
mp 1426 3863 1577
mp 1453 3864 1577
subst 1572 0 1 3862 3865
mp 104 1577 3866
intro 3867
mp 3180 3851 3868
intro 3869
dne 3870
intro 3871
intro 3872
gen 3873
gen 3874
gen 3875
gen 3876
mp 1474 3179 3877
intro 3878
mp 242 1577 1577
intro 3880
intro 3881
mp 358 1577 3882
intro 3883
dne 3884
mp 241 3885 1577
intro 3886
intro 3887
gen 3888
gen 3889
gen 3890
mp 1422 3879 3891
intro 3892
mp 1411 1577 1577
intro 3894
intro 3895
mp 1413 1577 3896
intro 3897
dne 3898
mp 1380 1577 1577
intro 3900
intro 3901
mp 1410 3899 3902
intro 3903
dne 3904
mp 1379 3905 2074
intro 3906
gen 3907
gen 3908
mp 1417 3893 3909
intro 3910
imp 2869 191
imp 1818 2882
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 1263 3917
imp 1739 3918
imp 3919 89
imp 3912 3920
imp 3921 89
imp 3922 89
imp 1803 3923
imp 3924 89
imp 3925 3917
imp 1263 3926
imp 1739 3927
= 305 281
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 337 3933
imp 3934 89
imp 3935 89
imp 1911 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 237 3941
imp 1844 3942
imp 3943 89
imp 244 3944
imp 3945 89
imp 3946 89
imp 1897 3947
imp 3948 89
imp 3949 3941
imp 237 3950
imp 1844 3951
all 3952
spec 364 127 1577
spec 3953 112 3954
spec 3928 17 3955
mp 1276 3956 1577
mp 529 3957 1577
mp 1355 3958 1577
+ 975 1
= 3960 17
imp 3961 89
all 3962
imp 3963 89
* 17 683
= 2412 3965
imp 3966 89
all 3967
imp 3968 89
+ 3965 1
= 3970 5
imp 3971 89
all 3972
imp 3973 89
imp 3974 3224
imp 3969 3975
= 2833 17
imp 3977 89
all 3978
imp 3979 89
imp 108 3446
imp 3980 3981
all 3982
* 1 389
spec 125 306 1577
spec 3983 3984 3985
spec 3976 5 3986
mp 1338 3987 1577
imp 3235 1104
imp 3989 89
imp 3990 89
imp 259 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
= 2310 2228
imp 4000 89
all 4001
imp 4002 89
+ 2233 2308
= 17 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
imp 4011 89
imp 2225 4012
imp 4013 89
imp 4014 89
imp 259 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
s 862
= 169 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 1760
all 4029
all 4030
* 127 862
s 4032
+ 4033 1
s 2129
* 4035 5
s 4036
= 4034 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 4032
= 17 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
imp 4050 89
imp 4031 4051
imp 4052 89
imp 4053 89
imp 259 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 3275 3974
imp 4062 4063
imp 2813 4064
imp 3377 4065
= 233 280
imp 4067 89
all 4068
imp 4069 89
s 1286
= 169 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 1861
all 4076
all 4077
s 2218
* 4079 5
s 4080
= 722 4081
imp 4082 89
all 4083
imp 4084 89
* 1 4081
+ 4086 127
= 17 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4085 4092
imp 4093 89
imp 4094 89
imp 4078 4095
imp 4096 89
imp 4097 89
imp 259 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 3338 108
imp 4106 4107
imp 2823 4108
imp 4070 4109
all 4110
= 233 862
imp 4112 89
all 4113
imp 4114 89
s 1744
= 169 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 3402
all 4121
all 4122
s 4024
* 4124 5
s 4125
= 722 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 127
= 17 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 4139 89
imp 4123 4140
imp 4141 89
imp 4142 89
imp 259 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 1049 3402
all 4152
all 4153
imp 4154 1068
imp 4155 89
imp 4156 89
imp 259 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 108
imp 4151 4166
imp 2837 4167
imp 4115 4168
all 4169
all 4170
= 233 1286
imp 4172 89
all 4173
imp 4174 89
imp 3483 1221
imp 4176 89
imp 4177 89
imp 259 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 1049 3480
all 4187
all 4188
imp 4189 1068
imp 4190 89
imp 4191 89
imp 259 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 108
imp 4186 4201
imp 132 4202
imp 4175 4203
all 4204
all 4205
all 4206
spec 1271 389 1577
spec 4207 304 4208
spec 4171 17 4209
spec 4111 3984 4210
spec 4066 5 4211
spec 2443 389 2448
mp 2437 4213 2450
mp 1739 4214 1577
mp 3301 4212 4215
mp 1500 4216 1577
* 112 862
s 4218
+ 4219 1
= 4220 4037
imp 4221 89
all 4222
imp 4223 89
+ 4042 4218
= 17 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 4232 89
imp 4031 4233
imp 4234 89
imp 4235 89
imp 259 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 3617 4244
imp 931 1861
all 4246
all 4247
* 112 1286
s 4249
+ 4250 1
= 4251 940
imp 4252 89
all 4253
imp 4254 89
+ 945 4249
= 17 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4255 4261
imp 4262 89
imp 4263 89
imp 4248 4264
imp 4265 89
imp 4266 89
imp 259 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 1911 4275
all 4276
spec 968 389 1577
spec 4277 112 4278
spec 4245 1 4279
mp 1329 4280 1577
mp 4023 4217 4281
mp 3999 4282 1577
mp 3964 3988 4283
intro 4284
mp 1338 1577 1577
intro 4286
intro 4287
mp 1340 1577 4288
intro 4289
dne 4290
mp 1338 4285 4291
intro 4292
mp 1333 1577 1577
intro 4294
intro 4295
mp 1340 1577 4296
intro 4297
dne 4298
mp 1333 4293 4299
intro 4300
mp 1341 1577 1577
intro 4302
intro 4303
mp 1343 1577 4304
intro 4305
dne 4306
mp 1341 4301 4307
intro 4308
mp 1329 1577 1577
intro 4310
intro 4311
mp 1343 1577 4312
intro 4313
dne 4314
mp 1329 4309 4315
intro 4316
mp 1344 4317 1577
mp 3210 1577 4318
intro 4319
gen 4320
mp 1346 3959 4321
intro 4322
dne 4323
intro 4324
intro 4325
intro 4326
intro 4327
intro 4328
gen 4329
gen 4330
gen 4331
gen 4332
gen 4333
mp 1373 3911 4334
intro 4335
= 435 5
imp 4337 89
all 4338
imp 4339 89
imp 192 121
imp 4340 4341
spec 383 5 1577
spec 4342 1 4343
= 1277 127
imp 4345 89
all 4346
imp 4347 89
imp 3308 1302
all 4349
all 4350
= 1334 3313
imp 4352 89
all 4353
imp 4354 89
+ 3318 389
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4355 4361
imp 4362 89
imp 4363 89
imp 4351 4364
imp 4365 89
imp 4366 89
imp 259 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 1329 4340
imp 4375 4376
imp 4348 4377
= 1728 389
imp 4379 89
all 4380
imp 4381 89
imp 3641 1760
all 4383
all 4384
= 722 3646
imp 4386 89
all 4387
imp 4388 89
+ 3651 127
= 17 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
imp 4385 4398
imp 4399 89
imp 4400 89
imp 259 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 3617 380
imp 4409 4410
imp 4382 4411
all 4412
= 1835 112
imp 4414 89
all 4415
imp 4416 89
= 169 1744
imp 4418 89
all 4419
imp 4420 89
imp 4421 1861
all 4422
all 4423
* 4024 5
s 4425
= 722 4426
imp 4427 89
all 4428
imp 4429 89
* 1 4426
+ 4431 127
= 17 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4430 4437
imp 4438 89
imp 4439 89
imp 4424 4440
imp 4441 89
imp 4442 89
imp 259 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 1875 380
imp 4451 4452
imp 4417 4453
all 4454
all 4455
imp 3405 1221
imp 4457 89
imp 4458 89
imp 259 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4165 380
imp 4467 4468
imp 132 4469
all 4470
all 4471
all 4472
spec 1253 127 1577
spec 4473 112 4474
spec 4456 17 4475
spec 4413 5 4476
spec 4378 1 4477
mp 132 4478 1577
mp 1232 4479 1577
mp 1246 4480 1577
mp 380 4344 4481
imp 369 2066
spec 189 0 1577
spec 4483 1 4484
imp 1329 369
imp 1818 369
all 4487
spec 1258 127 1577
mp 1263 4489 1577
spec 4488 17 4490
spec 4486 1 4491
mp 1246 4492 1577
mp 369 4485 4493
subst 3744 1 0 1577 3811
mp 2065 4494 4495
intro 4496
mp 192 4482 4497
intro 4498
intro 4499
intro 4500
intro 4501
gen 4502
gen 4503
gen 4504
gen 4505
gen 4506
mp 1272 4336 4507
intro 4508
imp 1045 369
all 4510
imp 1256 4511
all 4512
imp 1017 369
all 4514
ind 1256
imp 388 912
all 4517
all 4518
imp 4519 1006
imp 4520 89
imp 4521 89
imp 259 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 1018
spec 1020 5 1577
spec 4531 1 4532
mp 1017 4533 1577
subst 3744 1 51 4534 3811
spec 92 51 1577
subst 369 51 1 4535 4536
intro 4537
gen 4538
mp 4515 4516 4539
imp 2133 300
all 4541
all 4542
imp 4543 2153
imp 4544 89
imp 4545 89
imp 259 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 1205 1318
imp 4555 89
imp 4556 89
imp 259 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
= 5 2591
imp 4566 89
imp 4565 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4554 4572
= 5 3984
imp 4574 89
imp 3246 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 1620 4580
all 4581
spec 1090 17 1577
spec 4582 5 4583
spec 4573 1 4584
mp 1045 4585 1577
= 1 17
mp 1081 1577 1577
intro 4588
intro 4589
mp 1083 1577 4590
intro 4591
dne 4592
refl 5
law 4594
subst 4587 5 1080 4593 4595
spec 433 1 1577
spec 432 112 4597
imp 4565 369
spec 4599 1 1577
mp 1079 1577 1577
intro 4601
intro 4602
mp 1083 1577 4603
intro 4604
dne 4605
mp 1079 4600 4606
mp 369 4598 4607
mp 529 4608 1577
subst 369 1080 5 4596 4609
mp 237 1577 4610
intro 4611
gen 4612
mp 1086 4586 4613
intro 4614
dne 4615
intro 4616
gen 4617
intro 4618
gen 4619
mp 4513 4540 4620
intro 4621
gen 4622
mp 1259 4509 4623
intro 4624
imp 1818 89
all 4626
imp 1911 89
all 4628
imp 4629 89
spec 973 389 1577
spec 4630 1 4631
= 2590 112
imp 4633 89
all 4634
imp 4635 89
* 389 1
= 4637 5
imp 4638 89
all 4639
imp 4640 89
imp 3606 4364
imp 4642 89
imp 4643 89
imp 259 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
* 260 112
s 4653
+ 4654 1
= 4655 3313
imp 4656 89
all 4657
imp 4658 89
+ 3318 4653
= 17 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4659 4665
imp 4666 89
imp 4667 89
imp 3606 4668
imp 4669 89
imp 4670 89
imp 259 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
* 683 127
s 4680
+ 4681 1
= 4682 3646
imp 4683 89
all 4684
imp 4685 89
+ 3651 4680
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4686 4692
imp 4693 89
imp 4694 89
imp 3644 4695
imp 4696 89
imp 4697 89
imp 259 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
= 2356 1
imp 3671 4707
imp 4706 4708
imp 4421 3402
all 4710
all 4711
imp 4712 4440
imp 4713 89
imp 4714 89
imp 259 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
= 305 4426
imp 4724 89
all 4725
imp 4726 89
+ 4431 112
= 17 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4727 4733
imp 4734 89
imp 4735 89
imp 4712 4736
imp 4737 89
imp 4738 89
imp 259 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 104
imp 4723 4748
all 4749
imp 4189 1104
imp 4751 89
imp 4752 89
imp 259 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4200 104
imp 4761 4762
all 4763
all 4764
spec 1120 260 1577
spec 4765 127 4766
spec 4750 435 4767
spec 4709 17 4768
imp 676 1861
all 4770
all 4771
s 2544
= 4682 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 4680
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
imp 4786 89
imp 4772 4787
imp 4788 89
imp 4789 89
imp 259 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
+ 1744 683
= 169 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 1861
all 4804
all 4805
* 683 112
s 4807
+ 4808 1
+ 862 389
s 4810
* 4811 5
s 4812
= 4809 4813
imp 4814 89
all 4815
imp 4816 89
* 1 4813
+ 4818 4807
= 17 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4817 4824
imp 4825 89
imp 4826 89
imp 4806 4827
imp 4828 89
imp 4829 89
imp 259 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 1875 4838
+ 1845 260
= 169 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 3402
all 4845
all 4846
* 280 112
s 4848
+ 4849 1
+ 1286 127
s 4851
* 4852 5
s 4853
= 4850 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 4848
= 17 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
imp 4867 89
imp 4847 4868
imp 4869 89
imp 4870 89
imp 259 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 3529 4879
all 4880
= 2412 3646
imp 4882 89
all 4883
imp 4884 89
+ 3651 260
= 17 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4885 4891
imp 4892 89
imp 4893 89
imp 4385 4894
imp 4895 89
imp 4896 89
imp 259 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4424 4736
imp 4906 89
imp 4907 89
imp 259 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 264 3480
all 4917
all 4918
imp 4919 322
imp 4920 89
imp 4921 89
imp 259 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
+ 3386 260
= 169 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 3480
all 4936
all 4937
+ 1744 127
s 4939
* 4940 5
s 4941
= 1162 4942
imp 4943 89
all 4944
imp 4945 89
* 1 4942
+ 4947 1160
= 17 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4946 4953
imp 4954 89
imp 4955 89
imp 4938 4956
imp 4957 89
imp 4958 89
imp 259 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4930 4967
all 4968
all 4969
imp 4916 4970
v n15
* 5 4972
s 4973
+ 4974 1
= 4975 286
imp 4976 89
all 4977
imp 4978 89
+ 291 4973
= 127 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4979 4985
imp 4986 89
imp 279 4987
imp 264 4988
all 4989
all 4990
imp 4991 322
imp 4992 89
imp 4993 89
imp 259 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 1156 4988
all 5003
all 5004
imp 5005 1180
imp 5006 89
imp 5007 89
imp 259 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5002 5016
all 5017
all 5018
imp 3529 5019
all 5020
spec 1197 260 1577
spec 5021 389 5022
spec 4971 112 5023
mp 4905 5024 1577
spec 4881 5 5025
spec 4839 1 5026
mp 1818 5027 1577
subst 4798 640 127 1577 5028
mp 4679 4769 5029
mp 4652 5030 1577
= 435 435
= 2590 2356
imp 5033 89
spec 5034 1 1577
refl 435
law 5036
mp 5032 5035 5037
intro 5038
subst 4641 435 17 5031 5039
mp 4636 1577 5040
intro 5041
gen 5042
mp 4627 4632 5043
intro 5044
dne 5045
mp 439 1577 5046
intro 5047
gen 5048
mp 131 1577 5049
intro 5050
dne 5051
intro 5052
intro 5053
intro 5054
gen 5055
gen 5056
gen 5057
gen 5058
gen 5059
mp 1254 4625 5060
intro 5061
+ 280 927
= 169 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 1137
all 5068
all 5069
+ 260 306
s 5071
* 5072 5
s 5073
= 1162 5074
imp 5075 89
all 5076
imp 5077 89
* 1 5074
+ 5079 1160
= 17 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5078 5085
imp 5086 89
imp 5087 89
imp 5070 5088
imp 5089 89
imp 5090 89
imp 259 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 1620 5099
all 5100
imp 1193 5101
all 5102
imp 388 300
all 5104
all 5105
imp 5106 1006
imp 5107 89
imp 5108 89
imp 259 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
+ 683 0
= 169 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 300
all 5123
all 5124
* 127 112
s 5126
+ 5127 1
+ 389 0
s 5129
* 5130 5
s 5131
= 5128 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 5126
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 89
imp 5125 5146
imp 5147 89
imp 5148 89
imp 259 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5117 5157
all 5158
ind 1193
+ 280 0
= 169 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 1137
all 5166
all 5167
+ 260 0
s 5169
* 5170 5
s 5171
= 305 5172
imp 5173 89
all 5174
imp 5175 89
* 1 5172
+ 5177 112
= 17 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5176 5183
imp 5184 89
imp 5185 89
imp 5168 5186
imp 5187 89
imp 5188 89
imp 259 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
= 1 69
= 70 17
imp 388 1137
all 5200
all 5201
imp 5202 1006
imp 5203 89
imp 5204 89
imp 259 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 1018
spec 1020 112 1577
spec 5214 1 5215
mp 5117 5216 1577
subst 3744 1 51 5217 3811
spec 53 5 1577
subst 5199 51 1 5218 5219
refl 59
law 5221
subst 5198 59 5 5220 5222
imp 676 1137
all 5224
all 5225
= 1334 4773
imp 5227 89
all 5228
imp 5229 89
+ 4778 389
= 17 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5230 5236
imp 5237 89
imp 5238 89
imp 5226 5239
imp 5240 89
imp 5241 89
imp 259 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
+ 17 0
= 1 2776
add0 17
law 5253
refl 5251
law 5255
subst 5252 5251 17 5254 5256
subst 5250 17 5251 5257 1577
subst 5197 5 59 5223 5258
intro 5259
gen 5260
mp 5159 5160 5261
imp 2133 1302
all 5263
all 5264
imp 5265 2153
imp 5266 89
imp 5267 89
imp 259 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
* 1 260
= 5 5277
imp 5278 89
imp 3275 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5276 5284
* 1 683
= 5 5286
imp 5287 89
imp 1875 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 2022 5293
all 5294
spec 1090 127 1577
spec 5295 5 5296
spec 5285 1 5297
mp 1620 5298 1577
+ 862 2129
= 169 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 1302
all 5305
all 5306
+ 683 723
s 5308
* 5309 5
s 5310
= 2532 5311
imp 5312 89
all 5313
imp 5314 89
* 1 5311
+ 5316 2530
= 17 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5315 5322
imp 5323 89
imp 5324 89
imp 5307 5325
imp 5326 89
imp 5327 89
imp 259 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
+ 1286 2218
= 169 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 1760
all 5342
all 5343
s 5063
* 5345 5
s 5346
= 305 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 112
= 17 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
imp 5360 89
imp 5344 5361
imp 5362 89
imp 5363 89
imp 259 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
* 435 389
* 2356 260
= 5374 1
* 112 3984
* 127 975
= 5377 2590
subst 4587 5 3984 1577 4595
refl 5376
law 5380
subst 5378 3984 5 5379 5381
* 1 935
= 1 5377
= 5377 1
* 1080 389
* 338 1
* 5 2590
= 5387 5388
spec 86 1 1577
spec 85 112 5390
spec 5389 389 5391
= 5374 5277
spec 2592 1 2593
refl 5373
law 5395
subst 5393 435 1080 5394 5396
= 1 5374
* 2356 1
* 127 59
= 5399 5400
* 2368 1
* 389 59
= 5402 5403
all 5404
spec 86 112 1577
spec 5405 1 5406
spec 5401 389 5407
subst 5398 5373 5376 5408 5396
subst 5385 5373 5386 5397 5409
subst 5385 5386 5383 5392 5410
subst 5384 5376 5383 5411 5381
subst 5375 5386 5383 5392 5397
subst 5375 5383 5376 5412 5413
subst 5375 5376 148 5382 5414
imp 676 1760
all 5416
all 5417
* 4680 862
s 5419
+ 5420 1
= 5421 4773
imp 5422 89
all 5423
imp 5424 89
+ 4778 5419
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 89
imp 5418 5434
imp 5435 89
imp 5436 89
imp 259 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
s 133
+ 127 168
+ 389 112
s 5448
= 5449 1
+ 17 127
+ 51 5451
+ 389 304
= 1 5453
= 5453 1
+ 51 17
+ 127 5456
+ 389 2731
= 5458 1
+ 51 133
+ 51 5448
= 5461 233
+ 1 389
= 1277 5463
spec 15 127 1577
spec 5464 17 5465
refl 5460
law 5467
subst 5462 133 5451 5466 5468
+ 389 233
+ 51 1277
= 5470 5471
+ 260 8
+ 5 1728
= 5473 5474
all 5475
spec 34 127 1577
spec 5476 51 5477
spec 5472 17 5478
subst 5459 5460 5452 5469 5479
= 5453 1277
= 304 1
+ 17 51
+ 1 112
= 113 5484
spec 15 17 1577
spec 5485 51 5486
= 1 2768
= 2768 1
s 5251
= 2777 193
refl 5490
law 5492
subst 5491 5251 17 5254 5493
addS 17 0
law 5495
subst 5489 5490 168 5494 5496
refl 5483
law 5498
subst 5488 5483 168 5497 5499
subst 5482 5483 5456 5487 5500
refl 5447
law 5502
subst 5481 168 5456 5501 5503
subst 5455 5457 5452 5480 5504
subst 5454 5447 5452 5505 5503
+ 5451 51
+ 112 389
+ 5508 51
= 5509 1
+ 17 2733
+ 112 233
+ 51 113
= 5512 5513
+ 127 8
+ 5 128
= 5515 5516
all 5517
spec 34 17 1577
spec 5518 51 5519
spec 5514 127 5520
+ 17 2773
+ 389 51
+ 112 5523
= 5524 113
spec 5464 51 5465
refl 5522
law 5527
subst 5525 2773 2733 5526 5528
+ 5508 1
+ 112 1277
= 5530 5531
+ 127 5
+ 5533 1
= 5534 5515
all 5535
spec 23 17 1577
spec 5536 127 5537
spec 5532 51 5538
subst 5510 5522 5511 5529 5539
subst 5510 5511 5452 5521 5540
s 5451
= 1 5509
+ 5451 0
s 5544
+ 5508 0
s 5546
= 5547 193
add0 5451
law 5549
refl 5545
law 5551
subst 5548 5544 5451 5550 5552
addS 5451 0
law 5554
subst 5510 5545 5542 5553 5555
refl 5507
law 5557
subst 5543 5507 5542 5556 5558
= 5449 193
refl 5446
law 5561
subst 5560 133 5451 5466 5562
subst 5450 5542 5507 5559 5563
subst 5450 5507 5452 5541 5564
subst 5450 5452 5447 5506 5565
+ 862 683
= 169 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 1302
all 5572
all 5573
+ 683 389
s 5575
* 5576 5
s 5577
= 4655 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 4653
= 17 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
imp 5591 89
imp 5574 5592
imp 5593 89
imp 5594 89
imp 259 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
+ 1286 280
= 169 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 1760
all 5609
all 5610
s 1152
* 5612 5
s 5613
= 305 5614
imp 5615 89
all 5616
imp 5617 89
* 1 5614
+ 5619 112
= 17 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
imp 5627 89
imp 5611 5628
imp 5629 89
imp 5630 89
imp 259 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
s 5604
= 169 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 1760
all 5645
all 5646
s 5612
* 5648 5
s 5649
= 4220 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 4218
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 89
imp 5647 5664
imp 5665 89
imp 5666 89
imp 259 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5639 5675
spec 4277 133 4278
spec 5676 435 5677
= 4809 5614
imp 5679 89
all 5680
imp 5681 89
+ 5619 4807
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
imp 5611 5691
imp 5692 89
imp 5693 89
imp 259 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 3275 5702
spec 5703 1 1577
mp 3246 5704 1577
mp 5603 5678 5705
subst 5445 5446 5447 5566 5706
subst 5372 5373 148 5415 5707
intro 5708
mp 4574 1577 1577
intro 5710
intro 5711
mp 4576 1577 5712
intro 5713
dne 5714
mp 4574 5709 5715
intro 5716
mp 3246 1577 1577
intro 5718
intro 5719
mp 4576 1577 5720
intro 5721
dne 5722
mp 3246 5717 5723
intro 5724
mp 4577 5725 1577
mp 5336 1577 5726
intro 5727
gen 5728
mp 4579 5299 5729
intro 5730
dne 5731
intro 5732
gen 5733
intro 5734
gen 5735
mp 5103 5262 5736
intro 5737
gen 5738
gen 5739
gen 5740
mp 1198 5062 5741
intro 5742
= 722 2139
imp 5744 89
all 5745
imp 5746 89
+ 2144 127
= 17 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5747 5753
imp 5754 89
imp 5755 89
imp 4543 5756
imp 5757 89
imp 5758 89
imp 259 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 4554 104
imp 5767 5768
all 5769
all 5770
imp 1119 5771
all 5772
= 722 246
imp 5774 89
all 5775
imp 5776 89
+ 251 127
= 17 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5777 5783
imp 5784 89
imp 5785 89
imp 4519 5786
imp 5787 89
imp 5788 89
imp 259 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 4530 104
imp 5797 5798
all 5799
all 5800
ind 1119
imp 5117 1018
spec 1020 17 1577
spec 5803 1 5804
mp 4530 5805 1577
subst 3744 1 51 5806 3811
spec 5803 5 5804
mp 5797 5808 1577
subst 1572 51 1 5807 5809
intro 5810
intro 5811
gen 5812
gen 5813
mp 5801 5802 5814
= 17 2591
imp 5816 89
imp 4565 5817
imp 5818 89
imp 5819 89
all 5820
imp 2222 1137
all 5822
all 5823
imp 5824 2242
imp 5825 89
imp 5826 89
imp 259 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 4351 3327
imp 5836 89
imp 5837 89
imp 259 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 4575
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5835 5851
imp 1774 5279
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 1963 5857
all 5858
spec 1090 112 1577
spec 5859 17 5860
spec 5852 5 5861
mp 5767 5862 1577
= 17 3984
imp 5864 89
imp 5846 5865
imp 5866 89
imp 5867 89
all 5868
= 722 2228
imp 5870 89
all 5871
imp 5872 89
+ 2233 127
= 17 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5873 5879
imp 5880 89
imp 5881 89
imp 5824 5882
imp 5883 89
imp 5884 89
imp 259 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 4028 1302
all 5894
all 5895
= 305 4037
imp 5897 89
all 5898
imp 5899 89
+ 4042 112
= 17 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5900 5906
imp 5907 89
imp 5908 89
imp 5896 5909
imp 5910 89
imp 5911 89
imp 259 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 4385 3660
imp 5921 89
imp 5922 89
imp 259 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 5279
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5920 5936
spec 5295 112 5296
spec 5937 5 5938
mp 5893 5939 1577
= 112 17
= 127 1
= 2004 1
= 1 112
mp 5864 1577 1577
intro 5945
intro 5946
mp 5866 1577 5947
intro 5948
dne 5949
refl 17
law 5951
subst 5944 17 3984 5950 5952
= 2004 5277
= 722 3313
imp 5955 89
all 5956
imp 5957 89
+ 3318 127
= 17 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5958 5964
imp 5965 89
imp 5966 89
imp 4351 5967
imp 5968 89
imp 5969 89
imp 259 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
= 1334 3646
imp 5979 89
all 5980
imp 5981 89
+ 3651 389
= 17 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5982 5988
imp 5989 89
imp 5990 89
imp 4385 5991
imp 5992 89
imp 5993 89
imp 259 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5931 1572
imp 6002 6003
imp 4916 104
imp 4451 6005
all 6006
spec 6007 5 1577
spec 6004 1 6008
= 112 390
imp 6010 89
imp 5978 6011
mp 5978 1577 1577
intro 6013
intro 6014
mp 6012 1577 6015
intro 6016
dne 6017
mp 5978 6009 6018
mp 5846 1577 1577
intro 6020
intro 6021
mp 5866 1577 6022
intro 6023
dne 6024
mp 5846 6019 6025
refl 390
law 6027
subst 5954 5 1 6026 6028
subst 5943 3984 17 5953 6029
mp 6010 1577 1577
intro 6031
intro 6032
mp 6012 1577 6033
intro 6034
dne 6035
subst 5942 390 17 6030 6036
mp 5941 1577 6037
intro 6038
gen 6039
mp 5869 5940 6040
intro 6041
dne 6042
mp 37 1577 6043
intro 6044
gen 6045
mp 5821 5863 6046
intro 6047
dne 6048
intro 6049
intro 6050
gen 6051
gen 6052
intro 6053
gen 6054
mp 5773 5815 6055
gen 6056
mp 1121 5743 6057
intro 6058
imp 5821 89
= 112 3984
imp 6061 89
imp 5846 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
* 723 17
s 6068
= 7 6069
imp 6070 89
all 6071
imp 6072 89
* 1 6069
+ 6074 5
= 112 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
imp 6082 89
all 6083
= 389 272
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 270 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
all 6094
spec 505 5 1577
spec 6095 1 6096
spec 503 112 6097
= 127 5277
imp 6099 89
imp 5931 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
spec 6103 1 1577
= 127 252
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 250 6111
imp 6112 89
= 260 272
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 270 6118
imp 6119 89
= 260 1129
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 1128 6125
imp 6126 89
imp 6120 6127
imp 1202 6128
all 6129
all 6130
= 169 1207
imp 6132 89
all 6133
imp 6134 89
+ 1212 17
= 127 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
imp 6143 89
imp 6131 6144
imp 6145 89
imp 6146 89
imp 6113 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
spec 5844 17 1577
s 2737
= 228 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 51
= 112 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
* 284 127
s 6168
= 283 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 281
= 389 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
imp 886 6182
imp 1049 6183
all 6184
all 6185
imp 6186 6083
imp 6187 89
imp 6188 89
imp 6167 6189
imp 6190 89
spec 6150 5 1577
mp 6167 1577 1577
= 305 2218
imp 6194 89
all 6195
imp 6196 89
= 7 549
imp 6198 89
all 6199
imp 6200 89
* 1 549
+ 6202 5
= 260 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6201 6208
imp 6209 89
s 304
* 6211 389
s 6212
= 1124 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 1122
= 260 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
imp 6210 6226
imp 6197 6227
* 284 260
s 6229
= 1289 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 1287
= 683 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
imp 692 6243
imp 4028 6244
all 6245
spec 6246 5 1577
spec 6228 1 6247
= 1835 2129
imp 6249 89
all 6250
imp 6251 89
= 305 280
imp 6253 89
all 6254
imp 6255 89
= 3378 5
imp 6257 89
all 6258
imp 6259 89
imp 6260 3047
imp 6256 6261
spec 3056 260 3057
spec 6262 927 6263
mp 1049 6264 1577
spec 102 260 1577
mp 6252 6265 6266
mp 2133 6248 6267
mp 886 6268 1577
intro 6269
intro 6270
gen 6271
gen 6272
mp 6186 1577 6273
mp 6082 6274 1577
intro 6275
mp 6188 6193 6276
intro 6277
mp 6191 6192 6278
intro 6279
mp 6152 6153 6280
intro 6281
mp 5846 1577 6282
* 2137 17
s 6284
= 977 6285
imp 6286 89
all 6287
imp 6288 89
* 1 6285
+ 6290 975
= 112 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
= 722 6285
imp 6299 89
all 6300
imp 6301 89
+ 6290 127
= 112 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6302 6308
imp 6309 89
* 2226 112
s 6311
= 1334 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 389
= 127 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
= 7 6312
imp 6326 89
all 6327
imp 6328 89
+ 6317 5
= 127 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 6337 5942
imp 6325 6338
* 4035 127
s 6340
= 169 6341
imp 6342 89
all 6343
imp 6344 89
* 1 6341
+ 6346 17
= 389 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
= 7 6341
imp 6355 89
all 6356
imp 6357 89
+ 6346 5
= 389 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6358 6364
imp 6365 89
imp 6366 104
imp 6354 6367
all 6368
= 169 549
imp 6370 89
all 6371
imp 6372 89
+ 6202 17
= 260 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6373 6379
imp 6380 89
imp 6210 104
imp 6381 6382
all 6383
all 6384
= 683 627
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 625 6390
imp 6391 89
= 683 776
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 775 6397
imp 6398 89
imp 6399 104
imp 6392 6400
all 6401
all 6402
all 6403
spec 789 17 1577
spec 6404 5 6405
spec 6385 306 6406
spec 6369 112 6407
spec 6339 3984 6408
mp 6310 6409 1577
= 1334 723
imp 6411 89
all 6412
imp 6413 89
= 2412 927
imp 6415 89
all 6416
imp 6417 89
* 927 112
s 6419
= 7 6420
imp 6421 89
all 6422
imp 6423 89
* 1 6420
+ 6425 5
= 127 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6424 6431
imp 6432 89
= 899 6312
imp 6434 89
all 6435
imp 6436 89
+ 6317 897
= 127 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
imp 6433 6445
imp 6418 6446
imp 2133 6183
all 6448
spec 6449 127 1577
spec 6447 1 6450
spec 92 306 1577
mp 6414 6451 6452
mp 6082 6453 1577
mp 6298 6410 6454
mp 6061 6283 6455
intro 6456
mp 6064 6106 6457
intro 6458
mp 6105 1577 6459
intro 6460
gen 6461
mp 6084 6098 6462
intro 6463
dne 6464
intro 6465
mp 1033 1577 1577
intro 6467
intro 6468
mp 1035 1577 6469
intro 6470
dne 6471
mp 1033 6466 6472
intro 6473
mp 934 1577 1577
intro 6475
intro 6476
mp 1035 1577 6477
intro 6478
dne 6479
mp 934 6474 6480
intro 6481
mp 1036 1577 1577
intro 6483
intro 6484
mp 1038 1577 6485
intro 6486
dne 6487
mp 1036 6482 6488
intro 6489
mp 259 1577 1577
intro 6491
intro 6492
mp 1038 1577 6493
intro 6494
dne 6495
mp 259 6490 6496
intro 6497
mp 1039 6498 1577
mp 6067 1577 6499
intro 6500
gen 6501
mp 1041 1577 6502
intro 6503
dne 6504
mp 6060 1577 6505
intro 6506
gen 6507
mp 1044 1577 6508
intro 6509
dne 6510
intro 6511
gen 6512
gen 6513
gen 6514
mp 1091 6059 6515
intro 6516
= 5 51
= 17 51
= 722 6154
imp 6520 89
all 6521
imp 6522 89
+ 6159 127
= 112 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
= 7 6154
imp 6532 89
all 6533
imp 6534 89
+ 6159 5
= 112 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6535 6541
imp 6542 89
imp 6543 2982
imp 6531 6544
* 51 112
s 6546
= 169 6547
imp 6548 89
all 6549
imp 6550 89
* 1 6547
+ 6552 17
= 127 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6551 6558
imp 6559 89
= 7 6547
imp 6561 89
all 6562
imp 6563 89
+ 6552 5
= 127 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6564 6570
imp 6571 89
imp 6572 104
imp 6560 6573
all 6574
= 260 627
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 625 6580
imp 6581 89
= 260 776
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 775 6587
imp 6588 89
imp 6589 104
imp 6582 6590
all 6591
all 6592
all 6593
spec 789 5 1577
spec 6594 1 6595
spec 787 0 6596
spec 6575 17 6597
spec 6545 51 6598
mp 1005 6599 1577
mp 259 6600 1577
intro 6601
mp 1005 1577 1577
intro 6603
intro 6604
mp 1007 1577 6605
intro 6606
dne 6607
mp 1005 6602 6608
intro 6609
mp 993 1577 1577
intro 6611
intro 6612
mp 1007 1577 6613
intro 6614
dne 6615
mp 993 6610 6616
intro 6617
mp 1008 1577 1577
intro 6619
intro 6620
mp 1010 1577 6621
intro 6622
dne 6623
mp 1008 6618 6624
intro 6625
mp 1010 1577 6493
intro 6627
dne 6628
mp 259 6626 6629
intro 6630
mp 1011 6631 1577
mp 6519 1577 6632
intro 6633
gen 6634
mp 1013 1577 6635
intro 6636
dne 6637
mp 6518 1577 6638
intro 6639
gen 6640
mp 1016 1577 6641
intro 6642
dne 6643
intro 6644
gen 6645
gen 6646
mp 1021 6517 6647
intro 6648
imp 1045 89
all 6650
imp 6651 89
imp 972 6652
all 6653
imp 1017 89
all 6655
imp 6656 89
ind 972
spec 6655 51 1577
spec 420 1 1577
mp 420 6659 6660
intro 6661
mp 6657 6658 6662
imp 4554 89
all 6664
imp 6665 89
spec 6664 2765 1577
= 2190 2139
imp 6668 89
all 6669
imp 6670 89
+ 2144 2188
= 17 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6671 6677
imp 6678 89
imp 6679 89
imp 4543 6680
imp 6681 89
imp 6682 89
imp 259 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 1079 6691
= 2029 940
imp 6693 89
all 6694
imp 6695 89
+ 945 2023
= 17 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6696 6702
imp 6703 89
imp 6704 89
imp 1609 6705
imp 6706 89
imp 6707 89
imp 259 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 1151 6716
all 6717
spec 968 17 1577
spec 6718 5 6719
spec 6692 1 6720
mp 926 6721 1577
mp 965 6667 6722
intro 6723
mp 6666 1577 6724
intro 6725
gen 6726
mp 971 1577 6727
intro 6728
dne 6729
intro 6730
gen 6731
mp 6654 6663 6732
gen 6733
mp 974 6649 6734
intro 6735
* 127 260
s 6737
+ 6738 1
= 6739 2139
imp 6740 89
all 6741
imp 6742 89
+ 2144 6737
= 17 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6743 6749
imp 6750 89
imp 6751 89
imp 4543 6752
imp 6753 89
imp 6754 89
imp 259 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
* 389 683
s 6764
+ 6765 1
= 6766 2228
imp 6767 89
all 6768
imp 6769 89
+ 2233 6764
= 17 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6770 6776
imp 6777 89
imp 6778 89
imp 5824 6779
imp 6780 89
imp 6781 89
imp 259 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
= 7 546
imp 6791 89
all 6792
imp 6793 89
* 1 546
+ 6795 5
= 260 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6794 6801
imp 6802 89
imp 6803 279
imp 2222 6804
all 6805
all 6806
imp 6807 89
imp 6778 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 692 279
imp 4028 6816
all 6817
all 6818
imp 6819 89
imp 5908 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
= 862 831
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 829 6833
imp 6834 89
imp 6835 279
imp 264 6836
all 6837
all 6838
imp 6839 89
imp 321 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
all 6848
all 6849
spec 854 5 1577
spec 6850 1 6851
spec 852 304 6852
spec 6828 2583 6853
* 260 280
s 6855
+ 6856 1
= 6857 4037
imp 6858 89
all 6859
imp 6860 89
+ 4042 6855
= 17 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6861 6867
imp 6868 89
imp 6869 89
imp 5896 6870
imp 6871 89
imp 6872 89
imp 259 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 4075 1760
all 6882
all 6883
* 683 862
s 6885
+ 6886 1
= 6887 4081
imp 6888 89
all 6889
imp 6890 89
+ 4086 6885
= 17 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6891 6897
imp 6898 89
imp 6899 89
imp 6884 6900
imp 6901 89
imp 6902 89
imp 259 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
= 112 252
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 250 6916
imp 6917 89
= 389 1294
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 1293 6923
imp 6924 89
imp 6091 6925
imp 4028 6926
all 6927
all 6928
= 112 6862
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6861 6934
imp 6935 89
imp 6936 89
imp 6929 6937
imp 6938 89
imp 6939 89
imp 6918 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
spec 6909 5 1577
spec 6943 1 1577
= 228 6547
imp 6948 89
all 6949
imp 6950 89
+ 6552 51
= 127 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6951 6957
imp 6958 89
= 233 927
imp 6960 89
all 6961
imp 6962 89
= 233 2129
imp 6964 89
all 6965
imp 6966 89
* 51 127
s 6968
= 7 6969
imp 6970 89
all 6971
imp 6972 89
* 1 6969
+ 6974 5
= 389 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6973 6980
imp 6981 89
imp 6982 6543
imp 6967 6983
spec 6806 0 1577
spec 6984 51 6985
spec 425 389 1577
mp 6963 6986 6987
mp 6959 6988 1577
mp 259 1577 6989
= 5 683
imp 6991 89
* 284 389
s 6993
= 1124 6994
imp 6995 89
all 6996
imp 6997 89
* 1 6994
+ 6999 1122
= 260 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
+ 284 1
= 7008 2218
imp 7009 89
all 7010
imp 7011 89
+ 6211 1
= 7013 4024
imp 7014 89
all 7015
imp 7016 89
* 6211 260
s 7018
= 7 7019
imp 7020 89
all 7021
imp 7022 89
* 1 7019
+ 7024 5
= 683 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7023 7030
imp 7031 89
* 6211 127
s 7033
= 7 7034
imp 7035 89
all 7036
imp 7037 89
* 1 7034
+ 7039 5
= 389 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7038 7045
imp 7046 89
imp 7032 7047
imp 7017 7048
* 1 280
imp 838 6803
imp 4075 7051
all 7052
spec 7053 6 1577
spec 7049 7050 7054
= 7013 6
imp 7056 89
all 7057
imp 7058 89
imp 3047 7059
spec 175 6 1577
spec 7060 683 7061
mp 1202 7062 1577
mp 7012 7055 7063
= 305 862
imp 7065 89
all 7066
imp 7067 89
* 304 260
s 7069
= 7 7070
imp 7071 89
all 7072
imp 7073 89
* 1 7070
+ 7075 5
= 683 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7074 7081
imp 7082 89
= 1289 7019
imp 7084 89
all 7085
imp 7086 89
+ 7024 1287
= 683 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7087 7093
imp 7094 89
imp 7083 7095
imp 7068 7096
* 284 683
s 7098
= 1747 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 1745
= 280 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
imp 838 7112
imp 3641 7113
all 7114
spec 7115 5 1577
spec 7097 1 7116
mp 1202 7117 1577
all 7053
imp 4120 872
all 7120
all 7121
= 305 4024
imp 7123 89
all 7124
imp 7125 89
imp 783 7083
imp 7126 7127
imp 7122 7128
s 1845
= 169 7130
imp 7131 89
all 7132
imp 7133 89
* 168 862
s 7135
= 7 7136
imp 7137 89
all 7138
imp 7139 89
* 1 7136
+ 7141 5
= 1286 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7140 7147
imp 7148 89
imp 7149 838
imp 7134 7150
all 7151
all 7152
imp 6803 838
imp 4075 7154
imp 7153 7155
all 7156
* 168 1286
s 7158
= 7 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 5
= 1744 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
imp 7172 871
imp 676 7173
all 7174
all 7175
imp 692 871
imp 879 7177
imp 7176 7178
all 7179
all 7180
* 168 1744
s 7182
= 7 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 5
= 1845 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
= 1286 685
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 682 7201
imp 7202 89
imp 7196 7203
imp 676 7204
all 7205
all 7206
= 280 802
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 800 7212
imp 7213 89
imp 7214 7149
imp 879 7215
imp 7207 7216
all 7217
all 7218
all 7219
* 168 1845
s 7221
= 7 7222
imp 7223 89
all 7224
imp 7225 89
* 1 7222
+ 7227 5
= 3386 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7226 7233
imp 7234 89
imp 7235 692
imp 676 7236
all 7237
all 7238
imp 886 7172
imp 879 7240
imp 7239 7241
all 7242
all 7243
all 7244
all 7245
= 3464 864
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 861 7251
imp 7252 89
imp 7253 692
imp 676 7254
all 7255
all 7256
= 1845 685
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 682 7262
imp 7263 89
imp 886 7264
imp 879 7265
imp 7257 7266
all 7267
all 7268
all 7269
all 7270
all 7271
spec 895 389 1577
spec 7272 127 7273
spec 7246 112 7274
spec 7220 17 7275
spec 7181 2129 7276
spec 7157 5 7277
spec 7129 1 7278
mp 7119 7279 1577
mp 2222 7280 1577
mp 279 7281 1577
mp 6803 7118 7282
mp 7007 7064 7283
intro 7284
= 25 280
imp 7286 89
all 7287
imp 7288 89
imp 1572 89
imp 7290 3047
imp 121 7291
spec 210 5 1577
spec 7292 683 7293
= 305 6
imp 7295 89
all 7296
imp 7297 89
imp 7298 121
spec 449 5 1577
spec 7299 683 7300
mp 2222 7301 1577
mp 7289 7294 7302
mp 6992 7303 1577
mp 1202 7285 7304
mp 1136 1577 7305
intro 7306
* 17 1286
s 7308
+ 7309 1
s 6
* 7311 127
s 7312
= 7310 7313
imp 7314 89
all 7315
imp 7316 89
* 1 7313
+ 7318 7308
= 389 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7317 7324
imp 7325 89
subst 4587 5 683 1577 4595
* 4124 127
s 7328
= 1289 7329
imp 7330 89
all 7331
imp 7332 89
* 1 7329
+ 7334 1287
= 389 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7333 7340
imp 7341 89
* 2218 112
s 7343
= 7 7344
imp 7345 89
all 7346
imp 7347 89
* 1 7344
+ 7349 5
= 127 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7348 7355
imp 7356 89
= 2833 7344
imp 7358 89
all 7359
imp 7360 89
+ 7349 683
= 127 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7361 7367
imp 7368 89
* 4024 127
s 7370
= 3421 7371
imp 7372 89
all 7373
imp 7374 89
* 1 7371
+ 7376 280
= 389 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7375 7382
imp 7383 89
= 7 7371
imp 7385 89
all 7386
imp 7387 89
+ 7376 5
= 389 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7388 7394
imp 7395 89
= 683 1
imp 7396 7397
imp 7384 7398
* 4071 389
s 7400
= 169 7401
imp 7402 89
all 7403
imp 7404 89
* 1 7401
+ 7406 17
= 260 7407
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 7405 7412
imp 7413 89
= 7 7401
imp 7415 89
all 7416
imp 7417 89
+ 7406 5
= 260 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7418 7424
imp 7425 89
imp 7426 104
imp 7414 7427
all 7428
= 169 7070
imp 7430 89
all 7431
imp 7432 89
+ 7075 17
= 683 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
imp 7083 104
imp 7441 7442
all 7443
all 7444
= 280 627
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 625 7450
imp 7451 89
= 280 776
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 775 7457
imp 7458 89
imp 7459 104
imp 7452 7460
all 7461
all 7462
all 7463
spec 789 112 1577
spec 7464 17 7465
spec 7445 683 7466
spec 7429 260 7467
spec 7399 1 7468
* 2218 389
s 7470
= 2833 7471
imp 7472 89
all 7473
imp 7474 89
* 1 7471
+ 7476 683
= 260 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
= 3421 2218
imp 7485 89
all 7486
imp 7487 89
+ 4024 1
= 7489 4024
imp 7490 89
all 7491
imp 7492 89
* 4024 260
s 7494
= 7 7495
imp 7496 89
all 7497
imp 7498 89
* 1 7495
+ 7500 5
= 683 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
imp 7508 7396
imp 7493 7509
spec 7053 683 1577
spec 7510 260 7511
spec 92 2129 1577
mp 7488 7512 7513
mp 7484 7514 1577
mp 7369 7469 7515
= 169 590
imp 7517 89
all 7518
imp 7519 89
* 1 590
+ 7521 17
= 389 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7520 7527
imp 7528 89
subst 7529 5 683 1577 1577
mp 7357 7516 7530
subst 7342 260 1 7531 1577
subst 7326 683 5 7327 7532
mp 1136 1577 7533
intro 7534
mp 6992 7307 7535
intro 7536
dne 7537
intro 7538
intro 7539
gen 7540
gen 7541
mp 5824 1577 7542
mp 6778 7543 1577
intro 7544
mp 6781 6990 7545
intro 7546
mp 6784 6947 7547
intro 7548
mp 6945 6946 7549
intro 7550
intro 7551
mp 6807 1577 1577
intro 7553
intro 7554
mp 6809 1577 7555
intro 7556
dne 7557
mp 6807 7552 7558
intro 7559
mp 6778 1577 1577
intro 7561
intro 7562
mp 6809 1577 7563
intro 7564
dne 7565
mp 6778 7560 7566
intro 7567
mp 6810 7568 1577
mp 6911 1577 7569
intro 7570
gen 7571
mp 6812 1577 7572
intro 7573
dne 7574
mp 6881 1577 7575
intro 7576
gen 7577
mp 6815 6854 7578
intro 7579
dne 7580
intro 7581
mp 321 1577 1577
intro 7583
intro 7584
mp 916 1577 7585
intro 7586
dne 7587
mp 321 7582 7588
intro 7589
mp 915 1577 1577
intro 7591
intro 7592
mp 916 1577 7593
intro 7594
dne 7595
mp 915 7590 7596
intro 7597
mp 917 1577 1577
intro 7599
intro 7600
mp 919 1577 7601
intro 7602
dne 7603
mp 917 7598 7604
intro 7605
mp 919 1577 6493
intro 7607
dne 7608
mp 259 7606 7609
intro 7610
mp 920 7611 1577
mp 6790 1577 7612
intro 7613
gen 7614
mp 922 1577 7615
intro 7616
dne 7617
mp 6763 1577 7618
intro 7619
gen 7620
mp 925 1577 7621
intro 7622
dne 7623
intro 7624
gen 7625
gen 7626
gen 7627
mp 969 6736 7628
intro 7629
* 304 683
s 7631
= 7 7632
imp 7633 89
all 7634
imp 7635 89
* 1 7632
+ 7637 5
= 280 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7636 7643
imp 7644 89
imp 7645 89
all 7646
imp 871 89
all 7648
imp 7649 89
= 1286 272
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 270 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
all 7660
spec 505 260 1577
spec 7661 389 7662
spec 7650 5 7663
= 169 7632
imp 7665 89
all 7666
imp 7667 89
+ 7637 17
= 280 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7668 7674
imp 7675 89
* 306 280
s 7677
= 7 7678
imp 7679 89
all 7680
imp 7681 89
* 1 7678
+ 7683 5
= 862 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7682 7689
imp 7690 89
* 306 260
s 7692
= 169 7693
imp 7694 89
all 7695
imp 7696 89
* 1 7693
+ 7698 17
= 683 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7697 7704
imp 7705 89
= 7 7693
imp 7707 89
all 7708
imp 7709 89
+ 7698 5
= 683 7711
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 7710 7716
imp 7717 89
imp 7718 104
imp 7706 7719
* 723 683
s 7721
= 169 7722
imp 7723 89
all 7724
imp 7725 89
* 1 7722
+ 7727 17
= 280 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7726 7733
imp 7734 89
= 7 7722
imp 7736 89
all 7737
imp 7738 89
+ 7727 5
= 280 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7739 7745
imp 7746 89
imp 7747 104
imp 7735 7748
all 7749
* 304 280
s 7751
= 169 7752
imp 7753 89
all 7754
imp 7755 89
* 1 7752
+ 7757 17
= 862 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7756 7763
imp 7764 89
= 7 7752
imp 7766 89
all 7767
imp 7768 89
+ 7757 5
= 862 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7769 7775
imp 7776 89
imp 7777 104
imp 7765 7778
all 7779
all 7780
= 1286 627
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 625 7786
imp 7787 89
= 1286 776
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 775 7793
imp 7794 89
imp 7795 104
imp 7788 7796
all 7797
all 7798
all 7799
spec 789 389 1577
spec 7800 127 7801
spec 7781 17 7802
spec 7750 1 7803
spec 7720 5 7804
= 722 389
imp 7806 89
all 7807
imp 7808 89
imp 7691 7718
imp 7809 7810
imp 264 7150
all 7812
spec 7813 17 1577
spec 7811 1 7814
mp 3292 7815 1577
mp 7645 7816 1577
mp 6210 7805 7817
mp 6381 7818 1577
subst 7691 1 5 7819 1577
mp 7676 1577 7820
intro 7821
gen 7822
mp 7647 7664 7823
intro 7824
dne 7825
intro 7826
intro 7827
intro 7828
gen 7829
gen 7830
gen 7831
gen 7832
gen 7833
gen 7834
gen 7835
mp 896 7630 7836
intro 7837
imp 533 454
imp 369 7839
all 7840
+ 389 17
+ 7842 1
= 7843 5
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7841 7848
imp 7849 89
imp 7850 89
imp 369 7851
imp 7852 89
imp 7853 89
all 7854
+ 260 112
+ 7856 1
= 7857 5
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 457 7862
imp 7863 89
imp 7864 89
imp 369 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
spec 467 113 1577
spec 7870 5 7871
imp 871 279
imp 1049 7873
all 7874
all 7875
imp 7876 89
imp 1103 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 838 809
imp 264 7886
all 7887
all 7888
imp 7889 89
all 7890
imp 1333 454
imp 369 7892
all 7893
= 1728 5
imp 7895 89
all 7896
imp 7897 89
imp 871 809
imp 1049 7899
all 7900
all 7901
imp 7902 89
all 7903
imp 7904 89
imp 7898 7905
imp 7894 7906
imp 369 7907
= 1835 5
imp 7909 89
all 7910
imp 7911 89
imp 7149 809
imp 676 7913
all 7914
all 7915
imp 7916 89
all 7917
imp 7918 89
imp 7912 7919
imp 457 7920
imp 369 7921
all 7922
= 1744 685
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 682 7928
imp 7929 89
imp 7930 809
imp 676 7931
all 7932
all 7933
imp 7934 89
all 7935
imp 7936 89
imp 6260 7937
imp 457 7938
imp 369 7939
all 7940
all 7941
spec 822 127 1577
spec 7942 112 7943
spec 7923 17 7944
spec 7908 1 7945
mp 369 7946 1577
mp 7841 7947 1577
= 1277 7842
imp 7949 89
all 7950
imp 7951 89
= 1728 7856
imp 7953 89
all 7954
imp 7955 89
imp 7861 7898
imp 7956 7957
= 1835 17
imp 7959 89
all 7960
imp 7961 89
imp 108 7912
imp 7962 7963
all 7964
spec 125 127 1577
spec 7965 5533 7966
spec 7958 1 7967
= 5533 5533
spec 7950 5 1577
refl 5533
law 7971
mp 7969 7970 7972
intro 7973
mp 7952 7968 7974
mp 7847 7975 1577
mp 2353 7948 7976
= 1334 1207
imp 7978 89
all 7979
imp 7980 89
+ 1212 389
= 17 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7981 7987
imp 7988 89
imp 7149 279
imp 1202 7990
all 7991
all 7992
imp 7993 89
imp 7989 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
s 2514
= 722 8003
imp 8004 89
all 8005
imp 8006 89
* 1 8003
+ 8008 127
= 5 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8007 8014
imp 8015 89
= 127 6796
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 6794 8021
imp 8022 89
= 112 6796
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 6794 8028
imp 8029 89
imp 8023 8030
imp 1049 8031
all 8032
all 8033
imp 8034 89
imp 8016 8035
imp 8036 89
imp 8037 89
all 8038
imp 1333 581
imp 369 8040
all 8041
imp 2874 662
imp 369 8043
all 8044
* 927 127
s 8046
= 169 8047
imp 8048 89
all 8049
imp 8050 89
* 1 8047
+ 8052 17
= 5 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8051 8058
imp 8059 89
= 389 685
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 682 8065
imp 8066 89
imp 8067 699
imp 1202 8068
all 8069
all 8070
imp 8071 89
imp 8060 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 337 8077
imp 8045 8078
imp 658 8079
imp 337 537
imp 369 8081
all 8082
= 5 6374
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 6373 8088
imp 8089 89
= 260 831
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 829 8095
imp 8096 89
= 112 831
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 829 8102
imp 8103 89
imp 8097 8104
imp 676 8105
all 8106
all 8107
imp 8108 89
imp 8090 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 533 8114
imp 8083 8115
imp 529 8116
all 8117
spec 715 1 1577
spec 714 5 8119
spec 8118 112 8120
spec 8080 17 8121
mp 237 8122 1577
mp 8042 8123 1577
= 7857 17
imp 8125 89
all 8126
imp 8127 89
= 113 7856
imp 8129 89
all 8130
imp 8131 89
+ 683 127
= 128 8133
imp 8134 89
all 8135
imp 8136 89
+ 8133 1
= 8138 5
imp 8139 89
all 8140
imp 8141 89
imp 8142 794
imp 8137 8143
= 1277 17
imp 8145 89
all 8146
imp 8147 89
imp 108 2353
imp 8148 8149
all 8150
spec 125 17 1577
spec 8151 7842 8152
spec 8144 5 8153
+ 17 389
= 8155 7842
spec 8130 389 1577
spec 5485 389 5486
mp 8156 8157 8158
intro 8159
mp 8132 8154 8160
mp 8128 8161 1577
mp 117 8124 8162
= 2412 3313
imp 8164 89
all 8165
imp 8166 89
+ 3318 260
= 17 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
imp 7172 279
imp 3308 8176
all 8177
all 8178
imp 8179 89
imp 8175 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
spec 8186 1 1577
imp 871 8030
imp 1049 8190
all 8191
all 8192
imp 8193 89
imp 8016 8194
imp 8195 89
spec 7997 17 1577
mp 8016 1577 1577
= 389 7076
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 7074 8203
imp 8204 89
= 127 7076
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 7074 8210
imp 8211 89
imp 8205 8212
imp 6256 8213
= 389 831
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 829 8219
imp 8220 89
imp 8097 8221
imp 3308 8222
all 8223
spec 8224 5 1577
spec 8214 1 8225
mp 1049 8226 1577
* 304 862
s 8228
= 7 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 5
= 1286 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
imp 8242 8205
imp 6256 8243
imp 7172 8097
imp 3308 8245
all 8246
spec 8247 5 1577
spec 8244 1 8248
mp 1049 8249 1577
mp 871 8250 1577
mp 8023 8227 8251
intro 8252
intro 8253
gen 8254
gen 8255
mp 8193 8198 8256
intro 8257
mp 8196 8197 8258
intro 8259
mp 7999 8189 8260
intro 8261
intro 8262
mp 8034 1577 1577
intro 8264
intro 8265
mp 8036 1577 8266
intro 8267
dne 8268
mp 8034 8263 8269
intro 8270
intro 8198
intro 8272
mp 8036 1577 8273
intro 8274
dne 8275
mp 8016 8271 8276
intro 8277
mp 8037 8278 1577
mp 8188 1577 8279
intro 8280
gen 8281
mp 8039 8163 8282
intro 8283
dne 8284
mp 8002 1577 8285
intro 8286
gen 8287
mp 7891 7977 8288
intro 8289
dne 8290
intro 8291
mp 7847 1577 1577
intro 8293
intro 8294
mp 7849 1577 8295
intro 8296
dne 8297
mp 7847 8292 8298
intro 8299
mp 7841 1577 1577
intro 8301
intro 8302
mp 7849 1577 8303
intro 8304
dne 8305
mp 7841 8300 8306
intro 8307
mp 7850 1577 1577
intro 8309
intro 8310
mp 7852 1577 8311
intro 8312
dne 8313
mp 7850 8308 8314
intro 8315
mp 369 1577 1577
intro 8317
intro 8318
mp 7852 1577 8319
intro 8320
dne 8321
mp 369 8316 8322
intro 8323
mp 7853 8324 1577
mp 7885 1577 8325
intro 8326
gen 8327
mp 7855 7872 8328
intro 8329
dne 8330
gen 8331
gen 8332
gen 8333
gen 8334
mp 855 7838 8335
intro 8336
= 169 127
imp 8338 89
all 8339
imp 8340 89
imp 838 8030
imp 8341 8342
all 8343
all 8344
imp 8345 89
all 8346
imp 8347 89
imp 337 8348
all 8349
spec 8349 5 1577
spec 92 5 1577
mp 3134 8351 8352
intro 8353
= 169 306
imp 8355 89
all 8356
imp 8357 89
imp 8358 8342
all 8359
all 8360
imp 8361 89
all 8362
imp 8363 89
imp 588 8364
imp 8349 8365
all 8366
= 2 17
imp 8368 89
all 8369
imp 8370 89
imp 388 810
all 8372
all 8373
imp 8374 89
all 8375
imp 8376 89
imp 8371 8377
ind 8349
= 0 272
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 270 8384
imp 8385 89
imp 6803 8386
imp 388 8387
all 8388
all 8389
spec 8375 0 1577
= 305 0
imp 8392 89
all 8393
imp 8394 89
imp 97 3047
imp 8395 8396
spec 3056 0 3057
spec 8397 5 8398
mp 388 8399 1577
spec 97 5 1577
mp 8371 8400 8401
mp 3029 3030 8402
intro 8403
dne 8404
intro 8405
intro 8406
gen 8407
gen 8408
mp 8390 8391 8409
intro 8410
intro 8411
mp 8378 8379 8412
= 169 723
imp 8414 89
all 8415
imp 8416 89
imp 871 699
imp 8417 8418
all 8419
all 8420
imp 8421 89
all 8422
imp 8423 89
imp 7083 89
all 8425
imp 838 89
all 8427
imp 8428 89
= 862 272
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 270 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
all 8439
spec 505 389 1577
spec 8440 127 8441
spec 8429 5 8442
imp 7149 8104
imp 931 8444
all 8445
all 8446
imp 8447 89
all 8448
imp 8449 89
* 306 389
s 8451
= 169 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 17
= 5 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
imp 8221 8104
imp 264 8466
all 8467
all 8468
imp 8469 89
imp 8465 8470
imp 8471 89
imp 8472 89
all 8473
= 59 260
imp 8475 89
all 8476
imp 8477 89
imp 1333 8478
imp 369 8479
all 8480
* 723 260
s 8482
= 169 8483
imp 8484 89
all 8485
imp 8486 89
* 1 8483
+ 8488 17
= 5 8489
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 8487 8494
imp 8495 89
= 260 864
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 861 8501
imp 8502 89
= 112 864
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 861 8508
imp 8509 89
imp 8503 8510
imp 1049 8511
all 8512
all 8513
imp 8514 89
imp 8496 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 1333 8520
imp 8481 8521
imp 1263 8522
= 59 683
imp 8524 89
all 8525
imp 8526 89
imp 337 8527
imp 369 8528
all 8529
= 5 7669
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 7668 8535
imp 8536 89
= 683 7142
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 7140 8542
imp 8543 89
= 112 7142
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 7140 8549
imp 8550 89
imp 8544 8551
imp 676 8552
all 8553
all 8554
imp 8555 89
imp 8537 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 2874 8561
imp 8530 8562
imp 3301 8563
all 8564
= 280 685
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 682 8570
imp 8571 89
imp 8572 699
imp 676 8573
all 8574
all 8575
imp 8576 89
imp 672 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 337 8582
imp 665 8583
imp 658 8584
all 8585
all 8586
spec 715 5 1577
spec 8587 112 8588
spec 8565 17 8589
spec 8523 1 8590
mp 529 8591 1577
imp 3342 8478
imp 369 8593
spec 8594 1 1577
mp 369 8595 1577
= 128 260
imp 8597 89
all 8598
imp 8599 89
= 25 389
imp 8601 89
all 8602
imp 8603 89
imp 2353 108
imp 8604 8605
spec 125 1 1577
spec 124 112 8607
spec 8606 389 8608
mp 533 8609 1577
mp 8600 8610 1577
mp 2874 8596 8611
intro 8612
intro 8613
gen 8614
mp 540 8592 8615
= 1835 127
imp 8617 89
all 8618
imp 8619 89
imp 6260 108
imp 7289 8621
spec 124 260 8607
spec 8622 112 8623
* 306 683
s 8625
= 7 8626
imp 8627 89
all 8628
imp 8629 89
* 1 8626
+ 8631 5
= 280 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8630 8637
imp 8638 89
imp 8639 3420
= 8 862
imp 8641 89
all 8642
imp 8643 89
imp 871 8644
all 8645
= 8 1286
imp 8647 89
all 8648
imp 8649 89
imp 7657 8650
all 8651
all 8652
spec 720 260 1577
spec 8653 389 8654
spec 8646 17 8655
spec 8640 1 8656
mp 7083 8657 1577
mp 3342 8624 8658
mp 8620 8659 1577
mp 533 8616 8660
imp 7172 8510
imp 2133 8662
all 8663
all 8664
imp 8665 89
all 8666
imp 8667 89
spec 8666 1 1577
= 5 389
imp 8670 89
= 305 683
imp 8672 89
all 8673
imp 8674 89
= 260 7770
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 7769 8680
imp 8681 89
= 127 7770
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 7769 8687
imp 8688 89
imp 8682 8689
imp 8675 8690
= 389 7142
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 7140 8696
imp 8697 89
imp 8544 8698
imp 1202 8699
all 8700
spec 8701 5 1577
spec 8691 1 8702
mp 264 8703 1577
* 304 1286
s 8705
= 7 8706
imp 8707 89
all 8708
imp 8709 89
* 1 8706
+ 8711 5
= 1744 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
imp 8719 8682
imp 8675 8720
imp 7196 8544
imp 1202 8722
all 8723
spec 8724 5 1577
spec 8721 1 8725
mp 264 8726 1577
mp 7149 8727 1577
mp 8221 8704 8728
intro 8729
= 25 260
imp 8731 89
all 8732
imp 8733 89
spec 7292 389 7293
spec 7299 389 7300
mp 931 8736 1577
mp 8734 8735 8737
mp 8671 8738 1577
mp 264 8730 8739
mp 8104 1577 8740
intro 8741
* 6 280
s 8743
= 169 8744
imp 8745 89
all 8746
imp 8747 89
* 1 8744
+ 8749 17
= 127 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 8748 8755
imp 8756 89
subst 4587 5 389 1577 4595
* 927 862
s 8759
= 7 8760
imp 8761 89
all 8762
imp 8763 89
* 1 8760
+ 8765 5
= 1286 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 8764 8771
imp 8772 89
* 2129 280
s 8774
= 7 8775
imp 8776 89
all 8777
imp 8778 89
* 1 8775
+ 8780 5
= 127 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8779 8786
imp 8787 89
= 722 8760
imp 8789 89
all 8790
imp 8791 89
+ 8765 127
= 1286 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8792 8798
imp 8799 89
* 2129 1286
s 8801
= 1334 8802
imp 8803 89
all 8804
imp 8805 89
* 1 8802
+ 8807 389
= 1744 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8806 8813
imp 8814 89
= 7 8802
imp 8816 89
all 8817
imp 8818 89
+ 8807 5
= 1744 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8819 8825
imp 8826 89
imp 8827 5942
imp 8815 8828
* 2218 1744
s 8830
= 169 8831
imp 8832 89
all 8833
imp 8834 89
* 1 8831
+ 8836 17
= 1845 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8835 8842
imp 8843 89
= 7 8831
imp 8845 89
all 8846
imp 8847 89
+ 8836 5
= 1845 8849
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 8848 8854
imp 8855 89
imp 8856 104
imp 8844 8857
all 8858
* 304 1845
s 8860
= 169 8861
imp 8862 89
all 8863
imp 8864 89
* 1 8861
+ 8866 17
= 3386 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8865 8872
imp 8873 89
= 7 8861
imp 8875 89
all 8876
imp 8877 89
+ 8866 5
= 3386 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8878 8884
imp 8885 89
imp 8886 104
imp 8874 8887
all 8888
all 8889
= 3464 627
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 625 8895
imp 8896 89
= 3464 776
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 775 8902
imp 8903 89
imp 8904 104
imp 8897 8905
all 8906
all 8907
all 8908
spec 789 862 1577
spec 8909 280 8910
spec 8890 389 8911
spec 8859 112 8912
spec 8829 1 8913
mp 8800 8914 1577
mp 8773 8915 1577
subst 8788 112 1 8916 1577
intro 8917
* 6 1286
s 8919
= 169 8920
imp 8921 89
all 8922
imp 8923 89
* 1 8920
+ 8925 17
= 1744 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8924 8931
imp 8932 89
= 1 260
refl 389
law 8935
subst 8934 389 5 8758 8936
subst 8933 5 389 8937 1577
mp 8773 8918 8938
subst 8757 389 5 8758 8939
mp 8104 1577 8940
intro 8941
mp 8671 8742 8942
intro 8943
dne 8944
intro 8945
intro 8946
gen 8947
gen 8948
mp 8447 8669 8949
intro 8950
intro 8951
mp 8469 1577 1577
intro 8953
intro 8954
mp 8471 1577 8955
intro 8956
dne 8957
mp 8469 8952 8958
intro 8959
mp 8465 1577 1577
intro 8961
intro 8962
mp 8471 1577 8963
intro 8964
dne 8965
mp 8465 8960 8966
intro 8967
mp 8472 8968 1577
mp 8668 1577 8969
intro 8970
gen 8971
mp 8474 8661 8972
intro 8973
dne 8974
mp 8450 1577 8975
intro 8976
gen 8977
mp 8426 8443 8978
intro 8979
dne 8980
mp 8424 1577 8981
intro 8982
gen 8983
mp 8347 2465 8984
intro 8985
dne 8986
intro 8987
= 25 168
imp 8989 89
all 8990
imp 8991 89
imp 186 108
imp 8992 8993
spec 124 193 8607
spec 8994 17 8995
spec 102 1 1577
mp 102 8996 8997
mp 588 8998 1577
mp 337 8988 8999
intro 9000
intro 9001
gen 9002
mp 8367 8413 9003
mp 8350 8354 9004
intro 9005
intro 9006
intro 9007
gen 9008
gen 9009
gen 9010
gen 9011
mp 823 8337 9012
intro 9013
+ 635 5
= 9015 389
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 775 9020
imp 9021 89
+ 635 17
= 9023 389
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 625 9028
imp 9029 89
= 305 8452
imp 9031 89
all 9032
imp 9033 89
* 8452 1
+ 9035 112
= 9036 260
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9034 9041
imp 9042 89
= 7 8452
imp 9044 89
all 9045
imp 9046 89
+ 9035 5
= 9048 260
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9047 9053
imp 9054 89
imp 9055 1572
imp 9043 9056
* 8483 1
+ 9058 17
= 9059 683
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 8487 9064
imp 9065 89
= 7 8483
imp 9067 89
all 9068
imp 9069 89
+ 9058 5
= 9071 683
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
imp 9078 104
imp 9066 9079
all 9080
= 746 280
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 745 9086
imp 9087 89
= 474 280
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 472 9093
imp 9094 89
imp 9095 104
imp 9088 9096
all 9097
all 9098
spec 765 127 1577
spec 9099 265 9100
spec 9081 5 9101
spec 9057 1 9102
+ 8457 5
= 260 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9047 9109
imp 9110 89
imp 9111 9055
* 678 1
+ 9113 5
= 9114 683
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 682 9119
imp 9120 89
imp 692 9121
all 9122
= 280 272
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 270 9128
imp 9129 89
= 488 280
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 270 9135
imp 9136 89
imp 9130 9137
all 9138
all 9139
spec 770 127 1577
spec 9140 112 9141
spec 9123 17 9142
spec 9112 5 9143
mp 634 9144 1577
mp 9030 9103 9145
spec 9112 1 9143
mp 783 9147 1577
mp 9022 9146 9148
intro 9149
intro 9150
gen 9151
gen 9152
gen 9153
gen 9154
gen 9155
mp 790 9014 9156
intro 9157
mp 270 1577 1577
intro 9159
intro 9160
mp 278 1577 9161
intro 9162
dne 9163
mp 270 1577 9164
mp 276 1577 1577
intro 9166
intro 9167
mp 278 1577 9168
intro 9169
dne 9170
spec 9025 1 1577
* 593 5
+ 9173 17
= 9174 1
= 1 389
refl 127
law 9177
subst 9176 127 272 1577 9178
= 9174 42
= 635 626
spec 66 266 1577
spec 9181 1 9182
refl 488
law 9184
subst 9180 487 271 9183 9185
subst 9175 272 127 9179 9186
mp 489 9172 9187
intro 9188
mp 9027 1577 9189
intro 9190
gen 9191
mp 275 9171 9192
intro 9193
dne 9194
mp 492 9165 9195
intro 9196
intro 9197
gen 9198
gen 9199
gen 9200
gen 9201
mp 771 9158 9202
intro 9203
imp 732 89
all 9205
+ 307 17
= 728 9207
= 2769 5484
= 127 112
imp 9209 9210
= 5463 13
= 389 5
imp 9212 9213
all 9214
spec 46 112 1577
spec 9215 17 9216
spec 9211 307 9217
+ 6068 127
= 9219 1
= 260 1
* 723 1
+ 9222 112
+ 6068 112
= 9223 9224
= 305 723
imp 9226 89
all 9227
imp 9228 89
= 722 927
imp 9230 89
all 9231
imp 9232 89
+ 1053 112
= 9234 260
+ 9222 127
= 9236 260
imp 9237 204
imp 9235 9238
imp 9233 9239
= 1334 2129
imp 9241 89
all 9242
imp 9243 89
+ 1206 127
= 9245 683
* 927 1
+ 9247 389
= 9248 683
imp 9249 204
imp 9246 9250
imp 9244 9251
all 9252
= 2412 2218
imp 9254 89
all 9255
imp 9256 89
+ 3312 389
= 9258 280
* 2129 1
+ 9260 17
= 9261 280
imp 9262 204
imp 9259 9263
imp 9257 9264
all 9265
all 9266
= 722 4024
imp 9268 89
all 9269
imp 9270 89
+ 3645 112
= 9272 862
* 2218 1
+ 9274 17
= 9275 862
imp 9276 204
imp 9273 9277
imp 9271 9278
all 9279
all 9280
all 9281
= 728 1286
= 731 1286
imp 9284 204
imp 9283 9285
imp 727 9286
all 9287
all 9288
all 9289
all 9290
spec 740 389 1577
spec 9291 127 9292
spec 9282 17 9293
spec 9267 112 9294
spec 9253 1 9295
spec 9240 5 9296
mp 9229 9297 1577
mp 732 9298 1577
mp 729 9299 1577
mp 108 3185 9300
= 1334 927
imp 9302 89
all 9303
imp 9304 89
= 9219 260
= 9223 260
imp 9307 337
imp 9306 9308
imp 9305 9309
= 2412 2129
imp 9311 89
all 9312
imp 9313 89
+ 1206 389
= 9315 683
+ 9247 127
= 9317 683
imp 9318 204
imp 9316 9319
imp 9314 9320
all 9321
= 2833 2218
imp 9323 89
all 9324
imp 9325 89
+ 3312 260
= 9327 280
imp 9328 9263
imp 9326 9329
all 9330
all 9331
spec 9282 112 9293
spec 9332 17 9333
spec 9322 5 9334
spec 9310 1 9335
mp 727 9336 1577
mp 729 9337 1577
mp 732 9338 1577
mp 204 9301 9339
subst 4587 5 1 9340 4595
subst 3744 1 5 9341 3811
refl 9207
law 9343
subst 9225 5 1 9342 9344
= 1 9234
refl 731
law 9347
subst 9346 731 389 1577 9348
subst 9221 731 9207 9345 9349
subst 9220 389 9207 9350 1577
mp 9208 9218 9351
mp 5941 1577 9352
intro 9353
gen 9354
mp 9206 1577 9355
intro 9356
dne 9357
mp 37 1577 9358
intro 9359
gen 9360
mp 749 1577 9361
intro 9362
dne 9363
intro 9364
mp 757 1577 1577
intro 9366
intro 9367
mp 759 1577 9368
intro 9369
dne 9370
mp 757 9365 9371
intro 9372
mp 472 1577 1577
intro 9374
intro 9375
mp 759 1577 9376
intro 9377
dne 9378
mp 472 9373 9379
intro 9380
mp 760 9381 1577
intro 9382
mp 750 1577 1577
intro 9384
intro 9385
mp 752 1577 9386
intro 9387
dne 9388
mp 750 9383 9389
intro 9390
mp 745 1577 1577
intro 9392
intro 9393
mp 752 1577 9394
intro 9395
dne 9396
mp 745 9391 9397
intro 9398
mp 753 9399 1577
intro 9400
intro 9401
gen 9402
gen 9403
gen 9404
gen 9405
mp 766 9204 9406
intro 9407
s 9219
+ 9409 1
= 9410 9219
imp 9411 89
all 9412
imp 9413 89
spec 181 728 1577
+ 9234 1
= 9416 9219
imp 9417 89
all 9418
imp 9419 89
= 9410 9234
imp 9421 89
all 9422
imp 9423 89
+ 6419 389
s 9425
+ 9426 1
+ 2824 127
= 9427 9428
imp 9429 89
all 9430
imp 9431 89
+ 9428 1
= 9433 5
imp 9434 89
all 9435
imp 9436 89
= 9427 5
imp 9438 89
all 9439
imp 9440 89
imp 9437 9441
imp 9432 9442
* 2129 127
+ 9444 260
s 9445
+ 9446 1
= 9447 17
imp 9448 89
all 9449
imp 9450 89
= 9447 5
imp 9452 89
all 9453
imp 9454 89
imp 108 9455
imp 9451 9456
all 9457
s 728
spec 125 9459 1577
spec 9458 731 9460
spec 9443 728 9461
+ 6068 723
+ 9463 1
= 9464 9234
imp 9465 89
all 9466
imp 9467 89
= 9410 9463
imp 9469 89
all 9470
imp 9471 89
+ 6419 927
= 9427 9473
imp 9474 89
all 9475
imp 9476 89
+ 9473 1
= 9478 5
imp 9479 89
all 9480
imp 9481 89
imp 9482 9441
imp 9477 9483
+ 307 306
spec 9458 9485 9460
spec 9484 731 9486
+ 6068 306
+ 9488 1
= 9489 9463
imp 9490 89
all 9491
imp 9492 89
= 9410 9488
imp 9494 89
all 9495
imp 9496 89
+ 6419 723
= 9427 9498
imp 9499 89
all 9500
imp 9501 89
+ 9498 1
= 9503 5
imp 9504 89
all 9505
imp 9506 89
imp 9507 9441
imp 9502 9508
+ 307 304
spec 9458 9510 9460
spec 9509 9485 9511
= 9459 9510
= 9409 1
imp 9514 9441
spec 110 9459 1577
spec 9515 9510 9516
= 1 9488
addS 307 112
law 9519
refl 9510
law 9521
subst 9518 9510 9459 9520 9522
mp 9513 9517 9523
mp 9497 9512 9524
+ 6068 1
= 9526 6068
imp 9527 89
all 9528
imp 9529 89
+ 6419 1
= 9531 6419
imp 9532 89
all 9533
imp 9534 89
+ 6419 5
= 9503 9536
imp 9537 89
all 9538
imp 9539 89
imp 3214 9540
imp 9535 9541
+ 9444 1
= 9543 9444
imp 9544 89
all 9545
imp 9546 89
+ 9444 17
+ 9548 1
+ 9444 5
= 9549 9550
imp 9551 89
all 9552
imp 9553 89
imp 108 9554
imp 9547 9555
all 9556
+ 7470 1
= 9558 112
imp 9559 89
all 9560
imp 9561 89
+ 7470 17
+ 9563 1
= 9564 135
imp 9565 89
all 9566
imp 9567 89
imp 108 9568
imp 9562 9569
all 9570
all 9571
spec 144 307 1577
spec 9572 307 9573
spec 9557 304 9574
spec 9542 306 9575
spec 92 307 1577
mp 9530 9576 9577
mp 727 9578 1577
mp 9493 9525 9579
mp 9472 9487 9580
+ 1053 1
= 9582 9234
imp 9583 89
all 9584
imp 9585 89
= 9464 1053
imp 9587 89
all 9588
imp 9589 89
= 9478 2824
imp 9591 89
all 9592
imp 9593 89
= 2825 5
imp 9595 89
all 9596
imp 9597 89
imp 9598 9482
imp 9594 9599
+ 9444 2129
+ 9601 1
= 9602 17
imp 9603 89
all 9604
imp 9605 89
= 9602 5
imp 9607 89
all 9608
imp 9609 89
imp 108 9610
imp 9606 9611
all 9612
spec 125 9485 1577
spec 9613 730 9614
spec 9600 731 9615
* 723 168
+ 9617 1
= 9618 1053
imp 9619 89
all 9620
imp 9621 89
= 9464 9617
imp 9623 89
all 9624
imp 9625 89
* 927 304
= 9478 9627
imp 9628 89
all 9629
imp 9630 89
+ 9627 1
= 9632 5
imp 9633 89
all 9634
imp 9635 89
imp 9636 9482
imp 9631 9637
* 306 6
spec 9613 9639 9614
spec 9638 730 9640
= 9485 9639
= 9463 1
imp 9643 9482
spec 110 9485 1577
spec 9644 9639 9645
= 1 9617
mulS 306 5
law 9648
refl 9639
law 9650
subst 9647 9639 9485 9649 9651
mp 9642 9646 9652
mp 9626 9641 9653
= 9632 1206
imp 9655 89
all 9656
imp 9657 89
imp 3047 9658
imp 6418 9659
= 2833 2129
imp 9661 89
all 9662
imp 9663 89
= 2839 3312
imp 9665 89
all 9666
imp 9667 89
imp 108 9668
imp 9664 9669
all 9670
= 3421 112
imp 9672 89
all 9673
imp 9674 89
* 2218 17
+ 9676 1
= 9677 148
imp 9678 89
all 9679
imp 9680 89
imp 108 9681
imp 9675 9682
all 9683
all 9684
spec 157 306 1577
spec 9685 306 9686
spec 9671 6 9687
spec 9660 1 9688
mp 6414 9689 6452
mp 186 9690 1577
mp 9622 9654 9691
mp 9590 9616 9692
= 731 731
spec 9584 17 1577
mp 9694 9695 9348
intro 9696
mp 9586 9693 9697
mp 9468 9581 9698
mp 9424 9462 9699
= 731 728
= 9234 1
imp 9702 9437
spec 110 731 1577
spec 9703 728 9704
= 1 9219
refl 728
law 9707
subst 9706 728 389 1577 9708
subst 9702 389 728 9709 1577
mp 9701 9705 9710
mp 9420 9700 9711
mp 9414 9415 9712
intro 9713
imp 204 89
spec 221 1 1577
spec 220 5 9716
mp 9715 9717 1577
mp 186 9714 9718
intro 9719
dne 9720
intro 9721
intro 9722
intro 9723
gen 9724
gen 9725
gen 9726
gen 9727
gen 9728
gen 9729
mp 741 9408 9730
intro 9731
+ 5 271
= 9733 127
spec 8602 271 1577
* 5 593
+ 17 9736
= 9737 1
= 25 42
spec 15 5 1577
spec 9739 271 9740
subst 9738 272 127 9179 9741
mp 9734 9735 9742
intro 9743
mp 8604 1577 9744
intro 9745
gen 9746
mp 275 9171 9747
intro 9748
dne 9749
intro 9750
gen 9751
gen 9752
gen 9753
gen 9754
mp 721 9732 9755
intro 9756
* 6 389
s 9758
* 9759 1
* 8452 17
s 9761
= 9760 9762
imp 9763 89
all 9764
imp 9765 89
imp 3022 9766
all 9767
imp 9768 89
all 9769
imp 204 537
imp 369 9771
all 9772
* 6 260
s 9774
* 9775 1
* 7070 17
s 9777
= 9776 9778
imp 9779 89
all 9780
imp 9781 89
imp 588 9782
all 9783
imp 9784 89
all 9785
imp 9786 89
imp 9773 9787
imp 529 9788
spec 607 17 1577
spec 9789 5 9790
mp 658 9791 1577
mp 665 9792 1577
+ 8457 112
= 5 9794
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 9034 9799
imp 9800 89
imp 838 8104
imp 264 9802
all 9803
all 9804
imp 9805 89
imp 9801 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
s 9173
* 592 389
+ 9813 17
* 9812 9814
+ 389 9815
= 9816 627
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
imp 625 9821
imp 9822 89
* 8483 112
s 9824
* 8482 683
+ 9826 127
* 9825 9827
+ 683 9828
= 9829 685
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 682 9834
imp 9835 89
imp 692 9836
imp 676 9837
all 9838
all 9839
imp 9840 89
imp 9823 9841
imp 9842 89
s 487
* 265 127
+ 9845 5
* 9844 9846
+ 127 9847
spec 9809 9848 1577
= 25 592
imp 9850 89
all 9851
imp 9852 89
imp 121 7298
spec 175 5 1577
spec 9854 265 9855
= 128 592
imp 9857 89
all 9858
imp 9859 89
imp 2353 121
imp 2366 9861
= 128 17
imp 9863 89
all 9864
imp 9865 89
imp 108 794
imp 9866 9867
all 9868
spec 125 5 1577
spec 9869 112 9870
spec 9862 265 9871
mp 2349 9872 1577
+ 6968 1
= 9874 592
imp 9875 89
all 9876
imp 9877 89
= 128 6968
imp 9879 89
all 9880
imp 9881 89
* 51 389
= 1277 9883
imp 9884 89
all 9885
imp 9886 89
+ 9883 1
= 9888 5
imp 9889 89
all 9890
imp 9891 89
imp 9892 2353
imp 9887 9893
= 1728 17
imp 9895 89
all 9896
imp 9897 89
imp 108 7898
imp 9898 9899
all 9900
spec 125 112 1577
spec 9901 6546 9902
spec 9894 265 9903
= 112 6546
imp 5942 2353
spec 110 112 1577
spec 9906 6546 9907
= 1 6968
spec 56 112 1577
refl 6546
law 9911
subst 9909 6546 112 9910 9912
mp 9905 9908 9913
mp 9882 9904 9914
= 233 304
imp 9916 89
all 9917
imp 9918 89
= 233 306
imp 9920 89
all 9921
imp 9922 89
= 9888 307
imp 9924 89
all 9925
imp 9926 89
imp 2353 9927
imp 9923 9928
= 233 723
imp 9930 89
all 9931
imp 9932 89
+ 2737 1
= 9934 1053
imp 9935 89
all 9936
imp 9937 89
imp 108 9938
imp 9933 9939
all 9940
= 9934 148
imp 9942 89
all 9943
imp 9944 89
imp 108 9945
imp 658 9946
all 9947
all 9948
spec 157 51 1577
spec 9949 168 9950
spec 9941 112 9951
spec 9929 112 9952
spec 425 17 1577
mp 9919 9953 9954
mp 2345 9955 2381
mp 9878 9915 9956
mp 9860 9873 9957
mp 9853 9856 9958
mp 625 1577 9959
* 1 9846
+ 9961 127
* 9962 266
+ 9963 5
= 9848 9964
spec 9818 9962 1577
s 635
* 9967 9814
+ 389 9968
* 1 9814
+ 9970 389
* 9971 593
+ 9972 17
= 9969 9973
s 9035
* 8451 260
+ 9976 5
* 9975 9977
+ 260 9978
* 1 9977
+ 9980 260
* 9981 8452
+ 9982 5
= 9979 9983
all 9984
s 9058
* 8482 17
+ 9987 5
* 9986 9988
+ 17 9989
* 1 9988
+ 9991 17
* 9992 8483
+ 9993 5
= 9990 9994
all 9995
all 9996
spec 620 265 1577
spec 9997 127 9998
spec 9985 5 9999
spec 9974 1 10000
mp 9965 9966 10001
intro 10002
mp 9820 9960 10003
intro 10004
mp 9823 1577 10005
= 9113 9828
imp 10007 89
all 10008
imp 10009 89
* 7632 1
= 10011 5
imp 10012 89
all 10013
imp 10014 89
+ 280 5
= 10016 7669
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 7668 10021
imp 10022 89
imp 10015 10023
imp 7676 10024
+ 9976 112
* 9762 10026
= 169 7678
imp 10028 89
all 10029
imp 10030 89
+ 7683 17
= 862 10032
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
imp 10031 10037
imp 10038 89
* 7678 1
= 10040 5
imp 10041 89
all 10042
imp 10043 89
+ 862 5
= 10045 10032
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10031 10050
imp 10051 89
imp 10044 10052
imp 10039 10053
all 10054
= 169 8229
imp 10056 89
all 10057
imp 10058 89
+ 8234 17
= 1286 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10059 10065
imp 10066 89
* 8229 1
= 10068 5
imp 10069 89
all 10070
imp 10071 89
+ 1286 5
= 10073 10060
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10059 10078
imp 10079 89
imp 10072 10080
imp 10067 10081
all 10082
all 10083
= 1744 627
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 625 10089
imp 10090 89
+ 1744 5
= 10092 627
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 625 10097
imp 10098 89
imp 639 10099
imp 10091 10100
all 10101
all 10102
all 10103
spec 653 260 1577
spec 10104 389 10105
spec 10084 5 10106
spec 10055 1 10107
spec 10025 10027 10108
mp 692 10109 1577
= 9113 9825
imp 10111 89
all 10112
imp 10113 89
* 927 683
s 10115
* 10116 127
s 10117
= 10011 10118
imp 10119 89
all 10120
imp 10121 89
* 10118 5
= 10011 10123
imp 10124 89
all 10125
imp 10126 89
imp 10122 10127
= 10040 17
imp 10129 89
all 10130
imp 10131 89
= 10040 69
imp 10133 89
all 10134
imp 10135 89
imp 10132 10136
all 10137
spec 446 9759 1577
spec 10138 9762 10139
spec 10128 10026 10140
= 7 260
imp 10142 89
all 10143
imp 10144 89
* 6 683
s 10146
* 10147 1
= 10148 10118
imp 10149 89
all 10150
imp 10151 89
imp 10145 10152
spec 10153 5 1577
mp 676 10154 1577
mp 10114 10141 10155
mp 10010 10110 10156
intro 10157
intro 10158
gen 10159
gen 10160
mp 9840 10006 10161
intro 10162
mp 9843 9849 10163
intro 10164
mp 9811 1577 10165
intro 10166
gen 10167
mp 9770 9793 10168
intro 10169
dne 10170
intro 10171
intro 10172
intro 10173
gen 10174
gen 10175
gen 10176
gen 10177
mp 716 9757 10178
intro 10179
mp 625 1577 1577
intro 10181
intro 10182
mp 633 1577 10183
intro 10184
dne 10185
mp 625 1577 10186
mp 631 1577 1577
intro 10188
intro 10189
mp 633 1577 10190
intro 10191
dne 10192
+ 260 17
= 10194 9794
imp 10195 89
all 10196
imp 10197 89
= 9035 17
imp 10199 89
all 10200
+ 683 112
+ 8488 127
= 10202 10203
imp 10204 89
all 10205
imp 10206 89
* 8 8452
+ 10208 112
= 10194 10209
spec 10205 8 1577
* 18 8483
+ 10212 127
= 5484 10213
* 5 8452
+ 10215 112
= 1 683
refl 260
law 10218
subst 10217 260 10216 1577 10219
* 17 8483
+ 10221 127
+ 10222 1
= 10223 10213
* 8483 5
= 1 10225
refl 9035
law 10227
subst 10226 9035 17 1577 10228
subst 5944 17 9035 10229 5952
+ 10222 10225
= 10231 1
* 1 1621
* 5 1621
+ 390 112
+ 10234 10235
+ 5 10236
+ 3984 10237
+ 10233 10238
+ 1 10239
= 1 10213
= 10213 1
+ 10234 390
+ 5 10243
+ 3984 10244
+ 10233 10245
+ 1 10246
+ 10247 112
* 5 1669
* 17 1669
+ 10250 2004
+ 17 10251
+ 975 10252
+ 10249 10253
+ 5 10254
+ 10255 127
= 10256 1
+ 10246 112
+ 1 10258
+ 10254 127
+ 5 10260
= 10261 8
= 10260 1
+ 10245 112
+ 10233 10264
+ 10253 127
+ 10249 10266
+ 10249 1
= 10267 10268
= 10266 1
+ 10244 112
+ 3984 10271
+ 10252 127
+ 975 10273
= 10274 3960
= 10273 1
+ 10243 112
+ 5 10277
+ 10251 127
+ 17 10279
= 10280 25
+ 10251 1
+ 2004 1
+ 10250 10283
= 10282 10284
* 112 1775
+ 10286 5
+ 10287 1
+ 10286 8
= 10288 10289
all 10290
spec 23 10234 1577
spec 10291 390 10292
spec 10285 112 10293
refl 10278
law 10295
subst 10281 10277 10236 10294 10296
+ 10252 1
+ 17 10282
= 10298 10299
+ 112 8
= 159 10301
all 10302
spec 23 5 1577
spec 10303 10243 10304
spec 10300 112 10305
subst 10276 10278 10237 10297 10306
refl 10272
law 10308
subst 10275 10271 10237 10307 10309
+ 10253 1
+ 975 10298
= 10311 10312
+ 3965 5
+ 10314 1
+ 3965 8
= 10315 10316
all 10317
spec 23 3984 1577
spec 10318 10244 10319
spec 10313 112 10320
subst 10270 10272 10238 10310 10321
refl 10265
law 10323
subst 10269 10264 10238 10322 10324
+ 10254 1
+ 10249 10311
= 10326 10327
* 17 1775
+ 10329 5
+ 10330 1
+ 10329 8
= 10331 10332
all 10333
spec 23 10233 1577
spec 10334 10245 10335
spec 10328 112 10336
subst 10263 10265 10239 10325 10337
refl 10259
law 10339
subst 10262 10258 10239 10338 10340
+ 10255 1
+ 5 10326
= 10342 10343
spec 23 1 1577
spec 22 10246 10345
spec 10344 112 10346
subst 10257 10259 10240 10341 10347
= 10213 2769
= 10212 1
+ 1621 389
+ 51 10351
* 13 10352
+ 5 17
+ 1669 260
+ 51 10355
* 10354 10356
= 10357 1
+ 10233 3984
+ 1 10359
+ 10360 10244
+ 10249 975
+ 5 10362
+ 10363 10252
= 10364 1
+ 10359 10244
+ 1 10366
+ 10362 10252
+ 5 10368
= 10369 8
+ 10362 1
+ 10249 3960
= 10371 10372
spec 10334 3984 10335
spec 10373 10244 10374
refl 10367
law 10376
subst 10370 10366 10246 10375 10377
+ 10363 1
+ 5 10371
= 10379 10380
spec 22 10359 10345
spec 10381 10244 10382
subst 10365 10367 10247 10378 10383
* 1 10352
* 5 10352
+ 10385 10386
* 5 10356
* 17 10356
+ 10388 10389
= 10390 1
+ 10360 10386
+ 10363 10389
= 10393 10379
= 10389 1
* 5 10351
+ 3107 10396
* 17 10355
+ 3117 10398
= 10399 1
+ 5 10396
+ 17 10398
= 10402 25
+ 1669 1
* 17 10404
+ 10250 70
= 10405 10406
* 112 8
+ 148 435
= 10408 10409
all 10410
spec 74 5 1577
spec 10411 1621 10412
spec 10407 389 10413
refl 10401
law 10415
subst 10403 10396 10243 10414 10416
+ 1 10398
= 10399 10418
refl 10397
law 10420
subst 10419 3107 5 5219 10421
subst 10400 10401 10244 10417 10422
* 17 233
+ 3117 70
= 10424 10425
spec 10411 51 10412
spec 10426 10351 10427
subst 10395 10397 10244 10423 10428
refl 10392
law 10430
subst 10394 10386 10244 10429 10431
+ 1 10389
= 10390 10433
= 10388 1
* 1 10351
+ 52 10436
* 5 10355
+ 3107 10438
= 10439 1
+ 1 10436
+ 5 10438
= 10442 8
* 5 10404
+ 10249 59
= 10444 10445
spec 74 1 1577
spec 73 1621 10447
spec 10446 389 10448
refl 10441
law 10450
subst 10443 10436 10359 10449 10451
+ 1 10438
= 10439 10453
refl 10437
law 10455
subst 10454 52 1 3163 10456
subst 10440 10441 10360 10452 10457
* 5 233
+ 3107 59
= 10459 10460
spec 73 51 10447
spec 10461 10351 10462
subst 10435 10437 10360 10458 10463
refl 10387
law 10465
subst 10434 10385 10360 10464 10466
subst 10391 10392 10361 10432 10467
* 10354 1
+ 59 70
= 10469 10470
spec 80 1 1577
spec 79 5 10472
spec 10471 10352 10473
subst 10358 10387 10361 10468 10474
subst 10358 10361 10247 10384 10475
* 13 8452
* 10354 8483
= 10478 10469
= 8483 1
+ 10351 51
+ 10355 51
= 10482 1
+ 51 389
+ 1621 10484
+ 1669 233
+ 51 10404
= 10486 10487
+ 1775 8
+ 1775 1
+ 5 10490
= 10489 10491
all 10492
spec 34 1621 1577
spec 10493 51 10494
spec 10488 389 10495
+ 1621 5523
+ 260 51
+ 1669 10498
= 10499 10404
+ 1 260
= 1728 10501
spec 15 389 1577
spec 10502 51 10503
refl 10497
law 10505
subst 10500 5523 10484 10504 10506
+ 10355 1
+ 1669 1728
= 10508 10509
+ 1775 5
+ 10511 1
= 10512 10489
all 10513
spec 23 1621 1577
spec 10514 389 10515
spec 10510 51 10516
subst 10483 10497 10485 10507 10517
subst 10483 10485 10352 10496 10518
s 10351
= 1 10482
+ 10351 0
s 10522
+ 10355 0
s 10524
= 10525 193
add0 10351
law 10527
refl 10523
law 10529
subst 10526 10522 10351 10528 10530
addS 10351 0
law 10532
subst 10483 10523 10520 10531 10533
refl 10481
law 10535
subst 10521 10481 10520 10534 10536
= 8483 193
= 8482 1
* 2733 389
* 10484 260
= 10541 1
+ 389 1621
spec 10502 1621 10503
+ 9883 1621
* 51 260
+ 10546 1669
+ 1 1669
= 10547 10548
spec 56 389 1577
refl 10545
law 10551
subst 10549 9883 389 10550 10552
* 10484 1
+ 55 4637
= 10554 10555
spec 2760 127 2761
spec 10556 389 10557
subst 10542 10545 10543 10553 10558
subst 10542 10543 10351 10544 10559
= 8482 5277
= 723 1
= 1 5523
= 5523 1
= 5130 193
add0 127
law 10566
refl 2779
law 10568
subst 10565 2778 127 10567 10569
addS 127 0
law 10571
subst 10564 2779 306 10570 10572
refl 2773
law 10574
subst 10563 2773 306 10573 10575
subst 10562 2773 2733 5526 10576
refl 8451
law 10578
subst 10561 306 2733 10577 10579
subst 10539 10540 10351 10560 10580
refl 8452
law 10582
subst 10538 8451 10351 10581 10583
subst 10480 10520 10481 10537 10584
subst 10480 10481 10352 10519 10585
refl 10477
law 10587
subst 10479 8452 10352 10586 10588
= 10212 8488
spec 9739 1 9740
refl 10208
law 10592
subst 10590 8 13 10591 10593
subst 10350 10477 10353 10589 10594
subst 10350 10353 10247 10476 10595
refl 10209
law 10597
subst 10349 10208 10247 10596 10598
subst 10242 10248 10240 10348 10599
subst 10241 10209 10240 10600 10598
+ 10237 10360
+ 2004 127
+ 10250 10603
+ 17 10604
+ 10605 10363
= 10606 1
+ 3984 10236
+ 10233 10608
+ 1 10609
+ 5 10610
+ 975 10604
+ 10249 10612
+ 5 10613
+ 17 10614
= 10615 1
+ 5 10609
+ 1 10617
+ 17 10613
+ 5 10619
= 10620 8
= 10619 1
+ 5 10608
+ 10233 10623
+ 17 10612
+ 10249 10625
= 10626 10268
+ 17 3960
+ 975 25
= 10628 10629
+ 5 113
= 10301 10631
all 10632
spec 34 5 1577
spec 10633 3984 10634
spec 10630 10236 10635
refl 10624
law 10637
subst 10627 10623 10238 10636 10638
+ 17 10268
+ 10249 25
= 10640 10641
spec 10633 10233 10634
spec 10642 10608 10643
subst 10622 10624 10239 10639 10644
refl 10618
law 10646
subst 10621 10617 10239 10645 10647
spec 10633 1 10634
spec 32 10609 10649
subst 10616 10618 10240 10648 10650
+ 10236 10360
+ 5 10652
+ 10604 10363
+ 17 10654
= 10655 25
= 10654 1
+ 3984 10235
+ 10233 10658
+ 1 10659
+ 10234 10660
+ 975 10603
+ 10249 10662
+ 5 10663
+ 10250 10664
= 10665 1
+ 10234 10659
+ 1 10667
+ 10250 10663
+ 5 10669
= 10670 8
= 10669 1
+ 10234 10658
+ 10233 10673
+ 10250 10662
+ 10249 10675
= 10676 10268
+ 10250 3960
+ 10250 1
+ 975 10679
= 10678 10680
+ 10286 1
+ 5 10682
= 10289 10683
all 10684
spec 34 10234 1577
spec 10685 3984 10686
spec 10681 10235 10687
refl 10674
law 10689
subst 10677 10673 10608 10688 10690
+ 10250 10268
+ 10249 10679
= 10692 10693
spec 10685 10233 10686
spec 10694 10658 10695
subst 10672 10674 10609 10691 10696
refl 10668
law 10698
subst 10671 10667 10609 10697 10699
+ 10250 8
+ 5 10679
= 10701 10702
spec 10685 1 10686
spec 10703 10659 10704
subst 10666 10668 10610 10700 10705
+ 10235 10360
+ 10234 10707
+ 10603 10363
+ 10250 10709
= 10710 10679
= 10709 1
+ 3984 112
+ 10233 10713
+ 1 10714
+ 390 10715
+ 975 127
+ 10249 10717
+ 5 10718
+ 2004 10719
= 10720 1
+ 390 10714
+ 1 10722
+ 2004 10718
+ 5 10724
= 10725 8
= 10724 1
+ 390 10713
+ 10233 10728
+ 2004 10717
+ 10249 10730
= 10731 10268
+ 2004 3960
+ 975 10283
= 10733 10734
+ 2023 8
+ 2023 1
+ 5 10737
= 10736 10738
all 10739
spec 34 390 1577
spec 10740 3984 10741
spec 10735 112 10742
refl 10729
law 10744
subst 10732 10728 10658 10743 10745
+ 2004 10268
+ 10249 10283
= 10747 10748
spec 10740 10233 10741
spec 10749 10713 10750
subst 10727 10729 10659 10746 10751
refl 10723
law 10753
subst 10726 10722 10659 10752 10754
+ 2004 8
+ 5 10283
= 10756 10757
spec 10740 1 10741
spec 10758 10714 10759
subst 10721 10723 10660 10755 10760
+ 112 10360
+ 390 10762
+ 127 10363
+ 2004 10764
= 10765 10283
= 10764 1
+ 112 10359
+ 1 10768
+ 127 10362
+ 5 10770
= 10771 8
= 10770 1
+ 112 3984
+ 10233 10774
+ 127 975
+ 10249 10776
= 10777 10268
spec 2770 3984 2771
refl 10775
law 10780
subst 10778 10774 10713 10779 10781
+ 127 10268
+ 10249 128
= 10783 10784
+ 389 8
+ 5 1277
= 10786 10787
all 10788
spec 34 112 1577
spec 10789 10233 10790
spec 10785 3984 10791
subst 10773 10775 10714 10782 10792
refl 10769
law 10794
subst 10772 10768 10714 10793 10795
spec 10789 1 10790
spec 5517 10359 10797
subst 10767 10769 10715 10796 10798
refl 10763
law 10800
subst 10766 10762 10715 10799 10801
+ 10603 1
+ 2004 128
= 10803 10804
+ 2023 5
+ 10806 1
= 10807 10736
all 10808
spec 23 390 1577
spec 10809 112 10810
spec 10805 10360 10811
subst 10712 10763 10716 10802 10812
subst 10712 10716 10660 10761 10813
refl 10708
law 10815
subst 10711 10707 10660 10814 10816
+ 10604 1
+ 10250 10803
= 10818 10819
spec 10291 10235 10292
spec 10820 10360 10821
subst 10657 10708 10661 10817 10822
subst 10657 10661 10610 10706 10823
refl 10653
law 10825
subst 10656 10652 10610 10824 10826
+ 10605 1
+ 17 10818
= 10828 10829
spec 10303 10236 10304
spec 10830 10360 10831
subst 10607 10653 10611 10827 10832
subst 10607 10611 10240 10651 10833
+ 10237 9035
+ 10605 10225
= 10836 10828
= 10225 1
* 10352 1
* 10356 5
= 10840 1
* 10351 1
+ 55 10842
* 10355 5
+ 245 10844
= 10845 1
+ 1 10842
+ 5 10844
= 10848 8
= 10844 1
* 1621 1
+ 10851 4637
* 1669 5
* 260 5
+ 10853 10854
= 10855 1
+ 10233 4637
+ 10249 10854
= 10858 10268
* 260 1
= 10860 5277
spec 66 389 1577
spec 10861 1 10862
refl 10857
law 10864
subst 10859 4637 3984 10863 10865
+ 1 10854
= 10855 10867
= 10853 1
* 127 3984
* 389 975
= 10871 1
* 2591 389
* 390 1
* 5 4637
= 10874 10875
spec 85 127 5390
spec 10876 389 10877
* 2590 389
* 2368 260
= 10880 5277
= 4637 3984
spec 66 127 1577
spec 10882 1 10883
refl 10879
law 10885
subst 10881 2590 2591 10884 10886
= 1 10880
* 10854 1
* 260 59
= 10889 10890
all 10891
spec 86 127 1577
spec 10892 1 10893
spec 5404 389 10894
subst 10888 10879 10870 10895 10886
subst 10872 10879 10873 10887 10896
subst 10872 10873 10233 10878 10897
* 127 4637
* 389 10854
= 10900 4637
refl 10899
law 10902
subst 10901 4637 3984 10863 10903
* 1669 1
* 389 10860
= 10905 10906
spec 10892 389 10893
spec 10907 1 10908
subst 10869 10899 10870 10904 10909
subst 10869 10870 10233 10898 10910
refl 10852
law 10912
subst 10868 10851 10233 10911 10913
subst 10856 10857 10359 10866 10914
* 10355 1
+ 10905 10860
= 10916 10917
* 10511 1
* 1775 1
+ 10920 59
= 10919 10921
all 10922
spec 80 1621 1577
spec 10923 389 10924
spec 10918 1 10925
subst 10850 10852 10359 10915 10926
refl 10847
law 10928
subst 10849 10842 10359 10927 10929
+ 1 10844
= 10845 10931
spec 56 1 1577
refl 10843
law 10934
subst 10932 55 1 10933 10935
subst 10846 10847 10360 10930 10936
* 10356 1
+ 55 10916
= 10938 10939
spec 2760 10351 2761
spec 10940 1 10941
subst 10841 10843 10360 10937 10942
= 10225 64
subst 10944 8452 10352 10586 10228
subst 10838 10839 10360 10943 10945
refl 10835
law 10947
subst 10837 9035 10360 10946 10948
+ 1 10225
= 10231 10950
= 10222 1
= 10222 2769
= 10221 1
= 10221 70
refl 10215
law 10956
subst 10955 8452 10352 10586 10957
subst 10954 10386 10244 10429 10958
refl 10216
law 10960
subst 10953 10215 10244 10959 10961
subst 10952 10271 10237 10307 10962
+ 10216 9035
refl 10964
law 10965
subst 10951 10216 10237 10963 10966
subst 10232 10835 10602 10949 10967
subst 10232 10602 10240 10834 10968
subst 10232 10240 10209 10601 10969
subst 10224 9035 17 10230 10970
subst 10214 10216 260 10220 10971
mp 10210 10211 10972
intro 10973
mp 10207 1577 10974
intro 10975
gen 10976
mp 10201 1577 10977
intro 10978
dne 10979
mp 10198 1577 10980
intro 10981
gen 10982
mp 630 10193 10983
intro 10984
dne 10985
mp 644 10187 10986
intro 10987
intro 10988
intro 10989
gen 10990
gen 10991
gen 10992
gen 10993
gen 10994
mp 654 10180 10995
intro 10996
+ 5126 17
* 308 10998
+ 112 10999
= 11000 1
* 1 1393
* 1 1519
* 112 112
* 17 11004
* 1 11005
+ 17 1519
+ 5 11007
+ 11006 11008
+ 11003 11009
+ 11002 11010
+ 64 11011
* 5 10998
+ 11013 112
* 11014 306
+ 11015 17
= 1 11016
= 11016 1
+ 11006 11007
+ 11003 11019
+ 11002 11020
+ 64 11021
+ 11022 5
* 5 2583
* 5 1538
* 127 127
* 112 11026
* 5 11027
+ 112 1538
+ 11028 11029
+ 11025 11030
+ 11024 11031
+ 1516 11032
+ 11033 17
= 11034 1
+ 11021 5
+ 64 11036
+ 11032 17
+ 1516 11038
+ 1516 1
= 11039 11040
= 11038 1
+ 11020 5
+ 11002 11043
+ 11031 17
+ 11024 11045
+ 11024 1
= 11046 11047
= 11045 1
+ 11019 5
+ 11003 11050
+ 11030 17
+ 11025 11052
+ 11025 1
= 11053 11054
= 11052 1
+ 11007 5
+ 11006 11057
+ 11029 17
+ 11028 11059
+ 11028 1
= 11060 11061
= 11059 1
+ 5 1519
+ 17 11064
+ 112 25
+ 17 113
= 11066 11067
spec 5518 5 5519
spec 11068 1519 11069
+ 1519 5
+ 17 11071
+ 1538 17
+ 112 11073
= 11074 113
+ 1538 1
+ 1 1538
= 11076 11077
spec 15 1519 1577
spec 11078 5 11079
refl 11072
law 11081
subst 11075 11071 11064 11080 11082
+ 11029 1
+ 112 11076
= 11084 11085
spec 5536 1519 5537
spec 11086 5 11087
subst 11063 11072 11065 11083 11088
subst 11063 11065 11008 11070 11089
refl 11058
law 11091
subst 11062 11057 11008 11090 11092
+ 11030 1
+ 11028 11084
= 11094 11095
* 389 389
* 127 11097
* 17 11098
+ 11099 5
+ 11100 1
+ 11099 8
= 11101 11102
all 11103
spec 23 11006 1577
spec 11104 11007 11105
spec 11096 5 11106
subst 11056 11058 11009 11093 11107
refl 11051
law 11109
subst 11055 11050 11009 11108 11110
+ 11031 1
+ 11025 11094
= 11112 11113
* 17 1621
+ 11115 5
+ 11116 1
+ 11115 8
= 11117 11118
all 11119
spec 23 11003 1577
spec 11120 11019 11121
spec 11114 5 11122
subst 11049 11051 11010 11111 11123
refl 11044
law 11125
subst 11048 11043 11010 11124 11126
+ 11032 1
+ 11024 11112
= 11128 11129
* 17 935
+ 11131 5
+ 11132 1
+ 11131 8
= 11133 11134
all 11135
spec 23 11002 1577
spec 11136 11020 11137
spec 11130 5 11138
subst 11042 11044 11011 11127 11139
refl 11037
law 11141
subst 11041 11036 11011 11140 11142
+ 11033 1
+ 1516 11128
= 11144 11145
+ 11071 1
+ 1519 8
= 11147 11148
all 11149
spec 23 64 1577
spec 11150 11021 11151
spec 11146 5 11152
subst 11035 11037 11012 11143 11153
= 11016 42
= 11015 1
+ 11003 17
+ 64 11157
* 11158 2731
+ 11025 112
+ 1516 11160
* 11161 2733
= 11162 1
+ 64 11002
+ 11164 11020
+ 1516 11024
+ 11166 1
+ 1516 11047
= 11167 11168
spec 11150 11002 11151
spec 11169 11020 11170
* 64 2731
* 11157 2731
+ 11172 11173
* 1516 2733
* 11160 2733
+ 11175 11176
= 11177 1
+ 11164 11173
+ 11166 11176
= 11180 11167
= 11176 1
+ 11003 11006
+ 11183 11007
+ 11025 11028
+ 11185 1
+ 11025 11061
= 11186 11187
spec 11120 11006 11121
spec 11188 11007 11189
* 11003 2731
* 17 2731
+ 11191 11192
* 11025 2733
* 112 2733
+ 11194 11195
= 11196 1
+ 11183 11192
+ 11185 11195
= 11199 11186
= 11195 1
+ 3117 1519
* 112 51
+ 11203 1538
= 11204 11077
spec 53 17 1577
refl 11202
law 11207
subst 11205 3117 17 11206 11208
* 112 233
+ 11203 435
= 11210 11211
* 127 8
+ 2356 2590
= 11213 11214
all 11215
spec 74 17 1577
spec 11216 51 11217
spec 11212 112 11218
subst 11201 11202 11007 11209 11219
refl 11198
law 11221
subst 11200 11192 11007 11220 11222
+ 1 11195
= 11196 11224
= 11194 1
* 11003 51
* 11003 112
+ 11227 11228
* 11025 51
* 11025 127
+ 11230 11231
= 11232 1
+ 11003 11228
+ 11025 11231
= 11235 11054
= 11231 1
* 1519 112
* 1 11238
* 1538 127
* 5 11240
= 11241 59
* 1538 1
* 112 2590
= 11243 11244
all 5401
spec 86 17 1577
spec 11246 112 11247
spec 11245 112 11248
refl 11239
law 11250
subst 11242 11238 11005 11249 11251
* 11025 1
* 5 11243
= 11253 11254
spec 85 1519 5390
spec 11255 112 11256
subst 11237 11239 11006 11252 11257
refl 11234
law 11259
subst 11236 11228 11006 11258 11260
+ 1 11231
= 11232 11262
spec 53 11003 1577
refl 11229
law 11265
subst 11263 11227 11003 11264 11266
subst 11233 11234 11183 11261 11267
* 11025 233
+ 11230 11253
= 11269 11270
* 11115 8
* 11115 5
* 11115 1
+ 11273 11274
= 11272 11275
all 11276
spec 74 11003 1577
spec 11277 51 11278
spec 11271 112 11279
subst 11226 11229 11183 11268 11280
refl 11193
law 11282
subst 11225 11191 11183 11281 11283
subst 11197 11198 11184 11223 11284
* 11160 1
+ 11253 435
= 11286 11287
* 11116 1
+ 11274 59
= 11289 11290
all 11291
spec 80 11003 1577
spec 11292 17 11293
spec 11288 2731 11294
subst 11182 11193 11184 11285 11295
subst 11182 11184 11020 11190 11296
refl 11179
law 11298
subst 11181 11173 11020 11297 11299
+ 1 11176
= 11177 11301
= 11175 1
* 64 51
* 64 112
+ 11304 11305
* 1516 51
* 1516 127
+ 11307 11308
= 11309 1
+ 64 11305
+ 1516 11308
= 11312 11040
* 1516 1
* 5 70
= 11314 11315
spec 85 5 5390
spec 11316 112 11317
refl 11311
law 11319
subst 11313 11305 11002 11318 11320
+ 1 11308
= 11309 11322
spec 53 64 1577
refl 11306
law 11325
subst 11323 11304 64 11324 11326
subst 11310 11311 11164 11321 11327
* 1516 233
+ 11307 11314
= 11329 11330
* 1519 8
* 1519 5
* 1519 1
+ 11333 11334
= 11332 11335
all 11336
spec 74 64 1577
spec 11337 51 11338
spec 11331 112 11339
subst 11303 11306 11164 11328 11340
refl 11174
law 11342
subst 11302 11172 11164 11341 11343
subst 11178 11179 11165 11300 11344
* 11161 1
+ 11314 11286
= 11346 11347
* 11071 1
+ 11334 59
= 11349 11350
all 11351
spec 80 64 1577
spec 11352 11157 11353
spec 11348 2731 11354
subst 11163 11174 11165 11345 11355
subst 11163 11165 11022 11171 11356
* 11158 304
* 11161 306
= 11359 11346
refl 11358
law 11361
subst 11360 304 2731 2792 11362
* 1 306
= 11015 11364
= 11014 1
+ 64 11003
+ 11367 17
+ 1516 11025
+ 11369 1
+ 1516 11054
= 11370 11371
spec 11150 11003 11151
spec 11372 17 11373
= 11014 5484
= 11013 1
* 1 11064
* 5 25
+ 1516 59
= 11378 11379
spec 73 5 10447
spec 11380 1519 11381
= 11013 59
= 10998 1
= 10998 42
spec 2592 17 2593
refl 610
law 11387
subst 11385 518 1519 11386 11388
subst 11384 11071 11064 11080 11389
refl 613
law 11391
subst 11383 610 11064 11390 11392
subst 11376 11377 11367 11382 11393
refl 614
law 11395
subst 11375 613 11367 11394 11396
subst 11366 11368 11158 11374 11397
refl 615
law 11399
subst 11365 614 11158 11398 11400
subst 11156 11358 11159 11363 11401
subst 11156 11159 11022 11357 11402
refl 616
law 11404
subst 11155 615 11022 11403 11405
subst 11018 11023 11012 11154 11406
subst 11017 616 11012 11407 11405
+ 11006 11064
+ 11003 11409
+ 11002 11410
+ 64 11411
+ 17 11412
+ 17 1538
+ 11028 11414
+ 11025 11415
+ 11024 11416
+ 1516 11417
+ 112 11418
= 11419 1
+ 17 11411
+ 64 11421
+ 112 11417
+ 1516 11423
= 11424 11040
= 11423 1
+ 17 11410
+ 11002 11427
+ 112 11416
+ 11024 11429
= 11430 11047
= 11429 1
+ 17 11409
+ 11003 11433
+ 112 11415
+ 11025 11435
= 11436 11054
= 11435 1
+ 11006 11065
+ 112 11414
+ 11028 11440
= 11441 11061
refl 11439
law 11443
subst 11442 11065 11008 11070 11444
+ 112 11061
+ 11028 113
= 11446 11447
spec 5518 11006 5519
spec 11448 11064 11449
subst 11438 11439 11009 11445 11450
refl 11434
law 11452
subst 11437 11433 11009 11451 11453
+ 112 11054
+ 11025 113
= 11455 11456
spec 5518 11003 5519
spec 11457 11409 11458
subst 11432 11434 11010 11454 11459
refl 11428
law 11461
subst 11431 11427 11010 11460 11462
+ 112 11047
+ 11024 113
= 11464 11465
spec 5518 11002 5519
spec 11466 11410 11467
subst 11426 11428 11011 11463 11468
refl 11422
law 11470
subst 11425 11421 11011 11469 11471
+ 112 11040
+ 1516 113
= 11473 11474
spec 5518 64 5519
spec 11475 11411 11476
subst 11420 11422 11012 11472 11477
= 11000 113
= 10999 1
+ 1 1080
+ 51 11481
* 11482 11064
+ 5 338
+ 51 11484
* 11485 11414
= 11486 1
+ 11002 11183
+ 64 11488
+ 11064 11489
+ 11024 11185
+ 1516 11491
+ 11414 11492
= 11493 1
+ 11006 1519
+ 11003 11495
+ 11002 11496
+ 64 11497
+ 5 11498
+ 11028 1538
+ 11025 11500
+ 11024 11501
+ 1516 11502
+ 17 11503
= 11504 1
+ 5 11497
+ 64 11506
+ 17 11502
+ 1516 11508
= 11509 11040
= 11508 1
+ 5 11496
+ 11002 11512
+ 17 11501
+ 11024 11514
= 11515 11047
= 11514 1
+ 5 11495
+ 11003 11518
+ 17 11500
+ 11025 11520
= 11521 11054
+ 17 11061
+ 11028 25
= 11523 11524
spec 10633 11006 10634
spec 11525 1519 11526
refl 11519
law 11528
subst 11522 11518 11409 11527 11529
+ 17 11054
+ 11025 25
= 11531 11532
spec 10633 11003 10634
spec 11533 11495 11534
subst 11517 11519 11410 11530 11535
refl 11513
law 11537
subst 11516 11512 11410 11536 11538
+ 17 11047
+ 11024 25
= 11540 11541
spec 10633 11002 10634
spec 11542 11496 11543
subst 11511 11513 11411 11539 11544
refl 11507
law 11546
subst 11510 11506 11411 11545 11547
+ 17 11040
+ 1516 25
= 11549 11550
spec 10633 64 10634
spec 11551 11497 11552
subst 11505 11507 11412 11548 11553
+ 1519 11489
+ 5 11555
+ 1538 11492
+ 17 11557
= 11558 25
= 11557 1
+ 1519 11488
+ 64 11561
+ 1538 11491
+ 1516 11563
= 11564 11040
= 11563 1
+ 1519 11183
+ 11002 11567
+ 1538 11185
+ 11024 11569
= 11570 11047
= 11569 1
+ 1519 11006
+ 11003 11573
+ 1538 11028
+ 11025 11575
= 11576 11054
spec 11078 11006 11079
refl 11574
law 11579
subst 11577 11573 11495 11578 11580
+ 1538 11054
+ 11025 11076
= 11582 11583
+ 1621 8
+ 1621 1
+ 5 11586
= 11585 11587
all 11588
spec 34 1519 1577
spec 11589 11003 11590
spec 11584 11006 11591
subst 11572 11574 11496 11581 11592
refl 11568
law 11594
subst 11571 11567 11496 11593 11595
+ 1538 11047
+ 11024 11076
= 11597 11598
spec 11589 11002 11590
spec 11599 11183 11600
subst 11566 11568 11497 11596 11601
refl 11562
law 11603
subst 11565 11561 11497 11602 11604
+ 1538 11040
+ 1516 11076
= 11606 11607
spec 11589 64 11590
spec 11608 11488 11609
subst 11560 11562 11498 11605 11610
refl 11556
law 11612
subst 11559 11555 11498 11611 11613
+ 11414 1
+ 17 11076
= 11615 11616
spec 10303 1519 10304
spec 11617 11489 11618
subst 11494 11556 11499 11614 11619
subst 11494 11499 11412 11554 11620
* 51 11064
* 11481 11064
+ 11622 11623
* 51 11414
* 11484 11414
+ 11625 11626
= 11627 1
+ 11064 11623
+ 11414 11626
= 11630 11615
= 11626 1
+ 11002 11006
+ 11367 11633
+ 11024 11028
+ 11369 11635
= 11636 1
+ 11003 11633
+ 64 11638
+ 11025 11635
+ 1516 11640
= 11641 11040
+ 11025 11047
+ 11024 11054
= 11643 11644
+ 11115 1
+ 5 11646
= 11118 11647
all 11648
spec 34 11003 1577
spec 11649 11002 11650
spec 11645 11006 11651
refl 11639
law 11653
subst 11642 11638 11488 11652 11654
spec 11372 11633 11373
subst 11637 11639 11489 11655 11656
* 1080 11064
+ 11377 11658
* 5 11414
* 338 11414
+ 11660 11661
= 11662 1
+ 11367 11658
+ 11369 11661
= 11665 11370
= 11661 1
* 1080 5
* 1080 1519
+ 11668 11669
* 338 17
* 338 1538
+ 11671 11672
= 11673 1
+ 11002 11669
+ 11024 11672
= 11676 11047
= 11672 1
* 112 1519
* 1 11679
* 127 1538
* 5 11681
= 11682 59
= 11681 1
* 518 112
* 5126 127
= 11686 2591
refl 11685
law 11688
subst 11687 518 1519 11386 11689
= 1 11686
* 5126 1
* 127 435
= 11692 11693
spec 5405 17 5406
spec 11694 112 11695
subst 11691 11685 11679 11696 11689
subst 11684 11685 11238 11690 11697
subst 11684 11238 11005 11249 11698
refl 11680
law 11700
subst 11683 11679 11005 11699 11701
spec 5389 1519 5391
subst 11678 11680 11006 11702 11703
refl 11675
law 11705
subst 11677 11669 11006 11704 11706
+ 1 11672
= 11673 11708
= 11671 1
* 1 148
* 5 146
= 11712 59
refl 11711
law 11714
subst 11713 148 1393 2594 11715
spec 5389 5 5391
subst 11710 11711 11002 11716 11717
refl 11670
law 11719
subst 11709 11668 11002 11718 11720
subst 11674 11675 11633 11707 11721
* 338 25
+ 11671 5387
= 11723 11724
* 2354 8
* 2354 1
+ 2388 11727
= 11726 11728
all 11729
spec 74 1080 1577
spec 11730 5 11731
spec 11725 1519 11732
subst 11667 11670 11633 11722 11733
refl 11664
law 11735
subst 11666 11658 11633 11734 11736
+ 1 11661
= 11662 11738
refl 11659
law 11740
subst 11739 11377 11367 11382 11741
subst 11663 11664 11634 11737 11742
* 11484 1
+ 59 5387
= 11744 11745
spec 79 1080 10472
spec 11746 11064 11747
subst 11632 11659 11634 11743 11748
subst 11632 11634 11489 11657 11749
refl 11629
law 11751
subst 11631 11623 11489 11750 11752
+ 1 11626
= 11627 11754
= 11625 1
* 51 1519
+ 245 11757
* 51 1538
+ 2737 11759
= 11760 1
+ 5 11757
+ 17 11759
= 11763 25
spec 56 1519 1577
refl 11762
law 11766
subst 11764 11757 1519 11765 11767
+ 1 11759
= 11760 11769
refl 11758
law 11771
subst 11770 245 5 2748 11772
subst 11761 11762 11064 11768 11773
* 51 25
+ 2737 55
= 11775 11776
* 51 8
+ 245 55
= 11778 11779
all 11780
spec 74 51 1577
spec 11781 5 11782
spec 11777 1519 11783
subst 11756 11758 11064 11774 11784
refl 11624
law 11786
subst 11755 11622 11064 11785 11787
subst 11628 11629 11490 11753 11788
* 11485 1
+ 55 11744
= 11790 11791
spec 2760 11481 2761
spec 11792 11064 11793
subst 11487 11624 11490 11789 11794
subst 11487 11490 11412 11621 11795
* 11482 610
* 11485 10998
= 11798 11790
refl 11797
law 11800
subst 11799 610 11064 11390 11801
* 1 10998
= 10999 11803
= 308 1
+ 11481 51
+ 11484 51
= 11807 1
+ 51 1080
+ 1 11809
+ 5 233
+ 51 8
= 11811 11812
spec 34 1 1577
spec 33 51 11814
spec 11813 1080 11815
+ 1080 51
+ 1 11817
+ 338 51
+ 5 11819
= 11820 8
+ 1 338
= 2183 11822
spec 15 1080 1577
spec 11823 51 11824
refl 11818
law 11826
subst 11821 11817 11809 11825 11827
+ 11484 1
+ 5 2183
= 11829 11830
spec 22 1080 10345
spec 11831 51 11832
subst 11808 11818 11810 11828 11833
subst 11808 11810 11482 11816 11834
s 11481
= 1 11807
+ 11481 0
s 11838
+ 11484 0
s 11840
= 11841 193
add0 11481
law 11843
refl 11839
law 11845
subst 11842 11838 11481 11844 11846
addS 11481 0
law 11848
subst 11808 11839 11836 11847 11849
refl 11806
law 11851
subst 11837 11806 11836 11850 11852
= 308 193
= 307 1
* 2731 1
* 2733 5
= 11857 1
+ 55 435
+ 245 2356
= 11860 1
+ 1 435
+ 5 2356
= 11863 8
refl 11862
law 11865
subst 11864 435 1080 5394 11866
+ 1 2356
= 11860 11868
refl 11859
law 11870
subst 11869 55 1 10933 11871
subst 11861 11862 11481 11867 11872
spec 2755 1 2762
subst 11858 11859 11481 11873 11874
= 307 64
refl 473
law 11877
subst 11876 304 2731 2792 11878
subst 11855 11856 11481 11875 11879
refl 609
law 11881
subst 11854 473 11481 11880 11882
subst 11805 11836 11806 11853 11883
subst 11805 11806 11482 11835 11884
refl 611
law 11886
subst 11804 609 11482 11885 11887
subst 11480 11797 11483 11802 11888
subst 11480 11483 11412 11796 11889
refl 612
law 11891
subst 11479 611 11412 11890 11892
subst 11001 11413 11012 11478 11893
subst 11001 11012 616 11408 11894
gen 11895
gen 11896
gen 11897
gen 11898
mp 621 10997 11899
intro 11900
imp 588 9766
all 11902
imp 11903 89
all 11904
imp 11905 89
imp 204 11906
all 11907
spec 11907 1 1577
mp 92 11909 3155
intro 11910
imp 472 9766
all 11912
imp 11913 89
all 11914
imp 11915 89
imp 219 11916
imp 11907 11917
all 11918
= 7 0
imp 11920 89
all 11921
imp 11922 89
imp 11923 599
all 11924
imp 11925 89
all 11926
imp 11927 89
imp 97 11928
ind 11907
* 6 112
s 11931
* 11932 1
* 266 0
s 11934
= 11933 11935
imp 11936 89
all 11937
imp 11938 89
imp 11923 11939
all 11940
spec 11926 0 1577
spec 181 1 1577
imp 97 186
imp 388 11944
imp 108 3047
imp 1359 11946
all 11947
spec 125 193 1577
spec 11948 0 11949
spec 11945 1 11950
mp 11923 11951 1577
spec 97 1 1577
mp 97 11952 11953
mp 180 11943 11954
intro 11955
dne 11956
intro 11957
gen 11958
mp 11941 11942 11959
intro 11960
intro 11961
mp 11929 11930 11962
spec 8994 5 8995
mp 102 11964 8997
mp 219 11965 1577
mp 204 1577 11966
= 7 306
imp 11968 89
all 11969
imp 11970 89
* 8483 17
s 11972
= 9776 11973
imp 11974 89
all 11975
imp 11976 89
imp 11971 11977
all 11978
imp 11979 89
all 11980
imp 11981 89
* 549 5
= 11983 9975
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
* 678 5
= 11990 9986
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 3022 11997
imp 2345 11998
imp 8481 11999
imp 1263 12000
imp 2874 8527
imp 369 12002
all 12003
* 825 5
s 10011
= 12005 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 219 12013
imp 8604 12014
imp 12004 12015
imp 3301 12016
all 12017
= 59 280
imp 12019 89
all 12020
imp 12021 89
imp 533 12022
imp 369 12023
all 12024
* 857 5
* 7752 1
s 12027
= 12026 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 219 12035
imp 544 12036
imp 12025 12037
imp 3377 12038
all 12039
all 12040
spec 565 112 1577
spec 12041 17 12042
spec 12018 17 12043
spec 12001 5 12044
mp 529 12045 1577
mp 540 12046 1577
spec 92 17 1577
mp 3144 12047 12048
mp 879 12049 1577
= 7 723
imp 12051 89
all 12052
imp 12053 89
* 10116 17
s 12055
= 10148 12056
imp 12057 89
all 12058
imp 12059 89
imp 12054 12060
all 12061
imp 12062 89
all 12063
imp 12064 89
= 7 927
imp 12066 89
all 12067
imp 12068 89
* 8744 1
* 8775 17
s 12071
= 12070 12072
imp 12073 89
all 12074
imp 12075 89
imp 12069 12076
all 12077
imp 12078 89
all 12079
imp 12080 89
* 127 12056
+ 12082 17
* 10116 12083
s 12084
= 10148 12085
imp 12086 89
all 12087
imp 12088 89
imp 12054 12089
all 12090
* 17 9975
+ 12092 1
spec 12079 12093 1577
* 857 1
= 12095 5
imp 12096 89
all 12097
imp 12098 89
s 10225
* 9825 12100
* 112 12100
+ 12102 5
* 8483 12103
s 12104
= 1 12085
* 10116 1
s 12107
* 127 12108
+ 12109 1
* 10116 12110
s 12111
* 10118 12108
= 12112 12113
* 8775 1
s 12115
* 5 12116
+ 12117 1
* 8775 12118
s 12119
* 8775 5
s 12121
* 12122 12116
= 12120 12123
all 12124
spec 576 8483 1577
spec 12125 112 12126
spec 12114 5 12127
refl 12105
law 12129
subst 12106 12105 12101 12128 12130
= 1 127
imp 12132 89
* 10118 12056
= 10148 12134
imp 12135 89
all 12136
imp 12137 89
* 8775 389
s 12139
= 12095 12140
imp 12141 89
all 12142
imp 12143 89
* 12140 5
= 12095 12145
imp 12146 89
all 12147
imp 12148 89
imp 12144 12149
= 10068 17
imp 12151 89
all 12152
imp 12153 89
= 10068 69
imp 12155 89
all 12156
imp 12157 89
imp 12154 12158
all 12159
* 193 260
s 12161
spec 446 12162 1577
spec 12160 9825 12163
spec 12150 12100 12164
= 12070 12140
imp 12166 89
all 12167
imp 12168 89
imp 10145 12169
spec 12170 1 1577
spec 210 1 1577
spec 209 127 12172
spec 449 1 1577
spec 448 127 12174
mp 12054 12175 1577
mp 1333 12173 12176
mp 12133 12177 1577
mp 3736 12171 12178
mp 10152 12165 12179
mp 12138 1577 12180
intro 12181
* 8775 112
s 12183
* 12140 12184
= 12070 12185
imp 12186 89
all 12187
imp 12188 89
subst 3744 1 127 1577 3811
* 927 280
s 12191
* 12192 1
= 12193 5
imp 12194 89
all 12195
imp 12196 89
* 12100 9825
= 1 12134
* 10118 1
* 1 10118
= 12200 12201
spec 66 9825 1577
spec 12202 12100 12203
refl 12101
law 12205
subst 12199 12101 12198 12204 12206
* 7722 1
= 12208 12056
imp 12209 89
all 12210
imp 12211 89
= 12193 12184
imp 12213 89
all 12214
imp 12215 89
* 12184 5
= 12193 12217
imp 12218 89
all 12219
imp 12220 89
imp 12216 12221
* 2129 862
s 12223
* 12224 1
= 12225 17
imp 12226 89
all 12227
imp 12228 89
= 12225 69
imp 12230 89
all 12231
imp 12232 89
imp 12229 12233
all 12234
spec 446 7693 1577
spec 12235 12100 12236
spec 12222 9825 12237
* 7693 17
= 12239 12100
spec 12210 17 1577
mp 12240 12241 1577
intro 12242
mp 12212 12238 12243
subst 12197 12198 12101 12207 12244
subst 12189 127 1 12190 12245
mp 12138 1577 12246
intro 12247
mp 12133 12182 12248
intro 12249
dne 12250
subst 12099 12101 12105 12131 12251
intro 12252
gen 12253
mp 12091 12094 12254
intro 12255
mp 12081 1577 12256
intro 12257
gen 12258
mp 11986 1577 12259
intro 12260
dne 12261
mp 12065 1577 12262
intro 12263
gen 12264
mp 11989 12050 12265
intro 12266
dne 12267
mp 11982 1577 12268
intro 12269
gen 12270
mp 11905 11967 12271
intro 12272
dne 12273
intro 12274
intro 12275
gen 12276
mp 11919 11963 12277
mp 11908 11911 12278
intro 12279
intro 12280
gen 12281
gen 12282
mp 608 11901 12283
intro 12284
* 17 2545
+ 12286 5
* 112 12287
s 12288
= 12289 1
* 17 17
* 5 12291
* 1 12292
+ 2765 1516
+ 12293 12294
+ 51 12295
s 518
* 12297 2545
= 1 12298
= 12298 1
+ 51 1516
+ 51 2765
* 12301 12302
+ 51 1519
* 12304 2579
= 12305 1
+ 12293 1516
+ 12302 12307
* 5 11005
+ 12309 1519
+ 2579 12310
= 12311 1
+ 2765 12307
+ 51 12313
+ 1393 12310
+ 51 12315
= 12316 233
+ 12309 1
+ 1393 12318
+ 12309 3031
= 12319 12320
+ 2583 8
+ 5 2584
= 12322 12323
all 12324
spec 34 2765 1577
spec 12325 12293 12326
spec 12321 1516 12327
refl 12314
law 12329
subst 12317 12313 12295 12328 12330
+ 2579 1
+ 51 3031
= 12332 12333
+ 2756 1
= 12335 11812
all 12336
spec 23 51 1577
spec 12337 2765 12338
spec 12334 12307 12339
subst 12312 12314 12296 12331 12340
* 51 12302
* 1516 12302
+ 12342 12343
* 51 2579
* 1519 2579
+ 12345 12346
= 12347 1
+ 12302 12343
+ 2579 12346
= 12350 12332
= 12346 1
+ 1516 12293
+ 1519 1
+ 1 1519
= 12354 12355
spec 15 1516 1577
spec 12356 12293 12357
* 1516 2765
+ 11307 12359
* 1519 51
* 1519 1393
+ 12361 12362
= 12363 1
+ 1516 12359
+ 1519 12362
= 12366 12354
= 12362 1
* 1 12291
* 5 12369
* 5 11004
* 17 12371
= 12372 1
* 64 12291
spec 11316 12291 11317
* 59 12291
* 69 11004
* 1 11004
= 12377 12378
= 70 2765
spec 66 5 1577
spec 12380 1 12381
refl 12376
law 12383
subst 12379 59 64 12382 12384
= 1 12377
* 148 1
* 112 59
= 12387 12388
all 12389
spec 86 5 1577
spec 12390 1 12391
spec 84 12291 12392
subst 12386 12376 12370 12393 12384
subst 12373 12376 12374 12385 12394
subst 12373 12374 12293 12375 12395
* 17 2765
* 5 12397
* 112 1393
* 17 12399
= 12400 70
= 12399 1
* 2765 17
* 1393 1
* 5 435
= 12404 12405
spec 85 17 5390
spec 12406 17 12407
* 70 17
* 148 112
= 12410 1080
= 435 1080
spec 66 17 1577
spec 12412 1 12413
refl 12409
law 12415
subst 12411 70 2765 12414 12416
= 1 12410
spec 11246 1 11247
spec 12389 17 12419
subst 12418 12409 12397 12420 12416
subst 12402 12409 12403 12417 12421
subst 12402 12403 12369 12408 12422
refl 12398
law 12424
subst 12401 12397 12369 12423 12425
* 17 435
= 11334 12427
spec 12390 17 12391
spec 12428 2765 12429
subst 12368 12398 12370 12426 12430
subst 12368 12370 12293 12396 12431
refl 12365
law 12433
subst 12367 12359 12293 12432 12434
+ 1 12362
= 12363 12436
spec 53 1516 1577
refl 12360
law 12439
subst 12437 11307 1516 12438 12440
subst 12364 12365 12353 12435 12441
* 1519 233
+ 12361 11334
= 12443 12444
* 1538 8
* 1538 5
+ 12447 11243
= 12446 12448
all 12449
spec 74 1516 1577
spec 12450 51 12451
spec 12445 2765 12452
subst 12352 12360 12353 12442 12453
subst 12352 12353 12307 12358 12454
refl 12349
law 12456
subst 12351 12343 12307 12455 12457
+ 1 12346
= 12347 12459
= 12345 1
* 51 51
* 51 2765
+ 12462 12463
* 51 1393
+ 12462 12465
= 12466 1
+ 51 12463
+ 51 12465
= 12469 233
spec 56 2765 1577
refl 12468
law 12472
subst 12470 12463 2765 12471 12473
+ 1 12465
= 12466 12475
spec 56 51 1577
refl 12464
law 12478
subst 12476 12462 51 12477 12479
subst 12467 12468 12302 12474 12480
* 51 233
+ 12462 55
= 12482 12483
spec 11781 51 11782
spec 12484 2765 12485
subst 12461 12464 12302 12481 12486
refl 12344
law 12488
subst 12460 12342 12302 12487 12489
subst 12348 12349 12308 12458 12490
* 12304 1
+ 55 11334
= 12492 12493
spec 2760 1516 2761
spec 12494 12302 12495
subst 12306 12344 12308 12491 12496
subst 12306 12308 12296 12341 12497
* 12301 567
* 12304 2545
= 12500 12492
= 2545 1
+ 2765 51
+ 1 1393
= 3031 12504
spec 15 2765 1577
spec 12505 51 12506
s 2765
= 1 2582
= 2582 1
+ 2765 0
s 12511
= 2605 193
add0 2765
law 12514
refl 12512
law 12516
subst 12513 12511 2765 12515 12517
addS 2765 0
law 12519
subst 12510 12512 12508 12518 12520
refl 12503
law 12522
subst 12509 12503 12508 12521 12523
= 2545 193
refl 567
law 12526
subst 12525 70 2765 12414 12527
subst 12502 12508 12503 12524 12528
subst 12502 12503 12302 12507 12529
refl 12499
law 12531
subst 12501 567 12302 12530 12532
* 1 2545
= 12298 12534
= 12297 1
+ 1516 51
spec 12356 51 12357
s 1516
+ 1519 51
= 1 12540
= 12540 1
+ 1516 0
s 12543
+ 1519 0
s 12545
= 12546 193
add0 1516
law 12548
refl 12544
law 12550
subst 12547 12543 1516 12549 12551
addS 1516 0
law 12553
subst 12542 12544 12539 12552 12554
refl 12537
law 12556
subst 12541 12537 12539 12555 12557
= 12297 193
spec 12412 5 12413
refl 572
law 12561
subst 12559 69 1516 12560 12562
subst 12536 12539 12537 12558 12563
subst 12536 12537 12301 12538 12564
refl 573
law 12566
subst 12535 572 12301 12565 12567
subst 12300 12499 12303 12533 12568
subst 12300 12303 12296 12498 12569
subst 12299 573 12296 12570 12567
+ 12295 51
+ 1393 1519
+ 12309 12573
+ 12574 51
= 12575 1
+ 51 12294
+ 12293 12577
+ 12309 233
+ 51 12318
= 12579 12580
* 17 11027
+ 12582 8
+ 12582 1
+ 5 12584
= 12583 12585
all 12586
spec 34 12293 1577
spec 12587 51 12588
spec 12581 12294 12589
+ 12294 51
+ 12293 12591
+ 12573 51
+ 12309 12593
= 12594 12318
= 12593 1
+ 2765 12301
+ 1393 233
= 12598 12333
spec 12325 51 12326
spec 12599 1516 12600
+ 2765 12537
+ 1393 12540
= 12603 3031
refl 12602
law 12605
subst 12604 12537 12301 12538 12606
+ 12573 1
+ 1393 12354
= 12608 12609
+ 2583 5
+ 12611 1
= 12612 12322
all 12613
spec 23 2765 1577
spec 12614 1516 12615
spec 12610 51 12616
subst 12596 12602 12597 12607 12617
subst 12596 12597 12577 12601 12618
refl 12592
law 12620
subst 12595 12591 12577 12619 12621
+ 12574 1
+ 12309 12608
= 12623 12624
+ 12582 5
+ 12626 1
= 12627 12583
all 12628
spec 23 12293 1577
spec 12629 12294 12630
spec 12625 51 12631
subst 12576 12592 12578 12622 12632
subst 12576 12578 12296 12590 12633
s 12295
= 1 12575
+ 12295 0
s 12637
+ 12574 0
s 12639
= 12640 193
add0 12295
law 12642
refl 12638
law 12644
subst 12641 12637 12295 12643 12645
addS 12295 0
law 12647
subst 12576 12638 12635 12646 12648
refl 12572
law 12650
subst 12636 12572 12635 12649 12651
= 12289 193
= 12288 1
* 1 1516
+ 12655 5
+ 1 12656
* 17 12657
* 5 1519
+ 12659 17
+ 5 12660
* 112 12661
= 12662 1
* 17 12656
+ 70 12664
* 112 12660
+ 148 12666
= 12667 1
+ 2765 12664
+ 1393 12666
= 12670 3031
= 12666 1
* 17 12655
+ 12673 69
* 112 12659
+ 12675 518
= 12676 1
+ 12293 69
+ 12309 518
= 12679 12318
refl 12678
law 12681
subst 12680 69 1516 12560 12682
+ 1 518
= 12676 12684
= 12675 1
* 17 1516
* 1 12687
* 5 11679
= 12689 59
= 11679 1
* 1516 17
spec 12428 17 12429
* 69 17
= 11685 1080
refl 12694
law 12696
subst 12695 69 1516 12560 12697
= 1 11685
* 518 1
* 112 70
= 12700 12701
spec 11246 5 11247
spec 12702 17 12703
subst 12699 12694 12687 12704 12697
subst 12691 12694 12692 12698 12705
subst 12691 12692 12292 12693 12706
refl 12688
law 12708
subst 12690 12687 12292 12707 12709
* 2765 1516
spec 12406 1516 12407
* 70 1516
* 148 1519
= 12714 11003
refl 12713
law 12716
subst 12715 70 2765 12414 12717
= 1 12714
spec 12389 1516 12419
subst 12719 12713 12673 12720 12717
subst 12686 12713 12711 12718 12721
subst 12686 12711 12688 12712 12722
subst 12686 12688 12293 12710 12723
refl 12674
law 12725
subst 12685 12673 12293 12724 12726
subst 12677 12678 12307 12683 12727
+ 12659 1
* 112 12729
+ 12675 435
= 12730 12731
spec 11216 12655 11217
spec 12732 5 12733
subst 12672 12674 12307 12728 12734
refl 12669
law 12736
subst 12671 12664 12307 12735 12737
+ 1 12666
= 12667 12739
refl 12665
law 12741
subst 12740 70 2765 12414 12742
subst 12668 12669 12313 12738 12743
spec 11216 1 11217
spec 10410 12656 12745
subst 12663 12665 12313 12744 12746
subst 12663 12313 12295 12328 12747
= 12288 435
= 12287 1
+ 12656 1
+ 12660 5
= 12752 1
+ 12655 13
+ 12659 8
+ 5 12729
= 12755 12756
* 17 1538
+ 12758 8
+ 12758 1
+ 5 12760
= 12759 12761
all 12762
spec 34 12655 1577
spec 12763 1 12764
spec 12757 5 12765
+ 12655 8
+ 12659 18
= 12768 12729
refl 12767
law 12770
subst 12769 8 13 10591 12771
+ 12660 1
+ 12659 25
= 12773 12774
+ 12758 5
+ 12776 1
= 12777 12759
all 12778
spec 23 12655 1577
spec 12779 5 12780
spec 12775 1 12781
subst 12753 12767 12754 12772 12782
subst 12753 12754 12657 12766 12783
= 12287 13
= 12286 1
* 5 12302
* 17 2579
= 12788 1
+ 5 12655
spec 9739 12655 9740
* 5 2765
+ 3107 12792
* 17 1393
+ 3117 12794
= 12795 1
+ 5 12792
+ 17 12794
= 12798 25
= 12794 1
* 64 17
spec 11316 17 11317
* 59 17
* 69 112
= 12804 1080
refl 12803
law 12806
subst 12805 59 64 12382 12807
= 1 12804
spec 84 17 12392
subst 12809 12803 12792 12810 12807
subst 12800 12803 12801 12808 12811
subst 12800 12801 12655 12802 12812
refl 12797
law 12814
subst 12799 12792 12655 12813 12815
+ 1 12794
= 12795 12817
refl 12793
law 12819
subst 12818 3107 5 5219 12820
subst 12796 12797 12790 12816 12821
spec 10426 2765 10427
subst 12789 12793 12790 12822 12823
subst 12789 12790 12656 12791 12824
= 12286 70
refl 568
law 12827
subst 12826 567 12302 12530 12828
subst 12786 12787 12656 12825 12829
refl 569
law 12831
subst 12785 568 12656 12830 12832
subst 12750 12751 12657 12784 12833
refl 570
law 12835
subst 12749 569 12657 12834 12836
subst 12654 12658 12295 12748 12837
refl 571
law 12839
subst 12653 570 12295 12838 12840
subst 12290 12635 12572 12652 12841
subst 12290 12572 12296 12634 12842
subst 12290 12296 573 12571 12843
gen 12844
gen 12845
gen 12846
mp 577 12285 12847
intro 12848
* 7070 5
* 7693 1
s 12851
= 12850 12852
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
= 58 389
imp 12860 89
all 12861
spec 8480 193 1577
spec 425 1 1577
mp 425 12863 12864
= 113 127
imp 12866 89
all 12867
imp 12868 89
imp 794 186
imp 8341 12870
spec 11948 17 11949
spec 12871 112 12872
+ 193 5
= 12874 17
spec 586 5 1577
+ 6 17
= 12877 1
+ 51 13
+ 168 5
= 1 12880
= 12880 1
+ 5456 5
= 12883 1
+ 51 18
= 12885 233
refl 11812
law 12887
subst 12886 8 13 10591 12888
+ 5456 1
+ 51 25
= 12890 12891
spec 12337 5 12338
spec 12892 1 12893
subst 12884 11812 12879 12889 12894
= 12880 13
= 168 1
spec 9739 51 9740
= 1 5483
= 5483 1
= 5490 193
add0 5
law 12902
refl 1587
law 12904
subst 12901 1586 5 12903 12905
addS 5 0
law 12907
subst 12900 1587 6 12906 12908
refl 1575
law 12910
subst 12899 1575 6 12909 12911
subst 12897 1575 2756 12898 12912
refl 7
law 12914
subst 12896 6 2756 12913 12915
subst 12882 12335 12879 12895 12916
subst 12881 7 12879 12917 12915
+ 233 5
spec 12337 1 12338
spec 12336 5 12920
= 12877 42
refl 12874
law 12923
subst 12922 193 233 1598 12924
subst 12878 12919 12879 12921 12925
subst 12878 12879 7 12918 12926
subst 12878 7 17 1577 12927
mp 12875 12876 12928
intro 12929
mp 588 12873 12930
mp 12869 12931 1577
mp 3022 12865 12932
* 8626 5
s 12208
= 12934 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
* 7070 1
* 7069 7069
* 7069 12944
s 12945
= 12943 12946
imp 12947 89
all 12948
= 233 7069
imp 12950 89
all 12951
imp 12952 89
spec 516 545 1577
= 233 307
imp 12955 89
all 12956
imp 12957 89
imp 369 12958
imp 9923 12959
spec 433 168 1577
spec 12960 389 12961
mp 9919 12962 9954
mp 3301 12963 1577
mp 12953 12954 12964
* 723 280
s 12966
* 12967 5
s 12193
= 12968 12969
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
* 306 8625
* 2504 12977
+ 12978 5
* 8626 12979
= 12980 12935
imp 12981 89
all 12982
imp 12983 89
* 304 7069
* 2544 12985
+ 12986 1
spec 12974 12987 1577
* 7070 12987
* 7693 12986
s 12990
= 12989 12991
spec 12982 12986 1577
= 12980 1
* 7070 12986
+ 12995 12943
* 8626 12978
+ 12997 12934
= 12998 1
+ 12995 12946
* 8625 8625
* 8625 13001
s 13002
+ 12997 13003
= 13004 1
* 677 12986
s 13006
+ 12995 13007
* 7631 12978
s 13009
+ 12997 13010
= 13011 1
+ 7070 677
* 13013 12986
s 13014
+ 8626 7631
* 13016 12978
s 13017
* 1 12978
s 13019
= 13018 13020
= 1 7722
= 7722 1
+ 304 168
* 13024 260
s 13025
+ 306 304
* 13027 683
s 13028
= 13029 1
+ 7069 677
s 13031
= 1 13016
+ 8626 1
+ 8625 1
s 13035
= 13034 13036
spec 11 7069 1577
spec 13037 677 13038
refl 13013
law 13040
subst 13033 13013 13032 13039 13041
= 13029 193
* 13027 1
+ 730 473
= 13044 13045
+ 723 5
* 13047 1
+ 9222 59
= 13048 13049
all 13050
spec 80 304 1577
spec 13051 168 13052
spec 13046 260 13053
refl 13026
law 13055
subst 13043 13025 13031 13054 13056
subst 13030 13032 13013 13042 13057
s 5286
= 7722 13059
+ 304 17
s 13061
= 1 13027
addS 304 17
law 13064
refl 13024
law 13066
subst 13063 13024 13062 13065 13067
= 723 193
+ 306 112
= 1 13070
refl 13061
law 13072
subst 13071 13061 127 1577 13073
refl 306
law 13075
subst 13069 127 13061 13074 13076
subst 10562 13062 13024 13068 13077
refl 7693
law 13079
subst 13060 306 13024 13078 13080
subst 13023 13026 13013 13058 13081
subst 13022 7693 13013 13082 13080
refl 13015
law 13084
subst 13021 13013 7693 13083 13085
+ 12995 13006
s 13087
+ 12997 13009
s 13089
= 13090 193
= 1 13017
* 13016 1
* 8626 1
* 7631 1
+ 13094 13095
= 13093 13096
+ 12967 5
* 13098 1
* 12967 1
+ 13100 59
= 13099 13101
all 13102
spec 80 7070 1577
spec 13103 677 13104
spec 13097 12986 13105
refl 13014
law 13107
subst 13092 13014 13087 13106 13108
refl 13088
law 13110
subst 13091 13087 13014 13109 13111
addS 12995 13006
law 13113
subst 13012 13088 13015 13112 13114
subst 13012 13015 12991 13086 13115
+ 12997 193
= 13004 13117
= 1 13009
= 13009 1
* 168 2544
* 260 12985
* 13121 13122
* 683 12977
* 1 13124
= 13125 13002
* 304 2504
= 1 13127
= 13127 1
* 168 5
* 304 13130
* 304 17
* 306 13132
= 13133 730
refl 13131
law 13135
subst 13134 13130 260 1577 13136
+ 12659 1393
+ 1516 13138
+ 5 13139
= 1 13133
= 13133 1
+ 5 1516
* 2731 13143
* 2733 11007
= 13145 1
+ 13143 13138
+ 11007 1
+ 17 12354
= 13148 13149
spec 10303 1516 10304
spec 13150 13138 13151
* 51 13143
* 112 13143
+ 13153 13154
* 51 11007
* 127 11007
+ 13156 13157
= 13158 1
+ 13143 13154
+ 11007 13157
= 13161 13148
= 13157 1
+ 1393 12659
spec 2586 12659 2587
* 112 1516
+ 148 13166
* 127 1519
+ 146 13168
= 13169 1
+ 1393 13166
+ 2583 13168
= 13172 2584
= 13168 1
* 5 518
* 17 5126
= 13176 70
refl 13175
law 13178
subst 13177 518 1519 11386 13179
* 1393 17
* 2583 1
* 17 2590
= 13182 13183
spec 12390 112 12391
spec 13184 17 13185
* 148 17
* 146 112
= 13188 1080
refl 13187
law 13190
subst 13189 148 1393 2594 13191
= 1 13188
* 146 1
* 127 70
= 13194 13195
spec 5405 5 5406
spec 13196 17 13197
subst 13193 13187 13166 13198 13191
subst 13174 13187 13181 13192 13199
subst 13174 13181 13175 13186 13200
subst 13174 13175 12659 13180 13201
refl 13171
law 13203
subst 13173 13166 12659 13202 13204
+ 1 13168
= 13169 13206
refl 13167
law 13208
subst 13207 148 1393 2594 13209
subst 13170 13171 13164 13205 13210
* 127 25
+ 146 2590
= 13212 13213
* 389 8
+ 2368 4637
= 13215 13216
all 13217
spec 74 112 1577
spec 13218 5 13219
spec 13214 1516 13220
subst 13163 13167 13164 13211 13221
subst 13163 13164 13138 13165 13222
refl 13160
law 13224
subst 13162 13154 13138 13223 13225
+ 1 13157
= 13158 13227
= 13156 1
* 51 1516
+ 245 13230
+ 2737 11757
= 13232 1
+ 5 13230
+ 17 11757
= 13235 25
spec 56 1516 1577
refl 13234
law 13238
subst 13236 13230 1516 13237 13239
+ 1 11757
= 13232 13241
refl 13231
law 13243
subst 13242 245 5 2748 13244
subst 13233 13234 13143 13240 13245
spec 11777 1516 11783
subst 13229 13231 13143 13246 13247
refl 13155
law 13249
subst 13228 13153 13143 13248 13250
subst 13159 13160 13147 13226 13251
spec 2755 13143 2762
subst 13146 13155 13147 13252 13253
subst 13146 13147 13140 13152 13254
* 2731 13130
* 2733 13132
= 13257 2753
= 13132 1
* 5456 5
* 2731 17
= 13261 1
+ 245 69
+ 2737 518
= 13264 1
+ 5 69
+ 17 518
= 13267 25
refl 13266
law 13269
subst 13268 69 1516 12560 13270
= 13264 12684
refl 13263
law 13273
subst 13272 245 5 2748 13274
subst 13265 13266 13143 13271 13275
= 11856 11859
spec 2760 17 2761
spec 13277 5 13278
subst 13262 13263 13143 13276 13279
= 13132 2765
refl 13130
law 13282
subst 13281 168 5456 5501 13283
subst 13259 13260 13143 13280 13284
refl 13256
law 13286
subst 13258 13130 13143 13285 13287
* 1 13132
= 13133 13289
subst 13290 304 2731 2792 13136
subst 13142 13256 13144 13288 13291
subst 13142 13144 13140 13255 13292
subst 13141 13131 13140 13293 13136
* 5456 2728
+ 17 2583
* 2731 13296
= 13297 1
+ 1516 12659
+ 2728 13299
+ 1519 12758
+ 13296 13301
= 13302 1
+ 1393 13299
+ 5 13304
+ 2583 13301
+ 17 13306
= 13307 25
= 13306 1
+ 1516 13164
+ 2583 12758
+ 1519 13311
= 13312 12354
refl 13310
law 13314
subst 13313 13164 13138 13165 13315
+ 2583 12354
+ 1519 2584
= 13317 13318
+ 935 8
+ 5 3071
= 13320 13321
all 13322
spec 34 1393 1577
spec 13323 1516 13324
spec 13319 12659 13325
subst 13309 13310 13139 13316 13326
refl 13305
law 13328
subst 13308 13304 13139 13327 13329
+ 13296 1
+ 17 2584
= 13331 13332
spec 10303 1393 10304
spec 13333 13299 13334
subst 13303 13305 13140 13330 13335
* 51 2728
* 17 2728
+ 13337 13338
* 51 13296
* 112 13296
+ 13340 13341
= 13342 1
+ 2728 13338
+ 13296 13341
= 13345 13331
= 13341 1
+ 69 12794
* 112 2583
+ 518 13349
= 13350 1
+ 1516 12794
+ 1519 13349
= 13353 12354
= 13349 1
* 1516 112
spec 12428 112 12429
* 518 127
= 13358 2591
refl 12804
law 13360
subst 13359 69 1516 12560 13361
= 1 13358
spec 12702 112 12703
subst 13363 12804 12794 13364 13361
subst 13355 12804 13356 13362 13365
subst 13355 13356 12659 13357 13366
refl 13352
law 13368
subst 13354 12794 12659 13367 13369
+ 1 13349
= 13350 13371
refl 13348
law 13373
subst 13372 69 1516 12560 13374
subst 13351 13352 13299 13370 13375
* 112 25
+ 518 435
= 13377 13378
spec 11216 5 11217
spec 13379 1393 13380
subst 13347 13348 13299 13376 13381
refl 13344
law 13383
subst 13346 13338 13299 13382 13384
+ 1 13341
= 13342 13386
= 13340 1
+ 245 12465
* 51 2583
+ 2737 13390
= 13391 1
+ 5 12465
+ 17 13390
= 13394 25
spec 56 1393 1577
refl 13393
law 13397
subst 13395 12465 1393 13396 13398
+ 1 13390
= 13391 13400
refl 13389
law 13402
subst 13401 245 5 2748 13403
subst 13392 13393 2728 13399 13404
spec 11777 1393 11783
subst 13388 13389 2728 13405 13406
refl 13339
law 13408
subst 13387 13337 2728 13407 13409
subst 13343 13344 13300 13385 13410
spec 13277 2728 13278
subst 13298 13339 13300 13411 13412
subst 13298 13300 13140 13336 13413
* 5456 2544
* 2731 2504
= 13416 11856
refl 13415
law 13418
subst 13417 2544 2728 2796 13419
* 1 2504
= 13127 13421
refl 13121
law 13423
subst 13422 168 5456 5501 13424
subst 13129 13415 13295 13420 13425
subst 13129 13295 13140 13414 13426
subst 13129 13140 13131 13294 13427
subst 13129 13131 7069 13137 13428
subst 13128 13121 7069 13429 13424
* 8625 1
= 13431 13002
= 1 13124
= 13124 1
* 260 304
* 13435 7069
* 683 306
* 13437 8625
* 1 8625
= 13438 13439
* 683 1
= 13441 5286
spec 66 260 1577
spec 13442 304 13443
refl 13436
law 13445
subst 13440 13435 7069 13444 13446
= 1 13438
* 13437 1
* 683 730
= 13449 13450
* 280 5
* 13452 1
* 280 59
= 13453 13454
all 13455
spec 86 260 1577
spec 13456 304 13457
spec 13451 7069 13458
subst 13448 13436 13122 13459 13446
subst 13434 13436 12944 13447 13460
refl 13122
law 13462
subst 13433 13122 12944 13461 13463
refl 12945
law 13465
subst 13432 12944 13122 13464 13466
subst 13126 7069 13121 13430 13467
* 2504 1
* 7631 13469
* 13127 13441
= 13470 13471
* 7677 59
* 280 1
* 307 13474
= 13473 13475
all 13476
* 6068 59
* 1053 70
= 13478 13479
all 13480
all 13481
spec 524 168 1577
spec 13482 260 13483
spec 13477 2544 13484
spec 13472 12985 13485
subst 13120 13123 12945 13468 13486
refl 13006
law 13488
subst 13119 13006 12945 13487 13489
refl 13000
law 13491
subst 13118 12945 13006 13490 13492
subst 13005 13008 12991 13116 13493
+ 12997 1
= 12998 13495
refl 12996
law 13497
subst 13496 12943 12946 1577 13498
subst 12999 13000 12991 13494 13499
+ 12978 1
* 8626 13501
+ 12997 13094
= 13502 13503
* 12967 8
+ 12968 13100
= 13505 13506
all 13507
spec 74 7070 1577
spec 13508 12986 13509
spec 13504 1 13510
subst 12994 12996 12991 13500 13511
mp 12992 12993 13512
intro 13513
mp 12984 12988 13514
intro 13515
mp 12976 1577 13516
intro 13517
gen 13518
mp 12949 12965 13519
intro 13520
dne 13521
mp 12942 1577 13522
intro 13523
gen 13524
mp 12862 12933 13525
intro 13526
dne 13527
mp 12859 1577 13528
intro 13529
gen 13530
mp 218 1577 13531
intro 13532
dne 13533
intro 13534
intro 13535
intro 13536
intro 13537
gen 13538
gen 13539
gen 13540
gen 13541
mp 566 12849 13542
intro 13543
* 5126 69
= 13545 1
* 112 83
* 112 69
* 127 13548
= 13549 1
* 112 11315
* 146 148
= 1 13552
spec 13196 70 13197
refl 520
law 13555
subst 13553 520 13551 13554 13556
= 13549 2590
= 13548 1
* 17 148
= 1 13560
= 13560 1
= 13560 70
refl 11315
law 13564
subst 13563 70 2765 12414 13565
subst 13562 12792 12655 12813 13566
subst 13561 11315 12655 13567 13565
* 17 64
= 13166 1
* 1 69
= 13175 59
refl 13571
law 13573
subst 13572 69 1516 12560 13574
* 2765 5
spec 12406 5 12407
* 70 5
= 13187 2765
refl 13578
law 13580
subst 13579 70 2765 12414 13581
= 1 13187
spec 12389 5 12419
subst 13583 13578 13569 13584 13581
subst 13570 13578 13576 13582 13585
subst 13570 13576 13571 13577 13586
subst 13570 13571 12655 13575 13587
= 13548 435
refl 83
law 13590
subst 13589 59 64 12382 13591
subst 13559 13569 12655 13588 13592
subst 13559 12655 11315 13568 13593
refl 13547
law 13595
subst 13558 83 11315 13594 13596
subst 13550 13551 520 13557 13597
spec 11694 59 11695
subst 13546 13547 520 13598 13599
gen 13600
gen 13601
gen 13602
gen 13603
mp 525 13544 13604
intro 13605
spec 507 1 1577
mp 369 13607 1577
* 168 1
* 17 12291
s 13610
= 13609 13611
imp 13612 89
all 13613
imp 13614 89
s 59
* 6 13616
= 13617 511
spec 13613 13616 1577
s 64
* 193 13620
* 1 1
* 1 13622
s 13623
= 13621 13624
subst 4587 5 193 1577 4595
* 6 5
s 13627
* 7311 13628
= 13629 1
+ 13622 13623
+ 13622 13631
+ 13622 13632
+ 1 13633
+ 1 13634
+ 1 13635
+ 51 13636
+ 51 13637
* 193 193
* 193 13639
s 13640
* 6 6
* 6 13642
s 13643
= 1 13644
= 13644 1
+ 13637 51
+ 509 510
+ 509 13648
+ 509 13649
+ 5 13650
+ 5 13651
+ 5 13652
+ 51 13653
+ 13654 51
= 13655 1
+ 13636 51
+ 51 13657
+ 13653 51
+ 51 13659
= 13660 233
= 13659 1
+ 51 13635
+ 1 13663
spec 11813 13635 11815
+ 13635 51
+ 1 13666
+ 13652 51
+ 5 13668
= 13669 8
= 13668 1
+ 51 13634
+ 1 13672
spec 11813 13634 11815
+ 13634 51
+ 1 13675
+ 13651 51
+ 5 13677
= 13678 8
= 13677 1
+ 51 13633
+ 1 13681
spec 11813 13633 11815
+ 13633 51
+ 1 13684
+ 13650 51
+ 5 13686
= 13687 8
= 13686 1
+ 51 13632
+ 13622 13690
+ 509 233
+ 509 1
+ 51 13693
= 13692 13694
+ 12291 8
+ 12291 1
+ 5 13697
= 13696 13698
all 13699
spec 34 13622 1577
spec 13700 51 13701
spec 13695 13632 13702
+ 13632 51
+ 13622 13704
+ 13649 51
+ 509 13706
= 13707 13693
= 13706 1
+ 51 13631
+ 13622 13710
spec 13695 13631 13702
+ 13631 51
+ 13622 13713
+ 13648 51
+ 509 13715
= 13716 13693
= 13715 1
+ 51 13623
+ 13622 13719
spec 13695 13623 13702
+ 13623 51
+ 13622 13722
+ 510 51
+ 509 13724
= 13725 13693
+ 510 1
+ 1 510
= 13727 13728
spec 15 13623 1577
spec 13729 51 13730
refl 13723
law 13732
subst 13726 13722 13719 13731 13733
+ 13648 1
+ 509 13727
= 13735 13736
+ 12291 5
+ 13738 1
= 13739 13696
all 13740
spec 23 13622 1577
spec 13741 13623 13742
spec 13737 51 13743
subst 13718 13723 13720 13734 13744
subst 13718 13720 13710 13721 13745
refl 13714
law 13747
subst 13717 13713 13710 13746 13748
+ 13649 1
+ 509 13735
= 13750 13751
spec 13741 13631 13742
spec 13752 51 13753
subst 13709 13714 13711 13749 13754
subst 13709 13711 13690 13712 13755
refl 13705
law 13757
subst 13708 13704 13690 13756 13758
+ 13650 1
+ 509 13750
= 13760 13761
spec 13741 13632 13742
spec 13762 51 13763
subst 13689 13705 13691 13759 13764
subst 13689 13691 13681 13703 13765
refl 13685
law 13767
subst 13688 13684 13681 13766 13768
+ 13651 1
+ 5 13760
= 13770 13771
spec 22 13633 10345
spec 13772 51 13773
subst 13680 13685 13682 13769 13774
subst 13680 13682 13672 13683 13775
refl 13676
law 13777
subst 13679 13675 13672 13776 13778
+ 13652 1
+ 5 13770
= 13780 13781
spec 22 13634 10345
spec 13782 51 13783
subst 13671 13676 13673 13779 13784
subst 13671 13673 13663 13674 13785
refl 13667
law 13787
subst 13670 13666 13663 13786 13788
+ 13653 1
+ 5 13780
= 13790 13791
spec 22 13635 10345
spec 13792 51 13793
subst 13662 13667 13664 13789 13794
subst 13662 13664 13637 13665 13795
refl 13658
law 13797
subst 13661 13657 13637 13796 13798
+ 13654 1
+ 51 13790
= 13800 13801
spec 12337 13636 12338
spec 13802 51 13803
subst 13656 13658 13638 13799 13804
s 13637
= 1 13655
+ 13637 0
s 13808
+ 13654 0
s 13810
= 13811 193
add0 13637
law 13813
refl 13809
law 13815
subst 13812 13808 13637 13814 13816
addS 13637 0
law 13818
subst 13656 13809 13806 13817 13819
refl 13647
law 13821
subst 13807 13647 13806 13820 13822
= 13644 193
= 13643 1
+ 1 13622
+ 1 13826
+ 51 13827
* 233 13828
+ 5 509
+ 5 13830
+ 51 13831
* 2756 13832
= 13833 1
+ 1 13632
+ 13828 13835
+ 5 13649
+ 13832 13837
= 13838 1
+ 13827 13835
+ 51 13840
+ 13831 13837
+ 51 13842
= 13843 233
= 13842 1
+ 13826 13835
+ 1 13846
+ 13830 13837
+ 5 13848
= 13849 8
= 13848 1
+ 13622 13835
+ 1 13852
+ 509 13837
+ 5 13854
= 13855 8
+ 509 8
+ 5 13693
= 13857 13858
spec 13700 1 13701
spec 13859 13632 13860
refl 13853
law 13862
subst 13856 13852 13634 13861 13863
+ 13830 1
= 13865 13858
spec 22 13622 10345
spec 13866 13835 13867
subst 13851 13853 13635 13864 13868
refl 13847
law 13870
subst 13850 13846 13635 13869 13871
+ 13831 1
+ 5 13865
= 13873 13874
spec 22 13826 10345
spec 13875 13835 13876
subst 13845 13847 13636 13872 13877
refl 13841
law 13879
subst 13844 13840 13636 13878 13880
+ 13832 1
+ 51 13873
= 13882 13883
spec 12337 13827 12338
spec 13884 13835 13885
subst 13839 13841 13637 13881 13886
* 51 13828
* 1 13828
+ 13888 13889
* 51 13832
* 5 13832
+ 13891 13892
= 13893 1
+ 13828 13889
+ 13832 13892
= 13896 13882
= 13892 1
* 1 13827
+ 52 13899
* 5 13831
+ 3107 13901
= 13902 1
+ 1 13899
+ 5 13901
= 13905 8
= 13901 1
* 1 13826
+ 13622 13908
* 5 13830
+ 509 13910
= 13911 13693
* 5 8
+ 509 59
= 13913 13914
spec 73 1 10447
spec 13915 13622 13916
refl 13909
law 13918
subst 13912 13908 13631 13917 13919
spec 13915 13826 13916
subst 13907 13909 13632 13920 13921
refl 13904
law 13923
subst 13906 13899 13632 13922 13924
+ 1 13901
= 13902 13926
refl 13900
law 13928
subst 13927 52 1 3163 13929
subst 13903 13904 13835 13925 13930
spec 10461 13827 10462
subst 13898 13900 13835 13931 13932
refl 13895
law 13934
subst 13897 13889 13835 13933 13935
+ 1 13892
= 13893 13937
= 13891 1
* 51 13827
+ 12462 13940
* 51 13831
+ 12462 13942
= 13943 1
+ 51 13940
+ 51 13942
= 13946 233
= 13942 1
* 51 13826
+ 55 13949
* 51 13830
+ 245 13951
= 13952 1
+ 1 13949
+ 5 13951
= 13955 8
= 13951 1
* 51 13622
+ 55 13958
* 51 509
+ 245 13960
= 13961 1
+ 1 13958
+ 5 13960
= 13964 8
spec 56 13622 1577
refl 13963
law 13967
subst 13965 13958 13622 13966 13968
+ 1 13960
= 13961 13970
refl 13959
law 13972
subst 13971 55 1 10933 13973
subst 13962 13963 13826 13969 13974
spec 11781 1 11782
spec 11780 13622 13976
subst 13957 13959 13826 13975 13977
refl 13954
law 13979
subst 13956 13949 13826 13978 13980
+ 1 13951
= 13952 13982
refl 13950
law 13984
subst 13983 55 1 10933 13985
subst 13953 13954 13827 13981 13986
spec 11780 13826 13976
subst 13948 13950 13827 13987 13988
refl 13945
law 13990
subst 13947 13940 13827 13989 13991
+ 1 13942
= 13943 13993
refl 13941
law 13995
subst 13994 12462 51 12477 13996
subst 13944 13945 13828 13992 13997
spec 12484 13827 12485
subst 13939 13941 13828 13998 13999
refl 13890
law 14001
subst 13938 13888 13828 14000 14002
subst 13894 13895 13836 13936 14003
spec 2760 1 2761
spec 2759 13828 14005
subst 13834 13890 13836 14004 14006
subst 13834 13836 13637 13887 14007
* 233 13639
* 2756 13642
= 14010 2757
= 13642 1
* 233 233
* 2756 2756
= 14014 1
+ 233 13826
spec 12336 13826 12920
* 1 233
+ 12482 14018
* 51 2756
* 5 2756
+ 14020 14021
= 14022 1
+ 233 14018
+ 2756 14021
= 14025 12335
= 14021 1
+ 52 13622
+ 3107 509
+ 1 509
= 14029 14030
refl 14028
law 14032
subst 14031 52 1 3163 14033
spec 10461 1 10462
subst 14027 14028 13826 14034 14035
refl 14024
law 14037
subst 14026 14018 13826 14036 14038
+ 1 14021
= 14022 14040
= 14020 1
+ 12462 245
= 14043 1
+ 51 55
+ 51 245
= 14046 233
refl 14045
law 14048
subst 14047 55 1 10933 14049
+ 1 245
= 14043 14051
refl 12483
law 14053
subst 14052 12462 51 12477 14054
subst 14044 14045 233 14050 14055
spec 12484 1 12485
subst 14042 12483 233 14056 14057
refl 14019
law 14059
subst 14041 12482 233 14058 14060
subst 14023 14024 14016 14039 14061
spec 2759 233 14005
subst 14015 14019 14016 14062 14063
subst 14015 14016 13828 14017 14064
* 233 193
* 2756 6
= 14067 2757
refl 14066
law 14069
subst 14068 193 233 1598 14070
* 1 6
= 13642 14072
refl 13639
law 14074
subst 14073 193 233 1598 14075
subst 14012 14066 14013 14071 14076
subst 14012 14013 13828 14065 14077
refl 14009
law 14079
subst 14011 13639 13828 14078 14080
* 1 13642
= 13643 14082
refl 13640
law 14084
subst 14083 193 233 1598 14085
subst 13825 14009 13829 14081 14086
subst 13825 13829 13637 14008 14087
refl 13641
law 14089
subst 13824 13640 13637 14088 14090
subst 13646 13806 13647 13823 14091
subst 13646 13647 13638 13805 14092
subst 13645 13641 13638 14093 14090
+ 51 233
+ 51 13826
* 14095 14096
+ 51 2756
+ 51 13830
* 14098 14099
= 14100 1
+ 1 13835
+ 51 14102
+ 14096 14103
+ 5 13837
+ 51 14105
+ 14099 14106
= 14107 1
+ 13826 14103
+ 51 14109
+ 13830 14106
+ 51 14111
= 14112 233
= 14111 1
+ 13622 14103
+ 1 14115
+ 509 14106
+ 5 14117
= 14118 8
= 14117 1
+ 13622 14102
+ 51 14121
+ 509 14105
+ 51 14123
= 14124 233
= 14123 1
spec 13859 13835 13860
subst 14126 13853 13635 13864 14127
refl 14122
law 14129
subst 14125 14121 13635 14128 14130
spec 13695 14102 13702
subst 14120 14122 13663 14131 14132
refl 14116
law 14134
subst 14119 14115 13663 14133 14135
spec 13866 14103 13867
subst 14114 14116 13664 14136 14137
subst 14114 13664 13637 13665 14138
refl 14110
law 14140
subst 14113 14109 13637 14139 14141
+ 14099 1
+ 51 13865
= 14143 14144
spec 12337 13826 12338
spec 14145 14103 14146
subst 14108 14110 13638 14142 14147
* 51 14096
* 233 14096
+ 14149 14150
* 51 14099
* 2756 14099
+ 14152 14153
= 14154 1
+ 14096 14150
+ 14099 14153
= 14157 14143
= 14153 1
+ 1 13631
+ 14096 14160
+ 5 13648
+ 14099 14162
= 14163 1
+ 13826 14160
+ 51 14165
+ 13830 14162
+ 51 14167
= 14168 233
= 14167 1
+ 13622 14160
+ 1 14171
+ 509 14162
+ 5 14173
= 14174 8
spec 13859 13631 13860
refl 14172
law 14177
subst 14175 14171 13835 14176 14178
spec 13866 14160 13867
subst 14170 14172 14102 14179 14180
refl 14166
law 14182
subst 14169 14165 14102 14181 14183
spec 14145 14160 14146
subst 14164 14166 14103 14184 14185
* 1 14096
+ 14149 14187
* 5 14099
+ 14152 14189
= 14190 1
+ 14096 14187
+ 14099 14189
= 14193 14143
= 14189 1
+ 52 13908
+ 3107 13910
= 14197 1
+ 1 13908
+ 5 13910
= 14200 8
refl 14199
law 14202
subst 14201 13908 13631 13917 14203
+ 1 13910
= 14197 14205
refl 14196
law 14207
subst 14206 52 1 3163 14208
subst 14198 14199 14160 14204 14209
spec 10461 13826 10462
subst 14195 14196 14160 14210 14211
refl 14192
law 14213
subst 14194 14187 14160 14212 14214
+ 1 14189
= 14190 14216
= 14152 1
+ 12462 13949
+ 12462 13951
= 14220 1
+ 51 13949
+ 51 13951
= 14223 233
refl 14222
law 14225
subst 14224 13949 13826 13978 14226
= 14220 13982
refl 14219
law 14229
subst 14228 12462 51 12477 14230
subst 14221 14222 14096 14227 14231
spec 12484 13826 12485
subst 14218 14219 14096 14232 14233
refl 14188
law 14235
subst 14217 14149 14096 14234 14236
subst 14191 14192 14161 14215 14237
spec 2759 14096 14005
subst 14159 14188 14161 14238 14239
subst 14159 14161 14103 14186 14240
refl 14156
law 14242
subst 14158 14150 14103 14241 14243
+ 1 14153
= 14154 14245
refl 14151
law 14247
subst 14246 14149 14096 14234 14248
subst 14155 14156 14104 14244 14249
* 14098 1
+ 55 2757
= 14251 14252
spec 2760 233 2761
spec 14253 14096 14254
subst 14101 14151 14104 14250 14255
subst 14101 14104 13638 14148 14256
* 193 1
s 14258
* 14095 14259
* 14098 13628
= 14261 14251
= 13628 1
+ 13826 51
+ 13830 51
= 14265 1
+ 51 13622
+ 1 14267
spec 11813 13622 11815
+ 13622 51
+ 1 14270
+ 509 51
+ 5 14272
= 14273 8
= 13693 14030
spec 15 13622 1577
spec 14275 51 14276
refl 14271
law 14278
subst 14274 14270 14267 14277 14279
spec 13866 51 13867
subst 14266 14271 14268 14280 14281
subst 14266 14268 14096 14269 14282
s 13826
= 1 14265
+ 13826 0
s 14286
+ 13830 0
s 14288
= 14289 193
add0 13826
law 14291
refl 14287
law 14293
subst 14290 14286 13826 14292 14294
addS 13826 0
law 14296
subst 14266 14287 14284 14295 14297
refl 14264
law 14299
subst 14285 14264 14284 14298 14300
= 13628 193
= 13627 1
* 233 1
* 2756 5
= 14305 1
+ 55 13622
+ 245 509
= 14308 14030
refl 14307
law 14310
subst 14309 55 1 10933 14311
spec 2759 1 14005
subst 14306 14307 13826 14312 14313
= 13627 64
refl 14258
law 14316
subst 14315 193 233 1598 14317
subst 14303 14304 13826 14314 14318
refl 14259
law 14320
subst 14302 14258 13826 14319 14321
subst 14263 14284 14264 14301 14322
subst 14263 14264 14096 14283 14323
refl 14260
law 14325
subst 14262 14259 14096 14324 14326
* 1 13628
= 13629 14328
s 193
= 7311 1
+ 233 51
+ 2756 51
= 14333 1
+ 51 1573
+ 51 1575
= 14336 233
refl 14335
law 14338
subst 14337 1573 233 1579 14339
spec 12336 51 12920
subst 14334 14335 14095 14340 14341
s 233
= 1 14333
+ 233 0
s 14345
+ 2756 0
s 14347
= 14348 193
add0 233
law 14350
refl 14346
law 14352
subst 14349 14345 233 14351 14353
addS 233 0
law 14355
subst 14334 14346 14343 14354 14356
refl 14332
law 14358
subst 14344 14332 14343 14357 14359
= 7311 193
refl 14330
law 14362
subst 14361 193 233 1598 14363
subst 14331 14343 14332 14360 14364
subst 14331 14332 14095 14342 14365
* 14330 14259
refl 14367
law 14368
subst 14329 14330 14095 14366 14369
subst 13630 14260 14097 14327 14370
subst 13630 14097 13638 14257 14371
subst 13630 13638 13641 14094 14372
subst 13625 193 5 13626 14373
mp 13618 13619 14374
intro 14375
mp 13615 1577 14376
intro 14377
gen 14378
mp 196 13608 14379
intro 14380
dne 14381
intro 14382
gen 14383
mp 517 13606 14384
intro 14385
spec 198 1 1577
mp 369 4485 1577
mp 2065 14388 4495
intro 14389
mp 192 14387 14390
intro 14391
gen 14392
mp 508 14386 14393
intro 14394
imp 495 89
all 14396
= 9015 17
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 775 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
* 193 5
spec 485 14408 1577
spec 14407 17 14409
imp 783 89
all 14411
imp 14412 89
spec 14411 1 1577
imp 9022 783
* 546 1
+ 14416 5
= 14417 260
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 6794 14422
imp 14423 89
imp 14424 6803
all 14425
= 488 683
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 270 14431
imp 14432 89
= 683 272
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 270 14438
imp 14439 89
imp 14433 14440
all 14441
all 14442
spec 499 112 1577
spec 14443 17 14444
spec 14426 5 14445
spec 14415 1 14446
mp 495 14447 1577
mp 279 14414 14448
intro 14449
mp 14413 1577 14450
intro 14451
gen 14452
mp 14397 14410 14453
intro 14454
dne 14455
gen 14456
gen 14457
gen 14458
mp 506 14395 14459
intro 14460
mp 494 1577 9161
intro 14462
dne 14463
mp 270 1577 14464
mp 492 1577 1577
intro 14466
intro 14467
mp 494 1577 14468
intro 14469
dne 14470
spec 629 1 1577
= 389 1
= 1 9174
subst 14474 488 127 1577 9185
subst 14473 488 272 9186 14475
mp 273 14472 14476
intro 14477
mp 631 1577 14478
intro 14479
gen 14480
mp 491 14471 14481
intro 14482
dne 14483
mp 276 14465 14484
intro 14485
intro 14486
gen 14487
gen 14488
gen 14489
gen 14490
mp 500 14461 14491
intro 14492
= 474 168
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
imp 472 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 484 14503
all 14504
= 7 168
imp 14506 89
all 14507
imp 14508 89
+ 13609 5
= 14510 0
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
imp 14509 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
ind 484
+ 58 0
= 14522 0
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 425 14527
imp 14528 89
spec 14518 0 1577
mp 425 1577 12864
* 193 0
+ 14532 0
= 14533 0
spec 14524 0 1577
* 6 0
+ 14536 0
= 14537 1
mul0 193
law 14539
add0 14532
law 14541
subst 14538 14532 0 14540 14542
mp 14534 14535 14543
intro 14544
mp 14526 14531 14545
intro 14546
mp 14529 14530 14547
intro 14548
mp 14520 14521 14549
+ 730 5
= 14551 304
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 11971 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
mp 478 1577 1577
intro 14562
intro 14563
mp 480 1577 14564
intro 14565
dne 14566
+ 9222 5
= 14568 306
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 12054 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
= 6 304
imp 14579 89
= 7008 306
imp 14581 89
all 14582
imp 14583 89
+ 730 168
= 14585 304
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 14584 14590
imp 14591 89
spec 14576 6 1577
imp 12897 89
= 7013 5
imp 14595 89
all 14596
imp 14597 89
imp 14594 14598
imp 3047 14599
spec 210 6 1577
spec 14600 304 14601
mp 8358 14602 1577
mp 14580 14603 1577
mp 14584 1577 14604
+ 473 6
= 14606 168
spec 14587 1 1577
+ 307 168
= 14609 1
s 474
s 9207
= 14612 193
refl 14611
law 14614
subst 14613 474 17 1577 14615
addS 473 5
law 14617
subst 14610 14611 168 14616 14618
mp 14607 14608 14619
intro 14620
mp 14589 14605 14621
intro 14622
mp 14592 14593 14623
intro 14624
mp 14578 1577 14625
intro 14626
+ 730 0
= 14628 304
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 9923 14633
imp 14634 89
spec 14576 0 1577
spec 425 112 1577
mp 9923 1577 14637
* 304 193
+ 14639 0
= 14640 168
spec 14630 193 1577
+ 9639 0
= 14643 1
+ 473 304
= 9485 1
+ 64 1
+ 64 168
= 14647 14648
= 1 306
= 1 168
refl 6
law 14652
subst 14651 6 304 1577 14653
refl 304
law 14655
subst 14650 304 6 14654 14656
+ 58 6
refl 14658
law 14659
subst 14649 6 304 14657 14660
subst 14646 14606 168 14619 14661
mulS 304 1
law 14663
add0 14639
law 14665
subst 14644 14639 14645 14664 14666
subst 14644 14645 168 14662 14667
mp 14641 14642 14668
intro 14669
mp 14632 14638 14670
intro 14671
mp 14635 14636 14672
intro 14673
mp 14578 1577 14674
intro 14675
mp 14580 14627 14676
intro 14677
dne 14678
mp 14578 1577 14679
intro 14680
gen 14681
mp 477 14567 14682
intro 14683
dne 14684
intro 14685
mp 480 1577 9376
intro 14687
dne 14688
mp 472 14686 14689
mp 14561 1577 14690
intro 14691
gen 14692
mp 483 1577 14693
intro 14694
dne 14695
intro 14696
gen 14697
mp 14505 14550 14698
gen 14699
mp 486 14493 14700
intro 14701
= 8 304
imp 14703 89
all 14704
imp 14705 89
imp 14706 454
imp 369 14707
all 14708
imp 14709 458
imp 14710 89
imp 14711 89
imp 369 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 466 14717
all 14718
imp 1392 454
imp 369 14720
all 14721
imp 14722 200
imp 14723 89
imp 14724 89
imp 369 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
ind 466
= 59 168
imp 14732 89
all 14733
imp 14734 89
imp 1392 14735
imp 369 14736
all 14737
imp 102 89
imp 14738 14739
imp 14740 89
imp 14741 89
imp 425 14742
imp 14743 89
spec 14728 193 1577
spec 2445 0 2911
mp 369 14746 1577
mp 1392 14747 1577
mp 1388 2972 14748
intro 14749
dne 14750
intro 14751
intro 14752
gen 14753
mp 14738 1577 14754
mp 102 14755 8997
intro 14756
mp 14741 14531 14757
intro 14758
mp 14744 14745 14759
intro 14760
mp 14730 14731 14761
= 8 306
imp 14763 89
all 14764
imp 14765 89
imp 14766 454
imp 369 14767
all 14768
imp 14769 3018
imp 14770 89
imp 14771 89
imp 369 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
* 5 168
= 233 14778
imp 14779 89
all 14780
imp 14781 89
* 17 304
= 59 14783
imp 14784 89
all 14785
imp 14786 89
imp 14706 14787
imp 369 14788
all 14789
= 113 14778
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 14790 14795
imp 14796 89
imp 14797 89
imp 14782 14798
imp 14799 89
spec 14775 14072 1577
= 233 168
imp 14802 89
all 14803
imp 14804 89
spec 432 6 4597
mp 369 14806 1577
spec 425 5 1577
mp 14805 14807 14808
mp 14782 1577 14809
imp 14651 89
= 70 112
imp 14812 89
all 14813
imp 14814 89
= 70 148
imp 14816 89
all 14817
imp 14818 89
imp 14815 14819
spec 446 1 1577
spec 445 5 14821
spec 14820 168 14822
imp 533 581
imp 369 14824
spec 14825 1 1577
mp 369 14826 1577
spec 448 17 12174
spec 209 168 12172
mp 14706 14829 1577
mp 14811 14830 1577
mp 472 14828 14831
mp 337 14827 14832
mp 454 14823 14833
mp 14787 1577 14834
intro 14835
= 64 14778
spec 14785 5 1577
= 2765 14783
subst 3744 1 168 1577 3811
* 1 304
= 473 14841
spec 66 168 1577
spec 14842 5 14843
subst 14839 168 1 14840 14844
mp 14837 14838 14845
intro 14846
mp 14787 1577 14847
intro 14848
mp 14811 14836 14849
intro 14850
dne 14851
intro 14852
intro 14853
gen 14854
mp 14790 1577 14855
= 8 14778
imp 14857 89
all 14858
imp 14859 89
spec 8151 1 8152
spec 9868 14072 14861
mp 121 14862 1577
spec 375 1 1577
spec 374 6 14864
mp 14805 14865 14808
mp 14860 14863 14866
mp 14794 14856 14867
intro 14868
mp 14797 14810 14869
intro 14870
mp 14800 14801 14871
intro 14872
intro 14873
mp 121 1577 1577
intro 14875
intro 14876
mp 459 1577 14877
intro 14878
dne 14879
mp 121 14874 14880
intro 14881
mp 457 1577 1577
intro 14883
intro 14884
mp 459 1577 14885
intro 14886
dne 14887
mp 457 14882 14888
intro 14889
mp 460 1577 1577
intro 14891
intro 14892
mp 462 1577 14893
intro 14894
dne 14895
mp 460 14890 14896
intro 14897
mp 462 1577 8319
intro 14899
dne 14900
mp 369 14898 14901
intro 14902
mp 463 14903 1577
mp 14777 1577 14904
intro 14905
gen 14906
mp 465 1577 14907
intro 14908
dne 14909
intro 14910
gen 14911
mp 14719 14762 14912
gen 14913
mp 468 14702 14914
intro 14915
+ 5483 1
= 14917 1575
imp 14918 89
all 14919
imp 14920 89
= 5534 18
imp 14922 89
all 14923
imp 14924 89
imp 14925 9866
all 14926
spec 166 5 1577
spec 14927 1 14928
spec 164 51 14929
= 169 1575
imp 14931 89
all 14932
imp 14933 89
= 14917 168
imp 14935 89
all 14936
imp 14937 89
+ 2768 1
= 14939 304
imp 14940 89
all 14941
imp 14942 89
= 14939 5
imp 14944 89
all 14945
imp 14946 89
imp 3047 14947
imp 14943 14948
+ 2773 1
= 14950 17
imp 14951 89
all 14952
imp 14953 89
= 14950 5
imp 14955 89
all 14956
imp 14957 89
imp 108 14958
imp 14954 14959
all 14960
spec 125 1575 1577
spec 14961 6 14962
spec 14949 1573 14963
= 1575 6
imp 12900 14947
spec 110 1575 1577
spec 14966 6 14967
subst 14651 6 2756 12913 14653
subst 12900 2756 6 14969 12898
mp 14965 14968 14970
mp 14938 14964 14971
= 7 1575
imp 14973 89
all 14974
imp 14975 89
= 305 168
imp 14977 89
all 14978
imp 14979 89
imp 186 3047
imp 14980 14981
spec 3056 193 3057
spec 14982 1573 14983
mp 173 14984 1577
= 193 1573
imp 1574 186
spec 110 193 1577
spec 14987 1573 14988
mp 14986 14989 1599
mp 14976 14985 14990
mp 14934 14972 14991
mp 14921 14930 14992
intro 14993
gen 14994
gen 14995
mp 450 14916 14996
intro 14997
= 2590 518
imp 14999 89
all 15000
imp 15001 89
* 112 64
= 15003 69
spec 15000 64 1577
* 127 1516
= 15006 1
* 435 5
* 2356 17
= 15009 2765
refl 15008
law 15011
subst 15010 435 17 1577 15012
= 1 15009
spec 5401 5 5407
subst 15014 15008 15003 15015 15012
subst 15007 15008 69 15013 15016
mp 15004 15005 15017
intro 15018
mp 15002 1577 15019
intro 15020
gen 15021
mp 438 1577 15022
intro 15023
dne 15024
intro 15025
gen 15026
gen 15027
gen 15028
mp 447 14998 15029
intro 15030
+ 12462 1
= 15032 69
imp 15033 89
all 15034
imp 15035 89
= 233 12462
imp 15037 89
all 15038
imp 15039 89
= 15032 5
imp 15041 89
all 15042
imp 15043 89
imp 15044 369
imp 15040 15045
spec 2446 12462 2447
spec 15046 59 15047
= 51 12462
= 51 1
imp 15050 369
spec 110 51 1577
spec 15051 12462 15052
= 1 12462
refl 12462
law 15055
subst 15054 12462 51 12477 15056
mp 15049 15053 15057
mp 15040 15048 15058
= 15032 148
imp 15060 89
all 15061
imp 15062 89
imp 369 15063
imp 658 15064
= 9934 2356
imp 15066 89
all 15067
imp 15068 89
imp 108 15069
imp 529 15070
all 15071
spec 9949 5 9950
spec 15072 51 15073
spec 15065 1 15074
mp 237 15075 1577
mp 369 15076 1577
mp 15036 15059 15077
intro 15078
intro 15079
gen 15080
gen 15081
mp 434 15031 15082
intro 15083
imp 97 425
spec 175 0 1577
spec 15085 1 15086
mp 97 15087 11953
gen 15088
mp 426 15084 15089
intro 15090
= 51 252
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 250 15096
imp 15097 89
= 51 272
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 270 15103
imp 15104 89
s 338
+ 15106 1
= 15107 286
imp 15108 89
all 15109
imp 15110 89
+ 291 338
= 51 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15111 15117
imp 15118 89
imp 15105 15119
imp 388 15120
all 15121
all 15122
imp 15098 89
imp 15123 15124
imp 15125 89
imp 15126 89
imp 15098 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
spec 418 51 1577
s 12462
= 228 15134
imp 15135 89
all 15136
imp 15137 89
* 1 15134
+ 15139 51
= 51 15140
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 15138 15145
imp 15146 89
* 168 51
s 15148
= 7 15149
imp 15150 89
all 15151
imp 15152 89
* 1 15149
+ 15154 5
= 51 15155
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
imp 15153 15160
imp 15161 89
+ 2600 1
* 284 51
s 15164
= 15163 15165
imp 15166 89
all 15167
imp 15168 89
* 1 15165
+ 15170 1393
= 51 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 15169 15176
imp 15177 89
imp 15162 15178
imp 388 15179
all 15180
all 15181
imp 15147 89
imp 15182 15183
imp 15184 89
imp 15185 89
imp 15147 15186
imp 15187 89
spec 15130 51 1577
+ 227 0
= 15190 15134
spec 15136 0 1577
= 15190 1
+ 51 51
= 1 15134
= 15134 1
= 1 15194
= 15194 1
+ 51 0
s 15199
= 15200 193
add0 51
law 15202
refl 15200
law 15204
subst 15201 15199 51 15203 15205
addS 51 0
law 15207
subst 15198 15200 227 15206 15208
refl 15194
law 15210
subst 15197 15194 227 15209 15211
= 15134 193
refl 15134
law 15214
subst 15213 12462 51 12477 15215
subst 15196 227 15194 15212 15216
subst 15195 15134 15194 15217 15215
+ 15194 0
add0 15194
law 15220
= 15190 1584
refl 15190
law 15223
subst 15222 227 15194 15212 15224
subst 15193 15219 15194 15221 15225
subst 15193 15194 15134 15218 15226
mp 15191 15192 15227
intro 15228
mp 15138 1577 15229
* 0 15134
+ 15231 51
= 51 15232
spec 15142 0 1577
= 1 15232
= 15232 1
+ 0 51
spec 3 51 1577
= 15232 1573
= 15231 1
* 0 15194
spec 49 15194 1577
= 15231 48
refl 15231
law 15244
subst 15243 15134 15194 15217 15245
subst 15240 15241 0 15242 15246
refl 15232
law 15248
subst 15239 15231 0 15247 15249
subst 15236 15237 51 15238 15250
subst 15235 15232 51 15251 15249
mp 15233 15234 15252
intro 15253
mp 15144 15230 15254
intro 15255
mp 15147 1577 15256
mp 15182 1577 8409
mp 15147 15258 15256
intro 15259
mp 15185 15257 15260
intro 15261
mp 15188 15189 15262
intro 15263
mp 15132 15133 15264
intro 15265
gen 15266
mp 421 15091 15267
intro 15268
+ 148 1
= 15270 17
imp 15271 89
all 15272
imp 15273 89
= 113 148
imp 15275 89
all 15276
imp 15277 89
= 128 146
imp 15279 89
all 15280
imp 15281 89
= 147 5
imp 15283 89
all 15284
imp 15285 89
imp 15286 794
imp 15282 15287
spec 8151 70 8152
spec 15288 5 15289
= 128 2356
imp 15291 89
all 15292
imp 15293 89
imp 369 15294
spec 375 17 1577
spec 15295 1 15296
spec 2068 1 2069
mp 97 15298 11953
subst 191 0 1 1577 2074
mp 191 1577 15300
intro 15301
mp 2066 15299 15302
mp 369 15297 15303
mp 15278 15290 15304
= 148 1
imp 15306 15286
spec 110 70 1577
spec 15307 5 15308
mp 377 15309 1577
mp 15274 15305 15310
intro 15311
* 17 0
mul0 17
law 15314
= 148 435
refl 70
law 15317
subst 15316 1 0 1577 15318
subst 15306 15313 0 15315 15319
= 1 148
subst 15321 70 5 1577 15318
subst 1572 70 0 15320 15322
mp 243 1577 15323
intro 15324
mp 192 15312 15325
mp 117 1577 15326
intro 15327
gen 15328
mp 379 1577 15329
intro 15330
dne 15331
intro 15332
intro 15333
gen 15334
gen 15335
mp 384 15269 15336
intro 15337
= 3122 69
imp 15339 89
all 15340
imp 15341 89
= 25 3117
imp 15343 89
all 15344
imp 15345 89
= 113 11203
imp 15347 89
all 15348
imp 15349 89
+ 11203 1
= 15351 5
imp 15352 89
all 15353
imp 15354 89
imp 15355 121
imp 15350 15356
spec 9869 3107 9870
spec 15357 59 15358
= 5 3107
imp 1572 121
spec 110 5 1577
spec 15361 3107 15362
= 1 3117
refl 3107
law 15365
subst 15364 3107 5 5219 15366
mp 15360 15363 15367
mp 15346 15359 15368
= 15351 148
imp 15370 89
all 15371
imp 15372 89
imp 369 15373
imp 3144 15374
= 147 2356
imp 15376 89
all 15377
imp 15378 89
imp 108 15379
imp 2345 15380
all 15381
= 1277 112
imp 15383 89
all 15384
imp 15385 89
+ 2400 1
= 15387 148
imp 15388 89
all 15389
imp 15390 89
imp 108 15391
imp 15386 15392
all 15393
all 15394
spec 157 5 1577
spec 15395 5 15396
spec 15382 51 15397
spec 15375 1 15398
mp 3134 15399 8352
mp 369 15400 1577
mp 15342 15369 15401
intro 15402
gen 15403
gen 15404
mp 376 15338 15405
intro 15406
mp 356 1577 1577
intro 15408
intro 15409
mp 358 1577 15410
intro 15411
dne 15412
mp 353 1577 1577
intro 15414
intro 15415
mp 355 15413 15416
intro 15417
dne 15418
mp 232 15419 1577
mp 237 15420 1577
intro 15421
intro 15422
intro 15423
gen 15424
gen 15425
gen 15426
mp 365 15407 15427
intro 15428
mp 186 1577 9718
intro 15430
dne 15431
intro 15432
gen 15433
gen 15434
mp 226 15429 15435
intro 15436
imp 3744 89
spec 209 5 12172
imp 458 337
spec 206 5 1577
spec 15440 1 15441
mp 200 15442 1577
mp 204 15439 15443
spec 15361 1 15362
subst 3744 1 5 1577 3811
mp 104 15445 15446
mp 108 1577 15447
intro 15448
mp 15438 15444 15449
intro 15450
gen 15451
gen 15452
mp 222 15437 15453
intro 15454
spec 3056 1 3057
spec 11947 5 15456
spec 7292 1 7293
mp 108 15458 1577
mp 187 15459 1577
mp 186 15457 15460
mp 204 15461 1577
mp 3029 3030 15462
intro 15463
dne 15464
intro 15465
intro 15466
gen 15467
gen 15468
mp 215 15455 15469
intro 15470
mp 192 14387 1577
spec 1498 1 1577
+ 306 5
= 15474 1
= 1 133
refl 135
law 15477
subst 15476 135 17 1577 15478
subst 5944 17 135 15479 5952
= 15474 128
+ 51 5484
+ 112 193
+ 127 6
= 1 15484
= 15484 1
+ 127 2756
= 15487 1
+ 51 5533
= 15489 233
spec 2770 1 2771
refl 5513
law 15492
subst 15490 113 5484 15491 15493
+ 127 233
+ 51 128
= 15495 15496
spec 10789 51 10790
spec 15497 1 15498
subst 15488 5513 15482 15494 15499
= 15484 128
refl 15483
law 15502
subst 15501 193 233 1598 15503
subst 15486 5512 15482 15500 15504
subst 15485 15483 15482 15505 15503
+ 2731 1
+ 2733 5
= 15508 1
+ 2733 1
= 15510 15496
spec 12337 112 12338
spec 15511 1 15512
subst 15509 5513 15482 15494 15513
= 15474 13
refl 305
law 15516
subst 15515 304 2731 2792 15517
subst 15475 15507 15482 15514 15518
subst 15475 15482 15483 15506 15519
subst 15481 193 5 13626 15520
subst 15475 135 17 15480 15521
mp 1356 15473 15522
intro 15523
mp 1500 1577 15524
intro 15525
gen 15526
mp 196 15472 15527
intro 15528
dne 15529
mp 1359 1577 15530
intro 15531
= 112 113
subst 15533 0 1 4495 5257
subst 2982 25 5 1577 15534
mp 37 1577 15535
intro 15536
dne 15537
mp 1359 1577 15538
intro 15539
mp 192 15532 15540
intro 15541
dne 15542
mp 1359 1577 15543
intro 15544
gen 15545
mp 107 1577 15546
intro 15547
dne 15548
intro 15549
intro 15550
gen 15551
gen 15552
mp 211 15471 15553
intro 15554
= 8 168
imp 15556 89
all 15557
imp 15558 89
imp 223 15559
all 15560
imp 206 15561
all 15562
imp 97 89
imp 15564 1392
all 15565
ind 206
mp 97 1577 11953
intro 15568
dne 15569
intro 15570
gen 15571
mp 15566 15567 15572
= 25 304
imp 15574 89
all 15575
imp 15576 89
spec 175 1 1577
spec 174 17 15578
imp 3018 533
spec 15580 1 1577
= 722 6
imp 15582 89
all 15583
imp 15584 89
imp 794 15585
spec 175 17 1577
spec 15586 1 15587
mp 121 15588 1577
subst 1363 193 5 13626 15589
mp 1359 1577 15590
intro 15591
mp 458 15581 15592
mp 337 15579 15593
subst 14766 193 5 13626 15594
mp 15577 1577 15595
intro 15596
gen 15597
mp 196 15472 15598
intro 15599
dne 15600
mp 15559 1577 15601
intro 15602
spec 97 6 1577
subst 14706 0 1 4495 15604
mp 15559 1577 15605
intro 15606
mp 192 15603 15607
intro 15608
dne 15609
intro 15610
gen 15611
intro 15612
gen 15613
mp 15563 15573 15614
mp 207 15555 15615
intro 15616
imp 1514 89
= 6 193
imp 15619 89
all 15620
imp 15621 89
imp 15618 15622
imp 198 15623
all 15624
imp 1379 89
= 0 193
imp 15627 89
all 15628
imp 15629 89
imp 15626 15630
ind 198
mp 1379 1577 2074
intro 15633
dne 15634
intro 15635
mp 15631 15632 15636
= 193 193
spec 15620 1 1577
refl 193
law 15640
mp 15638 15639 15641
intro 15642
intro 15643
intro 15644
gen 15645
mp 15625 15637 15646
mp 199 15617 15647
intro 15648
mp 186 15457 1577
spec 110 1 1577
spec 109 5 15651
subst 4587 5 1 1577 4595
mp 3744 15652 15653
mp 204 15650 15654
mp 3029 3030 15655
intro 15656
intro 15657
gen 15658
gen 15659
mp 190 15649 15660
intro 15661
nz 1
law 15663
+ 5 193
= 15665 1586
+ 1 6
= 15667 1584
imp 15668 2126
+ 1 168
= 15670 13
= 168 5
imp 15671 15672
all 15673
spec 46 193 1577
spec 15674 0 15675
spec 15669 5 15676
+ 17 6
= 15678 1
= 1 5251
refl 1586
law 15681
subst 15680 1586 5 12903 15682
subst 12882 5 1586 15683 1577
+ 17 2756
= 15685 1
+ 17 233
= 15687 12891
spec 10633 51 10634
spec 15688 1 15689
subst 15686 11812 12879 12889 15690
= 15678 25
refl 15665
law 15693
subst 15692 193 233 1598 15694
subst 15679 11811 12879 15691 15695
subst 15679 12879 7 12918 15696
subst 15679 7 1586 15684 15697
mp 15666 15677 15698
mp 1514 15664 15699
mp 89 1577 15700
intro 15701
gen 15702
mp 179 1577 15703
intro 15704
dne 15705
intro 15706
gen 15707
mp 182 15662 15708
intro 15709
spec 14978 1 1577
+ 304 5
= 15712 193
= 1 135
refl 25
law 15715
subst 15714 25 5 1577 15716
subst 4587 5 25 15717 4595
= 15712 1
+ 51 42
s 25
s 135
= 1 15722
= 15722 1
+ 42 51
+ 5 112
+ 15726 51
= 15727 1
+ 1 5456
spec 11813 17 11815
+ 1 5483
+ 5 2768
= 15732 8
refl 15731
law 15734
subst 15733 5483 5456 5487 15735
+ 15726 1
= 15737 10631
spec 22 17 10345
spec 15738 51 15739
subst 15728 15731 15729 15736 15740
subst 15728 15729 15720 15730 15741
s 42
= 1 15727
+ 42 0
s 15745
+ 15726 0
s 15747
= 15748 193
add0 42
law 15750
refl 15746
law 15752
subst 15749 15745 42 15751 15753
addS 42 0
law 15755
subst 15728 15746 15743 15754 15756
refl 15725
law 15758
subst 15744 15725 15743 15757 15759
= 15722 193
spec 5485 1 5486
refl 15721
law 15763
subst 15761 25 42 15762 15764
subst 15724 15743 15725 15760 15765
subst 15724 15725 15720 15742 15766
subst 15723 15721 15720 15767 15764
+ 2731 5
= 15769 1
+ 51 135
= 15771 233
refl 12891
law 15773
subst 15772 25 42 15762 15774
= 15507 5513
spec 12337 17 12338
spec 15776 1 15777
subst 15770 12891 15720 15775 15778
= 15712 13
refl 169
law 15781
subst 15780 168 5456 5501 15782
subst 15719 12890 15720 15779 15783
subst 15719 15720 15721 15768 15784
subst 15713 25 5 15718 15785
mp 170 15711 15786
intro 15787
mp 14980 1577 15788
intro 15789
gen 15790
mp 107 1577 15791
intro 15792
dne 15793
intro 15794
gen 15795
gen 15796
mp 176 15710 15797
intro 15798
spec 130 1 1577
+ 113 5
= 15801 18
= 5534 113
= 5533 112
imp 15803 15804
= 7843 8
= 7842 5
imp 15806 15807
all 15808
spec 40 113 1577
spec 15809 17 15810
spec 15805 5 15811
+ 5533 17
= 15813 1
+ 1 15726
+ 133 5
= 1 15816
= 15816 1
+ 5451 5
= 15819 1
+ 5 5484
spec 32 112 10649
+ 17 5533
= 15823 25
refl 10631
law 15825
subst 15824 113 5484 15491 15826
+ 5451 1
+ 17 128
= 15828 15829
spec 10303 112 10304
spec 15830 1 15831
subst 15820 10631 15821 15827 15832
subst 15820 15821 15815 15822 15833
= 15816 13
spec 2770 5 2771
refl 159
law 15837
subst 15835 135 15726 15836 15838
subst 15818 15737 15815 15834 15839
subst 15817 159 15815 15840 15838
+ 5484 5
+ 5 127
+ 15843 17
= 15844 1
+ 1 135
+ 5 133
= 15847 8
refl 15846
law 15849
subst 15848 135 15726 15836 15850
+ 15843 1
= 15852 5516
spec 22 112 10345
spec 15853 5 15854
subst 15845 15846 15815 15851 15855
= 15813 42
refl 15801
law 15858
subst 15857 113 5484 15491 15859
subst 15814 15842 15815 15856 15860
subst 15814 15815 159 15841 15861
subst 15814 159 18 1577 15862
mp 15802 15812 15863
mp 114 15800 15864
intro 15865
mp 132 1577 15866
intro 15867
gen 15868
mp 162 1577 15869
intro 15870
dne 15871
intro 15872
gen 15873
gen 15874
gen 15875
mp 167 15799 15876
intro 15877
= 2672 146
imp 15879 89
all 15880
imp 15881 89
= 2684 1160
imp 15883 89
all 15884
imp 15885 89
+ 1393 2590
+ 1160 15887
= 15888 146
spec 15884 15887 1577
+ 2583 64
+ 2530 15891
= 15892 1080
= 1 10194
refl 640
law 15895
subst 15894 640 127 1577 15896
subst 9176 127 640 15897 9178
* 10194 5
+ 2583 15899
+ 2530 15900
* 10194 1
= 15901 15902
= 1 5533
refl 113
law 15905
subst 15904 113 17 1577 15906
subst 5944 17 113 15907 5952
= 15901 1
+ 1393 935
+ 3984 15910
+ 64 15911
* 640 113
* 10194 5533
= 1 15914
= 15914 1
+ 5 389
* 15917 5484
+ 17 260
* 15919 15843
= 15920 1
+ 64 1393
+ 3984 935
+ 15922 15923
+ 1516 2583
+ 975 6737
+ 15925 15926
= 15927 1
+ 1393 15923
+ 64 15929
+ 2583 15926
+ 1516 15931
= 15932 11040
+ 2583 3960
+ 975 2584
= 15934 15935
spec 13323 3984 13324
spec 15936 935 15937
refl 15930
law 15939
subst 15933 15929 15911 15938 15940
+ 15925 1
+ 1516 2584
= 15942 15943
spec 11150 1393 11151
spec 15944 15923 15945
subst 15928 15930 15912 15941 15946
* 5 5484
* 389 5484
+ 15948 15949
* 17 15843
* 260 15843
+ 15951 15952
= 15953 1
+ 15922 15949
+ 15925 15952
= 15956 15942
= 15952 1
+ 4637 1160
+ 10854 2530
= 15960 1
+ 3984 1160
+ 975 2530
= 15963 3960
spec 10861 112 10862
refl 15962
law 15966
subst 15964 1160 935 15965 15967
+ 1 2530
= 15960 15969
refl 15959
law 15971
subst 15970 4637 3984 10863 15972
subst 15961 15962 15923 15968 15973
* 260 8
+ 10854 10860
= 15975 15976
* 683 8
* 683 5
+ 15979 13441
= 15978 15980
all 15981
spec 74 389 1577
spec 15982 1 15983
spec 15977 112 15984
subst 15958 15959 15923 15974 15985
refl 15955
law 15987
subst 15957 15949 15923 15986 15988
+ 1 15952
= 15953 15990
= 15951 1
+ 59 1393
+ 69 2583
= 15994 2585
refl 15993
law 15996
subst 15995 59 64 12382 15997
spec 10411 1 10412
spec 72 112 15999
subst 15992 15993 15922 15998 16000
refl 15950
law 16002
subst 15991 15948 15922 16001 16003
subst 15954 15955 15924 15989 16004
* 15919 1
+ 70 10860
= 16006 16007
* 135 1
+ 435 59
= 16009 16010
all 16011
spec 80 5 1577
spec 16012 389 16013
spec 16008 5484 16014
subst 15921 15950 15924 16005 16015
subst 15921 15924 15912 15947 16016
* 15917 113
* 15919 5533
= 16019 16006
refl 16018
law 16021
subst 16020 113 5484 15491 16022
* 1 5533
= 15914 16024
spec 10502 5 10503
refl 15913
law 16027
subst 16025 640 15917 16026 16028
subst 15916 16018 15918 16023 16029
subst 15916 15918 15912 16017 16030
subst 15915 15913 15912 16031 16028
+ 3984 1393
+ 64 16033
+ 935 16034
+ 975 2583
+ 1516 16036
+ 6737 16037
= 16038 1
+ 935 16033
+ 64 16040
+ 6737 16036
+ 1516 16042
= 16043 11040
= 16042 1
+ 935 1393
+ 3984 16046
+ 6737 2583
+ 975 16048
= 16049 3960
+ 6737 1
+ 1 6737
= 16051 16052
spec 15 935 1577
spec 16053 1393 16054
refl 16047
law 16056
subst 16050 16046 15910 16055 16057
+ 6737 3960
+ 975 16051
= 16059 16060
+ 6764 8
+ 6764 1
+ 5 16063
= 16062 16064
all 16065
spec 34 935 1577
spec 16066 3984 16067
spec 16061 1393 16068
subst 16045 16047 15911 16058 16069
refl 16041
law 16071
subst 16044 16040 15911 16070 16072
+ 6737 11040
+ 1516 16051
= 16074 16075
spec 16066 64 16067
spec 16076 16033 16077
subst 16039 16041 15912 16073 16078
* 640 1
+ 1393 16080
+ 935 16081
+ 6737 15900
= 16083 16051
= 15900 1
+ 64 3984
+ 1393 16086
+ 1516 975
+ 2583 16088
= 16089 1
+ 1393 3984
+ 64 16091
+ 2583 975
+ 1516 16093
= 16094 11040
spec 2586 3984 2587
refl 16092
law 16097
subst 16095 16091 16033 16096 16098
+ 2583 11040
= 16100 15943
spec 13323 64 13324
spec 16101 3984 16102
subst 16090 16092 16034 16099 16103
= 15900 2584
= 15899 1
* 15917 1
* 15919 5
= 16108 1
+ 59 4637
+ 69 10854
= 16111 1
+ 64 4637
+ 1516 10854
= 16114 11040
refl 16113
law 16116
subst 16115 4637 3984 10863 16117
= 16111 10867
refl 16110
law 16120
subst 16119 59 64 12382 16121
subst 16112 16113 16086 16118 16122
spec 16008 1 16014
subst 16109 16110 16086 16123 16124
= 15899 64
refl 16080
law 16127
subst 16126 640 15917 16026 16128
subst 16106 16107 16086 16125 16129
refl 16081
law 16131
subst 16105 16080 16086 16130 16132
subst 16085 16087 16034 16104 16133
refl 16082
law 16135
subst 16084 16081 16034 16134 16136
+ 1 15900
= 15901 16138
+ 1160 16081
refl 16140
law 16141
subst 16139 1160 935 15965 16142
subst 15909 16082 16035 16137 16143
subst 15909 16035 15912 16079 16144
subst 15909 15912 15913 16032 16145
subst 15903 113 17 15908 16146
subst 15893 640 127 15898 16147
mp 15889 15890 16148
intro 16149
mp 15886 1577 16150
intro 16151
gen 16152
mp 116 1577 16153
intro 16154
dne 16155
mp 15882 1577 16156
intro 16157
gen 16158
mp 131 1577 16159
intro 16160
dne 16161
intro 16162
intro 16163
gen 16164
gen 16165
gen 16166
gen 16167
mp 158 15878 16168
intro 16169
+ 5448 1
= 16171 133
imp 16172 89
all 16173
imp 16174 89
+ 1163 1
= 16176 5448
imp 16177 89
all 16178
imp 16179 89
+ 5448 8
= 16181 133
spec 16178 8 1577
+ 1163 18
= 16184 5484
+ 10194 1
= 16184 16186
= 16184 1
+ 5 5508
+ 1 16189
+ 640 113
+ 10194 5533
= 1 16192
= 16192 1
+ 15917 5484
+ 15919 15843
= 16196 1
+ 1 5508
+ 5 16198
spec 32 5508 10649
+ 389 5484
+ 5 16201
+ 260 15843
+ 17 16203
= 16204 25
= 16203 1
+ 1 5448
+ 5 1163
= 16208 8
spec 10502 112 10503
refl 16207
law 16211
subst 16209 5448 5508 16210 16212
+ 683 8
+ 5 1835
= 16214 16215
all 16216
spec 34 389 1577
spec 16217 1 16218
spec 5475 112 16219
subst 16206 16207 16198 16213 16220
refl 16202
law 16222
subst 16205 16201 16198 16221 16223
+ 15919 1
+ 17 1728
= 16225 16226
spec 10303 389 10304
spec 16227 5484 16228
subst 16197 16202 16199 16224 16229
subst 16197 16199 16190 16200 16230
+ 15917 113
+ 15919 5533
= 16233 16225
refl 16232
law 16235
subst 16234 113 5484 15491 16236
+ 1 5533
= 16192 16238
refl 16191
law 16240
subst 16239 640 15917 16026 16241
subst 16194 16232 16195 16237 16242
subst 16194 16195 16190 16231 16243
subst 16193 16191 16190 16244 16241
+ 5508 13
+ 127 260
+ 16247 10354
= 16248 1
+ 1 15917
+ 112 16250
+ 5 15919
+ 127 16252
= 16253 1
+ 112 15917
+ 1 16255
+ 127 15919
+ 5 16257
= 16258 8
+ 127 25
= 16260 15829
spec 10789 5 10790
spec 16261 389 16262
refl 16256
law 16264
subst 16259 16255 16189 16263 16265
spec 5517 15917 10797
subst 16254 16256 16190 16266 16267
+ 389 13
+ 112 16269
+ 260 10354
+ 127 16271
= 16272 128
= 16271 1
+ 1 640
+ 5 10194
= 16276 8
refl 16275
law 16278
subst 16277 640 15917 16026 16279
spec 5475 5 16219
subst 16274 16275 16250 16280 16281
refl 16270
law 16283
subst 16273 16269 16250 16282 16284
+ 16247 1
+ 127 1728
= 16286 16287
+ 640 1
= 16289 10786
all 16290
spec 23 112 1577
spec 16291 389 16292
spec 16288 13 16293
subst 16249 16270 16251 16285 16294
subst 16249 16251 16190 16268 16295
+ 5508 8
+ 16247 18
= 16298 16286
refl 16297
law 16300
subst 16299 8 13 10591 16301
+ 1 18
= 16184 16303
refl 16181
law 16305
subst 16304 5448 5508 16210 16306
subst 16188 16297 16246 16302 16307
subst 16188 16246 16190 16296 16308
subst 16188 16190 16191 16245 16309
subst 16187 113 17 15908 16310
subst 16185 640 127 15898 16311
mp 16182 16183 16312
intro 16313
mp 16180 1577 16314
intro 16315
gen 16316
mp 116 1577 16317
intro 16318
dne 16319
mp 16175 1577 16320
intro 16321
gen 16322
mp 131 1577 16323
intro 16324
dne 16325
intro 16326
intro 16327
gen 16328
gen 16329
gen 16330
gen 16331
mp 145 16170 16332
intro 16333
= 5515 17
spec 15384 8 1577
+ 389 18
= 16337 1
= 16337 13
= 1 7842
subst 16340 5533 112 1577 7972
refl 112
law 16342
subst 12132 112 5533 16341 16343
+ 1 15843
+ 7842 5
= 1 16346
= 16346 1
+ 8155 5
= 16349 1
+ 5 2769
spec 32 127 10649
+ 17 640
= 16353 25
spec 5464 1 5465
refl 5516
law 16356
subst 16354 128 2769 16355 16357
+ 8155 1
+ 17 1277
= 16359 16360
spec 10303 127 10304
spec 16361 1 16362
subst 16350 5516 16351 16358 16363
subst 16350 16351 16345 16352 16364
= 16346 13
spec 5464 5 5465
refl 5534
law 16368
subst 16366 5533 15843 16367 16369
subst 16348 15852 16345 16365 16370
subst 16347 5534 16345 16371 16369
+ 127 13
+ 389 10354
= 16374 1
+ 5 7842
= 16376 8
refl 16238
law 16378
subst 16377 5533 15843 16367 16379
spec 5476 1 5477
spec 10788 5 16381
subst 16375 16238 16345 16380 16382
= 16337 1277
refl 5515
law 16385
subst 16384 8 13 10591 16386
subst 16338 16373 16345 16383 16387
subst 16338 16345 5534 16372 16388
subst 16339 5533 112 16344 16389
subst 16338 113 17 15908 16390
mp 16335 16336 16391
intro 16392
mp 15386 1577 16393
intro 16394
gen 16395
mp 116 1577 16396
intro 16397
dne 16398
mp 9866 1577 16399
intro 16400
gen 16401
mp 116 1577 16402
intro 16403
dne 16404
intro 16405
intro 16406
gen 16407
gen 16408
gen 16409
mp 126 16334 16410
intro 16411
= 1586 1
spec 106 0 1577
= 5251 1
subst 16415 5 1 1577 12903
mp 16413 16414 16416
intro 16417
intro 16418
gen 16419
gen 16420
mp 111 16412 16421
intro 16422
= 1573 193
spec 100 51 1577
= 1 6
subst 16426 193 233 1598 15641
subst 1583 233 193 16427 1579
mp 16424 16425 16428
intro 16429
gen 16430
mp 103 16423 16431
intro 16432
spec 95 1 1577
spec 3 1 1577
mp 3 16434 16435
intro 16436
gen 16437
mp 98 16433 16438
intro 16439
= 1584 1
spec 90 0 1577
mp 16441 16442 1590
intro 16443
gen 16444
mp 93 16440 16445
intro 16446
* 69 193
* 5 193
* 17 16449
= 16448 16450
imp 84 16451
all 16452
* 59 0
* 1 0
* 5 16455
= 16454 16456
ind 84
* 69 0
= 16459 1
* 5 0
= 15313 70
= 1 16461
mul0 1
law 16464
refl 16455
law 16466
subst 16463 16455 0 16465 16467
refl 16461
law 16469
subst 16462 0 16455 16468 16470
= 1 15313
mul0 5
law 16473
subst 16472 16461 0 16474 16470
subst 2065 16461 16456 16471 16475
mul0 59
law 16477
subst 16460 0 16456 16476 16478
mp 16457 16458 16479
* 518 6
= 16481 1
+ 82 69
* 518 5
+ 16484 518
= 16485 1
+ 83 69
+ 13548 518
= 16488 1
+ 59 5
* 17 16490
+ 69 17
* 112 16492
= 16493 435
* 17 6
= 1 16495
mulS 5 1
law 16497
refl 16449
law 16499
subst 16496 16449 16490 16498 16500
refl 16491
law 16502
subst 16494 16490 16449 16501 16503
= 1 16493
+ 69 1
* 112 16506
+ 13548 435
= 16507 16508
spec 11216 59 11217
spec 16509 5 16510
subst 16505 16491 16487 16511 16503
subst 16489 16491 16450 16504 16512
= 16485 12684
refl 16483
law 16515
subst 16514 82 83 1577 16516
subst 16486 16487 16450 16513 16517
mulS 69 1
law 16519
subst 16482 16483 16450 16518 16520
intro 16521
gen 16522
mp 16453 16480 16523
gen 16524
gen 16525
mp 87 16447 16526
intro 16527
+ 112 17
* 16529 5
= 16530 1
* 1 18
* 5 16529
= 16533 1
+ 2765 64
+ 1393 1516
= 16536 1
+ 70 64
+ 148 1516
= 16539 15270
spec 66 1 1577
spec 65 5 16541
refl 16538
law 16543
subst 16540 64 59 16542 16544
+ 1 1516
= 16536 16546
spec 65 17 16541
refl 16535
law 16549
subst 16547 2765 70 16548 16550
subst 16537 16538 77 16545 16551
* 5 113
+ 1393 59
= 16553 16554
spec 73 17 10447
spec 16555 5 16556
subst 16534 16535 77 16552 16557
* 16529 1
* 1 16529
= 16559 16560
spec 66 18 1577
spec 16561 1 16562
subst 16531 16532 77 16558 16563
gen 16564
gen 16565
gen 16566
mp 81 16528 16567
intro 16568
* 17 15665
* 17 193
+ 69 16571
= 16570 16572
imp 72 16573
all 16574
* 5 1584
+ 59 16461
= 16576 16577
ind 72
* 17 1586
= 16580 1
= 69 1
+ 59 0
+ 69 0
= 16584 16506
refl 16583
law 16586
subst 16585 0 16461 16475 16587
= 1 16584
add0 59
law 16590
subst 16589 16583 59 16591 16587
subst 16582 16583 16577 16588 16592
= 16580 70
refl 16576
law 16595
subst 16594 1584 1 1590 16596
subst 16581 59 16577 16593 16597
mp 16578 16579 16598
* 112 15678
= 16600 1
* 17 9
s 18
* 112 16603
= 16604 1
+ 68 17
* 112 18
+ 16607 112
= 16608 1
+ 71 17
+ 518 148
+ 16611 112
= 16612 1
+ 70 17
+ 69 16614
+ 148 112
+ 518 16616
= 16617 2367
* 112 6
= 1 16619
mulS 17 1
law 16621
refl 16571
law 16623
subst 16620 16571 16614 16622 16624
refl 16615
law 16626
subst 16618 16614 16571 16625 16627
+ 16611 1
+ 518 15270
= 16629 16630
+ 5126 5
+ 16632 1
+ 5126 8
= 16633 16634
all 16635
spec 23 69 1577
spec 16636 70 16637
spec 16631 17 16638
subst 16613 16615 16572 16628 16639
= 16608 5484
refl 16606
law 16642
subst 16641 68 71 1577 16643
subst 16609 16610 16572 16640 16644
mulS 17 8
law 16646
subst 16605 16606 16572 16645 16647
= 16600 435
addS 5 1
law 16650
refl 16570
law 16652
subst 16649 15665 9 16651 16653
subst 16601 16602 16572 16648 16654
intro 16655
gen 16656
mp 16575 16599 16657
gen 16658
gen 16659
mp 75 16569 16660
intro 16661
= 16449 14408
imp 65 16663
all 16664
= 16455 48
ind 65
= 16461 1
* 0 5
= 1 16669
spec 49 1 1577
refl 48
law 16672
subst 16670 48 0 16671 16673
subst 16668 0 48 16674 16465
mp 16666 16667 16675
= 16495 1
= 16492 1
+ 64 5
* 6 17
= 1 16680
spec 62 1 1577
spec 61 5 16682
refl 14408
law 16684
subst 16681 14408 16679 16683 16685
= 16492 42
refl 16490
law 16688
subst 16687 59 64 1577 16689
subst 16678 16679 14408 16686 16690
subst 16677 16490 14408 16691 16498
intro 16692
gen 16693
mp 16665 16676 16694
gen 16695
mp 67 16662 16696
intro 16697
* 6 193
+ 16449 193
= 16699 16700
imp 61 16701
all 16702
+ 16455 0
= 14532 16704
ind 61
= 14536 1
+ 16461 0
= 1 16708
add0 16455
law 16710
refl 16704
law 16712
subst 16709 16704 16455 16711 16713
subst 2065 16455 16704 16714 16468
subst 16707 0 16704 16715 14540
mp 16705 16706 16716
* 168 6
= 16718 1
+ 13130 168
= 16720 1
+ 60 6
+ 69 5
+ 16723 168
= 16724 1
+ 60 5
s 16726
+ 16723 17
s 16728
= 16729 1
+ 16490 1
s 16731
+ 16492 5
s 16733
= 16734 1
+ 16490 193
+ 16492 6
= 16737 15667
refl 16736
law 16739
subst 16738 16490 16449 16501 16740
= 1 16737
addS 16490 1
law 16743
subst 16742 16736 16732 16744 16740
subst 16735 16736 16700 16741 16745
= 16729 193
+ 16723 1
+ 16506 5
= 16748 16749
+ 610 1
+ 2367 5
= 16751 16752
all 16753
spec 29 59 1577
spec 16754 1 16755
spec 16750 5 16756
refl 16727
law 16758
subst 16747 16726 16731 16757 16759
subst 16730 16732 16700 16746 16760
addS 60 5
law 16762
subst 16725 16727 16700 16761 16763
= 16720 15670
subst 16765 58 60 1577 14660
subst 16721 16722 16700 16764 16766
mulS 6 1
law 16768
subst 16719 14658 16700 16767 16769
intro 16770
gen 16771
mp 16703 16717 16772
gen 16773
mp 63 16698 16774
intro 16775
* 51 193
= 16777 193
imp 56 16778
all 16779
* 51 0
= 16781 0
ind 56
mul0 51
law 16784
mp 16782 16783 16785
* 51 6
= 16787 1
+ 55 51
+ 245 51
= 16790 1
+ 55 0
s 16792
+ 245 0
s 16794
= 16795 1
s 55
= 246 193
refl 16797
law 16799
subst 16798 55 1 1577 16800
= 16795 193
add0 55
law 16803
refl 16793
law 16805
subst 16802 16792 55 16804 16806
subst 16796 16797 193 16801 16807
addS 55 0
law 16809
subst 16791 16793 193 16808 16810
mulS 51 1
law 16812
subst 16788 16789 193 16811 16813
intro 16814
gen 16815
mp 16780 16786 16816
mp 57 16776 16817
intro 16818
+ 16455 1
+ 16461 5
= 16821 1
= 16821 13
refl 16820
law 16824
subst 16823 16455 0 16465 16825
subst 16822 2 1 16435 16826
mulS 1 0
law 16828
subst 3159 16820 1 16827 16829
gen 16830
mp 54 16819 16831
intro 16832
* 0 193
= 16834 0
imp 49 16835
all 16836
* 0 0
= 16838 0
ind 49
mul0 0
law 16841
mp 16839 16840 16842
* 0 6
= 16844 1
+ 48 0
+ 16669 0
= 16847 1
add0 48
law 16849
subst 16848 48 0 1577 16850
mulS 0 1
law 16852
subst 16845 16846 0 16851 16853
intro 16854
gen 16855
mp 16837 16843 16856
mp 50 16833 16857
intro 16858
= 113 25
imp 16860 5941
= 128 8
= 127 5
imp 16862 16863
all 16864
spec 40 17 1577
spec 16865 5 16866
spec 16861 1 16867
= 135 1
= 15726 1
spec 14 5 1578
subst 16870 13 8 16871 1577
subst 16869 42 8 16872 15762
mp 36 16868 16873
intro 16874
gen 16875
gen 16876
gen 16877
mp 47 16859 16878
intro 16879
+ 17 193
= 16881 15665
imp 16882 37
imp 38 16883
all 16884
= 1586 1584
imp 16886 104
ind 38
subst 16415 1584 1 1590 1577
subst 1572 1586 1 16889 15683
intro 16890
mp 16887 16888 16891
= 15721 9
inj 25 8
law 16894
+ 112 6
= 16896 1
subst 16897 15665 9 16651 1577
= 1 16896
addS 17 1
law 16900
refl 16881
law 16902
subst 16899 16881 15721 16901 16903
subst 15724 16881 9 16898 16904
mp 16893 16895 16905
mp 36 1577 16906
intro 16907
intro 16908
gen 16909
mp 16885 16892 16910
gen 16911
gen 16912
mp 41 16880 16913
intro 16914
+ 112 18
= 16916 1
+ 16529 5
= 16918 1
+ 10354 1
+ 17 112
+ 16921 1
= 16922 11067
spec 10303 17 10304
spec 16923 1 16924
= 16918 13
spec 5485 5 5486
refl 19
law 16928
subst 16926 18 10354 16927 16929
subst 16919 16920 31 16925 16930
= 1 16918
+ 16529 1
= 16933 11066
spec 5536 5 5537
spec 16934 1 16935
subst 16932 19 20 16936 16929
subst 16917 19 31 16931 16937
gen 16938
gen 16939
gen 16940
mp 35 16915 16941
intro 16942
+ 17 13
+ 135 17
= 1 16945
spec 5536 1 5537
spec 10302 5 16947
refl 26
law 16949
subst 16946 26 16944 16948 16950
= 16916 113
refl 20
law 16953
subst 16952 8 13 10591 16954
subst 16917 16944 26 16951 16955
subst 16919 20 26 16956 16936
gen 16957
gen 16958
gen 16959
mp 30 16943 16960
intro 16961
+ 18 193
+ 17 15665
= 16963 16964
imp 21 16965
all 16966
+ 8 0
+ 5 1584
= 16968 16969
ind 21
+ 18 0
= 16972 1
= 18 25
= 1 1586
refl 1584
law 16976
subst 16975 1584 1 1590 16977
refl 8
law 16979
subst 16974 1 1584 16978 16980
add0 8
law 16982
subst 16973 8 16969 16981 16983
mp 16970 16971 16984
+ 16529 6
= 16986 1
s 19
s 16918
= 16989 1
s 20
s 16916
= 16992 1
+ 17 9
+ 112 16603
= 16995 113
= 1 15678
subst 16997 15665 9 16651 15694
refl 16994
law 16999
subst 16996 9 15665 16998 17000
= 1 16995
addS 17 8
law 17003
subst 17002 16994 16991 17004 17000
subst 16993 16994 16964 17001 17005
= 16989 193
refl 16988
law 17008
subst 17007 19 20 1577 17009
subst 16990 16991 16964 17006 17010
addS 18 1
law 17012
subst 16987 16988 16964 17011 17013
intro 17014
gen 17015
mp 16967 16985 17016
gen 17017
gen 17018
mp 24 16962 17019
intro 17020
= 15665 12874
imp 14 17022
all 17023
= 1584 2
ind 14
+ 0 5
= 1 17027
refl 2
law 17029
subst 17028 2 1 16435 17030
subst 16413 1 2 17031 1590
mp 17025 17026 17032
= 16603 1
s 13
= 1 12877
spec 11 1 1577
spec 10 5 17037
subst 17036 12874 17035 17038 12924
= 16603 193
refl 9
law 17041
subst 17040 8 13 1577 17042
subst 17034 17035 12874 17039 17043
subst 15679 9 12874 17044 16651
intro 17045
gen 17046
mp 17024 17033 17047
gen 17048
mp 16 17021 17049
intro 17050
+ 6 193
s 15665
= 17052 17053
imp 10 17054
all 17055
+ 193 0
= 17057 1585
ind 10
+ 6 0
= 17060 1
subst 15619 1 1584 16978 15641
add0 193
law 17063
subst 17061 193 1585 17062 17064
mp 17058 17059 17065
+ 168 6
= 17067 1
s 7
s 12880
= 17070 1
s 9
s 16603
= 17073 193
refl 17072
law 17075
subst 17074 9 15665 16998 17076
= 17070 193
refl 17069
law 17079
subst 17078 7 9 1577 17080
subst 17071 17072 17053 17077 17081
addS 6 1
law 17083
subst 17068 17069 17053 17082 17084
intro 17085
gen 17086
mp 17056 17066 17087
gen 17088
mp 12 17051 17089
intro 17090
+ 0 193
= 17092 193
imp 3 17093
all 17094
+ 0 0
= 17096 0
ind 3
add0 0
law 17099
mp 17097 17098 17100
+ 0 6
= 17102 1
s 2
s 17027
= 17105 193
refl 17104
law 17107
subst 17106 2 1 1577 17108
addS 0 1
law 17110
subst 17103 17104 193 17109 17111
intro 17112
gen 17113
mp 17095 17101 17114
mp 4 17091 17115"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((n1 * n0) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 * n0)) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (n1 * n0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n1 * n0)) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (n3 + (Nat.succ 0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((n1 * n0) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 * n0))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (n1 * n0))) ∧ (∃ n5 : Nat, (((Nat.succ (n1 * n0)) + n5) = (n4 * n0)))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → (n2 = (n3 + (Nat.succ 0))))))))))) :=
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
