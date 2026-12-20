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
  peanis_table% "v n2
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
= 4 3
imp 12 10
s 4
+ 14 1
= 15 0
imp 16 6
all 17
imp 18 6
+ 4 1
= 20 4
imp 21 6
all 22
imp 23 6
v n1
* 4 25
s 26
= 15 27
imp 28 6
all 29
imp 30 6
* 1 27
+ 32 4
= 0 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
s 0
+ 41 1
v n6
= 42 43
imp 44 6
all 45
imp 46 6
s 25
+ 48 1
v n3
* 41 50
s 51
= 49 52
imp 53 6
all 54
imp 55 6
v n4
* 1 52
+ 58 25
= 57 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 56 64
imp 65 6
v n7
* 25 67
s 68
+ 69 1
s 41
* 71 50
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 1 73
+ 78 68
= 57 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 66 86
imp 47 87
all 88
all 89
s 50
+ 91 1
s 57
* 93 25
s 94
= 92 95
imp 96 6
all 97
imp 98 6
* 1 95
+ 100 50
= 0 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 90 109
imp 110 6
imp 111 6
imp 40 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
+ 25 1
= 121 4
imp 122 6
all 123
imp 124 6
* 25 50
= 15 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 132 6
imp 133 6
imp 120 134
imp 135 6
imp 136 6
all 137
imp 138 6
imp 24 139
imp 19 140
imp 141 6
imp 13 142
imp 143 6
imp 144 6
imp 11 145
imp 146 6
imp 147 10
all 148
all 149"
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
imp 1377 1379
imp 191 1379
imp 388 912
all 1477
all 1478
imp 1479 1006
imp 1480 89
imp 1481 89
imp 259 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
= 169 1393
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 204 1495
imp 1496 89
imp 1497 89
imp 1490 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 369 1503
imp 1384 1504
imp 1505 89
imp 1476 1506
imp 1507 89
imp 1508 89
imp 1475 1509
imp 1510 89
imp 219 1511
all 1512
all 1513
imp 1377 89
hyp
= 51 0
imp 1517 1379
= 233 51
imp 1519 89
all 1520
imp 1521 89
= 8 51
imp 1523 89
all 1524
imp 1525 89
= 228 1393
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1526 1531
imp 1532 89
imp 1533 89
imp 1490 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1522 1539
imp 1384 1540
imp 1541 89
imp 1518 1542
imp 1543 89
imp 1544 89
imp 1475 1545
imp 1546 89
imp 1517 191
imp 926 1534
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1522 1553
imp 1384 1554
imp 1555 89
imp 1548 1556
imp 1557 89
imp 1558 89
imp 1378 1559
imp 1560 89
imp 241 243
imp 1517 243
= 228 338
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1526 1568
imp 1569 89
imp 1570 89
imp 1079 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1522 1576
imp 232 1577
imp 1578 89
imp 1563 1579
imp 1580 89
imp 1581 89
imp 1562 1582
imp 1583 89
imp 333 1571
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1522 1589
imp 232 1590
imp 1591 89
imp 1548 1592
imp 1593 89
imp 1594 89
imp 242 1595
imp 1596 89
imp 1597 104
imp 1584 1598
= 228 390
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1526 1604
imp 1605 89
imp 1606 89
imp 1246 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1522 1612
imp 1432 1613
imp 1614 89
imp 1563 1615
imp 1616 89
imp 1617 89
imp 1427 1618
imp 1619 89
imp 1151 1607
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1522 1625
imp 1432 1626
imp 1627 89
imp 1548 1628
imp 1629 89
imp 1630 89
imp 1454 1631
imp 1632 89
imp 1633 104
imp 1620 1634
all 1635
imp 1281 243
imp 1049 1302
all 1638
all 1639
imp 1640 1068
imp 1641 89
imp 1642 89
imp 259 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
= 722 975
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 533 1656
imp 1657 89
imp 1658 89
imp 1651 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 658 1664
imp 1276 1665
imp 1666 89
imp 1428 1667
imp 1668 89
imp 1669 89
imp 1637 1670
imp 1671 89
imp 1281 191
imp 264 1302
all 1674
all 1675
imp 1676 322
imp 1677 89
imp 1678 89
imp 259 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 1659
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 658 1692
imp 1276 1693
imp 1694 89
imp 1455 1695
imp 1696 89
imp 1697 89
imp 1673 1698
imp 1699 89
imp 1700 104
imp 1672 1701
all 1702
all 1703
spec 1473 5 1516
spec 1704 51 1705
spec 1636 1 1706
spec 1599 0 1707
mp 1561 1708 1516
imp 241 1379
imp 388 300
all 1711
all 1712
imp 1713 1006
imp 1714 89
imp 1715 89
imp 259 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
= 169 338
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 204 1729
imp 1730 89
imp 1731 89
imp 1724 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 369 1737
imp 232 1738
imp 1739 89
imp 1476 1740
imp 1741 89
imp 1742 89
imp 1710 1743
imp 1744 89
imp 588 1745
spec 1513 5 1516
spec 1746 51 1747
imp 458 588
spec 221 5 1516
spec 1749 51 1750
mp 1515 1751 1516
mp 1384 1748 1752
mp 1547 1709 1753
mp 191 1516 1754
intro 1755
imp 1597 191
imp 241 1757
= 305 390
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 337 1763
imp 1764 89
imp 1765 89
imp 1151 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 237 1771
imp 1432 1772
imp 1773 89
imp 244 1774
imp 1775 89
imp 1776 89
imp 1454 1777
imp 1778 89
imp 1779 191
imp 1426 1780
all 1781
spec 1421 5 1516
spec 1782 51 1783
spec 1758 1 1784
mp 1377 1785 1516
mp 1561 1786 1516
mp 191 1516 1787
intro 1788
mp 1515 1756 1789
intro 1790
dne 1791
intro 1792
gen 1793
gen 1794
intro 1795
refl 0
law 1797
intro 1798
mp 1475 1516 1799
mp 1476 1516 1799
imp 993 409
imp 1802 89
imp 1803 89
imp 259 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
* 51 17
= 7 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 369 1818
imp 1819 89
imp 1820 89
imp 1812 1821
imp 1822 89
spec 1501 51 1516
spec 420 5 1516
mp 1812 1516 1825
mp 369 1516 1516
= 1 1813
spec 56 5 1516
refl 245
law 1830
subst 1828 245 5 1829 1831
subst 186 5 245 1832 1516
mp 1817 1827 1833
intro 1834
mp 1820 1826 1835
intro 1836
mp 1823 1824 1837
intro 1838
intro 1839
intro 1840
mp 1505 1801 1841
intro 1842
mp 1508 1800 1843
intro 1844
intro 1845
gen 1846
gen 1847
mp 1514 1796 1848
intro 1849
imp 1426 89
imp 1282 89
= 17 1
imp 337 1853
imp 121 1854
spec 214 5 1516
spec 1855 1 1856
imp 219 89
spec 225 1 1516
spec 224 5 1859
imp 1284 191
imp 1687 1342
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 529 1866
imp 1276 1867
imp 1868 89
imp 1861 1869
imp 1870 89
imp 1871 89
imp 1673 1872
imp 1873 89
imp 1874 1866
imp 529 1875
imp 1276 1876
= 228 260
imp 1878 89
all 1879
imp 1880 89
+ 260 1
= 1882 51
imp 1883 89
all 1884
imp 1885 89
imp 1886 191
v n11
* 5 1888
s 1889
+ 1890 1
= 1891 286
imp 1892 89
all 1893
imp 1894 89
+ 291 1889
= 127 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1895 1901
imp 1902 89
imp 279 1903
imp 264 1904
all 1905
all 1906
imp 1907 322
imp 1908 89
imp 1909 89
imp 259 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
= 305 897
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 337 1923
imp 1924 89
imp 1925 89
imp 1918 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 237 1931
imp 1881 1932
imp 1933 89
imp 244 1934
imp 1935 89
imp 1936 89
imp 1887 1937
imp 1938 89
imp 1939 1931
imp 237 1940
imp 1881 1941
all 1942
spec 364 112 1516
spec 1943 17 1944
spec 1877 5 1945
mp 1432 1946 1516
mp 658 1947 1516
mp 1453 1948 1516
= 722 127
imp 1950 89
all 1951
imp 1952 89
spec 181 112 1516
= 1334 17
imp 1955 89
all 1956
imp 1957 89
= 1334 5
imp 1959 89
all 1960
imp 1961 89
imp 108 1962
imp 1958 1963
+ 927 1
= 1965 17
imp 1966 89
all 1967
imp 1968 89
= 1965 5
imp 1970 89
all 1971
imp 1972 89
imp 108 1973
imp 1969 1974
all 1975
spec 125 304 1516
spec 1976 1 1977
spec 1964 112 1978
imp 1284 243
imp 1651 1342
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 529 1985
imp 1276 1986
imp 1987 89
imp 1980 1988
imp 1989 89
imp 1990 89
imp 1637 1991
imp 1992 89
imp 1886 1282
= 127 0
imp 1995 1282
imp 1202 1904
all 1997
all 1998
imp 1999 1318
imp 2000 89
imp 2001 89
imp 259 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
= 8 260
imp 2011 89
all 2012
imp 2013 89
= 1965 897
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2014 2019
imp 2020 89
imp 2021 89
imp 2010 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1263 2027
imp 1881 2028
imp 2029 89
imp 1996 2030
imp 2031 89
imp 2032 89
imp 1994 2033
imp 2034 89
= 305 127
imp 2036 89
all 2037
imp 2038 89
imp 1329 1962
imp 2039 2040
imp 2035 2041
imp 1263 2042
imp 1881 2043
= 228 683
imp 2045 89
all 2046
imp 2047 89
= 233 260
imp 2049 89
all 2050
imp 2051 89
+ 683 1
= 2053 51
imp 2054 89
all 2055
imp 2056 89
imp 2057 1284
= 389 0
imp 2059 1284
= 169 862
imp 2061 89
all 2062
imp 2063 89
v n12
* 5 2065
s 2066
+ 2067 1
= 2068 286
imp 2069 89
all 2070
imp 2071 89
+ 291 2066
= 127 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2072 2078
imp 2079 89
imp 279 2080
imp 2064 2081
all 2082
all 2083
s 683
* 2085 5
s 2086
= 305 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 112
= 17 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
imp 2100 89
imp 2084 2101
imp 2102 89
imp 2103 89
imp 259 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
= 8 683
imp 2113 89
all 2114
imp 2115 89
+ 2085 1
= 2117 281
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2116 2122
imp 2123 89
imp 2124 89
imp 2112 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2052 2130
imp 2048 2131
imp 2132 89
imp 2060 2133
imp 2134 89
imp 2135 89
imp 2058 2136
imp 2137 89
= 722 17
imp 2139 89
all 2140
imp 2141 89
imp 1918 1973
imp 2142 2143
imp 2138 2144
imp 2052 2145
imp 2048 2146
all 2147
= 228 280
imp 2149 89
all 2150
imp 2151 89
= 233 683
imp 2153 89
all 2154
imp 2155 89
+ 280 1
= 2157 51
imp 2158 89
all 2159
imp 2160 89
imp 2161 1282
= 260 0
imp 2163 1282
v n13
* 5 2165
s 2166
+ 2167 1
= 2168 286
imp 2169 89
all 2170
imp 2171 89
+ 291 2166
= 127 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2172 2178
imp 2179 89
imp 279 2180
imp 1202 2181
all 2182
all 2183
imp 2184 1318
imp 2185 89
imp 2186 89
imp 259 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 8 280
imp 2196 89
all 2197
imp 2198 89
s 280
+ 2200 1
= 2201 1122
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2199 2206
imp 2207 89
imp 2208 89
imp 2195 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2156 2214
imp 2152 2215
imp 2216 89
imp 2164 2217
imp 2218 89
imp 2219 89
imp 2162 2220
imp 2221 89
imp 264 2081
all 2223
all 2224
imp 2225 322
imp 2226 89
imp 2227 89
imp 259 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
= 2117 5
imp 2237 89
all 2238
imp 2239 89
imp 2236 2240
imp 1359 2241
imp 2222 2242
imp 2156 2243
imp 2152 2244
all 2245
all 2246
= 228 862
imp 2248 89
all 2249
imp 2250 89
+ 862 1
= 2252 51
imp 2253 89
all 2254
imp 2255 89
imp 2256 1282
v n14
* 5 2258
s 2259
+ 2260 1
= 2261 286
imp 2262 89
all 2263
imp 2264 89
+ 291 2259
= 127 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2265 2271
imp 2272 89
imp 279 2273
imp 1202 2274
all 2275
all 2276
imp 2277 1318
imp 2278 89
imp 2279 89
imp 259 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
= 1334 1287
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 1333 2293
imp 2294 89
imp 2295 89
imp 2288 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 529 2301
imp 2251 2302
imp 2303 89
imp 1285 2304
imp 2305 89
imp 2306 89
imp 2257 2307
imp 2308 89
imp 264 2181
all 2310
all 2311
imp 2312 322
imp 2313 89
imp 2314 89
imp 259 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 1363
imp 1359 2324
imp 2309 2325
imp 529 2326
imp 2251 2327
all 2328
all 2329
all 2330
spec 1372 127 1516
spec 2331 112 2332
spec 2247 5 2333
spec 2148 17 2334
spec 2044 1 2335
mp 1276 2336 1516
mp 529 2337 1516
mp 1993 2338 1516
mp 879 2339 1516
mp 1246 2340 1516
mp 1363 1979 2341
mp 533 2342 1516
mp 1953 1954 2343
intro 2344
mp 1436 1516 1516
intro 2346
intro 2347
mp 1438 1516 2348
intro 2349
dne 2350
mp 1436 2345 2351
intro 2352
mp 533 1516 1516
intro 2354
intro 2355
mp 1438 1516 2356
intro 2357
dne 2358
mp 533 2353 2359
intro 2360
mp 1439 1516 1516
intro 2362
intro 2363
mp 1441 1516 2364
intro 2365
dne 2366
mp 1439 2361 2367
intro 2368
mp 1246 1516 1516
intro 2370
intro 2371
mp 1441 1516 2372
intro 2373
dne 2374
mp 1246 2369 2375
intro 2376
mp 1442 2377 1516
mp 89 1516 2378
intro 2379
gen 2380
mp 1444 1949 2381
intro 2382
dne 2383
intro 2384
mp 1858 1860 2385
mp 108 1857 2386
= 305 5
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2392 337
spec 225 5 1516
spec 2393 1 2394
spec 1877 1 1945
mp 1432 2396 1516
mp 658 2397 1516
mp 1468 2398 1516
imp 1886 1284
imp 1995 1284
imp 2064 1904
all 2402
all 2403
imp 2404 2101
imp 2405 89
imp 2406 89
imp 259 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 2022
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 1263 2420
imp 1881 2421
imp 2422 89
imp 2401 2423
imp 2424 89
imp 2425 89
imp 2400 2426
imp 2427 89
= 722 112
imp 2429 89
all 2430
imp 2431 89
imp 1651 1962
imp 2432 2433
imp 2428 2434
imp 1263 2435
imp 1881 2436
imp 2057 1995
imp 2059 1995
= 169 1286
imp 2440 89
all 2441
imp 2442 89
imp 2443 2081
all 2444
all 2445
* 2200 5
s 2447
= 305 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 112
= 17 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
imp 2461 89
imp 2446 2462
imp 2463 89
imp 2464 89
imp 259 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 2125
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2052 2478
imp 2048 2479
imp 2480 89
imp 2439 2481
imp 2482 89
imp 2483 89
imp 2438 2484
imp 2485 89
imp 1958 2143
imp 2486 2487
imp 2052 2488
imp 2048 2489
all 2490
spec 2247 17 2333
spec 2491 5 2492
spec 2437 1 2493
mp 1276 2494 1516
mp 529 2495 1516
mp 1355 2496 1516
mp 1359 2497 1516
mp 1151 2498 1516
mp 1363 1979 2499
mp 533 2500 1516
mp 1953 1954 2501
intro 2502
mp 1436 2503 2351
intro 2504
mp 533 2505 2359
intro 2506
mp 1456 1516 2364
intro 2508
dne 2509
mp 1439 2507 2510
intro 2511
mp 1151 1516 1516
intro 2513
intro 2514
mp 1456 1516 2515
intro 2516
dne 2517
mp 1151 2512 2518
intro 2519
mp 1457 2520 1516
mp 89 1516 2521
intro 2522
gen 2523
mp 1459 2399 2524
intro 2525
dne 2526
intro 2527
mp 223 2395 2528
mp 204 2387 2529
intro 2530
= 0 17
imp 2532 89
= 2 112
imp 2534 89
all 2535
imp 2536 89
= 0 1
imp 2538 89
imp 2539 369
imp 97 2540
spec 210 0 1516
spec 2541 17 2542
spec 97 17 1516
mp 2537 2543 2544
subst 191 0 17 1516 1798
mp 1282 1516 2546
intro 2547
mp 2533 2545 2548
mp 658 2531 2549
intro 2550
= 1277 5
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
= 7 389
imp 2557 89
all 2558
imp 2559 89
imp 2556 2560
spec 221 112 1516
spec 2561 51 2562
mp 1851 2563 1516
mp 1432 2551 2564
mp 104 1516 2565
intro 2566
= 1 5
= 233 390
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 1392 2573
imp 2574 89
imp 2575 89
imp 1151 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 1388 2581
imp 1432 2582
imp 2583 89
imp 1380 2584
imp 2585 89
imp 2586 89
imp 1454 2587
imp 2588 89
= 233 975
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 1392 2594
imp 2595 89
imp 2596 89
imp 1687 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 1388 2602
imp 1276 2603
imp 2604 89
imp 1380 2605
imp 2606 89
imp 2607 89
imp 1673 2608
imp 2609 89
imp 2610 191
spec 1416 112 1516
spec 2611 1 2612
imp 191 243
= 169 975
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 204 2619
imp 2620 89
imp 2621 89
imp 1651 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 369 2627
imp 1276 2628
imp 2629 89
imp 2614 2630
imp 2631 89
imp 2632 89
imp 1637 2633
imp 2634 89
subst 2635 17 0 1516 1516
mp 2589 2613 2636
refl 1
law 2638
subst 2568 1 0 2637 2639
imp 1379 243
imp 1246 2576
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 1388 2646
imp 1432 2647
imp 2648 89
imp 2641 2649
imp 2650 89
imp 2651 89
imp 1427 2652
imp 2653 89
spec 2611 5 2612
imp 191 1282
imp 1329 2622
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 369 2661
imp 1276 2662
imp 2663 89
imp 2656 2664
imp 2665 89
imp 2666 89
imp 1283 2667
imp 2668 89
subst 2669 17 0 1516 1516
mp 2654 2655 2670
subst 1853 0 1 2640 2671
mp 104 1516 2672
intro 2673
mp 1852 2567 2674
intro 2675
dne 2676
mp 104 1516 2677
intro 2678
imp 1874 191
imp 1281 2680
imp 1939 191
imp 1886 2682
all 2683
spec 1421 112 1516
spec 2684 17 2685
spec 2681 1 2686
mp 1426 2687 1516
mp 1468 2688 1516
subst 2568 1 0 2689 2639
spec 2681 5 2686
mp 1426 2691 1516
mp 1453 2692 1516
subst 1853 0 1 2690 2693
mp 104 1516 2694
intro 2695
mp 1851 2679 2696
intro 2697
dne 2698
intro 2699
intro 2700
gen 2701
gen 2702
gen 2703
gen 2704
mp 1474 1850 2705
intro 2706
mp 242 1516 1516
intro 2708
intro 2709
mp 358 1516 2710
intro 2711
dne 2712
mp 241 2713 1516
intro 2714
intro 2715
gen 2716
gen 2717
gen 2718
mp 1422 2707 2719
intro 2720
mp 1411 1516 1516
intro 2722
intro 2723
mp 1413 1516 2724
intro 2725
dne 2726
mp 1380 1516 1516
intro 2728
intro 2729
mp 1410 2727 2730
intro 2731
dne 2732
mp 1379 2733 1798
intro 2734
gen 2735
gen 2736
mp 1417 2721 2737
intro 2738
imp 1995 191
imp 1918 2022
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 1263 2745
imp 1881 2746
imp 2747 89
imp 2740 2748
imp 2749 89
imp 2750 89
imp 1887 2751
imp 2752 89
imp 2753 2745
imp 1263 2754
imp 1881 2755
imp 2057 191
= 305 281
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 337 2762
imp 2763 89
imp 2764 89
imp 2236 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 237 2770
imp 2048 2771
imp 2772 89
imp 244 2773
imp 2774 89
imp 2775 89
imp 2757 2776
imp 2777 89
imp 2778 2770
imp 237 2779
imp 2048 2780
all 2781
spec 364 127 1516
spec 2782 112 2783
spec 2756 17 2784
mp 1276 2785 1516
mp 529 2786 1516
mp 1355 2787 1516
+ 975 1
= 2789 17
imp 2790 89
all 2791
imp 2792 89
* 17 683
= 1965 2794
imp 2795 89
all 2796
imp 2797 89
+ 2794 1
= 2799 5
imp 2800 89
all 2801
imp 2802 89
imp 2803 1973
imp 2798 2804
= 2117 17
imp 2806 89
all 2807
imp 2808 89
imp 108 2240
imp 2809 2810
all 2811
* 1 389
spec 125 306 1516
spec 2812 2813 2814
spec 2805 5 2815
mp 1338 2816 1516
imp 1640 1104
imp 2818 89
imp 2819 89
imp 259 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
= 169 2200
imp 2829 89
all 2830
imp 2831 89
imp 2832 1302
all 2833
all 2834
* 112 280
s 2836
+ 2837 1
s 927
* 2839 5
s 2840
= 2838 2841
imp 2842 89
all 2843
imp 2844 89
* 1 2841
+ 2846 2836
= 17 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2845 2852
imp 2853 89
imp 2854 89
imp 2835 2855
imp 2856 89
imp 2857 89
imp 259 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
= 1334 127
imp 2867 89
all 2868
imp 2869 89
s 862
= 169 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 1904
all 2876
all 2877
* 127 862
s 2879
+ 2880 1
s 2085
* 2882 5
s 2883
= 2881 2884
imp 2885 89
all 2886
imp 2887 89
* 1 2884
+ 2889 2879
= 17 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2888 2895
imp 2896 89
imp 2897 89
imp 2878 2898
imp 2899 89
imp 2900 89
imp 259 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2010 2803
imp 2909 2910
imp 2870 2911
imp 2156 2912
= 233 280
imp 2914 89
all 2915
imp 2916 89
= 1965 389
imp 2918 89
all 2919
imp 2920 89
s 1286
= 169 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 2081
all 2927
all 2928
s 2200
* 2930 5
s 2931
= 722 2932
imp 2933 89
all 2934
imp 2935 89
* 1 2932
+ 2937 127
= 17 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2936 2943
imp 2944 89
imp 2945 89
imp 2929 2946
imp 2947 89
imp 2948 89
imp 259 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2112 108
imp 2957 2958
imp 2921 2959
imp 2917 2960
all 2961
= 233 862
imp 2963 89
all 2964
imp 2965 89
= 2117 112
imp 2967 89
all 2968
imp 2969 89
s 1888
= 169 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 2181
all 2976
all 2977
s 2871
* 2979 5
s 2980
= 722 2981
imp 2982 89
all 2983
imp 2984 89
* 1 2981
+ 2986 127
= 17 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2985 2992
imp 2993 89
imp 2994 89
imp 2978 2995
imp 2996 89
imp 2997 89
imp 259 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 1049 2181
all 3007
all 3008
imp 3009 1068
imp 3010 89
imp 3011 89
imp 259 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 108
imp 3006 3021
imp 2970 3022
imp 2966 3023
all 3024
all 3025
= 233 1286
imp 3027 89
all 3028
imp 3029 89
imp 2277 1221
imp 3031 89
imp 3032 89
imp 259 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 1049 2274
all 3042
all 3043
imp 3044 1068
imp 3045 89
imp 3046 89
imp 259 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 108
imp 3041 3056
imp 132 3057
imp 3030 3058
all 3059
all 3060
all 3061
spec 1271 389 1516
spec 3062 304 3063
spec 3026 17 3064
spec 2962 2813 3065
spec 2913 5 3066
= 233 227
imp 3068 89
all 3069
imp 3070 89
= 228 5
imp 3072 89
all 3073
imp 3074 89
imp 3075 369
imp 3071 3076
imp 108 369
imp 237 3078
all 3079
spec 125 51 1516
spec 3080 227 3081
spec 3077 389 3082
spec 102 51 1516
mp 3071 3083 3084
mp 1881 3085 1516
mp 2052 3067 3086
mp 2432 3087 1516
* 112 862
s 3089
+ 3090 1
= 3091 2884
imp 3092 89
all 3093
imp 3094 89
+ 2889 3089
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 89
imp 2878 3104
imp 3105 89
imp 3106 89
imp 259 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 2415 3115
imp 931 2081
all 3117
all 3118
* 112 1286
s 3120
+ 3121 1
= 3122 940
imp 3123 89
all 3124
imp 3125 89
+ 945 3120
= 17 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3126 3132
imp 3133 89
imp 3134 89
imp 3119 3135
imp 3136 89
imp 3137 89
imp 259 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 2236 3146
all 3147
spec 968 389 1516
spec 3148 112 3149
spec 3116 1 3150
mp 1329 3151 1516
mp 2866 3088 3152
mp 2828 3153 1516
mp 2793 2817 3154
intro 3155
mp 1338 1516 1516
intro 3157
intro 3158
mp 1340 1516 3159
intro 3160
dne 3161
mp 1338 3156 3162
intro 3163
mp 1333 1516 1516
intro 3165
intro 3166
mp 1340 1516 3167
intro 3168
dne 3169
mp 1333 3164 3170
intro 3171
mp 1341 1516 1516
intro 3173
intro 3174
mp 1343 1516 3175
intro 3176
dne 3177
mp 1341 3172 3178
intro 3179
mp 1329 1516 1516
intro 3181
intro 3182
mp 1343 1516 3183
intro 3184
dne 3185
mp 1329 3180 3186
intro 3187
mp 1344 3188 1516
mp 1958 1516 3189
intro 3190
gen 3191
mp 1346 2788 3192
intro 3193
dne 3194
intro 3195
intro 3196
intro 3197
intro 3198
intro 3199
gen 3200
gen 3201
gen 3202
gen 3203
gen 3204
mp 1373 2739 3205
intro 3206
= 435 5
imp 3208 89
all 3209
imp 3210 89
imp 192 121
imp 3211 3212
spec 383 5 1516
spec 3213 1 3214
= 1277 127
imp 3216 89
all 3217
imp 3218 89
imp 2064 1302
all 3220
all 3221
= 1334 2087
imp 3223 89
all 3224
imp 3225 89
+ 2092 389
= 17 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3226 3232
imp 3233 89
imp 3234 89
imp 3222 3235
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
imp 1329 3211
imp 3246 3247
imp 3219 3248
= 1882 389
imp 3250 89
all 3251
imp 3252 89
imp 2443 1904
all 3254
all 3255
= 722 2448
imp 3257 89
all 3258
imp 3259 89
+ 2453 127
= 17 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3260 3266
imp 3267 89
imp 3268 89
imp 3256 3269
imp 3270 89
imp 3271 89
imp 259 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 2415 380
imp 3280 3281
imp 3253 3282
all 3283
= 2053 112
imp 3285 89
all 3286
imp 3287 89
= 169 1888
imp 3289 89
all 3290
imp 3291 89
imp 3292 2081
all 3293
all 3294
* 2871 5
s 3296
= 722 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 127
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 89
imp 3295 3311
imp 3312 89
imp 3313 89
imp 259 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 1049 2081
all 3323
all 3324
imp 3325 1068
imp 3326 89
imp 3327 89
imp 259 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 380
imp 3322 3337
imp 3288 3338
all 3339
all 3340
imp 2184 1221
imp 3342 89
imp 3343 89
imp 259 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3020 380
imp 3352 3353
imp 132 3354
all 3355
all 3356
all 3357
spec 1253 127 1516
spec 3358 112 3359
spec 3341 17 3360
spec 3284 5 3361
spec 3249 1 3362
mp 132 3363 1516
mp 1232 3364 1516
mp 1246 3365 1516
mp 380 3215 3366
imp 369 2539
spec 189 0 1516
spec 3368 1 3369
imp 1329 369
imp 1918 369
all 3372
spec 1258 127 1516
mp 1263 3374 1516
spec 3373 17 3375
spec 3371 1 3376
mp 1246 3377 1516
mp 369 3370 3378
subst 2568 1 0 1516 2639
mp 2538 3379 3380
intro 3381
mp 192 3367 3382
intro 3383
intro 3384
intro 3385
intro 3386
gen 3387
gen 3388
gen 3389
gen 3390
gen 3391
mp 1272 3207 3392
intro 3393
imp 1045 369
all 3395
imp 1256 3396
all 3397
imp 1017 369
all 3399
ind 1256
imp 1490 1018
spec 1020 5 1516
spec 3402 1 3403
mp 1017 3404 1516
subst 2568 1 51 3405 2639
spec 92 51 1516
subst 369 51 1 3406 3407
intro 3408
gen 3409
mp 3400 3401 3410
= 169 2085
imp 3412 89
all 3413
imp 3414 89
imp 3415 300
all 3416
all 3417
s 723
* 3419 5
s 3420
= 305 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 112
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
imp 3434 89
imp 3418 3435
imp 3436 89
imp 3437 89
imp 259 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 1205 1318
imp 3447 89
imp 3448 89
imp 259 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
* 1 127
= 5 3458
imp 3459 89
imp 3457 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3446 3465
imp 931 1137
all 3467
all 3468
imp 3469 1034
imp 3470 89
imp 3471 89
imp 259 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
= 5 2813
imp 3481 89
imp 1651 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3480 3487
all 3488
spec 1090 17 1516
spec 3489 5 3490
spec 3466 1 3491
mp 1045 3492 1516
= 1 17
mp 1081 1516 1516
intro 3495
intro 3496
mp 1083 1516 3497
intro 3498
dne 3499
refl 5
law 3501
subst 3494 5 1080 3500 3502
spec 433 1 1516
spec 432 112 3504
imp 3457 369
spec 3506 1 1516
mp 1079 1516 1516
intro 3508
intro 3509
mp 1083 1516 3510
intro 3511
dne 3512
mp 1079 3507 3513
mp 369 3505 3514
mp 529 3515 1516
subst 369 1080 5 3503 3516
mp 237 1516 3517
intro 3518
gen 3519
mp 1086 3493 3520
intro 3521
dne 3522
intro 3523
gen 3524
intro 3525
gen 3526
mp 3398 3411 3527
intro 3528
gen 3529
mp 1259 3394 3530
intro 3531
imp 1918 89
all 3533
imp 2236 89
all 3535
imp 3536 89
spec 973 389 1516
spec 3537 1 3538
* 127 1
= 3540 112
imp 3541 89
all 3542
imp 3543 89
* 389 1
= 3545 5
imp 3546 89
all 3547
imp 3548 89
imp 2404 3235
imp 3550 89
imp 3551 89
imp 259 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
* 260 112
s 3561
+ 3562 1
= 3563 2087
imp 3564 89
all 3565
imp 3566 89
+ 2092 3561
= 17 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3567 3573
imp 3574 89
imp 3575 89
imp 2404 3576
imp 3577 89
imp 3578 89
imp 259 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
* 683 127
s 3588
+ 3589 1
= 3590 2448
imp 3591 89
all 3592
imp 3593 89
+ 2453 3588
= 17 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3594 3600
imp 3601 89
imp 3602 89
imp 2446 3603
imp 3604 89
imp 3605 89
imp 259 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
* 127 5
= 3615 1
imp 2473 3616
imp 3614 3617
imp 3292 2181
all 3619
all 3620
imp 3621 3311
imp 3622 89
imp 3623 89
imp 259 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
= 305 3297
imp 3633 89
all 3634
imp 3635 89
+ 3302 112
= 17 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3636 3642
imp 3643 89
imp 3644 89
imp 3621 3645
imp 3646 89
imp 3647 89
imp 259 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 104
imp 3632 3657
all 3658
imp 3044 1104
imp 3660 89
imp 3661 89
imp 259 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3055 104
imp 3670 3671
all 3672
all 3673
spec 1120 260 1516
spec 3674 127 3675
spec 3659 435 3676
spec 3618 17 3677
imp 676 2081
all 3679
all 3680
* 304 5
s 3682
= 3590 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 3588
= 17 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
imp 3696 89
imp 3681 3697
imp 3698 89
imp 3699 89
imp 259 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
+ 1888 683
= 169 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 2081
all 3714
all 3715
* 683 112
s 3717
+ 3718 1
+ 862 389
s 3720
* 3721 5
s 3722
= 3719 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 3717
= 17 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
imp 3736 89
imp 3716 3737
imp 3738 89
imp 3739 89
imp 259 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3336 3748
+ 2065 260
= 169 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 2181
all 3755
all 3756
* 280 112
s 3758
+ 3759 1
+ 1286 127
s 3761
* 3762 5
s 3763
= 3760 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 3758
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
imp 3777 89
imp 3757 3778
imp 3779 89
imp 3780 89
imp 259 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 2323 3789
all 3790
= 1965 2448
imp 3792 89
all 3793
imp 3794 89
+ 2453 260
= 17 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3795 3801
imp 3802 89
imp 3803 89
imp 3256 3804
imp 3805 89
imp 3806 89
imp 259 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3295 3645
imp 3816 89
imp 3817 89
imp 259 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 264 2274
all 3827
all 3828
imp 3829 322
imp 3830 89
imp 3831 89
imp 259 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
+ 2165 260
= 169 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 2274
all 3846
all 3847
+ 1888 127
s 3849
* 3850 5
s 3851
= 1162 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 1160
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
imp 3865 89
imp 3848 3866
imp 3867 89
imp 3868 89
imp 259 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3840 3877
all 3878
all 3879
imp 3826 3880
v n15
* 5 3882
s 3883
+ 3884 1
= 3885 286
imp 3886 89
all 3887
imp 3888 89
+ 291 3883
= 127 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3889 3895
imp 3896 89
imp 279 3897
imp 264 3898
all 3899
all 3900
imp 3901 322
imp 3902 89
imp 3903 89
imp 259 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 1156 3898
all 3913
all 3914
imp 3915 1180
imp 3916 89
imp 3917 89
imp 259 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3912 3926
all 3927
all 3928
imp 2323 3929
all 3930
spec 1197 260 1516
spec 3931 389 3932
spec 3881 112 3933
mp 3815 3934 1516
spec 3791 5 3935
spec 3749 1 3936
mp 1918 3937 1516
subst 3708 640 127 1516 3938
mp 3587 3678 3939
mp 3560 3940 1516
= 435 435
= 3540 3615
imp 3943 89
spec 3944 1 1516
refl 435
law 3946
mp 3942 3945 3947
intro 3948
subst 3549 435 17 3941 3949
mp 3544 1516 3950
intro 3951
gen 3952
mp 3534 3539 3953
intro 3954
dne 3955
mp 439 1516 3956
intro 3957
gen 3958
mp 131 1516 3959
intro 3960
dne 3961
intro 3962
intro 3963
intro 3964
gen 3965
gen 3966
gen 3967
gen 3968
gen 3969
mp 1254 3532 3970
intro 3971
+ 280 927
= 169 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 1137
all 3978
all 3979
+ 260 306
s 3981
* 3982 5
s 3983
= 1162 3984
imp 3985 89
all 3986
imp 3987 89
* 1 3984
+ 3989 1160
= 17 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3988 3995
imp 3996 89
imp 3997 89
imp 3980 3998
imp 3999 89
imp 4000 89
imp 259 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 3480 4009
all 4010
imp 1193 4011
all 4012
+ 683 0
= 169 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 300
all 4019
all 4020
* 127 112
s 4022
+ 4023 1
+ 389 0
s 4025
* 4026 5
s 4027
= 4024 4028
imp 4029 89
all 4030
imp 4031 89
* 1 4028
+ 4033 4022
= 17 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4032 4039
imp 4040 89
imp 4041 89
imp 4021 4042
imp 4043 89
imp 4044 89
imp 259 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 1724 4053
all 4054
ind 1193
+ 280 0
= 169 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 1137
all 4062
all 4063
+ 260 0
s 4065
* 4066 5
s 4067
= 305 4068
imp 4069 89
all 4070
imp 4071 89
* 1 4068
+ 4073 112
= 17 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4072 4079
imp 4080 89
imp 4081 89
imp 4064 4082
imp 4083 89
imp 4084 89
imp 259 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
= 1 69
= 70 17
imp 388 1137
all 4096
all 4097
imp 4098 1006
imp 4099 89
imp 4100 89
imp 259 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 1018
spec 1020 112 1516
spec 4110 1 4111
mp 1724 4112 1516
subst 2568 1 51 4113 2639
spec 53 5 1516
subst 4095 51 1 4114 4115
refl 59
law 4117
subst 4094 59 5 4116 4118
imp 676 1137
all 4120
all 4121
= 1334 3683
imp 4123 89
all 4124
imp 4125 89
+ 3688 389
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4126 4132
imp 4133 89
imp 4134 89
imp 4122 4135
imp 4136 89
imp 4137 89
imp 259 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
+ 17 0
+ 112 0
= 1 4148
add0 17
law 4150
refl 4147
law 4152
subst 4149 4147 17 4151 4153
subst 4146 17 4147 4154 1516
subst 4093 5 59 4119 4155
intro 4156
gen 4157
mp 4055 4056 4158
imp 3415 1302
all 4160
all 4161
imp 4162 3435
imp 4163 89
imp 4164 89
imp 259 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
* 1 260
= 5 4174
imp 4175 89
imp 2010 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4173 4181
imp 931 1904
all 4183
all 4184
imp 4185 1034
imp 4186 89
imp 4187 89
imp 259 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
* 1 683
= 5 4197
imp 4198 89
imp 3336 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4196 4204
all 4205
spec 1090 127 1516
spec 4206 5 4207
spec 4182 1 4208
mp 3480 4209 1516
+ 862 2085
= 169 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 1302
all 4216
all 4217
* 260 127
s 4219
+ 4220 1
+ 683 723
s 4222
* 4223 5
s 4224
= 4221 4225
imp 4226 89
all 4227
imp 4228 89
* 1 4225
+ 4230 4219
= 17 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
imp 4238 89
imp 4218 4239
imp 4240 89
imp 4241 89
imp 259 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
+ 1286 2200
= 169 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 1904
all 4256
all 4257
s 3973
* 4259 5
s 4260
= 305 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 112
= 17 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
imp 4274 89
imp 4258 4275
imp 4276 89
imp 4277 89
imp 259 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
* 435 389
* 3615 260
= 4288 1
* 112 2813
* 127 975
= 4291 3540
subst 3494 5 2813 1516 3502
refl 4290
law 4294
subst 4292 2813 5 4293 4295
* 1 935
= 1 4291
= 4291 1
* 1080 389
* 338 1
* 5 3540
= 4301 4302
spec 86 1 1516
spec 85 112 4304
spec 4303 389 4305
= 4288 4174
= 3540 3458
spec 66 112 1516
spec 4308 1 4309
refl 4287
law 4311
subst 4307 435 1080 4310 4312
= 1 4288
* 3615 1
* 127 59
= 4315 4316
* 389 5
* 4318 1
* 389 59
= 4319 4320
all 4321
spec 86 112 1516
spec 4322 1 4323
spec 4317 389 4324
subst 4314 4287 4290 4325 4312
subst 4299 4287 4300 4313 4326
subst 4299 4300 4297 4306 4327
subst 4298 4290 4297 4328 4295
subst 4289 4300 4297 4306 4313
subst 4289 4297 4290 4329 4330
subst 4289 4290 148 4296 4331
imp 676 1904
all 4333
all 4334
* 3588 862
s 4336
+ 4337 1
= 4338 3683
imp 4339 89
all 4340
imp 4341 89
+ 3688 4336
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4342 4348
imp 4349 89
imp 4350 89
imp 4335 4351
imp 4352 89
imp 4353 89
imp 259 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
s 133
+ 127 168
+ 389 112
s 4365
= 4366 1
+ 17 127
+ 51 4368
+ 389 304
= 1 4370
= 4370 1
+ 51 17
+ 127 4373
+ 51 112
+ 389 4375
= 4376 1
+ 51 133
+ 51 4365
= 4379 233
+ 1 389
= 1277 4381
spec 15 127 1516
spec 4382 17 4383
refl 4378
law 4385
subst 4380 133 4368 4384 4386
+ 389 233
+ 51 1277
= 4388 4389
+ 260 8
+ 5 1882
= 4391 4392
all 4393
spec 34 127 1516
spec 4394 51 4395
spec 4390 17 4396
subst 4377 4378 4369 4387 4397
= 4370 1277
= 304 1
+ 17 51
+ 1 112
= 113 4402
spec 15 17 1516
spec 4403 51 4404
+ 112 51
= 1 4406
= 4406 1
s 4147
s 4148
= 4410 193
refl 4409
law 4412
subst 4411 4147 17 4151 4413
addS 17 0
law 4415
subst 4408 4409 168 4414 4416
refl 4401
law 4418
subst 4407 4401 168 4417 4419
subst 4400 4401 4373 4405 4420
refl 4364
law 4422
subst 4399 168 4373 4421 4423
subst 4372 4374 4369 4398 4424
subst 4371 4364 4369 4425 4423
+ 4368 51
+ 112 389
+ 4428 51
= 4429 1
+ 51 127
+ 17 4431
+ 112 233
+ 51 113
= 4433 4434
+ 127 8
+ 5 128
= 4436 4437
all 4438
spec 34 17 1516
spec 4439 51 4440
spec 4435 127 4441
+ 127 51
+ 17 4443
+ 389 51
+ 112 4445
= 4446 113
spec 4382 51 4383
refl 4444
law 4449
subst 4447 4443 4431 4448 4450
+ 4428 1
+ 112 1277
= 4452 4453
+ 127 5
+ 4455 1
= 4456 4436
all 4457
spec 23 17 1516
spec 4458 127 4459
spec 4454 51 4460
subst 4430 4444 4432 4451 4461
subst 4430 4432 4369 4442 4462
s 4368
= 1 4429
+ 4368 0
s 4466
+ 4428 0
s 4468
= 4469 193
add0 4368
law 4471
refl 4467
law 4473
subst 4470 4466 4368 4472 4474
addS 4368 0
law 4476
subst 4430 4467 4464 4475 4477
refl 4427
law 4479
subst 4465 4427 4464 4478 4480
= 4366 193
refl 4363
law 4483
subst 4482 133 4368 4384 4484
subst 4367 4464 4427 4481 4485
subst 4367 4427 4369 4463 4486
subst 4367 4369 4364 4426 4487
+ 862 683
= 169 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 1302
all 4494
all 4495
+ 683 389
s 4497
* 4498 5
s 4499
= 3563 4500
imp 4501 89
all 4502
imp 4503 89
* 1 4500
+ 4505 3561
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4504 4511
imp 4512 89
imp 4513 89
imp 4496 4514
imp 4515 89
imp 4516 89
imp 259 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
+ 1286 280
= 169 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 1904
all 4531
all 4532
s 1152
* 4534 5
s 4535
= 305 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 112
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 89
imp 4533 4550
imp 4551 89
imp 4552 89
imp 259 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
s 4526
= 169 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 1904
all 4567
all 4568
s 4534
* 4570 5
s 4571
= 3091 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 3089
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 89
imp 4569 4586
imp 4587 89
imp 4588 89
imp 259 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4561 4597
spec 3148 133 3149
spec 4598 435 4599
= 3719 4536
imp 4601 89
all 4602
imp 4603 89
+ 4541 3717
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4604 4610
imp 4611 89
imp 4612 89
imp 4533 4613
imp 4614 89
imp 4615 89
imp 259 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 2010 4624
spec 4625 1 1516
mp 1651 4626 1516
mp 4525 4600 4627
subst 4362 4363 4364 4488 4628
subst 4286 4287 148 4332 4629
intro 4630
mp 3481 1516 1516
intro 4632
intro 4633
mp 3483 1516 4634
intro 4635
dne 4636
mp 3481 4631 4637
intro 4638
mp 1651 1516 1516
intro 4640
intro 4641
mp 3483 1516 4642
intro 4643
dne 4644
mp 1651 4639 4645
intro 4646
mp 3484 4647 1516
mp 4250 1516 4648
intro 4649
gen 4650
mp 3486 4210 4651
intro 4652
dne 4653
intro 4654
gen 4655
intro 4656
gen 4657
mp 4013 4159 4658
intro 4659
gen 4660
gen 4661
gen 4662
mp 1198 3972 4663
intro 4664
= 722 3421
imp 4666 89
all 4667
imp 4668 89
+ 3426 127
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4669 4675
imp 4676 89
imp 4677 89
imp 3418 4678
imp 4679 89
imp 4680 89
imp 259 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 3446 104
imp 4689 4690
all 4691
all 4692
imp 1119 4693
all 4694
= 722 246
imp 4696 89
all 4697
imp 4698 89
+ 251 127
= 17 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4699 4705
imp 4706 89
imp 4707 89
imp 1479 4708
imp 4709 89
imp 4710 89
imp 259 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 1490 104
imp 4719 4720
all 4721
all 4722
ind 1119
imp 1724 1018
spec 1020 17 1516
spec 4725 1 4726
mp 1490 4727 1516
subst 2568 1 51 4728 2639
spec 4725 5 4726
mp 4719 4730 1516
subst 1853 51 1 4729 4731
intro 4732
intro 4733
gen 4734
gen 4735
mp 4723 4724 4736
= 17 3458
imp 4738 89
imp 3457 4739
imp 4740 89
imp 4741 89
all 4742
imp 2832 1137
all 4744
all 4745
= 305 2841
imp 4747 89
all 4748
imp 4749 89
+ 2846 112
= 17 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4750 4756
imp 4757 89
imp 4758 89
imp 4746 4759
imp 4760 89
imp 4761 89
imp 259 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 3222 2101
imp 4771 89
imp 4772 89
imp 259 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 3482
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4770 4786
imp 931 1302
all 4788
all 4789
imp 4790 1034
imp 4791 89
imp 4792 89
imp 259 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 1049 1904
all 4802
all 4803
imp 4804 1068
imp 4805 89
imp 4806 89
imp 259 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 4176
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4801 4820
all 4821
spec 1090 112 1516
spec 4822 17 4823
spec 4787 5 4824
mp 4689 4825 1516
= 17 2813
imp 4827 89
imp 4781 4828
imp 4829 89
imp 4830 89
all 4831
= 722 2841
imp 4833 89
all 4834
imp 4835 89
+ 2846 127
= 17 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
imp 4844 89
imp 4746 4845
imp 4846 89
imp 4847 89
imp 259 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 2875 1302
all 4857
all 4858
= 305 2884
imp 4860 89
all 4861
imp 4862 89
+ 2889 112
= 17 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4863 4869
imp 4870 89
imp 4871 89
imp 4859 4872
imp 4873 89
imp 4874 89
imp 259 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 3256 2462
imp 4884 89
imp 4885 89
imp 259 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 4176
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4883 4899
spec 4206 112 4207
spec 4900 5 4901
mp 4856 4902 1516
= 112 17
= 127 1
* 17 260
= 4906 1
= 1 112
mp 4827 1516 1516
intro 4909
intro 4910
mp 4829 1516 4911
intro 4912
dne 4913
refl 17
law 4915
subst 4908 17 2813 4914 4916
= 4906 4174
= 722 2087
imp 4919 89
all 4920
imp 4921 89
+ 2092 127
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4922 4928
imp 4929 89
imp 4930 89
imp 3222 4931
imp 4932 89
imp 4933 89
imp 259 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
= 1334 2448
imp 4943 89
all 4944
imp 4945 89
+ 2453 389
= 17 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4946 4952
imp 4953 89
imp 4954 89
imp 3256 4955
imp 4956 89
imp 4957 89
imp 259 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4894 1853
imp 4966 4967
imp 3826 104
imp 3322 4969
all 4970
spec 4971 5 1516
spec 4968 1 4972
= 112 390
imp 4974 89
imp 4942 4975
mp 4942 1516 1516
intro 4977
intro 4978
mp 4976 1516 4979
intro 4980
dne 4981
mp 4942 4973 4982
mp 4781 1516 1516
intro 4984
intro 4985
mp 4829 1516 4986
intro 4987
dne 4988
mp 4781 4983 4989
refl 390
law 4991
subst 4918 5 1 4990 4992
subst 4907 2813 17 4917 4993
mp 4974 1516 1516
intro 4995
intro 4996
mp 4976 1516 4997
intro 4998
dne 4999
subst 4905 390 17 4994 5000
mp 4904 1516 5001
intro 5002
gen 5003
mp 4832 4903 5004
intro 5005
dne 5006
mp 37 1516 5007
intro 5008
gen 5009
mp 4743 4826 5010
intro 5011
dne 5012
intro 5013
intro 5014
gen 5015
gen 5016
intro 5017
gen 5018
mp 4695 4737 5019
gen 5020
mp 1121 4665 5021
intro 5022
imp 4743 89
= 112 2813
imp 5025 89
imp 4781 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
* 723 17
s 5032
= 7 5033
imp 5034 89
all 5035
imp 5036 89
* 1 5033
+ 5038 5
= 112 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 5037 5044
imp 5045 89
imp 5046 89
all 5047
= 389 272
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 270 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
all 5058
spec 505 5 1516
spec 5059 1 5060
spec 503 112 5061
= 127 4174
imp 5063 89
imp 4894 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
spec 5067 1 1516
= 127 252
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 250 5075
imp 5076 89
= 260 272
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 270 5082
imp 5083 89
= 260 1129
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 1128 5089
imp 5090 89
imp 5084 5091
imp 1202 5092
all 5093
all 5094
= 169 1207
imp 5096 89
all 5097
imp 5098 89
+ 1212 17
= 127 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
imp 5107 89
imp 5095 5108
imp 5109 89
imp 5110 89
imp 5077 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
spec 4779 17 1516
s 1813
= 228 5118
imp 5119 89
all 5120
imp 5121 89
* 1 5118
+ 5123 51
= 112 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5122 5129
imp 5130 89
* 284 127
s 5132
= 283 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 281
= 389 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
imp 886 5146
imp 1049 5147
all 5148
all 5149
imp 5150 5047
imp 5151 89
imp 5152 89
imp 5131 5153
imp 5154 89
spec 5114 5 1516
mp 5131 1516 1516
= 305 2200
imp 5158 89
all 5159
imp 5160 89
= 7 549
imp 5162 89
all 5163
imp 5164 89
* 1 549
+ 5166 5
= 260 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5165 5172
imp 5173 89
s 304
* 5175 389
s 5176
= 1124 5177
imp 5178 89
all 5179
imp 5180 89
* 1 5177
+ 5182 1122
= 260 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5181 5188
imp 5189 89
imp 5174 5190
imp 5161 5191
* 284 260
s 5193
= 1289 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 1287
= 683 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
imp 692 5207
imp 2875 5208
all 5209
spec 5210 5 1516
spec 5192 1 5211
= 2053 2085
imp 5213 89
all 5214
imp 5215 89
= 305 280
imp 5217 89
all 5218
imp 5219 89
= 2157 5
imp 5221 89
all 5222
imp 5223 89
imp 5224 2391
imp 5220 5225
imp 108 1363
imp 2142 5227
all 5228
spec 125 6 1516
spec 5229 260 5230
spec 5226 927 5231
mp 1049 5232 1516
spec 102 260 1516
mp 5216 5233 5234
mp 3415 5212 5235
mp 886 5236 1516
intro 5237
intro 5238
gen 5239
gen 5240
mp 5150 1516 5241
mp 5046 5242 1516
intro 5243
mp 5152 5157 5244
intro 5245
mp 5155 5156 5246
intro 5247
mp 5116 5117 5248
intro 5249
mp 4781 1516 5250
* 3419 17
s 5252
= 977 5253
imp 5254 89
all 5255
imp 5256 89
* 1 5253
+ 5258 975
= 112 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 5257 5264
imp 5265 89
= 722 5253
imp 5267 89
all 5268
imp 5269 89
+ 5258 127
= 112 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5270 5276
imp 5277 89
* 2839 112
s 5279
= 1334 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 389
= 127 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
= 7 5280
imp 5294 89
all 5295
imp 5296 89
+ 5285 5
= 127 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 5305 4905
imp 5293 5306
* 2882 127
s 5308
= 169 5309
imp 5310 89
all 5311
imp 5312 89
* 1 5309
+ 5314 17
= 389 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5313 5320
imp 5321 89
= 7 5309
imp 5323 89
all 5324
imp 5325 89
+ 5314 5
= 389 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
imp 5334 104
imp 5322 5335
all 5336
= 169 549
imp 5338 89
all 5339
imp 5340 89
+ 5166 17
= 260 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5174 104
imp 5349 5350
all 5351
all 5352
= 683 627
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 625 5358
imp 5359 89
= 683 776
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 775 5365
imp 5366 89
imp 5367 104
imp 5360 5368
all 5369
all 5370
all 5371
spec 789 17 1516
spec 5372 5 5373
spec 5353 306 5374
spec 5337 112 5375
spec 5307 2813 5376
mp 5278 5377 1516
= 1334 723
imp 5379 89
all 5380
imp 5381 89
= 1965 927
imp 5383 89
all 5384
imp 5385 89
* 927 112
s 5387
= 7 5388
imp 5389 89
all 5390
imp 5391 89
* 1 5388
+ 5393 5
= 127 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5392 5399
imp 5400 89
= 899 5280
imp 5402 89
all 5403
imp 5404 89
+ 5285 897
= 127 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5405 5411
imp 5412 89
imp 5401 5413
imp 5386 5414
imp 3415 5147
all 5416
spec 5417 127 1516
spec 5415 1 5418
spec 92 306 1516
mp 5382 5419 5420
mp 5046 5421 1516
mp 5266 5378 5422
mp 5025 5251 5423
intro 5424
mp 5028 5070 5425
intro 5426
mp 5069 1516 5427
intro 5428
gen 5429
mp 5048 5062 5430
intro 5431
dne 5432
intro 5433
mp 1033 1516 1516
intro 5435
intro 5436
mp 1035 1516 5437
intro 5438
dne 5439
mp 1033 5434 5440
intro 5441
mp 934 1516 1516
intro 5443
intro 5444
mp 1035 1516 5445
intro 5446
dne 5447
mp 934 5442 5448
intro 5449
mp 1036 1516 1516
intro 5451
intro 5452
mp 1038 1516 5453
intro 5454
dne 5455
mp 1036 5450 5456
intro 5457
mp 259 1516 1516
intro 5459
intro 5460
mp 1038 1516 5461
intro 5462
dne 5463
mp 259 5458 5464
intro 5465
mp 1039 5466 1516
mp 5031 1516 5467
intro 5468
gen 5469
mp 1041 1516 5470
intro 5471
dne 5472
mp 5024 1516 5473
intro 5474
gen 5475
mp 1044 1516 5476
intro 5477
dne 5478
intro 5479
gen 5480
gen 5481
gen 5482
mp 1091 5023 5483
intro 5484
= 5 51
= 17 51
= 722 5118
imp 5488 89
all 5489
imp 5490 89
+ 5123 127
= 112 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5491 5497
imp 5498 89
= 7 5118
imp 5500 89
all 5501
imp 5502 89
+ 5123 5
= 112 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5503 5509
imp 5510 89
= 112 1
imp 5511 5512
imp 5499 5513
* 51 112
s 5515
= 169 5516
imp 5517 89
all 5518
imp 5519 89
* 1 5516
+ 5521 17
= 127 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5520 5527
imp 5528 89
= 7 5516
imp 5530 89
all 5531
imp 5532 89
+ 5521 5
= 127 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5533 5539
imp 5540 89
imp 5541 104
imp 5529 5542
all 5543
= 260 627
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 625 5549
imp 5550 89
= 260 776
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 775 5556
imp 5557 89
imp 5558 104
imp 5551 5559
all 5560
all 5561
all 5562
spec 789 5 1516
spec 5563 1 5564
spec 787 0 5565
spec 5544 17 5566
spec 5514 51 5567
mp 1005 5568 1516
mp 259 5569 1516
intro 5570
mp 1005 1516 1516
intro 5572
intro 5573
mp 1007 1516 5574
intro 5575
dne 5576
mp 1005 5571 5577
intro 5578
mp 993 1516 1516
intro 5580
intro 5581
mp 1007 1516 5582
intro 5583
dne 5584
mp 993 5579 5585
intro 5586
mp 1008 1516 1516
intro 5588
intro 5589
mp 1010 1516 5590
intro 5591
dne 5592
mp 1008 5587 5593
intro 5594
mp 1010 1516 5461
intro 5596
dne 5597
mp 259 5595 5598
intro 5599
mp 1011 5600 1516
mp 5487 1516 5601
intro 5602
gen 5603
mp 1013 1516 5604
intro 5605
dne 5606
mp 5486 1516 5607
intro 5608
gen 5609
mp 1016 1516 5610
intro 5611
dne 5612
intro 5613
gen 5614
gen 5615
mp 1021 5485 5616
intro 5617
imp 1045 89
all 5619
imp 5620 89
imp 972 5621
all 5622
imp 1017 89
all 5624
imp 5625 89
ind 972
spec 5624 51 1516
spec 420 1 1516
mp 420 5628 5629
intro 5630
mp 5626 5627 5631
imp 3446 89
all 5633
imp 5634 89
* 1 17
spec 5633 5636 1516
* 112 260
s 5638
+ 5639 1
= 5640 3421
imp 5641 89
all 5642
imp 5643 89
+ 3426 5638
= 17 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5644 5650
imp 5651 89
imp 5652 89
imp 3418 5653
imp 5654 89
imp 5655 89
imp 259 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 1079 5664
* 112 683
s 5666
+ 5667 1
= 5668 940
imp 5669 89
all 5670
imp 5671 89
+ 945 5666
= 17 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5672 5678
imp 5679 89
imp 5680 89
imp 3469 5681
imp 5682 89
imp 5683 89
imp 259 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 1151 5692
all 5693
spec 968 17 1516
spec 5694 5 5695
spec 5665 1 5696
mp 926 5697 1516
mp 965 5637 5698
intro 5699
mp 5635 1516 5700
intro 5701
gen 5702
mp 971 1516 5703
intro 5704
dne 5705
intro 5706
gen 5707
mp 5623 5632 5708
gen 5709
mp 974 5618 5710
intro 5711
* 127 260
s 5713
+ 5714 1
= 5715 3421
imp 5716 89
all 5717
imp 5718 89
+ 3426 5713
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5719 5725
imp 5726 89
imp 5727 89
imp 3418 5728
imp 5729 89
imp 5730 89
imp 259 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
* 389 683
s 5740
+ 5741 1
= 5742 2841
imp 5743 89
all 5744
imp 5745 89
+ 2846 5740
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5754 89
imp 4746 5755
imp 5756 89
imp 5757 89
imp 259 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
= 7 546
imp 5767 89
all 5768
imp 5769 89
* 1 546
+ 5771 5
= 260 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5770 5777
imp 5778 89
imp 5779 279
imp 2832 5780
all 5781
all 5782
imp 5783 89
imp 5754 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 692 279
imp 2875 5792
all 5793
all 5794
imp 5795 89
imp 4871 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
* 17 127
= 862 831
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 829 5810
imp 5811 89
imp 5812 279
imp 264 5813
all 5814
all 5815
imp 5816 89
imp 321 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
all 5825
all 5826
spec 854 5 1516
spec 5827 1 5828
spec 852 304 5829
spec 5804 5805 5830
* 260 280
s 5832
+ 5833 1
= 5834 2884
imp 5835 89
all 5836
imp 5837 89
+ 2889 5832
= 17 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
imp 5846 89
imp 4859 5847
imp 5848 89
imp 5849 89
imp 259 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 2926 1904
all 5859
all 5860
* 683 862
s 5862
+ 5863 1
= 5864 2932
imp 5865 89
all 5866
imp 5867 89
+ 2937 5862
= 17 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
imp 5876 89
imp 5861 5877
imp 5878 89
imp 5879 89
imp 259 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
= 112 252
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 250 5893
imp 5894 89
= 389 1294
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 1293 5900
imp 5901 89
imp 5055 5902
imp 2875 5903
all 5904
all 5905
= 112 5839
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5838 5911
imp 5912 89
imp 5913 89
imp 5906 5914
imp 5915 89
imp 5916 89
imp 5895 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
spec 5886 5 1516
spec 5920 1 1516
= 228 5516
imp 5925 89
all 5926
imp 5927 89
+ 5521 51
= 127 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5928 5934
imp 5935 89
= 233 927
imp 5937 89
all 5938
imp 5939 89
= 233 2085
imp 5941 89
all 5942
imp 5943 89
* 51 127
s 5945
= 7 5946
imp 5947 89
all 5948
imp 5949 89
* 1 5946
+ 5951 5
= 389 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5950 5957
imp 5958 89
imp 5959 5511
imp 5944 5960
spec 5782 0 1516
spec 5961 51 5962
spec 425 389 1516
mp 5940 5963 5964
mp 5936 5965 1516
mp 259 1516 5966
= 5 683
imp 5968 89
* 284 389
s 5970
= 1124 5971
imp 5972 89
all 5973
imp 5974 89
* 1 5971
+ 5976 1122
= 260 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5975 5982
imp 5983 89
+ 284 1
= 5985 2200
imp 5986 89
all 5987
imp 5988 89
+ 5175 1
= 5990 2871
imp 5991 89
all 5992
imp 5993 89
* 5175 260
s 5995
= 7 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 5
= 683 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
* 5175 127
s 6010
= 7 6011
imp 6012 89
all 6013
imp 6014 89
* 1 6011
+ 6016 5
= 389 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
imp 6009 6024
imp 5994 6025
* 1 280
imp 838 5779
imp 2926 6028
all 6029
spec 6030 6 1516
spec 6026 6027 6031
= 5990 6
imp 6033 89
all 6034
imp 6035 89
imp 2391 6036
spec 175 6 1516
spec 6037 683 6038
mp 1202 6039 1516
mp 5989 6032 6040
= 305 862
imp 6042 89
all 6043
imp 6044 89
* 304 260
s 6046
= 7 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 5
= 683 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
= 1289 5996
imp 6061 89
all 6062
imp 6063 89
+ 6001 1287
= 683 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6064 6070
imp 6071 89
imp 6060 6072
imp 6045 6073
* 284 683
s 6075
= 1891 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 1889
= 280 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
imp 838 6089
imp 2443 6090
all 6091
spec 6092 5 1516
spec 6074 1 6093
mp 1202 6094 1516
all 6030
imp 2975 872
all 6097
all 6098
= 305 2871
imp 6100 89
all 6101
imp 6102 89
imp 783 6060
imp 6103 6104
imp 6099 6105
s 2065
= 169 6107
imp 6108 89
all 6109
imp 6110 89
* 168 862
s 6112
= 7 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 5
= 1286 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
imp 6126 838
imp 6111 6127
all 6128
all 6129
imp 5779 838
imp 2926 6131
imp 6130 6132
all 6133
* 168 1286
s 6135
= 7 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 5
= 1888 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
imp 6149 871
imp 676 6150
all 6151
all 6152
imp 692 871
imp 879 6154
imp 6153 6155
all 6156
all 6157
* 168 1888
s 6159
= 7 6160
imp 6161 89
all 6162
imp 6163 89
* 1 6160
+ 6165 5
= 2065 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6164 6171
imp 6172 89
= 1286 685
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 682 6178
imp 6179 89
imp 6173 6180
imp 676 6181
all 6182
all 6183
= 280 802
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 800 6189
imp 6190 89
imp 6191 6126
imp 879 6192
imp 6184 6193
all 6194
all 6195
all 6196
* 168 2065
s 6198
= 7 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 5
= 2165 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
imp 6212 692
imp 676 6213
all 6214
all 6215
imp 886 6149
imp 879 6217
imp 6216 6218
all 6219
all 6220
all 6221
all 6222
= 2258 864
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 861 6228
imp 6229 89
imp 6230 692
imp 676 6231
all 6232
all 6233
= 2065 685
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 682 6239
imp 6240 89
imp 886 6241
imp 879 6242
imp 6234 6243
all 6244
all 6245
all 6246
all 6247
all 6248
spec 895 389 1516
spec 6249 127 6250
spec 6223 112 6251
spec 6197 17 6252
spec 6158 2085 6253
spec 6134 5 6254
spec 6106 1 6255
mp 6096 6256 1516
mp 2832 6257 1516
mp 279 6258 1516
mp 5779 6095 6259
mp 5984 6041 6260
intro 6261
= 25 280
imp 6263 89
all 6264
imp 6265 89
imp 1853 89
imp 6267 2391
imp 121 6268
spec 210 5 1516
spec 6269 683 6270
= 305 6
imp 6272 89
all 6273
imp 6274 89
imp 6275 121
spec 449 5 1516
spec 6276 683 6277
mp 2832 6278 1516
mp 6266 6271 6279
mp 5969 6280 1516
mp 1202 6262 6281
mp 1136 1516 6282
intro 6283
* 17 1286
s 6285
+ 6286 1
s 6
* 6288 127
s 6289
= 6287 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 6285
= 389 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
subst 3494 5 683 1516 3502
* 2979 127
s 6305
= 1289 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 1287
= 389 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
* 2200 112
s 6320
= 7 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 5
= 127 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
= 2117 6321
imp 6335 89
all 6336
imp 6337 89
+ 6326 683
= 127 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6338 6344
imp 6345 89
* 2871 127
s 6347
= 2201 6348
imp 6349 89
all 6350
imp 6351 89
* 1 6348
+ 6353 280
= 389 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6352 6359
imp 6360 89
= 7 6348
imp 6362 89
all 6363
imp 6364 89
+ 6353 5
= 389 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6365 6371
imp 6372 89
= 683 1
imp 6373 6374
imp 6361 6375
* 2922 389
s 6377
= 169 6378
imp 6379 89
all 6380
imp 6381 89
* 1 6378
+ 6383 17
= 260 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6382 6389
imp 6390 89
= 7 6378
imp 6392 89
all 6393
imp 6394 89
+ 6383 5
= 260 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 6403 104
imp 6391 6404
all 6405
= 169 6047
imp 6407 89
all 6408
imp 6409 89
+ 6052 17
= 683 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 6410 6416
imp 6417 89
imp 6060 104
imp 6418 6419
all 6420
all 6421
= 280 627
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 625 6427
imp 6428 89
= 280 776
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 775 6434
imp 6435 89
imp 6436 104
imp 6429 6437
all 6438
all 6439
all 6440
spec 789 112 1516
spec 6441 17 6442
spec 6422 683 6443
spec 6406 260 6444
spec 6376 1 6445
* 2200 389
s 6447
= 2117 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 683
= 260 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
= 2201 2200
imp 6462 89
all 6463
imp 6464 89
+ 2871 1
= 6466 2871
imp 6467 89
all 6468
imp 6469 89
* 2871 260
s 6471
= 7 6472
imp 6473 89
all 6474
imp 6475 89
* 1 6472
+ 6477 5
= 683 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
imp 6485 6373
imp 6470 6486
spec 6030 683 1516
spec 6487 260 6488
spec 92 2085 1516
mp 6465 6489 6490
mp 6461 6491 1516
mp 6346 6446 6492
= 169 590
imp 6494 89
all 6495
imp 6496 89
* 1 590
+ 6498 17
= 389 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
subst 6506 5 683 1516 1516
mp 6334 6493 6507
subst 6319 260 1 6508 1516
subst 6303 683 5 6304 6509
mp 1136 1516 6510
intro 6511
mp 5969 6284 6512
intro 6513
dne 6514
intro 6515
intro 6516
gen 6517
gen 6518
mp 4746 1516 6519
mp 5754 6520 1516
intro 6521
mp 5757 5967 6522
intro 6523
mp 5760 5924 6524
intro 6525
mp 5922 5923 6526
intro 6527
intro 6528
mp 5783 1516 1516
intro 6530
intro 6531
mp 5785 1516 6532
intro 6533
dne 6534
mp 5783 6529 6535
intro 6536
mp 5754 1516 1516
intro 6538
intro 6539
mp 5785 1516 6540
intro 6541
dne 6542
mp 5754 6537 6543
intro 6544
mp 5786 6545 1516
mp 5888 1516 6546
intro 6547
gen 6548
mp 5788 1516 6549
intro 6550
dne 6551
mp 5858 1516 6552
intro 6553
gen 6554
mp 5791 5831 6555
intro 6556
dne 6557
intro 6558
mp 321 1516 1516
intro 6560
intro 6561
mp 916 1516 6562
intro 6563
dne 6564
mp 321 6559 6565
intro 6566
mp 915 1516 1516
intro 6568
intro 6569
mp 916 1516 6570
intro 6571
dne 6572
mp 915 6567 6573
intro 6574
mp 917 1516 1516
intro 6576
intro 6577
mp 919 1516 6578
intro 6579
dne 6580
mp 917 6575 6581
intro 6582
mp 919 1516 5461
intro 6584
dne 6585
mp 259 6583 6586
intro 6587
mp 920 6588 1516
mp 5766 1516 6589
intro 6590
gen 6591
mp 922 1516 6592
intro 6593
dne 6594
mp 5739 1516 6595
intro 6596
gen 6597
mp 925 1516 6598
intro 6599
dne 6600
intro 6601
gen 6602
gen 6603
gen 6604
mp 969 5712 6605
intro 6606
* 304 683
s 6608
= 7 6609
imp 6610 89
all 6611
imp 6612 89
* 1 6609
+ 6614 5
= 280 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6613 6620
imp 6621 89
imp 6622 89
all 6623
imp 871 89
all 6625
imp 6626 89
= 1286 272
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 270 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
all 6637
spec 505 260 1516
spec 6638 389 6639
spec 6627 5 6640
= 169 6609
imp 6642 89
all 6643
imp 6644 89
+ 6614 17
= 280 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6645 6651
imp 6652 89
* 306 280
s 6654
= 7 6655
imp 6656 89
all 6657
imp 6658 89
* 1 6655
+ 6660 5
= 862 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6659 6666
imp 6667 89
* 306 260
s 6669
= 169 6670
imp 6671 89
all 6672
imp 6673 89
* 1 6670
+ 6675 17
= 683 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6674 6681
imp 6682 89
= 7 6670
imp 6684 89
all 6685
imp 6686 89
+ 6675 5
= 683 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
imp 6695 104
imp 6683 6696
* 723 683
s 6698
= 169 6699
imp 6700 89
all 6701
imp 6702 89
* 1 6699
+ 6704 17
= 280 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6703 6710
imp 6711 89
= 7 6699
imp 6713 89
all 6714
imp 6715 89
+ 6704 5
= 280 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6716 6722
imp 6723 89
imp 6724 104
imp 6712 6725
all 6726
* 304 280
s 6728
= 169 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 17
= 862 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
= 7 6729
imp 6743 89
all 6744
imp 6745 89
+ 6734 5
= 862 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6746 6752
imp 6753 89
imp 6754 104
imp 6742 6755
all 6756
all 6757
= 1286 627
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 625 6763
imp 6764 89
= 1286 776
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 775 6770
imp 6771 89
imp 6772 104
imp 6765 6773
all 6774
all 6775
all 6776
spec 789 389 1516
spec 6777 127 6778
spec 6758 17 6779
spec 6727 1 6780
spec 6697 5 6781
= 722 389
imp 6783 89
all 6784
imp 6785 89
imp 6668 6695
imp 6786 6787
imp 264 6127
all 6789
spec 6790 17 1516
spec 6788 1 6791
mp 2039 6792 1516
mp 6622 6793 1516
mp 5174 6782 6794
mp 5349 6795 1516
subst 6668 1 5 6796 1516
mp 6653 1516 6797
intro 6798
gen 6799
mp 6624 6641 6800
intro 6801
dne 6802
intro 6803
intro 6804
intro 6805
gen 6806
gen 6807
gen 6808
gen 6809
gen 6810
gen 6811
gen 6812
mp 896 6607 6813
intro 6814
imp 533 454
imp 369 6816
all 6817
+ 389 17
+ 6819 1
= 6820 5
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6818 6825
imp 6826 89
imp 6827 89
imp 369 6828
imp 6829 89
imp 6830 89
all 6831
+ 260 112
+ 6833 1
= 6834 5
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 457 6839
imp 6840 89
imp 6841 89
imp 369 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
spec 467 113 1516
spec 6847 5 6848
imp 871 279
imp 1049 6850
all 6851
all 6852
imp 6853 89
imp 1103 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 838 809
imp 264 6863
all 6864
all 6865
imp 6866 89
all 6867
imp 1333 454
imp 369 6869
all 6870
= 1882 5
imp 6872 89
all 6873
imp 6874 89
imp 871 809
imp 1049 6876
all 6877
all 6878
imp 6879 89
all 6880
imp 6881 89
imp 6875 6882
imp 6871 6883
imp 369 6884
= 2053 5
imp 6886 89
all 6887
imp 6888 89
imp 6126 809
imp 676 6890
all 6891
all 6892
imp 6893 89
all 6894
imp 6895 89
imp 6889 6896
imp 457 6897
imp 369 6898
all 6899
= 1888 685
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 682 6905
imp 6906 89
imp 6907 809
imp 676 6908
all 6909
all 6910
imp 6911 89
all 6912
imp 6913 89
imp 5224 6914
imp 457 6915
imp 369 6916
all 6917
all 6918
spec 822 127 1516
spec 6919 112 6920
spec 6900 17 6921
spec 6885 1 6922
mp 369 6923 1516
mp 6818 6924 1516
= 1277 6819
imp 6926 89
all 6927
imp 6928 89
= 1882 6833
imp 6930 89
all 6931
imp 6932 89
imp 6838 6875
imp 6933 6934
= 2053 17
imp 6936 89
all 6937
imp 6938 89
imp 108 6889
imp 6939 6940
all 6941
spec 125 127 1516
spec 6942 4455 6943
spec 6935 1 6944
= 4455 4455
spec 6927 5 1516
refl 4455
law 6948
mp 6946 6947 6949
intro 6950
mp 6929 6945 6951
mp 6824 6952 1516
mp 2555 6925 6953
= 1334 1207
imp 6955 89
all 6956
imp 6957 89
+ 1212 389
= 17 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
imp 6126 279
imp 1202 6967
all 6968
all 6969
imp 6970 89
imp 6966 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
* 723 112
s 6980
= 722 6981
imp 6982 89
all 6983
imp 6984 89
* 1 6981
+ 6986 127
= 5 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6985 6992
imp 6993 89
= 127 5772
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 5770 6999
imp 7000 89
= 112 5772
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 5770 7006
imp 7007 89
imp 7001 7008
imp 1049 7009
all 7010
all 7011
imp 7012 89
imp 6994 7013
imp 7014 89
imp 7015 89
all 7016
imp 1333 581
imp 369 7018
all 7019
imp 2014 662
imp 369 7021
all 7022
* 927 127
s 7024
= 169 7025
imp 7026 89
all 7027
imp 7028 89
* 1 7025
+ 7030 17
= 5 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7029 7036
imp 7037 89
= 389 685
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 682 7043
imp 7044 89
imp 7045 699
imp 1202 7046
all 7047
all 7048
imp 7049 89
imp 7038 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 337 7055
imp 7023 7056
imp 658 7057
imp 337 537
imp 369 7059
all 7060
= 5 5342
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 5341 7066
imp 7067 89
= 260 831
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 829 7073
imp 7074 89
= 112 831
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 829 7080
imp 7081 89
imp 7075 7082
imp 676 7083
all 7084
all 7085
imp 7086 89
imp 7068 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 533 7092
imp 7061 7093
imp 529 7094
all 7095
spec 715 1 1516
spec 714 5 7097
spec 7096 112 7098
spec 7058 17 7099
mp 237 7100 1516
mp 7020 7101 1516
= 6834 17
imp 7103 89
all 7104
imp 7105 89
= 113 6833
imp 7107 89
all 7108
imp 7109 89
+ 683 127
= 128 7111
imp 7112 89
all 7113
imp 7114 89
+ 7111 1
= 7116 5
imp 7117 89
all 7118
imp 7119 89
imp 7120 794
imp 7115 7121
= 1277 17
imp 7123 89
all 7124
imp 7125 89
imp 108 2555
imp 7126 7127
all 7128
spec 125 17 1516
spec 7129 6819 7130
spec 7122 5 7131
+ 17 389
= 7133 6819
spec 7108 389 1516
spec 4403 389 4404
mp 7134 7135 7136
intro 7137
mp 7110 7132 7138
mp 7106 7139 1516
mp 117 7102 7140
= 1965 2087
imp 7142 89
all 7143
imp 7144 89
+ 2092 260
= 17 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 7145 7151
imp 7152 89
imp 6149 279
imp 2064 7154
all 7155
all 7156
imp 7157 89
imp 7153 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
spec 7164 1 1516
imp 871 7008
imp 1049 7168
all 7169
all 7170
imp 7171 89
imp 6994 7172
imp 7173 89
spec 6974 17 1516
mp 6994 1516 1516
= 389 6053
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 6051 7181
imp 7182 89
= 127 6053
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 6051 7188
imp 7189 89
imp 7183 7190
imp 5220 7191
= 389 831
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 829 7197
imp 7198 89
imp 7075 7199
imp 2064 7200
all 7201
spec 7202 5 1516
spec 7192 1 7203
mp 1049 7204 1516
* 304 862
s 7206
= 7 7207
imp 7208 89
all 7209
imp 7210 89
* 1 7207
+ 7212 5
= 1286 7213
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
imp 7211 7218
imp 7219 89
imp 7220 7183
imp 5220 7221
imp 6149 7075
imp 2064 7223
all 7224
spec 7225 5 1516
spec 7222 1 7226
mp 1049 7227 1516
mp 871 7228 1516
mp 7001 7205 7229
intro 7230
intro 7231
gen 7232
gen 7233
mp 7171 7176 7234
intro 7235
mp 7174 7175 7236
intro 7237
mp 6976 7167 7238
intro 7239
intro 7240
mp 7012 1516 1516
intro 7242
intro 7243
mp 7014 1516 7244
intro 7245
dne 7246
mp 7012 7241 7247
intro 7248
intro 7176
intro 7250
mp 7014 1516 7251
intro 7252
dne 7253
mp 6994 7249 7254
intro 7255
mp 7015 7256 1516
mp 7166 1516 7257
intro 7258
gen 7259
mp 7017 7141 7260
intro 7261
dne 7262
mp 6979 1516 7263
intro 7264
gen 7265
mp 6868 6954 7266
intro 7267
dne 7268
intro 7269
mp 6824 1516 1516
intro 7271
intro 7272
mp 6826 1516 7273
intro 7274
dne 7275
mp 6824 7270 7276
intro 7277
mp 6818 1516 1516
intro 7279
intro 7280
mp 6826 1516 7281
intro 7282
dne 7283
mp 6818 7278 7284
intro 7285
mp 6827 1516 1516
intro 7287
intro 7288
mp 6829 1516 7289
intro 7290
dne 7291
mp 6827 7286 7292
intro 7293
intro 1827
intro 7295
mp 6829 1516 7296
intro 7297
dne 7298
mp 369 7294 7299
intro 7300
mp 6830 7301 1516
mp 6862 1516 7302
intro 7303
gen 7304
mp 6832 6849 7305
intro 7306
dne 7307
gen 7308
gen 7309
gen 7310
gen 7311
mp 855 6815 7312
intro 7313
= 169 127
imp 7315 89
all 7316
imp 7317 89
imp 838 7008
imp 7318 7319
all 7320
all 7321
imp 7322 89
all 7323
imp 7324 89
imp 337 7325
all 7326
= 25 17
imp 7328 89
all 7329
imp 7330 89
spec 7326 5 1516
spec 92 5 1516
mp 7331 7332 7333
intro 7334
= 169 306
imp 7336 89
all 7337
imp 7338 89
imp 7339 7319
all 7340
all 7341
imp 7342 89
all 7343
imp 7344 89
imp 588 7345
imp 7326 7346
all 7347
= 2 17
imp 7349 89
all 7350
imp 7351 89
imp 388 810
all 7353
all 7354
imp 7355 89
all 7356
imp 7357 89
imp 7352 7358
ind 7326
= 0 272
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 270 7365
imp 7366 89
imp 5779 7367
imp 388 7368
all 7369
all 7370
spec 7356 0 1516
= 169 17
imp 7373 89
all 7374
imp 7375 89
spec 181 5 1516
= 305 0
imp 7378 89
all 7379
imp 7380 89
imp 97 2391
imp 7381 7382
spec 5229 0 5230
spec 7383 5 7384
mp 388 7385 1516
spec 97 5 1516
mp 7352 7386 7387
mp 7376 7377 7388
intro 7389
dne 7390
intro 7391
intro 7392
gen 7393
gen 7394
mp 7371 7372 7395
intro 7396
intro 7397
mp 7359 7360 7398
mp 337 1516 1516
= 169 723
imp 7401 89
all 7402
imp 7403 89
imp 871 699
imp 7404 7405
all 7406
all 7407
imp 7408 89
all 7409
imp 7410 89
imp 6060 89
all 7412
imp 838 89
all 7414
imp 7415 89
= 862 272
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 270 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
all 7426
spec 505 389 1516
spec 7427 127 7428
spec 7416 5 7429
imp 6126 7082
imp 931 7431
all 7432
all 7433
imp 7434 89
all 7435
imp 7436 89
* 306 389
s 7438
= 169 7439
imp 7440 89
all 7441
imp 7442 89
* 1 7439
+ 7444 17
= 5 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7443 7450
imp 7451 89
imp 7199 7082
imp 264 7453
all 7454
all 7455
imp 7456 89
imp 7452 7457
imp 7458 89
imp 7459 89
all 7460
= 59 260
imp 7462 89
all 7463
imp 7464 89
imp 1333 7465
imp 369 7466
all 7467
* 723 260
s 7469
= 169 7470
imp 7471 89
all 7472
imp 7473 89
* 1 7470
+ 7475 17
= 5 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7474 7481
imp 7482 89
= 260 864
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 861 7488
imp 7489 89
= 112 864
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 861 7495
imp 7496 89
imp 7490 7497
imp 1049 7498
all 7499
all 7500
imp 7501 89
imp 7483 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 1333 7507
imp 7468 7508
imp 1263 7509
= 59 683
imp 7511 89
all 7512
imp 7513 89
imp 337 7514
imp 369 7515
all 7516
= 5 6646
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 6645 7522
imp 7523 89
= 683 6119
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 6117 7529
imp 7530 89
= 112 6119
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 6117 7536
imp 7537 89
imp 7531 7538
imp 676 7539
all 7540
all 7541
imp 7542 89
imp 7524 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 2014 7548
imp 7517 7549
imp 2052 7550
all 7551
= 280 685
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 682 7557
imp 7558 89
imp 7559 699
imp 676 7560
all 7561
all 7562
imp 7563 89
imp 672 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 337 7569
imp 665 7570
imp 658 7571
all 7572
all 7573
spec 715 5 1516
spec 7574 112 7575
spec 7552 17 7576
spec 7510 1 7577
mp 529 7578 1516
imp 2116 7465
imp 369 7580
spec 7581 1 1516
mp 369 7582 1516
= 128 260
imp 7584 89
all 7585
imp 7586 89
= 25 389
imp 7588 89
all 7589
imp 7590 89
imp 2555 108
imp 7591 7592
spec 125 1 1516
spec 124 112 7594
spec 7593 389 7595
mp 533 7596 1516
mp 7587 7597 1516
mp 2014 7583 7598
intro 7599
intro 7600
gen 7601
mp 540 7579 7602
= 2053 127
imp 7604 89
all 7605
imp 7606 89
imp 5224 108
imp 6266 7608
spec 124 260 7594
spec 7609 112 7610
* 306 683
s 7612
= 7 7613
imp 7614 89
all 7615
imp 7616 89
* 1 7613
+ 7618 5
= 280 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7617 7624
imp 7625 89
imp 7626 2199
= 8 862
imp 7628 89
all 7629
imp 7630 89
imp 871 7631
all 7632
= 8 1286
imp 7634 89
all 7635
imp 7636 89
imp 6634 7637
all 7638
all 7639
spec 720 260 1516
spec 7640 389 7641
spec 7633 17 7642
spec 7627 1 7643
mp 6060 7644 1516
mp 2116 7611 7645
mp 7607 7646 1516
mp 533 7603 7647
imp 6149 7497
imp 3415 7649
all 7650
all 7651
imp 7652 89
all 7653
imp 7654 89
spec 7653 1 1516
= 5 389
imp 7657 89
= 305 683
imp 7659 89
all 7660
imp 7661 89
= 260 6747
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 6746 7667
imp 7668 89
= 127 6747
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 6746 7674
imp 7675 89
imp 7669 7676
imp 7662 7677
= 389 6119
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 6117 7683
imp 7684 89
imp 7531 7685
imp 1202 7686
all 7687
spec 7688 5 1516
spec 7678 1 7689
mp 264 7690 1516
* 304 1286
s 7692
= 7 7693
imp 7694 89
all 7695
imp 7696 89
* 1 7693
+ 7698 5
= 1888 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7697 7704
imp 7705 89
imp 7706 7669
imp 7662 7707
imp 6173 7531
imp 1202 7709
all 7710
spec 7711 5 1516
spec 7708 1 7712
mp 264 7713 1516
mp 6126 7714 1516
mp 7199 7691 7715
intro 7716
= 25 260
imp 7718 89
all 7719
imp 7720 89
spec 6269 389 6270
spec 6276 389 6277
mp 931 7723 1516
mp 7721 7722 7724
mp 7658 7725 1516
mp 264 7717 7726
mp 7082 1516 7727
intro 7728
* 6 280
s 7730
= 169 7731
imp 7732 89
all 7733
imp 7734 89
* 1 7731
+ 7736 17
= 127 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7735 7742
imp 7743 89
subst 3494 5 389 1516 3502
* 927 862
s 7746
= 7 7747
imp 7748 89
all 7749
imp 7750 89
* 1 7747
+ 7752 5
= 1286 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7751 7758
imp 7759 89
* 2085 280
s 7761
= 7 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 5
= 127 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
= 722 7747
imp 7776 89
all 7777
imp 7778 89
+ 7752 127
= 1286 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 7779 7785
imp 7786 89
* 2085 1286
s 7788
= 1334 7789
imp 7790 89
all 7791
imp 7792 89
* 1 7789
+ 7794 389
= 1888 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7793 7800
imp 7801 89
= 7 7789
imp 7803 89
all 7804
imp 7805 89
+ 7794 5
= 1888 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
imp 7814 4905
imp 7802 7815
* 2200 1888
s 7817
= 169 7818
imp 7819 89
all 7820
imp 7821 89
* 1 7818
+ 7823 17
= 2065 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7822 7829
imp 7830 89
= 7 7818
imp 7832 89
all 7833
imp 7834 89
+ 7823 5
= 2065 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7835 7841
imp 7842 89
imp 7843 104
imp 7831 7844
all 7845
* 304 2065
s 7847
= 169 7848
imp 7849 89
all 7850
imp 7851 89
* 1 7848
+ 7853 17
= 2165 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7852 7859
imp 7860 89
= 7 7848
imp 7862 89
all 7863
imp 7864 89
+ 7853 5
= 2165 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7865 7871
imp 7872 89
imp 7873 104
imp 7861 7874
all 7875
all 7876
= 2258 627
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 625 7882
imp 7883 89
= 2258 776
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 775 7889
imp 7890 89
imp 7891 104
imp 7884 7892
all 7893
all 7894
all 7895
spec 789 862 1516
spec 7896 280 7897
spec 7877 389 7898
spec 7846 112 7899
spec 7816 1 7900
mp 7787 7901 1516
mp 7760 7902 1516
subst 7775 112 1 7903 1516
intro 7904
* 6 1286
s 7906
= 169 7907
imp 7908 89
all 7909
imp 7910 89
* 1 7907
+ 7912 17
= 1888 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7911 7918
imp 7919 89
= 1 260
refl 389
law 7922
subst 7921 389 5 7745 7923
subst 7920 5 389 7924 1516
mp 7760 7905 7925
subst 7744 389 5 7745 7926
mp 7082 1516 7927
intro 7928
mp 7658 7729 7929
intro 7930
dne 7931
intro 7932
intro 7933
gen 7934
gen 7935
mp 7434 7656 7936
intro 7937
intro 7938
mp 7456 1516 1516
intro 7940
intro 7941
mp 7458 1516 7942
intro 7943
dne 7944
mp 7456 7939 7945
intro 7946
mp 7452 1516 1516
intro 7948
intro 7949
mp 7458 1516 7950
intro 7951
dne 7952
mp 7452 7947 7953
intro 7954
mp 7459 7955 1516
mp 7655 1516 7956
intro 7957
gen 7958
mp 7461 7648 7959
intro 7960
dne 7961
mp 7437 1516 7962
intro 7963
gen 7964
mp 7413 7430 7965
intro 7966
dne 7967
mp 7411 1516 7968
intro 7969
gen 7970
mp 7324 7400 7971
intro 7972
dne 7973
intro 7974
= 25 168
imp 7976 89
all 7977
imp 7978 89
imp 186 108
imp 7979 7980
spec 124 193 7594
spec 7981 17 7982
spec 102 1 1516
mp 102 7983 7984
mp 588 7985 1516
mp 337 7975 7986
intro 7987
intro 7988
gen 7989
mp 7348 7399 7990
mp 7327 7335 7991
intro 7992
intro 7993
intro 7994
gen 7995
gen 7996
gen 7997
gen 7998
mp 823 7314 7999
intro 8000
+ 635 5
= 8002 389
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 775 8007
imp 8008 89
+ 635 17
= 8010 389
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 625 8015
imp 8016 89
= 305 7439
imp 8018 89
all 8019
imp 8020 89
* 7439 1
+ 8022 112
= 8023 260
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8021 8028
imp 8029 89
= 7 7439
imp 8031 89
all 8032
imp 8033 89
+ 8022 5
= 8035 260
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8034 8040
imp 8041 89
imp 8042 1853
imp 8030 8043
* 7470 1
+ 8045 17
= 8046 683
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 7474 8051
imp 8052 89
= 7 7470
imp 8054 89
all 8055
imp 8056 89
+ 8045 5
= 8058 683
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8057 8063
imp 8064 89
imp 8065 104
imp 8053 8066
all 8067
= 746 280
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 745 8073
imp 8074 89
= 474 280
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 472 8080
imp 8081 89
imp 8082 104
imp 8075 8083
all 8084
all 8085
spec 765 127 1516
spec 8086 265 8087
spec 8068 5 8088
spec 8044 1 8089
+ 7444 5
= 260 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 8034 8096
imp 8097 89
imp 8098 8042
* 678 1
+ 8100 5
= 8101 683
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 682 8106
imp 8107 89
imp 692 8108
all 8109
= 280 272
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 270 8115
imp 8116 89
= 488 280
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 270 8122
imp 8123 89
imp 8117 8124
all 8125
all 8126
spec 770 127 1516
spec 8127 112 8128
spec 8110 17 8129
spec 8099 5 8130
mp 634 8131 1516
mp 8017 8090 8132
spec 8099 1 8130
mp 783 8134 1516
mp 8009 8133 8135
intro 8136
intro 8137
gen 8138
gen 8139
gen 8140
gen 8141
gen 8142
mp 790 8001 8143
intro 8144
mp 270 1516 1516
intro 8146
intro 8147
mp 278 1516 8148
intro 8149
dne 8150
mp 270 1516 8151
mp 276 1516 1516
intro 8153
intro 8154
mp 278 1516 8155
intro 8156
dne 8157
spec 8012 1 1516
* 593 5
+ 8160 17
= 8161 1
= 1 389
refl 127
law 8164
subst 8163 127 272 1516 8165
= 8161 42
= 635 626
spec 66 266 1516
spec 8168 1 8169
refl 488
law 8171
subst 8167 487 271 8170 8172
subst 8162 272 127 8166 8173
mp 489 8159 8174
intro 8175
mp 8014 1516 8176
intro 8177
gen 8178
mp 275 8158 8179
intro 8180
dne 8181
mp 492 8152 8182
intro 8183
intro 8184
gen 8185
gen 8186
gen 8187
gen 8188
mp 771 8145 8189
intro 8190
imp 732 89
all 8192
+ 307 17
= 728 8194
+ 1 127
= 8196 4402
= 127 112
imp 8197 8198
= 4381 13
= 389 5
imp 8200 8201
all 8202
spec 46 112 1516
spec 8203 17 8204
spec 8199 307 8205
+ 5032 127
= 8207 1
= 260 1
* 723 1
+ 8210 112
+ 5032 112
= 8211 8212
= 305 723
imp 8214 89
all 8215
imp 8216 89
= 722 927
imp 8218 89
all 8219
imp 8220 89
+ 1053 112
= 8222 260
+ 8210 127
= 8224 260
imp 8225 204
imp 8223 8226
imp 8221 8227
= 1334 2085
imp 8229 89
all 8230
imp 8231 89
+ 1206 127
= 8233 683
* 927 1
+ 8235 389
= 8236 683
imp 8237 204
imp 8234 8238
imp 8232 8239
all 8240
= 1965 2200
imp 8242 89
all 8243
imp 8244 89
+ 2086 389
= 8246 280
* 2085 1
+ 8248 17
= 8249 280
imp 8250 204
imp 8247 8251
imp 8245 8252
all 8253
all 8254
= 722 2871
imp 8256 89
all 8257
imp 8258 89
+ 2447 112
= 8260 862
* 2200 1
+ 8262 17
= 8263 862
imp 8264 204
imp 8261 8265
imp 8259 8266
all 8267
all 8268
all 8269
= 728 1286
= 731 1286
imp 8272 204
imp 8271 8273
imp 727 8274
all 8275
all 8276
all 8277
all 8278
spec 740 389 1516
spec 8279 127 8280
spec 8270 17 8281
spec 8255 112 8282
spec 8241 1 8283
spec 8228 5 8284
mp 8217 8285 1516
mp 732 8286 1516
mp 729 8287 1516
mp 108 1857 8288
= 1334 927
imp 8290 89
all 8291
imp 8292 89
= 8207 260
= 8211 260
imp 8295 337
imp 8294 8296
imp 8293 8297
= 1965 2085
imp 8299 89
all 8300
imp 8301 89
+ 1206 389
= 8303 683
+ 8235 127
= 8305 683
imp 8306 204
imp 8304 8307
imp 8302 8308
all 8309
= 2117 2200
imp 8311 89
all 8312
imp 8313 89
+ 2086 260
= 8315 280
imp 8316 8251
imp 8314 8317
all 8318
all 8319
spec 8270 112 8281
spec 8320 17 8321
spec 8310 5 8322
spec 8298 1 8323
mp 727 8324 1516
mp 729 8325 1516
mp 732 8326 1516
mp 204 8289 8327
subst 3494 5 1 8328 3502
subst 2568 1 5 8329 2639
refl 8194
law 8331
subst 8213 5 1 8330 8332
= 1 8222
refl 731
law 8335
subst 8334 731 389 1516 8336
subst 8209 731 8194 8333 8337
subst 8208 389 8194 8338 1516
mp 8195 8206 8339
mp 4904 1516 8340
intro 8341
gen 8342
mp 8193 1516 8343
intro 8344
dne 8345
mp 37 1516 8346
intro 8347
gen 8348
mp 749 1516 8349
intro 8350
dne 8351
intro 8352
mp 757 1516 1516
intro 8354
intro 8355
mp 759 1516 8356
intro 8357
dne 8358
mp 757 8353 8359
intro 8360
mp 472 1516 1516
intro 8362
intro 8363
mp 759 1516 8364
intro 8365
dne 8366
mp 472 8361 8367
intro 8368
mp 760 8369 1516
intro 8370
mp 750 1516 1516
intro 8372
intro 8373
mp 752 1516 8374
intro 8375
dne 8376
mp 750 8371 8377
intro 8378
mp 745 1516 1516
intro 8380
intro 8381
mp 752 1516 8382
intro 8383
dne 8384
mp 745 8379 8385
intro 8386
mp 753 8387 1516
intro 8388
intro 8389
gen 8390
gen 8391
gen 8392
gen 8393
mp 766 8191 8394
intro 8395
s 8207
+ 8397 1
= 8398 8207
imp 8399 89
all 8400
imp 8401 89
spec 181 728 1516
+ 8222 1
= 8404 8207
imp 8405 89
all 8406
imp 8407 89
= 8398 8222
imp 8409 89
all 8410
imp 8411 89
+ 5387 389
s 8413
+ 8414 1
* 927 17
+ 8416 127
= 8415 8417
imp 8418 89
all 8419
imp 8420 89
+ 8417 1
= 8422 5
imp 8423 89
all 8424
imp 8425 89
= 8415 5
imp 8427 89
all 8428
imp 8429 89
imp 8426 8430
imp 8421 8431
* 2085 127
+ 8433 260
s 8434
+ 8435 1
= 8436 17
imp 8437 89
all 8438
imp 8439 89
= 8436 5
imp 8441 89
all 8442
imp 8443 89
imp 108 8444
imp 8440 8445
all 8446
s 728
spec 125 8448 1516
spec 8447 731 8449
spec 8432 728 8450
+ 5032 723
+ 8452 1
= 8453 8222
imp 8454 89
all 8455
imp 8456 89
= 8398 8452
imp 8458 89
all 8459
imp 8460 89
+ 5387 927
= 8415 8462
imp 8463 89
all 8464
imp 8465 89
+ 8462 1
= 8467 5
imp 8468 89
all 8469
imp 8470 89
imp 8471 8430
imp 8466 8472
+ 307 306
spec 8447 8474 8449
spec 8473 731 8475
+ 5032 306
+ 8477 1
= 8478 8452
imp 8479 89
all 8480
imp 8481 89
= 8398 8477
imp 8483 89
all 8484
imp 8485 89
+ 5387 723
= 8415 8487
imp 8488 89
all 8489
imp 8490 89
+ 8487 1
= 8492 5
imp 8493 89
all 8494
imp 8495 89
imp 8496 8430
imp 8491 8497
+ 307 304
spec 8447 8499 8449
spec 8498 8474 8500
= 8448 8499
= 8397 1
imp 8503 8430
spec 110 8448 1516
spec 8504 8499 8505
= 1 8477
addS 307 112
law 8508
refl 8499
law 8510
subst 8507 8499 8448 8509 8511
mp 8502 8506 8512
mp 8486 8501 8513
+ 5032 1
= 8515 5032
imp 8516 89
all 8517
imp 8518 89
+ 5387 1
= 8520 5387
imp 8521 89
all 8522
imp 8523 89
+ 5387 5
= 8492 8525
imp 8526 89
all 8527
imp 8528 89
imp 1962 8529
imp 8524 8530
+ 8433 1
= 8532 8433
imp 8533 89
all 8534
imp 8535 89
+ 8433 17
+ 8537 1
+ 8433 5
= 8538 8539
imp 8540 89
all 8541
imp 8542 89
imp 108 8543
imp 8536 8544
all 8545
+ 6447 1
= 8547 112
imp 8548 89
all 8549
imp 8550 89
+ 6447 17
+ 8552 1
= 8553 135
imp 8554 89
all 8555
imp 8556 89
imp 108 8557
imp 8551 8558
all 8559
all 8560
spec 144 307 1516
spec 8561 307 8562
spec 8546 304 8563
spec 8531 306 8564
spec 92 307 1516
mp 8519 8565 8566
mp 727 8567 1516
mp 8482 8514 8568
mp 8461 8476 8569
+ 1053 1
= 8571 8222
imp 8572 89
all 8573
imp 8574 89
= 8453 1053
imp 8576 89
all 8577
imp 8578 89
= 8467 8416
imp 8580 89
all 8581
imp 8582 89
+ 8416 1
= 8584 5
imp 8585 89
all 8586
imp 8587 89
imp 8588 8471
imp 8583 8589
+ 8433 2085
+ 8591 1
= 8592 17
imp 8593 89
all 8594
imp 8595 89
= 8592 5
imp 8597 89
all 8598
imp 8599 89
imp 108 8600
imp 8596 8601
all 8602
spec 125 8474 1516
spec 8603 730 8604
spec 8590 731 8605
* 723 168
+ 8607 1
= 8608 1053
imp 8609 89
all 8610
imp 8611 89
= 8453 8607
imp 8613 89
all 8614
imp 8615 89
* 927 304
= 8467 8617
imp 8618 89
all 8619
imp 8620 89
+ 8617 1
= 8622 5
imp 8623 89
all 8624
imp 8625 89
imp 8626 8471
imp 8621 8627
* 306 6
spec 8603 8629 8604
spec 8628 730 8630
= 8474 8629
= 8452 1
imp 8633 8471
spec 110 8474 1516
spec 8634 8629 8635
= 1 8607
mulS 306 5
law 8638
refl 8629
law 8640
subst 8637 8629 8474 8639 8641
mp 8632 8636 8642
mp 8616 8631 8643
= 8622 1206
imp 8645 89
all 8646
imp 8647 89
imp 2391 8648
imp 5386 8649
= 2117 2085
imp 8651 89
all 8652
imp 8653 89
* 2085 17
+ 8655 1
= 8656 2086
imp 8657 89
all 8658
imp 8659 89
imp 108 8660
imp 8654 8661
all 8662
= 2201 112
imp 8664 89
all 8665
imp 8666 89
* 2200 17
+ 8668 1
= 8669 148
imp 8670 89
all 8671
imp 8672 89
imp 108 8673
imp 8667 8674
all 8675
all 8676
spec 157 306 1516
spec 8677 306 8678
spec 8663 6 8679
spec 8650 1 8680
mp 5382 8681 5420
mp 186 8682 1516
mp 8612 8644 8683
mp 8579 8606 8684
= 731 731
spec 8573 17 1516
mp 8686 8687 8336
intro 8688
mp 8575 8685 8689
mp 8457 8570 8690
mp 8412 8451 8691
= 731 728
= 8222 1
imp 8694 8426
spec 110 731 1516
spec 8695 728 8696
= 1 8207
refl 728
law 8699
subst 8698 728 389 1516 8700
subst 8694 389 728 8701 1516
mp 8693 8697 8702
mp 8408 8692 8703
mp 8402 8403 8704
intro 8705
imp 204 89
spec 221 1 1516
spec 220 5 8708
mp 8707 8709 1516
mp 186 8706 8710
intro 8711
dne 8712
intro 8713
intro 8714
intro 8715
gen 8716
gen 8717
gen 8718
gen 8719
gen 8720
gen 8721
mp 741 8396 8722
intro 8723
+ 5 271
= 8725 127
spec 7589 271 1516
* 5 593
+ 17 8728
= 8729 1
= 25 42
spec 15 5 1516
spec 8731 271 8732
subst 8730 272 127 8166 8733
mp 8726 8727 8734
intro 8735
mp 7591 1516 8736
intro 8737
gen 8738
mp 275 8158 8739
intro 8740
dne 8741
intro 8742
gen 8743
gen 8744
gen 8745
gen 8746
mp 721 8724 8747
intro 8748
= 7 127
imp 8750 89
all 8751
imp 8752 89
* 6 389
s 8754
* 8755 1
* 7439 17
s 8757
= 8756 8758
imp 8759 89
all 8760
imp 8761 89
imp 8753 8762
all 8763
imp 8764 89
all 8765
imp 204 537
imp 369 8767
all 8768
* 6 260
s 8770
* 8771 1
* 6047 17
s 8773
= 8772 8774
imp 8775 89
all 8776
imp 8777 89
imp 588 8778
all 8779
imp 8780 89
all 8781
imp 8782 89
imp 8769 8783
imp 529 8784
spec 607 17 1516
spec 8785 5 8786
mp 658 8787 1516
mp 665 8788 1516
+ 7444 112
= 5 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8021 8795
imp 8796 89
imp 838 7082
imp 264 8798
all 8799
all 8800
imp 8801 89
imp 8797 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
s 8160
* 592 389
+ 8809 17
* 8808 8810
+ 389 8811
= 8812 627
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 625 8817
imp 8818 89
* 7470 112
s 8820
* 7469 683
+ 8822 127
* 8821 8823
+ 683 8824
= 8825 685
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 682 8830
imp 8831 89
imp 692 8832
imp 676 8833
all 8834
all 8835
imp 8836 89
imp 8819 8837
imp 8838 89
s 487
* 265 127
+ 8841 5
* 8840 8842
+ 127 8843
spec 8805 8844 1516
= 25 592
imp 8846 89
all 8847
imp 8848 89
imp 121 6275
spec 175 5 1516
spec 8850 265 8851
= 128 592
imp 8853 89
all 8854
imp 8855 89
= 25 127
imp 8857 89
all 8858
imp 8859 89
= 113 389
imp 8861 89
all 8862
imp 8863 89
imp 2555 121
imp 8864 8865
= 128 17
imp 8867 89
all 8868
imp 8869 89
imp 108 794
imp 8870 8871
all 8872
spec 125 5 1516
spec 8873 112 8874
spec 8866 265 8875
mp 8860 8876 1516
+ 5945 1
= 8878 592
imp 8879 89
all 8880
imp 8881 89
= 128 5945
imp 8883 89
all 8884
imp 8885 89
* 51 389
= 1277 8887
imp 8888 89
all 8889
imp 8890 89
+ 8887 1
= 8892 5
imp 8893 89
all 8894
imp 8895 89
imp 8896 2555
imp 8891 8897
= 1882 17
imp 8899 89
all 8900
imp 8901 89
imp 108 6875
imp 8902 8903
all 8904
spec 125 112 1516
spec 8905 5515 8906
spec 8898 265 8907
= 112 5515
imp 4905 2555
spec 110 112 1516
spec 8910 5515 8911
= 1 5945
spec 56 112 1516
refl 5515
law 8915
subst 8913 5515 112 8914 8916
mp 8909 8912 8917
mp 8886 8908 8918
= 128 127
imp 8920 89
all 8921
imp 8922 89
= 233 304
imp 8924 89
all 8925
imp 8926 89
= 233 306
imp 8928 89
all 8929
imp 8930 89
= 8892 307
imp 8932 89
all 8933
imp 8934 89
imp 2555 8935
imp 8931 8936
= 233 723
imp 8938 89
all 8939
imp 8940 89
+ 1813 1
= 8942 1053
imp 8943 89
all 8944
imp 8945 89
imp 108 8946
imp 8941 8947
all 8948
= 8942 148
imp 8950 89
all 8951
imp 8952 89
imp 108 8953
imp 658 8954
all 8955
all 8956
spec 157 51 1516
spec 8957 168 8958
spec 8949 112 8959
spec 8937 112 8960
spec 425 17 1516
mp 8927 8961 8962
spec 92 112 1516
mp 8923 8963 8964
mp 8882 8919 8965
mp 8856 8877 8966
mp 8849 8852 8967
mp 625 1516 8968
* 1 8842
+ 8970 127
* 8971 266
+ 8972 5
= 8844 8973
spec 8814 8971 1516
s 635
* 8976 8810
+ 389 8977
* 1 8810
+ 8979 389
* 8980 593
+ 8981 17
= 8978 8982
s 8022
* 7438 260
+ 8985 5
* 8984 8986
+ 260 8987
* 1 8986
+ 8989 260
* 8990 7439
+ 8991 5
= 8988 8992
all 8993
s 8045
* 7469 17
+ 8996 5
* 8995 8997
+ 17 8998
* 1 8997
+ 9000 17
* 9001 7470
+ 9002 5
= 8999 9003
all 9004
all 9005
spec 620 265 1516
spec 9006 127 9007
spec 8994 5 9008
spec 8983 1 9009
mp 8974 8975 9010
intro 9011
mp 8816 8969 9012
intro 9013
mp 8819 1516 9014
= 8100 8824
imp 9016 89
all 9017
imp 9018 89
* 6609 1
= 9020 5
imp 9021 89
all 9022
imp 9023 89
+ 280 5
= 9025 6646
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 6645 9030
imp 9031 89
imp 9024 9032
imp 6653 9033
+ 8985 112
* 8758 9035
= 169 6655
imp 9037 89
all 9038
imp 9039 89
+ 6660 17
= 862 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
* 6655 1
= 9049 5
imp 9050 89
all 9051
imp 9052 89
+ 862 5
= 9054 9041
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9040 9059
imp 9060 89
imp 9053 9061
imp 9048 9062
all 9063
= 169 7207
imp 9065 89
all 9066
imp 9067 89
+ 7212 17
= 1286 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9068 9074
imp 9075 89
* 7207 1
= 9077 5
imp 9078 89
all 9079
imp 9080 89
+ 1286 5
= 9082 9069
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 9068 9087
imp 9088 89
imp 9081 9089
imp 9076 9090
all 9091
all 9092
= 1888 627
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 625 9098
imp 9099 89
+ 1888 5
= 9101 627
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 625 9106
imp 9107 89
imp 639 9108
imp 9100 9109
all 9110
all 9111
all 9112
spec 653 260 1516
spec 9113 389 9114
spec 9093 5 9115
spec 9064 1 9116
spec 9034 9036 9117
mp 692 9118 1516
= 8100 8821
imp 9120 89
all 9121
imp 9122 89
* 927 683
s 9124
* 9125 127
s 9126
= 9020 9127
imp 9128 89
all 9129
imp 9130 89
* 9127 5
= 9020 9132
imp 9133 89
all 9134
imp 9135 89
imp 9131 9136
= 9049 17
imp 9138 89
all 9139
imp 9140 89
= 9049 69
imp 9142 89
all 9143
imp 9144 89
imp 9141 9145
all 9146
spec 446 8755 1516
spec 9147 8758 9148
spec 9137 9035 9149
= 7 260
imp 9151 89
all 9152
imp 9153 89
* 6 683
s 9155
* 9156 1
= 9157 9127
imp 9158 89
all 9159
imp 9160 89
imp 9154 9161
spec 9162 5 1516
mp 676 9163 1516
mp 9123 9150 9164
mp 9019 9119 9165
intro 9166
intro 9167
gen 9168
gen 9169
mp 8836 9015 9170
intro 9171
mp 8839 8845 9172
intro 9173
mp 8807 1516 9174
intro 9175
gen 9176
mp 8766 8789 9177
intro 9178
dne 9179
intro 9180
intro 9181
intro 9182
gen 9183
gen 9184
gen 9185
gen 9186
mp 716 8749 9187
intro 9188
mp 625 1516 1516
intro 9190
intro 9191
mp 633 1516 9192
intro 9193
dne 9194
mp 625 1516 9195
mp 631 1516 1516
intro 9197
intro 9198
mp 633 1516 9199
intro 9200
dne 9201
+ 260 17
= 9203 8790
imp 9204 89
all 9205
imp 9206 89
= 8022 17
imp 9208 89
all 9209
+ 683 112
+ 7475 127
= 9211 9212
imp 9213 89
all 9214
imp 9215 89
* 8 7439
+ 9217 112
= 9203 9218
spec 9214 8 1516
* 18 7470
+ 9221 127
= 4402 9222
* 5 7439
+ 9224 112
= 1 683
refl 260
law 9227
subst 9226 260 9225 1516 9228
* 17 7470
+ 9230 127
+ 9231 1
= 9232 9222
* 7470 5
= 1 9234
refl 8022
law 9236
subst 9235 8022 17 1516 9237
subst 4908 17 8022 9238 4916
+ 9231 9234
= 9240 1
* 127 389
* 1 9242
* 5 9242
+ 390 112
+ 9244 9245
+ 5 9246
+ 2813 9247
+ 9243 9248
+ 1 9249
= 1 9222
= 9222 1
+ 9244 390
+ 5 9253
+ 2813 9254
+ 9243 9255
+ 1 9256
+ 9257 112
* 389 260
* 5 9259
* 17 9259
+ 9261 4906
+ 17 9262
+ 975 9263
+ 9260 9264
+ 5 9265
+ 9266 127
= 9267 1
+ 9256 112
+ 1 9269
+ 9265 127
+ 5 9271
= 9272 8
= 9271 1
+ 9255 112
+ 9243 9275
+ 9264 127
+ 9260 9277
+ 9260 1
= 9278 9279
= 9277 1
+ 9254 112
+ 2813 9282
+ 9263 127
+ 975 9284
= 9285 2789
= 9284 1
+ 9253 112
+ 5 9288
+ 9262 127
+ 17 9290
= 9291 25
+ 9262 1
+ 4906 1
+ 9261 9294
= 9293 9295
* 260 683
* 112 9297
+ 9298 5
+ 9299 1
+ 9298 8
= 9300 9301
all 9302
spec 23 9244 1516
spec 9303 390 9304
spec 9296 112 9305
refl 9289
law 9307
subst 9292 9288 9246 9306 9308
+ 9263 1
+ 17 9293
= 9310 9311
+ 112 8
= 159 9313
all 9314
spec 23 5 1516
spec 9315 9253 9316
spec 9312 112 9317
subst 9287 9289 9247 9309 9318
refl 9283
law 9320
subst 9286 9282 9247 9319 9321
+ 9264 1
+ 975 9310
= 9323 9324
+ 2794 5
+ 9326 1
+ 2794 8
= 9327 9328
all 9329
spec 23 2813 1516
spec 9330 9254 9331
spec 9325 112 9332
subst 9281 9283 9248 9322 9333
refl 9276
law 9335
subst 9280 9275 9248 9334 9336
+ 9265 1
+ 9260 9323
= 9338 9339
* 17 9297
+ 9341 5
+ 9342 1
+ 9341 8
= 9343 9344
all 9345
spec 23 9243 1516
spec 9346 9255 9347
spec 9340 112 9348
subst 9274 9276 9249 9337 9349
refl 9270
law 9351
subst 9273 9269 9249 9350 9352
+ 9266 1
+ 5 9338
= 9354 9355
spec 23 1 1516
spec 22 9256 9357
spec 9356 112 9358
subst 9268 9270 9250 9353 9359
= 9222 8196
= 9221 1
+ 9242 389
+ 51 9363
* 13 9364
+ 5 17
+ 9259 260
+ 51 9367
* 9366 9368
= 9369 1
+ 9243 2813
+ 1 9371
+ 9372 9254
+ 9260 975
+ 5 9374
+ 9375 9263
= 9376 1
+ 9371 9254
+ 1 9378
+ 9374 9263
+ 5 9380
= 9381 8
+ 9374 1
+ 9260 2789
= 9383 9384
spec 9346 2813 9347
spec 9385 9254 9386
refl 9379
law 9388
subst 9382 9378 9256 9387 9389
+ 9375 1
+ 5 9383
= 9391 9392
spec 22 9371 9357
spec 9393 9254 9394
subst 9377 9379 9257 9390 9395
* 1 9364
* 5 9364
+ 9397 9398
* 5 9368
* 17 9368
+ 9400 9401
= 9402 1
+ 9372 9398
+ 9375 9401
= 9405 9391
= 9401 1
* 5 51
* 5 9363
+ 9408 9409
* 17 51
* 17 9367
+ 9411 9412
= 9413 1
+ 5 9409
+ 17 9412
= 9416 25
+ 9259 1
* 17 9418
+ 9261 70
= 9419 9420
* 112 8
+ 148 435
= 9422 9423
all 9424
spec 74 5 1516
spec 9425 9242 9426
spec 9421 389 9427
refl 9415
law 9429
subst 9417 9409 9253 9428 9430
+ 1 9412
= 9413 9432
refl 9410
law 9434
subst 9433 9408 5 4115 9435
subst 9414 9415 9254 9431 9436
* 17 233
+ 9411 70
= 9438 9439
spec 9425 51 9426
spec 9440 9363 9441
subst 9407 9410 9254 9437 9442
refl 9404
law 9444
subst 9406 9398 9254 9443 9445
+ 1 9401
= 9402 9447
= 9400 1
* 1 9363
+ 52 9450
* 5 9367
+ 9408 9452
= 9453 1
+ 1 9450
+ 5 9452
= 9456 8
* 5 9418
+ 9260 59
= 9458 9459
spec 74 1 1516
spec 73 9242 9461
spec 9460 389 9462
refl 9455
law 9464
subst 9457 9450 9371 9463 9465
+ 1 9452
= 9453 9467
spec 53 1 1516
refl 9451
law 9470
subst 9468 52 1 9469 9471
subst 9454 9455 9372 9466 9472
* 5 233
+ 9408 59
= 9474 9475
spec 73 51 9461
spec 9476 9363 9477
subst 9449 9451 9372 9473 9478
refl 9399
law 9480
subst 9448 9397 9372 9479 9481
subst 9403 9404 9373 9446 9482
* 9366 1
+ 59 70
= 9484 9485
spec 80 1 1516
spec 79 5 9487
spec 9486 9364 9488
subst 9370 9399 9373 9483 9489
subst 9370 9373 9257 9396 9490
* 13 7439
* 9366 7470
= 9493 9484
= 7470 1
+ 9363 51
+ 9367 51
= 9497 1
+ 51 389
+ 9242 9499
+ 9259 233
+ 51 9418
= 9501 9502
+ 9297 8
+ 9297 1
+ 5 9505
= 9504 9506
all 9507
spec 34 9242 1516
spec 9508 51 9509
spec 9503 389 9510
+ 9242 4445
+ 260 51
+ 9259 9513
= 9514 9418
+ 1 260
= 1882 9516
spec 15 389 1516
spec 9517 51 9518
refl 9512
law 9520
subst 9515 4445 9499 9519 9521
+ 9367 1
+ 9259 1882
= 9523 9524
+ 9297 5
+ 9526 1
= 9527 9504
all 9528
spec 23 9242 1516
spec 9529 389 9530
spec 9525 51 9531
subst 9498 9512 9500 9522 9532
subst 9498 9500 9364 9511 9533
s 9363
= 1 9497
+ 9363 0
s 9537
+ 9367 0
s 9539
= 9540 193
add0 9363
law 9542
refl 9538
law 9544
subst 9541 9537 9363 9543 9545
addS 9363 0
law 9547
subst 9498 9538 9535 9546 9548
refl 9496
law 9550
subst 9536 9496 9535 9549 9551
= 7470 193
= 7469 1
* 4431 389
* 9499 260
= 9556 1
+ 389 9242
spec 9517 9242 9518
+ 8887 9242
* 51 260
+ 9561 9259
+ 1 9259
= 9562 9563
spec 56 389 1516
refl 9560
law 9566
subst 9564 8887 389 9565 9567
* 9499 1
+ 55 3545
= 9569 9570
+ 51 5
* 9572 1
+ 55 59
= 9573 9574
all 9575
spec 80 51 1516
spec 9576 127 9577
spec 9571 389 9578
subst 9557 9560 9558 9568 9579
subst 9557 9558 9363 9559 9580
= 7469 4174
= 723 1
= 1 4445
= 4445 1
+ 127 0
s 9586
= 4026 193
add0 127
law 9589
refl 9587
law 9591
subst 9588 9586 127 9590 9592
addS 127 0
law 9594
subst 9585 9587 306 9593 9595
refl 4443
law 9597
subst 9584 4443 306 9596 9598
subst 9583 4443 4431 4448 9599
refl 7438
law 9601
subst 9582 306 4431 9600 9602
subst 9554 9555 9363 9581 9603
refl 7439
law 9605
subst 9553 7438 9363 9604 9606
subst 9495 9535 9496 9552 9607
subst 9495 9496 9364 9534 9608
refl 9492
law 9610
subst 9494 7439 9364 9609 9611
= 9221 7475
spec 8731 1 8732
refl 9217
law 9615
subst 9613 8 13 9614 9616
subst 9362 9492 9365 9612 9617
subst 9362 9365 9257 9491 9618
refl 9218
law 9620
subst 9361 9217 9257 9619 9621
subst 9252 9258 9250 9360 9622
subst 9251 9218 9250 9623 9621
+ 9247 9372
+ 4906 127
+ 9261 9626
+ 17 9627
+ 9628 9375
= 9629 1
+ 2813 9246
+ 9243 9631
+ 1 9632
+ 5 9633
+ 975 9627
+ 9260 9635
+ 5 9636
+ 17 9637
= 9638 1
+ 5 9632
+ 1 9640
+ 17 9636
+ 5 9642
= 9643 8
= 9642 1
+ 5 9631
+ 9243 9646
+ 17 9635
+ 9260 9648
= 9649 9279
+ 17 2789
+ 975 25
= 9651 9652
+ 5 113
= 9313 9654
all 9655
spec 34 5 1516
spec 9656 2813 9657
spec 9653 9246 9658
refl 9647
law 9660
subst 9650 9646 9248 9659 9661
+ 17 9279
+ 9260 25
= 9663 9664
spec 9656 9243 9657
spec 9665 9631 9666
subst 9645 9647 9249 9662 9667
refl 9641
law 9669
subst 9644 9640 9249 9668 9670
spec 9656 1 9657
spec 32 9632 9672
subst 9639 9641 9250 9671 9673
+ 9246 9372
+ 5 9675
+ 9627 9375
+ 17 9677
= 9678 25
= 9677 1
+ 2813 9245
+ 9243 9681
+ 1 9682
+ 9244 9683
+ 975 9626
+ 9260 9685
+ 5 9686
+ 9261 9687
= 9688 1
+ 9244 9682
+ 1 9690
+ 9261 9686
+ 5 9692
= 9693 8
= 9692 1
+ 9244 9681
+ 9243 9696
+ 9261 9685
+ 9260 9698
= 9699 9279
+ 9261 2789
+ 9261 1
+ 975 9702
= 9701 9703
+ 9298 1
+ 5 9705
= 9301 9706
all 9707
spec 34 9244 1516
spec 9708 2813 9709
spec 9704 9245 9710
refl 9697
law 9712
subst 9700 9696 9631 9711 9713
+ 9261 9279
+ 9260 9702
= 9715 9716
spec 9708 9243 9709
spec 9717 9681 9718
subst 9695 9697 9632 9714 9719
refl 9691
law 9721
subst 9694 9690 9632 9720 9722
+ 9261 8
+ 5 9702
= 9724 9725
spec 9708 1 9709
spec 9726 9682 9727
subst 9689 9691 9633 9723 9728
+ 9245 9372
+ 9244 9730
+ 9626 9375
+ 9261 9732
= 9733 9702
= 9732 1
+ 2813 112
+ 9243 9736
+ 1 9737
+ 390 9738
+ 975 127
+ 9260 9740
+ 5 9741
+ 4906 9742
= 9743 1
+ 390 9737
+ 1 9745
+ 4906 9741
+ 5 9747
= 9748 8
= 9747 1
+ 390 9736
+ 9243 9751
+ 4906 9740
+ 9260 9753
= 9754 9279
+ 4906 2789
+ 975 9294
= 9756 9757
+ 5666 8
+ 5666 1
+ 5 9760
= 9759 9761
all 9762
spec 34 390 1516
spec 9763 2813 9764
spec 9758 112 9765
refl 9752
law 9767
subst 9755 9751 9681 9766 9768
+ 4906 9279
+ 9260 9294
= 9770 9771
spec 9763 9243 9764
spec 9772 9736 9773
subst 9750 9752 9682 9769 9774
refl 9746
law 9776
subst 9749 9745 9682 9775 9777
+ 4906 8
+ 5 9294
= 9779 9780
spec 9763 1 9764
spec 9781 9737 9782
subst 9744 9746 9683 9778 9783
+ 112 9372
+ 390 9785
+ 127 9375
+ 4906 9787
= 9788 9294
= 9787 1
+ 112 9371
+ 1 9791
+ 127 9374
+ 5 9793
= 9794 8
= 9793 1
+ 112 2813
+ 9243 9797
+ 127 975
+ 9260 9799
= 9800 9279
= 128 8196
spec 15 112 1516
spec 9802 2813 9803
refl 9798
law 9805
subst 9801 9797 9736 9804 9806
+ 127 9279
+ 9260 128
= 9808 9809
+ 389 8
+ 5 1277
= 9811 9812
all 9813
spec 34 112 1516
spec 9814 9243 9815
spec 9810 2813 9816
subst 9796 9798 9737 9807 9817
refl 9792
law 9819
subst 9795 9791 9737 9818 9820
spec 9814 1 9815
spec 4438 9371 9822
subst 9790 9792 9738 9821 9823
refl 9786
law 9825
subst 9789 9785 9738 9824 9826
+ 9626 1
+ 4906 128
= 9828 9829
+ 5666 5
+ 9831 1
= 9832 9759
all 9833
spec 23 390 1516
spec 9834 112 9835
spec 9830 9372 9836
subst 9735 9786 9739 9827 9837
subst 9735 9739 9683 9784 9838
refl 9731
law 9840
subst 9734 9730 9683 9839 9841
+ 9627 1
+ 9261 9828
= 9843 9844
spec 9303 9245 9304
spec 9845 9372 9846
subst 9680 9731 9684 9842 9847
subst 9680 9684 9633 9729 9848
refl 9676
law 9850
subst 9679 9675 9633 9849 9851
+ 9628 1
+ 17 9843
= 9853 9854
spec 9315 9246 9316
spec 9855 9372 9856
subst 9630 9676 9634 9852 9857
subst 9630 9634 9250 9674 9858
+ 9247 8022
+ 9628 9234
= 9861 9853
= 9234 1
* 9364 1
* 9368 5
= 9865 1
* 9363 1
+ 55 9867
* 9367 5
+ 245 9869
= 9870 1
+ 1 9867
+ 5 9869
= 9873 8
= 9869 1
* 9242 1
+ 9876 3545
* 9259 5
* 260 5
+ 9878 9879
= 9880 1
+ 9243 3545
+ 9260 9879
= 9883 9279
* 260 1
= 9885 4174
spec 66 389 1516
spec 9886 1 9887
refl 9882
law 9889
subst 9884 3545 2813 9888 9890
+ 1 9879
= 9880 9892
= 9878 1
* 127 2813
* 389 975
= 9896 1
* 3458 389
* 390 1
* 5 3545
= 9899 9900
spec 85 127 4304
spec 9901 389 9902
* 3540 389
* 4318 260
= 9905 4174
= 3545 2813
spec 66 127 1516
spec 9907 1 9908
refl 9904
law 9910
subst 9906 3540 3458 9909 9911
= 1 9905
* 9879 1
* 260 59
= 9914 9915
all 9916
spec 86 127 1516
spec 9917 1 9918
spec 4321 389 9919
subst 9913 9904 9895 9920 9911
subst 9897 9904 9898 9912 9921
subst 9897 9898 9243 9903 9922
* 127 3545
* 389 9879
= 9925 3545
refl 9924
law 9927
subst 9926 3545 2813 9888 9928
* 9259 1
* 389 9885
= 9930 9931
spec 9917 389 9918
spec 9932 1 9933
subst 9894 9924 9895 9929 9934
subst 9894 9895 9243 9923 9935
refl 9877
law 9937
subst 9893 9876 9243 9936 9938
subst 9881 9882 9371 9891 9939
* 9367 1
+ 9930 9885
= 9941 9942
* 9526 1
* 9297 1
+ 9945 59
= 9944 9946
all 9947
spec 80 9242 1516
spec 9948 389 9949
spec 9943 1 9950
subst 9875 9877 9371 9940 9951
refl 9872
law 9953
subst 9874 9867 9371 9952 9954
+ 1 9869
= 9870 9956
spec 56 1 1516
refl 9868
law 9959
subst 9957 55 1 9958 9960
subst 9871 9872 9372 9955 9961
* 9368 1
+ 55 9941
= 9963 9964
spec 9576 9363 9577
spec 9965 1 9966
subst 9866 9868 9372 9962 9967
= 9234 64
subst 9969 7439 9364 9609 9237
subst 9863 9864 9372 9968 9970
refl 9860
law 9972
subst 9862 8022 9372 9971 9973
+ 1 9234
= 9240 9975
= 9231 1
= 9231 8196
= 9230 1
= 9230 70
refl 9224
law 9981
subst 9980 7439 9364 9609 9982
subst 9979 9398 9254 9443 9983
refl 9225
law 9985
subst 9978 9224 9254 9984 9986
subst 9977 9282 9247 9319 9987
+ 9225 8022
refl 9989
law 9990
subst 9976 9225 9247 9988 9991
subst 9241 9860 9625 9974 9992
subst 9241 9625 9250 9859 9993
subst 9241 9250 9218 9624 9994
subst 9233 8022 17 9239 9995
subst 9223 9225 260 9229 9996
mp 9219 9220 9997
intro 9998
mp 9216 1516 9999
intro 10000
gen 10001
mp 9210 1516 10002
intro 10003
dne 10004
mp 9207 1516 10005
intro 10006
gen 10007
mp 630 9202 10008
intro 10009
dne 10010
mp 644 9196 10011
intro 10012
intro 10013
intro 10014
gen 10015
gen 10016
gen 10017
gen 10018
gen 10019
mp 654 9189 10020
intro 10021
+ 4022 17
* 308 10023
+ 112 10024
= 10025 1
* 1 1393
* 17 112
* 1 10028
* 112 112
* 17 10030
* 1 10031
+ 17 10028
+ 5 10033
+ 10032 10034
+ 10029 10035
+ 10027 10036
+ 64 10037
* 5 10023
+ 10039 112
* 10040 306
+ 10041 17
= 1 10042
= 10042 1
+ 10032 10033
+ 10029 10045
+ 10027 10046
+ 64 10047
+ 10048 5
* 5 17
* 5 5805
* 112 127
* 5 10052
* 127 127
* 112 10054
* 5 10055
+ 112 10052
+ 10056 10057
+ 10053 10058
+ 10051 10059
+ 10050 10060
+ 10061 17
= 10062 1
+ 10047 5
+ 64 10064
+ 10060 17
+ 10050 10066
+ 10050 1
= 10067 10068
= 10066 1
+ 10046 5
+ 10027 10071
+ 10059 17
+ 10051 10073
+ 10051 1
= 10074 10075
= 10073 1
+ 10045 5
+ 10029 10078
+ 10058 17
+ 10053 10080
+ 10053 1
= 10081 10082
= 10080 1
+ 10033 5
+ 10032 10085
+ 10057 17
+ 10056 10087
+ 10056 1
= 10088 10089
= 10087 1
+ 5 10028
+ 17 10092
+ 112 25
+ 17 113
= 10094 10095
spec 4439 5 4440
spec 10096 10028 10097
+ 10028 5
+ 17 10099
+ 10052 17
+ 112 10101
= 10102 113
+ 10052 1
+ 1 10052
= 10104 10105
spec 15 10028 1516
spec 10106 5 10107
refl 10100
law 10109
subst 10103 10099 10092 10108 10110
+ 10057 1
+ 112 10104
= 10112 10113
spec 4458 10028 4459
spec 10114 5 10115
subst 10091 10100 10093 10111 10116
subst 10091 10093 10034 10098 10117
refl 10086
law 10119
subst 10090 10085 10034 10118 10120
+ 10058 1
+ 10056 10112
= 10122 10123
* 389 389
* 127 10125
* 17 10126
+ 10127 5
+ 10128 1
+ 10127 8
= 10129 10130
all 10131
spec 23 10032 1516
spec 10132 10033 10133
spec 10124 5 10134
subst 10084 10086 10035 10121 10135
refl 10079
law 10137
subst 10083 10078 10035 10136 10138
+ 10059 1
+ 10053 10122
= 10140 10141
* 17 9242
+ 10143 5
+ 10144 1
+ 10143 8
= 10145 10146
all 10147
spec 23 10029 1516
spec 10148 10045 10149
spec 10142 5 10150
subst 10077 10079 10036 10139 10151
refl 10072
law 10153
subst 10076 10071 10036 10152 10154
+ 10060 1
+ 10051 10140
= 10156 10157
* 17 935
+ 10159 5
+ 10160 1
+ 10159 8
= 10161 10162
all 10163
spec 23 10027 1516
spec 10164 10046 10165
spec 10158 5 10166
subst 10070 10072 10037 10155 10167
refl 10065
law 10169
subst 10069 10064 10037 10168 10170
+ 10061 1
+ 10050 10156
= 10172 10173
+ 10099 1
+ 10028 8
= 10175 10176
all 10177
spec 23 64 1516
spec 10178 10047 10179
spec 10174 5 10180
subst 10063 10065 10038 10171 10181
= 10042 42
= 10041 1
+ 10029 17
+ 64 10185
* 10186 4375
+ 10053 112
+ 10050 10188
* 10189 4431
= 10190 1
+ 64 10027
+ 10192 10046
+ 10050 10051
+ 10194 1
+ 10050 10075
= 10195 10196
spec 10178 10027 10179
spec 10197 10046 10198
* 64 4375
* 10185 4375
+ 10200 10201
* 10050 4431
* 10188 4431
+ 10203 10204
= 10205 1
+ 10192 10201
+ 10194 10204
= 10208 10195
= 10204 1
+ 10029 10032
+ 10211 10033
+ 10053 10056
+ 10213 1
+ 10053 10089
= 10214 10215
spec 10148 10032 10149
spec 10216 10033 10217
* 10029 4375
* 17 4375
+ 10219 10220
* 10053 4431
* 112 4431
+ 10222 10223
= 10224 1
+ 10211 10220
+ 10213 10223
= 10227 10214
= 10223 1
+ 9411 10028
* 112 51
+ 10231 10052
= 10232 10105
spec 53 17 1516
refl 10230
law 10235
subst 10233 9411 17 10234 10236
* 112 233
+ 10231 435
= 10238 10239
* 127 8
+ 3615 3540
= 10241 10242
all 10243
spec 74 17 1516
spec 10244 51 10245
spec 10240 112 10246
subst 10229 10230 10033 10237 10247
refl 10226
law 10249
subst 10228 10220 10033 10248 10250
+ 1 10223
= 10224 10252
= 10222 1
* 10029 51
* 10029 112
+ 10255 10256
* 10053 51
* 10053 127
+ 10258 10259
= 10260 1
+ 10029 10256
+ 10053 10259
= 10263 10082
= 10259 1
* 10028 112
* 1 10266
* 10052 127
* 5 10268
= 10269 59
* 10052 1
* 112 3540
= 10271 10272
all 4317
spec 86 17 1516
spec 10274 112 10275
spec 10273 112 10276
refl 10267
law 10278
subst 10270 10266 10031 10277 10279
* 10053 1
* 5 10271
= 10281 10282
spec 85 10028 4304
spec 10283 112 10284
subst 10265 10267 10032 10280 10285
refl 10262
law 10287
subst 10264 10256 10032 10286 10288
+ 1 10259
= 10260 10290
spec 53 10029 1516
refl 10257
law 10293
subst 10291 10255 10029 10292 10294
subst 10261 10262 10211 10289 10295
* 10053 233
+ 10258 10281
= 10297 10298
* 10143 8
* 10143 5
* 10143 1
+ 10301 10302
= 10300 10303
all 10304
spec 74 10029 1516
spec 10305 51 10306
spec 10299 112 10307
subst 10254 10257 10211 10296 10308
refl 10221
law 10310
subst 10253 10219 10211 10309 10311
subst 10225 10226 10212 10251 10312
* 10188 1
+ 10281 435
= 10314 10315
* 10144 1
+ 10302 59
= 10317 10318
all 10319
spec 80 10029 1516
spec 10320 17 10321
spec 10316 4375 10322
subst 10210 10221 10212 10313 10323
subst 10210 10212 10046 10218 10324
refl 10207
law 10326
subst 10209 10201 10046 10325 10327
+ 1 10204
= 10205 10329
= 10203 1
* 64 51
* 64 112
+ 10332 10333
* 10050 51
* 10050 127
+ 10335 10336
= 10337 1
+ 64 10333
+ 10050 10336
= 10340 10068
* 10050 1
* 5 70
= 10342 10343
spec 85 5 4304
spec 10344 112 10345
refl 10339
law 10347
subst 10341 10333 10027 10346 10348
+ 1 10336
= 10337 10350
spec 53 64 1516
refl 10334
law 10353
subst 10351 10332 64 10352 10354
subst 10338 10339 10192 10349 10355
* 10050 233
+ 10335 10342
= 10357 10358
* 10028 8
* 10028 5
* 10028 1
+ 10361 10362
= 10360 10363
all 10364
spec 74 64 1516
spec 10365 51 10366
spec 10359 112 10367
subst 10331 10334 10192 10356 10368
refl 10202
law 10370
subst 10330 10200 10192 10369 10371
subst 10206 10207 10193 10328 10372
* 10189 1
+ 10342 10314
= 10374 10375
* 10099 1
+ 10362 59
= 10377 10378
all 10379
spec 80 64 1516
spec 10380 10185 10381
spec 10376 4375 10382
subst 10191 10202 10193 10373 10383
subst 10191 10193 10048 10199 10384
* 10186 304
* 10189 306
= 10387 10374
= 306 1
spec 9802 51 9803
= 1 4443
= 4443 1
= 9587 193
add0 112
law 10394
refl 4410
law 10396
subst 10393 4148 112 10395 10397
addS 112 0
law 10399
subst 10392 4410 304 10398 10400
refl 4406
law 10402
subst 10391 4406 304 10401 10403
subst 10389 4406 4375 10390 10404
refl 10386
law 10406
subst 10388 304 4375 10405 10407
* 1 306
= 10041 10409
= 10040 1
+ 64 10029
+ 10412 17
+ 10050 10053
+ 10414 1
+ 10050 10082
= 10415 10416
spec 10178 10029 10179
spec 10417 17 10418
= 10040 4402
= 10039 1
* 1 10092
* 5 25
+ 10050 59
= 10423 10424
spec 73 5 9461
spec 10425 10028 10426
= 10039 59
= 10023 1
= 10023 42
spec 4308 17 4309
refl 610
law 10432
subst 10430 518 10028 10431 10433
subst 10429 10099 10092 10108 10434
refl 613
law 10436
subst 10428 610 10092 10435 10437
subst 10421 10422 10412 10427 10438
refl 614
law 10440
subst 10420 613 10412 10439 10441
subst 10411 10413 10186 10419 10442
refl 615
law 10444
subst 10410 614 10186 10443 10445
subst 10184 10386 10187 10408 10446
subst 10184 10187 10048 10385 10447
refl 616
law 10449
subst 10183 615 10048 10448 10450
subst 10044 10049 10038 10182 10451
subst 10043 616 10038 10452 10450
+ 10032 10092
+ 10029 10454
+ 10027 10455
+ 64 10456
+ 17 10457
+ 17 10052
+ 10056 10459
+ 10053 10460
+ 10051 10461
+ 10050 10462
+ 112 10463
= 10464 1
+ 17 10456
+ 64 10466
+ 112 10462
+ 10050 10468
= 10469 10068
= 10468 1
+ 17 10455
+ 10027 10472
+ 112 10461
+ 10051 10474
= 10475 10075
= 10474 1
+ 17 10454
+ 10029 10478
+ 112 10460
+ 10053 10480
= 10481 10082
= 10480 1
+ 10032 10093
+ 112 10459
+ 10056 10485
= 10486 10089
refl 10484
law 10488
subst 10487 10093 10034 10098 10489
+ 112 10089
+ 10056 113
= 10491 10492
spec 4439 10032 4440
spec 10493 10092 10494
subst 10483 10484 10035 10490 10495
refl 10479
law 10497
subst 10482 10478 10035 10496 10498
+ 112 10082
+ 10053 113
= 10500 10501
spec 4439 10029 4440
spec 10502 10454 10503
subst 10477 10479 10036 10499 10504
refl 10473
law 10506
subst 10476 10472 10036 10505 10507
+ 112 10075
+ 10051 113
= 10509 10510
spec 4439 10027 4440
spec 10511 10455 10512
subst 10471 10473 10037 10508 10513
refl 10467
law 10515
subst 10470 10466 10037 10514 10516
+ 112 10068
+ 10050 113
= 10518 10519
spec 4439 64 4440
spec 10520 10456 10521
subst 10465 10467 10038 10517 10522
= 10025 113
= 10024 1
+ 1 1080
+ 51 10526
* 10527 10092
+ 5 338
+ 51 10529
* 10530 10459
= 10531 1
+ 10027 10211
+ 64 10533
+ 10092 10534
+ 10051 10213
+ 10050 10536
+ 10459 10537
= 10538 1
+ 10032 10028
+ 10029 10540
+ 10027 10541
+ 64 10542
+ 5 10543
+ 10056 10052
+ 10053 10545
+ 10051 10546
+ 10050 10547
+ 17 10548
= 10549 1
+ 5 10542
+ 64 10551
+ 17 10547
+ 10050 10553
= 10554 10068
= 10553 1
+ 5 10541
+ 10027 10557
+ 17 10546
+ 10051 10559
= 10560 10075
= 10559 1
+ 5 10540
+ 10029 10563
+ 17 10545
+ 10053 10565
= 10566 10082
+ 17 10089
+ 10056 25
= 10568 10569
spec 9656 10032 9657
spec 10570 10028 10571
refl 10564
law 10573
subst 10567 10563 10454 10572 10574
+ 17 10082
+ 10053 25
= 10576 10577
spec 9656 10029 9657
spec 10578 10540 10579
subst 10562 10564 10455 10575 10580
refl 10558
law 10582
subst 10561 10557 10455 10581 10583
+ 17 10075
+ 10051 25
= 10585 10586
spec 9656 10027 9657
spec 10587 10541 10588
subst 10556 10558 10456 10584 10589
refl 10552
law 10591
subst 10555 10551 10456 10590 10592
+ 17 10068
+ 10050 25
= 10594 10595
spec 9656 64 9657
spec 10596 10542 10597
subst 10550 10552 10457 10593 10598
+ 10028 10534
+ 5 10600
+ 10052 10537
+ 17 10602
= 10603 25
= 10602 1
+ 10028 10533
+ 64 10606
+ 10052 10536
+ 10050 10608
= 10609 10068
= 10608 1
+ 10028 10211
+ 10027 10612
+ 10052 10213
+ 10051 10614
= 10615 10075
= 10614 1
+ 10028 10032
+ 10029 10618
+ 10052 10056
+ 10053 10620
= 10621 10082
spec 10106 10032 10107
refl 10619
law 10624
subst 10622 10618 10540 10623 10625
+ 10052 10082
+ 10053 10104
= 10627 10628
+ 9242 8
+ 9242 1
+ 5 10631
= 10630 10632
all 10633
spec 34 10028 1516
spec 10634 10029 10635
spec 10629 10032 10636
subst 10617 10619 10541 10626 10637
refl 10613
law 10639
subst 10616 10612 10541 10638 10640
+ 10052 10075
+ 10051 10104
= 10642 10643
spec 10634 10027 10635
spec 10644 10211 10645
subst 10611 10613 10542 10641 10646
refl 10607
law 10648
subst 10610 10606 10542 10647 10649
+ 10052 10068
+ 10050 10104
= 10651 10652
spec 10634 64 10635
spec 10653 10533 10654
subst 10605 10607 10543 10650 10655
refl 10601
law 10657
subst 10604 10600 10543 10656 10658
+ 10459 1
+ 17 10104
= 10660 10661
spec 9315 10028 9316
spec 10662 10534 10663
subst 10539 10601 10544 10659 10664
subst 10539 10544 10457 10599 10665
* 51 10092
* 10526 10092
+ 10667 10668
* 51 10459
* 10529 10459
+ 10670 10671
= 10672 1
+ 10092 10668
+ 10459 10671
= 10675 10660
= 10671 1
+ 10027 10032
+ 10412 10678
+ 10051 10056
+ 10414 10680
= 10681 1
+ 10029 10678
+ 64 10683
+ 10053 10680
+ 10050 10685
= 10686 10068
+ 10053 10075
+ 10051 10082
= 10688 10689
+ 10143 1
+ 5 10691
= 10146 10692
all 10693
spec 34 10029 1516
spec 10694 10027 10695
spec 10690 10032 10696
refl 10684
law 10698
subst 10687 10683 10533 10697 10699
spec 10417 10678 10418
subst 10682 10684 10534 10700 10701
* 1080 10092
+ 10422 10703
* 5 10459
* 338 10459
+ 10705 10706
= 10707 1
+ 10412 10703
+ 10414 10706
= 10710 10415
= 10706 1
* 1080 5
* 1080 10028
+ 10713 10714
* 338 17
* 338 10052
+ 10716 10717
= 10718 1
+ 10027 10714
+ 10051 10717
= 10721 10075
= 10717 1
* 112 10028
* 1 10724
* 127 10052
* 5 10726
= 10727 59
= 10726 1
* 518 112
* 4022 127
= 10731 3458
refl 10730
law 10733
subst 10732 518 10028 10431 10734
= 1 10731
* 4022 1
* 127 435
= 10737 10738
spec 4322 17 4323
spec 10739 112 10740
subst 10736 10730 10724 10741 10734
subst 10729 10730 10266 10735 10742
subst 10729 10266 10031 10277 10743
refl 10725
law 10745
subst 10728 10724 10031 10744 10746
spec 4303 10028 4305
subst 10723 10725 10032 10747 10748
refl 10720
law 10750
subst 10722 10714 10032 10749 10751
+ 1 10717
= 10718 10753
= 10716 1
* 1 148
* 5 146
= 10757 59
spec 4308 5 4309
refl 10756
law 10760
subst 10758 148 1393 10759 10761
spec 4303 5 4305
subst 10755 10756 10027 10762 10763
refl 10715
law 10765
subst 10754 10713 10027 10764 10766
subst 10719 10720 10678 10752 10767
* 338 25
+ 10716 4301
= 10769 10770
* 17 389
* 10772 8
* 10772 5
* 10772 1
+ 10774 10775
= 10773 10776
all 10777
spec 74 1080 1516
spec 10778 5 10779
spec 10771 10028 10780
subst 10712 10715 10678 10768 10781
refl 10709
law 10783
subst 10711 10703 10678 10782 10784
+ 1 10706
= 10707 10786
refl 10704
law 10788
subst 10787 10422 10412 10427 10789
subst 10708 10709 10679 10785 10790
* 10529 1
+ 59 4301
= 10792 10793
spec 79 1080 9487
spec 10794 10092 10795
subst 10677 10704 10679 10791 10796
subst 10677 10679 10534 10702 10797
refl 10674
law 10799
subst 10676 10668 10534 10798 10800
+ 1 10671
= 10672 10802
= 10670 1
* 51 10028
+ 245 10805
* 51 10052
+ 1813 10807
= 10808 1
+ 5 10805
+ 17 10807
= 10811 25
spec 56 10028 1516
refl 10810
law 10814
subst 10812 10805 10028 10813 10815
+ 1 10807
= 10808 10817
refl 10806
law 10819
subst 10818 245 5 1829 10820
subst 10809 10810 10092 10816 10821
* 51 25
+ 1813 55
= 10823 10824
* 51 8
+ 245 55
= 10826 10827
all 10828
spec 74 51 1516
spec 10829 5 10830
spec 10825 10028 10831
subst 10804 10806 10092 10822 10832
refl 10669
law 10834
subst 10803 10667 10092 10833 10835
subst 10673 10674 10535 10801 10836
* 10530 1
+ 55 10792
= 10838 10839
spec 9576 10526 9577
spec 10840 10092 10841
subst 10532 10669 10535 10837 10842
subst 10532 10535 10457 10666 10843
* 10527 610
* 10530 10023
= 10846 10838
refl 10845
law 10848
subst 10847 610 10092 10435 10849
* 1 10023
= 10024 10851
= 308 1
+ 10526 51
+ 10529 51
= 10855 1
+ 51 1080
+ 1 10857
+ 5 233
+ 51 8
= 10859 10860
spec 34 1 1516
spec 33 51 10862
spec 10861 1080 10863
+ 1080 51
+ 1 10865
+ 338 51
+ 5 10867
= 10868 8
+ 338 1
+ 1 338
= 10870 10871
spec 15 1080 1516
spec 10872 51 10873
refl 10866
law 10875
subst 10869 10865 10857 10874 10876
+ 10529 1
+ 5 10870
= 10878 10879
spec 22 1080 9357
spec 10880 51 10881
subst 10856 10866 10858 10877 10882
subst 10856 10858 10527 10864 10883
s 10526
= 1 10855
+ 10526 0
s 10887
+ 10529 0
s 10889
= 10890 193
add0 10526
law 10892
refl 10888
law 10894
subst 10891 10887 10526 10893 10895
addS 10526 0
law 10897
subst 10856 10888 10885 10896 10898
refl 10854
law 10900
subst 10886 10854 10885 10899 10901
= 308 193
= 307 1
* 4375 1
* 4431 5
= 10906 1
+ 55 435
+ 245 3615
= 10909 1
+ 1 435
+ 5 3615
= 10912 8
refl 10911
law 10914
subst 10913 435 1080 4310 10915
+ 1 3615
= 10909 10917
refl 10908
law 10919
subst 10918 55 1 9958 10920
subst 10910 10911 10526 10916 10921
* 4431 1
+ 55 3540
= 10923 10924
spec 9576 112 9577
spec 10925 1 10926
subst 10907 10908 10526 10922 10927
= 307 64
refl 473
law 10930
subst 10929 304 4375 10405 10931
subst 10904 10905 10526 10928 10932
refl 609
law 10934
subst 10903 473 10526 10933 10935
subst 10853 10885 10854 10902 10936
subst 10853 10854 10527 10884 10937
refl 611
law 10939
subst 10852 609 10527 10938 10940
subst 10525 10845 10528 10850 10941
subst 10525 10528 10457 10844 10942
refl 612
law 10944
subst 10524 611 10457 10943 10945
subst 10026 10458 10038 10523 10946
subst 10026 10038 616 10453 10947
gen 10948
gen 10949
gen 10950
gen 10951
mp 621 10022 10952
intro 10953
imp 588 8762
all 10955
imp 10956 89
all 10957
imp 10958 89
imp 204 10959
all 10960
spec 10960 1 1516
spec 92 1 1516
mp 92 10962 10963
intro 10964
imp 472 8762
all 10966
imp 10967 89
all 10968
imp 10969 89
imp 219 10970
imp 10960 10971
all 10972
= 7 0
imp 10974 89
all 10975
imp 10976 89
imp 10977 599
all 10978
imp 10979 89
all 10980
imp 10981 89
imp 97 10982
ind 10960
* 6 112
s 10985
* 10986 1
* 266 0
s 10988
= 10987 10989
imp 10990 89
all 10991
imp 10992 89
imp 10977 10993
all 10994
spec 10980 0 1516
spec 181 1 1516
imp 97 186
imp 388 10998
imp 108 2391
imp 1359 11000
all 11001
spec 125 193 1516
spec 11002 0 11003
spec 10999 1 11004
mp 10977 11005 1516
spec 97 1 1516
mp 97 11006 11007
mp 180 10997 11008
intro 11009
dne 11010
intro 11011
gen 11012
mp 10995 10996 11013
intro 11014
intro 11015
mp 10983 10984 11016
spec 7981 5 7982
mp 102 11018 7984
mp 219 11019 1516
mp 204 1516 11020
= 7 306
imp 11022 89
all 11023
imp 11024 89
* 7470 17
s 11026
= 8772 11027
imp 11028 89
all 11029
imp 11030 89
imp 11025 11031
all 11032
imp 11033 89
all 11034
imp 11035 89
* 549 5
= 11037 8984
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
= 113 112
imp 11044 89
all 11045
imp 11046 89
* 678 5
= 11048 8995
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 8753 11055
imp 8923 11056
imp 7468 11057
imp 1263 11058
imp 2014 7514
imp 369 11060
all 11061
* 825 5
s 9020
= 11063 11064
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 219 11071
imp 7591 11072
imp 11062 11073
imp 2052 11074
all 11075
= 59 280
imp 11077 89
all 11078
imp 11079 89
imp 533 11080
imp 369 11081
all 11082
* 857 5
* 6729 1
s 11085
= 11084 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 219 11093
imp 544 11094
imp 11083 11095
imp 2156 11096
all 11097
all 11098
spec 565 112 1516
spec 11099 17 11100
spec 11076 17 11101
spec 11059 5 11102
mp 529 11103 1516
mp 540 11104 1516
spec 92 17 1516
mp 11047 11105 11106
mp 879 11107 1516
= 7 723
imp 11109 89
all 11110
imp 11111 89
* 9125 17
s 11113
= 9157 11114
imp 11115 89
all 11116
imp 11117 89
imp 11112 11118
all 11119
imp 11120 89
all 11121
imp 11122 89
= 7 927
imp 11124 89
all 11125
imp 11126 89
* 7731 1
* 7762 17
s 11129
= 11128 11130
imp 11131 89
all 11132
imp 11133 89
imp 11127 11134
all 11135
imp 11136 89
all 11137
imp 11138 89
* 127 11114
+ 11140 17
* 9125 11141
s 11142
= 9157 11143
imp 11144 89
all 11145
imp 11146 89
imp 11112 11147
all 11148
* 17 8984
+ 11150 1
spec 11137 11151 1516
* 857 1
= 11153 5
imp 11154 89
all 11155
imp 11156 89
s 9234
* 8821 11158
* 112 11158
+ 11160 5
* 7470 11161
s 11162
= 1 11143
* 9125 1
s 11165
* 127 11166
+ 11167 1
* 9125 11168
s 11169
* 9127 11166
= 11170 11171
* 7762 1
s 11173
* 5 11174
+ 11175 1
* 7762 11176
s 11177
* 7762 5
s 11179
* 11180 11174
= 11178 11181
all 11182
spec 576 7470 1516
spec 11183 112 11184
spec 11172 5 11185
refl 11163
law 11187
subst 11164 11163 11159 11186 11188
= 1 127
imp 11190 89
* 9127 11114
= 9157 11192
imp 11193 89
all 11194
imp 11195 89
* 7762 389
s 11197
= 11153 11198
imp 11199 89
all 11200
imp 11201 89
* 11198 5
= 11153 11203
imp 11204 89
all 11205
imp 11206 89
imp 11202 11207
= 9077 17
imp 11209 89
all 11210
imp 11211 89
= 9077 69
imp 11213 89
all 11214
imp 11215 89
imp 11212 11216
all 11217
* 193 260
s 11219
spec 446 11220 1516
spec 11218 8821 11221
spec 11208 11158 11222
= 11128 11198
imp 11224 89
all 11225
imp 11226 89
imp 9154 11227
spec 11228 1 1516
spec 210 1 1516
spec 209 127 11230
spec 449 1 1516
spec 448 127 11232
mp 11112 11233 1516
mp 1333 11231 11234
mp 11191 11235 1516
mp 2560 11229 11236
mp 9161 11223 11237
mp 11196 1516 11238
intro 11239
* 7762 112
s 11241
* 11198 11242
= 11128 11243
imp 11244 89
all 11245
imp 11246 89
subst 2568 1 127 1516 2639
* 927 280
s 11249
* 11250 1
= 11251 5
imp 11252 89
all 11253
imp 11254 89
* 11158 8821
= 1 11192
* 9127 1
* 1 9127
= 11258 11259
spec 66 8821 1516
spec 11260 11158 11261
refl 11159
law 11263
subst 11257 11159 11256 11262 11264
* 6699 1
= 11266 11114
imp 11267 89
all 11268
imp 11269 89
= 11251 11242
imp 11271 89
all 11272
imp 11273 89
* 11242 5
= 11251 11275
imp 11276 89
all 11277
imp 11278 89
imp 11274 11279
* 2085 862
s 11281
* 11282 1
= 11283 17
imp 11284 89
all 11285
imp 11286 89
= 11283 69
imp 11288 89
all 11289
imp 11290 89
imp 11287 11291
all 11292
spec 446 6670 1516
spec 11293 11158 11294
spec 11280 8821 11295
* 6670 17
= 11297 11158
spec 11268 17 1516
mp 11298 11299 1516
intro 11300
mp 11270 11296 11301
subst 11255 11256 11159 11265 11302
subst 11247 127 1 11248 11303
mp 11196 1516 11304
intro 11305
mp 11191 11240 11306
intro 11307
dne 11308
subst 11157 11159 11163 11189 11309
intro 11310
gen 11311
mp 11149 11152 11312
intro 11313
mp 11139 1516 11314
intro 11315
gen 11316
mp 11040 1516 11317
intro 11318
dne 11319
mp 11123 1516 11320
intro 11321
gen 11322
mp 11043 11108 11323
intro 11324
dne 11325
mp 11036 1516 11326
intro 11327
gen 11328
mp 10958 11021 11329
intro 11330
dne 11331
intro 11332
intro 11333
gen 11334
mp 10973 11017 11335
mp 10961 10965 11336
intro 11337
intro 11338
gen 11339
gen 11340
mp 608 10954 11341
intro 11342
s 148
* 17 11344
+ 11345 5
* 112 11346
s 11347
= 11348 1
* 17 17
* 5 11350
* 1 11351
+ 5636 10050
+ 11352 11353
+ 51 11354
s 518
* 11356 11344
= 1 11357
= 11357 1
+ 51 10050
+ 51 5636
* 11360 11361
+ 51 10028
+ 51 1393
* 11363 11364
= 11365 1
+ 11352 10050
+ 11361 11367
* 5 10031
+ 11369 10028
+ 11364 11370
= 11371 1
+ 5636 11367
+ 51 11373
+ 1393 11370
+ 51 11375
= 11376 233
+ 11369 1
+ 1393 11378
+ 1393 1
+ 11369 11380
= 11379 11381
+ 5805 8
+ 5805 1
+ 5 11384
= 11383 11385
all 11386
spec 34 5636 1516
spec 11387 11352 11388
spec 11382 10050 11389
refl 11374
law 11391
subst 11377 11373 11354 11390 11392
+ 11364 1
+ 51 11380
= 11394 11395
+ 9572 1
= 11397 10860
all 11398
spec 23 51 1516
spec 11399 5636 11400
spec 11396 11367 11401
subst 11372 11374 11355 11393 11402
* 51 11361
* 10050 11361
+ 11404 11405
* 51 11364
* 10028 11364
+ 11407 11408
= 11409 1
+ 11361 11405
+ 11364 11408
= 11412 11394
= 11408 1
+ 10050 11352
+ 10028 1
+ 1 10028
= 11416 11417
spec 15 10050 1516
spec 11418 11352 11419
* 10050 5636
+ 10335 11421
* 10028 51
* 10028 1393
+ 11423 11424
= 11425 1
+ 10050 11421
+ 10028 11424
= 11428 11416
= 11424 1
* 1 11350
* 5 11431
* 5 10030
* 17 11433
= 11434 1
* 64 11350
spec 10344 11350 10345
* 59 11350
* 69 10030
* 1 10030
= 11439 11440
= 70 5636
spec 66 5 1516
spec 11442 1 11443
refl 11438
law 11445
subst 11441 59 64 11444 11446
= 1 11439
* 148 1
* 112 59
= 11449 11450
all 11451
spec 86 5 1516
spec 11452 1 11453
spec 84 11350 11454
subst 11448 11438 11432 11455 11446
subst 11435 11438 11436 11447 11456
subst 11435 11436 11352 11437 11457
* 17 5636
* 5 11459
* 112 1393
* 17 11461
= 11462 70
= 11461 1
* 5636 17
* 1393 1
* 5 435
= 11466 11467
spec 85 17 4304
spec 11468 17 11469
* 70 17
* 148 112
= 11472 1080
= 435 1080
spec 66 17 1516
spec 11474 1 11475
refl 11471
law 11477
subst 11473 70 5636 11476 11478
= 1 11472
spec 10274 1 10275
spec 11451 17 11481
subst 11480 11471 11459 11482 11478
subst 11464 11471 11465 11479 11483
subst 11464 11465 11431 11470 11484
refl 11460
law 11486
subst 11463 11459 11431 11485 11487
* 17 435
= 10362 11489
spec 11452 17 11453
spec 11490 5636 11491
subst 11430 11460 11432 11488 11492
subst 11430 11432 11352 11458 11493
refl 11427
law 11495
subst 11429 11421 11352 11494 11496
+ 1 11424
= 11425 11498
spec 53 10050 1516
refl 11422
law 11501
subst 11499 10335 10050 11500 11502
subst 11426 11427 11415 11497 11503
* 10028 233
+ 11423 10362
= 11505 11506
* 10052 8
* 10052 5
+ 11509 10271
= 11508 11510
all 11511
spec 74 10050 1516
spec 11512 51 11513
spec 11507 5636 11514
subst 11414 11422 11415 11504 11515
subst 11414 11415 11367 11420 11516
refl 11411
law 11518
subst 11413 11405 11367 11517 11519
+ 1 11408
= 11409 11521
= 11407 1
* 51 51
* 51 5636
+ 11524 11525
* 51 1393
+ 11524 11527
= 11528 1
+ 51 11525
+ 51 11527
= 11531 233
spec 56 5636 1516
refl 11530
law 11534
subst 11532 11525 5636 11533 11535
+ 1 11527
= 11528 11537
spec 56 51 1516
refl 11526
law 11540
subst 11538 11524 51 11539 11541
subst 11529 11530 11361 11536 11542
* 51 233
+ 11524 55
= 11544 11545
spec 10829 51 10830
spec 11546 5636 11547
subst 11523 11526 11361 11543 11548
refl 11406
law 11550
subst 11522 11404 11361 11549 11551
subst 11410 11411 11368 11520 11552
* 11363 1
+ 55 10362
= 11554 11555
spec 9576 10050 9577
spec 11556 11361 11557
subst 11366 11406 11368 11553 11558
subst 11366 11368 11355 11403 11559
* 11360 567
* 11363 11344
= 11562 11554
= 11344 1
+ 5636 51
+ 1 1393
= 11380 11566
spec 15 5636 1516
spec 11567 51 11568
s 5636
+ 1393 51
= 1 11571
= 11571 1
+ 5636 0
s 11574
+ 1393 0
s 11576
= 11577 193
add0 5636
law 11579
refl 11575
law 11581
subst 11578 11574 5636 11580 11582
addS 5636 0
law 11584
subst 11573 11575 11570 11583 11585
refl 11565
law 11587
subst 11572 11565 11570 11586 11588
= 11344 193
refl 567
law 11591
subst 11590 70 5636 11476 11592
subst 11564 11570 11565 11589 11593
subst 11564 11565 11361 11569 11594
refl 11561
law 11596
subst 11563 567 11361 11595 11597
* 1 11344
= 11357 11599
= 11356 1
+ 10050 51
spec 11418 51 11419
s 10050
+ 10028 51
= 1 11605
= 11605 1
+ 10050 0
s 11608
+ 10028 0
s 11610
= 11611 193
add0 10050
law 11613
refl 11609
law 11615
subst 11612 11608 10050 11614 11616
addS 10050 0
law 11618
subst 11607 11609 11604 11617 11619
refl 11602
law 11621
subst 11606 11602 11604 11620 11622
= 11356 193
spec 11474 5 11475
refl 572
law 11626
subst 11624 69 10050 11625 11627
subst 11601 11604 11602 11623 11628
subst 11601 11602 11360 11603 11629
refl 573
law 11631
subst 11600 572 11360 11630 11632
subst 11359 11561 11362 11598 11633
subst 11359 11362 11355 11560 11634
subst 11358 573 11355 11635 11632
+ 11354 51
+ 1393 10028
+ 11369 11638
+ 11639 51
= 11640 1
+ 51 11353
+ 11352 11642
+ 11369 233
+ 51 11378
= 11644 11645
* 17 10055
+ 11647 8
+ 11647 1
+ 5 11649
= 11648 11650
all 11651
spec 34 11352 1516
spec 11652 51 11653
spec 11646 11353 11654
+ 11353 51
+ 11352 11656
+ 11638 51
+ 11369 11658
= 11659 11378
= 11658 1
+ 5636 11360
+ 1393 233
= 11663 11395
spec 11387 51 11388
spec 11664 10050 11665
+ 5636 11602
+ 1393 11605
= 11668 11380
refl 11667
law 11670
subst 11669 11602 11360 11603 11671
+ 11638 1
+ 1393 11416
= 11673 11674
+ 5805 5
+ 11676 1
= 11677 11383
all 11678
spec 23 5636 1516
spec 11679 10050 11680
spec 11675 51 11681
subst 11661 11667 11662 11672 11682
subst 11661 11662 11642 11666 11683
refl 11657
law 11685
subst 11660 11656 11642 11684 11686
+ 11639 1
+ 11369 11673
= 11688 11689
+ 11647 5
+ 11691 1
= 11692 11648
all 11693
spec 23 11352 1516
spec 11694 11353 11695
spec 11690 51 11696
subst 11641 11657 11643 11687 11697
subst 11641 11643 11355 11655 11698
s 11354
= 1 11640
+ 11354 0
s 11702
+ 11639 0
s 11704
= 11705 193
add0 11354
law 11707
refl 11703
law 11709
subst 11706 11702 11354 11708 11710
addS 11354 0
law 11712
subst 11641 11703 11700 11711 11713
refl 11637
law 11715
subst 11701 11637 11700 11714 11716
= 11348 193
= 11347 1
* 1 10050
+ 11720 5
+ 1 11721
* 17 11722
* 5 10028
+ 11724 17
+ 5 11725
* 112 11726
= 11727 1
* 17 11721
+ 70 11729
* 112 11725
+ 148 11731
= 11732 1
+ 5636 11729
+ 1393 11731
= 11735 11380
= 11731 1
* 17 11720
+ 11738 69
* 112 11724
+ 11740 518
= 11741 1
+ 11352 69
+ 11369 518
= 11744 11378
refl 11743
law 11746
subst 11745 69 10050 11625 11747
+ 1 518
= 11741 11749
= 11740 1
* 17 10050
* 1 11752
* 5 10724
= 11754 59
= 10724 1
* 10050 17
spec 11490 17 11491
* 69 17
= 10730 1080
refl 11759
law 11761
subst 11760 69 10050 11625 11762
= 1 10730
* 518 1
* 112 70
= 11765 11766
spec 10274 5 10275
spec 11767 17 11768
subst 11764 11759 11752 11769 11762
subst 11756 11759 11757 11763 11770
subst 11756 11757 11351 11758 11771
refl 11753
law 11773
subst 11755 11752 11351 11772 11774
* 5636 10050
spec 11468 10050 11469
* 70 10050
* 148 10028
= 11779 10029
refl 11778
law 11781
subst 11780 70 5636 11476 11782
= 1 11779
spec 11451 10050 11481
subst 11784 11778 11738 11785 11782
subst 11751 11778 11776 11783 11786
subst 11751 11776 11753 11777 11787
subst 11751 11753 11352 11775 11788
refl 11739
law 11790
subst 11750 11738 11352 11789 11791
subst 11742 11743 11367 11748 11792
+ 11724 1
* 112 11794
+ 11740 435
= 11795 11796
spec 10244 11720 10245
spec 11797 5 11798
subst 11737 11739 11367 11793 11799
refl 11734
law 11801
subst 11736 11729 11367 11800 11802
+ 1 11731
= 11732 11804
refl 11730
law 11806
subst 11805 70 5636 11476 11807
subst 11733 11734 11373 11803 11808
spec 10244 1 10245
spec 9424 11721 11810
subst 11728 11730 11373 11809 11811
subst 11728 11373 11354 11390 11812
= 11347 435
= 11346 1
+ 11721 1
+ 11725 5
= 11817 1
+ 11720 13
+ 11724 8
+ 5 11794
= 11820 11821
* 17 10052
+ 11823 8
+ 11823 1
+ 5 11825
= 11824 11826
all 11827
spec 34 11720 1516
spec 11828 1 11829
spec 11822 5 11830
+ 11720 8
+ 11724 18
= 11833 11794
refl 11832
law 11835
subst 11834 8 13 9614 11836
+ 11725 1
+ 11724 25
= 11838 11839
+ 11823 5
+ 11841 1
= 11842 11824
all 11843
spec 23 11720 1516
spec 11844 5 11845
spec 11840 1 11846
subst 11818 11832 11819 11837 11847
subst 11818 11819 11722 11831 11848
= 11346 13
= 11345 1
* 5 11361
* 17 11364
= 11853 1
+ 5 11720
spec 8731 11720 8732
* 5 5636
+ 9408 11857
* 17 1393
+ 9411 11859
= 11860 1
+ 5 11857
+ 17 11859
= 11863 25
= 11859 1
* 64 17
spec 10344 17 10345
* 59 17
* 69 112
= 11869 1080
refl 11868
law 11871
subst 11870 59 64 11444 11872
= 1 11869
spec 84 17 11454
subst 11874 11868 11857 11875 11872
subst 11865 11868 11866 11873 11876
subst 11865 11866 11720 11867 11877
refl 11862
law 11879
subst 11864 11857 11720 11878 11880
+ 1 11859
= 11860 11882
refl 11858
law 11884
subst 11883 9408 5 4115 11885
subst 11861 11862 11855 11881 11886
spec 9440 5636 9441
subst 11854 11858 11855 11887 11888
subst 11854 11855 11721 11856 11889
= 11345 70
refl 568
law 11892
subst 11891 567 11361 11595 11893
subst 11851 11852 11721 11890 11894
refl 569
law 11896
subst 11850 568 11721 11895 11897
subst 11815 11816 11722 11849 11898
refl 570
law 11900
subst 11814 569 11722 11899 11901
subst 11719 11723 11354 11813 11902
refl 571
law 11904
subst 11718 570 11354 11903 11905
subst 11349 11700 11637 11717 11906
subst 11349 11637 11355 11699 11907
subst 11349 11355 573 11636 11908
gen 11909
gen 11910
gen 11911
mp 577 11343 11912
intro 11913
* 6047 5
* 6670 1
s 11916
= 11915 11917
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
= 58 389
imp 11925 89
all 11926
spec 7467 193 1516
spec 425 1 1516
mp 425 11928 11929
= 113 127
imp 11931 89
all 11932
imp 11933 89
imp 794 186
imp 7318 11935
spec 11002 17 11003
spec 11936 112 11937
+ 193 5
= 11939 17
spec 586 5 1516
+ 6 17
= 11942 1
+ 51 13
+ 168 5
= 1 11945
= 11945 1
+ 4373 5
= 11948 1
+ 51 18
= 11950 233
refl 10860
law 11952
subst 11951 8 13 9614 11953
+ 4373 1
+ 51 25
= 11955 11956
spec 11399 5 11400
spec 11957 1 11958
subst 11949 10860 11944 11954 11959
= 11945 13
= 168 1
+ 5 51
spec 8731 51 8732
= 1 4401
= 4401 1
+ 5 0
s 11967
= 4409 193
add0 5
law 11970
refl 11968
law 11972
subst 11969 11967 5 11971 11973
addS 5 0
law 11975
subst 11966 11968 6 11974 11976
refl 11963
law 11978
subst 11965 11963 6 11977 11979
subst 11962 11963 9572 11964 11980
refl 7
law 11982
subst 11961 6 9572 11981 11983
subst 11947 11397 11944 11960 11984
subst 11946 7 11944 11985 11983
+ 233 5
spec 11399 1 11400
spec 11398 5 11988
= 11942 42
= 6 1
+ 1 51
spec 15 1 1516
spec 14 51 11993
= 1 11963
= 11963 1
+ 1 0
s 11997
= 11968 193
add0 1
law 12000
refl 11998
law 12002
subst 11999 11997 1 12001 12003
addS 1 0
law 12005
subst 11996 11998 193 12004 12006
refl 11992
law 12008
subst 11995 11992 193 12007 12009
subst 11991 11992 233 11994 12010
refl 11939
law 12012
subst 11990 193 233 12011 12013
subst 11943 11987 11944 11989 12014
subst 11943 11944 7 11986 12015
subst 11943 7 17 1516 12016
mp 11940 11941 12017
intro 12018
mp 588 11938 12019
mp 11934 12020 1516
mp 8753 11930 12021
* 7613 5
s 11266
= 12023 12024
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
* 6047 1
* 6046 6046
* 6046 12033
s 12034
= 12032 12035
imp 12036 89
all 12037
= 233 6046
imp 12039 89
all 12040
imp 12041 89
spec 516 545 1516
= 233 307
imp 12044 89
all 12045
imp 12046 89
imp 369 12047
imp 8931 12048
spec 433 168 1516
spec 12049 389 12050
mp 8927 12051 8962
mp 2052 12052 1516
mp 12042 12043 12053
* 723 280
s 12055
* 12056 5
s 11251
= 12057 12058
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
* 306 17
* 306 7612
* 12066 12067
+ 12068 5
* 7613 12069
= 12070 12024
imp 12071 89
all 12072
imp 12073 89
* 304 6046
* 3682 12075
+ 12076 1
spec 12063 12077 1516
* 6047 12077
* 6670 12076
s 12080
= 12079 12081
spec 12072 12076 1516
= 12070 1
* 6047 12076
+ 12085 12032
* 7613 12068
+ 12087 12023
= 12088 1
+ 12085 12035
* 7612 7612
* 7612 12091
s 12092
+ 12087 12093
= 12094 1
* 677 12076
s 12096
+ 12085 12097
* 6608 12068
s 12099
+ 12087 12100
= 12101 1
+ 6047 677
* 12103 12076
s 12104
+ 7613 6608
* 12106 12068
s 12107
* 1 12068
s 12109
= 12108 12110
= 1 6699
= 6699 1
+ 304 168
* 12114 260
s 12115
+ 306 304
* 12117 683
s 12118
= 12119 1
+ 6046 677
s 12121
= 1 12106
+ 7613 1
+ 7612 1
s 12125
= 12124 12126
spec 11 6046 1516
spec 12127 677 12128
refl 12103
law 12130
subst 12123 12103 12122 12129 12131
= 12119 193
* 12117 1
+ 730 473
= 12134 12135
+ 723 5
* 12137 1
+ 8210 59
= 12138 12139
all 12140
spec 80 304 1516
spec 12141 168 12142
spec 12136 260 12143
refl 12116
law 12145
subst 12133 12115 12121 12144 12146
subst 12120 12122 12103 12132 12147
s 4197
= 6699 12149
+ 304 17
s 12151
= 1 12117
addS 304 17
law 12154
refl 12114
law 12156
subst 12153 12114 12152 12155 12157
= 723 193
+ 306 112
= 1 12160
refl 12151
law 12162
subst 12161 12151 127 1516 12163
refl 306
law 12165
subst 12159 127 12151 12164 12166
subst 9583 12152 12114 12158 12167
refl 6670
law 12169
subst 12150 306 12114 12168 12170
subst 12113 12116 12103 12148 12171
subst 12112 6670 12103 12172 12170
refl 12105
law 12174
subst 12111 12103 6670 12173 12175
+ 12085 12096
s 12177
+ 12087 12099
s 12179
= 12180 193
= 1 12107
* 12106 1
* 7613 1
* 6608 1
+ 12184 12185
= 12183 12186
+ 12056 5
* 12188 1
* 12056 1
+ 12190 59
= 12189 12191
all 12192
spec 80 6047 1516
spec 12193 677 12194
spec 12187 12076 12195
refl 12104
law 12197
subst 12182 12104 12177 12196 12198
refl 12178
law 12200
subst 12181 12177 12104 12199 12201
addS 12085 12096
law 12203
subst 12102 12178 12105 12202 12204
subst 12102 12105 12081 12176 12205
+ 12087 193
= 12094 12207
= 1 12099
= 12099 1
* 168 3682
* 260 12075
* 12211 12212
* 683 12067
* 1 12214
= 12215 12092
* 304 12066
= 1 12217
= 12217 1
* 168 5
* 304 12220
* 304 17
* 306 12222
= 12223 730
refl 12221
law 12225
subst 12224 12220 260 1516 12226
+ 11724 1393
+ 10050 12228
+ 5 12229
= 1 12223
= 12223 1
+ 5 10050
* 4375 12233
* 4431 10033
= 12235 1
+ 12233 12228
+ 10033 1
+ 17 11416
= 12238 12239
spec 9315 10050 9316
spec 12240 12228 12241
* 51 12233
* 112 12233
+ 12243 12244
* 51 10033
* 127 10033
+ 12246 12247
= 12248 1
+ 12233 12244
+ 10033 12247
= 12251 12238
= 12247 1
+ 1393 11724
+ 1 5805
= 11384 12255
spec 15 1393 1516
spec 12256 11724 12257
* 112 10050
+ 148 12259
* 127 10028
+ 146 12261
= 12262 1
+ 1393 12259
+ 5805 12261
= 12265 11384
= 12261 1
* 5 518
* 17 4022
= 12269 70
refl 12268
law 12271
subst 12270 518 10028 10431 12272
* 1393 17
* 5805 1
* 17 3540
= 12275 12276
spec 11452 112 11453
spec 12277 17 12278
* 148 17
* 146 112
= 12281 1080
refl 12280
law 12283
subst 12282 148 1393 10759 12284
= 1 12281
* 146 1
* 127 70
= 12287 12288
spec 4322 5 4323
spec 12289 17 12290
subst 12286 12280 12259 12291 12284
subst 12267 12280 12274 12285 12292
subst 12267 12274 12268 12279 12293
subst 12267 12268 11724 12273 12294
refl 12264
law 12296
subst 12266 12259 11724 12295 12297
+ 1 12261
= 12262 12299
refl 12260
law 12301
subst 12300 148 1393 10759 12302
subst 12263 12264 12254 12298 12303
* 127 25
+ 146 3540
= 12305 12306
* 389 8
+ 4318 3545
= 12308 12309
all 12310
spec 74 112 1516
spec 12311 5 12312
spec 12307 10050 12313
subst 12253 12260 12254 12304 12314
subst 12253 12254 12228 12258 12315
refl 12250
law 12317
subst 12252 12244 12228 12316 12318
+ 1 12247
= 12248 12320
= 12246 1
* 51 10050
+ 245 12323
+ 1813 10805
= 12325 1
+ 5 12323
+ 17 10805
= 12328 25
spec 56 10050 1516
refl 12327
law 12331
subst 12329 12323 10050 12330 12332
+ 1 10805
= 12325 12334
refl 12324
law 12336
subst 12335 245 5 1829 12337
subst 12326 12327 12233 12333 12338
spec 10825 10050 10831
subst 12322 12324 12233 12339 12340
refl 12245
law 12342
subst 12321 12243 12233 12341 12343
subst 12249 12250 12237 12319 12344
spec 10925 12233 10926
subst 12236 12245 12237 12345 12346
subst 12236 12237 12230 12242 12347
* 4375 12220
* 4431 12222
= 12350 10923
= 12222 1
* 4373 5
* 4375 17
= 12354 1
+ 245 69
+ 1813 518
= 12357 1
+ 5 69
+ 17 518
= 12360 25
refl 12359
law 12362
subst 12361 69 10050 11625 12363
= 12357 11749
refl 12356
law 12366
subst 12365 245 5 1829 12367
subst 12358 12359 12233 12364 12368
= 10905 10908
spec 9576 17 9577
spec 12370 5 12371
subst 12355 12356 12233 12369 12372
= 12222 5636
refl 12220
law 12375
subst 12374 168 4373 4421 12376
subst 12352 12353 12233 12373 12377
refl 12349
law 12379
subst 12351 12220 12233 12378 12380
* 1 12222
= 12223 12382
subst 12383 304 4375 10405 12226
subst 12232 12349 12234 12381 12384
subst 12232 12234 12230 12348 12385
subst 12231 12221 12230 12386 12226
+ 5 1393
* 4373 12388
+ 17 5805
* 4375 12390
= 12391 1
+ 10050 11724
+ 12388 12393
+ 10028 11823
+ 12390 12395
= 12396 1
+ 1393 12393
+ 5 12398
+ 5805 12395
+ 17 12400
= 12401 25
= 12400 1
+ 10050 12254
+ 5805 11823
+ 10028 12405
= 12406 11416
refl 12404
law 12408
subst 12407 12254 12228 12258 12409
+ 5805 11416
+ 10028 11384
= 12411 12412
+ 935 8
+ 935 1
+ 5 12415
= 12414 12416
all 12417
spec 34 1393 1516
spec 12418 10050 12419
spec 12413 11724 12420
subst 12403 12404 12229 12410 12421
refl 12399
law 12423
subst 12402 12398 12229 12422 12424
+ 12390 1
+ 17 11384
= 12426 12427
spec 9315 1393 9316
spec 12428 12393 12429
subst 12397 12399 12230 12425 12430
* 51 12388
* 17 12388
+ 12432 12433
* 51 12390
* 112 12390
+ 12435 12436
= 12437 1
+ 12388 12433
+ 12390 12436
= 12440 12426
= 12436 1
+ 69 11859
* 112 5805
+ 518 12444
= 12445 1
+ 10050 11859
+ 10028 12444
= 12448 11416
= 12444 1
* 10050 112
spec 11490 112 11491
* 518 127
= 12453 3458
refl 11869
law 12455
subst 12454 69 10050 11625 12456
= 1 12453
spec 11767 112 11768
subst 12458 11869 11859 12459 12456
subst 12450 11869 12451 12457 12460
subst 12450 12451 11724 12452 12461
refl 12447
law 12463
subst 12449 11859 11724 12462 12464
+ 1 12444
= 12445 12466
refl 12443
law 12468
subst 12467 69 10050 11625 12469
subst 12446 12447 12393 12465 12470
* 112 25
+ 518 435
= 12472 12473
spec 10244 5 10245
spec 12474 1393 12475
subst 12442 12443 12393 12471 12476
refl 12439
law 12478
subst 12441 12433 12393 12477 12479
+ 1 12436
= 12437 12481
= 12435 1
+ 245 11527
* 51 5805
+ 1813 12485
= 12486 1
+ 5 11527
+ 17 12485
= 12489 25
spec 56 1393 1516
refl 12488
law 12492
subst 12490 11527 1393 12491 12493
+ 1 12485
= 12486 12495
refl 12484
law 12497
subst 12496 245 5 1829 12498
subst 12487 12488 12388 12494 12499
spec 10825 1393 10831
subst 12483 12484 12388 12500 12501
refl 12434
law 12503
subst 12482 12432 12388 12502 12504
subst 12438 12439 12394 12480 12505
spec 12370 12388 12371
subst 12392 12434 12394 12506 12507
subst 12392 12394 12230 12431 12508
* 4373 3682
* 4375 12066
= 12511 10905
= 12066 1
* 4375 5
* 4431 17
= 12515 1
+ 245 148
+ 1813 146
= 12518 1
+ 5 148
+ 17 146
= 12521 25
refl 12520
law 12523
subst 12522 148 1393 10759 12524
+ 1 146
= 12518 12526
refl 12517
law 12528
subst 12527 245 5 1829 12529
subst 12519 12520 12388 12525 12530
spec 10925 5 10926
subst 12516 12517 12388 12531 12532
= 12066 5636
refl 3682
law 12535
subst 12534 304 4375 10405 12536
subst 12513 12514 12388 12533 12537
refl 12510
law 12539
subst 12512 3682 12388 12538 12540
* 1 12066
= 12217 12542
refl 12211
law 12544
subst 12543 168 4373 4421 12545
subst 12219 12510 12389 12541 12546
subst 12219 12389 12230 12509 12547
subst 12219 12230 12221 12387 12548
subst 12219 12221 6046 12227 12549
subst 12218 12211 6046 12550 12545
* 7612 1
= 12552 12092
= 1 12214
= 12214 1
* 260 304
* 12556 6046
* 683 306
* 12558 7612
* 1 7612
= 12559 12560
* 683 1
= 12562 4197
spec 66 260 1516
spec 12563 304 12564
refl 12557
law 12566
subst 12561 12556 6046 12565 12567
= 1 12559
* 12558 1
* 683 730
= 12570 12571
* 280 5
* 12573 1
* 280 59
= 12574 12575
all 12576
spec 86 260 1516
spec 12577 304 12578
spec 12572 6046 12579
subst 12569 12557 12212 12580 12567
subst 12555 12557 12033 12568 12581
refl 12212
law 12583
subst 12554 12212 12033 12582 12584
refl 12034
law 12586
subst 12553 12033 12212 12585 12587
subst 12216 6046 12211 12551 12588
* 12066 1
* 6608 12590
* 12217 12562
= 12591 12592
* 6654 59
* 280 1
* 307 12595
= 12594 12596
all 12597
* 5032 59
* 1053 70
= 12599 12600
all 12601
all 12602
spec 524 168 1516
spec 12603 260 12604
spec 12598 3682 12605
spec 12593 12075 12606
subst 12210 12213 12034 12589 12607
refl 12096
law 12609
subst 12209 12096 12034 12608 12610
refl 12090
law 12612
subst 12208 12034 12096 12611 12613
subst 12095 12098 12081 12206 12614
+ 12087 1
= 12088 12616
refl 12086
law 12618
subst 12617 12032 12035 1516 12619
subst 12089 12090 12081 12615 12620
+ 12068 1
* 7613 12622
+ 12087 12184
= 12623 12624
* 12056 8
+ 12057 12190
= 12626 12627
all 12628
spec 74 6047 1516
spec 12629 12076 12630
spec 12625 1 12631
subst 12084 12086 12081 12621 12632
mp 12082 12083 12633
intro 12634
mp 12074 12078 12635
intro 12636
mp 12065 1516 12637
intro 12638
gen 12639
mp 12038 12054 12640
intro 12641
dne 12642
mp 12031 1516 12643
intro 12644
gen 12645
mp 11927 12022 12646
intro 12647
dne 12648
mp 11924 1516 12649
intro 12650
gen 12651
mp 218 1516 12652
intro 12653
dne 12654
intro 12655
intro 12656
intro 12657
intro 12658
gen 12659
gen 12660
gen 12661
gen 12662
mp 566 11914 12663
intro 12664
* 4022 69
= 12666 1
* 112 83
* 112 69
* 127 12669
= 12670 1
* 112 10343
* 146 148
= 1 12673
spec 12289 70 12290
refl 520
law 12676
subst 12674 520 12672 12675 12677
= 12670 3540
= 12669 1
* 17 148
= 1 12681
= 12681 1
= 12681 70
refl 10343
law 12685
subst 12684 70 5636 11476 12686
subst 12683 11857 11720 11878 12687
subst 12682 10343 11720 12688 12686
* 17 64
= 12259 1
* 1 69
= 12268 59
refl 12692
law 12694
subst 12693 69 10050 11625 12695
* 5636 5
spec 11468 5 11469
* 70 5
= 12280 5636
refl 12699
law 12701
subst 12700 70 5636 11476 12702
= 1 12280
spec 11451 5 11481
subst 12704 12699 12690 12705 12702
subst 12691 12699 12697 12703 12706
subst 12691 12697 12692 12698 12707
subst 12691 12692 11720 12696 12708
= 12669 435
refl 83
law 12711
subst 12710 59 64 11444 12712
subst 12680 12690 11720 12709 12713
subst 12680 11720 10343 12689 12714
refl 12668
law 12716
subst 12679 83 10343 12715 12717
subst 12671 12672 520 12678 12718
spec 10739 59 10740
subst 12667 12668 520 12719 12720
gen 12721
gen 12722
gen 12723
gen 12724
mp 525 12665 12725
intro 12726
spec 507 1 1516
mp 369 12728 1516
* 168 1
* 17 11350
s 12731
= 12730 12732
imp 12733 89
all 12734
imp 12735 89
s 59
* 6 12737
= 12738 511
spec 12734 12737 1516
s 64
* 193 12741
* 1 1
* 1 12743
s 12744
= 12742 12745
subst 3494 5 193 1516 3502
* 6 5
s 12748
* 6288 12749
= 12750 1
+ 12743 12744
+ 12743 12752
+ 12743 12753
+ 1 12754
+ 1 12755
+ 1 12756
+ 51 12757
+ 51 12758
* 193 193
* 193 12760
s 12761
* 6 6
* 6 12763
s 12764
= 1 12765
= 12765 1
+ 12758 51
+ 509 510
+ 509 12769
+ 509 12770
+ 5 12771
+ 5 12772
+ 5 12773
+ 51 12774
+ 12775 51
= 12776 1
+ 12757 51
+ 51 12778
+ 12774 51
+ 51 12780
= 12781 233
= 12780 1
+ 51 12756
+ 1 12784
spec 10861 12756 10863
+ 12756 51
+ 1 12787
+ 12773 51
+ 5 12789
= 12790 8
= 12789 1
+ 51 12755
+ 1 12793
spec 10861 12755 10863
+ 12755 51
+ 1 12796
+ 12772 51
+ 5 12798
= 12799 8
= 12798 1
+ 51 12754
+ 1 12802
spec 10861 12754 10863
+ 12754 51
+ 1 12805
+ 12771 51
+ 5 12807
= 12808 8
= 12807 1
+ 51 12753
+ 12743 12811
+ 509 233
+ 509 1
+ 51 12814
= 12813 12815
+ 11350 8
+ 11350 1
+ 5 12818
= 12817 12819
all 12820
spec 34 12743 1516
spec 12821 51 12822
spec 12816 12753 12823
+ 12753 51
+ 12743 12825
+ 12770 51
+ 509 12827
= 12828 12814
= 12827 1
+ 51 12752
+ 12743 12831
spec 12816 12752 12823
+ 12752 51
+ 12743 12834
+ 12769 51
+ 509 12836
= 12837 12814
= 12836 1
+ 51 12744
+ 12743 12840
spec 12816 12744 12823
+ 12744 51
+ 12743 12843
+ 510 51
+ 509 12845
= 12846 12814
+ 510 1
+ 1 510
= 12848 12849
spec 15 12744 1516
spec 12850 51 12851
refl 12844
law 12853
subst 12847 12843 12840 12852 12854
+ 12769 1
+ 509 12848
= 12856 12857
+ 11350 5
+ 12859 1
= 12860 12817
all 12861
spec 23 12743 1516
spec 12862 12744 12863
spec 12858 51 12864
subst 12839 12844 12841 12855 12865
subst 12839 12841 12831 12842 12866
refl 12835
law 12868
subst 12838 12834 12831 12867 12869
+ 12770 1
+ 509 12856
= 12871 12872
spec 12862 12752 12863
spec 12873 51 12874
subst 12830 12835 12832 12870 12875
subst 12830 12832 12811 12833 12876
refl 12826
law 12878
subst 12829 12825 12811 12877 12879
+ 12771 1
+ 509 12871
= 12881 12882
spec 12862 12753 12863
spec 12883 51 12884
subst 12810 12826 12812 12880 12885
subst 12810 12812 12802 12824 12886
refl 12806
law 12888
subst 12809 12805 12802 12887 12889
+ 12772 1
+ 5 12881
= 12891 12892
spec 22 12754 9357
spec 12893 51 12894
subst 12801 12806 12803 12890 12895
subst 12801 12803 12793 12804 12896
refl 12797
law 12898
subst 12800 12796 12793 12897 12899
+ 12773 1
+ 5 12891
= 12901 12902
spec 22 12755 9357
spec 12903 51 12904
subst 12792 12797 12794 12900 12905
subst 12792 12794 12784 12795 12906
refl 12788
law 12908
subst 12791 12787 12784 12907 12909
+ 12774 1
+ 5 12901
= 12911 12912
spec 22 12756 9357
spec 12913 51 12914
subst 12783 12788 12785 12910 12915
subst 12783 12785 12758 12786 12916
refl 12779
law 12918
subst 12782 12778 12758 12917 12919
+ 12775 1
+ 51 12911
= 12921 12922
spec 11399 12757 11400
spec 12923 51 12924
subst 12777 12779 12759 12920 12925
s 12758
= 1 12776
+ 12758 0
s 12929
+ 12775 0
s 12931
= 12932 193
add0 12758
law 12934
refl 12930
law 12936
subst 12933 12929 12758 12935 12937
addS 12758 0
law 12939
subst 12777 12930 12927 12938 12940
refl 12768
law 12942
subst 12928 12768 12927 12941 12943
= 12765 193
= 12764 1
+ 1 12743
+ 1 12947
+ 51 12948
* 233 12949
+ 5 509
+ 5 12951
+ 51 12952
* 9572 12953
= 12954 1
+ 1 12753
+ 12949 12956
+ 5 12770
+ 12953 12958
= 12959 1
+ 12948 12956
+ 51 12961
+ 12952 12958
+ 51 12963
= 12964 233
= 12963 1
+ 12947 12956
+ 1 12967
+ 12951 12958
+ 5 12969
= 12970 8
= 12969 1
+ 12743 12956
+ 1 12973
+ 509 12958
+ 5 12975
= 12976 8
+ 509 8
+ 5 12814
= 12978 12979
spec 12821 1 12822
spec 12980 12753 12981
refl 12974
law 12983
subst 12977 12973 12755 12982 12984
+ 12951 1
= 12986 12979
spec 22 12743 9357
spec 12987 12956 12988
subst 12972 12974 12756 12985 12989
refl 12968
law 12991
subst 12971 12967 12756 12990 12992
+ 12952 1
+ 5 12986
= 12994 12995
spec 22 12947 9357
spec 12996 12956 12997
subst 12966 12968 12757 12993 12998
refl 12962
law 13000
subst 12965 12961 12757 12999 13001
+ 12953 1
+ 51 12994
= 13003 13004
spec 11399 12948 11400
spec 13005 12956 13006
subst 12960 12962 12758 13002 13007
* 51 12949
* 1 12949
+ 13009 13010
* 51 12953
* 5 12953
+ 13012 13013
= 13014 1
+ 12949 13010
+ 12953 13013
= 13017 13003
= 13013 1
* 1 12948
+ 52 13020
* 5 12952
+ 9408 13022
= 13023 1
+ 1 13020
+ 5 13022
= 13026 8
= 13022 1
* 1 12947
+ 12743 13029
* 5 12951
+ 509 13031
= 13032 12814
* 5 8
+ 509 59
= 13034 13035
spec 73 1 9461
spec 13036 12743 13037
refl 13030
law 13039
subst 13033 13029 12752 13038 13040
spec 13036 12947 13037
subst 13028 13030 12753 13041 13042
refl 13025
law 13044
subst 13027 13020 12753 13043 13045
+ 1 13022
= 13023 13047
refl 13021
law 13049
subst 13048 52 1 9469 13050
subst 13024 13025 12956 13046 13051
spec 9476 12948 9477
subst 13019 13021 12956 13052 13053
refl 13016
law 13055
subst 13018 13010 12956 13054 13056
+ 1 13013
= 13014 13058
= 13012 1
* 51 12948
+ 11524 13061
* 51 12952
+ 11524 13063
= 13064 1
+ 51 13061
+ 51 13063
= 13067 233
= 13063 1
* 51 12947
+ 55 13070
* 51 12951
+ 245 13072
= 13073 1
+ 1 13070
+ 5 13072
= 13076 8
= 13072 1
* 51 12743
+ 55 13079
* 51 509
+ 245 13081
= 13082 1
+ 1 13079
+ 5 13081
= 13085 8
spec 56 12743 1516
refl 13084
law 13088
subst 13086 13079 12743 13087 13089
+ 1 13081
= 13082 13091
refl 13080
law 13093
subst 13092 55 1 9958 13094
subst 13083 13084 12947 13090 13095
spec 10829 1 10830
spec 10828 12743 13097
subst 13078 13080 12947 13096 13098
refl 13075
law 13100
subst 13077 13070 12947 13099 13101
+ 1 13072
= 13073 13103
refl 13071
law 13105
subst 13104 55 1 9958 13106
subst 13074 13075 12948 13102 13107
spec 10828 12947 13097
subst 13069 13071 12948 13108 13109
refl 13066
law 13111
subst 13068 13061 12948 13110 13112
+ 1 13063
= 13064 13114
refl 13062
law 13116
subst 13115 11524 51 11539 13117
subst 13065 13066 12949 13113 13118
spec 11546 12948 11547
subst 13060 13062 12949 13119 13120
refl 13011
law 13122
subst 13059 13009 12949 13121 13123
subst 13015 13016 12957 13057 13124
spec 9576 1 9577
spec 9575 12949 13126
subst 12955 13011 12957 13125 13127
subst 12955 12957 12758 13008 13128
* 233 12760
* 9572 12763
= 13131 9573
= 12763 1
* 233 233
* 9572 9572
= 13135 1
+ 233 12947
spec 11398 12947 11988
* 1 233
+ 11544 13139
* 51 9572
* 5 9572
+ 13141 13142
= 13143 1
+ 233 13139
+ 9572 13142
= 13146 11397
= 13142 1
+ 52 12743
+ 9408 509
+ 1 509
= 13150 13151
refl 13149
law 13153
subst 13152 52 1 9469 13154
spec 9476 1 9477
subst 13148 13149 12947 13155 13156
refl 13145
law 13158
subst 13147 13139 12947 13157 13159
+ 1 13142
= 13143 13161
= 13141 1
+ 11524 245
= 13164 1
+ 51 55
+ 51 245
= 13167 233
refl 13166
law 13169
subst 13168 55 1 9958 13170
+ 1 245
= 13164 13172
refl 11545
law 13174
subst 13173 11524 51 11539 13175
subst 13165 13166 233 13171 13176
spec 11546 1 11547
subst 13163 11545 233 13177 13178
refl 13140
law 13180
subst 13162 11544 233 13179 13181
subst 13144 13145 13137 13160 13182
spec 9575 233 13126
subst 13136 13140 13137 13183 13184
subst 13136 13137 12949 13138 13185
* 233 193
* 9572 6
= 13188 9573
refl 13187
law 13190
subst 13189 193 233 12011 13191
* 1 6
= 12763 13193
refl 12760
law 13195
subst 13194 193 233 12011 13196
subst 13133 13187 13134 13192 13197
subst 13133 13134 12949 13186 13198
refl 13130
law 13200
subst 13132 12760 12949 13199 13201
* 1 12763
= 12764 13203
refl 12761
law 13205
subst 13204 193 233 12011 13206
subst 12946 13130 12950 13202 13207
subst 12946 12950 12758 13129 13208
refl 12762
law 13210
subst 12945 12761 12758 13209 13211
subst 12767 12927 12768 12944 13212
subst 12767 12768 12759 12926 13213
subst 12766 12762 12759 13214 13211
+ 51 233
+ 51 12947
* 13216 13217
+ 51 9572
+ 51 12951
* 13219 13220
= 13221 1
+ 1 12956
+ 51 13223
+ 13217 13224
+ 5 12958
+ 51 13226
+ 13220 13227
= 13228 1
+ 12947 13224
+ 51 13230
+ 12951 13227
+ 51 13232
= 13233 233
= 13232 1
+ 12743 13224
+ 1 13236
+ 509 13227
+ 5 13238
= 13239 8
= 13238 1
+ 12743 13223
+ 51 13242
+ 509 13226
+ 51 13244
= 13245 233
= 13244 1
spec 12980 12956 12981
subst 13247 12974 12756 12985 13248
refl 13243
law 13250
subst 13246 13242 12756 13249 13251
spec 12816 13223 12823
subst 13241 13243 12784 13252 13253
refl 13237
law 13255
subst 13240 13236 12784 13254 13256
spec 12987 13224 12988
subst 13235 13237 12785 13257 13258
subst 13235 12785 12758 12786 13259
refl 13231
law 13261
subst 13234 13230 12758 13260 13262
+ 13220 1
+ 51 12986
= 13264 13265
spec 11399 12947 11400
spec 13266 13224 13267
subst 13229 13231 12759 13263 13268
* 51 13217
* 233 13217
+ 13270 13271
* 51 13220
* 9572 13220
+ 13273 13274
= 13275 1
+ 13217 13271
+ 13220 13274
= 13278 13264
= 13274 1
+ 1 12752
+ 13217 13281
+ 5 12769
+ 13220 13283
= 13284 1
+ 12947 13281
+ 51 13286
+ 12951 13283
+ 51 13288
= 13289 233
= 13288 1
+ 12743 13281
+ 1 13292
+ 509 13283
+ 5 13294
= 13295 8
spec 12980 12752 12981
refl 13293
law 13298
subst 13296 13292 12956 13297 13299
spec 12987 13281 12988
subst 13291 13293 13223 13300 13301
refl 13287
law 13303
subst 13290 13286 13223 13302 13304
spec 13266 13281 13267
subst 13285 13287 13224 13305 13306
* 1 13217
+ 13270 13308
* 5 13220
+ 13273 13310
= 13311 1
+ 13217 13308
+ 13220 13310
= 13314 13264
= 13310 1
+ 52 13029
+ 9408 13031
= 13318 1
+ 1 13029
+ 5 13031
= 13321 8
refl 13320
law 13323
subst 13322 13029 12752 13038 13324
+ 1 13031
= 13318 13326
refl 13317
law 13328
subst 13327 52 1 9469 13329
subst 13319 13320 13281 13325 13330
spec 9476 12947 9477
subst 13316 13317 13281 13331 13332
refl 13313
law 13334
subst 13315 13308 13281 13333 13335
+ 1 13310
= 13311 13337
= 13273 1
+ 11524 13070
+ 11524 13072
= 13341 1
+ 51 13070
+ 51 13072
= 13344 233
refl 13343
law 13346
subst 13345 13070 12947 13099 13347
= 13341 13103
refl 13340
law 13350
subst 13349 11524 51 11539 13351
subst 13342 13343 13217 13348 13352
spec 11546 12947 11547
subst 13339 13340 13217 13353 13354
refl 13309
law 13356
subst 13338 13270 13217 13355 13357
subst 13312 13313 13282 13336 13358
spec 9575 13217 13126
subst 13280 13309 13282 13359 13360
subst 13280 13282 13224 13307 13361
refl 13277
law 13363
subst 13279 13271 13224 13362 13364
+ 1 13274
= 13275 13366
refl 13272
law 13368
subst 13367 13270 13217 13355 13369
subst 13276 13277 13225 13365 13370
* 13219 1
+ 55 9573
= 13372 13373
spec 9576 233 9577
spec 13374 13217 13375
subst 13222 13272 13225 13371 13376
subst 13222 13225 12759 13269 13377
* 193 1
s 13379
* 13216 13380
* 13219 12749
= 13382 13372
= 12749 1
+ 12947 51
+ 12951 51
= 13386 1
+ 51 12743
+ 1 13388
spec 10861 12743 10863
+ 12743 51
+ 1 13391
+ 509 51
+ 5 13393
= 13394 8
= 12814 13151
spec 15 12743 1516
spec 13396 51 13397
refl 13392
law 13399
subst 13395 13391 13388 13398 13400
spec 12987 51 12988
subst 13387 13392 13389 13401 13402
subst 13387 13389 13217 13390 13403
s 12947
= 1 13386
+ 12947 0
s 13407
+ 12951 0
s 13409
= 13410 193
add0 12947
law 13412
refl 13408
law 13414
subst 13411 13407 12947 13413 13415
addS 12947 0
law 13417
subst 13387 13408 13405 13416 13418
refl 13385
law 13420
subst 13406 13385 13405 13419 13421
= 12749 193
= 12748 1
* 233 1
* 9572 5
= 13426 1
+ 55 12743
+ 245 509
= 13429 13151
refl 13428
law 13431
subst 13430 55 1 9958 13432
spec 9575 1 13126
subst 13427 13428 12947 13433 13434
= 12748 64
refl 13379
law 13437
subst 13436 193 233 12011 13438
subst 13424 13425 12947 13435 13439
refl 13380
law 13441
subst 13423 13379 12947 13440 13442
subst 13384 13405 13385 13422 13443
subst 13384 13385 13217 13404 13444
refl 13381
law 13446
subst 13383 13380 13217 13445 13447
* 1 12749
= 12750 13449
s 193
= 6288 1
+ 233 51
+ 9572 51
= 13454 1
+ 51 11992
+ 51 11963
= 13457 233
refl 13456
law 13459
subst 13458 11992 233 11994 13460
spec 11398 51 11988
subst 13455 13456 13216 13461 13462
s 233
= 1 13454
+ 233 0
s 13466
+ 9572 0
s 13468
= 13469 193
add0 233
law 13471
refl 13467
law 13473
subst 13470 13466 233 13472 13474
addS 233 0
law 13476
subst 13455 13467 13464 13475 13477
refl 13453
law 13479
subst 13465 13453 13464 13478 13480
= 6288 193
refl 13451
law 13483
subst 13482 193 233 12011 13484
subst 13452 13464 13453 13481 13485
subst 13452 13453 13216 13463 13486
* 13451 13380
refl 13488
law 13489
subst 13450 13451 13216 13487 13490
subst 12751 13381 13218 13448 13491
subst 12751 13218 12759 13378 13492
subst 12751 12759 12762 13215 13493
subst 12746 193 5 12747 13494
mp 12739 12740 13495
intro 13496
mp 12736 1516 13497
intro 13498
gen 13499
mp 196 12729 13500
intro 13501
dne 13502
intro 13503
gen 13504
mp 517 12727 13505
intro 13506
spec 198 1 1516
mp 369 3370 1516
mp 2538 13509 3380
intro 13510
mp 192 13508 13511
intro 13512
gen 13513
mp 508 13507 13514
intro 13515
imp 495 89
all 13517
= 8002 17
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 775 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
* 193 5
spec 485 13529 1516
spec 13528 17 13530
imp 783 89
all 13532
imp 13533 89
spec 13532 1 1516
imp 8009 783
* 546 1
+ 13537 5
= 13538 260
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 5770 13543
imp 13544 89
imp 13545 5779
all 13546
= 488 683
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 270 13552
imp 13553 89
= 683 272
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 270 13559
imp 13560 89
imp 13554 13561
all 13562
all 13563
spec 499 112 1516
spec 13564 17 13565
spec 13547 5 13566
spec 13536 1 13567
mp 495 13568 1516
mp 279 13535 13569
intro 13570
mp 13534 1516 13571
intro 13572
gen 13573
mp 13518 13531 13574
intro 13575
dne 13576
gen 13577
gen 13578
gen 13579
mp 506 13516 13580
intro 13581
mp 494 1516 8148
intro 13583
dne 13584
mp 270 1516 13585
mp 492 1516 1516
intro 13587
intro 13588
mp 494 1516 13589
intro 13590
dne 13591
spec 629 1 1516
= 389 1
= 1 8161
subst 13595 488 127 1516 8172
subst 13594 488 272 8173 13596
mp 273 13593 13597
intro 13598
mp 631 1516 13599
intro 13600
gen 13601
mp 491 13592 13602
intro 13603
dne 13604
mp 276 13586 13605
intro 13606
intro 13607
gen 13608
gen 13609
gen 13610
gen 13611
mp 500 13582 13612
intro 13613
= 474 168
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 472 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 484 13624
all 13625
= 7 168
imp 13627 89
all 13628
imp 13629 89
+ 12730 5
= 13631 0
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 13630 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
ind 484
+ 58 0
= 13643 0
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 425 13648
imp 13649 89
spec 13639 0 1516
mp 425 1516 11929
* 193 0
+ 13653 0
= 13654 0
spec 13645 0 1516
* 6 0
+ 13657 0
= 13658 1
mul0 193
law 13660
add0 13653
law 13662
subst 13659 13653 0 13661 13663
mp 13655 13656 13664
intro 13665
mp 13647 13652 13666
intro 13667
mp 13650 13651 13668
intro 13669
mp 13641 13642 13670
+ 730 5
= 13672 304
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 11025 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
mp 478 1516 1516
intro 13683
intro 13684
mp 480 1516 13685
intro 13686
dne 13687
+ 8210 5
= 13689 306
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 11112 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
= 6 304
imp 13700 89
= 5985 306
imp 13702 89
all 13703
imp 13704 89
+ 730 168
= 13706 304
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 13705 13711
imp 13712 89
spec 13697 6 1516
imp 11962 89
= 5990 5
imp 13716 89
all 13717
imp 13718 89
imp 13715 13719
imp 2391 13720
spec 210 6 1516
spec 13721 304 13722
mp 7339 13723 1516
mp 13701 13724 1516
mp 13705 1516 13725
+ 473 6
= 13727 168
spec 13708 1 1516
+ 307 168
= 13730 1
s 474
s 8194
= 13733 193
refl 13732
law 13735
subst 13734 474 17 1516 13736
addS 473 5
law 13738
subst 13731 13732 168 13737 13739
mp 13728 13729 13740
intro 13741
mp 13710 13726 13742
intro 13743
mp 13713 13714 13744
intro 13745
mp 13699 1516 13746
intro 13747
+ 730 0
= 13749 304
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 8931 13754
imp 13755 89
spec 13697 0 1516
spec 425 112 1516
mp 8931 1516 13758
* 304 193
+ 13760 0
= 13761 168
spec 13751 193 1516
+ 8629 0
= 13764 1
+ 473 304
= 8474 1
+ 64 1
+ 64 168
= 13768 13769
= 1 306
= 1 168
refl 6
law 13773
subst 13772 6 304 1516 13774
refl 304
law 13776
subst 13771 304 6 13775 13777
+ 58 6
refl 13779
law 13780
subst 13770 6 304 13778 13781
subst 13767 13727 168 13740 13782
mulS 304 1
law 13784
add0 13760
law 13786
subst 13765 13760 13766 13785 13787
subst 13765 13766 168 13783 13788
mp 13762 13763 13789
intro 13790
mp 13753 13759 13791
intro 13792
mp 13756 13757 13793
intro 13794
mp 13699 1516 13795
intro 13796
mp 13701 13748 13797
intro 13798
dne 13799
mp 13699 1516 13800
intro 13801
gen 13802
mp 477 13688 13803
intro 13804
dne 13805
intro 13806
mp 480 1516 8364
intro 13808
dne 13809
mp 472 13807 13810
mp 13682 1516 13811
intro 13812
gen 13813
mp 483 1516 13814
intro 13815
dne 13816
intro 13817
gen 13818
mp 13626 13671 13819
gen 13820
mp 486 13614 13821
intro 13822
= 8 304
imp 13824 89
all 13825
imp 13826 89
imp 13827 454
imp 369 13828
all 13829
imp 13830 458
imp 13831 89
imp 13832 89
imp 369 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 466 13838
all 13839
imp 1392 454
imp 369 13841
all 13842
imp 13843 200
imp 13844 89
imp 13845 89
imp 369 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
ind 466
= 59 168
imp 13853 89
all 13854
imp 13855 89
imp 1392 13856
imp 369 13857
all 13858
imp 102 89
imp 13859 13860
imp 13861 89
imp 13862 89
imp 425 13863
imp 13864 89
spec 13849 193 1516
spec 181 0 1516
spec 3080 1 3081
spec 3079 0 13868
mp 369 13869 1516
mp 1392 13870 1516
mp 1388 13867 13871
intro 13872
dne 13873
intro 13874
intro 13875
gen 13876
mp 13859 1516 13877
mp 102 13878 7984
intro 13879
mp 13862 13652 13880
intro 13881
mp 13865 13866 13882
intro 13883
mp 13851 13852 13884
= 8 306
imp 13886 89
all 13887
imp 13888 89
imp 13889 454
imp 369 13890
all 13891
imp 794 89
imp 13892 13893
imp 13894 89
imp 13895 89
imp 369 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
* 5 168
= 233 13902
imp 13903 89
all 13904
imp 13905 89
* 17 304
= 59 13907
imp 13908 89
all 13909
imp 13910 89
imp 13827 13911
imp 369 13912
all 13913
= 113 13902
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 13914 13919
imp 13920 89
imp 13921 89
imp 13906 13922
imp 13923 89
spec 13899 13193 1516
= 233 168
imp 13926 89
all 13927
imp 13928 89
spec 432 6 3504
mp 369 13930 1516
spec 425 5 1516
mp 13929 13931 13932
mp 13906 1516 13933
imp 13772 89
= 70 112
imp 13936 89
all 13937
imp 13938 89
= 70 148
imp 13940 89
all 13941
imp 13942 89
imp 13939 13943
spec 446 1 1516
spec 445 5 13945
spec 13944 168 13946
imp 533 581
imp 369 13948
spec 13949 1 1516
mp 369 13950 1516
spec 448 17 11232
spec 209 168 11230
mp 13827 13953 1516
mp 13935 13954 1516
mp 472 13952 13955
mp 337 13951 13956
mp 454 13947 13957
mp 13911 1516 13958
intro 13959
= 64 13902
spec 13909 5 1516
= 5636 13907
subst 2568 1 168 1516 2639
* 1 304
= 473 13965
spec 66 168 1516
spec 13966 5 13967
subst 13963 168 1 13964 13968
mp 13961 13962 13969
intro 13970
mp 13911 1516 13971
intro 13972
mp 13935 13960 13973
intro 13974
dne 13975
intro 13976
intro 13977
gen 13978
mp 13914 1516 13979
= 8 13902
imp 13981 89
all 13982
imp 13983 89
spec 7129 1 7130
spec 8872 13193 13985
mp 121 13986 1516
spec 375 1 1516
spec 374 6 13988
mp 13929 13989 13932
mp 13984 13987 13990
mp 13918 13980 13991
intro 13992
mp 13921 13934 13993
intro 13994
mp 13924 13925 13995
intro 13996
intro 13997
mp 121 1516 1516
intro 13999
intro 14000
mp 459 1516 14001
intro 14002
dne 14003
mp 121 13998 14004
intro 14005
mp 457 1516 1516
intro 14007
intro 14008
mp 459 1516 14009
intro 14010
dne 14011
mp 457 14006 14012
intro 14013
mp 460 1516 1516
intro 14015
intro 14016
mp 462 1516 14017
intro 14018
dne 14019
mp 460 14014 14020
intro 14021
mp 462 1516 7296
intro 14023
dne 14024
mp 369 14022 14025
intro 14026
mp 463 14027 1516
mp 13901 1516 14028
intro 14029
gen 14030
mp 465 1516 14031
intro 14032
dne 14033
intro 14034
gen 14035
mp 13840 13885 14036
gen 14037
mp 468 13823 14038
intro 14039
+ 4401 1
= 14041 11963
imp 14042 89
all 14043
imp 14044 89
= 4456 18
imp 14046 89
all 14047
imp 14048 89
imp 14049 8870
all 14050
spec 166 5 1516
spec 14051 1 14052
spec 164 51 14053
= 169 11963
imp 14055 89
all 14056
imp 14057 89
= 14041 168
imp 14059 89
all 14060
imp 14061 89
+ 4406 1
= 14063 304
imp 14064 89
all 14065
imp 14066 89
= 14063 5
imp 14068 89
all 14069
imp 14070 89
imp 2391 14071
imp 14067 14072
+ 4443 1
= 14074 17
imp 14075 89
all 14076
imp 14077 89
= 14074 5
imp 14079 89
all 14080
imp 14081 89
imp 108 14082
imp 14078 14083
all 14084
spec 125 11963 1516
spec 14085 6 14086
spec 14073 11992 14087
= 11963 6
imp 11966 14071
spec 110 11963 1516
spec 14090 6 14091
subst 13772 6 9572 11981 13774
subst 11966 9572 6 14093 11964
mp 14089 14092 14094
mp 14062 14088 14095
= 7 11963
imp 14097 89
all 14098
imp 14099 89
= 305 168
imp 14101 89
all 14102
imp 14103 89
imp 186 2391
imp 14104 14105
spec 5229 193 5230
spec 14106 11992 14107
mp 173 14108 1516
= 193 11992
imp 11991 186
spec 110 193 1516
spec 14111 11992 14112
subst 11995 11992 233 11994 12009
subst 11991 233 11992 14114 12011
mp 14110 14113 14115
mp 14100 14109 14116
mp 14058 14096 14117
mp 14045 14054 14118
intro 14119
gen 14120
gen 14121
mp 450 14040 14122
intro 14123
= 3540 518
imp 14125 89
all 14126
imp 14127 89
* 112 64
= 14129 69
spec 14126 64 1516
* 127 10050
= 14132 1
* 435 5
* 3615 17
= 14135 5636
refl 14134
law 14137
subst 14136 435 17 1516 14138
= 1 14135
spec 4317 5 4324
subst 14140 14134 14129 14141 14138
subst 14133 14134 69 14139 14142
mp 14130 14131 14143
intro 14144
mp 14128 1516 14145
intro 14146
gen 14147
mp 438 1516 14148
intro 14149
dne 14150
intro 14151
gen 14152
gen 14153
gen 14154
mp 447 14124 14155
intro 14156
+ 11524 1
= 14158 69
imp 14159 89
all 14160
imp 14161 89
= 233 11524
imp 14163 89
all 14164
imp 14165 89
= 14158 5
imp 14167 89
all 14168
imp 14169 89
imp 14170 369
imp 14166 14171
spec 3080 11524 3081
spec 14172 59 14173
= 51 11524
= 51 1
imp 14176 369
spec 110 51 1516
spec 14177 11524 14178
= 1 11524
refl 11524
law 14181
subst 14180 11524 51 11539 14182
mp 14175 14179 14183
mp 14166 14174 14184
= 14158 148
imp 14186 89
all 14187
imp 14188 89
imp 369 14189
imp 658 14190
= 8942 3615
imp 14192 89
all 14193
imp 14194 89
imp 108 14195
imp 529 14196
all 14197
spec 8957 5 8958
spec 14198 51 14199
spec 14191 1 14200
mp 237 14201 1516
mp 369 14202 1516
mp 14162 14185 14203
intro 14204
intro 14205
gen 14206
gen 14207
mp 434 14157 14208
intro 14209
imp 97 425
spec 175 0 1516
spec 14211 1 14212
mp 97 14213 11007
gen 14214
mp 426 14210 14215
intro 14216
= 51 252
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 250 14222
imp 14223 89
= 51 272
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 270 14229
imp 14230 89
s 338
+ 14232 1
= 14233 286
imp 14234 89
all 14235
imp 14236 89
+ 291 338
= 51 14238
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 14237 14243
imp 14244 89
imp 14231 14245
imp 388 14246
all 14247
all 14248
imp 14224 89
imp 14249 14250
imp 14251 89
imp 14252 89
imp 14224 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
spec 418 51 1516
s 11524
= 228 14260
imp 14261 89
all 14262
imp 14263 89
* 1 14260
+ 14265 51
= 51 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14264 14271
imp 14272 89
* 168 51
s 14274
= 7 14275
imp 14276 89
all 14277
imp 14278 89
* 1 14275
+ 14280 5
= 51 14281
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 14279 14286
imp 14287 89
s 1393
+ 14289 1
* 284 51
s 14291
= 14290 14292
imp 14293 89
all 14294
imp 14295 89
* 1 14292
+ 14297 1393
= 51 14298
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 14296 14303
imp 14304 89
imp 14288 14305
imp 388 14306
all 14307
all 14308
imp 14273 89
imp 14309 14310
imp 14311 89
imp 14312 89
imp 14273 14313
imp 14314 89
spec 14256 51 1516
+ 227 0
= 14317 14260
spec 14262 0 1516
= 14317 1
+ 51 51
= 1 14260
= 14260 1
= 1 14321
= 14321 1
+ 51 0
s 14326
= 14327 193
add0 51
law 14329
refl 14327
law 14331
subst 14328 14326 51 14330 14332
addS 51 0
law 14334
subst 14325 14327 227 14333 14335
refl 14321
law 14337
subst 14324 14321 227 14336 14338
= 14260 193
refl 14260
law 14341
subst 14340 11524 51 11539 14342
subst 14323 227 14321 14339 14343
subst 14322 14260 14321 14344 14342
+ 14321 0
add0 14321
law 14347
= 14317 11997
refl 14317
law 14350
subst 14349 227 14321 14339 14351
subst 14320 14346 14321 14348 14352
subst 14320 14321 14260 14345 14353
mp 14318 14319 14354
intro 14355
mp 14264 1516 14356
* 0 14260
+ 14358 51
= 51 14359
spec 14268 0 1516
= 1 14359
= 14359 1
+ 0 51
spec 3 51 1516
= 14359 11992
= 14358 1
* 0 14321
spec 49 14321 1516
= 14358 48
refl 14358
law 14371
subst 14370 14260 14321 14344 14372
subst 14367 14368 0 14369 14373
refl 14359
law 14375
subst 14366 14358 0 14374 14376
subst 14363 14364 51 14365 14377
subst 14362 14359 51 14378 14376
mp 14360 14361 14379
intro 14380
mp 14270 14357 14381
intro 14382
mp 14273 1516 14383
mp 14309 1516 7395
mp 14273 14385 14383
intro 14386
mp 14312 14384 14387
intro 14388
mp 14315 14316 14389
intro 14390
mp 14258 14259 14391
intro 14392
gen 14393
mp 421 14217 14394
intro 14395
+ 148 1
= 14397 17
imp 14398 89
all 14399
imp 14400 89
= 113 148
imp 14402 89
all 14403
imp 14404 89
= 128 146
imp 14406 89
all 14407
imp 14408 89
= 147 5
imp 14410 89
all 14411
imp 14412 89
imp 14413 794
imp 14409 14414
spec 7129 70 7130
spec 14415 5 14416
= 128 3615
imp 14418 89
all 14419
imp 14420 89
imp 369 14421
spec 375 17 1516
spec 14422 1 14423
spec 2541 1 2542
mp 97 14425 11007
subst 191 0 1 1516 1798
mp 191 1516 14427
intro 14428
mp 2539 14426 14429
mp 369 14424 14430
mp 14405 14417 14431
= 148 1
imp 14433 14413
spec 110 70 1516
spec 14434 5 14435
mp 377 14436 1516
mp 14401 14432 14437
intro 14438
* 17 0
mul0 17
law 14441
= 148 435
refl 70
law 14444
subst 14443 1 0 1516 14445
subst 14433 14440 0 14442 14446
= 1 148
subst 14448 70 5 1516 14445
subst 1853 70 0 14447 14449
mp 243 1516 14450
intro 14451
mp 192 14439 14452
mp 117 1516 14453
intro 14454
gen 14455
mp 379 1516 14456
intro 14457
dne 14458
intro 14459
intro 14460
gen 14461
gen 14462
mp 384 14396 14463
intro 14464
+ 9411 1
= 14466 69
imp 14467 89
all 14468
imp 14469 89
= 25 9411
imp 14471 89
all 14472
imp 14473 89
= 113 10231
imp 14475 89
all 14476
imp 14477 89
+ 10231 1
= 14479 5
imp 14480 89
all 14481
imp 14482 89
imp 14483 121
imp 14478 14484
spec 8873 9408 8874
spec 14485 59 14486
= 5 9408
imp 1853 121
spec 110 5 1516
spec 14489 9408 14490
= 1 9411
refl 9408
law 14493
subst 14492 9408 5 4115 14494
mp 14488 14491 14495
mp 14474 14487 14496
= 14479 148
imp 14498 89
all 14499
imp 14500 89
imp 369 14501
imp 11047 14502
= 147 3615
imp 14504 89
all 14505
imp 14506 89
imp 108 14507
imp 8923 14508
all 14509
= 1277 112
imp 14511 89
all 14512
imp 14513 89
* 389 17
+ 14515 1
= 14516 148
imp 14517 89
all 14518
imp 14519 89
imp 108 14520
imp 14514 14521
all 14522
all 14523
spec 157 5 1516
spec 14524 5 14525
spec 14510 51 14526
spec 14503 1 14527
mp 7331 14528 7333
mp 369 14529 1516
mp 14470 14497 14530
intro 14531
gen 14532
gen 14533
mp 376 14465 14534
intro 14535
mp 356 1516 1516
intro 14537
intro 14538
mp 358 1516 14539
intro 14540
dne 14541
mp 353 1516 1516
intro 14543
intro 14544
mp 355 14542 14545
intro 14546
dne 14547
mp 232 14548 1516
mp 237 14549 1516
intro 14550
intro 14551
intro 14552
gen 14553
gen 14554
gen 14555
mp 365 14536 14556
intro 14557
mp 186 1516 8710
intro 14559
dne 14560
intro 14561
gen 14562
gen 14563
mp 226 14558 14564
intro 14565
imp 2568 89
spec 209 5 11230
imp 458 337
spec 206 5 1516
spec 14569 1 14570
mp 200 14571 1516
mp 204 14568 14572
spec 14489 1 14490
subst 2568 1 5 1516 2639
mp 104 14574 14575
mp 108 1516 14576
intro 14577
mp 14567 14573 14578
intro 14579
gen 14580
gen 14581
mp 222 14566 14582
intro 14583
spec 5229 1 5230
spec 11001 5 14585
spec 6269 1 6270
mp 108 14587 1516
mp 187 14588 1516
mp 186 14586 14589
mp 204 14590 1516
mp 7376 7377 14591
intro 14592
dne 14593
intro 14594
intro 14595
gen 14596
gen 14597
mp 215 14584 14598
intro 14599
mp 192 13508 1516
spec 2430 1 1516
+ 306 5
= 14603 1
= 1 133
refl 135
law 14606
subst 14605 135 17 1516 14607
subst 4908 17 135 14608 4916
= 14603 128
+ 51 4402
+ 112 193
+ 127 6
= 1 14613
= 14613 1
+ 127 9572
= 14616 1
+ 51 4455
= 14618 233
spec 9802 1 9803
refl 4434
law 14621
subst 14619 113 4402 14620 14622
+ 127 233
+ 51 128
= 14624 14625
spec 9814 51 9815
spec 14626 1 14627
subst 14617 4434 14611 14623 14628
= 14613 128
refl 14612
law 14631
subst 14630 193 233 12011 14632
subst 14615 4433 14611 14629 14633
subst 14614 14612 14611 14634 14632
+ 4375 1
+ 4431 5
= 14637 1
+ 4431 1
= 14639 14625
spec 11399 112 11400
spec 14640 1 14641
subst 14638 4434 14611 14623 14642
= 14603 13
refl 305
law 14645
subst 14644 304 4375 10405 14646
subst 14604 14636 14611 14643 14647
subst 14604 14611 14612 14635 14648
subst 14610 193 5 12747 14649
subst 14604 135 17 14609 14650
mp 1356 14602 14651
intro 14652
mp 2432 1516 14653
intro 14654
gen 14655
mp 196 14601 14656
intro 14657
dne 14658
mp 1359 1516 14659
intro 14660
= 112 113
subst 14662 0 1 3380 4154
subst 5512 25 5 1516 14663
mp 37 1516 14664
intro 14665
dne 14666
mp 1359 1516 14667
intro 14668
mp 192 14661 14669
intro 14670
dne 14671
mp 1359 1516 14672
intro 14673
gen 14674
mp 107 1516 14675
intro 14676
dne 14677
intro 14678
intro 14679
gen 14680
gen 14681
mp 211 14600 14682
intro 14683
= 8 168
imp 14685 89
all 14686
imp 14687 89
imp 223 14688
all 14689
imp 206 14690
all 14691
imp 97 89
imp 14693 1392
all 14694
ind 206
mp 97 1516 11007
intro 14697
dne 14698
intro 14699
gen 14700
mp 14695 14696 14701
= 25 304
imp 14703 89
all 14704
imp 14705 89
spec 175 1 1516
spec 174 17 14707
imp 13893 533
spec 14709 1 1516
= 722 6
imp 14711 89
all 14712
imp 14713 89
imp 794 14714
spec 175 17 1516
spec 14715 1 14716
mp 121 14717 1516
subst 1363 193 5 12747 14718
mp 1359 1516 14719
intro 14720
mp 458 14710 14721
mp 337 14708 14722
subst 13889 193 5 12747 14723
mp 14706 1516 14724
intro 14725
gen 14726
mp 196 14601 14727
intro 14728
dne 14729
mp 14688 1516 14730
intro 14731
spec 97 6 1516
subst 13827 0 1 3380 14733
mp 14688 1516 14734
intro 14735
mp 192 14732 14736
intro 14737
dne 14738
intro 14739
gen 14740
intro 14741
gen 14742
mp 14692 14702 14743
mp 207 14684 14744
intro 14745
= 193 0
imp 14747 89
= 6 193
imp 14749 89
all 14750
imp 14751 89
imp 14748 14752
imp 198 14753
all 14754
imp 1379 89
= 0 193
imp 14757 89
all 14758
imp 14759 89
imp 14756 14760
ind 198
mp 1379 1516 1798
intro 14763
dne 14764
intro 14765
mp 14761 14762 14766
= 193 193
spec 14750 1 1516
refl 193
law 14770
mp 14768 14769 14771
intro 14772
intro 14773
intro 14774
gen 14775
mp 14755 14767 14776
mp 199 14746 14777
intro 14778
mp 186 14586 1516
spec 110 1 1516
spec 109 5 14781
subst 3494 5 1 1516 3502
mp 2568 14782 14783
mp 204 14780 14784
mp 7376 7377 14785
intro 14786
intro 14787
gen 14788
gen 14789
mp 190 14779 14790
intro 14791
nz 1
law 14793
+ 5 193
= 14795 11967
+ 1 6
= 14797 11997
= 6 0
imp 14798 14799
+ 1 168
= 14801 13
= 168 5
imp 14802 14803
all 14804
spec 46 193 1516
spec 14805 0 14806
spec 14800 5 14807
+ 17 6
= 14809 1
= 1 4147
refl 11967
law 14812
subst 14811 11967 5 11971 14813
subst 11947 5 11967 14814 1516
+ 17 9572
= 14816 1
+ 17 233
= 14818 11956
spec 9656 51 9657
spec 14819 1 14820
subst 14817 10860 11944 11954 14821
= 14809 25
refl 14795
law 14824
subst 14823 193 233 12011 14825
subst 14810 10859 11944 14822 14826
subst 14810 11944 7 11986 14827
subst 14810 7 11967 14815 14828
mp 14796 14808 14829
mp 14747 14794 14830
mp 89 1516 14831
intro 14832
gen 14833
mp 179 1516 14834
intro 14835
dne 14836
intro 14837
gen 14838
mp 182 14792 14839
intro 14840
spec 14102 1 1516
+ 304 5
= 14843 193
= 1 135
refl 25
law 14846
subst 14845 25 5 1516 14847
subst 3494 5 25 14848 3502
= 14843 1
+ 51 42
s 25
s 135
= 1 14853
= 14853 1
+ 42 51
+ 5 112
+ 14857 51
= 14858 1
+ 1 4373
spec 10861 17 10863
+ 1 4401
+ 5 4406
= 14863 8
refl 14862
law 14865
subst 14864 4401 4373 4405 14866
+ 14857 1
= 14868 9654
spec 22 17 9357
spec 14869 51 14870
subst 14859 14862 14860 14867 14871
subst 14859 14860 14851 14861 14872
s 42
= 1 14858
+ 42 0
s 14876
+ 14857 0
s 14878
= 14879 193
add0 42
law 14881
refl 14877
law 14883
subst 14880 14876 42 14882 14884
addS 42 0
law 14886
subst 14859 14877 14874 14885 14887
refl 14856
law 14889
subst 14875 14856 14874 14888 14890
= 14853 193
spec 4403 1 4404
refl 14852
law 14894
subst 14892 25 42 14893 14895
subst 14855 14874 14856 14891 14896
subst 14855 14856 14851 14873 14897
subst 14854 14852 14851 14898 14895
+ 4375 5
= 14900 1
+ 51 135
= 14902 233
refl 11956
law 14904
subst 14903 25 42 14893 14905
= 14636 4434
spec 11399 17 11400
spec 14907 1 14908
subst 14901 11956 14851 14906 14909
= 14843 13
refl 169
law 14912
subst 14911 168 4373 4421 14913
subst 14850 11955 14851 14910 14914
subst 14850 14851 14852 14899 14915
subst 14844 25 5 14849 14916
mp 170 14842 14917
intro 14918
mp 14104 1516 14919
intro 14920
gen 14921
mp 107 1516 14922
intro 14923
dne 14924
intro 14925
gen 14926
gen 14927
mp 176 14841 14928
intro 14929
spec 130 1 1516
+ 113 5
= 14932 18
= 4456 113
= 4455 112
imp 14934 14935
= 6820 8
= 6819 5
imp 14937 14938
all 14939
spec 40 113 1516
spec 14940 17 14941
spec 14936 5 14942
+ 4455 17
= 14944 1
+ 1 14857
+ 133 5
= 1 14947
= 14947 1
+ 4368 5
= 14950 1
+ 5 4402
spec 32 112 9672
+ 17 4455
= 14954 25
refl 9654
law 14956
subst 14955 113 4402 14620 14957
+ 4368 1
+ 17 128
= 14959 14960
spec 9315 112 9316
spec 14961 1 14962
subst 14951 9654 14952 14958 14963
subst 14951 14952 14946 14953 14964
= 14947 13
spec 9802 5 9803
refl 159
law 14968
subst 14966 135 14857 14967 14969
subst 14949 14868 14946 14965 14970
subst 14948 159 14946 14971 14969
+ 4402 5
+ 5 127
+ 14974 17
= 14975 1
+ 1 135
+ 5 133
= 14978 8
refl 14977
law 14980
subst 14979 135 14857 14967 14981
+ 14974 1
= 14983 4437
spec 22 112 9357
spec 14984 5 14985
subst 14976 14977 14946 14982 14986
= 14944 42
refl 14932
law 14989
subst 14988 113 4402 14620 14990
subst 14945 14973 14946 14987 14991
subst 14945 14946 159 14972 14992
subst 14945 159 18 1516 14993
mp 14933 14943 14994
mp 114 14931 14995
intro 14996
mp 132 1516 14997
intro 14998
gen 14999
mp 162 1516 15000
intro 15001
dne 15002
intro 15003
gen 15004
gen 15005
gen 15006
mp 167 14930 15007
intro 15008
+ 1160 1
= 15010 146
imp 15011 89
all 15012
imp 15013 89
+ 4219 1
= 15015 1160
imp 15016 89
all 15017
imp 15018 89
+ 1393 3540
+ 1160 15020
= 15021 146
spec 15017 15020 1516
+ 5805 64
+ 4219 15024
= 15025 1080
= 1 9203
refl 640
law 15028
subst 15027 640 127 1516 15029
subst 8163 127 640 15030 8165
* 9203 5
+ 5805 15032
+ 4219 15033
* 9203 1
= 15034 15035
= 1 4455
refl 113
law 15038
subst 15037 113 17 1516 15039
subst 4908 17 113 15040 4916
= 15034 1
+ 1393 935
+ 2813 15043
+ 64 15044
* 640 113
* 9203 4455
= 1 15047
= 15047 1
+ 5 389
* 15050 4402
+ 17 260
* 15052 14974
= 15053 1
+ 64 1393
+ 2813 935
+ 15055 15056
+ 10050 5805
+ 975 5713
+ 15058 15059
= 15060 1
+ 1393 15056
+ 64 15062
+ 5805 15059
+ 10050 15064
= 15065 10068
+ 5805 2789
+ 975 11384
= 15067 15068
spec 12418 2813 12419
spec 15069 935 15070
refl 15063
law 15072
subst 15066 15062 15044 15071 15073
+ 15058 1
+ 10050 11384
= 15075 15076
spec 10178 1393 10179
spec 15077 15056 15078
subst 15061 15063 15045 15074 15079
* 5 4402
* 389 4402
+ 15081 15082
* 17 14974
* 260 14974
+ 15084 15085
= 15086 1
+ 15055 15082
+ 15058 15085
= 15089 15075
= 15085 1
+ 3545 1160
+ 9879 4219
= 15093 1
+ 2813 1160
+ 975 4219
= 15096 2789
spec 9886 112 9887
refl 15095
law 15099
subst 15097 1160 935 15098 15100
+ 1 4219
= 15093 15102
refl 15092
law 15104
subst 15103 3545 2813 9888 15105
subst 15094 15095 15056 15101 15106
* 260 8
+ 9879 9885
= 15108 15109
* 683 8
* 683 5
+ 15112 12562
= 15111 15113
all 15114
spec 74 389 1516
spec 15115 1 15116
spec 15110 112 15117
subst 15091 15092 15056 15107 15118
refl 15088
law 15120
subst 15090 15082 15056 15119 15121
+ 1 15085
= 15086 15123
= 15084 1
+ 59 1393
+ 69 5805
= 15127 12255
refl 15126
law 15129
subst 15128 59 64 11444 15130
spec 9425 1 9426
spec 72 112 15132
subst 15125 15126 15055 15131 15133
refl 15083
law 15135
subst 15124 15081 15055 15134 15136
subst 15087 15088 15057 15122 15137
* 15052 1
+ 70 9885
= 15139 15140
* 135 1
+ 435 59
= 15142 15143
all 15144
spec 80 5 1516
spec 15145 389 15146
spec 15141 4402 15147
subst 15054 15083 15057 15138 15148
subst 15054 15057 15045 15080 15149
* 15050 113
* 15052 4455
= 15152 15139
refl 15151
law 15154
subst 15153 113 4402 14620 15155
* 1 4455
= 15047 15157
spec 9517 5 9518
refl 15046
law 15160
subst 15158 640 15050 15159 15161
subst 15049 15151 15051 15156 15162
subst 15049 15051 15045 15150 15163
subst 15048 15046 15045 15164 15161
+ 2813 1393
+ 64 15166
+ 935 15167
+ 975 5805
+ 10050 15169
+ 5713 15170
= 15171 1
+ 935 15166
+ 64 15173
+ 5713 15169
+ 10050 15175
= 15176 10068
= 15175 1
+ 935 1393
+ 2813 15179
+ 5713 5805
+ 975 15181
= 15182 2789
+ 5713 1
+ 1 5713
= 15184 15185
spec 15 935 1516
spec 15186 1393 15187
refl 15180
law 15189
subst 15183 15179 15043 15188 15190
+ 5713 2789
+ 975 15184
= 15192 15193
+ 5740 8
+ 5740 1
+ 5 15196
= 15195 15197
all 15198
spec 34 935 1516
spec 15199 2813 15200
spec 15194 1393 15201
subst 15178 15180 15044 15191 15202
refl 15174
law 15204
subst 15177 15173 15044 15203 15205
+ 5713 10068
+ 10050 15184
= 15207 15208
spec 15199 64 15200
spec 15209 15166 15210
subst 15172 15174 15045 15206 15211
* 640 1
+ 1393 15213
+ 935 15214
+ 5713 15033
= 15216 15184
= 15033 1
+ 64 2813
+ 1393 15219
+ 10050 975
+ 5805 15221
= 15222 1
+ 1393 2813
+ 64 15224
+ 5805 975
+ 10050 15226
= 15227 10068
spec 12256 2813 12257
refl 15225
law 15230
subst 15228 15224 15166 15229 15231
+ 5805 10068
= 15233 15076
spec 12418 64 12419
spec 15234 2813 15235
subst 15223 15225 15167 15232 15236
= 15033 11384
= 15032 1
* 15050 1
* 15052 5
= 15241 1
+ 59 3545
+ 69 9879
= 15244 1
+ 64 3545
+ 10050 9879
= 15247 10068
refl 15246
law 15249
subst 15248 3545 2813 9888 15250
= 15244 9892
refl 15243
law 15253
subst 15252 59 64 11444 15254
subst 15245 15246 15219 15251 15255
spec 15141 1 15147
subst 15242 15243 15219 15256 15257
= 15032 64
refl 15213
law 15260
subst 15259 640 15050 15159 15261
subst 15239 15240 15219 15258 15262
refl 15214
law 15264
subst 15238 15213 15219 15263 15265
subst 15218 15220 15167 15237 15266
refl 15215
law 15268
subst 15217 15214 15167 15267 15269
+ 1 15033
= 15034 15271
+ 1160 15214
refl 15273
law 15274
subst 15272 1160 935 15098 15275
subst 15042 15215 15168 15270 15276
subst 15042 15168 15045 15212 15277
subst 15042 15045 15046 15165 15278
subst 15036 113 17 15041 15279
subst 15026 640 127 15031 15280
mp 15022 15023 15281
intro 15282
mp 15019 1516 15283
intro 15284
gen 15285
mp 116 1516 15286
intro 15287
dne 15288
mp 15014 1516 15289
intro 15290
gen 15291
mp 131 1516 15292
intro 15293
dne 15294
intro 15295
intro 15296
gen 15297
gen 15298
gen 15299
gen 15300
mp 158 15009 15301
intro 15302
+ 4365 1
= 15304 133
imp 15305 89
all 15306
imp 15307 89
+ 1163 1
= 15309 4365
imp 15310 89
all 15311
imp 15312 89
+ 4365 8
= 15314 133
spec 15311 8 1516
+ 1163 18
= 15317 4402
+ 9203 1
= 15317 15319
= 15317 1
+ 5 4428
+ 1 15322
+ 640 113
+ 9203 4455
= 1 15325
= 15325 1
+ 15050 4402
+ 15052 14974
= 15329 1
+ 1 4428
+ 5 15331
spec 32 4428 9672
+ 389 4402
+ 5 15334
+ 260 14974
+ 17 15336
= 15337 25
= 15336 1
+ 1 4365
+ 5 1163
= 15341 8
spec 9517 112 9518
refl 15340
law 15344
subst 15342 4365 4428 15343 15345
+ 683 8
+ 5 2053
= 15347 15348
all 15349
spec 34 389 1516
spec 15350 1 15351
spec 4393 112 15352
subst 15339 15340 15331 15346 15353
refl 15335
law 15355
subst 15338 15334 15331 15354 15356
+ 15052 1
+ 17 1882
= 15358 15359
spec 9315 389 9316
spec 15360 4402 15361
subst 15330 15335 15332 15357 15362
subst 15330 15332 15323 15333 15363
+ 15050 113
+ 15052 4455
= 15366 15358
refl 15365
law 15368
subst 15367 113 4402 14620 15369
+ 1 4455
= 15325 15371
refl 15324
law 15373
subst 15372 640 15050 15159 15374
subst 15327 15365 15328 15370 15375
subst 15327 15328 15323 15364 15376
subst 15326 15324 15323 15377 15374
+ 4428 13
+ 127 260
+ 15380 9366
= 15381 1
+ 1 15050
+ 112 15383
+ 5 15052
+ 127 15385
= 15386 1
+ 112 15050
+ 1 15388
+ 127 15052
+ 5 15390
= 15391 8
+ 127 25
= 15393 14960
spec 9814 5 9815
spec 15394 389 15395
refl 15389
law 15397
subst 15392 15388 15322 15396 15398
spec 4438 15050 9822
subst 15387 15389 15323 15399 15400
+ 389 13
+ 112 15402
+ 260 9366
+ 127 15404
= 15405 128
= 15404 1
+ 1 640
+ 5 9203
= 15409 8
refl 15408
law 15411
subst 15410 640 15050 15159 15412
spec 4393 5 15352
subst 15407 15408 15383 15413 15414
refl 15403
law 15416
subst 15406 15402 15383 15415 15417
+ 15380 1
+ 127 1882
= 15419 15420
+ 640 1
= 15422 9811
all 15423
spec 23 112 1516
spec 15424 389 15425
spec 15421 13 15426
subst 15382 15403 15384 15418 15427
subst 15382 15384 15323 15401 15428
+ 4428 8
+ 15380 18
= 15431 15419
refl 15430
law 15433
subst 15432 8 13 9614 15434
+ 1 18
= 15317 15436
refl 15314
law 15438
subst 15437 4365 4428 15343 15439
subst 15321 15430 15379 15435 15440
subst 15321 15379 15323 15429 15441
subst 15321 15323 15324 15378 15442
subst 15320 113 17 15041 15443
subst 15318 640 127 15031 15444
mp 15315 15316 15445
intro 15446
mp 15313 1516 15447
intro 15448
gen 15449
mp 116 1516 15450
intro 15451
dne 15452
mp 15308 1516 15453
intro 15454
gen 15455
mp 131 1516 15456
intro 15457
dne 15458
intro 15459
intro 15460
gen 15461
gen 15462
gen 15463
gen 15464
mp 145 15303 15465
intro 15466
= 4436 17
spec 14512 8 1516
+ 389 18
= 15470 1
= 15470 13
= 1 6819
subst 15473 4455 112 1516 6949
refl 112
law 15475
subst 11190 112 4455 15474 15476
+ 1 14974
+ 6819 5
= 1 15479
= 15479 1
+ 7133 5
= 15482 1
+ 5 8196
spec 32 127 9672
+ 17 640
= 15486 25
spec 4382 1 4383
refl 4437
law 15489
subst 15487 128 8196 15488 15490
+ 7133 1
+ 17 1277
= 15492 15493
spec 9315 127 9316
spec 15494 1 15495
subst 15483 4437 15484 15491 15496
subst 15483 15484 15478 15485 15497
= 15479 13
spec 4382 5 4383
refl 4456
law 15501
subst 15499 4455 14974 15500 15502
subst 15481 14983 15478 15498 15503
subst 15480 4456 15478 15504 15502
+ 127 13
+ 389 9366
= 15507 1
+ 5 6819
= 15509 8
refl 15371
law 15511
subst 15510 4455 14974 15500 15512
spec 4394 1 4395
spec 9813 5 15514
subst 15508 15371 15478 15513 15515
= 15470 1277
refl 4436
law 15518
subst 15517 8 13 9614 15519
subst 15471 15506 15478 15516 15520
subst 15471 15478 4456 15505 15521
subst 15472 4455 112 15477 15522
subst 15471 113 17 15041 15523
mp 15468 15469 15524
intro 15525
mp 14514 1516 15526
intro 15527
gen 15528
mp 116 1516 15529
intro 15530
dne 15531
mp 8870 1516 15532
intro 15533
gen 15534
mp 116 1516 15535
intro 15536
dne 15537
intro 15538
intro 15539
gen 15540
gen 15541
gen 15542
mp 126 15467 15543
intro 15544
= 11967 1
spec 106 0 1516
= 4147 1
subst 15548 5 1 1516 11971
mp 15546 15547 15549
intro 15550
intro 15551
gen 15552
gen 15553
mp 111 15545 15554
intro 15555
= 11992 193
spec 100 51 1516
= 1 6
subst 15559 193 233 12011 14771
subst 11996 233 193 15560 11994
mp 15557 15558 15561
intro 15562
gen 15563
mp 103 15556 15564
intro 15565
spec 95 1 1516
spec 3 1 1516
mp 3 15567 15568
intro 15569
gen 15570
mp 98 15566 15571
intro 15572
= 11997 1
spec 90 0 1516
mp 15574 15575 12001
intro 15576
gen 15577
mp 93 15573 15578
intro 15579
* 69 193
* 5 193
* 17 15582
= 15581 15583
imp 84 15584
all 15585
* 59 0
* 1 0
* 5 15588
= 15587 15589
ind 84
* 69 0
= 15592 1
* 5 0
= 14440 70
= 1 15594
mul0 1
law 15597
refl 15588
law 15599
subst 15596 15588 0 15598 15600
refl 15594
law 15602
subst 15595 0 15588 15601 15603
= 1 14440
mul0 5
law 15606
subst 15605 15594 0 15607 15603
subst 2538 15594 15589 15604 15608
mul0 59
law 15610
subst 15593 0 15589 15609 15611
mp 15590 15591 15612
* 518 6
= 15614 1
+ 82 69
* 518 5
+ 15617 518
= 15618 1
+ 83 69
+ 12669 518
= 15621 1
+ 59 5
* 17 15623
+ 69 17
* 112 15625
= 15626 435
* 17 6
= 1 15628
mulS 5 1
law 15630
refl 15582
law 15632
subst 15629 15582 15623 15631 15633
refl 15624
law 15635
subst 15627 15623 15582 15634 15636
= 1 15626
+ 69 1
* 112 15639
+ 12669 435
= 15640 15641
spec 10244 59 10245
spec 15642 5 15643
subst 15638 15624 15620 15644 15636
subst 15622 15624 15583 15637 15645
= 15618 11749
refl 15616
law 15648
subst 15647 82 83 1516 15649
subst 15619 15620 15583 15646 15650
mulS 69 1
law 15652
subst 15615 15616 15583 15651 15653
intro 15654
gen 15655
mp 15586 15613 15656
gen 15657
gen 15658
mp 87 15580 15659
intro 15660
+ 112 17
* 15662 5
= 15663 1
* 1 18
* 5 15662
= 15666 1
+ 5636 64
+ 1393 10050
= 15669 1
+ 70 64
+ 148 10050
= 15672 14397
spec 66 1 1516
spec 65 5 15674
refl 15671
law 15676
subst 15673 64 59 15675 15677
+ 1 10050
= 15669 15679
spec 65 17 15674
refl 15668
law 15682
subst 15680 5636 70 15681 15683
subst 15670 15671 77 15678 15684
* 5 113
+ 1393 59
= 15686 15687
spec 73 17 9461
spec 15688 5 15689
subst 15667 15668 77 15685 15690
* 15662 1
* 1 15662
= 15692 15693
spec 66 18 1516
spec 15694 1 15695
subst 15664 15665 77 15691 15696
gen 15697
gen 15698
gen 15699
mp 81 15661 15700
intro 15701
* 17 14795
* 17 193
+ 69 15704
= 15703 15705
imp 72 15706
all 15707
* 5 11997
+ 59 15594
= 15709 15710
ind 72
* 17 11967
= 15713 1
= 69 1
+ 59 0
+ 69 0
= 15717 15639
refl 15716
law 15719
subst 15718 0 15594 15608 15720
= 1 15717
add0 59
law 15723
subst 15722 15716 59 15724 15720
subst 15715 15716 15710 15721 15725
= 15713 70
refl 15709
law 15728
subst 15727 11997 1 12001 15729
subst 15714 59 15710 15726 15730
mp 15711 15712 15731
* 112 14809
= 15733 1
* 17 9
s 18
* 112 15736
= 15737 1
+ 68 17
* 112 18
+ 15740 112
= 15741 1
+ 71 17
+ 518 148
+ 15744 112
= 15745 1
+ 70 17
+ 69 15747
+ 148 112
+ 518 15749
+ 518 1
= 15750 15751
* 112 6
= 1 15753
mulS 17 1
law 15755
refl 15704
law 15757
subst 15754 15704 15747 15756 15758
refl 15748
law 15760
subst 15752 15747 15704 15759 15761
+ 15744 1
+ 518 14397
= 15763 15764
+ 4022 5
+ 15766 1
+ 4022 8
= 15767 15768
all 15769
spec 23 69 1516
spec 15770 70 15771
spec 15765 17 15772
subst 15746 15748 15705 15762 15773
= 15741 4402
refl 15739
law 15776
subst 15775 68 71 1516 15777
subst 15742 15743 15705 15774 15778
mulS 17 8
law 15780
subst 15738 15739 15705 15779 15781
= 15733 435
addS 5 1
law 15784
refl 15703
law 15786
subst 15783 14795 9 15785 15787
subst 15734 15735 15705 15782 15788
intro 15789
gen 15790
mp 15708 15732 15791
gen 15792
gen 15793
mp 75 15702 15794
intro 15795
= 15582 13529
imp 65 15797
all 15798
= 15588 48
ind 65
= 15594 1
* 0 5
= 1 15803
spec 49 1 1516
refl 48
law 15806
subst 15804 48 0 15805 15807
subst 15802 0 48 15808 15598
mp 15800 15801 15809
= 15628 1
= 15625 1
+ 64 5
* 6 17
= 1 15814
spec 62 1 1516
spec 61 5 15816
refl 13529
law 15818
subst 15815 13529 15813 15817 15819
= 15625 42
refl 15623
law 15822
subst 15821 59 64 1516 15823
subst 15812 15813 13529 15820 15824
subst 15811 15623 13529 15825 15631
intro 15826
gen 15827
mp 15799 15810 15828
gen 15829
mp 67 15796 15830
intro 15831
* 6 193
+ 15582 193
= 15833 15834
imp 61 15835
all 15836
+ 15588 0
= 13653 15838
ind 61
= 13657 1
+ 15594 0
= 1 15842
add0 15588
law 15844
refl 15838
law 15846
subst 15843 15838 15588 15845 15847
subst 2538 15588 15838 15848 15601
subst 15841 0 15838 15849 13661
mp 15839 15840 15850
* 168 6
= 15852 1
+ 12220 168
= 15854 1
+ 60 6
+ 69 5
+ 15857 168
= 15858 1
+ 60 5
s 15860
+ 15857 17
s 15862
= 15863 1
+ 15623 1
s 15865
+ 15625 5
s 15867
= 15868 1
+ 15623 193
+ 15625 6
= 15871 14797
refl 15870
law 15873
subst 15872 15623 15582 15634 15874
= 1 15871
addS 15623 1
law 15877
subst 15876 15870 15866 15878 15874
subst 15869 15870 15834 15875 15879
= 15863 193
+ 15857 1
+ 15639 5
= 15882 15883
+ 610 1
+ 15751 5
= 15885 15886
all 15887
spec 29 59 1516
spec 15888 1 15889
spec 15884 5 15890
refl 15861
law 15892
subst 15881 15860 15865 15891 15893
subst 15864 15866 15834 15880 15894
addS 60 5
law 15896
subst 15859 15861 15834 15895 15897
= 15854 14801
subst 15899 58 60 1516 13781
subst 15855 15856 15834 15898 15900
mulS 6 1
law 15902
subst 15853 13779 15834 15901 15903
intro 15904
gen 15905
mp 15837 15851 15906
gen 15907
mp 63 15832 15908
intro 15909
* 51 193
= 15911 193
imp 56 15912
all 15913
* 51 0
= 15915 0
ind 56
mul0 51
law 15918
mp 15916 15917 15919
* 51 6
= 15921 1
+ 55 51
+ 245 51
= 15924 1
+ 55 0
s 15926
+ 245 0
s 15928
= 15929 1
s 55
= 246 193
refl 15931
law 15933
subst 15932 55 1 1516 15934
= 15929 193
add0 55
law 15937
refl 15927
law 15939
subst 15936 15926 55 15938 15940
subst 15930 15931 193 15935 15941
addS 55 0
law 15943
subst 15925 15927 193 15942 15944
mulS 51 1
law 15946
subst 15922 15923 193 15945 15947
intro 15948
gen 15949
mp 15914 15920 15950
mp 57 15910 15951
intro 15952
= 9408 1
+ 15588 1
+ 15594 5
= 15956 1
= 15956 13
refl 15955
law 15959
subst 15958 15588 0 15598 15960
subst 15957 2 1 15568 15961
mulS 1 0
law 15963
subst 15954 15955 1 15962 15964
gen 15965
mp 54 15953 15966
intro 15967
* 0 193
= 15969 0
imp 49 15970
all 15971
* 0 0
= 15973 0
ind 49
mul0 0
law 15976
mp 15974 15975 15977
* 0 6
= 15979 1
+ 48 0
+ 15803 0
= 15982 1
add0 48
law 15984
subst 15983 48 0 1516 15985
mulS 0 1
law 15987
subst 15980 15981 0 15986 15988
intro 15989
gen 15990
mp 15972 15978 15991
mp 50 15968 15992
intro 15993
= 113 25
imp 15995 4904
= 128 8
= 127 5
imp 15997 15998
all 15999
spec 40 17 1516
spec 16000 5 16001
spec 15996 1 16002
= 135 1
= 14857 1
spec 14 5 11993
subst 16005 13 8 16006 1516
subst 16004 42 8 16007 14893
mp 36 16003 16008
intro 16009
gen 16010
gen 16011
gen 16012
mp 47 15994 16013
intro 16014
+ 17 193
= 16016 14795
imp 16017 37
imp 38 16018
all 16019
= 11967 11997
imp 16021 104
ind 38
subst 15548 11997 1 12001 1516
subst 1853 11967 1 16024 14814
intro 16025
mp 16022 16023 16026
= 14852 9
inj 25 8
law 16029
+ 112 6
= 16031 1
subst 16032 14795 9 15785 1516
= 1 16031
addS 17 1
law 16035
refl 16016
law 16037
subst 16034 16016 14852 16036 16038
subst 14855 16016 9 16033 16039
mp 16028 16030 16040
mp 36 1516 16041
intro 16042
intro 16043
gen 16044
mp 16020 16027 16045
gen 16046
gen 16047
mp 41 16015 16048
intro 16049
+ 112 18
= 16051 1
+ 15662 5
= 16053 1
+ 9366 1
+ 17 112
+ 16056 1
= 16057 10095
spec 9315 17 9316
spec 16058 1 16059
= 16053 13
spec 4403 5 4404
refl 19
law 16063
subst 16061 18 9366 16062 16064
subst 16054 16055 31 16060 16065
= 1 16053
+ 15662 1
= 16068 10094
spec 4458 5 4459
spec 16069 1 16070
subst 16067 19 20 16071 16064
subst 16052 19 31 16066 16072
gen 16073
gen 16074
gen 16075
mp 35 16050 16076
intro 16077
+ 17 13
+ 135 17
= 1 16080
spec 4458 1 4459
spec 9314 5 16082
refl 26
law 16084
subst 16081 26 16079 16083 16085
= 16051 113
refl 20
law 16088
subst 16087 8 13 9614 16089
subst 16052 16079 26 16086 16090
subst 16054 20 26 16091 16071
gen 16092
gen 16093
gen 16094
mp 30 16078 16095
intro 16096
+ 18 193
+ 17 14795
= 16098 16099
imp 21 16100
all 16101
+ 8 0
+ 5 11997
= 16103 16104
ind 21
+ 18 0
= 16107 1
= 18 25
= 1 11967
refl 11997
law 16111
subst 16110 11997 1 12001 16112
refl 8
law 16114
subst 16109 1 11997 16113 16115
add0 8
law 16117
subst 16108 8 16104 16116 16118
mp 16105 16106 16119
+ 15662 6
= 16121 1
s 19
s 16053
= 16124 1
s 20
s 16051
= 16127 1
+ 17 9
+ 112 15736
= 16130 113
= 1 14809
subst 16132 14795 9 15785 14825
refl 16129
law 16134
subst 16131 9 14795 16133 16135
= 1 16130
addS 17 8
law 16138
subst 16137 16129 16126 16139 16135
subst 16128 16129 16099 16136 16140
= 16124 193
refl 16123
law 16143
subst 16142 19 20 1516 16144
subst 16125 16126 16099 16141 16145
addS 18 1
law 16147
subst 16122 16123 16099 16146 16148
intro 16149
gen 16150
mp 16102 16120 16151
gen 16152
gen 16153
mp 24 16097 16154
intro 16155
= 14795 11939
imp 14 16157
all 16158
= 11997 2
ind 14
+ 0 5
= 1 16162
refl 2
law 16164
subst 16163 2 1 15568 16165
subst 15546 1 2 16166 12001
mp 16160 16161 16167
= 15736 1
s 13
= 1 11942
spec 11 1 1516
spec 10 5 16172
subst 16171 11939 16170 16173 12013
= 15736 193
refl 9
law 16176
subst 16175 8 13 1516 16177
subst 16169 16170 11939 16174 16178
subst 14810 9 11939 16179 15785
intro 16180
gen 16181
mp 16159 16168 16182
gen 16183
mp 16 16156 16184
intro 16185
+ 6 193
s 14795
= 16187 16188
imp 10 16189
all 16190
+ 193 0
= 16192 11998
ind 10
+ 6 0
= 16195 1
subst 14749 1 11997 16113 14771
add0 193
law 16198
subst 16196 193 11998 16197 16199
mp 16193 16194 16200
+ 168 6
= 16202 1
s 7
s 11945
= 16205 1
s 9
s 15736
= 16208 193
refl 16207
law 16210
subst 16209 9 14795 16133 16211
= 16205 193
refl 16204
law 16214
subst 16213 7 9 1516 16215
subst 16206 16207 16188 16212 16216
addS 6 1
law 16218
subst 16203 16204 16188 16217 16219
intro 16220
gen 16221
mp 16191 16201 16222
gen 16223
mp 12 16186 16224
intro 16225
+ 0 193
= 16227 193
imp 3 16228
all 16229
+ 0 0
= 16231 0
ind 3
add0 0
law 16234
mp 16232 16233 16235
+ 0 6
= 16237 1
s 2
s 16162
= 16240 193
refl 16239
law 16242
subst 16241 2 1 1516 16243
addS 0 1
law 16245
subst 16238 16239 193 16244 16246
intro 16247
gen 16248
mp 16230 16236 16249
mp 4 16226 16250"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((((Nat.succ 0) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ 0)) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (n2 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ 0))) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ ((∃ n3 : Nat, ((n2 + n3) = (Nat.succ 0))) ∧ (∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (n2 * n0)))))))))) → (n1 = 0)))) :=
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
