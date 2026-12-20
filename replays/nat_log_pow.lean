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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 1 5
s 11
= 4 12
imp 13 7
all 14
imp 15 7
v n2
* 3 12
+ 18 1
= 17 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 16 24
imp 25 7
s 17
+ 27 3
v n7
= 28 29
imp 30 7
all 31
imp 32 7
s 5
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 5
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n8
* 5 53
s 54
+ 55 3
s 27
* 57 36
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 33 73
all 74
all 75
s 43
+ 77 3
v n5
s 79
* 80 5
s 81
= 78 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 43
= 17 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 95 7
imp 76 96
imp 97 7
imp 98 7
imp 26 99
imp 100 7
imp 101 7
all 102
imp 103 7
imp 104 7
all 105
imp 106 7
+ 43 3
= 108 1
imp 109 7
all 110
imp 111 7
= 3 0
imp 112 113
= 5 0
imp 115 113
= 4 43
imp 117 7
all 118
imp 119 7
+ 1 3
= 121 17
imp 122 7
all 123
imp 124 7
v n6
= 28 126
imp 127 7
all 128
imp 129 7
v n9
* 5 131
s 132
+ 133 3
= 134 59
imp 135 7
all 136
imp 137 7
+ 64 132
= 43 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 138 144
imp 145 7
imp 52 146
imp 130 147
all 148
all 149
s 36
+ 151 3
* 77 5
s 153
= 152 154
imp 155 7
all 156
imp 157 7
* 3 154
+ 159 36
= 17 160
imp 161 7
all 162
imp 163 7
imp 164 7
imp 158 165
imp 166 7
imp 167 7
imp 150 168
imp 169 7
imp 170 7
imp 26 171
imp 172 7
imp 173 7
all 174
imp 175 7
imp 176 7
all 177
imp 178 7
+ 5 3
= 180 36
imp 181 7
all 182
imp 183 7
* 5 79
= 152 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 184 190
imp 191 7
imp 192 7
imp 179 193
imp 194 7
imp 195 7
all 196
imp 197 7
imp 125 198
imp 120 199
imp 200 7
imp 116 201
imp 202 7
imp 203 7
imp 114 204
imp 205 7
= 3 17
imp 206 207
imp 107 208
all 209
all 210
all 211
imp 10 212
all 213"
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
imp 342 1453
imp 337 1475
imp 333 1476
imp 658 1477
imp 1432 1478
all 1479
all 1480
all 1481
all 1482
= 722 112
imp 1484 89
all 1485
imp 1486 89
s 146
+ 1488 1
= 1489 148
imp 1490 89
all 1491
imp 1492 89
imp 108 1493
imp 237 1494
imp 1487 1495
all 1496
all 1497
all 1498
all 1499
imp 241 243
imp 191 243
= 169 338
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 204 1507
imp 1508 89
imp 1509 89
imp 1079 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 369 1515
imp 232 1516
imp 1517 89
imp 1502 1518
imp 1519 89
imp 1520 89
imp 1501 1521
imp 1522 89
imp 926 1523
imp 232 1524
all 1525
all 1526
all 1527
imp 1426 1282
imp 243 1282
imp 1205 1318
imp 1531 89
imp 1532 89
imp 259 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 305 390
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 337 1546
imp 1547 89
imp 1548 89
imp 1541 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 237 1554
imp 1432 1555
imp 1556 89
imp 1530 1557
imp 1558 89
imp 1559 89
imp 1529 1560
imp 1561 89
imp 1151 1549
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 237 1567
imp 1432 1568
imp 1569 89
imp 244 1570
imp 1571 89
imp 1572 89
imp 1454 1573
imp 1574 89
imp 1281 243
imp 1049 1302
all 1577
all 1578
imp 1579 1068
imp 1580 89
imp 1581 89
imp 259 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
= 722 975
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 533 1595
imp 1596 89
imp 1597 89
imp 1590 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 658 1603
imp 1276 1604
imp 1605 89
imp 1428 1606
imp 1607 89
imp 1608 89
imp 1576 1609
imp 1610 89
imp 1281 191
imp 264 1302
all 1613
all 1614
imp 1615 322
imp 1616 89
imp 1617 89
imp 259 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 1598
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 658 1631
imp 1276 1632
imp 1633 89
imp 1455 1634
imp 1635 89
imp 1636 89
imp 1612 1637
imp 1638 89
imp 1639 104
imp 1611 1640
+ 260 1
= 1642 51
imp 1643 89
all 1644
imp 1645 89
imp 1646 243
imp 1284 243
= 228 260
imp 1649 89
all 1650
imp 1651 89
v n11
* 5 1653
s 1654
+ 1655 1
= 1656 286
imp 1657 89
all 1658
imp 1659 89
+ 291 1654
= 127 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
imp 279 1668
imp 1049 1669
all 1670
all 1671
imp 1672 1068
imp 1673 89
imp 1674 89
imp 259 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
= 1334 897
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1333 1688
imp 1689 89
imp 1690 89
imp 1683 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 529 1696
imp 1652 1697
imp 1698 89
imp 1648 1699
imp 1700 89
imp 1701 89
imp 1647 1702
imp 1703 89
imp 1646 191
imp 1284 191
imp 264 1669
all 1707
all 1708
imp 1709 322
imp 1710 89
imp 1711 89
imp 259 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 1691
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 529 1725
imp 1652 1726
imp 1727 89
imp 1706 1728
imp 1729 89
imp 1730 89
imp 1705 1731
imp 1732 89
imp 1733 104
imp 1704 1734
all 1735
+ 683 1
= 1737 51
imp 1738 89
all 1739
imp 1740 89
imp 1741 243
= 228 683
imp 1743 89
all 1744
imp 1745 89
v n12
* 5 1747
s 1748
+ 1749 1
= 1750 286
imp 1751 89
all 1752
imp 1753 89
+ 291 1748
= 127 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1754 1760
imp 1761 89
imp 279 1762
imp 1049 1763
all 1764
all 1765
imp 1766 1068
imp 1767 89
imp 1768 89
imp 259 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 722 281
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 533 1782
imp 1783 89
imp 1784 89
imp 1777 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 658 1790
imp 1746 1791
imp 1792 89
imp 1428 1793
imp 1794 89
imp 1795 89
imp 1742 1796
imp 1797 89
imp 1741 191
imp 264 1763
all 1800
all 1801
imp 1802 322
imp 1803 89
imp 1804 89
imp 259 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 1785
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 658 1818
imp 1746 1819
imp 1820 89
imp 1455 1821
imp 1822 89
imp 1823 89
imp 1799 1824
imp 1825 89
imp 1826 104
imp 1798 1827
all 1828
all 1829
hyp
spec 1473 112 1831
spec 1830 5 1832
spec 1736 1 1833
spec 1641 17 1834
mp 1575 1835 1831
imp 1281 1284
imp 191 1284
= 169 862
imp 1839 89
all 1840
imp 1841 89
imp 1842 1302
all 1843
all 1844
s 683
* 1846 5
s 1847
= 305 1848
imp 1849 89
all 1850
imp 1851 89
* 1 1848
+ 1853 112
= 17 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1852 1859
imp 1860 89
imp 1861 89
imp 1845 1862
imp 1863 89
imp 1864 89
imp 259 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
= 169 975
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 204 1878
imp 1879 89
imp 1880 89
imp 1873 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 369 1886
imp 1276 1887
imp 1888 89
imp 1838 1889
imp 1890 89
imp 1891 89
imp 1837 1892
imp 1893 89
imp 1541 1894
imp 1276 1895
= 169 897
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 204 1901
imp 1902 89
imp 1903 89
imp 1683 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 369 1909
imp 1652 1910
imp 1911 89
imp 1502 1912
imp 1913 89
imp 1914 89
imp 1647 1915
imp 1916 89
imp 1626 1917
imp 1652 1918
all 1919
spec 1527 112 1831
spec 1920 17 1921
spec 1896 5 1922
mp 1432 1923 1831
mp 1115 1924 1831
mp 1562 1836 1925
intro 1926
intro 1927
gen 1928
gen 1929
gen 1930
intro 1931
gen 1932
intro 1933
= 7 1393
imp 1935 89
all 1936
imp 1937 89
imp 1506 1562
imp 204 1939
imp 1079 1940
imp 237 1941
imp 1432 1942
imp 1545 1611
imp 337 1944
imp 1151 1945
imp 658 1946
imp 1276 1947
all 1948
= 305 975
imp 1950 89
all 1951
imp 1952 89
= 722 897
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 533 1958
imp 1959 89
imp 1960 89
imp 1683 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 658 1966
imp 1652 1967
imp 1968 89
imp 1428 1969
imp 1970 89
imp 1971 89
imp 1647 1972
imp 1973 89
imp 1953 1974
imp 337 1975
imp 1626 1976
imp 658 1977
imp 1652 1978
all 1979
all 1980
spec 1482 17 1831
spec 1981 1 1982
spec 1949 5 1983
spec 1943 1 1984
mp 232 1985 1831
imp 1079 369
imp 1151 369
all 1988
spec 1258 17 1831
= 233 227
imp 1991 89
all 1992
imp 1993 89
= 228 5
imp 1995 89
all 1996
imp 1997 89
imp 1998 369
imp 1994 1999
imp 108 369
imp 237 2001
all 2002
spec 125 51 1831
spec 2003 227 2004
spec 2000 17 2005
spec 102 51 1831
mp 1994 2006 2007
mp 232 2008 1831
mp 658 1990 2009
spec 1989 5 2010
spec 1987 1 2011
mp 926 2012 1831
mp 369 1986 2013
mp 926 2014 1831
spec 92 1 1831
mp 92 2015 2016
+ 246 1
= 2018 1393
imp 2019 89
all 2020
imp 2021 89
= 7 246
imp 2023 89
all 2024
imp 2025 89
* 51 17
s 2027
= 169 2028
imp 2029 89
all 2030
imp 2031 89
+ 2028 1
= 2033 5
imp 2034 89
all 2035
imp 2036 89
imp 2037 186
imp 2032 2038
* 1 17
= 305 5
imp 2041 89
all 2042
imp 2043 89
imp 108 2044
imp 1359 2045
all 2046
s 55
spec 125 193 1831
spec 2047 2048 2049
spec 2039 2040 2050
= 193 2048
= 6 1
imp 2053 186
spec 110 193 1831
spec 2054 2048 2055
= 1 246
= 246 1
+ 1 51
spec 15 1 1831
spec 14 51 2060
+ 5 51
= 1 2062
= 2062 1
+ 1 0
s 2065
+ 5 0
s 2067
= 2068 193
add0 1
law 2070
refl 2066
law 2072
subst 2069 2065 1 2071 2073
addS 1 0
law 2075
subst 2064 2066 193 2074 2076
refl 2059
law 2078
subst 2063 2059 193 2077 2079
= 246 193
spec 56 1 1831
refl 2048
law 2083
subst 2081 55 1 2082 2084
subst 2058 193 2059 2080 2085
subst 2058 2059 233 2061 2086
subst 2057 2048 233 2087 2084
subst 2053 2059 233 2061 2080
subst 2053 233 2048 2088 2089
mp 2052 2056 2090
mp 2026 2051 2091
+ 148 1
= 2093 1393
imp 2094 89
all 2095
imp 2096 89
= 2018 148
imp 2098 89
all 2099
imp 2100 89
= 2033 146
imp 2102 89
all 2103
imp 2104 89
= 147 5
imp 2106 89
all 2107
imp 2108 89
imp 2109 2037
imp 2105 2110
* 51 112
s 2112
+ 2113 1
= 2114 17
imp 2115 89
all 2116
imp 2117 89
= 2114 5
imp 2119 89
all 2120
imp 2121 89
imp 108 2122
imp 2118 2123
all 2124
spec 125 2048 1831
spec 2125 70 2126
spec 2111 2040 2127
* 127 5
= 2033 2129
imp 2130 89
all 2131
imp 2132 89
imp 108 2133
imp 237 2134
imp 1432 2135
* 389 5
= 2033 2137
imp 2138 89
all 2139
imp 2140 89
imp 108 2141
imp 237 2142
imp 1276 2143
all 2144
= 2033 148
imp 2146 89
all 2147
imp 2148 89
imp 108 2149
imp 237 2150
imp 232 2151
all 2152
all 2153
spec 1499 51 1831
spec 2154 17 2155
spec 2145 1 2156
spec 2136 1 2157
mp 232 2158 1831
mp 369 2159 2013
mp 92 2160 2016
mp 2101 2128 2161
= 70 2040
= 148 1
imp 2164 2109
spec 110 70 1831
spec 2165 2040 2166
= 435 1080
spec 66 17 1831
spec 2168 1 2169
mp 2163 2167 2170
mp 2097 2162 2171
mp 2022 2092 2172
mp 1938 2017 2173
intro 2174
intro 2175
gen 2176
gen 2177
gen 2178
mp 1528 1934 2179
intro 2180
* 306 17
+ 2182 1
= 2183 148
imp 2184 89
all 2185
imp 2186 89
= 1489 2182
imp 2188 89
all 2189
imp 2190 89
* 723 112
= 1162 2192
imp 2193 89
all 2194
imp 2195 89
+ 2192 1
= 2197 5
imp 2198 89
all 2199
imp 2200 89
= 1162 5
imp 2202 89
all 2203
imp 2204 89
imp 2201 2205
imp 2196 2206
* 260 127
s 2208
+ 2209 1
= 2210 17
imp 2211 89
all 2212
imp 2213 89
= 2210 5
imp 2215 89
all 2216
imp 2217 89
imp 108 2218
imp 2214 2219
all 2220
* 304 5
s 148
spec 125 2223 1831
spec 2221 2222 2224
spec 2207 70 2225
+ 146 51
+ 2227 1
= 2228 2182
imp 2229 89
all 2230
imp 2231 89
= 1489 2227
imp 2233 89
all 2234
imp 2235 89
+ 1160 51
= 1162 2237
imp 2238 89
all 2239
imp 2240 89
+ 2237 1
= 2242 5
imp 2243 89
all 2244
imp 2245 89
imp 2246 2205
imp 2241 2247
+ 148 51
spec 2221 2249 2224
spec 2248 2222 2250
= 2223 2249
= 1488 1
imp 2253 2205
spec 110 2223 1831
spec 2254 2249 2255
+ 51 1393
= 1 2227
= 2227 1
+ 1393 51
* 17 127
+ 2261 1
+ 1 2261
= 2262 2263
spec 15 1393 1831
spec 2264 51 2265
= 2227 2059
* 127 1
* 1 127
= 2268 2269
spec 66 112 1831
spec 2270 5 2271
refl 2249
law 2273
subst 2267 148 1393 2272 2274
subst 2259 2260 2257 2266 2275
subst 2258 2249 2257 2276 2274
s 1393
+ 2261 51
= 1 2279
= 2279 1
+ 1393 0
s 2282
+ 2261 0
s 2284
= 2285 193
add0 1393
law 2287
refl 2283
law 2289
subst 2286 2282 1393 2288 2290
addS 1393 0
law 2292
subst 2281 2283 2278 2291 2293
refl 2260
law 2295
subst 2280 2260 2278 2294 2296
= 1488 193
refl 2223
law 2299
subst 2298 148 1393 2272 2300
subst 2253 2278 2260 2297 2301
subst 2253 2260 2257 2266 2302
subst 2253 2257 2249 2277 2303
mp 2252 2256 2304
mp 2236 2251 2305
+ 146 17
+ 2307 1
= 2308 2182
imp 2309 89
all 2310
imp 2311 89
= 2228 2307
imp 2313 89
all 2314
imp 2315 89
+ 1160 112
= 2242 2317
imp 2318 89
all 2319
imp 2320 89
+ 2317 1
= 2322 5
imp 2323 89
all 2324
imp 2325 89
imp 2326 2246
imp 2321 2327
+ 2208 51
+ 2329 1
= 2330 17
imp 2331 89
all 2332
imp 2333 89
= 2330 5
imp 2335 89
all 2336
imp 2337 89
imp 108 2338
imp 2334 2339
all 2340
+ 148 5
spec 125 2249 1831
spec 2341 2342 2343
spec 2328 2222 2344
= 147 146
imp 2346 89
all 2347
imp 2348 89
+ 1160 1
= 2350 1160
imp 2351 89
all 2352
imp 2353 89
+ 1160 5
= 2242 2355
imp 2356 89
all 2357
imp 2358 89
imp 369 2359
imp 2354 2360
+ 2208 1
= 2362 2208
imp 2363 89
all 2364
imp 2365 89
+ 2208 17
+ 2367 1
+ 2208 5
= 2368 2369
imp 2370 89
all 2371
imp 2372 89
imp 108 2373
imp 2366 2374
all 2375
* 683 389
+ 2377 1
= 2378 112
imp 2379 89
all 2380
imp 2381 89
+ 2377 17
+ 2383 1
= 2384 135
imp 2385 89
all 2386
imp 2387 89
imp 108 2388
imp 2382 2389
all 2390
all 2391
spec 144 148 1831
spec 2392 148 2393
spec 2376 51 2394
spec 2361 5 2395
spec 92 148 1831
mp 2349 2396 2397
mp 237 2398 1831
mp 2316 2345 2399
= 2342 2222
= 2307 1
imp 2402 2326
spec 110 2342 1831
spec 2403 2222 2404
+ 5 1393
= 1 2182
= 2182 1
+ 51 112
* 2409 5
+ 51 127
* 2411 17
= 2412 1
+ 245 148
+ 2027 146
= 2415 1
+ 5 148
+ 17 146
= 2418 25
refl 2417
law 2420
subst 2419 148 1393 2272 2421
+ 1 146
= 2415 2423
spec 56 5 1831
refl 2414
law 2426
subst 2424 245 5 2425 2427
subst 2416 2417 2406 2422 2428
* 2411 1
+ 55 2268
= 2430 2431
+ 51 5
* 2433 1
+ 55 59
= 2434 2435
all 2436
spec 80 51 1831
spec 2437 112 2438
spec 2432 5 2439
subst 2413 2414 2406 2429 2440
= 2182 2040
= 306 1
+ 112 51
+ 1 127
= 128 2445
spec 15 112 1831
spec 2446 51 2447
+ 127 51
= 1 2449
= 2449 1
+ 112 0
s 2452
+ 127 0
s 2454
= 2455 193
add0 112
law 2457
refl 2453
law 2459
subst 2456 2452 112 2458 2460
addS 112 0
law 2462
subst 2451 2453 304 2461 2463
refl 2444
law 2465
subst 2450 2444 304 2464 2466
subst 2443 2444 2409 2448 2467
refl 2222
law 2469
subst 2442 304 2409 2468 2470
subst 2408 2410 2406 2441 2471
subst 2407 2222 2406 2472 2470
+ 1393 5
spec 2264 5 2265
= 2307 42
refl 2342
law 2477
subst 2476 148 1393 2272 2478
subst 2402 2474 2406 2475 2479
subst 2402 2406 2222 2473 2480
mp 2401 2405 2481
mp 2312 2400 2482
mp 2232 2306 2483
mp 2191 2226 2484
= 1334 127
imp 2486 89
all 2487
imp 2488 89
= 2197 2129
imp 2490 89
all 2491
imp 2492 89
imp 121 2493
imp 2489 2494
+ 927 1
= 2496 389
imp 2497 89
all 2498
imp 2499 89
* 927 17
+ 2501 1
= 2502 2137
imp 2503 89
all 2504
imp 2505 89
imp 108 2506
imp 2500 2507
all 2508
+ 1846 1
= 2510 112
imp 2511 89
all 2512
imp 2513 89
* 1846 17
+ 2515 1
= 2516 148
imp 2517 89
all 2518
imp 2519 89
imp 108 2520
imp 2514 2521
all 2522
all 2523
spec 157 304 1831
spec 2524 17 2525
spec 2509 5 2526
spec 2495 1 2527
mp 1487 2528 1831
mp 108 2529 1831
mp 2187 2485 2530
intro 2531
intro 2532
intro 2533
gen 2534
gen 2535
gen 2536
gen 2537
mp 1500 2181 2538
intro 2539
= 228 51
imp 2541 89
all 2542
imp 2543 89
spec 181 51 1831
= 1277 5
imp 2546 89
all 2547
imp 2548 89
imp 2549 1998
imp 1276 2550
imp 108 1998
imp 1384 2552
all 2553
spec 125 227 1831
spec 2554 112 2555
spec 2551 51 2556
mp 1432 2557 1831
mp 1426 2558 1831
mp 2544 2545 2559
intro 2560
dne 2561
intro 2562
mp 1427 1831 2563
spec 181 0 1831
= 113 0
imp 2566 89
all 2567
imp 2568 89
imp 794 369
imp 529 2570
spec 2003 17 2004
spec 2571 0 2572
mp 658 2573 1831
= 112 1
imp 2575 794
spec 110 17 1831
spec 2576 0 2577
mp 1282 2578 1831
mp 2569 2574 2579
mp 1388 2565 2580
intro 2581
dne 2582
intro 2583
mp 1428 1831 2584
spec 1443 1 1831
mp 333 1831 1831
mp 337 1831 1831
mp 342 2588 1831
intro 2589
mp 345 2587 2590
intro 2591
mp 348 2586 2592
intro 2593
intro 2594
intro 2595
mp 1447 2585 2596
intro 2597
mp 1450 2564 2598
intro 2599
intro 2600
intro 2601
intro 2602
intro 2603
intro 2604
gen 2605
gen 2606
gen 2607
gen 2608
mp 1483 2540 2609
intro 2610
imp 1426 89
imp 1282 89
= 17 1
imp 337 2614
imp 121 2615
spec 214 5 1831
spec 2616 1 2617
imp 219 89
spec 225 1 1831
spec 224 5 2620
imp 1626 1342
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 529 2626
imp 1276 2627
imp 2628 89
imp 1706 2629
imp 2630 89
imp 2631 89
imp 1612 2632
imp 2633 89
imp 2634 2626
imp 529 2635
imp 1276 2636
= 305 897
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 337 2642
imp 2643 89
imp 2644 89
imp 1720 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 237 2650
imp 1652 2651
imp 2652 89
imp 244 2653
imp 2654 89
imp 2655 89
imp 1705 2656
imp 2657 89
imp 2658 2650
imp 237 2659
imp 1652 2660
all 2661
spec 364 112 1831
spec 2662 17 2663
spec 2637 5 2664
mp 1432 2665 1831
mp 658 2666 1831
mp 1453 2667 1831
= 722 127
imp 2669 89
all 2670
imp 2671 89
spec 181 112 1831
= 1334 17
imp 2674 89
all 2675
imp 2676 89
= 1334 5
imp 2678 89
all 2679
imp 2680 89
imp 108 2681
imp 2677 2682
= 2496 17
imp 2684 89
all 2685
imp 2686 89
= 2496 5
imp 2688 89
all 2689
imp 2690 89
imp 108 2691
imp 2687 2692
all 2693
spec 125 304 1831
spec 2694 1 2695
spec 2683 112 2696
imp 1590 1342
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 529 2702
imp 1276 2703
imp 2704 89
imp 1648 2705
imp 2706 89
imp 2707 89
imp 1576 2708
imp 2709 89
imp 1646 1282
= 127 0
imp 2712 1282
imp 1202 1669
all 2714
all 2715
imp 2716 1318
imp 2717 89
imp 2718 89
imp 259 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
= 8 260
imp 2728 89
all 2729
imp 2730 89
= 2496 897
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2731 2736
imp 2737 89
imp 2738 89
imp 2727 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 1263 2744
imp 1652 2745
imp 2746 89
imp 2713 2747
imp 2748 89
imp 2749 89
imp 2711 2750
imp 2751 89
= 305 127
imp 2753 89
all 2754
imp 2755 89
imp 1329 2681
imp 2756 2757
imp 2752 2758
imp 1263 2759
imp 1652 2760
= 233 260
imp 2762 89
all 2763
imp 2764 89
imp 1741 1284
= 389 0
imp 2767 1284
imp 1842 1763
all 2769
all 2770
imp 2771 1862
imp 2772 89
imp 2773 89
imp 259 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
= 8 683
imp 2783 89
all 2784
imp 2785 89
= 2510 281
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2786 2791
imp 2792 89
imp 2793 89
imp 2782 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2765 2799
imp 1746 2800
imp 2801 89
imp 2768 2802
imp 2803 89
imp 2804 89
imp 2766 2805
imp 2806 89
= 722 17
imp 2808 89
all 2809
imp 2810 89
imp 1720 2691
imp 2811 2812
imp 2807 2813
imp 2765 2814
imp 1746 2815
all 2816
= 228 280
imp 2818 89
all 2819
imp 2820 89
= 233 683
imp 2822 89
all 2823
imp 2824 89
+ 280 1
= 2826 51
imp 2827 89
all 2828
imp 2829 89
imp 2830 1282
= 260 0
imp 2832 1282
v n13
* 5 2834
s 2835
+ 2836 1
= 2837 286
imp 2838 89
all 2839
imp 2840 89
+ 291 2835
= 127 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 279 2849
imp 1202 2850
all 2851
all 2852
imp 2853 1318
imp 2854 89
imp 2855 89
imp 259 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
= 8 280
imp 2865 89
all 2866
imp 2867 89
s 280
+ 2869 1
= 2870 1122
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
imp 2877 89
imp 2864 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2825 2883
imp 2821 2884
imp 2885 89
imp 2833 2886
imp 2887 89
imp 2888 89
imp 2831 2889
imp 2890 89
= 2510 5
imp 2892 89
all 2893
imp 2894 89
imp 1813 2895
imp 1359 2896
imp 2891 2897
imp 2825 2898
imp 2821 2899
all 2900
all 2901
= 228 862
imp 2903 89
all 2904
imp 2905 89
+ 862 1
= 2907 51
imp 2908 89
all 2909
imp 2910 89
imp 2911 1282
v n14
* 5 2913
s 2914
+ 2915 1
= 2916 286
imp 2917 89
all 2918
imp 2919 89
+ 291 2914
= 127 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
imp 279 2928
imp 1202 2929
all 2930
all 2931
imp 2932 1318
imp 2933 89
imp 2934 89
imp 259 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
= 1334 1287
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 1333 2948
imp 2949 89
imp 2950 89
imp 2943 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 529 2956
imp 2906 2957
imp 2958 89
imp 1285 2959
imp 2960 89
imp 2961 89
imp 2912 2962
imp 2963 89
imp 264 2850
all 2965
all 2966
imp 2967 322
imp 2968 89
imp 2969 89
imp 259 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 1363
imp 1359 2979
imp 2964 2980
imp 529 2981
imp 2906 2982
all 2983
all 2984
all 2985
spec 1372 127 1831
spec 2986 112 2987
spec 2902 5 2988
spec 2817 17 2989
spec 2761 1 2990
mp 1276 2991 1831
mp 529 2992 1831
mp 2710 2993 1831
mp 879 2994 1831
mp 1246 2995 1831
mp 1363 2697 2996
mp 533 2997 1831
mp 2672 2673 2998
intro 2999
mp 1436 1831 1831
intro 3001
intro 3002
mp 1438 1831 3003
intro 3004
dne 3005
mp 1436 3000 3006
intro 3007
mp 533 1831 1831
intro 3009
intro 3010
mp 1438 1831 3011
intro 3012
dne 3013
mp 533 3008 3014
intro 3015
mp 1439 1831 1831
intro 3017
intro 3018
mp 1441 1831 3019
intro 3020
dne 3021
mp 1439 3016 3022
intro 3023
mp 1246 1831 1831
intro 3025
intro 3026
mp 1441 1831 3027
intro 3028
dne 3029
mp 1246 3024 3030
intro 3031
mp 1442 3032 1831
mp 89 1831 3033
intro 3034
gen 3035
mp 1444 2668 3036
intro 3037
dne 3038
intro 3039
mp 2619 2621 3040
mp 108 2618 3041
imp 2044 89
imp 3043 337
spec 225 5 1831
spec 3044 1 3045
spec 2637 1 2664
mp 1432 3047 1831
mp 658 3048 1831
mp 1468 3049 1831
imp 1646 1284
imp 2712 1284
imp 1842 1669
all 3053
all 3054
imp 3055 1862
imp 3056 89
imp 3057 89
imp 259 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 2739
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 1263 3071
imp 1652 3072
imp 3073 89
imp 3052 3074
imp 3075 89
imp 3076 89
imp 3051 3077
imp 3078 89
imp 1590 2681
imp 1487 3080
imp 3079 3081
imp 1263 3082
imp 1652 3083
imp 1741 2712
imp 2767 2712
= 169 1286
imp 3087 89
all 3088
imp 3089 89
imp 3090 1763
all 3091
all 3092
* 2869 5
s 3094
= 305 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 112
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
imp 3108 89
imp 3093 3109
imp 3110 89
imp 3111 89
imp 259 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 2794
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 2765 3125
imp 1746 3126
imp 3127 89
imp 3086 3128
imp 3129 89
imp 3130 89
imp 3085 3131
imp 3132 89
imp 2677 2812
imp 3133 3134
imp 2765 3135
imp 1746 3136
all 3137
spec 2902 17 2988
spec 3138 5 3139
spec 3084 1 3140
mp 1276 3141 1831
mp 529 3142 1831
mp 1355 3143 1831
mp 1359 3144 1831
mp 1151 3145 1831
mp 1363 2697 3146
mp 533 3147 1831
mp 2672 2673 3148
intro 3149
mp 1436 3150 3006
intro 3151
mp 533 3152 3014
intro 3153
mp 1456 1831 3019
intro 3155
dne 3156
mp 1439 3154 3157
intro 3158
mp 1151 1831 1831
intro 3160
intro 3161
mp 1456 1831 3162
intro 3163
dne 3164
mp 1151 3159 3165
intro 3166
mp 1457 3167 1831
mp 89 1831 3168
intro 3169
gen 3170
mp 1459 3050 3171
intro 3172
dne 3173
intro 3174
mp 223 3046 3175
mp 204 3042 3176
intro 3177
= 0 17
imp 3179 89
= 2 112
imp 3181 89
all 3182
imp 3183 89
= 0 1
imp 3185 89
imp 3186 369
imp 97 3187
spec 210 0 1831
spec 3188 17 3189
spec 97 17 1831
mp 3184 3190 3191
refl 0
law 3193
subst 191 0 17 1831 3194
mp 1282 1831 3195
intro 3196
mp 3180 3192 3197
mp 658 3178 3198
intro 3199
imp 2549 89
= 7 389
imp 3202 89
all 3203
imp 3204 89
imp 3201 3205
spec 221 112 1831
spec 3206 51 3207
mp 2612 3208 1831
mp 1432 3200 3209
mp 104 1831 3210
intro 3211
= 1 5
= 233 390
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 1392 3218
imp 3219 89
imp 3220 89
imp 1151 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 1388 3226
imp 1432 3227
imp 3228 89
imp 1380 3229
imp 3230 89
imp 3231 89
imp 1454 3232
imp 3233 89
= 233 975
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 1392 3239
imp 3240 89
imp 3241 89
imp 1626 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 1388 3247
imp 1276 3248
imp 3249 89
imp 1380 3250
imp 3251 89
imp 3252 89
imp 1612 3253
imp 3254 89
imp 3255 191
spec 1416 112 1831
spec 3256 1 3257
imp 1590 1881
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 369 3263
imp 1276 3264
imp 3265 89
imp 1502 3266
imp 3267 89
imp 3268 89
imp 1576 3269
imp 3270 89
subst 3271 17 0 1831 1831
mp 3234 3258 3272
refl 1
law 3274
subst 3213 1 0 3273 3275
imp 1379 243
imp 1246 3221
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 1388 3282
imp 1432 3283
imp 3284 89
imp 3277 3285
imp 3286 89
imp 3287 89
imp 1427 3288
imp 3289 89
spec 3256 5 3257
imp 191 1282
imp 1329 1881
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 369 3297
imp 1276 3298
imp 3299 89
imp 3292 3300
imp 3301 89
imp 3302 89
imp 1283 3303
imp 3304 89
subst 3305 17 0 1831 1831
mp 3290 3291 3306
subst 2614 0 1 3276 3307
mp 104 1831 3308
intro 3309
mp 2613 3212 3310
intro 3311
dne 3312
mp 104 1831 3313
intro 3314
imp 2634 191
imp 1281 3316
imp 2658 191
imp 1646 3318
all 3319
spec 1421 112 1831
spec 3320 17 3321
spec 3317 1 3322
mp 1426 3323 1831
mp 1468 3324 1831
subst 3213 1 0 3325 3275
spec 3317 5 3322
mp 1426 3327 1831
mp 1453 3328 1831
subst 2614 0 1 3326 3329
mp 104 1831 3330
intro 3331
mp 2612 3315 3332
intro 3333
dne 3334
intro 3335
intro 3336
gen 3337
gen 3338
gen 3339
gen 3340
mp 1474 2611 3341
intro 3342
mp 242 1831 1831
intro 3344
intro 3345
mp 358 1831 3346
intro 3347
dne 3348
mp 241 3349 1831
intro 3350
intro 3351
gen 3352
gen 3353
gen 3354
mp 1422 3343 3355
intro 3356
mp 1411 1831 1831
intro 3358
intro 3359
mp 1413 1831 3360
intro 3361
dne 3362
mp 1380 1831 1831
intro 3364
intro 3365
mp 1410 3363 3366
intro 3367
dne 3368
mp 1379 3369 3194
intro 3370
gen 3371
gen 3372
mp 1417 3357 3373
intro 3374
imp 2712 191
imp 1720 2739
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 1263 3381
imp 1652 3382
imp 3383 89
imp 3376 3384
imp 3385 89
imp 3386 89
imp 1705 3387
imp 3388 89
imp 3389 3381
imp 1263 3390
imp 1652 3391
= 305 281
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 337 3397
imp 3398 89
imp 3399 89
imp 1813 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 237 3405
imp 1746 3406
imp 3407 89
imp 244 3408
imp 3409 89
imp 3410 89
imp 1799 3411
imp 3412 89
imp 3413 3405
imp 237 3414
imp 1746 3415
all 3416
spec 364 127 1831
spec 3417 112 3418
spec 3392 17 3419
mp 1276 3420 1831
mp 529 3421 1831
mp 1355 3422 1831
+ 975 1
= 3424 17
imp 3425 89
all 3426
imp 3427 89
* 17 683
= 2496 3429
imp 3430 89
all 3431
imp 3432 89
+ 3429 1
= 3434 5
imp 3435 89
all 3436
imp 3437 89
imp 3438 2691
imp 3433 3439
= 2510 17
imp 3441 89
all 3442
imp 3443 89
imp 108 2895
imp 3444 3445
all 3446
* 1 389
spec 125 306 1831
spec 3447 3448 3449
spec 3440 5 3450
mp 1338 3451 1831
imp 1579 1104
imp 3453 89
imp 3454 89
imp 259 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
= 169 2869
imp 3464 89
all 3465
imp 3466 89
imp 3467 1302
all 3468
all 3469
* 112 280
s 3471
+ 3472 1
s 927
* 3474 5
s 3475
= 3473 3476
imp 3477 89
all 3478
imp 3479 89
* 1 3476
+ 3481 3471
= 17 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3480 3487
imp 3488 89
imp 3489 89
imp 3470 3490
imp 3491 89
imp 3492 89
imp 259 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
s 862
= 169 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 1669
all 3507
all 3508
* 127 862
s 3510
+ 3511 1
s 1846
* 3513 5
s 3514
= 3512 3515
imp 3516 89
all 3517
imp 3518 89
* 1 3515
+ 3520 3510
= 17 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3519 3526
imp 3527 89
imp 3528 89
imp 3509 3529
imp 3530 89
imp 3531 89
imp 259 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 2727 3438
imp 3540 3541
imp 2489 3542
imp 2825 3543
= 233 280
imp 3545 89
all 3546
imp 3547 89
s 1286
= 169 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 1763
all 3554
all 3555
s 2869
* 3557 5
s 3558
= 722 3559
imp 3560 89
all 3561
imp 3562 89
* 1 3559
+ 3564 127
= 17 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3563 3570
imp 3571 89
imp 3572 89
imp 3556 3573
imp 3574 89
imp 3575 89
imp 259 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 2782 108
imp 3584 3585
imp 2500 3586
imp 3548 3587
all 3588
= 233 862
imp 3590 89
all 3591
imp 3592 89
s 1653
= 169 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 2850
all 3599
all 3600
s 3502
* 3602 5
s 3603
= 722 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 127
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 89
imp 3601 3618
imp 3619 89
imp 3620 89
imp 259 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 1049 2850
all 3630
all 3631
imp 3632 1068
imp 3633 89
imp 3634 89
imp 259 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 108
imp 3629 3644
imp 2514 3645
imp 3593 3646
all 3647
all 3648
= 233 1286
imp 3650 89
all 3651
imp 3652 89
imp 2932 1221
imp 3654 89
imp 3655 89
imp 259 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 1049 2929
all 3665
all 3666
imp 3667 1068
imp 3668 89
imp 3669 89
imp 259 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 108
imp 3664 3679
imp 132 3680
imp 3653 3681
all 3682
all 3683
all 3684
spec 1271 389 1831
spec 3685 304 3686
spec 3649 17 3687
spec 3589 3448 3688
spec 3544 5 3689
spec 2000 389 2005
mp 1994 3691 2007
mp 1652 3692 1831
mp 2765 3690 3693
mp 1487 3694 1831
* 112 862
s 3696
+ 3697 1
= 3698 3515
imp 3699 89
all 3700
imp 3701 89
+ 3520 3696
= 17 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3702 3708
imp 3709 89
imp 3710 89
imp 3509 3711
imp 3712 89
imp 3713 89
imp 259 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3066 3722
imp 931 1763
all 3724
all 3725
* 112 1286
s 3727
+ 3728 1
= 3729 940
imp 3730 89
all 3731
imp 3732 89
+ 945 3727
= 17 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3741 89
imp 3726 3742
imp 3743 89
imp 3744 89
imp 259 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 1813 3753
all 3754
spec 968 389 1831
spec 3755 112 3756
spec 3723 1 3757
mp 1329 3758 1831
mp 3501 3695 3759
mp 3463 3760 1831
mp 3428 3452 3761
intro 3762
mp 1338 1831 1831
intro 3764
intro 3765
mp 1340 1831 3766
intro 3767
dne 3768
mp 1338 3763 3769
intro 3770
mp 1333 1831 1831
intro 3772
intro 3773
mp 1340 1831 3774
intro 3775
dne 3776
mp 1333 3771 3777
intro 3778
mp 1341 1831 1831
intro 3780
intro 3781
mp 1343 1831 3782
intro 3783
dne 3784
mp 1341 3779 3785
intro 3786
mp 1329 1831 1831
intro 3788
intro 3789
mp 1343 1831 3790
intro 3791
dne 3792
mp 1329 3787 3793
intro 3794
mp 1344 3795 1831
mp 2677 1831 3796
intro 3797
gen 3798
mp 1346 3423 3799
intro 3800
dne 3801
intro 3802
intro 3803
intro 3804
intro 3805
intro 3806
gen 3807
gen 3808
gen 3809
gen 3810
gen 3811
mp 1373 3375 3812
intro 3813
= 435 5
imp 3815 89
all 3816
imp 3817 89
imp 192 121
imp 3818 3819
spec 383 5 1831
spec 3820 1 3821
= 1277 127
imp 3823 89
all 3824
imp 3825 89
= 1334 1848
imp 3827 89
all 3828
imp 3829 89
+ 1853 389
= 17 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
imp 3838 89
imp 1845 3839
imp 3840 89
imp 3841 89
imp 259 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 1329 3818
imp 3850 3851
imp 3826 3852
= 1642 389
imp 3854 89
all 3855
imp 3856 89
imp 3090 1669
all 3858
all 3859
= 722 3095
imp 3861 89
all 3862
imp 3863 89
+ 3100 127
= 17 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3864 3870
imp 3871 89
imp 3872 89
imp 3860 3873
imp 3874 89
imp 3875 89
imp 259 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3066 380
imp 3884 3885
imp 3857 3886
all 3887
= 1737 112
imp 3889 89
all 3890
imp 3891 89
= 169 1653
imp 3893 89
all 3894
imp 3895 89
imp 3896 1763
all 3897
all 3898
* 3502 5
s 3900
= 722 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 127
= 17 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
imp 3914 89
imp 3899 3915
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
imp 1777 380
imp 3926 3927
imp 3892 3928
all 3929
all 3930
imp 2853 1221
imp 3932 89
imp 3933 89
imp 259 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3643 380
imp 3942 3943
imp 132 3944
all 3945
all 3946
all 3947
spec 1253 127 1831
spec 3948 112 3949
spec 3931 17 3950
spec 3888 5 3951
spec 3853 1 3952
mp 132 3953 1831
mp 1232 3954 1831
mp 1246 3955 1831
mp 380 3822 3956
imp 369 3186
spec 189 0 1831
spec 3958 1 3959
imp 1329 369
imp 1720 369
all 3962
spec 1258 127 1831
mp 1263 3964 1831
spec 3963 17 3965
spec 3961 1 3966
mp 1246 3967 1831
mp 369 3960 3968
subst 3213 1 0 1831 3275
mp 3185 3969 3970
intro 3971
mp 192 3957 3972
intro 3973
intro 3974
intro 3975
intro 3976
gen 3977
gen 3978
gen 3979
gen 3980
gen 3981
mp 1272 3814 3982
intro 3983
imp 1045 369
all 3985
imp 1256 3986
all 3987
imp 1017 369
all 3989
ind 1256
imp 388 912
all 3992
all 3993
imp 3994 1006
imp 3995 89
imp 3996 89
imp 259 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 1018
spec 1020 5 1831
spec 4006 1 4007
mp 1017 4008 1831
subst 3213 1 51 4009 3275
spec 92 51 1831
subst 369 51 1 4010 4011
intro 4012
gen 4013
mp 3990 3991 4014
= 169 1846
imp 4016 89
all 4017
imp 4018 89
imp 4019 300
all 4020
all 4021
s 723
* 4023 5
s 4024
= 305 4025
imp 4026 89
all 4027
imp 4028 89
* 1 4025
+ 4030 112
= 17 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4029 4036
imp 4037 89
imp 4038 89
imp 4022 4039
imp 4040 89
imp 4041 89
imp 259 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
= 5 2269
imp 4051 89
imp 1541 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4050 4057
imp 931 1137
all 4059
all 4060
imp 4061 1034
imp 4062 89
imp 4063 89
imp 259 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
= 5 3448
imp 4073 89
imp 1590 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4072 4079
all 4080
spec 1090 17 1831
spec 4081 5 4082
spec 4058 1 4083
mp 1045 4084 1831
= 1 17
mp 1081 1831 1831
intro 4087
intro 4088
mp 1083 1831 4089
intro 4090
dne 4091
refl 5
law 4093
subst 4086 5 1080 4092 4094
spec 433 1 1831
spec 432 112 4096
imp 1541 369
spec 4098 1 1831
mp 1079 1831 1831
intro 4100
intro 4101
mp 1083 1831 4102
intro 4103
dne 4104
mp 1079 4099 4105
mp 369 4097 4106
mp 529 4107 1831
subst 369 1080 5 4095 4108
mp 237 1831 4109
intro 4110
gen 4111
mp 1086 4085 4112
intro 4113
dne 4114
intro 4115
gen 4116
intro 4117
gen 4118
mp 3988 4015 4119
intro 4120
gen 4121
mp 1259 3984 4122
intro 4123
imp 1720 89
all 4125
imp 1813 89
all 4127
imp 4128 89
spec 973 389 1831
spec 4129 1 4130
= 2268 112
imp 4132 89
all 4133
imp 4134 89
* 389 1
= 4136 5
imp 4137 89
all 4138
imp 4139 89
imp 3055 3839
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
* 260 112
s 4152
+ 4153 1
= 4154 1848
imp 4155 89
all 4156
imp 4157 89
+ 1853 4152
= 17 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4158 4164
imp 4165 89
imp 4166 89
imp 3055 4167
imp 4168 89
imp 4169 89
imp 259 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
* 683 127
s 4179
+ 4180 1
= 4181 3095
imp 4182 89
all 4183
imp 4184 89
+ 3100 4179
= 17 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4185 4191
imp 4192 89
imp 4193 89
imp 3093 4194
imp 4195 89
imp 4196 89
imp 259 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
= 2129 1
imp 3120 4206
imp 4205 4207
imp 3896 2850
all 4209
all 4210
imp 4211 3915
imp 4212 89
imp 4213 89
imp 259 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
= 305 3901
imp 4223 89
all 4224
imp 4225 89
+ 3906 112
= 17 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4226 4232
imp 4233 89
imp 4234 89
imp 4211 4235
imp 4236 89
imp 4237 89
imp 259 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 104
imp 4222 4247
all 4248
imp 3667 1104
imp 4250 89
imp 4251 89
imp 259 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 3678 104
imp 4260 4261
all 4262
all 4263
spec 1120 260 1831
spec 4264 127 4265
spec 4249 435 4266
spec 4208 17 4267
imp 676 1763
all 4269
all 4270
s 2222
= 4181 4272
imp 4273 89
all 4274
imp 4275 89
* 1 4272
+ 4277 4179
= 17 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4276 4283
imp 4284 89
imp 4285 89
imp 4271 4286
imp 4287 89
imp 4288 89
imp 259 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
+ 1653 683
= 169 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 1763
all 4303
all 4304
* 683 112
s 4306
+ 4307 1
+ 862 389
s 4309
* 4310 5
s 4311
= 4308 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 4306
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
imp 4325 89
imp 4305 4326
imp 4327 89
imp 4328 89
imp 259 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 1777 4337
+ 1747 260
= 169 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 2850
all 4344
all 4345
* 280 112
s 4347
+ 4348 1
+ 1286 127
s 4350
* 4351 5
s 4352
= 4349 4353
imp 4354 89
all 4355
imp 4356 89
* 1 4353
+ 4358 4347
= 17 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4357 4364
imp 4365 89
imp 4366 89
imp 4346 4367
imp 4368 89
imp 4369 89
imp 259 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 2978 4378
all 4379
= 2496 3095
imp 4381 89
all 4382
imp 4383 89
+ 3100 260
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
imp 4392 89
imp 3860 4393
imp 4394 89
imp 4395 89
imp 259 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 3899 4235
imp 4405 89
imp 4406 89
imp 259 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 264 2929
all 4416
all 4417
imp 4418 322
imp 4419 89
imp 4420 89
imp 259 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
+ 2834 260
= 169 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 2929
all 4435
all 4436
+ 1653 127
s 4438
* 4439 5
s 4440
= 1162 4441
imp 4442 89
all 4443
imp 4444 89
* 1 4441
+ 4446 1160
= 17 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4445 4452
imp 4453 89
imp 4454 89
imp 4437 4455
imp 4456 89
imp 4457 89
imp 259 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4429 4466
all 4467
all 4468
imp 4415 4469
v n15
* 5 4471
s 4472
+ 4473 1
= 4474 286
imp 4475 89
all 4476
imp 4477 89
+ 291 4472
= 127 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 279 4486
imp 264 4487
all 4488
all 4489
imp 4490 322
imp 4491 89
imp 4492 89
imp 259 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 1156 4487
all 4502
all 4503
imp 4504 1180
imp 4505 89
imp 4506 89
imp 259 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4501 4515
all 4516
all 4517
imp 2978 4518
all 4519
spec 1197 260 1831
spec 4520 389 4521
spec 4470 112 4522
mp 4404 4523 1831
spec 4380 5 4524
spec 4338 1 4525
mp 1720 4526 1831
subst 4297 640 127 1831 4527
mp 4178 4268 4528
mp 4151 4529 1831
= 435 435
= 2268 2129
imp 4532 89
spec 4533 1 1831
refl 435
law 4535
mp 4531 4534 4536
intro 4537
subst 4140 435 17 4530 4538
mp 4135 1831 4539
intro 4540
gen 4541
mp 4126 4131 4542
intro 4543
dne 4544
mp 439 1831 4545
intro 4546
gen 4547
mp 131 1831 4548
intro 4549
dne 4550
intro 4551
intro 4552
intro 4553
gen 4554
gen 4555
gen 4556
gen 4557
gen 4558
mp 1254 4124 4559
intro 4560
+ 280 927
= 169 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 1137
all 4567
all 4568
+ 260 306
s 4570
* 4571 5
s 4572
= 1162 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 1160
= 17 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
imp 4586 89
imp 4569 4587
imp 4588 89
imp 4589 89
imp 259 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4072 4598
all 4599
imp 1193 4600
all 4601
imp 388 300
all 4603
all 4604
imp 4605 1006
imp 4606 89
imp 4607 89
imp 259 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
+ 683 0
= 169 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 300
all 4622
all 4623
* 127 112
s 4625
+ 4626 1
+ 389 0
s 4628
* 4629 5
s 4630
= 4627 4631
imp 4632 89
all 4633
imp 4634 89
* 1 4631
+ 4636 4625
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4635 4642
imp 4643 89
imp 4644 89
imp 4624 4645
imp 4646 89
imp 4647 89
imp 259 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4616 4656
all 4657
ind 1193
+ 280 0
= 169 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 1137
all 4665
all 4666
+ 260 0
s 4668
* 4669 5
s 4670
= 305 4671
imp 4672 89
all 4673
imp 4674 89
* 1 4671
+ 4676 112
= 17 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4675 4682
imp 4683 89
imp 4684 89
imp 4667 4685
imp 4686 89
imp 4687 89
imp 259 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
= 1 69
= 70 17
imp 388 1137
all 4699
all 4700
imp 4701 1006
imp 4702 89
imp 4703 89
imp 259 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 1018
spec 1020 112 1831
spec 4713 1 4714
mp 4616 4715 1831
subst 3213 1 51 4716 3275
spec 53 5 1831
subst 4698 51 1 4717 4718
refl 59
law 4720
subst 4697 59 5 4719 4721
imp 676 1137
all 4723
all 4724
= 1334 4272
imp 4726 89
all 4727
imp 4728 89
+ 4277 389
= 17 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4729 4735
imp 4736 89
imp 4737 89
imp 4725 4738
imp 4739 89
imp 4740 89
imp 259 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
+ 17 0
= 1 2452
add0 17
law 4752
refl 4750
law 4754
subst 4751 4750 17 4753 4755
subst 4749 17 4750 4756 1831
subst 4696 5 59 4722 4757
intro 4758
gen 4759
mp 4658 4659 4760
imp 4019 1302
all 4762
all 4763
imp 4764 4039
imp 4765 89
imp 4766 89
imp 259 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
* 1 260
= 5 4776
imp 4777 89
imp 2727 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4775 4783
imp 931 1669
all 4785
all 4786
imp 4787 1034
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
* 1 683
= 5 4799
imp 4800 89
imp 1777 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4798 4806
all 4807
spec 1090 127 1831
spec 4808 5 4809
spec 4784 1 4810
mp 4072 4811 1831
+ 862 1846
= 169 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 1302
all 4818
all 4819
+ 683 723
s 4821
* 4822 5
s 4823
= 2210 4824
imp 4825 89
all 4826
imp 4827 89
* 1 4824
+ 4829 2208
= 17 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4828 4835
imp 4836 89
imp 4837 89
imp 4820 4838
imp 4839 89
imp 4840 89
imp 259 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
+ 1286 2869
= 169 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 1669
all 4855
all 4856
s 4562
* 4858 5
s 4859
= 305 4860
imp 4861 89
all 4862
imp 4863 89
* 1 4860
+ 4865 112
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4864 4871
imp 4872 89
imp 4873 89
imp 4857 4874
imp 4875 89
imp 4876 89
imp 259 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
* 435 389
* 2129 260
= 4887 1
* 112 3448
* 127 975
= 4890 2268
subst 4086 5 3448 1831 4094
refl 4889
law 4893
subst 4891 3448 5 4892 4894
* 1 935
= 1 4890
= 4890 1
* 1080 389
* 338 1
* 5 2268
= 4900 4901
spec 86 1 1831
spec 85 112 4903
spec 4902 389 4904
= 4887 4776
spec 2270 1 2271
refl 4886
law 4908
subst 4906 435 1080 4907 4909
= 1 4887
* 2129 1
* 127 59
= 4912 4913
* 2137 1
* 389 59
= 4915 4916
all 4917
spec 86 112 1831
spec 4918 1 4919
spec 4914 389 4920
subst 4911 4886 4889 4921 4909
subst 4898 4886 4899 4910 4922
subst 4898 4899 4896 4905 4923
subst 4897 4889 4896 4924 4894
subst 4888 4899 4896 4905 4910
subst 4888 4896 4889 4925 4926
subst 4888 4889 148 4895 4927
imp 676 1669
all 4929
all 4930
* 4179 862
s 4932
+ 4933 1
= 4934 4272
imp 4935 89
all 4936
imp 4937 89
+ 4277 4932
= 17 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4938 4944
imp 4945 89
imp 4946 89
imp 4931 4947
imp 4948 89
imp 4949 89
imp 259 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
s 133
+ 127 168
+ 389 112
s 4961
= 4962 1
+ 17 127
+ 51 4964
+ 389 304
= 1 4966
= 4966 1
+ 51 17
+ 127 4969
+ 389 2409
= 4971 1
+ 51 133
+ 51 4961
= 4974 233
+ 1 389
= 1277 4976
spec 15 127 1831
spec 4977 17 4978
refl 4973
law 4980
subst 4975 133 4964 4979 4981
+ 389 233
+ 51 1277
= 4983 4984
+ 260 8
+ 5 1642
= 4986 4987
all 4988
spec 34 127 1831
spec 4989 51 4990
spec 4985 17 4991
subst 4972 4973 4965 4982 4992
= 4966 1277
= 304 1
+ 17 51
+ 1 112
= 113 4997
spec 15 17 1831
spec 4998 51 4999
= 1 2444
= 2444 1
s 4750
= 2453 193
refl 5003
law 5005
subst 5004 4750 17 4753 5006
addS 17 0
law 5008
subst 5002 5003 168 5007 5009
refl 4996
law 5011
subst 5001 4996 168 5010 5012
subst 4995 4996 4969 5000 5013
refl 4960
law 5015
subst 4994 168 4969 5014 5016
subst 4968 4970 4965 4993 5017
subst 4967 4960 4965 5018 5016
+ 4964 51
+ 112 389
+ 5021 51
= 5022 1
+ 17 2411
+ 112 233
+ 51 113
= 5025 5026
+ 127 8
+ 5 128
= 5028 5029
all 5030
spec 34 17 1831
spec 5031 51 5032
spec 5027 127 5033
+ 17 2449
+ 389 51
+ 112 5036
= 5037 113
spec 4977 51 4978
refl 5035
law 5040
subst 5038 2449 2411 5039 5041
+ 5021 1
+ 112 1277
= 5043 5044
+ 127 5
+ 5046 1
= 5047 5028
all 5048
spec 23 17 1831
spec 5049 127 5050
spec 5045 51 5051
subst 5023 5035 5024 5042 5052
subst 5023 5024 4965 5034 5053
s 4964
= 1 5022
+ 4964 0
s 5057
+ 5021 0
s 5059
= 5060 193
add0 4964
law 5062
refl 5058
law 5064
subst 5061 5057 4964 5063 5065
addS 4964 0
law 5067
subst 5023 5058 5055 5066 5068
refl 5020
law 5070
subst 5056 5020 5055 5069 5071
= 4962 193
refl 4959
law 5074
subst 5073 133 4964 4979 5075
subst 4963 5055 5020 5072 5076
subst 4963 5020 4965 5054 5077
subst 4963 4965 4960 5019 5078
+ 862 683
= 169 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 1302
all 5085
all 5086
+ 683 389
s 5088
* 5089 5
s 5090
= 4154 5091
imp 5092 89
all 5093
imp 5094 89
* 1 5091
+ 5096 4152
= 17 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5095 5102
imp 5103 89
imp 5104 89
imp 5087 5105
imp 5106 89
imp 5107 89
imp 259 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
+ 1286 280
= 169 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 1669
all 5122
all 5123
s 1152
* 5125 5
s 5126
= 305 5127
imp 5128 89
all 5129
imp 5130 89
* 1 5127
+ 5132 112
= 17 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5131 5138
imp 5139 89
imp 5140 89
imp 5124 5141
imp 5142 89
imp 5143 89
imp 259 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
s 5117
= 169 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 1669
all 5158
all 5159
s 5125
* 5161 5
s 5162
= 3698 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 3696
= 17 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
imp 5176 89
imp 5160 5177
imp 5178 89
imp 5179 89
imp 259 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5152 5188
spec 3755 133 3756
spec 5189 435 5190
= 4308 5127
imp 5192 89
all 5193
imp 5194 89
+ 5132 4306
= 17 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5195 5201
imp 5202 89
imp 5203 89
imp 5124 5204
imp 5205 89
imp 5206 89
imp 259 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 2727 5215
spec 5216 1 1831
mp 1590 5217 1831
mp 5116 5191 5218
subst 4958 4959 4960 5079 5219
subst 4885 4886 148 4928 5220
intro 5221
mp 4073 1831 1831
intro 5223
intro 5224
mp 4075 1831 5225
intro 5226
dne 5227
mp 4073 5222 5228
intro 5229
mp 1590 1831 1831
intro 5231
intro 5232
mp 4075 1831 5233
intro 5234
dne 5235
mp 1590 5230 5236
intro 5237
mp 4076 5238 1831
mp 4849 1831 5239
intro 5240
gen 5241
mp 4078 4812 5242
intro 5243
dne 5244
intro 5245
gen 5246
intro 5247
gen 5248
mp 4602 4761 5249
intro 5250
gen 5251
gen 5252
gen 5253
mp 1198 4561 5254
intro 5255
= 722 4025
imp 5257 89
all 5258
imp 5259 89
+ 4030 127
= 17 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5260 5266
imp 5267 89
imp 5268 89
imp 4022 5269
imp 5270 89
imp 5271 89
imp 259 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 4050 104
imp 5280 5281
all 5282
all 5283
imp 1119 5284
all 5285
= 722 246
imp 5287 89
all 5288
imp 5289 89
+ 251 127
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5298 89
imp 3994 5299
imp 5300 89
imp 5301 89
imp 259 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 4005 104
imp 5310 5311
all 5312
all 5313
ind 1119
imp 4616 1018
spec 1020 17 1831
spec 5316 1 5317
mp 4005 5318 1831
subst 3213 1 51 5319 3275
spec 5316 5 5317
mp 5310 5321 1831
subst 2614 51 1 5320 5322
intro 5323
intro 5324
gen 5325
gen 5326
mp 5314 5315 5327
= 17 2269
imp 5329 89
imp 1541 5330
imp 5331 89
imp 5332 89
all 5333
imp 3467 1137
all 5335
all 5336
= 305 3476
imp 5338 89
all 5339
imp 5340 89
+ 3481 112
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 89
imp 5337 5350
imp 5351 89
imp 5352 89
imp 259 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 1873 4074
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5361 5366
imp 931 1302
all 5368
all 5369
imp 5370 1034
imp 5371 89
imp 5372 89
imp 259 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 1683 4778
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5381 5386
all 5387
spec 1090 112 1831
spec 5388 17 5389
spec 5367 5 5390
mp 5280 5391 1831
= 17 3448
imp 5393 89
imp 1873 5394
imp 5395 89
imp 5396 89
all 5397
= 722 3476
imp 5399 89
all 5400
imp 5401 89
+ 3481 127
= 17 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
imp 5410 89
imp 5337 5411
imp 5412 89
imp 5413 89
imp 259 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 3506 1302
all 5423
all 5424
= 305 3515
imp 5426 89
all 5427
imp 5428 89
+ 3520 112
= 17 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 89
imp 5425 5438
imp 5439 89
imp 5440 89
imp 259 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 3860 3109
imp 5450 89
imp 5451 89
imp 259 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 4778
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5449 5465
spec 4808 112 4809
spec 5466 5 5467
mp 5422 5468 1831
= 112 17
= 127 1
* 17 260
= 5472 1
= 1 112
mp 5393 1831 1831
intro 5475
intro 5476
mp 5395 1831 5477
intro 5478
dne 5479
refl 17
law 5481
subst 5474 17 3448 5480 5482
= 5472 4776
= 722 1848
imp 5485 89
all 5486
imp 5487 89
+ 1853 127
= 17 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5488 5494
imp 5495 89
imp 5496 89
imp 1845 5497
imp 5498 89
imp 5499 89
imp 259 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
= 1334 3095
imp 5509 89
all 5510
imp 5511 89
+ 3100 389
= 17 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5512 5518
imp 5519 89
imp 5520 89
imp 3860 5521
imp 5522 89
imp 5523 89
imp 259 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5460 2614
imp 5532 5533
imp 4415 104
imp 3926 5535
all 5536
spec 5537 5 1831
spec 5534 1 5538
= 112 390
imp 5540 89
imp 5508 5541
mp 5508 1831 1831
intro 5543
intro 5544
mp 5542 1831 5545
intro 5546
dne 5547
mp 5508 5539 5548
mp 1873 1831 1831
intro 5550
intro 5551
mp 5395 1831 5552
intro 5553
dne 5554
mp 1873 5549 5555
refl 390
law 5557
subst 5484 5 1 5556 5558
subst 5473 3448 17 5483 5559
mp 5540 1831 1831
intro 5561
intro 5562
mp 5542 1831 5563
intro 5564
dne 5565
subst 5471 390 17 5560 5566
mp 5470 1831 5567
intro 5568
gen 5569
mp 5398 5469 5570
intro 5571
dne 5572
mp 37 1831 5573
intro 5574
gen 5575
mp 5334 5392 5576
intro 5577
dne 5578
intro 5579
intro 5580
gen 5581
gen 5582
intro 5583
gen 5584
mp 5286 5328 5585
gen 5586
mp 1121 5256 5587
intro 5588
imp 5334 89
= 112 3448
imp 5591 89
imp 1873 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
* 723 17
s 5598
= 7 5599
imp 5600 89
all 5601
imp 5602 89
* 1 5599
+ 5604 5
= 112 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5603 5610
imp 5611 89
imp 5612 89
all 5613
= 389 272
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 270 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
all 5624
spec 505 5 1831
spec 5625 1 5626
spec 503 112 5627
= 127 4776
imp 5629 89
imp 5460 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
spec 5633 1 1831
= 127 252
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 250 5641
imp 5642 89
= 260 272
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 270 5648
imp 5649 89
= 260 1129
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 1128 5655
imp 5656 89
imp 5650 5657
imp 1202 5658
all 5659
all 5660
= 169 1207
imp 5662 89
all 5663
imp 5664 89
+ 1212 17
= 127 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5665 5671
imp 5672 89
imp 5673 89
imp 5661 5674
imp 5675 89
imp 5676 89
imp 5643 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
spec 1871 17 1831
= 228 2028
imp 5684 89
all 5685
imp 5686 89
* 1 2028
+ 5688 51
= 112 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
* 284 127
s 5697
= 283 5698
imp 5699 89
all 5700
imp 5701 89
* 1 5698
+ 5703 281
= 389 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5702 5709
imp 5710 89
imp 886 5711
imp 1049 5712
all 5713
all 5714
imp 5715 5613
imp 5716 89
imp 5717 89
imp 5696 5718
imp 5719 89
spec 5680 5 1831
mp 5696 1831 1831
= 305 2869
imp 5723 89
all 5724
imp 5725 89
= 7 549
imp 5727 89
all 5728
imp 5729 89
* 1 549
+ 5731 5
= 260 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5730 5737
imp 5738 89
s 304
* 5740 389
s 5741
= 1124 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 1122
= 260 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
imp 5739 5755
imp 5726 5756
* 284 260
s 5758
= 1289 5759
imp 5760 89
all 5761
imp 5762 89
* 1 5759
+ 5764 1287
= 683 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5763 5770
imp 5771 89
imp 692 5772
imp 3506 5773
all 5774
spec 5775 5 1831
spec 5757 1 5776
= 1737 1846
imp 5778 89
all 5779
imp 5780 89
= 305 280
imp 5782 89
all 5783
imp 5784 89
= 2826 5
imp 5786 89
all 5787
imp 5788 89
imp 5789 2044
imp 5785 5790
imp 108 1363
imp 2811 5792
all 5793
spec 125 6 1831
spec 5794 260 5795
spec 5791 927 5796
mp 1049 5797 1831
spec 102 260 1831
mp 5781 5798 5799
mp 4019 5777 5800
mp 886 5801 1831
intro 5802
intro 5803
gen 5804
gen 5805
mp 5715 1831 5806
mp 5612 5807 1831
intro 5808
mp 5717 5722 5809
intro 5810
mp 5720 5721 5811
intro 5812
mp 5682 5683 5813
intro 5814
mp 1873 1831 5815
* 4023 17
s 5817
= 977 5818
imp 5819 89
all 5820
imp 5821 89
* 1 5818
+ 5823 975
= 112 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5822 5829
imp 5830 89
= 722 5818
imp 5832 89
all 5833
imp 5834 89
+ 5823 127
= 112 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
* 3474 112
s 5844
= 1334 5845
imp 5846 89
all 5847
imp 5848 89
* 1 5845
+ 5850 389
= 127 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5849 5856
imp 5857 89
= 7 5845
imp 5859 89
all 5860
imp 5861 89
+ 5850 5
= 127 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5862 5868
imp 5869 89
imp 5870 5471
imp 5858 5871
* 3513 127
s 5873
= 169 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 17
= 389 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
= 7 5874
imp 5888 89
all 5889
imp 5890 89
+ 5879 5
= 389 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5891 5897
imp 5898 89
imp 5899 104
imp 5887 5900
all 5901
= 169 549
imp 5903 89
all 5904
imp 5905 89
+ 5731 17
= 260 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5906 5912
imp 5913 89
imp 5739 104
imp 5914 5915
all 5916
all 5917
= 683 627
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 625 5923
imp 5924 89
= 683 776
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 775 5930
imp 5931 89
imp 5932 104
imp 5925 5933
all 5934
all 5935
all 5936
spec 789 17 1831
spec 5937 5 5938
spec 5918 306 5939
spec 5902 112 5940
spec 5872 3448 5941
mp 5843 5942 1831
= 1334 723
imp 5944 89
all 5945
imp 5946 89
= 2496 927
imp 5948 89
all 5949
imp 5950 89
* 927 112
s 5952
= 7 5953
imp 5954 89
all 5955
imp 5956 89
* 1 5953
+ 5958 5
= 127 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5957 5964
imp 5965 89
= 899 5845
imp 5967 89
all 5968
imp 5969 89
+ 5850 897
= 127 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5970 5976
imp 5977 89
imp 5966 5978
imp 5951 5979
imp 4019 5712
all 5981
spec 5982 127 1831
spec 5980 1 5983
spec 92 306 1831
mp 5947 5984 5985
mp 5612 5986 1831
mp 5831 5943 5987
mp 5591 5816 5988
intro 5989
mp 5594 5636 5990
intro 5991
mp 5635 1831 5992
intro 5993
gen 5994
mp 5614 5628 5995
intro 5996
dne 5997
intro 5998
mp 1033 1831 1831
intro 6000
intro 6001
mp 1035 1831 6002
intro 6003
dne 6004
mp 1033 5999 6005
intro 6006
mp 934 1831 1831
intro 6008
intro 6009
mp 1035 1831 6010
intro 6011
dne 6012
mp 934 6007 6013
intro 6014
mp 1036 1831 1831
intro 6016
intro 6017
mp 1038 1831 6018
intro 6019
dne 6020
mp 1036 6015 6021
intro 6022
mp 259 1831 1831
intro 6024
intro 6025
mp 1038 1831 6026
intro 6027
dne 6028
mp 259 6023 6029
intro 6030
mp 1039 6031 1831
mp 5597 1831 6032
intro 6033
gen 6034
mp 1041 1831 6035
intro 6036
dne 6037
mp 5590 1831 6038
intro 6039
gen 6040
mp 1044 1831 6041
intro 6042
dne 6043
intro 6044
gen 6045
gen 6046
gen 6047
mp 1091 5589 6048
intro 6049
= 5 51
= 17 51
= 722 2028
imp 6053 89
all 6054
imp 6055 89
+ 5688 127
= 112 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6056 6062
imp 6063 89
= 7 2028
imp 6065 89
all 6066
imp 6067 89
+ 5688 5
= 112 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6068 6074
imp 6075 89
imp 6076 2575
imp 6064 6077
= 169 2113
imp 6079 89
all 6080
imp 6081 89
* 1 2113
+ 6083 17
= 127 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6082 6089
imp 6090 89
= 7 2113
imp 6092 89
all 6093
imp 6094 89
+ 6083 5
= 127 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6095 6101
imp 6102 89
imp 6103 104
imp 6091 6104
all 6105
= 260 627
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 625 6111
imp 6112 89
= 260 776
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 775 6118
imp 6119 89
imp 6120 104
imp 6113 6121
all 6122
all 6123
all 6124
spec 789 5 1831
spec 6125 1 6126
spec 787 0 6127
spec 6106 17 6128
spec 6078 51 6129
mp 1005 6130 1831
mp 259 6131 1831
intro 6132
mp 1005 1831 1831
intro 6134
intro 6135
mp 1007 1831 6136
intro 6137
dne 6138
mp 1005 6133 6139
intro 6140
mp 993 1831 1831
intro 6142
intro 6143
mp 1007 1831 6144
intro 6145
dne 6146
mp 993 6141 6147
intro 6148
mp 1008 1831 1831
intro 6150
intro 6151
mp 1010 1831 6152
intro 6153
dne 6154
mp 1008 6149 6155
intro 6156
mp 1010 1831 6026
intro 6158
dne 6159
mp 259 6157 6160
intro 6161
mp 1011 6162 1831
mp 6052 1831 6163
intro 6164
gen 6165
mp 1013 1831 6166
intro 6167
dne 6168
mp 6051 1831 6169
intro 6170
gen 6171
mp 1016 1831 6172
intro 6173
dne 6174
intro 6175
gen 6176
gen 6177
mp 1021 6050 6178
intro 6179
imp 1045 89
all 6181
imp 6182 89
imp 972 6183
all 6184
imp 1017 89
all 6186
imp 6187 89
ind 972
spec 6186 51 1831
spec 420 1 1831
mp 420 6190 6191
intro 6192
mp 6188 6189 6193
imp 4050 89
all 6195
imp 6196 89
spec 6195 2040 1831
* 112 260
s 6199
+ 6200 1
= 6201 4025
imp 6202 89
all 6203
imp 6204 89
+ 4030 6199
= 17 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6205 6211
imp 6212 89
imp 6213 89
imp 4022 6214
imp 6215 89
imp 6216 89
imp 259 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 1079 6225
* 112 683
s 6227
+ 6228 1
= 6229 940
imp 6230 89
all 6231
imp 6232 89
+ 945 6227
= 17 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6233 6239
imp 6240 89
imp 6241 89
imp 4061 6242
imp 6243 89
imp 6244 89
imp 259 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 1151 6253
all 6254
spec 968 17 1831
spec 6255 5 6256
spec 6226 1 6257
mp 926 6258 1831
mp 965 6198 6259
intro 6260
mp 6197 1831 6261
intro 6262
gen 6263
mp 971 1831 6264
intro 6265
dne 6266
intro 6267
gen 6268
mp 6185 6194 6269
gen 6270
mp 974 6180 6271
intro 6272
* 127 260
s 6274
+ 6275 1
= 6276 4025
imp 6277 89
all 6278
imp 6279 89
+ 4030 6274
= 17 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 6288 89
imp 4022 6289
imp 6290 89
imp 6291 89
imp 259 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
* 389 683
s 6301
+ 6302 1
= 6303 3476
imp 6304 89
all 6305
imp 6306 89
+ 3481 6301
= 17 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6307 6313
imp 6314 89
imp 6315 89
imp 5337 6316
imp 6317 89
imp 6318 89
imp 259 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
= 7 546
imp 6328 89
all 6329
imp 6330 89
* 1 546
+ 6332 5
= 260 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
imp 6340 279
imp 3467 6341
all 6342
all 6343
imp 6344 89
imp 6315 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 692 279
imp 3506 6353
all 6354
all 6355
imp 6356 89
imp 5437 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
= 862 831
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 829 6370
imp 6371 89
imp 6372 279
imp 264 6373
all 6374
all 6375
imp 6376 89
imp 321 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
all 6385
all 6386
spec 854 5 1831
spec 6387 1 6388
spec 852 304 6389
spec 6365 2261 6390
* 260 280
s 6392
+ 6393 1
= 6394 3515
imp 6395 89
all 6396
imp 6397 89
+ 3520 6392
= 17 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6398 6404
imp 6405 89
imp 6406 89
imp 5425 6407
imp 6408 89
imp 6409 89
imp 259 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 3553 1669
all 6419
all 6420
* 683 862
s 6422
+ 6423 1
= 6424 3559
imp 6425 89
all 6426
imp 6427 89
+ 3564 6422
= 17 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
imp 6436 89
imp 6421 6437
imp 6438 89
imp 6439 89
imp 259 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
= 112 252
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 250 6453
imp 6454 89
= 389 1294
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 1293 6460
imp 6461 89
imp 5621 6462
imp 3506 6463
all 6464
all 6465
= 112 6399
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6398 6471
imp 6472 89
imp 6473 89
imp 6466 6474
imp 6475 89
imp 6476 89
imp 6455 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
spec 6446 5 1831
spec 6480 1 1831
= 228 2113
imp 6485 89
all 6486
imp 6487 89
+ 6083 51
= 127 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6488 6494
imp 6495 89
= 233 927
imp 6497 89
all 6498
imp 6499 89
= 233 1846
imp 6501 89
all 6502
imp 6503 89
* 51 127
s 6505
= 7 6506
imp 6507 89
all 6508
imp 6509 89
* 1 6506
+ 6511 5
= 389 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6510 6517
imp 6518 89
imp 6519 6076
imp 6504 6520
spec 6343 0 1831
spec 6521 51 6522
spec 425 389 1831
mp 6500 6523 6524
mp 6496 6525 1831
mp 259 1831 6526
= 5 683
imp 6528 89
* 284 389
s 6530
= 1124 6531
imp 6532 89
all 6533
imp 6534 89
* 1 6531
+ 6536 1122
= 260 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6535 6542
imp 6543 89
+ 284 1
= 6545 2869
imp 6546 89
all 6547
imp 6548 89
+ 5740 1
= 6550 3502
imp 6551 89
all 6552
imp 6553 89
* 5740 260
s 6555
= 7 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 5
= 683 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
* 5740 127
s 6570
= 7 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 5
= 389 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
imp 6569 6584
imp 6554 6585
* 1 280
imp 838 6340
imp 3553 6588
all 6589
spec 6590 6 1831
spec 6586 6587 6591
= 6550 6
imp 6593 89
all 6594
imp 6595 89
imp 2044 6596
spec 175 6 1831
spec 6597 683 6598
mp 1202 6599 1831
mp 6549 6592 6600
= 305 862
imp 6602 89
all 6603
imp 6604 89
* 304 260
s 6606
= 7 6607
imp 6608 89
all 6609
imp 6610 89
* 1 6607
+ 6612 5
= 683 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6611 6618
imp 6619 89
= 1289 6556
imp 6621 89
all 6622
imp 6623 89
+ 6561 1287
= 683 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6624 6630
imp 6631 89
imp 6620 6632
imp 6605 6633
* 284 683
s 6635
= 1656 6636
imp 6637 89
all 6638
imp 6639 89
* 1 6636
+ 6641 1654
= 280 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6640 6647
imp 6648 89
imp 838 6649
imp 3090 6650
all 6651
spec 6652 5 1831
spec 6634 1 6653
mp 1202 6654 1831
all 6590
imp 3598 872
all 6657
all 6658
= 305 3502
imp 6660 89
all 6661
imp 6662 89
imp 783 6620
imp 6663 6664
imp 6659 6665
s 1747
= 169 6667
imp 6668 89
all 6669
imp 6670 89
* 168 862
s 6672
= 7 6673
imp 6674 89
all 6675
imp 6676 89
* 1 6673
+ 6678 5
= 1286 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6677 6684
imp 6685 89
imp 6686 838
imp 6671 6687
all 6688
all 6689
imp 6340 838
imp 3553 6691
imp 6690 6692
all 6693
* 168 1286
s 6695
= 7 6696
imp 6697 89
all 6698
imp 6699 89
* 1 6696
+ 6701 5
= 1653 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6700 6707
imp 6708 89
imp 6709 871
imp 676 6710
all 6711
all 6712
imp 692 871
imp 879 6714
imp 6713 6715
all 6716
all 6717
* 168 1653
s 6719
= 7 6720
imp 6721 89
all 6722
imp 6723 89
* 1 6720
+ 6725 5
= 1747 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6724 6731
imp 6732 89
= 1286 685
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 682 6738
imp 6739 89
imp 6733 6740
imp 676 6741
all 6742
all 6743
= 280 802
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 800 6749
imp 6750 89
imp 6751 6686
imp 879 6752
imp 6744 6753
all 6754
all 6755
all 6756
* 168 1747
s 6758
= 7 6759
imp 6760 89
all 6761
imp 6762 89
* 1 6759
+ 6764 5
= 2834 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6763 6770
imp 6771 89
imp 6772 692
imp 676 6773
all 6774
all 6775
imp 886 6709
imp 879 6777
imp 6776 6778
all 6779
all 6780
all 6781
all 6782
= 2913 864
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 861 6788
imp 6789 89
imp 6790 692
imp 676 6791
all 6792
all 6793
= 1747 685
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 682 6799
imp 6800 89
imp 886 6801
imp 879 6802
imp 6794 6803
all 6804
all 6805
all 6806
all 6807
all 6808
spec 895 389 1831
spec 6809 127 6810
spec 6783 112 6811
spec 6757 17 6812
spec 6718 1846 6813
spec 6694 5 6814
spec 6666 1 6815
mp 6656 6816 1831
mp 3467 6817 1831
mp 279 6818 1831
mp 6340 6655 6819
mp 6544 6601 6820
intro 6821
= 25 280
imp 6823 89
all 6824
imp 6825 89
imp 2614 89
imp 6827 2044
imp 121 6828
spec 210 5 1831
spec 6829 683 6830
= 305 6
imp 6832 89
all 6833
imp 6834 89
imp 6835 121
spec 449 5 1831
spec 6836 683 6837
mp 3467 6838 1831
mp 6826 6831 6839
mp 6529 6840 1831
mp 1202 6822 6841
mp 1136 1831 6842
intro 6843
* 17 1286
s 6845
+ 6846 1
s 6
* 6848 127
s 6849
= 6847 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 6845
= 389 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
subst 4086 5 683 1831 4094
* 3602 127
s 6865
= 1289 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 1287
= 389 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
* 2869 112
s 6880
= 7 6881
imp 6882 89
all 6883
imp 6884 89
* 1 6881
+ 6886 5
= 127 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 6885 6892
imp 6893 89
= 2510 6881
imp 6895 89
all 6896
imp 6897 89
+ 6886 683
= 127 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
* 3502 127
s 6907
= 2870 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 280
= 389 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
= 7 6908
imp 6922 89
all 6923
imp 6924 89
+ 6913 5
= 389 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
= 683 1
imp 6933 6934
imp 6921 6935
* 3549 389
s 6937
= 169 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 17
= 260 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
= 7 6938
imp 6952 89
all 6953
imp 6954 89
+ 6943 5
= 260 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
imp 6963 104
imp 6951 6964
all 6965
= 169 6607
imp 6967 89
all 6968
imp 6969 89
+ 6612 17
= 683 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6970 6976
imp 6977 89
imp 6620 104
imp 6978 6979
all 6980
all 6981
= 280 627
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 625 6987
imp 6988 89
= 280 776
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 775 6994
imp 6995 89
imp 6996 104
imp 6989 6997
all 6998
all 6999
all 7000
spec 789 112 1831
spec 7001 17 7002
spec 6982 683 7003
spec 6966 260 7004
spec 6936 1 7005
* 2869 389
s 7007
= 2510 7008
imp 7009 89
all 7010
imp 7011 89
* 1 7008
+ 7013 683
= 260 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 7012 7019
imp 7020 89
= 2870 2869
imp 7022 89
all 7023
imp 7024 89
+ 3502 1
= 7026 3502
imp 7027 89
all 7028
imp 7029 89
* 3502 260
s 7031
= 7 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 5
= 683 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
imp 7045 6933
imp 7030 7046
spec 6590 683 1831
spec 7047 260 7048
spec 92 1846 1831
mp 7025 7049 7050
mp 7021 7051 1831
mp 6906 7006 7052
= 169 590
imp 7054 89
all 7055
imp 7056 89
* 1 590
+ 7058 17
= 389 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7057 7064
imp 7065 89
subst 7066 5 683 1831 1831
mp 6894 7053 7067
subst 6879 260 1 7068 1831
subst 6863 683 5 6864 7069
mp 1136 1831 7070
intro 7071
mp 6529 6844 7072
intro 7073
dne 7074
intro 7075
intro 7076
gen 7077
gen 7078
mp 5337 1831 7079
mp 6315 7080 1831
intro 7081
mp 6318 6527 7082
intro 7083
mp 6321 6484 7084
intro 7085
mp 6482 6483 7086
intro 7087
intro 7088
mp 6344 1831 1831
intro 7090
intro 7091
mp 6346 1831 7092
intro 7093
dne 7094
mp 6344 7089 7095
intro 7096
mp 6315 1831 1831
intro 7098
intro 7099
mp 6346 1831 7100
intro 7101
dne 7102
mp 6315 7097 7103
intro 7104
mp 6347 7105 1831
mp 6448 1831 7106
intro 7107
gen 7108
mp 6349 1831 7109
intro 7110
dne 7111
mp 6418 1831 7112
intro 7113
gen 7114
mp 6352 6391 7115
intro 7116
dne 7117
intro 7118
mp 321 1831 1831
intro 7120
intro 7121
mp 916 1831 7122
intro 7123
dne 7124
mp 321 7119 7125
intro 7126
mp 915 1831 1831
intro 7128
intro 7129
mp 916 1831 7130
intro 7131
dne 7132
mp 915 7127 7133
intro 7134
mp 917 1831 1831
intro 7136
intro 7137
mp 919 1831 7138
intro 7139
dne 7140
mp 917 7135 7141
intro 7142
mp 919 1831 6026
intro 7144
dne 7145
mp 259 7143 7146
intro 7147
mp 920 7148 1831
mp 6327 1831 7149
intro 7150
gen 7151
mp 922 1831 7152
intro 7153
dne 7154
mp 6300 1831 7155
intro 7156
gen 7157
mp 925 1831 7158
intro 7159
dne 7160
intro 7161
gen 7162
gen 7163
gen 7164
mp 969 6273 7165
intro 7166
* 304 683
s 7168
= 7 7169
imp 7170 89
all 7171
imp 7172 89
* 1 7169
+ 7174 5
= 280 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7173 7180
imp 7181 89
imp 7182 89
all 7183
imp 871 89
all 7185
imp 7186 89
= 1286 272
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 270 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
all 7197
spec 505 260 1831
spec 7198 389 7199
spec 7187 5 7200
= 169 7169
imp 7202 89
all 7203
imp 7204 89
+ 7174 17
= 280 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7205 7211
imp 7212 89
* 306 280
s 7214
= 7 7215
imp 7216 89
all 7217
imp 7218 89
* 1 7215
+ 7220 5
= 862 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7219 7226
imp 7227 89
* 306 260
s 7229
= 169 7230
imp 7231 89
all 7232
imp 7233 89
* 1 7230
+ 7235 17
= 683 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7234 7241
imp 7242 89
= 7 7230
imp 7244 89
all 7245
imp 7246 89
+ 7235 5
= 683 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
imp 7255 104
imp 7243 7256
* 723 683
s 7258
= 169 7259
imp 7260 89
all 7261
imp 7262 89
* 1 7259
+ 7264 17
= 280 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7263 7270
imp 7271 89
= 7 7259
imp 7273 89
all 7274
imp 7275 89
+ 7264 5
= 280 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7276 7282
imp 7283 89
imp 7284 104
imp 7272 7285
all 7286
* 304 280
s 7288
= 169 7289
imp 7290 89
all 7291
imp 7292 89
* 1 7289
+ 7294 17
= 862 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7293 7300
imp 7301 89
= 7 7289
imp 7303 89
all 7304
imp 7305 89
+ 7294 5
= 862 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 7306 7312
imp 7313 89
imp 7314 104
imp 7302 7315
all 7316
all 7317
= 1286 627
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 625 7323
imp 7324 89
= 1286 776
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 775 7330
imp 7331 89
imp 7332 104
imp 7325 7333
all 7334
all 7335
all 7336
spec 789 389 1831
spec 7337 127 7338
spec 7318 17 7339
spec 7287 1 7340
spec 7257 5 7341
= 722 389
imp 7343 89
all 7344
imp 7345 89
imp 7228 7255
imp 7346 7347
imp 264 6687
all 7349
spec 7350 17 1831
spec 7348 1 7351
mp 2756 7352 1831
mp 7182 7353 1831
mp 5739 7342 7354
mp 5914 7355 1831
subst 7228 1 5 7356 1831
mp 7213 1831 7357
intro 7358
gen 7359
mp 7184 7201 7360
intro 7361
dne 7362
intro 7363
intro 7364
intro 7365
gen 7366
gen 7367
gen 7368
gen 7369
gen 7370
gen 7371
gen 7372
mp 896 7167 7373
intro 7374
imp 533 454
imp 369 7376
all 7377
+ 389 17
+ 7379 1
= 7380 5
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7378 7385
imp 7386 89
imp 7387 89
imp 369 7388
imp 7389 89
imp 7390 89
all 7391
+ 260 112
+ 7393 1
= 7394 5
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 457 7399
imp 7400 89
imp 7401 89
imp 369 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
spec 467 113 1831
spec 7407 5 7408
imp 871 279
imp 1049 7410
all 7411
all 7412
imp 7413 89
imp 1103 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 838 809
imp 264 7423
all 7424
all 7425
imp 7426 89
all 7427
imp 1333 454
imp 369 7429
all 7430
= 1642 5
imp 7432 89
all 7433
imp 7434 89
imp 871 809
imp 1049 7436
all 7437
all 7438
imp 7439 89
all 7440
imp 7441 89
imp 7435 7442
imp 7431 7443
imp 369 7444
= 1737 5
imp 7446 89
all 7447
imp 7448 89
imp 6686 809
imp 676 7450
all 7451
all 7452
imp 7453 89
all 7454
imp 7455 89
imp 7449 7456
imp 457 7457
imp 369 7458
all 7459
= 1653 685
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 682 7465
imp 7466 89
imp 7467 809
imp 676 7468
all 7469
all 7470
imp 7471 89
all 7472
imp 7473 89
imp 5789 7474
imp 457 7475
imp 369 7476
all 7477
all 7478
spec 822 127 1831
spec 7479 112 7480
spec 7460 17 7481
spec 7445 1 7482
mp 369 7483 1831
mp 7378 7484 1831
= 1277 7379
imp 7486 89
all 7487
imp 7488 89
= 1642 7393
imp 7490 89
all 7491
imp 7492 89
imp 7398 7435
imp 7493 7494
= 1737 17
imp 7496 89
all 7497
imp 7498 89
imp 108 7449
imp 7499 7500
all 7501
spec 125 127 1831
spec 7502 5046 7503
spec 7495 1 7504
= 5046 5046
spec 7487 5 1831
refl 5046
law 7508
mp 7506 7507 7509
intro 7510
mp 7489 7505 7511
mp 7384 7512 1831
mp 2549 7485 7513
= 1334 1207
imp 7515 89
all 7516
imp 7517 89
+ 1212 389
= 17 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7518 7524
imp 7525 89
imp 6686 279
imp 1202 7527
all 7528
all 7529
imp 7530 89
imp 7526 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
s 2192
= 722 7540
imp 7541 89
all 7542
imp 7543 89
* 1 7540
+ 7545 127
= 5 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7544 7551
imp 7552 89
= 127 6333
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 6331 7558
imp 7559 89
= 112 6333
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 6331 7565
imp 7566 89
imp 7560 7567
imp 1049 7568
all 7569
all 7570
imp 7571 89
imp 7553 7572
imp 7573 89
imp 7574 89
all 7575
imp 1333 581
imp 369 7577
all 7578
imp 2731 662
imp 369 7580
all 7581
* 927 127
s 7583
= 169 7584
imp 7585 89
all 7586
imp 7587 89
* 1 7584
+ 7589 17
= 5 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 7588 7595
imp 7596 89
= 389 685
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 682 7602
imp 7603 89
imp 7604 699
imp 1202 7605
all 7606
all 7607
imp 7608 89
imp 7597 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 337 7614
imp 7582 7615
imp 658 7616
imp 337 537
imp 369 7618
all 7619
= 5 5907
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 5906 7625
imp 7626 89
= 260 831
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 829 7632
imp 7633 89
= 112 831
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 829 7639
imp 7640 89
imp 7634 7641
imp 676 7642
all 7643
all 7644
imp 7645 89
imp 7627 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 533 7651
imp 7620 7652
imp 529 7653
all 7654
spec 715 1 1831
spec 714 5 7656
spec 7655 112 7657
spec 7617 17 7658
mp 237 7659 1831
mp 7579 7660 1831
= 7394 17
imp 7662 89
all 7663
imp 7664 89
= 113 7393
imp 7666 89
all 7667
imp 7668 89
+ 683 127
= 128 7670
imp 7671 89
all 7672
imp 7673 89
+ 7670 1
= 7675 5
imp 7676 89
all 7677
imp 7678 89
imp 7679 794
imp 7674 7680
= 1277 17
imp 7682 89
all 7683
imp 7684 89
imp 108 2549
imp 7685 7686
all 7687
spec 125 17 1831
spec 7688 7379 7689
spec 7681 5 7690
+ 17 389
= 7692 7379
spec 7667 389 1831
spec 4998 389 4999
mp 7693 7694 7695
intro 7696
mp 7669 7691 7697
mp 7665 7698 1831
mp 117 7661 7699
= 2496 1848
imp 7701 89
all 7702
imp 7703 89
+ 1853 260
= 17 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7704 7710
imp 7711 89
imp 6709 279
imp 1842 7713
all 7714
all 7715
imp 7716 89
imp 7712 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
spec 7723 1 1831
imp 871 7567
imp 1049 7727
all 7728
all 7729
imp 7730 89
imp 7553 7731
imp 7732 89
spec 7534 17 1831
mp 7553 1831 1831
= 389 6613
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 6611 7740
imp 7741 89
= 127 6613
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 6611 7747
imp 7748 89
imp 7742 7749
imp 5785 7750
= 389 831
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 829 7756
imp 7757 89
imp 7634 7758
imp 1842 7759
all 7760
spec 7761 5 1831
spec 7751 1 7762
mp 1049 7763 1831
* 304 862
s 7765
= 7 7766
imp 7767 89
all 7768
imp 7769 89
* 1 7766
+ 7771 5
= 1286 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7770 7777
imp 7778 89
imp 7779 7742
imp 5785 7780
imp 6709 7634
imp 1842 7782
all 7783
spec 7784 5 1831
spec 7781 1 7785
mp 1049 7786 1831
mp 871 7787 1831
mp 7560 7764 7788
intro 7789
intro 7790
gen 7791
gen 7792
mp 7730 7735 7793
intro 7794
mp 7733 7734 7795
intro 7796
mp 7536 7726 7797
intro 7798
intro 7799
mp 7571 1831 1831
intro 7801
intro 7802
mp 7573 1831 7803
intro 7804
dne 7805
mp 7571 7800 7806
intro 7807
intro 7735
intro 7809
mp 7573 1831 7810
intro 7811
dne 7812
mp 7553 7808 7813
intro 7814
mp 7574 7815 1831
mp 7725 1831 7816
intro 7817
gen 7818
mp 7576 7700 7819
intro 7820
dne 7821
mp 7539 1831 7822
intro 7823
gen 7824
mp 7428 7514 7825
intro 7826
dne 7827
intro 7828
mp 7384 1831 1831
intro 7830
intro 7831
mp 7386 1831 7832
intro 7833
dne 7834
mp 7384 7829 7835
intro 7836
mp 7378 1831 1831
intro 7838
intro 7839
mp 7386 1831 7840
intro 7841
dne 7842
mp 7378 7837 7843
intro 7844
mp 7387 1831 1831
intro 7846
intro 7847
mp 7389 1831 7848
intro 7849
dne 7850
mp 7387 7845 7851
intro 7852
mp 369 1831 1831
intro 7854
intro 7855
mp 7389 1831 7856
intro 7857
dne 7858
mp 369 7853 7859
intro 7860
mp 7390 7861 1831
mp 7422 1831 7862
intro 7863
gen 7864
mp 7392 7409 7865
intro 7866
dne 7867
gen 7868
gen 7869
gen 7870
gen 7871
mp 855 7375 7872
intro 7873
= 169 127
imp 7875 89
all 7876
imp 7877 89
imp 838 7567
imp 7878 7879
all 7880
all 7881
imp 7882 89
all 7883
imp 7884 89
imp 337 7885
all 7886
= 25 17
imp 7888 89
all 7889
imp 7890 89
spec 7886 5 1831
spec 92 5 1831
mp 7891 7892 7893
intro 7894
= 169 306
imp 7896 89
all 7897
imp 7898 89
imp 7899 7879
all 7900
all 7901
imp 7902 89
all 7903
imp 7904 89
imp 588 7905
imp 7886 7906
all 7907
= 2 17
imp 7909 89
all 7910
imp 7911 89
imp 388 810
all 7913
all 7914
imp 7915 89
all 7916
imp 7917 89
imp 7912 7918
ind 7886
= 0 272
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 270 7925
imp 7926 89
imp 6340 7927
imp 388 7928
all 7929
all 7930
spec 7916 0 1831
= 169 17
imp 7933 89
all 7934
imp 7935 89
spec 181 5 1831
= 305 0
imp 7938 89
all 7939
imp 7940 89
imp 97 2044
imp 7941 7942
spec 5794 0 5795
spec 7943 5 7944
mp 388 7945 1831
spec 97 5 1831
mp 7912 7946 7947
mp 7936 7937 7948
intro 7949
dne 7950
intro 7951
intro 7952
gen 7953
gen 7954
mp 7931 7932 7955
intro 7956
intro 7957
mp 7919 7920 7958
= 169 723
imp 7960 89
all 7961
imp 7962 89
imp 871 699
imp 7963 7964
all 7965
all 7966
imp 7967 89
all 7968
imp 7969 89
imp 6620 89
all 7971
imp 838 89
all 7973
imp 7974 89
= 862 272
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 270 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
all 7985
spec 505 389 1831
spec 7986 127 7987
spec 7975 5 7988
imp 6686 7641
imp 931 7990
all 7991
all 7992
imp 7993 89
all 7994
imp 7995 89
* 306 389
s 7997
= 169 7998
imp 7999 89
all 8000
imp 8001 89
* 1 7998
+ 8003 17
= 5 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8002 8009
imp 8010 89
imp 7758 7641
imp 264 8012
all 8013
all 8014
imp 8015 89
imp 8011 8016
imp 8017 89
imp 8018 89
all 8019
= 59 260
imp 8021 89
all 8022
imp 8023 89
imp 1333 8024
imp 369 8025
all 8026
* 723 260
s 8028
= 169 8029
imp 8030 89
all 8031
imp 8032 89
* 1 8029
+ 8034 17
= 5 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
= 260 864
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 861 8047
imp 8048 89
= 112 864
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 861 8054
imp 8055 89
imp 8049 8056
imp 1049 8057
all 8058
all 8059
imp 8060 89
imp 8042 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 1333 8066
imp 8027 8067
imp 1263 8068
= 59 683
imp 8070 89
all 8071
imp 8072 89
imp 337 8073
imp 369 8074
all 8075
= 5 7206
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 7205 8081
imp 8082 89
= 683 6679
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 6677 8088
imp 8089 89
= 112 6679
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 6677 8095
imp 8096 89
imp 8090 8097
imp 676 8098
all 8099
all 8100
imp 8101 89
imp 8083 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 2731 8107
imp 8076 8108
imp 2765 8109
all 8110
= 280 685
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 682 8116
imp 8117 89
imp 8118 699
imp 676 8119
all 8120
all 8121
imp 8122 89
imp 672 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 337 8128
imp 665 8129
imp 658 8130
all 8131
all 8132
spec 715 5 1831
spec 8133 112 8134
spec 8111 17 8135
spec 8069 1 8136
mp 529 8137 1831
imp 2786 8024
imp 369 8139
spec 8140 1 1831
mp 369 8141 1831
= 128 260
imp 8143 89
all 8144
imp 8145 89
= 25 389
imp 8147 89
all 8148
imp 8149 89
imp 2549 108
imp 8150 8151
spec 125 1 1831
spec 124 112 8153
spec 8152 389 8154
mp 533 8155 1831
mp 8146 8156 1831
mp 2731 8142 8157
intro 8158
intro 8159
gen 8160
mp 540 8138 8161
= 1737 127
imp 8163 89
all 8164
imp 8165 89
imp 5789 108
imp 6826 8167
spec 124 260 8153
spec 8168 112 8169
* 306 683
s 8171
= 7 8172
imp 8173 89
all 8174
imp 8175 89
* 1 8172
+ 8177 5
= 280 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8176 8183
imp 8184 89
imp 8185 2868
= 8 862
imp 8187 89
all 8188
imp 8189 89
imp 871 8190
all 8191
= 8 1286
imp 8193 89
all 8194
imp 8195 89
imp 7194 8196
all 8197
all 8198
spec 720 260 1831
spec 8199 389 8200
spec 8192 17 8201
spec 8186 1 8202
mp 6620 8203 1831
mp 2786 8170 8204
mp 8166 8205 1831
mp 533 8162 8206
imp 6709 8056
imp 4019 8208
all 8209
all 8210
imp 8211 89
all 8212
imp 8213 89
spec 8212 1 1831
= 5 389
imp 8216 89
= 305 683
imp 8218 89
all 8219
imp 8220 89
= 260 7307
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 7306 8226
imp 8227 89
= 127 7307
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 7306 8233
imp 8234 89
imp 8228 8235
imp 8221 8236
= 389 6679
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 6677 8242
imp 8243 89
imp 8090 8244
imp 1202 8245
all 8246
spec 8247 5 1831
spec 8237 1 8248
mp 264 8249 1831
* 304 1286
s 8251
= 7 8252
imp 8253 89
all 8254
imp 8255 89
* 1 8252
+ 8257 5
= 1653 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8256 8263
imp 8264 89
imp 8265 8228
imp 8221 8266
imp 6733 8090
imp 1202 8268
all 8269
spec 8270 5 1831
spec 8267 1 8271
mp 264 8272 1831
mp 6686 8273 1831
mp 7758 8250 8274
intro 8275
= 25 260
imp 8277 89
all 8278
imp 8279 89
spec 6829 389 6830
spec 6836 389 6837
mp 931 8282 1831
mp 8280 8281 8283
mp 8217 8284 1831
mp 264 8276 8285
mp 7641 1831 8286
intro 8287
* 6 280
s 8289
= 169 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 17
= 127 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
subst 4086 5 389 1831 4094
* 927 862
s 8305
= 7 8306
imp 8307 89
all 8308
imp 8309 89
* 1 8306
+ 8311 5
= 1286 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8310 8317
imp 8318 89
* 1846 280
s 8320
= 7 8321
imp 8322 89
all 8323
imp 8324 89
* 1 8321
+ 8326 5
= 127 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
imp 8325 8332
imp 8333 89
= 722 8306
imp 8335 89
all 8336
imp 8337 89
+ 8311 127
= 1286 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
* 1846 1286
s 8347
= 1334 8348
imp 8349 89
all 8350
imp 8351 89
* 1 8348
+ 8353 389
= 1653 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8352 8359
imp 8360 89
= 7 8348
imp 8362 89
all 8363
imp 8364 89
+ 8353 5
= 1653 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8365 8371
imp 8372 89
imp 8373 5471
imp 8361 8374
* 2869 1653
s 8376
= 169 8377
imp 8378 89
all 8379
imp 8380 89
* 1 8377
+ 8382 17
= 1747 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8381 8388
imp 8389 89
= 7 8377
imp 8391 89
all 8392
imp 8393 89
+ 8382 5
= 1747 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8402 104
imp 8390 8403
all 8404
* 304 1747
s 8406
= 169 8407
imp 8408 89
all 8409
imp 8410 89
* 1 8407
+ 8412 17
= 2834 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8411 8418
imp 8419 89
= 7 8407
imp 8421 89
all 8422
imp 8423 89
+ 8412 5
= 2834 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8424 8430
imp 8431 89
imp 8432 104
imp 8420 8433
all 8434
all 8435
= 2913 627
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 625 8441
imp 8442 89
= 2913 776
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 775 8448
imp 8449 89
imp 8450 104
imp 8443 8451
all 8452
all 8453
all 8454
spec 789 862 1831
spec 8455 280 8456
spec 8436 389 8457
spec 8405 112 8458
spec 8375 1 8459
mp 8346 8460 1831
mp 8319 8461 1831
subst 8334 112 1 8462 1831
intro 8463
* 6 1286
s 8465
= 169 8466
imp 8467 89
all 8468
imp 8469 89
* 1 8466
+ 8471 17
= 1653 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8470 8477
imp 8478 89
= 1 260
refl 389
law 8481
subst 8480 389 5 8304 8482
subst 8479 5 389 8483 1831
mp 8319 8464 8484
subst 8303 389 5 8304 8485
mp 7641 1831 8486
intro 8487
mp 8217 8288 8488
intro 8489
dne 8490
intro 8491
intro 8492
gen 8493
gen 8494
mp 7993 8215 8495
intro 8496
intro 8497
mp 8015 1831 1831
intro 8499
intro 8500
mp 8017 1831 8501
intro 8502
dne 8503
mp 8015 8498 8504
intro 8505
mp 8011 1831 1831
intro 8507
intro 8508
mp 8017 1831 8509
intro 8510
dne 8511
mp 8011 8506 8512
intro 8513
mp 8018 8514 1831
mp 8214 1831 8515
intro 8516
gen 8517
mp 8020 8207 8518
intro 8519
dne 8520
mp 7996 1831 8521
intro 8522
gen 8523
mp 7972 7989 8524
intro 8525
dne 8526
mp 7970 1831 8527
intro 8528
gen 8529
mp 7884 2588 8530
intro 8531
dne 8532
intro 8533
= 25 168
imp 8535 89
all 8536
imp 8537 89
imp 186 108
imp 8538 8539
spec 124 193 8153
spec 8540 17 8541
spec 102 1 1831
mp 102 8542 8543
mp 588 8544 1831
mp 337 8534 8545
intro 8546
intro 8547
gen 8548
mp 7908 7959 8549
mp 7887 7895 8550
intro 8551
intro 8552
intro 8553
gen 8554
gen 8555
gen 8556
gen 8557
mp 823 7874 8558
intro 8559
+ 635 5
= 8561 389
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 775 8566
imp 8567 89
+ 635 17
= 8569 389
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 625 8574
imp 8575 89
= 305 7998
imp 8577 89
all 8578
imp 8579 89
* 7998 1
+ 8581 112
= 8582 260
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8580 8587
imp 8588 89
= 7 7998
imp 8590 89
all 8591
imp 8592 89
+ 8581 5
= 8594 260
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8593 8599
imp 8600 89
imp 8601 2614
imp 8589 8602
* 8029 1
+ 8604 17
= 8605 683
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8033 8610
imp 8611 89
= 7 8029
imp 8613 89
all 8614
imp 8615 89
+ 8604 5
= 8617 683
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8616 8622
imp 8623 89
imp 8624 104
imp 8612 8625
all 8626
= 746 280
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 745 8632
imp 8633 89
= 474 280
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 472 8639
imp 8640 89
imp 8641 104
imp 8634 8642
all 8643
all 8644
spec 765 127 1831
spec 8645 265 8646
spec 8627 5 8647
spec 8603 1 8648
+ 8003 5
= 260 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8593 8655
imp 8656 89
imp 8657 8601
* 678 1
+ 8659 5
= 8660 683
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 682 8665
imp 8666 89
imp 692 8667
all 8668
= 280 272
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 270 8674
imp 8675 89
= 488 280
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 270 8681
imp 8682 89
imp 8676 8683
all 8684
all 8685
spec 770 127 1831
spec 8686 112 8687
spec 8669 17 8688
spec 8658 5 8689
mp 634 8690 1831
mp 8576 8649 8691
spec 8658 1 8689
mp 783 8693 1831
mp 8568 8692 8694
intro 8695
intro 8696
gen 8697
gen 8698
gen 8699
gen 8700
gen 8701
mp 790 8560 8702
intro 8703
mp 270 1831 1831
intro 8705
intro 8706
mp 278 1831 8707
intro 8708
dne 8709
mp 270 1831 8710
mp 276 1831 1831
intro 8712
intro 8713
mp 278 1831 8714
intro 8715
dne 8716
spec 8571 1 1831
* 593 5
+ 8719 17
= 8720 1
= 1 389
refl 127
law 8723
subst 8722 127 272 1831 8724
= 8720 42
= 635 626
spec 66 266 1831
spec 8727 1 8728
refl 488
law 8730
subst 8726 487 271 8729 8731
subst 8721 272 127 8725 8732
mp 489 8718 8733
intro 8734
mp 8573 1831 8735
intro 8736
gen 8737
mp 275 8717 8738
intro 8739
dne 8740
mp 492 8711 8741
intro 8742
intro 8743
gen 8744
gen 8745
gen 8746
gen 8747
mp 771 8704 8748
intro 8749
imp 732 89
all 8751
+ 307 17
= 728 8753
= 2445 4997
= 127 112
imp 8755 8756
= 4976 13
= 389 5
imp 8758 8759
all 8760
spec 46 112 1831
spec 8761 17 8762
spec 8757 307 8763
+ 5598 127
= 8765 1
= 260 1
* 723 1
+ 8768 112
+ 5598 112
= 8769 8770
= 305 723
imp 8772 89
all 8773
imp 8774 89
= 722 927
imp 8776 89
all 8777
imp 8778 89
+ 1053 112
= 8780 260
+ 8768 127
= 8782 260
imp 8783 204
imp 8781 8784
imp 8779 8785
= 1334 1846
imp 8787 89
all 8788
imp 8789 89
+ 1206 127
= 8791 683
* 927 1
+ 8793 389
= 8794 683
imp 8795 204
imp 8792 8796
imp 8790 8797
all 8798
= 2496 2869
imp 8800 89
all 8801
imp 8802 89
+ 1847 389
= 8804 280
* 1846 1
+ 8806 17
= 8807 280
imp 8808 204
imp 8805 8809
imp 8803 8810
all 8811
all 8812
= 722 3502
imp 8814 89
all 8815
imp 8816 89
+ 3094 112
= 8818 862
* 2869 1
+ 8820 17
= 8821 862
imp 8822 204
imp 8819 8823
imp 8817 8824
all 8825
all 8826
all 8827
= 728 1286
= 731 1286
imp 8830 204
imp 8829 8831
imp 727 8832
all 8833
all 8834
all 8835
all 8836
spec 740 389 1831
spec 8837 127 8838
spec 8828 17 8839
spec 8813 112 8840
spec 8799 1 8841
spec 8786 5 8842
mp 8775 8843 1831
mp 732 8844 1831
mp 729 8845 1831
mp 108 2618 8846
= 1334 927
imp 8848 89
all 8849
imp 8850 89
= 8765 260
= 8769 260
imp 8853 337
imp 8852 8854
imp 8851 8855
= 2496 1846
imp 8857 89
all 8858
imp 8859 89
+ 1206 389
= 8861 683
+ 8793 127
= 8863 683
imp 8864 204
imp 8862 8865
imp 8860 8866
all 8867
= 2510 2869
imp 8869 89
all 8870
imp 8871 89
+ 1847 260
= 8873 280
imp 8874 8809
imp 8872 8875
all 8876
all 8877
spec 8828 112 8839
spec 8878 17 8879
spec 8868 5 8880
spec 8856 1 8881
mp 727 8882 1831
mp 729 8883 1831
mp 732 8884 1831
mp 204 8847 8885
subst 4086 5 1 8886 4094
subst 3213 1 5 8887 3275
refl 8753
law 8889
subst 8771 5 1 8888 8890
= 1 8780
refl 731
law 8893
subst 8892 731 389 1831 8894
subst 8767 731 8753 8891 8895
subst 8766 389 8753 8896 1831
mp 8754 8764 8897
mp 5470 1831 8898
intro 8899
gen 8900
mp 8752 1831 8901
intro 8902
dne 8903
mp 37 1831 8904
intro 8905
gen 8906
mp 749 1831 8907
intro 8908
dne 8909
intro 8910
mp 757 1831 1831
intro 8912
intro 8913
mp 759 1831 8914
intro 8915
dne 8916
mp 757 8911 8917
intro 8918
mp 472 1831 1831
intro 8920
intro 8921
mp 759 1831 8922
intro 8923
dne 8924
mp 472 8919 8925
intro 8926
mp 760 8927 1831
intro 8928
mp 750 1831 1831
intro 8930
intro 8931
mp 752 1831 8932
intro 8933
dne 8934
mp 750 8929 8935
intro 8936
mp 745 1831 1831
intro 8938
intro 8939
mp 752 1831 8940
intro 8941
dne 8942
mp 745 8937 8943
intro 8944
mp 753 8945 1831
intro 8946
intro 8947
gen 8948
gen 8949
gen 8950
gen 8951
mp 766 8750 8952
intro 8953
s 8765
+ 8955 1
= 8956 8765
imp 8957 89
all 8958
imp 8959 89
spec 181 728 1831
+ 8780 1
= 8962 8765
imp 8963 89
all 8964
imp 8965 89
= 8956 8780
imp 8967 89
all 8968
imp 8969 89
+ 5952 389
s 8971
+ 8972 1
+ 2501 127
= 8973 8974
imp 8975 89
all 8976
imp 8977 89
+ 8974 1
= 8979 5
imp 8980 89
all 8981
imp 8982 89
= 8973 5
imp 8984 89
all 8985
imp 8986 89
imp 8983 8987
imp 8978 8988
* 1846 127
+ 8990 260
s 8991
+ 8992 1
= 8993 17
imp 8994 89
all 8995
imp 8996 89
= 8993 5
imp 8998 89
all 8999
imp 9000 89
imp 108 9001
imp 8997 9002
all 9003
s 728
spec 125 9005 1831
spec 9004 731 9006
spec 8989 728 9007
+ 5598 723
+ 9009 1
= 9010 8780
imp 9011 89
all 9012
imp 9013 89
= 8956 9009
imp 9015 89
all 9016
imp 9017 89
+ 5952 927
= 8973 9019
imp 9020 89
all 9021
imp 9022 89
+ 9019 1
= 9024 5
imp 9025 89
all 9026
imp 9027 89
imp 9028 8987
imp 9023 9029
+ 307 306
spec 9004 9031 9006
spec 9030 731 9032
+ 5598 306
+ 9034 1
= 9035 9009
imp 9036 89
all 9037
imp 9038 89
= 8956 9034
imp 9040 89
all 9041
imp 9042 89
+ 5952 723
= 8973 9044
imp 9045 89
all 9046
imp 9047 89
+ 9044 1
= 9049 5
imp 9050 89
all 9051
imp 9052 89
imp 9053 8987
imp 9048 9054
+ 307 304
spec 9004 9056 9006
spec 9055 9031 9057
= 9005 9056
= 8955 1
imp 9060 8987
spec 110 9005 1831
spec 9061 9056 9062
= 1 9034
addS 307 112
law 9065
refl 9056
law 9067
subst 9064 9056 9005 9066 9068
mp 9059 9063 9069
mp 9043 9058 9070
+ 5598 1
= 9072 5598
imp 9073 89
all 9074
imp 9075 89
+ 5952 1
= 9077 5952
imp 9078 89
all 9079
imp 9080 89
+ 5952 5
= 9049 9082
imp 9083 89
all 9084
imp 9085 89
imp 2681 9086
imp 9081 9087
+ 8990 1
= 9089 8990
imp 9090 89
all 9091
imp 9092 89
+ 8990 17
+ 9094 1
+ 8990 5
= 9095 9096
imp 9097 89
all 9098
imp 9099 89
imp 108 9100
imp 9093 9101
all 9102
+ 7007 1
= 9104 112
imp 9105 89
all 9106
imp 9107 89
+ 7007 17
+ 9109 1
= 9110 135
imp 9111 89
all 9112
imp 9113 89
imp 108 9114
imp 9108 9115
all 9116
all 9117
spec 144 307 1831
spec 9118 307 9119
spec 9103 304 9120
spec 9088 306 9121
spec 92 307 1831
mp 9076 9122 9123
mp 727 9124 1831
mp 9039 9071 9125
mp 9018 9033 9126
+ 1053 1
= 9128 8780
imp 9129 89
all 9130
imp 9131 89
= 9010 1053
imp 9133 89
all 9134
imp 9135 89
= 9024 2501
imp 9137 89
all 9138
imp 9139 89
= 2502 5
imp 9141 89
all 9142
imp 9143 89
imp 9144 9028
imp 9140 9145
+ 8990 1846
+ 9147 1
= 9148 17
imp 9149 89
all 9150
imp 9151 89
= 9148 5
imp 9153 89
all 9154
imp 9155 89
imp 108 9156
imp 9152 9157
all 9158
spec 125 9031 1831
spec 9159 730 9160
spec 9146 731 9161
* 723 168
+ 9163 1
= 9164 1053
imp 9165 89
all 9166
imp 9167 89
= 9010 9163
imp 9169 89
all 9170
imp 9171 89
* 927 304
= 9024 9173
imp 9174 89
all 9175
imp 9176 89
+ 9173 1
= 9178 5
imp 9179 89
all 9180
imp 9181 89
imp 9182 9028
imp 9177 9183
* 306 6
spec 9159 9185 9160
spec 9184 730 9186
= 9031 9185
= 9009 1
imp 9189 9028
spec 110 9031 1831
spec 9190 9185 9191
= 1 9163
mulS 306 5
law 9194
refl 9185
law 9196
subst 9193 9185 9031 9195 9197
mp 9188 9192 9198
mp 9172 9187 9199
= 9178 1206
imp 9201 89
all 9202
imp 9203 89
imp 2044 9204
imp 5951 9205
= 2510 1846
imp 9207 89
all 9208
imp 9209 89
= 2516 1847
imp 9211 89
all 9212
imp 9213 89
imp 108 9214
imp 9210 9215
all 9216
= 2870 112
imp 9218 89
all 9219
imp 9220 89
* 2869 17
+ 9222 1
= 9223 148
imp 9224 89
all 9225
imp 9226 89
imp 108 9227
imp 9221 9228
all 9229
all 9230
spec 157 306 1831
spec 9231 306 9232
spec 9217 6 9233
spec 9206 1 9234
mp 5947 9235 5985
mp 186 9236 1831
mp 9168 9200 9237
mp 9136 9162 9238
= 731 731
spec 9130 17 1831
mp 9240 9241 8894
intro 9242
mp 9132 9239 9243
mp 9014 9127 9244
mp 8970 9008 9245
= 731 728
= 8780 1
imp 9248 8983
spec 110 731 1831
spec 9249 728 9250
= 1 8765
refl 728
law 9253
subst 9252 728 389 1831 9254
subst 9248 389 728 9255 1831
mp 9247 9251 9256
mp 8966 9246 9257
mp 8960 8961 9258
intro 9259
imp 204 89
spec 221 1 1831
spec 220 5 9262
mp 9261 9263 1831
mp 186 9260 9264
intro 9265
dne 9266
intro 9267
intro 9268
intro 9269
gen 9270
gen 9271
gen 9272
gen 9273
gen 9274
gen 9275
mp 741 8954 9276
intro 9277
+ 5 271
= 9279 127
spec 8148 271 1831
* 5 593
+ 17 9282
= 9283 1
= 25 42
spec 15 5 1831
spec 9285 271 9286
subst 9284 272 127 8725 9287
mp 9280 9281 9288
intro 9289
mp 8150 1831 9290
intro 9291
gen 9292
mp 275 8717 9293
intro 9294
dne 9295
intro 9296
gen 9297
gen 9298
gen 9299
gen 9300
mp 721 9278 9301
intro 9302
= 7 127
imp 9304 89
all 9305
imp 9306 89
* 6 389
s 9308
* 9309 1
* 7998 17
s 9311
= 9310 9312
imp 9313 89
all 9314
imp 9315 89
imp 9307 9316
all 9317
imp 9318 89
all 9319
imp 204 537
imp 369 9321
all 9322
* 6 260
s 9324
* 9325 1
* 6607 17
s 9327
= 9326 9328
imp 9329 89
all 9330
imp 9331 89
imp 588 9332
all 9333
imp 9334 89
all 9335
imp 9336 89
imp 9323 9337
imp 529 9338
spec 607 17 1831
spec 9339 5 9340
mp 658 9341 1831
mp 665 9342 1831
+ 8003 112
= 5 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 8580 9349
imp 9350 89
imp 838 7641
imp 264 9352
all 9353
all 9354
imp 9355 89
imp 9351 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
s 8719
* 592 389
+ 9363 17
* 9362 9364
+ 389 9365
= 9366 627
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 625 9371
imp 9372 89
* 8029 112
s 9374
* 8028 683
+ 9376 127
* 9375 9377
+ 683 9378
= 9379 685
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 682 9384
imp 9385 89
imp 692 9386
imp 676 9387
all 9388
all 9389
imp 9390 89
imp 9373 9391
imp 9392 89
s 487
* 265 127
+ 9395 5
* 9394 9396
+ 127 9397
spec 9359 9398 1831
= 25 592
imp 9400 89
all 9401
imp 9402 89
imp 121 6835
spec 175 5 1831
spec 9404 265 9405
= 128 592
imp 9407 89
all 9408
imp 9409 89
= 25 127
imp 9411 89
all 9412
imp 9413 89
= 113 389
imp 9415 89
all 9416
imp 9417 89
imp 2549 121
imp 9418 9419
= 128 17
imp 9421 89
all 9422
imp 9423 89
imp 108 794
imp 9424 9425
all 9426
spec 125 5 1831
spec 9427 112 9428
spec 9420 265 9429
mp 9414 9430 1831
+ 6505 1
= 9432 592
imp 9433 89
all 9434
imp 9435 89
= 128 6505
imp 9437 89
all 9438
imp 9439 89
* 51 389
= 1277 9441
imp 9442 89
all 9443
imp 9444 89
+ 9441 1
= 9446 5
imp 9447 89
all 9448
imp 9449 89
imp 9450 2549
imp 9445 9451
= 1642 17
imp 9453 89
all 9454
imp 9455 89
imp 108 7435
imp 9456 9457
all 9458
spec 125 112 1831
spec 9459 2112 9460
spec 9452 265 9461
= 112 2112
imp 5471 2549
spec 110 112 1831
spec 9464 2112 9465
= 1 6505
spec 56 112 1831
refl 2112
law 9469
subst 9467 2112 112 9468 9470
mp 9463 9466 9471
mp 9440 9462 9472
= 128 127
imp 9474 89
all 9475
imp 9476 89
= 233 304
imp 9478 89
all 9479
imp 9480 89
= 233 306
imp 9482 89
all 9483
imp 9484 89
= 9446 307
imp 9486 89
all 9487
imp 9488 89
imp 2549 9489
imp 9485 9490
= 233 723
imp 9492 89
all 9493
imp 9494 89
+ 2027 1
= 9496 1053
imp 9497 89
all 9498
imp 9499 89
imp 108 9500
imp 9495 9501
all 9502
= 9496 148
imp 9504 89
all 9505
imp 9506 89
imp 108 9507
imp 658 9508
all 9509
all 9510
spec 157 51 1831
spec 9511 168 9512
spec 9503 112 9513
spec 9491 112 9514
spec 425 17 1831
mp 9481 9515 9516
spec 92 112 1831
mp 9477 9517 9518
mp 9436 9473 9519
mp 9410 9431 9520
mp 9403 9406 9521
mp 625 1831 9522
* 1 9396
+ 9524 127
* 9525 266
+ 9526 5
= 9398 9527
spec 9368 9525 1831
s 635
* 9530 9364
+ 389 9531
* 1 9364
+ 9533 389
* 9534 593
+ 9535 17
= 9532 9536
s 8581
* 7997 260
+ 9539 5
* 9538 9540
+ 260 9541
* 1 9540
+ 9543 260
* 9544 7998
+ 9545 5
= 9542 9546
all 9547
s 8604
* 8028 17
+ 9550 5
* 9549 9551
+ 17 9552
* 1 9551
+ 9554 17
* 9555 8029
+ 9556 5
= 9553 9557
all 9558
all 9559
spec 620 265 1831
spec 9560 127 9561
spec 9548 5 9562
spec 9537 1 9563
mp 9528 9529 9564
intro 9565
mp 9370 9523 9566
intro 9567
mp 9373 1831 9568
= 8659 9378
imp 9570 89
all 9571
imp 9572 89
* 7169 1
= 9574 5
imp 9575 89
all 9576
imp 9577 89
+ 280 5
= 9579 7206
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 7205 9584
imp 9585 89
imp 9578 9586
imp 7213 9587
+ 9539 112
* 9312 9589
= 169 7215
imp 9591 89
all 9592
imp 9593 89
+ 7220 17
= 862 9595
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
imp 9594 9600
imp 9601 89
* 7215 1
= 9603 5
imp 9604 89
all 9605
imp 9606 89
+ 862 5
= 9608 9595
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 9594 9613
imp 9614 89
imp 9607 9615
imp 9602 9616
all 9617
= 169 7766
imp 9619 89
all 9620
imp 9621 89
+ 7771 17
= 1286 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9622 9628
imp 9629 89
* 7766 1
= 9631 5
imp 9632 89
all 9633
imp 9634 89
+ 1286 5
= 9636 9623
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9622 9641
imp 9642 89
imp 9635 9643
imp 9630 9644
all 9645
all 9646
= 1653 627
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 625 9652
imp 9653 89
+ 1653 5
= 9655 627
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
imp 625 9660
imp 9661 89
imp 639 9662
imp 9654 9663
all 9664
all 9665
all 9666
spec 653 260 1831
spec 9667 389 9668
spec 9647 5 9669
spec 9618 1 9670
spec 9588 9590 9671
mp 692 9672 1831
= 8659 9375
imp 9674 89
all 9675
imp 9676 89
* 927 683
s 9678
* 9679 127
s 9680
= 9574 9681
imp 9682 89
all 9683
imp 9684 89
* 9681 5
= 9574 9686
imp 9687 89
all 9688
imp 9689 89
imp 9685 9690
= 9603 17
imp 9692 89
all 9693
imp 9694 89
= 9603 69
imp 9696 89
all 9697
imp 9698 89
imp 9695 9699
all 9700
spec 446 9309 1831
spec 9701 9312 9702
spec 9691 9589 9703
= 7 260
imp 9705 89
all 9706
imp 9707 89
* 6 683
s 9709
* 9710 1
= 9711 9681
imp 9712 89
all 9713
imp 9714 89
imp 9708 9715
spec 9716 5 1831
mp 676 9717 1831
mp 9677 9704 9718
mp 9573 9673 9719
intro 9720
intro 9721
gen 9722
gen 9723
mp 9390 9569 9724
intro 9725
mp 9393 9399 9726
intro 9727
mp 9361 1831 9728
intro 9729
gen 9730
mp 9320 9343 9731
intro 9732
dne 9733
intro 9734
intro 9735
intro 9736
gen 9737
gen 9738
gen 9739
gen 9740
mp 716 9303 9741
intro 9742
mp 625 1831 1831
intro 9744
intro 9745
mp 633 1831 9746
intro 9747
dne 9748
mp 625 1831 9749
mp 631 1831 1831
intro 9751
intro 9752
mp 633 1831 9753
intro 9754
dne 9755
+ 260 17
= 9757 9344
imp 9758 89
all 9759
imp 9760 89
= 8581 17
imp 9762 89
all 9763
+ 683 112
+ 8034 127
= 9765 9766
imp 9767 89
all 9768
imp 9769 89
* 8 7998
+ 9771 112
= 9757 9772
spec 9768 8 1831
* 18 8029
+ 9775 127
= 4997 9776
* 5 7998
+ 9778 112
= 1 683
refl 260
law 9781
subst 9780 260 9779 1831 9782
* 17 8029
+ 9784 127
+ 9785 1
= 9786 9776
* 8029 5
= 1 9788
refl 8581
law 9790
subst 9789 8581 17 1831 9791
subst 5474 17 8581 9792 5482
+ 9785 9788
= 9794 1
* 127 389
* 1 9796
* 5 9796
+ 390 112
+ 9798 9799
+ 5 9800
+ 3448 9801
+ 9797 9802
+ 1 9803
= 1 9776
= 9776 1
+ 9798 390
+ 5 9807
+ 3448 9808
+ 9797 9809
+ 1 9810
+ 9811 112
* 389 260
* 5 9813
* 17 9813
+ 9815 5472
+ 17 9816
+ 975 9817
+ 9814 9818
+ 5 9819
+ 9820 127
= 9821 1
+ 9810 112
+ 1 9823
+ 9819 127
+ 5 9825
= 9826 8
= 9825 1
+ 9809 112
+ 9797 9829
+ 9818 127
+ 9814 9831
+ 9814 1
= 9832 9833
= 9831 1
+ 9808 112
+ 3448 9836
+ 9817 127
+ 975 9838
= 9839 3424
= 9838 1
+ 9807 112
+ 5 9842
+ 9816 127
+ 17 9844
= 9845 25
+ 9816 1
+ 5472 1
+ 9815 9848
= 9847 9849
* 260 683
* 112 9851
+ 9852 5
+ 9853 1
+ 9852 8
= 9854 9855
all 9856
spec 23 9798 1831
spec 9857 390 9858
spec 9850 112 9859
refl 9843
law 9861
subst 9846 9842 9800 9860 9862
+ 9817 1
+ 17 9847
= 9864 9865
+ 112 8
= 159 9867
all 9868
spec 23 5 1831
spec 9869 9807 9870
spec 9866 112 9871
subst 9841 9843 9801 9863 9872
refl 9837
law 9874
subst 9840 9836 9801 9873 9875
+ 9818 1
+ 975 9864
= 9877 9878
+ 3429 5
+ 9880 1
+ 3429 8
= 9881 9882
all 9883
spec 23 3448 1831
spec 9884 9808 9885
spec 9879 112 9886
subst 9835 9837 9802 9876 9887
refl 9830
law 9889
subst 9834 9829 9802 9888 9890
+ 9819 1
+ 9814 9877
= 9892 9893
* 17 9851
+ 9895 5
+ 9896 1
+ 9895 8
= 9897 9898
all 9899
spec 23 9797 1831
spec 9900 9809 9901
spec 9894 112 9902
subst 9828 9830 9803 9891 9903
refl 9824
law 9905
subst 9827 9823 9803 9904 9906
+ 9820 1
+ 5 9892
= 9908 9909
spec 23 1 1831
spec 22 9810 9911
spec 9910 112 9912
subst 9822 9824 9804 9907 9913
= 9776 2445
= 9775 1
+ 9796 389
+ 51 9917
* 13 9918
+ 5 17
+ 9813 260
+ 51 9921
* 9920 9922
= 9923 1
+ 9797 3448
+ 1 9925
+ 9926 9808
+ 9814 975
+ 5 9928
+ 9929 9817
= 9930 1
+ 9925 9808
+ 1 9932
+ 9928 9817
+ 5 9934
= 9935 8
+ 9928 1
+ 9814 3424
= 9937 9938
spec 9900 3448 9901
spec 9939 9808 9940
refl 9933
law 9942
subst 9936 9932 9810 9941 9943
+ 9929 1
+ 5 9937
= 9945 9946
spec 22 9925 9911
spec 9947 9808 9948
subst 9931 9933 9811 9944 9949
* 1 9918
* 5 9918
+ 9951 9952
* 5 9922
* 17 9922
+ 9954 9955
= 9956 1
+ 9926 9952
+ 9929 9955
= 9959 9945
= 9955 1
* 5 51
* 5 9917
+ 9962 9963
* 17 51
* 17 9921
+ 9965 9966
= 9967 1
+ 5 9963
+ 17 9966
= 9970 25
+ 9813 1
* 17 9972
+ 9815 70
= 9973 9974
* 112 8
+ 148 435
= 9976 9977
all 9978
spec 74 5 1831
spec 9979 9796 9980
spec 9975 389 9981
refl 9969
law 9983
subst 9971 9963 9807 9982 9984
+ 1 9966
= 9967 9986
refl 9964
law 9988
subst 9987 9962 5 4718 9989
subst 9968 9969 9808 9985 9990
* 17 233
+ 9965 70
= 9992 9993
spec 9979 51 9980
spec 9994 9917 9995
subst 9961 9964 9808 9991 9996
refl 9958
law 9998
subst 9960 9952 9808 9997 9999
+ 1 9955
= 9956 10001
= 9954 1
* 1 9917
+ 52 10004
* 5 9921
+ 9962 10006
= 10007 1
+ 1 10004
+ 5 10006
= 10010 8
* 5 9972
+ 9814 59
= 10012 10013
spec 74 1 1831
spec 73 9796 10015
spec 10014 389 10016
refl 10009
law 10018
subst 10011 10004 9925 10017 10019
+ 1 10006
= 10007 10021
spec 53 1 1831
refl 10005
law 10024
subst 10022 52 1 10023 10025
subst 10008 10009 9926 10020 10026
* 5 233
+ 9962 59
= 10028 10029
spec 73 51 10015
spec 10030 9917 10031
subst 10003 10005 9926 10027 10032
refl 9953
law 10034
subst 10002 9951 9926 10033 10035
subst 9957 9958 9927 10000 10036
* 9920 1
+ 59 70
= 10038 10039
spec 80 1 1831
spec 79 5 10041
spec 10040 9918 10042
subst 9924 9953 9927 10037 10043
subst 9924 9927 9811 9950 10044
* 13 7998
* 9920 8029
= 10047 10038
= 8029 1
+ 9917 51
+ 9921 51
= 10051 1
+ 51 389
+ 9796 10053
+ 9813 233
+ 51 9972
= 10055 10056
+ 9851 8
+ 9851 1
+ 5 10059
= 10058 10060
all 10061
spec 34 9796 1831
spec 10062 51 10063
spec 10057 389 10064
+ 9796 5036
+ 260 51
+ 9813 10067
= 10068 9972
+ 1 260
= 1642 10070
spec 15 389 1831
spec 10071 51 10072
refl 10066
law 10074
subst 10069 5036 10053 10073 10075
+ 9921 1
+ 9813 1642
= 10077 10078
+ 9851 5
+ 10080 1
= 10081 10058
all 10082
spec 23 9796 1831
spec 10083 389 10084
spec 10079 51 10085
subst 10052 10066 10054 10076 10086
subst 10052 10054 9918 10065 10087
s 9917
= 1 10051
+ 9917 0
s 10091
+ 9921 0
s 10093
= 10094 193
add0 9917
law 10096
refl 10092
law 10098
subst 10095 10091 9917 10097 10099
addS 9917 0
law 10101
subst 10052 10092 10089 10100 10102
refl 10050
law 10104
subst 10090 10050 10089 10103 10105
= 8029 193
= 8028 1
* 2411 389
* 10053 260
= 10110 1
+ 389 9796
spec 10071 9796 10072
+ 9441 9796
* 51 260
+ 10115 9813
+ 1 9813
= 10116 10117
spec 56 389 1831
refl 10114
law 10120
subst 10118 9441 389 10119 10121
* 10053 1
+ 55 4136
= 10123 10124
spec 2437 127 2438
spec 10125 389 10126
subst 10111 10114 10112 10122 10127
subst 10111 10112 9917 10113 10128
= 8028 4776
= 723 1
= 1 5036
= 5036 1
= 4629 193
add0 127
law 10135
refl 2455
law 10137
subst 10134 2454 127 10136 10138
addS 127 0
law 10140
subst 10133 2455 306 10139 10141
refl 2449
law 10143
subst 10132 2449 306 10142 10144
subst 10131 2449 2411 5039 10145
refl 7997
law 10147
subst 10130 306 2411 10146 10148
subst 10108 10109 9917 10129 10149
refl 7998
law 10151
subst 10107 7997 9917 10150 10152
subst 10049 10089 10050 10106 10153
subst 10049 10050 9918 10088 10154
refl 10046
law 10156
subst 10048 7998 9918 10155 10157
= 9775 8034
spec 9285 1 9286
refl 9771
law 10161
subst 10159 8 13 10160 10162
subst 9916 10046 9919 10158 10163
subst 9916 9919 9811 10045 10164
refl 9772
law 10166
subst 9915 9771 9811 10165 10167
subst 9806 9812 9804 9914 10168
subst 9805 9772 9804 10169 10167
+ 9801 9926
+ 5472 127
+ 9815 10172
+ 17 10173
+ 10174 9929
= 10175 1
+ 3448 9800
+ 9797 10177
+ 1 10178
+ 5 10179
+ 975 10173
+ 9814 10181
+ 5 10182
+ 17 10183
= 10184 1
+ 5 10178
+ 1 10186
+ 17 10182
+ 5 10188
= 10189 8
= 10188 1
+ 5 10177
+ 9797 10192
+ 17 10181
+ 9814 10194
= 10195 9833
+ 17 3424
+ 975 25
= 10197 10198
+ 5 113
= 9867 10200
all 10201
spec 34 5 1831
spec 10202 3448 10203
spec 10199 9800 10204
refl 10193
law 10206
subst 10196 10192 9802 10205 10207
+ 17 9833
+ 9814 25
= 10209 10210
spec 10202 9797 10203
spec 10211 10177 10212
subst 10191 10193 9803 10208 10213
refl 10187
law 10215
subst 10190 10186 9803 10214 10216
spec 10202 1 10203
spec 32 10178 10218
subst 10185 10187 9804 10217 10219
+ 9800 9926
+ 5 10221
+ 10173 9929
+ 17 10223
= 10224 25
= 10223 1
+ 3448 9799
+ 9797 10227
+ 1 10228
+ 9798 10229
+ 975 10172
+ 9814 10231
+ 5 10232
+ 9815 10233
= 10234 1
+ 9798 10228
+ 1 10236
+ 9815 10232
+ 5 10238
= 10239 8
= 10238 1
+ 9798 10227
+ 9797 10242
+ 9815 10231
+ 9814 10244
= 10245 9833
+ 9815 3424
+ 9815 1
+ 975 10248
= 10247 10249
+ 9852 1
+ 5 10251
= 9855 10252
all 10253
spec 34 9798 1831
spec 10254 3448 10255
spec 10250 9799 10256
refl 10243
law 10258
subst 10246 10242 10177 10257 10259
+ 9815 9833
+ 9814 10248
= 10261 10262
spec 10254 9797 10255
spec 10263 10227 10264
subst 10241 10243 10178 10260 10265
refl 10237
law 10267
subst 10240 10236 10178 10266 10268
+ 9815 8
+ 5 10248
= 10270 10271
spec 10254 1 10255
spec 10272 10228 10273
subst 10235 10237 10179 10269 10274
+ 9799 9926
+ 9798 10276
+ 10172 9929
+ 9815 10278
= 10279 10248
= 10278 1
+ 3448 112
+ 9797 10282
+ 1 10283
+ 390 10284
+ 975 127
+ 9814 10286
+ 5 10287
+ 5472 10288
= 10289 1
+ 390 10283
+ 1 10291
+ 5472 10287
+ 5 10293
= 10294 8
= 10293 1
+ 390 10282
+ 9797 10297
+ 5472 10286
+ 9814 10299
= 10300 9833
+ 5472 3424
+ 975 9848
= 10302 10303
+ 6227 8
+ 6227 1
+ 5 10306
= 10305 10307
all 10308
spec 34 390 1831
spec 10309 3448 10310
spec 10304 112 10311
refl 10298
law 10313
subst 10301 10297 10227 10312 10314
+ 5472 9833
+ 9814 9848
= 10316 10317
spec 10309 9797 10310
spec 10318 10282 10319
subst 10296 10298 10228 10315 10320
refl 10292
law 10322
subst 10295 10291 10228 10321 10323
+ 5472 8
+ 5 9848
= 10325 10326
spec 10309 1 10310
spec 10327 10283 10328
subst 10290 10292 10229 10324 10329
+ 112 9926
+ 390 10331
+ 127 9929
+ 5472 10333
= 10334 9848
= 10333 1
+ 112 9925
+ 1 10337
+ 127 9928
+ 5 10339
= 10340 8
= 10339 1
+ 112 3448
+ 9797 10343
+ 127 975
+ 9814 10345
= 10346 9833
spec 2446 3448 2447
refl 10344
law 10349
subst 10347 10343 10282 10348 10350
+ 127 9833
+ 9814 128
= 10352 10353
+ 389 8
+ 5 1277
= 10355 10356
all 10357
spec 34 112 1831
spec 10358 9797 10359
spec 10354 3448 10360
subst 10342 10344 10283 10351 10361
refl 10338
law 10363
subst 10341 10337 10283 10362 10364
spec 10358 1 10359
spec 5030 9925 10366
subst 10336 10338 10284 10365 10367
refl 10332
law 10369
subst 10335 10331 10284 10368 10370
+ 10172 1
+ 5472 128
= 10372 10373
+ 6227 5
+ 10375 1
= 10376 10305
all 10377
spec 23 390 1831
spec 10378 112 10379
spec 10374 9926 10380
subst 10281 10332 10285 10371 10381
subst 10281 10285 10229 10330 10382
refl 10277
law 10384
subst 10280 10276 10229 10383 10385
+ 10173 1
+ 9815 10372
= 10387 10388
spec 9857 9799 9858
spec 10389 9926 10390
subst 10226 10277 10230 10386 10391
subst 10226 10230 10179 10275 10392
refl 10222
law 10394
subst 10225 10221 10179 10393 10395
+ 10174 1
+ 17 10387
= 10397 10398
spec 9869 9800 9870
spec 10399 9926 10400
subst 10176 10222 10180 10396 10401
subst 10176 10180 9804 10220 10402
+ 9801 8581
+ 10174 9788
= 10405 10397
= 9788 1
* 9918 1
* 9922 5
= 10409 1
* 9917 1
+ 55 10411
* 9921 5
+ 245 10413
= 10414 1
+ 1 10411
+ 5 10413
= 10417 8
= 10413 1
* 9796 1
+ 10420 4136
* 9813 5
* 260 5
+ 10422 10423
= 10424 1
+ 9797 4136
+ 9814 10423
= 10427 9833
* 260 1
= 10429 4776
spec 66 389 1831
spec 10430 1 10431
refl 10426
law 10433
subst 10428 4136 3448 10432 10434
+ 1 10423
= 10424 10436
= 10422 1
* 127 3448
* 389 975
= 10440 1
* 2269 389
* 390 1
* 5 4136
= 10443 10444
spec 85 127 4903
spec 10445 389 10446
* 2268 389
* 2137 260
= 10449 4776
= 4136 3448
spec 66 127 1831
spec 10451 1 10452
refl 10448
law 10454
subst 10450 2268 2269 10453 10455
= 1 10449
* 10423 1
* 260 59
= 10458 10459
all 10460
spec 86 127 1831
spec 10461 1 10462
spec 4917 389 10463
subst 10457 10448 10439 10464 10455
subst 10441 10448 10442 10456 10465
subst 10441 10442 9797 10447 10466
* 127 4136
* 389 10423
= 10469 4136
refl 10468
law 10471
subst 10470 4136 3448 10432 10472
* 9813 1
* 389 10429
= 10474 10475
spec 10461 389 10462
spec 10476 1 10477
subst 10438 10468 10439 10473 10478
subst 10438 10439 9797 10467 10479
refl 10421
law 10481
subst 10437 10420 9797 10480 10482
subst 10425 10426 9925 10435 10483
* 9921 1
+ 10474 10429
= 10485 10486
* 10080 1
* 9851 1
+ 10489 59
= 10488 10490
all 10491
spec 80 9796 1831
spec 10492 389 10493
spec 10487 1 10494
subst 10419 10421 9925 10484 10495
refl 10416
law 10497
subst 10418 10411 9925 10496 10498
+ 1 10413
= 10414 10500
refl 10412
law 10502
subst 10501 55 1 2082 10503
subst 10415 10416 9926 10499 10504
* 9922 1
+ 55 10485
= 10506 10507
spec 2437 9917 2438
spec 10508 1 10509
subst 10410 10412 9926 10505 10510
= 9788 64
subst 10512 7998 9918 10155 9791
subst 10407 10408 9926 10511 10513
refl 10404
law 10515
subst 10406 8581 9926 10514 10516
+ 1 9788
= 9794 10518
= 9785 1
= 9785 2445
= 9784 1
= 9784 70
refl 9778
law 10524
subst 10523 7998 9918 10155 10525
subst 10522 9952 9808 9997 10526
refl 9779
law 10528
subst 10521 9778 9808 10527 10529
subst 10520 9836 9801 9873 10530
+ 9779 8581
refl 10532
law 10533
subst 10519 9779 9801 10531 10534
subst 9795 10404 10171 10517 10535
subst 9795 10171 9804 10403 10536
subst 9795 9804 9772 10170 10537
subst 9787 8581 17 9793 10538
subst 9777 9779 260 9783 10539
mp 9773 9774 10540
intro 10541
mp 9770 1831 10542
intro 10543
gen 10544
mp 9764 1831 10545
intro 10546
dne 10547
mp 9761 1831 10548
intro 10549
gen 10550
mp 630 9756 10551
intro 10552
dne 10553
mp 644 9750 10554
intro 10555
intro 10556
intro 10557
gen 10558
gen 10559
gen 10560
gen 10561
gen 10562
mp 654 9743 10563
intro 10564
+ 4625 17
* 308 10566
+ 112 10567
= 10568 1
* 1 1393
* 17 112
* 1 10571
* 112 112
* 17 10573
* 1 10574
+ 17 10571
+ 5 10576
+ 10575 10577
+ 10572 10578
+ 10570 10579
+ 64 10580
* 5 10566
+ 10582 112
* 10583 306
+ 10584 17
= 1 10585
= 10585 1
+ 10575 10576
+ 10572 10588
+ 10570 10589
+ 64 10590
+ 10591 5
* 5 17
* 5 2261
* 112 127
* 5 10595
* 127 127
* 112 10597
* 5 10598
+ 112 10595
+ 10599 10600
+ 10596 10601
+ 10594 10602
+ 10593 10603
+ 10604 17
= 10605 1
+ 10590 5
+ 64 10607
+ 10603 17
+ 10593 10609
+ 10593 1
= 10610 10611
= 10609 1
+ 10589 5
+ 10570 10614
+ 10602 17
+ 10594 10616
+ 10594 1
= 10617 10618
= 10616 1
+ 10588 5
+ 10572 10621
+ 10601 17
+ 10596 10623
+ 10596 1
= 10624 10625
= 10623 1
+ 10576 5
+ 10575 10628
+ 10600 17
+ 10599 10630
+ 10599 1
= 10631 10632
= 10630 1
+ 5 10571
+ 17 10635
+ 112 25
+ 17 113
= 10637 10638
spec 5031 5 5032
spec 10639 10571 10640
+ 10571 5
+ 17 10642
+ 10595 17
+ 112 10644
= 10645 113
+ 10595 1
+ 1 10595
= 10647 10648
spec 15 10571 1831
spec 10649 5 10650
refl 10643
law 10652
subst 10646 10642 10635 10651 10653
+ 10600 1
+ 112 10647
= 10655 10656
spec 5049 10571 5050
spec 10657 5 10658
subst 10634 10643 10636 10654 10659
subst 10634 10636 10577 10641 10660
refl 10629
law 10662
subst 10633 10628 10577 10661 10663
+ 10601 1
+ 10599 10655
= 10665 10666
* 389 389
* 127 10668
* 17 10669
+ 10670 5
+ 10671 1
+ 10670 8
= 10672 10673
all 10674
spec 23 10575 1831
spec 10675 10576 10676
spec 10667 5 10677
subst 10627 10629 10578 10664 10678
refl 10622
law 10680
subst 10626 10621 10578 10679 10681
+ 10602 1
+ 10596 10665
= 10683 10684
* 17 9796
+ 10686 5
+ 10687 1
+ 10686 8
= 10688 10689
all 10690
spec 23 10572 1831
spec 10691 10588 10692
spec 10685 5 10693
subst 10620 10622 10579 10682 10694
refl 10615
law 10696
subst 10619 10614 10579 10695 10697
+ 10603 1
+ 10594 10683
= 10699 10700
* 17 935
+ 10702 5
+ 10703 1
+ 10702 8
= 10704 10705
all 10706
spec 23 10570 1831
spec 10707 10589 10708
spec 10701 5 10709
subst 10613 10615 10580 10698 10710
refl 10608
law 10712
subst 10612 10607 10580 10711 10713
+ 10604 1
+ 10593 10699
= 10715 10716
+ 10642 1
+ 10571 8
= 10718 10719
all 10720
spec 23 64 1831
spec 10721 10590 10722
spec 10717 5 10723
subst 10606 10608 10581 10714 10724
= 10585 42
= 10584 1
+ 10572 17
+ 64 10728
* 10729 2409
+ 10596 112
+ 10593 10731
* 10732 2411
= 10733 1
+ 64 10570
+ 10735 10589
+ 10593 10594
+ 10737 1
+ 10593 10618
= 10738 10739
spec 10721 10570 10722
spec 10740 10589 10741
* 64 2409
* 10728 2409
+ 10743 10744
* 10593 2411
* 10731 2411
+ 10746 10747
= 10748 1
+ 10735 10744
+ 10737 10747
= 10751 10738
= 10747 1
+ 10572 10575
+ 10754 10576
+ 10596 10599
+ 10756 1
+ 10596 10632
= 10757 10758
spec 10691 10575 10692
spec 10759 10576 10760
* 10572 2409
* 17 2409
+ 10762 10763
* 10596 2411
* 112 2411
+ 10765 10766
= 10767 1
+ 10754 10763
+ 10756 10766
= 10770 10757
= 10766 1
+ 9965 10571
* 112 51
+ 10774 10595
= 10775 10648
spec 53 17 1831
refl 10773
law 10778
subst 10776 9965 17 10777 10779
* 112 233
+ 10774 435
= 10781 10782
* 127 8
+ 2129 2268
= 10784 10785
all 10786
spec 74 17 1831
spec 10787 51 10788
spec 10783 112 10789
subst 10772 10773 10576 10780 10790
refl 10769
law 10792
subst 10771 10763 10576 10791 10793
+ 1 10766
= 10767 10795
= 10765 1
* 10572 51
* 10572 112
+ 10798 10799
* 10596 51
* 10596 127
+ 10801 10802
= 10803 1
+ 10572 10799
+ 10596 10802
= 10806 10625
= 10802 1
* 10571 112
* 1 10809
* 10595 127
* 5 10811
= 10812 59
* 10595 1
* 112 2268
= 10814 10815
all 4914
spec 86 17 1831
spec 10817 112 10818
spec 10816 112 10819
refl 10810
law 10821
subst 10813 10809 10574 10820 10822
* 10596 1
* 5 10814
= 10824 10825
spec 85 10571 4903
spec 10826 112 10827
subst 10808 10810 10575 10823 10828
refl 10805
law 10830
subst 10807 10799 10575 10829 10831
+ 1 10802
= 10803 10833
spec 53 10572 1831
refl 10800
law 10836
subst 10834 10798 10572 10835 10837
subst 10804 10805 10754 10832 10838
* 10596 233
+ 10801 10824
= 10840 10841
* 10686 8
* 10686 5
* 10686 1
+ 10844 10845
= 10843 10846
all 10847
spec 74 10572 1831
spec 10848 51 10849
spec 10842 112 10850
subst 10797 10800 10754 10839 10851
refl 10764
law 10853
subst 10796 10762 10754 10852 10854
subst 10768 10769 10755 10794 10855
* 10731 1
+ 10824 435
= 10857 10858
* 10687 1
+ 10845 59
= 10860 10861
all 10862
spec 80 10572 1831
spec 10863 17 10864
spec 10859 2409 10865
subst 10753 10764 10755 10856 10866
subst 10753 10755 10589 10761 10867
refl 10750
law 10869
subst 10752 10744 10589 10868 10870
+ 1 10747
= 10748 10872
= 10746 1
* 64 51
* 64 112
+ 10875 10876
* 10593 51
* 10593 127
+ 10878 10879
= 10880 1
+ 64 10876
+ 10593 10879
= 10883 10611
* 10593 1
* 5 70
= 10885 10886
spec 85 5 4903
spec 10887 112 10888
refl 10882
law 10890
subst 10884 10876 10570 10889 10891
+ 1 10879
= 10880 10893
spec 53 64 1831
refl 10877
law 10896
subst 10894 10875 64 10895 10897
subst 10881 10882 10735 10892 10898
* 10593 233
+ 10878 10885
= 10900 10901
* 10571 8
* 10571 5
* 10571 1
+ 10904 10905
= 10903 10906
all 10907
spec 74 64 1831
spec 10908 51 10909
spec 10902 112 10910
subst 10874 10877 10735 10899 10911
refl 10745
law 10913
subst 10873 10743 10735 10912 10914
subst 10749 10750 10736 10871 10915
* 10732 1
+ 10885 10857
= 10917 10918
* 10642 1
+ 10905 59
= 10920 10921
all 10922
spec 80 64 1831
spec 10923 10728 10924
spec 10919 2409 10925
subst 10734 10745 10736 10916 10926
subst 10734 10736 10591 10742 10927
* 10729 304
* 10732 306
= 10930 10917
refl 10929
law 10932
subst 10931 304 2409 2468 10933
* 1 306
= 10584 10935
= 10583 1
+ 64 10572
+ 10938 17
+ 10593 10596
+ 10940 1
+ 10593 10625
= 10941 10942
spec 10721 10572 10722
spec 10943 17 10944
= 10583 4997
= 10582 1
* 1 10635
* 5 25
+ 10593 59
= 10949 10950
spec 73 5 10015
spec 10951 10571 10952
= 10582 59
= 10566 1
= 10566 42
spec 2270 17 2271
refl 610
law 10958
subst 10956 518 10571 10957 10959
subst 10955 10642 10635 10651 10960
refl 613
law 10962
subst 10954 610 10635 10961 10963
subst 10947 10948 10938 10953 10964
refl 614
law 10966
subst 10946 613 10938 10965 10967
subst 10937 10939 10729 10945 10968
refl 615
law 10970
subst 10936 614 10729 10969 10971
subst 10727 10929 10730 10934 10972
subst 10727 10730 10591 10928 10973
refl 616
law 10975
subst 10726 615 10591 10974 10976
subst 10587 10592 10581 10725 10977
subst 10586 616 10581 10978 10976
+ 10575 10635
+ 10572 10980
+ 10570 10981
+ 64 10982
+ 17 10983
+ 17 10595
+ 10599 10985
+ 10596 10986
+ 10594 10987
+ 10593 10988
+ 112 10989
= 10990 1
+ 17 10982
+ 64 10992
+ 112 10988
+ 10593 10994
= 10995 10611
= 10994 1
+ 17 10981
+ 10570 10998
+ 112 10987
+ 10594 11000
= 11001 10618
= 11000 1
+ 17 10980
+ 10572 11004
+ 112 10986
+ 10596 11006
= 11007 10625
= 11006 1
+ 10575 10636
+ 112 10985
+ 10599 11011
= 11012 10632
refl 11010
law 11014
subst 11013 10636 10577 10641 11015
+ 112 10632
+ 10599 113
= 11017 11018
spec 5031 10575 5032
spec 11019 10635 11020
subst 11009 11010 10578 11016 11021
refl 11005
law 11023
subst 11008 11004 10578 11022 11024
+ 112 10625
+ 10596 113
= 11026 11027
spec 5031 10572 5032
spec 11028 10980 11029
subst 11003 11005 10579 11025 11030
refl 10999
law 11032
subst 11002 10998 10579 11031 11033
+ 112 10618
+ 10594 113
= 11035 11036
spec 5031 10570 5032
spec 11037 10981 11038
subst 10997 10999 10580 11034 11039
refl 10993
law 11041
subst 10996 10992 10580 11040 11042
+ 112 10611
+ 10593 113
= 11044 11045
spec 5031 64 5032
spec 11046 10982 11047
subst 10991 10993 10581 11043 11048
= 10568 113
= 10567 1
+ 1 1080
+ 51 11052
* 11053 10635
+ 5 338
+ 51 11055
* 11056 10985
= 11057 1
+ 10570 10754
+ 64 11059
+ 10635 11060
+ 10594 10756
+ 10593 11062
+ 10985 11063
= 11064 1
+ 10575 10571
+ 10572 11066
+ 10570 11067
+ 64 11068
+ 5 11069
+ 10599 10595
+ 10596 11071
+ 10594 11072
+ 10593 11073
+ 17 11074
= 11075 1
+ 5 11068
+ 64 11077
+ 17 11073
+ 10593 11079
= 11080 10611
= 11079 1
+ 5 11067
+ 10570 11083
+ 17 11072
+ 10594 11085
= 11086 10618
= 11085 1
+ 5 11066
+ 10572 11089
+ 17 11071
+ 10596 11091
= 11092 10625
+ 17 10632
+ 10599 25
= 11094 11095
spec 10202 10575 10203
spec 11096 10571 11097
refl 11090
law 11099
subst 11093 11089 10980 11098 11100
+ 17 10625
+ 10596 25
= 11102 11103
spec 10202 10572 10203
spec 11104 11066 11105
subst 11088 11090 10981 11101 11106
refl 11084
law 11108
subst 11087 11083 10981 11107 11109
+ 17 10618
+ 10594 25
= 11111 11112
spec 10202 10570 10203
spec 11113 11067 11114
subst 11082 11084 10982 11110 11115
refl 11078
law 11117
subst 11081 11077 10982 11116 11118
+ 17 10611
+ 10593 25
= 11120 11121
spec 10202 64 10203
spec 11122 11068 11123
subst 11076 11078 10983 11119 11124
+ 10571 11060
+ 5 11126
+ 10595 11063
+ 17 11128
= 11129 25
= 11128 1
+ 10571 11059
+ 64 11132
+ 10595 11062
+ 10593 11134
= 11135 10611
= 11134 1
+ 10571 10754
+ 10570 11138
+ 10595 10756
+ 10594 11140
= 11141 10618
= 11140 1
+ 10571 10575
+ 10572 11144
+ 10595 10599
+ 10596 11146
= 11147 10625
spec 10649 10575 10650
refl 11145
law 11150
subst 11148 11144 11066 11149 11151
+ 10595 10625
+ 10596 10647
= 11153 11154
+ 9796 8
+ 9796 1
+ 5 11157
= 11156 11158
all 11159
spec 34 10571 1831
spec 11160 10572 11161
spec 11155 10575 11162
subst 11143 11145 11067 11152 11163
refl 11139
law 11165
subst 11142 11138 11067 11164 11166
+ 10595 10618
+ 10594 10647
= 11168 11169
spec 11160 10570 11161
spec 11170 10754 11171
subst 11137 11139 11068 11167 11172
refl 11133
law 11174
subst 11136 11132 11068 11173 11175
+ 10595 10611
+ 10593 10647
= 11177 11178
spec 11160 64 11161
spec 11179 11059 11180
subst 11131 11133 11069 11176 11181
refl 11127
law 11183
subst 11130 11126 11069 11182 11184
+ 10985 1
+ 17 10647
= 11186 11187
spec 9869 10571 9870
spec 11188 11060 11189
subst 11065 11127 11070 11185 11190
subst 11065 11070 10983 11125 11191
* 51 10635
* 11052 10635
+ 11193 11194
* 51 10985
* 11055 10985
+ 11196 11197
= 11198 1
+ 10635 11194
+ 10985 11197
= 11201 11186
= 11197 1
+ 10570 10575
+ 10938 11204
+ 10594 10599
+ 10940 11206
= 11207 1
+ 10572 11204
+ 64 11209
+ 10596 11206
+ 10593 11211
= 11212 10611
+ 10596 10618
+ 10594 10625
= 11214 11215
+ 10686 1
+ 5 11217
= 10689 11218
all 11219
spec 34 10572 1831
spec 11220 10570 11221
spec 11216 10575 11222
refl 11210
law 11224
subst 11213 11209 11059 11223 11225
spec 10943 11204 10944
subst 11208 11210 11060 11226 11227
* 1080 10635
+ 10948 11229
* 5 10985
* 338 10985
+ 11231 11232
= 11233 1
+ 10938 11229
+ 10940 11232
= 11236 10941
= 11232 1
* 1080 5
* 1080 10571
+ 11239 11240
* 338 17
* 338 10595
+ 11242 11243
= 11244 1
+ 10570 11240
+ 10594 11243
= 11247 10618
= 11243 1
* 112 10571
* 1 11250
* 127 10595
* 5 11252
= 11253 59
= 11252 1
* 518 112
* 4625 127
= 11257 2269
refl 11256
law 11259
subst 11258 518 10571 10957 11260
= 1 11257
* 4625 1
* 127 435
= 11263 11264
spec 4918 17 4919
spec 11265 112 11266
subst 11262 11256 11250 11267 11260
subst 11255 11256 10809 11261 11268
subst 11255 10809 10574 10820 11269
refl 11251
law 11271
subst 11254 11250 10574 11270 11272
spec 4902 10571 4904
subst 11249 11251 10575 11273 11274
refl 11246
law 11276
subst 11248 11240 10575 11275 11277
+ 1 11243
= 11244 11279
= 11242 1
* 1 148
* 5 146
= 11283 59
refl 11282
law 11285
subst 11284 148 1393 2272 11286
spec 4902 5 4904
subst 11281 11282 10570 11287 11288
refl 11241
law 11290
subst 11280 11239 10570 11289 11291
subst 11245 11246 11204 11278 11292
* 338 25
+ 11242 4900
= 11294 11295
* 17 389
* 11297 8
* 11297 5
* 11297 1
+ 11299 11300
= 11298 11301
all 11302
spec 74 1080 1831
spec 11303 5 11304
spec 11296 10571 11305
subst 11238 11241 11204 11293 11306
refl 11235
law 11308
subst 11237 11229 11204 11307 11309
+ 1 11232
= 11233 11311
refl 11230
law 11313
subst 11312 10948 10938 10953 11314
subst 11234 11235 11205 11310 11315
* 11055 1
+ 59 4900
= 11317 11318
spec 79 1080 10041
spec 11319 10635 11320
subst 11203 11230 11205 11316 11321
subst 11203 11205 11060 11228 11322
refl 11200
law 11324
subst 11202 11194 11060 11323 11325
+ 1 11197
= 11198 11327
= 11196 1
* 51 10571
+ 245 11330
* 51 10595
+ 2027 11332
= 11333 1
+ 5 11330
+ 17 11332
= 11336 25
spec 56 10571 1831
refl 11335
law 11339
subst 11337 11330 10571 11338 11340
+ 1 11332
= 11333 11342
refl 11331
law 11344
subst 11343 245 5 2425 11345
subst 11334 11335 10635 11341 11346
* 51 25
+ 2027 55
= 11348 11349
* 51 8
+ 245 55
= 11351 11352
all 11353
spec 74 51 1831
spec 11354 5 11355
spec 11350 10571 11356
subst 11329 11331 10635 11347 11357
refl 11195
law 11359
subst 11328 11193 10635 11358 11360
subst 11199 11200 11061 11326 11361
* 11056 1
+ 55 11317
= 11363 11364
spec 2437 11052 2438
spec 11365 10635 11366
subst 11058 11195 11061 11362 11367
subst 11058 11061 10983 11192 11368
* 11053 610
* 11056 10566
= 11371 11363
refl 11370
law 11373
subst 11372 610 10635 10961 11374
* 1 10566
= 10567 11376
= 308 1
+ 11052 51
+ 11055 51
= 11380 1
+ 51 1080
+ 1 11382
+ 5 233
+ 51 8
= 11384 11385
spec 34 1 1831
spec 33 51 11387
spec 11386 1080 11388
+ 1080 51
+ 1 11390
+ 338 51
+ 5 11392
= 11393 8
+ 338 1
+ 1 338
= 11395 11396
spec 15 1080 1831
spec 11397 51 11398
refl 11391
law 11400
subst 11394 11390 11382 11399 11401
+ 11055 1
+ 5 11395
= 11403 11404
spec 22 1080 9911
spec 11405 51 11406
subst 11381 11391 11383 11402 11407
subst 11381 11383 11053 11389 11408
s 11052
= 1 11380
+ 11052 0
s 11412
+ 11055 0
s 11414
= 11415 193
add0 11052
law 11417
refl 11413
law 11419
subst 11416 11412 11052 11418 11420
addS 11052 0
law 11422
subst 11381 11413 11410 11421 11423
refl 11379
law 11425
subst 11411 11379 11410 11424 11426
= 308 193
= 307 1
* 2409 1
* 2411 5
= 11431 1
+ 55 435
+ 245 2129
= 11434 1
+ 1 435
+ 5 2129
= 11437 8
refl 11436
law 11439
subst 11438 435 1080 4907 11440
+ 1 2129
= 11434 11442
refl 11433
law 11444
subst 11443 55 1 2082 11445
subst 11435 11436 11052 11441 11446
spec 2432 1 2439
subst 11432 11433 11052 11447 11448
= 307 64
refl 473
law 11451
subst 11450 304 2409 2468 11452
subst 11429 11430 11052 11449 11453
refl 609
law 11455
subst 11428 473 11052 11454 11456
subst 11378 11410 11379 11427 11457
subst 11378 11379 11053 11409 11458
refl 611
law 11460
subst 11377 609 11053 11459 11461
subst 11051 11370 11054 11375 11462
subst 11051 11054 10983 11369 11463
refl 612
law 11465
subst 11050 611 10983 11464 11466
subst 10569 10984 10581 11049 11467
subst 10569 10581 616 10979 11468
gen 11469
gen 11470
gen 11471
gen 11472
mp 621 10565 11473
intro 11474
imp 588 9316
all 11476
imp 11477 89
all 11478
imp 11479 89
imp 204 11480
all 11481
spec 11481 1 1831
mp 92 11483 2016
intro 11484
imp 472 9316
all 11486
imp 11487 89
all 11488
imp 11489 89
imp 219 11490
imp 11481 11491
all 11492
= 7 0
imp 11494 89
all 11495
imp 11496 89
imp 11497 599
all 11498
imp 11499 89
all 11500
imp 11501 89
imp 97 11502
ind 11481
* 6 112
s 11505
* 11506 1
* 266 0
s 11508
= 11507 11509
imp 11510 89
all 11511
imp 11512 89
imp 11497 11513
all 11514
spec 11500 0 1831
spec 181 1 1831
imp 97 186
imp 388 11518
spec 2047 0 2049
spec 11519 1 11520
mp 11497 11521 1831
spec 97 1 1831
mp 97 11522 11523
mp 180 11517 11524
intro 11525
dne 11526
intro 11527
gen 11528
mp 11515 11516 11529
intro 11530
intro 11531
mp 11503 11504 11532
spec 8540 5 8541
mp 102 11534 8543
mp 219 11535 1831
mp 204 1831 11536
= 7 306
imp 11538 89
all 11539
imp 11540 89
* 8029 17
s 11542
= 9326 11543
imp 11544 89
all 11545
imp 11546 89
imp 11541 11547
all 11548
imp 11549 89
all 11550
imp 11551 89
* 549 5
= 11553 9538
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
all 11558
= 113 112
imp 11560 89
all 11561
imp 11562 89
* 678 5
= 11564 9549
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 9307 11571
imp 9477 11572
imp 8027 11573
imp 1263 11574
imp 2731 8073
imp 369 11576
all 11577
* 825 5
s 9574
= 11579 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 219 11587
imp 8150 11588
imp 11578 11589
imp 2765 11590
all 11591
= 59 280
imp 11593 89
all 11594
imp 11595 89
imp 533 11596
imp 369 11597
all 11598
* 857 5
* 7289 1
s 11601
= 11600 11602
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 219 11609
imp 544 11610
imp 11599 11611
imp 2825 11612
all 11613
all 11614
spec 565 112 1831
spec 11615 17 11616
spec 11592 17 11617
spec 11575 5 11618
mp 529 11619 1831
mp 540 11620 1831
spec 92 17 1831
mp 11563 11621 11622
mp 879 11623 1831
= 7 723
imp 11625 89
all 11626
imp 11627 89
* 9679 17
s 11629
= 9711 11630
imp 11631 89
all 11632
imp 11633 89
imp 11628 11634
all 11635
imp 11636 89
all 11637
imp 11638 89
= 7 927
imp 11640 89
all 11641
imp 11642 89
* 8290 1
* 8321 17
s 11645
= 11644 11646
imp 11647 89
all 11648
imp 11649 89
imp 11643 11650
all 11651
imp 11652 89
all 11653
imp 11654 89
* 127 11630
+ 11656 17
* 9679 11657
s 11658
= 9711 11659
imp 11660 89
all 11661
imp 11662 89
imp 11628 11663
all 11664
* 17 9538
+ 11666 1
spec 11653 11667 1831
* 857 1
= 11669 5
imp 11670 89
all 11671
imp 11672 89
s 9788
* 9375 11674
* 112 11674
+ 11676 5
* 8029 11677
s 11678
= 1 11659
* 9679 1
s 11681
* 127 11682
+ 11683 1
* 9679 11684
s 11685
* 9681 11682
= 11686 11687
* 8321 1
s 11689
* 5 11690
+ 11691 1
* 8321 11692
s 11693
* 8321 5
s 11695
* 11696 11690
= 11694 11697
all 11698
spec 576 8029 1831
spec 11699 112 11700
spec 11688 5 11701
refl 11679
law 11703
subst 11680 11679 11675 11702 11704
= 1 127
imp 11706 89
* 9681 11630
= 9711 11708
imp 11709 89
all 11710
imp 11711 89
* 8321 389
s 11713
= 11669 11714
imp 11715 89
all 11716
imp 11717 89
* 11714 5
= 11669 11719
imp 11720 89
all 11721
imp 11722 89
imp 11718 11723
= 9631 17
imp 11725 89
all 11726
imp 11727 89
= 9631 69
imp 11729 89
all 11730
imp 11731 89
imp 11728 11732
all 11733
* 193 260
s 11735
spec 446 11736 1831
spec 11734 9375 11737
spec 11724 11674 11738
= 11644 11714
imp 11740 89
all 11741
imp 11742 89
imp 9708 11743
spec 11744 1 1831
spec 210 1 1831
spec 209 127 11746
spec 449 1 1831
spec 448 127 11748
mp 11628 11749 1831
mp 1333 11747 11750
mp 11707 11751 1831
mp 3205 11745 11752
mp 9715 11739 11753
mp 11712 1831 11754
intro 11755
* 8321 112
s 11757
* 11714 11758
= 11644 11759
imp 11760 89
all 11761
imp 11762 89
subst 3213 1 127 1831 3275
* 927 280
s 11765
* 11766 1
= 11767 5
imp 11768 89
all 11769
imp 11770 89
* 11674 9375
= 1 11708
* 9681 1
* 1 9681
= 11774 11775
spec 66 9375 1831
spec 11776 11674 11777
refl 11675
law 11779
subst 11773 11675 11772 11778 11780
* 7259 1
= 11782 11630
imp 11783 89
all 11784
imp 11785 89
= 11767 11758
imp 11787 89
all 11788
imp 11789 89
* 11758 5
= 11767 11791
imp 11792 89
all 11793
imp 11794 89
imp 11790 11795
* 1846 862
s 11797
* 11798 1
= 11799 17
imp 11800 89
all 11801
imp 11802 89
= 11799 69
imp 11804 89
all 11805
imp 11806 89
imp 11803 11807
all 11808
spec 446 7230 1831
spec 11809 11674 11810
spec 11796 9375 11811
* 7230 17
= 11813 11674
spec 11784 17 1831
mp 11814 11815 1831
intro 11816
mp 11786 11812 11817
subst 11771 11772 11675 11781 11818
subst 11763 127 1 11764 11819
mp 11712 1831 11820
intro 11821
mp 11707 11756 11822
intro 11823
dne 11824
subst 11673 11675 11679 11705 11825
intro 11826
gen 11827
mp 11665 11668 11828
intro 11829
mp 11655 1831 11830
intro 11831
gen 11832
mp 11556 1831 11833
intro 11834
dne 11835
mp 11639 1831 11836
intro 11837
gen 11838
mp 11559 11624 11839
intro 11840
dne 11841
mp 11552 1831 11842
intro 11843
gen 11844
mp 11479 11537 11845
intro 11846
dne 11847
intro 11848
intro 11849
gen 11850
mp 11493 11533 11851
mp 11482 11485 11852
intro 11853
intro 11854
gen 11855
gen 11856
mp 608 11475 11857
intro 11858
* 17 2223
+ 11860 5
* 112 11861
s 11862
= 11863 1
* 17 17
* 5 11865
* 1 11866
+ 2040 10593
+ 11867 11868
+ 51 11869
s 518
* 11871 2223
= 1 11872
= 11872 1
+ 51 10593
+ 51 2040
* 11875 11876
+ 51 10571
* 11878 2257
= 11879 1
+ 11867 10593
+ 11876 11881
* 5 10574
+ 11883 10571
+ 2257 11884
= 11885 1
+ 2040 11881
+ 51 11887
+ 1393 11884
+ 51 11889
= 11890 233
+ 11883 1
+ 1393 11892
+ 1393 1
+ 11883 11894
= 11893 11895
+ 2261 8
+ 5 2262
= 11897 11898
all 11899
spec 34 2040 1831
spec 11900 11867 11901
spec 11896 10593 11902
refl 11888
law 11904
subst 11891 11887 11869 11903 11905
+ 2257 1
+ 51 11894
= 11907 11908
+ 2433 1
= 11910 11385
all 11911
spec 23 51 1831
spec 11912 2040 11913
spec 11909 11881 11914
subst 11886 11888 11870 11906 11915
* 51 11876
* 10593 11876
+ 11917 11918
* 51 2257
* 10571 2257
+ 11920 11921
= 11922 1
+ 11876 11918
+ 2257 11921
= 11925 11907
= 11921 1
+ 10593 11867
+ 10571 1
+ 1 10571
= 11929 11930
spec 15 10593 1831
spec 11931 11867 11932
* 10593 2040
+ 10878 11934
* 10571 51
* 10571 1393
+ 11936 11937
= 11938 1
+ 10593 11934
+ 10571 11937
= 11941 11929
= 11937 1
* 1 11865
* 5 11944
* 5 10573
* 17 11946
= 11947 1
* 64 11865
spec 10887 11865 10888
* 59 11865
* 69 10573
* 1 10573
= 11952 11953
spec 66 5 1831
spec 2163 1 11955
refl 11951
law 11957
subst 11954 59 64 11956 11958
= 1 11952
* 148 1
* 112 59
= 11961 11962
all 11963
spec 86 5 1831
spec 11964 1 11965
spec 84 11865 11966
subst 11960 11951 11945 11967 11958
subst 11948 11951 11949 11959 11968
subst 11948 11949 11867 11950 11969
* 17 2040
* 5 11971
* 112 1393
* 17 11973
= 11974 70
= 11973 1
* 2040 17
* 1393 1
* 5 435
= 11978 11979
spec 85 17 4903
spec 11980 17 11981
* 70 17
* 148 112
= 11984 1080
refl 11983
law 11986
subst 11985 70 2040 2170 11987
= 1 11984
spec 10817 1 10818
spec 11963 17 11990
subst 11989 11983 11971 11991 11987
subst 11976 11983 11977 11988 11992
subst 11976 11977 11944 11982 11993
refl 11972
law 11995
subst 11975 11971 11944 11994 11996
* 17 435
= 10905 11998
spec 11964 17 11965
spec 11999 2040 12000
subst 11943 11972 11945 11997 12001
subst 11943 11945 11867 11970 12002
refl 11940
law 12004
subst 11942 11934 11867 12003 12005
+ 1 11937
= 11938 12007
spec 53 10593 1831
refl 11935
law 12010
subst 12008 10878 10593 12009 12011
subst 11939 11940 11928 12006 12012
* 10571 233
+ 11936 10905
= 12014 12015
* 10595 8
* 10595 5
+ 12018 10814
= 12017 12019
all 12020
spec 74 10593 1831
spec 12021 51 12022
spec 12016 2040 12023
subst 11927 11935 11928 12013 12024
subst 11927 11928 11881 11933 12025
refl 11924
law 12027
subst 11926 11918 11881 12026 12028
+ 1 11921
= 11922 12030
= 11920 1
* 51 51
* 51 2040
+ 12033 12034
* 51 1393
+ 12033 12036
= 12037 1
+ 51 12034
+ 51 12036
= 12040 233
spec 56 2040 1831
refl 12039
law 12043
subst 12041 12034 2040 12042 12044
+ 1 12036
= 12037 12046
spec 56 51 1831
refl 12035
law 12049
subst 12047 12033 51 12048 12050
subst 12038 12039 11876 12045 12051
* 51 233
+ 12033 55
= 12053 12054
spec 11354 51 11355
spec 12055 2040 12056
subst 12032 12035 11876 12052 12057
refl 11919
law 12059
subst 12031 11917 11876 12058 12060
subst 11923 11924 11882 12029 12061
* 11878 1
+ 55 10905
= 12063 12064
spec 2437 10593 2438
spec 12065 11876 12066
subst 11880 11919 11882 12062 12067
subst 11880 11882 11870 11916 12068
* 11875 567
* 11878 2223
= 12071 12063
= 2223 1
+ 2040 51
+ 1 1393
= 11894 12075
spec 15 2040 1831
spec 12076 51 12077
s 2040
= 1 2260
= 2260 1
+ 2040 0
s 12082
= 2283 193
add0 2040
law 12085
refl 12083
law 12087
subst 12084 12082 2040 12086 12088
addS 2040 0
law 12090
subst 12081 12083 12079 12089 12091
refl 12074
law 12093
subst 12080 12074 12079 12092 12094
= 2223 193
refl 567
law 12097
subst 12096 70 2040 2170 12098
subst 12073 12079 12074 12095 12099
subst 12073 12074 11876 12078 12100
refl 12070
law 12102
subst 12072 567 11876 12101 12103
* 1 2223
= 11872 12105
= 11871 1
+ 10593 51
spec 11931 51 11932
s 10593
+ 10571 51
= 1 12111
= 12111 1
+ 10593 0
s 12114
+ 10571 0
s 12116
= 12117 193
add0 10593
law 12119
refl 12115
law 12121
subst 12118 12114 10593 12120 12122
addS 10593 0
law 12124
subst 12113 12115 12110 12123 12125
refl 12108
law 12127
subst 12112 12108 12110 12126 12128
= 11871 193
spec 2168 5 2169
refl 572
law 12132
subst 12130 69 10593 12131 12133
subst 12107 12110 12108 12129 12134
subst 12107 12108 11875 12109 12135
refl 573
law 12137
subst 12106 572 11875 12136 12138
subst 11874 12070 11877 12104 12139
subst 11874 11877 11870 12069 12140
subst 11873 573 11870 12141 12138
+ 11869 51
+ 1393 10571
+ 11883 12144
+ 12145 51
= 12146 1
+ 51 11868
+ 11867 12148
+ 11883 233
+ 51 11892
= 12150 12151
* 17 10598
+ 12153 8
+ 12153 1
+ 5 12155
= 12154 12156
all 12157
spec 34 11867 1831
spec 12158 51 12159
spec 12152 11868 12160
+ 11868 51
+ 11867 12162
+ 12144 51
+ 11883 12164
= 12165 11892
= 12164 1
+ 2040 11875
+ 1393 233
= 12169 11908
spec 11900 51 11901
spec 12170 10593 12171
+ 2040 12108
+ 1393 12111
= 12174 11894
refl 12173
law 12176
subst 12175 12108 11875 12109 12177
+ 12144 1
+ 1393 11929
= 12179 12180
+ 2261 5
+ 12182 1
= 12183 11897
all 12184
spec 23 2040 1831
spec 12185 10593 12186
spec 12181 51 12187
subst 12167 12173 12168 12178 12188
subst 12167 12168 12148 12172 12189
refl 12163
law 12191
subst 12166 12162 12148 12190 12192
+ 12145 1
+ 11883 12179
= 12194 12195
+ 12153 5
+ 12197 1
= 12198 12154
all 12199
spec 23 11867 1831
spec 12200 11868 12201
spec 12196 51 12202
subst 12147 12163 12149 12193 12203
subst 12147 12149 11870 12161 12204
s 11869
= 1 12146
+ 11869 0
s 12208
+ 12145 0
s 12210
= 12211 193
add0 11869
law 12213
refl 12209
law 12215
subst 12212 12208 11869 12214 12216
addS 11869 0
law 12218
subst 12147 12209 12206 12217 12219
refl 12143
law 12221
subst 12207 12143 12206 12220 12222
= 11863 193
= 11862 1
* 1 10593
+ 12226 5
+ 1 12227
* 17 12228
* 5 10571
+ 12230 17
+ 5 12231
* 112 12232
= 12233 1
* 17 12227
+ 70 12235
* 112 12231
+ 148 12237
= 12238 1
+ 2040 12235
+ 1393 12237
= 12241 11894
= 12237 1
* 17 12226
+ 12244 69
* 112 12230
+ 12246 518
= 12247 1
+ 11867 69
+ 11883 518
= 12250 11892
refl 12249
law 12252
subst 12251 69 10593 12131 12253
+ 1 518
= 12247 12255
= 12246 1
* 17 10593
* 1 12258
* 5 11250
= 12260 59
= 11250 1
* 10593 17
spec 11999 17 12000
* 69 17
= 11256 1080
refl 12265
law 12267
subst 12266 69 10593 12131 12268
= 1 11256
* 518 1
* 112 70
= 12271 12272
spec 10817 5 10818
spec 12273 17 12274
subst 12270 12265 12258 12275 12268
subst 12262 12265 12263 12269 12276
subst 12262 12263 11866 12264 12277
refl 12259
law 12279
subst 12261 12258 11866 12278 12280
* 2040 10593
spec 11980 10593 11981
* 70 10593
* 148 10571
= 12285 10572
refl 12284
law 12287
subst 12286 70 2040 2170 12288
= 1 12285
spec 11963 10593 11990
subst 12290 12284 12244 12291 12288
subst 12257 12284 12282 12289 12292
subst 12257 12282 12259 12283 12293
subst 12257 12259 11867 12281 12294
refl 12245
law 12296
subst 12256 12244 11867 12295 12297
subst 12248 12249 11881 12254 12298
+ 12230 1
* 112 12300
+ 12246 435
= 12301 12302
spec 10787 12226 10788
spec 12303 5 12304
subst 12243 12245 11881 12299 12305
refl 12240
law 12307
subst 12242 12235 11881 12306 12308
+ 1 12237
= 12238 12310
refl 12236
law 12312
subst 12311 70 2040 2170 12313
subst 12239 12240 11887 12309 12314
spec 10787 1 10788
spec 9978 12227 12316
subst 12234 12236 11887 12315 12317
subst 12234 11887 11869 11903 12318
= 11862 435
= 11861 1
+ 12227 1
+ 12231 5
= 12323 1
+ 12226 13
+ 12230 8
+ 5 12300
= 12326 12327
* 17 10595
+ 12329 8
+ 12329 1
+ 5 12331
= 12330 12332
all 12333
spec 34 12226 1831
spec 12334 1 12335
spec 12328 5 12336
+ 12226 8
+ 12230 18
= 12339 12300
refl 12338
law 12341
subst 12340 8 13 10160 12342
+ 12231 1
+ 12230 25
= 12344 12345
+ 12329 5
+ 12347 1
= 12348 12330
all 12349
spec 23 12226 1831
spec 12350 5 12351
spec 12346 1 12352
subst 12324 12338 12325 12343 12353
subst 12324 12325 12228 12337 12354
= 11861 13
= 11860 1
* 5 11876
* 17 2257
= 12359 1
+ 5 12226
spec 9285 12226 9286
* 5 2040
+ 9962 12363
* 17 1393
+ 9965 12365
= 12366 1
+ 5 12363
+ 17 12365
= 12369 25
= 12365 1
* 64 17
spec 10887 17 10888
* 59 17
* 69 112
= 12375 1080
refl 12374
law 12377
subst 12376 59 64 11956 12378
= 1 12375
spec 84 17 11966
subst 12380 12374 12363 12381 12378
subst 12371 12374 12372 12379 12382
subst 12371 12372 12226 12373 12383
refl 12368
law 12385
subst 12370 12363 12226 12384 12386
+ 1 12365
= 12366 12388
refl 12364
law 12390
subst 12389 9962 5 4718 12391
subst 12367 12368 12361 12387 12392
spec 9994 2040 9995
subst 12360 12364 12361 12393 12394
subst 12360 12361 12227 12362 12395
= 11860 70
refl 568
law 12398
subst 12397 567 11876 12101 12399
subst 12357 12358 12227 12396 12400
refl 569
law 12402
subst 12356 568 12227 12401 12403
subst 12321 12322 12228 12355 12404
refl 570
law 12406
subst 12320 569 12228 12405 12407
subst 12225 12229 11869 12319 12408
refl 571
law 12410
subst 12224 570 11869 12409 12411
subst 11864 12206 12143 12223 12412
subst 11864 12143 11870 12205 12413
subst 11864 11870 573 12142 12414
gen 12415
gen 12416
gen 12417
mp 577 11859 12418
intro 12419
* 6607 5
* 7230 1
s 12422
= 12421 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
= 58 389
imp 12431 89
all 12432
spec 8026 193 1831
spec 425 1 1831
mp 425 12434 12435
= 113 127
imp 12437 89
all 12438
imp 12439 89
imp 794 186
imp 7878 12441
spec 2047 17 2049
spec 12442 112 12443
+ 193 5
= 12445 17
spec 586 5 1831
+ 6 17
= 12448 1
+ 51 13
+ 168 5
= 1 12451
= 12451 1
+ 4969 5
= 12454 1
+ 51 18
= 12456 233
refl 11385
law 12458
subst 12457 8 13 10160 12459
+ 4969 1
+ 51 25
= 12461 12462
spec 11912 5 11913
spec 12463 1 12464
subst 12455 11385 12450 12460 12465
= 12451 13
= 168 1
spec 9285 51 9286
= 1 4996
= 4996 1
= 5003 193
add0 5
law 12473
refl 2068
law 12475
subst 12472 2067 5 12474 12476
addS 5 0
law 12478
subst 12471 2068 6 12477 12479
refl 2062
law 12481
subst 12470 2062 6 12480 12482
subst 12468 2062 2433 12469 12483
refl 7
law 12485
subst 12467 6 2433 12484 12486
subst 12453 11910 12450 12466 12487
subst 12452 7 12450 12488 12486
+ 233 5
spec 11912 1 11913
spec 11911 5 12491
= 12448 42
refl 12445
law 12494
subst 12493 193 233 2089 12495
subst 12449 12490 12450 12492 12496
subst 12449 12450 7 12489 12497
subst 12449 7 17 1831 12498
mp 12446 12447 12499
intro 12500
mp 588 12444 12501
mp 12440 12502 1831
mp 9307 12436 12503
* 8172 5
s 11782
= 12505 12506
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
* 6607 1
* 6606 6606
* 6606 12515
s 12516
= 12514 12517
imp 12518 89
all 12519
= 233 6606
imp 12521 89
all 12522
imp 12523 89
spec 516 545 1831
= 233 307
imp 12526 89
all 12527
imp 12528 89
imp 369 12529
imp 9485 12530
spec 433 168 1831
spec 12531 389 12532
mp 9481 12533 9516
mp 2765 12534 1831
mp 12524 12525 12535
* 723 280
s 12537
* 12538 5
s 11767
= 12539 12540
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
* 306 8171
* 2182 12548
+ 12549 5
* 8172 12550
= 12551 12506
imp 12552 89
all 12553
imp 12554 89
* 304 6606
* 2222 12556
+ 12557 1
spec 12545 12558 1831
* 6607 12558
* 7230 12557
s 12561
= 12560 12562
spec 12553 12557 1831
= 12551 1
* 6607 12557
+ 12566 12514
* 8172 12549
+ 12568 12505
= 12569 1
+ 12566 12517
* 8171 8171
* 8171 12572
s 12573
+ 12568 12574
= 12575 1
* 677 12557
s 12577
+ 12566 12578
* 7168 12549
s 12580
+ 12568 12581
= 12582 1
+ 6607 677
* 12584 12557
s 12585
+ 8172 7168
* 12587 12549
s 12588
* 1 12549
s 12590
= 12589 12591
= 1 7259
= 7259 1
+ 304 168
* 12595 260
s 12596
+ 306 304
* 12598 683
s 12599
= 12600 1
+ 6606 677
s 12602
= 1 12587
+ 8172 1
+ 8171 1
s 12606
= 12605 12607
spec 11 6606 1831
spec 12608 677 12609
refl 12584
law 12611
subst 12604 12584 12603 12610 12612
= 12600 193
* 12598 1
+ 730 473
= 12615 12616
+ 723 5
* 12618 1
+ 8768 59
= 12619 12620
all 12621
spec 80 304 1831
spec 12622 168 12623
spec 12617 260 12624
refl 12597
law 12626
subst 12614 12596 12602 12625 12627
subst 12601 12603 12584 12613 12628
s 4799
= 7259 12630
+ 304 17
s 12632
= 1 12598
addS 304 17
law 12635
refl 12595
law 12637
subst 12634 12595 12633 12636 12638
= 723 193
+ 306 112
= 1 12641
refl 12632
law 12643
subst 12642 12632 127 1831 12644
refl 306
law 12646
subst 12640 127 12632 12645 12647
subst 10131 12633 12595 12639 12648
refl 7230
law 12650
subst 12631 306 12595 12649 12651
subst 12594 12597 12584 12629 12652
subst 12593 7230 12584 12653 12651
refl 12586
law 12655
subst 12592 12584 7230 12654 12656
+ 12566 12577
s 12658
+ 12568 12580
s 12660
= 12661 193
= 1 12588
* 12587 1
* 8172 1
* 7168 1
+ 12665 12666
= 12664 12667
+ 12538 5
* 12669 1
* 12538 1
+ 12671 59
= 12670 12672
all 12673
spec 80 6607 1831
spec 12674 677 12675
spec 12668 12557 12676
refl 12585
law 12678
subst 12663 12585 12658 12677 12679
refl 12659
law 12681
subst 12662 12658 12585 12680 12682
addS 12566 12577
law 12684
subst 12583 12659 12586 12683 12685
subst 12583 12586 12562 12657 12686
+ 12568 193
= 12575 12688
= 1 12580
= 12580 1
* 168 2222
* 260 12556
* 12692 12693
* 683 12548
* 1 12695
= 12696 12573
* 304 2182
= 1 12698
= 12698 1
* 168 5
* 304 12701
* 304 17
* 306 12703
= 12704 730
refl 12702
law 12706
subst 12705 12701 260 1831 12707
+ 12230 1393
+ 10593 12709
+ 5 12710
= 1 12704
= 12704 1
+ 5 10593
* 2409 12714
* 2411 10576
= 12716 1
+ 12714 12709
+ 10576 1
+ 17 11929
= 12719 12720
spec 9869 10593 9870
spec 12721 12709 12722
* 51 12714
* 112 12714
+ 12724 12725
* 51 10576
* 127 10576
+ 12727 12728
= 12729 1
+ 12714 12725
+ 10576 12728
= 12732 12719
= 12728 1
+ 1393 12230
spec 2264 12230 2265
* 112 10593
+ 148 12737
* 127 10571
+ 146 12739
= 12740 1
+ 1393 12737
+ 2261 12739
= 12743 2262
= 12739 1
* 5 518
* 17 4625
= 12747 70
refl 12746
law 12749
subst 12748 518 10571 10957 12750
* 1393 17
* 2261 1
* 17 2268
= 12753 12754
spec 11964 112 11965
spec 12755 17 12756
* 148 17
* 146 112
= 12759 1080
refl 12758
law 12761
subst 12760 148 1393 2272 12762
= 1 12759
* 146 1
* 127 70
= 12765 12766
spec 4918 5 4919
spec 12767 17 12768
subst 12764 12758 12737 12769 12762
subst 12745 12758 12752 12763 12770
subst 12745 12752 12746 12757 12771
subst 12745 12746 12230 12751 12772
refl 12742
law 12774
subst 12744 12737 12230 12773 12775
+ 1 12739
= 12740 12777
refl 12738
law 12779
subst 12778 148 1393 2272 12780
subst 12741 12742 12735 12776 12781
* 127 25
+ 146 2268
= 12783 12784
* 389 8
+ 2137 4136
= 12786 12787
all 12788
spec 74 112 1831
spec 12789 5 12790
spec 12785 10593 12791
subst 12734 12738 12735 12782 12792
subst 12734 12735 12709 12736 12793
refl 12731
law 12795
subst 12733 12725 12709 12794 12796
+ 1 12728
= 12729 12798
= 12727 1
* 51 10593
+ 245 12801
+ 2027 11330
= 12803 1
+ 5 12801
+ 17 11330
= 12806 25
spec 56 10593 1831
refl 12805
law 12809
subst 12807 12801 10593 12808 12810
+ 1 11330
= 12803 12812
refl 12802
law 12814
subst 12813 245 5 2425 12815
subst 12804 12805 12714 12811 12816
spec 11350 10593 11356
subst 12800 12802 12714 12817 12818
refl 12726
law 12820
subst 12799 12724 12714 12819 12821
subst 12730 12731 12718 12797 12822
spec 2432 12714 2439
subst 12717 12726 12718 12823 12824
subst 12717 12718 12711 12723 12825
* 2409 12701
* 2411 12703
= 12828 2430
= 12703 1
* 4969 5
* 2409 17
= 12832 1
+ 245 69
+ 2027 518
= 12835 1
+ 5 69
+ 17 518
= 12838 25
refl 12837
law 12840
subst 12839 69 10593 12131 12841
= 12835 12255
refl 12834
law 12844
subst 12843 245 5 2425 12845
subst 12836 12837 12714 12842 12846
= 11430 11433
spec 2437 17 2438
spec 12848 5 12849
subst 12833 12834 12714 12847 12850
= 12703 2040
refl 12701
law 12853
subst 12852 168 4969 5014 12854
subst 12830 12831 12714 12851 12855
refl 12827
law 12857
subst 12829 12701 12714 12856 12858
* 1 12703
= 12704 12860
subst 12861 304 2409 2468 12707
subst 12713 12827 12715 12859 12862
subst 12713 12715 12711 12826 12863
subst 12712 12702 12711 12864 12707
* 4969 2406
+ 17 2261
* 2409 12867
= 12868 1
+ 10593 12230
+ 2406 12870
+ 10571 12329
+ 12867 12872
= 12873 1
+ 1393 12870
+ 5 12875
+ 2261 12872
+ 17 12877
= 12878 25
= 12877 1
+ 10593 12735
+ 2261 12329
+ 10571 12882
= 12883 11929
refl 12881
law 12885
subst 12884 12735 12709 12736 12886
+ 2261 11929
+ 10571 2262
= 12888 12889
+ 935 8
+ 935 1
+ 5 12892
= 12891 12893
all 12894
spec 34 1393 1831
spec 12895 10593 12896
spec 12890 12230 12897
subst 12880 12881 12710 12887 12898
refl 12876
law 12900
subst 12879 12875 12710 12899 12901
+ 12867 1
+ 17 2262
= 12903 12904
spec 9869 1393 9870
spec 12905 12870 12906
subst 12874 12876 12711 12902 12907
* 51 2406
* 17 2406
+ 12909 12910
* 51 12867
* 112 12867
+ 12912 12913
= 12914 1
+ 2406 12910
+ 12867 12913
= 12917 12903
= 12913 1
+ 69 12365
* 112 2261
+ 518 12921
= 12922 1
+ 10593 12365
+ 10571 12921
= 12925 11929
= 12921 1
* 10593 112
spec 11999 112 12000
* 518 127
= 12930 2269
refl 12375
law 12932
subst 12931 69 10593 12131 12933
= 1 12930
spec 12273 112 12274
subst 12935 12375 12365 12936 12933
subst 12927 12375 12928 12934 12937
subst 12927 12928 12230 12929 12938
refl 12924
law 12940
subst 12926 12365 12230 12939 12941
+ 1 12921
= 12922 12943
refl 12920
law 12945
subst 12944 69 10593 12131 12946
subst 12923 12924 12870 12942 12947
* 112 25
+ 518 435
= 12949 12950
spec 10787 5 10788
spec 12951 1393 12952
subst 12919 12920 12870 12948 12953
refl 12916
law 12955
subst 12918 12910 12870 12954 12956
+ 1 12913
= 12914 12958
= 12912 1
+ 245 12036
* 51 2261
+ 2027 12962
= 12963 1
+ 5 12036
+ 17 12962
= 12966 25
spec 56 1393 1831
refl 12965
law 12969
subst 12967 12036 1393 12968 12970
+ 1 12962
= 12963 12972
refl 12961
law 12974
subst 12973 245 5 2425 12975
subst 12964 12965 2406 12971 12976
spec 11350 1393 11356
subst 12960 12961 2406 12977 12978
refl 12911
law 12980
subst 12959 12909 2406 12979 12981
subst 12915 12916 12871 12957 12982
spec 12848 2406 12849
subst 12869 12911 12871 12983 12984
subst 12869 12871 12711 12908 12985
* 4969 2222
* 2409 2182
= 12988 11430
refl 12987
law 12990
subst 12989 2222 2406 2472 12991
* 1 2182
= 12698 12993
refl 12692
law 12995
subst 12994 168 4969 5014 12996
subst 12700 12987 12866 12992 12997
subst 12700 12866 12711 12986 12998
subst 12700 12711 12702 12865 12999
subst 12700 12702 6606 12708 13000
subst 12699 12692 6606 13001 12996
* 8171 1
= 13003 12573
= 1 12695
= 12695 1
* 260 304
* 13007 6606
* 683 306
* 13009 8171
* 1 8171
= 13010 13011
* 683 1
= 13013 4799
spec 66 260 1831
spec 13014 304 13015
refl 13008
law 13017
subst 13012 13007 6606 13016 13018
= 1 13010
* 13009 1
* 683 730
= 13021 13022
* 280 5
* 13024 1
* 280 59
= 13025 13026
all 13027
spec 86 260 1831
spec 13028 304 13029
spec 13023 6606 13030
subst 13020 13008 12693 13031 13018
subst 13006 13008 12515 13019 13032
refl 12693
law 13034
subst 13005 12693 12515 13033 13035
refl 12516
law 13037
subst 13004 12515 12693 13036 13038
subst 12697 6606 12692 13002 13039
* 2182 1
* 7168 13041
* 12698 13013
= 13042 13043
* 7214 59
* 280 1
* 307 13046
= 13045 13047
all 13048
* 5598 59
* 1053 70
= 13050 13051
all 13052
all 13053
spec 524 168 1831
spec 13054 260 13055
spec 13049 2222 13056
spec 13044 12556 13057
subst 12691 12694 12516 13040 13058
refl 12577
law 13060
subst 12690 12577 12516 13059 13061
refl 12571
law 13063
subst 12689 12516 12577 13062 13064
subst 12576 12579 12562 12687 13065
+ 12568 1
= 12569 13067
refl 12567
law 13069
subst 13068 12514 12517 1831 13070
subst 12570 12571 12562 13066 13071
+ 12549 1
* 8172 13073
+ 12568 12665
= 13074 13075
* 12538 8
+ 12539 12671
= 13077 13078
all 13079
spec 74 6607 1831
spec 13080 12557 13081
spec 13076 1 13082
subst 12565 12567 12562 13072 13083
mp 12563 12564 13084
intro 13085
mp 12555 12559 13086
intro 13087
mp 12547 1831 13088
intro 13089
gen 13090
mp 12520 12536 13091
intro 13092
dne 13093
mp 12513 1831 13094
intro 13095
gen 13096
mp 12433 12504 13097
intro 13098
dne 13099
mp 12430 1831 13100
intro 13101
gen 13102
mp 218 1831 13103
intro 13104
dne 13105
intro 13106
intro 13107
intro 13108
intro 13109
gen 13110
gen 13111
gen 13112
gen 13113
mp 566 12420 13114
intro 13115
* 4625 69
= 13117 1
* 112 83
* 112 69
* 127 13120
= 13121 1
* 112 10886
* 146 148
= 1 13124
spec 12767 70 12768
refl 520
law 13127
subst 13125 520 13123 13126 13128
= 13121 2268
= 13120 1
* 17 148
= 1 13132
= 13132 1
= 13132 70
refl 10886
law 13136
subst 13135 70 2040 2170 13137
subst 13134 12363 12226 12384 13138
subst 13133 10886 12226 13139 13137
* 17 64
= 12737 1
* 1 69
= 12746 59
refl 13143
law 13145
subst 13144 69 10593 12131 13146
* 2040 5
spec 11980 5 11981
* 70 5
= 12758 2040
refl 13150
law 13152
subst 13151 70 2040 2170 13153
= 1 12758
spec 11963 5 11990
subst 13155 13150 13141 13156 13153
subst 13142 13150 13148 13154 13157
subst 13142 13148 13143 13149 13158
subst 13142 13143 12226 13147 13159
= 13120 435
refl 83
law 13162
subst 13161 59 64 11956 13163
subst 13131 13141 12226 13160 13164
subst 13131 12226 10886 13140 13165
refl 13119
law 13167
subst 13130 83 10886 13166 13168
subst 13122 13123 520 13129 13169
spec 11265 59 11266
subst 13118 13119 520 13170 13171
gen 13172
gen 13173
gen 13174
gen 13175
mp 525 13116 13176
intro 13177
spec 507 1 1831
mp 369 13179 1831
* 168 1
* 17 11865
s 13182
= 13181 13183
imp 13184 89
all 13185
imp 13186 89
s 59
* 6 13188
= 13189 511
spec 13185 13188 1831
s 64
* 193 13192
* 1 1
* 1 13194
s 13195
= 13193 13196
subst 4086 5 193 1831 4094
* 6 5
s 13199
* 6848 13200
= 13201 1
+ 13194 13195
+ 13194 13203
+ 13194 13204
+ 1 13205
+ 1 13206
+ 1 13207
+ 51 13208
+ 51 13209
* 193 193
* 193 13211
s 13212
* 6 6
* 6 13214
s 13215
= 1 13216
= 13216 1
+ 13209 51
+ 509 510
+ 509 13220
+ 509 13221
+ 5 13222
+ 5 13223
+ 5 13224
+ 51 13225
+ 13226 51
= 13227 1
+ 13208 51
+ 51 13229
+ 13225 51
+ 51 13231
= 13232 233
= 13231 1
+ 51 13207
+ 1 13235
spec 11386 13207 11388
+ 13207 51
+ 1 13238
+ 13224 51
+ 5 13240
= 13241 8
= 13240 1
+ 51 13206
+ 1 13244
spec 11386 13206 11388
+ 13206 51
+ 1 13247
+ 13223 51
+ 5 13249
= 13250 8
= 13249 1
+ 51 13205
+ 1 13253
spec 11386 13205 11388
+ 13205 51
+ 1 13256
+ 13222 51
+ 5 13258
= 13259 8
= 13258 1
+ 51 13204
+ 13194 13262
+ 509 233
+ 509 1
+ 51 13265
= 13264 13266
+ 11865 8
+ 11865 1
+ 5 13269
= 13268 13270
all 13271
spec 34 13194 1831
spec 13272 51 13273
spec 13267 13204 13274
+ 13204 51
+ 13194 13276
+ 13221 51
+ 509 13278
= 13279 13265
= 13278 1
+ 51 13203
+ 13194 13282
spec 13267 13203 13274
+ 13203 51
+ 13194 13285
+ 13220 51
+ 509 13287
= 13288 13265
= 13287 1
+ 51 13195
+ 13194 13291
spec 13267 13195 13274
+ 13195 51
+ 13194 13294
+ 510 51
+ 509 13296
= 13297 13265
+ 510 1
+ 1 510
= 13299 13300
spec 15 13195 1831
spec 13301 51 13302
refl 13295
law 13304
subst 13298 13294 13291 13303 13305
+ 13220 1
+ 509 13299
= 13307 13308
+ 11865 5
+ 13310 1
= 13311 13268
all 13312
spec 23 13194 1831
spec 13313 13195 13314
spec 13309 51 13315
subst 13290 13295 13292 13306 13316
subst 13290 13292 13282 13293 13317
refl 13286
law 13319
subst 13289 13285 13282 13318 13320
+ 13221 1
+ 509 13307
= 13322 13323
spec 13313 13203 13314
spec 13324 51 13325
subst 13281 13286 13283 13321 13326
subst 13281 13283 13262 13284 13327
refl 13277
law 13329
subst 13280 13276 13262 13328 13330
+ 13222 1
+ 509 13322
= 13332 13333
spec 13313 13204 13314
spec 13334 51 13335
subst 13261 13277 13263 13331 13336
subst 13261 13263 13253 13275 13337
refl 13257
law 13339
subst 13260 13256 13253 13338 13340
+ 13223 1
+ 5 13332
= 13342 13343
spec 22 13205 9911
spec 13344 51 13345
subst 13252 13257 13254 13341 13346
subst 13252 13254 13244 13255 13347
refl 13248
law 13349
subst 13251 13247 13244 13348 13350
+ 13224 1
+ 5 13342
= 13352 13353
spec 22 13206 9911
spec 13354 51 13355
subst 13243 13248 13245 13351 13356
subst 13243 13245 13235 13246 13357
refl 13239
law 13359
subst 13242 13238 13235 13358 13360
+ 13225 1
+ 5 13352
= 13362 13363
spec 22 13207 9911
spec 13364 51 13365
subst 13234 13239 13236 13361 13366
subst 13234 13236 13209 13237 13367
refl 13230
law 13369
subst 13233 13229 13209 13368 13370
+ 13226 1
+ 51 13362
= 13372 13373
spec 11912 13208 11913
spec 13374 51 13375
subst 13228 13230 13210 13371 13376
s 13209
= 1 13227
+ 13209 0
s 13380
+ 13226 0
s 13382
= 13383 193
add0 13209
law 13385
refl 13381
law 13387
subst 13384 13380 13209 13386 13388
addS 13209 0
law 13390
subst 13228 13381 13378 13389 13391
refl 13219
law 13393
subst 13379 13219 13378 13392 13394
= 13216 193
= 13215 1
+ 1 13194
+ 1 13398
+ 51 13399
* 233 13400
+ 5 509
+ 5 13402
+ 51 13403
* 2433 13404
= 13405 1
+ 1 13204
+ 13400 13407
+ 5 13221
+ 13404 13409
= 13410 1
+ 13399 13407
+ 51 13412
+ 13403 13409
+ 51 13414
= 13415 233
= 13414 1
+ 13398 13407
+ 1 13418
+ 13402 13409
+ 5 13420
= 13421 8
= 13420 1
+ 13194 13407
+ 1 13424
+ 509 13409
+ 5 13426
= 13427 8
+ 509 8
+ 5 13265
= 13429 13430
spec 13272 1 13273
spec 13431 13204 13432
refl 13425
law 13434
subst 13428 13424 13206 13433 13435
+ 13402 1
= 13437 13430
spec 22 13194 9911
spec 13438 13407 13439
subst 13423 13425 13207 13436 13440
refl 13419
law 13442
subst 13422 13418 13207 13441 13443
+ 13403 1
+ 5 13437
= 13445 13446
spec 22 13398 9911
spec 13447 13407 13448
subst 13417 13419 13208 13444 13449
refl 13413
law 13451
subst 13416 13412 13208 13450 13452
+ 13404 1
+ 51 13445
= 13454 13455
spec 11912 13399 11913
spec 13456 13407 13457
subst 13411 13413 13209 13453 13458
* 51 13400
* 1 13400
+ 13460 13461
* 51 13404
* 5 13404
+ 13463 13464
= 13465 1
+ 13400 13461
+ 13404 13464
= 13468 13454
= 13464 1
* 1 13399
+ 52 13471
* 5 13403
+ 9962 13473
= 13474 1
+ 1 13471
+ 5 13473
= 13477 8
= 13473 1
* 1 13398
+ 13194 13480
* 5 13402
+ 509 13482
= 13483 13265
* 5 8
+ 509 59
= 13485 13486
spec 73 1 10015
spec 13487 13194 13488
refl 13481
law 13490
subst 13484 13480 13203 13489 13491
spec 13487 13398 13488
subst 13479 13481 13204 13492 13493
refl 13476
law 13495
subst 13478 13471 13204 13494 13496
+ 1 13473
= 13474 13498
refl 13472
law 13500
subst 13499 52 1 10023 13501
subst 13475 13476 13407 13497 13502
spec 10030 13399 10031
subst 13470 13472 13407 13503 13504
refl 13467
law 13506
subst 13469 13461 13407 13505 13507
+ 1 13464
= 13465 13509
= 13463 1
* 51 13399
+ 12033 13512
* 51 13403
+ 12033 13514
= 13515 1
+ 51 13512
+ 51 13514
= 13518 233
= 13514 1
* 51 13398
+ 55 13521
* 51 13402
+ 245 13523
= 13524 1
+ 1 13521
+ 5 13523
= 13527 8
= 13523 1
* 51 13194
+ 55 13530
* 51 509
+ 245 13532
= 13533 1
+ 1 13530
+ 5 13532
= 13536 8
spec 56 13194 1831
refl 13535
law 13539
subst 13537 13530 13194 13538 13540
+ 1 13532
= 13533 13542
refl 13531
law 13544
subst 13543 55 1 2082 13545
subst 13534 13535 13398 13541 13546
spec 11354 1 11355
spec 11353 13194 13548
subst 13529 13531 13398 13547 13549
refl 13526
law 13551
subst 13528 13521 13398 13550 13552
+ 1 13523
= 13524 13554
refl 13522
law 13556
subst 13555 55 1 2082 13557
subst 13525 13526 13399 13553 13558
spec 11353 13398 13548
subst 13520 13522 13399 13559 13560
refl 13517
law 13562
subst 13519 13512 13399 13561 13563
+ 1 13514
= 13515 13565
refl 13513
law 13567
subst 13566 12033 51 12048 13568
subst 13516 13517 13400 13564 13569
spec 12055 13399 12056
subst 13511 13513 13400 13570 13571
refl 13462
law 13573
subst 13510 13460 13400 13572 13574
subst 13466 13467 13408 13508 13575
spec 2437 1 2438
spec 2436 13400 13577
subst 13406 13462 13408 13576 13578
subst 13406 13408 13209 13459 13579
* 233 13211
* 2433 13214
= 13582 2434
= 13214 1
* 233 233
* 2433 2433
= 13586 1
+ 233 13398
spec 11911 13398 12491
* 1 233
+ 12053 13590
* 51 2433
* 5 2433
+ 13592 13593
= 13594 1
+ 233 13590
+ 2433 13593
= 13597 11910
= 13593 1
+ 52 13194
+ 9962 509
+ 1 509
= 13601 13602
refl 13600
law 13604
subst 13603 52 1 10023 13605
spec 10030 1 10031
subst 13599 13600 13398 13606 13607
refl 13596
law 13609
subst 13598 13590 13398 13608 13610
+ 1 13593
= 13594 13612
= 13592 1
+ 12033 245
= 13615 1
+ 51 55
+ 51 245
= 13618 233
refl 13617
law 13620
subst 13619 55 1 2082 13621
+ 1 245
= 13615 13623
refl 12054
law 13625
subst 13624 12033 51 12048 13626
subst 13616 13617 233 13622 13627
spec 12055 1 12056
subst 13614 12054 233 13628 13629
refl 13591
law 13631
subst 13613 12053 233 13630 13632
subst 13595 13596 13588 13611 13633
spec 2436 233 13577
subst 13587 13591 13588 13634 13635
subst 13587 13588 13400 13589 13636
* 233 193
* 2433 6
= 13639 2434
refl 13638
law 13641
subst 13640 193 233 2089 13642
* 1 6
= 13214 13644
refl 13211
law 13646
subst 13645 193 233 2089 13647
subst 13584 13638 13585 13643 13648
subst 13584 13585 13400 13637 13649
refl 13581
law 13651
subst 13583 13211 13400 13650 13652
* 1 13214
= 13215 13654
refl 13212
law 13656
subst 13655 193 233 2089 13657
subst 13397 13581 13401 13653 13658
subst 13397 13401 13209 13580 13659
refl 13213
law 13661
subst 13396 13212 13209 13660 13662
subst 13218 13378 13219 13395 13663
subst 13218 13219 13210 13377 13664
subst 13217 13213 13210 13665 13662
+ 51 233
+ 51 13398
* 13667 13668
+ 51 2433
+ 51 13402
* 13670 13671
= 13672 1
+ 1 13407
+ 51 13674
+ 13668 13675
+ 5 13409
+ 51 13677
+ 13671 13678
= 13679 1
+ 13398 13675
+ 51 13681
+ 13402 13678
+ 51 13683
= 13684 233
= 13683 1
+ 13194 13675
+ 1 13687
+ 509 13678
+ 5 13689
= 13690 8
= 13689 1
+ 13194 13674
+ 51 13693
+ 509 13677
+ 51 13695
= 13696 233
= 13695 1
spec 13431 13407 13432
subst 13698 13425 13207 13436 13699
refl 13694
law 13701
subst 13697 13693 13207 13700 13702
spec 13267 13674 13274
subst 13692 13694 13235 13703 13704
refl 13688
law 13706
subst 13691 13687 13235 13705 13707
spec 13438 13675 13439
subst 13686 13688 13236 13708 13709
subst 13686 13236 13209 13237 13710
refl 13682
law 13712
subst 13685 13681 13209 13711 13713
+ 13671 1
+ 51 13437
= 13715 13716
spec 11912 13398 11913
spec 13717 13675 13718
subst 13680 13682 13210 13714 13719
* 51 13668
* 233 13668
+ 13721 13722
* 51 13671
* 2433 13671
+ 13724 13725
= 13726 1
+ 13668 13722
+ 13671 13725
= 13729 13715
= 13725 1
+ 1 13203
+ 13668 13732
+ 5 13220
+ 13671 13734
= 13735 1
+ 13398 13732
+ 51 13737
+ 13402 13734
+ 51 13739
= 13740 233
= 13739 1
+ 13194 13732
+ 1 13743
+ 509 13734
+ 5 13745
= 13746 8
spec 13431 13203 13432
refl 13744
law 13749
subst 13747 13743 13407 13748 13750
spec 13438 13732 13439
subst 13742 13744 13674 13751 13752
refl 13738
law 13754
subst 13741 13737 13674 13753 13755
spec 13717 13732 13718
subst 13736 13738 13675 13756 13757
* 1 13668
+ 13721 13759
* 5 13671
+ 13724 13761
= 13762 1
+ 13668 13759
+ 13671 13761
= 13765 13715
= 13761 1
+ 52 13480
+ 9962 13482
= 13769 1
+ 1 13480
+ 5 13482
= 13772 8
refl 13771
law 13774
subst 13773 13480 13203 13489 13775
+ 1 13482
= 13769 13777
refl 13768
law 13779
subst 13778 52 1 10023 13780
subst 13770 13771 13732 13776 13781
spec 10030 13398 10031
subst 13767 13768 13732 13782 13783
refl 13764
law 13785
subst 13766 13759 13732 13784 13786
+ 1 13761
= 13762 13788
= 13724 1
+ 12033 13521
+ 12033 13523
= 13792 1
+ 51 13521
+ 51 13523
= 13795 233
refl 13794
law 13797
subst 13796 13521 13398 13550 13798
= 13792 13554
refl 13791
law 13801
subst 13800 12033 51 12048 13802
subst 13793 13794 13668 13799 13803
spec 12055 13398 12056
subst 13790 13791 13668 13804 13805
refl 13760
law 13807
subst 13789 13721 13668 13806 13808
subst 13763 13764 13733 13787 13809
spec 2436 13668 13577
subst 13731 13760 13733 13810 13811
subst 13731 13733 13675 13758 13812
refl 13728
law 13814
subst 13730 13722 13675 13813 13815
+ 1 13725
= 13726 13817
refl 13723
law 13819
subst 13818 13721 13668 13806 13820
subst 13727 13728 13676 13816 13821
* 13670 1
+ 55 2434
= 13823 13824
spec 2437 233 2438
spec 13825 13668 13826
subst 13673 13723 13676 13822 13827
subst 13673 13676 13210 13720 13828
* 193 1
s 13830
* 13667 13831
* 13670 13200
= 13833 13823
= 13200 1
+ 13398 51
+ 13402 51
= 13837 1
+ 51 13194
+ 1 13839
spec 11386 13194 11388
+ 13194 51
+ 1 13842
+ 509 51
+ 5 13844
= 13845 8
= 13265 13602
spec 15 13194 1831
spec 13847 51 13848
refl 13843
law 13850
subst 13846 13842 13839 13849 13851
spec 13438 51 13439
subst 13838 13843 13840 13852 13853
subst 13838 13840 13668 13841 13854
s 13398
= 1 13837
+ 13398 0
s 13858
+ 13402 0
s 13860
= 13861 193
add0 13398
law 13863
refl 13859
law 13865
subst 13862 13858 13398 13864 13866
addS 13398 0
law 13868
subst 13838 13859 13856 13867 13869
refl 13836
law 13871
subst 13857 13836 13856 13870 13872
= 13200 193
= 13199 1
* 233 1
* 2433 5
= 13877 1
+ 55 13194
+ 245 509
= 13880 13602
refl 13879
law 13882
subst 13881 55 1 2082 13883
spec 2436 1 13577
subst 13878 13879 13398 13884 13885
= 13199 64
refl 13830
law 13888
subst 13887 193 233 2089 13889
subst 13875 13876 13398 13886 13890
refl 13831
law 13892
subst 13874 13830 13398 13891 13893
subst 13835 13856 13836 13873 13894
subst 13835 13836 13668 13855 13895
refl 13832
law 13897
subst 13834 13831 13668 13896 13898
* 1 13200
= 13201 13900
s 193
= 6848 1
+ 233 51
+ 2433 51
= 13905 1
+ 51 2059
+ 51 2062
= 13908 233
refl 13907
law 13910
subst 13909 2059 233 2061 13911
spec 11911 51 12491
subst 13906 13907 13667 13912 13913
s 233
= 1 13905
+ 233 0
s 13917
+ 2433 0
s 13919
= 13920 193
add0 233
law 13922
refl 13918
law 13924
subst 13921 13917 233 13923 13925
addS 233 0
law 13927
subst 13906 13918 13915 13926 13928
refl 13904
law 13930
subst 13916 13904 13915 13929 13931
= 6848 193
refl 13902
law 13934
subst 13933 193 233 2089 13935
subst 13903 13915 13904 13932 13936
subst 13903 13904 13667 13914 13937
* 13902 13831
refl 13939
law 13940
subst 13901 13902 13667 13938 13941
subst 13202 13832 13669 13899 13942
subst 13202 13669 13210 13829 13943
subst 13202 13210 13213 13666 13944
subst 13197 193 5 13198 13945
mp 13190 13191 13946
intro 13947
mp 13187 1831 13948
intro 13949
gen 13950
mp 196 13180 13951
intro 13952
dne 13953
intro 13954
gen 13955
mp 517 13178 13956
intro 13957
spec 198 1 1831
mp 369 3960 1831
mp 3185 13960 3970
intro 13961
mp 192 13959 13962
intro 13963
gen 13964
mp 508 13958 13965
intro 13966
imp 495 89
all 13968
= 8561 17
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 775 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
* 193 5
spec 485 13980 1831
spec 13979 17 13981
imp 783 89
all 13983
imp 13984 89
spec 13983 1 1831
imp 8568 783
* 546 1
+ 13988 5
= 13989 260
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
imp 6331 13994
imp 13995 89
imp 13996 6340
all 13997
= 488 683
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 270 14003
imp 14004 89
= 683 272
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 270 14010
imp 14011 89
imp 14005 14012
all 14013
all 14014
spec 499 112 1831
spec 14015 17 14016
spec 13998 5 14017
spec 13987 1 14018
mp 495 14019 1831
mp 279 13986 14020
intro 14021
mp 13985 1831 14022
intro 14023
gen 14024
mp 13969 13982 14025
intro 14026
dne 14027
gen 14028
gen 14029
gen 14030
mp 506 13967 14031
intro 14032
mp 494 1831 8707
intro 14034
dne 14035
mp 270 1831 14036
mp 492 1831 1831
intro 14038
intro 14039
mp 494 1831 14040
intro 14041
dne 14042
spec 629 1 1831
= 389 1
= 1 8720
subst 14046 488 127 1831 8731
subst 14045 488 272 8732 14047
mp 273 14044 14048
intro 14049
mp 631 1831 14050
intro 14051
gen 14052
mp 491 14043 14053
intro 14054
dne 14055
mp 276 14037 14056
intro 14057
intro 14058
gen 14059
gen 14060
gen 14061
gen 14062
mp 500 14033 14063
intro 14064
= 474 168
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 472 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 484 14075
all 14076
= 7 168
imp 14078 89
all 14079
imp 14080 89
+ 13181 5
= 14082 0
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 14081 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
ind 484
+ 58 0
= 14094 0
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 425 14099
imp 14100 89
spec 14090 0 1831
mp 425 1831 12435
* 193 0
+ 14104 0
= 14105 0
spec 14096 0 1831
* 6 0
+ 14108 0
= 14109 1
mul0 193
law 14111
add0 14104
law 14113
subst 14110 14104 0 14112 14114
mp 14106 14107 14115
intro 14116
mp 14098 14103 14117
intro 14118
mp 14101 14102 14119
intro 14120
mp 14092 14093 14121
+ 730 5
= 14123 304
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
imp 11541 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
mp 478 1831 1831
intro 14134
intro 14135
mp 480 1831 14136
intro 14137
dne 14138
+ 8768 5
= 14140 306
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
imp 11628 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
= 6 304
imp 14151 89
= 6545 306
imp 14153 89
all 14154
imp 14155 89
+ 730 168
= 14157 304
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 14156 14162
imp 14163 89
spec 14148 6 1831
imp 12468 89
= 6550 5
imp 14167 89
all 14168
imp 14169 89
imp 14166 14170
imp 2044 14171
spec 210 6 1831
spec 14172 304 14173
mp 7899 14174 1831
mp 14152 14175 1831
mp 14156 1831 14176
+ 473 6
= 14178 168
spec 14159 1 1831
+ 307 168
= 14181 1
s 474
s 8753
= 14184 193
refl 14183
law 14186
subst 14185 474 17 1831 14187
addS 473 5
law 14189
subst 14182 14183 168 14188 14190
mp 14179 14180 14191
intro 14192
mp 14161 14177 14193
intro 14194
mp 14164 14165 14195
intro 14196
mp 14150 1831 14197
intro 14198
+ 730 0
= 14200 304
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
imp 9485 14205
imp 14206 89
spec 14148 0 1831
spec 425 112 1831
mp 9485 1831 14209
* 304 193
+ 14211 0
= 14212 168
spec 14202 193 1831
+ 9185 0
= 14215 1
+ 473 304
= 9031 1
+ 64 1
+ 64 168
= 14219 14220
= 1 306
= 1 168
refl 6
law 14224
subst 14223 6 304 1831 14225
refl 304
law 14227
subst 14222 304 6 14226 14228
+ 58 6
refl 14230
law 14231
subst 14221 6 304 14229 14232
subst 14218 14178 168 14191 14233
mulS 304 1
law 14235
add0 14211
law 14237
subst 14216 14211 14217 14236 14238
subst 14216 14217 168 14234 14239
mp 14213 14214 14240
intro 14241
mp 14204 14210 14242
intro 14243
mp 14207 14208 14244
intro 14245
mp 14150 1831 14246
intro 14247
mp 14152 14199 14248
intro 14249
dne 14250
mp 14150 1831 14251
intro 14252
gen 14253
mp 477 14139 14254
intro 14255
dne 14256
intro 14257
mp 480 1831 8922
intro 14259
dne 14260
mp 472 14258 14261
mp 14133 1831 14262
intro 14263
gen 14264
mp 483 1831 14265
intro 14266
dne 14267
intro 14268
gen 14269
mp 14077 14122 14270
gen 14271
mp 486 14065 14272
intro 14273
= 8 304
imp 14275 89
all 14276
imp 14277 89
imp 14278 454
imp 369 14279
all 14280
imp 14281 458
imp 14282 89
imp 14283 89
imp 369 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 466 14289
all 14290
imp 1392 454
imp 369 14292
all 14293
imp 14294 200
imp 14295 89
imp 14296 89
imp 369 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
ind 466
= 59 168
imp 14304 89
all 14305
imp 14306 89
imp 1392 14307
imp 369 14308
all 14309
imp 102 89
imp 14310 14311
imp 14312 89
imp 14313 89
imp 425 14314
imp 14315 89
spec 14300 193 1831
spec 2003 1 2004
spec 2002 0 14318
mp 369 14319 1831
mp 1392 14320 1831
mp 1388 2565 14321
intro 14322
dne 14323
intro 14324
intro 14325
gen 14326
mp 14310 1831 14327
mp 102 14328 8543
intro 14329
mp 14313 14103 14330
intro 14331
mp 14316 14317 14332
intro 14333
mp 14302 14303 14334
= 8 306
imp 14336 89
all 14337
imp 14338 89
imp 14339 454
imp 369 14340
all 14341
imp 794 89
imp 14342 14343
imp 14344 89
imp 14345 89
imp 369 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
* 5 168
= 233 14352
imp 14353 89
all 14354
imp 14355 89
* 17 304
= 59 14357
imp 14358 89
all 14359
imp 14360 89
imp 14278 14361
imp 369 14362
all 14363
= 113 14352
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14364 14369
imp 14370 89
imp 14371 89
imp 14356 14372
imp 14373 89
spec 14349 13644 1831
= 233 168
imp 14376 89
all 14377
imp 14378 89
spec 432 6 4096
mp 369 14380 1831
spec 425 5 1831
mp 14379 14381 14382
mp 14356 1831 14383
imp 14223 89
= 70 112
imp 14386 89
all 14387
imp 14388 89
= 70 148
imp 14390 89
all 14391
imp 14392 89
imp 14389 14393
spec 446 1 1831
spec 445 5 14395
spec 14394 168 14396
imp 533 581
imp 369 14398
spec 14399 1 1831
mp 369 14400 1831
spec 448 17 11748
spec 209 168 11746
mp 14278 14403 1831
mp 14385 14404 1831
mp 472 14402 14405
mp 337 14401 14406
mp 454 14397 14407
mp 14361 1831 14408
intro 14409
= 64 14352
spec 14359 5 1831
= 2040 14357
subst 3213 1 168 1831 3275
* 1 304
= 473 14415
spec 66 168 1831
spec 14416 5 14417
subst 14413 168 1 14414 14418
mp 14411 14412 14419
intro 14420
mp 14361 1831 14421
intro 14422
mp 14385 14410 14423
intro 14424
dne 14425
intro 14426
intro 14427
gen 14428
mp 14364 1831 14429
= 8 14352
imp 14431 89
all 14432
imp 14433 89
spec 7688 1 7689
spec 9426 13644 14435
mp 121 14436 1831
spec 375 1 1831
spec 374 6 14438
mp 14379 14439 14382
mp 14434 14437 14440
mp 14368 14430 14441
intro 14442
mp 14371 14384 14443
intro 14444
mp 14374 14375 14445
intro 14446
intro 14447
mp 121 1831 1831
intro 14449
intro 14450
mp 459 1831 14451
intro 14452
dne 14453
mp 121 14448 14454
intro 14455
mp 457 1831 1831
intro 14457
intro 14458
mp 459 1831 14459
intro 14460
dne 14461
mp 457 14456 14462
intro 14463
mp 460 1831 1831
intro 14465
intro 14466
mp 462 1831 14467
intro 14468
dne 14469
mp 460 14464 14470
intro 14471
mp 462 1831 7856
intro 14473
dne 14474
mp 369 14472 14475
intro 14476
mp 463 14477 1831
mp 14351 1831 14478
intro 14479
gen 14480
mp 465 1831 14481
intro 14482
dne 14483
intro 14484
gen 14485
mp 14291 14335 14486
gen 14487
mp 468 14274 14488
intro 14489
+ 4996 1
= 14491 2062
imp 14492 89
all 14493
imp 14494 89
= 5047 18
imp 14496 89
all 14497
imp 14498 89
imp 14499 9424
all 14500
spec 166 5 1831
spec 14501 1 14502
spec 164 51 14503
= 169 2062
imp 14505 89
all 14506
imp 14507 89
= 14491 168
imp 14509 89
all 14510
imp 14511 89
+ 2444 1
= 14513 304
imp 14514 89
all 14515
imp 14516 89
= 14513 5
imp 14518 89
all 14519
imp 14520 89
imp 2044 14521
imp 14517 14522
+ 2449 1
= 14524 17
imp 14525 89
all 14526
imp 14527 89
= 14524 5
imp 14529 89
all 14530
imp 14531 89
imp 108 14532
imp 14528 14533
all 14534
spec 125 2062 1831
spec 14535 6 14536
spec 14523 2059 14537
= 2062 6
imp 12471 14521
spec 110 2062 1831
spec 14540 6 14541
subst 14223 6 2433 12484 14225
subst 12471 2433 6 14543 12469
mp 14539 14542 14544
mp 14512 14538 14545
= 7 2062
imp 14547 89
all 14548
imp 14549 89
= 305 168
imp 14551 89
all 14552
imp 14553 89
imp 186 2044
imp 14554 14555
spec 5794 193 5795
spec 14556 2059 14557
mp 173 14558 1831
= 193 2059
spec 2054 2059 2055
subst 2063 2059 233 2061 2079
subst 2053 233 2059 14562 2089
mp 14560 14561 14563
mp 14550 14559 14564
mp 14508 14546 14565
mp 14495 14504 14566
intro 14567
gen 14568
gen 14569
mp 450 14490 14570
intro 14571
= 2268 518
imp 14573 89
all 14574
imp 14575 89
* 112 64
= 14577 69
spec 14574 64 1831
* 127 10593
= 14580 1
* 435 5
* 2129 17
= 14583 2040
refl 14582
law 14585
subst 14584 435 17 1831 14586
= 1 14583
spec 4914 5 4920
subst 14588 14582 14577 14589 14586
subst 14581 14582 69 14587 14590
mp 14578 14579 14591
intro 14592
mp 14576 1831 14593
intro 14594
gen 14595
mp 438 1831 14596
intro 14597
dne 14598
intro 14599
gen 14600
gen 14601
gen 14602
mp 447 14572 14603
intro 14604
+ 12033 1
= 14606 69
imp 14607 89
all 14608
imp 14609 89
= 233 12033
imp 14611 89
all 14612
imp 14613 89
= 14606 5
imp 14615 89
all 14616
imp 14617 89
imp 14618 369
imp 14614 14619
spec 2003 12033 2004
spec 14620 59 14621
= 51 12033
= 51 1
imp 14624 369
spec 110 51 1831
spec 14625 12033 14626
= 1 12033
refl 12033
law 14629
subst 14628 12033 51 12048 14630
mp 14623 14627 14631
mp 14614 14622 14632
= 14606 148
imp 14634 89
all 14635
imp 14636 89
imp 369 14637
imp 658 14638
= 9496 2129
imp 14640 89
all 14641
imp 14642 89
imp 108 14643
imp 529 14644
all 14645
spec 9511 5 9512
spec 14646 51 14647
spec 14639 1 14648
mp 237 14649 1831
mp 369 14650 1831
mp 14610 14633 14651
intro 14652
intro 14653
gen 14654
gen 14655
mp 434 14605 14656
intro 14657
imp 97 425
spec 175 0 1831
spec 14659 1 14660
mp 97 14661 11523
gen 14662
mp 426 14658 14663
intro 14664
= 51 252
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 250 14670
imp 14671 89
= 51 272
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 270 14677
imp 14678 89
s 338
+ 14680 1
= 14681 286
imp 14682 89
all 14683
imp 14684 89
+ 291 338
= 51 14686
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
imp 14685 14691
imp 14692 89
imp 14679 14693
imp 388 14694
all 14695
all 14696
imp 14672 89
imp 14697 14698
imp 14699 89
imp 14700 89
imp 14672 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
spec 418 51 1831
s 12033
= 228 14708
imp 14709 89
all 14710
imp 14711 89
* 1 14708
+ 14713 51
= 51 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14712 14719
imp 14720 89
* 168 51
s 14722
= 7 14723
imp 14724 89
all 14725
imp 14726 89
* 1 14723
+ 14728 5
= 51 14729
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 14727 14734
imp 14735 89
+ 2278 1
* 284 51
s 14738
= 14737 14739
imp 14740 89
all 14741
imp 14742 89
* 1 14739
+ 14744 1393
= 51 14745
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 14743 14750
imp 14751 89
imp 14736 14752
imp 388 14753
all 14754
all 14755
imp 14721 89
imp 14756 14757
imp 14758 89
imp 14759 89
imp 14721 14760
imp 14761 89
spec 14704 51 1831
+ 227 0
= 14764 14708
spec 14710 0 1831
= 14764 1
+ 51 51
= 1 14708
= 14708 1
= 1 14768
= 14768 1
+ 51 0
s 14773
= 14774 193
add0 51
law 14776
refl 14774
law 14778
subst 14775 14773 51 14777 14779
addS 51 0
law 14781
subst 14772 14774 227 14780 14782
refl 14768
law 14784
subst 14771 14768 227 14783 14785
= 14708 193
refl 14708
law 14788
subst 14787 12033 51 12048 14789
subst 14770 227 14768 14786 14790
subst 14769 14708 14768 14791 14789
+ 14768 0
add0 14768
law 14794
= 14764 2065
refl 14764
law 14797
subst 14796 227 14768 14786 14798
subst 14767 14793 14768 14795 14799
subst 14767 14768 14708 14792 14800
mp 14765 14766 14801
intro 14802
mp 14712 1831 14803
* 0 14708
+ 14805 51
= 51 14806
spec 14716 0 1831
= 1 14806
= 14806 1
+ 0 51
spec 3 51 1831
= 14806 2059
= 14805 1
* 0 14768
spec 49 14768 1831
= 14805 48
refl 14805
law 14818
subst 14817 14708 14768 14791 14819
subst 14814 14815 0 14816 14820
refl 14806
law 14822
subst 14813 14805 0 14821 14823
subst 14810 14811 51 14812 14824
subst 14809 14806 51 14825 14823
mp 14807 14808 14826
intro 14827
mp 14718 14804 14828
intro 14829
mp 14721 1831 14830
mp 14756 1831 7955
mp 14721 14832 14830
intro 14833
mp 14759 14831 14834
intro 14835
mp 14762 14763 14836
intro 14837
mp 14706 14707 14838
intro 14839
gen 14840
mp 421 14665 14841
intro 14842
= 2093 17
imp 14844 89
all 14845
imp 14846 89
= 113 148
imp 14848 89
all 14849
imp 14850 89
= 128 146
imp 14852 89
all 14853
imp 14854 89
imp 2109 794
imp 14855 14856
spec 7688 70 7689
spec 14857 5 14858
= 128 2129
imp 14860 89
all 14861
imp 14862 89
imp 369 14863
spec 375 17 1831
spec 14864 1 14865
spec 3188 1 3189
mp 97 14867 11523
subst 191 0 1 1831 3194
mp 191 1831 14869
intro 14870
mp 3186 14868 14871
mp 369 14866 14872
mp 14851 14859 14873
spec 2165 5 2166
mp 377 14875 1831
mp 14847 14874 14876
intro 14877
* 17 0
mul0 17
law 14880
= 148 435
refl 70
law 14883
subst 14882 1 0 1831 14884
subst 2164 14879 0 14881 14885
= 1 148
subst 14887 70 5 1831 14884
subst 2614 70 0 14886 14888
mp 243 1831 14889
intro 14890
mp 192 14878 14891
mp 117 1831 14892
intro 14893
gen 14894
mp 379 1831 14895
intro 14896
dne 14897
intro 14898
intro 14899
gen 14900
gen 14901
mp 384 14843 14902
intro 14903
+ 9965 1
= 14905 69
imp 14906 89
all 14907
imp 14908 89
= 25 9965
imp 14910 89
all 14911
imp 14912 89
= 113 10774
imp 14914 89
all 14915
imp 14916 89
+ 10774 1
= 14918 5
imp 14919 89
all 14920
imp 14921 89
imp 14922 121
imp 14917 14923
spec 9427 9962 9428
spec 14924 59 14925
= 5 9962
imp 2614 121
spec 110 5 1831
spec 14928 9962 14929
= 1 9965
refl 9962
law 14932
subst 14931 9962 5 4718 14933
mp 14927 14930 14934
mp 14913 14926 14935
= 14918 148
imp 14937 89
all 14938
imp 14939 89
imp 369 14940
imp 11563 14941
= 147 2129
imp 14943 89
all 14944
imp 14945 89
imp 108 14946
imp 9477 14947
all 14948
= 1277 112
imp 14950 89
all 14951
imp 14952 89
* 389 17
+ 14954 1
= 14955 148
imp 14956 89
all 14957
imp 14958 89
imp 108 14959
imp 14953 14960
all 14961
all 14962
spec 157 5 1831
spec 14963 5 14964
spec 14949 51 14965
spec 14942 1 14966
mp 7891 14967 7893
mp 369 14968 1831
mp 14909 14936 14969
intro 14970
gen 14971
gen 14972
mp 376 14904 14973
intro 14974
mp 356 1831 1831
intro 14976
intro 14977
mp 358 1831 14978
intro 14979
dne 14980
mp 353 1831 1831
intro 14982
intro 14983
mp 355 14981 14984
intro 14985
dne 14986
mp 232 14987 1831
mp 237 14988 1831
intro 14989
intro 14990
intro 14991
gen 14992
gen 14993
gen 14994
mp 365 14975 14995
intro 14996
mp 186 1831 9264
intro 14998
dne 14999
intro 15000
gen 15001
gen 15002
mp 226 14997 15003
intro 15004
imp 3213 89
spec 209 5 11746
imp 458 337
spec 206 5 1831
spec 15008 1 15009
mp 200 15010 1831
mp 204 15007 15011
spec 14928 1 14929
subst 3213 1 5 1831 3275
mp 104 15013 15014
mp 108 1831 15015
intro 15016
mp 15006 15012 15017
intro 15018
gen 15019
gen 15020
mp 222 15005 15021
intro 15022
spec 5794 1 5795
spec 2046 5 15024
spec 6829 1 6830
mp 108 15026 1831
mp 187 15027 1831
mp 186 15025 15028
mp 204 15029 1831
mp 7936 7937 15030
intro 15031
dne 15032
intro 15033
intro 15034
gen 15035
gen 15036
mp 215 15023 15037
intro 15038
mp 192 13959 1831
spec 1485 1 1831
+ 306 5
= 15042 1
= 1 133
refl 135
law 15045
subst 15044 135 17 1831 15046
subst 5474 17 135 15047 5482
= 15042 128
+ 51 4997
+ 112 193
+ 127 6
= 1 15052
= 15052 1
+ 127 2433
= 15055 1
+ 51 5046
= 15057 233
spec 2446 1 2447
refl 5026
law 15060
subst 15058 113 4997 15059 15061
+ 127 233
+ 51 128
= 15063 15064
spec 10358 51 10359
spec 15065 1 15066
subst 15056 5026 15050 15062 15067
= 15052 128
refl 15051
law 15070
subst 15069 193 233 2089 15071
subst 15054 5025 15050 15068 15072
subst 15053 15051 15050 15073 15071
+ 2409 1
+ 2411 5
= 15076 1
+ 2411 1
= 15078 15064
spec 11912 112 11913
spec 15079 1 15080
subst 15077 5026 15050 15062 15081
= 15042 13
refl 305
law 15084
subst 15083 304 2409 2468 15085
subst 15043 15075 15050 15082 15086
subst 15043 15050 15051 15074 15087
subst 15049 193 5 13198 15088
subst 15043 135 17 15048 15089
mp 1356 15041 15090
intro 15091
mp 1487 1831 15092
intro 15093
gen 15094
mp 196 15040 15095
intro 15096
dne 15097
mp 1359 1831 15098
intro 15099
= 112 113
subst 15101 0 1 3970 4756
subst 2575 25 5 1831 15102
mp 37 1831 15103
intro 15104
dne 15105
mp 1359 1831 15106
intro 15107
mp 192 15100 15108
intro 15109
dne 15110
mp 1359 1831 15111
intro 15112
gen 15113
mp 107 1831 15114
intro 15115
dne 15116
intro 15117
intro 15118
gen 15119
gen 15120
mp 211 15039 15121
intro 15122
= 8 168
imp 15124 89
all 15125
imp 15126 89
imp 223 15127
all 15128
imp 206 15129
all 15130
imp 97 89
imp 15132 1392
all 15133
ind 206
mp 97 1831 11523
intro 15136
dne 15137
intro 15138
gen 15139
mp 15134 15135 15140
= 25 304
imp 15142 89
all 15143
imp 15144 89
spec 175 1 1831
spec 174 17 15146
imp 14343 533
spec 15148 1 1831
= 722 6
imp 15150 89
all 15151
imp 15152 89
imp 794 15153
spec 175 17 1831
spec 15154 1 15155
mp 121 15156 1831
subst 1363 193 5 13198 15157
mp 1359 1831 15158
intro 15159
mp 458 15149 15160
mp 337 15147 15161
subst 14339 193 5 13198 15162
mp 15145 1831 15163
intro 15164
gen 15165
mp 196 15040 15166
intro 15167
dne 15168
mp 15127 1831 15169
intro 15170
spec 97 6 1831
subst 14278 0 1 3970 15172
mp 15127 1831 15173
intro 15174
mp 192 15171 15175
intro 15176
dne 15177
intro 15178
gen 15179
intro 15180
gen 15181
mp 15131 15141 15182
mp 207 15123 15183
intro 15184
= 193 0
imp 15186 89
= 6 193
imp 15188 89
all 15189
imp 15190 89
imp 15187 15191
imp 198 15192
all 15193
imp 1379 89
= 0 193
imp 15196 89
all 15197
imp 15198 89
imp 15195 15199
ind 198
mp 1379 1831 3194
intro 15202
dne 15203
intro 15204
mp 15200 15201 15205
= 193 193
spec 15189 1 1831
refl 193
law 15209
mp 15207 15208 15210
intro 15211
intro 15212
intro 15213
gen 15214
mp 15194 15206 15215
mp 199 15185 15216
intro 15217
mp 186 15025 1831
spec 110 1 1831
spec 109 5 15220
subst 4086 5 1 1831 4094
mp 3213 15221 15222
mp 204 15219 15223
mp 7936 7937 15224
intro 15225
intro 15226
gen 15227
gen 15228
mp 190 15218 15229
intro 15230
nz 1
law 15232
+ 5 193
= 15234 2067
+ 1 6
= 15236 2065
= 6 0
imp 15237 15238
+ 1 168
= 15240 13
= 168 5
imp 15241 15242
all 15243
spec 46 193 1831
spec 15244 0 15245
spec 15239 5 15246
+ 17 6
= 15248 1
= 1 4750
refl 2067
law 15251
subst 15250 2067 5 12474 15252
subst 12453 5 2067 15253 1831
+ 17 2433
= 15255 1
+ 17 233
= 15257 12462
spec 10202 51 10203
spec 15258 1 15259
subst 15256 11385 12450 12460 15260
= 15248 25
refl 15234
law 15263
subst 15262 193 233 2089 15264
subst 15249 11384 12450 15261 15265
subst 15249 12450 7 12489 15266
subst 15249 7 2067 15254 15267
mp 15235 15247 15268
mp 15186 15233 15269
mp 89 1831 15270
intro 15271
gen 15272
mp 179 1831 15273
intro 15274
dne 15275
intro 15276
gen 15277
mp 182 15231 15278
intro 15279
spec 14552 1 1831
+ 304 5
= 15282 193
= 1 135
refl 25
law 15285
subst 15284 25 5 1831 15286
subst 4086 5 25 15287 4094
= 15282 1
+ 51 42
s 25
s 135
= 1 15292
= 15292 1
+ 42 51
+ 5 112
+ 15296 51
= 15297 1
+ 1 4969
spec 11386 17 11388
+ 1 4996
+ 5 2444
= 15302 8
refl 15301
law 15304
subst 15303 4996 4969 5000 15305
+ 15296 1
= 15307 10200
spec 22 17 9911
spec 15308 51 15309
subst 15298 15301 15299 15306 15310
subst 15298 15299 15290 15300 15311
s 42
= 1 15297
+ 42 0
s 15315
+ 15296 0
s 15317
= 15318 193
add0 42
law 15320
refl 15316
law 15322
subst 15319 15315 42 15321 15323
addS 42 0
law 15325
subst 15298 15316 15313 15324 15326
refl 15295
law 15328
subst 15314 15295 15313 15327 15329
= 15292 193
spec 4998 1 4999
refl 15291
law 15333
subst 15331 25 42 15332 15334
subst 15294 15313 15295 15330 15335
subst 15294 15295 15290 15312 15336
subst 15293 15291 15290 15337 15334
+ 2409 5
= 15339 1
+ 51 135
= 15341 233
refl 12462
law 15343
subst 15342 25 42 15332 15344
= 15075 5026
spec 11912 17 11913
spec 15346 1 15347
subst 15340 12462 15290 15345 15348
= 15282 13
refl 169
law 15351
subst 15350 168 4969 5014 15352
subst 15289 12461 15290 15349 15353
subst 15289 15290 15291 15338 15354
subst 15283 25 5 15288 15355
mp 170 15281 15356
intro 15357
mp 14554 1831 15358
intro 15359
gen 15360
mp 107 1831 15361
intro 15362
dne 15363
intro 15364
gen 15365
gen 15366
mp 176 15280 15367
intro 15368
spec 130 1 1831
+ 113 5
= 15371 18
= 5047 113
= 5046 112
imp 15373 15374
= 7380 8
= 7379 5
imp 15376 15377
all 15378
spec 40 113 1831
spec 15379 17 15380
spec 15375 5 15381
+ 5046 17
= 15383 1
+ 1 15296
+ 133 5
= 1 15386
= 15386 1
+ 4964 5
= 15389 1
+ 5 4997
spec 32 112 10218
+ 17 5046
= 15393 25
refl 10200
law 15395
subst 15394 113 4997 15059 15396
+ 4964 1
+ 17 128
= 15398 15399
spec 9869 112 9870
spec 15400 1 15401
subst 15390 10200 15391 15397 15402
subst 15390 15391 15385 15392 15403
= 15386 13
spec 2446 5 2447
refl 159
law 15407
subst 15405 135 15296 15406 15408
subst 15388 15307 15385 15404 15409
subst 15387 159 15385 15410 15408
+ 4997 5
+ 5 127
+ 15413 17
= 15414 1
+ 1 135
+ 5 133
= 15417 8
refl 15416
law 15419
subst 15418 135 15296 15406 15420
+ 15413 1
= 15422 5029
spec 22 112 9911
spec 15423 5 15424
subst 15415 15416 15385 15421 15425
= 15383 42
refl 15371
law 15428
subst 15427 113 4997 15059 15429
subst 15384 15412 15385 15426 15430
subst 15384 15385 159 15411 15431
subst 15384 159 18 1831 15432
mp 15372 15382 15433
mp 114 15370 15434
intro 15435
mp 132 1831 15436
intro 15437
gen 15438
mp 162 1831 15439
intro 15440
dne 15441
intro 15442
gen 15443
gen 15444
gen 15445
mp 167 15369 15446
intro 15447
= 2350 146
imp 15449 89
all 15450
imp 15451 89
= 2362 1160
imp 15453 89
all 15454
imp 15455 89
+ 1393 2268
+ 1160 15457
= 15458 146
spec 15454 15457 1831
+ 2261 64
+ 2208 15461
= 15462 1080
= 1 9757
refl 640
law 15465
subst 15464 640 127 1831 15466
subst 8722 127 640 15467 8724
* 9757 5
+ 2261 15469
+ 2208 15470
* 9757 1
= 15471 15472
= 1 5046
refl 113
law 15475
subst 15474 113 17 1831 15476
subst 5474 17 113 15477 5482
= 15471 1
+ 1393 935
+ 3448 15480
+ 64 15481
* 640 113
* 9757 5046
= 1 15484
= 15484 1
+ 5 389
* 15487 4997
+ 17 260
* 15489 15413
= 15490 1
+ 64 1393
+ 3448 935
+ 15492 15493
+ 10593 2261
+ 975 6274
+ 15495 15496
= 15497 1
+ 1393 15493
+ 64 15499
+ 2261 15496
+ 10593 15501
= 15502 10611
+ 2261 3424
+ 975 2262
= 15504 15505
spec 12895 3448 12896
spec 15506 935 15507
refl 15500
law 15509
subst 15503 15499 15481 15508 15510
+ 15495 1
+ 10593 2262
= 15512 15513
spec 10721 1393 10722
spec 15514 15493 15515
subst 15498 15500 15482 15511 15516
* 5 4997
* 389 4997
+ 15518 15519
* 17 15413
* 260 15413
+ 15521 15522
= 15523 1
+ 15492 15519
+ 15495 15522
= 15526 15512
= 15522 1
+ 4136 1160
+ 10423 2208
= 15530 1
+ 3448 1160
+ 975 2208
= 15533 3424
spec 10430 112 10431
refl 15532
law 15536
subst 15534 1160 935 15535 15537
+ 1 2208
= 15530 15539
refl 15529
law 15541
subst 15540 4136 3448 10432 15542
subst 15531 15532 15493 15538 15543
* 260 8
+ 10423 10429
= 15545 15546
* 683 8
* 683 5
+ 15549 13013
= 15548 15550
all 15551
spec 74 389 1831
spec 15552 1 15553
spec 15547 112 15554
subst 15528 15529 15493 15544 15555
refl 15525
law 15557
subst 15527 15519 15493 15556 15558
+ 1 15522
= 15523 15560
= 15521 1
+ 59 1393
+ 69 2261
= 15564 2263
refl 15563
law 15566
subst 15565 59 64 11956 15567
spec 9979 1 9980
spec 72 112 15569
subst 15562 15563 15492 15568 15570
refl 15520
law 15572
subst 15561 15518 15492 15571 15573
subst 15524 15525 15494 15559 15574
* 15489 1
+ 70 10429
= 15576 15577
* 135 1
+ 435 59
= 15579 15580
all 15581
spec 80 5 1831
spec 15582 389 15583
spec 15578 4997 15584
subst 15491 15520 15494 15575 15585
subst 15491 15494 15482 15517 15586
* 15487 113
* 15489 5046
= 15589 15576
refl 15588
law 15591
subst 15590 113 4997 15059 15592
* 1 5046
= 15484 15594
spec 10071 5 10072
refl 15483
law 15597
subst 15595 640 15487 15596 15598
subst 15486 15588 15488 15593 15599
subst 15486 15488 15482 15587 15600
subst 15485 15483 15482 15601 15598
+ 3448 1393
+ 64 15603
+ 935 15604
+ 975 2261
+ 10593 15606
+ 6274 15607
= 15608 1
+ 935 15603
+ 64 15610
+ 6274 15606
+ 10593 15612
= 15613 10611
= 15612 1
+ 935 1393
+ 3448 15616
+ 6274 2261
+ 975 15618
= 15619 3424
+ 6274 1
+ 1 6274
= 15621 15622
spec 15 935 1831
spec 15623 1393 15624
refl 15617
law 15626
subst 15620 15616 15480 15625 15627
+ 6274 3424
+ 975 15621
= 15629 15630
+ 6301 8
+ 6301 1
+ 5 15633
= 15632 15634
all 15635
spec 34 935 1831
spec 15636 3448 15637
spec 15631 1393 15638
subst 15615 15617 15481 15628 15639
refl 15611
law 15641
subst 15614 15610 15481 15640 15642
+ 6274 10611
+ 10593 15621
= 15644 15645
spec 15636 64 15637
spec 15646 15603 15647
subst 15609 15611 15482 15643 15648
* 640 1
+ 1393 15650
+ 935 15651
+ 6274 15470
= 15653 15621
= 15470 1
+ 64 3448
+ 1393 15656
+ 10593 975
+ 2261 15658
= 15659 1
+ 1393 3448
+ 64 15661
+ 2261 975
+ 10593 15663
= 15664 10611
spec 2264 3448 2265
refl 15662
law 15667
subst 15665 15661 15603 15666 15668
+ 2261 10611
= 15670 15513
spec 12895 64 12896
spec 15671 3448 15672
subst 15660 15662 15604 15669 15673
= 15470 2262
= 15469 1
* 15487 1
* 15489 5
= 15678 1
+ 59 4136
+ 69 10423
= 15681 1
+ 64 4136
+ 10593 10423
= 15684 10611
refl 15683
law 15686
subst 15685 4136 3448 10432 15687
= 15681 10436
refl 15680
law 15690
subst 15689 59 64 11956 15691
subst 15682 15683 15656 15688 15692
spec 15578 1 15584
subst 15679 15680 15656 15693 15694
= 15469 64
refl 15650
law 15697
subst 15696 640 15487 15596 15698
subst 15676 15677 15656 15695 15699
refl 15651
law 15701
subst 15675 15650 15656 15700 15702
subst 15655 15657 15604 15674 15703
refl 15652
law 15705
subst 15654 15651 15604 15704 15706
+ 1 15470
= 15471 15708
+ 1160 15651
refl 15710
law 15711
subst 15709 1160 935 15535 15712
subst 15479 15652 15605 15707 15713
subst 15479 15605 15482 15649 15714
subst 15479 15482 15483 15602 15715
subst 15473 113 17 15478 15716
subst 15463 640 127 15468 15717
mp 15459 15460 15718
intro 15719
mp 15456 1831 15720
intro 15721
gen 15722
mp 116 1831 15723
intro 15724
dne 15725
mp 15452 1831 15726
intro 15727
gen 15728
mp 131 1831 15729
intro 15730
dne 15731
intro 15732
intro 15733
gen 15734
gen 15735
gen 15736
gen 15737
mp 158 15448 15738
intro 15739
+ 4961 1
= 15741 133
imp 15742 89
all 15743
imp 15744 89
+ 1163 1
= 15746 4961
imp 15747 89
all 15748
imp 15749 89
+ 4961 8
= 15751 133
spec 15748 8 1831
+ 1163 18
= 15754 4997
+ 9757 1
= 15754 15756
= 15754 1
+ 5 5021
+ 1 15759
+ 640 113
+ 9757 5046
= 1 15762
= 15762 1
+ 15487 4997
+ 15489 15413
= 15766 1
+ 1 5021
+ 5 15768
spec 32 5021 10218
+ 389 4997
+ 5 15771
+ 260 15413
+ 17 15773
= 15774 25
= 15773 1
+ 1 4961
+ 5 1163
= 15778 8
spec 10071 112 10072
refl 15777
law 15781
subst 15779 4961 5021 15780 15782
+ 683 8
+ 5 1737
= 15784 15785
all 15786
spec 34 389 1831
spec 15787 1 15788
spec 4988 112 15789
subst 15776 15777 15768 15783 15790
refl 15772
law 15792
subst 15775 15771 15768 15791 15793
+ 15489 1
+ 17 1642
= 15795 15796
spec 9869 389 9870
spec 15797 4997 15798
subst 15767 15772 15769 15794 15799
subst 15767 15769 15760 15770 15800
+ 15487 113
+ 15489 5046
= 15803 15795
refl 15802
law 15805
subst 15804 113 4997 15059 15806
+ 1 5046
= 15762 15808
refl 15761
law 15810
subst 15809 640 15487 15596 15811
subst 15764 15802 15765 15807 15812
subst 15764 15765 15760 15801 15813
subst 15763 15761 15760 15814 15811
+ 5021 13
+ 127 260
+ 15817 9920
= 15818 1
+ 1 15487
+ 112 15820
+ 5 15489
+ 127 15822
= 15823 1
+ 112 15487
+ 1 15825
+ 127 15489
+ 5 15827
= 15828 8
+ 127 25
= 15830 15399
spec 10358 5 10359
spec 15831 389 15832
refl 15826
law 15834
subst 15829 15825 15759 15833 15835
spec 5030 15487 10366
subst 15824 15826 15760 15836 15837
+ 389 13
+ 112 15839
+ 260 9920
+ 127 15841
= 15842 128
= 15841 1
+ 1 640
+ 5 9757
= 15846 8
refl 15845
law 15848
subst 15847 640 15487 15596 15849
spec 4988 5 15789
subst 15844 15845 15820 15850 15851
refl 15840
law 15853
subst 15843 15839 15820 15852 15854
+ 15817 1
+ 127 1642
= 15856 15857
+ 640 1
= 15859 10355
all 15860
spec 23 112 1831
spec 15861 389 15862
spec 15858 13 15863
subst 15819 15840 15821 15855 15864
subst 15819 15821 15760 15838 15865
+ 5021 8
+ 15817 18
= 15868 15856
refl 15867
law 15870
subst 15869 8 13 10160 15871
+ 1 18
= 15754 15873
refl 15751
law 15875
subst 15874 4961 5021 15780 15876
subst 15758 15867 15816 15872 15877
subst 15758 15816 15760 15866 15878
subst 15758 15760 15761 15815 15879
subst 15757 113 17 15478 15880
subst 15755 640 127 15468 15881
mp 15752 15753 15882
intro 15883
mp 15750 1831 15884
intro 15885
gen 15886
mp 116 1831 15887
intro 15888
dne 15889
mp 15745 1831 15890
intro 15891
gen 15892
mp 131 1831 15893
intro 15894
dne 15895
intro 15896
intro 15897
gen 15898
gen 15899
gen 15900
gen 15901
mp 145 15740 15902
intro 15903
= 5028 17
spec 14951 8 1831
+ 389 18
= 15907 1
= 15907 13
= 1 7379
subst 15910 5046 112 1831 7509
refl 112
law 15912
subst 11706 112 5046 15911 15913
+ 1 15413
+ 7379 5
= 1 15916
= 15916 1
+ 7692 5
= 15919 1
+ 5 2445
spec 32 127 10218
+ 17 640
= 15923 25
spec 4977 1 4978
refl 5029
law 15926
subst 15924 128 2445 15925 15927
+ 7692 1
+ 17 1277
= 15929 15930
spec 9869 127 9870
spec 15931 1 15932
subst 15920 5029 15921 15928 15933
subst 15920 15921 15915 15922 15934
= 15916 13
spec 4977 5 4978
refl 5047
law 15938
subst 15936 5046 15413 15937 15939
subst 15918 15422 15915 15935 15940
subst 15917 5047 15915 15941 15939
+ 127 13
+ 389 9920
= 15944 1
+ 5 7379
= 15946 8
refl 15808
law 15948
subst 15947 5046 15413 15937 15949
spec 4989 1 4990
spec 10357 5 15951
subst 15945 15808 15915 15950 15952
= 15907 1277
refl 5028
law 15955
subst 15954 8 13 10160 15956
subst 15908 15943 15915 15953 15957
subst 15908 15915 5047 15942 15958
subst 15909 5046 112 15914 15959
subst 15908 113 17 15478 15960
mp 15905 15906 15961
intro 15962
mp 14953 1831 15963
intro 15964
gen 15965
mp 116 1831 15966
intro 15967
dne 15968
mp 9424 1831 15969
intro 15970
gen 15971
mp 116 1831 15972
intro 15973
dne 15974
intro 15975
intro 15976
gen 15977
gen 15978
gen 15979
mp 126 15904 15980
intro 15981
= 2067 1
spec 106 0 1831
= 4750 1
subst 15985 5 1 1831 12474
mp 15983 15984 15986
intro 15987
intro 15988
gen 15989
gen 15990
mp 111 15982 15991
intro 15992
= 2059 193
spec 100 51 1831
= 1 6
subst 15996 193 233 2089 15210
subst 2064 233 193 15997 2061
mp 15994 15995 15998
intro 15999
gen 16000
mp 103 15993 16001
intro 16002
spec 95 1 1831
spec 3 1 1831
mp 3 16004 16005
intro 16006
gen 16007
mp 98 16003 16008
intro 16009
= 2065 1
spec 90 0 1831
mp 16011 16012 2071
intro 16013
gen 16014
mp 93 16010 16015
intro 16016
* 69 193
* 5 193
* 17 16019
= 16018 16020
imp 84 16021
all 16022
* 59 0
* 1 0
* 5 16025
= 16024 16026
ind 84
* 69 0
= 16029 1
* 5 0
= 14879 70
= 1 16031
mul0 1
law 16034
refl 16025
law 16036
subst 16033 16025 0 16035 16037
refl 16031
law 16039
subst 16032 0 16025 16038 16040
= 1 14879
mul0 5
law 16043
subst 16042 16031 0 16044 16040
subst 3185 16031 16026 16041 16045
mul0 59
law 16047
subst 16030 0 16026 16046 16048
mp 16027 16028 16049
* 518 6
= 16051 1
+ 82 69
* 518 5
+ 16054 518
= 16055 1
+ 83 69
+ 13120 518
= 16058 1
+ 59 5
* 17 16060
+ 69 17
* 112 16062
= 16063 435
* 17 6
= 1 16065
mulS 5 1
law 16067
refl 16019
law 16069
subst 16066 16019 16060 16068 16070
refl 16061
law 16072
subst 16064 16060 16019 16071 16073
= 1 16063
+ 69 1
* 112 16076
+ 13120 435
= 16077 16078
spec 10787 59 10788
spec 16079 5 16080
subst 16075 16061 16057 16081 16073
subst 16059 16061 16020 16074 16082
= 16055 12255
refl 16053
law 16085
subst 16084 82 83 1831 16086
subst 16056 16057 16020 16083 16087
mulS 69 1
law 16089
subst 16052 16053 16020 16088 16090
intro 16091
gen 16092
mp 16023 16050 16093
gen 16094
gen 16095
mp 87 16017 16096
intro 16097
+ 112 17
* 16099 5
= 16100 1
* 1 18
* 5 16099
= 16103 1
+ 2040 64
+ 1393 10593
= 16106 1
+ 70 64
+ 148 10593
= 16109 2093
spec 66 1 1831
spec 65 5 16111
refl 16108
law 16113
subst 16110 64 59 16112 16114
+ 1 10593
= 16106 16116
spec 65 17 16111
refl 16105
law 16119
subst 16117 2040 70 16118 16120
subst 16107 16108 77 16115 16121
* 5 113
+ 1393 59
= 16123 16124
spec 73 17 10015
spec 16125 5 16126
subst 16104 16105 77 16122 16127
* 16099 1
* 1 16099
= 16129 16130
spec 66 18 1831
spec 16131 1 16132
subst 16101 16102 77 16128 16133
gen 16134
gen 16135
gen 16136
mp 81 16098 16137
intro 16138
* 17 15234
* 17 193
+ 69 16141
= 16140 16142
imp 72 16143
all 16144
* 5 2065
+ 59 16031
= 16146 16147
ind 72
* 17 2067
= 16150 1
= 69 1
+ 59 0
+ 69 0
= 16154 16076
refl 16153
law 16156
subst 16155 0 16031 16045 16157
= 1 16154
add0 59
law 16160
subst 16159 16153 59 16161 16157
subst 16152 16153 16147 16158 16162
= 16150 70
refl 16146
law 16165
subst 16164 2065 1 2071 16166
subst 16151 59 16147 16163 16167
mp 16148 16149 16168
* 112 15248
= 16170 1
* 17 9
s 18
* 112 16173
= 16174 1
+ 68 17
* 112 18
+ 16177 112
= 16178 1
+ 71 17
+ 518 148
+ 16181 112
= 16182 1
+ 70 17
+ 69 16184
+ 148 112
+ 518 16186
+ 518 1
= 16187 16188
* 112 6
= 1 16190
mulS 17 1
law 16192
refl 16141
law 16194
subst 16191 16141 16184 16193 16195
refl 16185
law 16197
subst 16189 16184 16141 16196 16198
+ 16181 1
+ 518 2093
= 16200 16201
+ 4625 5
+ 16203 1
+ 4625 8
= 16204 16205
all 16206
spec 23 69 1831
spec 16207 70 16208
spec 16202 17 16209
subst 16183 16185 16142 16199 16210
= 16178 4997
refl 16176
law 16213
subst 16212 68 71 1831 16214
subst 16179 16180 16142 16211 16215
mulS 17 8
law 16217
subst 16175 16176 16142 16216 16218
= 16170 435
addS 5 1
law 16221
refl 16140
law 16223
subst 16220 15234 9 16222 16224
subst 16171 16172 16142 16219 16225
intro 16226
gen 16227
mp 16145 16169 16228
gen 16229
gen 16230
mp 75 16139 16231
intro 16232
= 16019 13980
imp 65 16234
all 16235
= 16025 48
ind 65
= 16031 1
* 0 5
= 1 16240
spec 49 1 1831
refl 48
law 16243
subst 16241 48 0 16242 16244
subst 16239 0 48 16245 16035
mp 16237 16238 16246
= 16065 1
= 16062 1
+ 64 5
* 6 17
= 1 16251
spec 62 1 1831
spec 61 5 16253
refl 13980
law 16255
subst 16252 13980 16250 16254 16256
= 16062 42
refl 16060
law 16259
subst 16258 59 64 1831 16260
subst 16249 16250 13980 16257 16261
subst 16248 16060 13980 16262 16068
intro 16263
gen 16264
mp 16236 16247 16265
gen 16266
mp 67 16233 16267
intro 16268
* 6 193
+ 16019 193
= 16270 16271
imp 61 16272
all 16273
+ 16025 0
= 14104 16275
ind 61
= 14108 1
+ 16031 0
= 1 16279
add0 16025
law 16281
refl 16275
law 16283
subst 16280 16275 16025 16282 16284
subst 3185 16025 16275 16285 16038
subst 16278 0 16275 16286 14112
mp 16276 16277 16287
* 168 6
= 16289 1
+ 12701 168
= 16291 1
+ 60 6
+ 69 5
+ 16294 168
= 16295 1
+ 60 5
s 16297
+ 16294 17
s 16299
= 16300 1
+ 16060 1
s 16302
+ 16062 5
s 16304
= 16305 1
+ 16060 193
+ 16062 6
= 16308 15236
refl 16307
law 16310
subst 16309 16060 16019 16071 16311
= 1 16308
addS 16060 1
law 16314
subst 16313 16307 16303 16315 16311
subst 16306 16307 16271 16312 16316
= 16300 193
+ 16294 1
+ 16076 5
= 16319 16320
+ 610 1
+ 16188 5
= 16322 16323
all 16324
spec 29 59 1831
spec 16325 1 16326
spec 16321 5 16327
refl 16298
law 16329
subst 16318 16297 16302 16328 16330
subst 16301 16303 16271 16317 16331
addS 60 5
law 16333
subst 16296 16298 16271 16332 16334
= 16291 15240
subst 16336 58 60 1831 14232
subst 16292 16293 16271 16335 16337
mulS 6 1
law 16339
subst 16290 14230 16271 16338 16340
intro 16341
gen 16342
mp 16274 16288 16343
gen 16344
mp 63 16269 16345
intro 16346
* 51 193
= 16348 193
imp 56 16349
all 16350
* 51 0
= 16352 0
ind 56
mul0 51
law 16355
mp 16353 16354 16356
* 51 6
= 16358 1
+ 55 51
+ 245 51
= 16361 1
+ 55 0
s 16363
+ 245 0
s 16365
= 16366 1
subst 2081 55 1 1831 2084
= 16366 193
add0 55
law 16370
refl 16364
law 16372
subst 16369 16363 55 16371 16373
subst 16367 2048 193 16368 16374
addS 55 0
law 16376
subst 16362 16364 193 16375 16377
mulS 51 1
law 16379
subst 16359 16360 193 16378 16380
intro 16381
gen 16382
mp 16351 16357 16383
mp 57 16347 16384
intro 16385
= 9962 1
+ 16025 1
+ 16031 5
= 16389 1
= 16389 13
refl 16388
law 16392
subst 16391 16025 0 16035 16393
subst 16390 2 1 16005 16394
mulS 1 0
law 16396
subst 16387 16388 1 16395 16397
gen 16398
mp 54 16386 16399
intro 16400
* 0 193
= 16402 0
imp 49 16403
all 16404
* 0 0
= 16406 0
ind 49
mul0 0
law 16409
mp 16407 16408 16410
* 0 6
= 16412 1
+ 48 0
+ 16240 0
= 16415 1
add0 48
law 16417
subst 16416 48 0 1831 16418
mulS 0 1
law 16420
subst 16413 16414 0 16419 16421
intro 16422
gen 16423
mp 16405 16411 16424
mp 50 16401 16425
intro 16426
= 113 25
imp 16428 5470
= 128 8
= 127 5
imp 16430 16431
all 16432
spec 40 17 1831
spec 16433 5 16434
spec 16429 1 16435
= 135 1
= 15296 1
spec 14 5 2060
subst 16438 13 8 16439 1831
subst 16437 42 8 16440 15332
mp 36 16436 16441
intro 16442
gen 16443
gen 16444
gen 16445
mp 47 16427 16446
intro 16447
+ 17 193
= 16449 15234
imp 16450 37
imp 38 16451
all 16452
= 2067 2065
imp 16454 104
ind 38
subst 15985 2065 1 2071 1831
subst 2614 2067 1 16457 15253
intro 16458
mp 16455 16456 16459
= 15291 9
inj 25 8
law 16462
+ 112 6
= 16464 1
subst 16465 15234 9 16222 1831
= 1 16464
addS 17 1
law 16468
refl 16449
law 16470
subst 16467 16449 15291 16469 16471
subst 15294 16449 9 16466 16472
mp 16461 16463 16473
mp 36 1831 16474
intro 16475
intro 16476
gen 16477
mp 16453 16460 16478
gen 16479
gen 16480
mp 41 16448 16481
intro 16482
+ 112 18
= 16484 1
+ 16099 5
= 16486 1
+ 9920 1
+ 17 112
+ 16489 1
= 16490 10638
spec 9869 17 9870
spec 16491 1 16492
= 16486 13
spec 4998 5 4999
refl 19
law 16496
subst 16494 18 9920 16495 16497
subst 16487 16488 31 16493 16498
= 1 16486
+ 16099 1
= 16501 10637
spec 5049 5 5050
spec 16502 1 16503
subst 16500 19 20 16504 16497
subst 16485 19 31 16499 16505
gen 16506
gen 16507
gen 16508
mp 35 16483 16509
intro 16510
+ 17 13
+ 135 17
= 1 16513
spec 5049 1 5050
spec 9868 5 16515
refl 26
law 16517
subst 16514 26 16512 16516 16518
= 16484 113
refl 20
law 16521
subst 16520 8 13 10160 16522
subst 16485 16512 26 16519 16523
subst 16487 20 26 16524 16504
gen 16525
gen 16526
gen 16527
mp 30 16511 16528
intro 16529
+ 18 193
+ 17 15234
= 16531 16532
imp 21 16533
all 16534
+ 8 0
+ 5 2065
= 16536 16537
ind 21
+ 18 0
= 16540 1
= 18 25
= 1 2067
refl 2065
law 16544
subst 16543 2065 1 2071 16545
refl 8
law 16547
subst 16542 1 2065 16546 16548
add0 8
law 16550
subst 16541 8 16537 16549 16551
mp 16538 16539 16552
+ 16099 6
= 16554 1
s 19
s 16486
= 16557 1
s 20
s 16484
= 16560 1
+ 17 9
+ 112 16173
= 16563 113
= 1 15248
subst 16565 15234 9 16222 15264
refl 16562
law 16567
subst 16564 9 15234 16566 16568
= 1 16563
addS 17 8
law 16571
subst 16570 16562 16559 16572 16568
subst 16561 16562 16532 16569 16573
= 16557 193
refl 16556
law 16576
subst 16575 19 20 1831 16577
subst 16558 16559 16532 16574 16578
addS 18 1
law 16580
subst 16555 16556 16532 16579 16581
intro 16582
gen 16583
mp 16535 16553 16584
gen 16585
gen 16586
mp 24 16530 16587
intro 16588
= 15234 12445
imp 14 16590
all 16591
= 2065 2
ind 14
+ 0 5
= 1 16595
refl 2
law 16597
subst 16596 2 1 16005 16598
subst 15983 1 2 16599 2071
mp 16593 16594 16600
= 16173 1
s 13
= 1 12448
spec 11 1 1831
spec 10 5 16605
subst 16604 12445 16603 16606 12495
= 16173 193
refl 9
law 16609
subst 16608 8 13 1831 16610
subst 16602 16603 12445 16607 16611
subst 15249 9 12445 16612 16222
intro 16613
gen 16614
mp 16592 16601 16615
gen 16616
mp 16 16589 16617
intro 16618
+ 6 193
s 15234
= 16620 16621
imp 10 16622
all 16623
+ 193 0
= 16625 2066
ind 10
+ 6 0
= 16628 1
subst 15188 1 2065 16546 15210
add0 193
law 16631
subst 16629 193 2066 16630 16632
mp 16626 16627 16633
+ 168 6
= 16635 1
s 7
s 12451
= 16638 1
s 9
s 16173
= 16641 193
refl 16640
law 16643
subst 16642 9 15234 16566 16644
= 16638 193
refl 16637
law 16647
subst 16646 7 9 1831 16648
subst 16639 16640 16621 16645 16649
addS 6 1
law 16651
subst 16636 16637 16621 16650 16652
intro 16653
gen 16654
mp 16624 16634 16655
gen 16656
mp 12 16619 16657
intro 16658
+ 0 193
= 16660 193
imp 3 16661
all 16662
+ 0 0
= 16664 0
ind 3
add0 0
law 16667
mp 16665 16666 16668
+ 0 6
= 16670 1
s 2
s 16595
= 16673 193
refl 16672
law 16675
subst 16674 2 1 1831 16676
addS 0 1
law 16678
subst 16671 16672 193 16677 16679
intro 16680
gen 16681
mp 16663 16669 16682
mp 4 16659 16683"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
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
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) ∧ (∃ n5 : Nat, (((Nat.succ n2) + n5) = (n4 * n0)))))))))) → (n3 = n1)))))))) :=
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
