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
s 2
v n0
+ 3 4
v n1
= 5 6
bot
imp 7 8
all 9
imp 10 8
+ 2 4
* 1 6
s 13
= 12 14
imp 15 8
all 16
imp 17 8
v n2
* 4 14
+ 20 1
= 19 21
imp 22 8
all 23
imp 24 8
imp 25 8
imp 18 26
imp 27 8
s 19
+ 29 4
v n6
= 30 31
imp 32 8
all 33
imp 34 8
s 6
+ 36 4
v n3
* 29 38
s 39
= 37 40
imp 41 8
all 42
imp 43 8
v n4
* 4 40
+ 46 6
= 45 47
imp 48 8
all 49
imp 50 8
imp 51 8
imp 44 52
imp 53 8
* 29 6
s 55
+ 56 4
s 29
* 58 38
s 59
= 57 60
imp 61 8
all 62
imp 63 8
* 4 60
+ 65 55
= 45 66
imp 67 8
all 68
imp 69 8
imp 70 8
imp 64 71
imp 72 8
imp 54 73
imp 35 74
all 75
all 76
s 38
+ 78 4
s 45
* 80 6
s 81
= 79 82
imp 83 8
all 84
imp 85 8
* 4 82
+ 87 38
= 19 88
imp 89 8
all 90
imp 91 8
imp 92 8
imp 86 93
imp 94 8
imp 95 8
imp 77 96
imp 97 8
imp 98 8
imp 28 99
imp 100 8
imp 101 8
all 102
imp 103 8
imp 104 8
all 105
imp 106 8
= 30 6
imp 108 8
all 109
imp 110 8
imp 107 111
all 112
imp 11 113
all 114"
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
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
* 173 117
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 253 1
+ 258 5
= 259 132
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 1 253
+ 267 5
= 132 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 257 273
imp 274 89
imp 266 275
all 276
all 277
all 278
all 279
imp 275 89
all 281
imp 282 89
all 283
all 284
all 285
= 7 17
imp 287 89
all 288
imp 289 89
imp 205 290
all 291
all 292
s 132
+ 294 1
v n5
s 296
= 295 297
imp 298 89
all 299
imp 300 89
* 294 5
+ 302 117
= 303 296
* 294 1
+ 305 17
= 306 296
imp 307 209
imp 304 308
imp 301 309
all 310
all 311
all 312
all 313
all 314
all 315
= 174 233
imp 317 89
all 318
imp 319 89
+ 238 17
= 321 132
imp 322 89
all 323
imp 324 89
imp 325 89
imp 320 326
imp 327 89
= 239 132
imp 329 89
all 330
imp 331 89
imp 332 89
imp 237 333
imp 334 89
imp 335 109
imp 328 336
all 337
all 338
all 339
all 340
imp 275 266
all 342
all 343
all 344
all 345
* 233 132
s 347
= 174 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 17
= 296 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 7 348
imp 362 89
all 363
imp 364 89
+ 353 5
= 296 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 365 371
imp 372 89
imp 373 109
imp 361 374
all 375
all 376
all 377
all 378
all 379
s 51
+ 381 1
* 51 5
s 383
= 382 384
imp 385 89
all 386
imp 387 89
* 1 384
+ 389 51
= 17 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
v n6
s 398
= 174 399
imp 400 89
all 401
imp 402 89
* 173 5
s 404
+ 405 1
s 173
* 407 117
s 408
= 406 409
imp 410 89
all 411
imp 412 89
* 1 409
+ 414 404
= 132 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 413 420
imp 421 89
imp 275 422
imp 403 423
all 424
all 425
+ 233 1
s 294
* 428 5
s 429
= 427 430
imp 431 89
all 432
imp 433 89
* 1 430
+ 435 117
= 17 436
imp 437 89
all 438
imp 439 89
imp 440 89
imp 434 441
imp 442 89
imp 443 89
imp 426 444
imp 445 89
imp 446 89
imp 397 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
v n7
= 174 456
imp 457 89
all 458
imp 459 89
imp 460 423
all 461
all 462
* 297 5
s 464
= 427 465
imp 466 89
all 467
imp 468 89
* 1 465
+ 470 117
= 17 471
imp 472 89
all 473
imp 474 89
imp 475 89
imp 469 476
imp 477 89
imp 478 89
imp 463 479
imp 480 89
imp 481 89
imp 397 482
imp 483 89
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
* 173 1
= 5 491
imp 492 89
imp 490 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 455 498
all 499
all 500
= 295 117
imp 502 89
all 503
imp 504 89
= 221 17
imp 506 89
all 507
imp 508 89
s 151
+ 510 1
= 511 153
imp 512 89
all 513
imp 514 89
imp 113 515
imp 509 516
imp 505 517
all 518
all 519
all 520
all 521
= 174 0
imp 523 89
all 524
imp 525 89
imp 526 423
all 527
all 528
= 427 384
imp 530 89
all 531
imp 532 89
+ 389 117
= 17 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 533 539
imp 540 89
imp 541 89
imp 529 542
imp 543 89
imp 544 89
imp 397 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
= 1 51
imp 553 554
all 555
= 221 69
imp 557 89
all 558
imp 559 89
imp 225 560
imp 509 561
all 562
all 563
= 174 398
imp 565 89
all 566
imp 567 89
imp 568 423
all 569
all 570
s 302
= 427 572
imp 573 89
all 574
imp 575 89
* 1 572
+ 577 117
= 17 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 576 583
imp 584 89
imp 585 89
imp 571 586
imp 587 89
imp 588 89
imp 397 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 597 225
all 598
all 599
= 25 69
imp 601 89
all 602
imp 603 89
imp 225 604
all 605
all 606
= 70 5
imp 608 89
all 609
imp 610 89
imp 197 113
imp 611 612
all 613
all 614
imp 109 611
all 616
all 617
= 295 465
imp 619 89
all 620
imp 621 89
+ 470 132
= 17 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 622 628
imp 629 89
imp 630 89
imp 463 631
imp 632 89
imp 633 89
imp 397 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 490 109
imp 642 643
all 644
all 645
all 646
* 117 1
= 648 17
imp 649 89
all 650
imp 651 89
= 648 69
imp 653 89
all 654
imp 655 89
imp 652 656
all 657
all 658
all 659
v n8
+ 661 398
= 174 662
imp 663 89
all 664
imp 665 89
imp 666 423
all 667
all 668
+ 398 132
s 670
* 671 5
s 672
= 427 673
imp 674 89
all 675
imp 676 89
* 1 673
+ 678 117
= 17 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 677 684
imp 685 89
imp 686 89
imp 669 687
imp 688 89
imp 689 89
imp 397 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
= 648 5
imp 699 89
all 700
imp 701 89
imp 698 702
all 703
all 704
imp 597 705
all 706
all 707
= 174 661
imp 709 89
all 710
imp 711 89
imp 712 423
all 713
all 714
* 399 5
s 716
= 295 717
imp 718 89
all 719
imp 720 89
* 1 717
+ 722 132
= 17 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 721 728
imp 729 89
imp 730 89
imp 715 731
imp 732 89
imp 733 89
imp 397 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 490 611
imp 742 743
all 744
all 745
imp 113 746
all 747
all 748
imp 490 113
imp 742 750
all 751
all 752
imp 113 753
all 754
all 755
imp 178 113
all 757
all 758
= 8 117
imp 760 89
all 761
imp 762 89
= 59 17
imp 764 89
all 765
imp 766 89
imp 763 767
imp 225 768
all 769
imp 126 89
imp 770 771
imp 772 89
imp 773 89
imp 225 774
imp 775 89
imp 776 89
all 777
imp 778 89
all 779
all 780
* 5 5
* 5 782
s 783
= 58 784
imp 785 89
all 786
imp 787 89
imp 225 788
all 789
* 117 17
* 791 59
* 153 70
= 792 793
all 794
all 795
all 796
all 797
= 221 132
imp 799 89
all 800
imp 801 89
= 8 132
imp 803 89
all 804
imp 805 89
= 59 296
imp 807 89
all 808
imp 809 89
imp 806 810
imp 225 811
all 812
= 25 117
imp 814 89
all 815
imp 816 89
* 173 296
s 818
* 819 5
* 233 296
s 821
* 822 1
s 823
= 820 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 290 831
imp 817 832
imp 813 833
imp 802 834
all 835
all 836
all 837
all 838
s 70
* 5 840
+ 841 1
* 17 842
s 843
s 69
* 845 840
= 844 846
all 847
all 848
all 849
= 59 117
imp 851 89
all 852
imp 853 89
imp 209 854
imp 225 855
all 856
= 7 117
imp 858 89
all 859
imp 860 89
* 6 132
s 862
* 863 1
* 348 17
s 865
= 864 866
imp 867 89
all 868
imp 869 89
imp 861 870
all 871
imp 872 89
all 873
imp 874 89
imp 857 875
imp 509 876
all 877
all 878
s 238
+ 791 5
* 880 881
+ 17 882
* 1 881
+ 884 17
* 885 233
+ 886 5
= 883 887
all 888
all 889
all 890
all 891
* 348 1
= 893 5
imp 894 89
all 895
imp 896 89
+ 296 5
= 898 354
imp 899 89
all 900
imp 901 89
imp 902 89
imp 352 903
imp 904 89
imp 897 905
imp 361 906
all 907
all 908
all 909
all 910
all 911
= 221 117
imp 913 89
all 914
imp 915 89
= 59 132
imp 917 89
all 918
imp 919 89
imp 763 920
imp 225 921
all 922
= 5 354
imp 924 89
all 925
imp 926 89
imp 927 89
imp 352 928
imp 929 89
= 174 296
imp 931 89
all 932
imp 933 89
* 173 398
s 935
= 7 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 5
= 456 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 117 942
imp 950 89
all 951
imp 952 89
imp 953 89
imp 940 954
imp 955 89
imp 949 956
imp 934 957
all 958
all 959
imp 960 89
imp 930 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 763 966
imp 923 967
imp 916 968
all 969
all 970
all 971
all 972
imp 275 806
all 974
all 975
all 976
all 977
= 133 5
imp 979 89
all 980
imp 981 89
* 173 132
s 983
= 7 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 5
= 117 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
imp 949 997
imp 934 998
all 999
all 1000
imp 1001 89
all 1002
imp 1003 89
imp 982 1004
imp 770 1005
imp 225 1006
all 1007
all 1008
all 1009
all 1010
* 173 456
s 1012
= 7 1013
imp 1014 89
all 1015
imp 1016 89
* 1 1013
+ 1018 5
= 661 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1017 1024
imp 1025 89
imp 1026 275
imp 568 1027
all 1028
all 1029
imp 1030 89
imp 585 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
all 1039
all 1040
all 1041
all 1042
* 173 661
s 1044
= 7 1045
imp 1046 89
all 1047
imp 1048 89
v n9
* 1 1045
+ 1051 5
= 1050 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1049 1057
imp 1058 89
imp 1059 949
imp 934 1060
all 1061
all 1062
= 174 117
imp 1064 89
all 1065
imp 1066 89
= 296 990
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 988 1072
imp 1073 89
imp 1074 949
imp 1067 1075
imp 1063 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
* 294 117
s 1085
+ 1086 1
= 1087 430
imp 1088 89
all 1089
imp 1090 89
+ 435 1085
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 426 1100
imp 1101 89
imp 1102 89
imp 397 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 597 1111
all 1112
all 1113
= 427 717
imp 1115 89
all 1116
imp 1117 89
+ 722 117
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1118 1124
imp 1125 89
imp 1126 89
imp 715 1127
imp 1128 89
imp 1129 89
imp 397 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 191
imp 642 1139
all 1140
all 1141
imp 290 1142
imp 225 1143
all 1144
all 1145
imp 397 89
imp 529 1147
imp 1148 89
imp 1149 89
imp 397 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
= 174 51
imp 1159 89
all 1160
imp 1161 89
imp 1162 423
all 1163
all 1164
* 381 5
s 1166
= 382 1167
imp 1168 89
all 1169
imp 1170 89
* 1 1167
+ 1172 51
= 17 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1171 1178
imp 1179 89
imp 1180 89
imp 1165 1181
imp 1182 89
imp 1183 89
imp 397 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
= 17 198
imp 1193 89
all 1194
hyp
spec 226 5 1196
s 381
+ 1198 1
= 1199 17
imp 1200 89
all 1201
imp 1202 89
= 221 1198
imp 1204 89
all 1205
imp 1206 89
= 1199 5
imp 1208 89
all 1209
imp 1210 89
imp 1211 225
imp 1207 1212
imp 113 225
imp 509 1214
all 1215
spec 130 51 1196
spec 1216 1198 1217
spec 1213 5 1218
+ 51 381
= 1220 1198
spec 1205 381 1196
= 1220 1
+ 51 51
+ 51 1224
= 1 1198
= 1198 1
+ 1224 51
+ 1224 1
+ 51 221
= 1229 1230
+ 51 5
+ 1232 1
+ 51 8
= 1233 1234
all 1235
spec 23 51 1196
spec 1236 51 1237
spec 1231 51 1238
s 1224
= 1 1228
= 1228 1
+ 1224 0
s 1243
= 1244 198
add0 1224
law 1246
refl 1244
law 1248
subst 1245 1243 1224 1247 1249
addS 1224 0
law 1251
subst 1242 1244 1240 1250 1252
refl 1228
law 1254
subst 1241 1228 1240 1253 1255
= 1198 198
= 1 1224
= 1224 1
+ 51 0
s 1260
= 1261 198
add0 51
law 1263
refl 1261
law 1265
subst 1262 1260 51 1264 1266
addS 51 0
law 1268
subst 1259 1261 381 1267 1269
refl 1224
law 1271
subst 1258 1224 381 1270 1272
refl 1198
law 1274
subst 1257 381 1224 1273 1275
subst 1227 1240 1228 1256 1276
subst 1227 1228 1225 1239 1277
subst 1226 1198 1225 1278 1275
= 1220 221
refl 1220
law 1281
subst 1280 381 1224 1273 1282
subst 1223 1225 1198 1279 1283
mp 1221 1222 1284
intro 1285
mp 1207 1219 1286
mp 1203 1287 1196
mp 509 1197 1288
= 427 17
imp 1290 89
all 1291
imp 1292 89
= 17 58
imp 1294 89
imp 597 1295
imp 1296 89
imp 1297 89
all 1298
= 174 297
imp 1300 89
all 1301
imp 1302 89
imp 1303 423
all 1304
all 1305
s 233
* 1307 5
s 1308
= 295 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 132
= 17 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 89
imp 1306 1323
imp 1324 89
imp 1325 89
imp 397 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
spec 500 1 1196
spec 499 5 1335
imp 934 423
all 1337
all 1338
+ 297 1
* 233 5
s 1341
= 1340 1342
imp 1343 89
all 1344
imp 1345 89
* 1 1342
+ 1347 296
= 17 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1346 1353
imp 1354 89
imp 1355 89
imp 1339 1356
imp 1357 89
imp 1358 89
imp 397 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
subst 1367 17 198 1196 1196
mp 1334 1336 1368
= 7 132
imp 1370 89
all 1371
imp 1372 89
= 1 132
refl 117
law 1375
subst 1374 117 6 1196 1376
+ 1307 1
= 1378 5
imp 1379 89
all 1380
imp 1381 89
* 1 6
* 5 173
= 1384 1
= 1 117
refl 17
law 1387
subst 1386 17 58 1196 1388
+ 1 64
= 1 404
= 404 1
* 1232 1
+ 51 17
* 1394 5
= 1395 1
+ 55 59
+ 383 69
= 1398 1
+ 1 59
+ 5 69
= 1401 8
* 1 17
= 70 1403
spec 66 5 1196
spec 1404 1 1405
refl 1400
law 1407
subst 1402 59 64 1406 1408
+ 1 69
= 1398 1410
spec 56 1 1196
refl 1397
law 1413
subst 1411 55 1 1412 1414
subst 1399 1400 1390 1409 1415
* 1394 1
+ 55 70
= 1417 1418
= 1393 1397
all 1420
spec 80 51 1196
spec 1421 5 1422
spec 1419 1 1423
subst 1396 1397 1390 1416 1424
= 404 64
= 173 1
+ 5 51
= 25 42
spec 15 5 1196
spec 1429 51 1430
+ 17 51
= 1 1432
= 1432 1
+ 5 0
s 1435
+ 17 0
s 1437
= 1438 198
add0 5
law 1440
refl 1436
law 1442
subst 1439 1435 5 1441 1443
addS 5 0
law 1445
subst 1434 1436 6 1444 1446
refl 1428
law 1448
subst 1433 1428 6 1447 1449
subst 1427 1428 1232 1431 1450
refl 58
law 1452
subst 1426 6 1232 1451 1453
subst 1392 1393 1390 1425 1454
subst 1391 58 1390 1455 1453
* 1 1232
* 5 1394
= 1458 1
+ 52 64
* 5 51
* 5 17
+ 1461 1462
+ 1 1462
= 1463 1464
spec 53 1 1196
refl 1460
law 1467
subst 1465 52 1 1466 1468
* 5 221
+ 1461 59
= 1470 1471
spec 74 1 1196
spec 73 51 1473
spec 1472 5 1474
subst 1459 1460 1390 1469 1475
= 1384 59
refl 1383
law 1478
subst 1477 6 1232 1451 1479
subst 1385 1457 1390 1476 1480
subst 1385 1390 58 1456 1481
subst 1385 58 17 1389 1482
* 17 233
= 7 1484
imp 1485 89
all 1486
imp 1487 89
* 51 6
* 51 173
= 1490 1
= 1 173
refl 6
law 1493
subst 1492 6 1232 1451 1494
* 51 1232
* 51 1394
= 1497 1
* 51 51
+ 1499 383
* 51 17
+ 1499 1501
= 1502 1
+ 51 383
+ 51 1501
= 1505 221
spec 56 5 1196
refl 1504
law 1508
subst 1506 383 5 1507 1509
+ 1 1501
= 1502 1511
spec 56 51 1196
refl 1500
law 1514
subst 1512 1499 51 1513 1515
subst 1503 1504 1232 1510 1516
* 51 221
+ 1499 55
= 1518 1519
* 51 8
+ 383 55
= 1521 1522
all 1523
spec 74 51 1196
spec 1524 51 1525
spec 1520 5 1526
subst 1498 1500 1232 1517 1527
= 1490 55
refl 1489
law 1530
subst 1529 6 1232 1451 1531
subst 1491 1496 1232 1528 1532
subst 1491 1232 6 1495 1533
= 174 173
imp 1535 89
all 1536
imp 1537 89
= 221 173
imp 1539 89
all 1540
imp 1541 89
= 382 5
imp 1543 89
all 1544
imp 1545 89
= 382 17
imp 1547 89
all 1548
imp 1549 89
= 221 233
imp 1551 89
all 1552
imp 1553 89
= 427 5
imp 1555 89
all 1556
imp 1557 89
* 51 233
s 1559
+ 1560 1
= 1561 69
imp 1562 89
all 1563
imp 1564 89
imp 1558 1565
imp 1554 1566
imp 1550 1567
= 382 117
imp 1569 89
all 1570
imp 1571 89
s 1501
+ 1573 1
= 1574 153
imp 1575 89
all 1576
imp 1577 89
imp 113 1578
imp 509 1579
imp 1572 1580
all 1581
all 1582
spec 521 51 1196
spec 1583 1 1584
spec 1582 6 1585
spec 1568 6 1586
imp 490 1546
imp 1192 1588
= 295 1167
imp 1590 89
all 1591
imp 1592 89
+ 1172 132
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1593 1599
imp 1600 89
imp 1601 89
imp 1165 1602
imp 1603 89
imp 1604 89
imp 397 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 1139
all 1614
= 221 51
imp 1616 89
all 1617
imp 1618 89
= 174 1050
imp 1620 89
all 1621
imp 1622 89
imp 1623 423
all 1624
all 1625
s 456
* 1627 5
s 1628
= 427 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 117
= 17 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 1642 89
imp 1626 1643
imp 1644 89
imp 1645 89
imp 397 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 191
imp 642 1655
all 1656
all 1657
imp 861 1658
imp 225 1659
spec 1145 5 1196
spec 1660 51 1661
spec 231 0 1196
mp 1619 1662 1663
= 1199 173
imp 1665 89
all 1666
imp 1667 89
= 1199 6
imp 1669 89
all 1670
imp 1671 89
imp 1672 1546
spec 758 381 1196
spec 1673 5 1674
subst 1211 117 6 1196 1196
mp 1668 1675 1676
mp 1550 1664 1677
spec 1615 51 1678
spec 1589 1 1679
mp 1192 1680 1196
mp 597 1681 1196
mp 1546 1587 1682
spec 231 5 1196
mp 1542 1683 1684
spec 97 6 1196
mp 1538 1685 1686
subst 1488 1489 6 1534 1687
subst 1382 1383 17 1483 1688
subst 1373 6 117 1377 1689
intro 1690
mp 1294 1196 1196
intro 1692
intro 1693
mp 1296 1196 1694
intro 1695
dne 1696
mp 1294 1691 1697
intro 1698
mp 597 1196 1196
intro 1700
intro 1701
mp 1296 1196 1702
intro 1703
dne 1704
mp 597 1699 1705
intro 1706
mp 1297 1707 1196
mp 505 1196 1708
intro 1709
gen 1710
mp 1299 1369 1711
intro 1712
dne 1713
mp 1293 1196 1714
intro 1715
gen 1716
mp 1195 1289 1717
intro 1718
dne 1719
intro 1720
gen 1721
intro 1722
gen 1723
intro 1724
= 427 1167
imp 1726 89
all 1727
imp 1728 89
+ 1172 117
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1729 1735
imp 1736 89
imp 1737 89
imp 1165 1738
imp 1739 89
imp 1740 89
imp 397 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
* 51 117
s 1750
+ 1751 1
= 1752 1167
imp 1753 89
all 1754
imp 1755 89
+ 1172 1750
= 17 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 1764 89
imp 1165 1765
imp 1766 89
imp 1767 89
imp 397 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 553 1776
spec 1113 0 1196
spec 1777 51 1778
mp 1158 1779 1196
subst 1749 1499 51 1513 1780
mp 1192 1725 1781
intro 1782
= 51 390
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 388 1788
imp 1789 89
= 51 268
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 257 1795
imp 1796 89
= 51 415
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 413 1802
imp 1803 89
imp 1797 1804
imp 526 1805
all 1806
all 1807
imp 1790 89
imp 1808 1809
imp 1810 89
imp 1811 89
imp 1790 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
spec 1156 51 1196
s 1499
= 382 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 51
= 51 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
* 173 51
s 1833
= 7 1834
imp 1835 89
all 1836
imp 1837 89
* 1 1834
+ 1839 5
= 51 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1838 1845
imp 1846 89
* 407 51
s 1848
= 406 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 404
= 51 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1847 1862
imp 526 1863
all 1864
all 1865
imp 1832 89
imp 1866 1867
imp 1868 89
imp 1869 89
imp 1832 1870
imp 1871 89
spec 1815 51 1196
+ 381 0
= 1874 1819
spec 1821 0 1196
= 1874 1
= 1 1819
= 1819 1
= 1819 198
refl 1819
law 1881
subst 1880 1499 51 1513 1882
subst 1879 381 1224 1273 1883
subst 1878 1819 1224 1884 1882
+ 1 0
= 1874 1886
refl 1874
law 1888
subst 1887 381 1224 1273 1889
subst 1877 1243 1224 1247 1890
subst 1877 1224 1819 1885 1891
mp 1875 1876 1892
intro 1893
mp 1823 1196 1894
* 0 1819
+ 1896 51
= 51 1897
spec 1827 0 1196
= 1 1897
= 1897 1
+ 0 51
spec 3 51 1196
+ 1 51
= 1897 1904
= 1896 1
* 0 1224
spec 49 1224 1196
= 1896 48
refl 1896
law 1910
subst 1909 1819 1224 1884 1911
subst 1906 1907 0 1908 1912
refl 1897
law 1914
subst 1905 1896 0 1913 1915
subst 1901 1902 51 1903 1916
subst 1900 1897 51 1917 1915
mp 1898 1899 1918
intro 1919
mp 1829 1895 1920
intro 1921
mp 1832 1196 1922
= 174 17
imp 1924 89
all 1925
imp 1926 89
spec 186 5 1196
= 2 17
imp 1929 89
all 1930
imp 1931 89
= 427 0
imp 1933 89
all 1934
imp 1935 89
imp 102 1558
imp 1936 1937
= 295 17
imp 1939 89
all 1940
imp 1941 89
= 295 5
imp 1943 89
all 1944
imp 1945 89
imp 113 1946
imp 1942 1947
all 1948
spec 130 6 1196
spec 1949 0 1950
spec 1938 5 1951
mp 526 1952 1196
spec 102 5 1196
mp 1932 1953 1954
mp 1927 1928 1955
intro 1956
dne 1957
intro 1958
intro 1959
gen 1960
gen 1961
mp 1866 1196 1962
mp 1832 1963 1922
intro 1964
mp 1869 1923 1965
intro 1966
mp 1872 1873 1967
intro 1968
mp 1817 1818 1969
intro 1970
mp 1158 1783 1971
intro 1972
* 233 17
+ 1974 1
= 1975 5
imp 1976 89
all 1977
imp 1978 89
= 174 1974
imp 1980 89
all 1981
imp 1982 89
= 427 1085
imp 1984 89
all 1985
imp 1986 89
+ 1085 1
= 1988 5
imp 1989 89
all 1990
imp 1991 89
imp 1992 1558
imp 1987 1993
spec 1949 404 1950
spec 1994 1 1995
= 7 1085
imp 1997 89
all 1998
imp 1999 89
= 25 17
imp 2001 89
all 2002
imp 2003 89
= 382 233
imp 2005 89
all 2006
imp 2007 89
= 382 294
imp 2009 89
all 2010
imp 2011 89
= 1752 302
imp 2013 89
all 2014
imp 2015 89
imp 126 2016
imp 916 2017
imp 2012 2018
= 382 297
imp 2020 89
all 2021
imp 2022 89
= 1574 464
imp 2024 89
all 2025
imp 2026 89
imp 113 2027
imp 509 2028
imp 2023 2029
all 2030
spec 1583 173 1584
spec 2031 5 2032
spec 2019 5 2033
= 382 6
imp 2035 89
all 2036
imp 2037 89
imp 225 2038
spec 180 51 1196
spec 2039 17 2040
mp 916 2041 1196
mp 2008 2034 2042
imp 1138 225
spec 599 17 1196
spec 2044 5 2045
mp 642 2046 1196
mp 509 2043 2047
spec 97 5 1196
mp 2004 2048 2049
subst 2000 383 5 1507 2050
mp 1983 1996 2051
= 174 1627
imp 2053 89
all 2054
imp 2055 89
imp 2056 423
all 2057
all 2058
* 297 132
s 2060
+ 2061 1
s 297
* 2063 5
s 2064
= 2062 2065
imp 2066 89
all 2067
imp 2068 89
* 1 2065
+ 2070 2060
= 17 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 2069 2076
imp 2077 89
imp 2078 89
imp 2059 2079
imp 2080 89
imp 2081 89
imp 397 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
s 661
= 174 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 423
all 2096
all 2097
* 399 296
s 2099
+ 2100 1
s 399
* 2102 5
s 2103
= 2101 2104
imp 2105 89
all 2106
imp 2107 89
* 1 2104
+ 2109 2099
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2108 2115
imp 2116 89
imp 2117 89
imp 2098 2118
imp 2119 89
imp 2120 89
imp 397 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 1654 1992
imp 2129 2130
s 1050
= 174 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 423
all 2137
all 2138
s 1627
* 2140 5
s 2141
= 295 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 132
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
imp 2155 89
imp 2139 2156
imp 2157 89
imp 2158 89
imp 397 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
v n10
= 174 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 423
all 2173
all 2174
* 2091 5
s 2176
= 427 2177
imp 2178 89
all 2179
imp 2180 89
* 1 2177
+ 2182 117
= 17 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2181 2188
imp 2189 89
imp 2190 89
imp 2175 2191
imp 2192 89
imp 2193 89
imp 397 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 113
imp 2167 2203
all 2204
= 427 132
imp 2206 89
all 2207
imp 2208 89
s 2168
= 174 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 423
all 2215
all 2216
s 2091
* 2218 5
s 2219
= 295 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 132
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2217 2234
imp 2235 89
imp 2236 89
imp 397 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 750
all 2246
all 2247
imp 1946 2248
spec 755 173 1196
spec 2249 117 2250
mp 2209 2251 1196
spec 2205 404 2252
spec 2131 1 2253
* 399 117
s 2255
+ 2256 1
= 2257 2104
imp 2258 89
all 2259
imp 2260 89
+ 2109 2255
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2098 2270
imp 2271 89
imp 2272 89
imp 397 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 1138 2281
spec 1113 17 1196
spec 2282 5 2283
mp 642 2284 1196
mp 2090 2254 2285
mp 1138 2286 1196
mp 1979 2052 2287
intro 2288
intro 2289
gen 2290
gen 2291
intro 2292
intro 2293
gen 2294
gen 2295
mp 1146 1973 2296
intro 2297
= 7 819
imp 2299 89
all 2300
imp 2301 89
* 1 819
+ 2303 5
= 398 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
imp 2311 275
imp 2095 2312
all 2313
all 2314
imp 2315 89
imp 2117 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
= 427 2142
imp 2324 89
all 2325
imp 2326 89
+ 2147 117
= 17 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
imp 949 275
imp 2136 2336
all 2337
all 2338
imp 2339 89
imp 2335 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
= 1050 1019
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 1017 2353
imp 2354 89
imp 2355 275
imp 568 2356
all 2357
all 2358
imp 2359 89
imp 585 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
all 2368
all 2369
spec 1042 5 1196
spec 2370 1 2371
spec 1040 233 2372
spec 2348 1974 2373
* 1627 398
s 2375
+ 2376 1
= 2377 2142
imp 2378 89
all 2379
imp 2380 89
+ 2147 2375
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2381 2387
imp 2388 89
imp 2389 89
imp 2139 2390
imp 2391 89
imp 2392 89
imp 397 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
* 2091 456
s 2402
+ 2403 1
= 2404 2220
imp 2405 89
all 2406
imp 2407 89
+ 2225 2402
= 17 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2408 2414
imp 2415 89
imp 2416 89
imp 2217 2417
imp 2418 89
imp 2419 89
imp 397 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
= 117 390
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 388 2433
imp 2434 89
= 296 268
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 257 2440
imp 2441 89
= 296 415
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 413 2447
imp 2448 89
imp 2442 2449
imp 2136 2450
all 2451
all 2452
= 117 2382
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2381 2458
imp 2459 89
imp 2460 89
imp 2453 2461
imp 2462 89
imp 2463 89
imp 2435 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
spec 2426 5 1196
spec 2467 1 1196
= 382 1751
imp 2472 89
all 2473
imp 2474 89
* 1 1751
+ 2476 51
= 132 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
= 221 399
imp 2485 89
all 2486
imp 2487 89
= 221 1627
imp 2489 89
all 2490
imp 2491 89
* 51 132
s 2493
= 7 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 5
= 296 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
= 7 1573
imp 2508 89
all 2509
imp 2510 89
* 1 1573
+ 2512 5
= 117 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
imp 2507 2520
imp 2492 2521
spec 2314 0 1196
spec 2522 51 2523
spec 231 296 1196
mp 2488 2524 2525
mp 2484 2526 1196
mp 397 1196 2527
= 5 456
imp 2529 89
* 407 296
s 2531
= 406 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 404
= 398 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
+ 407 1
= 2546 2091
imp 2547 89
all 2548
imp 2549 89
= 1378 2132
imp 2551 89
all 2552
imp 2553 89
* 1307 398
s 2555
= 7 2556
imp 2557 89
all 2558
imp 2559 89
* 1 2556
+ 2561 5
= 456 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2560 2567
imp 2568 89
* 1307 132
s 2570
= 7 2571
imp 2572 89
all 2573
imp 2574 89
* 1 2571
+ 2576 5
= 296 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2575 2582
imp 2583 89
imp 2569 2584
imp 2554 2585
imp 1026 2311
imp 2214 2587
all 2588
spec 2589 6 1196
spec 2586 58 2590
= 1378 6
imp 2592 89
all 2593
imp 2594 89
imp 1558 2595
spec 180 6 1196
spec 2596 456 2597
mp 712 2598 1196
mp 2550 2591 2599
= 427 1050
imp 2601 89
all 2602
imp 2603 89
* 233 398
s 2605
= 7 2606
imp 2607 89
all 2608
imp 2609 89
* 1 2606
+ 2611 5
= 456 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2610 2617
imp 2618 89
+ 1342 1
= 2620 2556
imp 2621 89
all 2622
imp 2623 89
+ 2561 1341
= 456 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 2619 2632
imp 2604 2633
* 407 456
s 2635
= 406 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 404
= 661 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 1026 2649
imp 2172 2650
all 2651
spec 2652 5 1196
spec 2634 1 2653
mp 712 2654 1196
all 2589
v n11
s 2657
= 174 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 1060
all 2663
all 2664
= 427 2132
imp 2666 89
all 2667
imp 2668 89
imp 373 2619
imp 2669 2670
imp 2665 2671
v n12
s 2673
= 174 2674
imp 2675 89
all 2676
imp 2677 89
* 173 1050
s 2679
= 7 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 5
= 2168 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
imp 2693 1026
imp 2678 2694
all 2695
all 2696
imp 2311 1026
imp 2214 2698
imp 2697 2699
all 2700
* 173 2168
s 2702
= 7 2703
imp 2704 89
all 2705
imp 2706 89
* 1 2703
+ 2708 5
= 2657 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
imp 2716 1059
imp 934 2717
all 2718
all 2719
imp 949 1059
imp 1067 2721
imp 2720 2722
all 2723
all 2724
* 173 2657
s 2726
= 7 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 5
= 2673 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
= 2168 942
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 940 2745
imp 2746 89
imp 2740 2747
imp 934 2748
all 2749
all 2750
= 661 990
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 988 2756
imp 2757 89
imp 2758 2693
imp 1067 2759
imp 2751 2760
all 2761
all 2762
all 2763
* 173 2673
s 2765
= 7 2766
imp 2767 89
all 2768
imp 2769 89
v n13
* 1 2766
+ 2772 5
= 2771 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2770 2778
imp 2779 89
imp 2780 949
imp 934 2781
all 2782
all 2783
imp 1074 2716
imp 1067 2785
imp 2784 2786
all 2787
all 2788
all 2789
all 2790
v n14
= 2792 1052
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 1049 2797
imp 2798 89
imp 2799 949
imp 934 2800
all 2801
all 2802
= 2673 942
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 940 2808
imp 2809 89
imp 1074 2810
imp 1067 2811
imp 2803 2812
all 2813
all 2814
all 2815
all 2816
all 2817
spec 1083 296 1196
spec 2818 132 2819
spec 2791 117 2820
spec 2764 17 2821
spec 2725 1627 2822
spec 2701 5 2823
spec 2672 1 2824
mp 2656 2825 1196
mp 2095 2826 1196
mp 275 2827 1196
mp 2311 2655 2828
mp 2545 2600 2829
intro 2830
= 25 661
imp 2832 89
all 2833
imp 2834 89
= 17 1
imp 2836 89
imp 2837 1558
imp 126 2838
spec 215 5 1196
spec 2839 456 2840
= 427 6
imp 2842 89
all 2843
imp 2844 89
imp 2845 126
spec 758 5 1196
spec 2846 456 2847
mp 2095 2848 1196
mp 2835 2841 2849
mp 2530 2850 1196
mp 712 2831 2851
mp 422 1196 2852
intro 2853
* 6 17
s 2855
+ 2856 1
s 6
* 2858 132
s 2859
= 2857 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 2855
= 296 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
= 1 17
refl 5
law 2875
subst 2874 5 456 1196 2876
* 2132 5
s 2878
+ 2879 1
s 2132
* 2881 132
s 2882
= 2880 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 2878
= 296 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
* 2091 117
s 2897
= 7 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 5
= 132 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
+ 1627 1
= 2912 2898
imp 2913 89
all 2914
imp 2915 89
+ 2903 456
= 132 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2916 2922
imp 2923 89
+ 2091 1
* 2132 132
s 2926
= 2925 2927
imp 2928 89
all 2929
imp 2930 89
* 1 2927
+ 2932 661
= 296 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2931 2938
imp 2939 89
= 7 2927
imp 2941 89
all 2942
imp 2943 89
+ 2932 5
= 296 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2944 2950
imp 2951 89
= 456 1
imp 2952 2953
imp 2940 2954
* 2210 296
s 2956
= 174 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 17
= 398 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
= 7 2957
imp 2971 89
all 2972
imp 2973 89
+ 2962 5
= 398 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
imp 2982 109
imp 2970 2983
all 2984
= 174 2606
imp 2986 89
all 2987
imp 2988 89
+ 2611 17
= 456 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2619 109
imp 2997 2998
all 2999
all 3000
= 661 354
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 352 3006
imp 3007 89
= 661 366
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 365 3013
imp 3014 89
imp 3015 109
imp 3008 3016
all 3017
all 3018
all 3019
spec 379 117 1196
spec 3020 17 3021
spec 3001 456 3022
spec 2985 398 3023
spec 2955 1 3024
* 2091 296
s 3026
= 2912 3027
imp 3028 89
all 3029
imp 3030 89
* 1 3027
+ 3032 456
= 398 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
= 2925 2091
imp 3041 89
all 3042
imp 3043 89
+ 2132 1
= 3045 2132
imp 3046 89
all 3047
imp 3048 89
* 2132 398
s 3050
= 7 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 5
= 456 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 2952
imp 3049 3065
spec 2589 456 1196
spec 3066 398 3067
spec 97 1627 1196
mp 3044 3068 3069
mp 3040 3070 1196
mp 2924 3025 3071
= 174 863
imp 3073 89
all 3074
imp 3075 89
* 1 863
+ 3077 17
= 296 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
subst 3085 5 456 1196 1196
mp 2911 3072 3086
subst 2896 398 1 3087 1196
subst 2873 456 5 2877 3088
mp 422 1196 3089
intro 3090
mp 2530 2854 3091
intro 3092
dne 3093
intro 3094
intro 3095
gen 3096
gen 3097
mp 2098 1196 3098
mp 2117 3099 1196
intro 3100
mp 2120 2528 3101
intro 3102
mp 2123 2471 3103
intro 3104
mp 2469 2470 3105
intro 3106
intro 3107
mp 2315 1196 1196
intro 3109
intro 3110
mp 2317 1196 3111
intro 3112
dne 3113
mp 2315 3108 3114
intro 3115
mp 2117 1196 1196
intro 3117
intro 3118
mp 2317 1196 3119
intro 3120
dne 3121
mp 2117 3116 3122
intro 3123
mp 2318 3124 1196
mp 2428 1196 3125
intro 3126
gen 3127
mp 2320 1196 3128
intro 3129
dne 3130
mp 2401 1196 3131
intro 3132
gen 3133
mp 2323 2374 3134
intro 3135
dne 3136
intro 3137
mp 585 1196 1196
intro 3139
intro 3140
mp 587 1196 3141
intro 3142
dne 3143
mp 585 3138 3144
intro 3145
mp 571 1196 1196
intro 3147
intro 3148
mp 587 1196 3149
intro 3150
dne 3151
mp 571 3146 3152
intro 3153
mp 588 1196 1196
intro 3155
intro 3156
mp 590 1196 3157
intro 3158
dne 3159
mp 588 3154 3160
intro 3161
mp 397 1196 1196
intro 3163
intro 3164
mp 590 1196 3165
intro 3166
dne 3167
mp 397 3162 3168
intro 3169
mp 591 3170 1196
mp 2129 1196 3171
intro 3172
gen 3173
mp 593 1196 3174
intro 3175
dne 3176
mp 2090 1196 3177
intro 3178
gen 3179
mp 596 1196 3180
intro 3181
dne 3182
intro 3183
gen 3184
gen 3185
mp 1114 2298 3186
intro 3187
* 233 456
s 3189
= 7 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 5
= 661 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
imp 3203 89
all 3204
imp 1059 89
all 3206
imp 3207 89
= 2168 268
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 257 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
all 3218
spec 285 398 1196
spec 3219 296 3220
spec 3208 5 3221
= 174 3190
imp 3223 89
all 3224
imp 3225 89
+ 3195 17
= 661 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3226 3232
imp 3233 89
* 294 661
s 3235
= 7 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 5
= 1050 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
= 174 822
imp 3250 89
all 3251
imp 3252 89
* 1 822
+ 3254 17
= 398 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
= 7 822
imp 3263 89
all 3264
imp 3265 89
+ 3254 5
= 398 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
* 294 398
s 3275
= 174 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 17
= 456 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
= 7 3276
imp 3290 89
all 3291
imp 3292 89
+ 3281 5
= 456 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 109
imp 3289 3302
* 297 456
s 3304
= 174 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 17
= 661 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
= 7 3305
imp 3319 89
all 3320
imp 3321 89
+ 3310 5
= 661 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3322 3328
imp 3329 89
imp 3330 109
imp 3318 3331
all 3332
* 233 661
s 3334
= 174 3335
imp 3336 89
all 3337
imp 3338 89
* 1 3335
+ 3340 17
= 1050 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3339 3346
imp 3347 89
= 7 3335
imp 3349 89
all 3350
imp 3351 89
+ 3340 5
= 1050 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3352 3358
imp 3359 89
imp 3360 109
imp 3348 3361
all 3362
all 3363
= 2168 354
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 352 3369
imp 3370 89
= 2168 366
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 365 3376
imp 3377 89
imp 3378 109
imp 3371 3379
all 3380
all 3381
all 3382
spec 379 296 1196
spec 3383 132 3384
spec 3364 17 3385
spec 3333 1 3386
spec 3303 5 3387
= 295 296
imp 3389 89
all 3390
imp 3391 89
imp 3249 3301
imp 3392 3393
imp 568 2694
all 3395
spec 3396 17 1196
spec 3394 1 3397
mp 2209 3398 1196
mp 3203 3399 1196
mp 3274 3388 3400
mp 3262 3401 1196
subst 3249 1 5 3402 1196
mp 3234 1196 3403
intro 3404
gen 3405
mp 3205 3222 3406
intro 3407
dne 3408
intro 3409
intro 3410
intro 3411
gen 3412
gen 3413
gen 3414
gen 3415
gen 3416
gen 3417
gen 3418
mp 1084 3188 3419
intro 3420
imp 806 767
imp 225 3422
all 3423
+ 296 17
+ 3425 1
= 3426 5
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3424 3431
imp 3432 89
imp 3433 89
imp 225 3434
imp 3435 89
imp 3436 89
all 3437
+ 398 117
+ 3439 1
= 3440 5
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 770 3445
imp 3446 89
imp 3447 89
imp 225 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
spec 780 118 1196
spec 3453 5 3454
imp 1059 275
imp 460 3456
all 3457
all 3458
imp 3459 89
imp 630 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 1026 997
imp 568 3469
all 3470
all 3471
imp 3472 89
all 3473
+ 296 1
= 3475 5
imp 3476 89
all 3477
imp 3478 89
= 8 296
imp 3480 89
all 3481
imp 3482 89
imp 3483 767
imp 225 3484
all 3485
+ 398 1
= 3487 5
imp 3488 89
all 3489
imp 3490 89
imp 1059 997
imp 460 3492
all 3493
all 3494
imp 3495 89
all 3496
imp 3497 89
imp 3491 3498
imp 3486 3499
imp 225 3500
+ 456 1
= 3502 5
imp 3503 89
all 3504
imp 3505 89
imp 2693 997
imp 934 3507
all 3508
all 3509
imp 3510 89
all 3511
imp 3512 89
imp 3506 3513
imp 770 3514
imp 225 3515
all 3516
+ 661 1
= 3518 5
imp 3519 89
all 3520
imp 3521 89
= 2657 942
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 940 3527
imp 3528 89
imp 3529 997
imp 934 3530
all 3531
all 3532
imp 3533 89
all 3534
imp 3535 89
imp 3522 3536
imp 770 3537
imp 225 3538
all 3539
all 3540
spec 1010 132 1196
spec 3541 117 3542
spec 3517 17 3543
spec 3501 1 3544
mp 225 3545 1196
mp 3424 3546 1196
= 3475 3425
imp 3548 89
all 3549
imp 3550 89
= 3487 3439
imp 3552 89
all 3553
imp 3554 89
imp 3444 3491
imp 3555 3556
= 3502 17
imp 3558 89
all 3559
imp 3560 89
imp 113 3506
imp 3561 3562
all 3563
+ 132 5
spec 130 132 1196
spec 3564 3565 3566
spec 3557 1 3567
= 3565 3565
spec 3549 5 1196
refl 3565
law 3571
mp 3569 3570 3572
intro 3573
mp 3551 3568 3574
mp 3430 3575 1196
mp 3479 3547 3576
= 1340 717
imp 3578 89
all 3579
imp 3580 89
+ 722 296
= 17 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3581 3587
imp 3588 89
imp 2693 275
imp 712 3590
all 3591
all 3592
imp 3593 89
imp 3589 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
* 297 117
s 3603
= 295 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 132
= 5 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
= 132 2304
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 2302 3622
imp 3623 89
= 117 2304
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 2302 3629
imp 3630 89
imp 3624 3631
imp 460 3632
all 3633
all 3634
imp 3635 89
imp 3617 3636
imp 3637 89
imp 3638 89
all 3639
imp 3483 854
imp 225 3641
all 3642
= 8 398
imp 3644 89
all 3645
imp 3646 89
imp 3647 920
imp 225 3648
all 3649
* 399 132
s 3651
= 174 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 17
= 5 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
= 296 942
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 940 3670
imp 3671 89
imp 3672 956
imp 712 3673
all 3674
all 3675
imp 3676 89
imp 3665 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 763 3682
imp 3650 3683
imp 916 3684
imp 763 810
imp 225 3686
all 3687
= 5 3255
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3253 3693
imp 3694 89
= 398 1019
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 1017 3700
imp 3701 89
= 117 1019
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 1017 3707
imp 3708 89
imp 3702 3709
imp 934 3710
all 3711
all 3712
imp 3713 89
imp 3695 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 806 3719
imp 3688 3720
imp 802 3721
all 3722
spec 972 1 1196
spec 971 5 3724
spec 3723 117 3725
spec 3685 17 3726
mp 509 3727 1196
mp 3643 3728 1196
= 3440 17
imp 3730 89
all 3731
imp 3732 89
= 118 3439
imp 3734 89
all 3735
imp 3736 89
+ 456 132
= 133 3738
imp 3739 89
all 3740
imp 3741 89
+ 3738 1
= 3743 5
imp 3744 89
all 3745
imp 3746 89
imp 3747 982
imp 3742 3748
= 3475 17
imp 3750 89
all 3751
imp 3752 89
imp 113 3479
imp 3753 3754
all 3755
spec 130 17 1196
spec 3756 3425 3757
spec 3749 5 3758
+ 17 296
= 3760 3425
spec 3735 296 1196
+ 1 117
= 118 3763
spec 15 17 1196
spec 3764 296 3765
mp 3761 3762 3766
intro 3767
mp 3737 3759 3768
mp 3733 3769 1196
mp 122 3729 3770
+ 399 1
= 3772 1629
imp 3773 89
all 3774
imp 3775 89
+ 1634 398
= 17 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3776 3782
imp 3783 89
imp 2716 275
imp 1623 3785
all 3786
all 3787
imp 3788 89
imp 3784 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
spec 3795 1 1196
imp 1059 3631
imp 460 3799
all 3800
all 3801
imp 3802 89
imp 3617 3803
imp 3804 89
spec 3597 17 1196
mp 3617 1196 1196
= 427 661
imp 3808 89
all 3809
imp 3810 89
= 296 2612
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 2610 3816
imp 3817 89
= 132 2612
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 2610 3823
imp 3824 89
imp 3818 3825
imp 3811 3826
= 296 1019
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 1017 3832
imp 3833 89
imp 3702 3834
imp 1623 3835
all 3836
spec 3837 5 1196
spec 3827 1 3838
mp 460 3839 1196
* 233 1050
s 3841
= 7 3842
imp 3843 89
all 3844
imp 3845 89
* 1 3842
+ 3847 5
= 2168 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3846 3853
imp 3854 89
imp 3855 3818
imp 3811 3856
imp 2716 3702
imp 1623 3858
all 3859
spec 3860 5 1196
spec 3857 1 3861
mp 460 3862 1196
mp 1059 3863 1196
mp 3624 3840 3864
intro 3865
intro 3866
gen 3867
gen 3868
mp 3802 3807 3869
intro 3870
mp 3805 3806 3871
intro 3872
mp 3599 3798 3873
intro 3874
intro 3875
mp 3635 1196 1196
intro 3877
intro 3878
mp 3637 1196 3879
intro 3880
dne 3881
mp 3635 3876 3882
intro 3883
intro 3807
intro 3885
mp 3637 1196 3886
intro 3887
dne 3888
mp 3617 3884 3889
intro 3890
mp 3638 3891 1196
mp 3797 1196 3892
intro 3893
gen 3894
mp 3640 3771 3895
intro 3896
dne 3897
mp 3602 1196 3898
intro 3899
gen 3900
mp 3474 3577 3901
intro 3902
dne 3903
intro 3904
mp 3430 1196 1196
intro 3906
intro 3907
mp 3432 1196 3908
intro 3909
dne 3910
mp 3430 3905 3911
intro 3912
mp 3424 1196 1196
intro 3914
intro 3915
mp 3432 1196 3916
intro 3917
dne 3918
mp 3424 3913 3919
intro 3920
mp 3433 1196 1196
intro 3922
intro 3923
mp 3435 1196 3924
intro 3925
dne 3926
mp 3433 3921 3927
intro 3928
mp 225 1196 1196
intro 3930
intro 3931
mp 3435 1196 3932
intro 3933
dne 3934
mp 225 3929 3935
intro 3936
mp 3436 3937 1196
mp 3468 1196 3938
intro 3939
gen 3940
mp 3438 3455 3941
intro 3942
dne 3943
gen 3944
gen 3945
gen 3946
gen 3947
mp 1043 3421 3948
intro 3949
= 174 132
imp 3951 89
all 3952
imp 3953 89
imp 1026 3631
imp 3954 3955
all 3956
all 3957
imp 3958 89
all 3959
imp 3960 89
imp 763 3961
all 3962
spec 3962 5 1196
mp 2004 3964 2049
intro 3965
= 174 294
imp 3967 89
all 3968
imp 3969 89
imp 3970 3955
all 3971
all 3972
imp 3973 89
all 3974
imp 3975 89
imp 861 3976
imp 3962 3977
all 3978
imp 526 998
all 3980
all 3981
imp 3982 89
all 3983
imp 3984 89
imp 1932 3985
ind 3962
= 0 268
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 257 3992
imp 3993 89
imp 2311 3994
imp 526 3995
all 3996
all 3997
spec 3983 0 1196
mp 3998 3999 1962
intro 4000
intro 4001
mp 3986 3987 4002
mp 763 1196 1196
imp 1059 956
imp 1303 4005
all 4006
all 4007
imp 4008 89
all 4009
imp 4010 89
imp 2619 89
all 4012
imp 1026 89
all 4014
imp 4015 89
= 1050 268
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 257 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
all 4026
spec 285 296 1196
spec 4027 132 4028
spec 4016 5 4029
imp 2693 3709
imp 403 4031
all 4032
all 4033
imp 4034 89
all 4035
imp 4036 89
* 294 296
s 4038
= 174 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 17
= 5 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 3834 3709
imp 568 4053
all 4054
all 4055
imp 4056 89
imp 4052 4057
imp 4058 89
imp 4059 89
all 4060
= 221 296
imp 4062 89
all 4063
imp 4064 89
= 59 398
imp 4066 89
all 4067
imp 4068 89
imp 3483 4069
imp 225 4070
all 4071
* 297 398
s 4073
= 174 4074
imp 4075 89
all 4076
imp 4077 89
* 1 4074
+ 4079 17
= 5 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4078 4085
imp 4086 89
= 398 1052
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 1049 4092
imp 4093 89
= 117 1052
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 1049 4099
imp 4100 89
imp 4094 4101
imp 460 4102
all 4103
all 4104
imp 4105 89
imp 4087 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 3483 4111
imp 4072 4112
imp 4065 4113
= 221 398
imp 4115 89
all 4116
imp 4117 89
= 59 456
imp 4119 89
all 4120
imp 4121 89
imp 763 4122
imp 225 4123
all 4124
= 5 3227
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 3226 4130
imp 4131 89
= 456 2686
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 2684 4137
imp 4138 89
= 117 2686
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 2684 4144
imp 4145 89
imp 4139 4146
imp 934 4147
all 4148
all 4149
imp 4150 89
imp 4132 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 3647 4156
imp 4125 4157
imp 4118 4158
all 4159
= 661 942
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 940 4165
imp 4166 89
imp 4167 956
imp 934 4168
all 4169
all 4170
imp 4171 89
imp 930 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 763 4177
imp 923 4178
imp 916 4179
all 4180
all 4181
spec 972 5 1196
spec 4182 117 4183
spec 4160 17 4184
spec 4114 1 4185
mp 802 4186 1196
= 8 456
imp 4188 89
all 4189
imp 4190 89
imp 4191 4069
imp 225 4192
spec 4193 1 1196
mp 225 4194 1196
= 133 398
imp 4196 89
all 4197
imp 4198 89
= 25 296
imp 4200 89
all 4201
imp 4202 89
imp 3479 113
imp 4203 4204
spec 130 1 1196
spec 129 117 4206
spec 4205 296 4207
mp 806 4208 1196
mp 4199 4209 1196
mp 3647 4195 4210
intro 4211
intro 4212
gen 4213
mp 813 4187 4214
= 3502 132
imp 4216 89
all 4217
imp 4218 89
imp 3522 113
imp 2835 4220
spec 129 398 4206
spec 4221 117 4222
* 294 456
s 4224
= 7 4225
imp 4226 89
all 4227
imp 4228 89
* 1 4225
+ 4230 5
= 661 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
= 8 661
imp 4239 89
all 4240
imp 4241 89
imp 4238 4242
= 8 1050
imp 4244 89
all 4245
imp 4246 89
imp 1059 4247
all 4248
= 8 2168
imp 4250 89
all 4251
imp 4252 89
imp 3215 4253
all 4254
all 4255
spec 977 398 1196
spec 4256 296 4257
spec 4249 17 4258
spec 4243 1 4259
mp 2619 4260 1196
mp 4191 4223 4261
mp 4219 4262 1196
mp 806 4215 4263
imp 2716 4101
imp 2056 4265
all 4266
all 4267
imp 4268 89
all 4269
imp 4270 89
spec 4269 1 1196
= 5 296
imp 4273 89
= 427 456
imp 4275 89
all 4276
imp 4277 89
= 398 3353
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 3352 4283
imp 4284 89
= 132 3353
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 3352 4290
imp 4291 89
imp 4285 4292
imp 4278 4293
= 296 2686
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 2684 4299
imp 4300 89
imp 4139 4301
imp 712 4302
all 4303
spec 4304 5 1196
spec 4294 1 4305
mp 568 4306 1196
* 233 2168
s 4308
= 7 4309
imp 4310 89
all 4311
imp 4312 89
* 1 4309
+ 4314 5
= 2657 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4313 4320
imp 4321 89
imp 4322 4285
imp 4278 4323
imp 2740 4139
imp 712 4325
all 4326
spec 4327 5 1196
spec 4324 1 4328
mp 568 4329 1196
mp 2693 4330 1196
mp 3834 4307 4331
intro 4332
= 25 398
imp 4334 89
all 4335
imp 4336 89
spec 2839 296 2840
spec 2846 296 2847
mp 403 4339 1196
mp 4337 4338 4340
mp 4274 4341 1196
mp 568 4333 4342
mp 3709 1196 4343
intro 4344
* 6 661
s 4346
= 174 4347
imp 4348 89
all 4349
imp 4350 89
* 1 4347
+ 4352 17
= 132 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4351 4358
imp 4359 89
subst 2874 5 296 1196 2876
* 399 1050
s 4362
= 7 4363
imp 4364 89
all 4365
imp 4366 89
* 1 4363
+ 4368 5
= 2168 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4367 4374
imp 4375 89
* 1627 661
s 4377
= 7 4378
imp 4379 89
all 4380
imp 4381 89
* 1 4378
+ 4383 5
= 132 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4382 4389
imp 4390 89
= 295 4363
imp 4392 89
all 4393
imp 4394 89
+ 4368 132
= 2168 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4395 4401
imp 4402 89
* 1627 2168
s 4404
= 1340 4405
imp 4406 89
all 4407
imp 4408 89
* 1 4405
+ 4410 296
= 2657 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4409 4416
imp 4417 89
= 7 4405
imp 4419 89
all 4420
imp 4421 89
+ 4410 5
= 2657 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
= 132 1
imp 4430 4431
imp 4418 4432
* 2091 2657
s 4434
= 174 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 17
= 2673 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
= 7 4435
imp 4449 89
all 4450
imp 4451 89
+ 4440 5
= 2673 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4452 4458
imp 4459 89
imp 4460 109
imp 4448 4461
all 4462
* 233 2673
s 4464
= 174 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 17
= 2771 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
= 7 4465
imp 4479 89
all 4480
imp 4481 89
+ 4470 5
= 2771 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
imp 4490 109
imp 4478 4491
all 4492
all 4493
= 2792 354
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 352 4499
imp 4500 89
= 2792 366
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 365 4506
imp 4507 89
imp 4508 109
imp 4501 4509
all 4510
all 4511
all 4512
spec 379 1050 1196
spec 4513 661 4514
spec 4494 296 4515
spec 4463 117 4516
spec 4433 1 4517
mp 4403 4518 1196
mp 4376 4519 1196
subst 4391 117 1 4520 1196
intro 4521
* 6 2168
s 4523
= 174 4524
imp 4525 89
all 4526
imp 4527 89
* 1 4524
+ 4529 17
= 2657 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4528 4535
imp 4536 89
= 1 398
refl 296
law 4539
subst 4538 296 5 4361 4540
subst 4537 5 296 4541 1196
mp 4376 4522 4542
subst 4360 296 5 4361 4543
mp 3709 1196 4544
intro 4545
mp 4274 4345 4546
intro 4547
dne 4548
intro 4549
intro 4550
gen 4551
gen 4552
mp 4034 4272 4553
intro 4554
intro 4555
mp 4056 1196 1196
intro 4557
intro 4558
mp 4058 1196 4559
intro 4560
dne 4561
mp 4056 4556 4562
intro 4563
mp 4052 1196 1196
intro 4565
intro 4566
mp 4058 1196 4567
intro 4568
dne 4569
mp 4052 4564 4570
intro 4571
mp 4059 4572 1196
mp 4271 1196 4573
intro 4574
gen 4575
mp 4061 4264 4576
intro 4577
dne 4578
mp 4037 1196 4579
intro 4580
gen 4581
mp 4013 4030 4582
intro 4583
dne 4584
mp 4011 1196 4585
intro 4586
gen 4587
mp 3960 4004 4588
intro 4589
dne 4590
intro 4591
= 25 173
imp 4593 89
all 4594
imp 4595 89
imp 191 113
imp 4596 4597
spec 129 198 4206
spec 4598 17 4599
spec 107 1 1196
mp 107 4600 4601
mp 861 4602 1196
mp 763 4592 4603
intro 4604
intro 4605
gen 4606
mp 3979 4003 4607
mp 3963 3966 4608
intro 4609
intro 4610
intro 4611
gen 4612
gen 4613
gen 4614
gen 4615
mp 1011 3950 4616
intro 4617
mp 272 1196 1196
intro 4619
intro 4620
mp 274 1196 4621
intro 4622
dne 4623
+ 5 267
= 4625 132
spec 4201 267 1196
* 5 348
+ 17 4628
= 4629 1
= 1 296
refl 132
law 4632
subst 4631 132 268 1196 4633
spec 1429 267 1430
subst 4630 268 132 4634 4635
mp 4626 4627 4636
intro 4637
mp 4203 1196 4638
intro 4639
gen 4640
mp 271 4624 4641
intro 4642
dne 4643
intro 4644
gen 4645
gen 4646
gen 4647
gen 4648
mp 978 4618 4649
intro 4650
* 6 296
s 4652
* 4653 1
* 4039 17
s 4655
= 4654 4656
imp 4657 89
all 4658
imp 4659 89
imp 1373 4660
all 4661
imp 4662 89
all 4663
imp 209 810
imp 225 4665
all 4666
* 6 398
s 4668
* 4669 1
* 2606 17
s 4671
= 4670 4672
imp 4673 89
all 4674
imp 4675 89
imp 861 4676
all 4677
imp 4678 89
all 4679
imp 4680 89
imp 4667 4681
imp 802 4682
spec 878 17 1196
spec 4683 5 4684
mp 916 4685 1196
mp 923 4686 1196
= 427 4039
imp 4688 89
all 4689
imp 4690 89
+ 4044 117
= 5 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4691 4697
imp 4698 89
imp 1026 3709
imp 568 4700
all 4701
all 4702
imp 4703 89
imp 4699 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
* 348 5
s 4710
* 347 296
+ 4712 17
* 4711 4713
+ 296 4714
= 4715 354
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 352 4720
imp 4721 89
* 4074 117
s 4723
* 4073 456
+ 4725 132
* 4724 4726
+ 456 4727
= 4728 942
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 940 4733
imp 4734 89
imp 949 4735
imp 934 4736
all 4737
all 4738
imp 4739 89
imp 4722 4740
imp 4741 89
s 258
* 252 132
+ 4744 5
* 4743 4745
+ 132 4746
spec 4707 4747 1196
= 25 347
imp 4749 89
all 4750
imp 4751 89
imp 126 2845
spec 180 5 1196
spec 4753 252 4754
= 133 347
imp 4756 89
all 4757
imp 4758 89
= 25 132
imp 4760 89
all 4761
imp 4762 89
= 118 296
imp 4764 89
all 4765
imp 4766 89
imp 3479 126
imp 4767 4768
= 133 17
imp 4770 89
all 4771
imp 4772 89
imp 113 982
imp 4773 4774
all 4775
spec 130 5 1196
spec 4776 117 4777
spec 4769 252 4778
mp 4763 4779 1196
+ 2493 1
= 4781 347
imp 4782 89
all 4783
imp 4784 89
= 133 2493
imp 4786 89
all 4787
imp 4788 89
* 51 296
= 3475 4790
imp 4791 89
all 4792
imp 4793 89
+ 4790 1
= 4795 5
imp 4796 89
all 4797
imp 4798 89
imp 4799 3479
imp 4794 4800
= 3487 17
imp 4802 89
all 4803
imp 4804 89
imp 113 3491
imp 4805 4806
all 4807
spec 130 117 1196
spec 4808 1750 4809
spec 4801 252 4810
= 117 1750
imp 4431 3479
spec 115 117 1196
spec 4813 1750 4814
= 1 2493
spec 56 117 1196
refl 1750
law 4818
subst 4816 1750 117 4817 4819
mp 4812 4815 4820
mp 4789 4811 4821
= 133 132
imp 4823 89
all 4824
imp 4825 89
= 221 294
imp 4827 89
all 4828
imp 4829 89
= 4795 302
imp 4831 89
all 4832
imp 4833 89
imp 3479 4834
imp 4830 4835
= 221 297
imp 4837 89
all 4838
imp 4839 89
+ 1501 1
= 4841 464
imp 4842 89
all 4843
imp 4844 89
imp 113 4845
imp 4840 4846
all 4847
= 4841 153
imp 4849 89
all 4850
imp 4851 89
imp 113 4852
imp 916 4853
all 4854
all 4855
spec 162 51 1196
spec 4856 173 4857
spec 4848 117 4858
spec 4836 117 4859
spec 231 17 1196
mp 1554 4860 4861
spec 97 117 1196
mp 4826 4862 4863
mp 4785 4822 4864
mp 4759 4780 4865
mp 4752 4755 4866
mp 352 1196 4867
* 1 4745
+ 4869 132
* 4870 253
+ 4871 5
= 4747 4872
spec 4717 4870 1196
s 893
* 4875 4713
+ 296 4876
* 1 4713
+ 4878 296
* 4879 348
+ 4880 17
= 4877 4881
* 4039 1
s 4883
* 4038 398
+ 4885 5
* 4884 4886
+ 398 4887
* 1 4886
+ 4889 398
* 4890 4039
+ 4891 5
= 4888 4892
all 4893
* 4074 1
s 4895
* 4073 17
+ 4897 5
* 4896 4898
+ 17 4899
* 1 4898
+ 4901 17
* 4902 4074
+ 4903 5
= 4900 4904
all 4905
all 4906
spec 891 252 1196
spec 4907 132 4908
spec 4894 5 4909
spec 4882 1 4910
mp 4873 4874 4911
intro 4912
mp 4719 4868 4913
intro 4914
mp 4722 1196 4915
* 936 1
= 4917 4727
imp 4918 89
all 4919
imp 4920 89
* 3190 1
= 4922 5
imp 4923 89
all 4924
imp 4925 89
+ 661 5
= 4927 3227
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 3226 4932
imp 4933 89
imp 4926 4934
imp 3234 4935
+ 4885 117
* 4656 4937
= 174 3236
imp 4939 89
all 4940
imp 4941 89
+ 3241 17
= 1050 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4942 4948
imp 4949 89
* 3236 1
= 4951 5
imp 4952 89
all 4953
imp 4954 89
+ 1050 5
= 4956 4943
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4942 4961
imp 4962 89
imp 4955 4963
imp 4950 4964
all 4965
= 174 3842
imp 4967 89
all 4968
imp 4969 89
+ 3847 17
= 2168 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4970 4976
imp 4977 89
* 3842 1
= 4979 5
imp 4980 89
all 4981
imp 4982 89
+ 2168 5
= 4984 4971
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4970 4989
imp 4990 89
imp 4983 4991
imp 4978 4992
all 4993
all 4994
= 2657 354
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 352 5000
imp 5001 89
+ 2657 5
= 5003 354
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 352 5008
imp 5009 89
imp 897 5010
imp 5002 5011
all 5012
all 5013
all 5014
spec 911 398 1196
spec 5015 296 5016
spec 4995 5 5017
spec 4966 1 5018
spec 4936 4938 5019
mp 949 5020 1196
= 4917 4724
imp 5022 89
all 5023
imp 5024 89
* 399 456
s 5026
* 5027 132
s 5028
= 4922 5029
imp 5030 89
all 5031
imp 5032 89
* 5029 5
= 4922 5034
imp 5035 89
all 5036
imp 5037 89
imp 5033 5038
= 4951 17
imp 5040 89
all 5041
imp 5042 89
= 4951 69
imp 5044 89
all 5045
imp 5046 89
imp 5043 5047
all 5048
spec 659 4653 1196
spec 5049 4656 5050
spec 5039 4937 5051
= 7 398
imp 5053 89
all 5054
imp 5055 89
* 6 456
s 5057
* 5058 1
= 5059 5029
imp 5060 89
all 5061
imp 5062 89
imp 5056 5063
spec 5064 5 1196
mp 934 5065 1196
mp 5025 5052 5066
mp 4921 5021 5067
intro 5068
intro 5069
gen 5070
gen 5071
mp 4739 4916 5072
intro 5073
mp 4742 4748 5074
intro 5075
mp 4709 1196 5076
intro 5077
gen 5078
mp 4664 4687 5079
intro 5080
dne 5081
intro 5082
intro 5083
intro 5084
gen 5085
gen 5086
gen 5087
gen 5088
mp 973 4651 5089
intro 5090
mp 352 1196 1196
intro 5092
intro 5093
mp 360 1196 5094
intro 5095
dne 5096
mp 352 1196 5097
mp 358 1196 1196
intro 5099
intro 5100
mp 360 1196 5101
intro 5102
dne 5103
+ 398 17
= 5105 4692
imp 5106 89
all 5107
imp 5108 89
= 4883 17
imp 5110 89
all 5111
+ 456 117
+ 4079 132
= 5113 5114
imp 5115 89
all 5116
imp 5117 89
* 8 4039
+ 5119 117
= 5105 5120
spec 5116 8 1196
* 18 4074
+ 5123 132
= 3763 5124
* 5 4039
+ 5126 117
= 1 456
refl 398
law 5129
subst 5128 398 5127 1196 5130
* 17 4074
+ 5132 132
+ 5133 1
= 5134 5124
* 4074 5
= 1 5136
refl 4883
law 5138
subst 5137 4883 17 1196 5139
subst 1386 17 4883 5140 1388
+ 5133 5136
= 5142 1
* 132 296
* 1 5144
* 1 296
* 5 5144
* 5 296
+ 5148 117
+ 5147 5149
+ 5 5150
+ 5146 5151
+ 5145 5152
+ 1 5153
= 1 5124
= 5124 1
+ 5147 5148
+ 5 5157
+ 5146 5158
+ 5145 5159
+ 1 5160
+ 5161 117
* 296 398
* 5 5163
* 5 398
* 17 5163
* 17 398
+ 5166 5167
+ 17 5168
+ 5165 5169
+ 5164 5170
+ 5 5171
+ 5172 132
= 5173 1
+ 5160 117
+ 1 5175
+ 5171 132
+ 5 5177
= 5178 8
= 5177 1
+ 5159 117
+ 5145 5181
+ 5170 132
+ 5164 5183
+ 5164 1
= 5184 5185
= 5183 1
+ 5158 117
+ 5146 5188
+ 5169 132
+ 5165 5190
+ 5165 1
= 5191 5192
= 5190 1
+ 5157 117
+ 5 5195
+ 5168 132
+ 17 5197
= 5198 25
+ 5168 1
+ 5167 1
+ 5166 5201
= 5200 5202
* 398 456
* 117 5204
+ 5205 5
+ 5206 1
+ 5205 8
= 5207 5208
all 5209
spec 23 5147 1196
spec 5210 5148 5211
spec 5203 117 5212
refl 5196
law 5214
subst 5199 5195 5150 5213 5215
+ 5169 1
+ 17 5200
= 5217 5218
+ 117 8
= 164 5220
all 5221
spec 23 5 1196
spec 5222 5157 5223
spec 5219 117 5224
subst 5194 5196 5151 5216 5225
refl 5189
law 5227
subst 5193 5188 5151 5226 5228
+ 5170 1
+ 5165 5217
= 5230 5231
* 17 456
+ 5233 5
+ 5234 1
+ 5233 8
= 5235 5236
all 5237
spec 23 5146 1196
spec 5238 5158 5239
spec 5232 117 5240
subst 5187 5189 5152 5229 5241
refl 5182
law 5243
subst 5186 5181 5152 5242 5244
+ 5171 1
+ 5164 5230
= 5246 5247
* 17 5204
+ 5249 5
+ 5250 1
+ 5249 8
= 5251 5252
all 5253
spec 23 5145 1196
spec 5254 5159 5255
spec 5248 117 5256
subst 5180 5182 5153 5245 5257
refl 5176
law 5259
subst 5179 5175 5153 5258 5260
+ 5172 1
+ 5 5246
= 5262 5263
spec 23 1 1196
spec 22 5160 5265
spec 5264 117 5266
subst 5174 5176 5154 5261 5267
+ 1 132
= 5124 5269
= 5123 1
+ 5144 296
+ 51 5272
* 13 5273
+ 5 17
+ 5163 398
+ 51 5276
* 5275 5277
= 5278 1
+ 5145 5146
+ 1 5280
+ 5281 5158
+ 5164 5165
+ 5 5283
+ 5284 5169
= 5285 1
+ 5280 5158
+ 1 5287
+ 5283 5169
+ 5 5289
= 5290 8
+ 5283 1
+ 5164 5192
= 5292 5293
spec 5254 5146 5255
spec 5294 5158 5295
refl 5288
law 5297
subst 5291 5287 5160 5296 5298
+ 5284 1
+ 5 5292
= 5300 5301
spec 22 5280 5265
spec 5302 5158 5303
subst 5286 5288 5161 5299 5304
* 1 5273
* 5 5273
+ 5306 5307
* 5 5277
* 17 5277
+ 5309 5310
= 5311 1
+ 5281 5307
+ 5284 5310
= 5314 5300
= 5310 1
* 5 5272
+ 1461 5317
* 17 51
* 17 5276
+ 5319 5320
= 5321 1
+ 5 5317
+ 17 5320
= 5324 25
+ 5163 1
* 17 5326
+ 5166 70
= 5327 5328
* 117 8
+ 153 648
= 5330 5331
all 5332
spec 74 5 1196
spec 5333 5144 5334
spec 5329 296 5335
refl 5323
law 5337
subst 5325 5317 5157 5336 5338
+ 1 5320
= 5321 5340
spec 53 5 1196
refl 5318
law 5343
subst 5341 1461 5 5342 5344
subst 5322 5323 5158 5339 5345
* 17 221
+ 5319 70
= 5347 5348
spec 5333 51 5334
spec 5349 5272 5350
subst 5316 5318 5158 5346 5351
refl 5313
law 5353
subst 5315 5307 5158 5352 5354
+ 1 5310
= 5311 5356
= 5309 1
* 1 5272
+ 52 5359
* 5 5276
+ 1461 5361
= 5362 1
+ 1 5359
+ 5 5361
= 5365 8
* 5 5326
+ 5164 59
= 5367 5368
spec 73 5144 1473
spec 5369 296 5370
refl 5364
law 5372
subst 5366 5359 5280 5371 5373
+ 1 5361
= 5362 5375
refl 5360
law 5377
subst 5376 52 1 1466 5378
subst 5363 5364 5281 5374 5379
spec 1472 5272 1474
subst 5358 5360 5281 5380 5381
refl 5308
law 5383
subst 5357 5306 5281 5382 5384
subst 5312 5313 5282 5355 5385
* 5275 1
+ 59 70
= 5387 5388
spec 80 1 1196
spec 79 5 5390
spec 5389 5273 5391
subst 5279 5308 5282 5386 5392
subst 5279 5282 5161 5305 5393
* 13 4039
* 5275 4074
= 5396 5387
= 4074 1
+ 5272 51
+ 5276 51
= 5400 1
+ 51 296
+ 5144 5402
+ 5163 221
+ 51 5326
= 5404 5405
+ 5204 8
+ 5204 1
+ 5 5408
= 5407 5409
all 5410
spec 34 5144 1196
spec 5411 51 5412
spec 5406 296 5413
+ 296 51
+ 5144 5415
+ 398 51
+ 5163 5417
= 5418 5326
+ 1 398
= 3487 5420
spec 15 296 1196
spec 5421 51 5422
refl 5416
law 5424
subst 5419 5415 5402 5423 5425
+ 5276 1
+ 5163 3487
= 5427 5428
+ 5204 5
+ 5430 1
= 5431 5407
all 5432
spec 23 5144 1196
spec 5433 296 5434
spec 5429 51 5435
subst 5401 5416 5403 5426 5436
subst 5401 5403 5273 5414 5437
s 5272
= 1 5400
+ 5272 0
s 5441
+ 5276 0
s 5443
= 5444 198
add0 5272
law 5446
refl 5442
law 5448
subst 5445 5441 5272 5447 5449
addS 5272 0
law 5451
subst 5401 5442 5439 5450 5452
refl 5399
law 5454
subst 5440 5399 5439 5453 5455
= 4074 198
= 4073 1
+ 51 132
* 5459 296
* 5402 398
= 5461 1
+ 296 5144
spec 5421 5144 5422
+ 4790 5144
* 51 398
+ 5466 5163
+ 1 5163
= 5467 5468
spec 56 296 1196
refl 5465
law 5471
subst 5469 4790 296 5470 5472
* 5402 1
* 296 1
+ 55 5475
= 5474 5476
spec 1421 132 1422
spec 5477 296 5478
subst 5462 5465 5463 5473 5479
subst 5462 5463 5272 5464 5480
* 1 398
= 4073 5482
= 297 1
+ 132 51
+ 1 296
= 3475 5486
spec 15 132 1196
spec 5487 51 5488
= 1 5415
= 5415 1
+ 132 0
s 5492
+ 296 0
s 5494
= 5495 198
add0 132
law 5497
refl 5493
law 5499
subst 5496 5492 132 5498 5500
addS 132 0
law 5502
subst 5491 5493 294 5501 5503
refl 5485
law 5505
subst 5490 5485 294 5504 5506
subst 5484 5485 5459 5489 5507
refl 4038
law 5509
subst 5483 294 5459 5508 5510
subst 5458 5460 5272 5481 5511
refl 4039
law 5513
subst 5457 4038 5272 5512 5514
subst 5398 5439 5399 5456 5515
subst 5398 5399 5273 5438 5516
refl 5395
law 5518
subst 5397 4039 5273 5517 5519
= 5123 4079
spec 1429 1 1430
refl 5119
law 5523
subst 5521 8 13 5522 5524
subst 5271 5395 5274 5520 5525
subst 5271 5274 5161 5394 5526
refl 5120
law 5528
subst 5270 5119 5161 5527 5529
subst 5156 5162 5154 5268 5530
subst 5155 5120 5154 5531 5529
+ 5151 5281
+ 5167 132
+ 5166 5534
+ 17 5535
+ 5536 5284
= 5537 1
+ 5146 5150
+ 5145 5539
+ 1 5540
+ 5 5541
+ 5165 5535
+ 5164 5543
+ 5 5544
+ 17 5545
= 5546 1
+ 5 5540
+ 1 5548
+ 17 5544
+ 5 5550
= 5551 8
= 5550 1
+ 5 5539
+ 5145 5554
+ 17 5543
+ 5164 5556
= 5557 5185
+ 17 5192
+ 5165 25
= 5559 5560
+ 5 118
= 5220 5562
all 5563
spec 34 5 1196
spec 5564 5146 5565
spec 5561 5150 5566
refl 5555
law 5568
subst 5558 5554 5152 5567 5569
+ 17 5185
+ 5164 25
= 5571 5572
spec 5564 5145 5565
spec 5573 5539 5574
subst 5553 5555 5153 5570 5575
refl 5549
law 5577
subst 5552 5548 5153 5576 5578
spec 5564 1 5565
spec 32 5540 5580
subst 5547 5549 5154 5579 5581
+ 5150 5281
+ 5 5583
+ 5535 5284
+ 17 5585
= 5586 25
= 5585 1
+ 5146 5149
+ 5145 5589
+ 1 5590
+ 5147 5591
+ 5165 5534
+ 5164 5593
+ 5 5594
+ 5166 5595
= 5596 1
+ 5147 5590
+ 1 5598
+ 5166 5594
+ 5 5600
= 5601 8
= 5600 1
+ 5147 5589
+ 5145 5604
+ 5166 5593
+ 5164 5606
= 5607 5185
+ 5166 5192
+ 5166 1
+ 5165 5610
= 5609 5611
+ 5205 1
+ 5 5613
= 5208 5614
all 5615
spec 34 5147 1196
spec 5616 5146 5617
spec 5612 5149 5618
refl 5605
law 5620
subst 5608 5604 5539 5619 5621
+ 5166 5185
+ 5164 5610
= 5623 5624
spec 5616 5145 5617
spec 5625 5589 5626
subst 5603 5605 5540 5622 5627
refl 5599
law 5629
subst 5602 5598 5540 5628 5630
+ 5166 8
+ 5 5610
= 5632 5633
spec 5616 1 5617
spec 5634 5590 5635
subst 5597 5599 5541 5631 5636
+ 5149 5281
+ 5147 5638
+ 5534 5284
+ 5166 5640
= 5641 5610
= 5640 1
+ 5146 117
+ 5145 5644
+ 1 5645
+ 5148 5646
+ 5165 132
+ 5164 5648
+ 5 5649
+ 5167 5650
= 5651 1
+ 5148 5645
+ 1 5653
+ 5167 5649
+ 5 5655
= 5656 8
= 5655 1
+ 5148 5644
+ 5145 5659
+ 5167 5648
+ 5164 5661
= 5662 5185
+ 5167 5192
+ 5165 5201
= 5664 5665
* 117 456
+ 5667 8
+ 5667 1
+ 5 5669
= 5668 5670
all 5671
spec 34 5148 1196
spec 5672 5146 5673
spec 5666 117 5674
refl 5660
law 5676
subst 5663 5659 5589 5675 5677
+ 5167 5185
+ 5164 5201
= 5679 5680
spec 5672 5145 5673
spec 5681 5644 5682
subst 5658 5660 5590 5678 5683
refl 5654
law 5685
subst 5657 5653 5590 5684 5686
+ 5167 8
+ 5 5201
= 5688 5689
spec 5672 1 5673
spec 5690 5645 5691
subst 5652 5654 5591 5687 5692
+ 117 5281
+ 5148 5694
+ 132 5284
+ 5167 5696
= 5697 5201
= 5696 1
+ 117 5280
+ 1 5700
+ 132 5283
+ 5 5702
= 5703 8
= 5702 1
+ 117 5146
+ 5145 5706
+ 132 5165
+ 5164 5708
= 5709 5185
= 133 5269
spec 15 117 1196
spec 5711 5146 5712
refl 5707
law 5714
subst 5710 5706 5644 5713 5715
+ 132 5185
+ 5164 133
= 5717 5718
+ 296 8
+ 5 3475
= 5720 5721
all 5722
spec 34 117 1196
spec 5723 5145 5724
spec 5719 5146 5725
subst 5705 5707 5645 5716 5726
refl 5701
law 5728
subst 5704 5700 5645 5727 5729
+ 132 8
+ 5 133
= 5731 5732
spec 5723 1 5724
spec 5733 5280 5734
subst 5699 5701 5646 5730 5735
refl 5695
law 5737
subst 5698 5694 5646 5736 5738
+ 5534 1
+ 5167 133
= 5740 5741
+ 5667 5
+ 5743 1
= 5744 5668
all 5745
spec 23 5148 1196
spec 5746 117 5747
spec 5742 5281 5748
subst 5643 5695 5647 5739 5749
subst 5643 5647 5591 5693 5750
refl 5639
law 5752
subst 5642 5638 5591 5751 5753
+ 5535 1
+ 5166 5740
= 5755 5756
spec 5210 5149 5211
spec 5757 5281 5758
subst 5588 5639 5592 5754 5759
subst 5588 5592 5541 5637 5760
refl 5584
law 5762
subst 5587 5583 5541 5761 5763
+ 5536 1
+ 17 5755
= 5765 5766
spec 5222 5150 5223
spec 5767 5281 5768
subst 5538 5584 5542 5764 5769
subst 5538 5542 5154 5582 5770
+ 5151 4883
+ 5536 5136
= 5773 5765
= 5136 1
* 5273 1
* 5277 5
= 5777 1
* 5272 1
+ 55 5779
* 5276 5
+ 383 5781
= 5782 1
+ 1 5779
+ 5 5781
= 5785 8
= 5781 1
* 5144 1
+ 5788 5475
* 5163 5
* 398 5
+ 5790 5791
= 5792 1
+ 5145 5475
+ 5164 5791
= 5795 5185
* 398 1
= 5797 5482
spec 66 296 1196
spec 5798 1 5799
refl 5794
law 5801
subst 5796 5475 5146 5800 5802
+ 1 5791
= 5792 5804
= 5790 1
* 132 5146
* 296 5165
= 5808 1
* 1 132
* 5810 296
* 5148 1
* 5 5475
= 5812 5813
spec 86 1 1196
spec 85 132 5815
spec 5814 296 5816
* 132 1
* 5818 296
* 296 5
* 5820 398
= 5821 5482
= 5475 5146
spec 66 132 1196
spec 5823 1 5824
refl 5819
law 5826
subst 5822 5818 5810 5825 5827
= 1 5821
* 5820 1
* 296 59
= 5830 5831
* 5791 1
* 398 59
= 5833 5834
all 5835
spec 86 132 1196
spec 5836 1 5837
spec 5832 296 5838
subst 5829 5819 5807 5839 5827
subst 5809 5819 5811 5828 5840
subst 5809 5811 5145 5817 5841
* 132 5475
* 296 5791
= 5844 5475
refl 5843
law 5846
subst 5845 5475 5146 5800 5847
* 5163 1
* 296 5797
= 5849 5850
spec 5836 296 5837
spec 5851 1 5852
subst 5806 5843 5807 5848 5853
subst 5806 5807 5145 5842 5854
refl 5789
law 5856
subst 5805 5788 5145 5855 5857
subst 5793 5794 5280 5803 5858
* 5276 1
+ 5849 5797
= 5860 5861
* 5430 1
* 5204 1
+ 5864 59
= 5863 5865
all 5866
spec 80 5144 1196
spec 5867 296 5868
spec 5862 1 5869
subst 5787 5789 5280 5859 5870
refl 5784
law 5872
subst 5786 5779 5280 5871 5873
+ 1 5781
= 5782 5875
refl 5780
law 5877
subst 5876 55 1 1412 5878
subst 5783 5784 5281 5874 5879
* 5277 1
+ 55 5860
= 5881 5882
spec 1421 5272 1422
spec 5883 1 5884
subst 5778 5780 5281 5880 5885
= 5136 64
subst 5887 4039 5273 5517 5139
subst 5775 5776 5281 5886 5888
refl 5772
law 5890
subst 5774 4883 5281 5889 5891
+ 1 5136
= 5142 5893
= 5133 1
= 5133 5269
= 5132 1
= 5132 70
refl 5126
law 5899
subst 5898 4039 5273 5517 5900
subst 5897 5307 5158 5352 5901
refl 5127
law 5903
subst 5896 5126 5158 5902 5904
subst 5895 5188 5151 5226 5905
+ 5127 4883
refl 5907
law 5908
subst 5894 5127 5151 5906 5909
subst 5143 5772 5533 5892 5910
subst 5143 5533 5154 5771 5911
subst 5143 5154 5120 5532 5912
subst 5135 4883 17 5141 5913
subst 5125 5127 398 5131 5914
mp 5121 5122 5915
intro 5916
mp 5118 1196 5917
intro 5918
gen 5919
mp 5112 1196 5920
intro 5921
dne 5922
mp 5109 1196 5923
intro 5924
gen 5925
mp 357 5104 5926
intro 5927
dne 5928
mp 902 5098 5929
intro 5930
intro 5931
intro 5932
gen 5933
gen 5934
gen 5935
gen 5936
gen 5937
mp 912 5091 5938
intro 5939
* 132 117
+ 5941 17
* 572 5942
+ 117 5943
= 5944 1
* 5 117
* 1 5946
* 17 117
* 1 5948
* 117 117
* 17 5950
* 1 5951
+ 17 5948
+ 5 5953
+ 5952 5954
+ 5949 5955
+ 5947 5956
+ 64 5957
* 5 5942
+ 5959 117
* 5960 294
+ 5961 17
= 1 5962
= 5962 1
+ 5952 5953
+ 5949 5965
+ 5947 5966
+ 64 5967
+ 5968 5
* 17 132
* 5 5970
* 117 132
* 5 5972
* 132 132
* 117 5974
* 5 5975
+ 117 5972
+ 5976 5977
+ 5973 5978
+ 5971 5979
+ 1462 5980
+ 5981 17
= 5982 1
+ 5967 5
+ 64 5984
+ 5980 17
+ 1462 5986
+ 1462 1
= 5987 5988
= 5986 1
+ 5966 5
+ 5947 5991
+ 5979 17
+ 5971 5993
+ 5971 1
= 5994 5995
= 5993 1
+ 5965 5
+ 5949 5998
+ 5978 17
+ 5973 6000
+ 5973 1
= 6001 6002
= 6000 1
+ 5953 5
+ 5952 6005
+ 5977 17
+ 5976 6007
+ 5976 1
= 6008 6009
= 6007 1
+ 5 5948
+ 17 6012
+ 117 25
+ 17 118
= 6014 6015
all 5733
spec 34 17 1196
spec 6017 5 6018
spec 6016 5948 6019
+ 5948 5
+ 17 6021
+ 5972 17
+ 117 6023
= 6024 118
+ 5972 1
+ 1 5972
= 6026 6027
spec 15 5948 1196
spec 6028 5 6029
refl 6022
law 6031
subst 6025 6021 6012 6030 6032
+ 5977 1
+ 117 6026
= 6034 6035
+ 3565 1
= 6037 5731
all 6038
spec 23 17 1196
spec 6039 5948 6040
spec 6036 5 6041
subst 6011 6022 6013 6033 6042
subst 6011 6013 5954 6020 6043
refl 6006
law 6045
subst 6010 6005 5954 6044 6046
+ 5978 1
+ 5976 6034
= 6048 6049
* 296 296
* 132 6051
* 17 6052
+ 6053 5
+ 6054 1
+ 6053 8
= 6055 6056
all 6057
spec 23 5952 1196
spec 6058 5953 6059
spec 6050 5 6060
subst 6004 6006 5955 6047 6061
refl 5999
law 6063
subst 6003 5998 5955 6062 6064
+ 5979 1
+ 5973 6048
= 6066 6067
* 17 5144
+ 6069 5
+ 6070 1
+ 6069 8
= 6071 6072
all 6073
spec 23 5949 1196
spec 6074 5965 6075
spec 6068 5 6076
subst 5997 5999 5956 6065 6077
refl 5992
law 6079
subst 5996 5991 5956 6078 6080
+ 5980 1
+ 5971 6066
= 6082 6083
* 117 296
* 17 6085
+ 6086 5
+ 6087 1
+ 6086 8
= 6088 6089
all 6090
spec 23 5947 1196
spec 6091 5966 6092
spec 6084 5 6093
subst 5990 5992 5957 6081 6094
refl 5985
law 6096
subst 5989 5984 5957 6095 6097
+ 5981 1
+ 1462 6082
= 6099 6100
+ 6021 1
+ 5948 8
= 6102 6103
all 6104
spec 23 64 1196
spec 6105 5967 6106
spec 6101 5 6107
subst 5983 5985 5958 6098 6108
= 5962 42
= 5961 1
+ 5949 17
+ 64 6112
+ 51 117
* 6113 6114
+ 5973 117
+ 1462 6116
* 6117 5459
= 6118 1
+ 64 5947
+ 6120 5966
+ 1462 5971
+ 6122 1
+ 1462 5995
= 6123 6124
spec 6105 5947 6106
spec 6125 5966 6126
* 64 6114
* 6112 6114
+ 6128 6129
* 1462 5459
* 6116 5459
+ 6131 6132
= 6133 1
+ 6120 6129
+ 6122 6132
= 6136 6123
= 6132 1
+ 5949 5952
+ 6139 5953
+ 5973 5976
+ 6141 1
+ 5973 6009
= 6142 6143
spec 6074 5952 6075
spec 6144 5953 6145
* 5949 6114
* 17 6114
+ 6147 6148
* 5973 5459
* 117 5459
+ 6150 6151
= 6152 1
+ 6139 6148
+ 6141 6151
= 6155 6142
= 6151 1
+ 5319 5948
* 117 51
+ 6159 5972
= 6160 6027
spec 53 17 1196
refl 6158
law 6163
subst 6161 5319 17 6162 6164
* 117 221
+ 6159 648
= 6166 6167
* 132 8
* 132 5
+ 6170 5818
= 6169 6171
all 6172
spec 74 17 1196
spec 6173 51 6174
spec 6168 117 6175
subst 6157 6158 5953 6165 6176
refl 6154
law 6178
subst 6156 6148 5953 6177 6179
+ 1 6151
= 6152 6181
= 6150 1
* 5949 51
* 5949 117
+ 6184 6185
* 5973 51
* 5973 132
+ 6187 6188
= 6189 1
+ 5949 6185
+ 5973 6188
= 6192 6002
= 6188 1
* 5948 117
* 1 6195
* 5972 132
* 5 6197
= 6198 59
* 5972 1
* 117 5818
= 6200 6201
* 6170 1
* 132 59
= 6203 6204
all 6205
spec 86 17 1196
spec 6206 117 6207
spec 6202 117 6208
refl 6196
law 6210
subst 6199 6195 5951 6209 6211
* 5973 1
* 5 6200
= 6213 6214
spec 85 5948 5815
spec 6215 117 6216
subst 6194 6196 5952 6212 6217
refl 6191
law 6219
subst 6193 6185 5952 6218 6220
+ 1 6188
= 6189 6222
spec 53 5949 1196
refl 6186
law 6225
subst 6223 6184 5949 6224 6226
subst 6190 6191 6139 6221 6227
* 5973 221
+ 6187 6213
= 6229 6230
* 6069 8
* 6069 5
* 6069 1
+ 6233 6234
= 6232 6235
all 6236
spec 74 5949 1196
spec 6237 51 6238
spec 6231 117 6239
subst 6183 6186 6139 6228 6240
refl 6149
law 6242
subst 6182 6147 6139 6241 6243
subst 6153 6154 6140 6180 6244
* 6116 1
+ 6213 648
= 6246 6247
* 6070 1
+ 6234 59
= 6249 6250
all 6251
spec 80 5949 1196
spec 6252 17 6253
spec 6248 6114 6254
subst 6138 6149 6140 6245 6255
subst 6138 6140 5966 6146 6256
refl 6135
law 6258
subst 6137 6129 5966 6257 6259
+ 1 6132
= 6133 6261
= 6131 1
* 64 51
* 64 117
+ 6264 6265
* 1462 51
* 1462 132
+ 6267 6268
= 6269 1
+ 64 6265
+ 1462 6268
= 6272 5988
* 1462 1
* 5 70
= 6274 6275
spec 85 5 5815
spec 6276 117 6277
refl 6271
law 6279
subst 6273 6265 5947 6278 6280
+ 1 6268
= 6269 6282
spec 53 64 1196
refl 6266
law 6285
subst 6283 6264 64 6284 6286
subst 6270 6271 6120 6281 6287
* 1462 221
+ 6267 6274
= 6289 6290
* 5948 8
* 5948 5
* 5948 1
+ 6293 6294
= 6292 6295
all 6296
spec 74 64 1196
spec 6297 51 6298
spec 6291 117 6299
subst 6263 6266 6120 6288 6300
refl 6130
law 6302
subst 6262 6128 6120 6301 6303
subst 6134 6135 6121 6260 6304
* 6117 1
+ 6274 6246
= 6306 6307
* 6021 1
+ 6294 59
= 6309 6310
all 6311
spec 80 64 1196
spec 6312 6112 6313
spec 6308 6114 6314
subst 6119 6130 6121 6305 6315
subst 6119 6121 5968 6127 6316
* 6113 233
* 6117 294
= 6319 6306
= 294 1
+ 117 51
spec 5711 51 5712
= 1 5485
= 5485 1
+ 117 0
s 6326
= 5493 198
add0 117
law 6329
refl 6327
law 6331
subst 6328 6326 117 6330 6332
addS 117 0
law 6334
subst 6325 6327 233 6333 6335
refl 6322
law 6337
subst 6324 6322 233 6336 6338
subst 6321 6322 6114 6323 6339
refl 6318
law 6341
subst 6320 233 6114 6340 6342
* 1 294
= 5961 6344
= 5960 1
+ 64 5949
+ 6347 17
+ 1462 5973
+ 6349 1
+ 1462 6002
= 6350 6351
spec 6105 5949 6106
spec 6352 17 6353
= 5960 3763
= 5959 1
* 1 6012
* 5 25
+ 1462 59
= 6358 6359
spec 73 5 1473
spec 6360 5948 6361
= 5959 59
= 5942 1
= 5942 42
= 5818 5810
spec 66 117 1196
spec 6366 17 6367
refl 881
law 6369
subst 6365 791 5948 6368 6370
subst 6364 6021 6012 6030 6371
refl 884
law 6373
subst 6363 881 6012 6372 6374
subst 6356 6357 6347 6362 6375
refl 885
law 6377
subst 6355 884 6347 6376 6378
subst 6346 6348 6113 6354 6379
refl 886
law 6381
subst 6345 885 6113 6380 6382
subst 6111 6318 6115 6343 6383
subst 6111 6115 5968 6317 6384
refl 887
law 6386
subst 6110 886 5968 6385 6387
subst 5964 5969 5958 6109 6388
subst 5963 887 5958 6389 6387
+ 5952 6012
+ 5949 6391
+ 5947 6392
+ 64 6393
+ 17 6394
+ 17 5972
+ 5976 6396
+ 5973 6397
+ 5971 6398
+ 1462 6399
+ 117 6400
= 6401 1
+ 17 6393
+ 64 6403
+ 117 6399
+ 1462 6405
= 6406 5988
= 6405 1
+ 17 6392
+ 5947 6409
+ 117 6398
+ 5971 6411
= 6412 5995
= 6411 1
+ 17 6391
+ 5949 6415
+ 117 6397
+ 5973 6417
= 6418 6002
= 6417 1
+ 5952 6013
+ 117 6396
+ 5976 6422
= 6423 6009
refl 6421
law 6425
subst 6424 6013 5954 6020 6426
+ 117 6009
+ 5976 118
= 6428 6429
spec 6017 5952 6018
spec 6430 6012 6431
subst 6420 6421 5955 6427 6432
refl 6416
law 6434
subst 6419 6415 5955 6433 6435
+ 117 6002
+ 5973 118
= 6437 6438
spec 6017 5949 6018
spec 6439 6391 6440
subst 6414 6416 5956 6436 6441
refl 6410
law 6443
subst 6413 6409 5956 6442 6444
+ 117 5995
+ 5971 118
= 6446 6447
spec 6017 5947 6018
spec 6448 6392 6449
subst 6408 6410 5957 6445 6450
refl 6404
law 6452
subst 6407 6403 5957 6451 6453
+ 117 5988
+ 1462 118
= 6455 6456
spec 6017 64 6018
spec 6457 6393 6458
subst 6402 6404 5958 6454 6459
= 5944 118
= 5943 1
* 1 117
+ 1 6463
+ 51 6464
* 6465 6012
* 5 132
+ 5 6467
+ 51 6468
* 6469 6396
= 6470 1
+ 5947 6139
+ 64 6472
+ 6012 6473
+ 5971 6141
+ 1462 6475
+ 6396 6476
= 6477 1
+ 5952 5948
+ 5949 6479
+ 5947 6480
+ 64 6481
+ 5 6482
+ 5976 5972
+ 5973 6484
+ 5971 6485
+ 1462 6486
+ 17 6487
= 6488 1
+ 5 6481
+ 64 6490
+ 17 6486
+ 1462 6492
= 6493 5988
= 6492 1
+ 5 6480
+ 5947 6496
+ 17 6485
+ 5971 6498
= 6499 5995
= 6498 1
+ 5 6479
+ 5949 6502
+ 17 6484
+ 5973 6504
= 6505 6002
+ 17 6009
+ 5976 25
= 6507 6508
spec 5564 5952 5565
spec 6509 5948 6510
refl 6503
law 6512
subst 6506 6502 6391 6511 6513
+ 17 6002
+ 5973 25
= 6515 6516
spec 5564 5949 5565
spec 6517 6479 6518
subst 6501 6503 6392 6514 6519
refl 6497
law 6521
subst 6500 6496 6392 6520 6522
+ 17 5995
+ 5971 25
= 6524 6525
spec 5564 5947 5565
spec 6526 6480 6527
subst 6495 6497 6393 6523 6528
refl 6491
law 6530
subst 6494 6490 6393 6529 6531
+ 17 5988
+ 1462 25
= 6533 6534
spec 5564 64 5565
spec 6535 6481 6536
subst 6489 6491 6394 6532 6537
+ 5948 6473
+ 5 6539
+ 5972 6476
+ 17 6541
= 6542 25
= 6541 1
+ 5948 6472
+ 64 6545
+ 5972 6475
+ 1462 6547
= 6548 5988
= 6547 1
+ 5948 6139
+ 5947 6551
+ 5972 6141
+ 5971 6553
= 6554 5995
= 6553 1
+ 5948 5952
+ 5949 6557
+ 5972 5976
+ 5973 6559
= 6560 6002
spec 6028 5952 6029
refl 6558
law 6563
subst 6561 6557 6479 6562 6564
+ 5972 6002
+ 5973 6026
= 6566 6567
+ 5144 8
+ 5144 1
+ 5 6570
= 6569 6571
all 6572
spec 34 5948 1196
spec 6573 5949 6574
spec 6568 5952 6575
subst 6556 6558 6480 6565 6576
refl 6552
law 6578
subst 6555 6551 6480 6577 6579
+ 5972 5995
+ 5971 6026
= 6581 6582
spec 6573 5947 6574
spec 6583 6139 6584
subst 6550 6552 6481 6580 6585
refl 6546
law 6587
subst 6549 6545 6481 6586 6588
+ 5972 5988
+ 1462 6026
= 6590 6591
spec 6573 64 6574
spec 6592 6472 6593
subst 6544 6546 6482 6589 6594
refl 6540
law 6596
subst 6543 6539 6482 6595 6597
+ 6396 1
+ 17 6026
= 6599 6600
spec 5222 5948 5223
spec 6601 6473 6602
subst 6478 6540 6483 6598 6603
subst 6478 6483 6394 6538 6604
* 51 6012
* 6464 6012
+ 6606 6607
* 51 6396
* 6468 6396
+ 6609 6610
= 6611 1
+ 6012 6607
+ 6396 6610
= 6614 6599
= 6610 1
+ 5947 5952
+ 6347 6617
+ 5971 5976
+ 6349 6619
= 6620 1
+ 5949 6617
+ 64 6622
+ 5973 6619
+ 1462 6624
= 6625 5988
+ 5973 5995
+ 5971 6002
= 6627 6628
+ 6069 1
+ 5 6630
= 6072 6631
all 6632
spec 34 5949 1196
spec 6633 5947 6634
spec 6629 5952 6635
refl 6623
law 6637
subst 6626 6622 6472 6636 6638
spec 6352 6617 6353
subst 6621 6623 6473 6639 6640
* 6463 6012
+ 6357 6642
* 5 6396
* 6467 6396
+ 6644 6645
= 6646 1
+ 6347 6642
+ 6349 6645
= 6649 6350
= 6645 1
* 6463 5
* 6463 5948
+ 6652 6653
* 6467 17
* 6467 5972
+ 6655 6656
= 6657 1
+ 5947 6653
+ 5971 6656
= 6660 5995
= 6656 1
* 117 5948
* 1 6663
* 132 5972
* 5 6665
= 6666 59
= 6665 1
* 791 117
* 5941 132
= 6670 5810
refl 6669
law 6672
subst 6671 791 5948 6368 6673
= 1 6670
* 5941 1
* 132 648
= 6676 6677
all 5832
spec 86 117 1196
spec 6679 17 6680
spec 6678 117 6681
subst 6675 6669 6663 6682 6673
subst 6668 6669 6195 6674 6683
subst 6668 6195 5951 6209 6684
refl 6664
law 6686
subst 6667 6663 5951 6685 6687
* 6467 1
* 5 5818
= 6689 6690
spec 85 117 5815
spec 6691 5948 6692
subst 6662 6664 5952 6688 6693
refl 6659
law 6695
subst 6661 6653 5952 6694 6696
+ 1 6656
= 6657 6698
= 6655 1
* 1 153
* 5 151
= 6702 59
spec 6366 5 6367
refl 6701
law 6705
subst 6703 153 5946 6704 6706
spec 6691 5 6692
subst 6700 6701 5947 6707 6708
refl 6654
law 6710
subst 6699 6652 5947 6709 6711
subst 6658 6659 6617 6697 6712
* 6467 25
+ 6655 6689
= 6714 6715
* 17 296
* 6717 8
* 6717 5
* 6717 1
+ 6719 6720
= 6718 6721
all 6722
spec 74 6463 1196
spec 6723 5 6724
spec 6716 5948 6725
subst 6651 6654 6617 6713 6726
refl 6648
law 6728
subst 6650 6642 6617 6727 6729
+ 1 6645
= 6646 6731
refl 6643
law 6733
subst 6732 6357 6347 6362 6734
subst 6647 6648 6618 6730 6735
* 6468 1
+ 59 6689
= 6737 6738
spec 79 6463 5390
spec 6739 6012 6740
subst 6616 6643 6618 6736 6741
subst 6616 6618 6473 6641 6742
refl 6613
law 6744
subst 6615 6607 6473 6743 6745
+ 1 6610
= 6611 6747
= 6609 1
* 51 5948
+ 383 6750
* 51 5972
+ 1501 6752
= 6753 1
+ 5 6750
+ 17 6752
= 6756 25
spec 56 5948 1196
refl 6755
law 6759
subst 6757 6750 5948 6758 6760
+ 1 6752
= 6753 6762
refl 6751
law 6764
subst 6763 383 5 1507 6765
subst 6754 6755 6012 6761 6766
* 51 25
+ 1501 55
= 6768 6769
spec 1524 5 1525
spec 6770 5948 6771
subst 6749 6751 6012 6767 6772
refl 6608
law 6774
subst 6748 6606 6012 6773 6775
subst 6612 6613 6474 6746 6776
* 6469 1
+ 55 6737
= 6778 6779
spec 1421 6464 1422
spec 6780 6012 6781
subst 6471 6608 6474 6777 6782
subst 6471 6474 6394 6605 6783
* 6465 881
* 6469 5942
= 6786 6778
refl 6785
law 6788
subst 6787 881 6012 6372 6789
* 1 5942
= 5943 6791
= 572 1
+ 6464 51
+ 6468 51
= 6795 1
+ 51 6463
+ 1 6797
+ 5 221
= 6799 1234
spec 34 1 1196
spec 33 51 6801
spec 6800 6463 6802
+ 6463 51
+ 1 6804
+ 6467 51
+ 5 6806
= 6807 8
+ 6467 1
+ 1 6467
= 6809 6810
spec 15 6463 1196
spec 6811 51 6812
refl 6805
law 6814
subst 6808 6804 6797 6813 6815
+ 6468 1
+ 5 6809
= 6817 6818
spec 22 6463 5265
spec 6819 51 6820
subst 6796 6805 6798 6816 6821
subst 6796 6798 6465 6803 6822
s 6464
= 1 6795
+ 6464 0
s 6826
+ 6468 0
s 6828
= 6829 198
add0 6464
law 6831
refl 6827
law 6833
subst 6830 6826 6464 6832 6834
addS 6464 0
law 6836
subst 6796 6827 6824 6835 6837
refl 6794
law 6839
subst 6825 6794 6824 6838 6840
= 572 198
= 302 1
* 6114 1
* 5459 5
= 6845 1
+ 55 648
+ 383 6170
= 6848 1
+ 1 648
+ 5 6170
= 6851 8
spec 6366 1 6367
refl 6850
law 6854
subst 6852 648 6463 6853 6855
+ 1 6170
= 6848 6857
refl 6847
law 6859
subst 6858 55 1 1412 6860
subst 6849 6850 6464 6856 6861
* 5459 1
+ 55 5818
= 6863 6864
spec 1421 117 1422
spec 6865 1 6866
subst 6846 6847 6464 6862 6867
= 302 64
refl 238
law 6870
subst 6869 233 6114 6340 6871
subst 6843 6844 6464 6868 6872
refl 880
law 6874
subst 6842 238 6464 6873 6875
subst 6793 6824 6794 6841 6876
subst 6793 6794 6465 6823 6877
refl 882
law 6879
subst 6792 880 6465 6878 6880
subst 6462 6785 6466 6790 6881
subst 6462 6466 6394 6784 6882
refl 883
law 6884
subst 6461 882 6394 6883 6885
subst 5945 6395 5958 6460 6886
subst 5945 5958 887 6390 6887
gen 6888
gen 6889
gen 6890
gen 6891
mp 892 5940 6892
intro 6893
imp 861 4660
all 6895
imp 6896 89
all 6897
imp 6898 89
imp 209 6899
all 6900
spec 6900 1 1196
spec 97 1 1196
mp 97 6902 6903
intro 6904
imp 237 4660
all 6906
imp 6907 89
all 6908
imp 6909 89
imp 290 6910
imp 6900 6911
all 6912
= 7 0
imp 6914 89
all 6915
imp 6916 89
imp 6917 870
all 6918
imp 6919 89
all 6920
imp 6921 89
imp 102 6922
ind 6900
* 6 117
s 6925
* 6926 1
* 253 0
s 6928
= 6927 6929
imp 6930 89
all 6931
imp 6932 89
imp 6917 6933
all 6934
spec 6920 0 1196
spec 186 1 1196
imp 102 191
imp 526 6938
imp 113 1558
imp 1293 6940
all 6941
spec 130 198 1196
spec 6942 0 6943
spec 6939 1 6944
mp 6917 6945 1196
spec 102 1 1196
mp 102 6946 6947
mp 185 6937 6948
intro 6949
dne 6950
intro 6951
gen 6952
mp 6935 6936 6953
intro 6954
intro 6955
mp 6923 6924 6956
spec 4598 5 4599
mp 107 6958 4601
mp 290 6959 1196
mp 209 1196 6960
= 7 294
imp 6962 89
all 6963
imp 6964 89
* 4074 17
s 6966
= 4670 6967
imp 6968 89
all 6969
imp 6970 89
imp 6965 6971
all 6972
imp 6973 89
all 6974
imp 6975 89
* 822 5
= 6977 4884
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
= 118 117
imp 6984 89
all 6985
imp 6986 89
* 936 5
= 6988 4896
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 1373 6995
imp 4826 6996
imp 4072 6997
imp 4065 6998
imp 3647 4122
imp 225 7000
all 7001
* 1013 5
s 4922
= 7003 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 290 7011
imp 4203 7012
imp 7002 7013
imp 4118 7014
all 7015
= 221 456
imp 7017 89
all 7018
imp 7019 89
= 59 661
imp 7021 89
all 7022
imp 7023 89
imp 806 7024
imp 225 7025
all 7026
* 1045 5
* 3335 1
s 7029
= 7028 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 290 7037
imp 817 7038
imp 7027 7039
imp 7020 7040
all 7041
all 7042
spec 838 117 1196
spec 7043 17 7044
spec 7016 17 7045
spec 6999 5 7046
mp 802 7047 1196
mp 813 7048 1196
spec 97 17 1196
mp 6987 7049 7050
mp 1067 7051 1196
= 7 297
imp 7053 89
all 7054
imp 7055 89
* 5027 17
s 7057
= 5059 7058
imp 7059 89
all 7060
imp 7061 89
imp 7056 7062
all 7063
imp 7064 89
all 7065
imp 7066 89
= 7 399
imp 7068 89
all 7069
imp 7070 89
* 4347 1
* 4378 17
s 7073
= 7072 7074
imp 7075 89
all 7076
imp 7077 89
imp 7071 7078
all 7079
imp 7080 89
all 7081
imp 7082 89
* 132 7058
+ 7084 17
* 5027 7085
s 7086
= 5059 7087
imp 7088 89
all 7089
imp 7090 89
imp 7056 7091
all 7092
* 17 4884
+ 7094 1
spec 7081 7095 1196
* 1045 1
= 7097 5
imp 7098 89
all 7099
imp 7100 89
s 5136
* 4724 7102
* 117 7102
+ 7104 5
* 4074 7105
s 7106
= 1 7087
* 5027 1
s 7109
* 132 7110
+ 7111 1
* 5027 7112
s 7113
* 5029 7110
= 7114 7115
* 4378 1
s 7117
* 5 7118
+ 7119 1
* 4378 7120
s 7121
* 4378 5
s 7123
* 7124 7118
= 7122 7125
all 7126
spec 849 4074 1196
spec 7127 117 7128
spec 7116 5 7129
refl 7107
law 7131
subst 7108 7107 7103 7130 7132
imp 1374 89
* 5029 7058
= 5059 7135
imp 7136 89
all 7137
imp 7138 89
* 4378 296
s 7140
= 7097 7141
imp 7142 89
all 7143
imp 7144 89
* 7141 5
= 7097 7146
imp 7147 89
all 7148
imp 7149 89
imp 7145 7150
= 4979 17
imp 7152 89
all 7153
imp 7154 89
= 4979 69
imp 7156 89
all 7157
imp 7158 89
imp 7155 7159
all 7160
* 198 398
s 7162
spec 659 7163 1196
spec 7161 4724 7164
spec 7151 7102 7165
= 7 296
imp 7167 89
all 7168
imp 7169 89
= 7072 7141
imp 7171 89
all 7172
imp 7173 89
imp 5056 7174
spec 7175 1 1196
spec 215 1 1196
spec 214 132 7177
spec 758 1 1196
spec 757 132 7179
mp 7056 7180 1196
mp 3483 7178 7181
mp 7134 7182 1196
mp 7170 7176 7183
mp 5063 7166 7184
mp 7139 1196 7185
intro 7186
* 4378 117
s 7188
* 7141 7189
= 7072 7190
imp 7191 89
all 7192
imp 7193 89
= 1 5
refl 1
law 7196
subst 7195 1 132 1196 7197
* 399 661
s 7199
* 7200 1
= 7201 5
imp 7202 89
all 7203
imp 7204 89
* 7102 4724
= 1 7135
* 5029 1
* 1 5029
= 7208 7209
spec 66 4724 1196
spec 7210 7102 7211
refl 7103
law 7213
subst 7207 7103 7206 7212 7214
* 3305 1
= 7216 7058
imp 7217 89
all 7218
imp 7219 89
= 7201 7189
imp 7221 89
all 7222
imp 7223 89
* 7189 5
= 7201 7225
imp 7226 89
all 7227
imp 7228 89
imp 7224 7229
* 1627 1050
s 7231
* 7232 1
= 7233 17
imp 7234 89
all 7235
imp 7236 89
= 7233 69
imp 7238 89
all 7239
imp 7240 89
imp 7237 7241
all 7242
spec 659 3276 1196
spec 7243 7102 7244
spec 7230 4724 7245
* 3276 17
= 7247 7102
spec 7218 17 1196
mp 7248 7249 1196
intro 7250
mp 7220 7246 7251
subst 7205 7206 7103 7215 7252
subst 7194 132 1 7198 7253
mp 7139 1196 7254
intro 7255
mp 7134 7187 7256
intro 7257
dne 7258
subst 7101 7103 7107 7133 7259
intro 7260
gen 7261
mp 7093 7096 7262
intro 7263
mp 7083 1196 7264
intro 7265
gen 7266
mp 6980 1196 7267
intro 7268
dne 7269
mp 7067 1196 7270
intro 7271
gen 7272
mp 6983 7052 7273
intro 7274
dne 7275
mp 6976 1196 7276
intro 7277
gen 7278
mp 6898 6961 7279
intro 7280
dne 7281
intro 7282
intro 7283
gen 7284
mp 6913 6957 7285
mp 6901 6905 7286
intro 7287
intro 7288
gen 7289
gen 7290
mp 879 6894 7291
intro 7292
s 153
* 17 7294
+ 7295 5
* 117 7296
s 7297
= 7298 1
* 17 17
* 5 7300
* 1 7301
+ 1403 1462
+ 7302 7303
+ 51 7304
s 791
* 7306 7294
= 1 7307
= 7307 1
+ 51 1462
+ 51 1403
* 7310 7311
+ 51 5948
+ 51 5946
* 7313 7314
= 7315 1
+ 7302 1462
+ 7311 7317
* 5 5951
+ 7319 5948
+ 7314 7320
= 7321 1
+ 1403 7317
+ 51 7323
+ 5946 7320
+ 51 7325
= 7326 221
+ 7319 1
+ 5946 7328
+ 5946 1
+ 7319 7330
= 7329 7331
+ 5970 8
+ 5970 1
+ 5 7334
= 7333 7335
all 7336
spec 34 1403 1196
spec 7337 7302 7338
spec 7332 1462 7339
refl 7324
law 7341
subst 7327 7323 7304 7340 7342
+ 7314 1
+ 51 7330
= 7344 7345
spec 1236 1403 1237
spec 7346 7317 7347
subst 7322 7324 7305 7343 7348
* 51 7311
* 1462 7311
+ 7350 7351
* 51 7314
* 5948 7314
+ 7353 7354
= 7355 1
+ 7311 7351
+ 7314 7354
= 7358 7344
= 7354 1
+ 1462 7302
+ 5948 1
+ 1 5948
= 7362 7363
spec 15 1462 1196
spec 7364 7302 7365
* 1462 1403
+ 6267 7367
* 5948 51
* 5948 5946
+ 7369 7370
= 7371 1
+ 1462 7367
+ 5948 7370
= 7374 7362
= 7370 1
* 1 7300
* 5 7377
* 5 5950
* 17 7379
= 7380 1
* 64 7300
spec 6276 7300 6277
* 59 7300
* 69 5950
* 1 5950
= 7385 7386
refl 7384
law 7388
subst 7387 59 64 1406 7389
= 1 7385
* 153 1
* 117 59
= 7392 7393
all 7394
spec 86 5 1196
spec 7395 1 7396
spec 84 7300 7397
subst 7391 7384 7378 7398 7389
subst 7381 7384 7382 7390 7399
subst 7381 7382 7302 7383 7400
* 17 1403
* 5 7402
* 117 5946
* 17 7404
= 7405 70
= 7404 1
* 1403 17
* 5946 1
* 5 648
= 7409 7410
spec 85 17 5815
spec 7411 17 7412
* 70 17
* 153 117
= 7415 6463
= 648 6463
spec 66 17 1196
spec 7417 1 7418
refl 7414
law 7420
subst 7416 70 1403 7419 7421
= 1 7415
spec 6206 1 6207
spec 7394 17 7424
subst 7423 7414 7402 7425 7421
subst 7407 7414 7408 7422 7426
subst 7407 7408 7377 7413 7427
refl 7403
law 7429
subst 7406 7402 7377 7428 7430
* 17 648
= 6294 7432
spec 7395 17 7396
spec 7433 1403 7434
subst 7376 7403 7378 7431 7435
subst 7376 7378 7302 7401 7436
refl 7373
law 7438
subst 7375 7367 7302 7437 7439
+ 1 7370
= 7371 7441
spec 53 1462 1196
refl 7368
law 7444
subst 7442 6267 1462 7443 7445
subst 7372 7373 7361 7440 7446
* 5948 221
+ 7369 6294
= 7448 7449
* 5972 8
* 5972 5
+ 7452 6200
= 7451 7453
all 7454
spec 74 1462 1196
spec 7455 51 7456
spec 7450 1403 7457
subst 7360 7368 7361 7447 7458
subst 7360 7361 7317 7366 7459
refl 7357
law 7461
subst 7359 7351 7317 7460 7462
+ 1 7354
= 7355 7464
= 7353 1
* 51 1403
+ 1499 7467
* 51 5946
+ 1499 7469
= 7470 1
+ 51 7467
+ 51 7469
= 7473 221
spec 56 1403 1196
refl 7472
law 7476
subst 7474 7467 1403 7475 7477
+ 1 7469
= 7470 7479
refl 7468
law 7481
subst 7480 1499 51 1513 7482
subst 7471 7472 7311 7478 7483
spec 1520 1403 1526
subst 7466 7468 7311 7484 7485
refl 7352
law 7487
subst 7465 7350 7311 7486 7488
subst 7356 7357 7318 7463 7489
* 7313 1
+ 55 6294
= 7491 7492
spec 1421 1462 1422
spec 7493 7311 7494
subst 7316 7352 7318 7490 7495
subst 7316 7318 7305 7349 7496
* 7310 840
* 7313 7294
= 7499 7491
= 7294 1
+ 1403 51
+ 1 5946
= 7330 7503
spec 15 1403 1196
spec 7504 51 7505
s 1403
+ 5946 51
= 1 7508
= 7508 1
+ 1403 0
s 7511
+ 5946 0
s 7513
= 7514 198
add0 1403
law 7516
refl 7512
law 7518
subst 7515 7511 1403 7517 7519
addS 1403 0
law 7521
subst 7510 7512 7507 7520 7522
refl 7502
law 7524
subst 7509 7502 7507 7523 7525
= 7294 198
refl 840
law 7528
subst 7527 70 1403 7419 7529
subst 7501 7507 7502 7526 7530
subst 7501 7502 7311 7506 7531
refl 7498
law 7533
subst 7500 840 7311 7532 7534
* 1 7294
= 7307 7536
= 7306 1
+ 1462 51
spec 7364 51 7365
s 1462
+ 5948 51
= 1 7542
= 7542 1
+ 1462 0
s 7545
+ 5948 0
s 7547
= 7548 198
add0 1462
law 7550
refl 7546
law 7552
subst 7549 7545 1462 7551 7553
addS 1462 0
law 7555
subst 7544 7546 7541 7554 7556
refl 7539
law 7558
subst 7543 7539 7541 7557 7559
= 7306 198
spec 7417 5 7418
refl 845
law 7563
subst 7561 69 1462 7562 7564
subst 7538 7541 7539 7560 7565
subst 7538 7539 7310 7540 7566
refl 846
law 7568
subst 7537 845 7310 7567 7569
subst 7309 7498 7312 7535 7570
subst 7309 7312 7305 7497 7571
subst 7308 846 7305 7572 7569
+ 7304 51
+ 5946 5948
+ 7319 7575
+ 7576 51
= 7577 1
+ 51 7303
+ 7302 7579
+ 7319 221
+ 51 7328
= 7581 7582
* 17 5975
+ 7584 8
+ 7584 1
+ 5 7586
= 7585 7587
all 7588
spec 34 7302 1196
spec 7589 51 7590
spec 7583 7303 7591
+ 7303 51
+ 7302 7593
+ 7575 51
+ 7319 7595
= 7596 7328
= 7595 1
+ 1403 7310
+ 5946 221
= 7600 7345
spec 7337 51 7338
spec 7601 1462 7602
+ 1403 7539
+ 5946 7542
= 7605 7330
refl 7604
law 7607
subst 7606 7539 7310 7540 7608
+ 7575 1
+ 5946 7362
= 7610 7611
+ 5970 5
+ 7613 1
= 7614 7333
all 7615
spec 23 1403 1196
spec 7616 1462 7617
spec 7612 51 7618
subst 7598 7604 7599 7609 7619
subst 7598 7599 7579 7603 7620
refl 7594
law 7622
subst 7597 7593 7579 7621 7623
+ 7576 1
+ 7319 7610
= 7625 7626
+ 7584 5
+ 7628 1
= 7629 7585
all 7630
spec 23 7302 1196
spec 7631 7303 7632
spec 7627 51 7633
subst 7578 7594 7580 7624 7634
subst 7578 7580 7305 7592 7635
s 7304
= 1 7577
+ 7304 0
s 7639
+ 7576 0
s 7641
= 7642 198
add0 7304
law 7644
refl 7640
law 7646
subst 7643 7639 7304 7645 7647
addS 7304 0
law 7649
subst 7578 7640 7637 7648 7650
refl 7574
law 7652
subst 7638 7574 7637 7651 7653
= 7298 198
= 7297 1
* 1 1462
+ 7657 5
+ 1 7658
* 17 7659
* 5 5948
+ 7661 17
+ 5 7662
* 117 7663
= 7664 1
* 17 7658
+ 70 7666
* 117 7662
+ 153 7668
= 7669 1
+ 1403 7666
+ 5946 7668
= 7672 7330
= 7668 1
* 17 7657
+ 7675 69
* 117 7661
+ 7677 791
= 7678 1
+ 7302 69
+ 7319 791
= 7681 7328
refl 7680
law 7683
subst 7682 69 1462 7562 7684
+ 1 791
= 7678 7686
= 7677 1
* 17 1462
* 1 7689
* 5 6663
= 7691 59
= 6663 1
* 1462 17
spec 7433 17 7434
* 69 17
= 6669 6463
refl 7696
law 7698
subst 7697 69 1462 7562 7699
= 1 6669
* 791 1
* 117 70
= 7702 7703
spec 6206 5 6207
spec 7704 17 7705
subst 7701 7696 7689 7706 7699
subst 7693 7696 7694 7700 7707
subst 7693 7694 7301 7695 7708
refl 7690
law 7710
subst 7692 7689 7301 7709 7711
* 1403 1462
spec 7411 1462 7412
* 70 1462
* 153 5948
= 7716 5949
refl 7715
law 7718
subst 7717 70 1403 7419 7719
= 1 7716
spec 7394 1462 7424
subst 7721 7715 7675 7722 7719
subst 7688 7715 7713 7720 7723
subst 7688 7713 7690 7714 7724
subst 7688 7690 7302 7712 7725
refl 7676
law 7727
subst 7687 7675 7302 7726 7728
subst 7679 7680 7317 7685 7729
+ 7661 1
* 117 7731
+ 7677 648
= 7732 7733
spec 6173 7657 6174
spec 7734 5 7735
subst 7674 7676 7317 7730 7736
refl 7671
law 7738
subst 7673 7666 7317 7737 7739
+ 1 7668
= 7669 7741
refl 7667
law 7743
subst 7742 70 1403 7419 7744
subst 7670 7671 7323 7740 7745
spec 6173 1 6174
spec 5332 7658 7747
subst 7665 7667 7323 7746 7748
subst 7665 7323 7304 7340 7749
= 7297 648
= 7296 1
+ 7658 1
+ 7662 5
= 7754 1
+ 7657 13
+ 7661 8
+ 5 7731
= 7757 7758
* 17 5972
+ 7760 8
+ 7760 1
+ 5 7762
= 7761 7763
all 7764
spec 34 7657 1196
spec 7765 1 7766
spec 7759 5 7767
+ 7657 8
+ 7661 18
= 7770 7731
refl 7769
law 7772
subst 7771 8 13 5522 7773
+ 7662 1
+ 7661 25
= 7775 7776
+ 7760 5
+ 7778 1
= 7779 7761
all 7780
spec 23 7657 1196
spec 7781 5 7782
spec 7777 1 7783
subst 7755 7769 7756 7774 7784
subst 7755 7756 7659 7768 7785
= 7296 13
= 7295 1
* 5 7311
* 17 7314
= 7790 1
+ 5 7657
spec 1429 7657 1430
* 5 1403
+ 1461 7794
* 17 5946
+ 5319 7796
= 7797 1
+ 5 7794
+ 17 7796
= 7800 25
= 7796 1
* 64 17
spec 6276 17 6277
* 59 17
* 69 117
= 7806 6463
refl 7805
law 7808
subst 7807 59 64 1406 7809
= 1 7806
spec 84 17 7397
subst 7811 7805 7794 7812 7809
subst 7802 7805 7803 7810 7813
subst 7802 7803 7657 7804 7814
refl 7799
law 7816
subst 7801 7794 7657 7815 7817
+ 1 7796
= 7797 7819
refl 7795
law 7821
subst 7820 1461 5 5342 7822
subst 7798 7799 7792 7818 7823
spec 5349 1403 5350
subst 7791 7795 7792 7824 7825
subst 7791 7792 7658 7793 7826
= 7295 70
refl 841
law 7829
subst 7828 840 7311 7532 7830
subst 7788 7789 7658 7827 7831
refl 842
law 7833
subst 7787 841 7658 7832 7834
subst 7752 7753 7659 7786 7835
refl 843
law 7837
subst 7751 842 7659 7836 7838
subst 7656 7660 7304 7750 7839
refl 844
law 7841
subst 7655 843 7304 7840 7842
subst 7299 7637 7574 7654 7843
subst 7299 7574 7305 7636 7844
subst 7299 7305 846 7573 7845
gen 7846
gen 7847
gen 7848
mp 850 7293 7849
intro 7850
* 2606 5
* 3276 1
s 7853
= 7852 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
= 58 296
imp 7862 89
all 7863
spec 4071 198 1196
spec 231 1 1196
mp 231 7865 7866
= 118 132
imp 7868 89
all 7869
imp 7870 89
imp 982 191
imp 3954 7872
spec 6942 17 6943
spec 7873 117 7874
+ 198 5
= 7876 17
spec 859 5 1196
+ 6 17
= 7879 1
+ 51 13
+ 173 5
= 1 7882
= 7882 1
+ 1394 5
= 7885 1
+ 51 18
= 7887 221
refl 1234
law 7889
subst 7888 8 13 5522 7890
+ 1394 1
+ 51 25
= 7892 7893
spec 1236 5 1237
spec 7894 1 7895
subst 7886 1234 7881 7891 7896
= 7882 13
refl 7
law 7899
subst 7898 6 1232 1451 7900
subst 7884 1233 7881 7897 7901
subst 7883 7 7881 7902 7900
+ 221 5
spec 1236 1 1237
spec 1235 5 7905
= 7879 42
= 6 1
spec 15 1 1196
spec 14 51 7909
= 1 1428
= 1428 1
s 1886
= 1436 198
add0 1
law 7915
refl 7913
law 7917
subst 7914 1886 1 7916 7918
addS 1 0
law 7920
subst 7912 7913 198 7919 7921
refl 1904
law 7923
subst 7911 1904 198 7922 7924
subst 7908 1904 221 7910 7925
refl 7876
law 7927
subst 7907 198 221 7926 7928
subst 7880 7904 7881 7906 7929
subst 7880 7881 7 7903 7930
subst 7880 7 17 1196 7931
mp 7877 7878 7932
intro 7933
mp 861 7875 7934
mp 7871 7935 1196
mp 1373 7867 7936
* 4225 5
s 7216
= 7938 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
* 2606 1
* 2605 2605
* 2605 7948
s 7949
= 7947 7950
imp 7951 89
all 7952
= 221 2605
imp 7954 89
all 7955
imp 7956 89
spec 789 818 1196
= 221 302
imp 7959 89
all 7960
imp 7961 89
imp 225 7962
imp 4830 7963
spec 563 173 1196
spec 7964 296 7965
mp 1554 7966 4861
mp 4118 7967 1196
mp 7957 7958 7968
* 297 661
s 7970
* 7971 5
s 7201
= 7972 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
* 294 17
* 294 4224
* 7981 7982
+ 7983 5
* 4225 7984
= 7985 7939
imp 7986 89
all 7987
imp 7988 89
* 233 2605
* 1341 7990
+ 7991 1
spec 7978 7992 1196
* 2606 7992
* 3276 7991
s 7995
= 7994 7996
spec 7987 7991 1196
= 7985 1
* 2606 7991
+ 8000 7947
* 4225 7983
+ 8002 7938
= 8003 1
+ 8000 7950
* 4224 4224
* 4224 8006
s 8007
+ 8002 8008
= 8009 1
* 935 7991
s 8011
+ 8000 8012
* 3189 7983
s 8014
+ 8002 8015
= 8016 1
+ 2606 935
* 8018 7991
s 8019
+ 4225 3189
* 8021 7983
s 8022
* 1 7983
s 8024
= 8023 8025
= 1 3305
= 3305 1
+ 233 173
* 8029 398
s 8030
+ 294 233
* 8032 456
s 8033
= 8034 1
+ 2605 935
s 8036
= 1 8021
+ 4225 1
+ 4224 1
s 8040
= 8039 8041
spec 11 2605 1196
spec 8042 935 8043
refl 8018
law 8045
subst 8038 8018 8037 8044 8046
= 8034 198
* 8032 1
+ 305 238
= 8049 8050
+ 297 5
* 8052 1
* 297 1
+ 8054 59
= 8053 8055
all 8056
spec 80 233 1196
spec 8057 173 8058
spec 8051 398 8059
refl 8031
law 8061
subst 8048 8030 8036 8060 8062
subst 8035 8037 8018 8047 8063
* 1 456
s 8065
= 3305 8066
+ 233 17
s 8068
= 1 8032
addS 233 17
law 8071
refl 8029
law 8073
subst 8070 8029 8069 8072 8074
= 297 198
+ 294 117
= 1 8077
refl 8068
law 8079
subst 8078 8068 132 1196 8080
refl 294
law 8082
subst 8076 132 8068 8081 8083
subst 5484 8069 8029 8075 8084
refl 3276
law 8086
subst 8067 294 8029 8085 8087
subst 8028 8031 8018 8064 8088
subst 8027 3276 8018 8089 8087
refl 8020
law 8091
subst 8026 8018 3276 8090 8092
+ 8000 8011
s 8094
+ 8002 8014
s 8096
= 8097 198
= 1 8022
* 8021 1
* 4225 1
* 3189 1
+ 8101 8102
= 8100 8103
+ 7971 5
* 8105 1
* 7971 1
+ 8107 59
= 8106 8108
all 8109
spec 80 2606 1196
spec 8110 935 8111
spec 8104 7991 8112
refl 8019
law 8114
subst 8099 8019 8094 8113 8115
refl 8095
law 8117
subst 8098 8094 8019 8116 8118
addS 8000 8011
law 8120
subst 8017 8095 8020 8119 8121
subst 8017 8020 7996 8093 8122
+ 8002 198
= 8009 8124
= 1 8014
= 8014 1
* 173 1341
* 398 7990
* 8128 8129
* 456 7982
* 1 8131
= 8132 8007
* 233 7981
= 1 8134
= 8134 1
* 233 404
* 294 1974
= 8138 305
refl 8137
law 8140
subst 8139 404 398 1196 8141
+ 7661 5946
+ 1462 8143
+ 5 8144
= 1 8138
= 8138 1
+ 5 1462
* 6114 8148
* 5459 5953
= 8150 1
+ 8148 8143
+ 5953 1
+ 17 7362
= 8153 8154
spec 5222 1462 5223
spec 8155 8143 8156
* 51 8148
* 117 8148
+ 8158 8159
* 51 5953
* 132 5953
+ 8161 8162
= 8163 1
+ 8148 8159
+ 5953 8162
= 8166 8153
= 8162 1
+ 5946 7661
+ 1 5970
= 7334 8170
spec 15 5946 1196
spec 8171 7661 8172
* 117 1462
+ 153 8174
* 132 5948
+ 151 8176
= 8177 1
+ 5946 8174
+ 5970 8176
= 8180 7334
= 8176 1
* 5 791
* 17 5941
= 8184 70
refl 8183
law 8186
subst 8185 791 5948 6368 8187
* 5946 17
* 5970 1
* 17 5818
= 8190 8191
spec 7395 117 7396
spec 8192 17 8193
* 153 17
* 151 117
= 8196 6463
refl 8195
law 8198
subst 8197 153 5946 6704 8199
= 1 8196
* 151 1
* 132 70
= 8202 8203
spec 6679 5 6680
spec 8204 17 8205
subst 8201 8195 8174 8206 8199
subst 8182 8195 8189 8200 8207
subst 8182 8189 8183 8194 8208
subst 8182 8183 7661 8188 8209
refl 8179
law 8211
subst 8181 8174 7661 8210 8212
+ 1 8176
= 8177 8214
refl 8175
law 8216
subst 8215 153 5946 6704 8217
subst 8178 8179 8169 8213 8218
* 132 25
+ 151 5818
= 8220 8221
* 296 8
+ 5820 5475
= 8223 8224
all 8225
spec 74 117 1196
spec 8226 5 8227
spec 8222 1462 8228
subst 8168 8175 8169 8219 8229
subst 8168 8169 8143 8173 8230
refl 8165
law 8232
subst 8167 8159 8143 8231 8233
+ 1 8162
= 8163 8235
= 8161 1
* 51 1462
+ 383 8238
+ 1501 6750
= 8240 1
+ 5 8238
+ 17 6750
= 8243 25
spec 56 1462 1196
refl 8242
law 8246
subst 8244 8238 1462 8245 8247
+ 1 6750
= 8240 8249
refl 8239
law 8251
subst 8250 383 5 1507 8252
subst 8241 8242 8148 8248 8253
spec 6770 1462 6771
subst 8237 8239 8148 8254 8255
refl 8160
law 8257
subst 8236 8158 8148 8256 8258
subst 8164 8165 8152 8234 8259
spec 6865 8148 6866
subst 8151 8160 8152 8260 8261
subst 8151 8152 8145 8157 8262
* 6114 404
* 5459 1974
= 8265 6863
= 1974 1
* 6114 17
= 8268 1
+ 1501 791
= 8270 1
+ 17 791
= 8272 25
refl 1401
law 8274
subst 8273 69 1462 7562 8275
= 8270 7686
refl 1398
law 8278
subst 8277 383 5 1507 8279
subst 8271 1401 8148 8276 8280
= 6844 6847
spec 1421 17 1422
spec 8282 5 8283
subst 8269 1398 8148 8281 8284
= 1974 1403
= 233 1
spec 3764 51 3765
= 1 6322
= 6322 1
= 6327 198
add0 17
law 8292
refl 1438
law 8294
subst 8291 1437 17 8293 8295
addS 17 0
law 8297
subst 8290 1438 173 8296 8298
refl 1432
law 8300
subst 8289 1432 173 8299 8301
subst 8287 1432 1394 8288 8302
refl 404
law 8304
subst 8286 173 1394 8303 8305
subst 8267 1395 8148 8285 8306
refl 8264
law 8308
subst 8266 404 8148 8307 8309
* 1 1974
= 8138 8311
subst 8312 233 6114 6340 8141
subst 8147 8264 8149 8310 8313
subst 8147 8149 8145 8263 8314
subst 8146 8137 8145 8315 8141
+ 5 5946
* 1394 8317
+ 17 5970
* 6114 8319
= 8320 1
+ 1462 7661
+ 8317 8322
+ 5948 7760
+ 8319 8324
= 8325 1
+ 5946 8322
+ 5 8327
+ 5970 8324
+ 17 8329
= 8330 25
= 8329 1
+ 1462 8169
+ 5970 7760
+ 5948 8334
= 8335 7362
refl 8333
law 8337
subst 8336 8169 8143 8173 8338
+ 5970 7362
+ 5948 7334
= 8340 8341
+ 6085 8
+ 6085 1
+ 5 8344
= 8343 8345
all 8346
spec 34 5946 1196
spec 8347 1462 8348
spec 8342 7661 8349
subst 8332 8333 8144 8339 8350
refl 8328
law 8352
subst 8331 8327 8144 8351 8353
+ 8319 1
+ 17 7334
= 8355 8356
spec 5222 5946 5223
spec 8357 8322 8358
subst 8326 8328 8145 8354 8359
* 51 8317
* 17 8317
+ 8361 8362
* 51 8319
* 117 8319
+ 8364 8365
= 8366 1
+ 8317 8362
+ 8319 8365
= 8369 8355
= 8365 1
+ 69 7796
* 117 5970
+ 791 8373
= 8374 1
+ 1462 7796
+ 5948 8373
= 8377 7362
= 8373 1
* 1462 117
spec 7433 117 7434
* 791 132
= 8382 5810
refl 7806
law 8384
subst 8383 69 1462 7562 8385
= 1 8382
spec 7704 117 7705
subst 8387 7806 7796 8388 8385
subst 8379 7806 8380 8386 8389
subst 8379 8380 7661 8381 8390
refl 8376
law 8392
subst 8378 7796 7661 8391 8393
+ 1 8373
= 8374 8395
refl 8372
law 8397
subst 8396 69 1462 7562 8398
subst 8375 8376 8322 8394 8399
* 117 25
+ 791 648
= 8401 8402
spec 6173 5 6174
spec 8403 5946 8404
subst 8371 8372 8322 8400 8405
refl 8368
law 8407
subst 8370 8362 8322 8406 8408
+ 1 8365
= 8366 8410
= 8364 1
+ 383 7469
* 51 5970
+ 1501 8414
= 8415 1
+ 5 7469
+ 17 8414
= 8418 25
spec 56 5946 1196
refl 8417
law 8421
subst 8419 7469 5946 8420 8422
+ 1 8414
= 8415 8424
refl 8413
law 8426
subst 8425 383 5 1507 8427
subst 8416 8417 8317 8423 8428
spec 6770 5946 6771
subst 8412 8413 8317 8429 8430
refl 8363
law 8432
subst 8411 8361 8317 8431 8433
subst 8367 8368 8323 8409 8434
spec 8282 8317 8283
subst 8321 8363 8323 8435 8436
subst 8321 8323 8145 8360 8437
* 1394 1341
* 6114 7981
= 8440 6844
= 7981 1
* 6114 5
* 5459 17
= 8444 1
+ 383 153
+ 1501 151
= 8447 1
+ 5 153
+ 17 151
= 8450 25
refl 8449
law 8452
subst 8451 153 5946 6704 8453
+ 1 151
= 8447 8455
refl 8446
law 8457
subst 8456 383 5 1507 8458
subst 8448 8449 8317 8454 8459
spec 6865 5 6866
subst 8445 8446 8317 8460 8461
= 7981 1403
refl 1341
law 8464
subst 8463 233 6114 6340 8465
subst 8442 8443 8317 8462 8466
refl 8439
law 8468
subst 8441 1341 8317 8467 8469
* 1 7981
= 8134 8471
refl 8128
law 8473
subst 8472 173 1394 8303 8474
subst 8136 8439 8318 8470 8475
subst 8136 8318 8145 8438 8476
subst 8136 8145 8137 8316 8477
subst 8136 8137 2605 8142 8478
subst 8135 8128 2605 8479 8474
* 4224 1
= 8481 8007
= 1 8131
= 8131 1
* 398 233
* 8485 2605
* 456 294
* 8487 4224
* 1 4224
= 8488 8489
* 456 1
= 8491 8065
spec 66 398 1196
spec 8492 233 8493
refl 8486
law 8495
subst 8490 8485 2605 8494 8496
= 1 8488
* 8487 1
* 456 305
= 8499 8500
* 661 5
* 8502 1
* 661 59
= 8503 8504
all 8505
spec 86 398 1196
spec 8506 233 8507
spec 8501 2605 8508
subst 8498 8486 8129 8509 8496
subst 8484 8486 7948 8497 8510
refl 8129
law 8512
subst 8483 8129 7948 8511 8513
refl 7949
law 8515
subst 8482 7948 8129 8514 8516
subst 8133 2605 8128 8480 8517
* 7981 1
* 3189 8519
* 8134 8491
= 8520 8521
* 3235 59
* 661 1
* 302 8524
= 8523 8525
all 8526
* 297 17
* 8528 59
* 464 70
= 8529 8530
all 8531
all 8532
spec 797 173 1196
spec 8533 398 8534
spec 8527 1341 8535
spec 8522 7990 8536
subst 8127 8130 7949 8518 8537
refl 8011
law 8539
subst 8126 8011 7949 8538 8540
refl 8005
law 8542
subst 8125 7949 8011 8541 8543
subst 8010 8013 7996 8123 8544
+ 8002 1
= 8003 8546
refl 8001
law 8548
subst 8547 7947 7950 1196 8549
subst 8004 8005 7996 8545 8550
+ 7983 1
* 4225 8552
+ 8002 8101
= 8553 8554
* 7971 8
+ 7972 8107
= 8556 8557
all 8558
spec 74 2606 1196
spec 8559 7991 8560
spec 8555 1 8561
subst 7999 8001 7996 8551 8562
mp 7997 7998 8563
intro 8564
mp 7989 7993 8565
intro 8566
mp 7980 1196 8567
intro 8568
gen 8569
mp 7953 7969 8570
intro 8571
dne 8572
mp 7946 1196 8573
intro 8574
gen 8575
mp 7864 7937 8576
intro 8577
dne 8578
mp 7861 1196 8579
intro 8580
gen 8581
mp 289 1196 8582
intro 8583
dne 8584
intro 8585
intro 8586
intro 8587
intro 8588
gen 8589
gen 8590
gen 8591
gen 8592
mp 839 7851 8593
intro 8594
* 5941 69
= 8596 1
* 117 83
* 117 69
* 132 8599
= 8600 1
* 117 6275
* 151 153
= 1 8603
spec 8204 70 8205
refl 793
law 8606
subst 8604 793 8602 8605 8607
= 8600 5818
= 8599 1
* 17 153
= 1 8611
= 8611 1
= 8611 70
refl 6275
law 8615
subst 8614 70 1403 7419 8616
subst 8613 7794 7657 7815 8617
subst 8612 6275 7657 8618 8616
* 17 64
= 8174 1
* 1 69
= 8183 59
refl 8622
law 8624
subst 8623 69 1462 7562 8625
* 1403 5
spec 7411 5 7412
* 70 5
= 8195 1403
refl 8629
law 8631
subst 8630 70 1403 7419 8632
= 1 8195
spec 7394 5 7424
subst 8634 8629 8620 8635 8632
subst 8621 8629 8627 8633 8636
subst 8621 8627 8622 8628 8637
subst 8621 8622 7657 8626 8638
= 8599 648
refl 83
law 8641
subst 8640 59 64 1406 8642
subst 8610 8620 7657 8639 8643
subst 8610 7657 6275 8619 8644
refl 8598
law 8646
subst 8609 83 6275 8645 8647
subst 8601 8602 793 8608 8648
spec 6678 59 6681
subst 8597 8598 793 8649 8650
gen 8651
gen 8652
gen 8653
gen 8654
mp 798 8595 8655
intro 8656
spec 226 1 1196
mp 225 8658 1196
* 17 7300
s 8660
= 491 8661
imp 8662 89
all 8663
imp 8664 89
s 59
* 6 8666
= 8667 784
spec 8663 8666 1196
s 64
* 198 8670
* 1 1
* 1 8672
s 8673
= 8671 8674
subst 2874 5 198 1196 2876
* 6 5
s 8677
* 2858 8678
= 8679 1
+ 8672 8673
+ 8672 8681
+ 8672 8682
+ 1 8683
+ 1 8684
+ 1 8685
+ 51 8686
+ 51 8687
* 198 198
* 198 8689
s 8690
* 6 6
* 6 8692
s 8693
= 1 8694
= 8694 1
+ 8687 51
+ 782 783
+ 782 8698
+ 782 8699
+ 5 8700
+ 5 8701
+ 5 8702
+ 51 8703
+ 8704 51
= 8705 1
+ 8686 51
+ 51 8707
+ 8703 51
+ 51 8709
= 8710 221
= 8709 1
+ 51 8685
+ 1 8713
spec 6800 8685 6802
+ 8685 51
+ 1 8716
+ 8702 51
+ 5 8718
= 8719 8
= 8718 1
+ 51 8684
+ 1 8722
spec 6800 8684 6802
+ 8684 51
+ 1 8725
+ 8701 51
+ 5 8727
= 8728 8
= 8727 1
+ 51 8683
+ 1 8731
spec 6800 8683 6802
+ 8683 51
+ 1 8734
+ 8700 51
+ 5 8736
= 8737 8
= 8736 1
+ 51 8682
+ 8672 8740
+ 782 221
+ 782 1
+ 51 8743
= 8742 8744
+ 7300 8
+ 7300 1
+ 5 8747
= 8746 8748
all 8749
spec 34 8672 1196
spec 8750 51 8751
spec 8745 8682 8752
+ 8682 51
+ 8672 8754
+ 8699 51
+ 782 8756
= 8757 8743
= 8756 1
+ 51 8681
+ 8672 8760
spec 8745 8681 8752
+ 8681 51
+ 8672 8763
+ 8698 51
+ 782 8765
= 8766 8743
= 8765 1
+ 51 8673
+ 8672 8769
spec 8745 8673 8752
+ 8673 51
+ 8672 8772
+ 783 51
+ 782 8774
= 8775 8743
+ 783 1
+ 1 783
= 8777 8778
spec 15 8673 1196
spec 8779 51 8780
refl 8773
law 8782
subst 8776 8772 8769 8781 8783
+ 8698 1
+ 782 8777
= 8785 8786
+ 7300 5
+ 8788 1
= 8789 8746
all 8790
spec 23 8672 1196
spec 8791 8673 8792
spec 8787 51 8793
subst 8768 8773 8770 8784 8794
subst 8768 8770 8760 8771 8795
refl 8764
law 8797
subst 8767 8763 8760 8796 8798
+ 8699 1
+ 782 8785
= 8800 8801
spec 8791 8681 8792
spec 8802 51 8803
subst 8759 8764 8761 8799 8804
subst 8759 8761 8740 8762 8805
refl 8755
law 8807
subst 8758 8754 8740 8806 8808
+ 8700 1
+ 782 8800
= 8810 8811
spec 8791 8682 8792
spec 8812 51 8813
subst 8739 8755 8741 8809 8814
subst 8739 8741 8731 8753 8815
refl 8735
law 8817
subst 8738 8734 8731 8816 8818
+ 8701 1
+ 5 8810
= 8820 8821
spec 22 8683 5265
spec 8822 51 8823
subst 8730 8735 8732 8819 8824
subst 8730 8732 8722 8733 8825
refl 8726
law 8827
subst 8729 8725 8722 8826 8828
+ 8702 1
+ 5 8820
= 8830 8831
spec 22 8684 5265
spec 8832 51 8833
subst 8721 8726 8723 8829 8834
subst 8721 8723 8713 8724 8835
refl 8717
law 8837
subst 8720 8716 8713 8836 8838
+ 8703 1
+ 5 8830
= 8840 8841
spec 22 8685 5265
spec 8842 51 8843
subst 8712 8717 8714 8839 8844
subst 8712 8714 8687 8715 8845
refl 8708
law 8847
subst 8711 8707 8687 8846 8848
+ 8704 1
+ 51 8840
= 8850 8851
spec 1236 8686 1237
spec 8852 51 8853
subst 8706 8708 8688 8849 8854
s 8687
= 1 8705
+ 8687 0
s 8858
+ 8704 0
s 8860
= 8861 198
add0 8687
law 8863
refl 8859
law 8865
subst 8862 8858 8687 8864 8866
addS 8687 0
law 8868
subst 8706 8859 8856 8867 8869
refl 8697
law 8871
subst 8857 8697 8856 8870 8872
= 8694 198
= 8693 1
+ 1 8672
+ 1 8876
+ 51 8877
* 221 8878
+ 5 782
+ 5 8880
+ 51 8881
* 1232 8882
= 8883 1
+ 1 8682
+ 8878 8885
+ 5 8699
+ 8882 8887
= 8888 1
+ 8877 8885
+ 51 8890
+ 8881 8887
+ 51 8892
= 8893 221
= 8892 1
+ 8876 8885
+ 1 8896
+ 8880 8887
+ 5 8898
= 8899 8
= 8898 1
+ 8672 8885
+ 1 8902
+ 782 8887
+ 5 8904
= 8905 8
+ 782 8
+ 5 8743
= 8907 8908
spec 8750 1 8751
spec 8909 8682 8910
refl 8903
law 8912
subst 8906 8902 8684 8911 8913
+ 8880 1
= 8915 8908
spec 22 8672 5265
spec 8916 8885 8917
subst 8901 8903 8685 8914 8918
refl 8897
law 8920
subst 8900 8896 8685 8919 8921
+ 8881 1
+ 5 8915
= 8923 8924
spec 22 8876 5265
spec 8925 8885 8926
subst 8895 8897 8686 8922 8927
refl 8891
law 8929
subst 8894 8890 8686 8928 8930
+ 8882 1
+ 51 8923
= 8932 8933
spec 1236 8877 1237
spec 8934 8885 8935
subst 8889 8891 8687 8931 8936
* 51 8878
* 1 8878
+ 8938 8939
* 51 8882
* 5 8882
+ 8941 8942
= 8943 1
+ 8878 8939
+ 8882 8942
= 8946 8932
= 8942 1
* 1 8877
+ 52 8949
* 5 8881
+ 1461 8951
= 8952 1
+ 1 8949
+ 5 8951
= 8955 8
= 8951 1
* 1 8876
+ 8672 8958
* 5 8880
+ 782 8960
= 8961 8743
* 5 8
+ 782 59
= 8963 8964
spec 73 1 1473
spec 8965 8672 8966
refl 8959
law 8968
subst 8962 8958 8681 8967 8969
spec 8965 8876 8966
subst 8957 8959 8682 8970 8971
refl 8954
law 8973
subst 8956 8949 8682 8972 8974
+ 1 8951
= 8952 8976
refl 8950
law 8978
subst 8977 52 1 1466 8979
subst 8953 8954 8885 8975 8980
spec 1472 8877 1474
subst 8948 8950 8885 8981 8982
refl 8945
law 8984
subst 8947 8939 8885 8983 8985
+ 1 8942
= 8943 8987
= 8941 1
* 51 8877
+ 1499 8990
* 51 8881
+ 1499 8992
= 8993 1
+ 51 8990
+ 51 8992
= 8996 221
= 8992 1
* 51 8876
+ 55 8999
* 51 8880
+ 383 9001
= 9002 1
+ 1 8999
+ 5 9001
= 9005 8
= 9001 1
* 51 8672
+ 55 9008
* 51 782
+ 383 9010
= 9011 1
+ 1 9008
+ 5 9010
= 9014 8
spec 56 8672 1196
refl 9013
law 9017
subst 9015 9008 8672 9016 9018
+ 1 9010
= 9011 9020
refl 9009
law 9022
subst 9021 55 1 1412 9023
subst 9012 9013 8876 9019 9024
spec 1524 1 1525
spec 1523 8672 9026
subst 9007 9009 8876 9025 9027
refl 9004
law 9029
subst 9006 8999 8876 9028 9030
+ 1 9001
= 9002 9032
refl 9000
law 9034
subst 9033 55 1 1412 9035
subst 9003 9004 8877 9031 9036
spec 1523 8876 9026
subst 8998 9000 8877 9037 9038
refl 8995
law 9040
subst 8997 8990 8877 9039 9041
+ 1 8992
= 8993 9043
refl 8991
law 9045
subst 9044 1499 51 1513 9046
subst 8994 8995 8878 9042 9047
spec 1520 8877 1526
subst 8989 8991 8878 9048 9049
refl 8940
law 9051
subst 8988 8938 8878 9050 9052
subst 8944 8945 8886 8986 9053
spec 1421 1 1422
spec 1420 8878 9055
subst 8884 8940 8886 9054 9056
subst 8884 8886 8687 8937 9057
* 221 8689
* 1232 8692
= 9060 1393
= 8692 1
* 221 221
* 1232 1232
= 9064 1
+ 221 8876
spec 1235 8876 7905
* 1 221
+ 1518 9068
* 5 1232
+ 1496 9070
= 9071 1
+ 221 9068
+ 1232 9070
= 9074 1233
= 9070 1
+ 52 8672
+ 1461 782
+ 1 782
= 9078 9079
refl 9077
law 9081
subst 9080 52 1 1466 9082
spec 1472 1 1474
subst 9076 9077 8876 9083 9084
refl 9073
law 9086
subst 9075 9068 8876 9085 9087
+ 1 9070
= 9071 9089
= 1496 1
= 1500 1
+ 51 55
= 1504 221
refl 9093
law 9095
subst 9094 55 1 1412 9096
+ 1 383
= 1500 9098
refl 1519
law 9100
subst 9099 1499 51 1513 9101
subst 9092 9093 221 9097 9102
spec 1520 1 1526
subst 9091 1519 221 9103 9104
refl 9069
law 9106
subst 9090 1518 221 9105 9107
subst 9072 9073 9066 9088 9108
spec 1420 221 9055
subst 9065 9069 9066 9109 9110
subst 9065 9066 8878 9067 9111
* 221 198
* 1232 6
= 9114 1393
refl 9113
law 9116
subst 9115 198 221 7926 9117
= 8692 1383
refl 8689
law 9120
subst 9119 198 221 7926 9121
subst 9062 9113 9063 9118 9122
subst 9062 9063 8878 9112 9123
refl 9059
law 9125
subst 9061 8689 8878 9124 9126
* 1 8692
= 8693 9128
refl 8690
law 9130
subst 9129 198 221 7926 9131
subst 8875 9059 8879 9127 9132
subst 8875 8879 8687 9058 9133
refl 8691
law 9135
subst 8874 8690 8687 9134 9136
subst 8696 8856 8697 8873 9137
subst 8696 8697 8688 8855 9138
subst 8695 8691 8688 9139 9136
+ 51 8876
* 1230 9141
+ 51 1232
+ 51 8880
* 9143 9144
= 9145 1
+ 1 8885
+ 51 9147
+ 9141 9148
+ 5 8887
+ 51 9150
+ 9144 9151
= 9152 1
+ 8876 9148
+ 51 9154
+ 8880 9151
+ 51 9156
= 9157 221
= 9156 1
+ 8672 9148
+ 1 9160
+ 782 9151
+ 5 9162
= 9163 8
= 9162 1
+ 8672 9147
+ 51 9166
+ 782 9150
+ 51 9168
= 9169 221
= 9168 1
spec 8909 8885 8910
subst 9171 8903 8685 8914 9172
refl 9167
law 9174
subst 9170 9166 8685 9173 9175
spec 8745 9147 8752
subst 9165 9167 8713 9176 9177
refl 9161
law 9179
subst 9164 9160 8713 9178 9180
spec 8916 9148 8917
subst 9159 9161 8714 9181 9182
subst 9159 8714 8687 8715 9183
refl 9155
law 9185
subst 9158 9154 8687 9184 9186
+ 9144 1
+ 51 8915
= 9188 9189
spec 1236 8876 1237
spec 9190 9148 9191
subst 9153 9155 8688 9187 9192
* 51 9141
* 221 9141
+ 9194 9195
* 51 9144
* 1232 9144
+ 9197 9198
= 9199 1
+ 9141 9195
+ 9144 9198
= 9202 9188
= 9198 1
+ 1 8681
+ 9141 9205
+ 5 8698
+ 9144 9207
= 9208 1
+ 8876 9205
+ 51 9210
+ 8880 9207
+ 51 9212
= 9213 221
= 9212 1
+ 8672 9205
+ 1 9216
+ 782 9207
+ 5 9218
= 9219 8
spec 8909 8681 8910
refl 9217
law 9222
subst 9220 9216 8885 9221 9223
spec 8916 9205 8917
subst 9215 9217 9147 9224 9225
refl 9211
law 9227
subst 9214 9210 9147 9226 9228
spec 9190 9205 9191
subst 9209 9211 9148 9229 9230
* 1 9141
+ 9194 9232
* 5 9144
+ 9197 9234
= 9235 1
+ 9141 9232
+ 9144 9234
= 9238 9188
= 9234 1
+ 52 8958
+ 1461 8960
= 9242 1
+ 1 8958
+ 5 8960
= 9245 8
refl 9244
law 9247
subst 9246 8958 8681 8967 9248
+ 1 8960
= 9242 9250
refl 9241
law 9252
subst 9251 52 1 1466 9253
subst 9243 9244 9205 9249 9254
spec 1472 8876 1474
subst 9240 9241 9205 9255 9256
refl 9237
law 9258
subst 9239 9232 9205 9257 9259
+ 1 9234
= 9235 9261
= 9197 1
+ 1499 8999
+ 1499 9001
= 9265 1
+ 51 8999
+ 51 9001
= 9268 221
refl 9267
law 9270
subst 9269 8999 8876 9028 9271
= 9265 9032
refl 9264
law 9274
subst 9273 1499 51 1513 9275
subst 9266 9267 9141 9272 9276
spec 1520 8876 1526
subst 9263 9264 9141 9277 9278
refl 9233
law 9280
subst 9262 9194 9141 9279 9281
subst 9236 9237 9206 9260 9282
spec 1420 9141 9055
subst 9204 9233 9206 9283 9284
subst 9204 9206 9148 9231 9285
refl 9201
law 9287
subst 9203 9195 9148 9286 9288
+ 1 9198
= 9199 9290
refl 9196
law 9292
subst 9291 9194 9141 9279 9293
subst 9200 9201 9149 9289 9294
* 9143 1
+ 55 1393
= 9296 9297
spec 1421 221 1422
spec 9298 9141 9299
subst 9146 9196 9149 9295 9300
subst 9146 9149 8688 9193 9301
* 198 1
s 9303
* 1230 9304
* 9143 8678
= 9306 9296
= 8678 1
+ 8876 51
+ 8880 51
= 9310 1
+ 51 8672
+ 1 9312
spec 6800 8672 6802
+ 8672 51
+ 1 9315
+ 782 51
+ 5 9317
= 9318 8
= 8743 9079
spec 15 8672 1196
spec 9320 51 9321
refl 9316
law 9323
subst 9319 9315 9312 9322 9324
spec 8916 51 8917
subst 9311 9316 9313 9325 9326
subst 9311 9313 9141 9314 9327
s 8876
= 1 9310
+ 8876 0
s 9331
+ 8880 0
s 9333
= 9334 198
add0 8876
law 9336
refl 9332
law 9338
subst 9335 9331 8876 9337 9339
addS 8876 0
law 9341
subst 9311 9332 9329 9340 9342
refl 9309
law 9344
subst 9330 9309 9329 9343 9345
= 8678 198
= 8677 1
* 221 1
* 1232 5
= 9350 1
+ 55 8672
+ 383 782
= 9353 9079
refl 9352
law 9355
subst 9354 55 1 1412 9356
spec 1420 1 9055
subst 9351 9352 8876 9357 9358
= 8677 64
refl 9303
law 9361
subst 9360 198 221 7926 9362
subst 9348 9349 8876 9359 9363
refl 9304
law 9365
subst 9347 9303 8876 9364 9366
subst 9308 9329 9309 9346 9367
subst 9308 9309 9141 9328 9368
refl 9305
law 9370
subst 9307 9304 9141 9369 9371
* 1 8678
= 8679 9373
s 198
= 2858 1
+ 221 51
+ 1232 51
= 9378 1
+ 51 1904
+ 51 1428
= 9381 221
refl 9380
law 9383
subst 9382 1904 221 7910 9384
spec 1235 51 7905
subst 9379 9380 1230 9385 9386
s 221
= 1 9378
+ 221 0
s 9390
+ 1232 0
s 9392
= 9393 198
add0 221
law 9395
refl 9391
law 9397
subst 9394 9390 221 9396 9398
addS 221 0
law 9400
subst 9379 9391 9388 9399 9401
refl 9377
law 9403
subst 9389 9377 9388 9402 9404
= 2858 198
refl 9375
law 9407
subst 9406 198 221 7926 9408
subst 9376 9388 9377 9405 9409
subst 9376 9377 1230 9387 9410
* 9375 9304
refl 9412
law 9413
subst 9374 9375 1230 9411 9414
subst 8680 9305 9142 9372 9415
subst 8680 9142 8688 9302 9416
subst 8680 8688 8691 9140 9417
subst 8675 198 5 8676 9418
mp 8668 8669 9419
intro 9420
mp 8665 1196 9421
intro 9422
gen 9423
mp 201 8659 9424
intro 9425
dne 9426
intro 9427
gen 9428
mp 790 8657 9429
intro 9430
= 8 233
imp 9432 89
all 9433
imp 9434 89
imp 9435 767
imp 225 9436
all 9437
imp 9438 771
imp 9439 89
imp 9440 89
imp 225 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 779 9446
all 9447
= 8 0
imp 9449 89
all 9450
imp 9451 89
imp 9452 767
imp 225 9453
all 9454
imp 9455 205
imp 9456 89
imp 9457 89
imp 225 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
ind 779
= 59 173
imp 9465 89
all 9466
imp 9467 89
imp 9452 9468
imp 225 9469
all 9470
imp 107 89
imp 9471 9472
imp 9473 89
imp 9474 89
imp 231 9475
imp 9476 89
spec 9461 198 1196
mp 231 1196 7866
= 221 0
imp 9480 89
all 9481
imp 9482 89
spec 186 0 1196
spec 1216 1 1217
spec 1215 0 9485
mp 225 9486 1196
mp 9452 9487 1196
mp 9483 9484 9488
intro 9489
dne 9490
intro 9491
intro 9492
gen 9493
mp 9471 1196 9494
mp 107 9495 4601
intro 9496
mp 9474 9479 9497
intro 9498
mp 9477 9478 9499
intro 9500
mp 9463 9464 9501
= 8 294
imp 9503 89
all 9504
imp 9505 89
imp 9506 767
imp 225 9507
all 9508
imp 982 89
imp 9509 9510
imp 9511 89
imp 9512 89
imp 225 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
= 221 1384
imp 9519 89
all 9520
imp 9521 89
= 59 1484
imp 9523 89
all 9524
imp 9525 89
imp 9435 9526
imp 225 9527
all 9528
= 118 1384
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9529 9534
imp 9535 89
imp 9536 89
imp 9522 9537
imp 9538 89
spec 9516 1383 1196
spec 563 1 1196
spec 562 6 9541
mp 225 9542 1196
mp 1542 9543 1684
mp 9522 1196 9544
imp 1492 89
= 70 117
imp 9547 89
all 9548
imp 9549 89
= 70 153
imp 9551 89
all 9552
imp 9553 89
imp 9550 9554
spec 659 1 1196
spec 658 5 9556
spec 9555 173 9557
imp 806 854
imp 225 9559
spec 9560 1 1196
mp 225 9561 1196
spec 757 17 7179
spec 214 173 7177
mp 9435 9564 1196
mp 9546 9565 1196
mp 237 9563 9566
mp 763 9562 9567
mp 767 9558 9568
mp 9526 1196 9569
intro 9570
= 64 1384
spec 9524 5 1196
= 1403 1484
subst 7195 1 173 1196 7197
* 1 233
= 238 9576
spec 66 173 1196
spec 9577 5 9578
subst 9574 173 1 9575 9579
mp 9572 9573 9580
intro 9581
mp 9526 1196 9582
intro 9583
mp 9546 9571 9584
intro 9585
dne 9586
intro 9587
intro 9588
gen 9589
mp 9529 1196 9590
= 8 1384
imp 9592 89
all 9593
imp 9594 89
spec 3756 1 3757
spec 4775 1383 9596
mp 126 9597 1196
spec 606 1 1196
spec 605 6 9599
mp 1542 9600 1684
mp 9595 9598 9601
mp 9533 9591 9602
intro 9603
mp 9536 9545 9604
intro 9605
mp 9539 9540 9606
intro 9607
intro 9608
mp 126 1196 1196
intro 9610
intro 9611
mp 772 1196 9612
intro 9613
dne 9614
mp 126 9609 9615
intro 9616
mp 770 1196 1196
intro 9618
intro 9619
mp 772 1196 9620
intro 9621
dne 9622
mp 770 9617 9623
intro 9624
mp 773 1196 1196
intro 9626
intro 9627
mp 775 1196 9628
intro 9629
dne 9630
mp 773 9625 9631
intro 9632
mp 775 1196 3932
intro 9634
dne 9635
mp 225 9633 9636
intro 9637
mp 776 9638 1196
mp 9518 1196 9639
intro 9640
gen 9641
mp 778 1196 9642
intro 9643
dne 9644
intro 9645
gen 9646
mp 9448 9502 9647
gen 9648
mp 781 9431 9649
intro 9650
+ 1432 1
= 9652 1428
imp 9653 89
all 9654
imp 9655 89
= 6037 18
imp 9657 89
all 9658
imp 9659 89
imp 9660 4773
all 9661
spec 171 5 1196
spec 9662 1 9663
spec 169 51 9664
= 174 1428
imp 9666 89
all 9667
imp 9668 89
= 9652 173
imp 9670 89
all 9671
imp 9672 89
+ 6322 1
= 9674 233
imp 9675 89
all 9676
imp 9677 89
= 9674 5
imp 9679 89
all 9680
imp 9681 89
imp 1558 9682
imp 9678 9683
+ 5485 1
= 9685 17
imp 9686 89
all 9687
imp 9688 89
= 9685 5
imp 9690 89
all 9691
imp 9692 89
imp 113 9693
imp 9689 9694
all 9695
spec 130 1428 1196
spec 9696 6 9697
spec 9684 1904 9698
= 1428 6
imp 1434 9682
spec 115 1428 1196
spec 9701 6 9702
subst 1434 1232 6 1495 1431
mp 9700 9703 9704
mp 9673 9699 9705
= 7 1428
imp 9707 89
all 9708
imp 9709 89
= 427 173
imp 9711 89
all 9712
imp 9713 89
imp 191 1558
imp 9714 9715
spec 1949 198 1950
spec 9716 1904 9717
mp 178 9718 1196
= 198 1904
imp 7908 191
spec 115 198 1196
spec 9721 1904 9722
subst 7911 1904 221 7910 7924
subst 7908 221 1904 9724 7926
mp 9720 9723 9725
mp 9710 9719 9726
mp 9669 9706 9727
mp 9656 9665 9728
intro 9729
gen 9730
gen 9731
mp 759 9651 9732
intro 9733
imp 197 126
imp 702 9735
spec 614 5 1196
spec 9736 1 9737
= 1340 1629
imp 9739 89
all 9740
imp 9741 89
+ 1634 296
= 17 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9742 9748
imp 9749 89
imp 9750 89
imp 1626 9751
imp 9752 89
imp 9753 89
imp 397 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 1138 702
imp 9762 9763
= 295 2177
imp 9765 89
all 9766
imp 9767 89
+ 2182 132
= 17 9769
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
imp 9768 9774
imp 9775 89
imp 9776 89
imp 2175 9777
imp 9778 89
imp 9779 89
imp 397 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 1654 611
imp 9788 9789
all 9790
= 174 2657
imp 9792 89
all 9793
imp 9794 89
imp 9795 423
all 9796
all 9797
= 295 2879
imp 9799 89
all 9800
imp 9801 89
* 1 2879
+ 9803 132
= 17 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9802 9809
imp 9810 89
imp 9811 89
imp 9798 9812
imp 9813 89
imp 9814 89
imp 397 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 743
all 9824
all 9825
imp 3479 9826
spec 748 117 1196
spec 9827 17 9828
mp 137 9829 1196
spec 9791 5 9830
spec 9764 1 9831
mp 742 9832 1196
mp 490 9833 1196
mp 611 9738 9834
= 0 1
imp 9836 89
imp 225 9837
spec 194 0 1196
spec 9838 1 9839
spec 2044 1 2045
mp 490 9841 1196
mp 225 9840 9842
subst 7195 1 0 1196 7197
mp 9836 9843 9844
intro 9845
mp 197 9835 9846
intro 9847
intro 9848
gen 9849
gen 9850
intro 9851
gen 9852
gen 9853
mp 756 9734 9854
intro 9855
+ 1050 296
= 174 9857
imp 9858 89
all 9859
imp 9860 89
imp 9861 423
all 9862
all 9863
s 5113
* 9865 5
s 9866
= 295 9867
imp 9868 89
all 9869
imp 9870 89
* 1 9867
+ 9872 132
= 17 9873
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 9871 9878
imp 9879 89
imp 9880 89
imp 9864 9881
imp 9882 89
imp 9883 89
imp 397 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
+ 2168 398
= 174 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 423
all 9898
all 9899
+ 661 132
s 9901
* 9902 5
s 9903
= 427 9904
imp 9905 89
all 9906
imp 9907 89
* 1 9904
+ 9909 117
= 17 9910
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9908 9915
imp 9916 89
imp 9917 89
imp 9900 9918
imp 9919 89
imp 9920 89
imp 397 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
= 5818 5
imp 9930 89
all 9931
imp 9932 89
imp 9929 9933
+ 2657 398
= 174 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 423
all 9940
all 9941
+ 1050 132
s 9943
* 9944 5
s 9945
= 427 9946
imp 9947 89
all 9948
imp 9949 89
* 1 9946
+ 9951 117
= 17 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9950 9957
imp 9958 89
imp 9959 89
imp 9942 9960
imp 9961 89
imp 9962 89
imp 397 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
= 5475 5
imp 9972 89
all 9973
imp 9974 89
imp 9971 9975
all 9976
+ 2673 398
= 174 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 423
all 9983
all 9984
+ 2168 132
s 9986
* 9987 5
s 9988
= 427 9989
imp 9990 89
all 9991
imp 9992 89
* 1 9989
+ 9994 117
= 17 9995
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 9993 10000
imp 10001 89
imp 10002 89
imp 9985 10003
imp 10004 89
imp 10005 89
imp 397 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 702
all 10015
all 10016
imp 2202 10017
spec 707 132 1196
spec 10018 17 10019
mp 9762 10020 1196
spec 9977 1 10021
spec 9934 5 10022
= 1 898
refl 133
law 10025
subst 10024 133 117 1196 10026
subst 1367 117 133 10027 1196
mp 9892 10023 10028
mp 652 1196 10029
intro 10030
gen 10031
mp 136 1196 10032
intro 10033
dne 10034
intro 10035
intro 10036
gen 10037
gen 10038
intro 10039
gen 10040
gen 10041
mp 749 9856 10042
intro 10043
+ 661 399
= 174 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 423
all 10050
all 10051
+ 398 294
s 10053
* 10054 5
s 10055
= 427 10056
imp 10057 89
all 10058
imp 10059 89
* 1 10056
+ 10061 117
= 17 10062
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10060 10067
imp 10068 89
imp 10069 89
imp 10052 10070
imp 10071 89
imp 10072 89
imp 397 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 702
all 10082
imp 704 10083
all 10084
+ 456 0
= 174 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 423
all 10091
all 10092
* 5495 5
s 10094
= 427 10095
imp 10096 89
all 10097
imp 10098 89
* 1 10095
+ 10100 117
= 17 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10099 10106
imp 10107 89
imp 10108 89
imp 10093 10109
imp 10110 89
imp 10111 89
imp 397 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 611
all 10121
ind 704
imp 2836 702
spec 617 5 1196
spec 10124 1 10125
imp 3589 89
imp 715 10127
imp 10128 89
imp 10129 89
imp 397 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 1138 2836
imp 10138 10139
= 295 1629
imp 10141 89
all 10142
imp 10143 89
+ 1634 132
= 17 10145
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
imp 10144 10150
imp 10151 89
imp 10152 89
imp 1626 10153
imp 10154 89
imp 10155 89
imp 397 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 1654 109
imp 10164 10165
all 10166
spec 646 17 1196
spec 10167 5 10168
spec 10140 1 10169
mp 642 10170 1196
= 295 1342
imp 10172 89
all 10173
imp 10174 89
+ 1347 132
= 17 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10175 10181
imp 10182 89
imp 10183 89
imp 1339 10184
imp 10185 89
imp 10186 89
imp 397 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
subst 10195 1437 17 8293 1196
mp 490 10171 10196
mp 109 10126 10197
intro 10198
gen 10199
mp 10122 10123 10200
+ 1050 456
= 174 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 423
all 10207
all 10208
+ 456 296
s 10210
* 10211 5
s 10212
= 427 10213
imp 10214 89
all 10215
imp 10216 89
* 1 10213
+ 10218 117
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10217 10224
imp 10225 89
imp 10226 89
imp 10209 10227
imp 10228 89
imp 10229 89
imp 397 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
s 138
* 10239 1
= 5 10240
imp 10241 89
imp 10238 10242
imp 10243 89
imp 10244 89
all 10245
s 662
= 174 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 423
all 10252
all 10253
s 671
* 10255 5
s 10256
= 427 10257
imp 10258 89
all 10259
imp 10260 89
* 1 10257
+ 10262 117
= 17 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10261 10268
imp 10269 89
imp 10270 89
imp 10254 10271
imp 10272 89
imp 10273 89
imp 397 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
s 10202
= 174 10283
imp 10284 89
all 10285
imp 10286 89
imp 10287 423
all 10288
all 10289
s 10211
* 10291 5
s 10292
= 427 10293
imp 10294 89
all 10295
imp 10296 89
* 1 10293
+ 10298 117
= 17 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10297 10304
imp 10305 89
imp 10306 89
imp 10290 10307
imp 10308 89
imp 10309 89
imp 397 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
+ 2168 661
= 174 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 423
all 10324
all 10325
* 10247 5
s 10327
= 427 10328
imp 10329 89
all 10330
imp 10331 89
* 1 10328
+ 10333 117
= 17 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 10332 10339
imp 10340 89
imp 10341 89
imp 10326 10342
imp 10343 89
imp 10344 89
imp 397 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
+ 296 117
s 10354
* 10355 1
= 5 10356
imp 10357 89
imp 10353 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10318 10363
spec 500 140 1196
spec 10364 1 10365
+ 117 6
s 140
+ 132 173
= 10369 1
+ 5 117
+ 51 10371
= 1 10239
= 10239 1
+ 10371 51
+ 17 132
+ 10376 51
= 10377 1
+ 5 6114
+ 17 221
= 10380 7893
spec 5564 51 5565
spec 10381 117 10382
+ 5 6322
+ 17 5485
= 10385 25
refl 10384
law 10387
subst 10386 6322 6114 6323 10388
+ 10376 1
+ 17 133
= 10390 10391
spec 5222 117 5223
spec 10392 51 10393
subst 10378 10384 10379 10389 10394
subst 10378 10379 10372 10383 10395
s 10371
= 1 10377
+ 10371 0
s 10399
+ 10376 0
s 10401
= 10402 198
add0 10371
law 10404
refl 10400
law 10406
subst 10403 10399 10371 10405 10407
addS 10371 0
law 10409
subst 10378 10400 10397 10408 10410
refl 10375
law 10412
subst 10398 10375 10397 10411 10413
= 10239 198
spec 5711 5 5712
refl 10368
law 10417
subst 10415 140 10371 10416 10418
subst 10374 10397 10375 10414 10419
subst 10374 10375 10372 10396 10420
subst 10373 10368 10372 10421 10418
+ 117 1232
+ 132 1394
= 10424 1
+ 51 140
+ 51 138
= 10427 221
refl 10426
law 10429
subst 10428 140 10371 10416 10430
+ 132 221
+ 51 133
= 10432 10433
spec 5723 51 5724
spec 10434 5 10435
subst 10425 10426 10372 10431 10436
= 10369 133
refl 10367
law 10439
subst 10438 6 1232 1451 10440
subst 10370 10423 10372 10437 10441
subst 10370 10372 10368 10422 10442
subst 10195 10367 10368 10443 1196
mp 10282 10366 10444
= 5818 17
imp 10446 89
all 10447
imp 10448 89
subst 2874 5 10240 1196 2876
* 1 10239
* 5 10355
= 10452 1
+ 1403 5810
+ 1 10454
* 10355 5
= 1 10456
= 10456 1
+ 51 10376
* 10459 1
+ 117 296
+ 51 10461
* 10462 5
= 10463 1
* 10376 1
+ 55 10465
* 10461 5
+ 383 10467
= 10468 1
+ 1 10465
+ 5 10467
= 10471 8
= 10467 1
+ 70 5818
+ 153 5820
= 10475 1
+ 1403 5818
+ 5946 5820
= 10478 7330
refl 10477
law 10480
subst 10479 5818 5810 5825 10481
+ 1 5820
= 10475 10483
refl 10474
law 10485
subst 10484 70 1403 7419 10486
subst 10476 10477 10454 10482 10487
* 10461 1
+ 648 5475
= 10489 10490
* 3565 1
+ 5818 59
= 10492 10493
all 10494
spec 80 17 1196
spec 10495 132 10496
spec 10491 1 10497
subst 10473 10474 10454 10488 10498
refl 10470
law 10500
subst 10472 10465 10454 10499 10501
+ 1 10467
= 10468 10503
refl 10466
law 10505
subst 10504 55 1 1412 10506
subst 10469 10470 10455 10502 10507
* 10462 1
+ 55 10489
= 10509 10510
spec 1421 10376 1422
spec 10511 1 10512
subst 10464 10466 10455 10508 10513
= 10456 64
= 10355 1
+ 10461 51
= 10517 1
+ 17 5459
+ 117 221
+ 51 118
= 10520 10521
spec 6017 51 6018
spec 10522 132 10523
+ 117 5415
= 10525 118
refl 10385
law 10527
subst 10526 5485 5459 5489 10528
+ 10461 1
+ 117 3475
= 10530 10531
spec 6039 132 6040
spec 10532 51 10533
subst 10518 10385 10519 10529 10534
subst 10518 10519 10459 10524 10535
s 10376
= 1 10517
+ 10461 0
s 10539
= 10540 198
add0 10376
law 10542
refl 10402
law 10544
subst 10541 10401 10376 10543 10545
addS 10376 0
law 10547
subst 10518 10402 10537 10546 10548
refl 10377
law 10550
subst 10538 10377 10537 10549 10551
= 10355 198
spec 5487 17 5488
refl 10239
law 10555
subst 10553 138 10376 10554 10556
subst 10516 10537 10377 10552 10557
subst 10516 10377 10459 10536 10558
refl 10240
law 10560
subst 10515 10239 10459 10559 10561
subst 10458 10460 10455 10514 10562
subst 10457 10240 10455 10563 10561
* 1 10459
* 5 10462
= 10566 1
* 1 10376
+ 52 10568
* 5 10461
+ 1461 10570
= 10571 1
+ 1 10568
+ 5 10570
= 10574 8
* 5 118
+ 5946 59
= 10576 10577
spec 73 17 1473
spec 10578 132 10579
refl 10573
law 10581
subst 10575 10568 10454 10580 10582
+ 1 10570
= 10571 10584
refl 10569
law 10586
subst 10585 52 1 1466 10587
subst 10572 10573 10455 10583 10588
spec 1472 10376 1474
subst 10567 10569 10455 10589 10590
= 10452 59
refl 10451
law 10593
subst 10592 10239 10459 10559 10594
subst 10453 10565 10455 10591 10595
subst 10453 10455 10240 10564 10596
= 5475 17
imp 10598 89
all 10599
imp 10600 89
= 5475 69
imp 10602 89
all 10603
imp 10604 89
imp 10601 10605
= 5797 17
imp 10607 89
all 10608
imp 10609 89
= 5797 69
imp 10611 89
all 10612
imp 10613 89
imp 10610 10614
all 10615
spec 659 117 1196
spec 10616 1 10617
spec 10606 10239 10618
imp 10353 9975
spec 10620 1 1196
mp 10238 10621 1196
mp 9933 10619 10622
subst 9975 10451 10240 10597 10623
subst 9975 10240 5 10450 10624
intro 10625
mp 10241 1196 1196
intro 10627
intro 10628
mp 10243 1196 10629
intro 10630
dne 10631
mp 10241 10626 10632
intro 10633
mp 10238 1196 1196
intro 10635
intro 10636
mp 10243 1196 10637
intro 10638
dne 10639
mp 10238 10634 10640
intro 10641
mp 10244 10642 1196
mp 10449 1196 10643
intro 10644
gen 10645
mp 10246 10445 10646
intro 10647
dne 10648
intro 10649
gen 10650
intro 10651
gen 10652
mp 10085 10201 10653
intro 10654
gen 10655
gen 10656
mp 708 10044 10657
intro 10658
= 5818 791
imp 10660 89
all 10661
imp 10662 89
* 117 64
= 10664 69
spec 10661 64 1196
* 132 1462
= 10667 1
* 648 5
* 6170 17
= 10670 1403
refl 10669
law 10672
subst 10671 648 17 1196 10673
= 1 10670
spec 6679 1 6680
spec 6205 5 10676
subst 10675 10669 10664 10677 10673
subst 10668 10669 69 10674 10678
mp 10665 10666 10679
intro 10680
mp 10663 1196 10681
intro 10682
gen 10683
mp 651 1196 10684
intro 10685
dne 10686
intro 10687
gen 10688
gen 10689
gen 10690
mp 660 10659 10691
intro 10692
= 295 2065
imp 10694 89
all 10695
imp 10696 89
+ 2070 132
= 17 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 10697 10703
imp 10704 89
imp 10705 89
imp 2059 10706
imp 10707 89
imp 10708 89
imp 397 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
= 427 2065
imp 10718 89
all 10719
imp 10720 89
+ 2070 117
= 17 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10721 10727
imp 10728 89
imp 10729 89
imp 2059 10730
imp 10731 89
imp 10732 89
imp 397 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 109
imp 10717 10742
all 10743
all 10744
imp 646 10745
all 10746
= 295 384
imp 10748 89
all 10749
imp 10750 89
+ 389 132
= 17 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10751 10757
imp 10758 89
imp 10759 89
imp 529 10760
imp 10761 89
imp 10762 89
imp 397 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 553 109
imp 10771 10772
all 10773
all 10774
ind 646
spec 555 1 1196
mp 553 10777 1196
subst 7195 1 51 10778 7197
spec 555 5 1196
mp 10771 10780 1196
subst 2836 51 1 10779 10781
intro 10782
intro 10783
gen 10784
gen 10785
mp 10775 10776 10786
= 17 238
imp 10788 89
imp 1138 10789
imp 10790 89
imp 10791 89
all 10792
= 427 2104
imp 10794 89
all 10795
imp 10796 89
+ 2109 117
= 17 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 10797 10803
imp 10804 89
imp 10805 89
imp 2098 10806
imp 10807 89
imp 10808 89
imp 397 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
= 5 305
imp 10818 89
imp 1654 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10817 10824
spec 500 17 1196
spec 10825 5 10826
mp 10717 10827 1196
= 17 305
imp 10829 89
imp 1654 10830
imp 10831 89
imp 10832 89
all 10833
= 295 2104
imp 10835 89
all 10836
imp 10837 89
+ 2109 132
= 17 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 10838 10844
imp 10845 89
imp 10846 89
imp 2098 10847
imp 10848 89
imp 10849 89
imp 397 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 2335 89
imp 2139 10859
imp 10860 89
imp 10861 89
imp 397 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
= 5 8054
imp 10871 89
imp 2202 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10870 10877
spec 500 117 1196
spec 10878 5 10879
mp 10858 10880 1196
= 117 17
= 8528 1
mp 10829 1196 1196
intro 10884
intro 10885
mp 10831 1196 10886
intro 10887
dne 10888
subst 1386 17 305 10889 1388
= 8528 8054
= 1340 2177
imp 10892 89
all 10893
imp 10894 89
+ 2182 296
= 17 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10895 10901
imp 10902 89
imp 10903 89
imp 2175 10904
imp 10905 89
imp 10906 89
imp 397 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 2202 2836
imp 10915 10916
= 427 2879
imp 10918 89
all 10919
imp 10920 89
+ 9803 117
= 17 10922
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
imp 10921 10927
imp 10928 89
imp 10929 89
imp 9798 10930
imp 10931 89
imp 10932 89
imp 397 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10941 109
imp 9823 10942
all 10943
spec 10944 5 1196
spec 10917 1 10945
= 117 302
imp 10947 89
imp 10164 10948
mp 10164 1196 1196
intro 10950
intro 10951
mp 10949 1196 10952
intro 10953
dne 10954
mp 10164 10946 10955
mp 1654 1196 1196
intro 10957
intro 10958
mp 10831 1196 10959
intro 10960
dne 10961
mp 1654 10956 10962
refl 302
law 10964
subst 10891 5 1 10963 10965
subst 10883 305 17 10890 10966
mp 10947 1196 1196
intro 10968
intro 10969
mp 10949 1196 10970
intro 10971
dne 10972
subst 4431 302 17 10967 10973
mp 10882 1196 10974
intro 10975
gen 10976
mp 10834 10881 10977
intro 10978
dne 10979
mp 37 1196 10980
intro 10981
gen 10982
mp 10793 10828 10983
intro 10984
dne 10985
intro 10986
intro 10987
gen 10988
gen 10989
intro 10990
gen 10991
mp 10747 10787 10992
mp 647 10693 10993
intro 10994
spec 92 5 1196
subst 702 5 1 1196 10996
intro 10997
gen 10998
gen 10999
mp 618 10995 11000
intro 11001
+ 153 1
= 11003 17
imp 11004 89
all 11005
imp 11006 89
= 118 153
imp 11008 89
all 11009
imp 11010 89
= 133 151
imp 11012 89
all 11013
imp 11014 89
= 152 5
imp 11016 89
all 11017
imp 11018 89
imp 11019 982
imp 11015 11020
spec 3756 70 3757
spec 11021 5 11022
= 133 6170
imp 11024 89
all 11025
imp 11026 89
imp 225 11027
spec 606 17 1196
spec 11028 1 11029
imp 9837 225
imp 102 11031
spec 215 0 1196
spec 11032 1 11033
mp 102 11034 6947
refl 0
law 11036
subst 196 0 1 1196 11037
mp 196 1196 11038
intro 11039
mp 9837 11035 11040
mp 225 11030 11041
mp 11011 11023 11042
= 153 1
imp 11044 11019
spec 115 70 1196
spec 11045 5 11046
mp 608 11047 1196
mp 11007 11043 11048
intro 11049
= 5 0
* 17 0
mul0 17
law 11053
= 153 648
refl 70
law 11056
subst 11055 1 0 1196 11057
subst 11044 11052 0 11054 11058
= 1 153
subst 11060 70 5 1196 11057
subst 2836 70 0 11059 11061
mp 11051 1196 11062
intro 11063
mp 197 11050 11064
mp 122 1196 11065
intro 11066
gen 11067
mp 610 1196 11068
intro 11069
dne 11070
intro 11071
intro 11072
gen 11073
gen 11074
mp 615 11002 11075
intro 11076
+ 5319 1
= 11078 69
imp 11079 89
all 11080
imp 11081 89
= 25 5319
imp 11083 89
all 11084
imp 11085 89
= 118 6159
imp 11087 89
all 11088
imp 11089 89
+ 6159 1
= 11091 5
imp 11092 89
all 11093
imp 11094 89
imp 11095 126
imp 11090 11096
spec 4776 1461 4777
spec 11097 59 11098
= 5 1461
imp 2836 126
spec 115 5 1196
spec 11101 1461 11102
= 1 5319
refl 1461
law 11105
subst 11104 1461 5 5342 11106
mp 11100 11103 11107
mp 11086 11099 11108
= 11091 153
imp 11110 89
all 11111
imp 11112 89
imp 225 11113
imp 6987 11114
= 152 6170
imp 11116 89
all 11117
imp 11118 89
imp 113 11119
imp 4826 11120
all 11121
= 3475 117
imp 11123 89
all 11124
imp 11125 89
* 296 17
+ 11127 1
= 11128 153
imp 11129 89
all 11130
imp 11131 89
imp 113 11132
imp 11126 11133
all 11134
all 11135
spec 162 5 1196
spec 11136 5 11137
spec 11122 51 11138
spec 11115 1 11139
mp 2004 11140 2049
mp 225 11141 1196
mp 11082 11109 11142
intro 11143
gen 11144
gen 11145
mp 607 11077 11146
intro 11147
imp 455 225
all 11149
imp 599 11150
all 11151
imp 553 225
all 11153
ind 599
subst 225 51 1 10779 1663
intro 11156
gen 11157
mp 11154 11155 11158
= 5 238
imp 11160 89
imp 1138 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 10741 11166
spec 500 5 1196
spec 11167 1 11168
mp 455 11169 1196
subst 2874 5 491 1196 2876
spec 7964 1 7965
mp 1554 11172 4861
spec 2044 1 1196
mp 490 11174 1196
mp 225 11173 11175
subst 225 491 5 11171 11176
intro 11177
mp 492 1196 1196
intro 11179
intro 11180
mp 494 1196 11181
intro 11182
dne 11183
mp 492 11178 11184
intro 11185
mp 490 1196 1196
intro 11187
intro 11188
mp 494 1196 11189
intro 11190
dne 11191
mp 490 11186 11192
intro 11193
mp 495 11194 1196
mp 509 1196 11195
intro 11196
gen 11197
mp 497 11170 11198
intro 11199
dne 11200
intro 11201
gen 11202
intro 11203
gen 11204
mp 11152 11159 11205
mp 600 11148 11206
intro 11207
+ 1499 1
= 11209 69
imp 11210 89
all 11211
imp 11212 89
= 221 1499
imp 11214 89
all 11215
imp 11216 89
= 11209 5
imp 11218 89
all 11219
imp 11220 89
imp 11221 225
imp 11217 11222
spec 1216 1499 1217
spec 11223 59 11224
= 51 1499
= 51 1
imp 11227 225
spec 115 51 1196
spec 11228 1499 11229
= 1 1499
refl 1499
law 11232
subst 11231 1499 51 1513 11233
mp 11226 11230 11234
mp 11217 11225 11235
= 11209 153
imp 11237 89
all 11238
imp 11239 89
imp 225 11240
imp 916 11241
= 4841 6170
imp 11243 89
all 11244
imp 11245 89
imp 113 11246
imp 802 11247
all 11248
spec 4856 5 4857
spec 11249 51 11250
spec 11242 1 11251
mp 509 11252 1196
mp 225 11253 1196
mp 11213 11236 11254
intro 11255
intro 11256
gen 11257
gen 11258
mp 564 11208 11259
intro 11260
= 5 51
= 17 51
= 295 1573
imp 11264 89
all 11265
imp 11266 89
+ 2512 132
= 117 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11267 11273
imp 11274 89
= 117 1
imp 2520 11276
imp 11275 11277
= 174 1751
imp 11279 89
all 11280
imp 11281 89
+ 2476 17
= 132 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11282 11288
imp 11289 89
= 7 1751
imp 11291 89
all 11292
imp 11293 89
+ 2476 5
= 132 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11294 11300
imp 11301 89
imp 11302 109
imp 11290 11303
all 11304
= 398 354
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 352 11310
imp 11311 89
= 398 366
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 365 11317
imp 11318 89
imp 11319 109
imp 11312 11320
all 11321
all 11322
all 11323
spec 379 5 1196
spec 11324 1 11325
spec 377 0 11326
spec 11305 17 11327
spec 11278 51 11328
mp 541 11329 1196
mp 397 11330 1196
intro 11331
mp 541 1196 1196
intro 11333
intro 11334
mp 543 1196 11335
intro 11336
dne 11337
mp 541 11332 11338
intro 11339
mp 529 1196 1196
intro 11341
intro 11342
mp 543 1196 11343
intro 11344
dne 11345
mp 529 11340 11346
intro 11347
mp 544 1196 1196
intro 11349
intro 11350
mp 546 1196 11351
intro 11352
dne 11353
mp 544 11348 11354
intro 11355
mp 546 1196 3165
intro 11357
dne 11358
mp 397 11356 11359
intro 11360
mp 547 11361 1196
mp 11263 1196 11362
intro 11363
gen 11364
mp 549 1196 11365
intro 11366
dne 11367
mp 11262 1196 11368
intro 11369
gen 11370
mp 552 1196 11371
intro 11372
dne 11373
intro 11374
gen 11375
mp 556 11261 11376
intro 11377
+ 7981 1
= 11379 153
imp 11380 89
all 11381
imp 11382 89
= 511 7981
imp 11384 89
all 11385
imp 11386 89
* 296 117
s 11388
+ 11389 1
= 11390 3603
imp 11391 89
all 11392
imp 11393 89
+ 3603 1
= 11395 5
imp 11396 89
all 11397
imp 11398 89
= 11390 5
imp 11400 89
all 11401
imp 11402 89
imp 11399 11403
imp 11394 11404
* 398 132
s 11406
+ 11407 1
= 11408 17
imp 11409 89
all 11410
imp 11411 89
= 11408 5
imp 11413 89
all 11414
imp 11415 89
imp 113 11416
imp 11412 11417
all 11418
spec 130 7294 1196
spec 11419 1341 11420
spec 11405 70 11421
+ 151 51
+ 11423 1
= 11424 7981
imp 11425 89
all 11426
imp 11427 89
= 511 11423
imp 11429 89
all 11430
imp 11431 89
+ 11388 51
= 11390 11433
imp 11434 89
all 11435
imp 11436 89
+ 11433 1
= 11438 5
imp 11439 89
all 11440
imp 11441 89
imp 11442 11403
imp 11437 11443
+ 153 51
spec 11419 11445 11420
spec 11444 1341 11446
= 7294 11445
= 510 1
imp 11449 11403
spec 115 7294 1196
spec 11450 11445 11451
= 1 11423
= 11423 1
spec 8171 51 8172
= 11423 1904
refl 11445
law 11457
subst 11456 153 5946 6704 11458
subst 11454 7508 7314 11455 11459
subst 11453 11445 7314 11460 11458
s 5946
+ 5970 51
= 1 11463
= 11463 1
+ 5970 0
s 11466
= 11467 198
add0 5946
law 11469
refl 7514
law 11471
subst 11468 7513 5946 11470 11472
addS 5946 0
law 11474
subst 11465 7514 11462 11473 11475
refl 7508
law 11477
subst 11464 7508 11462 11476 11478
= 510 198
refl 7294
law 11481
subst 11480 153 5946 6704 11482
subst 11449 11462 7508 11479 11483
subst 11449 7508 7314 11455 11484
subst 11449 7314 11445 11461 11485
mp 11448 11452 11486
mp 11432 11447 11487
+ 151 17
+ 11489 1
= 11490 7981
imp 11491 89
all 11492
imp 11493 89
= 11424 11489
imp 11495 89
all 11496
imp 11497 89
+ 11388 117
= 11438 11499
imp 11500 89
all 11501
imp 11502 89
+ 11499 1
= 11504 5
imp 11505 89
all 11506
imp 11507 89
imp 11508 11442
imp 11503 11509
+ 11406 51
+ 11511 1
= 11512 17
imp 11513 89
all 11514
imp 11515 89
= 11512 5
imp 11517 89
all 11518
imp 11519 89
imp 113 11520
imp 11516 11521
all 11522
+ 153 5
spec 130 11445 1196
spec 11523 11524 11525
spec 11510 1341 11526
= 152 151
imp 11528 89
all 11529
imp 11530 89
+ 11388 1
= 11532 11388
imp 11533 89
all 11534
imp 11535 89
+ 11388 5
= 11438 11537
imp 11538 89
all 11539
imp 11540 89
imp 225 11541
imp 11536 11542
+ 11406 1
= 11544 11406
imp 11545 89
all 11546
imp 11547 89
+ 11406 17
+ 11549 1
+ 11406 5
= 11550 11551
imp 11552 89
all 11553
imp 11554 89
imp 113 11555
imp 11548 11556
all 11557
* 456 296
+ 11559 1
= 11560 117
imp 11561 89
all 11562
imp 11563 89
+ 11559 17
+ 11565 1
= 11566 140
imp 11567 89
all 11568
imp 11569 89
imp 113 11570
imp 11564 11571
all 11572
all 11573
spec 149 153 1196
spec 11574 153 11575
spec 11558 51 11576
spec 11543 5 11577
spec 97 153 1196
mp 11531 11578 11579
mp 509 11580 1196
mp 11498 11527 11581
= 11524 1341
= 11489 1
imp 11584 11508
spec 115 11524 1196
spec 11585 1341 11586
= 1 7981
subst 11588 1341 8317 8467 8465
+ 5946 5
spec 8171 5 8172
= 11489 42
refl 11524
law 11593
subst 11592 153 5946 6704 11594
subst 11584 11590 8317 11591 11595
subst 11584 8317 1341 11589 11596
mp 11583 11587 11597
mp 11494 11582 11598
mp 11428 11488 11599
mp 11387 11422 11600
= 1340 132
imp 11602 89
all 11603
imp 11604 89
= 11395 6170
imp 11606 89
all 11607
imp 11608 89
imp 126 11609
imp 11605 11610
= 3772 296
imp 11612 89
all 11613
imp 11614 89
* 399 17
+ 11616 1
= 11617 5820
imp 11618 89
all 11619
imp 11620 89
imp 113 11621
imp 11615 11622
all 11623
= 2912 117
imp 11625 89
all 11626
imp 11627 89
* 1627 17
+ 11629 1
= 11630 153
imp 11631 89
all 11632
imp 11633 89
imp 113 11634
imp 11628 11635
all 11636
all 11637
spec 162 233 1196
spec 11638 17 11639
spec 11624 5 11640
spec 11611 1 11641
mp 505 11642 1196
mp 113 11643 1196
mp 11383 11601 11644
intro 11645
intro 11646
intro 11647
gen 11648
gen 11649
gen 11650
gen 11651
mp 522 11378 11652
intro 11653
imp 10793 89
= 117 305
imp 11656 89
imp 1654 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
s 8528
= 7 11663
imp 11664 89
all 11665
imp 11666 89
* 1 11663
+ 11668 5
= 117 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11667 11674
imp 11675 89
imp 11676 89
all 11677
imp 2442 89
all 11679
imp 11680 89
all 11681
spec 285 5 1196
spec 11682 1 11683
spec 283 117 11684
= 132 8054
imp 11686 89
imp 2202 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
spec 11690 1 1196
= 132 390
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 388 11698
imp 11699 89
= 398 268
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 257 11705
imp 11706 89
= 398 415
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 413 11712
imp 11713 89
imp 11707 11714
imp 712 11715
all 11716
all 11717
= 174 717
imp 11719 89
all 11720
imp 11721 89
+ 722 17
= 132 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11722 11728
imp 11729 89
imp 11730 89
imp 11718 11731
imp 11732 89
imp 11733 89
imp 11700 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
spec 1652 17 1196
= 382 1573
imp 11741 89
all 11742
imp 11743 89
+ 2512 51
= 117 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 11744 11750
imp 11751 89
* 407 132
s 11753
= 406 11754
imp 11755 89
all 11756
imp 11757 89
* 1 11754
+ 11759 404
= 296 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 11758 11765
imp 11766 89
imp 1074 11767
imp 460 11768
all 11769
all 11770
imp 11771 11677
imp 11772 89
imp 11773 89
imp 11752 11774
imp 11775 89
spec 11737 5 1196
mp 11752 1196 1196
= 427 2091
imp 11779 89
all 11780
imp 11781 89
* 1307 296
s 11783
= 2620 11784
imp 11785 89
all 11786
imp 11787 89
* 1 11784
+ 11789 1341
= 398 11790
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
imp 11788 11795
imp 11796 89
imp 3274 11797
imp 11782 11798
* 407 398
s 11800
= 406 11801
imp 11802 89
all 11803
imp 11804 89
* 1 11801
+ 11806 404
= 456 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11805 11812
imp 11813 89
imp 949 11814
imp 2136 11815
all 11816
spec 11817 5 1196
spec 11799 1 11818
= 3502 1627
imp 11820 89
all 11821
imp 11822 89
imp 3522 1558
imp 3811 11824
spec 1949 398 1950
spec 11825 399 11826
mp 460 11827 1196
spec 107 398 1196
mp 11823 11828 11829
mp 2056 11819 11830
mp 1074 11831 1196
intro 11832
intro 11833
gen 11834
gen 11835
mp 11771 1196 11836
mp 11676 11837 1196
intro 11838
mp 11773 11778 11839
intro 11840
mp 11776 11777 11841
intro 11842
mp 11739 11740 11843
intro 11844
mp 1654 1196 11845
+ 465 1
* 2063 17
s 11848
= 11847 11849
imp 11850 89
all 11851
imp 11852 89
* 1 11849
+ 11854 464
= 117 11855
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11853 11860
imp 11861 89
= 295 11849
imp 11863 89
all 11864
imp 11865 89
+ 11854 132
= 117 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11866 11872
imp 11873 89
* 2102 117
s 11875
= 1340 11876
imp 11877 89
all 11878
imp 11879 89
* 1 11876
+ 11881 296
= 132 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11880 11887
imp 11888 89
= 7 11876
imp 11890 89
all 11891
imp 11892 89
+ 11881 5
= 132 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11893 11899
imp 11900 89
imp 11901 4431
imp 11889 11902
* 2140 132
s 11904
= 174 11905
imp 11906 89
all 11907
imp 11908 89
* 1 11905
+ 11910 17
= 296 11911
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
imp 11909 11916
imp 11917 89
= 7 11905
imp 11919 89
all 11920
imp 11921 89
+ 11910 5
= 296 11923
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
imp 11922 11928
imp 11929 89
imp 11930 109
imp 11918 11931
all 11932
imp 3274 109
imp 3262 11934
all 11935
all 11936
= 456 354
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 352 11942
imp 11943 89
= 456 366
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 365 11949
imp 11950 89
imp 11951 109
imp 11944 11952
all 11953
all 11954
all 11955
spec 379 17 1196
spec 11956 5 11957
spec 11937 294 11958
spec 11933 117 11959
spec 11903 305 11960
mp 11874 11961 1196
= 1340 297
imp 11963 89
all 11964
imp 11965 89
= 3772 399
imp 11967 89
all 11968
imp 11969 89
= 7 2256
imp 11971 89
all 11972
imp 11973 89
* 1 2256
+ 11975 5
= 132 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11974 11981
imp 11982 89
+ 717 1
= 11984 11876
imp 11985 89
all 11986
imp 11987 89
+ 11881 716
= 132 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 11988 11994
imp 11995 89
imp 11983 11996
imp 11970 11997
imp 2056 11768
all 11999
spec 12000 132 1196
spec 11998 1 12001
spec 97 294 1196
mp 11966 12002 12003
mp 11676 12004 1196
mp 11862 11962 12005
mp 11656 11846 12006
intro 12007
mp 11659 11693 12008
intro 12009
mp 11692 1196 12010
intro 12011
gen 12012
mp 11678 11685 12013
intro 12014
dne 12015
intro 12016
mp 443 1196 1196
intro 12018
intro 12019
mp 445 1196 12020
intro 12021
dne 12022
mp 443 12017 12023
intro 12024
mp 426 1196 1196
intro 12026
intro 12027
mp 445 1196 12028
intro 12029
dne 12030
mp 426 12025 12031
intro 12032
mp 446 1196 1196
intro 12034
intro 12035
mp 448 1196 12036
intro 12037
dne 12038
mp 446 12033 12039
intro 12040
mp 448 1196 3165
intro 12042
dne 12043
mp 397 12041 12044
intro 12045
mp 449 12046 1196
mp 11662 1196 12047
intro 12048
gen 12049
mp 451 1196 12050
intro 12051
dne 12052
mp 11655 1196 12053
intro 12054
gen 12055
mp 454 1196 12056
intro 12057
dne 12058
intro 12059
gen 12060
gen 12061
mp 501 11654 12062
intro 12063
+ 893 5
= 12065 296
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 365 12070
imp 12071 89
+ 893 17
= 12073 296
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
imp 352 12078
imp 12079 89
+ 4883 117
= 12081 398
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 4691 12086
imp 12087 89
= 7 4039
imp 12089 89
all 12090
imp 12091 89
+ 4883 5
= 12093 398
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12092 12098
imp 12099 89
imp 12100 2836
imp 12088 12101
+ 4895 17
= 12103 456
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
imp 4078 12108
imp 12109 89
= 7 4074
imp 12111 89
all 12112
imp 12113 89
+ 4895 5
= 12115 456
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
imp 12114 12120
imp 12121 89
imp 12122 109
imp 12110 12123
all 12124
= 321 661
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 320 12130
imp 12131 89
= 239 661
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
imp 237 12137
imp 12138 89
imp 12139 109
imp 12132 12140
all 12141
all 12142
spec 340 132 1196
spec 12143 252 12144
spec 12125 5 12145
spec 12102 1 12146
+ 4044 5
= 398 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12092 12153
imp 12154 89
imp 12155 12100
+ 4917 5
= 12157 456
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 940 12162
imp 12163 89
imp 949 12164
all 12165
= 661 268
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 257 12171
imp 12172 89
= 259 661
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 257 12178
imp 12179 89
imp 12173 12180
all 12181
all 12182
spec 345 132 1196
spec 12183 117 12184
spec 12166 17 12185
spec 12156 5 12186
mp 361 12187 1196
mp 12080 12147 12188
spec 12156 1 12186
mp 373 12190 1196
mp 12072 12189 12191
intro 12192
intro 12193
gen 12194
gen 12195
gen 12196
gen 12197
gen 12198
mp 380 12064 12199
intro 12200
mp 257 1196 1196
intro 12202
intro 12203
mp 274 1196 12204
intro 12205
dne 12206
mp 257 1196 12207
spec 12075 1 1196
+ 4710 17
= 12210 1
= 12210 42
= 893 353
spec 66 253 1196
spec 12213 1 12214
refl 259
law 12216
subst 12212 258 267 12215 12217
subst 12211 268 132 4634 12218
mp 260 12209 12219
intro 12220
mp 12077 1196 12221
intro 12222
gen 12223
mp 271 4624 12224
intro 12225
dne 12226
mp 263 12208 12227
intro 12228
intro 12229
gen 12230
gen 12231
gen 12232
gen 12233
mp 346 12201 12234
intro 12235
imp 307 89
all 12237
+ 302 17
= 303 12239
= 5269 3763
= 132 117
imp 12241 12242
= 5486 13
= 296 5
imp 12244 12245
all 12246
spec 46 117 1196
spec 12247 17 12248
spec 12243 302 12249
+ 8528 132
= 12251 1
= 398 1
+ 8054 117
+ 8528 117
= 12254 12255
imp 763 2836
imp 126 12257
spec 219 5 1196
spec 12258 1 12259
= 427 297
imp 12261 89
all 12262
imp 12263 89
= 295 399
imp 12265 89
all 12266
imp 12267 89
+ 464 117
= 12269 398
+ 8054 132
= 12271 398
imp 12272 209
imp 12270 12273
imp 12268 12274
= 1340 1627
imp 12276 89
all 12277
imp 12278 89
+ 716 132
= 12280 456
* 399 1
+ 12282 296
= 12283 456
imp 12284 209
imp 12281 12285
imp 12279 12286
all 12287
= 3772 2091
imp 12289 89
all 12290
imp 12291 89
+ 1628 296
= 12293 661
* 1627 1
+ 12295 17
= 12296 661
imp 12297 209
imp 12294 12298
imp 12292 12299
all 12300
all 12301
= 295 2132
imp 12303 89
all 12304
imp 12305 89
+ 2176 117
= 12307 1050
* 2091 1
+ 12309 17
= 12310 1050
imp 12311 209
imp 12308 12312
imp 12306 12313
all 12314
all 12315
all 12316
= 303 2168
= 306 2168
imp 12319 209
imp 12318 12320
imp 301 12321
all 12322
all 12323
all 12324
all 12325
spec 315 296 1196
spec 12326 132 12327
spec 12317 17 12328
spec 12302 117 12329
spec 12288 1 12330
spec 12275 5 12331
mp 12264 12332 1196
mp 307 12333 1196
mp 304 12334 1196
mp 113 12260 12335
= 1340 399
imp 12337 89
all 12338
imp 12339 89
= 12251 398
= 12254 398
imp 12342 763
imp 12341 12343
imp 12340 12344
= 3772 1627
imp 12346 89
all 12347
imp 12348 89
+ 716 296
= 12350 456
+ 12282 132
= 12352 456
imp 12353 209
imp 12351 12354
imp 12349 12355
all 12356
= 2912 2091
imp 12358 89
all 12359
imp 12360 89
+ 1628 398
= 12362 661
imp 12363 12298
imp 12361 12364
all 12365
all 12366
spec 12317 117 12328
spec 12367 17 12368
spec 12357 5 12369
spec 12345 1 12370
mp 301 12371 1196
mp 304 12372 1196
mp 307 12373 1196
mp 209 12336 12374
subst 2874 5 1 12375 2876
subst 7195 1 5 12376 7197
refl 12239
law 12378
subst 12256 5 1 12377 12379
= 1 12269
refl 306
law 12382
subst 12381 306 296 1196 12383
subst 12253 306 12239 12380 12384
subst 12252 296 12239 12385 1196
mp 12240 12250 12386
mp 10882 1196 12387
intro 12388
gen 12389
mp 12238 1196 12390
intro 12391
dne 12392
mp 37 1196 12393
intro 12394
gen 12395
mp 324 1196 12396
intro 12397
dne 12398
intro 12399
mp 332 1196 1196
intro 12401
intro 12402
mp 334 1196 12403
intro 12404
dne 12405
mp 332 12400 12406
intro 12407
mp 237 1196 1196
intro 12409
intro 12410
mp 334 1196 12411
intro 12412
dne 12413
mp 237 12408 12414
intro 12415
mp 335 12416 1196
intro 12417
mp 325 1196 1196
intro 12419
intro 12420
mp 327 1196 12421
intro 12422
dne 12423
mp 325 12418 12424
intro 12425
mp 320 1196 1196
intro 12427
intro 12428
mp 327 1196 12429
intro 12430
dne 12431
mp 320 12426 12432
intro 12433
mp 328 12434 1196
intro 12435
intro 12436
gen 12437
gen 12438
gen 12439
gen 12440
mp 341 12236 12441
intro 12442
s 12251
+ 12444 1
= 12445 12251
imp 12446 89
all 12447
imp 12448 89
spec 186 303 1196
+ 12269 1
= 12451 12251
imp 12452 89
all 12453
imp 12454 89
= 12445 12269
imp 12456 89
all 12457
imp 12458 89
+ 2255 296
s 12460
+ 12461 1
+ 11616 132
= 12462 12463
imp 12464 89
all 12465
imp 12466 89
+ 12463 1
= 12468 5
imp 12469 89
all 12470
imp 12471 89
= 12462 5
imp 12473 89
all 12474
imp 12475 89
imp 12472 12476
imp 12467 12477
* 1627 132
+ 12479 398
s 12480
+ 12481 1
= 12482 17
imp 12483 89
all 12484
imp 12485 89
= 12482 5
imp 12487 89
all 12488
imp 12489 89
imp 113 12490
imp 12486 12491
all 12492
s 303
spec 130 12494 1196
spec 12493 306 12495
spec 12478 303 12496
+ 8528 297
+ 12498 1
= 12499 12269
imp 12500 89
all 12501
imp 12502 89
= 12445 12498
imp 12504 89
all 12505
imp 12506 89
+ 2255 399
= 12462 12508
imp 12509 89
all 12510
imp 12511 89
+ 12508 1
= 12513 5
imp 12514 89
all 12515
imp 12516 89
imp 12517 12476
imp 12512 12518
+ 302 294
spec 12493 12520 12495
spec 12519 306 12521
+ 8528 294
+ 12523 1
= 12524 12498
imp 12525 89
all 12526
imp 12527 89
= 12445 12523
imp 12529 89
all 12530
imp 12531 89
+ 2255 297
= 12462 12533
imp 12534 89
all 12535
imp 12536 89
+ 12533 1
= 12538 5
imp 12539 89
all 12540
imp 12541 89
imp 12542 12476
imp 12537 12543
+ 302 233
spec 12493 12545 12495
spec 12544 12520 12546
= 12494 12545
= 12444 1
imp 12549 12476
spec 115 12494 1196
spec 12550 12545 12551
= 1 12523
addS 302 117
law 12554
refl 12545
law 12556
subst 12553 12545 12494 12555 12557
mp 12548 12552 12558
mp 12532 12547 12559
+ 8528 1
= 12561 8528
imp 12562 89
all 12563
imp 12564 89
+ 2255 1
= 12566 2255
imp 12567 89
all 12568
imp 12569 89
= 1340 5
imp 12571 89
all 12572
imp 12573 89
+ 2255 5
= 12538 12575
imp 12576 89
all 12577
imp 12578 89
imp 12574 12579
imp 12570 12580
+ 12479 1
= 12582 12479
imp 12583 89
all 12584
imp 12585 89
+ 12479 17
+ 12587 1
+ 12479 5
= 12588 12589
imp 12590 89
all 12591
imp 12592 89
imp 113 12593
imp 12586 12594
all 12595
+ 3026 1
= 12597 117
imp 12598 89
all 12599
imp 12600 89
+ 3026 17
+ 12602 1
= 12603 140
imp 12604 89
all 12605
imp 12606 89
imp 113 12607
imp 12601 12608
all 12609
all 12610
spec 149 302 1196
spec 12611 302 12612
spec 12596 233 12613
spec 12581 294 12614
spec 97 302 1196
mp 12565 12615 12616
mp 301 12617 1196
mp 12528 12560 12618
mp 12507 12522 12619
+ 464 1
= 12621 12269
imp 12622 89
all 12623
imp 12624 89
= 12499 464
imp 12626 89
all 12627
imp 12628 89
= 12513 11616
imp 12630 89
all 12631
imp 12632 89
= 11617 5
imp 12634 89
all 12635
imp 12636 89
imp 12637 12517
imp 12633 12638
+ 12479 1627
+ 12640 1
= 12641 17
imp 12642 89
all 12643
imp 12644 89
= 12641 5
imp 12646 89
all 12647
imp 12648 89
imp 113 12649
imp 12645 12650
all 12651
spec 130 12520 1196
spec 12652 305 12653
spec 12639 306 12654
* 297 173
+ 12656 1
= 12657 464
imp 12658 89
all 12659
imp 12660 89
= 12499 12656
imp 12662 89
all 12663
imp 12664 89
* 399 233
= 12513 12666
imp 12667 89
all 12668
imp 12669 89
+ 12666 1
= 12671 5
imp 12672 89
all 12673
imp 12674 89
imp 12675 12517
imp 12670 12676
* 294 6
spec 12652 12678 12653
spec 12677 305 12679
= 12520 12678
= 12498 1
imp 12682 12517
spec 115 12520 1196
spec 12683 12678 12684
= 1 12656
mulS 294 5
law 12687
refl 12678
law 12689
subst 12686 12678 12520 12688 12690
mp 12681 12685 12691
mp 12665 12680 12692
= 12671 716
imp 12694 89
all 12695
imp 12696 89
imp 1558 12697
imp 11970 12698
= 2912 1627
imp 12700 89
all 12701
imp 12702 89
= 11630 1628
imp 12704 89
all 12705
imp 12706 89
imp 113 12707
imp 12703 12708
all 12709
= 2925 117
imp 12711 89
all 12712
imp 12713 89
* 2091 17
+ 12715 1
= 12716 153
imp 12717 89
all 12718
imp 12719 89
imp 113 12720
imp 12714 12721
all 12722
all 12723
spec 162 294 1196
spec 12724 294 12725
spec 12710 6 12726
spec 12699 1 12727
mp 11966 12728 12003
mp 191 12729 1196
mp 12661 12693 12730
mp 12629 12655 12731
= 306 306
spec 12623 17 1196
mp 12733 12734 12383
intro 12735
mp 12625 12732 12736
mp 12503 12620 12737
mp 12459 12497 12738
= 306 303
= 12269 1
imp 12741 12472
spec 115 306 1196
spec 12742 303 12743
= 1 12251
refl 303
law 12746
subst 12745 303 296 1196 12747
subst 12741 296 303 12748 1196
mp 12740 12744 12749
mp 12455 12739 12750
mp 12449 12450 12751
intro 12752
imp 209 89
spec 292 1 1196
spec 291 5 12755
mp 12754 12756 1196
mp 191 12753 12757
intro 12758
dne 12759
intro 12760
intro 12761
intro 12762
gen 12763
gen 12764
gen 12765
gen 12766
gen 12767
gen 12768
mp 316 12443 12769
intro 12770
imp 7195 89
spec 214 5 7177
imp 771 763
spec 211 5 1196
spec 12774 1 12775
mp 205 12776 1196
mp 209 12773 12777
spec 11101 1 11102
subst 7195 1 5 1196 7197
mp 109 12779 12780
mp 113 1196 12781
intro 12782
mp 12772 12778 12783
intro 12784
gen 12785
gen 12786
mp 293 12771 12787
intro 12788
imp 266 89
all 12790
= 12065 17
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 365 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
* 198 5
spec 250 12802 1196
spec 12801 17 12803
imp 373 89
all 12805
imp 12806 89
spec 12805 1 1196
imp 12072 373
* 819 1
+ 12810 5
= 12811 398
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 2302 12816
imp 12817 89
imp 12818 2311
all 12819
= 259 456
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
imp 257 12825
imp 12826 89
= 456 268
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 257 12832
imp 12833 89
imp 12827 12834
all 12835
all 12836
spec 279 117 1196
spec 12837 17 12838
spec 12820 5 12839
spec 12809 1 12840
mp 266 12841 1196
mp 275 12808 12842
intro 12843
mp 12807 1196 12844
intro 12845
gen 12846
mp 12791 12804 12847
intro 12848
dne 12849
gen 12850
gen 12851
gen 12852
mp 286 12789 12853
intro 12854
mp 265 1196 12204
intro 12856
dne 12857
mp 257 1196 12858
mp 263 1196 1196
intro 12860
intro 12861
mp 265 1196 12862
intro 12863
dne 12864
spec 356 1 1196
= 296 1
= 1 12210
subst 12868 259 132 1196 12217
subst 12867 259 268 12218 12869
mp 269 12866 12870
intro 12871
mp 358 1196 12872
intro 12873
gen 12874
mp 262 12865 12875
intro 12876
dne 12877
mp 272 12859 12878
intro 12879
intro 12880
gen 12881
gen 12882
gen 12883
gen 12884
mp 280 12855 12885
intro 12886
= 239 173
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 237 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 249 12897
all 12898
= 7 173
imp 12900 89
all 12901
imp 12902 89
+ 491 5
= 12904 0
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 12903 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
ind 249
+ 58 0
= 12916 0
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 231 12921
imp 12922 89
spec 12912 0 1196
* 198 0
+ 12925 0
= 12926 0
spec 12918 0 1196
* 6 0
+ 12929 0
= 12930 1
mul0 198
law 12932
add0 12925
law 12934
subst 12931 12925 0 12933 12935
mp 12927 12928 12936
intro 12937
mp 12920 9479 12938
intro 12939
mp 12923 12924 12940
intro 12941
mp 12914 12915 12942
+ 305 5
= 12944 233
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 6965 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
mp 243 1196 1196
intro 12955
intro 12956
mp 245 1196 12957
intro 12958
dne 12959
+ 8054 5
= 12961 294
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
imp 7056 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
= 6 233
imp 12972 89
= 2546 294
imp 12974 89
all 12975
imp 12976 89
+ 305 173
= 12978 233
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 12977 12983
imp 12984 89
spec 12969 6 1196
imp 1427 89
imp 12987 1382
imp 1558 12988
spec 215 6 1196
spec 12989 233 12990
mp 3970 12991 1196
mp 12973 12992 1196
mp 12977 1196 12993
+ 238 6
= 12995 173
spec 12980 1 1196
+ 302 173
= 12998 1
s 239
s 12239
= 13001 198
refl 13000
law 13003
subst 13002 239 17 1196 13004
addS 238 5
law 13006
subst 12999 13000 173 13005 13007
mp 12996 12997 13008
intro 13009
mp 12982 12994 13010
intro 13011
mp 12985 12986 13012
intro 13013
mp 12971 1196 13014
intro 13015
+ 305 0
= 13017 233
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
imp 4830 13022
imp 13023 89
spec 12969 0 1196
spec 231 117 1196
mp 4830 1196 13026
* 233 198
+ 13028 0
= 13029 173
spec 13019 198 1196
+ 12678 0
= 13032 1
+ 238 233
= 12520 1
+ 64 1
+ 64 173
= 13036 13037
= 1 294
subst 1492 6 233 1196 1494
refl 233
law 13041
subst 13039 233 6 13040 13042
+ 58 6
refl 13044
law 13045
subst 13038 6 233 13043 13046
subst 13035 12995 173 13008 13047
mulS 233 1
law 13049
add0 13028
law 13051
subst 13033 13028 13034 13050 13052
subst 13033 13034 173 13048 13053
mp 13030 13031 13054
intro 13055
mp 13021 13027 13056
intro 13057
mp 13024 13025 13058
intro 13059
mp 12971 1196 13060
intro 13061
mp 12973 13016 13062
intro 13063
dne 13064
mp 12971 1196 13065
intro 13066
gen 13067
mp 242 12960 13068
intro 13069
dne 13070
intro 13071
mp 245 1196 12411
intro 13073
dne 13074
mp 237 13072 13075
mp 12954 1196 13076
intro 13077
gen 13078
mp 248 1196 13079
intro 13080
dne 13081
intro 13082
gen 13083
mp 12899 12943 13084
gen 13085
mp 251 12887 13086
intro 13087
imp 102 231
spec 180 0 1196
spec 13089 1 13090
mp 102 13091 6947
gen 13092
mp 232 13088 13093
intro 13094
spec 203 1 1196
mp 225 9840 1196
mp 9836 13097 9844
intro 13098
mp 197 13096 13099
intro 13100
gen 13101
mp 227 13095 13102
intro 13103
spec 1949 1 1950
spec 6941 5 13105
spec 2839 1 2840
mp 113 13107 1196
mp 192 13108 1196
mp 191 13106 13109
mp 209 13110 1196
mp 1927 1928 13111
intro 13112
dne 13113
intro 13114
intro 13115
gen 13116
gen 13117
mp 220 13104 13118
intro 13119
mp 197 13096 1196
spec 503 1 1196
+ 294 5
= 13123 1
= 1 138
refl 140
law 13126
subst 13125 140 17 1196 13127
subst 1386 17 140 13128 1388
= 13123 133
+ 51 3763
+ 117 198
+ 132 6
= 1 13133
= 13133 1
+ 132 1232
= 13136 1
+ 51 3565
= 13138 221
spec 5711 1 5712
refl 10521
law 13141
subst 13139 118 3763 13140 13142
spec 10434 1 10435
subst 13137 10521 13131 13143 13144
= 13133 133
refl 13132
law 13147
subst 13146 198 221 7926 13148
subst 13135 10520 13131 13145 13149
subst 13134 13132 13131 13150 13148
+ 6114 1
+ 5459 5
= 13153 1
+ 5459 1
= 13155 10433
spec 1236 117 1237
spec 13156 1 13157
subst 13154 10521 13131 13143 13158
= 13123 13
refl 427
law 13161
subst 13160 233 6114 6340 13162
subst 13124 13152 13131 13159 13163
subst 13124 13131 13132 13151 13164
subst 13130 198 5 8676 13165
subst 13124 140 17 13129 13166
mp 1290 13122 13167
intro 13168
mp 505 1196 13169
intro 13170
gen 13171
mp 201 13121 13172
intro 13173
dne 13174
mp 1293 1196 13175
intro 13176
= 117 118
= 1 6326
refl 1437
law 13180
subst 13179 1437 17 8293 13181
subst 13178 0 1 9844 13182
subst 11276 25 5 1196 13183
mp 37 1196 13184
intro 13185
dne 13186
mp 1293 1196 13187
intro 13188
mp 197 13177 13189
intro 13190
dne 13191
mp 1293 1196 13192
intro 13193
gen 13194
mp 112 1196 13195
intro 13196
dne 13197
intro 13198
intro 13199
gen 13200
gen 13201
mp 216 13120 13202
intro 13203
imp 191 89
= 8 173
imp 13206 89
all 13207
imp 13208 89
imp 13205 13209
all 13210
imp 211 13211
all 13212
imp 102 89
imp 13214 9452
all 13215
ind 211
mp 102 1196 6947
intro 13218
dne 13219
intro 13220
gen 13221
mp 13216 13217 13222
= 25 233
imp 13224 89
all 13225
imp 13226 89
spec 180 1 1196
spec 179 17 13228
imp 9510 806
spec 13230 1 1196
= 295 6
imp 13232 89
all 13233
imp 13234 89
imp 982 13235
spec 180 17 1196
spec 13236 1 13237
mp 126 13238 1196
subst 1946 198 5 8676 13239
mp 1293 1196 13240
intro 13241
mp 771 13231 13242
mp 763 13229 13243
subst 9506 198 5 8676 13244
mp 13227 1196 13245
intro 13246
gen 13247
mp 201 13121 13248
intro 13249
dne 13250
mp 13209 1196 13251
intro 13252
spec 102 6 1196
subst 9435 0 1 9844 13254
mp 13209 1196 13255
intro 13256
mp 197 13253 13257
intro 13258
dne 13259
intro 13260
gen 13261
intro 13262
gen 13263
mp 13213 13223 13264
mp 212 13204 13265
intro 13266
= 198 0
imp 13268 89
= 6 198
imp 13270 89
all 13271
imp 13272 89
imp 13269 13273
imp 203 13274
all 13275
= 0 0
imp 13277 89
= 0 198
imp 13279 89
all 13280
imp 13281 89
imp 13278 13282
ind 203
mp 13277 1196 11037
intro 13285
dne 13286
intro 13287
mp 13283 13284 13288
= 198 198
spec 13271 1 1196
refl 198
law 13292
mp 13290 13291 13293
intro 13294
intro 13295
intro 13296
gen 13297
mp 13276 13289 13298
mp 204 13267 13299
intro 13300
mp 191 13106 1196
spec 115 1 1196
spec 114 5 13303
subst 2874 5 1 1196 2876
mp 7195 13304 13305
mp 209 13302 13306
mp 1927 1928 13307
intro 13308
intro 13309
gen 13310
gen 13311
mp 195 13301 13312
intro 13313
nz 1
law 13315
+ 5 198
= 13317 1435
+ 1 6
= 13319 1886
= 6 0
imp 13320 13321
+ 1 173
= 13323 13
= 173 5
imp 13324 13325
all 13326
spec 46 198 1196
spec 13327 0 13328
spec 13322 5 13329
+ 17 6
= 13331 1
= 1 1437
refl 1435
law 13334
subst 13333 1435 5 1441 13335
subst 7884 5 1435 13336 1196
+ 17 1232
= 13338 1
spec 10381 1 10382
subst 13339 1234 7881 7891 13340
= 13331 25
refl 13317
law 13343
subst 13342 198 221 7926 13344
subst 13332 6799 7881 13341 13345
subst 13332 7881 7 7903 13346
subst 13332 7 1435 13337 13347
mp 13318 13330 13348
mp 13268 13316 13349
mp 89 1196 13350
intro 13351
gen 13352
mp 184 1196 13353
intro 13354
dne 13355
intro 13356
gen 13357
mp 187 13314 13358
intro 13359
spec 9712 1 1196
+ 233 5
= 13362 198
= 1 140
refl 25
law 13365
subst 13364 25 5 1196 13366
subst 2874 5 25 13367 2876
= 13362 1
+ 51 42
s 25
= 1 10368
= 10368 1
+ 42 51
= 10375 1
+ 1 1394
spec 6800 17 6802
+ 1 1432
= 10384 8
refl 13378
law 13380
subst 13379 1432 1394 8288 13381
+ 10371 1
= 13383 5562
spec 22 17 5265
spec 13384 51 13385
subst 13375 13378 13376 13382 13386
subst 13375 13376 13370 13377 13387
s 42
= 1 10375
+ 42 0
s 13391
= 10400 198
add0 42
law 13394
refl 13392
law 13396
subst 13393 13391 42 13395 13397
addS 42 0
law 13399
subst 13375 13392 13389 13398 13400
refl 13374
law 13402
subst 13390 13374 13389 13401 13403
= 10368 198
spec 3764 1 3765
refl 13371
law 13407
subst 13405 25 42 13406 13408
subst 13373 13389 13374 13404 13409
subst 13373 13374 13370 13388 13410
subst 13372 13371 13370 13411 13408
+ 6114 5
= 13413 1
= 10426 221
refl 7893
law 13416
subst 13415 25 42 13406 13417
= 13152 10521
spec 1236 17 1237
spec 13419 1 13420
subst 13414 7893 13370 13418 13421
= 13362 13
refl 174
law 13424
subst 13423 173 1394 8303 13425
subst 13369 7892 13370 13422 13426
subst 13369 13370 13371 13412 13427
subst 13363 25 5 13368 13428
mp 175 13361 13429
intro 13430
mp 9714 1196 13431
intro 13432
gen 13433
mp 112 1196 13434
intro 13435
dne 13436
intro 13437
gen 13438
gen 13439
mp 181 13360 13440
intro 13441
spec 135 1 1196
+ 118 5
= 13444 18
= 6037 118
= 3565 117
imp 13446 13447
= 3426 8
= 3425 5
imp 13449 13450
all 13451
spec 40 118 1196
spec 13452 17 13453
spec 13448 5 13454
+ 3565 17
= 13456 1
+ 1 10371
+ 138 5
= 1 13459
= 13459 1
+ 10376 5
= 13462 1
+ 5 3763
spec 32 117 5580
+ 17 3565
= 13466 25
refl 5562
law 13468
subst 13467 118 3763 13140 13469
spec 10392 1 10393
subst 13463 5562 13464 13470 13471
subst 13463 13464 13458 13465 13472
= 13459 13
refl 164
law 13475
subst 13474 140 10371 10416 13476
subst 13461 13383 13458 13473 13477
subst 13460 164 13458 13478 13476
+ 3763 5
+ 5 132
+ 13481 17
= 13482 1
+ 1 140
+ 5 138
= 13485 8
refl 13484
law 13487
subst 13486 140 10371 10416 13488
+ 13481 1
= 13490 5732
spec 22 117 5265
spec 13491 5 13492
subst 13483 13484 13458 13489 13493
= 13456 42
refl 13444
law 13496
subst 13495 118 3763 13140 13497
subst 13457 13480 13458 13494 13498
subst 13457 13458 164 13479 13499
subst 13457 164 18 1196 13500
mp 13445 13455 13501
mp 119 13443 13502
intro 13503
mp 137 1196 13504
intro 13505
gen 13506
mp 167 1196 13507
intro 13508
dne 13509
intro 13510
gen 13511
gen 13512
gen 13513
mp 172 13442 13514
intro 13515
= 11532 151
imp 13517 89
all 13518
imp 13519 89
= 11544 11388
imp 13521 89
all 13522
imp 13523 89
+ 5946 5818
+ 11388 13525
= 13526 151
spec 13522 13525 1196
+ 5970 64
+ 11406 13529
= 13530 6463
= 1 5105
refl 898
law 13533
subst 13532 898 132 1196 13534
subst 4631 132 898 13535 4633
* 5105 5
+ 5970 13537
+ 11406 13538
* 5105 1
= 13539 13540
= 1 3565
refl 118
law 13543
subst 13542 118 17 1196 13544
subst 1386 17 118 13545 1388
= 13539 1
+ 5946 6085
+ 5146 13548
+ 64 13549
* 898 118
* 5105 3565
= 1 13552
= 13552 1
+ 5 296
* 13555 3763
+ 17 398
* 13557 13481
= 13558 1
+ 64 5946
+ 5146 6085
+ 13560 13561
+ 1462 5970
* 132 398
+ 5165 13564
+ 13563 13565
= 13566 1
+ 5946 13561
+ 64 13568
+ 5970 13565
+ 1462 13570
= 13571 5988
+ 5970 5192
+ 5165 7334
= 13573 13574
spec 8347 5146 8348
spec 13575 6085 13576
refl 13569
law 13578
subst 13572 13568 13549 13577 13579
+ 13563 1
+ 1462 7334
= 13581 13582
spec 6105 5946 6106
spec 13583 13561 13584
subst 13567 13569 13550 13580 13585
* 5 3763
* 296 3763
+ 13587 13588
* 17 13481
* 398 13481
+ 13590 13591
= 13592 1
+ 13560 13588
+ 13563 13591
= 13595 13581
= 13591 1
+ 5475 11388
+ 5791 11406
= 13599 1
+ 5146 11388
+ 5165 11406
= 13602 5192
spec 5798 117 5799
refl 13601
law 13605
subst 13603 11388 6085 13604 13606
+ 1 11406
= 13599 13608
refl 13598
law 13610
subst 13609 5475 5146 5800 13611
subst 13600 13601 13561 13607 13612
* 398 8
+ 5791 5797
= 13614 13615
* 456 8
* 456 5
+ 13618 8491
= 13617 13619
all 13620
spec 74 296 1196
spec 13621 1 13622
spec 13616 117 13623
subst 13597 13598 13561 13613 13624
refl 13594
law 13626
subst 13596 13588 13561 13625 13627
+ 1 13591
= 13592 13629
= 13590 1
+ 59 5946
+ 69 5970
= 13633 8170
refl 13632
law 13635
subst 13634 59 64 1406 13636
spec 5333 1 5334
spec 72 117 13638
subst 13631 13632 13560 13637 13639
refl 13589
law 13641
subst 13630 13587 13560 13640 13642
subst 13593 13594 13562 13628 13643
* 13557 1
+ 70 5797
= 13645 13646
* 140 1
+ 648 59
= 13648 13649
all 13650
spec 80 5 1196
spec 13651 296 13652
spec 13647 3763 13653
subst 13559 13589 13562 13644 13654
subst 13559 13562 13550 13586 13655
* 13555 118
* 13557 3565
= 13658 13645
refl 13657
law 13660
subst 13659 118 3763 13140 13661
* 1 3565
= 13552 13663
spec 5421 5 5422
refl 13551
law 13666
subst 13664 898 13555 13665 13667
subst 13554 13657 13556 13662 13668
subst 13554 13556 13550 13656 13669
subst 13553 13551 13550 13670 13667
+ 5146 5946
+ 64 13672
+ 6085 13673
+ 5165 5970
+ 1462 13675
+ 13564 13676
= 13677 1
+ 6085 13672
+ 64 13679
+ 13564 13675
+ 1462 13681
= 13682 5988
= 13681 1
+ 6085 5946
+ 5146 13685
+ 13564 5970
+ 5165 13687
= 13688 5192
+ 13564 1
+ 1 13564
= 13690 13691
spec 15 6085 1196
spec 13692 5946 13693
refl 13686
law 13695
subst 13689 13685 13548 13694 13696
+ 13564 5192
+ 5165 13690
= 13698 13699
* 296 456
+ 13701 8
+ 13701 1
+ 5 13703
= 13702 13704
all 13705
spec 34 6085 1196
spec 13706 5146 13707
spec 13700 5946 13708
subst 13684 13686 13549 13697 13709
refl 13680
law 13711
subst 13683 13679 13549 13710 13712
+ 13564 5988
+ 1462 13690
= 13714 13715
spec 13706 64 13707
spec 13716 13672 13717
subst 13678 13680 13550 13713 13718
* 898 1
+ 5946 13720
+ 6085 13721
+ 13564 13538
= 13723 13690
= 13538 1
+ 64 5146
+ 5946 13726
+ 1462 5165
+ 5970 13728
= 13729 1
+ 5946 5146
+ 64 13731
+ 5970 5165
+ 1462 13733
= 13734 5988
spec 8171 5146 8172
refl 13732
law 13737
subst 13735 13731 13672 13736 13738
+ 5970 5988
= 13740 13582
spec 8347 64 8348
spec 13741 5146 13742
subst 13730 13732 13673 13739 13743
= 13538 7334
= 13537 1
* 13555 1
* 13557 5
= 13748 1
+ 59 5475
+ 69 5791
= 13751 1
+ 64 5475
+ 1462 5791
= 13754 5988
refl 13753
law 13756
subst 13755 5475 5146 5800 13757
= 13751 5804
refl 13750
law 13760
subst 13759 59 64 1406 13761
subst 13752 13753 13726 13758 13762
spec 13647 1 13653
subst 13749 13750 13726 13763 13764
= 13537 64
refl 13720
law 13767
subst 13766 898 13555 13665 13768
subst 13746 13747 13726 13765 13769
refl 13721
law 13771
subst 13745 13720 13726 13770 13772
subst 13725 13727 13673 13744 13773
refl 13722
law 13775
subst 13724 13721 13673 13774 13776
+ 1 13538
= 13539 13778
+ 11388 13721
refl 13780
law 13781
subst 13779 11388 6085 13604 13782
subst 13547 13722 13674 13777 13783
subst 13547 13674 13550 13719 13784
subst 13547 13550 13551 13671 13785
subst 13541 118 17 13546 13786
subst 13531 898 132 13536 13787
mp 13527 13528 13788
intro 13789
mp 13524 1196 13790
intro 13791
gen 13792
mp 121 1196 13793
intro 13794
dne 13795
mp 13520 1196 13796
intro 13797
gen 13798
mp 136 1196 13799
intro 13800
dne 13801
intro 13802
intro 13803
gen 13804
gen 13805
gen 13806
gen 13807
mp 163 13516 13808
intro 13809
+ 10354 1
= 13811 138
imp 13812 89
all 13813
imp 13814 89
+ 670 1
= 13816 10354
imp 13817 89
all 13818
imp 13819 89
+ 10354 8
= 13821 138
spec 13818 8 1196
+ 670 18
= 13824 3763
+ 5105 1
= 13824 13826
= 13824 1
+ 5 10461
+ 1 13829
+ 898 118
+ 5105 3565
= 1 13832
= 13832 1
+ 13555 3763
+ 13557 13481
= 13836 1
+ 1 10461
+ 5 13838
spec 32 10461 5580
+ 296 3763
+ 5 13841
+ 398 13481
+ 17 13843
= 13844 25
= 13843 1
+ 1 10354
+ 5 670
= 13848 8
spec 5421 117 5422
refl 13847
law 13851
subst 13849 10354 10461 13850 13852
+ 398 8
+ 5 3487
= 13854 13855
+ 456 8
+ 5 3502
= 13857 13858
all 13859
spec 34 296 1196
spec 13860 1 13861
spec 13856 117 13862
subst 13846 13847 13838 13853 13863
refl 13842
law 13865
subst 13845 13841 13838 13864 13866
+ 13557 1
+ 17 3487
= 13868 13869
spec 5222 296 5223
spec 13870 3763 13871
subst 13837 13842 13839 13867 13872
subst 13837 13839 13830 13840 13873
+ 13555 118
+ 13557 3565
= 13876 13868
refl 13875
law 13878
subst 13877 118 3763 13140 13879
+ 1 3565
= 13832 13881
refl 13831
law 13883
subst 13882 898 13555 13665 13884
subst 13834 13875 13835 13880 13885
subst 13834 13835 13830 13874 13886
subst 13833 13831 13830 13887 13884
+ 10461 13
+ 132 398
+ 13890 5275
= 13891 1
+ 1 13555
+ 117 13893
+ 5 13557
+ 132 13895
= 13896 1
+ 117 13555
+ 1 13898
+ 132 13557
+ 5 13900
= 13901 8
+ 132 25
= 13903 10391
spec 5723 5 5724
spec 13904 296 13905
refl 13899
law 13907
subst 13902 13898 13829 13906 13908
spec 5733 13555 5734
subst 13897 13899 13830 13909 13910
+ 296 13
+ 117 13912
+ 398 5275
+ 132 13914
= 13915 133
= 13914 1
+ 1 898
+ 5 5105
= 13919 8
refl 13918
law 13921
subst 13920 898 13555 13665 13922
spec 13856 5 13862
subst 13917 13918 13893 13923 13924
refl 13913
law 13926
subst 13916 13912 13893 13925 13927
+ 13890 1
+ 132 3487
= 13929 13930
+ 898 1
= 13932 5720
all 13933
spec 23 117 1196
spec 13934 296 13935
spec 13931 13 13936
subst 13892 13913 13894 13928 13937
subst 13892 13894 13830 13911 13938
+ 10461 8
+ 13890 18
= 13941 13929
refl 13940
law 13943
subst 13942 8 13 5522 13944
+ 1 18
= 13824 13946
refl 13821
law 13948
subst 13947 10354 10461 13850 13949
subst 13828 13940 13889 13945 13950
subst 13828 13889 13830 13939 13951
subst 13828 13830 13831 13888 13952
subst 13827 118 17 13546 13953
subst 13825 898 132 13536 13954
mp 13822 13823 13955
intro 13956
mp 13820 1196 13957
intro 13958
gen 13959
mp 121 1196 13960
intro 13961
dne 13962
mp 13815 1196 13963
intro 13964
gen 13965
mp 136 1196 13966
intro 13967
dne 13968
intro 13969
intro 13970
gen 13971
gen 13972
gen 13973
gen 13974
mp 150 13810 13975
intro 13976
= 5731 17
spec 11124 8 1196
+ 296 18
= 13980 1
= 13980 13
= 1 3425
subst 13983 3565 117 1196 3572
subst 1374 117 3565 13984 1376
+ 1 13481
+ 3425 5
= 1 13987
= 13987 1
+ 3760 5
= 13990 1
+ 5 5269
spec 32 132 5580
+ 17 898
= 13994 25
spec 5487 1 5488
refl 5732
law 13997
subst 13995 133 5269 13996 13998
+ 3760 1
+ 17 3475
= 14000 14001
spec 5222 132 5223
spec 14002 1 14003
subst 13991 5732 13992 13999 14004
subst 13991 13992 13986 13993 14005
= 13987 13
spec 5487 5 5488
refl 6037
law 14009
subst 14007 3565 13481 14008 14010
subst 13989 13490 13986 14006 14011
subst 13988 6037 13986 14012 14010
+ 132 13
+ 296 5275
= 14015 1
+ 5 3425
= 14017 8
refl 13881
law 14019
subst 14018 3565 13481 14008 14020
all 13856
spec 34 132 1196
spec 14022 1 14023
spec 5722 5 14024
subst 14016 13881 13986 14021 14025
= 13980 3475
refl 5731
law 14028
subst 14027 8 13 5522 14029
subst 13981 14014 13986 14026 14030
subst 13981 13986 6037 14013 14031
subst 13982 3565 117 13985 14032
subst 13981 118 17 13546 14033
mp 13978 13979 14034
intro 14035
mp 11126 1196 14036
intro 14037
gen 14038
mp 121 1196 14039
intro 14040
dne 14041
mp 4773 1196 14042
intro 14043
gen 14044
mp 121 1196 14045
intro 14046
dne 14047
intro 14048
intro 14049
gen 14050
gen 14051
gen 14052
mp 131 13977 14053
intro 14054
= 1435 1
spec 111 0 1196
= 1437 1
subst 14058 5 1 1196 1441
mp 14056 14057 14059
intro 14060
intro 14061
gen 14062
gen 14063
mp 116 14055 14064
intro 14065
= 1904 198
spec 105 51 1196
= 1 6
subst 14069 198 221 7926 13293
subst 7912 221 198 14070 7910
mp 14067 14068 14071
intro 14072
gen 14073
mp 108 14066 14074
intro 14075
spec 100 1 1196
spec 3 1 1196
mp 3 14077 14078
intro 14079
gen 14080
mp 103 14076 14081
intro 14082
= 1886 1
spec 95 0 1196
mp 14084 14085 7916
intro 14086
gen 14087
mp 98 14083 14088
intro 14089
spec 90 51 1196
mp 53 14091 1466
intro 14092
gen 14093
mp 93 14090 14094
intro 14095
* 69 198
* 5 198
* 17 14098
= 14097 14099
imp 84 14100
all 14101
* 59 0
* 1 0
* 5 14104
= 14103 14105
ind 84
* 69 0
= 14108 1
* 5 0
= 11052 70
= 1 14110
mul0 1
law 14113
refl 14104
law 14115
subst 14112 14104 0 14114 14116
refl 14110
law 14118
subst 14111 0 14104 14117 14119
= 1 11052
mul0 5
law 14122
subst 14121 14110 0 14123 14119
subst 9836 14110 14105 14120 14124
mul0 59
law 14126
subst 14109 0 14105 14125 14127
mp 14106 14107 14128
* 791 6
= 14130 1
+ 82 69
* 791 5
+ 14133 791
= 14134 1
+ 83 69
+ 8599 791
= 14137 1
+ 59 5
* 17 14139
+ 69 17
* 117 14141
= 14142 648
* 17 6
= 1 14144
mulS 5 1
law 14146
refl 14098
law 14148
subst 14145 14098 14139 14147 14149
refl 14140
law 14151
subst 14143 14139 14098 14150 14152
= 1 14142
+ 69 1
* 117 14155
+ 8599 648
= 14156 14157
spec 6173 59 6174
spec 14158 5 14159
subst 14154 14140 14136 14160 14152
subst 14138 14140 14099 14153 14161
= 14134 7686
refl 14132
law 14164
subst 14163 82 83 1196 14165
subst 14135 14136 14099 14162 14166
mulS 69 1
law 14168
subst 14131 14132 14099 14167 14169
intro 14170
gen 14171
mp 14102 14129 14172
gen 14173
gen 14174
mp 87 14096 14175
intro 14176
+ 117 17
* 14178 5
= 14179 1
* 1 18
* 5 14178
= 14182 1
+ 1403 64
+ 5946 1462
= 14185 1
+ 70 64
+ 153 1462
= 14188 11003
spec 66 1 1196
spec 65 5 14190
refl 14187
law 14192
subst 14189 64 59 14191 14193
= 14185 1464
spec 65 17 14190
refl 14184
law 14197
subst 14195 1403 70 14196 14198
subst 14186 14187 77 14194 14199
spec 10578 5 10579
subst 14183 14184 77 14200 14201
* 14178 1
* 1 14178
= 14203 14204
spec 66 18 1196
spec 14205 1 14206
subst 14180 14181 77 14202 14207
gen 14208
gen 14209
gen 14210
mp 81 14177 14211
intro 14212
* 17 13317
* 17 198
+ 69 14215
= 14214 14216
imp 72 14217
all 14218
* 5 1886
+ 59 14110
= 14220 14221
ind 72
* 17 1435
= 14224 1
= 69 1
+ 59 0
+ 69 0
= 14228 14155
refl 14227
law 14230
subst 14229 0 14110 14124 14231
= 1 14228
add0 59
law 14234
subst 14233 14227 59 14235 14231
subst 14226 14227 14221 14232 14236
= 14224 70
refl 14220
law 14239
subst 14238 1886 1 7916 14240
subst 14225 59 14221 14237 14241
mp 14222 14223 14242
* 117 13331
= 14244 1
* 17 9
s 18
* 117 14247
= 14248 1
+ 68 17
* 117 18
+ 14251 117
= 14252 1
+ 71 17
+ 791 153
+ 14255 117
= 14256 1
+ 70 17
+ 69 14258
+ 153 117
+ 791 14260
+ 791 1
= 14261 14262
* 117 6
= 1 14264
mulS 17 1
law 14266
refl 14215
law 14268
subst 14265 14215 14258 14267 14269
refl 14259
law 14271
subst 14263 14258 14215 14270 14272
+ 14255 1
+ 791 11003
= 14274 14275
+ 5941 5
+ 14277 1
+ 5941 8
= 14278 14279
all 14280
spec 23 69 1196
spec 14281 70 14282
spec 14276 17 14283
subst 14257 14259 14216 14273 14284
= 14252 3763
refl 14250
law 14287
subst 14286 68 71 1196 14288
subst 14253 14254 14216 14285 14289
mulS 17 8
law 14291
subst 14249 14250 14216 14290 14292
= 14244 648
addS 5 1
law 14295
refl 14214
law 14297
subst 14294 13317 9 14296 14298
subst 14245 14246 14216 14293 14299
intro 14300
gen 14301
mp 14219 14243 14302
gen 14303
gen 14304
mp 75 14213 14305
intro 14306
= 14098 12802
imp 65 14308
all 14309
= 14104 48
ind 65
= 14110 1
* 0 5
= 1 14314
spec 49 1 1196
refl 48
law 14317
subst 14315 48 0 14316 14318
subst 14313 0 48 14319 14114
mp 14311 14312 14320
= 14144 1
= 14141 1
+ 64 5
= 1 2855
spec 62 1 1196
spec 61 5 14326
refl 12802
law 14328
subst 14325 12802 14324 14327 14329
= 14141 42
refl 14139
law 14332
subst 14331 59 64 1196 14333
subst 14323 14324 12802 14330 14334
subst 14322 14139 12802 14335 14147
intro 14336
gen 14337
mp 14310 14321 14338
gen 14339
mp 67 14307 14340
intro 14341
* 6 198
+ 14098 198
= 14343 14344
imp 61 14345
all 14346
+ 14104 0
= 12925 14348
ind 61
= 12929 1
+ 14110 0
= 1 14352
add0 14104
law 14354
refl 14348
law 14356
subst 14353 14348 14104 14355 14357
subst 9836 14104 14348 14358 14117
subst 14351 0 14348 14359 12933
mp 14349 14350 14360
* 173 6
= 14362 1
+ 404 173
= 14364 1
+ 60 6
+ 69 5
+ 14367 173
= 14368 1
+ 60 5
s 14370
+ 14367 17
s 14372
= 14373 1
+ 14139 1
s 14375
+ 14141 5
s 14377
= 14378 1
+ 14139 198
+ 14141 6
= 14381 13319
refl 14380
law 14383
subst 14382 14139 14098 14150 14384
= 1 14381
addS 14139 1
law 14387
subst 14386 14380 14376 14388 14384
subst 14379 14380 14344 14385 14389
= 14373 198
+ 14367 1
+ 14155 5
= 14392 14393
+ 881 1
+ 14262 5
= 14395 14396
all 14397
spec 29 59 1196
spec 14398 1 14399
spec 14394 5 14400
refl 14371
law 14402
subst 14391 14370 14375 14401 14403
subst 14374 14376 14344 14390 14404
addS 60 5
law 14406
subst 14369 14371 14344 14405 14407
= 14364 13323
subst 14409 58 60 1196 13046
subst 14365 14366 14344 14408 14410
mulS 6 1
law 14412
subst 14363 13044 14344 14411 14413
intro 14414
gen 14415
mp 14347 14361 14416
gen 14417
mp 63 14342 14418
intro 14419
* 51 198
= 14421 198
imp 56 14422
all 14423
* 51 0
= 14425 0
ind 56
mul0 51
law 14428
mp 14426 14427 14429
= 1489 1
+ 55 51
+ 383 51
= 14433 1
+ 55 0
s 14435
+ 383 0
s 14437
= 14438 1
s 55
= 384 198
refl 14440
law 14442
subst 14441 55 1 1196 14443
= 14438 198
add0 55
law 14446
refl 14436
law 14448
subst 14445 14435 55 14447 14449
subst 14439 14440 198 14444 14450
addS 55 0
law 14452
subst 14434 14436 198 14451 14453
mulS 51 1
law 14455
subst 14431 14432 198 14454 14456
intro 14457
gen 14458
mp 14424 14430 14459
mp 57 14420 14460
intro 14461
= 1461 1
+ 14104 1
+ 14110 5
= 14465 1
= 14465 13
refl 14464
law 14468
subst 14467 14104 0 14114 14469
subst 14466 2 1 14078 14470
mulS 1 0
law 14472
subst 14463 14464 1 14471 14473
gen 14474
mp 54 14462 14475
intro 14476
* 0 198
= 14478 0
imp 49 14479
all 14480
* 0 0
= 14482 0
ind 49
mul0 0
law 14485
mp 14483 14484 14486
* 0 6
= 14488 1
+ 48 0
+ 14314 0
= 14491 1
add0 48
law 14493
subst 14492 48 0 1196 14494
mulS 0 1
law 14496
subst 14489 14490 0 14495 14497
intro 14498
gen 14499
mp 14481 14487 14500
mp 50 14477 14501
intro 14502
= 118 25
imp 14504 10882
= 133 8
= 132 5
imp 14506 14507
all 14508
spec 40 17 1196
spec 14509 5 14510
spec 14505 1 14511
= 140 1
= 10371 1
spec 14 5 7909
subst 14514 13 8 14515 1196
subst 14513 42 8 14516 13406
mp 36 14512 14517
intro 14518
gen 14519
gen 14520
gen 14521
mp 47 14503 14522
intro 14523
+ 17 198
= 14525 13317
imp 14526 37
imp 38 14527
all 14528
= 1435 1886
imp 14530 109
ind 38
subst 14058 1886 1 7916 1196
subst 2836 1435 1 14533 13336
intro 14534
mp 14531 14532 14535
= 13371 9
inj 25 8
law 14538
= 10367 1
subst 14540 13317 9 14296 1196
= 1 10367
addS 17 1
law 14543
refl 14525
law 14545
subst 14542 14525 13371 14544 14546
subst 13373 14525 9 14541 14547
mp 14537 14539 14548
mp 36 1196 14549
intro 14550
intro 14551
gen 14552
mp 14529 14536 14553
gen 14554
gen 14555
mp 41 14524 14556
intro 14557
+ 117 18
= 14559 1
+ 14178 5
= 14561 1
+ 5275 1
+ 17 117
+ 14564 1
= 14565 6015
spec 5222 17 5223
spec 14566 1 14567
= 14561 13
spec 3764 5 3765
refl 19
law 14571
subst 14569 18 5275 14570 14572
subst 14562 14563 31 14568 14573
= 1 14561
+ 14178 1
= 14576 6014
spec 6039 5 6040
spec 14577 1 14578
subst 14575 19 20 14579 14572
subst 14560 19 31 14574 14580
gen 14581
gen 14582
gen 14583
mp 35 14558 14584
intro 14585
+ 17 13
+ 140 17
= 1 14588
spec 6039 1 6040
spec 5221 5 14590
refl 26
law 14592
subst 14589 26 14587 14591 14593
= 14559 118
refl 20
law 14596
subst 14595 8 13 5522 14597
subst 14560 14587 26 14594 14598
subst 14562 20 26 14599 14579
gen 14600
gen 14601
gen 14602
mp 30 14586 14603
intro 14604
+ 18 198
+ 17 13317
= 14606 14607
imp 21 14608
all 14609
+ 8 0
+ 5 1886
= 14611 14612
ind 21
+ 18 0
= 14615 1
= 18 25
= 1 1435
refl 1886
law 14619
subst 14618 1886 1 7916 14620
refl 8
law 14622
subst 14617 1 1886 14621 14623
add0 8
law 14625
subst 14616 8 14612 14624 14626
mp 14613 14614 14627
+ 14178 6
= 14629 1
s 19
s 14561
= 14632 1
s 20
s 14559
= 14635 1
+ 17 9
+ 117 14247
= 14638 118
= 1 13331
subst 14640 13317 9 14296 13344
refl 14637
law 14642
subst 14639 9 13317 14641 14643
= 1 14638
addS 17 8
law 14646
subst 14645 14637 14634 14647 14643
subst 14636 14637 14607 14644 14648
= 14632 198
refl 14631
law 14651
subst 14650 19 20 1196 14652
subst 14633 14634 14607 14649 14653
addS 18 1
law 14655
subst 14630 14631 14607 14654 14656
intro 14657
gen 14658
mp 14610 14628 14659
gen 14660
gen 14661
mp 24 14605 14662
intro 14663
= 13317 7876
imp 14 14665
all 14666
= 1886 2
ind 14
+ 0 5
= 1 14670
refl 2
law 14672
subst 14671 2 1 14078 14673
subst 14056 1 2 14674 7916
mp 14668 14669 14675
= 14247 1
s 13
= 1 7879
spec 11 1 1196
spec 10 5 14680
subst 14679 7876 14678 14681 7928
= 14247 198
refl 9
law 14684
subst 14683 8 13 1196 14685
subst 14677 14678 7876 14682 14686
subst 13332 9 7876 14687 14296
intro 14688
gen 14689
mp 14667 14676 14690
gen 14691
mp 16 14664 14692
intro 14693
+ 6 198
s 13317
= 14695 14696
imp 10 14697
all 14698
+ 198 0
= 14700 7913
ind 10
+ 6 0
= 14703 1
subst 13270 1 1886 14621 13293
add0 198
law 14706
subst 14704 198 7913 14705 14707
mp 14701 14702 14708
+ 173 6
= 14710 1
s 7
s 7882
= 14713 1
s 9
s 14247
= 14716 198
refl 14715
law 14718
subst 14717 9 13317 14641 14719
= 14713 198
refl 14712
law 14722
subst 14721 7 9 1196 14723
subst 14714 14715 14696 14720 14724
addS 6 1
law 14726
subst 14711 14712 14696 14725 14727
intro 14728
gen 14729
mp 14699 14709 14730
gen 14731
mp 12 14694 14732
intro 14733
+ 0 198
= 14735 198
imp 3 14736
all 14737
+ 0 0
= 14739 0
ind 3
add0 0
law 14742
mp 14740 14741 14743
+ 0 6
= 14745 1
s 2
s 14670
= 14748 198
refl 14747
law 14750
subst 14749 2 1 1196 14751
addS 0 1
law 14753
subst 14746 14747 198 14752 14754
intro 14755
gen 14756
mp 14738 14744 14757
mp 4 14734 14758"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) :=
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
