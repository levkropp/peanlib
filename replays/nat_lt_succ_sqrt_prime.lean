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
* 0 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
z
s 21
s 22
+ 23 2
v n1
* 22 25
s 26
= 24 27
imp 28 6
all 29
imp 30 6
* 2 27
+ 32 22
= 0 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
+ 12 2
= 41 23
imp 42 6
all 43
imp 44 6
s 25
+ 46 2
* 12 4
s 48
= 47 49
imp 50 6
all 51
imp 52 6
v n4
* 2 49
+ 55 25
= 54 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 53 61
imp 62 6
v n6
s 64
* 25 65
s 66
+ 67 2
s 12
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 54 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 63 84
imp 45 85
all 86
all 87
s 23
* 89 25
s 90
= 11 91
imp 92 6
all 93
imp 94 6
* 2 91
+ 96 4
= 0 97
imp 98 6
all 99
imp 100 6
imp 101 6
imp 95 102
imp 103 6
imp 104 6
imp 88 105
imp 106 6
imp 107 6
imp 40 108
imp 109 6
imp 110 6
all 111
imp 112 6
imp 113 6
all 114
imp 115 6
= 11 25
imp 117 6
all 118
imp 119 6
imp 116 120
imp 20 121
all 122
all 123
all 124"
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
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 225
s 1020
+ 1021 1
= 1022 368
imp 1023 89
all 1024
imp 1025 89
+ 373 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 292 1034
imp 361 1035
all 1036
all 1037
imp 357 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 357 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 341 5
s 1059
= 386 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 357 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
= 169 341
imp 1087 89
all 1088
imp 1089 89
imp 1090 1035
all 1091
all 1092
* 112 112
s 1094
+ 1095 1
s 341
* 1097 5
s 1098
= 1096 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 1094
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1093 1113
imp 1114 89
imp 1115 89
imp 357 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
all 1124
= 224 5
imp 1126 89
all 1127
imp 1128 89
* 6 6
= 1 5
* 5 444
s 1132
+ 1133 1
= 1134 368
imp 1135 89
all 1136
imp 1137 89
+ 373 1132
= 127 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 292 1146
imp 1090 1147
all 1148
all 1149
* 223 223
s 1151
+ 1152 1
= 1153 1099
imp 1154 89
all 1155
imp 1156 89
+ 1104 1151
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1157 1163
imp 1164 89
imp 1165 89
imp 1150 1166
imp 1167 89
imp 1168 89
imp 357 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
= 386 1099
imp 1178 89
all 1179
imp 1180 89
+ 1104 112
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1181 1187
imp 1188 89
imp 1189 89
imp 1150 1190
imp 1191 89
imp 1192 89
imp 357 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
s 449
* 5 1202
s 1203
+ 1204 1
= 1205 368
imp 1206 89
all 1207
imp 1208 89
+ 373 1203
= 127 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1209 1215
imp 1216 89
imp 292 1217
imp 1090 1218
all 1219
all 1220
= 224 1099
imp 1222 89
all 1223
imp 1224 89
+ 1104 127
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 1221 1234
imp 1235 89
imp 1236 89
imp 357 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1221 1190
imp 1246 89
imp 1247 89
imp 357 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 104
imp 1245 1257
s 501
* 5 1259
s 1260
+ 1261 1
= 1262 368
imp 1263 89
all 1264
imp 1265 89
+ 373 1260
= 127 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1266 1272
imp 1273 89
imp 292 1274
imp 1090 1275
all 1276
all 1277
imp 1278 1234
imp 1279 89
imp 1280 89
imp 357 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1278 1190
imp 1290 89
imp 1291 89
imp 357 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 104
imp 1289 1301
all 1302
s 939
* 5 1304
s 1305
+ 1306 1
= 1307 368
imp 1308 89
all 1309
imp 1310 89
+ 373 1305
= 127 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1311 1317
imp 1318 89
imp 292 1319
imp 500 1320
all 1321
all 1322
imp 1323 572
imp 1324 89
imp 1325 89
imp 357 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1323 536
imp 1335 89
imp 1336 89
imp 357 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 104
imp 1334 1346
all 1347
all 1348
hyp
spec 588 6 1350
spec 1349 341 1351
spec 1303 1 1352
spec 1258 1130 1353
mp 1201 1354 1350
spec 1124 6 1350
mp 1177 1355 1356
refl 1
law 1358
subst 1131 1 1130 1357 1359
* 17 17
+ 1361 1
= 1362 112
imp 1363 89
all 1364
imp 1365 89
* 168 168
= 386 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1366 1372
mp 1371 1350 1350
intro 1374
intro 1375
mp 1373 1350 1376
intro 1377
dne 1378
subst 1129 1130 1 1360 1379
intro 1380
intro 1381
gen 1382
gen 1383
gen 1384
intro 1385
imp 1055 382
all 1387
all 1388
imp 1389 1074
imp 1390 89
imp 1391 89
imp 357 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1090 382
all 1401
all 1402
* 112 127
s 1404
+ 1405 1
= 1406 1099
imp 1407 89
all 1408
imp 1409 89
+ 1104 1404
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
imp 1418 89
imp 1403 1419
imp 1420 89
imp 1421 89
imp 357 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1400 1430
spec 1018 1 1350
spec 1017 51 1432
spec 1431 1 1433
spec 1085 1 1350
mp 1085 1434 1435
gen 1436
mp 1125 1386 1437
intro 1438
spec 56 1 1350
= 1406 1060
imp 1441 89
all 1442
imp 1443 89
+ 1065 1404
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1389 1453
imp 1454 89
imp 1455 89
imp 357 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 410 1464
spec 1017 0 1432
spec 1465 51 1466
spec 1050 1 1350
mp 1050 1467 1468
subst 1400 55 1 1440 1469
gen 1470
mp 1086 1439 1471
intro 1472
= 51 350
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 348 1478
imp 1479 89
= 51 285
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 283 1485
imp 1486 89
* 5 127
s 1488
+ 1489 1
= 1490 368
imp 1491 89
all 1492
imp 1493 89
+ 373 1488
= 51 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1494 1500
imp 1501 89
imp 1487 1502
imp 361 1503
all 1504
all 1505
imp 1480 89
imp 1506 1507
imp 1508 89
imp 1509 89
imp 1480 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
spec 1048 51 1350
* 51 51
s 1517
= 342 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 51
= 51 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
* 168 51
s 1532
= 7 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 5
= 51 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
* 5 112
s 1547
+ 1548 1
* 366 51
s 1550
= 1549 1551
imp 1552 89
all 1553
imp 1554 89
* 1 1551
+ 1556 1547
= 51 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1555 1562
imp 1563 89
imp 1546 1564
imp 361 1565
all 1566
all 1567
imp 1531 89
imp 1568 1569
imp 1570 89
imp 1571 89
imp 1531 1572
imp 1573 89
spec 1513 51 1350
+ 341 0
= 1576 1518
spec 1520 0 1350
= 1576 1
+ 51 51
= 1 1518
= 1518 1
= 1 1580
= 1580 1
+ 51 0
s 1585
= 1586 193
add0 51
law 1588
refl 1586
law 1590
subst 1587 1585 51 1589 1591
addS 51 0
law 1593
subst 1584 1586 341 1592 1594
refl 1580
law 1596
subst 1583 1580 341 1595 1597
= 1518 193
spec 56 51 1350
refl 1518
law 1601
subst 1599 1517 51 1600 1602
subst 1582 341 1580 1598 1603
subst 1581 1518 1580 1604 1602
+ 1580 0
add0 1580
law 1607
+ 1 0
= 1576 1609
refl 1576
law 1611
subst 1610 341 1580 1598 1612
subst 1579 1606 1580 1608 1613
subst 1579 1580 1518 1605 1614
mp 1577 1578 1615
intro 1616
mp 1522 1350 1617
* 0 1518
+ 1619 51
= 51 1620
spec 1526 0 1350
= 1 1620
= 1620 1
+ 0 51
spec 3 51 1350
+ 1 51
= 1620 1627
= 1619 1
* 0 1580
spec 49 1580 1350
= 1619 48
refl 1619
law 1633
subst 1632 1518 1580 1604 1634
subst 1629 1630 0 1631 1635
refl 1620
law 1637
subst 1628 1619 0 1636 1638
subst 1624 1625 51 1626 1639
subst 1623 1620 51 1640 1638
mp 1621 1622 1641
intro 1642
mp 1528 1618 1643
intro 1644
mp 1531 1350 1645
= 169 17
imp 1647 89
all 1648
imp 1649 89
spec 181 5 1350
= 2 17
imp 1652 89
all 1653
imp 1654 89
= 386 0
imp 1656 89
all 1657
imp 1658 89
= 386 5
imp 1660 89
all 1661
imp 1662 89
imp 97 1663
imp 1659 1664
= 224 17
imp 1666 89
all 1667
imp 1668 89
imp 108 1129
imp 1669 1670
all 1671
spec 125 6 1350
spec 1672 0 1673
spec 1665 5 1674
mp 361 1675 1350
spec 97 5 1350
mp 1655 1676 1677
mp 1650 1651 1678
intro 1679
dne 1680
intro 1681
intro 1682
gen 1683
gen 1684
mp 1568 1350 1685
mp 1531 1686 1645
intro 1687
mp 1571 1646 1688
intro 1689
mp 1574 1575 1690
intro 1691
mp 1515 1516 1692
intro 1693
gen 1694
mp 1051 1473 1695
intro 1696
= 169 1202
imp 1698 89
all 1699
imp 1700 89
imp 1701 517
all 1702
all 1703
* 127 362
s 1705
+ 1706 1
s 226
* 1708 5
s 1709
= 1707 1710
imp 1711 89
all 1712
imp 1713 89
* 1 1710
+ 1715 1705
= 17 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1714 1721
imp 1722 89
imp 1723 89
imp 1704 1724
imp 1725 89
imp 1726 89
imp 357 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
= 169 1259
imp 1736 89
all 1737
imp 1738 89
* 5 939
s 1740
+ 1741 1
= 1742 368
imp 1743 89
all 1744
imp 1745 89
+ 373 1740
= 127 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1746 1752
imp 1753 89
imp 292 1754
imp 1739 1755
all 1756
all 1757
* 225 449
s 1759
+ 1760 1
s 444
* 1762 5
s 1763
= 1761 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 1759
= 17 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
imp 1777 89
imp 1758 1778
imp 1779 89
imp 1780 89
imp 357 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
= 7 690
imp 1790 89
all 1791
imp 1792 89
* 1 690
+ 1794 5
= 362 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
imp 1802 292
imp 1739 1803
all 1804
all 1805
imp 1806 89
imp 1777 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
s 1202
* 1815 5
s 1816
= 386 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 112
= 17 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
= 169 1304
imp 1831 89
all 1832
imp 1833 89
imp 820 292
imp 1834 1835
all 1836
all 1837
imp 1838 89
imp 1830 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
* 17 127
= 939 908
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 906 1853
imp 1854 89
imp 1855 292
imp 900 1856
all 1857
all 1858
imp 1859 89
imp 896 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
all 1868
all 1869
spec 931 5 1350
spec 1870 1 1871
spec 929 246 1872
spec 1847 1848 1873
v n10
* 5 1875
s 1876
+ 1877 1
= 1878 368
imp 1879 89
all 1880
imp 1881 89
+ 373 1876
= 127 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 292 1890
imp 1834 1891
all 1892
all 1893
* 362 501
s 1895
+ 1896 1
= 1897 1817
imp 1898 89
all 1899
imp 1900 89
+ 1822 1895
= 17 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1901 1907
imp 1908 89
imp 1909 89
imp 1894 1910
imp 1911 89
imp 1912 89
imp 357 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
s 1875
= 169 1922
imp 1923 89
all 1924
imp 1925 89
v n11
* 5 1927
s 1928
+ 1929 1
= 1930 368
imp 1931 89
all 1932
imp 1933 89
+ 373 1928
= 127 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1934 1940
imp 1941 89
imp 292 1942
imp 1926 1943
all 1944
all 1945
* 449 939
s 1947
+ 1948 1
s 1259
* 1950 5
s 1951
= 1949 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 1947
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1965 89
imp 1946 1966
imp 1967 89
imp 1968 89
imp 357 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
= 112 350
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 348 1982
imp 1983 89
= 225 285
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 283 1989
imp 1990 89
= 225 1883
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1882 1996
imp 1997 89
imp 1991 1998
imp 1834 1999
all 2000
all 2001
= 112 1902
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 1901 2007
imp 2008 89
imp 2009 89
imp 2002 2010
imp 2011 89
imp 2012 89
imp 1984 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
spec 1975 5 1350
spec 2016 1 1350
* 51 112
s 2021
= 342 2022
imp 2023 89
all 2024
imp 2025 89
* 1 2022
+ 2027 51
= 127 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2026 2033
imp 2034 89
= 415 444
imp 2036 89
all 2037
imp 2038 89
= 415 1202
imp 2040 89
all 2041
imp 2042 89
* 51 127
s 2044
= 7 2045
imp 2046 89
all 2047
imp 2048 89
* 1 2045
+ 2050 5
= 225 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2049 2056
imp 2057 89
* 51 17
s 2059
= 7 2060
imp 2061 89
all 2062
imp 2063 89
* 1 2060
+ 2065 5
= 112 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 2064 2071
imp 2072 89
imp 2058 2073
imp 2043 2074
spec 1805 0 1350
spec 2075 51 2076
spec 419 225 1350
mp 2039 2077 2078
mp 2035 2079 1350
mp 357 1350 2080
= 5 449
imp 2082 89
= 169 501
imp 2084 89
all 2085
imp 2086 89
* 366 225
s 2088
= 1742 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 1740
= 362 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
+ 366 1
= 2103 1259
imp 2104 89
all 2105
imp 2106 89
s 246
+ 2108 1
= 2109 1304
imp 2110 89
all 2111
imp 2112 89
* 2108 362
s 2114
= 7 2115
imp 2116 89
all 2117
imp 2118 89
* 1 2115
+ 2120 5
= 449 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2119 2126
imp 2127 89
* 2108 127
s 2129
= 7 2130
imp 2131 89
all 2132
imp 2133 89
* 1 2130
+ 2135 5
= 225 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2134 2141
imp 2142 89
imp 2128 2143
imp 2113 2144
* 1 501
imp 915 1802
imp 1926 2147
all 2148
spec 2149 6 1350
spec 2145 2146 2150
= 2109 6
imp 2152 89
all 2153
imp 2154 89
imp 1663 2155
spec 175 6 1350
spec 2156 449 2157
mp 2087 2158 1350
mp 2107 2151 2159
= 386 939
imp 2161 89
all 2162
imp 2163 89
* 246 362
s 2165
= 7 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 5
= 449 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
= 1878 2115
imp 2180 89
all 2181
imp 2182 89
+ 2120 1876
= 449 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
imp 2179 2191
imp 2164 2192
= 169 1875
imp 2194 89
all 2195
imp 2196 89
* 366 449
s 2198
= 1930 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 1928
= 501 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
imp 915 2212
imp 2197 2213
all 2214
spec 2215 5 1350
spec 2193 1 2216
mp 2087 2217 1350
all 2149
s 1927
= 169 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 949
all 2225
all 2226
= 386 1304
imp 2228 89
all 2229
imp 2230 89
imp 333 2179
imp 2231 2232
imp 2227 2233
v n12
s 2235
= 169 2236
imp 2237 89
all 2238
imp 2239 89
* 168 939
s 2241
= 7 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 5
= 1875 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 915
imp 2240 2256
all 2257
all 2258
imp 1802 915
imp 1926 2260
imp 2259 2261
all 2262
* 168 1875
s 2264
= 7 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 5
= 1927 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 948
imp 805 2279
all 2280
all 2281
imp 820 948
imp 956 2283
imp 2282 2284
all 2285
all 2286
* 168 1927
s 2288
= 7 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 5
= 2235 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
= 1875 813
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 811 2307
imp 2308 89
imp 2302 2309
imp 805 2310
all 2311
all 2312
= 501 861
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 859 2318
imp 2319 89
imp 2320 2255
imp 956 2321
imp 2313 2322
all 2323
all 2324
all 2325
* 168 2235
s 2327
= 7 2328
imp 2329 89
all 2330
imp 2331 89
v n13
* 1 2328
+ 2334 5
= 2333 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2332 2340
imp 2341 89
imp 2342 820
imp 805 2343
all 2344
all 2345
imp 963 2278
imp 956 2347
imp 2346 2348
all 2349
all 2350
all 2351
all 2352
v n14
= 2354 941
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 938 2359
imp 2360 89
imp 2361 820
imp 805 2362
all 2363
all 2364
= 2235 813
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 811 2370
imp 2371 89
imp 963 2372
imp 956 2373
imp 2365 2374
all 2375
all 2376
all 2377
all 2378
all 2379
spec 972 225 1350
spec 2380 127 2381
spec 2353 112 2382
spec 2326 17 2383
spec 2287 1202 2384
spec 2263 5 2385
spec 2234 1 2386
mp 2219 2387 1350
mp 1739 2388 1350
mp 292 2389 1350
mp 1802 2218 2390
mp 2102 2160 2391
intro 2392
= 25 501
imp 2394 89
all 2395
imp 2396 89
= 17 1
imp 2398 89
imp 2399 1663
imp 121 2400
spec 210 5 1350
spec 2401 449 2402
= 386 6
imp 2404 89
all 2405
imp 2406 89
imp 2407 121
spec 620 5 1350
spec 2408 449 2409
mp 1739 2410 1350
mp 2397 2403 2411
mp 2083 2412 1350
mp 2087 2393 2413
mp 1754 1350 2414
intro 2415
* 17 1875
s 2417
+ 2418 1
s 6
* 2420 127
s 2421
= 2419 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 2417
= 225 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
= 1 17
refl 5
law 2437
subst 2436 5 449 1350 2438
s 1304
* 2440 127
s 2441
= 1878 2442
imp 2443 89
all 2444
imp 2445 89
* 1 2442
+ 2447 1876
= 225 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2446 2453
imp 2454 89
* 1259 112
s 2456
= 7 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 5
= 127 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
+ 1202 1
= 2471 2457
imp 2472 89
all 2473
imp 2474 89
+ 2462 449
= 127 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
+ 1259 1
* 1304 127
s 2485
= 2484 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 501
= 225 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
= 7 2486
imp 2500 89
all 2501
imp 2502 89
+ 2491 5
= 225 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
= 449 1
imp 2511 2512
imp 2499 2513
* 1922 225
s 2515
= 169 2516
imp 2517 89
all 2518
imp 2519 89
* 1 2516
+ 2521 17
= 362 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2520 2527
imp 2528 89
= 7 2516
imp 2530 89
all 2531
imp 2532 89
+ 2521 5
= 362 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 2541 104
imp 2529 2542
all 2543
= 169 2166
imp 2545 89
all 2546
imp 2547 89
+ 2171 17
= 449 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2179 104
imp 2556 2557
all 2558
all 2559
= 501 314
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 312 2565
imp 2566 89
= 501 326
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 325 2572
imp 2573 89
imp 2574 104
imp 2567 2575
all 2576
all 2577
all 2578
spec 339 112 1350
spec 2579 17 2580
spec 2560 449 2581
spec 2544 362 2582
spec 2514 1 2583
* 1259 225
s 2585
= 2471 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 449
= 362 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
= 2484 1259
imp 2600 89
all 2601
imp 2602 89
+ 1304 1
= 2604 1304
imp 2605 89
all 2606
imp 2607 89
* 1304 362
s 2609
= 7 2610
imp 2611 89
all 2612
imp 2613 89
* 1 2610
+ 2615 5
= 449 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2614 2621
imp 2622 89
imp 2623 2511
imp 2608 2624
spec 2149 449 1350
spec 2625 362 2626
spec 92 1202 1350
mp 2603 2627 2628
mp 2599 2629 1350
mp 2483 2584 2630
= 169 734
imp 2632 89
all 2633
imp 2634 89
* 1 734
+ 2636 17
= 225 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
subst 2644 5 449 1350 1350
mp 2470 2631 2645
subst 2455 362 1 2646 1350
subst 2435 449 5 2439 2647
mp 1754 1350 2648
intro 2649
mp 2083 2416 2650
intro 2651
dne 2652
intro 2653
intro 2654
gen 2655
gen 2656
mp 1758 1350 2657
mp 1777 2658 1350
intro 2659
mp 1780 2081 2660
intro 2661
mp 1783 2020 2662
intro 2663
mp 2018 2019 2664
intro 2665
intro 2666
mp 1806 1350 1350
intro 2668
intro 2669
mp 1808 1350 2670
intro 2671
dne 2672
mp 1806 2667 2673
intro 2674
mp 1777 1350 1350
intro 2676
intro 2677
mp 1808 1350 2678
intro 2679
dne 2680
mp 1777 2675 2681
intro 2682
mp 1809 2683 1350
mp 1977 1350 2684
intro 2685
gen 2686
mp 1811 1350 2687
intro 2688
dne 2689
mp 1921 1350 2690
intro 2691
gen 2692
mp 1814 1874 2693
intro 2694
dne 2695
intro 2696
mp 896 1350 1350
intro 2698
intro 2699
mp 978 1350 2700
intro 2701
dne 2702
mp 896 2697 2703
intro 2704
mp 976 1350 1350
intro 2706
intro 2707
mp 978 1350 2708
intro 2709
dne 2710
mp 976 2705 2711
intro 2712
mp 979 1350 1350
intro 2714
intro 2715
mp 981 1350 2716
intro 2717
dne 2718
mp 979 2713 2719
intro 2720
mp 357 1350 1350
intro 2722
intro 2723
mp 981 1350 2724
intro 2725
dne 2726
mp 357 2721 2727
intro 2728
mp 982 2729 1350
mp 1789 1350 2730
intro 2731
gen 2732
mp 984 1350 2733
intro 2734
dne 2735
mp 1735 1350 2736
intro 2737
gen 2738
mp 987 1350 2739
intro 2740
dne 2741
intro 2742
gen 2743
gen 2744
gen 2745
mp 1019 1697 2746
intro 2747
* 246 449
s 2749
= 7 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 5
= 501 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
imp 2763 89
all 2764
imp 948 89
all 2766
imp 2767 89
= 1875 285
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 283 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
all 2778
spec 442 362 1350
spec 2779 225 2780
spec 2768 5 2781
= 169 2750
imp 2783 89
all 2784
imp 2785 89
+ 2755 17
= 501 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2786 2792
imp 2793 89
* 223 501
s 2795
= 7 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 5
= 939 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
= 169 693
imp 2810 89
all 2811
imp 2812 89
* 1 693
+ 2814 17
= 362 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
= 7 693
imp 2823 89
all 2824
imp 2825 89
+ 2814 5
= 362 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
* 223 362
s 2835
= 169 2836
imp 2837 89
all 2838
imp 2839 89
* 1 2836
+ 2841 17
= 449 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2840 2847
imp 2848 89
= 7 2836
imp 2850 89
all 2851
imp 2852 89
+ 2841 5
= 449 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2853 2859
imp 2860 89
imp 2861 104
imp 2849 2862
* 226 449
s 2864
= 169 2865
imp 2866 89
all 2867
imp 2868 89
* 1 2865
+ 2870 17
= 501 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2869 2876
imp 2877 89
= 7 2865
imp 2879 89
all 2880
imp 2881 89
+ 2870 5
= 501 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2882 2888
imp 2889 89
imp 2890 104
imp 2878 2891
all 2892
* 246 501
s 2894
= 169 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 17
= 939 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
= 7 2895
imp 2909 89
all 2910
imp 2911 89
+ 2900 5
= 939 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2912 2918
imp 2919 89
imp 2920 104
imp 2908 2921
all 2922
all 2923
= 1875 314
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 312 2929
imp 2930 89
= 1875 326
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 325 2936
imp 2937 89
imp 2938 104
imp 2931 2939
all 2940
all 2941
all 2942
spec 339 225 1350
spec 2943 127 2944
spec 2924 17 2945
spec 2893 1 2946
spec 2863 5 2947
= 386 127
imp 2949 89
all 2950
imp 2951 89
= 224 225
imp 2953 89
all 2954
imp 2955 89
imp 2809 2861
imp 2956 2957
imp 900 2256
all 2959
spec 2960 17 1350
spec 2958 1 2961
mp 2952 2962 1350
mp 2763 2963 1350
mp 2834 2948 2964
mp 2822 2965 1350
subst 2809 1 5 2966 1350
mp 2794 1350 2967
intro 2968
gen 2969
mp 2765 2782 2970
intro 2971
dne 2972
intro 2973
intro 2974
intro 2975
gen 2976
gen 2977
gen 2978
gen 2979
gen 2980
gen 2981
gen 2982
mp 973 2748 2983
intro 2984
imp 677 636
imp 597 2986
all 2987
+ 225 17
+ 2989 1
= 2990 5
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2997 89
imp 597 2998
imp 2999 89
imp 3000 89
all 3001
+ 362 112
+ 3003 1
= 3004 5
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 639 3009
imp 3010 89
imp 3011 89
imp 597 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
spec 649 113 1350
spec 3017 5 3018
imp 948 292
imp 500 3020
all 3021
all 3022
imp 3023 89
imp 571 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 915 868
imp 900 3033
all 3034
all 3035
imp 3036 89
all 3037
+ 225 1
= 3039 5
imp 3040 89
all 3041
imp 3042 89
= 8 225
imp 3044 89
all 3045
imp 3046 89
imp 3047 636
imp 597 3048
all 3049
+ 362 1
= 3051 5
imp 3052 89
all 3053
imp 3054 89
imp 948 868
imp 500 3056
all 3057
all 3058
imp 3059 89
all 3060
imp 3061 89
imp 3055 3062
imp 3050 3063
imp 597 3064
+ 449 1
= 3066 5
imp 3067 89
all 3068
imp 3069 89
imp 2255 868
imp 805 3071
all 3072
all 3073
imp 3074 89
all 3075
imp 3076 89
imp 3070 3077
imp 639 3078
imp 597 3079
all 3080
+ 501 1
= 3082 5
imp 3083 89
all 3084
imp 3085 89
= 1927 813
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 811 3091
imp 3092 89
imp 3093 868
imp 805 3094
all 3095
all 3096
imp 3097 89
all 3098
imp 3099 89
imp 3086 3100
imp 639 3101
imp 597 3102
all 3103
all 3104
spec 881 127 1350
spec 3105 112 3106
spec 3081 17 3107
spec 3065 1 3108
mp 597 3109 1350
mp 2988 3110 1350
= 3039 2989
imp 3112 89
all 3113
imp 3114 89
= 3051 3003
imp 3116 89
all 3117
imp 3118 89
imp 3008 3055
imp 3119 3120
= 3066 17
imp 3122 89
all 3123
imp 3124 89
imp 108 3070
imp 3125 3126
all 3127
+ 127 5
spec 125 127 1350
spec 3128 3129 3130
spec 3121 1 3131
= 3129 3129
spec 3113 5 1350
refl 3129
law 3135
mp 3133 3134 3136
intro 3137
mp 3115 3132 3138
mp 2994 3139 1350
mp 3043 3111 3140
+ 226 1
* 444 5
s 3143
= 3142 3144
imp 3145 89
all 3146
imp 3147 89
* 1 3144
+ 3149 225
= 17 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3148 3155
imp 3156 89
imp 2255 292
imp 2087 3158
all 3159
all 3160
imp 3161 89
imp 3157 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
* 226 112
s 3171
= 224 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 127
= 5 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
= 127 1795
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 1793 3190
imp 3191 89
= 112 1795
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 1793 3197
imp 3198 89
imp 3192 3199
imp 500 3200
all 3201
all 3202
imp 3203 89
imp 3185 3204
imp 3205 89
imp 3206 89
all 3207
imp 3047 725
imp 597 3209
all 3210
= 8 362
imp 3212 89
all 3213
imp 3214 89
imp 3215 791
imp 597 3216
all 3217
* 444 127
s 3219
= 169 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 17
= 5 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
= 225 813
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 811 3238
imp 3239 89
imp 3240 827
imp 2087 3241
all 3242
all 3243
imp 3244 89
imp 3233 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 632 3250
imp 3218 3251
imp 787 3252
imp 632 681
imp 597 3254
all 3255
= 5 2815
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 2813 3261
imp 3262 89
= 362 908
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 906 3268
imp 3269 89
= 112 908
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 906 3275
imp 3276 89
imp 3270 3277
imp 805 3278
all 3279
all 3280
imp 3281 89
imp 3263 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 677 3287
imp 3256 3288
imp 673 3289
all 3290
spec 843 1 1350
spec 842 5 3292
spec 3291 112 3293
spec 3253 17 3294
mp 593 3295 1350
mp 3211 3296 1350
= 3004 17
imp 3298 89
all 3299
imp 3300 89
= 113 3003
imp 3302 89
all 3303
imp 3304 89
+ 449 127
= 128 3306
imp 3307 89
all 3308
imp 3309 89
+ 3306 1
= 3311 5
imp 3312 89
all 3313
imp 3314 89
imp 3315 853
imp 3310 3316
= 3039 17
imp 3318 89
all 3319
imp 3320 89
imp 108 3043
imp 3321 3322
all 3323
spec 125 17 1350
spec 3324 2989 3325
spec 3317 5 3326
+ 17 225
= 3328 2989
spec 3303 225 1350
+ 1 112
= 113 3331
spec 15 17 1350
spec 3332 225 3333
mp 3329 3330 3334
intro 3335
mp 3305 3327 3336
mp 3301 3337 1350
mp 117 3297 3338
+ 444 1
* 1202 5
s 3341
= 3340 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 362
= 17 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
= 169 939
imp 3356 89
all 3357
imp 3358 89
imp 2278 292
imp 3359 3360
all 3361
all 3362
imp 3363 89
imp 3355 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
spec 3370 1 1350
imp 948 3199
imp 500 3374
all 3375
all 3376
imp 3377 89
imp 3185 3378
imp 3379 89
spec 3165 17 1350
mp 3185 1350 1350
= 386 501
imp 3383 89
all 3384
imp 3385 89
= 225 2172
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 2170 3391
imp 3392 89
= 127 2172
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 2170 3398
imp 3399 89
imp 3393 3400
imp 3386 3401
= 225 908
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 906 3407
imp 3408 89
imp 3270 3409
imp 3359 3410
all 3411
spec 3412 5 1350
spec 3402 1 3413
mp 500 3414 1350
* 246 939
s 3416
= 7 3417
imp 3418 89
all 3419
imp 3420 89
* 1 3417
+ 3422 5
= 1875 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3421 3428
imp 3429 89
imp 3430 3393
imp 3386 3431
imp 2278 3270
imp 3359 3433
all 3434
spec 3435 5 1350
spec 3432 1 3436
mp 500 3437 1350
mp 948 3438 1350
mp 3192 3415 3439
intro 3440
intro 3441
gen 3442
gen 3443
mp 3377 3382 3444
intro 3445
mp 3380 3381 3446
intro 3447
mp 3167 3373 3448
intro 3449
intro 3450
mp 3203 1350 1350
intro 3452
intro 3453
mp 3205 1350 3454
intro 3455
dne 3456
mp 3203 3451 3457
intro 3458
intro 3382
intro 3460
mp 3205 1350 3461
intro 3462
dne 3463
mp 3185 3459 3464
intro 3465
mp 3206 3466 1350
mp 3372 1350 3467
intro 3468
gen 3469
mp 3208 3339 3470
intro 3471
dne 3472
mp 3170 1350 3473
intro 3474
gen 3475
mp 3038 3141 3476
intro 3477
dne 3478
intro 3479
mp 2994 1350 1350
intro 3481
intro 3482
mp 2996 1350 3483
intro 3484
dne 3485
mp 2994 3480 3486
intro 3487
mp 2988 1350 1350
intro 3489
intro 3490
mp 2996 1350 3491
intro 3492
dne 3493
mp 2988 3488 3494
intro 3495
mp 2997 1350 1350
intro 3497
intro 3498
mp 2999 1350 3499
intro 3500
dne 3501
mp 2997 3496 3502
intro 3503
mp 597 1350 1350
intro 3505
intro 3506
mp 2999 1350 3507
intro 3508
dne 3509
mp 597 3504 3510
intro 3511
mp 3000 3512 1350
mp 3032 1350 3513
intro 3514
gen 3515
mp 3002 3019 3516
intro 3517
dne 3518
gen 3519
gen 3520
gen 3521
gen 3522
mp 932 2985 3523
intro 3524
= 169 127
imp 3526 89
all 3527
imp 3528 89
imp 915 3199
imp 3529 3530
all 3531
all 3532
imp 3533 89
all 3534
imp 3535 89
imp 632 3536
all 3537
= 25 17
imp 3539 89
all 3540
imp 3541 89
spec 3537 5 1350
spec 92 5 1350
mp 3542 3543 3544
intro 3545
= 169 223
imp 3547 89
all 3548
imp 3549 89
imp 3550 3530
all 3551
all 3552
imp 3553 89
all 3554
imp 3555 89
imp 732 3556
imp 3537 3557
all 3558
imp 361 869
all 3560
all 3561
imp 3562 89
all 3563
imp 3564 89
imp 1655 3565
ind 3537
= 0 285
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 283 3572
imp 3573 89
imp 1802 3574
imp 361 3575
all 3576
all 3577
spec 3563 0 1350
mp 3578 3579 1685
intro 3580
intro 3581
mp 3566 3567 3582
mp 632 1350 1350
= 169 226
imp 3585 89
all 3586
imp 3587 89
imp 948 827
imp 3588 3589
all 3590
all 3591
imp 3592 89
all 3593
imp 3594 89
imp 2179 89
all 3596
imp 915 89
all 3598
imp 3599 89
= 939 285
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 283 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
all 3610
spec 442 225 1350
spec 3611 127 3612
spec 3600 5 3613
imp 2255 3277
imp 448 3615
all 3616
all 3617
imp 3618 89
all 3619
imp 3620 89
* 223 225
s 3622
= 169 3623
imp 3624 89
all 3625
imp 3626 89
* 1 3623
+ 3628 17
= 5 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3627 3634
imp 3635 89
imp 3409 3277
imp 900 3637
all 3638
all 3639
imp 3640 89
imp 3636 3641
imp 3642 89
imp 3643 89
all 3644
= 415 225
imp 3646 89
all 3647
imp 3648 89
= 59 362
imp 3650 89
all 3651
imp 3652 89
imp 3047 3653
imp 597 3654
all 3655
* 226 362
s 3657
= 169 3658
imp 3659 89
all 3660
imp 3661 89
* 1 3658
+ 3663 17
= 5 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3662 3669
imp 3670 89
= 362 941
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 938 3676
imp 3677 89
= 112 941
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 938 3683
imp 3684 89
imp 3678 3685
imp 500 3686
all 3687
all 3688
imp 3689 89
imp 3671 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3047 3695
imp 3656 3696
imp 3649 3697
= 415 362
imp 3699 89
all 3700
imp 3701 89
= 59 449
imp 3703 89
all 3704
imp 3705 89
imp 632 3706
imp 597 3707
all 3708
= 5 2787
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 2786 3714
imp 3715 89
= 449 2248
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 2246 3721
imp 3722 89
= 112 2248
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 2246 3728
imp 3729 89
imp 3723 3730
imp 805 3731
all 3732
all 3733
imp 3734 89
imp 3716 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3215 3740
imp 3709 3741
imp 3702 3742
all 3743
= 501 813
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 811 3749
imp 3750 89
imp 3751 827
imp 805 3752
all 3753
all 3754
imp 3755 89
imp 801 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 632 3761
imp 794 3762
imp 787 3763
all 3764
all 3765
spec 843 5 1350
spec 3766 112 3767
spec 3744 17 3768
spec 3698 1 3769
mp 673 3770 1350
= 8 449
imp 3772 89
all 3773
imp 3774 89
imp 3775 3653
imp 597 3776
spec 3777 1 1350
mp 597 3778 1350
= 128 362
imp 3780 89
all 3781
imp 3782 89
= 25 225
imp 3784 89
all 3785
imp 3786 89
imp 3043 108
imp 3787 3788
spec 125 1 1350
spec 124 112 3790
spec 3789 225 3791
mp 677 3792 1350
mp 3783 3793 1350
mp 3215 3779 3794
intro 3795
intro 3796
gen 3797
mp 684 3771 3798
= 3066 127
imp 3800 89
all 3801
imp 3802 89
imp 3086 108
imp 2397 3804
spec 124 362 3790
spec 3805 112 3806
* 223 449
s 3808
= 7 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 5
= 501 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
= 8 501
imp 3823 89
all 3824
imp 3825 89
imp 3822 3826
= 8 939
imp 3828 89
all 3829
imp 3830 89
imp 948 3831
all 3832
= 8 1875
imp 3834 89
all 3835
imp 3836 89
imp 2775 3837
all 3838
all 3839
spec 848 362 1350
spec 3840 225 3841
spec 3833 17 3842
spec 3827 1 3843
mp 2179 3844 1350
mp 3775 3807 3845
mp 3803 3846 1350
mp 677 3799 3847
imp 2278 3685
imp 1701 3849
all 3850
all 3851
imp 3852 89
all 3853
imp 3854 89
spec 3853 1 1350
= 5 225
imp 3857 89
= 386 449
imp 3859 89
all 3860
imp 3861 89
= 362 2913
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 2912 3867
imp 3868 89
= 127 2913
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 2912 3874
imp 3875 89
imp 3869 3876
imp 3862 3877
= 225 2248
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 2246 3883
imp 3884 89
imp 3723 3885
imp 2087 3886
all 3887
spec 3888 5 1350
spec 3878 1 3889
mp 900 3890 1350
* 246 1875
s 3892
= 7 3893
imp 3894 89
all 3895
imp 3896 89
* 1 3893
+ 3898 5
= 1927 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 3869
imp 3862 3907
imp 2302 3723
imp 2087 3909
all 3910
spec 3911 5 1350
spec 3908 1 3912
mp 900 3913 1350
mp 2255 3914 1350
mp 3409 3891 3915
intro 3916
= 25 362
imp 3918 89
all 3919
imp 3920 89
spec 2401 225 2402
spec 2408 225 2409
mp 448 3923 1350
mp 3921 3922 3924
mp 3858 3925 1350
mp 900 3917 3926
mp 3277 1350 3927
intro 3928
* 6 501
s 3930
= 169 3931
imp 3932 89
all 3933
imp 3934 89
* 1 3931
+ 3936 17
= 127 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3935 3942
imp 3943 89
subst 2436 5 225 1350 2438
* 444 939
s 3946
= 7 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 5
= 1875 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
* 1202 501
s 3961
= 7 3962
imp 3963 89
all 3964
imp 3965 89
* 1 3962
+ 3967 5
= 127 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3966 3973
imp 3974 89
= 224 3947
imp 3976 89
all 3977
imp 3978 89
+ 3952 127
= 1875 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3979 3985
imp 3986 89
* 1202 1875
s 3988
= 3142 3989
imp 3990 89
all 3991
imp 3992 89
* 1 3989
+ 3994 225
= 1927 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3993 4000
imp 4001 89
= 7 3989
imp 4003 89
all 4004
imp 4005 89
+ 3994 5
= 1927 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 4006 4012
imp 4013 89
= 127 1
imp 4014 4015
imp 4002 4016
* 1259 1927
s 4018
= 169 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 17
= 2235 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
= 7 4019
imp 4033 89
all 4034
imp 4035 89
+ 4024 5
= 2235 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
imp 4044 104
imp 4032 4045
all 4046
* 246 2235
s 4048
= 169 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 17
= 2333 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
= 7 4049
imp 4063 89
all 4064
imp 4065 89
+ 4054 5
= 2333 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 104
imp 4062 4075
all 4076
all 4077
= 2354 314
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 312 4083
imp 4084 89
= 2354 326
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 325 4090
imp 4091 89
imp 4092 104
imp 4085 4093
all 4094
all 4095
all 4096
spec 339 939 1350
spec 4097 501 4098
spec 4078 225 4099
spec 4047 112 4100
spec 4017 1 4101
mp 3987 4102 1350
mp 3960 4103 1350
subst 3975 112 1 4104 1350
intro 4105
* 6 1875
s 4107
= 169 4108
imp 4109 89
all 4110
imp 4111 89
* 1 4108
+ 4113 17
= 1927 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4112 4119
imp 4120 89
= 1 362
refl 225
law 4123
subst 4122 225 5 3945 4124
subst 4121 5 225 4125 1350
mp 3960 4106 4126
subst 3944 225 5 3945 4127
mp 3277 1350 4128
intro 4129
mp 3858 3929 4130
intro 4131
dne 4132
intro 4133
intro 4134
gen 4135
gen 4136
mp 3618 3856 4137
intro 4138
intro 4139
mp 3640 1350 1350
intro 4141
intro 4142
mp 3642 1350 4143
intro 4144
dne 4145
mp 3640 4140 4146
intro 4147
mp 3636 1350 1350
intro 4149
intro 4150
mp 3642 1350 4151
intro 4152
dne 4153
mp 3636 4148 4154
intro 4155
mp 3643 4156 1350
mp 3855 1350 4157
intro 4158
gen 4159
mp 3645 3848 4160
intro 4161
dne 4162
mp 3621 1350 4163
intro 4164
gen 4165
mp 3597 3614 4166
intro 4167
dne 4168
mp 3595 1350 4169
intro 4170
gen 4171
mp 3535 3584 4172
intro 4173
dne 4174
intro 4175
= 25 168
imp 4177 89
all 4178
imp 4179 89
imp 186 108
imp 4180 4181
spec 124 193 3790
spec 4182 17 4183
spec 102 1 1350
mp 102 4184 4185
mp 732 4186 1350
mp 632 4176 4187
intro 4188
intro 4189
gen 4190
mp 3559 3583 4191
mp 3538 3546 4192
intro 4193
intro 4194
intro 4195
gen 4196
gen 4197
gen 4198
gen 4199
mp 882 3525 4200
intro 4201
mp 289 1350 1350
intro 4203
intro 4204
mp 291 1350 4205
intro 4206
dne 4207
+ 5 284
= 4209 127
spec 3785 284 1350
* 5 308
+ 17 4212
= 4213 1
= 1 225
refl 127
law 4216
subst 4215 127 285 1350 4217
= 25 42
spec 15 5 1350
spec 4219 284 4220
subst 4214 285 127 4218 4221
mp 4210 4211 4222
intro 4223
mp 3787 1350 4224
intro 4225
gen 4226
mp 288 4208 4227
intro 4228
dne 4229
intro 4230
gen 4231
gen 4232
gen 4233
gen 4234
mp 849 4202 4235
intro 4236
= 7 127
imp 4238 89
all 4239
imp 4240 89
* 6 225
s 4242
* 4243 1
* 3623 17
s 4245
= 4244 4246
imp 4247 89
all 4248
imp 4249 89
imp 4241 4250
all 4251
imp 4252 89
all 4253
imp 204 681
imp 597 4255
all 4256
* 6 362
s 4258
* 4259 1
* 2166 17
s 4261
= 4260 4262
imp 4263 89
all 4264
imp 4265 89
imp 732 4266
all 4267
imp 4268 89
all 4269
imp 4270 89
imp 4257 4271
imp 673 4272
spec 749 17 1350
spec 4273 5 4274
mp 787 4275 1350
mp 794 4276 1350
= 386 3623
imp 4278 89
all 4279
imp 4280 89
+ 3628 112
= 5 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 915 3277
imp 900 4290
all 4291
all 4292
imp 4293 89
imp 4289 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
* 308 5
s 4300
* 307 225
+ 4302 17
* 4301 4303
+ 225 4304
= 4305 314
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 312 4310
imp 4311 89
* 3658 112
s 4313
* 3657 449
+ 4315 127
* 4314 4316
+ 449 4317
= 4318 813
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 811 4323
imp 4324 89
imp 820 4325
imp 805 4326
all 4327
all 4328
imp 4329 89
imp 4312 4330
imp 4331 89
s 293
* 278 127
+ 4334 5
* 4333 4335
+ 127 4336
spec 4297 4337 1350
= 25 307
imp 4339 89
all 4340
imp 4341 89
imp 121 2407
spec 175 5 1350
spec 4343 278 4344
= 128 307
imp 4346 89
all 4347
imp 4348 89
= 25 127
imp 4350 89
all 4351
imp 4352 89
= 113 225
imp 4354 89
all 4355
imp 4356 89
imp 3043 121
imp 4357 4358
= 128 17
imp 4360 89
all 4361
imp 4362 89
imp 108 853
imp 4363 4364
all 4365
spec 125 5 1350
spec 4366 112 4367
spec 4359 278 4368
mp 4353 4369 1350
+ 2044 1
= 4371 307
imp 4372 89
all 4373
imp 4374 89
= 128 2044
imp 4376 89
all 4377
imp 4378 89
* 51 225
= 3039 4380
imp 4381 89
all 4382
imp 4383 89
+ 4380 1
= 4385 5
imp 4386 89
all 4387
imp 4388 89
imp 4389 3043
imp 4384 4390
= 3051 17
imp 4392 89
all 4393
imp 4394 89
imp 108 3055
imp 4395 4396
all 4397
spec 125 112 1350
spec 4398 2021 4399
spec 4391 278 4400
= 112 2021
imp 4015 3043
spec 110 112 1350
spec 4403 2021 4404
= 1 2044
spec 56 112 1350
refl 2021
law 4408
subst 4406 2021 112 4407 4409
mp 4402 4405 4410
mp 4379 4401 4411
= 128 127
imp 4413 89
all 4414
imp 4415 89
= 415 246
imp 4417 89
all 4418
imp 4419 89
= 415 223
imp 4421 89
all 4422
imp 4423 89
= 4385 231
imp 4425 89
all 4426
imp 4427 89
imp 3043 4428
imp 4424 4429
= 415 226
imp 4431 89
all 4432
imp 4433 89
+ 2059 1
= 4435 521
imp 4436 89
all 4437
imp 4438 89
imp 108 4439
imp 4434 4440
all 4441
= 4435 148
imp 4443 89
all 4444
imp 4445 89
imp 108 4446
imp 787 4447
all 4448
all 4449
spec 157 51 1350
spec 4450 168 4451
spec 4442 112 4452
spec 4430 112 4453
spec 419 17 1350
mp 4420 4454 4455
spec 92 112 1350
mp 4416 4456 4457
mp 4375 4412 4458
mp 4349 4370 4459
mp 4342 4345 4460
mp 312 1350 4461
* 1 4335
+ 4463 127
* 4464 279
+ 4465 5
= 4337 4466
spec 4307 4464 1350
s 764
* 4469 4303
+ 225 4470
* 1 4303
+ 4472 225
* 4473 308
+ 4474 17
= 4471 4475
* 3623 1
s 4477
* 3622 362
+ 4479 5
* 4478 4480
+ 362 4481
* 1 4480
+ 4483 362
* 4484 3623
+ 4485 5
= 4482 4486
all 4487
* 3658 1
s 4489
* 3657 17
+ 4491 5
* 4490 4492
+ 17 4493
* 1 4492
+ 4495 17
* 4496 3658
+ 4497 5
= 4494 4498
all 4499
all 4500
spec 762 278 1350
spec 4501 127 4502
spec 4488 5 4503
spec 4476 1 4504
mp 4467 4468 4505
intro 4506
mp 4309 4462 4507
intro 4508
mp 4312 1350 4509
* 807 1
= 4511 4317
imp 4512 89
all 4513
imp 4514 89
* 2750 1
= 4516 5
imp 4517 89
all 4518
imp 4519 89
+ 501 5
= 4521 2787
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 2786 4526
imp 4527 89
imp 4520 4528
imp 2794 4529
+ 4479 112
* 4246 4531
= 169 2796
imp 4533 89
all 4534
imp 4535 89
+ 2801 17
= 939 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4536 4542
imp 4543 89
* 2796 1
= 4545 5
imp 4546 89
all 4547
imp 4548 89
+ 939 5
= 4550 4537
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4536 4555
imp 4556 89
imp 4549 4557
imp 4544 4558
all 4559
= 169 3417
imp 4561 89
all 4562
imp 4563 89
+ 3422 17
= 1875 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4564 4570
imp 4571 89
* 3417 1
= 4573 5
imp 4574 89
all 4575
imp 4576 89
+ 1875 5
= 4578 4565
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4564 4583
imp 4584 89
imp 4577 4585
imp 4572 4586
all 4587
all 4588
= 1927 314
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 312 4594
imp 4595 89
+ 1927 5
= 4597 314
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 312 4602
imp 4603 89
imp 768 4604
imp 4596 4605
all 4606
all 4607
all 4608
spec 782 362 1350
spec 4609 225 4610
spec 4589 5 4611
spec 4560 1 4612
spec 4530 4532 4613
mp 820 4614 1350
= 4511 4314
imp 4616 89
all 4617
imp 4618 89
* 444 449
s 4620
* 4621 127
s 4622
= 4516 4623
imp 4624 89
all 4625
imp 4626 89
* 4623 5
= 4516 4628
imp 4629 89
all 4630
imp 4631 89
imp 4627 4632
= 4545 17
imp 4634 89
all 4635
imp 4636 89
= 4545 69
imp 4638 89
all 4639
imp 4640 89
imp 4637 4641
all 4642
spec 617 4243 1350
spec 4643 4246 4644
spec 4633 4531 4645
= 7 362
imp 4647 89
all 4648
imp 4649 89
* 6 449
s 4651
* 4652 1
= 4653 4623
imp 4654 89
all 4655
imp 4656 89
imp 4650 4657
spec 4658 5 1350
mp 805 4659 1350
mp 4619 4646 4660
mp 4515 4615 4661
intro 4662
intro 4663
gen 4664
gen 4665
mp 4329 4510 4666
intro 4667
mp 4332 4338 4668
intro 4669
mp 4299 1350 4670
intro 4671
gen 4672
mp 4254 4277 4673
intro 4674
dne 4675
intro 4676
intro 4677
intro 4678
gen 4679
gen 4680
gen 4681
gen 4682
mp 844 4237 4683
intro 4684
mp 312 1350 1350
intro 4686
intro 4687
mp 320 1350 4688
intro 4689
dne 4690
mp 312 1350 4691
mp 318 1350 1350
intro 4693
intro 4694
mp 320 1350 4695
intro 4696
dne 4697
+ 362 17
= 4699 4282
imp 4700 89
all 4701
imp 4702 89
= 4477 17
imp 4704 89
all 4705
+ 449 112
+ 3663 127
= 4707 4708
imp 4709 89
all 4710
imp 4711 89
* 8 3623
+ 4713 112
= 4699 4714
spec 4710 8 1350
* 18 3658
+ 4717 127
= 3331 4718
* 5 3623
+ 4720 112
= 1 449
refl 362
law 4723
subst 4722 362 4721 1350 4724
* 17 3658
+ 4726 127
+ 4727 1
= 4728 4718
= 1 112
* 3658 5
= 1 4731
refl 4477
law 4733
subst 4732 4477 17 1350 4734
refl 17
law 4736
subst 4730 17 4477 4735 4737
+ 4727 4731
= 4739 1
* 127 225
* 1 4741
* 1 225
* 5 4741
+ 1020 112
+ 4744 4745
+ 5 4746
+ 4743 4747
+ 4742 4748
+ 1 4749
= 1 4718
= 4718 1
+ 4744 1020
+ 5 4753
+ 4743 4754
+ 4742 4755
+ 1 4756
+ 4757 112
* 225 362
* 5 4759
* 17 4759
* 17 362
+ 4761 4762
+ 17 4763
+ 363 4764
+ 4760 4765
+ 5 4766
+ 4767 127
= 4768 1
+ 4756 112
+ 1 4770
+ 4766 127
+ 5 4772
= 4773 8
= 4772 1
+ 4755 112
+ 4742 4776
+ 4765 127
+ 4760 4778
+ 4760 1
= 4779 4780
= 4778 1
+ 4754 112
+ 4743 4783
+ 4764 127
+ 363 4785
+ 363 1
= 4786 4787
= 4785 1
+ 4753 112
+ 5 4790
+ 4763 127
+ 17 4792
= 4793 25
+ 4763 1
+ 4762 1
+ 4761 4796
= 4795 4797
* 362 449
* 112 4799
+ 4800 5
+ 4801 1
+ 4800 8
= 4802 4803
all 4804
spec 23 4744 1350
spec 4805 1020 4806
spec 4798 112 4807
refl 4791
law 4809
subst 4794 4790 4746 4808 4810
+ 4764 1
+ 17 4795
= 4812 4813
+ 112 8
= 159 4815
all 4816
spec 23 5 1350
spec 4817 4753 4818
spec 4814 112 4819
subst 4789 4791 4747 4811 4820
refl 4784
law 4822
subst 4788 4783 4747 4821 4823
+ 4765 1
+ 363 4812
= 4825 4826
* 17 449
+ 4828 5
+ 4829 1
+ 4828 8
= 4830 4831
all 4832
spec 23 4743 1350
spec 4833 4754 4834
spec 4827 112 4835
subst 4782 4784 4748 4824 4836
refl 4777
law 4838
subst 4781 4776 4748 4837 4839
+ 4766 1
+ 4760 4825
= 4841 4842
* 17 4799
+ 4844 5
+ 4845 1
+ 4844 8
= 4846 4847
all 4848
spec 23 4742 1350
spec 4849 4755 4850
spec 4843 112 4851
subst 4775 4777 4749 4840 4852
refl 4771
law 4854
subst 4774 4770 4749 4853 4855
+ 4767 1
+ 5 4841
= 4857 4858
spec 23 1 1350
spec 22 4756 4860
spec 4859 112 4861
subst 4769 4771 4750 4856 4862
+ 1 127
= 4718 4864
= 4717 1
+ 4741 225
+ 51 4867
* 13 4868
+ 5 17
+ 4759 362
+ 51 4871
* 4870 4872
= 4873 1
+ 4742 4743
+ 1 4875
+ 4876 4754
+ 4760 363
+ 5 4878
+ 4879 4764
= 4880 1
+ 4875 4754
+ 1 4882
+ 4878 4764
+ 5 4884
= 4885 8
+ 4878 1
+ 4760 4787
= 4887 4888
spec 4849 4743 4850
spec 4889 4754 4890
refl 4883
law 4892
subst 4886 4882 4756 4891 4893
+ 4879 1
+ 5 4887
= 4895 4896
spec 22 4875 4860
spec 4897 4754 4898
subst 4881 4883 4757 4894 4899
* 1 4868
* 5 4868
+ 4901 4902
* 5 4872
* 17 4872
+ 4904 4905
= 4906 1
+ 4876 4902
+ 4879 4905
= 4909 4895
= 4905 1
* 5 51
* 5 4867
+ 4912 4913
* 17 51
* 17 4871
+ 4915 4916
= 4917 1
+ 5 4913
+ 17 4916
= 4920 25
+ 4759 1
* 17 4922
+ 4761 70
= 4923 4924
* 112 8
+ 148 606
= 4926 4927
all 4928
spec 74 5 1350
spec 4929 4741 4930
spec 4925 225 4931
refl 4919
law 4933
subst 4921 4913 4753 4932 4934
+ 1 4916
= 4917 4936
spec 53 5 1350
refl 4914
law 4939
subst 4937 4912 5 4938 4940
subst 4918 4919 4754 4935 4941
* 17 415
+ 4915 70
= 4943 4944
spec 4929 51 4930
spec 4945 4867 4946
subst 4911 4914 4754 4942 4947
refl 4908
law 4949
subst 4910 4902 4754 4948 4950
+ 1 4905
= 4906 4952
= 4904 1
* 1 4867
+ 52 4955
* 5 4871
+ 4912 4957
= 4958 1
+ 1 4955
+ 5 4957
= 4961 8
* 5 4922
+ 4760 59
= 4963 4964
spec 74 1 1350
spec 73 4741 4966
spec 4965 225 4967
refl 4960
law 4969
subst 4962 4955 4875 4968 4970
+ 1 4957
= 4958 4972
spec 53 1 1350
refl 4956
law 4975
subst 4973 52 1 4974 4976
subst 4959 4960 4876 4971 4977
* 5 415
+ 4912 59
= 4979 4980
spec 73 51 4966
spec 4981 4867 4982
subst 4954 4956 4876 4978 4983
refl 4903
law 4985
subst 4953 4901 4876 4984 4986
subst 4907 4908 4877 4951 4987
* 4870 1
+ 59 70
= 4989 4990
spec 80 1 1350
spec 79 5 4992
spec 4991 4868 4993
subst 4874 4903 4877 4988 4994
subst 4874 4877 4757 4900 4995
* 13 3623
* 4870 3658
= 4998 4989
= 3658 1
+ 4867 51
+ 4871 51
= 5002 1
+ 51 225
+ 4741 5004
+ 4759 415
+ 51 4922
= 5006 5007
+ 4799 8
+ 4799 1
+ 5 5010
= 5009 5011
all 5012
spec 34 4741 1350
spec 5013 51 5014
spec 5008 225 5015
+ 225 51
+ 4741 5017
+ 362 51
+ 4759 5019
= 5020 4922
+ 1 362
= 3051 5022
spec 15 225 1350
spec 5023 51 5024
refl 5018
law 5026
subst 5021 5017 5004 5025 5027
+ 4871 1
+ 4759 3051
= 5029 5030
+ 4799 5
+ 5032 1
= 5033 5009
all 5034
spec 23 4741 1350
spec 5035 225 5036
spec 5031 51 5037
subst 5003 5018 5005 5028 5038
subst 5003 5005 4868 5016 5039
s 4867
= 1 5002
+ 4867 0
s 5043
+ 4871 0
s 5045
= 5046 193
add0 4867
law 5048
refl 5044
law 5050
subst 5047 5043 4867 5049 5051
addS 4867 0
law 5053
subst 5003 5044 5041 5052 5054
refl 5001
law 5056
subst 5042 5001 5041 5055 5057
= 3658 193
= 3657 1
+ 51 127
* 5061 225
* 5004 362
= 5063 1
+ 225 4741
spec 5023 4741 5024
+ 4380 4741
* 51 362
+ 5068 4759
+ 1 4759
= 5069 5070
spec 56 225 1350
refl 5067
law 5073
subst 5071 4380 225 5072 5074
* 5004 1
* 225 1
+ 55 5077
= 5076 5078
+ 51 5
* 5080 1
+ 55 59
= 5081 5082
all 5083
spec 80 51 1350
spec 5084 127 5085
spec 5079 225 5086
subst 5064 5067 5065 5075 5087
subst 5064 5065 4867 5066 5088
* 1 362
= 3657 5090
= 226 1
+ 127 51
+ 1 225
= 3039 5094
spec 15 127 1350
spec 5095 51 5096
= 1 5017
= 5017 1
+ 127 0
s 5100
+ 225 0
s 5102
= 5103 193
add0 127
law 5105
refl 5101
law 5107
subst 5104 5100 127 5106 5108
addS 127 0
law 5110
subst 5099 5101 223 5109 5111
refl 5093
law 5113
subst 5098 5093 223 5112 5114
subst 5092 5093 5061 5097 5115
refl 3622
law 5117
subst 5091 223 5061 5116 5118
subst 5060 5062 4867 5089 5119
refl 3623
law 5121
subst 5059 3622 4867 5120 5122
subst 5000 5041 5001 5058 5123
subst 5000 5001 4868 5040 5124
refl 4997
law 5126
subst 4999 3623 4868 5125 5127
= 4717 3663
spec 4219 1 4220
refl 4713
law 5131
subst 5129 8 13 5130 5132
subst 4866 4997 4869 5128 5133
subst 4866 4869 4757 4996 5134
refl 4714
law 5136
subst 4865 4713 4757 5135 5137
subst 4752 4758 4750 4863 5138
subst 4751 4714 4750 5139 5137
+ 4747 4876
+ 4762 127
+ 4761 5142
+ 17 5143
+ 5144 4879
= 5145 1
+ 4743 4746
+ 4742 5147
+ 1 5148
+ 5 5149
+ 363 5143
+ 4760 5151
+ 5 5152
+ 17 5153
= 5154 1
+ 5 5148
+ 1 5156
+ 17 5152
+ 5 5158
= 5159 8
= 5158 1
+ 5 5147
+ 4742 5162
+ 17 5151
+ 4760 5164
= 5165 4780
+ 17 4787
+ 363 25
= 5167 5168
+ 5 113
= 4815 5170
all 5171
spec 34 5 1350
spec 5172 4743 5173
spec 5169 4746 5174
refl 5163
law 5176
subst 5166 5162 4748 5175 5177
+ 17 4780
+ 4760 25
= 5179 5180
spec 5172 4742 5173
spec 5181 5147 5182
subst 5161 5163 4749 5178 5183
refl 5157
law 5185
subst 5160 5156 4749 5184 5186
spec 5172 1 5173
spec 32 5148 5188
subst 5155 5157 4750 5187 5189
+ 4746 4876
+ 5 5191
+ 5143 4879
+ 17 5193
= 5194 25
= 5193 1
+ 4743 4745
+ 4742 5197
+ 1 5198
+ 4744 5199
+ 363 5142
+ 4760 5201
+ 5 5202
+ 4761 5203
= 5204 1
+ 4744 5198
+ 1 5206
+ 4761 5202
+ 5 5208
= 5209 8
= 5208 1
+ 4744 5197
+ 4742 5212
+ 4761 5201
+ 4760 5214
= 5215 4780
+ 4761 4787
+ 4761 1
+ 363 5218
= 5217 5219
+ 4800 1
+ 5 5221
= 4803 5222
all 5223
spec 34 4744 1350
spec 5224 4743 5225
spec 5220 4745 5226
refl 5213
law 5228
subst 5216 5212 5147 5227 5229
+ 4761 4780
+ 4760 5218
= 5231 5232
spec 5224 4742 5225
spec 5233 5197 5234
subst 5211 5213 5148 5230 5235
refl 5207
law 5237
subst 5210 5206 5148 5236 5238
+ 4761 8
+ 5 5218
= 5240 5241
spec 5224 1 5225
spec 5242 5198 5243
subst 5205 5207 5149 5239 5244
+ 4745 4876
+ 4744 5246
+ 5142 4879
+ 4761 5248
= 5249 5218
= 5248 1
+ 4743 112
+ 4742 5252
+ 1 5253
+ 1020 5254
+ 363 127
+ 4760 5256
+ 5 5257
+ 4762 5258
= 5259 1
+ 1020 5253
+ 1 5261
+ 4762 5257
+ 5 5263
= 5264 8
= 5263 1
+ 1020 5252
+ 4742 5267
+ 4762 5256
+ 4760 5269
= 5270 4780
+ 4762 4787
+ 363 4796
= 5272 5273
* 112 449
+ 5275 8
+ 5275 1
+ 5 5277
= 5276 5278
all 5279
spec 34 1020 1350
spec 5280 4743 5281
spec 5274 112 5282
refl 5268
law 5284
subst 5271 5267 5197 5283 5285
+ 4762 4780
+ 4760 4796
= 5287 5288
spec 5280 4742 5281
spec 5289 5252 5290
subst 5266 5268 5198 5286 5291
refl 5262
law 5293
subst 5265 5261 5198 5292 5294
+ 4762 8
+ 5 4796
= 5296 5297
spec 5280 1 5281
spec 5298 5253 5299
subst 5260 5262 5199 5295 5300
+ 112 4876
+ 1020 5302
+ 127 4879
+ 4762 5304
= 5305 4796
= 5304 1
+ 112 4875
+ 1 5308
+ 127 4878
+ 5 5310
= 5311 8
= 5310 1
+ 112 4743
+ 4742 5314
+ 127 363
+ 4760 5316
= 5317 4780
= 128 4864
spec 15 112 1350
spec 5319 4743 5320
refl 5315
law 5322
subst 5318 5314 5252 5321 5323
+ 127 4780
+ 4760 128
= 5325 5326
+ 225 8
+ 5 3039
= 5328 5329
all 5330
spec 34 112 1350
spec 5331 4742 5332
spec 5327 4743 5333
subst 5313 5315 5253 5324 5334
refl 5309
law 5336
subst 5312 5308 5253 5335 5337
+ 127 8
+ 5 128
= 5339 5340
spec 5331 1 5332
spec 5341 4875 5342
subst 5307 5309 5254 5338 5343
refl 5303
law 5345
subst 5306 5302 5254 5344 5346
+ 5142 1
+ 4762 128
= 5348 5349
+ 5275 5
+ 5351 1
= 5352 5276
all 5353
spec 23 1020 1350
spec 5354 112 5355
spec 5350 4876 5356
subst 5251 5303 5255 5347 5357
subst 5251 5255 5199 5301 5358
refl 5247
law 5360
subst 5250 5246 5199 5359 5361
+ 5143 1
+ 4761 5348
= 5363 5364
spec 4805 4745 4806
spec 5365 4876 5366
subst 5196 5247 5200 5362 5367
subst 5196 5200 5149 5245 5368
refl 5192
law 5370
subst 5195 5191 5149 5369 5371
+ 5144 1
+ 17 5363
= 5373 5374
spec 4817 4746 4818
spec 5375 4876 5376
subst 5146 5192 5150 5372 5377
subst 5146 5150 4750 5190 5378
+ 4747 4477
+ 5144 4731
= 5381 5373
= 4731 1
* 4868 1
* 4872 5
= 5385 1
* 4867 1
+ 55 5387
* 4871 5
+ 343 5389
= 5390 1
+ 1 5387
+ 5 5389
= 5393 8
= 5389 1
* 4741 1
+ 5396 5077
* 4759 5
* 362 5
+ 5398 5399
= 5400 1
+ 4742 5077
+ 4760 5399
= 5403 4780
* 362 1
= 5405 5090
spec 66 225 1350
spec 5406 1 5407
refl 5402
law 5409
subst 5404 5077 4743 5408 5410
+ 1 5399
= 5400 5412
= 5398 1
* 127 4743
* 225 363
= 5416 1
* 1 127
* 5418 225
* 1020 1
* 5 5077
= 5420 5421
spec 86 1 1350
spec 85 127 5423
spec 5422 225 5424
* 127 1
* 5426 225
* 225 5
* 5428 362
= 5429 5090
= 5077 4743
spec 66 127 1350
spec 5431 1 5432
refl 5427
law 5434
subst 5430 5426 5418 5433 5435
= 1 5429
* 5428 1
* 225 59
= 5438 5439
* 5399 1
* 362 59
= 5441 5442
all 5443
spec 86 127 1350
spec 5444 1 5445
spec 5440 225 5446
subst 5437 5427 5415 5447 5435
subst 5417 5427 5419 5436 5448
subst 5417 5419 4742 5425 5449
* 127 5077
* 225 5399
= 5452 5077
refl 5451
law 5454
subst 5453 5077 4743 5408 5455
* 4759 1
* 225 5405
= 5457 5458
spec 5444 225 5445
spec 5459 1 5460
subst 5414 5451 5415 5456 5461
subst 5414 5415 4742 5450 5462
refl 5397
law 5464
subst 5413 5396 4742 5463 5465
subst 5401 5402 4875 5411 5466
* 4871 1
+ 5457 5405
= 5468 5469
* 5032 1
* 4799 1
+ 5472 59
= 5471 5473
all 5474
spec 80 4741 1350
spec 5475 225 5476
spec 5470 1 5477
subst 5395 5397 4875 5467 5478
refl 5392
law 5480
subst 5394 5387 4875 5479 5481
+ 1 5389
= 5390 5483
refl 5388
law 5485
subst 5484 55 1 1440 5486
subst 5391 5392 4876 5482 5487
* 4872 1
+ 55 5468
= 5489 5490
spec 5084 4867 5085
spec 5491 1 5492
subst 5386 5388 4876 5488 5493
= 4731 64
subst 5495 3623 4868 5125 4734
subst 5383 5384 4876 5494 5496
refl 5380
law 5498
subst 5382 4477 4876 5497 5499
+ 1 4731
= 4739 5501
= 4727 1
= 4727 4864
= 4726 1
= 4726 70
refl 4720
law 5507
subst 5506 3623 4868 5125 5508
subst 5505 4902 4754 4948 5509
refl 4721
law 5511
subst 5504 4720 4754 5510 5512
subst 5503 4783 4747 4821 5513
+ 4721 4477
refl 5515
law 5516
subst 5502 4721 4747 5514 5517
subst 4740 5380 5141 5500 5518
subst 4740 5141 4750 5379 5519
subst 4740 4750 4714 5140 5520
subst 4729 4477 17 4738 5521
subst 4719 4721 362 4725 5522
mp 4715 4716 5523
intro 5524
mp 4712 1350 5525
intro 5526
gen 5527
mp 4706 1350 5528
intro 5529
dne 5530
mp 4703 1350 5531
intro 5532
gen 5533
mp 317 4698 5534
intro 5535
dne 5536
mp 773 4692 5537
intro 5538
intro 5539
intro 5540
gen 5541
gen 5542
gen 5543
gen 5544
gen 5545
mp 783 4685 5546
intro 5547
* 127 112
+ 5549 17
* 883 5550
+ 112 5551
= 5552 1
* 1 1547
* 17 112
* 1 5555
* 17 1094
* 1 5557
+ 17 5555
+ 5 5559
+ 5558 5560
+ 5556 5561
+ 5554 5562
+ 64 5563
* 5 5550
+ 5565 112
* 5566 223
+ 5567 17
= 1 5568
= 5568 1
+ 5558 5559
+ 5556 5571
+ 5554 5572
+ 64 5573
+ 5574 5
* 5 17
* 5 1848
* 5 1404
* 127 127
* 112 5579
* 5 5580
+ 112 1404
+ 5581 5582
+ 5578 5583
+ 5577 5584
+ 5576 5585
+ 5586 17
= 5587 1
+ 5573 5
+ 64 5589
+ 5585 17
+ 5576 5591
+ 5576 1
= 5592 5593
= 5591 1
+ 5572 5
+ 5554 5596
+ 5584 17
+ 5577 5598
+ 5577 1
= 5599 5600
= 5598 1
+ 5571 5
+ 5556 5603
+ 5583 17
+ 5578 5605
+ 5578 1
= 5606 5607
= 5605 1
+ 5559 5
+ 5558 5610
+ 5582 17
+ 5581 5612
+ 5581 1
= 5613 5614
= 5612 1
+ 5 5555
+ 17 5617
+ 112 25
+ 17 113
= 5619 5620
all 5341
spec 34 17 1350
spec 5622 5 5623
spec 5621 5555 5624
+ 5555 5
+ 17 5626
+ 1404 17
+ 112 5628
= 5629 113
+ 1404 1
+ 1 1404
= 5631 5632
spec 15 5555 1350
spec 5633 5 5634
refl 5627
law 5636
subst 5630 5626 5617 5635 5637
+ 5582 1
+ 112 5631
= 5639 5640
+ 3129 1
= 5642 5339
all 5643
spec 23 17 1350
spec 5644 5555 5645
spec 5641 5 5646
subst 5616 5627 5618 5638 5647
subst 5616 5618 5560 5625 5648
refl 5611
law 5650
subst 5615 5610 5560 5649 5651
+ 5583 1
+ 5581 5639
= 5653 5654
* 225 225
* 127 5656
* 17 5657
+ 5658 5
+ 5659 1
+ 5658 8
= 5660 5661
all 5662
spec 23 5558 1350
spec 5663 5559 5664
spec 5655 5 5665
subst 5609 5611 5561 5652 5666
refl 5604
law 5668
subst 5608 5603 5561 5667 5669
+ 5584 1
+ 5578 5653
= 5671 5672
* 17 4741
+ 5674 5
+ 5675 1
+ 5674 8
= 5676 5677
all 5678
spec 23 5556 1350
spec 5679 5571 5680
spec 5673 5 5681
subst 5602 5604 5562 5670 5682
refl 5597
law 5684
subst 5601 5596 5562 5683 5685
+ 5585 1
+ 5577 5671
= 5687 5688
* 17 989
+ 5690 5
+ 5691 1
+ 5690 8
= 5692 5693
all 5694
spec 23 5554 1350
spec 5695 5572 5696
spec 5689 5 5697
subst 5595 5597 5563 5686 5698
refl 5590
law 5700
subst 5594 5589 5563 5699 5701
+ 5586 1
+ 5576 5687
= 5703 5704
+ 5626 1
+ 5555 8
= 5706 5707
all 5708
spec 23 64 1350
spec 5709 5573 5710
spec 5705 5 5711
subst 5588 5590 5564 5702 5712
= 5568 42
= 5567 1
+ 5556 17
+ 64 5716
+ 51 112
* 5717 5718
+ 5578 112
+ 5576 5720
* 5721 5061
= 5722 1
+ 64 5554
+ 5724 5572
+ 5576 5577
+ 5726 1
+ 5576 5600
= 5727 5728
spec 5709 5554 5710
spec 5729 5572 5730
* 64 5718
* 5716 5718
+ 5732 5733
* 5576 5061
* 5720 5061
+ 5735 5736
= 5737 1
+ 5724 5733
+ 5726 5736
= 5740 5727
= 5736 1
+ 5556 5558
+ 5743 5559
+ 5578 5581
+ 5745 1
+ 5578 5614
= 5746 5747
spec 5679 5558 5680
spec 5748 5559 5749
* 5556 5718
* 17 5718
+ 5751 5752
* 5578 5061
* 112 5061
+ 5754 5755
= 5756 1
+ 5743 5752
+ 5745 5755
= 5759 5746
= 5755 1
+ 4915 5555
* 112 51
+ 5763 1404
= 5764 5632
spec 53 17 1350
refl 5762
law 5767
subst 5765 4915 17 5766 5768
* 112 415
+ 5763 606
= 5770 5771
* 127 8
* 127 5
+ 5774 5426
= 5773 5775
all 5776
spec 74 17 1350
spec 5777 51 5778
spec 5772 112 5779
subst 5761 5762 5559 5769 5780
refl 5758
law 5782
subst 5760 5752 5559 5781 5783
+ 1 5755
= 5756 5785
= 5754 1
* 5556 51
* 5556 112
+ 5788 5789
* 5578 51
* 5578 127
+ 5791 5792
= 5793 1
+ 5556 5789
+ 5578 5792
= 5796 5607
= 5792 1
* 5555 112
* 1 5799
* 1404 127
* 5 5801
= 5802 59
* 1404 1
* 112 5426
= 5804 5805
* 5774 1
* 127 59
= 5807 5808
all 5809
spec 86 17 1350
spec 5810 112 5811
spec 5806 112 5812
refl 5800
law 5814
subst 5803 5799 5557 5813 5815
* 5578 1
* 5 5804
= 5817 5818
spec 85 5555 5423
spec 5819 112 5820
subst 5798 5800 5558 5816 5821
refl 5795
law 5823
subst 5797 5789 5558 5822 5824
+ 1 5792
= 5793 5826
spec 53 5556 1350
refl 5790
law 5829
subst 5827 5788 5556 5828 5830
subst 5794 5795 5743 5825 5831
* 5578 415
+ 5791 5817
= 5833 5834
* 5674 8
* 5674 5
* 5674 1
+ 5837 5838
= 5836 5839
all 5840
spec 74 5556 1350
spec 5841 51 5842
spec 5835 112 5843
subst 5787 5790 5743 5832 5844
refl 5753
law 5846
subst 5786 5751 5743 5845 5847
subst 5757 5758 5744 5784 5848
* 5720 1
+ 5817 606
= 5850 5851
* 5675 1
+ 5838 59
= 5853 5854
all 5855
spec 80 5556 1350
spec 5856 17 5857
spec 5852 5718 5858
subst 5742 5753 5744 5849 5859
subst 5742 5744 5572 5750 5860
refl 5739
law 5862
subst 5741 5733 5572 5861 5863
+ 1 5736
= 5737 5865
= 5735 1
* 64 51
* 64 112
+ 5868 5869
* 5576 51
* 5576 127
+ 5871 5872
= 5873 1
+ 64 5869
+ 5576 5872
= 5876 5593
* 5576 1
* 5 70
= 5878 5879
spec 85 5 5423
spec 5880 112 5881
refl 5875
law 5883
subst 5877 5869 5554 5882 5884
+ 1 5872
= 5873 5886
spec 53 64 1350
refl 5870
law 5889
subst 5887 5868 64 5888 5890
subst 5874 5875 5724 5885 5891
* 5576 415
+ 5871 5878
= 5893 5894
* 5555 8
* 5555 5
* 5555 1
+ 5897 5898
= 5896 5899
all 5900
spec 74 64 1350
spec 5901 51 5902
spec 5895 112 5903
subst 5867 5870 5724 5892 5904
refl 5734
law 5906
subst 5866 5732 5724 5905 5907
subst 5738 5739 5725 5864 5908
* 5721 1
+ 5878 5850
= 5910 5911
* 5626 1
+ 5898 59
= 5913 5914
all 5915
spec 80 64 1350
spec 5916 5716 5917
spec 5912 5718 5918
subst 5723 5734 5725 5909 5919
subst 5723 5725 5574 5731 5920
* 5717 246
* 5721 223
= 5923 5910
= 223 1
+ 112 51
spec 5319 51 5320
= 1 5093
= 5093 1
+ 112 0
s 5930
= 5101 193
add0 112
law 5933
refl 5931
law 5935
subst 5932 5930 112 5934 5936
addS 112 0
law 5938
subst 5929 5931 246 5937 5939
refl 5926
law 5941
subst 5928 5926 246 5940 5942
subst 5925 5926 5718 5927 5943
refl 5922
law 5945
subst 5924 246 5718 5944 5946
* 1 223
= 5567 5948
= 5566 1
+ 64 5556
+ 5951 17
+ 5576 5578
+ 5953 1
+ 5576 5607
= 5954 5955
spec 5709 5556 5710
spec 5956 17 5957
= 5566 3331
= 5565 1
* 1 5617
* 5 25
+ 5576 59
= 5962 5963
spec 73 5 4966
spec 5964 5555 5965
= 5565 59
= 5550 1
= 5550 42
= 5426 5418
spec 66 112 1350
spec 5970 17 5971
refl 752
law 5973
subst 5969 662 5555 5972 5974
subst 5968 5626 5617 5635 5975
refl 755
law 5977
subst 5967 752 5617 5976 5978
subst 5960 5961 5951 5966 5979
refl 756
law 5981
subst 5959 755 5951 5980 5982
subst 5950 5952 5717 5958 5983
refl 757
law 5985
subst 5949 756 5717 5984 5986
subst 5715 5922 5719 5947 5987
subst 5715 5719 5574 5921 5988
refl 758
law 5990
subst 5714 757 5574 5989 5991
subst 5570 5575 5564 5713 5992
subst 5569 758 5564 5993 5991
+ 5558 5617
+ 5556 5995
+ 5554 5996
+ 64 5997
+ 17 5998
+ 17 1404
+ 5581 6000
+ 5578 6001
+ 5577 6002
+ 5576 6003
+ 112 6004
= 6005 1
+ 17 5997
+ 64 6007
+ 112 6003
+ 5576 6009
= 6010 5593
= 6009 1
+ 17 5996
+ 5554 6013
+ 112 6002
+ 5577 6015
= 6016 5600
= 6015 1
+ 17 5995
+ 5556 6019
+ 112 6001
+ 5578 6021
= 6022 5607
= 6021 1
+ 5558 5618
+ 112 6000
+ 5581 6026
= 6027 5614
refl 6025
law 6029
subst 6028 5618 5560 5625 6030
+ 112 5614
+ 5581 113
= 6032 6033
spec 5622 5558 5623
spec 6034 5617 6035
subst 6024 6025 5561 6031 6036
refl 6020
law 6038
subst 6023 6019 5561 6037 6039
+ 112 5607
+ 5578 113
= 6041 6042
spec 5622 5556 5623
spec 6043 5995 6044
subst 6018 6020 5562 6040 6045
refl 6014
law 6047
subst 6017 6013 5562 6046 6048
+ 112 5600
+ 5577 113
= 6050 6051
spec 5622 5554 5623
spec 6052 5996 6053
subst 6012 6014 5563 6049 6054
refl 6008
law 6056
subst 6011 6007 5563 6055 6057
+ 112 5593
+ 5576 113
= 6059 6060
spec 5622 64 5623
spec 6061 5997 6062
subst 6006 6008 5564 6058 6063
= 5552 113
= 5551 1
+ 1 548
+ 51 6067
* 6068 5617
+ 5 1488
+ 51 6070
* 6071 6000
= 6072 1
+ 5554 5743
+ 64 6074
+ 5617 6075
+ 5577 5745
+ 5576 6077
+ 6000 6078
= 6079 1
+ 5558 5555
+ 5556 6081
+ 5554 6082
+ 64 6083
+ 5 6084
+ 5581 1404
+ 5578 6086
+ 5577 6087
+ 5576 6088
+ 17 6089
= 6090 1
+ 5 6083
+ 64 6092
+ 17 6088
+ 5576 6094
= 6095 5593
= 6094 1
+ 5 6082
+ 5554 6098
+ 17 6087
+ 5577 6100
= 6101 5600
= 6100 1
+ 5 6081
+ 5556 6104
+ 17 6086
+ 5578 6106
= 6107 5607
+ 17 5614
+ 5581 25
= 6109 6110
spec 5172 5558 5173
spec 6111 5555 6112
refl 6105
law 6114
subst 6108 6104 5995 6113 6115
+ 17 5607
+ 5578 25
= 6117 6118
spec 5172 5556 5173
spec 6119 6081 6120
subst 6103 6105 5996 6116 6121
refl 6099
law 6123
subst 6102 6098 5996 6122 6124
+ 17 5600
+ 5577 25
= 6126 6127
spec 5172 5554 5173
spec 6128 6082 6129
subst 6097 6099 5997 6125 6130
refl 6093
law 6132
subst 6096 6092 5997 6131 6133
+ 17 5593
+ 5576 25
= 6135 6136
spec 5172 64 5173
spec 6137 6083 6138
subst 6091 6093 5998 6134 6139
+ 5555 6075
+ 5 6141
+ 1404 6078
+ 17 6143
= 6144 25
= 6143 1
+ 5555 6074
+ 64 6147
+ 1404 6077
+ 5576 6149
= 6150 5593
= 6149 1
+ 5555 5743
+ 5554 6153
+ 1404 5745
+ 5577 6155
= 6156 5600
= 6155 1
+ 5555 5558
+ 5556 6159
+ 1404 5581
+ 5578 6161
= 6162 5607
spec 5633 5558 5634
refl 6160
law 6165
subst 6163 6159 6081 6164 6166
+ 1404 5607
+ 5578 5631
= 6168 6169
+ 4741 8
+ 4741 1
+ 5 6172
= 6171 6173
all 6174
spec 34 5555 1350
spec 6175 5556 6176
spec 6170 5558 6177
subst 6158 6160 6082 6167 6178
refl 6154
law 6180
subst 6157 6153 6082 6179 6181
+ 1404 5600
+ 5577 5631
= 6183 6184
spec 6175 5554 6176
spec 6185 5743 6186
subst 6152 6154 6083 6182 6187
refl 6148
law 6189
subst 6151 6147 6083 6188 6190
+ 1404 5593
+ 5576 5631
= 6192 6193
spec 6175 64 6176
spec 6194 6074 6195
subst 6146 6148 6084 6191 6196
refl 6142
law 6198
subst 6145 6141 6084 6197 6199
+ 6000 1
+ 17 5631
= 6201 6202
spec 4817 5555 4818
spec 6203 6075 6204
subst 6080 6142 6085 6200 6205
subst 6080 6085 5998 6140 6206
* 51 5617
* 6067 5617
+ 6208 6209
* 51 6000
* 6070 6000
+ 6211 6212
= 6213 1
+ 5617 6209
+ 6000 6212
= 6216 6201
= 6212 1
+ 5554 5558
+ 5951 6219
+ 5577 5581
+ 5953 6221
= 6222 1
+ 5556 6219
+ 64 6224
+ 5578 6221
+ 5576 6226
= 6227 5593
+ 5578 5600
+ 5577 5607
= 6229 6230
+ 5674 1
+ 5 6232
= 5677 6233
all 6234
spec 34 5556 1350
spec 6235 5554 6236
spec 6231 5558 6237
refl 6225
law 6239
subst 6228 6224 6074 6238 6240
spec 5956 6219 5957
subst 6223 6225 6075 6241 6242
* 548 5617
+ 5961 6244
* 5 6000
* 1488 6000
+ 6246 6247
= 6248 1
+ 5951 6244
+ 5953 6247
= 6251 5954
= 6247 1
* 548 5
* 548 5555
+ 6254 6255
* 1488 17
* 1488 1404
+ 6257 6258
= 6259 1
+ 5554 6255
+ 5577 6258
= 6262 5600
= 6258 1
* 112 5555
* 1 6265
* 127 1404
* 5 6267
= 6268 59
= 6267 1
* 662 112
* 5549 127
= 6272 5418
refl 6271
law 6274
subst 6273 662 5555 5972 6275
= 1 6272
* 5549 1
* 127 606
= 6278 6279
all 5440
spec 86 112 1350
spec 6281 17 6282
spec 6280 112 6283
subst 6277 6271 6265 6284 6275
subst 6270 6271 5799 6276 6285
subst 6270 5799 5557 5813 6286
refl 6266
law 6288
subst 6269 6265 5557 6287 6289
* 1488 1
* 5 5426
= 6291 6292
spec 85 112 5423
spec 6293 5555 6294
subst 6264 6266 5558 6290 6295
refl 6261
law 6297
subst 6263 6255 5558 6296 6298
+ 1 6258
= 6259 6300
= 6257 1
* 1 148
* 5 146
= 6304 59
spec 5970 5 5971
refl 6303
law 6307
subst 6305 148 1547 6306 6308
spec 6293 5 6294
subst 6302 6303 5554 6309 6310
refl 6256
law 6312
subst 6301 6254 5554 6311 6313
subst 6260 6261 6219 6299 6314
* 1488 25
+ 6257 6291
= 6316 6317
* 17 225
* 6319 8
* 6319 5
* 6319 1
+ 6321 6322
= 6320 6323
all 6324
spec 74 548 1350
spec 6325 5 6326
spec 6318 5555 6327
subst 6253 6256 6219 6315 6328
refl 6250
law 6330
subst 6252 6244 6219 6329 6331
+ 1 6247
= 6248 6333
refl 6245
law 6335
subst 6334 5961 5951 5966 6336
subst 6249 6250 6220 6332 6337
* 6070 1
+ 59 6291
= 6339 6340
spec 79 548 4992
spec 6341 5617 6342
subst 6218 6245 6220 6338 6343
subst 6218 6220 6075 6243 6344
refl 6215
law 6346
subst 6217 6209 6075 6345 6347
+ 1 6212
= 6213 6349
= 6211 1
* 51 5555
+ 343 6352
* 51 1404
+ 2059 6354
= 6355 1
+ 5 6352
+ 17 6354
= 6358 25
spec 56 5555 1350
refl 6357
law 6361
subst 6359 6352 5555 6360 6362
+ 1 6354
= 6355 6364
spec 56 5 1350
refl 6353
law 6367
subst 6365 343 5 6366 6368
subst 6356 6357 5617 6363 6369
* 51 25
+ 2059 55
= 6371 6372
* 51 8
+ 343 55
= 6374 6375
all 6376
spec 74 51 1350
spec 6377 5 6378
spec 6373 5555 6379
subst 6351 6353 5617 6370 6380
refl 6210
law 6382
subst 6350 6208 5617 6381 6383
subst 6214 6215 6076 6348 6384
* 6071 1
+ 55 6339
= 6386 6387
spec 5084 6067 5085
spec 6388 5617 6389
subst 6073 6210 6076 6385 6390
subst 6073 6076 5998 6207 6391
* 6068 752
* 6071 5550
= 6394 6386
refl 6393
law 6396
subst 6395 752 5617 5976 6397
* 1 5550
= 5551 6399
= 883 1
+ 6067 51
+ 6070 51
= 6403 1
+ 51 548
+ 1 6405
+ 5 415
+ 51 8
= 6407 6408
spec 34 1 1350
spec 33 51 6410
spec 6409 548 6411
+ 548 51
+ 1 6413
+ 1488 51
+ 5 6415
= 6416 8
+ 1488 1
+ 1 1488
= 6418 6419
spec 15 548 1350
spec 6420 51 6421
refl 6414
law 6423
subst 6417 6413 6405 6422 6424
+ 6070 1
+ 5 6418
= 6426 6427
spec 22 548 4860
spec 6428 51 6429
subst 6404 6414 6406 6425 6430
subst 6404 6406 6068 6412 6431
s 6067
= 1 6403
+ 6067 0
s 6435
+ 6070 0
s 6437
= 6438 193
add0 6067
law 6440
refl 6436
law 6442
subst 6439 6435 6067 6441 6443
addS 6067 0
law 6445
subst 6404 6436 6433 6444 6446
refl 6402
law 6448
subst 6434 6402 6433 6447 6449
= 883 193
= 231 1
* 5718 1
* 5061 5
= 6454 1
+ 55 606
+ 343 5774
= 6457 1
+ 1 606
+ 5 5774
= 6460 8
spec 5970 1 5971
refl 6459
law 6463
subst 6461 606 548 6462 6464
+ 1 5774
= 6457 6466
refl 6456
law 6468
subst 6467 55 1 1440 6469
subst 6458 6459 6067 6465 6470
* 5061 1
+ 55 5426
= 6472 6473
spec 5084 112 5085
spec 6474 1 6475
subst 6455 6456 6067 6471 6476
= 231 64
refl 251
law 6479
subst 6478 246 5718 5944 6480
subst 6452 6453 6067 6477 6481
refl 751
law 6483
subst 6451 251 6067 6482 6484
subst 6401 6433 6402 6450 6485
subst 6401 6402 6068 6432 6486
refl 753
law 6488
subst 6400 751 6068 6487 6489
subst 6066 6393 6069 6398 6490
subst 6066 6069 5998 6392 6491
refl 754
law 6493
subst 6065 753 5998 6492 6494
subst 5553 5999 5564 6064 6495
subst 5553 5564 758 5994 6496
gen 6497
gen 6498
gen 6499
gen 6500
mp 763 5548 6501
intro 6502
imp 732 4250
all 6504
imp 6505 89
all 6506
imp 6507 89
imp 204 6508
all 6509
spec 6509 1 1350
spec 92 1 1350
mp 92 6511 6512
intro 6513
imp 263 4250
all 6515
imp 6516 89
all 6517
imp 6518 89
imp 219 6519
imp 6509 6520
all 6521
= 7 0
imp 6523 89
all 6524
imp 6525 89
imp 6526 741
all 6527
imp 6528 89
all 6529
imp 6530 89
imp 97 6531
ind 6509
* 6 112
s 6534
* 6535 1
* 279 0
s 6537
= 6536 6538
imp 6539 89
all 6540
imp 6541 89
imp 6526 6542
all 6543
spec 6529 0 1350
spec 181 1 1350
imp 97 186
imp 361 6547
= 386 17
imp 6549 89
all 6550
imp 6551 89
imp 108 1663
imp 6552 6553
all 6554
spec 125 193 1350
spec 6555 0 6556
spec 6548 1 6557
mp 6526 6558 1350
spec 97 1 1350
mp 97 6559 6560
mp 180 6546 6561
intro 6562
dne 6563
intro 6564
gen 6565
mp 6544 6545 6566
intro 6567
intro 6568
mp 6532 6533 6569
spec 4182 5 4183
mp 102 6571 4185
mp 219 6572 1350
mp 204 1350 6573
= 7 223
imp 6575 89
all 6576
imp 6577 89
* 3658 17
s 6579
= 4260 6580
imp 6581 89
all 6582
imp 6583 89
imp 6578 6584
all 6585
imp 6586 89
all 6587
imp 6588 89
* 693 5
= 6590 4478
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
= 113 112
imp 6597 89
all 6598
imp 6599 89
* 807 5
= 6601 4490
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 4241 6608
imp 4416 6609
imp 3656 6610
imp 3649 6611
imp 3215 3706
imp 597 6613
all 6614
* 902 5
s 4516
= 6616 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 219 6624
imp 3787 6625
imp 6615 6626
imp 3702 6627
all 6628
= 415 449
imp 6630 89
all 6631
imp 6632 89
= 59 501
imp 6634 89
all 6635
imp 6636 89
imp 677 6637
imp 597 6638
all 6639
* 934 5
* 2895 1
s 6642
= 6641 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 219 6650
imp 688 6651
imp 6640 6652
imp 6633 6653
all 6654
all 6655
spec 709 112 1350
spec 6656 17 6657
spec 6629 17 6658
spec 6612 5 6659
mp 673 6660 1350
mp 684 6661 1350
spec 92 17 1350
mp 6600 6662 6663
mp 956 6664 1350
= 7 226
imp 6666 89
all 6667
imp 6668 89
* 4621 17
s 6670
= 4653 6671
imp 6672 89
all 6673
imp 6674 89
imp 6669 6675
all 6676
imp 6677 89
all 6678
imp 6679 89
= 7 444
imp 6681 89
all 6682
imp 6683 89
* 3931 1
* 3962 17
s 6686
= 6685 6687
imp 6688 89
all 6689
imp 6690 89
imp 6684 6691
all 6692
imp 6693 89
all 6694
imp 6695 89
* 127 6671
+ 6697 17
* 4621 6698
s 6699
= 4653 6700
imp 6701 89
all 6702
imp 6703 89
imp 6669 6704
all 6705
* 17 4478
+ 6707 1
spec 6694 6708 1350
* 934 1
= 6710 5
imp 6711 89
all 6712
imp 6713 89
s 4731
* 4314 6715
* 112 6715
+ 6717 5
* 3658 6718
s 6719
= 1 6700
* 4621 1
s 6722
* 127 6723
+ 6724 1
* 4621 6725
s 6726
* 4623 6723
= 6727 6728
* 3962 1
s 6730
* 5 6731
+ 6732 1
* 3962 6733
s 6734
* 3962 5
s 6736
* 6737 6731
= 6735 6738
all 6739
spec 720 3658 1350
spec 6740 112 6741
spec 6729 5 6742
refl 6720
law 6744
subst 6721 6720 6716 6743 6745
= 1 127
imp 6747 89
* 4623 6671
= 4653 6749
imp 6750 89
all 6751
imp 6752 89
* 3962 225
s 6754
= 6710 6755
imp 6756 89
all 6757
imp 6758 89
* 6755 5
= 6710 6760
imp 6761 89
all 6762
imp 6763 89
imp 6759 6764
= 4573 17
imp 6766 89
all 6767
imp 6768 89
= 4573 69
imp 6770 89
all 6771
imp 6772 89
imp 6769 6773
all 6774
* 193 362
s 6776
spec 617 6777 1350
spec 6775 4314 6778
spec 6765 6715 6779
= 7 225
imp 6781 89
all 6782
imp 6783 89
= 6685 6755
imp 6785 89
all 6786
imp 6787 89
imp 4650 6788
spec 6789 1 1350
spec 210 1 1350
spec 209 127 6791
spec 620 1 1350
spec 619 127 6793
mp 6669 6794 1350
mp 3047 6792 6795
mp 6748 6796 1350
mp 6784 6790 6797
mp 4657 6780 6798
mp 6753 1350 6799
intro 6800
* 3962 112
s 6802
* 6755 6803
= 6685 6804
imp 6805 89
all 6806
imp 6807 89
subst 1131 1 127 1350 1359
* 444 501
s 6810
* 6811 1
= 6812 5
imp 6813 89
all 6814
imp 6815 89
* 6715 4314
= 1 6749
* 4623 1
* 1 4623
= 6819 6820
spec 66 4314 1350
spec 6821 6715 6822
refl 6716
law 6824
subst 6818 6716 6817 6823 6825
* 2865 1
= 6827 6671
imp 6828 89
all 6829
imp 6830 89
= 6812 6803
imp 6832 89
all 6833
imp 6834 89
* 6803 5
= 6812 6836
imp 6837 89
all 6838
imp 6839 89
imp 6835 6840
* 1202 939
s 6842
* 6843 1
= 6844 17
imp 6845 89
all 6846
imp 6847 89
= 6844 69
imp 6849 89
all 6850
imp 6851 89
imp 6848 6852
all 6853
spec 617 2836 1350
spec 6854 6715 6855
spec 6841 4314 6856
* 2836 17
= 6858 6715
spec 6829 17 1350
mp 6859 6860 1350
intro 6861
mp 6831 6857 6862
subst 6816 6817 6716 6826 6863
subst 6808 127 1 6809 6864
mp 6753 1350 6865
intro 6866
mp 6748 6801 6867
intro 6868
dne 6869
subst 6714 6716 6720 6746 6870
intro 6871
gen 6872
mp 6706 6709 6873
intro 6874
mp 6696 1350 6875
intro 6876
gen 6877
mp 6593 1350 6878
intro 6879
dne 6880
mp 6680 1350 6881
intro 6882
gen 6883
mp 6596 6665 6884
intro 6885
dne 6886
mp 6589 1350 6887
intro 6888
gen 6889
mp 6507 6574 6890
intro 6891
dne 6892
intro 6893
intro 6894
gen 6895
mp 6522 6570 6896
mp 6510 6514 6897
intro 6898
intro 6899
gen 6900
gen 6901
mp 750 6503 6902
intro 6903
s 148
* 17 6905
+ 6906 5
* 112 6907
s 6908
= 6909 1
* 5 1361
* 1 6911
* 1 17
+ 6913 5576
+ 6912 6914
+ 51 6915
s 662
* 6917 6905
= 1 6918
= 6918 1
+ 51 5576
+ 51 6913
* 6921 6922
+ 51 5555
+ 51 1547
* 6924 6925
= 6926 1
+ 6912 5576
+ 6922 6928
* 5 5557
+ 6930 5555
+ 6925 6931
= 6932 1
+ 6913 6928
+ 51 6934
+ 1547 6931
+ 51 6936
= 6937 415
+ 6930 1
+ 1547 6939
+ 1547 1
+ 6930 6941
= 6940 6942
+ 1848 8
+ 1848 1
+ 5 6945
= 6944 6946
all 6947
spec 34 6913 1350
spec 6948 6912 6949
spec 6943 5576 6950
refl 6935
law 6952
subst 6938 6934 6915 6951 6953
+ 6925 1
+ 51 6941
= 6955 6956
+ 5080 1
= 6958 6408
all 6959
spec 23 51 1350
spec 6960 6913 6961
spec 6957 6928 6962
subst 6933 6935 6916 6954 6963
* 51 6922
* 5576 6922
+ 6965 6966
* 51 6925
* 5555 6925
+ 6968 6969
= 6970 1
+ 6922 6966
+ 6925 6969
= 6973 6955
= 6969 1
+ 5576 6912
+ 5555 1
+ 1 5555
= 6977 6978
spec 15 5576 1350
spec 6979 6912 6980
* 5576 6913
+ 5871 6982
* 5555 51
* 5555 1547
+ 6984 6985
= 6986 1
+ 5576 6982
+ 5555 6985
= 6989 6977
= 6985 1
* 1 1361
* 5 6992
* 5 1094
* 17 6994
= 6995 1
* 64 1361
spec 5880 1361 5881
* 59 1361
* 69 1094
* 1 1094
= 7000 7001
= 70 6913
spec 66 5 1350
spec 7003 1 7004
refl 6999
law 7006
subst 7002 59 64 7005 7007
= 1 7000
* 148 1
* 112 59
= 7010 7011
all 7012
spec 86 5 1350
spec 7013 1 7014
spec 84 1361 7015
subst 7009 6999 6993 7016 7007
subst 6996 6999 6997 7008 7017
subst 6996 6997 6912 6998 7018
* 17 6913
* 5 7020
* 112 1547
* 17 7022
= 7023 70
= 7022 1
* 6913 17
* 1547 1
* 5 606
= 7027 7028
spec 85 17 5423
spec 7029 17 7030
* 70 17
* 148 112
= 7033 548
= 606 548
spec 66 17 1350
spec 7035 1 7036
refl 7032
law 7038
subst 7034 70 6913 7037 7039
= 1 7033
spec 5810 1 5811
spec 7012 17 7042
subst 7041 7032 7020 7043 7039
subst 7025 7032 7026 7040 7044
subst 7025 7026 6992 7031 7045
refl 7021
law 7047
subst 7024 7020 6992 7046 7048
* 17 606
= 5898 7050
spec 7013 17 7014
spec 7051 6913 7052
subst 6991 7021 6993 7049 7053
subst 6991 6993 6912 7019 7054
refl 6988
law 7056
subst 6990 6982 6912 7055 7057
+ 1 6985
= 6986 7059
spec 53 5576 1350
refl 6983
law 7062
subst 7060 5871 5576 7061 7063
subst 6987 6988 6976 7058 7064
* 5555 415
+ 6984 5898
= 7066 7067
* 1404 8
* 1404 5
+ 7070 5804
= 7069 7071
all 7072
spec 74 5576 1350
spec 7073 51 7074
spec 7068 6913 7075
subst 6975 6983 6976 7065 7076
subst 6975 6976 6928 6981 7077
refl 6972
law 7079
subst 6974 6966 6928 7078 7080
+ 1 6969
= 6970 7082
= 6968 1
* 51 6913
+ 1517 7085
* 51 1547
+ 1517 7087
= 7088 1
+ 51 7085
+ 51 7087
= 7091 415
spec 56 6913 1350
refl 7090
law 7094
subst 7092 7085 6913 7093 7095
+ 1 7087
= 7088 7097
refl 7086
law 7099
subst 7098 1517 51 1600 7100
subst 7089 7090 6922 7096 7101
* 51 415
+ 1517 55
= 7103 7104
spec 6377 51 6378
spec 7105 6913 7106
subst 7084 7086 6922 7102 7107
refl 6967
law 7109
subst 7083 6965 6922 7108 7110
subst 6971 6972 6929 7081 7111
* 6924 1
+ 55 5898
= 7113 7114
spec 5084 5576 5085
spec 7115 6922 7116
subst 6927 6967 6929 7112 7117
subst 6927 6929 6916 6964 7118
* 6921 711
* 6924 6905
= 7121 7113
= 6905 1
+ 6913 51
+ 1 1547
= 6941 7125
spec 15 6913 1350
spec 7126 51 7127
s 6913
+ 1547 51
= 1 7130
= 7130 1
+ 6913 0
s 7133
+ 1547 0
s 7135
= 7136 193
add0 6913
law 7138
refl 7134
law 7140
subst 7137 7133 6913 7139 7141
addS 6913 0
law 7143
subst 7132 7134 7129 7142 7144
refl 7124
law 7146
subst 7131 7124 7129 7145 7147
= 6905 193
refl 711
law 7150
subst 7149 70 6913 7037 7151
subst 7123 7129 7124 7148 7152
subst 7123 7124 6922 7128 7153
refl 7120
law 7155
subst 7122 711 6922 7154 7156
* 1 6905
= 6918 7158
= 6917 1
+ 5576 51
spec 6979 51 6980
s 5576
+ 5555 51
= 1 7164
= 7164 1
+ 5576 0
s 7167
+ 5555 0
s 7169
= 7170 193
add0 5576
law 7172
refl 7168
law 7174
subst 7171 7167 5576 7173 7175
addS 5576 0
law 7177
subst 7166 7168 7163 7176 7178
refl 7161
law 7180
subst 7165 7161 7163 7179 7181
= 6917 193
spec 7035 5 7036
refl 716
law 7185
subst 7183 69 5576 7184 7186
subst 7160 7163 7161 7182 7187
subst 7160 7161 6921 7162 7188
refl 717
law 7190
subst 7159 716 6921 7189 7191
subst 6920 7120 6923 7157 7192
subst 6920 6923 6916 7119 7193
subst 6919 717 6916 7194 7191
+ 6915 51
+ 1547 5555
+ 6930 7197
+ 7198 51
= 7199 1
+ 51 6914
+ 6912 7201
+ 6930 415
+ 51 6939
= 7203 7204
* 17 5580
+ 7206 8
+ 7206 1
+ 5 7208
= 7207 7209
all 7210
spec 34 6912 1350
spec 7211 51 7212
spec 7205 6914 7213
+ 6914 51
+ 6912 7215
+ 7197 51
+ 6930 7217
= 7218 6939
= 7217 1
+ 6913 6921
+ 1547 415
= 7222 6956
spec 6948 51 6949
spec 7223 5576 7224
+ 6913 7161
+ 1547 7164
= 7227 6941
refl 7226
law 7229
subst 7228 7161 6921 7162 7230
+ 7197 1
+ 1547 6977
= 7232 7233
+ 1848 5
+ 7235 1
= 7236 6944
all 7237
spec 23 6913 1350
spec 7238 5576 7239
spec 7234 51 7240
subst 7220 7226 7221 7231 7241
subst 7220 7221 7201 7225 7242
refl 7216
law 7244
subst 7219 7215 7201 7243 7245
+ 7198 1
+ 6930 7232
= 7247 7248
+ 7206 5
+ 7250 1
= 7251 7207
all 7252
spec 23 6912 1350
spec 7253 6914 7254
spec 7249 51 7255
subst 7200 7216 7202 7246 7256
subst 7200 7202 6916 7214 7257
s 6915
= 1 7199
+ 6915 0
s 7261
+ 7198 0
s 7263
= 7264 193
add0 6915
law 7266
refl 7262
law 7268
subst 7265 7261 6915 7267 7269
addS 6915 0
law 7271
subst 7200 7262 7259 7270 7272
refl 7196
law 7274
subst 7260 7196 7259 7273 7275
= 6909 193
= 6908 1
* 1 5576
+ 7279 5
+ 1 7280
* 17 7281
* 5 5555
+ 7283 17
+ 5 7284
* 112 7285
= 7286 1
* 17 7280
+ 70 7288
* 112 7284
+ 148 7290
= 7291 1
+ 6913 7288
+ 1547 7290
= 7294 6941
= 7290 1
* 17 7279
+ 7297 69
* 112 7283
+ 7299 662
= 7300 1
+ 6912 69
+ 6930 662
= 7303 6939
refl 7302
law 7305
subst 7304 69 5576 7184 7306
+ 1 662
= 7300 7308
= 7299 1
* 17 5576
* 1 7311
* 5 6265
= 7313 59
= 6265 1
* 5576 17
spec 7051 17 7052
* 69 17
= 6271 548
refl 7318
law 7320
subst 7319 69 5576 7184 7321
= 1 6271
* 662 1
* 112 70
= 7324 7325
spec 5810 5 5811
spec 7326 17 7327
subst 7323 7318 7311 7328 7321
subst 7315 7318 7316 7322 7329
subst 7315 7316 6911 7317 7330
refl 7312
law 7332
subst 7314 7311 6911 7331 7333
* 6913 5576
spec 7029 5576 7030
* 70 5576
* 148 5555
= 7338 5556
refl 7337
law 7340
subst 7339 70 6913 7037 7341
= 1 7338
spec 7012 5576 7042
subst 7343 7337 7297 7344 7341
subst 7310 7337 7335 7342 7345
subst 7310 7335 7312 7336 7346
subst 7310 7312 6912 7334 7347
refl 7298
law 7349
subst 7309 7297 6912 7348 7350
subst 7301 7302 6928 7307 7351
+ 7283 1
* 112 7353
+ 7299 606
= 7354 7355
spec 5777 7279 5778
spec 7356 5 7357
subst 7296 7298 6928 7352 7358
refl 7293
law 7360
subst 7295 7288 6928 7359 7361
+ 1 7290
= 7291 7363
refl 7289
law 7365
subst 7364 70 6913 7037 7366
subst 7292 7293 6934 7362 7367
spec 5777 1 5778
spec 4928 7280 7369
subst 7287 7289 6934 7368 7370
subst 7287 6934 6915 6951 7371
= 6908 606
= 6907 1
+ 7280 1
+ 7284 5
= 7376 1
+ 7279 13
+ 7283 8
+ 5 7353
= 7379 7380
* 17 1404
+ 7382 8
+ 7382 1
+ 5 7384
= 7383 7385
all 7386
spec 34 7279 1350
spec 7387 1 7388
spec 7381 5 7389
+ 7279 8
+ 7283 18
= 7392 7353
refl 7391
law 7394
subst 7393 8 13 5130 7395
+ 7284 1
+ 7283 25
= 7397 7398
+ 7382 5
+ 7400 1
= 7401 7383
all 7402
spec 23 7279 1350
spec 7403 5 7404
spec 7399 1 7405
subst 7377 7391 7378 7396 7406
subst 7377 7378 7281 7390 7407
= 6907 13
= 6906 1
* 5 6922
* 17 6925
= 7412 1
+ 5 7279
spec 4219 7279 4220
* 5 6913
+ 4912 7416
* 17 1547
+ 4915 7418
= 7419 1
+ 5 7416
+ 17 7418
= 7422 25
= 7418 1
* 64 17
spec 5880 17 5881
* 59 17
* 69 112
= 7428 548
refl 7427
law 7430
subst 7429 59 64 7005 7431
= 1 7428
spec 84 17 7015
subst 7433 7427 7416 7434 7431
subst 7424 7427 7425 7432 7435
subst 7424 7425 7279 7426 7436
refl 7421
law 7438
subst 7423 7416 7279 7437 7439
+ 1 7418
= 7419 7441
refl 7417
law 7443
subst 7442 4912 5 4938 7444
subst 7420 7421 7414 7440 7445
spec 4945 6913 4946
subst 7413 7417 7414 7446 7447
subst 7413 7414 7280 7415 7448
= 6906 70
refl 712
law 7451
subst 7450 711 6922 7154 7452
subst 7410 7411 7280 7449 7453
refl 713
law 7455
subst 7409 712 7280 7454 7456
subst 7374 7375 7281 7408 7457
refl 714
law 7459
subst 7373 713 7281 7458 7460
subst 7278 7282 6915 7372 7461
refl 715
law 7463
subst 7277 714 6915 7462 7464
subst 6910 7259 7196 7276 7465
subst 6910 7196 6916 7258 7466
subst 6910 6916 717 7195 7467
gen 7468
gen 7469
gen 7470
mp 721 6904 7471
intro 7472
* 2166 5
* 2836 1
s 7475
= 7474 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
= 58 225
imp 7484 89
all 7485
spec 3655 193 1350
spec 419 1 1350
mp 419 7487 7488
= 113 127
imp 7490 89
all 7491
imp 7492 89
imp 853 186
imp 3529 7494
spec 6555 17 6556
spec 7495 112 7496
+ 193 5
= 7498 17
spec 730 5 1350
+ 6 17
= 7501 1
+ 51 13
+ 168 5
= 1 7504
= 7504 1
+ 51 17
+ 7507 5
= 7508 1
+ 51 18
= 7510 415
refl 6408
law 7512
subst 7511 8 13 5130 7513
+ 7507 1
+ 51 25
= 7515 7516
spec 6960 5 6961
spec 7517 1 7518
subst 7509 6408 7503 7514 7519
= 7504 13
= 168 1
+ 5 51
spec 4219 51 4220
+ 17 51
= 1 7525
= 7525 1
+ 5 0
s 7528
+ 17 0
s 7530
= 7531 193
add0 5
law 7533
refl 7529
law 7535
subst 7532 7528 5 7534 7536
addS 5 0
law 7538
subst 7527 7529 6 7537 7539
refl 7523
law 7541
subst 7526 7523 6 7540 7542
subst 7522 7523 5080 7524 7543
refl 7
law 7545
subst 7521 6 5080 7544 7546
subst 7506 6958 7503 7520 7547
subst 7505 7 7503 7548 7546
+ 415 5
spec 6960 1 6961
spec 6959 5 7551
= 7501 42
= 6 1
spec 15 1 1350
spec 14 51 7555
= 1 7523
= 7523 1
s 1609
= 7529 193
add0 1
law 7561
refl 7559
law 7563
subst 7560 1609 1 7562 7564
addS 1 0
law 7566
subst 7558 7559 193 7565 7567
refl 1627
law 7569
subst 7557 1627 193 7568 7570
subst 7554 1627 415 7556 7571
refl 7498
law 7573
subst 7553 193 415 7572 7574
subst 7502 7550 7503 7552 7575
subst 7502 7503 7 7549 7576
subst 7502 7 17 1350 7577
mp 7499 7500 7578
intro 7579
mp 732 7497 7580
mp 7493 7581 1350
mp 4241 7489 7582
* 3809 5
s 6827
= 7584 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
* 2166 1
* 2165 2165
* 2165 7594
s 7595
= 7593 7596
imp 7597 89
all 7598
= 415 2165
imp 7600 89
all 7601
imp 7602 89
spec 660 689 1350
= 415 231
imp 7605 89
all 7606
imp 7607 89
imp 597 7608
imp 4424 7609
spec 604 168 1350
spec 7610 225 7611
mp 4420 7612 4455
mp 3702 7613 1350
mp 7603 7604 7614
* 226 501
s 7616
* 7617 5
s 6812
= 7618 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
* 223 17
* 223 3808
* 7627 7628
+ 7629 5
* 3809 7630
= 7631 7585
imp 7632 89
all 7633
imp 7634 89
* 246 5
* 246 2165
* 7636 7637
+ 7638 1
spec 7624 7639 1350
* 2166 7639
* 2836 7638
s 7642
= 7641 7643
spec 7633 7638 1350
= 7631 1
* 2166 7638
+ 7647 7593
* 3809 7629
+ 7649 7584
= 7650 1
+ 7647 7596
* 3808 3808
* 3808 7653
s 7654
+ 7649 7655
= 7656 1
* 806 7638
s 7658
+ 7647 7659
* 2749 7629
s 7661
+ 7649 7662
= 7663 1
+ 2166 806
* 7665 7638
s 7666
+ 3809 2749
* 7668 7629
s 7669
* 1 7629
s 7671
= 7670 7672
= 1 2865
= 2865 1
+ 246 168
* 7676 362
s 7677
+ 223 246
* 7679 449
s 7680
= 7681 1
+ 2165 806
s 7683
= 1 7668
+ 3809 1
+ 3808 1
s 7687
= 7686 7688
spec 11 2165 1350
spec 7689 806 7690
refl 7665
law 7692
subst 7685 7665 7684 7691 7693
= 7681 193
* 7679 1
+ 234 251
= 7696 7697
+ 226 5
* 7699 1
* 226 1
+ 7701 59
= 7700 7702
all 7703
spec 80 246 1350
spec 7704 168 7705
spec 7698 362 7706
refl 7678
law 7708
subst 7695 7677 7683 7707 7709
subst 7682 7684 7665 7694 7710
* 1 449
s 7712
= 2865 7713
+ 246 17
s 7715
= 1 7679
addS 246 17
law 7718
refl 7676
law 7720
subst 7717 7676 7716 7719 7721
= 226 193
+ 223 112
= 1 7724
refl 7715
law 7726
subst 7725 7715 127 1350 7727
refl 223
law 7729
subst 7723 127 7715 7728 7730
subst 5092 7716 7676 7722 7731
refl 2836
law 7733
subst 7714 223 7676 7732 7734
subst 7675 7678 7665 7711 7735
subst 7674 2836 7665 7736 7734
refl 7667
law 7738
subst 7673 7665 2836 7737 7739
+ 7647 7658
s 7741
+ 7649 7661
s 7743
= 7744 193
= 1 7669
* 7668 1
* 3809 1
* 2749 1
+ 7748 7749
= 7747 7750
+ 7617 5
* 7752 1
* 7617 1
+ 7754 59
= 7753 7755
all 7756
spec 80 2166 1350
spec 7757 806 7758
spec 7751 7638 7759
refl 7666
law 7761
subst 7746 7666 7741 7760 7762
refl 7742
law 7764
subst 7745 7741 7666 7763 7765
addS 7647 7658
law 7767
subst 7664 7742 7667 7766 7768
subst 7664 7667 7643 7740 7769
+ 7649 193
= 7656 7771
= 1 7661
= 7661 1
* 168 7636
* 362 7637
* 7775 7776
* 449 7628
* 1 7778
= 7779 7654
* 246 7627
= 1 7781
= 7781 1
* 168 5
* 246 7784
* 246 17
* 223 7786
= 7787 234
refl 7785
law 7789
subst 7788 7784 362 1350 7790
+ 7283 1547
+ 5576 7792
+ 5 7793
= 1 7787
= 7787 1
+ 5 5576
* 5718 7797
* 5061 5559
= 7799 1
+ 7797 7792
+ 5559 1
+ 17 6977
= 7802 7803
spec 4817 5576 4818
spec 7804 7792 7805
* 51 7797
* 112 7797
+ 7807 7808
* 51 5559
* 127 5559
+ 7810 7811
= 7812 1
+ 7797 7808
+ 5559 7811
= 7815 7802
= 7811 1
+ 1547 7283
+ 1 1848
= 6945 7819
spec 15 1547 1350
spec 7820 7283 7821
* 112 5576
+ 148 7823
* 127 5555
+ 146 7825
= 7826 1
+ 1547 7823
+ 1848 7825
= 7829 6945
= 7825 1
* 5 662
* 17 5549
= 7833 70
refl 7832
law 7835
subst 7834 662 5555 5972 7836
* 1547 17
* 1848 1
* 17 5426
= 7839 7840
spec 7013 112 7014
spec 7841 17 7842
* 148 17
* 146 112
= 7845 548
refl 7844
law 7847
subst 7846 148 1547 6306 7848
= 1 7845
* 146 1
* 127 70
= 7851 7852
spec 6281 5 6282
spec 7853 17 7854
subst 7850 7844 7823 7855 7848
subst 7831 7844 7838 7849 7856
subst 7831 7838 7832 7843 7857
subst 7831 7832 7283 7837 7858
refl 7828
law 7860
subst 7830 7823 7283 7859 7861
+ 1 7825
= 7826 7863
refl 7824
law 7865
subst 7864 148 1547 6306 7866
subst 7827 7828 7818 7862 7867
* 127 25
+ 146 5426
= 7869 7870
* 225 8
+ 5428 5077
= 7872 7873
all 7874
spec 74 112 1350
spec 7875 5 7876
spec 7871 5576 7877
subst 7817 7824 7818 7868 7878
subst 7817 7818 7792 7822 7879
refl 7814
law 7881
subst 7816 7808 7792 7880 7882
+ 1 7811
= 7812 7884
= 7810 1
* 51 5576
+ 343 7887
+ 2059 6352
= 7889 1
+ 5 7887
+ 17 6352
= 7892 25
spec 56 5576 1350
refl 7891
law 7895
subst 7893 7887 5576 7894 7896
+ 1 6352
= 7889 7898
refl 7888
law 7900
subst 7899 343 5 6366 7901
subst 7890 7891 7797 7897 7902
spec 6373 5576 6379
subst 7886 7888 7797 7903 7904
refl 7809
law 7906
subst 7885 7807 7797 7905 7907
subst 7813 7814 7801 7883 7908
spec 6474 7797 6475
subst 7800 7809 7801 7909 7910
subst 7800 7801 7794 7806 7911
* 5718 7784
* 5061 7786
= 7914 6472
= 7786 1
* 7507 5
* 5718 17
= 7918 1
+ 343 69
+ 2059 662
= 7921 1
+ 5 69
+ 17 662
= 7924 25
refl 7923
law 7926
subst 7925 69 5576 7184 7927
= 7921 7308
refl 7920
law 7930
subst 7929 343 5 6366 7931
subst 7922 7923 7797 7928 7932
= 6453 6456
spec 5084 17 5085
spec 7934 5 7935
subst 7919 7920 7797 7933 7936
= 7786 6913
= 246 1
spec 3332 51 3333
= 1 5926
= 5926 1
= 5931 193
add0 17
law 7944
refl 7531
law 7946
subst 7943 7530 17 7945 7947
addS 17 0
law 7949
subst 7942 7531 168 7948 7950
refl 7525
law 7952
subst 7941 7525 168 7951 7953
subst 7939 7525 7507 7940 7954
refl 7784
law 7956
subst 7938 168 7507 7955 7957
subst 7916 7917 7797 7937 7958
refl 7913
law 7960
subst 7915 7784 7797 7959 7961
* 1 7786
= 7787 7963
subst 7964 246 5718 5944 7790
subst 7796 7913 7798 7962 7965
subst 7796 7798 7794 7912 7966
subst 7795 7785 7794 7967 7790
+ 5 1547
* 7507 7969
+ 17 1848
* 5718 7971
= 7972 1
+ 5576 7283
+ 7969 7974
+ 5555 7382
+ 7971 7976
= 7977 1
+ 1547 7974
+ 5 7979
+ 1848 7976
+ 17 7981
= 7982 25
= 7981 1
+ 5576 7818
+ 1848 7382
+ 5555 7986
= 7987 6977
refl 7985
law 7989
subst 7988 7818 7792 7822 7990
+ 1848 6977
+ 5555 6945
= 7992 7993
+ 989 8
+ 989 1
+ 5 7996
= 7995 7997
all 7998
spec 34 1547 1350
spec 7999 5576 8000
spec 7994 7283 8001
subst 7984 7985 7793 7991 8002
refl 7980
law 8004
subst 7983 7979 7793 8003 8005
+ 7971 1
+ 17 6945
= 8007 8008
spec 4817 1547 4818
spec 8009 7974 8010
subst 7978 7980 7794 8006 8011
* 51 7969
* 17 7969
+ 8013 8014
* 51 7971
* 112 7971
+ 8016 8017
= 8018 1
+ 7969 8014
+ 7971 8017
= 8021 8007
= 8017 1
+ 69 7418
* 112 1848
+ 662 8025
= 8026 1
+ 5576 7418
+ 5555 8025
= 8029 6977
= 8025 1
* 5576 112
spec 7051 112 7052
* 662 127
= 8034 5418
refl 7428
law 8036
subst 8035 69 5576 7184 8037
= 1 8034
spec 7326 112 7327
subst 8039 7428 7418 8040 8037
subst 8031 7428 8032 8038 8041
subst 8031 8032 7283 8033 8042
refl 8028
law 8044
subst 8030 7418 7283 8043 8045
+ 1 8025
= 8026 8047
refl 8024
law 8049
subst 8048 69 5576 7184 8050
subst 8027 8028 7974 8046 8051
* 112 25
+ 662 606
= 8053 8054
spec 5777 5 5778
spec 8055 1547 8056
subst 8023 8024 7974 8052 8057
refl 8020
law 8059
subst 8022 8014 7974 8058 8060
+ 1 8017
= 8018 8062
= 8016 1
+ 343 7087
* 51 1848
+ 2059 8066
= 8067 1
+ 5 7087
+ 17 8066
= 8070 25
spec 56 1547 1350
refl 8069
law 8073
subst 8071 7087 1547 8072 8074
+ 1 8066
= 8067 8076
refl 8065
law 8078
subst 8077 343 5 6366 8079
subst 8068 8069 7969 8075 8080
spec 6373 1547 6379
subst 8064 8065 7969 8081 8082
refl 8015
law 8084
subst 8063 8013 7969 8083 8085
subst 8019 8020 7975 8061 8086
spec 7934 7969 7935
subst 7973 8015 7975 8087 8088
subst 7973 7975 7794 8012 8089
* 7507 7636
* 5718 7627
= 8092 6453
= 7627 1
* 5718 5
* 5061 17
= 8096 1
+ 343 148
+ 2059 146
= 8099 1
+ 5 148
+ 17 146
= 8102 25
refl 8101
law 8104
subst 8103 148 1547 6306 8105
+ 1 146
= 8099 8107
refl 8098
law 8109
subst 8108 343 5 6366 8110
subst 8100 8101 7969 8106 8111
spec 6474 5 6475
subst 8097 8098 7969 8112 8113
= 7627 6913
refl 7636
law 8116
subst 8115 246 5718 5944 8117
subst 8094 8095 7969 8114 8118
refl 8091
law 8120
subst 8093 7636 7969 8119 8121
* 1 7627
= 7781 8123
refl 7775
law 8125
subst 8124 168 7507 7955 8126
subst 7783 8091 7970 8122 8127
subst 7783 7970 7794 8090 8128
subst 7783 7794 7785 7968 8129
subst 7783 7785 2165 7791 8130
subst 7782 7775 2165 8131 8126
* 3808 1
= 8133 7654
= 1 7778
= 7778 1
* 362 246
* 8137 2165
* 449 223
* 8139 3808
* 1 3808
= 8140 8141
* 449 1
= 8143 7712
spec 66 362 1350
spec 8144 246 8145
refl 8138
law 8147
subst 8142 8137 2165 8146 8148
= 1 8140
* 8139 1
* 449 234
= 8151 8152
* 501 5
* 8154 1
* 501 59
= 8155 8156
all 8157
spec 86 362 1350
spec 8158 246 8159
spec 8153 2165 8160
subst 8150 8138 7776 8161 8148
subst 8136 8138 7594 8149 8162
refl 7776
law 8164
subst 8135 7776 7594 8163 8165
refl 7595
law 8167
subst 8134 7594 7776 8166 8168
subst 7780 2165 7775 8132 8169
* 7627 1
* 2749 8171
* 7781 8143
= 8172 8173
* 2795 59
* 501 1
* 231 8176
= 8175 8177
all 8178
* 226 17
* 8180 59
* 521 70
= 8181 8182
all 8183
all 8184
spec 668 168 1350
spec 8185 362 8186
spec 8179 7636 8187
spec 8174 7637 8188
subst 7774 7777 7595 8170 8189
refl 7658
law 8191
subst 7773 7658 7595 8190 8192
refl 7652
law 8194
subst 7772 7595 7658 8193 8195
subst 7657 7660 7643 7770 8196
+ 7649 1
= 7650 8198
refl 7648
law 8200
subst 8199 7593 7596 1350 8201
subst 7651 7652 7643 8197 8202
+ 7629 1
* 3809 8204
+ 7649 7748
= 8205 8206
* 7617 8
+ 7618 7754
= 8208 8209
all 8210
spec 74 2166 1350
spec 8211 7638 8212
spec 8207 1 8213
subst 7646 7648 7643 8203 8214
mp 7644 7645 8215
intro 8216
mp 7635 7640 8217
intro 8218
mp 7626 1350 8219
intro 8220
gen 8221
mp 7599 7615 8222
intro 8223
dne 8224
mp 7592 1350 8225
intro 8226
gen 8227
mp 7486 7583 8228
intro 8229
dne 8230
mp 7483 1350 8231
intro 8232
gen 8233
mp 218 1350 8234
intro 8235
dne 8236
intro 8237
intro 8238
intro 8239
intro 8240
gen 8241
gen 8242
gen 8243
gen 8244
mp 710 7473 8245
intro 8246
* 5549 69
= 8248 1
* 112 83
* 112 69
* 127 8251
= 8252 1
* 112 5879
* 146 148
= 1 8255
spec 7853 70 7854
refl 664
law 8258
subst 8256 664 8254 8257 8259
= 8252 5426
= 8251 1
* 17 148
= 1 8263
= 8263 1
= 8263 70
refl 5879
law 8267
subst 8266 70 6913 7037 8268
subst 8265 7416 7279 7437 8269
subst 8264 5879 7279 8270 8268
* 17 64
= 7823 1
* 1 69
= 7832 59
refl 8274
law 8276
subst 8275 69 5576 7184 8277
* 6913 5
spec 7029 5 7030
* 70 5
= 7844 6913
refl 8281
law 8283
subst 8282 70 6913 7037 8284
= 1 7844
spec 7012 5 7042
subst 8286 8281 8272 8287 8284
subst 8273 8281 8279 8285 8288
subst 8273 8279 8274 8280 8289
subst 8273 8274 7279 8278 8290
= 8251 606
refl 83
law 8293
subst 8292 59 64 7005 8294
subst 8262 8272 7279 8291 8295
subst 8262 7279 5879 8271 8296
refl 8250
law 8298
subst 8261 83 5879 8297 8299
subst 8253 8254 664 8260 8300
spec 6280 59 6283
subst 8249 8250 664 8301 8302
gen 8303
gen 8304
gen 8305
gen 8306
mp 669 8247 8307
intro 8308
spec 651 1 1350
mp 597 8310 1350
* 168 1
* 17 1361
s 8313
= 8312 8314
imp 8315 89
all 8316
imp 8317 89
s 59
* 6 8319
= 8320 655
spec 8316 8319 1350
s 64
* 193 8323
* 1 1
* 1 8325
s 8326
= 8324 8327
subst 2436 5 193 1350 2438
* 6 5
s 8330
* 2420 8331
= 8332 1
+ 8325 8326
+ 8325 8334
+ 8325 8335
+ 1 8336
+ 1 8337
+ 1 8338
+ 51 8339
+ 51 8340
* 193 193
* 193 8342
s 8343
* 6 1130
s 8345
= 1 8346
= 8346 1
+ 8340 51
+ 653 654
+ 653 8350
+ 653 8351
+ 5 8352
+ 5 8353
+ 5 8354
+ 51 8355
+ 8356 51
= 8357 1
+ 8339 51
+ 51 8359
+ 8355 51
+ 51 8361
= 8362 415
= 8361 1
+ 51 8338
+ 1 8365
spec 6409 8338 6411
+ 8338 51
+ 1 8368
+ 8354 51
+ 5 8370
= 8371 8
= 8370 1
+ 51 8337
+ 1 8374
spec 6409 8337 6411
+ 8337 51
+ 1 8377
+ 8353 51
+ 5 8379
= 8380 8
= 8379 1
+ 51 8336
+ 1 8383
spec 6409 8336 6411
+ 8336 51
+ 1 8386
+ 8352 51
+ 5 8388
= 8389 8
= 8388 1
+ 51 8335
+ 8325 8392
+ 653 415
+ 653 1
+ 51 8395
= 8394 8396
+ 1361 8
+ 5 1362
= 8398 8399
all 8400
spec 34 8325 1350
spec 8401 51 8402
spec 8397 8335 8403
+ 8335 51
+ 8325 8405
+ 8351 51
+ 653 8407
= 8408 8395
= 8407 1
+ 51 8334
+ 8325 8411
spec 8397 8334 8403
+ 8334 51
+ 8325 8414
+ 8350 51
+ 653 8416
= 8417 8395
= 8416 1
+ 51 8326
+ 8325 8420
spec 8397 8326 8403
+ 8326 51
+ 8325 8423
+ 654 51
+ 653 8425
= 8426 8395
+ 654 1
+ 1 654
= 8428 8429
spec 15 8326 1350
spec 8430 51 8431
refl 8424
law 8433
subst 8427 8423 8420 8432 8434
+ 8350 1
+ 653 8428
= 8436 8437
+ 1361 5
+ 8439 1
= 8440 8398
all 8441
spec 23 8325 1350
spec 8442 8326 8443
spec 8438 51 8444
subst 8419 8424 8421 8435 8445
subst 8419 8421 8411 8422 8446
refl 8415
law 8448
subst 8418 8414 8411 8447 8449
+ 8351 1
+ 653 8436
= 8451 8452
spec 8442 8334 8443
spec 8453 51 8454
subst 8410 8415 8412 8450 8455
subst 8410 8412 8392 8413 8456
refl 8406
law 8458
subst 8409 8405 8392 8457 8459
+ 8352 1
+ 653 8451
= 8461 8462
spec 8442 8335 8443
spec 8463 51 8464
subst 8391 8406 8393 8460 8465
subst 8391 8393 8383 8404 8466
refl 8387
law 8468
subst 8390 8386 8383 8467 8469
+ 8353 1
+ 5 8461
= 8471 8472
spec 22 8336 4860
spec 8473 51 8474
subst 8382 8387 8384 8470 8475
subst 8382 8384 8374 8385 8476
refl 8378
law 8478
subst 8381 8377 8374 8477 8479
+ 8354 1
+ 5 8471
= 8481 8482
spec 22 8337 4860
spec 8483 51 8484
subst 8373 8378 8375 8480 8485
subst 8373 8375 8365 8376 8486
refl 8369
law 8488
subst 8372 8368 8365 8487 8489
+ 8355 1
+ 5 8481
= 8491 8492
spec 22 8338 4860
spec 8493 51 8494
subst 8364 8369 8366 8490 8495
subst 8364 8366 8340 8367 8496
refl 8360
law 8498
subst 8363 8359 8340 8497 8499
+ 8356 1
+ 51 8491
= 8501 8502
spec 6960 8339 6961
spec 8503 51 8504
subst 8358 8360 8341 8500 8505
s 8340
= 1 8357
+ 8340 0
s 8509
+ 8356 0
s 8511
= 8512 193
add0 8340
law 8514
refl 8510
law 8516
subst 8513 8509 8340 8515 8517
addS 8340 0
law 8519
subst 8358 8510 8507 8518 8520
refl 8349
law 8522
subst 8508 8349 8507 8521 8523
= 8346 193
= 8345 1
+ 1 8325
+ 1 8527
+ 51 8528
* 415 8529
+ 5 653
+ 5 8531
+ 51 8532
* 5080 8533
= 8534 1
+ 1 8335
+ 8529 8536
+ 5 8351
+ 8533 8538
= 8539 1
+ 8528 8536
+ 51 8541
+ 8532 8538
+ 51 8543
= 8544 415
= 8543 1
+ 8527 8536
+ 1 8547
+ 8531 8538
+ 5 8549
= 8550 8
= 8549 1
+ 8325 8536
+ 1 8553
+ 653 8538
+ 5 8555
= 8556 8
+ 653 8
+ 5 8395
= 8558 8559
spec 8401 1 8402
spec 8560 8335 8561
refl 8554
law 8563
subst 8557 8553 8337 8562 8564
+ 8531 1
= 8566 8559
spec 22 8325 4860
spec 8567 8536 8568
subst 8552 8554 8338 8565 8569
refl 8548
law 8571
subst 8551 8547 8338 8570 8572
+ 8532 1
+ 5 8566
= 8574 8575
spec 22 8527 4860
spec 8576 8536 8577
subst 8546 8548 8339 8573 8578
refl 8542
law 8580
subst 8545 8541 8339 8579 8581
+ 8533 1
+ 51 8574
= 8583 8584
spec 6960 8528 6961
spec 8585 8536 8586
subst 8540 8542 8340 8582 8587
* 51 8529
* 1 8529
+ 8589 8590
* 51 8533
* 5 8533
+ 8592 8593
= 8594 1
+ 8529 8590
+ 8533 8593
= 8597 8583
= 8593 1
* 1 8528
+ 52 8600
* 5 8532
+ 4912 8602
= 8603 1
+ 1 8600
+ 5 8602
= 8606 8
= 8602 1
* 1 8527
+ 8325 8609
* 5 8531
+ 653 8611
= 8612 8395
* 5 8
+ 653 59
= 8614 8615
spec 73 1 4966
spec 8616 8325 8617
refl 8610
law 8619
subst 8613 8609 8334 8618 8620
spec 8616 8527 8617
subst 8608 8610 8335 8621 8622
refl 8605
law 8624
subst 8607 8600 8335 8623 8625
+ 1 8602
= 8603 8627
refl 8601
law 8629
subst 8628 52 1 4974 8630
subst 8604 8605 8536 8626 8631
spec 4981 8528 4982
subst 8599 8601 8536 8632 8633
refl 8596
law 8635
subst 8598 8590 8536 8634 8636
+ 1 8593
= 8594 8638
= 8592 1
* 51 8528
+ 1517 8641
* 51 8532
+ 1517 8643
= 8644 1
+ 51 8641
+ 51 8643
= 8647 415
= 8643 1
* 51 8527
+ 55 8650
* 51 8531
+ 343 8652
= 8653 1
+ 1 8650
+ 5 8652
= 8656 8
= 8652 1
* 51 8325
+ 55 8659
* 51 653
+ 343 8661
= 8662 1
+ 1 8659
+ 5 8661
= 8665 8
spec 56 8325 1350
refl 8664
law 8668
subst 8666 8659 8325 8667 8669
+ 1 8661
= 8662 8671
refl 8660
law 8673
subst 8672 55 1 1440 8674
subst 8663 8664 8527 8670 8675
spec 6377 1 6378
spec 6376 8325 8677
subst 8658 8660 8527 8676 8678
refl 8655
law 8680
subst 8657 8650 8527 8679 8681
+ 1 8652
= 8653 8683
refl 8651
law 8685
subst 8684 55 1 1440 8686
subst 8654 8655 8528 8682 8687
spec 6376 8527 8677
subst 8649 8651 8528 8688 8689
refl 8646
law 8691
subst 8648 8641 8528 8690 8692
+ 1 8643
= 8644 8694
refl 8642
law 8696
subst 8695 1517 51 1600 8697
subst 8645 8646 8529 8693 8698
spec 7105 8528 7106
subst 8640 8642 8529 8699 8700
refl 8591
law 8702
subst 8639 8589 8529 8701 8703
subst 8595 8596 8537 8637 8704
spec 5084 1 5085
spec 5083 8529 8706
subst 8535 8591 8537 8705 8707
subst 8535 8537 8340 8588 8708
* 415 8342
* 5080 1130
= 8711 5081
= 1130 1
* 415 415
* 5080 5080
= 8715 1
+ 415 8527
spec 6959 8527 7551
* 1 415
+ 7103 8719
* 51 5080
* 5 5080
+ 8721 8722
= 8723 1
+ 415 8719
+ 5080 8722
= 8726 6958
= 8722 1
+ 52 8325
+ 4912 653
+ 1 653
= 8730 8731
refl 8729
law 8733
subst 8732 52 1 4974 8734
spec 4981 1 4982
subst 8728 8729 8527 8735 8736
refl 8725
law 8738
subst 8727 8719 8527 8737 8739
+ 1 8722
= 8723 8741
= 8721 1
+ 1517 343
= 8744 1
+ 51 55
+ 51 343
= 8747 415
refl 8746
law 8749
subst 8748 55 1 1440 8750
+ 1 343
= 8744 8752
refl 7104
law 8754
subst 8753 1517 51 1600 8755
subst 8745 8746 415 8751 8756
spec 7105 1 7106
subst 8743 7104 415 8757 8758
refl 8720
law 8760
subst 8742 7103 415 8759 8761
subst 8724 8725 8717 8740 8762
spec 5083 415 8706
subst 8716 8720 8717 8763 8764
subst 8716 8717 8529 8718 8765
* 415 193
* 5080 6
= 8768 5081
refl 8767
law 8770
subst 8769 193 415 7572 8771
* 1 6
= 1130 8773
refl 8342
law 8775
subst 8774 193 415 7572 8776
subst 8713 8767 8714 8772 8777
subst 8713 8714 8529 8766 8778
refl 8710
law 8780
subst 8712 8342 8529 8779 8781
* 1 1130
= 8345 8783
refl 8343
law 8785
subst 8784 193 415 7572 8786
subst 8526 8710 8530 8782 8787
subst 8526 8530 8340 8709 8788
refl 8344
law 8790
subst 8525 8343 8340 8789 8791
subst 8348 8507 8349 8524 8792
subst 8348 8349 8341 8506 8793
subst 8347 8344 8341 8794 8791
+ 51 415
+ 51 8527
* 8796 8797
+ 51 5080
+ 51 8531
* 8799 8800
= 8801 1
+ 1 8536
+ 51 8803
+ 8797 8804
+ 5 8538
+ 51 8806
+ 8800 8807
= 8808 1
+ 8527 8804
+ 51 8810
+ 8531 8807
+ 51 8812
= 8813 415
= 8812 1
+ 8325 8804
+ 1 8816
+ 653 8807
+ 5 8818
= 8819 8
= 8818 1
+ 8325 8803
+ 51 8822
+ 653 8806
+ 51 8824
= 8825 415
= 8824 1
spec 8560 8536 8561
subst 8827 8554 8338 8565 8828
refl 8823
law 8830
subst 8826 8822 8338 8829 8831
spec 8397 8803 8403
subst 8821 8823 8365 8832 8833
refl 8817
law 8835
subst 8820 8816 8365 8834 8836
spec 8567 8804 8568
subst 8815 8817 8366 8837 8838
subst 8815 8366 8340 8367 8839
refl 8811
law 8841
subst 8814 8810 8340 8840 8842
+ 8800 1
+ 51 8566
= 8844 8845
spec 6960 8527 6961
spec 8846 8804 8847
subst 8809 8811 8341 8843 8848
* 51 8797
* 415 8797
+ 8850 8851
* 51 8800
* 5080 8800
+ 8853 8854
= 8855 1
+ 8797 8851
+ 8800 8854
= 8858 8844
= 8854 1
+ 1 8334
+ 8797 8861
+ 5 8350
+ 8800 8863
= 8864 1
+ 8527 8861
+ 51 8866
+ 8531 8863
+ 51 8868
= 8869 415
= 8868 1
+ 8325 8861
+ 1 8872
+ 653 8863
+ 5 8874
= 8875 8
spec 8560 8334 8561
refl 8873
law 8878
subst 8876 8872 8536 8877 8879
spec 8567 8861 8568
subst 8871 8873 8803 8880 8881
refl 8867
law 8883
subst 8870 8866 8803 8882 8884
spec 8846 8861 8847
subst 8865 8867 8804 8885 8886
* 1 8797
+ 8850 8888
* 5 8800
+ 8853 8890
= 8891 1
+ 8797 8888
+ 8800 8890
= 8894 8844
= 8890 1
+ 52 8609
+ 4912 8611
= 8898 1
+ 1 8609
+ 5 8611
= 8901 8
refl 8900
law 8903
subst 8902 8609 8334 8618 8904
+ 1 8611
= 8898 8906
refl 8897
law 8908
subst 8907 52 1 4974 8909
subst 8899 8900 8861 8905 8910
spec 4981 8527 4982
subst 8896 8897 8861 8911 8912
refl 8893
law 8914
subst 8895 8888 8861 8913 8915
+ 1 8890
= 8891 8917
= 8853 1
+ 1517 8650
+ 1517 8652
= 8921 1
+ 51 8650
+ 51 8652
= 8924 415
refl 8923
law 8926
subst 8925 8650 8527 8679 8927
= 8921 8683
refl 8920
law 8930
subst 8929 1517 51 1600 8931
subst 8922 8923 8797 8928 8932
spec 7105 8527 7106
subst 8919 8920 8797 8933 8934
refl 8889
law 8936
subst 8918 8850 8797 8935 8937
subst 8892 8893 8862 8916 8938
spec 5083 8797 8706
subst 8860 8889 8862 8939 8940
subst 8860 8862 8804 8887 8941
refl 8857
law 8943
subst 8859 8851 8804 8942 8944
+ 1 8854
= 8855 8946
refl 8852
law 8948
subst 8947 8850 8797 8935 8949
subst 8856 8857 8805 8945 8950
* 8799 1
+ 55 5081
= 8952 8953
spec 5084 415 5085
spec 8954 8797 8955
subst 8802 8852 8805 8951 8956
subst 8802 8805 8341 8849 8957
* 193 1
s 8959
* 8796 8960
* 8799 8331
= 8962 8952
= 8331 1
+ 8527 51
+ 8531 51
= 8966 1
+ 51 8325
+ 1 8968
spec 6409 8325 6411
+ 8325 51
+ 1 8971
+ 653 51
+ 5 8973
= 8974 8
= 8395 8731
spec 15 8325 1350
spec 8976 51 8977
refl 8972
law 8979
subst 8975 8971 8968 8978 8980
spec 8567 51 8568
subst 8967 8972 8969 8981 8982
subst 8967 8969 8797 8970 8983
s 8527
= 1 8966
+ 8527 0
s 8987
+ 8531 0
s 8989
= 8990 193
add0 8527
law 8992
refl 8988
law 8994
subst 8991 8987 8527 8993 8995
addS 8527 0
law 8997
subst 8967 8988 8985 8996 8998
refl 8965
law 9000
subst 8986 8965 8985 8999 9001
= 8331 193
= 8330 1
* 415 1
* 5080 5
= 9006 1
+ 55 8325
+ 343 653
= 9009 8731
refl 9008
law 9011
subst 9010 55 1 1440 9012
spec 5083 1 8706
subst 9007 9008 8527 9013 9014
= 8330 64
refl 8959
law 9017
subst 9016 193 415 7572 9018
subst 9004 9005 8527 9015 9019
refl 8960
law 9021
subst 9003 8959 8527 9020 9022
subst 8964 8985 8965 9002 9023
subst 8964 8965 8797 8984 9024
refl 8961
law 9026
subst 8963 8960 8797 9025 9027
* 1 8331
= 8332 9029
s 193
= 2420 1
+ 415 51
+ 5080 51
= 9034 1
+ 51 1627
+ 51 7523
= 9037 415
refl 9036
law 9039
subst 9038 1627 415 7556 9040
spec 6959 51 7551
subst 9035 9036 8796 9041 9042
s 415
= 1 9034
+ 415 0
s 9046
+ 5080 0
s 9048
= 9049 193
add0 415
law 9051
refl 9047
law 9053
subst 9050 9046 415 9052 9054
addS 415 0
law 9056
subst 9035 9047 9044 9055 9057
refl 9033
law 9059
subst 9045 9033 9044 9058 9060
= 2420 193
refl 9031
law 9063
subst 9062 193 415 7572 9064
subst 9032 9044 9033 9061 9065
subst 9032 9033 8796 9043 9066
* 9031 8960
refl 9068
law 9069
subst 9030 9031 8796 9067 9070
subst 8333 8961 8798 9028 9071
subst 8333 8798 8341 8958 9072
subst 8333 8341 8344 8795 9073
subst 8328 193 5 8329 9074
mp 8321 8322 9075
intro 9076
mp 8318 1350 9077
intro 9078
gen 9079
mp 196 8311 9080
intro 9081
dne 9082
intro 9083
gen 9084
mp 661 8309 9085
intro 9086
spec 198 1 1350
= 0 1
imp 9089 89
imp 597 9090
spec 189 0 1350
spec 9091 1 9092
mp 597 9093 1350
subst 1131 1 0 1350 1359
mp 9089 9094 9095
intro 9096
mp 192 9088 9097
intro 9098
gen 9099
mp 652 9087 9100
intro 9101
= 8 246
imp 9103 89
all 9104
imp 9105 89
imp 9106 636
imp 597 9107
all 9108
imp 9109 640
imp 9110 89
imp 9111 89
imp 597 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 648 9117
all 9118
= 8 0
imp 9120 89
all 9121
imp 9122 89
imp 9123 636
imp 597 9124
all 9125
imp 9126 200
imp 9127 89
imp 9128 89
imp 597 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
ind 648
= 59 168
imp 9136 89
all 9137
imp 9138 89
imp 9123 9139
imp 597 9140
all 9141
imp 102 89
imp 9142 9143
imp 9144 89
imp 9145 89
imp 419 9146
imp 9147 89
spec 9132 193 1350
mp 419 1350 7488
= 415 0
imp 9151 89
all 9152
imp 9153 89
spec 181 0 1350
imp 108 597
imp 593 9156
all 9157
spec 125 51 1350
spec 9158 1 9159
spec 9157 0 9160
mp 597 9161 1350
mp 9123 9162 1350
mp 9154 9155 9163
intro 9164
dne 9165
intro 9166
intro 9167
gen 9168
mp 9142 1350 9169
mp 102 9170 4185
intro 9171
mp 9145 9150 9172
intro 9173
mp 9148 9149 9174
intro 9175
mp 9134 9135 9176
= 8 223
imp 9178 89
all 9179
imp 9180 89
imp 9181 636
imp 597 9182
all 9183
imp 853 89
imp 9184 9185
imp 9186 89
imp 9187 89
imp 597 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
* 5 168
= 415 9194
imp 9195 89
all 9196
imp 9197 89
* 17 246
= 59 9199
imp 9200 89
all 9201
imp 9202 89
imp 9106 9203
imp 597 9204
all 9205
= 113 9194
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 9206 9211
imp 9212 89
imp 9213 89
imp 9198 9214
imp 9215 89
spec 9191 8773 1350
= 415 168
imp 9218 89
all 9219
imp 9220 89
spec 604 1 1350
spec 603 6 9222
mp 597 9223 1350
spec 419 5 1350
mp 9221 9224 9225
mp 9198 1350 9226
= 1 168
imp 9228 89
= 70 112
imp 9230 89
all 9231
imp 9232 89
= 70 148
imp 9234 89
all 9235
imp 9236 89
imp 9233 9237
spec 617 1 1350
spec 616 5 9239
spec 9238 168 9240
imp 677 725
imp 597 9242
spec 9243 1 1350
mp 597 9244 1350
spec 619 17 6793
spec 209 168 6791
mp 9106 9247 1350
mp 9229 9248 1350
mp 263 9246 9249
mp 632 9245 9250
mp 636 9241 9251
mp 9203 1350 9252
intro 9253
= 64 9194
spec 9201 5 1350
= 6913 9199
subst 1131 1 168 1350 1359
* 1 246
= 251 9259
spec 66 168 1350
spec 9260 5 9261
subst 9257 168 1 9258 9262
mp 9255 9256 9263
intro 9264
mp 9203 1350 9265
intro 9266
mp 9229 9254 9267
intro 9268
dne 9269
intro 9270
intro 9271
gen 9272
mp 9206 1350 9273
= 8 9194
imp 9275 89
all 9276
imp 9277 89
spec 3324 1 3325
spec 4365 8773 9279
mp 121 9280 1350
spec 627 1 1350
spec 626 6 9282
mp 9221 9283 9225
mp 9278 9281 9284
mp 9210 9274 9285
intro 9286
mp 9213 9227 9287
intro 9288
mp 9216 9217 9289
intro 9290
intro 9291
mp 121 1350 1350
intro 9293
intro 9294
mp 641 1350 9295
intro 9296
dne 9297
mp 121 9292 9298
intro 9299
mp 639 1350 1350
intro 9301
intro 9302
mp 641 1350 9303
intro 9304
dne 9305
mp 639 9300 9306
intro 9307
mp 642 1350 1350
intro 9309
intro 9310
mp 644 1350 9311
intro 9312
dne 9313
mp 642 9308 9314
intro 9315
mp 644 1350 3507
intro 9317
dne 9318
mp 597 9316 9319
intro 9320
mp 645 9321 1350
mp 9193 1350 9322
intro 9323
gen 9324
mp 647 1350 9325
intro 9326
dne 9327
intro 9328
gen 9329
mp 9119 9177 9330
gen 9331
mp 650 9102 9332
intro 9333
+ 4915 1
= 9335 69
imp 9336 89
all 9337
imp 9338 89
= 25 4915
imp 9340 89
all 9341
imp 9342 89
= 113 5763
imp 9344 89
all 9345
imp 9346 89
+ 5763 1
= 9348 5
imp 9349 89
all 9350
imp 9351 89
imp 9352 121
imp 9347 9353
spec 4366 4912 4367
spec 9354 59 9355
= 5 4912
imp 2398 121
spec 110 5 1350
spec 9358 4912 9359
= 1 4915
refl 4912
law 9362
subst 9361 4912 5 4938 9363
mp 9357 9360 9364
mp 9343 9356 9365
= 9348 148
imp 9367 89
all 9368
imp 9369 89
imp 597 9370
imp 6600 9371
= 147 5774
imp 9373 89
all 9374
imp 9375 89
imp 108 9376
imp 4416 9377
all 9378
= 3039 112
imp 9380 89
all 9381
imp 9382 89
* 225 17
+ 9384 1
= 9385 148
imp 9386 89
all 9387
imp 9388 89
imp 108 9389
imp 9383 9390
all 9391
all 9392
spec 157 5 1350
spec 9393 5 9394
spec 9379 51 9395
spec 9372 1 9396
mp 3542 9397 3544
mp 597 9398 1350
mp 9339 9366 9399
intro 9400
gen 9401
gen 9402
mp 628 9334 9403
intro 9404
+ 7525 1
= 9406 7523
imp 9407 89
all 9408
imp 9409 89
= 5642 18
imp 9411 89
all 9412
imp 9413 89
imp 9414 4363
all 9415
spec 166 5 1350
spec 9416 1 9417
spec 164 51 9418
= 169 7523
imp 9420 89
all 9421
imp 9422 89
= 9406 168
imp 9424 89
all 9425
imp 9426 89
+ 5926 1
= 9428 246
imp 9429 89
all 9430
imp 9431 89
= 9428 5
imp 9433 89
all 9434
imp 9435 89
imp 1663 9436
imp 9432 9437
+ 5093 1
= 9439 17
imp 9440 89
all 9441
imp 9442 89
= 9439 5
imp 9444 89
all 9445
imp 9446 89
imp 108 9447
imp 9443 9448
all 9449
spec 125 7523 1350
spec 9450 6 9451
spec 9438 1627 9452
= 7523 6
imp 7527 9436
spec 110 7523 1350
spec 9455 6 9456
refl 6
law 9458
subst 9228 6 5080 7544 9459
subst 7527 5080 6 9460 7524
mp 9454 9457 9461
mp 9427 9453 9462
= 7 7523
imp 9464 89
all 9465
imp 9466 89
= 386 168
imp 9468 89
all 9469
imp 9470 89
imp 186 1663
imp 9471 9472
spec 1672 193 1673
spec 9473 1627 9474
mp 173 9475 1350
= 193 1627
imp 7554 186
spec 110 193 1350
spec 9478 1627 9479
subst 7557 1627 415 7556 7570
subst 7554 415 1627 9481 7572
mp 9477 9480 9482
mp 9467 9476 9483
mp 9423 9463 9484
mp 9410 9419 9485
intro 9486
gen 9487
gen 9488
mp 621 9405 9489
intro 9490
= 5426 662
imp 9492 89
all 9493
imp 9494 89
* 112 64
= 9496 69
spec 9493 64 1350
* 127 5576
= 9499 1
* 606 5
* 5774 17
= 9502 6913
refl 9501
law 9504
subst 9503 606 17 1350 9505
= 1 9502
spec 6281 1 6282
spec 5809 5 9508
subst 9507 9501 9496 9509 9505
subst 9500 9501 69 9506 9510
mp 9497 9498 9511
intro 9512
mp 9495 1350 9513
intro 9514
gen 9515
mp 609 1350 9516
intro 9517
dne 9518
intro 9519
gen 9520
gen 9521
gen 9522
mp 618 9491 9523
intro 9524
+ 1517 1
= 9526 69
imp 9527 89
all 9528
imp 9529 89
= 415 1517
imp 9531 89
all 9532
imp 9533 89
= 9526 5
imp 9535 89
all 9536
imp 9537 89
imp 9538 597
imp 9534 9539
spec 9158 1517 9159
spec 9540 59 9541
= 51 1517
= 51 1
imp 9544 597
spec 110 51 1350
spec 9545 1517 9546
= 1 1517
refl 1517
law 9549
subst 9548 1517 51 1600 9550
mp 9543 9547 9551
mp 9534 9542 9552
= 9526 148
imp 9554 89
all 9555
imp 9556 89
imp 597 9557
imp 787 9558
= 4435 5774
imp 9560 89
all 9561
imp 9562 89
imp 108 9563
imp 673 9564
all 9565
spec 4450 5 4451
spec 9566 51 9567
spec 9559 1 9568
mp 593 9569 1350
mp 597 9570 1350
mp 9530 9553 9571
intro 9572
intro 9573
gen 9574
gen 9575
mp 605 9525 9576
intro 9577
= 224 1710
imp 9579 89
all 9580
imp 9581 89
+ 1715 127
= 17 9583
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 9582 9588
imp 9589 89
imp 9590 89
imp 1704 9591
imp 9592 89
imp 9593 89
imp 357 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
= 386 1710
imp 9603 89
all 9604
imp 9605 89
+ 1715 112
= 17 9607
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 9606 9612
imp 9613 89
imp 9614 89
imp 1704 9615
imp 9616 89
imp 9617 89
imp 357 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 104
imp 9602 9627
all 9628
all 9629
imp 587 9630
all 9631
imp 361 465
all 9633
all 9634
= 224 344
imp 9636 89
all 9637
imp 9638 89
+ 349 127
= 17 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9639 9645
imp 9646 89
imp 9647 89
imp 9635 9648
imp 9649 89
imp 9650 89
imp 357 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9635 399
imp 9660 89
imp 9661 89
imp 357 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9670 104
imp 9659 9671
all 9672
all 9673
ind 587
imp 361 517
all 9676
all 9677
imp 9678 399
imp 9679 89
imp 9680 89
imp 357 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 411
spec 413 17 1350
spec 9690 1 9691
mp 9670 9692 1350
subst 1131 1 51 9693 1359
spec 9690 5 9691
mp 9659 9695 1350
subst 2398 51 1 9694 9696
intro 9697
intro 9698
gen 9699
gen 9700
mp 9674 9675 9701
imp 2087 1755
all 9703
all 9704
= 386 3144
imp 9706 89
all 9707
imp 9708 89
+ 3149 112
= 17 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9709 9715
imp 9716 89
imp 9717 89
imp 9705 9718
imp 9719 89
imp 9720 89
imp 357 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
= 17 5418
imp 9730 89
imp 9729 9731
imp 9732 89
imp 9733 89
all 9734
= 386 1764
imp 9736 89
all 9737
imp 9738 89
+ 1769 112
= 17 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9739 9745
imp 9746 89
imp 9747 89
imp 1758 9748
imp 9749 89
imp 9750 89
imp 357 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 3359 1891
all 9760
all 9761
= 386 3342
imp 9763 89
all 9764
imp 9765 89
+ 3347 112
= 17 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9766 9772
imp 9773 89
imp 9774 89
imp 9762 9775
imp 9776 89
imp 9777 89
imp 357 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
= 5 4743
imp 9787 89
imp 9786 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9759 9793
imp 448 1891
all 9795
all 9796
imp 9797 485
imp 9798 89
imp 9799 89
imp 357 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 500 1943
all 9809
all 9810
imp 9811 536
imp 9812 89
imp 9813 89
imp 357 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
= 5 5090
imp 9823 89
imp 9822 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9808 9829
all 9830
spec 558 112 1350
spec 9831 17 9832
spec 9794 5 9833
mp 9602 9834 1350
= 17 4743
imp 9836 89
imp 9786 9837
imp 9838 89
imp 9839 89
all 9840
= 224 1764
imp 9842 89
all 9843
imp 9844 89
+ 1769 127
= 17 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9845 9851
imp 9852 89
imp 9853 89
imp 1758 9854
imp 9855 89
imp 9856 89
imp 357 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 1830 89
imp 1894 9866
imp 9867 89
imp 9868 89
imp 357 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 2197 1943
all 9878
all 9879
* 1259 5
s 9881
= 386 9882
imp 9883 89
all 9884
imp 9885 89
* 1 9882
+ 9887 112
= 17 9888
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
imp 9886 9893
imp 9894 89
imp 9895 89
imp 9880 9896
imp 9897 89
imp 9898 89
imp 357 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 9824
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9877 9912
imp 448 1943
all 9914
all 9915
imp 9916 485
imp 9917 89
imp 9918 89
imp 357 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
* 5 2235
s 9928
+ 9929 1
= 9930 368
imp 9931 89
all 9932
imp 9933 89
+ 373 9928
= 127 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 9934 9940
imp 9941 89
imp 292 9942
imp 500 9943
all 9944
all 9945
imp 9946 536
imp 9947 89
imp 9948 89
imp 357 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
= 5 7712
imp 9958 89
imp 9957 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9927 9964
all 9965
spec 558 127 1350
spec 9966 112 9967
spec 9913 5 9968
mp 9865 9969 1350
= 112 17
= 4762 1
mp 9836 1350 1350
intro 9973
intro 9974
mp 9838 1350 9975
intro 9976
dne 9977
subst 4730 17 4743 9978 4737
= 4762 5090
= 224 3342
imp 9981 89
all 9982
imp 9983 89
+ 3347 127
= 17 9985
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9984 9990
imp 9991 89
imp 9992 89
imp 9762 9993
imp 9994 89
imp 9995 89
imp 357 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
= 3142 9882
imp 10005 89
all 10006
imp 10007 89
+ 9887 225
= 17 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10008 10014
imp 10015 89
imp 10016 89
imp 9880 10017
imp 10018 89
imp 10019 89
imp 357 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 9907 2398
imp 10028 10029
= 169 1927
imp 10031 89
all 10032
imp 10033 89
imp 10034 9943
all 10035
all 10036
* 1304 5
s 10038
= 224 10039
imp 10040 89
all 10041
imp 10042 89
* 1 10039
+ 10044 127
= 17 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10043 10050
imp 10051 89
imp 10052 89
imp 10037 10053
imp 10054 89
imp 10055 89
imp 357 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
= 386 10039
imp 10065 89
all 10066
imp 10067 89
+ 10044 112
= 17 10069
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 10068 10074
imp 10075 89
imp 10076 89
imp 10037 10077
imp 10078 89
imp 10079 89
imp 357 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 104
imp 10064 10089
all 10090
spec 10091 5 1350
spec 10030 1 10092
= 112 1020
imp 10094 89
imp 10004 10095
mp 10004 1350 1350
intro 10097
intro 10098
mp 10096 1350 10099
intro 10100
dne 10101
mp 10004 10093 10102
mp 9786 1350 1350
intro 10104
intro 10105
mp 9838 1350 10106
intro 10107
dne 10108
mp 9786 10103 10109
refl 1020
law 10111
subst 9980 5 1 10110 10112
subst 9972 4743 17 9979 10113
mp 10094 1350 1350
intro 10115
intro 10116
mp 10096 1350 10117
intro 10118
dne 10119
subst 4015 1020 17 10114 10120
mp 9971 1350 10121
intro 10122
gen 10123
mp 9841 9970 10124
intro 10125
dne 10126
mp 37 1350 10127
intro 10128
gen 10129
mp 9735 9835 10130
intro 10131
dne 10132
intro 10133
intro 10134
gen 10135
gen 10136
intro 10137
gen 10138
mp 9632 9702 10139
gen 10140
mp 589 9578 10141
intro 10142
imp 9735 89
= 112 4743
imp 10145 89
imp 9786 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
s 8180
= 7 10152
imp 10153 89
all 10154
imp 10155 89
* 1 10152
+ 10157 5
= 112 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10156 10163
imp 10164 89
imp 10165 89
all 10166
imp 1991 89
all 10168
imp 10169 89
all 10170
spec 442 5 1350
spec 10171 1 10172
spec 440 112 10173
= 127 5090
imp 10175 89
imp 9907 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
spec 10179 1 1350
= 127 350
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 348 10187
imp 10188 89
= 362 285
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 283 10194
imp 10195 89
= 362 1747
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
imp 1746 10201
imp 10202 89
imp 10196 10203
imp 2087 10204
all 10205
all 10206
= 169 3144
imp 10208 89
all 10209
imp 10210 89
+ 3149 17
= 127 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 10211 10217
imp 10218 89
imp 10219 89
imp 10207 10220
imp 10221 89
imp 10222 89
imp 10189 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
spec 9784 17 1350
= 342 2060
imp 10230 89
all 10231
imp 10232 89
+ 2065 51
= 112 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
* 366 127
s 10242
= 504 10243
imp 10244 89
all 10245
imp 10246 89
* 1 10243
+ 10248 502
= 225 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10247 10254
imp 10255 89
imp 963 10256
imp 500 10257
all 10258
all 10259
imp 10260 10166
imp 10261 89
imp 10262 89
imp 10241 10263
imp 10264 89
spec 10226 5 1350
mp 10241 1350 1350
= 386 1259
imp 10268 89
all 10269
imp 10270 89
* 2108 225
s 10272
= 1742 10273
imp 10274 89
all 10275
imp 10276 89
* 1 10273
+ 10278 1740
= 362 10279
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 10277 10284
imp 10285 89
imp 2834 10286
imp 10271 10287
* 366 362
s 10289
= 1878 10290
imp 10291 89
all 10292
imp 10293 89
* 1 10290
+ 10295 1876
= 449 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10294 10301
imp 10302 89
imp 820 10303
imp 1834 10304
all 10305
spec 10306 5 1350
spec 10288 1 10307
= 3066 1202
imp 10309 89
all 10310
imp 10311 89
imp 3086 1663
imp 3386 10313
spec 1672 362 1673
spec 10314 444 10315
mp 500 10316 1350
spec 102 362 1350
mp 10312 10317 10318
mp 1701 10308 10319
mp 963 10320 1350
intro 10321
intro 10322
gen 10323
gen 10324
mp 10260 1350 10325
mp 10165 10326 1350
intro 10327
mp 10262 10267 10328
intro 10329
mp 10265 10266 10330
intro 10331
mp 10228 10229 10332
intro 10333
mp 9786 1350 10334
* 1708 17
s 10336
= 365 10337
imp 10338 89
all 10339
imp 10340 89
* 1 10337
+ 10342 363
= 112 10343
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10341 10348
imp 10349 89
= 224 10337
imp 10351 89
all 10352
imp 10353 89
+ 10342 127
= 112 10355
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 10354 10360
imp 10361 89
* 1762 112
s 10363
= 3142 10364
imp 10365 89
all 10366
imp 10367 89
* 1 10364
+ 10369 225
= 127 10370
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
imp 10368 10375
imp 10376 89
= 7 10364
imp 10378 89
all 10379
imp 10380 89
+ 10369 5
= 127 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10381 10387
imp 10388 89
imp 10389 4015
imp 10377 10390
* 1815 127
s 10392
= 169 10393
imp 10394 89
all 10395
imp 10396 89
* 1 10393
+ 10398 17
= 225 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10397 10404
imp 10405 89
= 7 10393
imp 10407 89
all 10408
imp 10409 89
+ 10398 5
= 225 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10410 10416
imp 10417 89
imp 10418 104
imp 10406 10419
all 10420
imp 2834 104
imp 2822 10422
all 10423
all 10424
= 449 314
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 312 10430
imp 10431 89
= 449 326
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 325 10437
imp 10438 89
imp 10439 104
imp 10432 10440
all 10441
all 10442
all 10443
spec 339 17 1350
spec 10444 5 10445
spec 10425 223 10446
spec 10421 112 10447
spec 10391 4743 10448
mp 10362 10449 1350
= 3142 226
imp 10451 89
all 10452
imp 10453 89
= 3340 444
imp 10455 89
all 10456
imp 10457 89
* 444 112
s 10459
= 7 10460
imp 10461 89
all 10462
imp 10463 89
* 1 10460
+ 10465 5
= 127 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10464 10471
imp 10472 89
= 452 10364
imp 10474 89
all 10475
imp 10476 89
+ 10369 450
= 127 10478
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 10477 10483
imp 10484 89
imp 10473 10485
imp 10458 10486
imp 1701 10257
all 10488
spec 10489 127 1350
spec 10487 1 10490
spec 92 223 1350
mp 10454 10491 10492
mp 10165 10493 1350
mp 10350 10450 10494
mp 10145 10335 10495
intro 10496
mp 10148 10182 10497
intro 10498
mp 10181 1350 10499
intro 10500
gen 10501
mp 10167 10174 10502
intro 10503
dne 10504
intro 10505
mp 484 1350 1350
intro 10507
intro 10508
mp 486 1350 10509
intro 10510
dne 10511
mp 484 10506 10512
intro 10513
mp 468 1350 1350
intro 10515
intro 10516
mp 486 1350 10517
intro 10518
dne 10519
mp 468 10514 10520
intro 10521
mp 487 1350 1350
intro 10523
intro 10524
mp 489 1350 10525
intro 10526
dne 10527
mp 487 10522 10528
intro 10529
mp 489 1350 2724
intro 10531
dne 10532
mp 357 10530 10533
intro 10534
mp 490 10535 1350
mp 10151 1350 10536
intro 10537
gen 10538
mp 492 1350 10539
intro 10540
dne 10541
mp 10144 1350 10542
intro 10543
gen 10544
mp 495 1350 10545
intro 10546
dne 10547
intro 10548
gen 10549
gen 10550
gen 10551
mp 559 10143 10552
intro 10553
imp 301 89
all 10555
+ 764 5
= 10557 17
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 325 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
* 193 5
spec 431 10568 1350
spec 10567 17 10569
imp 333 89
all 10571
imp 10572 89
spec 10571 1 1350
= 10557 225
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 325 10579
imp 10580 89
imp 10581 333
* 690 1
+ 10583 5
= 10584 362
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 1793 10589
imp 10590 89
imp 10591 1802
all 10592
= 294 449
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 283 10598
imp 10599 89
= 449 285
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 283 10605
imp 10606 89
imp 10600 10607
all 10608
all 10609
spec 436 112 1350
spec 10610 17 10611
spec 10593 5 10612
spec 10582 1 10613
mp 301 10614 1350
mp 292 10574 10615
intro 10616
mp 10573 1350 10617
intro 10618
gen 10619
mp 10556 10570 10620
intro 10621
dne 10622
gen 10623
gen 10624
gen 10625
mp 443 10554 10626
intro 10627
mp 283 1350 1350
intro 10629
intro 10630
mp 300 1350 10631
intro 10632
dne 10633
mp 283 1350 10634
mp 298 1350 1350
intro 10636
intro 10637
mp 300 1350 10638
intro 10639
dne 10640
spec 316 1 1350
= 225 1
+ 4300 17
= 10644 42
= 764 313
spec 66 279 1350
spec 10646 1 10647
refl 294
law 10649
subst 10645 293 284 10648 10650
= 1 10644
subst 10652 294 127 1350 10650
subst 10643 294 285 10651 10653
mp 286 10642 10654
intro 10655
mp 318 1350 10656
intro 10657
gen 10658
mp 297 10641 10659
intro 10660
dne 10661
mp 289 10635 10662
intro 10663
intro 10664
gen 10665
gen 10666
gen 10667
gen 10668
mp 437 10628 10669
intro 10670
= 264 168
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 263 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 430 10681
all 10682
= 7 168
imp 10684 89
all 10685
imp 10686 89
+ 8312 5
= 10688 0
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10687 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
ind 430
+ 58 0
= 10700 0
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 419 10705
imp 10706 89
spec 10696 0 1350
* 193 0
+ 10709 0
= 10710 0
spec 10702 0 1350
* 6 0
+ 10713 0
= 10714 1
mul0 193
law 10716
add0 10709
law 10718
subst 10715 10709 0 10717 10719
mp 10711 10712 10720
intro 10721
mp 10704 9150 10722
intro 10723
mp 10707 10708 10724
intro 10725
mp 10698 10699 10726
+ 234 5
= 10728 246
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
imp 6578 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
mp 424 1350 1350
intro 10739
intro 10740
mp 426 1350 10741
intro 10742
dne 10743
+ 7701 5
= 10745 223
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 6669 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
= 6 246
imp 10756 89
= 2103 223
imp 10758 89
all 10759
imp 10760 89
+ 234 168
= 10762 246
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10761 10767
imp 10768 89
spec 10753 6 1350
imp 7522 89
= 2109 5
imp 10772 89
all 10773
imp 10774 89
imp 10771 10775
imp 1663 10776
spec 210 6 1350
spec 10777 246 10778
mp 3550 10779 1350
mp 10757 10780 1350
mp 10761 1350 10781
+ 251 6
= 10783 168
spec 10764 1 1350
+ 231 168
= 10786 1
s 264
+ 231 17
s 10789
= 10790 193
refl 10788
law 10792
subst 10791 264 17 1350 10793
addS 251 5
law 10795
subst 10787 10788 168 10794 10796
mp 10784 10785 10797
intro 10798
mp 10766 10782 10799
intro 10800
mp 10769 10770 10801
intro 10802
mp 10755 1350 10803
intro 10804
+ 234 0
= 10806 246
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 4424 10811
imp 10812 89
spec 10753 0 1350
spec 419 112 1350
mp 4424 1350 10815
* 246 193
+ 10817 0
= 10818 168
spec 10808 193 1350
* 223 6
+ 10821 0
= 10822 1
+ 251 246
+ 231 223
= 10825 1
+ 64 1
+ 64 168
= 10827 10828
= 1 223
subst 9228 6 246 1350 9459
refl 246
law 10832
subst 10830 246 6 10831 10833
+ 58 6
refl 10835
law 10836
subst 10829 6 246 10834 10837
subst 10826 10783 168 10797 10838
mulS 246 1
law 10840
add0 10817
law 10842
subst 10823 10817 10824 10841 10843
subst 10823 10824 168 10839 10844
mp 10819 10820 10845
intro 10846
mp 10810 10816 10847
intro 10848
mp 10813 10814 10849
intro 10850
mp 10755 1350 10851
intro 10852
mp 10757 10805 10853
intro 10854
dne 10855
mp 10755 1350 10856
intro 10857
gen 10858
mp 423 10744 10859
intro 10860
dne 10861
intro 10862
mp 263 1350 1350
intro 10864
intro 10865
mp 426 1350 10866
intro 10867
dne 10868
mp 263 10863 10869
mp 10738 1350 10870
intro 10871
gen 10872
mp 429 1350 10873
intro 10874
dne 10875
intro 10876
gen 10877
mp 10683 10727 10878
gen 10879
mp 432 10671 10880
intro 10881
imp 97 419
spec 175 0 1350
spec 10883 1 10884
mp 97 10885 6560
gen 10886
mp 420 10882 10887
intro 10888
= 5 51
= 17 51
= 224 2060
imp 10892 89
all 10893
imp 10894 89
+ 2065 127
= 112 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10895 10901
imp 10902 89
= 112 1
imp 2073 10904
imp 10903 10905
= 169 2022
imp 10907 89
all 10908
imp 10909 89
+ 2027 17
= 127 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10910 10916
imp 10917 89
= 7 2022
imp 10919 89
all 10920
imp 10921 89
+ 2027 5
= 127 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10922 10928
imp 10929 89
imp 10930 104
imp 10918 10931
all 10932
= 362 314
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 312 10938
imp 10939 89
= 362 326
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 325 10945
imp 10946 89
imp 10947 104
imp 10940 10948
all 10949
all 10950
all 10951
spec 339 5 1350
spec 10952 1 10953
spec 337 0 10954
spec 10933 17 10955
spec 10906 51 10956
mp 398 10957 1350
mp 357 10958 1350
intro 10959
mp 398 1350 1350
intro 10961
intro 10962
mp 400 1350 10963
intro 10964
dne 10965
mp 398 10960 10966
intro 10967
mp 385 1350 1350
intro 10969
intro 10970
mp 400 1350 10971
intro 10972
dne 10973
mp 385 10968 10974
intro 10975
mp 401 1350 1350
intro 10977
intro 10978
mp 403 1350 10979
intro 10980
dne 10981
mp 401 10976 10982
intro 10983
mp 403 1350 2724
intro 10985
dne 10986
mp 357 10984 10987
intro 10988
mp 404 10989 1350
mp 10891 1350 10990
intro 10991
gen 10992
mp 406 1350 10993
intro 10994
dne 10995
mp 10890 1350 10996
intro 10997
gen 10998
mp 409 1350 10999
intro 11000
dne 11001
intro 11002
gen 11003
gen 11004
mp 414 10889 11005
intro 11006
+ 764 17
= 11008 225
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 312 11013
imp 11014 89
+ 4477 112
= 11016 362
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 4281 11021
imp 11022 89
= 7 3623
imp 11024 89
all 11025
imp 11026 89
+ 4477 5
= 11028 362
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11027 11033
imp 11034 89
imp 11035 2398
imp 11023 11036
+ 4489 17
= 11038 449
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 3662 11043
imp 11044 89
= 7 3658
imp 11046 89
all 11047
imp 11048 89
+ 4489 5
= 11050 449
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11049 11055
imp 11056 89
imp 11057 104
imp 11045 11058
all 11059
= 252 501
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 250 11065
imp 11066 89
= 264 501
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 263 11072
imp 11073 89
imp 11074 104
imp 11067 11075
all 11076
all 11077
spec 276 127 1350
spec 11078 278 11079
spec 11060 5 11080
spec 11037 1 11081
+ 3628 5
= 362 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11027 11088
imp 11089 89
imp 11090 11035
+ 4511 5
= 11092 449
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 811 11097
imp 11098 89
imp 820 11099
all 11100
= 501 285
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 283 11106
imp 11107 89
= 294 501
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
imp 283 11113
imp 11114 89
imp 11108 11115
all 11116
all 11117
spec 305 127 1350
spec 11118 112 11119
spec 11101 17 11120
spec 11091 5 11121
mp 321 11122 1350
mp 11015 11082 11123
spec 11091 1 11121
mp 333 11125 1350
mp 10581 11124 11126
intro 11127
intro 11128
gen 11129
gen 11130
gen 11131
gen 11132
gen 11133
mp 340 11007 11134
intro 11135
mp 291 1350 10631
intro 11137
dne 11138
mp 283 1350 11139
spec 11010 1 1350
= 10644 1
subst 11142 285 127 4218 10651
mp 295 11141 11143
intro 11144
mp 11012 1350 11145
intro 11146
gen 11147
mp 288 4208 11148
intro 11149
dne 11150
mp 298 11140 11151
intro 11152
intro 11153
gen 11154
gen 11155
gen 11156
gen 11157
mp 306 11136 11158
intro 11159
imp 236 89
all 11161
= 232 10789
= 4864 3331
= 127 112
imp 11164 11165
= 5094 13
= 225 5
imp 11167 11168
all 11169
spec 46 112 1350
spec 11170 17 11171
spec 11166 231 11172
+ 8180 127
= 11174 1
= 362 1
+ 7701 112
+ 8180 112
= 11177 11178
imp 632 2398
imp 121 11180
spec 214 5 1350
spec 11181 1 11182
= 386 226
imp 11184 89
all 11185
imp 11186 89
= 224 444
imp 11188 89
all 11189
imp 11190 89
+ 521 112
= 11192 362
+ 7701 127
= 11194 362
imp 11195 204
imp 11193 11196
imp 11191 11197
= 3142 1202
imp 11199 89
all 11200
imp 11201 89
+ 3143 127
= 11203 449
* 444 1
+ 11205 225
= 11206 449
imp 11207 204
imp 11204 11208
imp 11202 11209
all 11210
= 3340 1259
imp 11212 89
all 11213
imp 11214 89
+ 3341 225
= 11216 501
* 1202 1
+ 11218 17
= 11219 501
imp 11220 204
imp 11217 11221
imp 11215 11222
all 11223
all 11224
= 224 1304
imp 11226 89
all 11227
imp 11228 89
+ 9881 112
= 11230 939
* 1259 1
+ 11232 17
= 11233 939
imp 11234 204
imp 11231 11235
imp 11229 11236
all 11237
all 11238
all 11239
= 232 1875
= 235 1875
imp 11242 204
imp 11241 11243
imp 230 11244
all 11245
all 11246
all 11247
all 11248
spec 244 225 1350
spec 11249 127 11250
spec 11240 17 11251
spec 11225 112 11252
spec 11211 1 11253
spec 11198 5 11254
mp 11187 11255 1350
mp 236 11256 1350
mp 233 11257 1350
mp 108 11183 11258
= 3142 444
imp 11260 89
all 11261
imp 11262 89
= 11174 362
= 11177 362
imp 11265 632
imp 11264 11266
imp 11263 11267
= 3340 1202
imp 11269 89
all 11270
imp 11271 89
+ 3143 225
= 11273 449
+ 11205 127
= 11275 449
imp 11276 204
imp 11274 11277
imp 11272 11278
all 11279
= 2471 1259
imp 11281 89
all 11282
imp 11283 89
+ 3341 362
= 11285 501
imp 11286 11221
imp 11284 11287
all 11288
all 11289
spec 11240 112 11251
spec 11290 17 11291
spec 11280 5 11292
spec 11268 1 11293
mp 230 11294 1350
mp 233 11295 1350
mp 236 11296 1350
mp 204 11259 11297
subst 2436 5 1 11298 2438
subst 1131 1 5 11299 1359
refl 10789
law 11301
subst 11179 5 1 11300 11302
= 1 11192
refl 235
law 11305
subst 11304 235 225 1350 11306
subst 11176 235 10789 11303 11307
subst 11175 225 10789 11308 1350
mp 11163 11173 11309
mp 9971 1350 11310
intro 11311
gen 11312
mp 11162 1350 11313
intro 11314
dne 11315
mp 37 1350 11316
intro 11317
gen 11318
mp 255 1350 11319
intro 11320
dne 11321
intro 11322
mp 268 1350 1350
intro 11324
intro 11325
mp 270 1350 11326
intro 11327
dne 11328
mp 268 11323 11329
intro 11330
mp 270 1350 10866
intro 11332
dne 11333
mp 263 11331 11334
intro 11335
mp 271 11336 1350
intro 11337
mp 256 1350 1350
intro 11339
intro 11340
mp 258 1350 11341
intro 11342
dne 11343
mp 256 11338 11344
intro 11345
mp 250 1350 1350
intro 11347
intro 11348
mp 258 1350 11349
intro 11350
dne 11351
mp 250 11346 11352
intro 11353
mp 259 11354 1350
intro 11355
intro 11356
gen 11357
gen 11358
gen 11359
gen 11360
mp 277 11160 11361
intro 11362
s 11174
+ 11364 1
= 11365 11174
imp 11366 89
all 11367
imp 11368 89
spec 181 232 1350
+ 11192 1
= 11371 11174
imp 11372 89
all 11373
imp 11374 89
= 11365 11192
imp 11376 89
all 11377
imp 11378 89
+ 10459 225
s 11380
+ 11381 1
* 444 17
+ 11383 127
= 11382 11384
imp 11385 89
all 11386
imp 11387 89
+ 11384 1
= 11389 5
imp 11390 89
all 11391
imp 11392 89
= 11382 5
imp 11394 89
all 11395
imp 11396 89
imp 11393 11397
imp 11388 11398
* 1202 127
+ 11400 362
s 11401
+ 11402 1
= 11403 17
imp 11404 89
all 11405
imp 11406 89
= 11403 5
imp 11408 89
all 11409
imp 11410 89
imp 108 11411
imp 11407 11412
all 11413
s 232
spec 125 11415 1350
spec 11414 235 11416
spec 11399 232 11417
+ 8180 226
+ 11419 1
= 11420 11192
imp 11421 89
all 11422
imp 11423 89
= 11365 11419
imp 11425 89
all 11426
imp 11427 89
+ 10459 444
= 11382 11429
imp 11430 89
all 11431
imp 11432 89
+ 11429 1
= 11434 5
imp 11435 89
all 11436
imp 11437 89
imp 11438 11397
imp 11433 11439
spec 11414 10825 11416
spec 11440 235 11441
+ 8180 223
+ 11443 1
= 11444 11419
imp 11445 89
all 11446
imp 11447 89
= 11365 11443
imp 11449 89
all 11450
imp 11451 89
+ 10459 226
= 11382 11453
imp 11454 89
all 11455
imp 11456 89
+ 11453 1
= 11458 5
imp 11459 89
all 11460
imp 11461 89
imp 11462 11397
imp 11457 11463
+ 231 246
spec 11414 11465 11416
spec 11464 10825 11466
= 11415 11465
= 11364 1
imp 11469 11397
spec 110 11415 1350
spec 11470 11465 11471
= 1 11443
addS 231 112
law 11474
refl 11465
law 11476
subst 11473 11465 11415 11475 11477
mp 11468 11472 11478
mp 11452 11467 11479
+ 8180 1
= 11481 8180
imp 11482 89
all 11483
imp 11484 89
+ 10459 1
= 11486 10459
imp 11487 89
all 11488
imp 11489 89
= 3142 5
imp 11491 89
all 11492
imp 11493 89
+ 10459 5
= 11458 11495
imp 11496 89
all 11497
imp 11498 89
imp 11494 11499
imp 11490 11500
+ 11400 1
= 11502 11400
imp 11503 89
all 11504
imp 11505 89
+ 11400 17
+ 11507 1
+ 11400 5
= 11508 11509
imp 11510 89
all 11511
imp 11512 89
imp 108 11513
imp 11506 11514
all 11515
+ 2585 1
= 11517 112
imp 11518 89
all 11519
imp 11520 89
+ 2585 17
+ 11522 1
= 11523 135
imp 11524 89
all 11525
imp 11526 89
imp 108 11527
imp 11521 11528
all 11529
all 11530
spec 144 231 1350
spec 11531 231 11532
spec 11516 246 11533
spec 11501 223 11534
spec 92 231 1350
mp 11485 11535 11536
mp 230 11537 1350
mp 11448 11480 11538
mp 11428 11442 11539
+ 521 1
= 11541 11192
imp 11542 89
all 11543
imp 11544 89
= 11420 521
imp 11546 89
all 11547
imp 11548 89
= 11434 11383
imp 11550 89
all 11551
imp 11552 89
+ 11383 1
= 11554 5
imp 11555 89
all 11556
imp 11557 89
imp 11558 11438
imp 11553 11559
+ 11400 1202
+ 11561 1
= 11562 17
imp 11563 89
all 11564
imp 11565 89
= 11562 5
imp 11567 89
all 11568
imp 11569 89
imp 108 11570
imp 11566 11571
all 11572
spec 125 10825 1350
spec 11573 234 11574
spec 11560 235 11575
* 226 168
+ 11577 1
= 11578 521
imp 11579 89
all 11580
imp 11581 89
= 11420 11577
imp 11583 89
all 11584
imp 11585 89
* 444 246
= 11434 11587
imp 11588 89
all 11589
imp 11590 89
+ 11587 1
= 11592 5
imp 11593 89
all 11594
imp 11595 89
imp 11596 11438
imp 11591 11597
spec 11573 10821 11574
spec 11598 234 11599
= 10825 10821
= 11419 1
imp 11602 11438
spec 110 10825 1350
spec 11603 10821 11604
= 1 11577
mulS 223 5
law 11607
refl 10821
law 11609
subst 11606 10821 10825 11608 11610
mp 11601 11605 11611
mp 11586 11600 11612
= 11592 3143
imp 11614 89
all 11615
imp 11616 89
imp 1663 11617
imp 10458 11618
= 2471 1202
imp 11620 89
all 11621
imp 11622 89
* 1202 17
+ 11624 1
= 11625 3341
imp 11626 89
all 11627
imp 11628 89
imp 108 11629
imp 11623 11630
all 11631
= 2484 112
imp 11633 89
all 11634
imp 11635 89
* 1259 17
+ 11637 1
= 11638 148
imp 11639 89
all 11640
imp 11641 89
imp 108 11642
imp 11636 11643
all 11644
all 11645
spec 157 223 1350
spec 11646 223 11647
spec 11632 6 11648
spec 11619 1 11649
mp 10454 11650 10492
mp 186 11651 1350
mp 11582 11613 11652
mp 11549 11576 11653
= 235 235
spec 11543 17 1350
mp 11655 11656 11306
intro 11657
mp 11545 11654 11658
mp 11424 11540 11659
mp 11379 11418 11660
= 235 232
= 11192 1
imp 11663 11393
spec 110 235 1350
spec 11664 232 11665
= 1 11174
refl 232
law 11668
subst 11667 232 225 1350 11669
subst 11663 225 232 11670 1350
mp 11662 11666 11671
mp 11375 11661 11672
mp 11369 11370 11673
intro 11674
imp 204 89
spec 221 1 1350
spec 220 5 11677
mp 11676 11678 1350
mp 186 11675 11679
intro 11680
dne 11681
intro 11682
intro 11683
intro 11684
gen 11685
gen 11686
gen 11687
gen 11688
gen 11689
gen 11690
mp 245 11363 11691
intro 11692
imp 1131 89
spec 209 5 6791
imp 640 632
spec 206 5 1350
spec 11696 1 11697
mp 200 11698 1350
mp 204 11695 11699
spec 9358 1 9359
subst 1131 1 5 1350 1359
mp 104 11701 11702
mp 108 1350 11703
intro 11704
mp 11694 11700 11705
intro 11706
gen 11707
gen 11708
mp 222 11693 11709
intro 11710
spec 1672 1 1673
spec 6554 5 11712
spec 2401 1 2402
mp 108 11714 1350
mp 187 11715 1350
mp 186 11713 11716
mp 204 11717 1350
mp 1650 1651 11718
intro 11719
dne 11720
intro 11721
intro 11722
gen 11723
gen 11724
mp 215 11711 11725
intro 11726
mp 192 9088 1350
= 224 112
imp 11729 89
all 11730
imp 11731 89
spec 11730 1 1350
+ 223 5
= 11734 1
= 1 133
refl 135
law 11737
subst 11736 135 17 1350 11738
subst 4730 17 135 11739 4737
= 11734 128
+ 51 3331
+ 112 193
+ 127 6
= 1 11744
= 11744 1
+ 112 415
+ 127 5080
= 11748 1
+ 51 113
+ 51 3129
= 11751 415
spec 5319 1 5320
refl 11750
law 11754
subst 11752 113 3331 11753 11755
+ 127 415
+ 51 128
= 11757 11758
spec 5331 51 5332
spec 11759 1 11760
subst 11749 11750 11742 11756 11761
= 11744 128
refl 11743
law 11764
subst 11763 193 415 7572 11765
subst 11746 11747 11742 11762 11766
subst 11745 11743 11742 11767 11765
+ 5718 1
+ 5061 5
= 11770 1
+ 5061 1
= 11772 11758
spec 6960 112 6961
spec 11773 1 11774
subst 11771 11750 11742 11756 11775
= 11734 13
refl 386
law 11778
subst 11777 246 5718 5944 11779
subst 11735 11769 11742 11776 11780
subst 11735 11742 11743 11768 11781
subst 11741 193 5 8329 11782
subst 11735 135 17 11740 11783
mp 6549 11733 11784
intro 11785
mp 11732 1350 11786
intro 11787
gen 11788
mp 196 11728 11789
intro 11790
dne 11791
mp 6552 1350 11792
intro 11793
= 112 113
= 1 5930
refl 7530
law 11797
subst 11796 7530 17 7945 11798
subst 11795 0 1 9095 11799
subst 10904 25 5 1350 11800
mp 37 1350 11801
intro 11802
dne 11803
mp 6552 1350 11804
intro 11805
mp 192 11794 11806
intro 11807
dne 11808
mp 6552 1350 11809
intro 11810
gen 11811
mp 107 1350 11812
intro 11813
dne 11814
intro 11815
intro 11816
gen 11817
gen 11818
mp 211 11727 11819
intro 11820
imp 186 89
= 8 168
imp 11823 89
all 11824
imp 11825 89
imp 11822 11826
all 11827
imp 206 11828
all 11829
imp 97 89
imp 11831 9123
all 11832
ind 206
mp 97 1350 6560
intro 11835
dne 11836
intro 11837
gen 11838
mp 11833 11834 11839
= 25 246
imp 11841 89
all 11842
imp 11843 89
spec 175 1 1350
spec 174 17 11845
imp 9185 677
spec 11847 1 1350
= 224 6
imp 11849 89
all 11850
imp 11851 89
imp 853 11852
spec 175 17 1350
spec 11853 1 11854
mp 121 11855 1350
subst 1129 193 5 8329 11856
mp 6552 1350 11857
intro 11858
mp 640 11848 11859
mp 632 11846 11860
subst 9181 193 5 8329 11861
mp 11844 1350 11862
intro 11863
gen 11864
mp 196 11728 11865
intro 11866
dne 11867
mp 11826 1350 11868
intro 11869
spec 97 6 1350
subst 9106 0 1 9095 11871
mp 11826 1350 11872
intro 11873
mp 192 11870 11874
intro 11875
dne 11876
intro 11877
gen 11878
intro 11879
gen 11880
mp 11830 11840 11881
mp 207 11821 11882
intro 11883
= 193 0
imp 11885 89
= 6 193
imp 11887 89
all 11888
imp 11889 89
imp 11886 11890
imp 198 11891
all 11892
= 0 0
imp 11894 89
= 0 193
imp 11896 89
all 11897
imp 11898 89
imp 11895 11899
ind 198
refl 0
law 11902
mp 11894 1350 11903
intro 11904
dne 11905
intro 11906
mp 11900 11901 11907
= 193 193
spec 11888 1 1350
refl 193
law 11911
mp 11909 11910 11912
intro 11913
intro 11914
intro 11915
gen 11916
mp 11893 11908 11917
mp 199 11884 11918
intro 11919
mp 186 11713 1350
spec 110 1 1350
spec 109 5 11922
subst 2436 5 1 1350 2438
mp 1131 11923 11924
mp 204 11921 11925
mp 1650 1651 11926
intro 11927
intro 11928
gen 11929
gen 11930
mp 190 11920 11931
intro 11932
nz 1
law 11934
+ 5 193
= 11936 7528
+ 1 6
= 11938 1609
= 6 0
imp 11939 11940
+ 1 168
= 11942 13
= 168 5
imp 11943 11944
all 11945
spec 46 193 1350
spec 11946 0 11947
spec 11941 5 11948
+ 17 6
= 11950 1
= 1 7530
refl 7528
law 11953
subst 11952 7528 5 7534 11954
subst 7506 5 7528 11955 1350
+ 17 5080
= 11957 1
+ 17 415
= 11959 7516
spec 5172 51 5173
spec 11960 1 11961
subst 11958 6408 7503 7514 11962
= 11950 25
refl 11936
law 11965
subst 11964 193 415 7572 11966
subst 11951 6407 7503 11963 11967
subst 11951 7503 7 7549 11968
subst 11951 7 7528 11956 11969
mp 11937 11949 11970
mp 11885 11935 11971
mp 89 1350 11972
intro 11973
gen 11974
mp 179 1350 11975
intro 11976
dne 11977
intro 11978
gen 11979
mp 182 11933 11980
intro 11981
spec 9469 1 1350
+ 246 5
= 11984 193
= 1 135
refl 25
law 11987
subst 11986 25 5 1350 11988
subst 2436 5 25 11989 2438
= 11984 1
+ 51 42
s 25
s 135
= 1 11994
= 11994 1
+ 42 51
+ 5 112
+ 11998 51
= 11999 1
+ 1 7507
spec 6409 17 6411
+ 1 7525
+ 5 5926
= 12004 8
refl 12003
law 12006
subst 12005 7525 7507 7940 12007
+ 11998 1
= 12009 5170
spec 22 17 4860
spec 12010 51 12011
subst 12000 12003 12001 12008 12012
subst 12000 12001 11992 12002 12013
s 42
= 1 11999
+ 42 0
s 12017
+ 11998 0
s 12019
= 12020 193
add0 42
law 12022
refl 12018
law 12024
subst 12021 12017 42 12023 12025
addS 42 0
law 12027
subst 12000 12018 12015 12026 12028
refl 11997
law 12030
subst 12016 11997 12015 12029 12031
= 11994 193
spec 3332 1 3333
refl 11993
law 12035
subst 12033 25 42 12034 12036
subst 11996 12015 11997 12032 12037
subst 11996 11997 11992 12014 12038
subst 11995 11993 11992 12039 12036
+ 5718 5
= 12041 1
+ 51 135
= 12043 415
refl 7516
law 12045
subst 12044 25 42 12034 12046
= 11769 11750
spec 6960 17 6961
spec 12048 1 12049
subst 12042 7516 11992 12047 12050
= 11984 13
refl 169
law 12053
subst 12052 168 7507 7955 12054
subst 11991 7515 11992 12051 12055
subst 11991 11992 11993 12040 12056
subst 11985 25 5 11990 12057
mp 170 11983 12058
intro 12059
mp 9471 1350 12060
intro 12061
gen 12062
mp 107 1350 12063
intro 12064
dne 12065
intro 12066
gen 12067
gen 12068
mp 176 11982 12069
intro 12070
spec 130 1 1350
+ 113 5
= 12073 18
= 5642 113
= 3129 112
imp 12075 12076
= 2990 8
= 2989 5
imp 12078 12079
all 12080
spec 40 113 1350
spec 12081 17 12082
spec 12077 5 12083
+ 3129 17
= 12085 1
+ 1 11998
+ 133 5
= 1 12088
= 12088 1
+ 17 127
+ 12091 5
= 12092 1
+ 5 3331
spec 32 112 5188
+ 17 3129
= 12096 25
refl 5170
law 12098
subst 12097 113 3331 11753 12099
+ 12091 1
+ 17 128
= 12101 12102
spec 4817 112 4818
spec 12103 1 12104
subst 12093 5170 12094 12100 12105
subst 12093 12094 12087 12095 12106
= 12088 13
spec 5319 5 5320
refl 159
law 12110
subst 12108 135 11998 12109 12111
subst 12090 12009 12087 12107 12112
subst 12089 159 12087 12113 12111
+ 3331 5
+ 5 127
+ 12116 17
= 12117 1
+ 1 135
+ 5 133
= 12120 8
refl 12119
law 12122
subst 12121 135 11998 12109 12123
+ 12116 1
= 12125 5340
spec 22 112 4860
spec 12126 5 12127
subst 12118 12119 12087 12124 12128
= 12085 42
refl 12073
law 12131
subst 12130 113 3331 11753 12132
subst 12086 12115 12087 12129 12133
subst 12086 12087 159 12114 12134
subst 12086 159 18 1350 12135
mp 12074 12084 12136
mp 114 12072 12137
intro 12138
mp 132 1350 12139
intro 12140
gen 12141
mp 162 1350 12142
intro 12143
dne 12144
intro 12145
gen 12146
gen 12147
gen 12148
mp 167 12071 12149
intro 12150
* 225 112
+ 12152 1
= 12153 146
imp 12154 89
all 12155
imp 12156 89
* 362 127
+ 12158 1
= 12159 12152
imp 12160 89
all 12161
imp 12162 89
+ 1547 5426
+ 12152 12164
= 12165 146
spec 12161 12164 1350
+ 1848 64
+ 12158 12168
= 12169 548
= 1 4699
refl 769
law 12172
subst 12171 769 127 1350 12173
subst 4215 127 769 12174 4217
* 4699 5
+ 1848 12176
+ 12158 12177
* 4699 1
= 12178 12179
= 1 3129
refl 113
law 12182
subst 12181 113 17 1350 12183
subst 4730 17 113 12184 4737
= 12178 1
+ 1547 989
+ 4743 12187
+ 64 12188
* 769 113
* 4699 3129
= 1 12191
= 12191 1
+ 5 225
* 12194 3331
+ 17 362
* 12196 12116
= 12197 1
+ 64 1547
+ 4743 989
+ 12199 12200
+ 5576 1848
+ 363 1705
+ 12202 12203
= 12204 1
+ 1547 12200
+ 64 12206
+ 1848 12203
+ 5576 12208
= 12209 5593
+ 1848 4787
+ 363 6945
= 12211 12212
spec 7999 4743 8000
spec 12213 989 12214
refl 12207
law 12216
subst 12210 12206 12188 12215 12217
+ 12202 1
+ 5576 6945
= 12219 12220
spec 5709 1547 5710
spec 12221 12200 12222
subst 12205 12207 12189 12218 12223
* 5 3331
* 225 3331
+ 12225 12226
* 17 12116
* 362 12116
+ 12228 12229
= 12230 1
+ 12199 12226
+ 12202 12229
= 12233 12219
= 12229 1
+ 5077 12152
+ 5399 12158
= 12237 1
+ 4743 12152
+ 363 12158
= 12240 4787
spec 5406 112 5407
refl 12239
law 12243
subst 12241 12152 989 12242 12244
+ 1 12158
= 12237 12246
refl 12236
law 12248
subst 12247 5077 4743 5408 12249
subst 12238 12239 12200 12245 12250
* 362 8
+ 5399 5405
= 12252 12253
* 449 8
* 449 5
+ 12256 8143
= 12255 12257
all 12258
spec 74 225 1350
spec 12259 1 12260
spec 12254 112 12261
subst 12235 12236 12200 12251 12262
refl 12232
law 12264
subst 12234 12226 12200 12263 12265
+ 1 12229
= 12230 12267
= 12228 1
+ 59 1547
+ 69 1848
= 12271 7819
refl 12270
law 12273
subst 12272 59 64 7005 12274
spec 4929 1 4930
spec 72 112 12276
subst 12269 12270 12199 12275 12277
refl 12227
law 12279
subst 12268 12225 12199 12278 12280
subst 12231 12232 12201 12266 12281
* 12196 1
+ 70 5405
= 12283 12284
* 135 1
+ 606 59
= 12286 12287
all 12288
spec 80 5 1350
spec 12289 225 12290
spec 12285 3331 12291
subst 12198 12227 12201 12282 12292
subst 12198 12201 12189 12224 12293
* 12194 113
* 12196 3129
= 12296 12283
refl 12295
law 12298
subst 12297 113 3331 11753 12299
* 1 3129
= 12191 12301
spec 5023 5 5024
refl 12190
law 12304
subst 12302 769 12194 12303 12305
subst 12193 12295 12195 12300 12306
subst 12193 12195 12189 12294 12307
subst 12192 12190 12189 12308 12305
+ 4743 1547
+ 64 12310
+ 989 12311
+ 363 1848
+ 5576 12313
+ 1705 12314
= 12315 1
+ 989 12310
+ 64 12317
+ 1705 12313
+ 5576 12319
= 12320 5593
= 12319 1
+ 989 1547
+ 4743 12323
+ 1705 1848
+ 363 12325
= 12326 4787
+ 1705 1
+ 1 1705
= 12328 12329
spec 15 989 1350
spec 12330 1547 12331
refl 12324
law 12333
subst 12327 12323 12187 12332 12334
+ 1705 4787
+ 363 12328
= 12336 12337
+ 1759 8
+ 1759 1
+ 5 12340
= 12339 12341
all 12342
spec 34 989 1350
spec 12343 4743 12344
spec 12338 1547 12345
subst 12322 12324 12188 12335 12346
refl 12318
law 12348
subst 12321 12317 12188 12347 12349
+ 1705 5593
+ 5576 12328
= 12351 12352
spec 12343 64 12344
spec 12353 12310 12354
subst 12316 12318 12189 12350 12355
* 769 1
+ 1547 12357
+ 989 12358
+ 1705 12177
= 12360 12328
= 12177 1
+ 64 4743
+ 1547 12363
+ 5576 363
+ 1848 12365
= 12366 1
+ 1547 4743
+ 64 12368
+ 1848 363
+ 5576 12370
= 12371 5593
spec 7820 4743 7821
refl 12369
law 12374
subst 12372 12368 12310 12373 12375
+ 1848 5593
= 12377 12220
spec 7999 64 8000
spec 12378 4743 12379
subst 12367 12369 12311 12376 12380
= 12177 6945
= 12176 1
* 12194 1
* 12196 5
= 12385 1
+ 59 5077
+ 69 5399
= 12388 1
+ 64 5077
+ 5576 5399
= 12391 5593
refl 12390
law 12393
subst 12392 5077 4743 5408 12394
= 12388 5412
refl 12387
law 12397
subst 12396 59 64 7005 12398
subst 12389 12390 12363 12395 12399
spec 12285 1 12291
subst 12386 12387 12363 12400 12401
= 12176 64
refl 12357
law 12404
subst 12403 769 12194 12303 12405
subst 12383 12384 12363 12402 12406
refl 12358
law 12408
subst 12382 12357 12363 12407 12409
subst 12362 12364 12311 12381 12410
refl 12359
law 12412
subst 12361 12358 12311 12411 12413
+ 1 12177
= 12178 12415
+ 12152 12358
refl 12417
law 12418
subst 12416 12152 989 12242 12419
subst 12186 12359 12312 12414 12420
subst 12186 12312 12189 12356 12421
subst 12186 12189 12190 12309 12422
subst 12180 113 17 12185 12423
subst 12170 769 127 12175 12424
mp 12166 12167 12425
intro 12426
mp 12163 1350 12427
intro 12428
gen 12429
mp 116 1350 12430
intro 12431
dne 12432
mp 12157 1350 12433
intro 12434
gen 12435
mp 131 1350 12436
intro 12437
dne 12438
intro 12439
intro 12440
gen 12441
gen 12442
gen 12443
gen 12444
mp 158 12151 12445
intro 12446
+ 225 112
+ 12448 1
= 12449 133
imp 12450 89
all 12451
imp 12452 89
+ 362 127
+ 12454 1
= 12455 12448
imp 12456 89
all 12457
imp 12458 89
+ 12448 8
= 12460 133
spec 12457 8 1350
+ 12454 18
= 12463 3331
+ 4699 1
= 12463 12465
= 12463 1
+ 112 225
+ 5 12468
+ 1 12469
+ 769 113
+ 4699 3129
= 1 12472
= 12472 1
+ 12194 3331
+ 12196 12116
= 12476 1
+ 1 12468
+ 5 12478
spec 32 12468 5188
+ 225 3331
+ 5 12481
+ 362 12116
+ 17 12483
= 12484 25
= 12483 1
+ 1 12448
+ 5 12454
= 12488 8
spec 5023 112 5024
refl 12487
law 12491
subst 12489 12448 12468 12490 12492
+ 362 8
+ 5 3051
= 12494 12495
+ 449 8
+ 5 3066
= 12497 12498
all 12499
spec 34 225 1350
spec 12500 1 12501
spec 12496 112 12502
subst 12486 12487 12478 12493 12503
refl 12482
law 12505
subst 12485 12481 12478 12504 12506
+ 12196 1
+ 17 3051
= 12508 12509
spec 4817 225 4818
spec 12510 3331 12511
subst 12477 12482 12479 12507 12512
subst 12477 12479 12470 12480 12513
+ 12194 113
+ 12196 3129
= 12516 12508
refl 12515
law 12518
subst 12517 113 3331 11753 12519
+ 1 3129
= 12472 12521
refl 12471
law 12523
subst 12522 769 12194 12303 12524
subst 12474 12515 12475 12520 12525
subst 12474 12475 12470 12514 12526
subst 12473 12471 12470 12527 12524
+ 12468 13
+ 127 362
+ 12530 4870
= 12531 1
+ 1 12194
+ 112 12533
+ 5 12196
+ 127 12535
= 12536 1
+ 112 12194
+ 1 12538
+ 127 12196
+ 5 12540
= 12541 8
+ 127 25
= 12543 12102
spec 5331 5 5332
spec 12544 225 12545
refl 12539
law 12547
subst 12542 12538 12469 12546 12548
spec 5341 12194 5342
subst 12537 12539 12470 12549 12550
+ 225 13
+ 112 12552
+ 362 4870
+ 127 12554
= 12555 128
= 12554 1
+ 1 769
+ 5 4699
= 12559 8
refl 12558
law 12561
subst 12560 769 12194 12303 12562
spec 12496 5 12502
subst 12557 12558 12533 12563 12564
refl 12553
law 12566
subst 12556 12552 12533 12565 12567
+ 12530 1
+ 127 3051
= 12569 12570
+ 769 1
= 12572 5328
all 12573
spec 23 112 1350
spec 12574 225 12575
spec 12571 13 12576
subst 12532 12553 12534 12568 12577
subst 12532 12534 12470 12551 12578
+ 12468 8
+ 12530 18
= 12581 12569
refl 12580
law 12583
subst 12582 8 13 5130 12584
+ 1 18
= 12463 12586
refl 12460
law 12588
subst 12587 12448 12468 12490 12589
subst 12467 12580 12529 12585 12590
subst 12467 12529 12470 12579 12591
subst 12467 12470 12471 12528 12592
subst 12466 113 17 12185 12593
subst 12464 769 127 12175 12594
mp 12461 12462 12595
intro 12596
mp 12459 1350 12597
intro 12598
gen 12599
mp 116 1350 12600
intro 12601
dne 12602
mp 12453 1350 12603
intro 12604
gen 12605
mp 131 1350 12606
intro 12607
dne 12608
intro 12609
intro 12610
gen 12611
gen 12612
gen 12613
gen 12614
mp 145 12447 12615
intro 12616
= 5339 17
spec 9381 8 1350
+ 225 18
= 12620 1
= 12620 13
= 1 2989
subst 12623 3129 112 1350 3136
refl 112
law 12625
subst 6747 112 3129 12624 12626
+ 1 12116
+ 2989 5
= 1 12629
= 12629 1
+ 3328 5
= 12632 1
+ 5 4864
spec 32 127 5188
+ 17 769
= 12636 25
spec 5095 1 5096
refl 5340
law 12639
subst 12637 128 4864 12638 12640
+ 3328 1
+ 17 3039
= 12642 12643
spec 4817 127 4818
spec 12644 1 12645
subst 12633 5340 12634 12641 12646
subst 12633 12634 12628 12635 12647
= 12629 13
spec 5095 5 5096
refl 5642
law 12651
subst 12649 3129 12116 12650 12652
subst 12631 12125 12628 12648 12653
subst 12630 5642 12628 12654 12652
+ 127 13
+ 225 4870
= 12657 1
+ 5 2989
= 12659 8
refl 12521
law 12661
subst 12660 3129 12116 12650 12662
all 12496
spec 34 127 1350
spec 12664 1 12665
spec 5330 5 12666
subst 12658 12521 12628 12663 12667
= 12620 3039
refl 5339
law 12670
subst 12669 8 13 5130 12671
subst 12621 12656 12628 12668 12672
subst 12621 12628 5642 12655 12673
subst 12622 3129 112 12627 12674
subst 12621 113 17 12185 12675
mp 12618 12619 12676
intro 12677
mp 9383 1350 12678
intro 12679
gen 12680
mp 116 1350 12681
intro 12682
dne 12683
mp 4363 1350 12684
intro 12685
gen 12686
mp 116 1350 12687
intro 12688
dne 12689
intro 12690
intro 12691
gen 12692
gen 12693
gen 12694
mp 126 12617 12695
intro 12696
= 7528 1
spec 106 0 1350
= 7530 1
subst 12700 5 1 1350 7534
mp 12698 12699 12701
intro 12702
intro 12703
gen 12704
gen 12705
mp 111 12697 12706
intro 12707
= 1627 193
spec 100 51 1350
= 1 6
subst 12711 193 415 7572 11912
subst 7558 415 193 12712 7556
mp 12709 12710 12713
intro 12714
gen 12715
mp 103 12708 12716
intro 12717
spec 95 1 1350
spec 3 1 1350
mp 3 12719 12720
intro 12721
gen 12722
mp 98 12718 12723
intro 12724
= 1609 1
spec 90 0 1350
mp 12726 12727 7562
intro 12728
gen 12729
mp 93 12725 12730
intro 12731
* 69 193
* 5 193
* 17 12734
= 12733 12735
imp 84 12736
all 12737
* 59 0
* 1 0
* 5 12740
= 12739 12741
ind 84
* 69 0
= 12744 1
* 5 0
* 17 0
= 12747 70
= 1 12746
mul0 1
law 12750
refl 12740
law 12752
subst 12749 12740 0 12751 12753
refl 12746
law 12755
subst 12748 0 12740 12754 12756
= 1 12747
mul0 5
law 12759
subst 12758 12746 0 12760 12756
subst 9089 12746 12741 12757 12761
mul0 59
law 12763
subst 12745 0 12741 12762 12764
mp 12742 12743 12765
* 662 6
= 12767 1
+ 82 69
* 662 5
+ 12770 662
= 12771 1
+ 83 69
+ 8251 662
= 12774 1
+ 59 5
* 17 12776
+ 69 17
* 112 12778
= 12779 606
* 17 6
= 1 12781
mulS 5 1
law 12783
refl 12734
law 12785
subst 12782 12734 12776 12784 12786
refl 12777
law 12788
subst 12780 12776 12734 12787 12789
= 1 12779
+ 69 1
* 112 12792
+ 8251 606
= 12793 12794
spec 5777 59 5778
spec 12795 5 12796
subst 12791 12777 12773 12797 12789
subst 12775 12777 12735 12790 12798
= 12771 7308
refl 12769
law 12801
subst 12800 82 83 1350 12802
subst 12772 12773 12735 12799 12803
mulS 69 1
law 12805
subst 12768 12769 12735 12804 12806
intro 12807
gen 12808
mp 12738 12766 12809
gen 12810
gen 12811
mp 87 12732 12812
intro 12813
+ 112 17
* 12815 5
= 12816 1
* 1 18
* 5 12815
= 12819 1
+ 6913 64
+ 1547 5576
= 12822 1
+ 70 64
+ 148 5576
+ 148 1
= 12825 12826
spec 66 1 1350
spec 65 5 12828
refl 12824
law 12830
subst 12827 64 59 12829 12831
+ 1 5576
= 12822 12833
spec 65 17 12828
refl 12821
law 12836
subst 12834 6913 70 12835 12837
subst 12823 12824 77 12832 12838
* 5 113
+ 1547 59
= 12840 12841
spec 73 17 4966
spec 12842 5 12843
subst 12820 12821 77 12839 12844
* 12815 1
* 1 12815
= 12846 12847
spec 66 18 1350
spec 12848 1 12849
subst 12817 12818 77 12845 12850
gen 12851
gen 12852
gen 12853
mp 81 12814 12854
intro 12855
* 17 11936
* 17 193
+ 69 12858
= 12857 12859
imp 72 12860
all 12861
* 5 1609
+ 59 12746
= 12863 12864
ind 72
* 17 7528
= 12867 1
= 69 1
+ 59 0
+ 69 0
= 12871 12792
refl 12870
law 12873
subst 12872 0 12746 12761 12874
= 1 12871
add0 59
law 12877
subst 12876 12870 59 12878 12874
subst 12869 12870 12864 12875 12879
= 12867 70
refl 12863
law 12882
subst 12881 1609 1 7562 12883
subst 12868 59 12864 12880 12884
mp 12865 12866 12885
* 112 11950
= 12887 1
* 17 9
s 18
* 112 12890
= 12891 1
+ 68 17
* 112 18
+ 12894 112
= 12895 1
+ 71 17
+ 662 148
+ 12898 112
= 12899 1
+ 70 17
+ 69 12901
+ 148 112
+ 662 12903
+ 662 1
= 12904 12905
* 112 6
= 1 12907
mulS 17 1
law 12909
refl 12858
law 12911
subst 12908 12858 12901 12910 12912
refl 12902
law 12914
subst 12906 12901 12858 12913 12915
+ 12898 1
+ 662 12826
= 12917 12918
+ 5549 5
+ 12920 1
+ 5549 8
= 12921 12922
all 12923
spec 23 69 1350
spec 12924 70 12925
spec 12919 17 12926
subst 12900 12902 12859 12916 12927
= 12895 3331
refl 12893
law 12930
subst 12929 68 71 1350 12931
subst 12896 12897 12859 12928 12932
mulS 17 8
law 12934
subst 12892 12893 12859 12933 12935
= 12887 606
addS 5 1
law 12938
refl 12857
law 12940
subst 12937 11936 9 12939 12941
subst 12888 12889 12859 12936 12942
intro 12943
gen 12944
mp 12862 12886 12945
gen 12946
gen 12947
mp 75 12856 12948
intro 12949
= 12734 10568
imp 65 12951
all 12952
= 12740 48
ind 65
= 12746 1
* 0 5
= 1 12957
spec 49 1 1350
refl 48
law 12960
subst 12958 48 0 12959 12961
subst 12956 0 48 12962 12751
mp 12954 12955 12963
= 12781 1
= 12778 1
+ 64 5
* 6 17
= 1 12968
spec 62 1 1350
spec 61 5 12970
refl 10568
law 12972
subst 12969 10568 12967 12971 12973
= 12778 42
refl 12776
law 12976
subst 12975 59 64 1350 12977
subst 12966 12967 10568 12974 12978
subst 12965 12776 10568 12979 12784
intro 12980
gen 12981
mp 12953 12964 12982
gen 12983
mp 67 12950 12984
intro 12985
* 6 193
+ 12734 193
= 12987 12988
imp 61 12989
all 12990
+ 12740 0
= 10709 12992
ind 61
= 10713 1
+ 12746 0
= 1 12996
add0 12740
law 12998
refl 12992
law 13000
subst 12997 12992 12740 12999 13001
subst 9089 12740 12992 13002 12754
subst 12995 0 12992 13003 10717
mp 12993 12994 13004
* 168 6
= 13006 1
+ 7784 168
= 13008 1
+ 60 6
+ 69 5
+ 13011 168
= 13012 1
+ 60 5
s 13014
+ 13011 17
s 13016
= 13017 1
+ 12776 1
s 13019
+ 12778 5
s 13021
= 13022 1
+ 12776 193
+ 12778 6
= 13025 11938
refl 13024
law 13027
subst 13026 12776 12734 12787 13028
= 1 13025
addS 12776 1
law 13031
subst 13030 13024 13020 13032 13028
subst 13023 13024 12988 13029 13033
= 13017 193
+ 13011 1
+ 12792 5
= 13036 13037
+ 752 1
+ 12905 5
= 13039 13040
all 13041
spec 29 59 1350
spec 13042 1 13043
spec 13038 5 13044
refl 13015
law 13046
subst 13035 13014 13019 13045 13047
subst 13018 13020 12988 13034 13048
addS 60 5
law 13050
subst 13013 13015 12988 13049 13051
= 13008 11942
subst 13053 58 60 1350 10837
subst 13009 13010 12988 13052 13054
mulS 6 1
law 13056
subst 13007 10835 12988 13055 13057
intro 13058
gen 13059
mp 12991 13005 13060
gen 13061
mp 63 12986 13062
intro 13063
* 51 193
= 13065 193
imp 56 13066
all 13067
* 51 0
= 13069 0
ind 56
mul0 51
law 13072
mp 13070 13071 13073
* 51 6
= 13075 1
+ 55 51
+ 343 51
= 13078 1
+ 55 0
s 13080
+ 343 0
s 13082
= 13083 1
s 55
= 344 193
refl 13085
law 13087
subst 13086 55 1 1350 13088
= 13083 193
add0 55
law 13091
refl 13081
law 13093
subst 13090 13080 55 13092 13094
subst 13084 13085 193 13089 13095
addS 55 0
law 13097
subst 13079 13081 193 13096 13098
mulS 51 1
law 13100
subst 13076 13077 193 13099 13101
intro 13102
gen 13103
mp 13068 13074 13104
mp 57 13064 13105
intro 13106
= 4912 1
+ 12740 1
+ 12746 5
= 13110 1
= 13110 13
refl 13109
law 13113
subst 13112 12740 0 12751 13114
subst 13111 2 1 12720 13115
mulS 1 0
law 13117
subst 13108 13109 1 13116 13118
gen 13119
mp 54 13107 13120
intro 13121
* 0 193
= 13123 0
imp 49 13124
all 13125
* 0 0
= 13127 0
ind 49
mul0 0
law 13130
mp 13128 13129 13131
* 0 6
= 13133 1
+ 48 0
+ 12957 0
= 13136 1
add0 48
law 13138
subst 13137 48 0 1350 13139
mulS 0 1
law 13141
subst 13134 13135 0 13140 13142
intro 13143
gen 13144
mp 13126 13132 13145
mp 50 13122 13146
intro 13147
= 113 25
imp 13149 9971
= 128 8
= 127 5
imp 13151 13152
all 13153
spec 40 17 1350
spec 13154 5 13155
spec 13150 1 13156
= 135 1
= 11998 1
spec 14 5 7555
subst 13159 13 8 13160 1350
subst 13158 42 8 13161 12034
mp 36 13157 13162
intro 13163
gen 13164
gen 13165
gen 13166
mp 47 13148 13167
intro 13168
+ 17 193
= 13170 11936
imp 13171 37
imp 38 13172
all 13173
= 7528 1609
imp 13175 104
ind 38
subst 12700 1609 1 7562 1350
subst 2398 7528 1 13178 11955
intro 13179
mp 13176 13177 13180
= 11993 9
inj 25 8
law 13183
+ 112 6
= 13185 1
subst 13186 11936 9 12939 1350
= 1 13185
addS 17 1
law 13189
refl 13170
law 13191
subst 13188 13170 11993 13190 13192
subst 11996 13170 9 13187 13193
mp 13182 13184 13194
mp 36 1350 13195
intro 13196
intro 13197
gen 13198
mp 13174 13181 13199
gen 13200
gen 13201
mp 41 13169 13202
intro 13203
+ 112 18
= 13205 1
+ 12815 5
= 13207 1
+ 4870 1
+ 17 112
+ 13210 1
= 13211 5620
spec 4817 17 4818
spec 13212 1 13213
= 13207 13
spec 3332 5 3333
refl 19
law 13217
subst 13215 18 4870 13216 13218
subst 13208 13209 31 13214 13219
= 1 13207
+ 12815 1
= 13222 5619
spec 5644 5 5645
spec 13223 1 13224
subst 13221 19 20 13225 13218
subst 13206 19 31 13220 13226
gen 13227
gen 13228
gen 13229
mp 35 13204 13230
intro 13231
+ 17 13
+ 135 17
= 1 13234
spec 5644 1 5645
spec 4816 5 13236
refl 26
law 13238
subst 13235 26 13233 13237 13239
= 13205 113
refl 20
law 13242
subst 13241 8 13 5130 13243
subst 13206 13233 26 13240 13244
subst 13208 20 26 13245 13225
gen 13246
gen 13247
gen 13248
mp 30 13232 13249
intro 13250
+ 18 193
+ 17 11936
= 13252 13253
imp 21 13254
all 13255
+ 8 0
+ 5 1609
= 13257 13258
ind 21
+ 18 0
= 13261 1
= 18 25
= 1 7528
refl 1609
law 13265
subst 13264 1609 1 7562 13266
refl 8
law 13268
subst 13263 1 1609 13267 13269
add0 8
law 13271
subst 13262 8 13258 13270 13272
mp 13259 13260 13273
+ 12815 6
= 13275 1
s 19
s 13207
= 13278 1
s 20
s 13205
= 13281 1
+ 17 9
+ 112 12890
= 13284 113
= 1 11950
subst 13286 11936 9 12939 11966
refl 13283
law 13288
subst 13285 9 11936 13287 13289
= 1 13284
addS 17 8
law 13292
subst 13291 13283 13280 13293 13289
subst 13282 13283 13253 13290 13294
= 13278 193
refl 13277
law 13297
subst 13296 19 20 1350 13298
subst 13279 13280 13253 13295 13299
addS 18 1
law 13301
subst 13276 13277 13253 13300 13302
intro 13303
gen 13304
mp 13256 13274 13305
gen 13306
gen 13307
mp 24 13251 13308
intro 13309
= 11936 7498
imp 14 13311
all 13312
= 1609 2
ind 14
+ 0 5
= 1 13316
refl 2
law 13318
subst 13317 2 1 12720 13319
subst 12698 1 2 13320 7562
mp 13314 13315 13321
= 12890 1
s 13
= 1 7501
spec 11 1 1350
spec 10 5 13326
subst 13325 7498 13324 13327 7574
= 12890 193
refl 9
law 13330
subst 13329 8 13 1350 13331
subst 13323 13324 7498 13328 13332
subst 11951 9 7498 13333 12939
intro 13334
gen 13335
mp 13313 13322 13336
gen 13337
mp 16 13310 13338
intro 13339
+ 6 193
s 11936
= 13341 13342
imp 10 13343
all 13344
+ 193 0
= 13346 7559
ind 10
+ 6 0
= 13349 1
subst 11887 1 1609 13267 11912
add0 193
law 13352
subst 13350 193 7559 13351 13353
mp 13347 13348 13354
+ 168 6
= 13356 1
s 7
s 7504
= 13359 1
s 9
s 12890
= 13362 193
refl 13361
law 13364
subst 13363 9 11936 13287 13365
= 13359 193
refl 13358
law 13368
subst 13367 7 9 1350 13369
subst 13360 13361 13342 13366 13370
addS 6 1
law 13372
subst 13357 13358 13342 13371 13373
intro 13374
gen 13375
mp 13345 13355 13376
gen 13377
mp 12 13340 13378
intro 13379
+ 0 193
= 13381 193
imp 3 13382
all 13383
+ 0 0
= 13385 0
ind 3
add0 0
law 13388
mp 13386 13387 13389
+ 0 6
= 13391 1
s 2
s 13316
= 13394 193
refl 13393
law 13396
subst 13395 2 1 1350 13397
addS 0 1
law 13399
subst 13392 13393 193 13398 13400
intro 13401
gen 13402
mp 13384 13390 13403
mp 4 13380 13404"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) :=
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
