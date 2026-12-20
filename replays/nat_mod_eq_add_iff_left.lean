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
  peanis_table% "v n5
v n6
v n1
* 1 2
+ 0 3
v n4
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
imp 15 10
v n3
+ 0 17
+ 18 3
v n2
+ 5 20
+ 21 7
= 19 22
imp 23 10
all 24
imp 25 10
imp 26 10
all 27
imp 28 10
+ 17 3
+ 20 7
= 30 31
imp 32 10
all 33
imp 34 10
imp 35 10
all 36
imp 37 10
imp 29 38
imp 38 29
imp 40 10
imp 39 41
imp 42 10
imp 16 43
all 44
all 45
all 46
all 47
all 48"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
v n4
+ 17 69
v n5
* 71 5
+ 70 72
v n3
+ 17 74
* 71 1
+ 75 76
= 73 77
bot
imp 78 79
all 80
imp 81 79
imp 82 79
all 83
imp 84 79
+ 69 72
+ 74 76
= 86 87
imp 88 79
all 89
imp 90 79
imp 91 79
all 92
imp 93 79
imp 85 94
all 95
all 96
all 97
all 98
+ 74 72
+ 17 76
= 100 101
imp 102 79
all 103
imp 104 79
imp 105 79
all 106
imp 107 79
= 86 101
imp 109 79
all 110
imp 111 79
imp 112 79
all 113
imp 114 79
imp 108 115
imp 94 116
all 117
all 118
all 119
all 120
+ 69 17
+ 122 72
+ 74 17
+ 124 76
= 123 125
imp 126 79
all 127
imp 128 79
imp 129 79
all 130
imp 131 79
imp 94 132
all 133
all 134
all 135
all 136
* 69 5
+ 74 138
* 69 1
+ 17 140
= 139 141
imp 142 79
all 143
imp 144 79
imp 145 79
all 146
imp 147 79
+ 17 138
+ 74 140
= 149 150
imp 151 79
all 152
imp 153 79
imp 154 79
all 155
imp 156 79
imp 148 157
all 158
all 159
all 160
v n6
* 162 5
+ 71 163
* 162 1
+ 69 165
= 164 166
imp 167 79
all 168
imp 169 79
imp 170 79
all 171
imp 172 79
+ 71 74
+ 174 163
+ 122 165
= 175 176
imp 177 79
all 178
imp 179 79
imp 180 79
all 181
imp 182 79
+ 74 163
+ 17 165
= 184 185
imp 186 79
all 187
imp 188 79
imp 189 79
all 190
imp 191 79
imp 183 192
imp 173 193
all 194
all 195
all 196
all 197
all 198
imp 94 85
all 200
all 201
all 202
all 203
imp 192 183
imp 173 205
all 206
all 207
all 208
all 209
all 210
hyp
v n7
* 213 5
+ 162 214
* 213 1
+ 71 216
= 215 217
imp 218 79
all 219
imp 220 79
imp 221 79
all 222
imp 223 79
+ 162 69
+ 225 214
+ 71 17
+ 227 216
= 226 228
imp 229 79
all 230
imp 231 79
imp 232 79
all 233
imp 234 79
+ 69 214
+ 17 216
= 236 237
imp 238 79
all 239
imp 240 79
imp 241 79
all 242
imp 243 79
imp 235 244
imp 224 245
v n8
* 247 5
+ 213 248
* 247 1
+ 162 250
= 249 251
imp 252 79
all 253
imp 254 79
imp 255 79
all 256
imp 257 79
+ 213 74
+ 259 248
+ 162 17
+ 261 250
= 260 262
imp 263 79
all 264
imp 265 79
imp 266 79
all 267
imp 268 79
+ 74 248
+ 17 250
= 270 271
imp 272 79
all 273
imp 274 79
imp 275 79
all 276
imp 277 79
imp 269 278
imp 258 279
all 280
v n9
* 282 5
+ 247 283
* 282 1
+ 69 285
= 284 286
imp 287 79
all 288
imp 289 79
imp 290 79
all 291
imp 292 79
+ 247 74
+ 294 283
+ 122 285
= 295 296
imp 297 79
all 298
imp 299 79
imp 300 79
all 301
imp 302 79
+ 74 283
+ 17 285
= 304 305
imp 306 79
all 307
imp 308 79
imp 309 79
all 310
imp 311 79
imp 303 312
imp 293 313
all 314
all 315
v n10
* 317 5
+ 71 318
* 317 1
+ 69 320
= 319 321
imp 322 79
all 323
imp 324 79
imp 325 79
all 326
imp 327 79
+ 174 318
+ 122 320
= 329 330
imp 331 79
all 332
imp 333 79
imp 334 79
all 335
imp 336 79
+ 74 318
+ 17 320
= 338 339
imp 340 79
all 341
imp 342 79
imp 343 79
all 344
imp 345 79
imp 337 346
imp 328 347
all 348
all 349
all 350
spec 198 69 212
spec 351 74 352
spec 316 17 353
spec 281 5 354
spec 246 1 355
mp 173 356 212
mp 183 357 212
intro 358
mp 193 212 359
imp 244 235
imp 224 361
imp 278 269
imp 258 363
all 364
imp 312 303
imp 293 366
all 367
all 368
imp 346 337
imp 328 370
all 371
all 372
all 373
spec 210 69 212
spec 374 74 375
spec 369 17 376
spec 365 5 377
spec 362 1 378
mp 173 379 212
mp 192 380 212
intro 381
mp 205 360 382
intro 383
intro 384
gen 385
gen 386
gen 387
gen 388
gen 389
intro 390
+ 69 74
+ 392 163
= 393 176
imp 394 79
all 395
imp 396 79
imp 397 79
all 398
imp 399 79
+ 392 165
= 175 401
imp 402 79
all 403
imp 404 79
imp 405 79
all 406
imp 407 79
+ 71 69
+ 409 216
= 226 410
imp 411 79
all 412
imp 413 79
imp 414 79
all 415
imp 416 79
+ 409 214
= 418 237
imp 419 79
all 420
imp 421 79
imp 422 79
all 423
imp 424 79
= 226 237
imp 426 79
all 427
imp 428 79
imp 429 79
all 430
imp 431 79
imp 425 432
imp 417 433
+ 213 71
+ 435 248
+ 74 250
= 436 437
imp 438 79
all 439
imp 440 79
imp 441 79
all 442
imp 443 79
= 436 271
imp 445 79
all 446
imp 447 79
imp 448 79
all 449
imp 450 79
imp 278 451
imp 444 452
all 453
+ 69 283
+ 74 285
= 455 456
imp 457 79
all 458
imp 459 79
imp 460 79
all 461
imp 462 79
= 455 305
imp 464 79
all 465
imp 466 79
imp 467 79
all 468
imp 469 79
imp 312 470
imp 463 471
all 472
all 473
+ 74 5
spec 120 69 212
spec 474 475 476
spec 454 18 477
spec 434 25 478
+ 261 214
= 480 228
imp 481 79
all 482
imp 483 79
imp 484 79
all 485
imp 486 79
imp 224 487
= 249 437
imp 489 79
all 490
imp 491 79
imp 492 79
all 493
imp 494 79
+ 213 17
+ 496 248
+ 124 250
= 497 498
imp 499 79
all 500
imp 501 79
imp 502 79
all 503
imp 504 79
imp 495 505
all 506
+ 122 283
+ 124 285
= 508 509
imp 510 79
all 511
imp 512 79
imp 513 79
all 514
imp 515 79
imp 463 516
all 517
all 518
spec 136 69 212
spec 519 74 520
spec 507 17 521
spec 488 5 522
mp 173 523 212
mp 408 479 524
+ 74 216
= 236 526
imp 527 79
all 528
imp 529 79
imp 530 79
all 531
imp 532 79
+ 70 214
+ 75 216
= 534 535
imp 536 79
all 537
imp 538 79
imp 539 79
all 540
imp 541 79
imp 533 542
+ 71 248
= 544 437
imp 545 79
all 546
imp 547 79
imp 548 79
all 549
imp 550 79
+ 17 71
+ 552 248
+ 75 250
= 553 554
imp 555 79
all 556
imp 557 79
imp 558 79
all 559
imp 560 79
imp 551 561
all 562
+ 70 283
+ 75 285
= 564 565
imp 566 79
all 567
imp 568 79
imp 569 79
all 570
imp 571 79
imp 463 572
all 573
all 574
spec 203 69 212
spec 575 5 576
spec 563 1 577
spec 543 17 578
mp 192 579 212
mp 400 525 580
intro 581
intro 582
gen 583
gen 584
gen 585
gen 586
gen 587
mp 211 391 588
intro 589
+ 74 71
+ 591 163
+ 74 69
+ 593 165
= 592 594
imp 595 79
all 596
imp 597 79
imp 598 79
all 599
imp 600 79
+ 69 162
+ 602 214
+ 69 71
+ 604 216
= 603 605
imp 606 79
all 607
imp 608 79
imp 609 79
all 610
imp 611 79
* 162 17
+ 591 613
= 614 594
imp 615 79
all 616
imp 617 79
spec 610 5 212
spec 616 1 212
= 614 1
+ 17 86
+ 71 613
+ 74 623
= 624 1
+ 17 87
+ 69 163
+ 74 627
= 628 1
* 1 71
+ 630 75
+ 593 163
= 1 632
= 632 1
+ 75 630
* 5 162
+ 593 636
= 637 1
+ 630 74
+ 17 639
+ 636 1
+ 74 641
+ 74 1
+ 636 643
= 642 644
+ 69 8
+ 69 1
+ 5 647
= 646 648
all 649
spec 34 17 212
spec 650 630 651
spec 645 74 652
+ 74 630
+ 17 654
+ 69 636
+ 74 656
= 657 643
+ 1 69
= 647 659
spec 15 74 212
spec 660 630 661
refl 655
law 663
subst 658 654 639 662 664
+ 593 1
+ 74 647
= 666 667
+ 69 5
+ 669 1
= 670 646
all 671
spec 23 17 212
spec 672 74 673
spec 668 630 674
subst 638 655 640 665 675
subst 638 640 631 653 676
= 632 666
* 1 162
= 165 679
spec 59 71 212
spec 680 1 681
refl 77
law 683
subst 678 76 630 682 684
subst 634 635 631 677 685
subst 633 77 631 686 684
= 628 643
= 627 1
= 627 647
refl 87
law 691
subst 690 76 630 682 692
subst 689 654 639 662 693
refl 626
law 695
subst 688 87 639 694 696
subst 629 640 631 653 697
subst 629 631 77 687 698
= 624 643
refl 622
law 701
subst 700 86 87 212 702
subst 625 626 77 699 703
* 5 71
+ 705 70
= 1 624
+ 705 69
+ 17 708
* 17 162
+ 710 1
+ 74 711
+ 710 643
= 712 713
spec 650 705 651
spec 714 69 715
= 623 1
+ 69 705
+ 71 1
+ 1 71
= 719 720
spec 15 69 212
spec 721 705 722
= 623 719
spec 680 5 681
refl 86
law 726
subst 724 72 705 725 727
subst 717 718 708 723 728
subst 700 86 708 729 702
subst 625 709 706 716 730
subst 707 622 706 731 702
+ 70 705
+ 591 710
= 734 1
+ 17 718
+ 71 710
+ 74 737
= 738 643
refl 736
law 740
subst 739 718 708 723 741
+ 591 1
+ 74 719
= 743 744
spec 672 69 673
spec 745 705 746
subst 735 736 709 742 747
subst 735 709 706 716 748
= 614 743
refl 73
law 751
subst 750 72 705 725 752
subst 621 733 706 749 753
subst 621 706 622 732 754
subst 621 622 77 704 755
mp 78 620 756
intro 757
mp 618 619 758
intro 759
mp 612 212 760
intro 761
gen 762
mp 90 212 763
intro 764
dne 765
mp 601 212 766
intro 767
gen 768
mp 93 212 769
intro 770
dne 771
intro 772
gen 773
gen 774
gen 775
gen 776
mp 204 590 777
intro 778
imp 542 533
imp 561 551
all 781
imp 572 463
all 783
all 784
spec 98 69 212
spec 785 5 786
spec 782 1 787
spec 780 17 788
+ 174 165
= 393 790
imp 791 79
all 792
imp 793 79
imp 794 79
all 795
imp 796 79
+ 225 216
= 418 798
imp 799 79
all 800
imp 801 79
imp 802 79
all 803
imp 804 79
imp 432 425
imp 805 806
+ 162 71
+ 808 248
= 809 437
imp 810 79
all 811
imp 812 79
imp 813 79
all 814
imp 815 79
= 809 271
imp 817 79
all 818
imp 819 79
imp 820 79
all 821
imp 822 79
imp 278 823
imp 816 824
all 825
spec 474 18 476
spec 826 475 827
spec 807 25 828
+ 71 165
= 627 830
imp 831 79
all 832
imp 833 79
imp 834 79
all 835
imp 836 79
+ 71 214
+ 162 216
= 838 839
imp 840 79
all 841
imp 842 79
imp 843 79
all 844
imp 845 79
+ 227 214
+ 261 216
= 847 848
imp 849 79
all 850
imp 851 79
imp 852 79
all 853
imp 854 79
imp 846 855
+ 162 248
= 857 437
imp 858 79
all 859
imp 860 79
imp 861 79
all 862
imp 863 79
+ 261 248
= 865 498
imp 866 79
all 867
imp 868 79
imp 869 79
all 870
imp 871 79
imp 864 872
all 873
spec 519 17 520
spec 874 74 875
spec 856 5 876
= 215 237
imp 878 79
all 879
imp 880 79
imp 881 79
all 882
imp 883 79
+ 17 214
= 885 839
imp 886 79
all 887
imp 888 79
imp 889 79
all 890
imp 891 79
imp 884 892
+ 17 248
= 894 437
imp 895 79
all 896
imp 897 79
imp 898 79
all 899
imp 900 79
imp 278 901
all 902
spec 160 69 212
spec 903 74 904
spec 893 17 905
mp 173 906 212
mp 837 877 907
mp 797 829 908
mp 183 909 212
mp 400 789 910
intro 911
intro 912
gen 913
gen 914
gen 915
gen 916
gen 917
mp 199 779 918
intro 919
+ 69 76
= 100 921
imp 922 79
all 923
imp 924 79
imp 925 79
all 926
imp 927 79
spec 835 1 212
= 141 139
spec 923 5 212
* 71 17
+ 69 932
= 1 933
refl 139
law 935
subst 934 139 141 212 936
mp 930 931 937
intro 938
mp 925 929 939
intro 940
mp 837 212 941
intro 942
gen 943
mp 144 212 944
intro 945
dne 946
mp 928 212 947
intro 948
gen 949
mp 147 212 950
intro 951
dne 952
intro 953
gen 954
gen 955
gen 956
mp 161 920 957
intro 958
+ 174 613
= 960 401
imp 961 79
all 962
imp 963 79
spec 415 5 212
spec 962 1 212
= 960 1
+ 86 17
+ 623 74
= 969 1
+ 87 17
+ 627 74
= 972 1
= 1 393
= 393 1
+ 1 163
= 393 976
spec 660 17 661
refl 125
law 979
subst 977 124 75 978 980
subst 975 77 635 685 981
subst 975 635 631 677 982
subst 974 125 631 983 980
+ 639 17
+ 636 69
+ 986 74
= 987 1
+ 630 124
+ 636 392
= 990 641
refl 989
law 992
subst 991 124 75 978 993
+ 986 1
+ 636 647
= 995 996
* 17 213
+ 998 5
+ 999 1
+ 998 8
= 1000 1001
all 1002
spec 23 630 212
spec 1003 74 1004
spec 997 17 1005
subst 988 989 631 994 1006
+ 1 74
= 972 1008
refl 971
law 1010
subst 1009 87 639 694 1011
subst 973 985 631 1007 1012
subst 973 631 125 984 1013
= 969 1008
refl 968
law 1016
subst 1015 86 87 212 1017
subst 970 971 125 1014 1018
= 1 969
+ 708 17
+ 710 71
+ 1022 74
= 1023 1
+ 705 122
+ 710 174
= 1026 711
spec 721 17 722
refl 1025
law 1029
subst 1027 122 70 1028 1030
+ 1022 1
+ 710 719
= 1032 1033
* 74 213
+ 1035 5
+ 1036 1
+ 1035 8
= 1037 1038
all 1039
spec 23 705 212
spec 1040 69 1041
spec 1034 17 1042
subst 1024 1025 706 1031 1043
subst 1015 86 708 729 1017
subst 970 1021 706 1044 1045
subst 1020 968 706 1046 1017
+ 1 613
= 960 1048
refl 123
law 1050
subst 1049 122 70 1028 1051
subst 967 73 733 753 1052
subst 967 733 706 749 1053
subst 967 706 968 1047 1054
subst 967 968 125 1019 1055
mp 126 966 1056
intro 1057
mp 964 965 1058
intro 1059
mp 417 212 1060
intro 1061
gen 1062
mp 90 212 1063
intro 1064
dne 1065
mp 408 212 1066
intro 1067
gen 1068
mp 93 212 1069
intro 1070
dne 1071
intro 1072
gen 1073
gen 1074
gen 1075
gen 1076
mp 137 959 1077
intro 1078
+ 74 165
= 164 1080
imp 1081 79
all 1082
imp 1083 79
imp 1084 79
all 1085
imp 1086 79
+ 69 216
= 215 1088
imp 1089 79
all 1090
imp 1091 79
imp 1092 79
all 1093
imp 1094 79
= 838 1088
imp 1096 79
all 1097
imp 1098 79
imp 1099 79
all 1100
+ 71 250
= 249 1102
imp 1103 79
all 1104
imp 1105 79
imp 1106 79
all 1107
imp 1108 79
+ 162 285
= 284 1110
imp 1111 79
all 1112
imp 1113 79
imp 1114 79
all 1115
imp 1116 79
* 247 122
+ 213 1118
= 1119 1102
imp 1120 79
all 1121
imp 1122 79
spec 1115 475 212
* 213 475
+ 162 1125
* 213 25
+ 69 1127
= 1126 1128
spec 1121 25 212
= 1119 1
* 213 74
+ 162 1132
+ 1133 214
* 247 69
+ 213 1135
* 247 17
+ 1136 1137
= 1138 1
* 213 17
+ 71 1140
+ 1141 214
* 247 74
+ 162 1143
+ 1144 1137
= 1145 1
+ 838 1140
+ 162 1137
+ 1148 1143
= 1149 1
+ 1088 1140
+ 544 1143
= 1152 1
* 1 213
+ 998 69
+ 1154 1155
* 247 475
+ 71 1157
= 1 1158
= 1158 1
+ 1154 998
+ 69 1161
* 5 247
* 74 247
+ 1163 1164
+ 71 1165
= 1166 1
+ 69 998
+ 1154 1168
+ 71 1164
+ 1163 1170
+ 1163 1
= 1171 1172
spec 721 998 722
refl 1169
law 1175
subst 1173 1168 1155 1174 1176
+ 71 1172
+ 1163 719
= 1178 1179
+ 162 8
+ 162 1
+ 5 1182
= 1181 1183
all 1184
spec 34 69 212
spec 1185 1154 1186
spec 1180 998 1187
subst 1167 1169 1156 1177 1188
= 1158 719
= 1157 1
* 213 42
+ 5 74
* 247 1193
= 1194 1
+ 216 1140
+ 248 1143
= 1197 1
+ 1154 1140
+ 1163 1143
= 1200 1172
* 1 247
= 250 1202
spec 59 213 212
spec 1203 17 1204
refl 1199
law 1206
subst 1201 1140 998 1205 1207
+ 1 1143
= 1197 1209
spec 1203 1 1204
refl 1196
law 1212
subst 1210 216 1154 1211 1213
subst 1198 1199 1161 1208 1214
* 247 8
+ 248 250
= 1216 1217
* 282 8
+ 283 285
= 1219 1220
all 1221
spec 67 213 212
spec 1222 1 1223
spec 1218 17 1224
subst 1195 1196 1161 1215 1225
= 1157 250
= 643 1008
spec 15 17 212
spec 1228 1 1229
refl 1127
law 1231
subst 1227 25 42 1230 1232
subst 1191 1192 1161 1226 1233
refl 1128
law 1235
subst 1190 1127 1161 1234 1236
subst 1160 1162 1156 1189 1237
subst 1159 1128 1156 1238 1236
+ 1154 69
+ 1240 998
+ 1163 71
+ 1242 1164
= 1243 1
+ 1242 1
= 1245 1179
* 17 282
+ 1247 5
+ 1248 1
+ 1247 8
= 1249 1250
all 1251
spec 23 1154 212
spec 1252 69 1253
spec 1246 998 1254
subst 1244 1169 1156 1177 1255
+ 1240 1140
+ 1242 1143
= 1258 1245
refl 1257
law 1260
subst 1259 1140 998 1205 1261
= 1152 1209
= 544 1
+ 69 1154
spec 721 1154 722
= 544 719
refl 1088
law 1268
subst 1267 216 1154 1211 1269
subst 1264 1265 1240 1266 1270
refl 1151
law 1272
subst 1263 1088 1240 1271 1273
subst 1153 1257 1241 1262 1274
subst 1153 1241 1156 1256 1275
subst 1153 1156 1128 1239 1276
= 1149 1209
refl 1147
law 1279
subst 1278 838 1088 212 1280
subst 1150 1151 1128 1277 1281
* 5 213
+ 998 71
+ 1283 1284
= 1 1149
+ 1283 71
+ 1287 998
* 17 247
+ 1289 162
+ 1290 1164
= 1291 1
+ 71 998
+ 1283 1293
+ 162 1164
+ 1289 1295
+ 1289 1
= 1296 1297
+ 1 162
= 1182 1299
spec 15 71 212
spec 1300 998 1301
refl 1294
law 1303
subst 1298 1293 1284 1302 1304
+ 1290 1
+ 1289 1182
= 1306 1307
* 74 282
+ 1309 5
+ 1310 1
+ 1309 8
= 1311 1312
all 1313
spec 23 1283 212
spec 1314 71 1315
spec 1308 998 1316
subst 1292 1294 1285 1305 1317
+ 1287 1140
+ 1290 1143
= 1320 1306
refl 1319
law 1322
subst 1321 1140 998 1205 1323
= 1148 1
+ 71 1283
spec 1300 1283 1301
= 1148 1182
spec 1203 5 1204
refl 838
law 1330
subst 1328 214 1283 1329 1331
subst 1325 1326 1287 1327 1332
subst 1278 838 1287 1333 1280
subst 1150 1319 1288 1324 1334
subst 1150 1288 1285 1318 1335
subst 1286 1147 1285 1336 1280
+ 1284 1283
+ 1164 162
+ 1339 1289
= 1340 1
+ 998 1287
+ 1164 1297
+ 1164 1
+ 1289 1344
= 1343 1345
* 69 282
+ 1347 8
+ 1347 1
+ 5 1349
= 1348 1350
all 1351
spec 34 998 212
spec 1352 1283 1353
spec 1346 71 1354
+ 998 1326
+ 162 1289
+ 1164 1357
= 1358 1344
refl 1356
law 1360
subst 1359 1326 1287 1327 1361
+ 1339 1
+ 1164 1182
= 1363 1364
+ 1347 5
+ 1366 1
= 1367 1348
all 1368
spec 23 998 212
spec 1369 71 1370
spec 1365 1283 1371
subst 1341 1356 1342 1362 1372
subst 1341 1342 1285 1355 1373
+ 1284 214
+ 1339 1137
= 1376 1363
refl 1375
law 1378
subst 1377 214 1283 1329 1379
+ 1 1137
= 1145 1381
= 1144 1
= 1144 1182
refl 1141
law 1385
subst 1384 1140 998 1205 1386
subst 1383 1293 1284 1302 1387
refl 1142
law 1389
subst 1382 1141 1284 1388 1390
subst 1146 1375 1338 1380 1391
subst 1146 1338 1285 1374 1392
subst 1146 1285 1147 1337 1393
subst 1146 1147 1128 1282 1394
= 1138 1381
refl 1134
law 1397
subst 1396 1133 1141 212 1398
subst 1139 1142 1128 1395 1399
+ 1035 162
+ 1283 1401
= 1 1138
+ 1401 1283
* 69 247
+ 1405 213
+ 1406 1289
= 1407 1
+ 1283 162
+ 1035 1409
+ 1405 1297
+ 1405 1
+ 1289 1412
= 1411 1413
* 71 282
+ 1415 8
+ 1415 1
+ 5 1417
= 1416 1418
all 1419
spec 34 1035 212
spec 1420 1283 1421
spec 1414 162 1422
+ 162 1283
+ 1035 1424
+ 213 1289
+ 1405 1426
= 1427 1412
+ 213 1
+ 1 213
= 1429 1430
spec 15 162 212
spec 1431 1283 1432
refl 1425
law 1434
subst 1428 1424 1409 1433 1435
+ 1406 1
+ 1405 1429
= 1437 1438
+ 1415 5
+ 1440 1
= 1441 1416
all 1442
spec 23 1035 212
spec 1443 162 1444
spec 1439 1283 1445
subst 1408 1425 1410 1436 1446
subst 1408 1410 1402 1423 1447
+ 1401 214
+ 1406 1137
= 1450 1437
refl 1449
law 1452
subst 1451 214 1283 1329 1453
= 1136 1
+ 162 1035
spec 1431 1035 1432
= 1136 1429
spec 1203 74 1204
refl 1133
law 1460
subst 1458 1132 1035 1459 1461
subst 1455 1456 1401 1457 1462
subst 1396 1133 1401 1463 1398
subst 1139 1449 1404 1454 1464
subst 1139 1404 1402 1448 1465
subst 1403 1134 1402 1466 1398
+ 1283 1035
+ 162 1468
+ 1289 1405
+ 213 1470
= 1471 1
+ 1283 1456
+ 213 1405
+ 1289 1474
= 1475 1297
refl 1473
law 1477
subst 1476 1456 1401 1457 1478
+ 213 1297
+ 1289 1429
= 1480 1481
+ 247 8
+ 247 1
+ 5 1484
= 1483 1485
all 1486
spec 34 162 212
spec 1487 1283 1488
spec 1482 1035 1489
subst 1472 1473 1402 1479 1490
= 1119 1429
= 1118 1
* 213 1193
* 247 70
= 1495 1
+ 214 1132
+ 1137 1135
= 1498 1
+ 1283 1132
+ 1289 1135
= 1501 1297
refl 1500
law 1503
subst 1502 1132 1035 1459 1504
+ 1 1135
= 1498 1506
refl 1497
law 1508
subst 1507 214 1283 1329 1509
subst 1499 1500 1468 1505 1510
* 247 25
+ 1137 250
= 1512 1513
spec 1222 5 1223
spec 1514 74 1515
subst 1496 1497 1468 1511 1516
= 1118 250
spec 660 5 661
refl 1125
law 1520
subst 1518 475 1193 1519 1521
subst 1493 1494 1468 1517 1522
refl 1126
law 1524
subst 1492 1125 1468 1523 1525
subst 1131 1469 1402 1491 1526
subst 1131 1402 1134 1467 1527
subst 1131 1134 1128 1400 1528
mp 1129 1130 1529
intro 1530
mp 1123 1124 1531
intro 1532
mp 1117 212 1533
intro 1534
gen 1535
mp 1098 212 1536
intro 1537
dne 1538
mp 1109 212 1539
intro 1540
gen 1541
mp 1101 212 1542
intro 1543
dne 1544
mp 1095 212 1545
intro 1546
gen 1547
mp 90 212 1548
intro 1549
dne 1550
mp 1087 212 1551
intro 1552
gen 1553
mp 93 212 1554
intro 1555
dne 1556
intro 1557
intro 1558
gen 1559
gen 1560
gen 1561
gen 1562
mp 121 1079 1563
intro 1564
= 623 166
imp 1566 79
all 1567
imp 1568 79
spec 222 5 212
spec 1567 1 212
= 622 626
+ 1 623
+ 1 627
= 1573 1574
= 623 627
imp 1575 1576
+ 1 1133
= 1578 13
= 1133 5
imp 1579 1580
all 1581
spec 46 86 212
spec 1582 87 1583
spec 1577 17 1584
= 1 628
subst 1586 626 631 698 696
subst 634 631 626 1587 686
subst 621 77 626 1588 212
= 1 614
subst 1590 73 706 754 752
subst 625 706 73 1591 731
subst 625 73 626 1589 1592
mp 1572 1585 1593
mp 88 1571 1594
intro 1595
mp 1569 1570 1596
intro 1597
mp 224 212 1598
intro 1599
gen 1600
mp 81 212 1601
intro 1602
dne 1603
mp 173 212 1604
intro 1605
gen 1606
mp 84 212 1607
intro 1608
dne 1609
intro 1610
gen 1611
gen 1612
gen 1613
gen 1614
mp 99 1565 1615
intro 1616
s 1
+ 5 1618
* 17 1619
* 17 1618
+ 62 1621
= 1620 1622
imp 65 1623
all 1624
+ 1 0
* 5 1626
* 5 0
+ 52 1628
= 1627 1629
ind 65
+ 5 0
* 17 1632
= 1633 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1637 1638
* 17 0
= 1 1640
mul0 5
law 1642
refl 1628
law 1644
subst 1641 1628 0 1643 1645
refl 1636
law 1647
subst 1639 0 1628 1646 1648
= 1 1637
add0 52
law 1651
subst 1650 1636 52 1652 1648
subst 1635 1636 1629 1649 1653
= 1633 63
add0 1
law 1656
refl 1627
law 1658
subst 1655 1626 1 1657 1659
subst 1634 52 1629 1654 1660
mp 1630 1631 1661
+ 17 6
* 74 1663
= 1664 1
* 17 9
s 18
* 74 1667
= 1668 1
+ 61 17
* 74 18
+ 1671 74
= 1672 1
+ 64 17
* 74 17
* 74 5
+ 1675 1676
+ 1677 74
= 1678 1
+ 63 17
+ 62 1680
+ 1676 74
+ 1675 1682
+ 1675 1
= 1683 1684
* 74 6
= 1 1686
mulS 17 1
law 1688
refl 1621
law 1690
subst 1687 1621 1680 1689 1691
refl 1681
law 1693
subst 1685 1680 1621 1692 1694
+ 1677 1
+ 1676 1
+ 1675 1697
= 1696 1698
* 69 74
+ 1700 5
+ 1701 1
+ 1700 8
= 1702 1703
all 1704
spec 23 62 212
spec 1705 63 1706
spec 1699 17 1707
subst 1679 1681 1622 1695 1708
= 1672 1008
refl 1670
law 1711
subst 1710 61 64 212 1712
subst 1673 1674 1622 1709 1713
mulS 17 8
law 1715
subst 1669 1670 1622 1714 1716
* 74 1
= 1664 1718
addS 5 1
law 1720
refl 1620
law 1722
subst 1719 1619 9 1721 1723
subst 1665 1666 1622 1717 1724
intro 1725
gen 1726
mp 1625 1662 1727
gen 1728
gen 1729
mp 68 1617 1730
intro 1731
* 5 1618
* 1618 5
= 1733 1734
imp 58 1735
all 1736
* 1 0
= 1738 48
ind 58
= 1628 1
* 0 5
= 1 1742
spec 49 1 212
refl 48
law 1745
subst 1743 48 0 1744 1746
mul0 1
law 1748
subst 1741 0 48 1747 1749
mp 1739 1740 1750
* 17 6
= 1752 1
+ 52 5
+ 62 17
= 1755 1
+ 57 5
* 6 17
= 1 1758
spec 55 1 212
spec 54 5 1760
refl 1734
law 1762
subst 1759 1734 1757 1761 1763
= 1755 42
refl 1754
law 1766
subst 1765 52 57 212 1767
subst 1756 1757 1734 1764 1768
mulS 5 1
law 1770
subst 1753 1754 1734 1769 1771
intro 1772
gen 1773
mp 1737 1751 1774
gen 1775
mp 60 1732 1776
intro 1777
* 6 1618
+ 1733 1618
= 1779 1780
imp 54 1781
all 1782
* 1618 0
+ 1738 0
= 1784 1785
ind 54
* 6 0
= 1788 1
= 0 1
+ 1628 0
= 1 1791
add0 1738
law 1793
refl 1785
law 1795
subst 1792 1785 1738 1794 1796
= 1 1628
refl 1738
law 1799
subst 1798 1738 0 1749 1800
subst 1790 1738 1785 1797 1801
mul0 1618
law 1803
subst 1789 0 1785 1802 1804
mp 1786 1787 1805
s 17
* 1807 6
= 1808 1
+ 51 6
* 1807 5
+ 1811 1807
= 1812 1
+ 53 6
+ 62 5
+ 1815 1807
= 1816 1
+ 53 5
s 1818
+ 1815 17
s 1820
= 1821 1
+ 1754 1
s 1823
+ 1755 5
s 1825
= 1826 1
+ 1754 1618
+ 1755 6
+ 1 6
= 1829 1830
= 1 1752
refl 1733
law 1833
subst 1832 1733 1754 1771 1834
refl 1828
law 1836
subst 1831 1754 1733 1835 1837
= 1 1829
addS 1754 1
law 1840
subst 1839 1828 1824 1841 1837
subst 1827 1828 1780 1838 1842
= 1821 1618
+ 1815 1
+ 1638 5
= 1845 1846
+ 1675 5
+ 1848 1
+ 1684 5
= 1849 1850
all 1851
spec 29 52 212
spec 1852 1 1853
spec 1847 5 1854
refl 1819
law 1856
subst 1844 1818 1823 1855 1857
subst 1822 1824 1780 1843 1858
addS 53 5
law 1860
subst 1817 1819 1780 1859 1861
+ 1 1807
= 1812 1863
refl 1810
law 1865
subst 1864 51 53 212 1866
subst 1813 1814 1780 1862 1867
mulS 6 1
law 1869
subst 1809 1810 1780 1868 1870
intro 1871
gen 1872
mp 1783 1806 1873
gen 1874
mp 56 1778 1875
intro 1876
* 0 1618
= 1878 0
imp 49 1879
all 1880
* 0 0
= 1882 0
ind 49
mul0 0
law 1885
mp 1883 1884 1886
* 0 6
= 1888 1
+ 48 0
+ 1742 0
= 1891 1
add0 48
law 1893
subst 1892 48 0 212 1894
mulS 0 1
law 1896
subst 1889 1890 0 1895 1897
intro 1898
gen 1899
mp 1881 1887 1900
mp 50 1877 1901
intro 1902
= 643 25
= 74 17
imp 1904 1905
= 647 8
= 69 5
imp 1907 1908
all 1909
spec 40 17 212
spec 1910 5 1911
spec 1906 1 1912
= 475 1
= 1193 1
spec 15 1 212
spec 14 5 1916
subst 1915 13 8 1917 212
subst 1914 42 8 1918 1230
mp 36 1913 1919
intro 1920
gen 1921
gen 1922
gen 1923
mp 47 1903 1924
intro 1925
+ 17 1618
= 1927 1619
imp 1928 37
imp 38 1929
all 1930
= 1632 1626
= 5 1
imp 1932 1933
ind 38
= 17 1
+ 17 0
= 1937 1
subst 1938 1626 1 1657 212
= 1 1937
add0 5
law 1941
refl 1632
law 1943
subst 1940 1632 5 1942 1944
subst 1936 1632 1 1939 1945
intro 1946
mp 1934 1935 1947
s 25
= 1949 9
inj 25 8
law 1951
s 475
= 1953 1
+ 74 6
= 1955 1
subst 1956 1619 9 1721 212
= 1 1955
addS 17 1
law 1959
refl 1927
law 1961
subst 1958 1927 1949 1960 1962
subst 1954 1927 9 1957 1963
mp 1950 1952 1964
mp 36 212 1965
intro 1966
intro 1967
gen 1968
mp 1931 1948 1969
gen 1970
gen 1971
mp 41 1926 1972
intro 1973
+ 74 18
= 1975 1
+ 124 5
= 1977 1
+ 5 17
+ 1979 1
+ 75 1
+ 17 643
= 1981 1982
+ 475 1
+ 74 8
= 1984 1985
all 1986
spec 23 5 212
spec 1987 17 1988
spec 1983 1 1989
= 1977 13
spec 1228 5 1229
refl 19
law 1993
subst 1991 18 1979 1992 1994
subst 1978 1980 31 1990 1995
= 1 1977
+ 124 1
+ 74 25
= 1998 1999
spec 672 5 673
spec 2000 1 2001
subst 1997 19 20 2002 1994
subst 1976 19 31 1996 2003
gen 2004
gen 2005
gen 2006
mp 35 1974 2007
intro 2008
+ 17 13
+ 475 17
= 1 2011
spec 672 1 673
spec 1986 5 2013
refl 26
law 2015
subst 2012 26 2010 2014 2016
= 1975 643
= 25 42
spec 15 5 212
spec 2019 1 2020
refl 20
law 2022
subst 2018 8 13 2021 2023
subst 1976 2010 26 2017 2024
subst 1978 20 26 2025 2002
gen 2026
gen 2027
gen 2028
mp 30 2009 2029
intro 2030
+ 18 1618
+ 17 1619
= 2032 2033
imp 21 2034
all 2035
+ 8 0
+ 5 1626
= 2037 2038
ind 21
+ 18 0
= 2041 1
= 18 25
= 1 1632
refl 1626
law 2045
subst 2044 1626 1 1657 2046
refl 8
law 2048
subst 2043 1 1626 2047 2049
add0 8
law 2051
subst 2042 8 2038 2050 2052
mp 2039 2040 2053
+ 124 6
= 2055 1
s 19
s 1977
= 2058 1
s 20
s 1975
= 2061 1
+ 17 9
+ 74 1667
= 2064 643
= 1 1663
refl 1619
law 2067
subst 2066 1619 9 1721 2068
refl 2063
law 2070
subst 2065 9 1619 2069 2071
= 1 2064
addS 17 8
law 2074
subst 2073 2063 2060 2075 2071
subst 2062 2063 2033 2072 2076
= 2058 1618
refl 2057
law 2079
subst 2078 19 20 212 2080
subst 2059 2060 2033 2077 2081
addS 18 1
law 2083
subst 2056 2057 2033 2082 2084
intro 2085
gen 2086
mp 2036 2054 2087
gen 2088
gen 2089
mp 24 2031 2090
intro 2091
+ 1618 5
= 1619 2093
imp 14 2094
all 2095
= 1626 2
ind 14
= 1632 1
+ 0 5
= 1 2100
spec 3 1 212
refl 2
law 2103
subst 2101 2 1 2102 2104
subst 2099 1 2 2105 1657
mp 2097 2098 2106
= 1663 1
= 1667 1
s 13
+ 6 17
= 1 2111
spec 11 1 212
spec 10 5 2113
refl 2093
law 2115
subst 2112 2093 2110 2114 2116
= 1667 1618
refl 9
law 2119
subst 2118 8 13 212 2120
subst 2109 2110 2093 2117 2121
subst 2108 9 2093 2122 1721
intro 2123
gen 2124
mp 2096 2107 2125
gen 2126
mp 16 2092 2127
intro 2128
+ 6 1618
s 1619
= 2130 2131
imp 10 2132
all 2133
+ 1618 0
s 1626
= 2135 2136
ind 10
+ 6 0
= 2139 1
= 6 1618
refl 1618
law 2142
subst 2141 1 1626 2047 2143
add0 1618
law 2145
subst 2140 1618 2136 2144 2146
mp 2137 2138 2147
+ 1807 6
= 2149 1
s 7
+ 1807 5
s 2152
= 2153 1
s 9
s 1667
= 2156 1618
refl 2155
law 2158
subst 2157 9 1619 2069 2159
= 2153 1618
refl 2151
law 2162
subst 2161 7 9 212 2163
subst 2154 2155 2131 2160 2164
addS 6 1
law 2166
subst 2150 2151 2131 2165 2167
intro 2168
gen 2169
mp 2134 2148 2170
gen 2171
mp 12 2129 2172
intro 2173
+ 0 1618
= 2175 1618
imp 3 2176
all 2177
+ 0 0
= 2179 0
ind 3
add0 0
law 2182
mp 2180 2181 2183
+ 0 6
= 2185 1
s 2
s 2100
= 2188 1618
refl 2187
law 2190
subst 2189 2 1 212 2191
addS 0 1
law 2193
subst 2186 2187 1618 2192 2194
intro 2195
gen 2196
mp 2178 2184 2197
mp 4 2174 2198"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 15
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 15 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6))))) → (((∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6)))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))))))))))))) :=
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
