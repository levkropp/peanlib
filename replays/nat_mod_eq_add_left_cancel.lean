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
imp 16 39
all 40
all 41
all 42
all 43
all 44"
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
+ 69 74
v n6
* 163 5
+ 162 164
* 163 1
+ 122 166
= 165 167
imp 168 79
all 169
imp 170 79
imp 171 79
all 172
imp 173 79
v n7
* 175 5
+ 70 176
* 175 1
+ 75 178
= 177 179
imp 180 79
all 181
imp 182 79
imp 183 79
all 184
imp 185 79
+ 69 176
+ 74 178
= 187 188
imp 189 79
all 190
imp 191 79
imp 192 79
all 193
imp 194 79
imp 186 195
+ 17 71
v n8
* 198 5
+ 197 199
* 198 1
+ 75 201
= 200 202
imp 203 79
all 204
imp 205 79
imp 206 79
all 207
imp 208 79
+ 71 199
+ 74 201
= 210 211
imp 212 79
all 213
imp 214 79
imp 215 79
all 216
imp 217 79
imp 209 218
all 219
v n9
* 221 5
+ 70 222
* 221 1
+ 75 224
= 223 225
imp 226 79
all 227
imp 228 79
imp 229 79
all 230
imp 231 79
+ 69 222
+ 74 224
= 233 234
imp 235 79
all 236
imp 237 79
imp 238 79
all 239
imp 240 79
imp 232 241
all 242
all 243
hyp
spec 98 69 245
spec 244 5 246
spec 220 1 247
spec 196 17 248
+ 71 74
+ 250 164
= 251 167
imp 252 79
all 253
imp 254 79
imp 255 79
all 256
imp 257 79
+ 250 166
= 165 259
imp 260 79
all 261
imp 262 79
imp 263 79
all 264
imp 265 79
+ 71 69
+ 267 176
+ 163 69
+ 269 178
= 268 270
imp 271 79
all 272
imp 273 79
imp 274 79
all 275
imp 276 79
+ 269 176
+ 17 178
= 278 279
imp 280 79
all 281
imp 282 79
imp 283 79
all 284
imp 285 79
= 268 279
imp 287 79
all 288
imp 289 79
imp 290 79
all 291
imp 292 79
imp 286 293
imp 277 294
+ 163 71
+ 296 199
= 297 211
imp 298 79
all 299
imp 300 79
imp 301 79
all 302
imp 303 79
+ 74 199
+ 17 201
= 305 306
imp 307 79
all 308
imp 309 79
imp 310 79
all 311
imp 312 79
= 297 306
imp 314 79
all 315
imp 316 79
imp 317 79
all 318
imp 319 79
imp 313 320
imp 304 321
all 322
+ 74 5
+ 74 222
+ 17 224
= 325 326
imp 327 79
all 328
imp 329 79
imp 330 79
all 331
imp 332 79
= 233 326
imp 334 79
all 335
imp 336 79
imp 337 79
all 338
imp 339 79
imp 333 340
imp 241 341
all 342
all 343
spec 120 69 245
spec 344 18 345
spec 323 324 346
spec 295 25 347
+ 69 164
+ 71 166
= 349 350
imp 351 79
all 352
imp 353 79
imp 354 79
all 355
imp 356 79
+ 71 176
+ 163 178
= 358 359
imp 360 79
all 361
imp 362 79
imp 363 79
all 364
imp 365 79
+ 71 17
+ 367 176
+ 163 17
+ 369 178
= 368 370
imp 371 79
all 372
imp 373 79
imp 374 79
all 375
imp 376 79
imp 366 377
+ 163 199
= 379 211
imp 380 79
all 381
imp 382 79
imp 383 79
all 384
imp 385 79
+ 369 199
+ 124 201
= 387 388
imp 389 79
all 390
imp 391 79
imp 392 79
all 393
imp 394 79
imp 386 395
all 396
+ 122 222
+ 124 224
= 398 399
imp 400 79
all 401
imp 402 79
imp 403 79
all 404
imp 405 79
imp 241 406
all 407
all 408
spec 136 69 245
spec 409 17 410
spec 397 74 411
spec 378 5 412
+ 71 164
+ 69 166
= 414 415
imp 416 79
all 417
imp 418 79
imp 419 79
all 420
imp 421 79
+ 163 176
= 423 279
imp 424 79
all 425
imp 426 79
imp 427 79
all 428
imp 429 79
+ 17 176
= 431 359
imp 432 79
all 433
imp 434 79
imp 435 79
all 436
imp 437 79
imp 430 438
+ 17 199
= 440 211
imp 441 79
all 442
imp 443 79
imp 444 79
all 445
imp 446 79
imp 313 447
all 448
spec 160 69 245
spec 449 74 450
spec 439 17 451
mp 422 452 245
mp 357 413 453
mp 266 348 454
mp 258 455 245
mp 174 249 456
intro 457
intro 458
gen 459
gen 460
gen 461
gen 462
gen 463
intro 464
+ 69 76
= 100 466
imp 467 79
all 468
imp 469 79
imp 470 79
all 471
imp 472 79
spec 355 1 245
= 141 139
spec 468 5 245
* 71 17
+ 69 477
= 1 478
refl 139
law 480
subst 479 139 141 245 481
mp 475 476 482
intro 483
mp 470 474 484
intro 485
mp 357 245 486
intro 487
gen 488
mp 144 245 489
intro 490
dne 491
mp 473 245 492
intro 493
gen 494
mp 147 245 495
intro 496
dne 497
intro 498
gen 499
gen 500
gen 501
mp 161 465 502
intro 503
+ 162 166
= 251 505
imp 506 79
all 507
imp 508 79
imp 509 79
all 510
imp 511 79
+ 267 178
= 278 513
imp 514 79
all 515
imp 516 79
imp 517 79
all 518
imp 519 79
* 163 17
+ 250 521
= 522 505
imp 523 79
all 524
imp 525 79
spec 518 5 245
spec 524 1 245
= 522 1
+ 86 17
+ 71 521
+ 531 74
= 532 1
+ 87 17
+ 349 74
= 535 1
* 1 71
+ 537 75
= 1 165
= 165 1
+ 75 537
+ 74 69
* 5 163
+ 542 543
= 544 1
+ 537 74
+ 17 546
+ 543 1
+ 74 548
+ 74 1
+ 543 550
= 549 551
+ 69 8
+ 69 1
+ 5 554
= 553 555
all 556
spec 34 17 245
spec 557 537 558
spec 552 74 559
+ 74 537
+ 17 561
+ 69 543
+ 74 563
= 564 550
+ 1 69
= 554 566
spec 15 74 245
spec 567 537 568
refl 562
law 570
subst 565 561 546 569 571
+ 542 1
+ 74 554
= 573 574
+ 69 5
+ 576 1
= 577 553
all 578
spec 23 17 245
spec 579 74 580
spec 575 537 581
subst 545 562 547 572 582
subst 545 547 538 560 583
+ 542 164
= 585 573
* 1 163
= 166 587
spec 59 71 245
spec 588 1 589
refl 77
law 591
subst 586 76 537 590 592
+ 1 164
= 165 594
spec 567 17 568
refl 125
law 597
subst 595 124 75 596 598
subst 540 77 541 593 599
subst 540 541 538 584 600
subst 539 125 538 601 598
+ 546 17
+ 543 69
+ 604 74
= 605 1
+ 537 124
+ 543 162
= 608 548
refl 607
law 610
subst 609 124 75 596 611
+ 604 1
+ 543 554
= 613 614
* 17 175
+ 616 5
+ 617 1
+ 616 8
= 618 619
all 620
spec 23 537 245
spec 621 74 622
spec 615 17 623
subst 606 607 538 612 624
+ 1 74
= 535 626
= 349 1
= 349 554
refl 87
law 630
subst 629 76 537 590 631
subst 628 561 546 569 632
refl 534
law 634
subst 627 87 546 633 635
subst 536 603 538 625 636
subst 536 538 125 602 637
= 532 626
refl 530
law 640
subst 639 86 87 245 641
subst 533 534 125 638 642
* 5 71
+ 644 70
= 1 532
+ 644 69
+ 647 17
* 17 163
+ 649 71
+ 650 74
= 651 1
+ 644 122
+ 649 250
+ 649 1
= 654 655
+ 71 1
+ 1 71
= 657 658
spec 15 69 245
spec 659 17 660
refl 653
law 662
subst 656 122 70 661 663
+ 650 1
+ 649 657
= 665 666
* 74 175
+ 668 5
+ 669 1
+ 668 8
= 670 671
all 672
spec 23 644 245
spec 673 69 674
spec 667 17 675
subst 652 653 645 664 676
= 531 1
+ 69 644
spec 659 644 660
= 531 657
spec 588 5 589
refl 86
law 683
subst 681 72 644 682 684
subst 678 679 647 680 685
subst 639 86 647 686 641
subst 533 648 645 677 687
subst 646 530 645 688 641
+ 70 644
+ 74 71
+ 691 649
= 692 1
+ 17 647
+ 74 655
+ 649 550
= 695 696
spec 557 644 558
spec 697 69 698
+ 17 679
+ 71 649
+ 74 701
= 702 550
refl 700
law 704
subst 703 679 647 680 705
+ 691 1
+ 74 657
= 707 708
spec 579 69 580
spec 709 644 710
subst 693 700 694 706 711
subst 693 694 645 699 712
+ 691 521
= 714 707
refl 73
law 716
subst 715 72 644 682 717
+ 1 521
= 522 719
refl 123
law 721
subst 720 122 70 661 722
subst 529 73 690 718 723
subst 529 690 645 713 724
subst 529 645 530 689 725
subst 529 530 125 643 726
mp 126 528 727
intro 728
mp 526 527 729
intro 730
mp 520 245 731
intro 732
gen 733
mp 90 245 734
intro 735
dne 736
mp 512 245 737
intro 738
gen 739
mp 93 245 740
intro 741
dne 742
intro 743
gen 744
gen 745
gen 746
gen 747
mp 137 504 748
intro 749
+ 74 166
= 414 751
imp 752 79
all 753
imp 754 79
imp 755 79
all 756
imp 757 79
+ 69 178
= 423 759
imp 760 79
all 761
imp 762 79
imp 763 79
all 764
imp 765 79
= 358 759
imp 767 79
all 768
imp 769 79
imp 770 79
all 771
+ 175 199
+ 71 201
= 773 774
imp 775 79
all 776
imp 777 79
imp 778 79
all 779
imp 780 79
+ 198 222
+ 163 224
= 782 783
imp 784 79
all 785
imp 786 79
imp 787 79
all 788
imp 789 79
* 198 122
+ 175 791
= 792 774
imp 793 79
all 794
imp 795 79
spec 788 324 245
* 175 324
+ 163 798
* 175 25
+ 69 800
= 799 801
spec 794 25 245
= 792 1
* 175 74
+ 163 805
+ 806 176
* 198 69
+ 175 808
* 198 17
+ 809 810
= 811 1
* 175 17
+ 71 813
+ 814 176
* 198 74
+ 163 816
+ 817 810
= 818 1
+ 358 813
+ 163 810
+ 821 816
= 822 1
+ 759 813
+ 210 816
= 825 1
* 1 175
+ 616 69
+ 827 828
* 198 324
+ 71 830
= 1 831
= 831 1
+ 827 616
+ 69 834
* 5 198
* 74 198
+ 836 837
+ 71 838
= 839 1
+ 69 616
+ 827 841
+ 71 837
+ 836 843
+ 836 1
= 844 845
spec 659 616 660
refl 842
law 848
subst 846 841 828 847 849
+ 71 845
+ 836 657
= 851 852
+ 163 8
+ 163 1
+ 5 855
= 854 856
all 857
spec 34 69 245
spec 858 827 859
spec 853 616 860
subst 840 842 829 850 861
= 831 657
= 830 1
* 175 42
+ 5 74
* 198 866
= 867 1
+ 178 813
+ 199 816
= 870 1
+ 827 813
+ 836 816
= 873 845
* 1 198
= 201 875
spec 59 175 245
spec 876 17 877
refl 872
law 879
subst 874 813 616 878 880
+ 1 816
= 870 882
spec 876 1 877
refl 869
law 885
subst 883 178 827 884 886
subst 871 872 834 881 887
* 198 8
+ 199 201
= 889 890
* 221 8
+ 222 224
= 892 893
all 894
spec 67 175 245
spec 895 1 896
spec 891 17 897
subst 868 869 834 888 898
= 830 201
= 550 626
spec 15 17 245
spec 901 1 902
refl 800
law 904
subst 900 25 42 903 905
subst 864 865 834 899 906
refl 801
law 908
subst 863 800 834 907 909
subst 833 835 829 862 910
subst 832 801 829 911 909
+ 827 69
+ 913 616
+ 836 71
+ 915 837
= 916 1
+ 915 1
= 918 852
* 17 221
+ 920 5
+ 921 1
+ 920 8
= 922 923
all 924
spec 23 827 245
spec 925 69 926
spec 919 616 927
subst 917 842 829 850 928
+ 913 813
+ 915 816
= 931 918
refl 930
law 933
subst 932 813 616 878 934
= 825 882
= 210 1
+ 69 827
spec 659 827 660
= 210 657
refl 759
law 941
subst 940 178 827 884 942
subst 937 938 913 939 943
refl 824
law 945
subst 936 759 913 944 946
subst 826 930 914 935 947
subst 826 914 829 929 948
subst 826 829 801 912 949
= 822 882
refl 820
law 952
subst 951 358 759 245 953
subst 823 824 801 950 954
* 5 175
+ 616 71
+ 956 957
= 1 822
+ 956 71
+ 960 616
* 17 198
+ 962 163
+ 963 837
= 964 1
+ 71 616
+ 956 966
+ 163 837
+ 962 968
+ 962 1
= 969 970
+ 1 163
= 855 972
spec 15 71 245
spec 973 616 974
refl 967
law 976
subst 971 966 957 975 977
+ 963 1
+ 962 855
= 979 980
* 74 221
+ 982 5
+ 983 1
+ 982 8
= 984 985
all 986
spec 23 956 245
spec 987 71 988
spec 981 616 989
subst 965 967 958 978 990
+ 960 813
+ 963 816
= 993 979
refl 992
law 995
subst 994 813 616 878 996
= 821 1
+ 71 956
spec 973 956 974
= 821 855
spec 876 5 877
refl 358
law 1003
subst 1001 176 956 1002 1004
subst 998 999 960 1000 1005
subst 951 358 960 1006 953
subst 823 992 961 997 1007
subst 823 961 958 991 1008
subst 959 820 958 1009 953
+ 957 956
+ 837 163
+ 1012 962
= 1013 1
+ 616 960
+ 837 970
+ 837 1
+ 962 1017
= 1016 1018
* 69 221
+ 1020 8
+ 1020 1
+ 5 1022
= 1021 1023
all 1024
spec 34 616 245
spec 1025 956 1026
spec 1019 71 1027
+ 616 999
+ 163 962
+ 837 1030
= 1031 1017
refl 1029
law 1033
subst 1032 999 960 1000 1034
+ 1012 1
+ 837 855
= 1036 1037
+ 1020 5
+ 1039 1
= 1040 1021
all 1041
spec 23 616 245
spec 1042 71 1043
spec 1038 956 1044
subst 1014 1029 1015 1035 1045
subst 1014 1015 958 1028 1046
+ 957 176
+ 1012 810
= 1049 1036
refl 1048
law 1051
subst 1050 176 956 1002 1052
+ 1 810
= 818 1054
= 817 1
= 817 855
refl 814
law 1058
subst 1057 813 616 878 1059
subst 1056 966 957 975 1060
refl 815
law 1062
subst 1055 814 957 1061 1063
subst 819 1048 1011 1053 1064
subst 819 1011 958 1047 1065
subst 819 958 820 1010 1066
subst 819 820 801 955 1067
= 811 1054
refl 807
law 1070
subst 1069 806 814 245 1071
subst 812 815 801 1068 1072
+ 668 163
+ 956 1074
= 1 811
+ 1074 956
* 69 198
+ 1078 175
+ 1079 962
= 1080 1
+ 956 163
+ 668 1082
+ 1078 970
+ 1078 1
+ 962 1085
= 1084 1086
* 71 221
+ 1088 8
+ 1088 1
+ 5 1090
= 1089 1091
all 1092
spec 34 668 245
spec 1093 956 1094
spec 1087 163 1095
+ 163 956
+ 668 1097
+ 175 962
+ 1078 1099
= 1100 1085
+ 175 1
+ 1 175
= 1102 1103
spec 15 163 245
spec 1104 956 1105
refl 1098
law 1107
subst 1101 1097 1082 1106 1108
+ 1079 1
+ 1078 1102
= 1110 1111
+ 1088 5
+ 1113 1
= 1114 1089
all 1115
spec 23 668 245
spec 1116 163 1117
spec 1112 956 1118
subst 1081 1098 1083 1109 1119
subst 1081 1083 1075 1096 1120
+ 1074 176
+ 1079 810
= 1123 1110
refl 1122
law 1125
subst 1124 176 956 1002 1126
= 809 1
+ 163 668
spec 1104 668 1105
= 809 1102
spec 876 74 877
refl 806
law 1133
subst 1131 805 668 1132 1134
subst 1128 1129 1074 1130 1135
subst 1069 806 1074 1136 1071
subst 812 1122 1077 1127 1137
subst 812 1077 1075 1121 1138
subst 1076 807 1075 1139 1071
+ 956 668
+ 163 1141
+ 962 1078
+ 175 1143
= 1144 1
+ 956 1129
+ 175 1078
+ 962 1147
= 1148 970
refl 1146
law 1150
subst 1149 1129 1074 1130 1151
+ 175 970
+ 962 1102
= 1153 1154
+ 198 8
+ 198 1
+ 5 1157
= 1156 1158
all 1159
spec 34 163 245
spec 1160 956 1161
spec 1155 668 1162
subst 1145 1146 1075 1152 1163
= 792 1102
= 791 1
* 175 866
* 198 70
= 1168 1
+ 176 805
+ 810 808
= 1171 1
+ 956 805
+ 962 808
= 1174 970
refl 1173
law 1176
subst 1175 805 668 1132 1177
+ 1 808
= 1171 1179
refl 1170
law 1181
subst 1180 176 956 1002 1182
subst 1172 1173 1141 1178 1183
* 198 25
+ 810 201
= 1185 1186
spec 895 5 896
spec 1187 74 1188
subst 1169 1170 1141 1184 1189
= 791 201
spec 567 5 568
refl 798
law 1193
subst 1191 324 866 1192 1194
subst 1166 1167 1141 1190 1195
refl 799
law 1197
subst 1165 798 1141 1196 1198
subst 804 1142 1075 1164 1199
subst 804 1075 807 1140 1200
subst 804 807 801 1073 1201
mp 802 803 1202
intro 1203
mp 796 797 1204
intro 1205
mp 790 245 1206
intro 1207
gen 1208
mp 769 245 1209
intro 1210
dne 1211
mp 781 245 1212
intro 1213
gen 1214
mp 772 245 1215
intro 1216
dne 1217
mp 766 245 1218
intro 1219
gen 1220
mp 90 245 1221
intro 1222
dne 1223
mp 758 245 1224
intro 1225
gen 1226
mp 93 245 1227
intro 1228
dne 1229
intro 1230
intro 1231
gen 1232
gen 1233
gen 1234
gen 1235
mp 121 750 1236
intro 1237
+ 71 178
= 423 1239
imp 1240 79
all 1241
imp 1242 79
imp 1243 79
all 1244
imp 1245 79
= 531 415
imp 1247 79
all 1248
imp 1249 79
spec 1244 5 245
spec 1248 1 245
+ 17 86
+ 17 87
= 1253 1254
+ 1 531
+ 1 349
= 1256 1257
= 531 349
imp 1258 1259
+ 1 806
= 1261 13
= 806 5
imp 1262 1263
all 1264
spec 46 86 245
spec 1265 87 1266
spec 1260 17 1267
+ 74 531
= 1269 1
= 714 1
= 585 1
+ 74 349
= 1 1273
= 1273 1
= 1273 550
refl 1254
law 1277
subst 1276 87 546 633 1278
subst 1275 547 538 560 1279
subst 1274 1254 538 1280 1278
subst 1272 541 538 584 593
subst 1272 538 1254 1281 1282
subst 1271 77 1254 1283 245
= 1 714
subst 1271 690 645 713 718
subst 1285 73 645 1286 717
= 1269 550
refl 1253
law 1289
subst 1288 86 647 686 1290
subst 1270 694 645 699 1291
subst 1270 645 73 1287 1292
subst 1270 73 1254 1284 1293
mp 1255 1268 1294
mp 88 1252 1295
intro 1296
mp 1250 1251 1297
intro 1298
mp 1246 245 1299
intro 1300
gen 1301
mp 81 245 1302
intro 1303
dne 1304
mp 422 245 1305
intro 1306
gen 1307
mp 84 245 1308
intro 1309
dne 1310
intro 1311
gen 1312
gen 1313
gen 1314
gen 1315
mp 99 1238 1316
intro 1317
s 1
+ 5 1319
* 17 1320
* 17 1319
+ 62 1322
= 1321 1323
imp 65 1324
all 1325
+ 1 0
* 5 1327
* 5 0
+ 52 1329
= 1328 1330
ind 65
+ 5 0
* 17 1333
= 1334 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1338 1339
* 17 0
= 1 1341
mul0 5
law 1343
refl 1329
law 1345
subst 1342 1329 0 1344 1346
refl 1337
law 1348
subst 1340 0 1329 1347 1349
= 1 1338
add0 52
law 1352
subst 1351 1337 52 1353 1349
subst 1336 1337 1330 1350 1354
= 1334 63
add0 1
law 1357
refl 1328
law 1359
subst 1356 1327 1 1358 1360
subst 1335 52 1330 1355 1361
mp 1331 1332 1362
+ 17 6
* 74 1364
= 1365 1
* 17 9
s 18
* 74 1368
= 1369 1
+ 61 17
* 74 18
+ 1372 74
= 1373 1
+ 64 17
* 74 17
* 74 5
+ 1376 1377
+ 1378 74
= 1379 1
+ 63 17
+ 62 1381
+ 1377 74
+ 1376 1383
+ 1376 1
= 1384 1385
* 74 6
= 1 1387
mulS 17 1
law 1389
refl 1322
law 1391
subst 1388 1322 1381 1390 1392
refl 1382
law 1394
subst 1386 1381 1322 1393 1395
+ 1378 1
+ 1377 1
+ 1376 1398
= 1397 1399
* 69 74
+ 1401 5
+ 1402 1
+ 1401 8
= 1403 1404
all 1405
spec 23 62 245
spec 1406 63 1407
spec 1400 17 1408
subst 1380 1382 1323 1396 1409
= 1373 626
refl 1371
law 1412
subst 1411 61 64 245 1413
subst 1374 1375 1323 1410 1414
mulS 17 8
law 1416
subst 1370 1371 1323 1415 1417
* 74 1
= 1365 1419
addS 5 1
law 1421
refl 1321
law 1423
subst 1420 1320 9 1422 1424
subst 1366 1367 1323 1418 1425
intro 1426
gen 1427
mp 1326 1363 1428
gen 1429
gen 1430
mp 68 1318 1431
intro 1432
* 5 1319
* 1319 5
= 1434 1435
imp 58 1436
all 1437
* 1 0
= 1439 48
ind 58
= 1329 1
* 0 5
= 1 1443
spec 49 1 245
refl 48
law 1446
subst 1444 48 0 1445 1447
mul0 1
law 1449
subst 1442 0 48 1448 1450
mp 1440 1441 1451
* 17 6
= 1453 1
+ 52 5
+ 62 17
= 1456 1
+ 57 5
* 6 17
= 1 1459
spec 55 1 245
spec 54 5 1461
refl 1435
law 1463
subst 1460 1435 1458 1462 1464
= 1456 42
refl 1455
law 1467
subst 1466 52 57 245 1468
subst 1457 1458 1435 1465 1469
mulS 5 1
law 1471
subst 1454 1455 1435 1470 1472
intro 1473
gen 1474
mp 1438 1452 1475
gen 1476
mp 60 1433 1477
intro 1478
* 6 1319
+ 1434 1319
= 1480 1481
imp 54 1482
all 1483
* 1319 0
+ 1439 0
= 1485 1486
ind 54
* 6 0
= 1489 1
= 0 1
+ 1329 0
= 1 1492
add0 1439
law 1494
refl 1486
law 1496
subst 1493 1486 1439 1495 1497
= 1 1329
refl 1439
law 1500
subst 1499 1439 0 1450 1501
subst 1491 1439 1486 1498 1502
mul0 1319
law 1504
subst 1490 0 1486 1503 1505
mp 1487 1488 1506
s 17
* 1508 6
= 1509 1
+ 51 6
* 1508 5
+ 1512 1508
= 1513 1
+ 53 6
+ 62 5
+ 1516 1508
= 1517 1
+ 53 5
s 1519
+ 1516 17
s 1521
= 1522 1
+ 1455 1
s 1524
+ 1456 5
s 1526
= 1527 1
+ 1455 1319
+ 1456 6
+ 1 6
= 1530 1531
= 1 1453
refl 1434
law 1534
subst 1533 1434 1455 1472 1535
refl 1529
law 1537
subst 1532 1455 1434 1536 1538
= 1 1530
addS 1455 1
law 1541
subst 1540 1529 1525 1542 1538
subst 1528 1529 1481 1539 1543
= 1522 1319
+ 1516 1
+ 1339 5
= 1546 1547
+ 1376 5
+ 1549 1
+ 1385 5
= 1550 1551
all 1552
spec 29 52 245
spec 1553 1 1554
spec 1548 5 1555
refl 1520
law 1557
subst 1545 1519 1524 1556 1558
subst 1523 1525 1481 1544 1559
addS 53 5
law 1561
subst 1518 1520 1481 1560 1562
+ 1 1508
= 1513 1564
refl 1511
law 1566
subst 1565 51 53 245 1567
subst 1514 1515 1481 1563 1568
mulS 6 1
law 1570
subst 1510 1511 1481 1569 1571
intro 1572
gen 1573
mp 1484 1507 1574
gen 1575
mp 56 1479 1576
intro 1577
* 0 1319
= 1579 0
imp 49 1580
all 1581
* 0 0
= 1583 0
ind 49
mul0 0
law 1586
mp 1584 1585 1587
* 0 6
= 1589 1
+ 48 0
+ 1443 0
= 1592 1
add0 48
law 1594
subst 1593 48 0 245 1595
mulS 0 1
law 1597
subst 1590 1591 0 1596 1598
intro 1599
gen 1600
mp 1582 1588 1601
mp 50 1578 1602
intro 1603
= 550 25
= 74 17
imp 1605 1606
= 554 8
= 69 5
imp 1608 1609
all 1610
spec 40 17 245
spec 1611 5 1612
spec 1607 1 1613
= 324 1
= 866 1
spec 15 1 245
spec 14 5 1617
subst 1616 13 8 1618 245
subst 1615 42 8 1619 903
mp 36 1614 1620
intro 1621
gen 1622
gen 1623
gen 1624
mp 47 1604 1625
intro 1626
+ 17 1319
= 1628 1320
imp 1629 37
imp 38 1630
all 1631
= 1333 1327
= 5 1
imp 1633 1634
ind 38
= 17 1
+ 17 0
= 1638 1
subst 1639 1327 1 1358 245
= 1 1638
add0 5
law 1642
refl 1333
law 1644
subst 1641 1333 5 1643 1645
subst 1637 1333 1 1640 1646
intro 1647
mp 1635 1636 1648
s 25
= 1650 9
inj 25 8
law 1652
s 324
= 1654 1
+ 74 6
= 1656 1
subst 1657 1320 9 1422 245
= 1 1656
addS 17 1
law 1660
refl 1628
law 1662
subst 1659 1628 1650 1661 1663
subst 1655 1628 9 1658 1664
mp 1651 1653 1665
mp 36 245 1666
intro 1667
intro 1668
gen 1669
mp 1632 1649 1670
gen 1671
gen 1672
mp 41 1627 1673
intro 1674
+ 74 18
= 1676 1
+ 124 5
= 1678 1
+ 5 17
+ 1680 1
+ 75 1
+ 17 550
= 1682 1683
+ 324 1
+ 74 8
= 1685 1686
all 1687
spec 23 5 245
spec 1688 17 1689
spec 1684 1 1690
= 1678 13
spec 901 5 902
refl 19
law 1694
subst 1692 18 1680 1693 1695
subst 1679 1681 31 1691 1696
= 1 1678
+ 124 1
+ 74 25
= 1699 1700
spec 579 5 580
spec 1701 1 1702
subst 1698 19 20 1703 1695
subst 1677 19 31 1697 1704
gen 1705
gen 1706
gen 1707
mp 35 1675 1708
intro 1709
+ 17 13
+ 324 17
= 1 1712
spec 579 1 580
spec 1687 5 1714
refl 26
law 1716
subst 1713 26 1711 1715 1717
= 1676 550
= 25 42
spec 15 5 245
spec 1720 1 1721
refl 20
law 1723
subst 1719 8 13 1722 1724
subst 1677 1711 26 1718 1725
subst 1679 20 26 1726 1703
gen 1727
gen 1728
gen 1729
mp 30 1710 1730
intro 1731
+ 18 1319
+ 17 1320
= 1733 1734
imp 21 1735
all 1736
+ 8 0
+ 5 1327
= 1738 1739
ind 21
+ 18 0
= 1742 1
= 18 25
= 1 1333
refl 1327
law 1746
subst 1745 1327 1 1358 1747
refl 8
law 1749
subst 1744 1 1327 1748 1750
add0 8
law 1752
subst 1743 8 1739 1751 1753
mp 1740 1741 1754
+ 124 6
= 1756 1
s 19
s 1678
= 1759 1
s 20
s 1676
= 1762 1
+ 17 9
+ 74 1368
= 1765 550
= 1 1364
refl 1320
law 1768
subst 1767 1320 9 1422 1769
refl 1764
law 1771
subst 1766 9 1320 1770 1772
= 1 1765
addS 17 8
law 1775
subst 1774 1764 1761 1776 1772
subst 1763 1764 1734 1773 1777
= 1759 1319
refl 1758
law 1780
subst 1779 19 20 245 1781
subst 1760 1761 1734 1778 1782
addS 18 1
law 1784
subst 1757 1758 1734 1783 1785
intro 1786
gen 1787
mp 1737 1755 1788
gen 1789
gen 1790
mp 24 1732 1791
intro 1792
+ 1319 5
= 1320 1794
imp 14 1795
all 1796
= 1327 2
ind 14
= 1333 1
+ 0 5
= 1 1801
spec 3 1 245
refl 2
law 1804
subst 1802 2 1 1803 1805
subst 1800 1 2 1806 1358
mp 1798 1799 1807
= 1364 1
= 1368 1
s 13
+ 6 17
= 1 1812
spec 11 1 245
spec 10 5 1814
refl 1794
law 1816
subst 1813 1794 1811 1815 1817
= 1368 1319
refl 9
law 1820
subst 1819 8 13 245 1821
subst 1810 1811 1794 1818 1822
subst 1809 9 1794 1823 1422
intro 1824
gen 1825
mp 1797 1808 1826
gen 1827
mp 16 1793 1828
intro 1829
+ 6 1319
s 1320
= 1831 1832
imp 10 1833
all 1834
+ 1319 0
s 1327
= 1836 1837
ind 10
+ 6 0
= 1840 1
= 6 1319
refl 1319
law 1843
subst 1842 1 1327 1748 1844
add0 1319
law 1846
subst 1841 1319 1837 1845 1847
mp 1838 1839 1848
+ 1508 6
= 1850 1
s 7
+ 1508 5
s 1853
= 1854 1
s 9
s 1368
= 1857 1319
refl 1856
law 1859
subst 1858 9 1320 1770 1860
= 1854 1319
refl 1852
law 1863
subst 1862 7 9 245 1864
subst 1855 1856 1832 1861 1865
addS 6 1
law 1867
subst 1851 1852 1832 1866 1868
intro 1869
gen 1870
mp 1835 1849 1871
gen 1872
mp 12 1830 1873
intro 1874
+ 0 1319
= 1876 1319
imp 3 1877
all 1878
+ 0 0
= 1880 0
ind 3
add0 0
law 1883
mp 1881 1882 1884
+ 0 6
= 1886 1
s 2
s 1801
= 1889 1319
refl 1888
law 1891
subst 1890 2 1 245 1892
addS 0 1
law 1894
subst 1887 1888 1319 1893 1895
intro 1896
gen 1897
mp 1879 1885 1898
mp 4 1875 1899"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 15
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 15 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) + (n0 * n5)) = ((n2 + n4) + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6)))))))))))) :=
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
