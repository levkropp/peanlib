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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n4
v n5
v n1
* 1 2
+ 0 3
v n3
v n2
* 6 1
+ 5 7
v n0
* 1 9
+ 8 10
= 4 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
+ 5 10
= 4 20
imp 21 13
all 22
imp 23 13
imp 24 13
all 25
imp 26 13
imp 19 27
imp 27 19
imp 29 13
imp 28 30
imp 31 13
all 32
all 33
all 34
all 35"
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
* 0 1
= 36 0
all 37
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
v n4
v n5
* 58 5
+ 57 59
v n3
* 58 1
+ 61 62
= 60 63
bot
imp 64 65
all 66
imp 67 65
imp 68 65
all 69
imp 70 65
+ 61 59
+ 17 62
= 72 73
imp 74 65
all 75
imp 76 65
imp 77 65
all 78
imp 79 65
= 60 73
imp 81 65
all 82
imp 83 65
imp 84 65
all 85
imp 86 65
imp 80 87
imp 71 88
all 89
all 90
all 91
all 92
* 57 5
+ 61 94
* 57 1
+ 17 96
= 95 97
imp 98 65
all 99
imp 100 65
imp 101 65
all 102
imp 103 65
+ 17 94
+ 61 96
= 105 106
imp 107 65
all 108
imp 109 65
imp 110 65
all 111
imp 112 65
imp 104 113
all 114
all 115
all 116
* 17 58
+ 61 118
+ 119 62
= 60 120
imp 121 65
all 122
imp 123 65
imp 124 65
all 125
imp 126 65
imp 71 127
imp 127 71
hyp
+ 119 59
= 131 63
imp 132 65
all 133
imp 134 65
imp 135 65
all 136
imp 137 65
v n6
* 139 5
+ 58 140
* 61 139
+ 57 142
* 139 1
+ 143 144
= 141 145
imp 146 65
all 147
imp 148 65
imp 149 65
all 150
imp 151 65
+ 143 140
+ 17 144
= 153 154
imp 155 65
all 156
imp 157 65
imp 158 65
all 159
imp 160 65
= 141 154
imp 162 65
all 163
imp 164 65
imp 165 65
all 166
imp 167 65
imp 161 168
imp 152 169
v n7
* 171 5
+ 139 172
* 171 1
+ 61 174
= 173 175
imp 176 65
all 177
imp 178 65
imp 179 65
all 180
imp 181 65
+ 61 172
+ 17 174
= 183 184
imp 185 65
all 186
imp 187 65
imp 188 65
all 189
imp 190 65
= 173 184
imp 192 65
all 193
imp 194 65
imp 195 65
all 196
imp 197 65
imp 191 198
imp 182 199
all 200
* 1 61
+ 5 202
v n8
* 204 5
+ 57 205
* 204 1
+ 61 207
= 206 208
imp 209 65
all 210
imp 211 65
imp 212 65
all 213
imp 214 65
+ 61 205
+ 17 207
= 216 217
imp 218 65
all 219
imp 220 65
imp 221 65
all 222
imp 223 65
= 206 217
imp 225 65
all 226
imp 227 65
imp 228 65
all 229
imp 230 65
imp 224 231
imp 215 232
all 233
all 234
spec 92 61 130
spec 235 17 236
spec 201 203 237
spec 170 5 238
mp 127 239 130
* 5 57
+ 17 241
* 57 0
+ 242 243
= 244 97
imp 245 65
all 246
imp 247 65
spec 136 0 130
* 61 0
+ 203 250
* 61 1
+ 5 252
= 251 253
spec 246 1 130
= 244 1
+ 202 5
= 1 105
= 105 1
+ 1 17
= 25 260
spec 15 5 130
spec 261 202 262
= 105 25
* 1 57
= 96 265
spec 47 61 130
spec 266 1 267
refl 253
law 269
subst 264 252 202 268 270
subst 259 203 257 263 271
subst 258 253 257 272 270
+ 257 0
add0 257
law 275
+ 257 250
+ 241 17
+ 278 243
+ 278 1
= 279 280
mul0 61
law 282
refl 277
law 284
subst 281 250 0 283 285
+ 1 243
= 244 287
refl 251
law 289
subst 288 203 257 263 290
subst 256 277 274 286 291
subst 256 274 257 276 292
subst 256 257 253 273 293
mp 254 255 294
intro 295
mp 248 249 296
intro 297
mp 138 240 298
intro 299
mp 129 130 300
= 72 120
imp 302 65
all 303
imp 304 65
imp 305 65
all 306
imp 307 65
+ 57 144
= 141 309
imp 310 65
all 311
imp 312 65
imp 313 65
all 314
imp 315 65
+ 57 140
= 317 154
imp 318 65
all 319
imp 320 65
imp 321 65
all 322
imp 323 65
imp 324 168
imp 316 325
spec 201 5 237
spec 326 203 327
mp 71 328 130
+ 17 140
= 330 145
imp 331 65
all 332
imp 333 65
imp 334 65
all 335
imp 336 65
imp 161 337
+ 17 172
= 339 175
imp 340 65
all 341
imp 342 65
imp 343 65
all 344
imp 345 65
imp 191 346
all 347
spec 116 61 130
spec 348 203 349
spec 338 5 350
mp 138 351 298
mp 308 329 352
intro 353
mp 128 301 354
intro 355
gen 356
gen 357
gen 358
gen 359
intro 360
+ 57 62
= 72 362
imp 363 65
all 364
imp 365 65
imp 366 65
all 367
imp 368 65
+ 58 144
= 317 370
imp 371 65
all 372
imp 373 65
imp 374 65
all 375
imp 376 65
spec 375 1 130
= 97 95
spec 364 5 130
* 58 17
+ 57 381
= 1 382
refl 95
law 384
subst 383 95 97 130 385
mp 379 380 386
intro 387
mp 366 378 388
intro 389
mp 377 130 390
intro 391
gen 392
mp 100 130 393
intro 394
dne 395
mp 369 130 396
intro 397
gen 398
mp 103 130 399
intro 400
dne 401
intro 402
gen 403
gen 404
gen 405
mp 117 361 406
intro 407
+ 61 144
= 141 409
imp 410 65
all 411
imp 412 65
imp 413 65
all 414
imp 415 65
+ 57 174
= 173 417
imp 418 65
all 419
imp 420 65
imp 421 65
all 422
imp 423 65
+ 58 172
= 425 417
imp 426 65
all 427
imp 428 65
imp 429 65
all 430
+ 171 205
+ 58 207
= 432 433
imp 434 65
all 435
imp 436 65
imp 437 65
all 438
imp 439 65
v n9
* 441 5
+ 204 442
* 441 1
+ 139 444
= 443 445
imp 446 65
all 447
imp 448 65
imp 449 65
all 450
imp 451 65
+ 57 17
* 204 453
+ 171 454
= 455 433
imp 456 65
all 457
imp 458 65
+ 61 5
spec 450 460 130
* 171 460
+ 139 462
* 171 25
+ 57 464
= 463 465
spec 457 25 130
= 455 1
* 171 61
+ 139 469
+ 470 172
* 204 57
+ 171 472
* 204 17
+ 473 474
= 475 1
* 171 17
+ 58 477
+ 478 172
* 204 61
+ 139 480
+ 481 474
= 482 1
+ 425 477
+ 139 474
+ 485 480
= 486 1
+ 417 477
+ 58 205
+ 489 480
= 490 1
* 1 171
* 17 171
+ 493 57
+ 492 494
* 204 460
+ 58 496
= 1 497
= 497 1
+ 492 493
+ 57 500
* 5 204
* 61 204
+ 502 503
+ 58 504
= 505 1
+ 57 493
+ 492 507
+ 58 503
+ 502 509
+ 502 1
= 510 511
+ 58 1
+ 1 58
= 513 514
spec 15 57 130
spec 515 493 516
refl 508
law 518
subst 512 507 494 517 519
+ 58 511
+ 502 513
= 521 522
+ 139 8
+ 139 1
+ 5 525
= 524 526
all 527
spec 34 57 130
spec 528 492 529
spec 523 493 530
subst 506 508 495 520 531
= 497 513
= 496 1
* 171 260
+ 5 61
* 204 536
= 537 1
+ 174 477
+ 205 480
= 540 1
+ 492 477
+ 502 480
= 543 511
* 1 204
= 207 545
spec 47 171 130
spec 546 17 547
refl 542
law 549
subst 544 477 493 548 550
+ 1 480
= 540 552
spec 546 1 547
refl 539
law 555
subst 553 174 492 554 556
subst 541 542 500 551 557
* 204 8
+ 205 207
= 559 560
* 441 8
+ 442 444
= 562 563
all 564
spec 55 171 130
spec 565 1 566
spec 561 17 567
subst 538 539 500 558 568
= 496 207
+ 61 1
+ 1 61
= 571 572
spec 15 17 130
spec 573 1 574
refl 464
law 576
subst 570 25 260 575 577
subst 534 535 500 569 578
refl 465
law 580
subst 533 464 500 579 581
subst 499 501 495 532 582
subst 498 465 495 583 581
+ 492 57
+ 585 493
+ 502 58
+ 587 503
= 588 1
+ 587 1
= 590 522
* 17 441
+ 592 5
+ 593 1
+ 592 8
= 594 595
all 596
spec 23 492 130
spec 597 57 598
spec 591 493 599
subst 589 508 495 520 600
+ 585 477
+ 587 480
= 603 590
refl 602
law 605
subst 604 477 493 548 606
= 490 552
= 489 1
+ 57 492
spec 515 492 516
= 489 513
refl 417
law 613
subst 612 174 492 554 614
subst 609 610 585 611 615
refl 488
law 617
subst 608 417 585 616 618
subst 491 602 586 607 619
subst 491 586 495 601 620
subst 491 495 465 584 621
= 486 552
refl 484
law 624
subst 623 425 417 130 625
subst 487 488 465 622 626
* 5 171
+ 493 58
+ 628 629
= 1 486
+ 628 58
+ 632 493
* 17 204
+ 634 139
+ 635 503
= 636 1
+ 58 493
+ 628 638
+ 139 503
+ 634 640
+ 634 1
= 641 642
+ 1 139
= 525 644
spec 15 58 130
spec 645 493 646
refl 639
law 648
subst 643 638 629 647 649
+ 635 1
+ 634 525
= 651 652
* 61 441
+ 654 5
+ 655 1
+ 654 8
= 656 657
all 658
spec 23 628 130
spec 659 58 660
spec 653 493 661
subst 637 639 630 650 662
+ 632 477
+ 635 480
= 665 651
refl 664
law 667
subst 666 477 493 548 668
= 485 1
+ 58 628
spec 645 628 646
= 485 525
spec 546 5 547
refl 425
law 675
subst 673 172 628 674 676
subst 670 671 632 672 677
subst 623 425 632 678 625
subst 487 664 633 669 679
subst 487 633 630 663 680
subst 631 484 630 681 625
+ 629 628
+ 503 139
+ 684 634
= 685 1
+ 493 632
+ 503 642
+ 503 1
+ 634 689
= 688 690
* 57 441
+ 692 8
+ 692 1
+ 5 694
= 693 695
all 696
spec 34 493 130
spec 697 628 698
spec 691 58 699
+ 493 671
+ 139 634
+ 503 702
= 703 689
refl 701
law 705
subst 704 671 632 672 706
+ 684 1
+ 503 525
= 708 709
+ 692 5
+ 711 1
= 712 693
all 713
spec 23 493 130
spec 714 58 715
spec 710 628 716
subst 686 701 687 707 717
subst 686 687 630 700 718
+ 629 172
+ 684 474
= 721 708
refl 720
law 723
subst 722 172 628 674 724
+ 1 474
= 482 726
= 481 1
= 481 525
refl 478
law 730
subst 729 477 493 548 731
subst 728 638 629 647 732
refl 479
law 734
subst 727 478 629 733 735
subst 483 720 683 725 736
subst 483 683 630 719 737
subst 483 630 484 682 738
subst 483 484 465 627 739
= 475 726
refl 471
law 742
subst 741 470 478 130 743
subst 476 479 465 740 744
* 61 171
+ 746 139
+ 628 747
= 1 475
+ 747 628
* 57 204
+ 751 171
+ 752 634
= 753 1
+ 628 139
+ 746 755
+ 751 642
+ 751 1
+ 634 758
= 757 759
* 58 441
+ 761 8
+ 761 1
+ 5 763
= 762 764
all 765
spec 34 746 130
spec 766 628 767
spec 760 139 768
+ 139 628
+ 746 770
+ 171 634
+ 751 772
= 773 758
+ 171 1
+ 1 171
= 775 776
spec 15 139 130
spec 777 628 778
refl 771
law 780
subst 774 770 755 779 781
+ 752 1
+ 751 775
= 783 784
+ 761 5
+ 786 1
= 787 762
all 788
spec 23 746 130
spec 789 139 790
spec 785 628 791
subst 754 771 756 782 792
subst 754 756 748 769 793
+ 747 172
+ 752 474
= 796 783
refl 795
law 798
subst 797 172 628 674 799
= 473 1
+ 139 746
spec 777 746 778
= 473 775
spec 546 61 547
refl 470
law 806
subst 804 469 746 805 807
subst 801 802 747 803 808
subst 741 470 747 809 743
subst 476 795 750 800 810
subst 476 750 748 794 811
subst 749 471 748 812 743
+ 628 746
+ 139 814
+ 634 751
+ 171 816
= 817 1
+ 628 802
+ 171 751
+ 634 820
= 821 642
refl 819
law 823
subst 822 802 747 803 824
+ 171 642
+ 634 775
= 826 827
+ 204 8
+ 204 1
+ 5 830
= 829 831
all 832
spec 34 139 130
spec 833 628 834
spec 828 746 835
subst 818 819 748 825 836
= 455 775
= 454 1
* 171 536
+ 17 57
* 204 841
= 842 1
+ 172 469
+ 474 472
= 845 1
+ 628 469
+ 634 472
= 848 642
refl 847
law 850
subst 849 469 746 805 851
+ 1 472
= 845 853
refl 844
law 855
subst 854 172 628 674 856
subst 846 847 814 852 857
* 204 25
+ 474 207
= 859 860
spec 565 5 566
spec 861 61 862
subst 843 844 814 858 863
= 454 207
+ 57 1
+ 1 57
= 866 867
spec 15 61 130
spec 868 5 869
refl 462
law 871
subst 865 460 536 870 872
subst 839 840 814 864 873
refl 463
law 875
subst 838 462 814 874 876
subst 468 815 748 837 877
subst 468 748 471 813 878
subst 468 471 465 745 879
mp 466 467 880
intro 881
mp 459 461 882
intro 883
mp 452 130 884
intro 885
gen 886
mp 428 130 887
intro 888
dne 889
mp 440 130 890
intro 891
gen 892
mp 431 130 893
intro 894
dne 895
mp 424 130 896
intro 897
gen 898
mp 67 130 899
intro 900
dne 901
mp 416 130 902
intro 903
gen 904
mp 70 130 905
intro 906
dne 907
intro 908
intro 909
gen 910
gen 911
gen 912
gen 913
mp 93 408 914
intro 915
s 1
+ 5 917
* 17 918
* 17 917
+ 50 920
= 919 921
imp 53 922
all 923
+ 1 0
* 5 925
* 5 0
+ 40 927
= 926 928
ind 53
+ 5 0
* 17 931
= 932 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 936 937
* 17 0
= 1 939
mul0 5
law 941
refl 927
law 943
subst 940 927 0 942 944
refl 935
law 946
subst 938 0 927 945 947
= 1 936
add0 40
law 950
subst 949 935 40 951 947
subst 934 935 928 948 952
= 932 51
add0 1
law 955
refl 926
law 957
subst 954 925 1 956 958
subst 933 40 928 953 959
mp 929 930 960
+ 17 6
* 61 962
= 963 1
* 17 9
s 18
* 61 966
= 967 1
+ 49 17
* 61 18
+ 970 61
= 971 1
+ 52 17
* 61 17
* 61 5
+ 974 975
+ 976 61
= 977 1
+ 51 17
+ 50 979
+ 975 61
+ 974 981
+ 974 1
= 982 983
* 61 6
= 1 985
mulS 17 1
law 987
refl 920
law 989
subst 986 920 979 988 990
refl 980
law 992
subst 984 979 920 991 993
+ 976 1
+ 975 1
+ 974 996
= 995 997
* 57 61
+ 999 5
+ 1000 1
+ 999 8
= 1001 1002
all 1003
spec 23 50 130
spec 1004 51 1005
spec 998 17 1006
subst 978 980 921 994 1007
= 971 572
refl 969
law 1010
subst 1009 49 52 130 1011
subst 972 973 921 1008 1012
mulS 17 8
law 1014
subst 968 969 921 1013 1015
= 963 252
addS 5 1
law 1018
refl 919
law 1020
subst 1017 918 9 1019 1021
subst 964 965 921 1016 1022
intro 1023
gen 1024
mp 924 961 1025
gen 1026
gen 1027
mp 56 916 1028
intro 1029
* 5 917
* 917 5
= 1031 1032
imp 46 1033
all 1034
* 1 0
= 1036 36
ind 46
= 927 1
* 0 5
= 1 1040
spec 37 1 130
refl 36
law 1043
subst 1041 36 0 1042 1044
mul0 1
law 1046
subst 1039 0 36 1045 1047
mp 1037 1038 1048
* 17 6
= 1050 1
+ 40 5
+ 50 17
= 1053 1
+ 45 5
* 6 17
= 1 1056
spec 43 1 130
spec 42 5 1058
refl 1032
law 1060
subst 1057 1032 1055 1059 1061
= 1053 260
refl 1052
law 1064
subst 1063 40 45 130 1065
subst 1054 1055 1032 1062 1066
mulS 5 1
law 1068
subst 1051 1052 1032 1067 1069
intro 1070
gen 1071
mp 1035 1049 1072
gen 1073
mp 48 1030 1074
intro 1075
* 6 917
+ 1031 917
= 1077 1078
imp 42 1079
all 1080
* 917 0
+ 1036 0
= 1082 1083
ind 42
* 6 0
= 1086 1
= 0 1
+ 927 0
= 1 1089
add0 1036
law 1091
refl 1083
law 1093
subst 1090 1083 1036 1092 1094
= 1 927
refl 1036
law 1097
subst 1096 1036 0 1047 1098
subst 1088 1036 1083 1095 1099
mul0 917
law 1101
subst 1087 0 1083 1100 1102
mp 1084 1085 1103
s 17
* 1105 6
= 1106 1
+ 39 6
* 1105 5
+ 1109 1105
= 1110 1
+ 41 6
+ 50 5
+ 1113 1105
= 1114 1
+ 41 5
s 1116
+ 1113 17
s 1118
= 1119 1
+ 1052 1
s 1121
+ 1053 5
s 1123
= 1124 1
+ 1052 917
+ 1053 6
+ 1 6
= 1127 1128
= 1 1050
refl 1031
law 1131
subst 1130 1031 1052 1069 1132
refl 1126
law 1134
subst 1129 1052 1031 1133 1135
= 1 1127
addS 1052 1
law 1138
subst 1137 1126 1122 1139 1135
subst 1125 1126 1078 1136 1140
= 1119 917
+ 1113 1
+ 937 5
= 1143 1144
+ 974 5
+ 1146 1
+ 983 5
= 1147 1148
all 1149
spec 29 40 130
spec 1150 1 1151
spec 1145 5 1152
refl 1117
law 1154
subst 1142 1116 1121 1153 1155
subst 1120 1122 1078 1141 1156
addS 41 5
law 1158
subst 1115 1117 1078 1157 1159
+ 1 1105
= 1110 1161
refl 1108
law 1163
subst 1162 39 41 130 1164
subst 1111 1112 1078 1160 1165
mulS 6 1
law 1167
subst 1107 1108 1078 1166 1168
intro 1169
gen 1170
mp 1081 1104 1171
gen 1172
mp 44 1076 1173
intro 1174
* 0 917
= 1176 0
imp 37 1177
all 1178
* 0 0
= 1180 0
ind 37
mul0 0
law 1183
mp 1181 1182 1184
* 0 6
= 1186 1
+ 36 0
+ 1040 0
= 1189 1
add0 36
law 1191
subst 1190 36 0 130 1192
mulS 0 1
law 1194
subst 1187 1188 0 1193 1195
intro 1196
gen 1197
mp 1179 1185 1198
mp 38 1175 1199
intro 1200
+ 61 18
= 1202 1
+ 61 17
+ 1204 5
= 1205 1
+ 5 17
+ 1207 1
+ 17 61
+ 1209 1
+ 17 571
= 1210 1211
+ 460 1
+ 61 8
= 1213 1214
all 1215
spec 23 5 130
spec 1216 17 1217
spec 1212 1 1218
= 1205 13
spec 573 5 574
refl 19
law 1222
subst 1220 18 1207 1221 1223
subst 1206 1208 31 1219 1224
= 1 1205
+ 1204 1
+ 61 25
= 1227 1228
+ 57 5
+ 1230 1
+ 57 8
= 1231 1232
all 1233
spec 23 17 130
spec 1234 5 1235
spec 1229 1 1236
subst 1226 19 20 1237 1223
subst 1203 19 31 1225 1238
gen 1239
gen 1240
gen 1241
mp 35 1201 1242
intro 1243
+ 17 13
+ 460 17
= 1 1246
spec 1234 1 1235
spec 1215 5 1248
refl 26
law 1250
subst 1247 26 1245 1249 1251
= 1202 571
spec 261 1 262
refl 20
law 1255
subst 1253 8 13 1254 1256
subst 1203 1245 26 1252 1257
subst 1206 20 26 1258 1237
gen 1259
gen 1260
gen 1261
mp 30 1244 1262
intro 1263
+ 18 917
+ 17 918
= 1265 1266
imp 21 1267
all 1268
+ 8 0
+ 5 925
= 1270 1271
ind 21
+ 18 0
= 1274 1
= 18 25
= 1 931
refl 925
law 1278
subst 1277 925 1 956 1279
refl 8
law 1281
subst 1276 1 925 1280 1282
add0 8
law 1284
subst 1275 8 1271 1283 1285
mp 1272 1273 1286
+ 1204 6
= 1288 1
s 19
s 1205
= 1291 1
s 20
s 1202
= 1294 1
+ 17 9
+ 61 966
= 1297 571
= 1 962
refl 918
law 1300
subst 1299 918 9 1019 1301
refl 1296
law 1303
subst 1298 9 918 1302 1304
= 1 1297
addS 17 8
law 1307
subst 1306 1296 1293 1308 1304
subst 1295 1296 1266 1305 1309
= 1291 917
refl 1290
law 1312
subst 1311 19 20 130 1313
subst 1292 1293 1266 1310 1314
addS 18 1
law 1316
subst 1289 1290 1266 1315 1317
intro 1318
gen 1319
mp 1269 1287 1320
gen 1321
gen 1322
mp 24 1264 1323
intro 1324
+ 917 5
= 918 1326
imp 14 1327
all 1328
= 925 2
ind 14
= 931 1
+ 0 5
= 1 1333
spec 3 1 130
refl 2
law 1336
subst 1334 2 1 1335 1337
subst 1332 1 2 1338 956
mp 1330 1331 1339
= 962 1
= 966 1
s 13
+ 6 17
= 1 1344
spec 11 1 130
spec 10 5 1346
refl 1326
law 1348
subst 1345 1326 1343 1347 1349
= 966 917
refl 9
law 1352
subst 1351 8 13 130 1353
subst 1342 1343 1326 1350 1354
subst 1341 9 1326 1355 1019
intro 1356
gen 1357
mp 1329 1340 1358
gen 1359
mp 16 1325 1360
intro 1361
+ 6 917
s 918
= 1363 1364
imp 10 1365
all 1366
+ 917 0
s 925
= 1368 1369
ind 10
+ 6 0
= 1372 1
= 6 917
refl 917
law 1375
subst 1374 1 925 1280 1376
add0 917
law 1378
subst 1373 917 1369 1377 1379
mp 1370 1371 1380
+ 1105 6
= 1382 1
s 7
+ 1105 5
s 1385
= 1386 1
s 9
s 966
= 1389 917
refl 1388
law 1391
subst 1390 9 918 1302 1392
= 1386 917
refl 1384
law 1395
subst 1394 7 9 130 1396
subst 1387 1388 1364 1393 1397
addS 6 1
law 1399
subst 1383 1384 1364 1398 1400
intro 1401
gen 1402
mp 1367 1381 1403
gen 1404
mp 12 1362 1405
intro 1406
+ 0 917
= 1408 917
imp 3 1409
all 1410
+ 0 0
= 1412 0
ind 3
add0 0
law 1415
mp 1413 1414 1416
+ 0 6
= 1418 1
s 2
s 1333
= 1421 917
refl 1420
law 1423
subst 1422 2 1 130 1424
addS 0 1
law 1426
subst 1419 1420 917 1425 1427
intro 1428
gen 1429
mp 1411 1417 1430
mp 4 1407 1431"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = ((n2 + (n3 * n0)) + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = ((n2 + (n3 * n0)) + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = ((n2 + (n3 * n0)) + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = ((n2 + (n3 * n0)) + (n0 * n5))))))))))) :=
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
