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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
* 10 4
v n5
v n1
* 12 13
+ 11 14
v n3
* 10 16
* 12 2
+ 17 18
= 15 19
imp 20 6
all 21
imp 22 6
imp 23 6
all 24
imp 25 6
* 10 2
v n6
= 27 28
imp 29 6
all 30
imp 31 6
= 27 16
imp 33 6
all 34
imp 35 6
* 13 2
v n7
= 37 38
imp 39 6
all 40
imp 41 6
= 37 4
imp 43 6
all 44
imp 45 6
= 37 16
imp 47 6
all 48
imp 49 6
imp 46 50
imp 42 51
all 52
imp 53 6
imp 36 54
imp 55 6
imp 56 6
imp 32 57
imp 58 6
= 13 0
= 2 0
imp 60 61
= 3 10
imp 63 6
all 64
imp 65 6
s 13
+ 67 2
= 68 16
imp 69 6
all 70
imp 71 6
* 10 13
+ 73 2
= 74 28
imp 75 6
imp 72 76
imp 77 6
imp 78 6
all 79
imp 80 6
imp 66 81
imp 82 6
imp 62 83
imp 84 6
+ 28 73
+ 12 27
= 86 87
imp 88 6
all 89
imp 90 6
imp 91 6
all 92
imp 93 6
imp 85 94
imp 59 95
all 96
all 97
imp 26 98
imp 9 99
all 100
all 101
all 102
all 103"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
* 129 5
+ 114 233
* 129 1
+ 17 235
= 234 236
imp 237 86
all 238
imp 239 86
imp 240 86
all 241
imp 242 86
+ 17 233
+ 114 235
= 244 245
imp 246 86
all 247
imp 248 86
imp 249 86
all 250
imp 251 86
imp 243 252
all 253
all 254
all 255
imp 218 86
all 257
imp 258 86
imp 259 193
all 260
* 114 1
= 262 17
imp 263 86
all 264
imp 265 86
= 262 18
imp 267 86
all 268
imp 269 86
= 262 5
imp 271 86
all 272
imp 273 86
imp 270 274
imp 266 275
all 276
all 277
all 278
imp 270 266
imp 274 280
all 281
all 282
all 283
+ 17 150
+ 0 262
= 285 286
imp 287 86
all 288
imp 289 86
imp 290 86
all 291
imp 292 86
= 67 5
imp 294 86
all 295
imp 296 86
imp 293 297
all 298
all 299
+ 17 129
v n5
* 302 5
+ 301 303
+ 17 114
* 302 1
+ 305 306
= 304 307
imp 308 86
all 309
imp 310 86
imp 311 86
all 312
imp 313 86
+ 129 303
+ 114 306
= 315 316
imp 317 86
all 318
imp 319 86
imp 320 86
all 321
imp 322 86
imp 314 323
all 324
all 325
all 326
all 327
imp 323 314
all 329
all 330
all 331
all 332
imp 297 293
all 334
all 335
+ 114 17
+ 337 235
= 234 338
imp 339 86
all 340
imp 341 86
imp 342 86
all 343
imp 344 86
imp 345 274
imp 274 345
imp 347 86
imp 346 348
imp 349 86
all 350
all 351
all 352
= 235 5
imp 354 86
all 355
imp 356 86
imp 323 357
imp 357 323
imp 359 86
imp 358 360
imp 361 86
imp 107 362
all 363
all 364
all 365
all 366
* 114 302
v n6
* 369 5
+ 368 370
* 114 129
* 369 1
+ 372 373
= 371 374
imp 375 86
all 376
imp 377 86
imp 378 86
all 379
imp 380 86
= 373 150
imp 382 86
all 383
imp 384 86
imp 385 297
all 386
+ 302 66
+ 129 67
= 388 389
imp 390 86
all 391
imp 392 86
imp 393 86
all 394
imp 395 86
imp 387 396
imp 381 397
all 398
all 399
all 400
all 401
all 402
= 17 0
imp 404 86
* 114 17
* 406 1
= 407 150
imp 408 86
all 409
imp 410 86
imp 411 297
imp 405 412
all 413
all 414
all 415
= 48 5
imp 417 86
all 418
imp 419 86
imp 420 193
all 421
+ 51 1
= 423 5
imp 424 86
all 425
imp 426 86
imp 427 199
all 428
= 7 17
imp 430 86
all 431
imp 432 86
imp 202 433
all 434
all 435
s 129
+ 437 1
s 302
= 438 439
imp 440 86
all 441
imp 442 86
* 437 5
+ 444 114
= 445 302
* 437 1
+ 447 17
= 448 302
imp 449 206
imp 446 450
imp 443 451
all 452
all 453
all 454
all 455
all 456
all 457
s 114
+ 459 1
= 460 302
imp 461 86
all 462
imp 463 86
* 129 114
+ 465 17
= 466 302
imp 467 86
imp 464 468
imp 469 86
= 7 302
imp 471 86
all 472
imp 473 86
+ 233 1
= 475 302
imp 476 86
imp 474 477
imp 478 86
= 114 5
= 17 1
imp 481 86
imp 480 482
imp 483 86
imp 479 484
imp 470 485
all 486
all 487
all 488
all 489
all 490
all 491
= 5 0
imp 404 493
= 423 114
imp 495 86
all 496
imp 497 86
= 7 129
imp 499 86
all 500
imp 501 86
+ 406 1
= 503 129
imp 504 86
imp 502 505
imp 506 86
imp 507 86
all 508
imp 509 86
imp 498 510
imp 511 86
imp 494 512
imp 513 86
imp 404 193
+ 150 1
= 516 129
imp 517 86
imp 502 518
imp 519 86
imp 520 86
all 521
imp 522 86
imp 498 523
imp 524 86
imp 515 525
imp 526 86
imp 527 106
imp 514 528
all 529
all 530
all 531
all 532
= 7 114
imp 534 86
all 535
imp 536 86
+ 66 1
= 538 114
imp 539 86
imp 537 540
imp 541 86
imp 542 514
all 543
all 544
all 545
all 546
= 516 17
imp 548 86
imp 502 549
imp 550 86
imp 551 86
all 552
imp 553 86
imp 498 554
imp 555 86
imp 515 556
imp 557 86
imp 558 294
imp 266 559
all 560
all 561
all 562
= 56 17
imp 564 86
all 565
imp 566 86
imp 567 567
imp 94 568
all 569
imp 570 86
imp 89 571
imp 572 86
imp 573 86
imp 94 574
imp 575 86
all 576
= 423 6
imp 578 86
all 579
imp 580 86
all 581
= 7 459
imp 583 86
all 584
imp 585 86
* 459 1
+ 587 5
= 588 17
imp 589 86
all 590
imp 591 86
imp 592 86
imp 586 593
imp 594 86
imp 595 86
all 596
imp 597 86
all 598
all 599
imp 542 86
all 601
imp 602 86
imp 603 86
all 604
imp 605 86
imp 427 606
all 607
all 608
= 1 114
imp 404 610
+ 262 5
= 612 129
imp 613 86
all 614
imp 615 86
imp 616 86
imp 537 617
imp 618 86
imp 498 619
imp 620 86
imp 611 621
imp 622 86
imp 542 623
all 624
all 625
all 626
all 627
= 1 17
imp 493 629
= 423 17
imp 631 86
all 632
imp 633 86
+ 67 5
= 635 114
imp 636 86
all 637
imp 638 86
imp 639 86
imp 433 640
imp 641 86
imp 634 642
imp 643 86
imp 630 644
imp 645 86
imp 646 86
all 647
imp 648 86
all 649
all 650
imp 175 110
all 652
all 653
= 56 114
imp 655 86
all 656
imp 657 86
= 56 129
imp 659 86
all 660
imp 661 86
imp 658 567
imp 662 663
all 664
imp 665 86
imp 567 666
imp 667 86
imp 668 86
imp 658 669
imp 670 86
imp 662 567
imp 658 672
all 673
imp 674 86
imp 658 675
imp 676 86
imp 677 86
imp 567 678
imp 679 86
imp 671 680
all 681
all 682
all 683
+ 114 303
+ 17 306
= 685 686
imp 687 86
all 688
imp 689 86
imp 690 86
all 691
imp 692 86
= 315 686
imp 694 86
all 695
imp 696 86
imp 697 86
all 698
imp 699 86
imp 693 700
imp 323 701
all 702
all 703
all 704
all 705
= 235 114
imp 707 86
all 708
imp 709 86
imp 243 693
imp 710 711
all 712
all 713
all 714
all 715
= 56 302
imp 717 86
all 718
imp 719 86
imp 720 567
imp 662 721
all 722
imp 723 86
imp 662 724
imp 725 86
imp 726 86
imp 658 727
imp 728 86
imp 658 721
all 730
imp 731 86
imp 662 732
imp 733 86
imp 734 86
imp 567 735
imp 736 86
imp 729 737
imp 323 738
all 739
all 740
all 741
all 742
imp 493 193
imp 634 603
imp 745 86
imp 744 746
imp 747 86
imp 748 86
all 749
imp 750 86
all 751
all 752
imp 623 542
imp 514 754
imp 498 755
all 756
all 757
all 758
all 759
imp 623 539
imp 514 761
all 762
all 763
all 764
all 765
+ 129 262
= 285 767
imp 768 86
all 769
imp 770 86
imp 771 86
all 772
imp 773 86
imp 646 774
all 775
all 776
all 777
= 114 0
= 5 17
imp 779 780
= 423 129
imp 782 86
all 783
imp 784 86
= 171 129
imp 786 86
all 787
imp 788 86
+ 235 17
= 790 114
imp 791 86
all 792
imp 793 86
imp 794 86
imp 789 795
imp 796 86
imp 785 797
imp 798 86
imp 781 799
imp 800 86
imp 720 672
all 802
imp 803 86
imp 658 804
imp 805 86
imp 806 86
imp 662 807
imp 808 86
imp 737 809
imp 801 810
all 811
all 812
all 813
all 814
= 25 114
imp 816 86
all 817
imp 818 86
imp 671 86
all 820
imp 821 86
imp 819 822
all 823
all 824
all 825
all 822
all 827
imp 297 274
imp 266 829
all 830
all 831
all 832
imp 297 411
all 834
all 835
all 836
= 262 302
imp 838 86
all 839
imp 840 86
= 262 129
imp 842 86
all 843
imp 844 86
= 56 369
imp 846 86
all 847
imp 848 86
imp 720 662
imp 849 850
all 851
imp 852 86
imp 845 853
imp 854 86
imp 855 86
imp 841 856
imp 857 86
* 17 302
= 56 859
imp 860 86
all 861
imp 862 86
* 17 129
= 56 864
imp 865 86
all 866
imp 867 86
* 17 114
= 56 869
imp 870 86
all 871
imp 872 86
imp 868 873
imp 863 874
imp 858 875
all 876
all 877
all 878
all 879
all 880
= 423 302
imp 882 86
all 883
imp 884 86
= 503 302
imp 886 86
imp 502 887
imp 888 86
imp 889 86
all 890
imp 891 86
imp 498 892
imp 893 86
imp 494 894
imp 895 86
= 306 233
imp 897 86
all 898
imp 899 86
imp 900 297
imp 896 901
imp 858 902
imp 885 903
all 904
all 905
all 906
all 907
all 908
= 423 369
imp 910 86
all 911
imp 912 86
* 129 369
v n7
* 915 5
+ 914 916
* 129 302
* 915 1
+ 918 919
= 917 920
imp 921 86
all 922
imp 923 86
imp 924 86
all 925
imp 926 86
= 67 369
imp 928 86
all 929
imp 930 86
= 67 114
imp 932 86
all 933
imp 934 86
= 56 915
imp 936 86
all 937
imp 938 86
imp 662 658
imp 939 940
all 941
imp 942 86
imp 935 943
imp 944 86
imp 945 86
imp 931 946
imp 947 86
= 538 369
imp 949 86
imp 537 950
imp 951 86
imp 952 86
all 953
imp 954 86
imp 634 955
imp 956 86
imp 744 957
imp 958 86
+ 369 66
+ 302 67
= 960 961
imp 962 86
all 963
imp 964 86
imp 965 86
all 966
imp 967 86
imp 959 968
imp 948 969
imp 927 970
imp 913 971
all 972
all 973
all 974
all 975
all 976
all 977
= 423 915
imp 979 86
all 980
imp 981 86
* 302 915
v n8
* 984 5
+ 983 985
* 302 369
* 984 1
+ 987 988
= 986 989
imp 990 86
all 991
imp 992 86
imp 993 86
all 994
imp 995 86
= 262 915
imp 997 86
all 998
imp 999 86
= 56 984
imp 1001 86
all 1002
imp 1003 86
imp 1004 850
all 1005
imp 1006 86
imp 845 1007
imp 1008 86
imp 1009 86
imp 1000 1010
imp 1011 86
= 516 915
imp 1013 86
imp 502 1014
imp 1015 86
imp 1016 86
all 1017
imp 1018 86
imp 498 1019
imp 1020 86
imp 515 1021
imp 1022 86
+ 915 66
+ 369 67
= 1024 1025
imp 1026 86
all 1027
imp 1028 86
imp 1029 86
all 1030
imp 1031 86
imp 1023 1032
imp 1012 1033
imp 996 1034
imp 982 1035
= 423 984
imp 1037 86
all 1038
imp 1039 86
* 369 984
v n9
* 1042 5
+ 1041 1043
* 369 915
* 1042 1
+ 1045 1046
= 1044 1047
imp 1048 86
all 1049
imp 1050 86
imp 1051 86
all 1052
imp 1053 86
= 67 984
imp 1055 86
all 1056
imp 1057 86
= 67 302
imp 1059 86
all 1060
imp 1061 86
= 56 1042
imp 1063 86
all 1064
imp 1065 86
imp 849 658
imp 1066 1067
all 1068
imp 1069 86
imp 1062 1070
imp 1071 86
imp 1072 86
imp 1058 1073
imp 1074 86
= 538 984
imp 1076 86
imp 537 1077
imp 1078 86
imp 1079 86
all 1080
imp 1081 86
imp 634 1082
imp 1083 86
imp 744 1084
imp 1085 86
+ 984 66
+ 915 67
= 1087 1088
imp 1089 86
all 1090
imp 1091 86
imp 1092 86
all 1093
imp 1094 86
imp 1086 1095
imp 1075 1096
imp 1054 1097
imp 1040 1098
all 1099
= 423 1042
imp 1101 86
all 1102
imp 1103 86
* 129 1042
v n10
* 1106 5
+ 1105 1107
* 129 984
* 1106 1
+ 1109 1110
= 1108 1111
imp 1112 86
all 1113
imp 1114 86
imp 1115 86
all 1116
imp 1117 86
= 67 1042
imp 1119 86
all 1120
imp 1121 86
= 56 1106
imp 1123 86
all 1124
imp 1125 86
imp 1126 940
all 1127
imp 1128 86
imp 935 1129
imp 1130 86
imp 1131 86
imp 1122 1132
imp 1133 86
= 538 1042
imp 1135 86
imp 537 1136
imp 1137 86
imp 1138 86
all 1139
imp 1140 86
imp 634 1141
imp 1142 86
imp 744 1143
imp 1144 86
+ 1042 66
+ 984 67
= 1146 1147
imp 1148 86
all 1149
imp 1150 86
imp 1151 86
all 1152
imp 1153 86
imp 1145 1154
imp 1134 1155
imp 1118 1156
imp 1104 1157
all 1158
all 1159
= 423 1106
imp 1161 86
all 1162
imp 1163 86
* 129 1106
v n11
* 1166 5
+ 1165 1167
* 1166 1
+ 918 1169
= 1168 1170
imp 1171 86
all 1172
imp 1173 86
imp 1174 86
all 1175
imp 1176 86
= 67 1106
imp 1178 86
all 1179
imp 1180 86
= 56 1166
imp 1182 86
all 1183
imp 1184 86
imp 1185 940
all 1186
imp 1187 86
imp 935 1188
imp 1189 86
imp 1190 86
imp 1181 1191
imp 1192 86
= 538 1106
imp 1194 86
imp 537 1195
imp 1196 86
imp 1197 86
all 1198
imp 1199 86
imp 634 1200
imp 1201 86
imp 744 1202
imp 1203 86
+ 1106 66
= 1205 961
imp 1206 86
all 1207
imp 1208 86
imp 1209 86
all 1210
imp 1211 86
imp 1204 1212
imp 1193 1213
imp 1177 1214
imp 1164 1215
all 1216
all 1217
all 1218
= 423 1166
imp 1220 86
all 1221
imp 1222 86
v n12
* 1224 5
+ 914 1225
* 1224 1
+ 918 1227
= 1226 1228
imp 1229 86
all 1230
imp 1231 86
imp 1232 86
all 1233
imp 1234 86
= 67 1166
imp 1236 86
all 1237
imp 1238 86
= 56 1224
imp 1240 86
all 1241
imp 1242 86
imp 1243 940
all 1244
imp 1245 86
imp 935 1246
imp 1247 86
imp 1248 86
imp 1239 1249
imp 1250 86
= 538 1166
imp 1252 86
imp 537 1253
imp 1254 86
imp 1255 86
all 1256
imp 1257 86
imp 634 1258
imp 1259 86
imp 744 1260
imp 1261 86
imp 1262 968
imp 1251 1263
imp 1235 1264
imp 1223 1265
all 1266
all 1267
all 1268
all 1269
hyp
spec 977 302 1271
spec 1270 129 1272
spec 1219 114 1273
spec 1160 17 1274
spec 1100 5 1275
spec 1036 1 1276
mp 913 1277 1271
+ 17 988
= 986 1279
imp 1280 86
all 1281
imp 1282 86
imp 1283 86
all 1284
imp 1285 86
refl 869
law 1287
+ 17 985
= 1289 989
imp 1290 86
all 1291
imp 1292 86
imp 1293 86
all 1294
imp 1295 86
refl 864
law 1297
subst 1296 864 864 1298 1271
subst 1286 869 869 1288 1299
mp 927 1278 1300
mp 948 1301 1271
mp 959 1302 1271
intro 1303
intro 1304
gen 1305
gen 1306
intro 1307
intro 1308
gen 1309
gen 1310
gen 1311
gen 1312
intro 1313
= 919 233
imp 1315 86
all 1316
imp 1317 86
imp 1318 297
all 1319
= 988 303
imp 1321 86
all 1322
imp 1323 86
imp 1324 297
all 1325
imp 1326 1032
imp 996 1327
* 114 984
+ 1329 1043
* 114 915
+ 1331 1046
= 1330 1332
imp 1333 86
all 1334
imp 1335 86
imp 1336 86
all 1337
imp 1338 86
= 1046 150
imp 1340 86
all 1341
imp 1342 86
imp 1343 297
all 1344
imp 1345 1095
imp 1339 1346
all 1347
* 114 1042
+ 1349 1107
+ 372 1110
= 1350 1351
imp 1352 86
all 1353
imp 1354 86
imp 1355 86
all 1356
imp 1357 86
= 1110 150
imp 1359 86
all 1360
imp 1361 86
imp 1362 297
all 1363
= 1146 389
imp 1365 86
all 1366
imp 1367 86
imp 1368 86
all 1369
imp 1370 86
imp 1364 1371
imp 1358 1372
all 1373
all 1374
+ 368 1167
+ 372 1169
= 1376 1377
imp 1378 86
all 1379
imp 1380 86
imp 1381 86
all 1382
imp 1383 86
= 1169 150
imp 1385 86
all 1386
imp 1387 86
imp 1388 297
all 1389
imp 1390 396
imp 1384 1391
all 1392
all 1393
all 1394
spec 402 302 1271
spec 1395 129 1396
spec 1375 114 1397
spec 1348 17 1398
spec 1328 1 1399
mp 927 1400 1271
= 503 915
imp 1402 86
imp 502 1403
imp 1404 86
imp 1405 86
all 1406
imp 1407 86
imp 498 1408
imp 1409 86
imp 494 1410
imp 1411 86
= 235 984
imp 1413 86
all 1414
imp 1415 86
= 235 302
imp 1417 86
all 1418
imp 1419 86
imp 849 720
imp 1066 1421
all 1422
imp 1423 86
imp 1420 1424
imp 1425 86
imp 1426 86
imp 1416 1427
imp 1428 86
imp 779 404
+ 465 1
= 1431 984
imp 1432 86
imp 474 1433
imp 1434 86
imp 1435 86
all 1436
imp 1437 86
imp 785 1438
imp 1439 86
imp 1430 1440
imp 1441 86
imp 1324 274
imp 1442 1443
imp 1429 1444
imp 1040 1445
= 306 1042
imp 1447 86
all 1448
imp 1449 86
= 306 369
imp 1451 86
all 1452
imp 1453 86
imp 939 849
imp 1126 1455
all 1456
imp 1457 86
imp 1454 1458
imp 1459 86
imp 1460 86
imp 1450 1461
imp 1462 86
= 129 0
imp 1464 493
= 7 369
imp 1466 86
all 1467
imp 1468 86
* 302 17
+ 1470 1
= 1471 1042
imp 1472 86
imp 1469 1473
imp 1474 86
imp 1475 86
all 1476
imp 1477 86
imp 885 1478
imp 1479 86
imp 1465 1480
imp 1481 86
= 1046 370
imp 1483 86
all 1484
imp 1485 86
imp 1486 297
imp 1482 1487
imp 1463 1488
imp 1104 1489
all 1490
= 262 1106
imp 1492 86
all 1493
imp 1494 86
imp 1004 662
imp 1185 1496
all 1497
imp 1498 86
imp 1000 1499
imp 1500 86
imp 1501 86
imp 1495 1502
imp 1503 86
= 503 1106
imp 1505 86
imp 502 1506
imp 1507 86
imp 1508 86
all 1509
imp 1510 86
imp 498 1511
imp 1512 86
imp 494 1513
imp 1514 86
= 1110 916
imp 1516 86
all 1517
imp 1518 86
imp 1519 297
imp 1515 1520
imp 1504 1521
imp 1164 1522
all 1523
all 1524
= 262 1166
imp 1526 86
all 1527
imp 1528 86
imp 1243 850
all 1530
imp 1531 86
imp 845 1532
imp 1533 86
imp 1534 86
imp 1529 1535
imp 1536 86
= 503 1166
imp 1538 86
imp 502 1539
imp 1540 86
imp 1541 86
all 1542
imp 1543 86
imp 498 1544
imp 1545 86
imp 494 1546
imp 1547 86
= 1169 233
imp 1549 86
all 1550
imp 1551 86
imp 1552 297
imp 1548 1553
imp 1537 1554
imp 1223 1555
all 1556
all 1557
all 1558
spec 908 369 1271
spec 1559 114 1560
spec 1525 17 1561
spec 1491 5 1562
spec 1446 1 1563
mp 982 1564 1271
mp 1012 1565 1271
mp 1412 1566 1271
mp 1318 1567 1271
intro 1568
gen 1569
mp 1320 1401 1570
intro 1571
intro 1572
intro 1573
intro 1574
gen 1575
gen 1576
gen 1577
gen 1578
gen 1579
gen 1580
mp 978 1314 1581
intro 1582
imp 779 86
* 465 1
= 1585 233
imp 1586 86
all 1587
imp 1588 86
imp 1589 274
imp 1584 1590
imp 1464 86
* 1470 1
= 1593 303
imp 1594 86
all 1595
imp 1596 86
imp 1597 297
imp 1592 1598
all 1599
spec 415 17 1271
spec 1600 5 1601
spec 1591 1 1602
= 0 129
= 0 1
imp 1605 86
imp 427 1606
spec 191 0 1271
spec 1607 129 1608
mp 885 1609 1271
= 1 302
= 48 302
imp 1612 86
all 1613
imp 1614 86
spec 421 129 1271
mp 841 1271 1271
intro 1617
intro 1618
mp 857 1271 1619
intro 1620
dne 1621
subst 849 17 0 1271 1622
mp 1615 1616 1623
refl 129
law 1625
subst 1611 129 0 1624 1626
mp 1604 1610 1627
intro 1628
mp 405 1603 1629
= 56 148
imp 1631 86
all 1632
imp 1633 86
= 1 406
= 235 369
imp 1636 86
all 1637
imp 1638 86
imp 779 193
= 475 369
imp 1641 86
imp 474 1642
imp 1643 86
imp 1644 86
all 1645
imp 1646 86
imp 785 1647
imp 1648 86
imp 1640 1649
imp 1650 86
imp 1651 838
imp 1639 1652
= 306 17
imp 1654 86
all 1655
imp 1656 86
imp 1464 193
+ 303 1
= 1659 17
imp 1660 86
imp 1469 1661
imp 1662 86
imp 1663 86
all 1664
imp 1665 86
imp 885 1666
imp 1667 86
imp 1658 1668
imp 1669 86
imp 1670 354
imp 1657 1671
all 1672
spec 562 17 1271
spec 1673 129 1674
spec 1653 5 1675
mp 841 1676 1622
mp 896 1677 1271
refl 66
law 1679
subst 1635 66 129 1678 1680
= 373 5
imp 1682 86
all 1683
imp 1684 86
* 1 17
= 1 150
* 1 114
= 262 1688
spec 63 17 1271
spec 1689 1 1690
refl 67
law 1692
subst 1687 67 1686 1691 1693
* 5 129
= 306 1695
imp 1696 86
all 1697
imp 1698 86
* 5 302
= 306 1700
imp 1701 86
all 1702
imp 1703 86
imp 939 1421
all 1705
imp 1706 86
imp 1420 1707
imp 1708 86
imp 1709 86
imp 1639 1710
imp 1711 86
* 17 369
= 56 1713
imp 1714 86
all 1715
imp 1716 86
imp 863 868
imp 1717 1718
imp 1712 1719
= 306 915
imp 1721 86
all 1722
imp 1723 86
imp 1004 1455
all 1725
imp 1726 86
imp 1454 1727
imp 1728 86
imp 1729 86
imp 1724 1730
imp 1731 86
* 17 915
= 56 1733
imp 1734 86
all 1735
imp 1736 86
imp 1717 863
imp 1737 1738
imp 1732 1739
all 1740
= 262 984
imp 1742 86
all 1743
imp 1744 86
imp 1066 1496
all 1746
imp 1747 86
imp 1000 1748
imp 1749 86
imp 1750 86
imp 1745 1751
imp 1752 86
* 17 984
= 56 1754
imp 1755 86
all 1756
imp 1757 86
imp 1737 873
imp 1758 1759
imp 1753 1760
all 1761
all 1762
= 262 1042
imp 1764 86
all 1765
imp 1766 86
imp 1126 850
all 1768
imp 1769 86
imp 845 1770
imp 1771 86
imp 1772 86
imp 1767 1773
imp 1774 86
* 17 1042
= 56 1776
imp 1777 86
all 1778
imp 1779 86
imp 1780 874
imp 1775 1781
all 1782
all 1783
all 1784
spec 880 129 1271
spec 1785 114 1786
spec 1763 17 1787
spec 1741 1 1788
spec 1720 129 1789
mp 858 1790 1271
* 1 129
= 235 1792
spec 1702 1 1271
* 1 302
= 306 1795
spec 63 129 1271
spec 1796 1 1797
mp 1793 1794 1798
intro 1799
mp 1704 1791 1800
spec 63 114 1271
spec 1793 1 1802
subst 1685 262 1688 1803 1271
mp 1699 1801 1804
subst 1685 1686 67 1694 1805
subst 1634 129 66 1681 1806
mp 411 1630 1807
intro 1808
intro 1809
intro 1810
intro 1811
gen 1812
gen 1813
gen 1814
gen 1815
gen 1816
mp 909 1583 1817
intro 1818
imp 493 86
* 114 369
= 56 1821
imp 1822 86
all 1823
imp 1824 86
= 56 368
imp 1826 86
all 1827
imp 1828 86
* 129 915
= 56 1830
imp 1831 86
all 1832
imp 1833 86
= 56 914
imp 1835 86
all 1836
imp 1837 86
imp 1838 567
imp 1834 1839
all 1840
imp 1841 86
imp 1829 1842
imp 1843 86
imp 1844 86
imp 1825 1845
imp 1846 86
imp 1847 86
all 1848
* 302 984
= 56 1850
imp 1851 86
all 1852
imp 1853 86
imp 1854 663
all 1855
imp 1856 86
imp 567 1857
imp 1858 86
imp 1859 86
imp 1834 1860
imp 1861 86
imp 1862 86
all 1863
imp 1864 86
* 5 114
spec 827 1695 1271
spec 1865 1866 1867
= 67 372
imp 1869 86
all 1870
imp 1871 86
= 262 368
imp 1873 86
all 1874
imp 1875 86
= 262 1821
imp 1877 86
all 1878
imp 1879 86
mp 1844 1271 1271
intro 1881
intro 1882
mp 1846 1271 1883
intro 1884
dne 1885
mp 1841 1271 1271
intro 1887
intro 1888
mp 1843 1886 1889
intro 1890
dne 1891
spec 1840 17 1892
= 859 859
spec 1878 302 1271
refl 859
law 1896
mp 1894 1895 1897
intro 1898
mp 1880 1893 1899
= 864 864
spec 1874 129 1271
mp 1901 1902 1298
intro 1903
mp 1876 1900 1904
= 262 918
imp 1906 86
all 1907
imp 1908 86
= 67 918
imp 1910 86
all 1911
imp 1912 86
imp 274 357
imp 710 1914
= 306 5
imp 1916 86
all 1917
imp 1918 86
imp 297 1919
imp 1657 1920
all 1921
spec 832 17 1271
spec 1922 5 1923
spec 1915 372 1924
= 262 914
imp 1926 86
all 1927
imp 1928 86
= 262 1830
imp 1930 86
all 1931
imp 1932 86
= 56 983
imp 1934 86
all 1935
imp 1936 86
imp 1937 658
imp 1854 1938
= 67 914
imp 1940 86
all 1941
imp 1942 86
all 1939
imp 1944 86
imp 1943 1945
= 67 1830
imp 1947 86
all 1948
imp 1949 86
imp 1946 86
imp 1951 86
imp 1950 1952
mp 1951 1271 1271
intro 1954
intro 1955
mp 1953 1271 1956
intro 1957
dne 1958
mp 1944 1271 1271
intro 1960
intro 1961
mp 1946 1959 1962
intro 1963
dne 1964
spec 1939 17 1965
mp 1933 1966 1271
mp 1929 1967 1271
mp 266 1925 1968
= 56 987
imp 1970 86
all 1971
imp 1972 86
imp 297 1597
* 369 17
* 1975 1
= 1976 370
imp 1977 86
all 1978
imp 1979 86
imp 297 1980
all 1981
spec 836 114 1271
spec 1982 1 1983
spec 1974 129 1984
mp 1729 1271 1271
intro 1986
intro 1987
mp 1731 1271 1988
intro 1989
dne 1990
mp 1726 1271 1271
intro 1992
intro 1993
mp 1728 1991 1994
intro 1995
dne 1996
spec 1725 1 1997
* 233 1
= 1999 1830
imp 2000 86
all 2001
imp 2002 86
= 302 0
imp 2004 86
imp 1980 297
imp 2005 2006
all 2007
spec 415 114 1271
spec 2008 1 2009
spec 1599 369 2010
mp 1584 2011 1271
= 1 233
refl 262
law 2014
subst 2013 262 5 1271 2015
mp 1950 1271 1271
intro 2017
intro 2018
mp 1953 1271 2019
intro 2020
dne 2021
subst 1854 5 262 2016 2022
mp 2003 2012 2023
mp 939 1998 2024
= 1999 914
imp 2026 86
all 2027
imp 2028 86
spec 1599 302 2010
mp 1584 2030 1271
mp 1943 1271 1271
intro 2032
intro 2033
mp 1946 1959 2034
intro 2035
dne 2036
subst 1937 5 262 2016 2037
mp 2029 2031 2038
mp 849 2025 2039
mp 720 1985 2040
subst 1973 262 5 1271 2041
mp 1913 1969 2042
mp 1909 1271 2043
intro 2044
gen 2045
mp 273 1905 2046
intro 2047
dne 2048
mp 1872 1271 2049
intro 2050
gen 2051
mp 1849 1868 2052
intro 2053
dne 2054
mp 873 1271 2055
intro 2056
* 5 17
= 1 869
= 1688 0
refl 5
law 2061
subst 629 5 0 1271 2062
spec 49 17 1271
subst 2060 0 5 2063 2064
refl 2058
law 2066
subst 2059 2058 0 2065 2067
spec 94 1 1271
subst 297 0 2058 2068 2069
mp 873 1271 2070
intro 2071
mp 1820 2057 2072
intro 2073
dne 2074
intro 2075
intro 2076
intro 2077
gen 2078
gen 2079
gen 2080
gen 2081
gen 2082
mp 881 1819 2083
intro 2084
= 1585 148
imp 2086 86
all 2087
imp 2088 86
spec 2087 1 1271
* 465 5
= 2091 1
* 114 67
* 129 150
= 2094 235
refl 2093
law 2096
subst 2095 67 5 1271 2097
* 1 869
= 1 2094
= 2094 1
* 114 1686
* 129 1866
= 2103 1
* 1 406
* 5 465
= 2106 56
spec 1793 17 1802
refl 2105
law 2109
subst 2107 406 869 2108 2110
* 1688 17
* 1695 1
* 5 235
= 2113 2114
spec 83 1 1271
spec 82 114 2116
spec 2115 17 2117
* 262 17
* 233 114
= 2120 1688
refl 2119
law 2122
subst 2121 262 1688 1803 2123
= 1 2120
* 129 56
= 1999 2126
* 303 1
* 302 56
= 2128 2129
all 2130
spec 83 114 1271
spec 2131 1 2132
spec 2127 17 2133
subst 2125 2119 2102 2134 2123
subst 2104 2119 2112 2124 2135
subst 2104 2112 2105 2118 2136
subst 2104 2105 2099 2111 2137
subst 2095 67 1686 1691 2097
subst 2101 2102 2099 2138 2139
subst 2100 2093 2099 2140 2097
* 869 1
* 372 5
= 2143 1
* 17 1688
* 114 1695
= 2146 1
* 1686 114
* 1866 1
* 5 262
= 2149 2150
spec 82 17 2116
spec 2151 114 2152
* 67 114
* 150 129
= 2155 1792
refl 2154
law 2157
subst 2156 67 1686 1691 2158
= 1 2155
* 150 1
* 114 56
= 2161 2162
all 2127
spec 83 17 1271
spec 2164 1 2165
spec 2163 114 2166
subst 2160 2154 2145 2167 2158
subst 2147 2154 2148 2159 2168
subst 2147 2148 2099 2153 2169
* 17 262
* 114 233
= 2172 262
refl 2171
law 2174
subst 2173 262 1688 1803 2175
* 372 1
* 114 235
= 2177 2178
spec 2164 114 2165
spec 2179 1 2180
subst 2144 2171 2145 2176 2181
subst 2144 2145 2099 2170 2182
= 2091 61
refl 407
law 2185
subst 2184 406 869 2108 2186
subst 2092 2142 2099 2183 2187
subst 2092 2099 2093 2141 2188
subst 2092 2093 150 2098 2189
mp 408 2090 2190
intro 2191
mp 2089 1271 2192
intro 2193
gen 2194
mp 296 1271 2195
intro 2196
dne 2197
intro 2198
gen 2199
gen 2200
gen 2201
mp 837 2085 2202
intro 2203
= 235 17
imp 2205 86
all 2206
imp 2207 86
= 306 114
imp 2209 86
all 2210
imp 2211 86
= 2126 17
spec 2210 56 1271
* 302 66
= 2215 1
* 1470 5
= 2217 1
= 2217 61
refl 1999
law 2220
subst 2219 233 114 1271 2221
subst 2218 262 17 1271 2222
= 1 2217
* 302 67
= 1593 2225
* 370 1
* 369 56
= 2227 2228
all 2229
spec 83 129 1271
spec 2230 5 2231
spec 2226 1 2232
subst 2224 1999 2126 2233 2221
subst 2216 1999 17 2223 2234
mp 2213 2214 2235
intro 2236
mp 2212 1271 2237
intro 2238
gen 2239
mp 265 1271 2240
intro 2241
dne 2242
mp 2208 1271 2243
intro 2244
gen 2245
mp 265 1271 2246
intro 2247
dne 2248
intro 2249
intro 2250
gen 2251
gen 2252
gen 2253
mp 833 2204 2254
intro 2255
= 25 17
imp 2257 86
all 2258
imp 2259 86
= 115 114
imp 2261 86
all 2262
imp 2263 86
imp 720 663
all 2265
imp 2266 86
imp 567 2267
imp 2268 86
imp 2269 86
imp 662 2270
imp 2271 86
imp 2272 86
all 2273
imp 2274 86
imp 2264 2275
= 25 129
imp 2277 86
all 2278
imp 2279 86
imp 2280 822
all 2281
spec 825 5 1271
spec 2282 5 2283
spec 2276 1 2284
spec 99 5 1271
mp 2260 2285 2286
gen 2287
gen 2288
mp 828 2256 2289
intro 2290
= 25 459
imp 2292 86
all 2293
imp 2294 86
imp 2295 822
all 2296
all 2297
imp 825 2298
all 2299
= 25 0
imp 2301 86
all 2302
imp 2303 86
imp 2304 822
all 2305
all 2306
ind 825
imp 658 568
all 2309
imp 2310 86
imp 89 2311
imp 2312 86
imp 2313 86
imp 567 2314
imp 2315 86
spec 820 1 1271
= 67 17
imp 2318 86
all 2319
imp 2320 86
imp 658 658
imp 567 2322
all 2323
imp 2324 86
imp 2321 2325
imp 2326 86
imp 2327 86
imp 297 2328
imp 2329 86
spec 260 5 1271
mp 2304 2331 1271
subst 629 5 0 2332 2062
spec 576 1 1271
subst 2330 0 5 2333 2334
mp 2316 2317 2335
intro 2336
intro 2337
gen 2338
gen 2339
mp 2307 2308 2340
= 1 5
imp 404 2342
= 612 17
imp 2344 86
all 2345
imp 2346 86
imp 2347 86
imp 537 2348
imp 2349 86
imp 498 2350
imp 2351 86
imp 2343 2352
imp 2353 86
imp 2354 86
all 2355
spec 650 1 1271
spec 649 5 2357
imp 809 86
all 2359
imp 2360 86
imp 737 86
all 2362
= 8 129
imp 2364 86
all 2365
imp 2366 86
= 25 302
imp 2368 86
all 2369
imp 2370 86
imp 2371 822
= 25 369
imp 2373 86
all 2374
imp 2375 86
imp 2376 822
all 2377
spec 2378 1 1271
spec 2372 17 2379
= 7 437
imp 2381 86
all 2382
imp 2383 86
spec 653 1 1271
spec 652 114 2385
= 115 437
imp 2387 86
all 2388
imp 2389 86
= 130 5
imp 2391 86
all 2392
imp 2393 86
imp 2394 188
imp 789 2395
= 460 17
imp 2397 86
all 2398
imp 2399 86
= 460 5
imp 2401 86
all 2402
imp 2403 86
imp 110 2404
imp 2400 2405
all 2406
spec 127 195 1271
spec 2407 17 2408
spec 2396 459 2409
mp 2351 1271 1271
intro 2411
intro 2412
mp 2353 1271 2413
intro 2414
dne 2415
= 0 17
imp 2417 86
= 2 114
imp 2419 86
all 2420
imp 2421 86
imp 1606 427
imp 104 2423
spec 212 0 1271
spec 2424 17 2425
spec 104 17 1271
mp 2422 2426 2427
refl 0
law 2429
subst 193 0 17 1271 2430
mp 404 1271 2431
intro 2432
mp 2418 2428 2433
mp 498 2416 2434
mp 537 1271 1271
intro 2436
intro 2437
mp 2349 2435 2438
intro 2439
dne 2440
mp 537 2410 2441
mp 2390 2442 1271
mp 2384 2386 2443
mp 2367 2380 2444
imp 849 721
all 2446
imp 2447 86
imp 662 2448
imp 2449 86
imp 2450 86
imp 720 2451
imp 2452 86
imp 2453 86
all 2454
imp 2455 86
spec 2454 1 1271
= 17 114
imp 1464 2458
+ 306 114
= 2460 129
imp 2461 86
all 2462
imp 2463 86
imp 2464 86
imp 464 2465
imp 2466 86
imp 885 2467
imp 2468 86
imp 2459 2469
imp 2470 86
imp 849 567
imp 662 2472
all 2473
imp 2474 86
imp 720 2475
imp 2476 86
imp 2477 86
imp 658 2478
imp 2479 86
imp 2480 2453
imp 2471 2481
= 5 129
imp 2004 2483
= 171 369
imp 2485 86
all 2486
imp 2487 86
+ 373 17
= 2489 302
imp 2490 86
all 2491
imp 2492 86
imp 2493 86
imp 2488 2494
imp 2495 86
imp 913 2496
imp 2497 86
imp 2484 2498
imp 2499 86
imp 939 567
imp 658 2501
all 2502
imp 2503 86
imp 849 2504
imp 2505 86
imp 2506 86
imp 567 2507
imp 2508 86
imp 939 2472
all 2510
imp 2511 86
imp 720 2512
imp 2513 86
imp 2514 86
imp 849 2515
imp 2516 86
imp 2509 2517
imp 2500 2518
all 2519
= 369 0
imp 2521 780
= 171 915
imp 2523 86
all 2524
imp 2525 86
+ 919 17
= 2527 114
imp 2528 86
all 2529
imp 2530 86
imp 2531 86
imp 2526 2532
imp 2533 86
imp 982 2534
imp 2535 86
imp 2522 2536
imp 2537 86
imp 1004 567
imp 658 2539
all 2540
imp 2541 86
imp 939 2542
imp 2543 86
imp 2544 86
imp 567 2545
imp 2546 86
imp 1004 672
all 2548
imp 2549 86
imp 658 2550
imp 2551 86
imp 2552 86
imp 939 2553
imp 2554 86
imp 2547 2555
imp 2538 2556
all 2557
all 2558
spec 814 114 1271
spec 2559 17 2560
spec 2520 5 2561
spec 2482 1 2562
mp 801 2563 1271
mp 737 2564 1271
mp 809 2457 2565
intro 2566
mp 2456 1271 2567
intro 2568
gen 2569
mp 2363 2445 2570
intro 2571
dne 2572
mp 2361 1271 2573
intro 2574
gen 2575
mp 2356 2358 2576
intro 2577
dne 2578
mp 822 1271 2579
intro 2580
subst 2330 0 5 2063 2334
mp 2316 2317 2582
intro 2583
mp 822 1271 2584
intro 2585
mp 1820 2581 2586
intro 2587
dne 2588
intro 2589
gen 2590
gen 2591
intro 2592
gen 2593
mp 2300 2341 2594
mp 826 2291 2595
intro 2596
imp 720 2472
all 2598
imp 2599 86
imp 720 2600
imp 2601 86
imp 2602 86
imp 662 2603
imp 2604 86
imp 2605 2453
imp 849 663
all 2607
imp 2608 86
imp 567 2609
imp 2610 86
imp 2611 86
imp 720 2612
imp 2613 86
imp 658 2472
all 2615
imp 2616 86
imp 720 2617
imp 2618 86
imp 2619 86
imp 567 2620
imp 2621 86
imp 2614 2622
all 2623
spec 683 17 1271
spec 2624 114 2625
spec 2606 1 2626
+ 129 306
= 685 2628
imp 2629 86
all 2630
imp 2631 86
imp 2632 86
all 2633
imp 2634 86
+ 129 370
+ 302 373
= 2636 2637
imp 2638 86
all 2639
imp 2640 86
imp 2641 86
all 2642
imp 2643 86
imp 2480 2605
imp 2644 2645
+ 302 916
+ 114 919
= 2647 2648
imp 2649 86
all 2650
imp 2651 86
imp 2652 86
all 2653
imp 2654 86
imp 720 2501
all 2656
imp 2657 86
imp 849 2658
imp 2659 86
imp 2660 86
imp 662 2661
imp 2662 86
imp 2663 2509
imp 2655 2664
all 2665
+ 129 985
+ 114 988
= 2667 2668
imp 2669 86
all 2670
imp 2671 86
imp 2672 86
all 2673
imp 2674 86
imp 662 2539
all 2676
imp 2677 86
imp 939 2678
imp 2679 86
imp 2680 86
imp 658 2681
imp 2682 86
imp 2683 2547
imp 2675 2684
all 2685
all 2686
spec 742 114 1271
spec 2687 5 2688
spec 2666 17 2689
spec 2646 1 2690
imp 1464 610
+ 306 5
= 2693 129
imp 2694 86
all 2695
imp 2696 86
imp 2697 86
imp 474 2698
imp 2699 86
imp 885 2700
imp 2701 86
imp 2692 2702
imp 2703 86
+ 17 370
= 2705 2637
imp 2706 86
all 2707
imp 2708 86
imp 2709 86
all 2710
imp 2711 86
imp 2704 2712
= 1 129
imp 493 2714
= 635 302
imp 2716 86
all 2717
imp 2718 86
imp 2719 86
imp 433 2720
imp 2721 86
imp 634 2722
imp 2723 86
imp 2715 2724
imp 2725 86
+ 369 262
= 285 2727
imp 2728 86
all 2729
imp 2730 86
imp 2731 86
all 2732
imp 2733 86
imp 2726 2734
all 2735
spec 777 17 1271
spec 2736 114 2737
spec 2713 5 2738
mp 801 2739 1271
mp 2635 2691 2740
mp 737 2741 1271
mp 729 2627 2742
intro 2743
intro 2744
gen 2745
gen 2746
gen 2747
gen 2748
mp 815 2597 2749
intro 2750
imp 527 86
all 2752
= 538 302
imp 2754 86
imp 537 2755
imp 2756 86
imp 2757 86
all 2758
imp 2759 86
imp 634 2760
imp 2761 86
imp 744 2762
imp 2763 86
imp 2764 86
all 2765
imp 2766 86
spec 752 17 1271
spec 2767 5 2768
+ 302 235
= 234 2770
imp 2771 86
all 2772
imp 2773 86
imp 2774 86
all 2775
imp 2776 86
spec 2775 1 1271
+ 5 67
* 17 0
+ 114 2780
= 2779 2781
spec 769 0 1271
= 285 1
+ 150 17
= 2785 1
* 114 0
+ 129 2787
= 1 2788
= 2788 1
+ 114 0
add0 114
law 2792
= 2788 130
mul0 17
law 2795
refl 2781
law 2797
subst 2794 2780 0 2796 2798
subst 2790 2791 114 2793 2799
subst 2789 2781 114 2800 2798
= 5 114
imp 404 2802
= 171 114
imp 2804 86
all 2805
imp 2806 86
+ 262 17
= 2808 129
imp 2809 86
all 2810
imp 2811 86
imp 2812 86
imp 2807 2813
imp 2814 86
imp 498 2815
imp 2816 86
imp 2803 2817
imp 2818 86
imp 779 493
= 149 302
imp 2821 86
imp 474 2822
imp 2823 86
imp 2824 86
all 2825
imp 2826 86
imp 785 2827
imp 2828 86
imp 2820 2829
imp 2830 86
imp 779 2714
+ 235 5
= 2833 302
imp 2834 86
all 2835
imp 2836 86
imp 2837 86
imp 502 2838
imp 2839 86
imp 785 2840
imp 2841 86
imp 2832 2842
imp 2843 86
imp 2844 517
imp 2831 2845
= 1471 369
imp 2847 86
imp 1469 2848
imp 2849 86
imp 2850 86
all 2851
imp 2852 86
imp 885 2853
imp 2854 86
imp 1465 2855
imp 2856 86
imp 1464 1611
= 2693 369
imp 2859 86
all 2860
imp 2861 86
imp 2862 86
imp 474 2863
imp 2864 86
imp 885 2865
imp 2866 86
imp 2858 2867
imp 2868 86
imp 2869 476
imp 2857 2870
all 2871
= 1 369
imp 404 2873
= 612 915
imp 2875 86
all 2876
imp 2877 86
imp 2878 86
imp 537 2879
imp 2880 86
imp 498 2881
imp 2882 86
imp 2874 2883
imp 2884 86
imp 2885 949
imp 1412 2886
all 2887
all 2888
spec 765 114 1271
spec 2889 17 2890
spec 2872 1 2891
spec 2846 5 2892
mp 527 2893 1271
mp 2819 2894 1271
subst 2786 114 2781 2801 2895
+ 1686 5
= 1 2785
= 2785 42
refl 635
law 2900
subst 2899 67 1686 1691 2901
subst 2898 635 2897 2902 2901
+ 5 1686
= 25 42
spec 15 5 1271
spec 2905 1686 2906
= 285 25
refl 2779
law 2909
subst 2908 67 1686 1691 2910
subst 2784 2904 2897 2907 2911
subst 2784 2897 635 2903 2912
subst 2784 635 2781 2896 2913
mp 2782 2783 2914
intro 2915
mp 771 2778 2916
intro 2917
mp 2777 1271 2918
intro 2919
gen 2920
mp 2753 2769 2921
intro 2922
dne 2923
intro 2924
gen 2925
gen 2926
gen 2927
mp 778 2751 2928
intro 2929
= 1431 302
imp 2931 86
imp 474 2932
imp 2933 86
imp 2934 86
all 2935
imp 2936 86
imp 785 2937
imp 2938 86
imp 1430 2939
imp 2940 86
imp 2844 507
imp 2941 2942
imp 785 2943
imp 2869 479
imp 2857 2945
imp 885 2946
all 2947
imp 2885 952
imp 1412 2949
imp 498 2950
all 2951
all 2952
spec 759 114 1271
spec 2953 17 2954
spec 2948 5 2955
spec 2944 1 2956
mp 498 2957 2434
mp 514 2958 1271
mp 623 2959 1271
mp 539 1271 1271
intro 2961
intro 2962
mp 541 2960 2963
intro 2964
dne 2965
mp 539 1271 2966
intro 2967
+ 406 5
= 2969 1
mp 611 1271 1271
intro 2971
intro 2972
mp 622 1271 2973
intro 2974
dne 2975
mp 404 2976 1271
spec 3 1 1271
= 2969 13
= 406 1
* 0 5
spec 49 5 1271
= 406 1686
subst 2983 17 0 1271 1680
subst 2980 2981 0 2982 2984
refl 538
law 2986
subst 2979 66 0 2985 2987
subst 2970 2 1 2978 2988
subst 2970 1 114 2977 2989
mp 539 1271 2990
intro 2991
mp 405 2968 2992
intro 2993
dne 2994
intro 2995
intro 2996
gen 2997
gen 2998
gen 2999
gen 3000
mp 766 2930 3001
intro 3002
mp 511 1271 1271
intro 3004
intro 3005
mp 513 1271 3006
intro 3007
dne 3008
mp 498 3009 1271
= 2969 129
imp 3011 86
imp 789 3012
imp 3013 86
= 790 302
imp 3015 86
all 3016
imp 3017 86
imp 3018 86
imp 789 3019
imp 3020 86
imp 464 3016
imp 3022 86
* 302 129
+ 3024 1
= 3025 369
imp 3026 86
imp 1469 3027
imp 3028 86
= 114 1
imp 780 86
imp 3030 3031
= 171 302
imp 3033 86
all 3034
imp 3035 86
+ 465 5
= 3037 302
imp 3038 86
imp 3036 3039
imp 3040 86
= 460 369
imp 3042 86
all 3043
imp 3044 86
+ 3024 17
= 3046 369
imp 3047 86
imp 3045 3048
imp 3049 86
= 1659 369
imp 3051 86
imp 1469 3052
imp 3053 86
= 129 5
imp 3055 482
imp 3056 86
imp 3054 3057
imp 3050 3058
= 438 915
imp 3060 86
all 3061
imp 3062 86
* 369 302
+ 3064 114
= 3065 915
imp 3066 86
imp 3063 3067
imp 3068 86
= 7 915
imp 3070 86
all 3071
imp 3072 86
+ 370 1
= 3074 915
imp 3075 86
imp 3073 3076
imp 3077 86
= 302 5
imp 3030 86
imp 3079 3080
imp 3081 86
imp 3078 3082
imp 3069 3083
all 3084
= 460 984
imp 3086 86
all 3087
imp 3088 86
* 915 369
+ 3090 17
= 3091 984
imp 3092 86
imp 3089 3093
imp 3094 86
= 7 984
imp 3096 86
all 3097
imp 3098 86
+ 916 1
= 3100 984
imp 3101 86
imp 3099 3102
imp 3103 86
= 369 5
imp 3105 482
imp 3106 86
imp 3104 3107
imp 3095 3108
all 3109
all 3110
= 460 1042
imp 3112 86
all 3113
imp 3114 86
* 984 114
+ 3116 17
= 3117 1042
imp 3118 86
imp 3115 3119
imp 3120 86
= 7 1042
imp 3122 86
all 3123
imp 3124 86
+ 985 1
= 3126 1042
imp 3127 86
imp 3125 3128
imp 3129 86
imp 3130 484
imp 3121 3131
all 3132
all 3133
all 3134
= 466 1106
imp 3136 86
imp 464 3137
imp 3138 86
= 475 1106
imp 3140 86
imp 474 3141
imp 3142 86
imp 3143 484
imp 3139 3144
all 3145
all 3146
all 3147
all 3148
spec 491 302 1271
spec 3149 129 3150
spec 3135 114 3151
spec 3111 5 3152
spec 3085 1 3153
spec 3059 17 3154
mp 3041 3155 1271
mp 3023 3156 1271
mp 780 1271 1271
intro 3158
intro 3159
mp 3032 3157 3160
intro 3161
dne 3162
subst 3029 5 17 3163 1271
intro 3164
mp 464 1271 1271
mp 3015 3166 1271
intro 3167
mp 3023 3165 3168
mp 470 1271 3169
intro 3170
gen 3171
mp 3017 1271 3172
intro 3173
dne 3174
intro 3175
mp 3018 1271 1271
intro 3177
intro 3178
mp 3020 1271 3179
intro 3180
dne 3181
mp 3018 3176 3182
intro 3183
mp 789 1271 1271
intro 3185
intro 3186
mp 3020 1271 3187
intro 3188
dne 3189
mp 789 3184 3190
intro 3191
imp 779 2483
imp 785 3021
imp 3194 86
imp 3193 3195
mp 3194 1271 1271
intro 3197
intro 3198
mp 3196 1271 3199
intro 3200
dne 3201
mp 785 3202 1271
mp 3021 3192 3203
intro 3204
mp 504 1271 1271
intro 3206
intro 3207
mp 506 1271 3208
intro 3209
dne 3210
mp 504 3205 3211
intro 3212
mp 502 1271 1271
intro 3214
intro 3215
mp 506 1271 3216
intro 3217
dne 3218
mp 502 3213 3219
intro 3220
mp 507 3221 1271
mp 3014 1271 3222
intro 3223
gen 3224
mp 509 3010 3225
intro 3226
dne 3227
intro 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
gen 3234
mp 760 3003 3235
intro 3236
= 538 129
imp 3238 86
imp 537 3239
imp 3240 86
imp 3241 86
all 3242
imp 3243 86
imp 3244 86
all 3245
imp 3246 86
imp 427 3247
spec 608 5 1271
spec 3248 1 3249
spec 2424 1 2425
spec 104 1 1271
mp 104 3251 3252
subst 193 0 1 1271 2430
mp 193 1271 3254
intro 3255
mp 1606 3253 3256
mp 427 3250 3257
imp 2753 86
imp 479 86
all 3260
imp 3261 86
imp 785 3262
imp 3263 86
imp 1640 3264
imp 3265 86
imp 3266 86
all 3267
imp 3268 86
spec 3267 5 1271
imp 507 2941
imp 479 2857
all 3272
imp 952 1412
all 3274
all 3275
spec 546 114 1271
spec 3276 17 3277
spec 3273 5 3278
spec 3271 1 3279
mp 542 3280 1271
mp 514 3270 3281
intro 3282
mp 3269 1271 3283
intro 3284
gen 3285
mp 602 1271 3286
intro 3287
dne 3288
mp 3259 1271 3289
intro 3290
gen 3291
mp 605 3258 3292
intro 3293
dne 3294
mp 751 1271 3295
intro 3296
= 0 0
imp 193 3298
* 5 0
+ 3300 1
= 3301 17
imp 3302 86
imp 433 3303
imp 3304 86
imp 3305 86
all 3306
imp 3307 86
imp 427 3308
imp 3309 86
imp 3299 3310
imp 3311 86
spec 749 0 1271
intro 2430
mp 3299 1271 3314
spec 1607 1 1608
mp 427 3316 1271
refl 1
law 3318
subst 2342 1 0 1271 3319
mp 1605 3317 3320
intro 3321
dne 3322
intro 3323
mp 3309 3315 3324
intro 3325
mp 3312 3313 3326
intro 3327
mp 751 1271 3328
intro 3329
mp 194 3297 3330
intro 3331
dne 3332
gen 3333
gen 3334
mp 753 3237 3335
intro 3336
+ 114 66
+ 0 67
= 3338 3339
imp 3340 86
all 3341
imp 3342 86
imp 3343 86
all 3344
imp 3345 86
spec 299 1 1271
spec 298 5 3347
+ 129 66
= 3349 3339
imp 3350 86
all 3351
imp 3352 86
imp 3353 86
all 3354
imp 3355 86
= 3338 389
imp 3357 86
all 3358
imp 3359 86
imp 3360 86
all 3361
imp 3362 86
+ 129 150
+ 302 262
= 3364 3365
imp 3366 86
all 3367
imp 3368 86
imp 3369 86
all 3370
imp 3371 86
+ 302 150
+ 17 262
= 3373 3374
imp 3375 86
all 3376
imp 3377 86
imp 3378 86
all 3379
imp 3380 86
= 3364 3374
imp 3382 86
all 3383
imp 3384 86
imp 3385 86
all 3386
imp 3387 86
imp 3381 3388
imp 3372 3389
+ 302 233
= 3391 245
imp 3392 86
all 3393
imp 3394 86
imp 3395 86
all 3396
imp 3397 86
= 3391 236
imp 3399 86
all 3400
imp 3401 86
imp 3402 86
all 3403
imp 3404 86
imp 243 3405
imp 3398 3406
all 3407
spec 705 1 1271
spec 704 5 3409
spec 3408 17 3410
spec 3390 0 3411
+ 114 67
= 3349 3413
imp 3414 86
all 3415
imp 3416 86
imp 3417 86
all 3418
imp 3419 86
= 285 3365
imp 3421 86
all 3422
imp 3423 86
imp 3424 86
all 3425
imp 3426 86
imp 3381 3427
spec 255 1 1271
spec 254 17 3429
spec 3428 5 3430
+ 302 370
+ 17 373
= 3432 3433
imp 3434 86
all 3435
imp 3436 86
imp 3437 86
all 3438
imp 3439 86
imp 3440 3381
imp 1062 3441
= 262 369
imp 3443 86
all 3444
imp 3445 86
+ 114 916
+ 17 919
= 3447 3448
imp 3449 86
all 3450
imp 3451 86
imp 3452 86
all 3453
imp 3454 86
imp 3455 243
imp 3446 3456
all 3457
spec 715 1 1271
spec 714 114 3459
spec 3458 17 3460
spec 3442 5 3461
mp 726 1271 1271
intro 3463
intro 3464
mp 728 1271 3465
intro 3466
dne 3467
mp 662 1271 1271
intro 3469
intro 3470
mp 725 3468 3471
intro 3472
dne 3473
mp 662 3462 3474
mp 323 3475 1271
mp 3420 3431 3476
mp 3363 3412 3477
spec 335 1 1271
spec 334 17 3479
mp 658 1271 1271
intro 3481
intro 3482
mp 728 1271 3483
intro 3484
dne 3485
mp 658 3480 3486
mp 3356 3478 3487
mp 3346 3348 3488
mp 567 1271 3489
mp 662 1271 3474
imp 720 1067
all 3492
imp 3493 86
imp 1062 3494
= 67 129
imp 3496 86
all 3497
imp 3498 86
imp 3495 86
imp 3500 86
imp 3499 3501
mp 3500 1271 1271
intro 3503
intro 3504
mp 3502 1271 3505
intro 3506
dne 3507
mp 3493 1271 1271
intro 3509
intro 3510
mp 3495 3508 3511
intro 3512
dne 3513
spec 3492 1 3514
= 388 3339
imp 3516 86
all 3517
imp 3518 86
imp 3519 86
all 3520
imp 3521 86
spec 298 114 3347
+ 369 150
= 3524 3365
imp 3525 86
all 3526
imp 3527 86
imp 3528 86
all 3529
imp 3530 86
= 3524 3374
imp 3532 86
all 3533
imp 3534 86
imp 3535 86
all 3536
imp 3537 86
imp 3381 3538
imp 3531 3539
+ 915 233
= 3541 245
imp 3542 86
all 3543
imp 3544 86
imp 3545 86
all 3546
imp 3547 86
= 3541 236
imp 3549 86
all 3550
imp 3551 86
imp 3552 86
all 3553
imp 3554 86
imp 243 3555
imp 3548 3556
all 3557
spec 704 114 3409
spec 3558 17 3559
spec 3540 0 3560
= 3349 961
imp 3562 86
all 3563
imp 3564 86
imp 3565 86
all 3566
imp 3567 86
spec 3428 114 3430
= 2647 3448
imp 3570 86
all 3571
imp 3572 86
imp 3573 86
all 3574
imp 3575 86
imp 3576 3381
imp 931 3577
+ 114 985
= 3579 1279
imp 3580 86
all 3581
imp 3582 86
imp 3583 86
all 3584
imp 3585 86
imp 3586 243
imp 1000 3587
all 3588
spec 714 129 3459
spec 3589 17 3590
spec 3578 114 3591
mp 720 3592 1271
+ 129 373
= 3432 3594
imp 3595 86
all 3596
imp 3597 86
imp 3598 86
all 3599
imp 3600 86
+ 369 916
= 3602 3448
imp 3603 86
all 3604
imp 3605 86
imp 3606 86
all 3607
imp 3608 86
+ 17 916
+ 369 919
= 3610 3611
imp 3612 86
all 3613
imp 3614 86
imp 3615 86
all 3616
imp 3617 86
imp 3609 3618
= 1289 2668
imp 3620 86
all 3621
imp 3622 86
imp 3623 86
all 3624
imp 3625 86
imp 3586 3626
all 3627
spec 255 129 1271
spec 3628 114 3629
spec 3619 17 3630
mp 3601 3631 1271
mp 2644 3593 3632
mp 3568 3569 3633
mp 396 3561 3634
mp 658 3480 1271
mp 3356 3635 3636
mp 3522 3523 3637
mp 662 3515 3638
mp 720 3639 1271
intro 3640
intro 3641
gen 3642
mp 731 3491 3643
intro 3644
mp 734 3490 3645
intro 3646
intro 3647
intro 3648
gen 3649
gen 3650
gen 3651
gen 3652
mp 743 3337 3653
intro 3654
+ 114 373
= 2636 3656
imp 3657 86
all 3658
imp 3659 86
imp 3660 86
all 3661
imp 3662 86
+ 129 919
= 2647 3664
imp 3665 86
all 3666
imp 3667 86
imp 3668 86
all 3669
imp 3670 86
+ 369 985
+ 302 988
= 3672 3673
imp 3674 86
all 3675
imp 3676 86
imp 3677 86
all 3678
imp 3679 86
* 915 406
+ 302 3681
= 3682 3664
imp 3683 86
all 3684
imp 3685 86
spec 3678 66 1271
* 369 66
+ 129 3688
* 369 67
+ 114 3690
= 3689 3691
spec 3684 67 1271
= 3682 1
* 1975 5
+ 129 3695
* 915 114
* 3697 17
+ 302 3698
= 3699 1
+ 302 1975
= 3701 1
= 2636 1
+ 114 1976
* 3697 5
+ 129 3705
= 3706 1
* 1 1713
+ 3708 114
* 915 150
+ 129 3710
= 1 3711
= 3711 1
+ 114 3708
+ 1 129
= 130 3715
spec 15 114 1271
spec 3716 3708 3717
= 3711 130
= 3710 1
* 369 1686
* 915 1866
= 3722 1
* 1 1975
* 5 3697
= 3725 56
* 1 915
= 919 3727
spec 63 369 1271
spec 3728 17 3729
refl 3724
law 3731
subst 3726 1975 1713 3730 3732
* 1 369
* 3734 17
* 5 915
* 3736 1
* 5 919
= 3737 3738
spec 82 369 2116
spec 3739 17 3740
* 373 17
* 916 114
= 3743 1688
spec 3728 1 3729
refl 3742
law 3746
subst 3744 373 3734 3745 3747
= 1 3743
* 916 1
* 915 56
= 3750 3751
* 985 1
* 984 56
= 3753 3754
all 3755
spec 83 369 1271
spec 3756 1 3757
spec 3752 17 3758
subst 3749 3742 3721 3759 3747
subst 3723 3742 3735 3748 3760
subst 3723 3735 3724 3741 3761
subst 3723 3724 3708 3733 3762
= 3710 919
refl 3690
law 3765
subst 3764 67 1686 1691 3766
subst 3720 3721 3708 3763 3767
refl 3691
law 3769
subst 3719 3690 3708 3768 3770
subst 3713 3714 3709 3718 3771
subst 3712 3691 3709 3772 3770
= 3706 130
= 3705 1
* 1713 1
* 1331 5
= 3777 1
* 17 3734
* 114 3736
= 3780 1
* 1686 369
spec 2151 369 2152
* 67 369
* 150 915
= 3785 3727
refl 3784
law 3787
subst 3786 67 1686 1691 3788
= 1 3785
spec 2163 369 2166
subst 3790 3784 3779 3791 3788
subst 3781 3784 3782 3789 3792
subst 3781 3782 3708 3783 3793
* 17 373
* 114 916
= 3796 262
refl 3795
law 3798
subst 3797 373 3734 3745 3799
* 1331 1
* 114 919
= 3801 3802
spec 2164 369 2165
spec 3803 1 3804
subst 3778 3795 3779 3800 3805
subst 3778 3779 3708 3794 3806
= 3705 61
refl 1976
law 3809
subst 3808 1975 1713 3730 3810
subst 3775 3776 3708 3807 3811
refl 3704
law 3813
subst 3774 1976 3708 3812 3814
subst 3707 3714 3709 3718 3815
subst 3707 3709 3691 3773 3816
+ 129 61
= 2636 3818
= 1 3697
refl 1975
law 3821
subst 3820 1975 302 1271 3822
refl 316
law 3824
subst 3819 302 1975 3823 3825
subst 3703 3704 3691 3817 3826
subst 3702 316 3691 3827 1271
+ 302 1686
= 3699 3829
refl 3696
law 3831
subst 3830 1975 302 1271 3832
subst 3700 315 3691 3828 3833
* 5 1713
+ 3835 129
= 1 3699
+ 129 3835
+ 302 1
+ 1 302
= 3839 3840
spec 15 129 1271
spec 3841 3835 3842
= 3699 3839
= 3698 1
* 1713 5
* 1331 17
= 3847 1
* 5 369
* 17 3849
* 114 1733
= 3851 1
* 2058 369
= 2142 2171
all 2163
spec 83 5 1271
spec 3855 17 3856
spec 3854 369 3857
* 66 369
* 406 915
= 3860 3727
spec 1689 5 1690
refl 3859
law 3863
subst 3861 66 2058 3862 3864
= 1 3860
= 407 2093
spec 2164 5 2165
spec 3867 369 3868
subst 3866 3859 3850 3869 3864
subst 3852 3859 3853 3865 3870
subst 3852 3853 3835 3858 3871
* 17 370
* 915 17
* 114 3874
= 3875 262
spec 3728 5 3729
refl 3873
law 3878
subst 3876 370 3849 3877 3879
spec 3803 5 3804
subst 3848 3873 3850 3880 3881
subst 3848 3850 3835 3872 3882
= 3698 1686
refl 3695
law 3885
subst 3884 1975 1713 3730 3886
subst 3845 3846 3835 3883 3887
subst 3844 3695 3835 3888 3832
subst 3700 3838 3836 3843 3889
subst 3837 3696 3836 3890 3832
= 3682 3839
= 3681 1
* 369 2058
* 915 869
= 3895 1
* 5 1975
* 17 3697
= 3898 67
refl 3897
law 3900
subst 3899 1975 1713 3730 3901
* 3849 17
* 1733 1
* 17 919
= 3904 3905
spec 3855 369 3856
spec 3906 17 3907
* 370 17
* 3874 114
= 3910 1688
refl 3909
law 3912
subst 3911 370 3849 3877 3913
= 1 3910
* 3874 1
* 915 67
= 3916 3917
spec 3756 5 3757
spec 3918 17 3919
subst 3915 3909 3894 3920 3913
subst 3896 3909 3903 3914 3921
subst 3896 3903 3897 3908 3922
subst 3896 3897 3835 3902 3923
= 3681 919
refl 3688
law 3926
subst 3925 66 2058 3862 3927
subst 3893 3894 3835 3924 3928
refl 3689
law 3930
subst 3892 3688 3835 3929 3931
subst 3694 3838 3836 3843 3932
subst 3694 3836 3696 3891 3933
subst 3694 3696 3691 3834 3934
mp 3692 3693 3935
intro 3936
mp 3686 3687 3937
intro 3938
mp 3680 1271 3939
intro 3940
gen 3941
mp 319 1271 3942
intro 3943
dne 3944
mp 3671 1271 3945
intro 3946
gen 3947
mp 322 1271 3948
intro 3949
dne 3950
mp 3663 1271 3951
intro 3952
gen 3953
mp 709 1271 3954
intro 3955
dne 3956
intro 3957
intro 3958
gen 3959
gen 3960
gen 3961
gen 3962
mp 716 3655 3963
intro 3964
= 3432 3656
imp 3966 86
all 3967
imp 3968 86
imp 3969 86
all 3970
imp 3971 86
= 3602 3664
imp 3973 86
all 3974
imp 3975 86
imp 3976 86
all 3977
imp 3978 86
+ 915 985
= 3980 3673
imp 3981 86
all 3982
imp 3983 86
imp 3984 86
all 3985
imp 3986 86
+ 984 1043
+ 369 1046
= 3988 3989
imp 3990 86
all 3991
imp 3992 86
imp 3993 86
all 3994
imp 3995 86
* 984 135
+ 915 3997
= 3998 3673
imp 3999 86
all 4000
imp 4001 86
spec 3994 137 1271
* 915 137
+ 369 4004
* 915 25
+ 129 4006
= 4005 4007
spec 4000 25 1271
= 3998 1
+ 369 3697
+ 4011 916
* 984 129
+ 915 4013
* 984 17
+ 4014 4015
= 4016 1
+ 302 3874
+ 4018 916
+ 369 3116
+ 4020 4015
= 4021 1
+ 2647 3874
+ 369 4015
+ 4024 3116
= 4025 1
+ 3664 3874
+ 302 985
+ 4028 3116
= 4029 1
+ 1733 129
+ 3727 4031
* 984 137
+ 302 4033
= 1 4034
= 4034 1
+ 3727 1733
+ 129 4037
* 5 984
+ 4039 1329
+ 302 4040
= 4041 1
+ 129 1733
+ 3727 4043
+ 302 1329
+ 4039 4045
+ 4039 1
= 4046 4047
spec 3841 1733 3842
refl 4044
law 4050
subst 4048 4043 4031 4049 4051
+ 302 4047
+ 4039 3839
= 4053 4054
+ 369 8
+ 369 1
+ 5 4057
= 4056 4058
all 4059
spec 34 129 1271
spec 4060 3727 4061
spec 4055 1733 4062
subst 4042 4044 4032 4052 4063
= 4034 3839
= 4033 1
* 915 42
+ 5 114
* 984 4068
= 4069 1
+ 919 3874
+ 985 3116
= 4072 1
+ 3727 3874
+ 4039 3116
= 4075 4047
* 1 984
= 988 4077
spec 63 915 1271
spec 4078 17 4079
refl 4074
law 4081
subst 4076 3874 1733 4080 4082
+ 1 3116
= 4072 4084
spec 4078 1 4079
refl 4071
law 4087
subst 4085 919 3727 4086 4088
subst 4073 4074 4037 4083 4089
* 984 8
+ 985 988
= 4091 4092
* 1042 8
+ 1043 1046
= 4094 4095
all 4096
spec 71 915 1271
spec 4097 1 4098
spec 4093 17 4099
subst 4070 4071 4037 4090 4100
= 4033 988
+ 1 114
= 115 4103
spec 15 17 1271
spec 4104 1 4105
refl 4006
law 4107
subst 4102 25 42 4106 4108
subst 4066 4067 4037 4101 4109
refl 4007
law 4111
subst 4065 4006 4037 4110 4112
subst 4036 4038 4032 4064 4113
subst 4035 4007 4032 4114 4112
+ 3727 129
+ 4116 1733
+ 4039 302
+ 4118 1329
= 4119 1
+ 4118 1
= 4121 4054
+ 1776 5
+ 4123 1
+ 1776 8
= 4124 4125
all 4126
spec 23 3727 1271
spec 4127 129 4128
spec 4122 1733 4129
subst 4120 4044 4032 4052 4130
+ 4116 3874
+ 4118 3116
= 4133 4121
refl 4132
law 4135
subst 4134 3874 1733 4080 4136
= 4029 4084
= 4028 1
+ 129 3727
spec 3841 3727 3842
= 4028 3839
refl 3664
law 4143
subst 4142 919 3727 4086 4144
subst 4139 4140 4116 4141 4145
refl 4027
law 4147
subst 4138 3664 4116 4146 4148
subst 4030 4132 4117 4137 4149
subst 4030 4117 4032 4131 4150
subst 4030 4032 4007 4115 4151
= 4025 4084
refl 4023
law 4154
subst 4153 2647 3664 1271 4155
subst 4026 4027 4007 4152 4156
+ 1733 302
+ 3736 4158
= 1 4025
+ 3736 302
+ 4161 1733
+ 1754 369
+ 4163 1329
= 4164 1
+ 302 1733
+ 3736 4166
+ 369 1329
+ 1754 4168
+ 1754 1
= 4169 4170
+ 1 369
= 4057 4172
spec 15 302 1271
spec 4173 1733 4174
refl 4167
law 4176
subst 4171 4166 4158 4175 4177
+ 4163 1
+ 1754 4057
= 4179 4180
+ 1349 5
+ 4182 1
+ 1349 8
= 4183 4184
all 4185
spec 23 3736 1271
spec 4186 302 4187
spec 4181 1733 4188
subst 4165 4167 4159 4178 4189
+ 4161 3874
+ 4163 3116
= 4192 4179
refl 4191
law 4194
subst 4193 3874 1733 4080 4195
= 4024 1
+ 302 3736
spec 4173 3736 4174
= 4024 4057
spec 4078 5 4079
refl 2647
law 4202
subst 4200 916 3736 4201 4203
subst 4197 4198 4161 4199 4204
subst 4153 2647 4161 4205 4155
subst 4026 4191 4162 4196 4206
subst 4026 4162 4159 4190 4207
subst 4160 4023 4159 4208 4155
+ 4158 3736
+ 1329 369
+ 4211 1754
= 4212 1
+ 1733 4161
+ 1329 4170
+ 1329 1
+ 1754 4216
= 4215 4217
+ 1105 8
+ 1105 1
+ 5 4220
= 4219 4221
all 4222
spec 34 1733 1271
spec 4223 3736 4224
spec 4218 302 4225
+ 1733 4198
+ 369 1754
+ 1329 4228
= 4229 4216
refl 4227
law 4231
subst 4230 4198 4161 4199 4232
+ 4211 1
+ 1329 4057
= 4234 4235
+ 1105 5
+ 4237 1
= 4238 4219
all 4239
spec 23 1733 1271
spec 4240 302 4241
spec 4236 3736 4242
subst 4213 4227 4214 4233 4243
subst 4213 4214 4159 4226 4244
+ 4158 916
+ 4211 4015
= 4247 4234
refl 4246
law 4249
subst 4248 916 3736 4201 4250
+ 1 4015
= 4021 4252
= 4020 1
= 4020 4057
refl 4018
law 4256
subst 4255 3874 1733 4080 4257
subst 4254 4166 4158 4175 4258
refl 4019
law 4260
subst 4253 4018 4158 4259 4261
subst 4022 4246 4210 4251 4262
subst 4022 4210 4159 4245 4263
subst 4022 4159 4023 4209 4264
subst 4022 4023 4007 4157 4265
= 4016 4252
refl 4012
law 4268
subst 4267 4011 4018 1271 4269
subst 4017 4019 4007 4266 4270
+ 1331 369
+ 3736 4272
= 1 4016
+ 4272 3736
+ 1109 915
+ 4276 1754
= 4277 1
+ 3736 369
+ 1331 4279
+ 1109 4170
+ 1109 1
+ 1754 4282
= 4281 4283
* 302 1042
+ 4285 8
+ 4285 1
+ 5 4287
= 4286 4288
all 4289
spec 34 1331 1271
spec 4290 3736 4291
spec 4284 369 4292
+ 369 3736
+ 1331 4294
+ 915 1754
+ 1109 4296
= 4297 4282
+ 915 1
+ 1 915
= 4299 4300
spec 15 369 1271
spec 4301 3736 4302
refl 4295
law 4304
subst 4298 4294 4279 4303 4305
+ 4276 1
+ 1109 4299
= 4307 4308
+ 4285 5
+ 4310 1
= 4311 4286
all 4312
spec 23 1331 1271
spec 4313 369 4314
spec 4309 3736 4315
subst 4278 4295 4280 4306 4316
subst 4278 4280 4273 4293 4317
+ 4272 916
+ 4276 4015
= 4320 4307
refl 4319
law 4322
subst 4321 916 3736 4201 4323
= 4014 1
+ 369 1331
spec 4301 1331 4302
= 4014 4299
spec 4078 114 4079
refl 4011
law 4330
subst 4328 3697 1331 4329 4331
subst 4325 4326 4272 4327 4332
subst 4267 4011 4272 4333 4269
subst 4017 4319 4275 4324 4334
subst 4017 4275 4273 4318 4335
subst 4274 4012 4273 4336 4269
+ 3736 1331
+ 369 4338
+ 1754 1109
+ 915 4340
= 4341 1
+ 3736 4326
+ 915 1109
+ 1754 4344
= 4345 4170
refl 4343
law 4347
subst 4346 4326 4272 4327 4348
+ 915 4170
+ 1754 4299
= 4350 4351
+ 984 8
+ 984 1
+ 5 4354
= 4353 4355
all 4356
spec 34 369 1271
spec 4357 3736 4358
spec 4352 1331 4359
subst 4342 4343 4273 4349 4360
= 3998 4299
= 3997 1
* 915 4068
* 984 301
= 4365 1
+ 916 3697
+ 4015 4013
= 4368 1
+ 3736 3697
+ 1754 4013
= 4371 4170
refl 4370
law 4373
subst 4372 3697 1331 4329 4374
+ 1 4013
= 4368 4376
refl 4367
law 4378
subst 4377 916 3736 4201 4379
subst 4369 4370 4338 4375 4380
* 984 25
+ 4015 988
= 4382 4383
spec 4097 5 4098
spec 4384 114 4385
subst 4366 4367 4338 4381 4386
= 3997 988
spec 3716 5 3717
refl 4004
law 4390
subst 4388 137 4068 4389 4391
subst 4363 4364 4338 4387 4392
refl 4005
law 4394
subst 4362 4004 4338 4393 4395
subst 4010 4339 4273 4361 4396
subst 4010 4273 4012 4337 4397
subst 4010 4012 4007 4271 4398
mp 4008 4009 4399
intro 4400
mp 4002 4003 4401
intro 4402
mp 3996 1271 4403
intro 4404
gen 4405
mp 3667 1271 4406
intro 4407
dne 4408
mp 3987 1271 4409
intro 4410
gen 4411
mp 3670 1271 4412
intro 4413
dne 4414
mp 3979 1271 4415
intro 4416
gen 4417
mp 319 1271 4418
intro 4419
dne 4420
mp 3972 1271 4421
intro 4422
gen 4423
mp 322 1271 4424
intro 4425
dne 4426
intro 4427
intro 4428
gen 4429
gen 4430
gen 4431
gen 4432
mp 706 3965 4433
intro 4434
mp 668 1271 1271
intro 4436
intro 4437
mp 670 1271 4438
intro 4439
dne 4440
mp 567 1271 1271
intro 4442
intro 4443
mp 667 4441 4444
intro 4445
dne 4446
mp 567 1271 4447
mp 670 1271 3483
intro 4449
dne 4450
mp 658 1271 4451
imp 720 940
all 4453
imp 4454 86
imp 935 4455
imp 4456 86
imp 4457 86
imp 3499 4458
mp 4457 1271 1271
intro 4460
intro 4461
mp 4459 1271 4462
intro 4463
dne 4464
mp 4454 1271 1271
intro 4466
intro 4467
mp 4456 4465 4468
intro 4469
dne 4470
spec 4453 1 4471
mp 662 4472 1271
mp 658 4473 1271
intro 4474
intro 4475
gen 4476
mp 674 4452 4477
intro 4478
mp 677 4448 4479
intro 4480
intro 4481
gen 4482
gen 4483
gen 4484
mp 684 4435 4485
intro 4486
+ 17 51
+ 4488 1
+ 5 51
= 4489 4490
imp 4491 86
all 4492
imp 4493 86
+ 129 5
+ 4495 1
= 4496 18
imp 4497 86
all 4498
imp 4499 86
= 130 17
imp 4501 86
all 4502
imp 4503 86
imp 4500 4504
all 4505
spec 168 5 1271
spec 4506 1 4507
spec 166 51 4508
= 171 4490
imp 4510 86
all 4511
imp 4512 86
= 4489 170
imp 4514 86
all 4515
imp 4516 86
+ 114 51
+ 4518 1
= 4519 459
imp 4520 86
all 4521
imp 4522 86
= 4519 5
imp 4524 86
all 4525
imp 4526 86
imp 2404 4527
imp 4523 4528
+ 1 51
+ 129 51
+ 4531 1
= 4532 17
imp 4533 86
all 4534
imp 4535 86
= 4532 5
imp 4537 86
all 4538
imp 4539 86
imp 110 4540
imp 4536 4541
all 4542
spec 127 4490 1271
spec 4543 6 4544
spec 4529 4530 4545
= 4490 6
= 4488 1
imp 4548 4527
spec 112 4490 1271
spec 4549 6 4550
+ 51 5
= 1 170
= 170 1
spec 2905 51 2906
= 1 4488
+ 5 0
s 4557
+ 17 0
s 4559
= 4560 195
add0 5
law 4562
refl 4558
law 4564
subst 4561 4557 5 4563 4565
addS 5 0
law 4567
subst 4548 4558 6 4566 4568
refl 4490
law 4570
subst 4556 4490 6 4569 4571
subst 4554 4490 4552 4555 4572
refl 6
law 4574
subst 4553 6 4552 4573 4575
subst 4548 4552 6 4576 4555
mp 4547 4551 4577
mp 4517 4546 4578
= 7 4490
imp 4580 86
all 4581
imp 4582 86
= 460 170
imp 4584 86
all 4585
imp 4586 86
imp 188 2404
imp 4587 4588
= 438 17
imp 4590 86
all 4591
imp 4592 86
= 438 5
imp 4594 86
all 4595
imp 4596 86
imp 110 4597
imp 4593 4598
all 4599
spec 127 6 1271
spec 4600 195 4601
spec 4589 4530 4602
mp 175 4603 1271
= 195 4530
= 6 1
imp 4606 188
spec 112 195 1271
spec 4607 4530 4608
= 1 4490
spec 15 1 1271
spec 14 51 4611
refl 4530
law 4613
subst 4610 4530 423 4612 4614
= 4490 1
+ 1 0
s 4617
= 4558 195
add0 1
law 4620
refl 4618
law 4622
subst 4619 4617 1 4621 4623
addS 1 0
law 4625
subst 4616 4618 195 4624 4626
subst 4610 4530 195 4627 4614
subst 4606 4530 423 4612 4628
subst 4606 423 4530 4615 4629
mp 4605 4609 4630
mp 4583 4604 4631
mp 4513 4579 4632
mp 4494 4509 4633
intro 4634
gen 4635
gen 4636
mp 654 4487 4637
intro 4638
imp 623 86
all 4640
imp 4641 86
imp 2844 86
all 4643
imp 4644 86
spec 4643 1 1271
imp 507 2844
imp 479 2869
all 4648
imp 952 2885
all 4650
all 4651
spec 627 114 1271
spec 4652 17 4653
spec 4649 5 4654
spec 4647 1 4655
mp 542 4656 1271
mp 623 4646 4657
intro 4658
mp 4645 1271 4659
intro 4660
gen 4661
mp 602 1271 4662
intro 4663
dne 4664
mp 4642 1271 4665
intro 4666
gen 4667
mp 605 3258 4668
intro 4669
dne 4670
mp 649 1271 4671
intro 4672
= 5 5
imp 193 4674
+ 56 17
= 4676 17
imp 4677 86
all 4678
imp 4679 86
imp 4680 86
imp 188 4681
imp 4682 86
imp 427 4683
imp 4684 86
imp 4675 4685
imp 4686 86
spec 647 5 1271
intro 2062
mp 4675 1271 4689
mp 4684 4690 3324
intro 4691
mp 4687 4688 4692
intro 4693
mp 649 1271 4694
intro 4695
mp 194 4673 4696
intro 4697
dne 4698
gen 4699
gen 4700
mp 651 4639 4701
intro 4702
spec 1607 17 1608
= 423 170
imp 4705 86
all 4706
imp 4707 86
imp 188 427
imp 4708 4709
imp 110 427
imp 634 4711
all 4712
spec 127 51 1271
spec 4713 195 4714
spec 4710 17 4715
imp 104 581
spec 177 0 1271
spec 4717 1 4718
mp 104 4719 3252
mp 581 4716 4720
mp 541 1271 2438
intro 4722
dne 4723
mp 537 4721 4724
mp 498 4704 4725
refl 17
law 4727
subst 610 17 0 1271 4728
mp 2417 4726 4729
intro 4730
dne 4731
intro 4732
mp 611 1271 4733
mp 537 1271 4724
spec 614 5 1271
mp 541 1271 2963
intro 4737
dne 4738
mp 539 4736 4739
intro 4740
mp 616 4735 4741
intro 4742
intro 4743
mp 620 4734 4744
intro 4745
intro 4746
gen 4747
gen 4748
gen 4749
gen 4750
mp 628 4703 4751
intro 4752
spec 428 1 1271
mp 427 4754 1271
imp 523 86
all 4756
imp 4757 86
imp 2760 86
all 4759
imp 4760 86
subst 629 5 195 1271 2062
= 7 170
imp 4763 86
all 4764
imp 4765 86
* 170 1
+ 4767 5
= 4768 129
imp 4769 86
all 4770
imp 4771 86
imp 4772 86
imp 4766 4773
imp 4774 86
imp 4775 86
all 4776
spec 599 1 1271
spec 598 17 4778
* 459 5
+ 4780 1
= 4781 302
imp 4782 86
imp 2384 4783
imp 4784 86
imp 4785 86
all 4786
imp 4787 86
imp 4788 86
all 4789
imp 4790 86
= 7 439
imp 4792 86
all 4793
imp 4794 86
+ 444 1
= 4796 369
imp 4797 86
imp 4795 4798
imp 4799 86
imp 4800 86
all 4801
imp 4802 86
imp 4803 86
all 4804
imp 4805 86
spec 4804 1 1271
= 171 459
imp 4808 86
all 4809
imp 4810 86
imp 4811 4770
imp 4812 86
spec 4786 5 1271
mp 4811 1271 1271
mp 4769 4815 1271
intro 4816
mp 4813 4814 4817
intro 4818
mp 4788 4807 4819
intro 4820
mp 4806 1271 4821
intro 4822
gen 4823
mp 4771 1271 4824
intro 4825
dne 4826
intro 4827
mp 4772 1271 1271
intro 4829
intro 4830
mp 4774 1271 4831
intro 4832
dne 4833
mp 4772 4828 4834
intro 4835
mp 4766 1271 1271
intro 4837
intro 4838
mp 4774 1271 4839
intro 4840
dne 4841
mp 4766 4836 4842
intro 4843
mp 4775 4844 1271
mp 4791 1271 4845
intro 4846
gen 4847
mp 4777 4779 4848
intro 4849
dne 4850
subst 4761 195 5 4762 4851
mp 4758 1271 4852
intro 4853
gen 4854
mp 198 4755 4855
intro 4856
dne 4857
intro 4858
gen 4859
gen 4860
mp 609 4753 4861
intro 4862
= 588 170
imp 4864 86
all 4865
imp 4866 86
imp 4867 86
imp 586 4868
imp 4869 86
imp 4870 86
all 4871
imp 4872 86
imp 598 4873
all 4874
= 4768 0
imp 4876 86
all 4877
imp 4878 86
imp 4879 86
imp 4766 4880
imp 4881 86
imp 4882 86
all 4883
imp 4884 86
ind 598
+ 55 0
= 4887 0
imp 4888 86
all 4889
imp 4890 86
imp 4891 86
imp 581 4892
imp 4893 86
spec 4883 0 1271
spec 581 1 1271
mp 581 1271 4896
* 195 0
+ 4898 0
= 4899 0
spec 4889 0 1271
* 6 0
+ 4902 0
= 4903 1
mul0 195
law 4905
add0 4898
law 4907
subst 4904 4898 0 4906 4908
mp 4900 4901 4909
intro 4910
mp 4891 4897 4911
intro 4912
mp 4894 4895 4913
intro 4914
mp 4885 4886 4915
+ 447 5
= 4917 459
imp 4918 86
all 4919
imp 4920 86
imp 4921 86
imp 2384 4922
imp 4923 86
imp 4924 86
all 4925
imp 4926 86
mp 592 1271 1271
intro 4928
intro 4929
mp 594 1271 4930
intro 4931
dne 4932
* 439 1
+ 4934 5
= 4935 437
imp 4936 86
all 4937
imp 4938 86
imp 4939 86
imp 4795 4940
imp 4941 86
imp 4942 86
all 4943
imp 4944 86
= 6 459
imp 4946 86
s 170
+ 4948 1
= 4949 437
imp 4950 86
all 4951
imp 4952 86
+ 447 170
= 4954 459
imp 4955 86
all 4956
imp 4957 86
imp 4958 86
imp 4953 4959
imp 4960 86
spec 4943 6 1271
= 171 437
imp 4963 86
all 4964
imp 4965 86
imp 4554 86
s 459
+ 4968 1
= 4969 5
imp 4970 86
all 4971
imp 4972 86
imp 4967 4973
imp 2404 4974
spec 212 6 1271
spec 4975 459 4976
mp 4966 4977 1271
mp 4947 4978 1271
mp 4953 1271 4979
+ 587 6
= 4981 170
spec 4956 1 1271
+ 444 170
= 4984 1
s 588
+ 444 17
s 4987
= 4988 195
refl 4986
law 4990
subst 4989 588 17 1271 4991
addS 587 5
law 4993
subst 4985 4986 170 4992 4994
mp 4982 4983 4995
intro 4996
mp 4958 4980 4997
intro 4998
mp 4961 4962 4999
intro 5000
mp 4945 1271 5001
intro 5002
= 423 437
imp 5004 86
all 5005
imp 5006 86
+ 447 0
= 5008 459
imp 5009 86
all 5010
imp 5011 86
imp 5012 86
imp 5007 5013
imp 5014 86
spec 4943 0 1271
spec 581 114 1271
mp 5007 1271 5017
* 459 195
+ 5019 0
= 5020 170
spec 5010 195 1271
* 437 6
+ 5023 0
= 5024 1
+ 587 459
+ 444 437
= 5027 1
+ 61 1
+ 61 170
= 5029 5030
= 1 437
subst 4553 6 459 1271 4575
refl 459
law 5034
subst 5032 459 6 5033 5035
+ 55 6
refl 5037
law 5038
subst 5031 6 459 5036 5039
subst 5028 4981 170 4995 5040
mulS 459 1
law 5042
add0 5019
law 5044
subst 5025 5019 5026 5043 5045
subst 5025 5026 170 5041 5046
mp 5021 5022 5047
intro 5048
mp 5012 5018 5049
intro 5050
mp 5015 5016 5051
intro 5052
mp 4945 1271 5053
intro 5054
mp 4947 5003 5055
intro 5056
dne 5057
mp 4945 1271 5058
intro 5059
gen 5060
mp 591 4933 5061
intro 5062
dne 5063
intro 5064
mp 586 1271 1271
intro 5066
intro 5067
mp 594 1271 5068
intro 5069
dne 5070
mp 586 5065 5071
mp 4927 1271 5072
intro 5073
gen 5074
mp 597 1271 5075
intro 5076
dne 5077
intro 5078
gen 5079
mp 4875 4916 5080
gen 5081
mp 600 4863 5082
intro 5083
gen 4720
mp 582 5084 5085
intro 5086
mp 94 1271 2069
spec 89 1 1271
mp 89 1271 5089
intro 1271
intro 5091
gen 5092
mp 570 5090 5093
intro 5094
mp 573 5088 5095
intro 5096
gen 5097
mp 577 5087 5098
intro 5099
= 150 17
= 148 1
= 148 235
= 475 114
imp 5104 86
imp 474 5105
imp 5106 86
imp 5107 86
all 5108
imp 5109 86
imp 785 5110
imp 5111 86
imp 1640 5112
imp 5113 86
= 149 114
imp 5115 86
imp 474 5116
imp 5117 86
imp 5118 86
all 5119
imp 5120 86
imp 785 5121
imp 5122 86
imp 2820 5123
imp 5124 86
imp 1464 404
* 302 114
+ 5127 1
= 5128 129
imp 5129 86
imp 1469 5130
imp 5131 86
imp 5132 86
all 5133
imp 5134 86
imp 885 5135
imp 5136 86
imp 5126 5137
imp 5138 86
= 1659 129
imp 5140 86
imp 1469 5141
imp 5142 86
imp 5143 86
all 5144
imp 5145 86
imp 885 5146
imp 5147 86
imp 1658 5148
imp 5149 86
imp 5150 481
imp 5139 5151
imp 2004 493
+ 1975 1
= 5154 302
imp 5155 86
imp 3073 5156
imp 5157 86
imp 5158 86
all 5159
imp 5160 86
imp 913 5161
imp 5162 86
imp 5153 5163
imp 5164 86
imp 2004 193
= 3074 302
imp 5167 86
imp 3073 5168
imp 5169 86
imp 5170 86
all 5171
imp 5172 86
imp 913 5173
imp 5174 86
imp 5166 5175
imp 5176 86
imp 5177 106
imp 5165 5178
all 5179
= 503 369
imp 5181 86
imp 502 5182
imp 5183 86
imp 5184 86
all 5185
imp 5186 86
imp 498 5187
imp 5188 86
imp 494 5189
imp 5190 86
= 516 369
imp 5192 86
imp 502 5193
imp 5194 86
imp 5195 86
all 5196
imp 5197 86
imp 498 5198
imp 5199 86
imp 515 5200
imp 5201 86
imp 5202 106
imp 5191 5203
all 5204
all 5205
spec 532 17 1271
spec 5206 114 5207
spec 5180 5 5208
spec 5152 1 5209
mp 5125 5210 1271
+ 262 0
= 5212 17
imp 5213 86
imp 785 5214
imp 5215 86
= 1471 129
imp 5217 86
imp 1469 5218
imp 5219 86
imp 5220 86
all 5221
imp 5222 86
imp 885 5223
imp 5224 86
imp 1465 5225
imp 5226 86
imp 5107 5227
imp 5143 5165
all 5229
imp 2757 5191
all 5231
all 5232
spec 546 17 1271
spec 5233 114 5234
spec 5230 1 5235
spec 5228 0 5236
= 0 114
imp 5238 86
= 2 129
imp 5240 86
all 5241
imp 5242 86
spec 2424 114 2425
spec 104 114 1271
mp 5243 5244 5245
subst 193 0 114 1271 2430
mp 779 1271 5247
intro 5248
mp 5239 5246 5249
mp 785 1271 5250
+ 233 0
= 5252 1
subst 2013 262 1688 1803 2015
+ 1688 0
add0 1688
law 5256
= 5252 4617
refl 5212
law 5259
subst 5258 262 1688 1803 5260
subst 5253 5255 1688 5257 5261
subst 5253 1688 262 5254 5262
subst 5253 262 17 1271 5263
mp 5213 5251 5264
intro 5265
mp 5216 5237 5266
mp 5114 5211 5267
refl 150
law 5269
subst 5103 5 1 5268 5270
subst 5102 262 17 1271 5271
mp 5101 1271 5272
intro 5273
* 0 17
= 5275 1
= 2981 1
= 2981 61
refl 114
law 5279
subst 2714 114 0 1271 5280
refl 48
law 5282
subst 5278 0 114 5281 5283
subst 5277 262 17 1271 5284
= 1 2981
spec 49 1 1271
subst 5286 48 0 5287 5283
subst 5276 0 48 5288 2982
subst 5276 48 17 5285 5289
= 148 1686
subst 5291 114 0 1271 5270
subst 5102 2981 17 5290 5292
mp 5101 1271 5293
intro 5294
mp 1584 5274 5295
intro 5296
dne 5297
mp 5101 1271 5298
intro 5299
gen 5300
mp 265 1271 5301
intro 5302
dne 5303
intro 5304
intro 5305
gen 5306
gen 5307
gen 5308
mp 563 5100 5309
intro 5310
mp 494 1271 4733
spec 508 1 1271
mp 542 5313 1271
intro 5314
intro 5315
mp 511 5312 5316
intro 5317
intro 5318
gen 5319
gen 5320
gen 5321
gen 5322
mp 547 5311 5323
intro 5324
mp 498 3009 2434
mp 2828 1271 1271
intro 5327
intro 5328
mp 2830 1271 5329
intro 5330
dne 5331
mp 785 5332 5250
= 114 17
imp 5334 189
= 5128 369
imp 5336 86
imp 1469 5337
imp 5338 86
= 129 114
imp 5340 482
imp 5341 86
imp 5339 5342
imp 3050 5343
spec 3085 17 3153
spec 5344 1 5345
mp 3041 5346 1271
mp 2824 5347 1271
mp 5334 1271 1271
intro 5349
intro 5350
mp 5335 5348 5351
intro 5352
dne 5353
intro 5354
mp 2821 1271 1271
intro 5356
intro 5357
mp 2823 1271 5358
intro 5359
dne 5360
mp 2821 5355 5361
intro 5362
mp 474 1271 1271
intro 5364
intro 5365
mp 2823 1271 5366
intro 5367
dne 5368
mp 474 5363 5369
intro 5370
mp 2824 5371 1271
mp 5334 1271 5372
intro 5373
gen 5374
mp 2826 5333 5375
intro 5376
dne 5377
intro 5378
mp 504 5379 3211
intro 5380
mp 502 5381 3219
intro 5382
mp 507 5383 1271
mp 37 1271 5384
intro 5385
gen 5386
mp 509 5326 5387
intro 5388
dne 5389
mp 106 1271 5390
intro 5391
mp 515 1271 1271
intro 5393
intro 5394
mp 526 1271 5395
intro 5396
dne 5397
mp 404 5398 1271
subst 2342 1 0 5399 3319
mp 494 1271 1271
intro 5401
intro 5402
mp 513 1271 5403
intro 5404
dne 5405
mp 404 5406 1271
subst 481 0 1 5400 5407
mp 106 1271 5408
intro 5409
mp 405 5392 5410
intro 5411
dne 5412
intro 5413
intro 5414
gen 5415
gen 5416
gen 5417
gen 5418
mp 533 5325 5419
intro 5420
= 302 195
imp 5422 86
all 5423
spec 428 129 1271
= 423 459
imp 5426 86
all 5427
imp 5428 86
imp 4597 427
imp 5007 5430
spec 4713 170 4714
spec 5431 129 5432
spec 4717 17 4718
mp 2422 5434 2427
mp 5429 5433 5435
intro 3166
intro 5437
mp 469 1271 5438
intro 5439
dne 5440
mp 464 5436 5441
mp 885 5425 5442
= 129 17
imp 480 86
imp 5444 5445
imp 5446 86
= 438 6
imp 5448 86
all 5449
imp 5450 86
* 195 129
+ 5452 114
= 5453 369
imp 5454 86
imp 5451 5455
imp 5456 86
* 195 17
+ 5458 5
= 5459 369
imp 5460 86
imp 175 5461
imp 5462 86
= 115 302
imp 5464 86
all 5465
imp 5466 86
= 3839 114
imp 5468 86
all 5469
imp 5470 86
= 4057 5
imp 5472 86
all 5473
imp 5474 86
= 8 369
imp 5476 86
all 5477
imp 5478 86
= 302 1
imp 5479 5480
imp 5475 5481
spec 216 129 1271
spec 5482 17 5483
* 6 114
+ 5485 17
= 5486 915
+ 55 129
= 5488 915
imp 5489 2367
imp 5487 5490
imp 4587 5491
= 438 459
imp 5493 86
all 5494
imp 5495 86
* 170 5
+ 5497 114
= 5498 984
+ 4767 302
= 5500 984
imp 5501 206
imp 5499 5502
imp 5496 5503
all 5504
+ 439 1
= 5506 437
imp 5507 86
all 5508
imp 5509 86
+ 4780 129
= 5511 1042
+ 587 17
= 5513 1042
imp 5514 206
imp 5512 5515
imp 5510 5516
all 5517
all 5518
= 445 1106
= 448 1106
imp 5521 206
imp 5520 5522
imp 443 5523
all 5524
all 5525
all 5526
= 445 1166
= 448 1166
imp 5529 206
imp 5528 5530
imp 443 5531
all 5532
all 5533
all 5534
all 5535
spec 457 369 1271
spec 5536 1 5537
spec 5527 5 5538
spec 5519 114 5539
spec 5505 17 5540
spec 5492 129 5541
mp 175 5542 1271
mp 5460 5543 1271
mp 5454 5544 1271
mp 5471 5484 5545
= 5506 170
imp 5547 86
all 5548
imp 5549 86
* 6 302
+ 5551 129
= 5552 915
+ 55 17
= 5554 915
imp 5555 5479
imp 5553 5556
imp 5550 5557
s 369
+ 5559 1
= 5560 459
imp 5561 86
all 5562
imp 5563 86
+ 5497 302
= 5565 984
+ 4767 114
= 5567 984
imp 5568 206
imp 5566 5569
imp 5564 5570
all 5571
s 915
+ 5573 1
= 5574 437
imp 5575 86
all 5576
imp 5577 86
+ 4780 369
= 5579 1042
imp 5580 5515
imp 5578 5581
all 5582
all 5583
spec 5527 114 5538
spec 5584 5 5585
spec 5572 129 5586
spec 5558 17 5587
mp 5451 5588 1271
mp 5454 5589 1271
mp 5460 5590 1271
mp 5467 5546 5591
mp 5444 1271 5592
+ 5452 5
= 5453 5594
= 3715 42
imp 5596 5444
= 3840 13
imp 5598 3079
all 5599
spec 46 114 1271
spec 5600 5 5601
spec 5597 5452 5602
= 5552 1
= 915 1
= 5486 5554
subst 1611 129 17 5592 1626
refl 5459
law 5608
subst 5606 17 129 5607 5609
= 1 5486
subst 5611 5459 369 1271 5609
subst 5605 5459 5594 5610 5612
subst 5604 369 5594 5613 1271
mp 5595 5603 5614
mp 480 5593 5615
intro 5616
intro 5617
mp 5460 1271 1271
intro 5619
intro 5620
mp 5462 1271 5621
intro 5622
dne 5623
mp 5460 5618 5624
intro 5625
mp 175 1271 1271
intro 5627
intro 5628
mp 5462 1271 5629
intro 5630
dne 5631
mp 175 5626 5632
intro 5633
+ 1688 17
= 5635 915
imp 5636 86
imp 2404 5637
imp 5638 86
subst 5639 302 195 1271 1271
mp 5463 5634 5640
intro 5641
mp 5454 1271 1271
intro 5643
intro 5644
mp 5456 1271 5645
intro 5646
dne 5647
mp 5454 5642 5648
intro 5649
mp 5451 1271 1271
intro 5651
intro 5652
mp 5456 1271 5653
intro 5654
dne 5655
mp 5451 5650 5656
intro 5657
= 5506 5
imp 5659 86
all 5660
imp 5661 86
+ 1795 129
= 5663 915
imp 5664 86
imp 5662 5665
imp 5666 86
subst 5667 302 195 1271 1271
mp 5457 5658 5668
mp 5447 1271 5669
intro 5670
gen 5671
mp 5424 5443 5672
intro 5673
dne 5674
intro 5675
intro 5676
gen 5677
gen 5678
gen 5679
gen 5680
gen 5681
gen 5682
mp 492 5421 5683
intro 5684
* 439 17
+ 5686 129
s 5687
+ 5688 1
= 5689 5687
imp 5690 86
all 5691
imp 5692 86
spec 183 445 1271
* 439 5
+ 5695 114
+ 5696 1
= 5697 5687
imp 5698 86
all 5699
imp 5700 86
= 5689 5696
imp 5702 86
all 5703
imp 5704 86
* 5559 114
+ 5706 302
s 5707
+ 5708 1
* 5559 17
+ 5710 129
= 5709 5711
imp 5712 86
all 5713
imp 5714 86
+ 5711 1
= 5716 5
imp 5717 86
all 5718
imp 5719 86
= 5709 5
imp 5721 86
all 5722
imp 5723 86
imp 5720 5724
imp 5715 5725
* 5573 129
+ 5727 369
s 5728
+ 5729 1
= 5730 17
imp 5731 86
all 5732
imp 5733 86
= 5730 5
imp 5735 86
all 5736
imp 5737 86
imp 110 5738
imp 5734 5739
all 5740
s 445
spec 127 5742 1271
spec 5741 448 5743
spec 5726 445 5744
+ 5686 439
+ 5746 1
= 5747 5696
imp 5748 86
all 5749
imp 5750 86
= 5689 5746
imp 5752 86
all 5753
imp 5754 86
+ 5706 5559
= 5709 5756
imp 5757 86
all 5758
imp 5759 86
+ 5756 1
= 5761 5
imp 5762 86
all 5763
imp 5764 86
imp 5765 5724
imp 5760 5766
spec 5741 5027 5743
spec 5767 448 5768
+ 5686 437
+ 5770 1
= 5771 5746
imp 5772 86
all 5773
imp 5774 86
= 5689 5770
imp 5776 86
all 5777
imp 5778 86
+ 5706 439
= 5709 5780
imp 5781 86
all 5782
imp 5783 86
+ 5780 1
= 5785 5
imp 5786 86
all 5787
imp 5788 86
imp 5789 5724
imp 5784 5790
+ 444 459
spec 5741 5792 5743
spec 5791 5027 5793
= 5742 5792
= 5688 1
imp 5796 5724
spec 112 5742 1271
spec 5797 5792 5798
= 1 5770
addS 444 114
law 5801
refl 5792
law 5803
subst 5800 5792 5742 5802 5804
mp 5795 5799 5805
mp 5779 5794 5806
+ 5686 1
= 5808 5686
imp 5809 86
all 5810
imp 5811 86
+ 5706 1
= 5813 5706
imp 5814 86
all 5815
imp 5816 86
+ 5706 5
= 5785 5818
imp 5819 86
all 5820
imp 5821 86
imp 5662 5822
imp 5817 5823
+ 5727 1
= 5825 5727
imp 5826 86
all 5827
imp 5828 86
+ 5727 17
+ 5830 1
+ 5727 5
= 5831 5832
imp 5833 86
all 5834
imp 5835 86
imp 110 5836
imp 5829 5837
all 5838
s 984
* 5840 302
+ 5841 1
= 5842 114
imp 5843 86
all 5844
imp 5845 86
+ 5841 17
+ 5847 1
= 5848 137
imp 5849 86
all 5850
imp 5851 86
imp 110 5852
imp 5846 5853
all 5854
all 5855
spec 146 444 1271
spec 5856 444 5857
spec 5839 459 5858
spec 5824 437 5859
spec 99 444 1271
mp 5812 5860 5861
mp 443 5862 1271
mp 5775 5807 5863
mp 5755 5769 5864
+ 5695 1
= 5866 5696
imp 5867 86
all 5868
imp 5869 86
= 5747 5695
imp 5871 86
all 5872
imp 5873 86
= 5761 5710
imp 5875 86
all 5876
imp 5877 86
+ 5710 1
= 5879 5
imp 5880 86
all 5881
imp 5882 86
imp 5883 5765
imp 5878 5884
+ 5727 5573
+ 5886 1
= 5887 17
imp 5888 86
all 5889
imp 5890 86
= 5887 5
imp 5892 86
all 5893
imp 5894 86
imp 110 5895
imp 5891 5896
all 5897
spec 127 5027 1271
spec 5898 447 5899
spec 5885 448 5900
* 439 170
+ 5902 1
= 5903 5695
imp 5904 86
all 5905
imp 5906 86
= 5747 5902
imp 5908 86
all 5909
imp 5910 86
* 5559 459
= 5761 5912
imp 5913 86
all 5914
imp 5915 86
+ 5912 1
= 5917 5
imp 5918 86
all 5919
imp 5920 86
imp 5921 5765
imp 5916 5922
spec 5898 5023 5899
spec 5923 447 5924
= 5027 5023
= 5746 1
imp 5927 5765
spec 112 5027 1271
spec 5928 5023 5929
= 1 5902
mulS 437 5
law 5932
refl 5023
law 5934
subst 5931 5023 5027 5933 5935
mp 5926 5930 5936
mp 5911 5925 5937
= 5506 439
imp 5939 86
all 5940
imp 5941 86
= 5560 5559
imp 5943 86
all 5944
imp 5945 86
* 5559 5
= 5917 5947
imp 5948 86
all 5949
imp 5950 86
imp 2404 5951
imp 5946 5952
= 5574 5573
imp 5954 86
all 5955
imp 5956 86
* 5573 17
+ 5958 1
* 5573 5
= 5959 5960
imp 5961 86
all 5962
imp 5963 86
imp 110 5964
imp 5957 5965
all 5966
+ 5840 1
= 5968 114
imp 5969 86
all 5970
imp 5971 86
* 5840 17
+ 5973 1
= 5974 150
imp 5975 86
all 5976
imp 5977 86
imp 110 5978
imp 5972 5979
all 5980
all 5981
spec 159 437 1271
spec 5982 437 5983
spec 5967 6 5984
spec 5953 1 5985
spec 99 437 1271
mp 5942 5986 5987
mp 188 5988 1271
mp 5907 5938 5989
mp 5874 5901 5990
= 448 448
spec 5868 17 1271
refl 448
law 5994
mp 5992 5993 5995
intro 5996
mp 5870 5991 5997
mp 5751 5865 5998
mp 5705 5745 5999
= 448 445
= 5696 1
imp 6002 5720
spec 112 448 1271
spec 6003 445 6004
= 1 5687
refl 445
law 6007
subst 6006 445 302 1271 6008
subst 6002 302 445 6009 1271
mp 6001 6005 6010
mp 5701 6000 6011
mp 5693 5694 6012
intro 6013
imp 206 86
spec 435 1 1271
spec 434 5 6016
mp 6015 6017 1271
mp 188 6014 6018
intro 6019
dne 6020
intro 6021
intro 6022
intro 6023
gen 6024
gen 6025
gen 6026
gen 6027
gen 6028
gen 6029
mp 458 5685 6030
intro 6031
imp 2342 86
spec 212 1 1271
spec 211 5 6034
imp 123 86
= 8 114
imp 6037 86
all 6038
imp 6039 86
imp 6036 6040
spec 208 5 1271
spec 6041 1 6042
mp 202 6043 1271
mp 206 6035 6044
imp 481 123
spec 112 5 1271
spec 6046 1 6047
subst 2342 1 5 1271 3319
mp 106 6048 6049
mp 110 1271 6050
intro 6051
mp 6033 6045 6052
intro 6053
gen 6054
gen 6055
mp 436 6032 6056
intro 6057
spec 200 1 1271
mp 194 6059 3322
intro 6060
gen 6061
mp 429 6058 6062
intro 6063
subst 5286 48 5 1271 5283
subst 481 48 0 5287 6065
mp 493 1271 6066
intro 6067
gen 6068
mp 419 1271 6069
intro 6070
dne 6071
intro 6072
gen 6073
mp 422 6064 6074
intro 6075
spec 264 1 1271
= 129 195
imp 6078 86
all 6079
spec 200 114 1271
mp 1584 6081 1271
* 150 195
= 6083 222
* 148 195
* 114 195
= 6085 6086
= 148 114
imp 6087 6088
* 5127 195
= 6090 223
= 5127 5
imp 6091 6092
all 6093
spec 231 150 1271
spec 6094 17 6095
spec 6089 1 6096
* 148 1
= 6098 262
* 148 302
= 6100 1
* 3024 17
= 6102 1
spec 1796 17 1797
subst 6103 148 864 6104 1271
* 5 372
= 1 6102
* 918 17
= 6108 1
* 129 859
= 6110 1
* 1866 129
* 864 1
* 17 235
= 6113 6114
spec 3855 114 3856
spec 6115 129 6116
= 6100 1795
spec 1793 5 1802
refl 2155
law 6120
subst 6118 150 1866 6119 6121
= 1 6100
* 129 67
= 6098 6124
spec 2131 5 2132
spec 6125 129 6126
subst 6123 2155 2146 6127 6121
subst 6111 2155 6112 6122 6128
subst 6111 6112 6106 6117 6129
* 129 1470
= 6131 235
spec 1796 5 1797
refl 2172
law 6134
subst 6132 233 1695 6133 6135
* 918 1
* 129 306
= 6137 6138
spec 2131 129 2132
spec 6139 5 6140
subst 6109 2172 2146 6136 6141
subst 6109 2146 6106 6130 6142
= 6102 1686
spec 1796 114 1797
refl 2091
law 6146
subst 6144 465 372 6145 6147
subst 6103 2143 6106 6143 6148
subst 6107 2091 6106 6149 6147
subst 6101 6112 6106 6117 6122
subst 6101 6106 2091 6150 6151
subst 6101 2091 864 6105 6152
subst 6099 129 195 1271 6153
mp 6084 6097 6154
mp 5101 1271 6155
intro 6156
gen 6157
mp 6080 6082 6158
intro 6159
dne 6160
mp 294 6077 6161
intro 6162
mp 266 1271 6163
intro 6164
gen 6165
mp 410 1271 6166
intro 6167
dne 6168
intro 6169
intro 6170
gen 6171
gen 6172
gen 6173
mp 416 6076 6174
intro 6175
imp 134 86
= 115 129
imp 6178 86
all 6179
= 3839 5
imp 6181 86
all 6182
imp 6183 86
imp 6184 86
= 8 302
imp 6186 86
all 6187
imp 6188 86
imp 6185 6189
spec 208 114 1271
spec 6190 17 6191
mp 6177 6192 1271
= 3373 2727
imp 6194 86
all 6195
imp 6196 86
imp 6197 86
all 6198
imp 6199 86
imp 6200 297
imp 297 6200
imp 6202 86
imp 6201 6203
= 130 302
+ 369 233
+ 915 235
= 6206 6207
imp 6208 86
all 6209
imp 6210 86
imp 6211 86
all 6212
imp 6213 86
imp 6214 274
imp 274 6214
imp 6216 86
imp 6215 6217
imp 6218 86
imp 6205 6219
+ 915 303
= 6221 316
imp 6222 86
all 6223
imp 6224 86
imp 6225 86
all 6226
imp 6227 86
imp 6228 357
imp 357 6228
imp 6230 86
imp 6229 6231
imp 6232 86
imp 6181 6233
all 6234
imp 3663 1919
imp 1919 3663
imp 6237 86
imp 6236 6238
imp 6239 86
imp 107 6240
all 6241
all 6242
spec 366 5 1271
spec 6243 114 6244
spec 6235 129 6245
spec 6220 1 6246
mp 6178 6247 1271
mp 6202 1271 1271
intro 6249
intro 6250
mp 6204 6248 6251
intro 6252
dne 6253
imp 1318 274
spec 6255 1 1271
+ 918 916
+ 914 919
= 6257 6258
imp 6259 86
all 6260
imp 6261 86
imp 6262 86
all 6263
imp 6264 86
imp 6265 385
imp 385 6265
imp 6267 86
imp 6266 6268
+ 869 67
= 6270 864
+ 372 1
= 6272 368
+ 987 985
+ 983 988
= 6274 6275
imp 6276 86
all 6277
imp 6278 86
imp 6279 86
all 6280
imp 6281 86
= 919 5
imp 6283 86
all 6284
imp 6285 86
imp 6282 6286
imp 6286 6282
imp 6288 86
imp 6287 6289
imp 6290 86
imp 6273 6291
+ 918 1
= 6293 5
+ 1045 1043
+ 114 1046
= 6295 6296
imp 6297 86
all 6298
imp 6299 86
imp 6300 86
all 6301
imp 6302 86
= 988 5
imp 6304 86
all 6305
imp 6306 86
imp 6303 6307
imp 6307 6303
imp 6309 86
imp 6308 6310
imp 6311 86
imp 6294 6312
all 6313
+ 129 1107
+ 114 1110
= 6315 6316
imp 6317 86
all 6318
imp 6319 86
imp 6320 86
all 6321
imp 6322 86
= 1046 5
imp 6324 86
all 6325
imp 6326 86
imp 6323 6327
imp 6327 6323
imp 6329 86
imp 6328 6330
imp 6331 86
imp 107 6332
all 6333
all 6334
spec 366 302 1271
spec 6335 869 6336
spec 6314 864 6337
spec 6292 67 6338
+ 372 150
= 6340 1
* 17 115
* 114 4495
= 6343 262
refl 6342
law 6345
subst 6344 115 129 1271 6346
+ 1686 869
= 1 6343
= 6343 1
* 17 4103
+ 5 129
* 114 6352
= 6353 1
+ 67 869
+ 150 372
+ 1 372
= 6356 6357
refl 6355
law 6359
subst 6358 67 1686 1691 6360
* 114 8
+ 150 262
= 6362 6363
* 129 8
+ 233 235
= 6365 6366
all 6367
spec 71 17 1271
spec 6368 1 6369
spec 6364 114 6370
subst 6354 6355 6348 6361 6371
spec 3716 1 3717
subst 6344 115 4103 6373 6346
subst 6350 6351 6348 6372 6374
subst 6349 6342 6348 6375 6346
+ 869 1686
= 6272 6357
spec 15 869 1271
spec 6378 1686 6379
= 6340 6272
refl 6270
law 6382
subst 6381 67 1686 1691 6383
subst 6341 6377 6348 6380 6384
subst 6341 6348 6342 6376 6385
subst 6341 6342 864 6347 6386
mp 6271 6339 6387
mp 6266 1271 1271
intro 6389
intro 6390
mp 6269 6388 6391
intro 6392
dne 6393
= 1289 6275
imp 6395 86
all 6396
imp 6397 86
imp 6398 86
all 6399
imp 6400 86
imp 1286 6401
+ 114 1043
+ 17 1046
= 6403 6404
imp 6405 86
all 6406
imp 6407 86
imp 6408 86
all 6409
imp 6410 86
+ 17 1043
= 6412 6296
imp 6413 86
all 6414
imp 6415 86
imp 6416 86
all 6417
imp 6418 86
imp 6411 6419
all 6420
spec 255 302 1271
spec 6421 864 6422
spec 6402 869 6423
mp 927 6424 1271
mp 6265 6394 6425
mp 385 6256 6426
mp 297 6254 6427
mp 6200 1271 6428
intro 6429
gen 6430
mp 6180 6193 6431
intro 6432
dne 6433
mp 3568 3569 6434
mp 396 1271 6435
intro 6436
imp 3531 297
imp 297 3531
imp 6439 86
imp 6438 6440
= 3839 129
+ 369 235
= 3541 6443
imp 6444 86
all 6445
imp 6446 86
imp 6447 86
all 6448
imp 6449 86
imp 6450 274
imp 274 6450
imp 6452 86
imp 6451 6453
imp 6454 86
imp 6442 6455
+ 984 303
= 6457 316
imp 6458 86
all 6459
imp 6460 86
imp 6461 86
all 6462
imp 6463 86
imp 6464 357
imp 357 6464
imp 6466 86
imp 6465 6467
imp 6468 86
imp 5472 6469
all 6470
spec 6243 129 6244
spec 6471 114 6472
spec 6456 1 6473
mp 131 6474 1271
mp 6439 1271 1271
intro 6476
intro 6477
mp 6441 6475 6478
intro 6479
dne 6480
imp 927 385
imp 385 927
imp 6483 86
imp 6482 6484
+ 864 67
= 6486 869
+ 368 1
= 6488 372
imp 996 6286
imp 6286 996
imp 6491 86
imp 6490 6492
imp 6493 86
imp 6489 6494
+ 914 1
= 6496 5
= 1044 6296
imp 6498 86
all 6499
imp 6500 86
imp 6501 86
all 6502
imp 6503 86
imp 6504 6307
imp 6307 6504
imp 6506 86
imp 6505 6507
imp 6508 86
imp 6497 6509
all 6510
spec 6335 864 6336
spec 6511 869 6512
spec 6495 67 6513
+ 368 150
= 6515 1
* 17 130
+ 302 5
* 114 6518
= 6519 262
refl 6517
law 6521
subst 6520 130 114 1271 6522
+ 1686 864
= 1 6519
= 6519 1
* 17 3715
+ 5 302
* 114 6528
= 6529 1
+ 67 864
+ 150 368
+ 1 368
= 6532 6533
refl 6531
law 6535
subst 6534 67 1686 1691 6536
spec 6364 129 6370
subst 6530 6531 6524 6537 6538
spec 3841 1 3842
subst 6520 130 3715 6540 6522
subst 6526 6527 6524 6539 6541
subst 6525 6517 6524 6542 6522
+ 864 1686
= 6488 6533
spec 15 864 1271
spec 6545 1686 6546
= 6515 6488
refl 6486
law 6549
subst 6548 67 1686 1691 6550
subst 6516 6544 6524 6547 6551
subst 6516 6524 6517 6543 6552
subst 6516 6517 869 6523 6553
mp 6487 6514 6554
mp 6482 1271 1271
intro 6556
intro 6557
mp 6485 6555 6558
intro 6559
dne 6560
mp 927 6561 1271
mp 385 6256 6562
mp 297 6481 6563
mp 3531 1271 6564
intro 6565
gen 6566
mp 133 1271 6567
intro 6568
dne 6569
mp 396 1271 6570
intro 6571
mp 6177 6437 6572
intro 6573
dne 6574
intro 6575
intro 6576
gen 6577
gen 6578
gen 6579
gen 6580
gen 6581
mp 403 6176 6582
intro 6583
+ 135 306
= 315 6585
imp 6586 86
all 6587
imp 6588 86
imp 6589 86
all 6590
imp 6591 86
imp 6592 357
imp 357 6592
imp 6594 86
imp 6593 6595
+ 302 17
+ 6597 373
= 3432 6598
imp 6599 86
all 6600
imp 6601 86
imp 6602 86
all 6603
imp 6604 86
imp 6605 1919
imp 1919 6605
imp 6607 86
imp 6606 6608
imp 6609 86
+ 337 919
= 3447 6611
imp 6612 86
all 6613
imp 6614 86
imp 6615 86
all 6616
imp 6617 86
imp 6618 1685
imp 1685 6618
imp 6620 86
imp 6619 6621
imp 6622 86
all 6623
spec 352 114 1271
spec 6624 17 6625
spec 6610 1 6626
mp 6593 1271 1271
intro 6628
intro 6629
mp 6596 6627 6630
intro 6631
dne 6632
= 1 137
refl 25
law 6635
subst 6634 25 5 1271 6636
subst 3440 5 25 6637 1271
mp 6592 6633 6638
intro 6639
mp 358 1271 6640
mp 6594 1271 1271
intro 6642
intro 6643
mp 6596 6627 6644
intro 6645
dne 6646
mp 357 6647 1271
subst 3440 25 5 1271 6648
intro 6649
mp 359 6641 6650
intro 6651
intro 6652
gen 6653
gen 6654
gen 6655
gen 6656
mp 367 6584 6657
intro 6658
+ 0 235
= 244 6660
imp 6661 86
all 6662
imp 6663 86
imp 6664 86
all 6665
imp 6666 86
+ 17 303
+ 0 306
= 6668 6669
imp 6670 86
all 6671
imp 6672 86
imp 6673 86
all 6674
imp 6675 86
imp 6676 357
spec 299 17 1271
spec 6677 1 6678
+ 337 233
+ 2791 235
= 6680 6681
imp 6682 86
all 6683
imp 6684 86
imp 6685 86
all 6686
imp 6687 86
+ 305 303
+ 4559 306
= 6689 6690
imp 6691 86
all 6692
imp 6693 86
imp 6694 86
all 6695
imp 6696 86
= 685 6669
imp 6698 86
all 6699
imp 6700 86
imp 6701 86
all 6702
imp 6703 86
imp 6697 6704
+ 301 370
+ 305 373
= 6706 6707
imp 6708 86
all 6709
imp 6710 86
imp 6711 86
all 6712
imp 6713 86
imp 6714 3663
all 6715
+ 301 916
+ 305 919
= 6717 6718
imp 6719 86
all 6720
imp 6721 86
imp 6722 86
all 6723
imp 6724 86
+ 129 916
= 6726 2648
imp 6727 86
all 6728
imp 6729 86
imp 6730 86
all 6731
imp 6732 86
imp 6725 6733
all 6734
all 6735
spec 327 17 1271
spec 6736 1 6737
spec 6716 0 6738
spec 6705 5 6739
+ 129 114
+ 6741 303
= 6742 686
imp 6743 86
all 6744
imp 6745 86
imp 6746 86
all 6747
imp 6748 86
= 1 4559
refl 4557
law 6751
subst 6750 4557 5 4563 6752
= 6668 2628
imp 6754 86
all 6755
imp 6756 86
imp 6757 86
all 6758
imp 6759 86
refl 8
law 6761
imp 700 6760
+ 114 370
= 6764 3433
imp 6765 86
all 6766
imp 6767 86
imp 6768 86
all 6769
imp 6770 86
= 2705 3656
imp 6772 86
all 6773
imp 6774 86
imp 6775 86
all 6776
imp 6777 86
imp 6771 6778
all 6779
spec 255 17 1271
spec 6780 5 6781
spec 6763 8 6782
mp 345 6783 1271
subst 6760 8 8 6762 6784
subst 6749 5 4557 6753 6785
mp 6688 6740 6786
mp 6667 6679 6787
intro 6788
mp 346 1271 6789
= 6680 245
imp 6791 86
all 6792
imp 6793 86
imp 6794 86
all 6795
imp 6796 86
+ 6741 306
= 6668 6798
imp 6799 86
all 6800
imp 6801 86
imp 6802 86
all 6803
imp 6804 86
imp 6749 6805
spec 6780 8 6781
spec 6806 5 6807
+ 129 0
+ 6809 306
= 6668 6810
imp 6811 86
all 6812
imp 6813 86
imp 6814 86
all 6815
imp 6816 86
imp 6704 6697
imp 3663 6714
all 6819
imp 6733 6725
all 6821
all 6822
spec 332 17 1271
spec 6823 1 6824
spec 6820 0 6825
spec 6818 5 6826
imp 357 6676
spec 335 17 1271
spec 6828 1 6829
mp 274 6830 1271
mp 6667 6827 6831
subst 6817 8 8 6762 6832
subst 6749 4557 5 4563 6833
mp 6797 6808 6834
intro 6835
mp 347 6790 6836
intro 6837
gen 6838
gen 6839
gen 6840
mp 353 6659 6841
intro 6842
= 234 6660
imp 6844 86
all 6845
imp 6846 86
imp 6847 86
all 6848
imp 6849 86
+ 17 2787
= 6851 286
imp 6852 86
all 6853
imp 6854 86
spec 6848 0 1271
+ 5 2780
= 6857 3339
spec 6853 1 1271
= 6851 1
= 150 1
+ 0 150
= 1 6862
= 6862 1
+ 0 1686
spec 3 1686 1271
= 6862 2
refl 3339
law 6868
subst 6867 67 1686 1691 6869
subst 6864 6865 1686 6866 6870
subst 6863 3339 1686 6871 6869
subst 6861 1686 3339 6872 1691
subst 1687 67 5 1271 1693
subst 481 67 3339 6873 6874
= 6851 25
refl 6857
law 6877
subst 6876 2780 0 2796 6878
subst 6860 4557 5 4563 6879
subst 6860 5 3339 6875 6880
mp 6858 6859 6881
intro 6882
mp 6855 6856 6883
intro 6884
mp 6850 1271 6885
intro 6886
gen 6887
mp 296 1271 6888
intro 6889
dne 6890
intro 6891
gen 6892
gen 6893
mp 336 6843 6894
intro 6895
+ 114 302
+ 6897 370
+ 114 129
+ 6899 373
= 6898 6900
imp 6901 86
all 6902
imp 6903 86
imp 6904 86
all 6905
imp 6906 86
+ 129 369
+ 6908 916
+ 129 302
+ 6910 919
= 6909 6911
imp 6912 86
all 6913
imp 6914 86
imp 6915 86
all 6916
imp 6917 86
+ 6897 1975
= 6919 6900
imp 6920 86
all 6921
imp 6922 86
spec 6916 5 1271
spec 6921 1 1271
= 6919 1
+ 17 315
+ 114 3701
= 6928 1
+ 17 316
+ 114 2636
= 6931 1
+ 1795 305
+ 6899 370
= 1 6934
= 6934 1
+ 305 1795
+ 6899 3849
= 6938 1
+ 1795 114
+ 17 6940
+ 3849 1
+ 114 6942
+ 3849 115
= 6943 6944
+ 129 8
+ 5 130
= 6946 6947
all 6948
spec 34 17 1271
spec 6949 1795 6950
spec 6945 114 6951
+ 114 1795
+ 17 6953
+ 129 3849
+ 114 6955
= 6956 115
spec 3716 1795 3717
refl 6954
law 6959
subst 6957 6953 6940 6958 6960
+ 6899 1
+ 114 130
= 6962 6963
= 4496 6946
all 6965
spec 23 17 1271
spec 6966 114 6967
spec 6964 1795 6968
subst 6939 6954 6941 6961 6969
subst 6939 6941 6933 6952 6970
= 6934 6962
= 373 3734
spec 63 302 1271
spec 6973 1 6974
refl 307
law 6976
subst 6972 306 1795 6975 6977
subst 6936 6937 6933 6971 6978
subst 6935 307 6933 6979 6977
= 6931 115
= 2636 130
subst 6982 306 1795 6975 3825
subst 3703 6953 6940 6958 6983
refl 6930
law 6985
subst 6981 316 6940 6984 6986
subst 6932 6941 6933 6952 6987
subst 6932 6933 307 6980 6988
= 6928 115
refl 6927
law 6991
subst 6990 315 316 1271 6992
subst 6929 6930 307 6989 6993
+ 1700 301
= 1 6928
+ 1700 129
+ 17 6997
+ 1713 1
+ 114 6999
+ 1713 115
= 7000 7001
spec 6949 1700 6950
spec 7002 129 7003
+ 129 1700
spec 3841 1700 3842
= 3701 3839
spec 6973 5 6974
refl 315
law 7009
subst 7007 303 1700 7008 7010
subst 3702 7005 6997 7006 7011
subst 6990 315 6997 7012 6992
subst 6929 6998 6995 7004 7013
subst 6996 6927 6995 7014 6992
+ 301 1700
+ 6897 1713
= 7017 1
+ 17 7005
+ 302 1713
+ 114 7020
= 7021 115
refl 7019
law 7023
subst 7022 7005 6997 7006 7024
+ 6897 1
+ 114 3839
= 7026 7027
spec 6966 129 6967
spec 7028 1700 7029
subst 7018 7019 6998 7025 7030
subst 7018 6998 6995 7004 7031
= 6919 7026
refl 304
law 7034
subst 7033 303 1700 7008 7035
subst 6926 7016 6995 7032 7036
subst 6926 6995 6927 7015 7037
subst 6926 6927 307 6994 7038
mp 308 6925 7039
intro 7040
mp 6923 6924 7041
intro 7042
mp 6918 1271 7043
intro 7044
gen 7045
mp 319 1271 7046
intro 7047
dne 7048
mp 6907 1271 7049
intro 7050
gen 7051
mp 322 1271 7052
intro 7053
dne 7054
intro 7055
gen 7056
gen 7057
gen 7058
gen 7059
mp 333 6896 7060
intro 7061
+ 302 919
= 3602 7063
imp 7064 86
all 7065
imp 7066 86
imp 7067 86
all 7068
imp 7069 86
= 3701 3594
imp 7071 86
all 7072
imp 7073 86
spec 7068 5 1271
spec 7072 1 1271
= 6927 6930
+ 1 3701
+ 1 2636
= 7078 7079
= 3701 2636
imp 7080 7081
+ 1 4011
= 7083 13
= 4011 5
imp 7084 7085
all 7086
spec 46 315 1271
spec 7087 316 7088
spec 7082 17 7089
= 1 6931
subst 7091 6930 6933 6988 6986
subst 6936 6933 6930 7092 6979
subst 6926 307 6930 7093 1271
= 1 6919
subst 7095 304 6995 7037 7035
subst 6929 6995 304 7096 7014
subst 6929 304 6930 7094 7097
mp 7077 7090 7098
mp 317 7076 7099
intro 7100
mp 7074 7075 7101
intro 7102
mp 7070 1271 7103
intro 7104
gen 7105
mp 310 1271 7106
intro 7107
dne 7108
mp 3601 1271 7109
intro 7110
gen 7111
mp 313 1271 7112
intro 7113
dne 7114
intro 7115
gen 7116
gen 7117
gen 7118
gen 7119
mp 328 7062 7120
intro 7121
+ 114 148
= 235 7123
imp 7124 86
all 7125
imp 7126 86
= 235 148
imp 7128 86
all 7129
imp 7130 86
= 306 4495
imp 7132 86
all 7133
imp 7134 86
= 306 129
imp 7136 86
all 7137
imp 7138 86
imp 7135 7139
imp 1919 7140
= 373 18
imp 7142 86
all 7143
imp 7144 86
= 373 17
imp 7146 86
all 7147
imp 7148 86
imp 7145 7149
imp 1685 7150
all 7151
spec 283 114 1271
spec 7152 17 7153
spec 7141 150 7154
= 150 150
spec 7129 5 1271
mp 7156 7157 5270
intro 7158
mp 7131 7155 7159
= 262 285
spec 7125 1 1271
= 233 1
= 1 7123
refl 285
law 7165
subst 7164 285 286 1271 7166
+ 0 233
= 1 7168
= 7168 1
+ 0 1688
spec 3 1688 1271
= 7168 2
refl 286
law 7174
subst 7173 262 1688 1803 7175
subst 7170 7171 1688 7172 7176
subst 7169 286 1688 7177 7175
subst 7163 1688 286 7178 1803
subst 7163 286 285 7167 7179
mp 7161 7162 7180
intro 7181
mp 7127 7160 7182
mp 710 1271 7183
intro 7184
gen 7185
mp 289 1271 7186
intro 7187
dne 7188
mp 266 1271 7189
intro 7190
gen 7191
mp 292 1271 7192
intro 7193
dne 7194
intro 7195
gen 7196
gen 7197
mp 300 7122 7198
intro 7199
+ 5 17
= 262 7201
imp 7202 86
all 7203
imp 7204 86
= 235 18
imp 7206 86
all 7207
imp 7208 86
imp 7209 357
imp 2208 7210
= 306 18
imp 7212 86
all 7213
imp 7214 86
imp 7215 1919
imp 1657 7216
all 7217
spec 278 17 1271
spec 7218 1 7219
spec 7211 5 7220
mp 274 7221 1271
spec 2905 1 2906
subst 357 8 13 7223 1271
mp 7205 7222 7224
intro 7225
intro 7226
gen 7227
gen 7228
gen 7229
mp 284 7200 7230
intro 7231
= 235 337
imp 7233 86
all 7234
+ 6741 1
= 7236 129
imp 7237 86
all 7238
imp 7239 86
spec 94 129 1271
subst 1685 0 17 4729 7241
intro 7242
= 115 0
imp 7244 86
all 7245
imp 7246 86
spec 260 17 1271
+ 0 129
= 6962 7249
imp 7250 86
all 7251
imp 7252 86
+ 0 5
= 4496 7254
imp 7255 86
all 7256
imp 7257 86
= 130 0
imp 7259 86
all 7260
imp 7261 86
imp 7258 7262
+ 6518 1
= 7264 18
imp 7265 86
all 7266
imp 7267 86
= 3839 17
imp 7269 86
all 7270
imp 7271 86
imp 7268 7272
all 7273
spec 168 17 1271
spec 7274 0 7275
spec 7263 114 7276
= 7236 7249
imp 7278 86
all 7279
imp 7280 86
= 6962 6741
imp 7282 86
all 7283
imp 7284 86
+ 6910 1
+ 302 129
= 7286 7287
imp 7288 86
all 7289
imp 7290 86
+ 7287 1
= 7292 5
imp 7293 86
all 7294
imp 7295 86
= 7286 5
imp 7297 86
all 7298
imp 7299 86
imp 7296 7300
imp 7291 7301
+ 0 114
+ 302 369
+ 7304 1
= 7305 17
imp 7306 86
all 7307
imp 7308 86
= 7305 5
imp 7310 86
all 7311
imp 7312 86
imp 110 7313
imp 7309 7314
all 7315
spec 127 305 1271
spec 7316 337 7317
spec 7302 7303 7318
= 305 337
= 6899 1
imp 7321 7300
spec 112 305 1271
spec 7322 337 7323
= 1 6741
spec 3716 17 3717
refl 337
law 7327
subst 7325 337 305 7326 7328
mp 7320 7324 7329
mp 7285 7319 7330
= 130 7249
imp 7332 86
all 7333
imp 7334 86
= 7292 302
imp 7336 86
all 7337
imp 7338 86
imp 6184 7296
imp 7339 7340
+ 369 302
+ 7342 1
= 7343 17
imp 7344 86
all 7345
imp 7346 86
= 7343 5
imp 7348 86
all 7349
imp 7350 86
imp 110 7351
imp 7347 7352
all 7353
spec 127 337 1271
spec 7354 114 7355
spec 7341 7303 7356
mp 7240 7357 1271
= 114 7303
= 129 1
imp 7360 6184
spec 112 114 1271
spec 7361 7303 7362
= 1 7249
spec 3 114 1271
refl 7303
law 7366
subst 7364 7303 114 7365 7367
mp 7359 7363 7368
mp 7335 7358 7369
mp 7281 7331 7370
mp 7253 7277 7371
mp 7247 7248 7372
mp 404 7243 7373
intro 7374
all 5141
imp 7376 86
= 7236 303
imp 7378 86
all 7379
imp 7380 86
= 7292 1975
imp 7382 86
all 7383
imp 7384 86
= 5154 5
imp 7386 86
all 7387
imp 7388 86
imp 7389 7296
imp 7385 7390
spec 7354 235 7355
spec 7391 114 7392
= 337 235
= 6741 1
imp 7395 7296
spec 112 337 1271
spec 7396 235 7397
= 1 303
refl 235
law 7400
subst 7399 235 337 1271 7401
mp 7394 7398 7402
mp 7381 7393 7403
all 5218
imp 7405 86
= 1659 1470
imp 7407 86
all 7408
imp 7409 86
* 369 114
= 5154 7411
imp 7412 86
all 7413
imp 7414 86
+ 7411 1
= 7416 5
imp 7417 86
all 7418
imp 7419 86
imp 7420 7389
imp 7415 7421
+ 3697 1
= 7423 17
imp 7424 86
all 7425
imp 7426 86
= 7423 5
imp 7428 86
all 7429
imp 7430 86
imp 110 7431
imp 7427 7432
all 7433
spec 127 235 1271
spec 7434 233 7435
spec 7422 114 7436
= 3839 302
imp 7438 86
all 7439
imp 7440 86
= 4057 369
imp 7442 86
all 7443
imp 7444 86
= 5154 370
imp 7446 86
all 7447
imp 7448 86
imp 110 7449
imp 7445 7450
= 4299 915
imp 7452 86
all 7453
imp 7454 86
+ 3874 1
= 7456 916
imp 7457 86
all 7458
imp 7459 86
imp 110 7460
imp 7455 7461
all 7462
= 4354 114
imp 7464 86
all 7465
imp 7466 86
+ 4015 1
= 7468 150
imp 7469 86
all 7470
imp 7471 86
imp 110 7472
imp 7467 7473
all 7474
all 7475
spec 159 129 1271
spec 7476 129 7477
spec 7463 1 7478
spec 7451 5 7479
spec 99 129 1271
mp 7441 7480 7481
mp 206 7482 6044
mp 7410 7437 7483
= 233 114
= 1470 1
imp 7486 7420
spec 112 233 1271
spec 7487 114 7488
mp 7485 7489 1271
mp 7406 7484 7490
mp 7377 7404 7491
mp 7240 7375 7492
mp 2212 1271 7493
intro 7494
= 373 129
imp 7496 86
all 7497
imp 7498 86
spec 7497 1 1271
= 2628 6741
+ 1 370
= 7502 3715
= 370 129
imp 7503 7504
+ 1 3874
= 7506 13
= 3874 5
imp 7507 7508
all 7509
spec 46 306 1271
spec 7510 114 7511
spec 7505 129 7512
= 3432 1
+ 1470 306
+ 7411 370
= 7516 1
* 302 25
* 369 137
= 7519 1
= 7519 373
refl 7518
law 7522
subst 7521 25 5 1271 7523
subst 7520 303 6741 1271 7524
= 1 7519
* 369 115
+ 7411 373
= 7527 7528
* 915 8
+ 916 919
= 7530 7531
all 7532
spec 71 302 1271
spec 7533 17 7534
spec 7529 1 7535
subst 7526 7518 7515 7536 7523
subst 7517 7518 6741 7525 7537
= 3432 7502
= 1 7411
refl 1470
law 7541
subst 7540 1470 129 1271 7542
refl 2628
law 7544
subst 7539 129 1470 7543 7545
subst 7514 7515 6741 7538 7546
mp 7501 7513 7547
mp 2209 7500 7548
intro 7549
mp 7499 1271 7550
intro 7551
gen 7552
mp 109 1271 7553
intro 7554
dne 7555
mp 2212 1271 7556
intro 7557
mp 202 7495 7558
intro 7559
dne 7560
mp 2212 1271 7561
intro 7562
gen 7563
mp 7235 1271 7564
intro 7565
dne 7566
mp 2208 1271 7567
intro 7568
gen 7569
mp 265 1271 7570
intro 7571
dne 7572
intro 7573
intro 7574
gen 7575
gen 7576
gen 7577
mp 279 7232 7578
intro 7579
spec 216 1 1271
spec 215 0 7581
mp 259 7582 1271
mp 104 7583 3252
intro 7584
gen 7585
mp 261 7580 7586
intro 7587
spec 2642 1 1271
= 236 234
spec 2630 5 1271
+ 129 1470
= 1 7592
refl 234
law 7594
subst 7593 234 236 1271 7595
mp 7590 7591 7596
intro 7597
mp 2632 7589 7598
intro 7599
mp 2644 1271 7600
intro 7601
gen 7602
mp 239 1271 7603
intro 7604
dne 7605
mp 2635 1271 7606
intro 7607
gen 7608
mp 242 1271 7609
intro 7610
dne 7611
intro 7612
gen 7613
gen 7614
gen 7615
mp 256 7588 7616
intro 7617
imp 119 86
= 223 222
imp 6180 86
= 222 6086
imp 7622 2458
imp 7621 7623
= 6086 223
imp 7625 480
imp 4504 7626
all 7627
spec 228 5 1271
spec 7628 17 7629
spec 7624 1 7630
imp 2394 86
imp 7632 2367
spec 208 17 1271
spec 7633 5 7634
mp 7619 7635 1271
mp 819 7631 7636
* 114 6
= 1 7638
refl 222
law 7640
subst 7639 222 223 1271 7641
mp 7620 7637 7642
subst 629 5 17 7643 2062
mp 37 1271 7644
intro 7645
= 6086 222
imp 7647 5334
imp 134 7648
* 129 195
= 7650 223
imp 7651 3055
imp 7272 7652
all 7653
spec 228 17 1271
spec 7654 5 7655
spec 7649 1 7656
mp 119 7657 1271
mp 224 7658 1271
mp 37 1271 7659
intro 7660
mp 7619 7646 7661
intro 7662
dne 7663
intro 7664
gen 7665
gen 7666
gen 7667
mp 232 7618 7668
intro 7669
* 1 6
= 7671 0
= 129 130
= 1 6809
refl 2791
law 7675
subst 7674 2791 114 2793 7676
subst 7673 0 1 3320 7677
subst 7360 115 17 1271 7678
intro 7679
= 5029 0
+ 2058 1
= 7682 0
imp 7683 193
spec 220 61 1271
spec 7684 1 7685
+ 2058 5
= 7687 1
* 5 170
= 1 7689
mulS 1 5
law 7691
refl 7671
law 7693
subst 7690 7671 5029 7692 7694
subst 7688 7671 0 1271 7695
mp 7681 7686 7696
mp 193 7680 7697
intro 7698
+ 7638 7671
+ 7638 0
= 7700 7701
+ 1 7689
= 7703 4617
= 7689 0
imp 7704 7705
* 17 459
+ 1 7707
= 7708 13
= 7707 5
imp 7709 7710
all 7711
spec 46 7671 1271
spec 7712 0 7713
spec 7706 7638 7714
* 129 170
+ 7716 7689
= 7717 1
* 115 6
* 4495 170
= 7720 1
* 17 6
* 114 170
= 7723 1
+ 7716 0
= 1 7725
add0 7638
law 7727
refl 7701
law 7729
subst 7726 7701 7638 7728 7730
= 1 7716
refl 7638
law 7733
subst 7732 7638 7722 1271 7734
subst 7724 7638 7701 7731 7735
* 1 170
= 7720 7737
refl 7719
law 7739
subst 7738 115 17 1271 7740
subst 7721 7722 7701 7736 7741
+ 1866 114
+ 61 7743
+ 1 7744
= 1 7720
* 4103 4552
+ 51 17
* 6352 7748
= 7749 1
+ 1 61
+ 7751 7743
+ 5 2058
+ 7753 1
+ 5 7682
= 7754 7755
spec 23 1 1271
spec 22 61 7757
spec 7756 7743 7758
* 1 4552
* 114 4552
+ 7760 7761
* 5 7748
* 129 7748
+ 7763 7764
= 7765 1
+ 7751 7761
+ 7753 7764
= 7768 7754
= 7764 1
+ 114 1866
spec 3716 1866 3717
* 114 51
+ 7773 150
* 129 51
+ 7775 148
= 7776 1
+ 114 150
+ 129 148
= 7779 130
refl 7778
law 7781
subst 7780 150 1866 6119 7782
+ 1 148
= 7776 7784
spec 53 114 1271
refl 7774
law 7787
subst 7785 7773 114 7786 7788
subst 7777 7778 7771 7783 7789
* 129 423
+ 7775 235
= 7791 7792
* 302 8
+ 303 306
= 7794 7795
all 7796
spec 71 114 1271
spec 7797 51 7798
spec 7793 5 7799
subst 7770 7774 7771 7790 7800
subst 7770 7771 7743 7772 7801
refl 7767
law 7803
subst 7769 7761 7743 7802 7804
+ 1 7764
= 7765 7806
= 7763 1
+ 52 61
* 5 51
+ 7810 2058
+ 1 2058
= 7811 7812
spec 53 1 1271
refl 7809
law 7815
subst 7813 52 1 7814 7816
* 5 423
+ 7810 56
= 7818 7819
spec 71 1 1271
spec 70 51 7821
spec 7820 5 7822
subst 7808 7809 7751 7817 7823
refl 7762
law 7825
subst 7807 7760 7751 7824 7826
subst 7766 7767 7752 7805 7827
* 6352 1
+ 56 235
= 7829 7830
spec 77 1 1271
spec 76 114 7832
spec 7831 4552 7833
subst 7750 7762 7752 7828 7834
subst 7750 7752 7745 7759 7835
* 4103 6
* 6352 170
= 7838 7829
refl 7837
law 7840
subst 7839 6 4552 4573 7841
subst 7738 115 4103 6373 7740
subst 7721 7837 7747 7842 7843
subst 7721 7747 7745 7836 7844
subst 7746 7719 7745 7845 7740
+ 7743 7751
+ 864 129
+ 7848 7753
= 7849 1
+ 61 114
+ 1 7851
+ 1866 7852
+ 2058 129
+ 5 7854
+ 864 7855
= 7856 1
+ 1866 7851
+ 1 7858
+ 864 7854
+ 5 7860
= 7861 8
+ 864 7682
+ 864 1
+ 2058 7864
= 7863 7865
+ 368 8
+ 5 6488
= 7867 7868
all 7869
spec 34 1866 1271
spec 7870 61 7871
spec 7866 114 7872
refl 7859
law 7874
subst 7862 7858 7744 7873 7875
+ 864 8
+ 5 7864
= 7877 7878
spec 7870 1 7871
spec 7879 7851 7880
subst 7857 7859 7745 7876 7881
+ 114 7751
+ 1866 7883
+ 129 7753
+ 864 7885
= 7886 7864
= 7885 1
+ 114 61
+ 1 7889
+ 129 2058
+ 5 7891
= 7892 8
spec 3716 61 3717
refl 7890
law 7895
subst 7893 7889 7851 7894 7896
+ 302 8
+ 5 3839
= 7898 7899
all 7900
spec 34 114 1271
spec 7901 1 7902
spec 6948 61 7903
subst 7888 7890 7852 7897 7904
refl 7884
law 7906
subst 7887 7883 7852 7905 7907
+ 7848 1
+ 864 130
= 7909 7910
+ 368 5
+ 7912 1
= 7913 7867
all 7914
spec 23 1866 1271
spec 7915 114 7916
spec 7911 7751 7917
subst 7850 7884 7853 7908 7918
subst 7850 7853 7745 7882 7919
+ 7743 7671
+ 7848 7689
= 7922 7909
= 7689 1
= 7689 56
subst 7925 6 4552 4573 7694
subst 7924 7760 7751 7824 7926
refl 7921
law 7928
subst 7923 7671 7751 7927 7929
= 7717 7703
= 7716 1
= 7716 235
subst 7933 6 4552 4573 7734
subst 7932 7761 7743 7802 7934
refl 7700
law 7936
subst 7931 7638 7743 7935 7937
subst 7718 7921 7847 7930 7938
subst 7718 7847 7745 7920 7939
subst 7718 7745 7719 7846 7940
subst 7718 7719 7701 7742 7941
mp 7702 7715 7942
mp 7672 7699 7943
mp 5334 1271 7944
intro 7945
gen 7946
mp 118 1271 7947
intro 7948
dne 7949
intro 7950
intro 7951
gen 7952
gen 7953
gen 7954
mp 229 7670 7955
intro 7956
+ 5 195
= 7958 0
= 195 0
imp 7959 7960
imp 219 7961
all 7962
= 4617 0
imp 7964 3298
ind 219
mp 7965 7966 3314
= 9 0
nz 8
law 7969
s 18
= 7971 1
+ 17 6
= 1 7973
addS 5 1
law 7975
refl 7958
law 7977
subst 7974 7958 9 7976 7978
subst 7972 7958 0 1271 7979
mp 7968 7970 7980
intro 7981
dne 7982
intro 7983
intro 7984
gen 7985
mp 7963 7967 7986
gen 7987
mp 221 7957 7988
intro 7989
= 171 17
imp 7991 86
all 7992
imp 7993 86
spec 183 5 1271
spec 4600 1 4601
spec 2406 5 7996
imp 482 2404
imp 123 7998
spec 212 5 1271
spec 7999 1 8000
mp 110 8001 1271
mp 189 8002 1271
mp 188 7997 8003
mp 206 8004 1271
mp 7994 7995 8005
intro 8006
dne 8007
intro 8008
intro 8009
gen 8010
gen 8011
mp 217 7990 8012
intro 8013
mp 194 6059 1271
= 438 114
imp 8016 86
all 8017
imp 8018 86
spec 8017 1 1271
+ 437 5
= 8021 1
= 1 135
refl 137
law 8024
subst 8023 137 17 1271 8025
subst 610 17 137 8026 4728
= 8021 130
+ 51 4103
+ 114 195
+ 129 6
= 1 8031
= 8031 1
+ 114 423
+ 129 4552
= 8035 1
+ 51 115
+ 51 4495
= 8038 423
refl 8037
law 8040
subst 8039 115 4103 6373 8041
+ 129 423
+ 51 130
= 8043 8044
spec 7901 51 7902
spec 8045 1 8046
subst 8036 8037 8029 8042 8047
= 8031 130
refl 8030
law 8050
subst 8049 195 423 4629 8051
subst 8033 8034 8029 8048 8052
subst 8032 8030 8029 8053 8051
+ 51 114
+ 8055 1
+ 51 129
+ 8057 5
= 8058 1
+ 8057 1
= 8060 8044
+ 4552 1
+ 51 8
= 8062 8063
all 8064
spec 23 51 1271
spec 8065 114 8066
spec 8061 1 8067
subst 8059 8037 8029 8042 8068
= 8021 13
= 437 1
spec 3716 51 3717
= 1 4531
= 4531 1
s 2791
s 6809
= 8076 195
refl 8075
law 8078
subst 8077 2791 114 2793 8079
addS 114 0
law 8081
subst 8074 8075 459 8080 8082
refl 4518
law 8084
subst 8073 4518 459 8083 8085
subst 8071 4518 8055 8072 8086
refl 460
law 8088
subst 8070 459 8055 8087 8089
subst 8022 8056 8029 8069 8090
subst 8022 8029 8030 8054 8091
subst 8028 195 5 4762 8092
subst 8022 137 17 8027 8093
mp 2397 8020 8094
intro 8095
mp 8019 1271 8096
intro 8097
gen 8098
mp 198 8015 8099
intro 8100
dne 8101
mp 2400 1271 8102
intro 8103
= 114 115
= 1 2791
add0 17
law 8107
refl 4559
law 8109
subst 8106 4559 17 8108 8110
subst 8105 0 1 3320 8111
subst 3030 25 5 1271 8112
mp 37 1271 8113
intro 8114
dne 8115
mp 2400 1271 8116
intro 8117
mp 194 8104 8118
intro 8119
dne 8120
mp 2400 1271 8121
intro 8122
gen 8123
mp 109 1271 8124
intro 8125
dne 8126
intro 8127
intro 8128
gen 8129
gen 8130
mp 213 8014 8131
intro 8132
imp 188 86
= 8 170
imp 8135 86
all 8136
imp 8137 86
imp 8134 8138
all 8139
imp 208 8140
all 8141
imp 104 86
imp 8143 259
all 8144
ind 208
mp 104 1271 3252
intro 8147
dne 8148
intro 8149
gen 8150
mp 8145 8146 8151
= 8 437
imp 8153 86
all 8154
imp 8155 86
spec 177 1 1271
spec 176 17 8157
spec 7633 1 1271
imp 2394 5451
spec 177 17 1271
spec 8160 1 8161
mp 123 8162 1271
subst 4597 195 5 4762 8163
mp 2400 1271 8164
intro 8165
mp 6036 8159 8166
mp 6040 8158 8167
subst 8156 195 5 4762 8168
mp 2295 1271 8169
intro 8170
gen 8171
mp 198 8015 8172
intro 8173
dne 8174
mp 8138 1271 8175
intro 8176
= 8 459
imp 8178 86
all 8179
imp 8180 86
spec 104 6 1271
subst 8181 0 1 3320 8182
mp 8138 1271 8183
intro 8184
mp 194 8177 8185
intro 8186
dne 8187
intro 8188
gen 8189
intro 8190
gen 8191
mp 8142 8152 8192
mp 209 8133 8193
intro 8194
imp 7960 86
= 6 195
imp 8197 86
all 8198
imp 8199 86
imp 8196 8200
imp 200 8201
all 8202
imp 3298 86
= 0 195
imp 8205 86
all 8206
imp 8207 86
imp 8204 8208
ind 200
mp 3298 1271 2430
intro 8211
dne 8212
intro 8213
mp 8209 8210 8214
= 195 195
spec 8198 1 1271
refl 195
law 8218
mp 8216 8217 8219
intro 8220
intro 8221
intro 8222
gen 8223
mp 8203 8215 8224
mp 201 8195 8225
intro 8226
mp 188 7997 1271
spec 112 1 1271
spec 111 5 8229
subst 629 5 1 1271 2062
mp 2342 8230 8231
mp 206 8228 8232
mp 7994 7995 8233
intro 8234
intro 8235
gen 8236
gen 8237
mp 192 8227 8238
intro 8239
nz 1
law 8241
= 7958 4557
+ 1 6
= 8244 4617
= 6 0
imp 8245 8246
+ 1 170
= 8248 13
= 170 5
imp 8249 8250
all 8251
spec 46 195 1271
spec 8252 0 8253
spec 8247 5 8254
= 7973 1
+ 170 5
= 8257 1
subst 8258 5 4557 6753 1271
+ 51 13
= 1 8257
+ 7748 5
= 8262 1
+ 51 18
= 8264 423
refl 8063
law 8266
subst 8265 8 13 7223 8267
+ 7748 1
+ 51 25
= 8269 8270
spec 8065 5 8066
spec 8271 1 8272
subst 8263 8063 8260 8268 8273
= 8257 13
refl 7
law 8276
subst 8275 6 4552 4573 8277
subst 8258 8062 8260 8274 8278
subst 8261 7 8260 8279 8277
+ 5 423
+ 17 4552
= 8282 1
+ 17 423
= 8284 8270
+ 114 8
+ 5 115
= 8286 8287
all 8288
spec 34 5 1271
spec 8289 51 8290
spec 8285 1 8291
subst 8283 8063 8260 8268 8292
= 7973 25
subst 8294 195 423 4629 7978
subst 8256 8281 8260 8293 8295
subst 8256 8260 7 8280 8296
subst 8256 7 4557 8259 8297
mp 8243 8255 8298
mp 7960 8242 8299
mp 86 1271 8300
intro 8301
gen 8302
mp 181 1271 8303
intro 8304
dne 8305
intro 8306
gen 8307
mp 184 8240 8308
intro 8309
spec 4585 1 1271
+ 459 5
= 8312 195
subst 629 5 25 6637 2062
= 8312 1
+ 51 42
s 25
s 137
= 1 8318
= 8318 1
+ 42 51
+ 4068 51
= 8322 1
+ 1 7748
= 8281 8063
spec 34 1 1271
spec 33 51 8326
spec 8325 17 8327
+ 1 4488
+ 5 4518
= 8330 8
spec 4104 51 4105
refl 8329
law 8333
subst 8331 4488 7748 8332 8334
+ 4068 1
= 8336 8287
spec 22 17 7757
spec 8337 51 8338
subst 8323 8329 8324 8335 8339
subst 8323 8324 8316 8328 8340
s 42
= 1 8322
+ 42 0
s 8344
+ 4068 0
s 8346
= 8347 195
add0 42
law 8349
refl 8345
law 8351
subst 8348 8344 42 8350 8352
addS 42 0
law 8354
subst 8323 8345 8342 8353 8355
refl 8321
law 8357
subst 8343 8321 8342 8356 8358
= 8318 195
refl 8317
law 8361
subst 8360 25 42 4106 8362
subst 8320 8342 8321 8359 8363
subst 8320 8321 8316 8341 8364
subst 8319 8317 8316 8365 8362
+ 8055 5
= 8367 1
+ 51 137
= 8369 423
refl 8270
law 8371
subst 8370 25 42 4106 8372
= 8056 8037
spec 8065 17 8066
spec 8374 1 8375
subst 8368 8270 8316 8373 8376
= 8312 13
= 459 1
= 1 4518
= 4518 1
= 8075 195
refl 4560
law 8383
subst 8382 4559 17 8108 8384
addS 17 0
law 8386
subst 8381 4560 170 8385 8387
refl 4488
law 8389
subst 8380 4488 170 8388 8390
subst 8379 4488 7748 8332 8391
refl 171
law 8393
subst 8378 170 7748 8392 8394
subst 8315 8269 8316 8377 8395
subst 8315 8316 8317 8366 8396
subst 8313 25 5 8314 8397
mp 172 8311 8398
intro 8399
mp 4587 1271 8400
intro 8401
gen 8402
mp 109 1271 8403
intro 8404
dne 8405
intro 8406
gen 8407
gen 8408
mp 178 8310 8409
intro 8410
spec 132 1 1271
+ 115 5
= 8413 18
= 4496 115
= 4495 114
imp 8415 8416
+ 6597 1
= 8418 8
= 6597 5
imp 8419 8420
all 8421
spec 40 115 1271
spec 8422 17 8423
spec 8417 5 8424
+ 4495 17
= 8426 1
+ 1 4068
+ 135 5
= 1 8429
= 8429 1
+ 301 5
= 8432 1
+ 5 4103
spec 8289 1 8290
spec 32 114 8435
+ 17 4495
= 8437 25
refl 8287
law 8439
subst 8438 115 4103 6373 8440
+ 301 1
+ 17 130
= 8442 8443
= 161 8286
all 8445
spec 23 5 1271
spec 8446 114 8447
spec 8444 1 8448
subst 8433 8287 8434 8441 8449
subst 8433 8434 8428 8436 8450
= 8429 13
refl 161
law 8453
subst 8452 137 4068 4389 8454
subst 8431 8336 8428 8451 8455
subst 8430 161 8428 8456 8454
+ 4103 5
+ 6352 17
= 8459 1
+ 1 137
+ 5 135
= 8462 8
refl 8461
law 8464
subst 8463 137 4068 4389 8465
+ 6352 1
= 8467 6947
spec 22 114 7757
spec 8468 5 8469
subst 8460 8461 8428 8466 8470
= 8426 42
refl 8413
law 8473
subst 8472 115 4103 6373 8474
subst 8427 8458 8428 8471 8475
subst 8427 8428 161 8457 8476
subst 8427 161 18 1271 8477
mp 8414 8425 8478
mp 116 8412 8479
intro 8480
mp 134 1271 8481
intro 8482
gen 8483
mp 164 1271 8484
intro 8485
dne 8486
intro 8487
gen 8488
gen 8489
gen 8490
mp 169 8411 8491
intro 8492
= 5128 148
imp 8494 86
all 8495
imp 8496 86
* 369 129
+ 8498 1
= 8499 5127
imp 8500 86
all 8501
imp 8502 86
+ 1866 235
+ 5127 8504
= 8505 148
spec 8501 8504 1271
+ 864 61
+ 8498 8508
= 8509 1688
+ 369 17
= 1 8511
refl 6518
law 8513
subst 8512 6518 129 1271 8514
subst 1611 129 6518 8515 1626
* 8511 5
+ 864 8517
+ 8498 8518
* 8511 1
= 8519 8520
= 1 4495
refl 115
law 8523
subst 8522 115 17 1271 8524
subst 610 17 115 8525 4728
= 8519 1
+ 1866 368
+ 1795 8528
+ 61 8529
* 6518 115
* 8511 4495
= 1 8532
= 8532 1
* 6528 4103
+ 17 369
* 8536 6352
= 8537 1
+ 61 1866
+ 1795 368
+ 8539 8540
+ 2058 864
+ 3849 914
+ 8542 8543
= 8544 1
+ 1866 8540
+ 61 8546
+ 864 8543
+ 2058 8548
= 8549 7682
+ 864 6942
+ 3849 7864
= 8551 8552
spec 7870 1795 7871
spec 8553 368 8554
refl 8547
law 8556
subst 8550 8546 8529 8555 8557
+ 8542 1
= 8559 7865
+ 869 5
+ 8561 1
+ 869 8
= 8562 8563
all 8564
spec 23 61 1271
spec 8565 1866 8566
spec 8560 8540 8567
subst 8545 8547 8530 8558 8568
* 5 4103
* 302 4103
+ 8570 8571
* 17 6352
* 369 6352
+ 8573 8574
= 8575 1
+ 8539 8571
+ 8542 8574
= 8578 8559
= 8574 1
+ 306 5127
+ 370 8498
= 8582 1
+ 1795 5127
+ 3849 8498
= 8585 6942
spec 6973 114 6974
refl 8584
law 8588
subst 8586 5127 368 8587 8589
+ 1 8498
= 8582 8591
refl 8581
law 8593
subst 8592 306 1795 6975 8594
subst 8583 8584 8540 8590 8595
* 369 8
+ 370 373
= 8597 8598
spec 7533 1 7534
spec 8599 114 8600
subst 8580 8581 8540 8596 8601
refl 8577
law 8603
subst 8579 8571 8540 8602 8604
+ 1 8574
= 8575 8606
= 8573 1
+ 56 1866
+ 66 864
+ 1 864
= 8610 8611
= 67 1686
spec 63 5 1271
spec 8613 1 8614
refl 8609
law 8616
subst 8612 56 61 8615 8617
all 6364
spec 71 5 1271
spec 8619 1 8620
spec 69 114 8621
subst 8608 8609 8539 8618 8622
refl 8572
law 8624
subst 8607 8570 8539 8623 8625
subst 8576 8577 8541 8605 8626
* 8536 1
+ 67 373
= 8628 8629
* 137 1
+ 262 56
= 8631 8632
all 8633
spec 77 5 1271
spec 8634 302 8635
spec 8630 4103 8636
subst 8538 8572 8541 8627 8637
subst 8538 8541 8530 8569 8638
* 6528 115
* 8536 4495
= 8641 8628
refl 8640
law 8643
subst 8642 115 4103 6373 8644
* 1 4495
= 8532 8646
spec 4173 5 4174
refl 8531
law 8649
subst 8647 6518 6528 8648 8650
subst 8534 8640 8535 8645 8651
subst 8534 8535 8530 8639 8652
subst 8533 8531 8530 8653 8650
+ 1795 1866
+ 61 8655
+ 368 8656
+ 3849 864
+ 2058 8658
+ 914 8659
= 8660 1
+ 368 8655
+ 61 8662
+ 914 8658
+ 2058 8664
= 8665 7682
= 8664 1
+ 368 1866
+ 1795 8668
+ 914 864
+ 3849 8670
= 8671 6942
+ 1 914
= 6496 8673
spec 15 368 1271
spec 8674 1866 8675
refl 8669
law 8677
subst 8672 8668 8528 8676 8678
+ 914 6942
+ 3849 6496
= 8680 8681
+ 983 8
+ 983 1
+ 5 8684
= 8683 8685
all 8686
spec 34 368 1271
spec 8687 1795 8688
spec 8682 1866 8689
subst 8667 8669 8529 8679 8690
refl 8663
law 8692
subst 8666 8662 8529 8691 8693
+ 914 7682
+ 2058 6496
= 8695 8696
spec 8687 61 8688
spec 8697 8655 8698
subst 8661 8663 8530 8694 8699
* 6518 1
+ 1866 8701
+ 368 8702
+ 914 8518
= 8704 6496
= 8518 1
+ 61 1795
+ 1866 8707
+ 2058 3849
+ 864 8709
= 8710 1
+ 1866 1795
+ 61 8712
+ 864 3849
+ 2058 8714
= 8715 7682
= 7864 8611
spec 15 1866 1271
spec 8717 1795 8718
refl 8713
law 8720
subst 8716 8712 8655 8719 8721
spec 7866 1795 7872
subst 8711 8713 8656 8722 8723
= 8518 7864
= 8517 1
* 6528 1
* 8536 5
= 8728 1
+ 56 306
+ 66 370
= 8731 1
+ 61 306
+ 2058 370
= 8734 7682
refl 8733
law 8736
subst 8735 306 1795 6975 8737
= 8731 7502
refl 8730
law 8740
subst 8739 56 61 8615 8741
subst 8732 8733 8707 8738 8742
spec 8630 1 8636
subst 8729 8730 8707 8743 8744
= 8517 61
refl 8701
law 8747
subst 8746 6518 6528 8648 8748
subst 8726 8727 8707 8745 8749
refl 8702
law 8751
subst 8725 8701 8707 8750 8752
subst 8706 8708 8656 8724 8753
refl 8703
law 8755
subst 8705 8702 8656 8754 8756
+ 1 8518
= 8519 8758
+ 5127 8702
refl 8760
law 8761
subst 8759 5127 368 8587 8762
subst 8527 8703 8657 8757 8763
subst 8527 8657 8530 8700 8764
subst 8527 8530 8531 8654 8765
subst 8521 115 17 8526 8766
subst 8510 6518 129 8516 8767
mp 8506 8507 8768
intro 8769
mp 8503 1271 8770
intro 8771
gen 8772
mp 118 1271 8773
intro 8774
dne 8775
mp 8497 1271 8776
intro 8777
gen 8778
mp 133 1271 8779
intro 8780
dne 8781
intro 8782
intro 8783
gen 8784
gen 8785
gen 8786
gen 8787
mp 160 8493 8788
intro 8789
+ 302 114
+ 8791 1
= 8792 135
imp 8793 86
all 8794
imp 8795 86
+ 369 129
+ 8797 1
= 8798 8791
imp 8799 86
all 8800
imp 8801 86
+ 8791 8
= 8803 135
spec 8800 8 1271
+ 8797 18
= 8806 4103
+ 8511 1
= 8806 8808
= 8806 1
+ 5 6897
+ 1 8811
+ 6518 115
+ 8511 4495
= 1 8814
= 8814 1
+ 6528 4103
+ 8536 6352
= 8818 1
+ 1 6897
+ 5 8820
spec 32 6897 8435
+ 302 4103
+ 5 8823
+ 369 6352
+ 17 8825
= 8826 25
= 8825 1
+ 1 8791
+ 5 8797
= 8830 8
spec 4173 114 4174
refl 8829
law 8833
subst 8831 8791 6897 8832 8834
+ 915 8
+ 5 4299
= 8836 8837
all 8838
spec 34 302 1271
spec 8839 1 8840
spec 4059 114 8841
subst 8828 8829 8820 8835 8842
refl 8824
law 8844
subst 8827 8823 8820 8843 8845
+ 8536 1
+ 17 4057
= 8847 8848
spec 8446 302 8447
spec 8849 4103 8850
subst 8819 8824 8821 8846 8851
subst 8819 8821 8812 8822 8852
+ 6528 115
+ 8536 4495
= 8855 8847
refl 8854
law 8857
subst 8856 115 4103 6373 8858
+ 1 4495
= 8814 8860
refl 8813
law 8862
subst 8861 6518 6528 8648 8863
subst 8816 8854 8817 8859 8864
subst 8816 8817 8812 8853 8865
subst 8815 8813 8812 8866 8863
+ 6897 13
+ 6908 7201
= 8869 1
+ 1 6528
+ 114 8871
+ 5 8536
+ 129 8873
= 8874 1
+ 114 6528
+ 1 8876
+ 129 8536
+ 5 8878
= 8879 8
+ 129 25
= 8881 8443
spec 7901 5 7902
spec 8882 302 8883
refl 8877
law 8885
subst 8880 8876 8811 8884 8886
spec 6948 6528 7903
subst 8875 8877 8812 8887 8888
+ 302 13
+ 114 8890
+ 369 7201
+ 129 8892
= 8893 130
= 8892 1
+ 1 6518
+ 5 8511
= 8897 8
refl 8896
law 8899
subst 8898 6518 6528 8648 8900
spec 4059 5 8841
subst 8895 8896 8871 8901 8902
refl 8891
law 8904
subst 8894 8890 8871 8903 8905
+ 6908 1
+ 129 4057
= 8907 8908
= 7264 7898
all 8910
spec 23 114 1271
spec 8911 302 8912
spec 8909 13 8913
subst 8870 8891 8872 8906 8914
subst 8870 8872 8812 8889 8915
+ 6897 8
+ 6908 18
= 8918 8907
refl 8917
law 8920
subst 8919 8 13 7223 8921
+ 1 18
= 8806 8923
refl 8803
law 8925
subst 8924 8791 6897 8832 8926
subst 8810 8917 8868 8922 8927
subst 8810 8868 8812 8916 8928
subst 8810 8812 8813 8867 8929
subst 8809 115 17 8526 8930
subst 8807 6518 129 8516 8931
mp 8804 8805 8932
intro 8933
mp 8802 1271 8934
intro 8935
gen 8936
mp 118 1271 8937
intro 8938
dne 8939
mp 8796 1271 8940
intro 8941
gen 8942
mp 133 1271 8943
intro 8944
dne 8945
intro 8946
intro 8947
gen 8948
gen 8949
gen 8950
gen 8951
mp 147 8790 8952
intro 8953
= 6946 17
spec 5469 8 1271
+ 302 18
= 8957 1
= 8957 13
= 1 6597
refl 4495
law 8961
subst 8960 4495 114 1271 8962
subst 2714 114 4495 8963 5280
+ 1 6352
+ 6597 5
= 1 8966
= 8966 1
+ 17 302
+ 8969 5
= 8970 1
+ 5 3715
spec 32 129 8435
+ 17 6518
= 8974 25
refl 6947
law 8976
subst 8975 130 3715 6540 8977
+ 8969 1
+ 17 3839
= 8979 8980
spec 8446 129 8447
spec 8981 1 8982
subst 8971 6947 8972 8978 8983
subst 8971 8972 8965 8973 8984
= 8966 13
spec 3841 5 3842
refl 4496
law 8988
subst 8986 4495 6352 8987 8989
subst 8968 8467 8965 8985 8990
subst 8967 4496 8965 8991 8989
+ 129 13
+ 302 7201
= 8994 1
+ 5 6597
= 8996 8
refl 8860
law 8998
subst 8997 4495 6352 8987 8999
spec 4060 1 4061
spec 7900 5 9001
subst 8995 8860 8965 9000 9002
= 8957 3839
refl 6946
law 9005
subst 9004 8 13 7223 9006
subst 8958 8993 8965 9003 9007
subst 8958 8965 4496 8992 9008
subst 8959 4495 114 8964 9009
subst 8958 115 17 8526 9010
mp 8955 8956 9011
intro 9012
mp 5471 1271 9013
intro 9014
gen 9015
mp 118 1271 9016
intro 9017
dne 9018
mp 4504 1271 9019
intro 9020
gen 9021
mp 118 1271 9022
intro 9023
dne 9024
intro 9025
intro 9026
gen 9027
gen 9028
gen 9029
mp 128 8954 9030
intro 9031
= 4557 1
spec 108 0 1271
= 4559 1
subst 9035 5 1 1271 4563
mp 9033 9034 9036
intro 9037
intro 9038
gen 9039
gen 9040
mp 113 9032 9041
intro 9042
spec 102 1 1271
mp 3 9044 2978
intro 9045
gen 9046
mp 105 9043 9047
intro 9048
= 4617 1
spec 97 0 1271
mp 9050 9051 4621
intro 9052
gen 9053
mp 100 9049 9054
intro 9055
* 1 0
= 9057 0
spec 92 0 1271
mul0 1
law 9060
mp 9058 9059 9061
intro 9062
gen 9063
mp 95 9056 9064
intro 9065
spec 87 51 1271
mp 53 9067 7814
intro 9068
gen 9069
mp 90 9066 9070
intro 9071
* 66 195
* 17 223
= 9073 9074
imp 81 9075
all 9076
* 56 0
* 5 9057
= 9078 9079
ind 81
* 66 0
= 9082 1
= 2780 67
= 1 3300
refl 9057
law 9086
subst 9085 9057 0 9061 9087
refl 3300
law 9089
subst 9084 0 9057 9088 9090
= 1 2780
mul0 5
law 9093
subst 9092 3300 0 9094 9090
subst 1605 3300 9079 9091 9095
mul0 56
law 9097
subst 9083 0 9079 9096 9098
mp 9080 9081 9099
* 406 6
= 9101 1
+ 79 66
* 406 5
+ 9104 406
= 9105 1
+ 80 66
* 114 66
+ 9108 406
= 9109 1
+ 56 5
* 17 9111
+ 66 17
* 114 9113
= 9114 262
= 1 7722
mulS 5 1
law 9117
refl 223
law 9119
subst 9116 223 9111 9118 9120
refl 9112
law 9122
subst 9115 9111 223 9121 9123
= 1 9114
* 114 538
+ 9108 262
= 9126 9127
spec 6368 56 6369
spec 9128 5 9129
subst 9125 9112 9107 9130 9123
subst 9110 9112 9074 9124 9131
+ 1 406
= 9105 9133
refl 9103
law 9135
subst 9134 79 80 1271 9136
subst 9106 9107 9074 9132 9137
mulS 66 1
law 9139
subst 9102 9103 9074 9138 9140
intro 9141
gen 9142
mp 9077 9100 9143
gen 9144
gen 9145
mp 84 9072 9146
intro 9147
* 337 5
= 9149 1
* 1 18
* 5 337
= 9152 1
+ 1686 61
+ 1866 2058
= 9155 1
+ 67 61
+ 150 2058
= 9158 516
spec 63 1 1271
spec 62 5 9160
refl 9157
law 9162
subst 9159 61 56 9161 9163
= 9155 7812
spec 62 17 9160
refl 9154
law 9167
subst 9165 1686 67 9166 9168
subst 9156 9157 74 9164 9169
* 5 115
+ 1866 56
= 9171 9172
spec 70 17 7821
spec 9173 5 9174
subst 9153 9154 74 9170 9175
* 337 1
* 1 337
= 9177 9178
spec 63 18 1271
spec 9179 1 9180
subst 9150 9151 74 9176 9181
gen 9182
gen 9183
gen 9184
mp 78 9148 9185
intro 9186
* 17 7958
+ 66 222
= 9188 9189
imp 69 9190
all 9191
* 5 4617
+ 56 3300
= 9193 9194
ind 69
* 17 4557
= 9197 1
= 66 1
+ 56 0
+ 66 0
= 9201 538
refl 9200
law 9203
subst 9202 0 3300 9095 9204
= 1 9201
add0 56
law 9207
subst 9206 9200 56 9208 9204
subst 9199 9200 9194 9205 9209
= 9197 67
refl 9193
law 9212
subst 9211 4617 1 4621 9213
subst 9198 56 9194 9210 9214
mp 9195 9196 9215
* 114 7973
= 9217 1
* 17 9
* 114 7971
= 9220 1
+ 65 17
* 114 18
+ 9223 114
= 9224 1
+ 68 17
+ 406 150
+ 9227 114
= 9228 1
+ 67 17
+ 66 9230
+ 150 114
+ 406 9232
= 9233 503
mulS 17 1
law 9235
subst 7639 222 9230 9236 7641
refl 9231
law 9238
subst 9234 9230 222 9237 9239
+ 9227 1
+ 406 516
= 9241 9242
+ 3037 1
+ 465 8
= 9244 9245
all 9246
spec 23 66 1271
spec 9247 67 9248
spec 9243 17 9249
subst 9229 9231 9189 9240 9250
= 9224 4103
refl 9222
law 9253
subst 9252 65 68 1271 9254
subst 9225 9226 9189 9251 9255
mulS 17 8
law 9257
subst 9221 9222 9189 9256 9258
= 9217 262
refl 9188
law 9261
subst 9260 7958 9 7976 9262
subst 9218 9219 9189 9259 9263
intro 9264
gen 9265
mp 9192 9216 9266
gen 9267
gen 9268
mp 72 9187 9269
intro 9270
* 195 5
= 223 9272
imp 62 9273
all 9274
= 9057 48
ind 62
= 3300 1
subst 9278 0 48 5288 9061
mp 9276 9277 9279
= 7722 1
= 9113 1
+ 61 5
* 6 17
= 1 9284
spec 59 1 1271
spec 58 5 9286
refl 9272
law 9288
subst 9285 9272 9283 9287 9289
= 9113 42
refl 9111
law 9292
subst 9291 56 61 1271 9293
subst 9282 9283 9272 9290 9294
subst 9281 9111 9272 9295 9118
intro 9296
gen 9297
mp 9275 9280 9298
gen 9299
mp 64 9271 9300
intro 9301
* 6 195
+ 223 195
= 9303 9304
imp 58 9305
all 9306
+ 9057 0
= 4898 9308
ind 58
= 4902 1
+ 3300 0
= 1 9312
add0 9057
law 9314
refl 9308
law 9316
subst 9313 9308 9057 9315 9317
subst 1605 9057 9308 9318 9088
subst 9311 0 9308 9319 4906
mp 9309 9310 9320
* 170 6
= 9322 1
+ 5497 170
= 9324 1
+ 57 6
+ 66 5
+ 9327 170
= 9328 1
+ 57 5
s 9330
+ 9327 17
s 9332
= 9333 1
+ 9111 1
s 9335
+ 9113 5
s 9337
= 9338 1
+ 9111 195
+ 9113 6
= 9341 8244
refl 9340
law 9343
subst 9342 9111 223 9121 9344
= 1 9341
addS 9111 1
law 9347
subst 9346 9340 9336 9348 9344
subst 9339 9340 9304 9345 9349
= 9333 195
+ 9327 1
+ 538 5
= 9352 9353
+ 2969 1
+ 503 5
= 9355 9356
all 9357
spec 29 56 1271
spec 9358 1 9359
spec 9354 5 9360
refl 9331
law 9362
subst 9351 9330 9335 9361 9363
subst 9334 9336 9304 9350 9364
addS 57 5
law 9366
subst 9329 9331 9304 9365 9367
= 9324 8248
subst 9369 55 57 1271 5039
subst 9325 9326 9304 9368 9370
mulS 6 1
law 9372
subst 9323 5037 9304 9371 9373
intro 9374
gen 9375
mp 9307 9321 9376
gen 9377
mp 60 9302 9378
intro 9379
= 7810 1
+ 9057 1
+ 3300 5
= 9383 1
= 9383 13
refl 9382
law 9386
subst 9385 9057 0 9061 9387
subst 9384 2 1 2978 9388
mulS 1 0
law 9390
subst 9381 9382 1 9389 9391
gen 9392
mp 54 9380 9393
intro 9394
* 0 195
= 9396 0
imp 49 9397
all 9398
* 0 0
= 9400 0
ind 49
mul0 0
law 9403
mp 9401 9402 9404
* 0 6
= 9406 1
+ 48 0
+ 2981 0
= 9409 1
add0 48
law 9411
subst 9410 48 0 1271 9412
mulS 0 1
law 9414
subst 9407 9408 0 9413 9415
intro 9416
gen 9417
mp 9399 9405 9418
mp 50 9395 9419
intro 9420
= 115 25
imp 9422 5334
= 130 8
imp 9424 3055
all 9425
spec 40 17 1271
spec 9426 5 9427
spec 9423 1 9428
= 137 1
= 4068 1
spec 14 5 4611
subst 9431 13 8 9432 1271
subst 9430 42 8 9433 4106
mp 36 9429 9434
intro 9435
gen 9436
gen 9437
gen 9438
mp 47 9421 9439
intro 9440
+ 17 195
= 9442 7958
imp 9443 37
imp 38 9444
all 9445
= 4557 4617
imp 9447 106
ind 38
subst 9035 4617 1 4621 1271
subst 481 4557 1 9450 6753
intro 9451
mp 9448 9449 9452
= 8317 9
inj 25 8
law 9455
+ 114 6
= 9457 1
subst 9458 7958 9 7976 1271
= 1 9457
addS 17 1
law 9461
refl 9442
law 9463
subst 9460 9442 8317 9462 9464
subst 8320 9442 9 9459 9465
mp 9454 9456 9466
mp 36 1271 9467
intro 9468
intro 9469
gen 9470
mp 9446 9453 9471
gen 9472
gen 9473
mp 41 9441 9474
intro 9475
+ 114 18
= 9477 1
+ 337 5
= 9479 1
+ 7201 1
+ 305 1
+ 17 115
= 9482 9483
spec 8446 17 8447
spec 9484 1 9485
= 9479 13
spec 4104 5 4105
refl 19
law 9489
subst 9487 18 7201 9488 9490
subst 9480 9481 31 9486 9491
= 1 9479
+ 337 1
+ 114 25
= 9494 9495
spec 6966 5 6967
spec 9496 1 9497
subst 9493 19 20 9498 9490
subst 9478 19 31 9492 9499
gen 9500
gen 9501
gen 9502
mp 35 9476 9503
intro 9504
+ 17 13
+ 137 17
= 1 9507
spec 6966 1 6967
spec 8445 5 9509
refl 26
law 9511
subst 9508 26 9506 9510 9512
= 9477 115
refl 20
law 9515
subst 9514 8 13 7223 9516
subst 9478 9506 26 9513 9517
subst 9480 20 26 9518 9498
gen 9519
gen 9520
gen 9521
mp 30 9505 9522
intro 9523
+ 18 195
+ 17 7958
= 9525 9526
imp 21 9527
all 9528
+ 8 0
+ 5 4617
= 9530 9531
ind 21
+ 18 0
= 9534 1
= 18 25
= 1 4557
refl 4617
law 9538
subst 9537 4617 1 4621 9539
subst 9536 1 4617 9540 6762
add0 8
law 9542
subst 9535 8 9531 9541 9543
mp 9532 9533 9544
+ 337 6
= 9546 1
s 19
s 9479
= 9549 1
s 20
s 9477
= 9552 1
+ 17 9
+ 114 7971
= 9555 115
refl 9554
law 9557
subst 9556 9 7958 7979 9558
= 1 9555
addS 17 8
law 9561
subst 9560 9554 9551 9562 9558
subst 9553 9554 9526 9559 9563
= 9549 195
refl 9548
law 9566
subst 9565 19 20 1271 9567
subst 9550 9551 9526 9564 9568
addS 18 1
law 9570
subst 9547 9548 9526 9569 9571
intro 9572
gen 9573
mp 9529 9545 9574
gen 9575
gen 9576
mp 24 9524 9577
intro 9578
+ 195 5
= 7958 9580
imp 14 9581
all 9582
= 4617 2
ind 14
= 1 7254
refl 2
law 9587
subst 9586 2 1 2978 9588
subst 9033 1 2 9589 4621
mp 9584 9585 9590
s 13
+ 6 17
= 1 9593
spec 11 1 1271
spec 10 5 9595
refl 9580
law 9597
subst 9594 9580 9592 9596 9598
= 7971 195
refl 9
law 9601
subst 9600 8 13 1271 9602
subst 7972 9592 9580 9599 9603
subst 8256 9 9580 9604 7976
intro 9605
gen 9606
mp 9583 9591 9607
gen 9608
mp 16 9579 9609
intro 9610
+ 6 195
s 7958
= 9612 9613
imp 10 9614
all 9615
+ 195 0
= 9617 4618
ind 10
+ 6 0
= 9620 1
subst 8197 1 4617 9540 8219
add0 195
law 9623
subst 9621 195 4618 9622 9624
mp 9618 9619 9625
+ 170 6
= 9627 1
s 7
s 8257
= 9630 1
s 9
s 7971
= 9633 195
refl 9632
law 9635
subst 9634 9 7958 7979 9636
= 9630 195
refl 9629
law 9639
subst 9638 7 9 1271 9640
subst 9631 9632 9613 9637 9641
addS 6 1
law 9643
subst 9628 9629 9613 9642 9644
intro 9645
gen 9646
mp 9616 9626 9647
gen 9648
mp 12 9611 9649
intro 9650
+ 0 195
= 9652 195
imp 3 9653
all 9654
+ 0 0
= 9656 0
ind 3
add0 0
law 9659
mp 9657 9658 9660
+ 0 6
= 9662 1
s 2
s 7254
= 9665 195
refl 9664
law 9667
subst 9666 2 1 1271 9668
addS 0 1
law 9670
subst 9663 9664 195 9669 9671
intro 9672
gen 9673
mp 9655 9661 9674
mp 4 9651 9675"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 7 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n1) + (n0 * n4)) = ((n3 * n2) + (n0 * n5))) → False)) → False) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((n4 * n6) = n0) → False)) → False) → (((((∀ n6 : Nat, (((n4 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n1 + (n5 * n6)) = (n2 + (n5 * n7))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n1) + (n0 * n4)) = ((n3 * n2) + (n0 * n5))))) → (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, ((n4 * n6) = n0)) ∧ ((∃ n6 : Nat, ((n4 * n6) = n3)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n3)) → (∃ n7 : Nat, ((n6 * n7) = n4))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n0))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n1 + (n5 * n6)) = (n2 + (n5 * n7))))))))))))))) :=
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
