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
* 4 10
v n5
v n1
* 12 13
+ 11 14
v n3
* 16 10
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
* 1 129
= 235 1287
spec 63 114 1271
spec 1288 17 1289
+ 17 985
* 369 302
+ 1292 988
= 1291 1293
imp 1294 86
all 1295
imp 1296 86
imp 1297 86
all 1298
imp 1299 86
* 1 302
= 306 1301
spec 63 129 1271
spec 1302 17 1303
subst 1300 148 864 1304 1271
subst 1286 406 869 1290 1305
mp 927 1278 1306
mp 948 1307 1271
mp 959 1308 1271
intro 1309
intro 1310
gen 1311
gen 1312
intro 1313
intro 1314
gen 1315
gen 1316
gen 1317
gen 1318
intro 1319
= 919 233
imp 1321 86
all 1322
imp 1323 86
imp 1324 297
all 1325
= 988 303
imp 1327 86
all 1328
imp 1329 86
imp 1330 297
all 1331
imp 1332 1032
imp 996 1333
* 114 984
+ 1335 1043
* 114 915
+ 1337 1046
= 1336 1338
imp 1339 86
all 1340
imp 1341 86
imp 1342 86
all 1343
imp 1344 86
= 1046 150
imp 1346 86
all 1347
imp 1348 86
imp 1349 297
all 1350
imp 1351 1095
imp 1345 1352
all 1353
* 114 1042
+ 1355 1107
+ 372 1110
= 1356 1357
imp 1358 86
all 1359
imp 1360 86
imp 1361 86
all 1362
imp 1363 86
= 1110 150
imp 1365 86
all 1366
imp 1367 86
imp 1368 297
all 1369
= 1146 389
imp 1371 86
all 1372
imp 1373 86
imp 1374 86
all 1375
imp 1376 86
imp 1370 1377
imp 1364 1378
all 1379
all 1380
+ 368 1167
+ 372 1169
= 1382 1383
imp 1384 86
all 1385
imp 1386 86
imp 1387 86
all 1388
imp 1389 86
= 1169 150
imp 1391 86
all 1392
imp 1393 86
imp 1394 297
all 1395
imp 1396 396
imp 1390 1397
all 1398
all 1399
all 1400
spec 402 302 1271
spec 1401 129 1402
spec 1381 114 1403
spec 1354 17 1404
spec 1334 1 1405
mp 927 1406 1271
= 503 915
imp 1408 86
imp 502 1409
imp 1410 86
imp 1411 86
all 1412
imp 1413 86
imp 498 1414
imp 1415 86
imp 494 1416
imp 1417 86
= 235 984
imp 1419 86
all 1420
imp 1421 86
= 235 302
imp 1423 86
all 1424
imp 1425 86
imp 849 720
imp 1066 1427
all 1428
imp 1429 86
imp 1426 1430
imp 1431 86
imp 1432 86
imp 1422 1433
imp 1434 86
imp 779 404
+ 465 1
= 1437 984
imp 1438 86
imp 474 1439
imp 1440 86
imp 1441 86
all 1442
imp 1443 86
imp 785 1444
imp 1445 86
imp 1436 1446
imp 1447 86
imp 1330 274
imp 1448 1449
imp 1435 1450
imp 1040 1451
= 306 1042
imp 1453 86
all 1454
imp 1455 86
= 306 369
imp 1457 86
all 1458
imp 1459 86
imp 939 849
imp 1126 1461
all 1462
imp 1463 86
imp 1460 1464
imp 1465 86
imp 1466 86
imp 1456 1467
imp 1468 86
= 129 0
imp 1470 493
= 7 369
imp 1472 86
all 1473
imp 1474 86
* 302 17
+ 1476 1
= 1477 1042
imp 1478 86
imp 1475 1479
imp 1480 86
imp 1481 86
all 1482
imp 1483 86
imp 885 1484
imp 1485 86
imp 1471 1486
imp 1487 86
= 1046 370
imp 1489 86
all 1490
imp 1491 86
imp 1492 297
imp 1488 1493
imp 1469 1494
imp 1104 1495
all 1496
= 262 1106
imp 1498 86
all 1499
imp 1500 86
imp 1004 662
imp 1185 1502
all 1503
imp 1504 86
imp 1000 1505
imp 1506 86
imp 1507 86
imp 1501 1508
imp 1509 86
= 503 1106
imp 1511 86
imp 502 1512
imp 1513 86
imp 1514 86
all 1515
imp 1516 86
imp 498 1517
imp 1518 86
imp 494 1519
imp 1520 86
= 1110 916
imp 1522 86
all 1523
imp 1524 86
imp 1525 297
imp 1521 1526
imp 1510 1527
imp 1164 1528
all 1529
all 1530
= 262 1166
imp 1532 86
all 1533
imp 1534 86
imp 1243 850
all 1536
imp 1537 86
imp 845 1538
imp 1539 86
imp 1540 86
imp 1535 1541
imp 1542 86
= 503 1166
imp 1544 86
imp 502 1545
imp 1546 86
imp 1547 86
all 1548
imp 1549 86
imp 498 1550
imp 1551 86
imp 494 1552
imp 1553 86
= 1169 233
imp 1555 86
all 1556
imp 1557 86
imp 1558 297
imp 1554 1559
imp 1543 1560
imp 1223 1561
all 1562
all 1563
all 1564
spec 908 369 1271
spec 1565 114 1566
spec 1531 17 1567
spec 1497 5 1568
spec 1452 1 1569
mp 982 1570 1271
mp 1012 1571 1271
mp 1418 1572 1271
mp 1324 1573 1271
intro 1574
gen 1575
mp 1326 1407 1576
intro 1577
intro 1578
intro 1579
intro 1580
gen 1581
gen 1582
gen 1583
gen 1584
gen 1585
gen 1586
mp 978 1320 1587
intro 1588
imp 779 86
* 465 1
= 1591 233
imp 1592 86
all 1593
imp 1594 86
imp 1595 274
imp 1590 1596
imp 1470 86
* 1476 1
= 1599 303
imp 1600 86
all 1601
imp 1602 86
imp 1603 297
imp 1598 1604
all 1605
spec 415 17 1271
spec 1606 5 1607
spec 1597 1 1608
= 0 129
= 0 1
imp 1611 86
imp 427 1612
spec 191 0 1271
spec 1613 129 1614
mp 885 1615 1271
= 1 302
= 48 302
imp 1618 86
all 1619
imp 1620 86
spec 421 129 1271
mp 841 1271 1271
intro 1623
intro 1624
mp 857 1271 1625
intro 1626
dne 1627
subst 849 17 0 1271 1628
mp 1621 1622 1629
refl 129
law 1631
subst 1617 129 0 1630 1632
mp 1610 1616 1633
intro 1634
mp 405 1609 1635
= 56 148
imp 1637 86
all 1638
imp 1639 86
= 1 406
= 235 369
imp 1642 86
all 1643
imp 1644 86
imp 779 193
= 475 369
imp 1647 86
imp 474 1648
imp 1649 86
imp 1650 86
all 1651
imp 1652 86
imp 785 1653
imp 1654 86
imp 1646 1655
imp 1656 86
imp 1657 838
imp 1645 1658
= 306 17
imp 1660 86
all 1661
imp 1662 86
imp 1470 193
+ 303 1
= 1665 17
imp 1666 86
imp 1475 1667
imp 1668 86
imp 1669 86
all 1670
imp 1671 86
imp 885 1672
imp 1673 86
imp 1664 1674
imp 1675 86
imp 1676 354
imp 1663 1677
all 1678
spec 562 17 1271
spec 1679 129 1680
spec 1659 5 1681
mp 841 1682 1628
mp 896 1683 1271
refl 66
law 1685
subst 1641 66 129 1684 1686
= 373 5
imp 1688 86
all 1689
imp 1690 86
* 1 17
= 1 150
* 1 114
= 262 1694
spec 63 17 1271
spec 1695 1 1696
refl 67
law 1698
subst 1693 67 1692 1697 1699
* 5 129
= 306 1701
imp 1702 86
all 1703
imp 1704 86
* 5 302
= 306 1706
imp 1707 86
all 1708
imp 1709 86
imp 939 1427
all 1711
imp 1712 86
imp 1426 1713
imp 1714 86
imp 1715 86
imp 1645 1716
imp 1717 86
* 17 369
= 56 1719
imp 1720 86
all 1721
imp 1722 86
imp 863 868
imp 1723 1724
imp 1718 1725
= 306 915
imp 1727 86
all 1728
imp 1729 86
imp 1004 1461
all 1731
imp 1732 86
imp 1460 1733
imp 1734 86
imp 1735 86
imp 1730 1736
imp 1737 86
* 17 915
= 56 1739
imp 1740 86
all 1741
imp 1742 86
imp 1723 863
imp 1743 1744
imp 1738 1745
all 1746
= 262 984
imp 1748 86
all 1749
imp 1750 86
imp 1066 1502
all 1752
imp 1753 86
imp 1000 1754
imp 1755 86
imp 1756 86
imp 1751 1757
imp 1758 86
* 17 984
= 56 1760
imp 1761 86
all 1762
imp 1763 86
imp 1743 873
imp 1764 1765
imp 1759 1766
all 1767
all 1768
= 262 1042
imp 1770 86
all 1771
imp 1772 86
imp 1126 850
all 1774
imp 1775 86
imp 845 1776
imp 1777 86
imp 1778 86
imp 1773 1779
imp 1780 86
* 17 1042
= 56 1782
imp 1783 86
all 1784
imp 1785 86
imp 1786 874
imp 1781 1787
all 1788
all 1789
all 1790
spec 880 129 1271
spec 1791 114 1792
spec 1769 17 1793
spec 1747 1 1794
spec 1726 129 1795
mp 858 1796 1271
spec 1708 1 1271
spec 1302 1 1303
mp 1288 1798 1799
intro 1800
mp 1710 1797 1801
spec 1288 1 1289
subst 1691 262 1694 1803 1271
mp 1705 1802 1804
subst 1691 1692 67 1700 1805
subst 1640 129 66 1687 1806
mp 411 1636 1807
intro 1808
intro 1809
intro 1810
intro 1811
gen 1812
gen 1813
gen 1814
gen 1815
gen 1816
mp 909 1589 1817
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
spec 827 1701 1271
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
refl 864
law 1903
mp 1901 1902 1904
intro 1905
mp 1876 1900 1906
= 262 918
imp 1908 86
all 1909
imp 1910 86
= 67 918
imp 1912 86
all 1913
imp 1914 86
imp 274 357
imp 710 1916
= 306 5
imp 1918 86
all 1919
imp 1920 86
imp 297 1921
imp 1663 1922
all 1923
spec 832 17 1271
spec 1924 5 1925
spec 1917 372 1926
= 262 914
imp 1928 86
all 1929
imp 1930 86
= 262 1830
imp 1932 86
all 1933
imp 1934 86
= 56 983
imp 1936 86
all 1937
imp 1938 86
imp 1939 658
imp 1854 1940
= 67 914
imp 1942 86
all 1943
imp 1944 86
all 1941
imp 1946 86
imp 1945 1947
= 67 1830
imp 1949 86
all 1950
imp 1951 86
imp 1948 86
imp 1953 86
imp 1952 1954
mp 1953 1271 1271
intro 1956
intro 1957
mp 1955 1271 1958
intro 1959
dne 1960
mp 1946 1271 1271
intro 1962
intro 1963
mp 1948 1961 1964
intro 1965
dne 1966
spec 1941 17 1967
mp 1935 1968 1271
mp 1931 1969 1271
mp 266 1927 1970
= 56 987
imp 1972 86
all 1973
imp 1974 86
imp 297 1603
* 369 17
* 1977 1
= 1978 370
imp 1979 86
all 1980
imp 1981 86
imp 297 1982
all 1983
spec 836 114 1271
spec 1984 1 1985
spec 1976 129 1986
mp 1735 1271 1271
intro 1988
intro 1989
mp 1737 1271 1990
intro 1991
dne 1992
mp 1732 1271 1271
intro 1994
intro 1995
mp 1734 1993 1996
intro 1997
dne 1998
spec 1731 1 1999
* 233 1
= 2001 1830
imp 2002 86
all 2003
imp 2004 86
= 302 0
imp 2006 86
imp 1982 297
imp 2007 2008
all 2009
spec 415 114 1271
spec 2010 1 2011
spec 1605 369 2012
mp 1590 2013 1271
= 1 233
refl 262
law 2016
subst 2015 262 5 1271 2017
mp 1952 1271 1271
intro 2019
intro 2020
mp 1955 1271 2021
intro 2022
dne 2023
subst 1854 5 262 2018 2024
mp 2005 2014 2025
mp 939 2000 2026
= 2001 914
imp 2028 86
all 2029
imp 2030 86
spec 1605 302 2012
mp 1590 2032 1271
mp 1945 1271 1271
intro 2034
intro 2035
mp 1948 1961 2036
intro 2037
dne 2038
subst 1939 5 262 2018 2039
mp 2031 2033 2040
mp 849 2027 2041
mp 720 1987 2042
subst 1975 262 5 1271 2043
mp 1915 1971 2044
mp 1911 1271 2045
intro 2046
gen 2047
mp 273 1907 2048
intro 2049
dne 2050
mp 1872 1271 2051
intro 2052
gen 2053
mp 1849 1868 2054
intro 2055
dne 2056
mp 873 1271 2057
intro 2058
* 5 17
= 1 869
= 1694 0
refl 5
law 2063
subst 629 5 0 1271 2064
spec 49 17 1271
subst 2062 0 5 2065 2066
refl 2060
law 2068
subst 2061 2060 0 2067 2069
spec 94 1 1271
subst 297 0 2060 2070 2071
mp 873 1271 2072
intro 2073
mp 1820 2059 2074
intro 2075
dne 2076
intro 2077
intro 2078
intro 2079
gen 2080
gen 2081
gen 2082
gen 2083
gen 2084
mp 881 1819 2085
intro 2086
= 1591 148
imp 2088 86
all 2089
imp 2090 86
spec 2089 1 1271
* 465 5
= 2093 1
* 114 67
* 129 150
= 2096 235
refl 2095
law 2098
subst 2097 67 5 1271 2099
* 1 869
= 1 2096
= 2096 1
* 114 1692
* 129 1866
= 2105 1
* 1 406
* 5 465
= 2108 56
refl 2107
law 2110
subst 2109 406 869 1290 2111
* 1694 17
* 1701 1
* 5 235
= 2114 2115
spec 83 1 1271
spec 82 114 2117
spec 2116 17 2118
* 262 17
* 233 114
= 2121 1694
refl 2120
law 2123
subst 2122 262 1694 1803 2124
= 1 2121
* 129 56
= 2001 2127
* 303 1
* 302 56
= 2129 2130
all 2131
spec 83 114 1271
spec 2132 1 2133
spec 2128 17 2134
subst 2126 2120 2104 2135 2124
subst 2106 2120 2113 2125 2136
subst 2106 2113 2107 2119 2137
subst 2106 2107 2101 2112 2138
subst 2097 67 1692 1697 2099
subst 2103 2104 2101 2139 2140
subst 2102 2095 2101 2141 2099
* 869 1
* 372 5
= 2144 1
* 17 1694
* 114 1701
= 2147 1
* 1692 114
* 1866 1
* 5 262
= 2150 2151
spec 82 17 2117
spec 2152 114 2153
* 67 114
* 150 129
= 2156 1287
refl 2155
law 2158
subst 2157 67 1692 1697 2159
= 1 2156
* 150 1
* 114 56
= 2162 2163
all 2128
spec 83 17 1271
spec 2165 1 2166
spec 2164 114 2167
subst 2161 2155 2146 2168 2159
subst 2148 2155 2149 2160 2169
subst 2148 2149 2101 2154 2170
* 17 262
* 114 233
= 2173 262
refl 2172
law 2175
subst 2174 262 1694 1803 2176
* 372 1
* 114 235
= 2178 2179
spec 2165 114 2166
spec 2180 1 2181
subst 2145 2172 2146 2177 2182
subst 2145 2146 2101 2171 2183
= 2093 61
refl 407
law 2186
subst 2185 406 869 1290 2187
subst 2094 2143 2101 2184 2188
subst 2094 2101 2095 2142 2189
subst 2094 2095 150 2100 2190
mp 408 2092 2191
intro 2192
mp 2091 1271 2193
intro 2194
gen 2195
mp 296 1271 2196
intro 2197
dne 2198
intro 2199
gen 2200
gen 2201
gen 2202
mp 837 2087 2203
intro 2204
= 235 17
imp 2206 86
all 2207
imp 2208 86
= 306 114
imp 2210 86
all 2211
imp 2212 86
= 2127 17
spec 2211 56 1271
* 302 66
= 2216 1
* 1476 5
= 2218 1
= 2218 61
refl 2001
law 2221
subst 2220 233 114 1271 2222
subst 2219 262 17 1271 2223
= 1 2218
* 302 67
= 1599 2226
* 370 1
* 369 56
= 2228 2229
all 2230
spec 83 129 1271
spec 2231 5 2232
spec 2227 1 2233
subst 2225 2001 2127 2234 2222
subst 2217 2001 17 2224 2235
mp 2214 2215 2236
intro 2237
mp 2213 1271 2238
intro 2239
gen 2240
mp 265 1271 2241
intro 2242
dne 2243
mp 2209 1271 2244
intro 2245
gen 2246
mp 265 1271 2247
intro 2248
dne 2249
intro 2250
intro 2251
gen 2252
gen 2253
gen 2254
mp 833 2205 2255
intro 2256
= 25 17
imp 2258 86
all 2259
imp 2260 86
= 115 114
imp 2262 86
all 2263
imp 2264 86
imp 720 663
all 2266
imp 2267 86
imp 567 2268
imp 2269 86
imp 2270 86
imp 662 2271
imp 2272 86
imp 2273 86
all 2274
imp 2275 86
imp 2265 2276
= 25 129
imp 2278 86
all 2279
imp 2280 86
imp 2281 822
all 2282
spec 825 5 1271
spec 2283 5 2284
spec 2277 1 2285
spec 99 5 1271
mp 2261 2286 2287
gen 2288
gen 2289
mp 828 2257 2290
intro 2291
= 25 459
imp 2293 86
all 2294
imp 2295 86
imp 2296 822
all 2297
all 2298
imp 825 2299
all 2300
= 25 0
imp 2302 86
all 2303
imp 2304 86
imp 2305 822
all 2306
all 2307
ind 825
imp 658 568
all 2310
imp 2311 86
imp 89 2312
imp 2313 86
imp 2314 86
imp 567 2315
imp 2316 86
spec 820 1 1271
= 67 17
imp 2319 86
all 2320
imp 2321 86
imp 658 658
imp 567 2323
all 2324
imp 2325 86
imp 2322 2326
imp 2327 86
imp 2328 86
imp 297 2329
imp 2330 86
spec 260 5 1271
mp 2305 2332 1271
subst 629 5 0 2333 2064
spec 576 1 1271
subst 2331 0 5 2334 2335
mp 2317 2318 2336
intro 2337
intro 2338
gen 2339
gen 2340
mp 2308 2309 2341
= 1 5
imp 404 2343
= 612 17
imp 2345 86
all 2346
imp 2347 86
imp 2348 86
imp 537 2349
imp 2350 86
imp 498 2351
imp 2352 86
imp 2344 2353
imp 2354 86
imp 2355 86
all 2356
spec 650 1 1271
spec 649 5 2358
imp 809 86
all 2360
imp 2361 86
imp 737 86
all 2363
= 8 129
imp 2365 86
all 2366
imp 2367 86
= 25 302
imp 2369 86
all 2370
imp 2371 86
imp 2372 822
= 25 369
imp 2374 86
all 2375
imp 2376 86
imp 2377 822
all 2378
spec 2379 1 1271
spec 2373 17 2380
= 7 437
imp 2382 86
all 2383
imp 2384 86
spec 653 1 1271
spec 652 114 2386
= 115 437
imp 2388 86
all 2389
imp 2390 86
= 130 5
imp 2392 86
all 2393
imp 2394 86
imp 2395 188
imp 789 2396
= 460 17
imp 2398 86
all 2399
imp 2400 86
= 460 5
imp 2402 86
all 2403
imp 2404 86
imp 110 2405
imp 2401 2406
all 2407
spec 127 195 1271
spec 2408 17 2409
spec 2397 459 2410
mp 2352 1271 1271
intro 2412
intro 2413
mp 2354 1271 2414
intro 2415
dne 2416
= 0 17
imp 2418 86
= 2 114
imp 2420 86
all 2421
imp 2422 86
imp 1612 427
imp 104 2424
spec 212 0 1271
spec 2425 17 2426
spec 104 17 1271
mp 2423 2427 2428
refl 0
law 2430
subst 193 0 17 1271 2431
mp 404 1271 2432
intro 2433
mp 2419 2429 2434
mp 498 2417 2435
mp 537 1271 1271
intro 2437
intro 2438
mp 2350 2436 2439
intro 2440
dne 2441
mp 537 2411 2442
mp 2391 2443 1271
mp 2385 2387 2444
mp 2368 2381 2445
imp 849 721
all 2447
imp 2448 86
imp 662 2449
imp 2450 86
imp 2451 86
imp 720 2452
imp 2453 86
imp 2454 86
all 2455
imp 2456 86
spec 2455 1 1271
= 17 114
imp 1470 2459
+ 306 114
= 2461 129
imp 2462 86
all 2463
imp 2464 86
imp 2465 86
imp 464 2466
imp 2467 86
imp 885 2468
imp 2469 86
imp 2460 2470
imp 2471 86
imp 849 567
imp 662 2473
all 2474
imp 2475 86
imp 720 2476
imp 2477 86
imp 2478 86
imp 658 2479
imp 2480 86
imp 2481 2454
imp 2472 2482
= 5 129
imp 2006 2484
= 171 369
imp 2486 86
all 2487
imp 2488 86
+ 373 17
= 2490 302
imp 2491 86
all 2492
imp 2493 86
imp 2494 86
imp 2489 2495
imp 2496 86
imp 913 2497
imp 2498 86
imp 2485 2499
imp 2500 86
imp 939 567
imp 658 2502
all 2503
imp 2504 86
imp 849 2505
imp 2506 86
imp 2507 86
imp 567 2508
imp 2509 86
imp 939 2473
all 2511
imp 2512 86
imp 720 2513
imp 2514 86
imp 2515 86
imp 849 2516
imp 2517 86
imp 2510 2518
imp 2501 2519
all 2520
= 369 0
imp 2522 780
= 171 915
imp 2524 86
all 2525
imp 2526 86
+ 919 17
= 2528 114
imp 2529 86
all 2530
imp 2531 86
imp 2532 86
imp 2527 2533
imp 2534 86
imp 982 2535
imp 2536 86
imp 2523 2537
imp 2538 86
imp 1004 567
imp 658 2540
all 2541
imp 2542 86
imp 939 2543
imp 2544 86
imp 2545 86
imp 567 2546
imp 2547 86
imp 1004 672
all 2549
imp 2550 86
imp 658 2551
imp 2552 86
imp 2553 86
imp 939 2554
imp 2555 86
imp 2548 2556
imp 2539 2557
all 2558
all 2559
spec 814 114 1271
spec 2560 17 2561
spec 2521 5 2562
spec 2483 1 2563
mp 801 2564 1271
mp 737 2565 1271
mp 809 2458 2566
intro 2567
mp 2457 1271 2568
intro 2569
gen 2570
mp 2364 2446 2571
intro 2572
dne 2573
mp 2362 1271 2574
intro 2575
gen 2576
mp 2357 2359 2577
intro 2578
dne 2579
mp 822 1271 2580
intro 2581
subst 2331 0 5 2065 2335
mp 2317 2318 2583
intro 2584
mp 822 1271 2585
intro 2586
mp 1820 2582 2587
intro 2588
dne 2589
intro 2590
gen 2591
gen 2592
intro 2593
gen 2594
mp 2301 2342 2595
mp 826 2292 2596
intro 2597
imp 720 2473
all 2599
imp 2600 86
imp 720 2601
imp 2602 86
imp 2603 86
imp 662 2604
imp 2605 86
imp 2606 2454
imp 849 663
all 2608
imp 2609 86
imp 567 2610
imp 2611 86
imp 2612 86
imp 720 2613
imp 2614 86
imp 658 2473
all 2616
imp 2617 86
imp 720 2618
imp 2619 86
imp 2620 86
imp 567 2621
imp 2622 86
imp 2615 2623
all 2624
spec 683 17 1271
spec 2625 114 2626
spec 2607 1 2627
+ 129 306
= 685 2629
imp 2630 86
all 2631
imp 2632 86
imp 2633 86
all 2634
imp 2635 86
+ 129 370
+ 302 373
= 2637 2638
imp 2639 86
all 2640
imp 2641 86
imp 2642 86
all 2643
imp 2644 86
imp 2481 2606
imp 2645 2646
+ 302 916
+ 114 919
= 2648 2649
imp 2650 86
all 2651
imp 2652 86
imp 2653 86
all 2654
imp 2655 86
imp 720 2502
all 2657
imp 2658 86
imp 849 2659
imp 2660 86
imp 2661 86
imp 662 2662
imp 2663 86
imp 2664 2510
imp 2656 2665
all 2666
+ 129 985
+ 114 988
= 2668 2669
imp 2670 86
all 2671
imp 2672 86
imp 2673 86
all 2674
imp 2675 86
imp 662 2540
all 2677
imp 2678 86
imp 939 2679
imp 2680 86
imp 2681 86
imp 658 2682
imp 2683 86
imp 2684 2548
imp 2676 2685
all 2686
all 2687
spec 742 114 1271
spec 2688 5 2689
spec 2667 17 2690
spec 2647 1 2691
imp 1470 610
+ 306 5
= 2694 129
imp 2695 86
all 2696
imp 2697 86
imp 2698 86
imp 474 2699
imp 2700 86
imp 885 2701
imp 2702 86
imp 2693 2703
imp 2704 86
+ 17 370
= 2706 2638
imp 2707 86
all 2708
imp 2709 86
imp 2710 86
all 2711
imp 2712 86
imp 2705 2713
= 1 129
imp 493 2715
= 635 302
imp 2717 86
all 2718
imp 2719 86
imp 2720 86
imp 433 2721
imp 2722 86
imp 634 2723
imp 2724 86
imp 2716 2725
imp 2726 86
+ 369 262
= 285 2728
imp 2729 86
all 2730
imp 2731 86
imp 2732 86
all 2733
imp 2734 86
imp 2727 2735
all 2736
spec 777 17 1271
spec 2737 114 2738
spec 2714 5 2739
mp 801 2740 1271
mp 2636 2692 2741
mp 737 2742 1271
mp 729 2628 2743
intro 2744
intro 2745
gen 2746
gen 2747
gen 2748
gen 2749
mp 815 2598 2750
intro 2751
imp 527 86
all 2753
= 538 302
imp 2755 86
imp 537 2756
imp 2757 86
imp 2758 86
all 2759
imp 2760 86
imp 634 2761
imp 2762 86
imp 744 2763
imp 2764 86
imp 2765 86
all 2766
imp 2767 86
spec 752 17 1271
spec 2768 5 2769
+ 302 235
= 234 2771
imp 2772 86
all 2773
imp 2774 86
imp 2775 86
all 2776
imp 2777 86
spec 2776 1 1271
+ 5 67
* 17 0
+ 114 2781
= 2780 2782
spec 769 0 1271
= 285 1
+ 150 17
= 2786 1
* 114 0
+ 129 2788
= 1 2789
= 2789 1
+ 114 0
add0 114
law 2793
= 2789 130
mul0 17
law 2796
refl 2782
law 2798
subst 2795 2781 0 2797 2799
subst 2791 2792 114 2794 2800
subst 2790 2782 114 2801 2799
= 5 114
imp 404 2803
= 171 114
imp 2805 86
all 2806
imp 2807 86
+ 262 17
= 2809 129
imp 2810 86
all 2811
imp 2812 86
imp 2813 86
imp 2808 2814
imp 2815 86
imp 498 2816
imp 2817 86
imp 2804 2818
imp 2819 86
imp 779 493
= 149 302
imp 2822 86
imp 474 2823
imp 2824 86
imp 2825 86
all 2826
imp 2827 86
imp 785 2828
imp 2829 86
imp 2821 2830
imp 2831 86
imp 779 2715
+ 235 5
= 2834 302
imp 2835 86
all 2836
imp 2837 86
imp 2838 86
imp 502 2839
imp 2840 86
imp 785 2841
imp 2842 86
imp 2833 2843
imp 2844 86
imp 2845 517
imp 2832 2846
= 1477 369
imp 2848 86
imp 1475 2849
imp 2850 86
imp 2851 86
all 2852
imp 2853 86
imp 885 2854
imp 2855 86
imp 1471 2856
imp 2857 86
imp 1470 1617
= 2694 369
imp 2860 86
all 2861
imp 2862 86
imp 2863 86
imp 474 2864
imp 2865 86
imp 885 2866
imp 2867 86
imp 2859 2868
imp 2869 86
imp 2870 476
imp 2858 2871
all 2872
= 1 369
imp 404 2874
= 612 915
imp 2876 86
all 2877
imp 2878 86
imp 2879 86
imp 537 2880
imp 2881 86
imp 498 2882
imp 2883 86
imp 2875 2884
imp 2885 86
imp 2886 949
imp 1418 2887
all 2888
all 2889
spec 765 114 1271
spec 2890 17 2891
spec 2873 1 2892
spec 2847 5 2893
mp 527 2894 1271
mp 2820 2895 1271
subst 2787 114 2782 2802 2896
+ 1692 5
= 1 2786
= 2786 42
refl 635
law 2901
subst 2900 67 1692 1697 2902
subst 2899 635 2898 2903 2902
+ 5 1692
= 25 42
spec 15 5 1271
spec 2906 1692 2907
= 285 25
refl 2780
law 2910
subst 2909 67 1692 1697 2911
subst 2785 2905 2898 2908 2912
subst 2785 2898 635 2904 2913
subst 2785 635 2782 2897 2914
mp 2783 2784 2915
intro 2916
mp 771 2779 2917
intro 2918
mp 2778 1271 2919
intro 2920
gen 2921
mp 2754 2770 2922
intro 2923
dne 2924
intro 2925
gen 2926
gen 2927
gen 2928
mp 778 2752 2929
intro 2930
= 1437 302
imp 2932 86
imp 474 2933
imp 2934 86
imp 2935 86
all 2936
imp 2937 86
imp 785 2938
imp 2939 86
imp 1436 2940
imp 2941 86
imp 2845 507
imp 2942 2943
imp 785 2944
imp 2870 479
imp 2858 2946
imp 885 2947
all 2948
imp 2886 952
imp 1418 2950
imp 498 2951
all 2952
all 2953
spec 759 114 1271
spec 2954 17 2955
spec 2949 5 2956
spec 2945 1 2957
mp 498 2958 2435
mp 514 2959 1271
mp 623 2960 1271
mp 539 1271 1271
intro 2962
intro 2963
mp 541 2961 2964
intro 2965
dne 2966
mp 539 1271 2967
intro 2968
+ 406 5
= 2970 1
mp 611 1271 1271
intro 2972
intro 2973
mp 622 1271 2974
intro 2975
dne 2976
mp 404 2977 1271
spec 3 1 1271
= 2970 13
= 406 1
* 0 5
spec 49 5 1271
= 406 1692
subst 2984 17 0 1271 1686
subst 2981 2982 0 2983 2985
refl 538
law 2987
subst 2980 66 0 2986 2988
subst 2971 2 1 2979 2989
subst 2971 1 114 2978 2990
mp 539 1271 2991
intro 2992
mp 405 2969 2993
intro 2994
dne 2995
intro 2996
intro 2997
gen 2998
gen 2999
gen 3000
gen 3001
mp 766 2931 3002
intro 3003
mp 511 1271 1271
intro 3005
intro 3006
mp 513 1271 3007
intro 3008
dne 3009
mp 498 3010 1271
= 2970 129
imp 3012 86
imp 789 3013
imp 3014 86
= 790 302
imp 3016 86
all 3017
imp 3018 86
imp 3019 86
imp 789 3020
imp 3021 86
imp 464 3017
imp 3023 86
* 302 129
+ 3025 1
= 3026 369
imp 3027 86
imp 1475 3028
imp 3029 86
= 114 1
imp 780 86
imp 3031 3032
= 171 302
imp 3034 86
all 3035
imp 3036 86
+ 465 5
= 3038 302
imp 3039 86
imp 3037 3040
imp 3041 86
= 460 369
imp 3043 86
all 3044
imp 3045 86
+ 3025 17
= 3047 369
imp 3048 86
imp 3046 3049
imp 3050 86
= 1665 369
imp 3052 86
imp 1475 3053
imp 3054 86
= 129 5
imp 3056 482
imp 3057 86
imp 3055 3058
imp 3051 3059
= 438 915
imp 3061 86
all 3062
imp 3063 86
+ 1292 114
= 3065 915
imp 3066 86
imp 3064 3067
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
imp 3031 86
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
spec 3060 17 3154
mp 3042 3155 1271
mp 3024 3156 1271
mp 780 1271 1271
intro 3158
intro 3159
mp 3033 3157 3160
intro 3161
dne 3162
subst 3030 5 17 3163 1271
intro 3164
mp 464 1271 1271
mp 3016 3166 1271
intro 3167
mp 3024 3165 3168
mp 470 1271 3169
intro 3170
gen 3171
mp 3018 1271 3172
intro 3173
dne 3174
intro 3175
mp 3019 1271 1271
intro 3177
intro 3178
mp 3021 1271 3179
intro 3180
dne 3181
mp 3019 3176 3182
intro 3183
mp 789 1271 1271
intro 3185
intro 3186
mp 3021 1271 3187
intro 3188
dne 3189
mp 789 3184 3190
intro 3191
imp 779 2484
imp 785 3022
imp 3194 86
imp 3193 3195
mp 3194 1271 1271
intro 3197
intro 3198
mp 3196 1271 3199
intro 3200
dne 3201
mp 785 3202 1271
mp 3022 3192 3203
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
mp 3015 1271 3222
intro 3223
gen 3224
mp 509 3011 3225
intro 3226
dne 3227
intro 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
gen 3234
mp 760 3004 3235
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
spec 2425 1 2426
spec 104 1 1271
mp 104 3251 3252
subst 193 0 1 1271 2431
mp 193 1271 3254
intro 3255
mp 1612 3253 3256
mp 427 3250 3257
imp 2754 86
imp 479 86
all 3260
imp 3261 86
imp 785 3262
imp 3263 86
imp 1646 3264
imp 3265 86
imp 3266 86
all 3267
imp 3268 86
spec 3267 5 1271
imp 507 2942
imp 479 2858
all 3272
imp 952 1418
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
intro 2431
mp 3299 1271 3314
spec 1613 1 1614
mp 427 3316 1271
refl 1
law 3318
subst 2343 1 0 1271 3319
mp 1611 3317 3320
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
= 2648 3448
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
= 1291 2669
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
mp 2645 3593 3632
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
= 2637 3656
imp 3657 86
all 3658
imp 3659 86
imp 3660 86
all 3661
imp 3662 86
+ 129 919
= 2648 3664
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
* 1977 5
+ 129 3695
* 915 114
* 3697 17
+ 302 3698
= 3699 1
+ 302 1977
= 3701 1
= 2637 1
+ 114 1978
* 3697 5
+ 129 3705
= 3706 1
* 1 1719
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
* 369 1692
* 915 1866
= 3722 1
* 1 1977
* 5 3697
= 3725 56
* 1 915
= 919 3727
spec 63 369 1271
spec 3728 17 3729
refl 3724
law 3731
subst 3726 1977 1719 3730 3732
* 1 369
* 3734 17
* 5 915
* 3736 1
* 5 919
= 3737 3738
spec 82 369 2117
spec 3739 17 3740
* 373 17
* 916 114
= 3743 1694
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
subst 3764 67 1692 1697 3766
subst 3720 3721 3708 3763 3767
refl 3691
law 3769
subst 3719 3690 3708 3768 3770
subst 3713 3714 3709 3718 3771
subst 3712 3691 3709 3772 3770
= 3706 130
= 3705 1
* 1719 1
* 1337 5
= 3777 1
* 17 3734
* 114 3736
= 3780 1
* 1692 369
spec 2152 369 2153
* 67 369
* 150 915
= 3785 3727
refl 3784
law 3787
subst 3786 67 1692 1697 3788
= 1 3785
spec 2164 369 2167
subst 3790 3784 3779 3791 3788
subst 3781 3784 3782 3789 3792
subst 3781 3782 3708 3783 3793
* 17 373
* 114 916
= 3796 262
refl 3795
law 3798
subst 3797 373 3734 3745 3799
* 1337 1
* 114 919
= 3801 3802
spec 2165 369 2166
spec 3803 1 3804
subst 3778 3795 3779 3800 3805
subst 3778 3779 3708 3794 3806
= 3705 61
refl 1978
law 3809
subst 3808 1977 1719 3730 3810
subst 3775 3776 3708 3807 3811
refl 3704
law 3813
subst 3774 1978 3708 3812 3814
subst 3707 3714 3709 3718 3815
subst 3707 3709 3691 3773 3816
+ 129 61
= 2637 3818
= 1 3697
refl 1977
law 3821
subst 3820 1977 302 1271 3822
refl 316
law 3824
subst 3819 302 1977 3823 3825
subst 3703 3704 3691 3817 3826
subst 3702 316 3691 3827 1271
+ 302 1692
= 3699 3829
refl 3696
law 3831
subst 3830 1977 302 1271 3832
subst 3700 315 3691 3828 3833
* 5 1719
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
* 1719 5
* 1337 17
= 3847 1
* 5 369
* 17 3849
* 114 1739
= 3851 1
* 2060 369
= 2143 2172
all 2164
spec 83 5 1271
spec 3855 17 3856
spec 3854 369 3857
* 66 369
* 406 915
= 3860 3727
spec 1695 5 1696
refl 3859
law 3863
subst 3861 66 2060 3862 3864
= 1 3860
= 407 2095
spec 2165 5 2166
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
= 3698 1692
refl 3695
law 3885
subst 3884 1977 1719 3730 3886
subst 3845 3846 3835 3883 3887
subst 3844 3695 3835 3888 3832
subst 3700 3838 3836 3843 3889
subst 3837 3696 3836 3890 3832
= 3682 3839
= 3681 1
* 369 2060
* 915 869
= 3895 1
* 5 1977
* 17 3697
= 3898 67
refl 3897
law 3900
subst 3899 1977 1719 3730 3901
* 3849 17
* 1739 1
* 17 919
= 3904 3905
spec 3855 369 3856
spec 3906 17 3907
* 370 17
* 3874 114
= 3910 1694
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
subst 3925 66 2060 3862 3927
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
+ 2648 3874
+ 369 4015
+ 4024 3116
= 4025 1
+ 3664 3874
+ 302 985
+ 4028 3116
= 4029 1
+ 1739 129
+ 3727 4031
* 984 137
+ 302 4033
= 1 4034
= 4034 1
+ 3727 1739
+ 129 4037
* 5 984
+ 4039 1335
+ 302 4040
= 4041 1
+ 129 1739
+ 3727 4043
+ 302 1335
+ 4039 4045
+ 4039 1
= 4046 4047
spec 3841 1739 3842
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
spec 4055 1739 4062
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
subst 4076 3874 1739 4080 4082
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
+ 4116 1739
+ 4039 302
+ 4118 1335
= 4119 1
+ 4118 1
= 4121 4054
+ 1782 5
+ 4123 1
+ 1782 8
= 4124 4125
all 4126
spec 23 3727 1271
spec 4127 129 4128
spec 4122 1739 4129
subst 4120 4044 4032 4052 4130
+ 4116 3874
+ 4118 3116
= 4133 4121
refl 4132
law 4135
subst 4134 3874 1739 4080 4136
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
subst 4153 2648 3664 1271 4155
subst 4026 4027 4007 4152 4156
+ 1739 302
+ 3736 4158
= 1 4025
+ 3736 302
+ 4161 1739
+ 1760 369
+ 4163 1335
= 4164 1
+ 302 1739
+ 3736 4166
+ 369 1335
+ 1760 4168
+ 1760 1
= 4169 4170
+ 1 369
= 4057 4172
spec 15 302 1271
spec 4173 1739 4174
refl 4167
law 4176
subst 4171 4166 4158 4175 4177
+ 4163 1
+ 1760 4057
= 4179 4180
+ 1355 5
+ 4182 1
+ 1355 8
= 4183 4184
all 4185
spec 23 3736 1271
spec 4186 302 4187
spec 4181 1739 4188
subst 4165 4167 4159 4178 4189
+ 4161 3874
+ 4163 3116
= 4192 4179
refl 4191
law 4194
subst 4193 3874 1739 4080 4195
= 4024 1
+ 302 3736
spec 4173 3736 4174
= 4024 4057
spec 4078 5 4079
refl 2648
law 4202
subst 4200 916 3736 4201 4203
subst 4197 4198 4161 4199 4204
subst 4153 2648 4161 4205 4155
subst 4026 4191 4162 4196 4206
subst 4026 4162 4159 4190 4207
subst 4160 4023 4159 4208 4155
+ 4158 3736
+ 1335 369
+ 4211 1760
= 4212 1
+ 1739 4161
+ 1335 4170
+ 1335 1
+ 1760 4216
= 4215 4217
+ 1105 8
+ 1105 1
+ 5 4220
= 4219 4221
all 4222
spec 34 1739 1271
spec 4223 3736 4224
spec 4218 302 4225
+ 1739 4198
+ 369 1760
+ 1335 4228
= 4229 4216
refl 4227
law 4231
subst 4230 4198 4161 4199 4232
+ 4211 1
+ 1335 4057
= 4234 4235
+ 1105 5
+ 4237 1
= 4238 4219
all 4239
spec 23 1739 1271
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
subst 4255 3874 1739 4080 4257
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
+ 1337 369
+ 3736 4272
= 1 4016
+ 4272 3736
+ 1109 915
+ 4276 1760
= 4277 1
+ 3736 369
+ 1337 4279
+ 1109 4170
+ 1109 1
+ 1760 4282
= 4281 4283
* 302 1042
+ 4285 8
+ 4285 1
+ 5 4287
= 4286 4288
all 4289
spec 34 1337 1271
spec 4290 3736 4291
spec 4284 369 4292
+ 369 3736
+ 1337 4294
+ 915 1760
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
spec 23 1337 1271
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
+ 369 1337
spec 4301 1337 4302
= 4014 4299
spec 4078 114 4079
refl 4011
law 4330
subst 4328 3697 1337 4329 4331
subst 4325 4326 4272 4327 4332
subst 4267 4011 4272 4333 4269
subst 4017 4319 4275 4324 4334
subst 4017 4275 4273 4318 4335
subst 4274 4012 4273 4336 4269
+ 3736 1337
+ 369 4338
+ 1760 1109
+ 915 4340
= 4341 1
+ 3736 4326
+ 915 1109
+ 1760 4344
= 4345 4170
refl 4343
law 4347
subst 4346 4326 4272 4327 4348
+ 915 4170
+ 1760 4299
= 4350 4351
+ 984 8
+ 984 1
+ 5 4354
= 4353 4355
all 4356
spec 34 369 1271
spec 4357 3736 4358
spec 4352 1337 4359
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
+ 1760 4013
= 4371 4170
refl 4370
law 4373
subst 4372 3697 1337 4329 4374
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
imp 2405 4527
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
spec 2906 51 2907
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
imp 188 2405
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
imp 2845 86
all 4643
imp 4644 86
spec 4643 1 1271
imp 507 2845
imp 479 2870
all 4648
imp 952 2886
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
intro 2064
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
spec 1613 17 1614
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
mp 541 1271 2439
intro 4722
dne 4723
mp 537 4721 4724
mp 498 4704 4725
refl 17
law 4727
subst 610 17 0 1271 4728
mp 2418 4726 4729
intro 4730
dne 4731
intro 4732
mp 611 1271 4733
mp 537 1271 4724
spec 614 5 1271
mp 541 1271 2964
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
imp 2761 86
all 4759
imp 4760 86
subst 629 5 195 1271 2064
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
imp 2385 4783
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
imp 2385 4922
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
imp 2405 4974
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
mp 94 1271 2071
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
imp 1646 5112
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
imp 2821 5123
imp 5124 86
imp 1470 404
* 302 114
+ 5127 1
= 5128 129
imp 5129 86
imp 1475 5130
imp 5131 86
imp 5132 86
all 5133
imp 5134 86
imp 885 5135
imp 5136 86
imp 5126 5137
imp 5138 86
= 1665 129
imp 5140 86
imp 1475 5141
imp 5142 86
imp 5143 86
all 5144
imp 5145 86
imp 885 5146
imp 5147 86
imp 1664 5148
imp 5149 86
imp 5150 481
imp 5139 5151
imp 2006 493
+ 1977 1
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
imp 2006 193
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
= 1477 129
imp 5217 86
imp 1475 5218
imp 5219 86
imp 5220 86
all 5221
imp 5222 86
imp 885 5223
imp 5224 86
imp 1471 5225
imp 5226 86
imp 5107 5227
imp 5143 5165
all 5229
imp 2758 5191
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
spec 2425 114 2426
spec 104 114 1271
mp 5243 5244 5245
subst 193 0 114 1271 2431
mp 779 1271 5247
intro 5248
mp 5239 5246 5249
mp 785 1271 5250
+ 233 0
= 5252 1
subst 2015 262 1694 1803 2017
+ 1694 0
add0 1694
law 5256
= 5252 4617
refl 5212
law 5259
subst 5258 262 1694 1803 5260
subst 5253 5255 1694 5257 5261
subst 5253 1694 262 5254 5262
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
= 2982 1
= 2982 61
refl 114
law 5279
subst 2715 114 0 1271 5280
refl 48
law 5282
subst 5278 0 114 5281 5283
subst 5277 262 17 1271 5284
= 1 2982
spec 49 1 1271
subst 5286 48 0 5287 5283
subst 5276 0 48 5288 2983
subst 5276 48 17 5285 5289
= 148 1692
subst 5291 114 0 1271 5270
subst 5102 2982 17 5290 5292
mp 5101 1271 5293
intro 5294
mp 1590 5274 5295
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
mp 498 3010 2435
mp 2829 1271 1271
intro 5327
intro 5328
mp 2831 1271 5329
intro 5330
dne 5331
mp 785 5332 5250
= 114 17
imp 5334 189
= 5128 369
imp 5336 86
imp 1475 5337
imp 5338 86
= 129 114
imp 5340 482
imp 5341 86
imp 5339 5342
imp 3051 5343
spec 3085 17 3153
spec 5344 1 5345
mp 3042 5346 1271
mp 2825 5347 1271
mp 5334 1271 1271
intro 5349
intro 5350
mp 5335 5348 5351
intro 5352
dne 5353
intro 5354
mp 2822 1271 1271
intro 5356
intro 5357
mp 2824 1271 5358
intro 5359
dne 5360
mp 2822 5355 5361
intro 5362
mp 474 1271 1271
intro 5364
intro 5365
mp 2824 1271 5366
intro 5367
dne 5368
mp 474 5363 5369
intro 5370
mp 2825 5371 1271
mp 5334 1271 5372
intro 5373
gen 5374
mp 2827 5333 5375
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
subst 2343 1 0 5399 3319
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
mp 2423 5434 2428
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
imp 5489 2368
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
subst 1617 129 17 5592 1632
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
+ 1694 17
= 5635 915
imp 5636 86
imp 2405 5637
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
+ 1301 129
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
imp 2405 5951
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
imp 2343 86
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
subst 2343 1 5 1271 3319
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
mp 1590 6081 1271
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
* 3025 17
= 6102 1
subst 6103 148 864 1304 1271
* 5 372
= 1 6102
* 918 17
= 6107 1
* 129 859
= 6109 1
* 1866 129
* 864 1
* 17 235
= 6112 6113
spec 3855 114 3856
spec 6114 129 6115
= 6100 1301
spec 1288 5 1289
refl 2156
law 6119
subst 6117 150 1866 6118 6120
= 1 6100
* 129 67
= 6098 6123
spec 2132 5 2133
spec 6124 129 6125
subst 6122 2156 2147 6126 6120
subst 6110 2156 6111 6121 6127
subst 6110 6111 6105 6116 6128
* 129 1476
= 6130 235
spec 1302 5 1303
refl 2173
law 6133
subst 6131 233 1701 6132 6134
* 918 1
* 129 306
= 6136 6137
spec 2132 129 2133
spec 6138 5 6139
subst 6108 2173 2147 6135 6140
subst 6108 2147 6105 6129 6141
= 6102 1692
spec 1302 114 1303
refl 2093
law 6145
subst 6143 465 372 6144 6146
subst 6103 2144 6105 6142 6147
subst 6106 2093 6105 6148 6146
subst 6101 6111 6105 6116 6121
subst 6101 6105 2093 6149 6150
subst 6101 2093 864 6104 6151
subst 6099 129 195 1271 6152
mp 6084 6097 6153
mp 5101 1271 6154
intro 6155
gen 6156
mp 6080 6082 6157
intro 6158
dne 6159
mp 294 6077 6160
intro 6161
mp 266 1271 6162
intro 6163
gen 6164
mp 410 1271 6165
intro 6166
dne 6167
intro 6168
intro 6169
gen 6170
gen 6171
gen 6172
mp 416 6076 6173
intro 6174
imp 134 86
= 115 129
imp 6177 86
all 6178
= 3839 5
imp 6180 86
all 6181
imp 6182 86
imp 6183 86
= 8 302
imp 6185 86
all 6186
imp 6187 86
imp 6184 6188
spec 208 114 1271
spec 6189 17 6190
mp 6176 6191 1271
= 3373 2728
imp 6193 86
all 6194
imp 6195 86
imp 6196 86
all 6197
imp 6198 86
imp 6199 297
imp 297 6199
imp 6201 86
imp 6200 6202
= 130 302
+ 369 233
+ 915 235
= 6205 6206
imp 6207 86
all 6208
imp 6209 86
imp 6210 86
all 6211
imp 6212 86
imp 6213 274
imp 274 6213
imp 6215 86
imp 6214 6216
imp 6217 86
imp 6204 6218
+ 915 303
= 6220 316
imp 6221 86
all 6222
imp 6223 86
imp 6224 86
all 6225
imp 6226 86
imp 6227 357
imp 357 6227
imp 6229 86
imp 6228 6230
imp 6231 86
imp 6180 6232
all 6233
imp 3663 1921
imp 1921 3663
imp 6236 86
imp 6235 6237
imp 6238 86
imp 107 6239
all 6240
all 6241
spec 366 5 1271
spec 6242 114 6243
spec 6234 129 6244
spec 6219 1 6245
mp 6177 6246 1271
mp 6201 1271 1271
intro 6248
intro 6249
mp 6203 6247 6250
intro 6251
dne 6252
imp 1324 274
spec 6254 1 1271
+ 918 916
+ 914 919
= 6256 6257
imp 6258 86
all 6259
imp 6260 86
imp 6261 86
all 6262
imp 6263 86
imp 6264 385
imp 385 6264
imp 6266 86
imp 6265 6267
+ 869 67
= 6269 864
+ 372 1
= 6271 368
+ 987 985
+ 983 988
= 6273 6274
imp 6275 86
all 6276
imp 6277 86
imp 6278 86
all 6279
imp 6280 86
= 919 5
imp 6282 86
all 6283
imp 6284 86
imp 6281 6285
imp 6285 6281
imp 6287 86
imp 6286 6288
imp 6289 86
imp 6272 6290
+ 918 1
= 6292 5
+ 1045 1043
+ 114 1046
= 6294 6295
imp 6296 86
all 6297
imp 6298 86
imp 6299 86
all 6300
imp 6301 86
= 988 5
imp 6303 86
all 6304
imp 6305 86
imp 6302 6306
imp 6306 6302
imp 6308 86
imp 6307 6309
imp 6310 86
imp 6293 6311
all 6312
+ 129 1107
+ 114 1110
= 6314 6315
imp 6316 86
all 6317
imp 6318 86
imp 6319 86
all 6320
imp 6321 86
= 1046 5
imp 6323 86
all 6324
imp 6325 86
imp 6322 6326
imp 6326 6322
imp 6328 86
imp 6327 6329
imp 6330 86
imp 107 6331
all 6332
all 6333
spec 366 302 1271
spec 6334 869 6335
spec 6313 864 6336
spec 6291 67 6337
+ 372 150
= 6339 1
* 17 115
* 114 4495
= 6342 262
refl 6341
law 6344
subst 6343 115 129 1271 6345
+ 1692 869
= 1 6342
= 6342 1
* 17 4103
+ 5 129
* 114 6351
= 6352 1
+ 67 869
+ 150 372
+ 1 372
= 6355 6356
refl 6354
law 6358
subst 6357 67 1692 1697 6359
* 114 8
+ 150 262
= 6361 6362
* 129 8
+ 233 235
= 6364 6365
all 6366
spec 71 17 1271
spec 6367 1 6368
spec 6363 114 6369
subst 6353 6354 6347 6360 6370
spec 3716 1 3717
subst 6343 115 4103 6372 6345
subst 6349 6350 6347 6371 6373
subst 6348 6341 6347 6374 6345
+ 869 1692
= 6271 6356
spec 15 869 1271
spec 6377 1692 6378
= 6339 6271
refl 6269
law 6381
subst 6380 67 1692 1697 6382
subst 6340 6376 6347 6379 6383
subst 6340 6347 6341 6375 6384
subst 6340 6341 864 6346 6385
mp 6270 6338 6386
mp 6265 1271 1271
intro 6388
intro 6389
mp 6268 6387 6390
intro 6391
dne 6392
= 1291 6274
imp 6394 86
all 6395
imp 6396 86
imp 6397 86
all 6398
imp 6399 86
imp 1286 6400
+ 114 1043
+ 17 1046
= 6402 6403
imp 6404 86
all 6405
imp 6406 86
imp 6407 86
all 6408
imp 6409 86
+ 17 1043
= 6411 6295
imp 6412 86
all 6413
imp 6414 86
imp 6415 86
all 6416
imp 6417 86
imp 6410 6418
all 6419
spec 255 302 1271
spec 6420 864 6421
spec 6401 869 6422
mp 927 6423 1271
mp 6264 6393 6424
mp 385 6255 6425
mp 297 6253 6426
mp 6199 1271 6427
intro 6428
gen 6429
mp 6179 6192 6430
intro 6431
dne 6432
mp 3568 3569 6433
mp 396 1271 6434
intro 6435
imp 3531 297
imp 297 3531
imp 6438 86
imp 6437 6439
= 3839 129
+ 369 235
= 3541 6442
imp 6443 86
all 6444
imp 6445 86
imp 6446 86
all 6447
imp 6448 86
imp 6449 274
imp 274 6449
imp 6451 86
imp 6450 6452
imp 6453 86
imp 6441 6454
+ 984 303
= 6456 316
imp 6457 86
all 6458
imp 6459 86
imp 6460 86
all 6461
imp 6462 86
imp 6463 357
imp 357 6463
imp 6465 86
imp 6464 6466
imp 6467 86
imp 5472 6468
all 6469
spec 6242 129 6243
spec 6470 114 6471
spec 6455 1 6472
mp 131 6473 1271
mp 6438 1271 1271
intro 6475
intro 6476
mp 6440 6474 6477
intro 6478
dne 6479
imp 927 385
imp 385 927
imp 6482 86
imp 6481 6483
+ 864 67
= 6485 869
+ 368 1
= 6487 372
imp 996 6285
imp 6285 996
imp 6490 86
imp 6489 6491
imp 6492 86
imp 6488 6493
+ 914 1
= 6495 5
= 1044 6295
imp 6497 86
all 6498
imp 6499 86
imp 6500 86
all 6501
imp 6502 86
imp 6503 6306
imp 6306 6503
imp 6505 86
imp 6504 6506
imp 6507 86
imp 6496 6508
all 6509
spec 6334 864 6335
spec 6510 869 6511
spec 6494 67 6512
+ 368 150
= 6514 1
* 17 130
+ 302 5
* 114 6517
= 6518 262
refl 6516
law 6520
subst 6519 130 114 1271 6521
+ 1692 864
= 1 6518
= 6518 1
* 17 3715
+ 5 302
* 114 6527
= 6528 1
+ 67 864
+ 150 368
+ 1 368
= 6531 6532
refl 6530
law 6534
subst 6533 67 1692 1697 6535
spec 6363 129 6369
subst 6529 6530 6523 6536 6537
spec 3841 1 3842
subst 6519 130 3715 6539 6521
subst 6525 6526 6523 6538 6540
subst 6524 6516 6523 6541 6521
+ 864 1692
= 6487 6532
spec 15 864 1271
spec 6544 1692 6545
= 6514 6487
refl 6485
law 6548
subst 6547 67 1692 1697 6549
subst 6515 6543 6523 6546 6550
subst 6515 6523 6516 6542 6551
subst 6515 6516 869 6522 6552
mp 6486 6513 6553
mp 6481 1271 1271
intro 6555
intro 6556
mp 6484 6554 6557
intro 6558
dne 6559
mp 927 6560 1271
mp 385 6255 6561
mp 297 6480 6562
mp 3531 1271 6563
intro 6564
gen 6565
mp 133 1271 6566
intro 6567
dne 6568
mp 396 1271 6569
intro 6570
mp 6176 6436 6571
intro 6572
dne 6573
intro 6574
intro 6575
gen 6576
gen 6577
gen 6578
gen 6579
gen 6580
mp 403 6175 6581
intro 6582
+ 135 306
= 315 6584
imp 6585 86
all 6586
imp 6587 86
imp 6588 86
all 6589
imp 6590 86
imp 6591 357
imp 357 6591
imp 6593 86
imp 6592 6594
+ 302 17
+ 6596 373
= 3432 6597
imp 6598 86
all 6599
imp 6600 86
imp 6601 86
all 6602
imp 6603 86
imp 6604 1921
imp 1921 6604
imp 6606 86
imp 6605 6607
imp 6608 86
+ 337 919
= 3447 6610
imp 6611 86
all 6612
imp 6613 86
imp 6614 86
all 6615
imp 6616 86
imp 6617 1691
imp 1691 6617
imp 6619 86
imp 6618 6620
imp 6621 86
all 6622
spec 352 114 1271
spec 6623 17 6624
spec 6609 1 6625
mp 6592 1271 1271
intro 6627
intro 6628
mp 6595 6626 6629
intro 6630
dne 6631
= 1 137
refl 25
law 6634
subst 6633 25 5 1271 6635
subst 3440 5 25 6636 1271
mp 6591 6632 6637
intro 6638
mp 358 1271 6639
mp 6593 1271 1271
intro 6641
intro 6642
mp 6595 6626 6643
intro 6644
dne 6645
mp 357 6646 1271
subst 3440 25 5 1271 6647
intro 6648
mp 359 6640 6649
intro 6650
intro 6651
gen 6652
gen 6653
gen 6654
gen 6655
mp 367 6583 6656
intro 6657
+ 0 235
= 244 6659
imp 6660 86
all 6661
imp 6662 86
imp 6663 86
all 6664
imp 6665 86
+ 17 303
+ 0 306
= 6667 6668
imp 6669 86
all 6670
imp 6671 86
imp 6672 86
all 6673
imp 6674 86
imp 6675 357
spec 299 17 1271
spec 6676 1 6677
+ 337 233
+ 2792 235
= 6679 6680
imp 6681 86
all 6682
imp 6683 86
imp 6684 86
all 6685
imp 6686 86
+ 305 303
+ 4559 306
= 6688 6689
imp 6690 86
all 6691
imp 6692 86
imp 6693 86
all 6694
imp 6695 86
= 685 6668
imp 6697 86
all 6698
imp 6699 86
imp 6700 86
all 6701
imp 6702 86
imp 6696 6703
+ 301 370
+ 305 373
= 6705 6706
imp 6707 86
all 6708
imp 6709 86
imp 6710 86
all 6711
imp 6712 86
imp 6713 3663
all 6714
+ 301 916
+ 305 919
= 6716 6717
imp 6718 86
all 6719
imp 6720 86
imp 6721 86
all 6722
imp 6723 86
+ 129 916
= 6725 2649
imp 6726 86
all 6727
imp 6728 86
imp 6729 86
all 6730
imp 6731 86
imp 6724 6732
all 6733
all 6734
spec 327 17 1271
spec 6735 1 6736
spec 6715 0 6737
spec 6704 5 6738
+ 129 114
+ 6740 303
= 6741 686
imp 6742 86
all 6743
imp 6744 86
imp 6745 86
all 6746
imp 6747 86
= 1 4559
refl 4557
law 6750
subst 6749 4557 5 4563 6751
= 6667 2629
imp 6753 86
all 6754
imp 6755 86
imp 6756 86
all 6757
imp 6758 86
refl 8
law 6760
imp 700 6759
+ 114 370
= 6763 3433
imp 6764 86
all 6765
imp 6766 86
imp 6767 86
all 6768
imp 6769 86
= 2706 3656
imp 6771 86
all 6772
imp 6773 86
imp 6774 86
all 6775
imp 6776 86
imp 6770 6777
all 6778
spec 255 17 1271
spec 6779 5 6780
spec 6762 8 6781
mp 345 6782 1271
subst 6759 8 8 6761 6783
subst 6748 5 4557 6752 6784
mp 6687 6739 6785
mp 6666 6678 6786
intro 6787
mp 346 1271 6788
= 6679 245
imp 6790 86
all 6791
imp 6792 86
imp 6793 86
all 6794
imp 6795 86
+ 6740 306
= 6667 6797
imp 6798 86
all 6799
imp 6800 86
imp 6801 86
all 6802
imp 6803 86
imp 6748 6804
spec 6779 8 6780
spec 6805 5 6806
+ 129 0
+ 6808 306
= 6667 6809
imp 6810 86
all 6811
imp 6812 86
imp 6813 86
all 6814
imp 6815 86
imp 6703 6696
imp 3663 6713
all 6818
imp 6732 6724
all 6820
all 6821
spec 332 17 1271
spec 6822 1 6823
spec 6819 0 6824
spec 6817 5 6825
imp 357 6675
spec 335 17 1271
spec 6827 1 6828
mp 274 6829 1271
mp 6666 6826 6830
subst 6816 8 8 6761 6831
subst 6748 4557 5 4563 6832
mp 6796 6807 6833
intro 6834
mp 347 6789 6835
intro 6836
gen 6837
gen 6838
gen 6839
mp 353 6658 6840
intro 6841
= 234 6659
imp 6843 86
all 6844
imp 6845 86
imp 6846 86
all 6847
imp 6848 86
+ 17 2788
= 6850 286
imp 6851 86
all 6852
imp 6853 86
spec 6847 0 1271
+ 5 2781
= 6856 3339
spec 6852 1 1271
= 6850 1
= 150 1
+ 0 150
= 1 6861
= 6861 1
+ 0 1692
spec 3 1692 1271
= 6861 2
refl 3339
law 6867
subst 6866 67 1692 1697 6868
subst 6863 6864 1692 6865 6869
subst 6862 3339 1692 6870 6868
subst 6860 1692 3339 6871 1697
subst 1693 67 5 1271 1699
subst 481 67 3339 6872 6873
= 6850 25
refl 6856
law 6876
subst 6875 2781 0 2797 6877
subst 6859 4557 5 4563 6878
subst 6859 5 3339 6874 6879
mp 6857 6858 6880
intro 6881
mp 6854 6855 6882
intro 6883
mp 6849 1271 6884
intro 6885
gen 6886
mp 296 1271 6887
intro 6888
dne 6889
intro 6890
gen 6891
gen 6892
mp 336 6842 6893
intro 6894
+ 114 302
+ 6896 370
+ 114 129
+ 6898 373
= 6897 6899
imp 6900 86
all 6901
imp 6902 86
imp 6903 86
all 6904
imp 6905 86
+ 129 369
+ 6907 916
+ 129 302
+ 6909 919
= 6908 6910
imp 6911 86
all 6912
imp 6913 86
imp 6914 86
all 6915
imp 6916 86
+ 6896 1977
= 6918 6899
imp 6919 86
all 6920
imp 6921 86
spec 6915 5 1271
spec 6920 1 1271
= 6918 1
+ 17 315
+ 114 3701
= 6927 1
+ 17 316
+ 114 2637
= 6930 1
+ 1301 305
+ 6898 370
= 1 6933
= 6933 1
+ 305 1301
+ 6898 3849
= 6937 1
+ 1301 114
+ 17 6939
+ 3849 1
+ 114 6941
+ 3849 115
= 6942 6943
+ 129 8
+ 5 130
= 6945 6946
all 6947
spec 34 17 1271
spec 6948 1301 6949
spec 6944 114 6950
+ 114 1301
+ 17 6952
+ 129 3849
+ 114 6954
= 6955 115
spec 3716 1301 3717
refl 6953
law 6958
subst 6956 6952 6939 6957 6959
+ 6898 1
+ 114 130
= 6961 6962
= 4496 6945
all 6964
spec 23 17 1271
spec 6965 114 6966
spec 6963 1301 6967
subst 6938 6953 6940 6960 6968
subst 6938 6940 6932 6951 6969
= 6933 6961
= 373 3734
spec 63 302 1271
spec 6972 1 6973
refl 307
law 6975
subst 6971 306 1301 6974 6976
subst 6935 6936 6932 6970 6977
subst 6934 307 6932 6978 6976
= 6930 115
= 2637 130
subst 6981 306 1301 6974 3825
subst 3703 6952 6939 6957 6982
refl 6929
law 6984
subst 6980 316 6939 6983 6985
subst 6931 6940 6932 6951 6986
subst 6931 6932 307 6979 6987
= 6927 115
refl 6926
law 6990
subst 6989 315 316 1271 6991
subst 6928 6929 307 6988 6992
+ 1706 301
= 1 6927
+ 1706 129
+ 17 6996
+ 1719 1
+ 114 6998
+ 1719 115
= 6999 7000
spec 6948 1706 6949
spec 7001 129 7002
+ 129 1706
spec 3841 1706 3842
= 3701 3839
spec 6972 5 6973
refl 315
law 7008
subst 7006 303 1706 7007 7009
subst 3702 7004 6996 7005 7010
subst 6989 315 6996 7011 6991
subst 6928 6997 6994 7003 7012
subst 6995 6926 6994 7013 6991
+ 301 1706
+ 6896 1719
= 7016 1
+ 17 7004
+ 302 1719
+ 114 7019
= 7020 115
refl 7018
law 7022
subst 7021 7004 6996 7005 7023
+ 6896 1
+ 114 3839
= 7025 7026
spec 6965 129 6966
spec 7027 1706 7028
subst 7017 7018 6997 7024 7029
subst 7017 6997 6994 7003 7030
= 6918 7025
refl 304
law 7033
subst 7032 303 1706 7007 7034
subst 6925 7015 6994 7031 7035
subst 6925 6994 6926 7014 7036
subst 6925 6926 307 6993 7037
mp 308 6924 7038
intro 7039
mp 6922 6923 7040
intro 7041
mp 6917 1271 7042
intro 7043
gen 7044
mp 319 1271 7045
intro 7046
dne 7047
mp 6906 1271 7048
intro 7049
gen 7050
mp 322 1271 7051
intro 7052
dne 7053
intro 7054
gen 7055
gen 7056
gen 7057
gen 7058
mp 333 6895 7059
intro 7060
+ 302 919
= 3602 7062
imp 7063 86
all 7064
imp 7065 86
imp 7066 86
all 7067
imp 7068 86
= 3701 3594
imp 7070 86
all 7071
imp 7072 86
spec 7067 5 1271
spec 7071 1 1271
= 6926 6929
+ 1 3701
+ 1 2637
= 7077 7078
= 3701 2637
imp 7079 7080
+ 1 4011
= 7082 13
= 4011 5
imp 7083 7084
all 7085
spec 46 315 1271
spec 7086 316 7087
spec 7081 17 7088
= 1 6930
subst 7090 6929 6932 6987 6985
subst 6935 6932 6929 7091 6978
subst 6925 307 6929 7092 1271
= 1 6918
subst 7094 304 6994 7036 7034
subst 6928 6994 304 7095 7013
subst 6928 304 6929 7093 7096
mp 7076 7089 7097
mp 317 7075 7098
intro 7099
mp 7073 7074 7100
intro 7101
mp 7069 1271 7102
intro 7103
gen 7104
mp 310 1271 7105
intro 7106
dne 7107
mp 3601 1271 7108
intro 7109
gen 7110
mp 313 1271 7111
intro 7112
dne 7113
intro 7114
gen 7115
gen 7116
gen 7117
gen 7118
mp 328 7061 7119
intro 7120
+ 114 148
= 235 7122
imp 7123 86
all 7124
imp 7125 86
= 235 148
imp 7127 86
all 7128
imp 7129 86
= 306 4495
imp 7131 86
all 7132
imp 7133 86
= 306 129
imp 7135 86
all 7136
imp 7137 86
imp 7134 7138
imp 1921 7139
= 373 18
imp 7141 86
all 7142
imp 7143 86
= 373 17
imp 7145 86
all 7146
imp 7147 86
imp 7144 7148
imp 1691 7149
all 7150
spec 283 114 1271
spec 7151 17 7152
spec 7140 150 7153
= 150 150
spec 7128 5 1271
mp 7155 7156 5270
intro 7157
mp 7130 7154 7158
= 262 285
spec 7124 1 1271
= 233 1
= 1 7122
refl 285
law 7164
subst 7163 285 286 1271 7165
+ 0 233
= 1 7167
= 7167 1
+ 0 1694
spec 3 1694 1271
= 7167 2
refl 286
law 7173
subst 7172 262 1694 1803 7174
subst 7169 7170 1694 7171 7175
subst 7168 286 1694 7176 7174
subst 7162 1694 286 7177 1803
subst 7162 286 285 7166 7178
mp 7160 7161 7179
intro 7180
mp 7126 7159 7181
mp 710 1271 7182
intro 7183
gen 7184
mp 289 1271 7185
intro 7186
dne 7187
mp 266 1271 7188
intro 7189
gen 7190
mp 292 1271 7191
intro 7192
dne 7193
intro 7194
gen 7195
gen 7196
mp 300 7121 7197
intro 7198
+ 5 17
= 262 7200
imp 7201 86
all 7202
imp 7203 86
= 235 18
imp 7205 86
all 7206
imp 7207 86
imp 7208 357
imp 2209 7209
= 306 18
imp 7211 86
all 7212
imp 7213 86
imp 7214 1921
imp 1663 7215
all 7216
spec 278 17 1271
spec 7217 1 7218
spec 7210 5 7219
mp 274 7220 1271
spec 2906 1 2907
subst 357 8 13 7222 1271
mp 7204 7221 7223
intro 7224
intro 7225
gen 7226
gen 7227
gen 7228
mp 284 7199 7229
intro 7230
= 235 337
imp 7232 86
all 7233
+ 6740 1
= 7235 129
imp 7236 86
all 7237
imp 7238 86
spec 94 129 1271
subst 1691 0 17 4729 7240
intro 7241
= 115 0
imp 7243 86
all 7244
imp 7245 86
spec 260 17 1271
+ 0 129
= 6961 7248
imp 7249 86
all 7250
imp 7251 86
+ 0 5
= 4496 7253
imp 7254 86
all 7255
imp 7256 86
= 130 0
imp 7258 86
all 7259
imp 7260 86
imp 7257 7261
+ 6517 1
= 7263 18
imp 7264 86
all 7265
imp 7266 86
= 3839 17
imp 7268 86
all 7269
imp 7270 86
imp 7267 7271
all 7272
spec 168 17 1271
spec 7273 0 7274
spec 7262 114 7275
= 7235 7248
imp 7277 86
all 7278
imp 7279 86
= 6961 6740
imp 7281 86
all 7282
imp 7283 86
+ 6909 1
+ 302 129
= 7285 7286
imp 7287 86
all 7288
imp 7289 86
+ 7286 1
= 7291 5
imp 7292 86
all 7293
imp 7294 86
= 7285 5
imp 7296 86
all 7297
imp 7298 86
imp 7295 7299
imp 7290 7300
+ 0 114
+ 302 369
+ 7303 1
= 7304 17
imp 7305 86
all 7306
imp 7307 86
= 7304 5
imp 7309 86
all 7310
imp 7311 86
imp 110 7312
imp 7308 7313
all 7314
spec 127 305 1271
spec 7315 337 7316
spec 7301 7302 7317
= 305 337
= 6898 1
imp 7320 7299
spec 112 305 1271
spec 7321 337 7322
= 1 6740
spec 3716 17 3717
refl 337
law 7326
subst 7324 337 305 7325 7327
mp 7319 7323 7328
mp 7284 7318 7329
= 130 7248
imp 7331 86
all 7332
imp 7333 86
= 7291 302
imp 7335 86
all 7336
imp 7337 86
imp 6183 7295
imp 7338 7339
+ 369 302
+ 7341 1
= 7342 17
imp 7343 86
all 7344
imp 7345 86
= 7342 5
imp 7347 86
all 7348
imp 7349 86
imp 110 7350
imp 7346 7351
all 7352
spec 127 337 1271
spec 7353 114 7354
spec 7340 7302 7355
mp 7239 7356 1271
= 114 7302
= 129 1
imp 7359 6183
spec 112 114 1271
spec 7360 7302 7361
= 1 7248
spec 3 114 1271
refl 7302
law 7365
subst 7363 7302 114 7364 7366
mp 7358 7362 7367
mp 7334 7357 7368
mp 7280 7330 7369
mp 7252 7276 7370
mp 7246 7247 7371
mp 404 7242 7372
intro 7373
all 5141
imp 7375 86
= 7235 303
imp 7377 86
all 7378
imp 7379 86
= 7291 1977
imp 7381 86
all 7382
imp 7383 86
= 5154 5
imp 7385 86
all 7386
imp 7387 86
imp 7388 7295
imp 7384 7389
spec 7353 235 7354
spec 7390 114 7391
= 337 235
= 6740 1
imp 7394 7295
spec 112 337 1271
spec 7395 235 7396
= 1 303
refl 235
law 7399
subst 7398 235 337 1271 7400
mp 7393 7397 7401
mp 7380 7392 7402
all 5218
imp 7404 86
= 1665 1476
imp 7406 86
all 7407
imp 7408 86
* 369 114
= 5154 7410
imp 7411 86
all 7412
imp 7413 86
+ 7410 1
= 7415 5
imp 7416 86
all 7417
imp 7418 86
imp 7419 7388
imp 7414 7420
+ 3697 1
= 7422 17
imp 7423 86
all 7424
imp 7425 86
= 7422 5
imp 7427 86
all 7428
imp 7429 86
imp 110 7430
imp 7426 7431
all 7432
spec 127 235 1271
spec 7433 233 7434
spec 7421 114 7435
= 3839 302
imp 7437 86
all 7438
imp 7439 86
= 4057 369
imp 7441 86
all 7442
imp 7443 86
= 5154 370
imp 7445 86
all 7446
imp 7447 86
imp 110 7448
imp 7444 7449
= 4299 915
imp 7451 86
all 7452
imp 7453 86
+ 3874 1
= 7455 916
imp 7456 86
all 7457
imp 7458 86
imp 110 7459
imp 7454 7460
all 7461
= 4354 114
imp 7463 86
all 7464
imp 7465 86
+ 4015 1
= 7467 150
imp 7468 86
all 7469
imp 7470 86
imp 110 7471
imp 7466 7472
all 7473
all 7474
spec 159 129 1271
spec 7475 129 7476
spec 7462 1 7477
spec 7450 5 7478
spec 99 129 1271
mp 7440 7479 7480
mp 206 7481 6044
mp 7409 7436 7482
= 233 114
= 1476 1
imp 7485 7419
spec 112 233 1271
spec 7486 114 7487
mp 7484 7488 1271
mp 7405 7483 7489
mp 7376 7403 7490
mp 7239 7374 7491
mp 2213 1271 7492
intro 7493
= 373 129
imp 7495 86
all 7496
imp 7497 86
spec 7496 1 1271
= 2629 6740
+ 1 370
= 7501 3715
= 370 129
imp 7502 7503
+ 1 3874
= 7505 13
= 3874 5
imp 7506 7507
all 7508
spec 46 306 1271
spec 7509 114 7510
spec 7504 129 7511
= 3432 1
+ 1476 306
+ 7410 370
= 7515 1
* 302 25
* 369 137
= 7518 1
= 7518 373
refl 7517
law 7521
subst 7520 25 5 1271 7522
subst 7519 303 6740 1271 7523
= 1 7518
* 369 115
+ 7410 373
= 7526 7527
* 915 8
+ 916 919
= 7529 7530
all 7531
spec 71 302 1271
spec 7532 17 7533
spec 7528 1 7534
subst 7525 7517 7514 7535 7522
subst 7516 7517 6740 7524 7536
= 3432 7501
= 1 7410
refl 1476
law 7540
subst 7539 1476 129 1271 7541
refl 2629
law 7543
subst 7538 129 1476 7542 7544
subst 7513 7514 6740 7537 7545
mp 7500 7512 7546
mp 2210 7499 7547
intro 7548
mp 7498 1271 7549
intro 7550
gen 7551
mp 109 1271 7552
intro 7553
dne 7554
mp 2213 1271 7555
intro 7556
mp 202 7494 7557
intro 7558
dne 7559
mp 2213 1271 7560
intro 7561
gen 7562
mp 7234 1271 7563
intro 7564
dne 7565
mp 2209 1271 7566
intro 7567
gen 7568
mp 265 1271 7569
intro 7570
dne 7571
intro 7572
intro 7573
gen 7574
gen 7575
gen 7576
mp 279 7231 7577
intro 7578
spec 216 1 1271
spec 215 0 7580
mp 259 7581 1271
mp 104 7582 3252
intro 7583
gen 7584
mp 261 7579 7585
intro 7586
spec 2643 1 1271
= 236 234
spec 2631 5 1271
+ 129 1476
= 1 7591
refl 234
law 7593
subst 7592 234 236 1271 7594
mp 7589 7590 7595
intro 7596
mp 2633 7588 7597
intro 7598
mp 2645 1271 7599
intro 7600
gen 7601
mp 239 1271 7602
intro 7603
dne 7604
mp 2636 1271 7605
intro 7606
gen 7607
mp 242 1271 7608
intro 7609
dne 7610
intro 7611
gen 7612
gen 7613
gen 7614
mp 256 7587 7615
intro 7616
imp 119 86
= 223 222
imp 6179 86
= 222 6086
imp 7621 2459
imp 7620 7622
= 6086 223
imp 7624 480
imp 4504 7625
all 7626
spec 228 5 1271
spec 7627 17 7628
spec 7623 1 7629
imp 2395 86
imp 7631 2368
spec 208 17 1271
spec 7632 5 7633
mp 7618 7634 1271
mp 819 7630 7635
* 114 6
= 1 7637
refl 222
law 7639
subst 7638 222 223 1271 7640
mp 7619 7636 7641
subst 629 5 17 7642 2064
mp 37 1271 7643
intro 7644
= 6086 222
imp 7646 5334
imp 134 7647
* 129 195
= 7649 223
imp 7650 3056
imp 7271 7651
all 7652
spec 228 17 1271
spec 7653 5 7654
spec 7648 1 7655
mp 119 7656 1271
mp 224 7657 1271
mp 37 1271 7658
intro 7659
mp 7618 7645 7660
intro 7661
dne 7662
intro 7663
gen 7664
gen 7665
gen 7666
mp 232 7617 7667
intro 7668
* 1 6
= 7670 0
= 129 130
= 1 6808
refl 2792
law 7674
subst 7673 2792 114 2794 7675
subst 7672 0 1 3320 7676
subst 7359 115 17 1271 7677
intro 7678
= 5029 0
+ 2060 1
= 7681 0
imp 7682 193
spec 220 61 1271
spec 7683 1 7684
+ 2060 5
= 7686 1
* 5 170
= 1 7688
mulS 1 5
law 7690
refl 7670
law 7692
subst 7689 7670 5029 7691 7693
subst 7687 7670 0 1271 7694
mp 7680 7685 7695
mp 193 7679 7696
intro 7697
+ 7637 7670
+ 7637 0
= 7699 7700
+ 1 7688
= 7702 4617
= 7688 0
imp 7703 7704
* 17 459
+ 1 7706
= 7707 13
= 7706 5
imp 7708 7709
all 7710
spec 46 7670 1271
spec 7711 0 7712
spec 7705 7637 7713
* 129 170
+ 7715 7688
= 7716 1
* 115 6
* 4495 170
= 7719 1
* 17 6
* 114 170
= 7722 1
+ 7715 0
= 1 7724
add0 7637
law 7726
refl 7700
law 7728
subst 7725 7700 7637 7727 7729
= 1 7715
refl 7637
law 7732
subst 7731 7637 7721 1271 7733
subst 7723 7637 7700 7730 7734
* 1 170
= 7719 7736
refl 7718
law 7738
subst 7737 115 17 1271 7739
subst 7720 7721 7700 7735 7740
+ 1866 114
+ 61 7742
+ 1 7743
= 1 7719
* 4103 4552
+ 51 17
* 6351 7747
= 7748 1
+ 1 61
+ 7750 7742
+ 5 2060
+ 7752 1
+ 5 7681
= 7753 7754
spec 23 1 1271
spec 22 61 7756
spec 7755 7742 7757
* 1 4552
* 114 4552
+ 7759 7760
* 5 7747
* 129 7747
+ 7762 7763
= 7764 1
+ 7750 7760
+ 7752 7763
= 7767 7753
= 7763 1
+ 114 1866
spec 3716 1866 3717
* 114 51
+ 7772 150
* 129 51
+ 7774 148
= 7775 1
+ 114 150
+ 129 148
= 7778 130
refl 7777
law 7780
subst 7779 150 1866 6118 7781
+ 1 148
= 7775 7783
spec 53 114 1271
refl 7773
law 7786
subst 7784 7772 114 7785 7787
subst 7776 7777 7770 7782 7788
* 129 423
+ 7774 235
= 7790 7791
* 302 8
+ 303 306
= 7793 7794
all 7795
spec 71 114 1271
spec 7796 51 7797
spec 7792 5 7798
subst 7769 7773 7770 7789 7799
subst 7769 7770 7742 7771 7800
refl 7766
law 7802
subst 7768 7760 7742 7801 7803
+ 1 7763
= 7764 7805
= 7762 1
+ 52 61
* 5 51
+ 7809 2060
+ 1 2060
= 7810 7811
spec 53 1 1271
refl 7808
law 7814
subst 7812 52 1 7813 7815
* 5 423
+ 7809 56
= 7817 7818
spec 71 1 1271
spec 70 51 7820
spec 7819 5 7821
subst 7807 7808 7750 7816 7822
refl 7761
law 7824
subst 7806 7759 7750 7823 7825
subst 7765 7766 7751 7804 7826
* 6351 1
+ 56 235
= 7828 7829
spec 77 1 1271
spec 76 114 7831
spec 7830 4552 7832
subst 7749 7761 7751 7827 7833
subst 7749 7751 7744 7758 7834
* 4103 6
* 6351 170
= 7837 7828
refl 7836
law 7839
subst 7838 6 4552 4573 7840
subst 7737 115 4103 6372 7739
subst 7720 7836 7746 7841 7842
subst 7720 7746 7744 7835 7843
subst 7745 7718 7744 7844 7739
+ 7742 7750
+ 864 129
+ 7847 7752
= 7848 1
+ 61 114
+ 1 7850
+ 1866 7851
+ 2060 129
+ 5 7853
+ 864 7854
= 7855 1
+ 1866 7850
+ 1 7857
+ 864 7853
+ 5 7859
= 7860 8
+ 864 7681
+ 864 1
+ 2060 7863
= 7862 7864
+ 368 8
+ 5 6487
= 7866 7867
all 7868
spec 34 1866 1271
spec 7869 61 7870
spec 7865 114 7871
refl 7858
law 7873
subst 7861 7857 7743 7872 7874
+ 864 8
+ 5 7863
= 7876 7877
spec 7869 1 7870
spec 7878 7850 7879
subst 7856 7858 7744 7875 7880
+ 114 7750
+ 1866 7882
+ 129 7752
+ 864 7884
= 7885 7863
= 7884 1
+ 114 61
+ 1 7888
+ 129 2060
+ 5 7890
= 7891 8
spec 3716 61 3717
refl 7889
law 7894
subst 7892 7888 7850 7893 7895
+ 302 8
+ 5 3839
= 7897 7898
all 7899
spec 34 114 1271
spec 7900 1 7901
spec 6947 61 7902
subst 7887 7889 7851 7896 7903
refl 7883
law 7905
subst 7886 7882 7851 7904 7906
+ 7847 1
+ 864 130
= 7908 7909
+ 368 5
+ 7911 1
= 7912 7866
all 7913
spec 23 1866 1271
spec 7914 114 7915
spec 7910 7750 7916
subst 7849 7883 7852 7907 7917
subst 7849 7852 7744 7881 7918
+ 7742 7670
+ 7847 7688
= 7921 7908
= 7688 1
= 7688 56
subst 7924 6 4552 4573 7693
subst 7923 7759 7750 7823 7925
refl 7920
law 7927
subst 7922 7670 7750 7926 7928
= 7716 7702
= 7715 1
= 7715 235
subst 7932 6 4552 4573 7733
subst 7931 7760 7742 7801 7933
refl 7699
law 7935
subst 7930 7637 7742 7934 7936
subst 7717 7920 7846 7929 7937
subst 7717 7846 7744 7919 7938
subst 7717 7744 7718 7845 7939
subst 7717 7718 7700 7741 7940
mp 7701 7714 7941
mp 7671 7698 7942
mp 5334 1271 7943
intro 7944
gen 7945
mp 118 1271 7946
intro 7947
dne 7948
intro 7949
intro 7950
gen 7951
gen 7952
gen 7953
mp 229 7669 7954
intro 7955
+ 5 195
= 7957 0
= 195 0
imp 7958 7959
imp 219 7960
all 7961
= 4617 0
imp 7963 3298
ind 219
mp 7964 7965 3314
= 9 0
nz 8
law 7968
s 18
= 7970 1
+ 17 6
= 1 7972
addS 5 1
law 7974
refl 7957
law 7976
subst 7973 7957 9 7975 7977
subst 7971 7957 0 1271 7978
mp 7967 7969 7979
intro 7980
dne 7981
intro 7982
intro 7983
gen 7984
mp 7962 7966 7985
gen 7986
mp 221 7956 7987
intro 7988
= 171 17
imp 7990 86
all 7991
imp 7992 86
spec 183 5 1271
spec 4600 1 4601
spec 2407 5 7995
imp 482 2405
imp 123 7997
spec 212 5 1271
spec 7998 1 7999
mp 110 8000 1271
mp 189 8001 1271
mp 188 7996 8002
mp 206 8003 1271
mp 7993 7994 8004
intro 8005
dne 8006
intro 8007
intro 8008
gen 8009
gen 8010
mp 217 7989 8011
intro 8012
mp 194 6059 1271
= 438 114
imp 8015 86
all 8016
imp 8017 86
spec 8016 1 1271
+ 437 5
= 8020 1
= 1 135
refl 137
law 8023
subst 8022 137 17 1271 8024
subst 610 17 137 8025 4728
= 8020 130
+ 51 4103
+ 114 195
+ 129 6
= 1 8030
= 8030 1
+ 114 423
+ 129 4552
= 8034 1
+ 51 115
+ 51 4495
= 8037 423
refl 8036
law 8039
subst 8038 115 4103 6372 8040
+ 129 423
+ 51 130
= 8042 8043
spec 7900 51 7901
spec 8044 1 8045
subst 8035 8036 8028 8041 8046
= 8030 130
refl 8029
law 8049
subst 8048 195 423 4629 8050
subst 8032 8033 8028 8047 8051
subst 8031 8029 8028 8052 8050
+ 51 114
+ 8054 1
+ 51 129
+ 8056 5
= 8057 1
+ 8056 1
= 8059 8043
+ 4552 1
+ 51 8
= 8061 8062
all 8063
spec 23 51 1271
spec 8064 114 8065
spec 8060 1 8066
subst 8058 8036 8028 8041 8067
= 8020 13
= 437 1
spec 3716 51 3717
= 1 4531
= 4531 1
s 2792
s 6808
= 8075 195
refl 8074
law 8077
subst 8076 2792 114 2794 8078
addS 114 0
law 8080
subst 8073 8074 459 8079 8081
refl 4518
law 8083
subst 8072 4518 459 8082 8084
subst 8070 4518 8054 8071 8085
refl 460
law 8087
subst 8069 459 8054 8086 8088
subst 8021 8055 8028 8068 8089
subst 8021 8028 8029 8053 8090
subst 8027 195 5 4762 8091
subst 8021 137 17 8026 8092
mp 2398 8019 8093
intro 8094
mp 8018 1271 8095
intro 8096
gen 8097
mp 198 8014 8098
intro 8099
dne 8100
mp 2401 1271 8101
intro 8102
= 114 115
= 1 2792
add0 17
law 8106
refl 4559
law 8108
subst 8105 4559 17 8107 8109
subst 8104 0 1 3320 8110
subst 3031 25 5 1271 8111
mp 37 1271 8112
intro 8113
dne 8114
mp 2401 1271 8115
intro 8116
mp 194 8103 8117
intro 8118
dne 8119
mp 2401 1271 8120
intro 8121
gen 8122
mp 109 1271 8123
intro 8124
dne 8125
intro 8126
intro 8127
gen 8128
gen 8129
mp 213 8013 8130
intro 8131
imp 188 86
= 8 170
imp 8134 86
all 8135
imp 8136 86
imp 8133 8137
all 8138
imp 208 8139
all 8140
imp 104 86
imp 8142 259
all 8143
ind 208
mp 104 1271 3252
intro 8146
dne 8147
intro 8148
gen 8149
mp 8144 8145 8150
= 8 437
imp 8152 86
all 8153
imp 8154 86
spec 177 1 1271
spec 176 17 8156
spec 7632 1 1271
imp 2395 5451
spec 177 17 1271
spec 8159 1 8160
mp 123 8161 1271
subst 4597 195 5 4762 8162
mp 2401 1271 8163
intro 8164
mp 6036 8158 8165
mp 6040 8157 8166
subst 8155 195 5 4762 8167
mp 2296 1271 8168
intro 8169
gen 8170
mp 198 8014 8171
intro 8172
dne 8173
mp 8137 1271 8174
intro 8175
= 8 459
imp 8177 86
all 8178
imp 8179 86
spec 104 6 1271
subst 8180 0 1 3320 8181
mp 8137 1271 8182
intro 8183
mp 194 8176 8184
intro 8185
dne 8186
intro 8187
gen 8188
intro 8189
gen 8190
mp 8141 8151 8191
mp 209 8132 8192
intro 8193
imp 7959 86
= 6 195
imp 8196 86
all 8197
imp 8198 86
imp 8195 8199
imp 200 8200
all 8201
imp 3298 86
= 0 195
imp 8204 86
all 8205
imp 8206 86
imp 8203 8207
ind 200
mp 3298 1271 2431
intro 8210
dne 8211
intro 8212
mp 8208 8209 8213
= 195 195
spec 8197 1 1271
refl 195
law 8217
mp 8215 8216 8218
intro 8219
intro 8220
intro 8221
gen 8222
mp 8202 8214 8223
mp 201 8194 8224
intro 8225
mp 188 7996 1271
spec 112 1 1271
spec 111 5 8228
subst 629 5 1 1271 2064
mp 2343 8229 8230
mp 206 8227 8231
mp 7993 7994 8232
intro 8233
intro 8234
gen 8235
gen 8236
mp 192 8226 8237
intro 8238
nz 1
law 8240
= 7957 4557
+ 1 6
= 8243 4617
= 6 0
imp 8244 8245
+ 1 170
= 8247 13
= 170 5
imp 8248 8249
all 8250
spec 46 195 1271
spec 8251 0 8252
spec 8246 5 8253
= 7972 1
+ 170 5
= 8256 1
subst 8257 5 4557 6752 1271
+ 51 13
= 1 8256
+ 7747 5
= 8261 1
+ 51 18
= 8263 423
refl 8062
law 8265
subst 8264 8 13 7222 8266
+ 7747 1
+ 51 25
= 8268 8269
spec 8064 5 8065
spec 8270 1 8271
subst 8262 8062 8259 8267 8272
= 8256 13
refl 7
law 8275
subst 8274 6 4552 4573 8276
subst 8257 8061 8259 8273 8277
subst 8260 7 8259 8278 8276
+ 5 423
+ 17 4552
= 8281 1
+ 17 423
= 8283 8269
+ 114 8
+ 5 115
= 8285 8286
all 8287
spec 34 5 1271
spec 8288 51 8289
spec 8284 1 8290
subst 8282 8062 8259 8267 8291
= 7972 25
subst 8293 195 423 4629 7977
subst 8255 8280 8259 8292 8294
subst 8255 8259 7 8279 8295
subst 8255 7 4557 8258 8296
mp 8242 8254 8297
mp 7959 8241 8298
mp 86 1271 8299
intro 8300
gen 8301
mp 181 1271 8302
intro 8303
dne 8304
intro 8305
gen 8306
mp 184 8239 8307
intro 8308
spec 4585 1 1271
+ 459 5
= 8311 195
subst 629 5 25 6636 2064
= 8311 1
+ 51 42
s 25
s 137
= 1 8317
= 8317 1
+ 42 51
+ 4068 51
= 8321 1
+ 1 7747
= 8280 8062
spec 34 1 1271
spec 33 51 8325
spec 8324 17 8326
+ 1 4488
+ 5 4518
= 8329 8
spec 4104 51 4105
refl 8328
law 8332
subst 8330 4488 7747 8331 8333
+ 4068 1
= 8335 8286
spec 22 17 7756
spec 8336 51 8337
subst 8322 8328 8323 8334 8338
subst 8322 8323 8315 8327 8339
s 42
= 1 8321
+ 42 0
s 8343
+ 4068 0
s 8345
= 8346 195
add0 42
law 8348
refl 8344
law 8350
subst 8347 8343 42 8349 8351
addS 42 0
law 8353
subst 8322 8344 8341 8352 8354
refl 8320
law 8356
subst 8342 8320 8341 8355 8357
= 8317 195
refl 8316
law 8360
subst 8359 25 42 4106 8361
subst 8319 8341 8320 8358 8362
subst 8319 8320 8315 8340 8363
subst 8318 8316 8315 8364 8361
+ 8054 5
= 8366 1
+ 51 137
= 8368 423
refl 8269
law 8370
subst 8369 25 42 4106 8371
= 8055 8036
spec 8064 17 8065
spec 8373 1 8374
subst 8367 8269 8315 8372 8375
= 8311 13
= 459 1
= 1 4518
= 4518 1
= 8074 195
refl 4560
law 8382
subst 8381 4559 17 8107 8383
addS 17 0
law 8385
subst 8380 4560 170 8384 8386
refl 4488
law 8388
subst 8379 4488 170 8387 8389
subst 8378 4488 7747 8331 8390
refl 171
law 8392
subst 8377 170 7747 8391 8393
subst 8314 8268 8315 8376 8394
subst 8314 8315 8316 8365 8395
subst 8312 25 5 8313 8396
mp 172 8310 8397
intro 8398
mp 4587 1271 8399
intro 8400
gen 8401
mp 109 1271 8402
intro 8403
dne 8404
intro 8405
gen 8406
gen 8407
mp 178 8309 8408
intro 8409
spec 132 1 1271
+ 115 5
= 8412 18
= 4496 115
= 4495 114
imp 8414 8415
+ 6596 1
= 8417 8
= 6596 5
imp 8418 8419
all 8420
spec 40 115 1271
spec 8421 17 8422
spec 8416 5 8423
+ 4495 17
= 8425 1
+ 1 4068
+ 135 5
= 1 8428
= 8428 1
+ 301 5
= 8431 1
+ 5 4103
spec 8288 1 8289
spec 32 114 8434
+ 17 4495
= 8436 25
refl 8286
law 8438
subst 8437 115 4103 6372 8439
+ 301 1
+ 17 130
= 8441 8442
= 161 8285
all 8444
spec 23 5 1271
spec 8445 114 8446
spec 8443 1 8447
subst 8432 8286 8433 8440 8448
subst 8432 8433 8427 8435 8449
= 8428 13
refl 161
law 8452
subst 8451 137 4068 4389 8453
subst 8430 8335 8427 8450 8454
subst 8429 161 8427 8455 8453
+ 4103 5
+ 6351 17
= 8458 1
+ 1 137
+ 5 135
= 8461 8
refl 8460
law 8463
subst 8462 137 4068 4389 8464
+ 6351 1
= 8466 6946
spec 22 114 7756
spec 8467 5 8468
subst 8459 8460 8427 8465 8469
= 8425 42
refl 8412
law 8472
subst 8471 115 4103 6372 8473
subst 8426 8457 8427 8470 8474
subst 8426 8427 161 8456 8475
subst 8426 161 18 1271 8476
mp 8413 8424 8477
mp 116 8411 8478
intro 8479
mp 134 1271 8480
intro 8481
gen 8482
mp 164 1271 8483
intro 8484
dne 8485
intro 8486
gen 8487
gen 8488
gen 8489
mp 169 8410 8490
intro 8491
= 5128 148
imp 8493 86
all 8494
imp 8495 86
* 369 129
+ 8497 1
= 8498 5127
imp 8499 86
all 8500
imp 8501 86
+ 1866 235
+ 5127 8503
= 8504 148
spec 8500 8503 1271
+ 864 61
+ 8497 8507
= 8508 1694
+ 369 17
= 1 8510
refl 6517
law 8512
subst 8511 6517 129 1271 8513
subst 1617 129 6517 8514 1632
* 8510 5
+ 864 8516
+ 8497 8517
* 8510 1
= 8518 8519
= 1 4495
refl 115
law 8522
subst 8521 115 17 1271 8523
subst 610 17 115 8524 4728
= 8518 1
+ 1866 368
+ 1301 8527
+ 61 8528
* 6517 115
* 8510 4495
= 1 8531
= 8531 1
* 6527 4103
+ 17 369
* 8535 6351
= 8536 1
+ 61 1866
+ 1301 368
+ 8538 8539
+ 2060 864
+ 3849 914
+ 8541 8542
= 8543 1
+ 1866 8539
+ 61 8545
+ 864 8542
+ 2060 8547
= 8548 7681
+ 864 6941
+ 3849 7863
= 8550 8551
spec 7869 1301 7870
spec 8552 368 8553
refl 8546
law 8555
subst 8549 8545 8528 8554 8556
+ 8541 1
= 8558 7864
+ 869 5
+ 8560 1
+ 869 8
= 8561 8562
all 8563
spec 23 61 1271
spec 8564 1866 8565
spec 8559 8539 8566
subst 8544 8546 8529 8557 8567
* 5 4103
* 302 4103
+ 8569 8570
* 17 6351
* 369 6351
+ 8572 8573
= 8574 1
+ 8538 8570
+ 8541 8573
= 8577 8558
= 8573 1
+ 306 5127
+ 370 8497
= 8581 1
+ 1301 5127
+ 3849 8497
= 8584 6941
spec 6972 114 6973
refl 8583
law 8587
subst 8585 5127 368 8586 8588
+ 1 8497
= 8581 8590
refl 8580
law 8592
subst 8591 306 1301 6974 8593
subst 8582 8583 8539 8589 8594
* 369 8
+ 370 373
= 8596 8597
spec 7532 1 7533
spec 8598 114 8599
subst 8579 8580 8539 8595 8600
refl 8576
law 8602
subst 8578 8570 8539 8601 8603
+ 1 8573
= 8574 8605
= 8572 1
+ 56 1866
+ 66 864
+ 1 864
= 8609 8610
= 67 1692
spec 63 5 1271
spec 8612 1 8613
refl 8608
law 8615
subst 8611 56 61 8614 8616
all 6363
spec 71 5 1271
spec 8618 1 8619
spec 69 114 8620
subst 8607 8608 8538 8617 8621
refl 8571
law 8623
subst 8606 8569 8538 8622 8624
subst 8575 8576 8540 8604 8625
* 8535 1
+ 67 373
= 8627 8628
* 137 1
+ 262 56
= 8630 8631
all 8632
spec 77 5 1271
spec 8633 302 8634
spec 8629 4103 8635
subst 8537 8571 8540 8626 8636
subst 8537 8540 8529 8568 8637
* 6527 115
* 8535 4495
= 8640 8627
refl 8639
law 8642
subst 8641 115 4103 6372 8643
* 1 4495
= 8531 8645
spec 4173 5 4174
refl 8530
law 8648
subst 8646 6517 6527 8647 8649
subst 8533 8639 8534 8644 8650
subst 8533 8534 8529 8638 8651
subst 8532 8530 8529 8652 8649
+ 1301 1866
+ 61 8654
+ 368 8655
+ 3849 864
+ 2060 8657
+ 914 8658
= 8659 1
+ 368 8654
+ 61 8661
+ 914 8657
+ 2060 8663
= 8664 7681
= 8663 1
+ 368 1866
+ 1301 8667
+ 914 864
+ 3849 8669
= 8670 6941
+ 1 914
= 6495 8672
spec 15 368 1271
spec 8673 1866 8674
refl 8668
law 8676
subst 8671 8667 8527 8675 8677
+ 914 6941
+ 3849 6495
= 8679 8680
+ 983 8
+ 983 1
+ 5 8683
= 8682 8684
all 8685
spec 34 368 1271
spec 8686 1301 8687
spec 8681 1866 8688
subst 8666 8668 8528 8678 8689
refl 8662
law 8691
subst 8665 8661 8528 8690 8692
+ 914 7681
+ 2060 6495
= 8694 8695
spec 8686 61 8687
spec 8696 8654 8697
subst 8660 8662 8529 8693 8698
* 6517 1
+ 1866 8700
+ 368 8701
+ 914 8517
= 8703 6495
= 8517 1
+ 61 1301
+ 1866 8706
+ 2060 3849
+ 864 8708
= 8709 1
+ 1866 1301
+ 61 8711
+ 864 3849
+ 2060 8713
= 8714 7681
= 7863 8610
spec 15 1866 1271
spec 8716 1301 8717
refl 8712
law 8719
subst 8715 8711 8654 8718 8720
spec 7865 1301 7871
subst 8710 8712 8655 8721 8722
= 8517 7863
= 8516 1
* 6527 1
* 8535 5
= 8727 1
+ 56 306
+ 66 370
= 8730 1
+ 61 306
+ 2060 370
= 8733 7681
refl 8732
law 8735
subst 8734 306 1301 6974 8736
= 8730 7501
refl 8729
law 8739
subst 8738 56 61 8614 8740
subst 8731 8732 8706 8737 8741
spec 8629 1 8635
subst 8728 8729 8706 8742 8743
= 8516 61
refl 8700
law 8746
subst 8745 6517 6527 8647 8747
subst 8725 8726 8706 8744 8748
refl 8701
law 8750
subst 8724 8700 8706 8749 8751
subst 8705 8707 8655 8723 8752
refl 8702
law 8754
subst 8704 8701 8655 8753 8755
+ 1 8517
= 8518 8757
+ 5127 8701
refl 8759
law 8760
subst 8758 5127 368 8586 8761
subst 8526 8702 8656 8756 8762
subst 8526 8656 8529 8699 8763
subst 8526 8529 8530 8653 8764
subst 8520 115 17 8525 8765
subst 8509 6517 129 8515 8766
mp 8505 8506 8767
intro 8768
mp 8502 1271 8769
intro 8770
gen 8771
mp 118 1271 8772
intro 8773
dne 8774
mp 8496 1271 8775
intro 8776
gen 8777
mp 133 1271 8778
intro 8779
dne 8780
intro 8781
intro 8782
gen 8783
gen 8784
gen 8785
gen 8786
mp 160 8492 8787
intro 8788
+ 302 114
+ 8790 1
= 8791 135
imp 8792 86
all 8793
imp 8794 86
+ 369 129
+ 8796 1
= 8797 8790
imp 8798 86
all 8799
imp 8800 86
+ 8790 8
= 8802 135
spec 8799 8 1271
+ 8796 18
= 8805 4103
+ 8510 1
= 8805 8807
= 8805 1
+ 5 6896
+ 1 8810
+ 6517 115
+ 8510 4495
= 1 8813
= 8813 1
+ 6527 4103
+ 8535 6351
= 8817 1
+ 1 6896
+ 5 8819
spec 32 6896 8434
+ 302 4103
+ 5 8822
+ 369 6351
+ 17 8824
= 8825 25
= 8824 1
+ 1 8790
+ 5 8796
= 8829 8
spec 4173 114 4174
refl 8828
law 8832
subst 8830 8790 6896 8831 8833
+ 915 8
+ 5 4299
= 8835 8836
all 8837
spec 34 302 1271
spec 8838 1 8839
spec 4059 114 8840
subst 8827 8828 8819 8834 8841
refl 8823
law 8843
subst 8826 8822 8819 8842 8844
+ 8535 1
+ 17 4057
= 8846 8847
spec 8445 302 8446
spec 8848 4103 8849
subst 8818 8823 8820 8845 8850
subst 8818 8820 8811 8821 8851
+ 6527 115
+ 8535 4495
= 8854 8846
refl 8853
law 8856
subst 8855 115 4103 6372 8857
+ 1 4495
= 8813 8859
refl 8812
law 8861
subst 8860 6517 6527 8647 8862
subst 8815 8853 8816 8858 8863
subst 8815 8816 8811 8852 8864
subst 8814 8812 8811 8865 8862
+ 6896 13
+ 6907 7200
= 8868 1
+ 1 6527
+ 114 8870
+ 5 8535
+ 129 8872
= 8873 1
+ 114 6527
+ 1 8875
+ 129 8535
+ 5 8877
= 8878 8
+ 129 25
= 8880 8442
spec 7900 5 7901
spec 8881 302 8882
refl 8876
law 8884
subst 8879 8875 8810 8883 8885
spec 6947 6527 7902
subst 8874 8876 8811 8886 8887
+ 302 13
+ 114 8889
+ 369 7200
+ 129 8891
= 8892 130
= 8891 1
+ 1 6517
+ 5 8510
= 8896 8
refl 8895
law 8898
subst 8897 6517 6527 8647 8899
spec 4059 5 8840
subst 8894 8895 8870 8900 8901
refl 8890
law 8903
subst 8893 8889 8870 8902 8904
+ 6907 1
+ 129 4057
= 8906 8907
= 7263 7897
all 8909
spec 23 114 1271
spec 8910 302 8911
spec 8908 13 8912
subst 8869 8890 8871 8905 8913
subst 8869 8871 8811 8888 8914
+ 6896 8
+ 6907 18
= 8917 8906
refl 8916
law 8919
subst 8918 8 13 7222 8920
+ 1 18
= 8805 8922
refl 8802
law 8924
subst 8923 8790 6896 8831 8925
subst 8809 8916 8867 8921 8926
subst 8809 8867 8811 8915 8927
subst 8809 8811 8812 8866 8928
subst 8808 115 17 8525 8929
subst 8806 6517 129 8515 8930
mp 8803 8804 8931
intro 8932
mp 8801 1271 8933
intro 8934
gen 8935
mp 118 1271 8936
intro 8937
dne 8938
mp 8795 1271 8939
intro 8940
gen 8941
mp 133 1271 8942
intro 8943
dne 8944
intro 8945
intro 8946
gen 8947
gen 8948
gen 8949
gen 8950
mp 147 8789 8951
intro 8952
= 6945 17
spec 5469 8 1271
+ 302 18
= 8956 1
= 8956 13
= 1 6596
refl 4495
law 8960
subst 8959 4495 114 1271 8961
subst 2715 114 4495 8962 5280
+ 1 6351
+ 6596 5
= 1 8965
= 8965 1
+ 17 302
+ 8968 5
= 8969 1
+ 5 3715
spec 32 129 8434
+ 17 6517
= 8973 25
refl 6946
law 8975
subst 8974 130 3715 6539 8976
+ 8968 1
+ 17 3839
= 8978 8979
spec 8445 129 8446
spec 8980 1 8981
subst 8970 6946 8971 8977 8982
subst 8970 8971 8964 8972 8983
= 8965 13
spec 3841 5 3842
refl 4496
law 8987
subst 8985 4495 6351 8986 8988
subst 8967 8466 8964 8984 8989
subst 8966 4496 8964 8990 8988
+ 129 13
+ 302 7200
= 8993 1
+ 5 6596
= 8995 8
refl 8859
law 8997
subst 8996 4495 6351 8986 8998
spec 4060 1 4061
spec 7899 5 9000
subst 8994 8859 8964 8999 9001
= 8956 3839
refl 6945
law 9004
subst 9003 8 13 7222 9005
subst 8957 8992 8964 9002 9006
subst 8957 8964 4496 8991 9007
subst 8958 4495 114 8963 9008
subst 8957 115 17 8525 9009
mp 8954 8955 9010
intro 9011
mp 5471 1271 9012
intro 9013
gen 9014
mp 118 1271 9015
intro 9016
dne 9017
mp 4504 1271 9018
intro 9019
gen 9020
mp 118 1271 9021
intro 9022
dne 9023
intro 9024
intro 9025
gen 9026
gen 9027
gen 9028
mp 128 8953 9029
intro 9030
= 4557 1
spec 108 0 1271
= 4559 1
subst 9034 5 1 1271 4563
mp 9032 9033 9035
intro 9036
intro 9037
gen 9038
gen 9039
mp 113 9031 9040
intro 9041
spec 102 1 1271
mp 3 9043 2979
intro 9044
gen 9045
mp 105 9042 9046
intro 9047
= 4617 1
spec 97 0 1271
mp 9049 9050 4621
intro 9051
gen 9052
mp 100 9048 9053
intro 9054
* 1 0
= 9056 0
spec 92 0 1271
mul0 1
law 9059
mp 9057 9058 9060
intro 9061
gen 9062
mp 95 9055 9063
intro 9064
spec 87 51 1271
mp 53 9066 7813
intro 9067
gen 9068
mp 90 9065 9069
intro 9070
* 66 195
* 17 223
= 9072 9073
imp 81 9074
all 9075
* 56 0
* 5 9056
= 9077 9078
ind 81
* 66 0
= 9081 1
= 2781 67
= 1 3300
refl 9056
law 9085
subst 9084 9056 0 9060 9086
refl 3300
law 9088
subst 9083 0 9056 9087 9089
= 1 2781
mul0 5
law 9092
subst 9091 3300 0 9093 9089
subst 1611 3300 9078 9090 9094
mul0 56
law 9096
subst 9082 0 9078 9095 9097
mp 9079 9080 9098
* 406 6
= 9100 1
+ 79 66
* 406 5
+ 9103 406
= 9104 1
+ 80 66
* 114 66
+ 9107 406
= 9108 1
+ 56 5
* 17 9110
+ 66 17
* 114 9112
= 9113 262
= 1 7721
mulS 5 1
law 9116
refl 223
law 9118
subst 9115 223 9110 9117 9119
refl 9111
law 9121
subst 9114 9110 223 9120 9122
= 1 9113
* 114 538
+ 9107 262
= 9125 9126
spec 6367 56 6368
spec 9127 5 9128
subst 9124 9111 9106 9129 9122
subst 9109 9111 9073 9123 9130
+ 1 406
= 9104 9132
refl 9102
law 9134
subst 9133 79 80 1271 9135
subst 9105 9106 9073 9131 9136
mulS 66 1
law 9138
subst 9101 9102 9073 9137 9139
intro 9140
gen 9141
mp 9076 9099 9142
gen 9143
gen 9144
mp 84 9071 9145
intro 9146
* 337 5
= 9148 1
* 1 18
* 5 337
= 9151 1
+ 1692 61
+ 1866 2060
= 9154 1
+ 67 61
+ 150 2060
= 9157 516
spec 63 1 1271
spec 62 5 9159
refl 9156
law 9161
subst 9158 61 56 9160 9162
= 9154 7811
spec 62 17 9159
refl 9153
law 9166
subst 9164 1692 67 9165 9167
subst 9155 9156 74 9163 9168
* 5 115
+ 1866 56
= 9170 9171
spec 70 17 7820
spec 9172 5 9173
subst 9152 9153 74 9169 9174
* 337 1
* 1 337
= 9176 9177
spec 63 18 1271
spec 9178 1 9179
subst 9149 9150 74 9175 9180
gen 9181
gen 9182
gen 9183
mp 78 9147 9184
intro 9185
* 17 7957
+ 66 222
= 9187 9188
imp 69 9189
all 9190
* 5 4617
+ 56 3300
= 9192 9193
ind 69
* 17 4557
= 9196 1
= 66 1
+ 56 0
+ 66 0
= 9200 538
refl 9199
law 9202
subst 9201 0 3300 9094 9203
= 1 9200
add0 56
law 9206
subst 9205 9199 56 9207 9203
subst 9198 9199 9193 9204 9208
= 9196 67
refl 9192
law 9211
subst 9210 4617 1 4621 9212
subst 9197 56 9193 9209 9213
mp 9194 9195 9214
* 114 7972
= 9216 1
* 17 9
* 114 7970
= 9219 1
+ 65 17
* 114 18
+ 9222 114
= 9223 1
+ 68 17
+ 406 150
+ 9226 114
= 9227 1
+ 67 17
+ 66 9229
+ 150 114
+ 406 9231
= 9232 503
mulS 17 1
law 9234
subst 7638 222 9229 9235 7640
refl 9230
law 9237
subst 9233 9229 222 9236 9238
+ 9226 1
+ 406 516
= 9240 9241
+ 3038 1
+ 465 8
= 9243 9244
all 9245
spec 23 66 1271
spec 9246 67 9247
spec 9242 17 9248
subst 9228 9230 9188 9239 9249
= 9223 4103
refl 9221
law 9252
subst 9251 65 68 1271 9253
subst 9224 9225 9188 9250 9254
mulS 17 8
law 9256
subst 9220 9221 9188 9255 9257
= 9216 262
refl 9187
law 9260
subst 9259 7957 9 7975 9261
subst 9217 9218 9188 9258 9262
intro 9263
gen 9264
mp 9191 9215 9265
gen 9266
gen 9267
mp 72 9186 9268
intro 9269
* 195 5
= 223 9271
imp 62 9272
all 9273
= 9056 48
ind 62
= 3300 1
subst 9277 0 48 5288 9060
mp 9275 9276 9278
= 7721 1
= 9112 1
+ 61 5
* 6 17
= 1 9283
spec 59 1 1271
spec 58 5 9285
refl 9271
law 9287
subst 9284 9271 9282 9286 9288
= 9112 42
refl 9110
law 9291
subst 9290 56 61 1271 9292
subst 9281 9282 9271 9289 9293
subst 9280 9110 9271 9294 9117
intro 9295
gen 9296
mp 9274 9279 9297
gen 9298
mp 64 9270 9299
intro 9300
* 6 195
+ 223 195
= 9302 9303
imp 58 9304
all 9305
+ 9056 0
= 4898 9307
ind 58
= 4902 1
+ 3300 0
= 1 9311
add0 9056
law 9313
refl 9307
law 9315
subst 9312 9307 9056 9314 9316
subst 1611 9056 9307 9317 9087
subst 9310 0 9307 9318 4906
mp 9308 9309 9319
* 170 6
= 9321 1
+ 5497 170
= 9323 1
+ 57 6
+ 66 5
+ 9326 170
= 9327 1
+ 57 5
s 9329
+ 9326 17
s 9331
= 9332 1
+ 9110 1
s 9334
+ 9112 5
s 9336
= 9337 1
+ 9110 195
+ 9112 6
= 9340 8243
refl 9339
law 9342
subst 9341 9110 223 9120 9343
= 1 9340
addS 9110 1
law 9346
subst 9345 9339 9335 9347 9343
subst 9338 9339 9303 9344 9348
= 9332 195
+ 9326 1
+ 538 5
= 9351 9352
+ 2970 1
+ 503 5
= 9354 9355
all 9356
spec 29 56 1271
spec 9357 1 9358
spec 9353 5 9359
refl 9330
law 9361
subst 9350 9329 9334 9360 9362
subst 9333 9335 9303 9349 9363
addS 57 5
law 9365
subst 9328 9330 9303 9364 9366
= 9323 8247
subst 9368 55 57 1271 5039
subst 9324 9325 9303 9367 9369
mulS 6 1
law 9371
subst 9322 5037 9303 9370 9372
intro 9373
gen 9374
mp 9306 9320 9375
gen 9376
mp 60 9301 9377
intro 9378
= 7809 1
+ 9056 1
+ 3300 5
= 9382 1
= 9382 13
refl 9381
law 9385
subst 9384 9056 0 9060 9386
subst 9383 2 1 2979 9387
mulS 1 0
law 9389
subst 9380 9381 1 9388 9390
gen 9391
mp 54 9379 9392
intro 9393
* 0 195
= 9395 0
imp 49 9396
all 9397
* 0 0
= 9399 0
ind 49
mul0 0
law 9402
mp 9400 9401 9403
* 0 6
= 9405 1
+ 48 0
+ 2982 0
= 9408 1
add0 48
law 9410
subst 9409 48 0 1271 9411
mulS 0 1
law 9413
subst 9406 9407 0 9412 9414
intro 9415
gen 9416
mp 9398 9404 9417
mp 50 9394 9418
intro 9419
= 115 25
imp 9421 5334
= 130 8
imp 9423 3056
all 9424
spec 40 17 1271
spec 9425 5 9426
spec 9422 1 9427
= 137 1
= 4068 1
spec 14 5 4611
subst 9430 13 8 9431 1271
subst 9429 42 8 9432 4106
mp 36 9428 9433
intro 9434
gen 9435
gen 9436
gen 9437
mp 47 9420 9438
intro 9439
+ 17 195
= 9441 7957
imp 9442 37
imp 38 9443
all 9444
= 4557 4617
imp 9446 106
ind 38
subst 9034 4617 1 4621 1271
subst 481 4557 1 9449 6752
intro 9450
mp 9447 9448 9451
= 8316 9
inj 25 8
law 9454
+ 114 6
= 9456 1
subst 9457 7957 9 7975 1271
= 1 9456
addS 17 1
law 9460
refl 9441
law 9462
subst 9459 9441 8316 9461 9463
subst 8319 9441 9 9458 9464
mp 9453 9455 9465
mp 36 1271 9466
intro 9467
intro 9468
gen 9469
mp 9445 9452 9470
gen 9471
gen 9472
mp 41 9440 9473
intro 9474
+ 114 18
= 9476 1
+ 337 5
= 9478 1
+ 7200 1
+ 305 1
+ 17 115
= 9481 9482
spec 8445 17 8446
spec 9483 1 9484
= 9478 13
spec 4104 5 4105
refl 19
law 9488
subst 9486 18 7200 9487 9489
subst 9479 9480 31 9485 9490
= 1 9478
+ 337 1
+ 114 25
= 9493 9494
spec 6965 5 6966
spec 9495 1 9496
subst 9492 19 20 9497 9489
subst 9477 19 31 9491 9498
gen 9499
gen 9500
gen 9501
mp 35 9475 9502
intro 9503
+ 17 13
+ 137 17
= 1 9506
spec 6965 1 6966
spec 8444 5 9508
refl 26
law 9510
subst 9507 26 9505 9509 9511
= 9476 115
refl 20
law 9514
subst 9513 8 13 7222 9515
subst 9477 9505 26 9512 9516
subst 9479 20 26 9517 9497
gen 9518
gen 9519
gen 9520
mp 30 9504 9521
intro 9522
+ 18 195
+ 17 7957
= 9524 9525
imp 21 9526
all 9527
+ 8 0
+ 5 4617
= 9529 9530
ind 21
+ 18 0
= 9533 1
= 18 25
= 1 4557
refl 4617
law 9537
subst 9536 4617 1 4621 9538
subst 9535 1 4617 9539 6761
add0 8
law 9541
subst 9534 8 9530 9540 9542
mp 9531 9532 9543
+ 337 6
= 9545 1
s 19
s 9478
= 9548 1
s 20
s 9476
= 9551 1
+ 17 9
+ 114 7970
= 9554 115
refl 9553
law 9556
subst 9555 9 7957 7978 9557
= 1 9554
addS 17 8
law 9560
subst 9559 9553 9550 9561 9557
subst 9552 9553 9525 9558 9562
= 9548 195
refl 9547
law 9565
subst 9564 19 20 1271 9566
subst 9549 9550 9525 9563 9567
addS 18 1
law 9569
subst 9546 9547 9525 9568 9570
intro 9571
gen 9572
mp 9528 9544 9573
gen 9574
gen 9575
mp 24 9523 9576
intro 9577
+ 195 5
= 7957 9579
imp 14 9580
all 9581
= 4617 2
ind 14
= 1 7253
refl 2
law 9586
subst 9585 2 1 2979 9587
subst 9032 1 2 9588 4621
mp 9583 9584 9589
s 13
+ 6 17
= 1 9592
spec 11 1 1271
spec 10 5 9594
refl 9579
law 9596
subst 9593 9579 9591 9595 9597
= 7970 195
refl 9
law 9600
subst 9599 8 13 1271 9601
subst 7971 9591 9579 9598 9602
subst 8255 9 9579 9603 7975
intro 9604
gen 9605
mp 9582 9590 9606
gen 9607
mp 16 9578 9608
intro 9609
+ 6 195
s 7957
= 9611 9612
imp 10 9613
all 9614
+ 195 0
= 9616 4618
ind 10
+ 6 0
= 9619 1
subst 8196 1 4617 9539 8218
add0 195
law 9622
subst 9620 195 4618 9621 9623
mp 9617 9618 9624
+ 170 6
= 9626 1
s 7
s 8256
= 9629 1
s 9
s 7970
= 9632 195
refl 9631
law 9634
subst 9633 9 7957 7978 9635
= 9629 195
refl 9628
law 9638
subst 9637 7 9 1271 9639
subst 9630 9631 9612 9636 9640
addS 6 1
law 9642
subst 9627 9628 9612 9641 9643
intro 9644
gen 9645
mp 9615 9625 9646
gen 9647
mp 12 9610 9648
intro 9649
+ 0 195
= 9651 195
imp 3 9652
all 9653
+ 0 0
= 9655 0
ind 3
add0 0
law 9658
mp 9656 9657 9659
+ 0 6
= 9661 1
s 2
s 7253
= 9664 195
refl 9663
law 9666
subst 9665 2 1 1271 9667
addS 0 1
law 9669
subst 9662 9663 195 9668 9670
intro 9671
gen 9672
mp 9654 9660 9673
mp 4 9650 9674"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 * n3) + (n0 * n4)) = ((n2 * n3) + (n0 * n5))) → False)) → False) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((n4 * n6) = n0) → False)) → False) → (((((∀ n6 : Nat, (((n4 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n1 + (n5 * n6)) = (n2 + (n5 * n7))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n1 * n3) + (n0 * n4)) = ((n2 * n3) + (n0 * n5))))) → (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, ((n4 * n6) = n0)) ∧ ((∃ n6 : Nat, ((n4 * n6) = n3)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n3)) → (∃ n7 : Nat, ((n6 * n7) = n4))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n0))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n1 + (n5 * n6)) = (n2 + (n5 * n7))))))))))))))) :=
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
