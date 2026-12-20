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
  peanis_table% "v n4
v n5
v n1
* 1 2
+ 0 3
v n3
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
* 2 6
= 17 0
imp 18 10
all 19
imp 20 10
= 17 5
imp 22 10
all 23
imp 24 10
v n2
= 17 26
imp 27 10
all 28
imp 29 10
imp 25 30
imp 30 25
imp 32 10
imp 31 33
imp 34 10
imp 21 35
imp 16 36
all 37
all 38
all 39
all 40"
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
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 52 0
bot
imp 81 82
all 83
imp 84 82
all 85
= 8 5
imp 87 82
all 88
imp 89 82
all 90
= 2 5
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
* 120 17
+ 126 1
* 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
+ 105 5
+ 139 1
= 140 18
imp 141 82
all 142
imp 143 82
imp 144 110
all 145
all 146
all 147
s 17
+ 149 1
= 150 6
imp 151 82
all 152
imp 153 82
imp 101 154
all 155
all 156
= 7 5
imp 158 82
all 159
imp 160 82
imp 161 82
all 162
= 1 0
imp 164 82
s 1
= 5 166
imp 167 82
all 168
imp 169 82
imp 165 170
all 171
imp 101 82
= 8 17
imp 174 82
all 175
imp 176 82
imp 173 177
all 178
all 179
imp 97 82
= 150 5
imp 182 82
all 183
imp 184 82
imp 181 185
imp 101 186
all 187
all 188
imp 177 97
imp 101 190
all 191
all 192
= 8 0
imp 194 82
all 195
imp 196 82
imp 197 164
all 198
* 105 1
= 200 17
imp 201 82
all 202
imp 203 82
= 200 18
imp 205 82
all 206
imp 207 82
= 200 5
imp 209 82
all 210
imp 211 82
imp 208 212
imp 204 213
all 214
all 215
all 216
imp 208 204
imp 212 218
all 219
all 220
all 221
+ 17 128
+ 0 200
= 223 224
imp 225 82
all 226
imp 227 82
imp 228 82
all 229
imp 230 82
= 63 5
imp 232 82
all 233
imp 234 82
imp 231 235
all 236
all 237
v n5
* 239 5
+ 120 240
* 239 1
+ 105 242
= 241 243
imp 244 82
all 245
imp 246 82
imp 247 82
all 248
imp 249 82
+ 105 240
+ 17 242
= 251 252
imp 253 82
all 254
imp 255 82
imp 256 82
all 257
imp 258 82
= 241 252
imp 260 82
all 261
imp 262 82
imp 263 82
all 264
imp 265 82
imp 259 266
imp 250 267
all 268
all 269
all 270
all 271
* 120 5
+ 105 273
* 120 1
+ 17 275
= 274 276
imp 277 82
all 278
imp 279 82
imp 280 82
all 281
imp 282 82
+ 17 273
+ 105 275
= 284 285
imp 286 82
all 287
imp 288 82
imp 289 82
all 290
imp 291 82
imp 283 292
all 293
all 294
all 295
= 275 105
imp 297 82
all 298
imp 299 82
imp 283 259
imp 300 301
all 302
all 303
all 304
all 305
imp 235 231
all 307
all 308
= 52 17
imp 310 82
all 311
imp 312 82
= 52 105
imp 314 82
all 315
imp 316 82
imp 313 317
imp 317 313
hyp
+ 105 62
+ 0 63
= 321 322
imp 323 82
all 324
imp 325 82
imp 326 82
all 327
imp 328 82
spec 237 1 320
spec 236 5 330
+ 120 62
= 332 322
imp 333 82
all 334
imp 335 82
imp 336 82
all 337
imp 338 82
+ 120 63
= 321 340
imp 341 82
all 342
imp 343 82
imp 344 82
all 345
imp 346 82
+ 120 128
+ 239 200
= 348 349
imp 350 82
all 351
imp 352 82
imp 353 82
all 354
imp 355 82
+ 239 128
+ 17 200
= 357 358
imp 359 82
all 360
imp 361 82
imp 362 82
all 363
imp 364 82
= 348 358
imp 366 82
all 367
imp 368 82
imp 369 82
all 370
imp 371 82
imp 365 372
imp 356 373
+ 239 273
= 375 285
imp 376 82
all 377
imp 378 82
imp 379 82
all 380
imp 381 82
= 375 276
imp 383 82
all 384
imp 385 82
imp 386 82
all 387
imp 388 82
imp 283 389
imp 382 390
all 391
spec 271 1 320
spec 270 5 393
spec 392 17 394
spec 374 0 395
+ 105 63
= 332 397
imp 398 82
all 399
imp 400 82
imp 401 82
all 402
imp 403 82
= 223 349
imp 405 82
all 406
imp 407 82
imp 408 82
all 409
imp 410 82
imp 365 411
spec 295 1 320
spec 294 17 413
spec 412 5 414
= 52 120
imp 416 82
all 417
imp 418 82
= 63 239
imp 420 82
all 421
imp 422 82
v n6
* 424 5
+ 239 425
* 424 1
+ 17 427
= 426 428
imp 429 82
all 430
imp 431 82
imp 432 82
all 433
imp 434 82
imp 435 365
imp 423 436
= 200 424
imp 438 82
all 439
imp 440 82
v n7
* 442 5
+ 105 443
* 442 1
+ 17 445
= 444 446
imp 447 82
all 448
imp 449 82
imp 450 82
all 451
imp 452 82
imp 453 283
imp 441 454
all 455
spec 305 1 320
spec 304 105 457
spec 456 17 458
spec 437 5 459
mp 419 460 320
mp 250 461 320
mp 404 415 462
mp 347 396 463
spec 308 1 320
spec 307 17 465
mp 317 466 320
mp 339 464 467
mp 329 331 468
intro 469
mp 319 320 470
spec 236 17 330
+ 120 200
= 357 473
imp 474 82
all 475
imp 476 82
imp 477 82
all 478
imp 479 82
imp 372 365
imp 480 481
+ 424 273
= 483 285
imp 484 82
all 485
imp 486 82
imp 487 82
all 488
imp 489 82
= 483 276
imp 491 82
all 492
imp 493 82
imp 494 82
all 495
imp 496 82
imp 283 497
imp 490 498
all 499
spec 270 17 393
spec 500 5 501
spec 482 0 502
= 223 473
imp 504 82
all 505
imp 506 82
imp 507 82
all 508
imp 509 82
imp 372 510
spec 294 5 413
spec 511 17 512
+ 120 242
= 251 514
imp 515 82
all 516
imp 517 82
imp 518 82
all 519
imp 520 82
+ 120 425
= 522 428
imp 523 82
all 524
imp 525 82
imp 526 82
all 527
imp 528 82
imp 529 372
imp 423 530
spec 456 5 458
spec 531 17 532
mp 419 533 320
+ 17 425
+ 239 427
= 535 536
imp 537 82
all 538
imp 539 82
imp 540 82
all 541
imp 542 82
imp 435 543
+ 17 443
+ 105 445
= 545 546
imp 547 82
all 548
imp 549 82
imp 550 82
all 551
imp 552 82
imp 453 553
all 554
spec 295 105 320
spec 555 17 556
spec 544 5 557
mp 250 558 320
mp 521 534 559
mp 347 513 560
mp 404 503 561
spec 307 5 465
mp 313 563 320
mp 329 562 564
mp 339 472 565
intro 566
mp 318 471 567
intro 568
intro 569
intro 570
gen 571
gen 572
gen 573
gen 574
intro 575
+ 0 275
= 274 577
imp 578 82
all 579
imp 580 82
imp 581 82
all 582
imp 583 82
* 105 0
+ 17 585
= 586 224
imp 587 82
all 588
imp 589 82
spec 582 0 320
* 17 0
+ 5 592
= 593 322
spec 588 1 320
= 586 1
= 17 1
= 128 1
* 1 17
+ 0 128
= 1 600
= 600 1
+ 0 599
spec 3 599 320
= 600 2
* 1 105
= 200 606
spec 59 17 320
spec 607 1 608
refl 322
law 610
subst 605 63 599 609 611
subst 602 603 599 604 612
subst 601 322 599 613 611
subst 598 599 322 614 609
= 1 128
refl 63
law 617
subst 616 63 5 320 618
subst 597 63 322 615 619
+ 5 0
add0 5
law 622
= 586 25
mul0 17
law 625
refl 593
law 627
subst 624 592 0 626 628
subst 596 621 5 623 629
subst 596 5 322 620 630
mp 594 595 631
intro 632
mp 590 591 633
intro 634
mp 584 320 635
intro 636
gen 637
mp 234 320 638
intro 639
dne 640
intro 641
gen 642
gen 643
mp 309 576 644
intro 645
+ 105 427
= 522 647
imp 648 82
all 649
imp 650 82
imp 651 82
all 652
imp 653 82
+ 239 443
+ 120 445
= 655 656
imp 657 82
all 658
imp 659 82
imp 660 82
all 661
imp 662 82
v n8
* 664 5
+ 424 665
* 664 1
+ 239 667
= 666 668
imp 669 82
all 670
imp 671 82
imp 672 82
all 673
imp 674 82
* 105 17
* 442 676
+ 239 677
= 678 656
imp 679 82
all 680
imp 681 82
spec 673 62 320
* 424 62
+ 120 684
* 424 63
+ 105 686
= 685 687
spec 680 63 320
= 678 1
* 424 17
* 691 5
+ 120 692
* 442 105
* 694 17
+ 239 695
= 696 1
+ 239 691
= 698 1
= 522 1
* 691 1
+ 105 701
* 694 5
+ 120 703
= 704 1
* 17 424
* 1 706
+ 707 105
* 442 128
+ 120 709
= 1 710
= 710 1
+ 105 707
+ 1 120
= 121 714
spec 15 105 320
spec 715 707 716
= 710 121
= 709 1
* 424 599
* 5 105
* 442 721
= 722 1
* 1 691
* 5 694
= 725 52
* 1 442
= 445 727
spec 59 424 320
spec 728 17 729
refl 724
law 731
subst 726 691 706 730 732
* 1 424
* 734 17
* 5 442
* 736 1
* 5 445
= 737 738
spec 79 1 320
spec 78 424 740
spec 739 17 741
* 427 17
* 443 105
= 744 606
spec 728 1 729
refl 743
law 747
subst 745 427 734 746 748
= 1 744
* 443 1
* 442 52
= 751 752
* 665 1
* 664 52
= 754 755
all 756
spec 79 424 320
spec 757 1 758
spec 753 17 759
subst 750 743 720 760 748
subst 723 743 735 749 761
subst 723 735 724 742 762
subst 723 724 707 733 763
= 709 445
refl 686
law 766
subst 765 63 599 609 767
subst 719 720 707 764 768
refl 687
law 770
subst 718 686 707 769 771
subst 712 713 708 717 772
subst 711 687 708 773 771
= 704 121
= 703 1
* 706 1
* 105 442
* 778 5
= 779 1
* 17 734
* 105 736
= 782 1
* 599 424
* 721 1
* 5 200
= 785 786
spec 78 17 740
spec 787 424 788
* 63 424
* 128 442
= 791 727
refl 790
law 793
subst 792 63 599 609 794
= 1 791
* 128 1
* 105 52
= 797 798
* 273 1
* 120 52
= 800 801
all 802
spec 79 17 320
spec 803 1 804
spec 799 424 805
subst 796 790 781 806 794
subst 783 790 784 795 807
subst 783 784 707 789 808
* 17 427
* 105 443
= 811 200
refl 810
law 813
subst 812 427 734 746 814
* 778 1
* 105 445
= 816 817
spec 803 424 804
spec 818 1 819
subst 780 810 781 815 820
subst 780 781 707 809 821
= 703 57
refl 701
law 824
subst 823 691 706 730 825
subst 776 777 707 822 826
refl 702
law 828
subst 775 701 707 827 829
subst 705 713 708 717 830
subst 705 708 687 774 831
+ 120 57
= 522 833
= 1 694
refl 691
law 836
subst 835 691 239 320 837
refl 243
law 839
subst 834 239 691 838 840
subst 700 702 687 832 841
subst 699 243 687 842 320
+ 239 599
= 696 844
refl 693
law 846
subst 845 691 239 320 847
subst 697 241 687 843 848
* 5 706
+ 850 120
= 1 696
+ 120 850
+ 239 1
+ 1 239
= 854 855
spec 15 120 320
spec 856 850 857
= 696 854
= 695 1
* 706 5
* 778 17
= 862 1
* 5 424
* 17 864
* 17 442
* 105 866
= 867 1
* 5 17
* 869 424
* 17 105
* 871 1
* 17 200
= 872 873
all 799
spec 79 5 320
spec 875 17 876
spec 874 424 877
* 62 424
* 676 442
= 880 727
spec 607 5 608
refl 879
law 883
subst 881 62 869 882 884
= 1 880
* 676 1
* 105 63
= 887 888
spec 803 5 804
spec 889 424 890
subst 886 879 865 891 884
subst 868 879 870 885 892
subst 868 870 850 878 893
* 17 425
* 442 17
* 105 896
= 897 200
spec 728 5 729
refl 895
law 900
subst 898 425 864 899 901
spec 818 5 819
subst 863 895 865 902 903
subst 863 865 850 894 904
= 695 599
refl 692
law 907
subst 906 691 706 730 908
subst 860 861 850 905 909
subst 859 692 850 910 847
subst 697 853 851 858 911
subst 852 693 851 912 847
= 678 854
= 677 1
* 424 869
* 442 871
= 917 1
* 5 691
* 17 694
= 920 63
refl 919
law 922
subst 921 691 706 730 923
* 864 17
* 866 1
* 17 445
= 926 927
spec 875 424 876
spec 928 17 929
* 425 17
* 896 105
= 932 606
refl 931
law 934
subst 933 425 864 899 935
= 1 932
* 896 1
* 442 63
= 938 939
spec 757 5 758
spec 940 17 941
subst 937 931 916 942 935
subst 918 931 925 936 943
subst 918 925 919 930 944
subst 918 919 850 924 945
= 677 445
refl 684
law 948
subst 947 62 869 882 949
subst 915 916 850 946 950
refl 685
law 952
subst 914 684 850 951 953
subst 690 853 851 858 954
subst 690 851 693 913 955
subst 690 693 687 849 956
mp 688 689 957
intro 958
mp 682 683 959
intro 960
mp 675 320 961
intro 962
gen 963
mp 246 320 964
intro 965
dne 966
mp 663 320 967
intro 968
gen 969
mp 249 320 970
intro 971
dne 972
mp 654 320 973
intro 974
gen 975
mp 299 320 976
intro 977
dne 978
intro 979
intro 980
gen 981
gen 982
gen 983
gen 984
mp 306 646 985
intro 986
= 522 536
imp 988 82
all 989
imp 990 82
imp 991 82
all 992
imp 993 82
spec 992 1 320
= 276 274
spec 516 5 320
* 239 17
+ 120 998
= 1 999
refl 274
law 1001
subst 1000 274 276 320 1002
mp 996 997 1003
intro 1004
mp 518 995 1005
intro 1006
mp 994 320 1007
intro 1008
gen 1009
mp 279 320 1010
intro 1011
dne 1012
mp 521 320 1013
intro 1014
gen 1015
mp 282 320 1016
intro 1017
dne 1018
intro 1019
gen 1020
gen 1021
gen 1022
mp 296 987 1023
intro 1024
= 426 647
imp 1026 82
all 1027
imp 1028 82
imp 1029 82
all 1030
imp 1031 82
+ 424 443
= 1033 656
imp 1034 82
all 1035
imp 1036 82
imp 1037 82
all 1038
imp 1039 82
+ 442 665
= 1041 668
imp 1042 82
all 1043
imp 1044 82
imp 1045 82
all 1046
imp 1047 82
v n9
* 1049 5
+ 664 1050
* 1049 1
+ 424 1052
= 1051 1053
imp 1054 82
all 1055
imp 1056 82
imp 1057 82
all 1058
imp 1059 82
+ 120 17
* 664 1061
+ 442 1062
= 1063 668
imp 1064 82
all 1065
imp 1066 82
spec 1058 139 320
* 442 139
+ 424 1069
* 442 25
+ 120 1071
= 1070 1072
spec 1065 25 320
= 1063 1
+ 424 694
+ 1076 443
* 664 120
+ 442 1078
* 664 17
+ 1079 1080
= 1081 1
+ 239 896
+ 1083 443
* 664 105
+ 424 1085
+ 1086 1080
= 1087 1
+ 655 896
+ 424 1080
+ 1090 1085
= 1091 1
+ 656 896
+ 239 665
+ 1094 1085
= 1095 1
+ 866 120
+ 727 1097
* 664 139
+ 239 1099
= 1 1100
= 1100 1
+ 727 866
+ 120 1103
* 5 664
* 105 664
+ 1105 1106
+ 239 1107
= 1108 1
+ 120 866
+ 727 1110
+ 239 1106
+ 1105 1112
+ 1105 1
= 1113 1114
spec 856 866 857
refl 1111
law 1117
subst 1115 1110 1097 1116 1118
+ 239 1114
+ 1105 854
= 1120 1121
+ 424 8
+ 424 1
+ 5 1124
= 1123 1125
all 1126
spec 34 120 320
spec 1127 727 1128
spec 1122 866 1129
subst 1109 1111 1098 1119 1130
= 1100 854
= 1099 1
* 442 42
+ 5 105
* 664 1135
= 1136 1
+ 445 896
+ 665 1085
= 1139 1
+ 727 896
+ 1105 1085
= 1142 1114
* 1 664
= 667 1144
spec 59 442 320
spec 1145 17 1146
refl 1141
law 1148
subst 1143 896 866 1147 1149
+ 1 1085
= 1139 1151
spec 1145 1 1146
refl 1138
law 1154
subst 1152 445 727 1153 1155
subst 1140 1141 1103 1150 1156
* 664 8
+ 665 667
= 1158 1159
* 1049 8
+ 1050 1052
= 1161 1162
all 1163
spec 67 442 320
spec 1164 1 1165
spec 1160 17 1166
subst 1137 1138 1103 1157 1167
= 1099 667
+ 1 105
= 106 1170
spec 15 17 320
spec 1171 1 1172
refl 1071
law 1174
subst 1169 25 42 1173 1175
subst 1133 1134 1103 1168 1176
refl 1072
law 1178
subst 1132 1071 1103 1177 1179
subst 1102 1104 1098 1131 1180
subst 1101 1072 1098 1181 1179
+ 727 120
+ 1183 866
+ 1105 239
+ 1185 1106
= 1186 1
+ 1185 1
= 1188 1121
* 17 1049
+ 1190 5
+ 1191 1
+ 1190 8
= 1192 1193
all 1194
spec 23 727 320
spec 1195 120 1196
spec 1189 866 1197
subst 1187 1111 1098 1119 1198
+ 1183 896
+ 1185 1085
= 1201 1188
refl 1200
law 1203
subst 1202 896 866 1147 1204
= 1095 1151
= 1094 1
+ 120 727
spec 856 727 857
= 1094 854
refl 656
law 1211
subst 1210 445 727 1153 1212
subst 1207 1208 1183 1209 1213
refl 1093
law 1215
subst 1206 656 1183 1214 1216
subst 1096 1200 1184 1205 1217
subst 1096 1184 1098 1199 1218
subst 1096 1098 1072 1182 1219
= 1091 1151
refl 1089
law 1222
subst 1221 655 656 320 1223
subst 1092 1093 1072 1220 1224
+ 866 239
+ 736 1226
= 1 1091
+ 736 239
+ 1229 866
* 17 664
+ 1231 424
+ 1232 1106
= 1233 1
+ 239 866
+ 736 1235
+ 424 1106
+ 1231 1237
+ 1231 1
= 1238 1239
+ 1 424
= 1124 1241
spec 15 239 320
spec 1242 866 1243
refl 1236
law 1245
subst 1240 1235 1226 1244 1246
+ 1232 1
+ 1231 1124
= 1248 1249
* 105 1049
+ 1251 5
+ 1252 1
+ 1251 8
= 1253 1254
all 1255
spec 23 736 320
spec 1256 239 1257
spec 1250 866 1258
subst 1234 1236 1227 1247 1259
+ 1229 896
+ 1232 1085
= 1262 1248
refl 1261
law 1264
subst 1263 896 866 1147 1265
= 1090 1
+ 239 736
spec 1242 736 1243
= 1090 1124
spec 1145 5 1146
refl 655
law 1272
subst 1270 443 736 1271 1273
subst 1267 1268 1229 1269 1274
subst 1221 655 1229 1275 1223
subst 1092 1261 1230 1266 1276
subst 1092 1230 1227 1260 1277
subst 1228 1089 1227 1278 1223
+ 1226 736
+ 1106 424
+ 1281 1231
= 1282 1
+ 866 1229
+ 1106 1239
+ 1106 1
+ 1231 1286
= 1285 1287
* 120 1049
+ 1289 8
+ 1289 1
+ 5 1291
= 1290 1292
all 1293
spec 34 866 320
spec 1294 736 1295
spec 1288 239 1296
+ 866 1268
+ 424 1231
+ 1106 1299
= 1300 1286
refl 1298
law 1302
subst 1301 1268 1229 1269 1303
+ 1281 1
+ 1106 1124
= 1305 1306
+ 1289 5
+ 1308 1
= 1309 1290
all 1310
spec 23 866 320
spec 1311 239 1312
spec 1307 736 1313
subst 1283 1298 1284 1304 1314
subst 1283 1284 1227 1297 1315
+ 1226 443
+ 1281 1080
= 1318 1305
refl 1317
law 1320
subst 1319 443 736 1271 1321
+ 1 1080
= 1087 1323
= 1086 1
= 1086 1124
refl 1083
law 1327
subst 1326 896 866 1147 1328
subst 1325 1235 1226 1244 1329
refl 1084
law 1331
subst 1324 1083 1226 1330 1332
subst 1088 1317 1280 1322 1333
subst 1088 1280 1227 1316 1334
subst 1088 1227 1089 1279 1335
subst 1088 1089 1072 1225 1336
= 1081 1323
refl 1077
law 1339
subst 1338 1076 1083 320 1340
subst 1082 1084 1072 1337 1341
+ 778 424
+ 736 1343
= 1 1081
+ 1343 736
* 120 664
+ 1347 442
+ 1348 1231
= 1349 1
+ 736 424
+ 778 1351
+ 1347 1239
+ 1347 1
+ 1231 1354
= 1353 1355
* 239 1049
+ 1357 8
+ 1357 1
+ 5 1359
= 1358 1360
all 1361
spec 34 778 320
spec 1362 736 1363
spec 1356 424 1364
+ 424 736
+ 778 1366
+ 442 1231
+ 1347 1368
= 1369 1354
+ 442 1
+ 1 442
= 1371 1372
spec 15 424 320
spec 1373 736 1374
refl 1367
law 1376
subst 1370 1366 1351 1375 1377
+ 1348 1
+ 1347 1371
= 1379 1380
+ 1357 5
+ 1382 1
= 1383 1358
all 1384
spec 23 778 320
spec 1385 424 1386
spec 1381 736 1387
subst 1350 1367 1352 1378 1388
subst 1350 1352 1344 1365 1389
+ 1343 443
+ 1348 1080
= 1392 1379
refl 1391
law 1394
subst 1393 443 736 1271 1395
= 1079 1
+ 424 778
spec 1373 778 1374
= 1079 1371
spec 1145 105 1146
refl 1076
law 1402
subst 1400 694 778 1401 1403
subst 1397 1398 1343 1399 1404
subst 1338 1076 1343 1405 1340
subst 1082 1391 1346 1396 1406
subst 1082 1346 1344 1390 1407
subst 1345 1077 1344 1408 1340
+ 736 778
+ 424 1410
+ 1231 1347
+ 442 1412
= 1413 1
+ 736 1398
+ 442 1347
+ 1231 1416
= 1417 1239
refl 1415
law 1419
subst 1418 1398 1343 1399 1420
+ 442 1239
+ 1231 1371
= 1422 1423
+ 664 8
+ 664 1
+ 5 1426
= 1425 1427
all 1428
spec 34 424 320
spec 1429 736 1430
spec 1424 778 1431
subst 1414 1415 1344 1421 1432
= 1063 1371
= 1062 1
* 442 1135
+ 17 120
* 664 1437
= 1438 1
+ 443 694
+ 1080 1078
= 1441 1
+ 736 694
+ 1231 1078
= 1444 1239
refl 1443
law 1446
subst 1445 694 778 1401 1447
+ 1 1078
= 1441 1449
refl 1440
law 1451
subst 1450 443 736 1271 1452
subst 1442 1443 1410 1448 1453
* 664 25
+ 1080 667
= 1455 1456
spec 1164 5 1165
spec 1457 105 1458
subst 1439 1440 1410 1454 1459
= 1062 667
spec 715 5 716
refl 1069
law 1463
subst 1461 139 1135 1462 1464
subst 1435 1436 1410 1460 1465
refl 1070
law 1467
subst 1434 1069 1410 1466 1468
subst 1075 1411 1344 1433 1469
subst 1075 1344 1077 1409 1470
subst 1075 1077 1072 1342 1471
mp 1073 1074 1472
intro 1473
mp 1067 1068 1474
intro 1475
mp 1060 320 1476
intro 1477
gen 1478
mp 659 320 1479
intro 1480
dne 1481
mp 1048 320 1482
intro 1483
gen 1484
mp 662 320 1485
intro 1486
dne 1487
mp 1040 320 1488
intro 1489
gen 1490
mp 246 320 1491
intro 1492
dne 1493
mp 1032 320 1494
intro 1495
gen 1496
mp 249 320 1497
intro 1498
dne 1499
intro 1500
intro 1501
gen 1502
gen 1503
gen 1504
gen 1505
mp 272 1025 1506
intro 1507
+ 105 126
= 275 1509
imp 1510 82
all 1511
imp 1512 82
= 275 126
imp 1514 82
all 1515
imp 1516 82
= 242 5
imp 1518 82
all 1519
imp 1520 82
+ 120 5
= 242 1522
imp 1523 82
all 1524
imp 1525 82
= 242 120
imp 1527 82
all 1528
imp 1529 82
imp 1526 1530
imp 1521 1531
= 427 5
imp 1533 82
all 1534
imp 1535 82
= 427 18
imp 1537 82
all 1538
imp 1539 82
= 427 17
imp 1541 82
all 1542
imp 1543 82
imp 1540 1544
imp 1536 1545
all 1546
spec 221 105 320
spec 1547 17 1548
spec 1532 128 1549
= 128 128
spec 1515 5 320
refl 128
law 1553
mp 1551 1552 1554
intro 1555
mp 1517 1550 1556
= 200 223
spec 1511 1 320
= 273 1
= 1 1509
refl 223
law 1562
subst 1561 223 224 320 1563
+ 0 273
= 1 1565
= 1565 1
+ 0 606
spec 3 606 320
= 1565 2
* 1 120
= 275 1571
spec 59 105 320
spec 1572 1 1573
refl 224
law 1575
subst 1570 200 606 1574 1576
subst 1567 1568 606 1569 1577
subst 1566 224 606 1578 1576
subst 1560 606 224 1579 1574
subst 1560 224 223 1564 1580
mp 1558 1559 1581
intro 1582
mp 1513 1557 1583
mp 300 320 1584
intro 1585
gen 1586
mp 227 320 1587
intro 1588
dne 1589
mp 204 320 1590
intro 1591
gen 1592
mp 230 320 1593
intro 1594
dne 1595
intro 1596
gen 1597
gen 1598
mp 238 1508 1599
intro 1600
+ 5 17
= 200 1602
imp 1603 82
all 1604
imp 1605 82
= 275 17
imp 1607 82
all 1608
imp 1609 82
= 275 18
imp 1611 82
all 1612
imp 1613 82
= 275 5
imp 1615 82
all 1616
imp 1617 82
imp 1614 1618
imp 1610 1619
= 242 17
imp 1621 82
all 1622
imp 1623 82
= 242 18
imp 1625 82
all 1626
imp 1627 82
imp 1628 1521
imp 1624 1629
all 1630
spec 216 17 320
spec 1631 1 1632
spec 1620 5 1633
mp 212 1634 320
= 25 42
spec 15 5 320
spec 1636 1 1637
subst 1618 8 13 1638 320
mp 1606 1635 1639
intro 1640
intro 1641
gen 1642
gen 1643
gen 1644
mp 222 1601 1645
intro 1646
+ 105 17
= 275 1648
imp 1649 82
all 1650
= 242 105
imp 1652 82
all 1653
imp 1654 82
+ 120 105
+ 1656 1
= 1657 120
imp 1658 82
all 1659
imp 1660 82
= 17 0
= 1 105
refl 17
law 1664
subst 1663 17 0 320 1665
spec 85 120 320
subst 1536 0 17 1666 1667
intro 1668
= 106 0
imp 1670 82
all 1671
imp 1672 82
spec 198 17 320
+ 105 120
+ 1675 1
+ 0 120
= 1676 1677
imp 1678 82
all 1679
imp 1680 82
+ 1522 1
+ 0 5
= 1682 1683
imp 1684 82
all 1685
imp 1686 82
= 121 0
imp 1688 82
all 1689
imp 1690 82
imp 1687 1691
+ 239 5
+ 1693 1
= 1694 18
imp 1695 82
all 1696
imp 1697 82
= 854 17
imp 1699 82
all 1700
imp 1701 82
imp 1698 1702
all 1703
spec 147 17 320
spec 1704 0 1705
spec 1692 105 1706
= 1657 1677
imp 1708 82
all 1709
imp 1710 82
= 1676 1656
imp 1712 82
all 1713
imp 1714 82
+ 120 239
+ 1716 1
+ 239 120
= 1717 1718
imp 1719 82
all 1720
imp 1721 82
+ 1718 1
= 1723 5
imp 1724 82
all 1725
imp 1726 82
= 1717 5
imp 1728 82
all 1729
imp 1730 82
imp 1727 1731
imp 1722 1732
+ 0 105
+ 239 424
+ 1735 1
= 1736 17
imp 1737 82
all 1738
imp 1739 82
= 1736 5
imp 1741 82
all 1742
imp 1743 82
imp 101 1744
imp 1740 1745
all 1746
+ 17 105
spec 118 1748 320
spec 1747 1648 1749
spec 1733 1734 1750
= 1748 1648
= 1675 1
imp 1753 1731
spec 103 1748 320
spec 1754 1648 1755
= 1 1656
spec 715 17 716
refl 1648
law 1759
subst 1757 1648 1748 1758 1760
mp 1752 1756 1761
mp 1715 1751 1762
= 121 1677
imp 1764 82
all 1765
imp 1766 82
= 1723 239
imp 1768 82
all 1769
imp 1770 82
= 854 5
imp 1772 82
all 1773
imp 1774 82
imp 1775 1727
imp 1771 1776
+ 424 239
+ 1778 1
= 1779 17
imp 1780 82
all 1781
imp 1782 82
= 1779 5
imp 1784 82
all 1785
imp 1786 82
imp 101 1787
imp 1783 1788
all 1789
spec 118 1648 320
spec 1790 105 1791
spec 1777 1734 1792
mp 1661 1793 320
= 105 1734
= 120 1
imp 1796 1775
spec 103 105 320
spec 1797 1734 1798
= 1 1677
spec 3 105 320
refl 1734
law 1802
subst 1800 1734 105 1801 1803
mp 1795 1799 1804
mp 1767 1794 1805
mp 1711 1763 1806
mp 1681 1707 1807
mp 1673 1674 1808
mp 1662 1669 1809
intro 1810
+ 240 1
= 1812 120
imp 1813 82
all 1814
imp 1815 82
= 1657 240
imp 1817 82
all 1818
imp 1819 82
= 1723 691
imp 1821 82
all 1822
imp 1823 82
+ 691 1
= 1825 5
imp 1826 82
all 1827
imp 1828 82
imp 1829 1727
imp 1824 1830
spec 1790 275 1791
spec 1831 105 1832
= 1648 275
= 1656 1
imp 1835 1727
spec 103 1648 320
spec 1836 275 1837
= 1 240
refl 275
law 1840
subst 1839 275 1648 320 1841
mp 1834 1838 1842
mp 1820 1833 1843
+ 998 1
= 1845 120
imp 1846 82
all 1847
imp 1848 82
= 1812 998
imp 1850 82
all 1851
imp 1852 82
* 424 105
= 1825 1854
imp 1855 82
all 1856
imp 1857 82
+ 1854 1
= 1859 5
imp 1860 82
all 1861
imp 1862 82
imp 1863 1829
imp 1858 1864
+ 694 1
= 1866 17
imp 1867 82
all 1868
imp 1869 82
= 1866 5
imp 1871 82
all 1872
imp 1873 82
imp 101 1874
imp 1870 1875
all 1876
spec 118 275 320
spec 1877 273 1878
spec 1865 105 1879
= 854 239
imp 1881 82
all 1882
imp 1883 82
= 1124 424
imp 1885 82
all 1886
imp 1887 82
= 1825 425
imp 1889 82
all 1890
imp 1891 82
imp 101 1892
imp 1888 1893
= 1371 442
imp 1895 82
all 1896
imp 1897 82
+ 896 1
= 1899 443
imp 1900 82
all 1901
imp 1902 82
imp 101 1903
imp 1898 1904
all 1905
= 1426 105
imp 1907 82
all 1908
imp 1909 82
+ 1080 1
= 1911 128
imp 1912 82
all 1913
imp 1914 82
imp 101 1915
imp 1910 1916
all 1917
all 1918
spec 137 120 320
spec 1919 120 1920
spec 1906 1 1921
spec 1894 5 1922
spec 90 120 320
mp 1884 1923 1924
imp 114 82
= 8 105
imp 1927 82
all 1928
imp 1929 82
imp 1926 1930
spec 179 5 320
spec 1931 1 1932
mp 173 1933 320
mp 177 1925 1934
mp 1853 1880 1935
= 273 105
= 998 1
imp 1938 1863
spec 103 273 320
spec 1939 105 1940
mp 1937 1941 320
mp 1849 1936 1942
mp 1816 1844 1943
mp 1661 1811 1944
mp 1655 320 1945
intro 1946
= 427 120
imp 1948 82
all 1949
imp 1950 82
spec 1949 1 320
= 514 1656
+ 1 425
= 1954 714
= 425 120
imp 1955 1956
+ 1 896
= 1958 13
= 896 5
imp 1959 1960
all 1961
spec 46 242 320
spec 1962 105 1963
spec 1957 120 1964
= 426 1
+ 998 242
+ 1854 425
= 1968 1
* 239 25
* 424 139
= 1971 1
= 1971 427
refl 1970
law 1974
subst 1973 25 5 320 1975
subst 1972 240 1656 320 1976
= 1 1971
* 424 106
+ 1854 427
= 1979 1980
* 442 8
+ 443 445
= 1982 1983
all 1984
spec 67 239 320
spec 1985 17 1986
spec 1981 1 1987
subst 1978 1970 1967 1988 1975
subst 1969 1970 1656 1977 1989
= 426 1954
= 1 1854
refl 998
law 1993
subst 1992 998 120 320 1994
refl 514
law 1996
subst 1991 120 998 1995 1997
subst 1966 1967 1656 1990 1998
mp 1953 1965 1999
mp 1652 1952 2000
intro 2001
mp 1951 320 2002
intro 2003
gen 2004
mp 100 320 2005
intro 2006
dne 2007
mp 1655 320 2008
intro 2009
mp 173 1947 2010
intro 2011
dne 2012
mp 1655 320 2013
intro 2014
gen 2015
mp 1651 320 2016
intro 2017
dne 2018
mp 1610 320 2019
intro 2020
gen 2021
mp 203 320 2022
intro 2023
dne 2024
intro 2025
intro 2026
gen 2027
gen 2028
gen 2029
mp 217 1647 2030
intro 2031
spec 192 1 320
spec 191 0 2033
mp 197 2034 320
spec 95 1 320
mp 95 2035 2036
intro 2037
gen 2038
mp 199 2032 2039
intro 2040
= 150 17
imp 2042 82
all 2043
imp 2044 82
spec 162 5 320
s 105
+ 2047 1
= 2048 17
imp 2049 82
all 2050
imp 2051 82
= 2048 5
imp 2053 82
all 2054
imp 2055 82
imp 101 2056
imp 2052 2057
s 120
+ 2059 1
= 2060 17
imp 2061 82
all 2062
imp 2063 82
= 2060 5
imp 2065 82
all 2066
imp 2067 82
imp 101 2068
imp 2064 2069
all 2070
spec 118 6 320
spec 2071 1 2072
spec 2058 5 2073
imp 597 82
imp 2075 2056
imp 114 2076
spec 188 5 320
spec 2077 1 2078
mp 101 2079 320
mp 181 2080 320
mp 185 2074 2081
mp 177 2082 320
mp 2045 2046 2083
intro 2084
dne 2085
intro 2086
intro 2087
gen 2088
gen 2089
mp 193 2041 2090
intro 2091
spec 171 1 320
mp 165 2093 320
= 2060 105
imp 2095 82
all 2096
imp 2097 82
spec 2096 1 320
+ 2059 5
= 2100 1
= 1 1061
refl 139
law 2103
subst 2102 139 17 320 2104
subst 1663 17 139 2105 1665
= 2100 121
= 1 17
refl 5
law 2109
subst 2108 5 166 320 2110
s 0
+ 2112 1170
+ 105 166
+ 120 6
= 1 2115
= 2115 1
+ 2112 1
+ 105 2118
+ 2112 5
+ 120 2120
= 2121 1
+ 2112 106
+ 2112 1522
= 2124 2118
spec 715 1 716
refl 2123
law 2127
subst 2125 106 1170 2126 2128
+ 120 2118
+ 2112 121
= 2130 2131
+ 239 8
+ 5 854
= 2133 2134
all 2135
spec 34 105 320
spec 2136 2112 2137
spec 2132 1 2138
subst 2122 2123 2113 2129 2139
= 2115 121
= 6 1
+ 1 2112
spec 15 1 320
spec 14 2112 2144
+ 5 2112
= 1 2146
= 2146 1
+ 1 0
s 2149
s 621
= 2151 166
add0 1
law 2153
refl 2150
law 2155
subst 2152 2149 1 2154 2156
addS 1 0
law 2158
subst 2148 2150 166 2157 2159
refl 2143
law 2161
subst 2147 2143 166 2160 2162
subst 2142 2143 2118 2145 2163
refl 2114
law 2165
subst 2141 166 2118 2164 2166
subst 2117 2119 2113 2140 2167
subst 2116 2114 2113 2168 2166
+ 2112 105
+ 2170 1
+ 2112 120
+ 2172 5
= 2173 1
+ 2172 1
= 2175 2131
+ 2120 1
+ 2112 8
= 2177 2178
all 2179
spec 23 2112 320
spec 2180 105 2181
spec 2176 1 2182
subst 2174 2123 2113 2129 2183
= 2100 13
= 2059 1
+ 105 2112
spec 715 2112 716
+ 120 2112
= 1 2189
= 2189 1
+ 105 0
s 2192
+ 120 0
s 2194
= 2195 166
add0 105
law 2197
refl 2193
law 2199
subst 2196 2192 105 2198 2200
addS 105 0
law 2202
subst 2191 2193 2047 2201 2203
refl 2187
law 2205
subst 2190 2187 2047 2204 2206
subst 2186 2187 2170 2188 2207
refl 2048
law 2209
subst 2185 2047 2170 2208 2210
subst 2101 2171 2113 2184 2211
subst 2101 2113 2114 2169 2212
subst 2107 166 5 2111 2213
subst 2101 139 17 2106 2214
mp 2049 2099 2215
intro 2216
mp 2098 320 2217
intro 2218
gen 2219
mp 169 2094 2220
intro 2221
dne 2222
mp 2052 320 2223
intro 2224
= 105 1
= 105 106
= 1 5
refl 1
law 2229
subst 2228 1 0 320 2230
= 1 2192
+ 17 0
add0 17
law 2234
refl 2233
law 2236
subst 2232 2233 17 2235 2237
subst 2227 0 1 2231 2238
subst 2226 25 5 320 2239
mp 37 320 2240
intro 2241
dne 2242
mp 2052 320 2243
intro 2244
mp 165 2225 2245
intro 2246
dne 2247
mp 2052 320 2248
intro 2249
gen 2250
mp 100 320 2251
intro 2252
dne 2253
intro 2254
intro 2255
gen 2256
gen 2257
mp 189 2092 2258
intro 2259
imp 185 82
= 8 149
imp 2262 82
all 2263
imp 2264 82
imp 2261 2265
all 2266
imp 179 2267
all 2268
imp 95 82
imp 2270 197
all 2271
ind 179
mp 95 320 2036
intro 2274
dne 2275
intro 2276
gen 2277
mp 2272 2273 2278
= 25 2047
imp 2280 82
all 2281
imp 2282 82
= 8 2059
imp 2284 82
all 2285
imp 2286 82
spec 156 1 320
spec 155 17 2288
= 121 5
imp 2290 82
all 2291
imp 2292 82
imp 2293 82
= 8 120
imp 2295 82
all 2296
imp 2297 82
imp 2294 2298
spec 2299 1 320
= 2060 6
imp 2301 82
all 2302
imp 2303 82
imp 2293 2304
spec 156 17 320
spec 2305 1 2306
mp 114 2307 320
subst 2068 166 5 2111 2308
mp 2052 320 2309
intro 2310
mp 1926 2300 2311
mp 1930 2289 2312
subst 2287 166 5 2111 2313
mp 2283 320 2314
intro 2315
gen 2316
mp 169 2094 2317
intro 2318
dne 2319
mp 2265 320 2320
intro 2321
= 8 2047
imp 2323 82
all 2324
imp 2325 82
spec 95 6 320
subst 2326 0 1 2231 2327
mp 2265 320 2328
intro 2329
mp 165 2322 2330
intro 2331
dne 2332
intro 2333
gen 2334
intro 2335
gen 2336
mp 2269 2279 2337
mp 180 2260 2338
intro 2339
= 166 0
imp 2341 82
= 6 166
imp 2343 82
all 2344
imp 2345 82
imp 2342 2346
imp 171 2347
all 2348
= 0 0
imp 2350 82
= 0 166
imp 2352 82
all 2353
imp 2354 82
imp 2351 2355
ind 171
refl 0
law 2358
mp 2350 320 2359
intro 2360
dne 2361
intro 2362
mp 2356 2357 2363
= 166 166
spec 2344 1 320
refl 166
law 2367
mp 2365 2366 2368
intro 2369
intro 2370
intro 2371
gen 2372
mp 2349 2364 2373
mp 172 2340 2374
intro 2375
nz 1
law 2377
+ 5 166
= 2379 621
+ 1 6
= 2381 2149
= 6 0
imp 2382 2383
+ 1 149
= 2385 13
= 149 5
imp 2386 2387
all 2388
spec 46 166 320
spec 2389 0 2390
spec 2384 5 2391
+ 17 6
= 2393 1
+ 149 5
= 2395 1
= 1 2233
refl 621
law 2398
subst 2397 621 5 623 2399
subst 2396 5 621 2400 320
+ 2112 13
= 1 2395
+ 2112 17
+ 2404 5
= 2405 1
+ 2112 18
= 2407 2118
refl 2178
law 2409
subst 2408 8 13 1638 2410
+ 2404 1
+ 2112 25
= 2412 2413
spec 2180 5 2181
spec 2414 1 2415
subst 2406 2178 2402 2411 2416
= 2395 13
= 149 1
spec 1636 2112 1637
+ 17 2112
= 1 2421
= 2421 1
s 2233
= 2424 166
refl 2151
law 2426
subst 2425 621 5 623 2427
addS 5 0
law 2429
subst 2423 2151 6 2428 2430
refl 2146
law 2432
subst 2422 2146 6 2431 2433
subst 2419 2146 2120 2420 2434
refl 7
law 2436
subst 2418 6 2120 2435 2437
subst 2396 2177 2402 2417 2438
subst 2403 7 2402 2439 2437
+ 5 2118
+ 17 2120
= 2442 1
+ 17 2118
= 2444 2413
+ 105 8
+ 5 106
= 2446 2447
all 2448
spec 34 5 320
spec 2449 2112 2450
spec 2445 1 2451
subst 2443 2178 2402 2411 2452
= 2393 25
refl 2379
law 2455
subst 2454 166 2118 2164 2456
subst 2394 2441 2402 2453 2457
subst 2394 2402 7 2440 2458
subst 2394 7 621 2401 2459
mp 2380 2392 2460
mp 2341 2378 2461
mp 82 320 2462
intro 2463
gen 2464
mp 160 320 2465
intro 2466
dne 2467
intro 2468
gen 2469
mp 163 2376 2470
intro 2471
= 2048 149
imp 2473 82
all 2474
imp 2475 82
spec 2474 1 320
+ 2047 5
= 2478 166
= 1 139
refl 25
law 2481
subst 2480 25 5 320 2482
subst 2108 5 25 2483 2110
= 2478 1
+ 2112 42
s 25
s 139
= 1 2488
= 2488 1
+ 42 2112
+ 1135 2112
= 2492 1
+ 1 2404
= 2441 2178
spec 34 1 320
spec 33 2112 2496
spec 2495 17 2497
+ 1 2421
+ 5 2187
= 2500 8
spec 1171 2112 1172
refl 2499
law 2503
subst 2501 2421 2404 2502 2504
+ 1135 1
= 2506 2447
spec 23 1 320
spec 22 17 2508
spec 2507 2112 2509
subst 2493 2499 2494 2505 2510
subst 2493 2494 2486 2498 2511
s 42
= 1 2492
+ 42 0
s 2515
+ 1135 0
s 2517
= 2518 166
add0 42
law 2520
refl 2516
law 2522
subst 2519 2515 42 2521 2523
addS 42 0
law 2525
subst 2493 2516 2513 2524 2526
refl 2491
law 2528
subst 2514 2491 2513 2527 2529
= 2488 166
refl 2487
law 2532
subst 2531 25 42 1173 2533
subst 2490 2513 2491 2530 2534
subst 2490 2491 2486 2512 2535
subst 2489 2487 2486 2536 2533
+ 2170 5
= 2538 1
+ 2112 139
= 2540 2118
refl 2413
law 2542
subst 2541 25 42 1173 2543
= 2171 2123
spec 2180 17 2181
spec 2545 1 2546
subst 2539 2413 2486 2544 2547
= 2478 13
= 2047 1
= 1 2187
= 2187 1
= 2193 166
refl 2424
law 2554
subst 2553 2233 17 2235 2555
addS 17 0
law 2557
subst 2552 2424 149 2556 2558
refl 2421
law 2560
subst 2551 2421 149 2559 2561
subst 2550 2421 2404 2502 2562
refl 150
law 2564
subst 2549 149 2404 2563 2565
subst 2485 2412 2486 2548 2566
subst 2485 2486 2487 2537 2567
subst 2479 25 5 2484 2568
mp 151 2477 2569
intro 2570
mp 2476 320 2571
intro 2572
gen 2573
mp 100 320 2574
intro 2575
dne 2576
intro 2577
gen 2578
gen 2579
mp 157 2472 2580
intro 2581
spec 123 1 320
+ 106 5
= 2584 18
= 1682 106
= 1522 105
imp 2586 2587
+ 239 17
+ 2589 1
= 2590 8
= 2589 5
imp 2591 2592
all 2593
spec 40 106 320
spec 2594 17 2595
spec 2588 5 2596
+ 1522 17
= 2598 1
+ 1 1135
+ 1061 5
= 1 2601
= 2601 1
+ 1437 5
= 2604 1
+ 5 1170
spec 2449 1 2450
spec 32 105 2607
+ 17 1522
= 2609 25
refl 2447
law 2611
subst 2610 106 1170 2126 2612
+ 1437 1
+ 17 121
= 2614 2615
= 140 2446
all 2617
spec 23 5 320
spec 2618 105 2619
spec 2616 1 2620
subst 2605 2447 2606 2613 2621
subst 2605 2606 2600 2608 2622
= 2601 13
refl 140
law 2625
subst 2624 139 1135 1462 2626
subst 2603 2506 2600 2623 2627
subst 2602 140 2600 2628 2626
+ 1170 5
+ 5 120
+ 2631 17
= 2632 1
+ 1 139
+ 5 1061
= 2635 8
refl 2634
law 2637
subst 2636 139 1135 1462 2638
+ 2631 1
+ 5 121
= 2640 2641
spec 22 105 2508
spec 2642 5 2643
subst 2633 2634 2600 2639 2644
= 2598 42
refl 2584
law 2647
subst 2646 106 1170 2126 2648
subst 2599 2630 2600 2645 2649
subst 2599 2600 140 2629 2650
subst 2599 140 18 320 2651
mp 2585 2597 2652
mp 107 2583 2653
intro 2654
mp 125 320 2655
intro 2656
gen 2657
mp 143 320 2658
intro 2659
dne 2660
intro 2661
gen 2662
gen 2663
gen 2664
mp 148 2582 2665
intro 2666
* 239 105
+ 2668 1
= 2669 126
imp 2670 82
all 2671
imp 2672 82
* 424 120
+ 2674 1
= 2675 2668
imp 2676 82
all 2677
imp 2678 82
+ 721 275
+ 2668 2680
= 2681 126
spec 2677 2680 320
* 17 120
+ 2684 57
+ 2674 2685
= 2686 606
= 1 239
+ 424 17
= 1 2689
refl 1693
law 2691
subst 2690 1693 120 320 2692
refl 120
law 2694
subst 2688 120 1693 2693 2695
* 2689 5
+ 2684 2697
+ 2674 2698
* 2689 1
= 2699 2700
= 1 1522
refl 106
law 2703
subst 2702 106 17 320 2704
subst 1663 17 106 2705 1665
= 2699 1
* 1 239
* 105 239
+ 721 2709
+ 2708 2710
+ 57 2711
* 1693 106
* 2689 1522
= 1 2714
= 2714 1
+ 5 239
* 2717 1170
+ 17 424
* 2719 2631
= 2720 1
+ 57 721
+ 2708 2709
+ 2722 2723
+ 869 2684
* 120 424
+ 864 2726
+ 2725 2727
= 2728 1
+ 721 2723
+ 57 2730
+ 2684 2727
+ 869 2732
+ 869 1
= 2733 2734
+ 864 1
+ 2684 2736
+ 2684 1
+ 864 2738
= 2737 2739
+ 2709 8
+ 2709 1
+ 5 2742
= 2741 2743
all 2744
spec 34 721 320
spec 2745 2708 2746
spec 2740 2709 2747
refl 2731
law 2749
subst 2735 2730 2711 2748 2750
+ 2725 1
+ 869 2738
= 2752 2753
+ 871 5
+ 2755 1
+ 871 8
= 2756 2757
all 2758
spec 23 57 320
spec 2759 721 2760
spec 2754 2723 2761
subst 2729 2731 2712 2751 2762
* 5 1170
* 239 1170
+ 2764 2765
* 17 2631
* 424 2631
+ 2767 2768
= 2769 1
+ 2722 2765
+ 2725 2768
= 2772 2752
= 2768 1
+ 242 2668
+ 425 2674
= 2776 1
+ 2708 2668
+ 864 2674
= 2779 2736
= 427 734
spec 59 239 320
spec 2781 105 2782
refl 2778
law 2784
subst 2780 2668 2709 2783 2785
+ 1 2674
= 2776 2787
spec 2781 1 2782
refl 2775
law 2790
subst 2788 242 2708 2789 2791
subst 2777 2778 2723 2786 2792
* 424 8
+ 425 427
= 2794 2795
spec 1985 1 1986
spec 2796 105 2797
subst 2774 2775 2723 2793 2798
refl 2771
law 2800
subst 2773 2765 2723 2799 2801
+ 1 2768
= 2769 2803
= 2767 1
+ 52 721
+ 62 2684
+ 1 2684
= 2807 2808
= 63 599
spec 59 5 320
spec 2810 1 2811
refl 2806
law 2813
subst 2809 52 57 2812 2814
* 105 8
+ 128 200
= 2816 2817
all 2818
spec 67 5 320
spec 2819 1 2820
spec 65 105 2821
subst 2805 2806 2722 2815 2822
refl 2766
law 2824
subst 2804 2764 2722 2823 2825
subst 2770 2771 2724 2802 2826
* 2719 1
+ 63 427
= 2828 2829
* 139 1
+ 200 52
= 2831 2832
all 2833
spec 73 5 320
spec 2834 239 2835
spec 2830 1170 2836
subst 2721 2766 2724 2827 2837
subst 2721 2724 2712 2763 2838
* 2717 106
* 2719 1522
= 2841 2828
refl 2840
law 2843
subst 2842 106 1170 2126 2844
* 1 1522
= 2714 2846
spec 1242 5 1243
refl 2713
law 2849
subst 2847 1693 2717 2848 2850
subst 2716 2840 2718 2845 2851
subst 2716 2718 2712 2839 2852
subst 2715 2713 2712 2853 2850
+ 2708 721
+ 57 2855
+ 2709 2856
+ 864 2684
+ 869 2858
+ 2726 2859
= 2860 1
+ 2709 2855
+ 57 2862
+ 2726 2858
+ 869 2864
= 2865 2734
= 2864 1
+ 2709 721
+ 2708 2868
+ 2726 2684
+ 864 2870
= 2871 2736
+ 2726 1
+ 1 2726
= 2873 2874
spec 15 2709 320
spec 2875 721 2876
refl 2869
law 2878
subst 2872 2868 2710 2877 2879
+ 2726 2736
+ 864 2873
= 2881 2882
* 239 442
+ 2884 8
+ 2884 1
+ 5 2886
= 2885 2887
all 2888
spec 34 2709 320
spec 2889 2708 2890
spec 2883 721 2891
subst 2867 2869 2711 2880 2892
refl 2863
law 2894
subst 2866 2862 2711 2893 2895
+ 2726 2734
+ 869 2873
= 2897 2898
spec 2889 57 2890
spec 2899 2855 2900
subst 2861 2863 2712 2896 2901
* 1693 1
+ 721 2903
+ 2709 2904
+ 2726 2698
= 2906 2873
= 2698 1
+ 57 2708
+ 721 2909
+ 869 864
+ 2684 2911
= 2912 1
+ 721 2708
+ 57 2914
+ 2684 864
+ 869 2916
= 2917 2734
= 2738 2808
spec 15 721 320
spec 2919 2708 2920
refl 2915
law 2922
subst 2918 2914 2855 2921 2923
+ 2684 2734
= 2925 2753
spec 2745 57 2746
spec 2926 2708 2927
subst 2913 2915 2856 2924 2928
= 2698 2738
= 2697 1
* 2717 1
* 2719 5
= 2933 1
+ 52 242
+ 62 425
= 2936 1
+ 57 242
+ 869 425
= 2939 2734
refl 2938
law 2941
subst 2940 242 2708 2789 2942
= 2936 1954
refl 2935
law 2945
subst 2944 52 57 2812 2946
subst 2937 2938 2909 2943 2947
spec 2830 1 2836
subst 2934 2935 2909 2948 2949
= 2697 57
refl 2903
law 2952
subst 2951 1693 2717 2848 2953
subst 2931 2932 2909 2950 2954
refl 2904
law 2956
subst 2930 2903 2909 2955 2957
subst 2908 2910 2856 2929 2958
refl 2905
law 2960
subst 2907 2904 2856 2959 2961
+ 1 2698
= 2699 2963
+ 2668 2904
refl 2965
law 2966
subst 2964 2668 2709 2783 2967
subst 2707 2905 2857 2962 2968
subst 2707 2857 2712 2902 2969
subst 2707 2712 2713 2854 2970
subst 2701 106 17 2706 2971
subst 2687 1693 120 2696 2972
mp 2682 2683 2973
intro 2974
mp 2679 320 2975
intro 2976
gen 2977
mp 109 320 2978
intro 2979
dne 2980
mp 2673 320 2981
intro 2982
gen 2983
mp 124 320 2984
intro 2985
dne 2986
intro 2987
intro 2988
gen 2989
gen 2990
gen 2991
gen 2992
mp 138 2667 2993
intro 2994
= 121 17
imp 2996 82
all 2997
imp 2998 82
= 854 105
imp 3000 82
all 3001
imp 3002 82
+ 120 8
= 3004 17
spec 3001 8 320
+ 239 18
= 3007 1
= 3007 13
= 1 120
= 1 2589
refl 1522
law 3012
subst 3011 1522 105 320 3013
refl 105
law 3015
subst 3010 105 1522 3014 3016
+ 1 2631
+ 2589 5
= 1 3019
= 3019 1
+ 17 239
+ 3022 5
= 3023 1
+ 5 714
spec 32 120 2607
+ 17 1693
= 3027 25
spec 856 1 857
refl 2641
law 3030
subst 3028 121 714 3029 3031
+ 3022 1
+ 17 854
= 3033 3034
spec 2618 120 2619
spec 3035 1 3036
subst 3024 2641 3025 3032 3037
subst 3024 3025 3018 3026 3038
= 3019 13
spec 856 5 857
refl 1682
law 3042
subst 3040 1522 2631 3041 3043
subst 3021 2640 3018 3039 3044
subst 3020 1682 3018 3045 3043
+ 120 13
+ 239 1602
= 3048 1
+ 1 1522
+ 5 2589
= 3051 8
refl 3050
law 3053
subst 3052 1522 2631 3041 3054
spec 1127 1 1128
spec 2135 5 3056
subst 3049 3050 3018 3055 3057
= 3007 854
refl 3004
law 3060
subst 3059 8 13 1638 3061
subst 3008 3047 3018 3058 3062
subst 3008 3018 1682 3046 3063
subst 3009 1522 105 3017 3064
subst 3008 106 17 2706 3065
mp 3005 3006 3066
intro 3067
mp 3003 320 3068
intro 3069
gen 3070
mp 109 320 3071
intro 3072
dne 3073
mp 2999 320 3074
intro 3075
gen 3076
mp 109 320 3077
intro 3078
dne 3079
intro 3080
intro 3081
gen 3082
gen 3083
gen 3084
mp 119 2995 3085
intro 3086
= 621 1
spec 99 0 320
= 2233 1
subst 3090 5 1 320 623
mp 3088 3089 3091
intro 3092
intro 3093
gen 3094
gen 3095
mp 104 3087 3096
intro 3097
spec 93 1 320
spec 3 1 320
mp 3 3099 3100
intro 3101
gen 3102
mp 96 3098 3103
intro 3104
= 2149 1
spec 88 0 320
mp 3106 3107 2154
intro 3108
gen 3109
mp 91 3105 3110
intro 3111
* 1 0
= 3113 0
spec 83 0 320
mul0 1
law 3116
mp 3114 3115 3117
intro 3118
gen 3119
mp 86 3112 3120
intro 3121
* 62 166
* 5 166
* 17 3124
= 3123 3125
imp 77 3126
all 3127
* 52 0
* 5 3113
= 3129 3130
ind 77
* 62 0
= 3133 1
= 0 1
* 5 0
= 592 63
= 1 3136
refl 3113
law 3139
subst 3138 3113 0 3117 3140
refl 3136
law 3142
subst 3137 0 3113 3141 3143
= 1 592
mul0 5
law 3146
subst 3145 3136 0 3147 3143
subst 3135 3136 3130 3144 3148
mul0 52
law 3150
subst 3134 0 3130 3149 3151
mp 3131 3132 3152
* 676 6
= 3154 1
+ 75 62
* 676 5
+ 3157 676
= 3158 1
+ 76 62
* 105 62
+ 3161 676
= 3162 1
+ 52 5
* 17 3164
+ 62 17
* 105 3166
= 3167 200
* 17 6
= 1 3169
mulS 5 1
law 3171
refl 3124
law 3173
subst 3170 3124 3164 3172 3174
refl 3165
law 3176
subst 3168 3164 3124 3175 3177
= 1 3167
+ 62 1
* 105 3180
+ 3161 200
= 3181 3182
* 120 8
+ 273 275
= 3184 3185
all 3186
spec 67 17 320
spec 3187 52 3188
spec 3183 5 3189
subst 3179 3165 3160 3190 3177
subst 3163 3165 3125 3178 3191
+ 1 676
= 3158 3193
refl 3156
law 3195
subst 3194 75 76 320 3196
subst 3159 3160 3125 3192 3197
mulS 62 1
law 3199
subst 3155 3156 3125 3198 3200
intro 3201
gen 3202
mp 3128 3153 3203
gen 3204
gen 3205
mp 80 3122 3206
intro 3207
* 1648 5
= 3209 1
* 1 18
* 5 1648
= 3212 1
+ 599 57
+ 721 869
= 3215 1
+ 63 57
+ 128 869
+ 128 1
= 3218 3219
spec 59 1 320
spec 58 5 3221
refl 3217
law 3223
subst 3220 57 52 3222 3224
+ 1 869
= 3215 3226
spec 58 17 3221
refl 3214
law 3229
subst 3227 599 63 3228 3230
subst 3216 3217 70 3225 3231
* 5 106
+ 721 52
= 3233 3234
spec 67 1 320
spec 66 17 3236
spec 3235 5 3237
subst 3213 3214 70 3232 3238
* 1648 1
* 1 1648
= 3240 3241
spec 59 18 320
spec 3242 1 3243
subst 3210 3211 70 3239 3244
gen 3245
gen 3246
gen 3247
mp 74 3208 3248
intro 3249
* 17 2379
* 17 166
+ 62 3252
= 3251 3253
imp 65 3254
all 3255
* 5 2149
+ 52 3136
= 3257 3258
ind 65
* 17 621
= 3261 1
= 62 1
+ 52 0
+ 62 0
= 3265 3180
refl 3264
law 3267
subst 3266 0 3136 3148 3268
= 1 3265
add0 52
law 3271
subst 3270 3264 52 3272 3268
subst 3263 3264 3258 3269 3273
= 3261 63
refl 3257
law 3276
subst 3275 2149 1 2154 3277
subst 3262 52 3258 3274 3278
mp 3259 3260 3279
* 105 2393
= 3281 1
* 17 9
s 18
* 105 3284
= 3285 1
+ 61 17
* 105 18
+ 3288 105
= 3289 1
+ 64 17
+ 676 128
+ 3292 105
= 3293 1
+ 63 17
+ 62 3295
+ 128 105
+ 676 3297
+ 676 1
= 3298 3299
* 105 6
= 1 3301
mulS 17 1
law 3303
refl 3252
law 3305
subst 3302 3252 3295 3304 3306
refl 3296
law 3308
subst 3300 3295 3252 3307 3309
+ 3292 1
+ 676 3219
= 3311 3312
* 120 105
+ 3314 5
+ 3315 1
+ 3314 8
= 3316 3317
all 3318
spec 23 62 320
spec 3319 63 3320
spec 3313 17 3321
subst 3294 3296 3253 3310 3322
= 3289 1170
refl 3287
law 3325
subst 3324 61 64 320 3326
subst 3290 3291 3253 3323 3327
mulS 17 8
law 3329
subst 3286 3287 3253 3328 3330
= 3281 200
addS 5 1
law 3333
refl 3251
law 3335
subst 3332 2379 9 3334 3336
subst 3282 3283 3253 3331 3337
intro 3338
gen 3339
mp 3256 3280 3340
gen 3341
gen 3342
mp 68 3250 3343
intro 3344
* 166 5
= 3124 3346
imp 58 3347
all 3348
= 3113 48
ind 58
= 3136 1
* 0 5
= 1 3353
spec 49 1 320
refl 48
law 3356
subst 3354 48 0 3355 3357
subst 3352 0 48 3358 3117
mp 3350 3351 3359
= 3169 1
= 3166 1
+ 57 5
* 6 17
= 1 3364
spec 55 1 320
spec 54 5 3366
refl 3346
law 3368
subst 3365 3346 3363 3367 3369
= 3166 42
refl 3164
law 3372
subst 3371 52 57 320 3373
subst 3362 3363 3346 3370 3374
subst 3361 3164 3346 3375 3172
intro 3376
gen 3377
mp 3349 3360 3378
gen 3379
mp 60 3345 3380
intro 3381
* 6 166
+ 3124 166
= 3383 3384
imp 54 3385
all 3386
* 166 0
+ 3113 0
= 3388 3389
ind 54
* 6 0
= 3392 1
+ 3136 0
= 1 3394
add0 3113
law 3396
refl 3389
law 3398
subst 3395 3389 3113 3397 3399
subst 3135 3113 3389 3400 3141
mul0 166
law 3402
subst 3393 0 3389 3401 3403
mp 3390 3391 3404
* 149 6
= 3406 1
+ 51 6
* 149 5
+ 3409 149
= 3410 1
+ 53 6
+ 62 5
+ 3413 149
= 3414 1
+ 53 5
s 3416
+ 3413 17
s 3418
= 3419 1
+ 3164 1
s 3421
+ 3166 5
s 3423
= 3424 1
+ 3164 166
+ 3166 6
= 3427 2381
refl 3426
law 3429
subst 3428 3164 3124 3175 3430
= 1 3427
addS 3164 1
law 3433
subst 3432 3426 3422 3434 3430
subst 3425 3426 3384 3431 3435
= 3419 166
+ 3413 1
+ 3180 5
= 3438 3439
+ 676 5
+ 3441 1
+ 3299 5
= 3442 3443
all 3444
spec 29 52 320
spec 3445 1 3446
spec 3440 5 3447
refl 3417
law 3449
subst 3437 3416 3421 3448 3450
subst 3420 3422 3384 3436 3451
addS 53 5
law 3453
subst 3415 3417 3384 3452 3454
= 3410 2385
refl 3408
law 3457
subst 3456 51 53 320 3458
subst 3411 3412 3384 3455 3459
mulS 6 1
law 3461
subst 3407 3408 3384 3460 3462
intro 3463
gen 3464
mp 3387 3405 3465
gen 3466
mp 56 3382 3467
intro 3468
* 0 166
= 3470 0
imp 49 3471
all 3472
* 0 0
= 3474 0
ind 49
mul0 0
law 3477
mp 3475 3476 3478
* 0 6
= 3480 1
+ 48 0
+ 3353 0
= 3483 1
add0 48
law 3485
subst 3484 48 0 320 3486
mulS 0 1
law 3488
subst 3481 3482 0 3487 3489
intro 3490
gen 3491
mp 3473 3479 3492
mp 50 3469 3493
intro 3494
= 106 25
= 105 17
imp 3496 3497
= 121 8
= 120 5
imp 3499 3500
all 3501
spec 40 17 320
spec 3502 5 3503
spec 3498 1 3504
= 139 1
= 1135 1
spec 14 5 2144
subst 3507 13 8 3508 320
subst 3506 42 8 3509 1173
mp 36 3505 3510
intro 3511
gen 3512
gen 3513
gen 3514
mp 47 3495 3515
intro 3516
+ 17 166
= 3518 2379
imp 3519 37
imp 38 3520
all 3521
= 621 2149
imp 3523 97
ind 38
subst 3090 2149 1 2154 320
subst 597 621 1 3526 2400
intro 3527
mp 3524 3525 3528
= 2487 9
inj 25 8
law 3531
+ 105 6
= 3533 1
subst 3534 2379 9 3334 320
= 1 3533
addS 17 1
law 3537
refl 3518
law 3539
subst 3536 3518 2487 3538 3540
subst 2490 3518 9 3535 3541
mp 3530 3532 3542
mp 36 320 3543
intro 3544
intro 3545
gen 3546
mp 3522 3529 3547
gen 3548
gen 3549
mp 41 3517 3550
intro 3551
+ 105 18
= 3553 1
+ 1648 5
= 3555 1
+ 1602 1
+ 1748 1
+ 17 106
= 3558 3559
spec 2618 17 2619
spec 3560 1 3561
= 3555 13
spec 1171 5 1172
refl 19
law 3565
subst 3563 18 1602 3564 3566
subst 3556 3557 31 3562 3567
= 1 3555
+ 1648 1
+ 105 25
= 3570 3571
= 1682 3004
all 3573
spec 23 17 320
spec 3574 5 3575
spec 3572 1 3576
subst 3569 19 20 3577 3566
subst 3554 19 31 3568 3578
gen 3579
gen 3580
gen 3581
mp 35 3552 3582
intro 3583
+ 17 13
+ 139 17
= 1 3586
spec 3574 1 3575
spec 2617 5 3588
refl 26
law 3590
subst 3587 26 3585 3589 3591
= 3553 106
refl 20
law 3594
subst 3593 8 13 1638 3595
subst 3554 3585 26 3592 3596
subst 3556 20 26 3597 3577
gen 3598
gen 3599
gen 3600
mp 30 3584 3601
intro 3602
+ 18 166
+ 17 2379
= 3604 3605
imp 21 3606
all 3607
+ 8 0
+ 5 2149
= 3609 3610
ind 21
+ 18 0
= 3613 1
= 18 25
= 1 621
refl 2149
law 3617
subst 3616 2149 1 2154 3618
refl 8
law 3620
subst 3615 1 2149 3619 3621
add0 8
law 3623
subst 3614 8 3610 3622 3624
mp 3611 3612 3625
+ 1648 6
= 3627 1
s 19
s 3555
= 3630 1
s 20
s 3553
= 3633 1
+ 17 9
+ 105 3284
= 3636 106
= 1 2393
subst 3638 2379 9 3334 2456
refl 3635
law 3640
subst 3637 9 2379 3639 3641
= 1 3636
addS 17 8
law 3644
subst 3643 3635 3632 3645 3641
subst 3634 3635 3605 3642 3646
= 3630 166
refl 3629
law 3649
subst 3648 19 20 320 3650
subst 3631 3632 3605 3647 3651
addS 18 1
law 3653
subst 3628 3629 3605 3652 3654
intro 3655
gen 3656
mp 3608 3626 3657
gen 3658
gen 3659
mp 24 3603 3660
intro 3661
+ 166 5
= 2379 3663
imp 14 3664
all 3665
= 2149 2
ind 14
= 1 1683
refl 2
law 3670
subst 3669 2 1 3100 3671
subst 3088 1 2 3672 2154
mp 3667 3668 3673
= 3284 1
s 13
+ 6 17
= 1 3677
spec 11 1 320
spec 10 5 3679
refl 3663
law 3681
subst 3678 3663 3676 3680 3682
= 3284 166
refl 9
law 3685
subst 3684 8 13 320 3686
subst 3675 3676 3663 3683 3687
subst 2394 9 3663 3688 3334
intro 3689
gen 3690
mp 3666 3674 3691
gen 3692
mp 16 3662 3693
intro 3694
+ 6 166
s 2379
= 3696 3697
imp 10 3698
all 3699
+ 166 0
= 3701 2150
ind 10
+ 6 0
= 3704 1
subst 2343 1 2149 3619 2368
add0 166
law 3707
subst 3705 166 2150 3706 3708
mp 3702 3703 3709
+ 149 6
= 3711 1
s 7
s 2395
= 3714 1
s 9
s 3284
= 3717 166
refl 3716
law 3719
subst 3718 9 2379 3639 3720
= 3714 166
refl 3713
law 3723
subst 3722 7 9 320 3724
subst 3715 3716 3697 3721 3725
addS 6 1
law 3727
subst 3712 3713 3697 3726 3728
intro 3729
gen 3730
mp 3700 3710 3731
gen 3732
mp 12 3695 3733
intro 3734
+ 0 166
= 3736 166
imp 3 3737
all 3738
+ 0 0
= 3740 0
ind 3
add0 0
law 3743
mp 3741 3742 3744
+ 0 6
= 3746 1
s 2
s 1683
= 3749 166
refl 3748
law 3751
subst 3750 2 1 320 3752
addS 0 1
law 3754
subst 3747 3748 166 3753 3755
intro 3756
gen 3757
mp 3739 3745 3758
mp 4 3735 3759"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)) → ((((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))) ∧ ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, ((n3 * n4) = n1)))))))))) :=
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
