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
  peanis_table% "v n3
v n4
v n1
* 1 2
+ 0 3
v n2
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
* 5 6
= 17 1
imp 18 10
all 19
imp 20 10
v n5
= 17 22
imp 23 10
all 24
imp 25 10
* 2 6
= 27 22
imp 28 10
all 29
imp 30 10
v n6
= 27 32
imp 33 10
all 34
imp 35 10
= 27 0
imp 37 10
all 38
imp 39 10
imp 36 40
imp 31 41
all 42
imp 43 10
imp 26 44
imp 45 10
imp 46 10
imp 21 47
imp 48 10
= 27 1
imp 50 10
all 51
imp 52 10
= 27 5
imp 54 10
all 55
imp 56 10
imp 36 57
imp 53 58
all 59
imp 60 10
imp 31 61
imp 62 10
imp 63 10
imp 40 64
imp 65 10
= 2 6
imp 66 67
imp 49 68
all 69
all 70
imp 16 71
all 72
all 73
all 74"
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
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
* 124 17
+ 130 1
* 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
+ 109 5
+ 143 1
= 144 18
imp 145 86
all 146
imp 147 86
imp 148 114
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 86
all 156
imp 157 86
imp 105 158
all 159
all 160
= 7 5
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
= 1 0
imp 168 86
s 1
= 5 170
imp 171 86
all 172
imp 173 86
imp 169 174
all 175
imp 105 86
= 8 17
imp 178 86
all 179
imp 180 86
imp 177 181
all 182
all 183
imp 101 86
= 154 5
imp 186 86
all 187
imp 188 86
imp 185 189
imp 105 190
all 191
all 192
imp 181 101
imp 105 194
all 195
all 196
+ 51 1
= 198 5
imp 199 86
all 200
imp 201 86
= 25 66
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
= 67 5
imp 210 86
all 211
imp 212 86
imp 169 105
imp 213 214
all 215
all 216
= 48 5
imp 218 86
all 219
imp 220 86
imp 221 168
all 222
= 56 17
imp 224 86
all 225
imp 226 86
imp 227 101
imp 213 228
all 229
all 230
= 67 124
imp 232 86
all 233
imp 234 86
= 67 109
imp 236 86
all 237
imp 238 86
v n5
= 56 240
imp 241 86
all 242
imp 243 86
= 56 124
imp 245 86
all 246
imp 247 86
= 56 109
imp 249 86
all 250
imp 251 86
imp 248 252
imp 244 253
all 254
imp 255 86
imp 239 256
imp 257 86
imp 258 86
imp 235 259
imp 260 86
imp 248 227
imp 244 262
all 263
imp 264 86
imp 252 265
imp 266 86
imp 267 86
imp 248 268
imp 269 86
imp 270 101
imp 261 271
all 272
all 273
all 274
all 275
= 8 0
imp 277 86
all 278
imp 279 86
imp 280 168
all 281
* 109 1
= 283 17
imp 284 86
all 285
imp 286 86
= 283 18
imp 288 86
all 289
imp 290 86
= 283 5
imp 292 86
all 293
imp 294 86
imp 291 295
imp 287 296
all 297
all 298
all 299
imp 291 287
imp 295 301
all 302
all 303
all 304
+ 17 132
+ 0 283
= 306 307
imp 308 86
all 309
imp 310 86
imp 311 86
all 312
imp 313 86
imp 314 213
all 315
all 316
* 240 5
+ 124 318
* 240 1
+ 109 320
= 319 321
imp 322 86
all 323
imp 324 86
imp 325 86
all 326
imp 327 86
+ 109 318
+ 17 320
= 329 330
imp 331 86
all 332
imp 333 86
imp 334 86
all 335
imp 336 86
= 319 330
imp 338 86
all 339
imp 340 86
imp 341 86
all 342
imp 343 86
imp 337 344
imp 328 345
all 346
all 347
all 348
all 349
* 124 5
+ 109 351
* 124 1
+ 17 353
= 352 354
imp 355 86
all 356
imp 357 86
imp 358 86
all 359
imp 360 86
+ 17 351
+ 109 353
= 362 363
imp 364 86
all 365
imp 366 86
imp 367 86
all 368
imp 369 86
imp 361 370
all 371
all 372
all 373
= 353 109
imp 375 86
all 376
imp 377 86
imp 361 337
imp 378 379
all 380
all 381
all 382
all 383
imp 213 314
all 385
all 386
imp 244 227
imp 248 388
all 389
imp 390 86
imp 248 391
imp 392 86
imp 393 86
imp 252 394
imp 395 86
imp 252 388
all 397
imp 398 86
imp 248 399
imp 400 86
imp 401 86
imp 227 402
imp 403 86
imp 396 404
imp 328 405
all 406
all 407
all 408
all 409
v n6
= 56 411
imp 412 86
all 413
imp 414 86
imp 415 227
imp 248 416
all 417
imp 418 86
imp 244 419
imp 420 86
imp 421 86
imp 252 422
imp 423 86
= 67 240
imp 425 86
all 426
imp 427 86
imp 415 252
imp 248 429
all 430
imp 431 86
imp 428 432
imp 433 86
imp 434 86
imp 239 435
imp 436 86
= 283 124
imp 438 86
all 439
imp 440 86
= 283 411
imp 442 86
all 443
imp 444 86
v n7
= 56 446
imp 447 86
all 448
imp 449 86
imp 450 248
imp 244 451
all 452
imp 453 86
imp 445 454
imp 455 86
imp 456 86
imp 441 457
imp 458 86
imp 450 227
imp 244 460
all 461
imp 462 86
imp 415 463
imp 464 86
imp 465 86
imp 248 466
imp 467 86
= 17 1
imp 468 469
imp 459 470
= 67 446
imp 472 86
all 473
imp 474 86
v n8
= 56 476
imp 477 86
all 478
imp 479 86
imp 480 252
imp 415 481
all 482
imp 483 86
imp 475 484
imp 485 86
imp 486 86
imp 428 487
imp 488 86
imp 480 227
imp 415 490
all 491
imp 492 86
imp 450 493
imp 494 86
imp 495 86
imp 244 496
imp 497 86
imp 498 101
imp 489 499
all 500
= 67 411
imp 502 86
all 503
imp 504 86
imp 450 253
all 506
imp 507 86
imp 239 508
imp 509 86
imp 510 86
imp 505 511
imp 512 86
imp 450 262
all 514
imp 515 86
imp 252 516
imp 517 86
imp 518 86
imp 415 519
imp 520 86
imp 521 101
imp 513 522
all 523
all 524
hyp
spec 275 17 526
spec 525 124 527
spec 501 5 528
spec 471 1 529
imp 244 429
all 531
imp 532 86
imp 428 533
imp 534 86
imp 535 86
imp 235 536
imp 537 86
* 411 5
+ 240 539
* 411 1
+ 124 541
= 540 542
imp 543 86
all 544
imp 545 86
imp 546 86
all 547
imp 548 86
* 446 5
+ 411 550
* 446 1
+ 240 552
= 551 553
imp 554 86
all 555
imp 556 86
imp 557 86
all 558
imp 559 86
imp 415 460
all 561
imp 562 86
imp 415 563
imp 564 86
imp 565 86
imp 244 566
imp 567 86
imp 568 468
imp 560 569
* 476 5
+ 446 571
* 476 1
+ 109 573
= 572 574
imp 575 86
all 576
imp 577 86
imp 578 86
all 579
imp 580 86
imp 450 490
all 582
imp 583 86
imp 450 584
imp 585 86
imp 586 86
imp 415 587
imp 588 86
imp 252 490
all 590
imp 591 86
imp 450 592
imp 593 86
imp 594 86
imp 227 595
imp 596 86
imp 589 597
imp 581 598
all 599
v n9
* 601 5
+ 124 602
* 601 1
+ 109 604
= 603 605
imp 606 86
all 607
imp 608 86
imp 609 86
all 610
imp 611 86
= 56 601
imp 613 86
all 614
imp 615 86
imp 616 227
imp 248 617
all 618
imp 619 86
imp 480 620
imp 621 86
imp 622 86
imp 252 623
imp 624 86
imp 252 617
all 626
imp 627 86
imp 480 628
imp 629 86
imp 630 86
imp 227 631
imp 632 86
imp 625 633
imp 612 634
all 635
all 636
spec 409 124 526
spec 637 109 638
spec 600 17 639
spec 570 5 640
mp 549 641 526
mp 538 642 526
mp 437 530 643
mp 424 644 526
intro 645
intro 646
gen 647
gen 648
intro 649
gen 650
gen 651
gen 652
intro 653
+ 109 66
+ 0 67
= 655 656
imp 657 86
all 658
imp 659 86
imp 660 86
all 661
imp 662 86
spec 316 1 526
spec 315 5 664
+ 124 66
= 666 656
imp 667 86
all 668
imp 669 86
imp 670 86
all 671
imp 672 86
+ 124 67
= 655 674
imp 675 86
all 676
imp 677 86
imp 678 86
all 679
imp 680 86
+ 124 132
+ 240 283
= 682 683
imp 684 86
all 685
imp 686 86
imp 687 86
all 688
imp 689 86
+ 240 132
+ 17 283
= 691 692
imp 693 86
all 694
imp 695 86
imp 696 86
all 697
imp 698 86
= 682 692
imp 700 86
all 701
imp 702 86
imp 703 86
all 704
imp 705 86
imp 699 706
imp 690 707
+ 240 351
= 709 363
imp 710 86
all 711
imp 712 86
imp 713 86
all 714
imp 715 86
= 709 354
imp 717 86
all 718
imp 719 86
imp 720 86
all 721
imp 722 86
imp 361 723
imp 716 724
all 725
spec 349 1 526
spec 348 5 727
spec 726 17 728
spec 708 0 729
+ 109 67
= 666 731
imp 732 86
all 733
imp 734 86
imp 735 86
all 736
imp 737 86
= 306 683
imp 739 86
all 740
imp 741 86
imp 742 86
all 743
imp 744 86
imp 699 745
spec 373 1 526
spec 372 17 747
spec 746 5 748
+ 17 541
= 540 750
imp 751 86
all 752
imp 753 86
imp 754 86
all 755
imp 756 86
imp 757 699
imp 428 758
+ 109 550
+ 17 552
= 760 761
imp 762 86
all 763
imp 764 86
imp 765 86
all 766
imp 767 86
imp 768 361
imp 445 769
all 770
spec 383 1 526
spec 382 109 772
spec 771 17 773
spec 759 5 774
mp 393 526 526
intro 776
intro 777
mp 395 526 778
intro 779
dne 780
mp 248 526 526
intro 782
intro 783
mp 392 781 784
intro 785
dne 786
mp 248 775 787
mp 328 788 526
mp 738 749 789
mp 681 730 790
spec 386 1 526
spec 385 17 792
mp 252 526 526
intro 794
intro 795
mp 395 526 796
intro 797
dne 798
mp 252 793 799
mp 673 791 800
mp 663 665 801
mp 227 526 802
mp 248 526 787
mp 535 526 526
intro 805
intro 806
mp 537 526 807
intro 808
dne 809
mp 532 526 526
intro 811
intro 812
mp 534 810 813
intro 814
dne 815
spec 531 1 816
+ 240 66
= 818 656
imp 819 86
all 820
imp 821 86
imp 822 86
all 823
imp 824 86
spec 315 109 664
= 818 674
imp 827 86
all 828
imp 829 86
imp 830 86
all 831
imp 832 86
+ 411 132
= 834 683
imp 835 86
all 836
imp 837 86
imp 838 86
all 839
imp 840 86
= 834 692
imp 842 86
all 843
imp 844 86
imp 845 86
all 846
imp 847 86
imp 699 848
imp 841 849
+ 446 351
= 851 363
imp 852 86
all 853
imp 854 86
imp 855 86
all 856
imp 857 86
= 851 354
imp 859 86
all 860
imp 861 86
imp 862 86
all 863
imp 864 86
imp 361 865
imp 858 866
all 867
spec 348 109 727
spec 868 17 869
spec 850 0 870
+ 240 67
= 666 872
imp 873 86
all 874
imp 875 86
imp 876 86
all 877
imp 878 86
spec 746 109 748
+ 124 539
+ 240 541
= 881 882
imp 883 86
all 884
imp 885 86
imp 886 86
all 887
imp 888 86
+ 240 550
= 890 761
imp 891 86
all 892
imp 893 86
imp 894 86
all 895
imp 896 86
imp 897 699
imp 505 898
= 283 446
imp 900 86
all 901
imp 902 86
+ 109 571
+ 17 573
= 904 905
imp 906 86
all 907
imp 908 86
imp 909 86
all 910
imp 911 86
imp 912 361
imp 903 913
all 914
spec 382 124 772
spec 915 17 916
spec 899 109 917
mp 244 918 526
= 551 761
imp 920 86
all 921
imp 922 86
imp 923 86
all 924
imp 925 86
+ 17 550
+ 411 552
= 927 928
imp 929 86
all 930
imp 931 86
imp 932 86
all 933
imp 934 86
imp 926 935
+ 17 571
= 937 574
imp 938 86
all 939
imp 940 86
imp 941 86
all 942
imp 943 86
imp 912 944
all 945
spec 373 124 526
spec 946 109 947
spec 936 17 948
mp 549 949 526
mp 889 919 950
mp 879 880 951
mp 833 871 952
mp 252 793 526
mp 673 953 954
mp 825 826 955
mp 248 817 956
mp 244 957 526
intro 958
intro 959
gen 960
mp 398 804 961
intro 962
mp 401 803 963
intro 964
intro 965
intro 966
gen 967
gen 968
gen 969
gen 970
mp 410 654 971
intro 972
+ 0 353
= 352 974
imp 975 86
all 976
imp 977 86
imp 978 86
all 979
imp 980 86
* 109 0
+ 17 982
= 983 307
imp 984 86
all 985
imp 986 86
spec 979 0 526
* 17 0
+ 5 989
= 990 656
spec 985 1 526
= 983 1
= 132 1
* 1 17
+ 0 132
= 1 996
= 996 1
+ 0 995
spec 3 995 526
= 996 2
* 1 109
= 283 1002
spec 63 17 526
spec 1003 1 1004
refl 656
law 1006
subst 1001 67 995 1005 1007
subst 998 999 995 1000 1008
subst 997 656 995 1009 1007
subst 994 995 656 1010 1005
= 1 132
refl 67
law 1013
subst 1012 67 5 526 1014
subst 469 67 656 1011 1015
+ 5 0
add0 5
law 1018
= 983 25
mul0 17
law 1021
refl 990
law 1023
subst 1020 989 0 1022 1024
subst 993 1017 5 1019 1025
subst 993 5 656 1016 1026
mp 991 992 1027
intro 1028
mp 987 988 1029
intro 1030
mp 981 526 1031
intro 1032
gen 1033
mp 212 526 1034
intro 1035
dne 1036
intro 1037
gen 1038
gen 1039
mp 387 973 1040
intro 1041
+ 109 541
= 881 1043
imp 1044 86
all 1045
imp 1046 86
imp 1047 86
all 1048
imp 1049 86
+ 124 552
= 890 1051
imp 1052 86
all 1053
imp 1054 86
imp 1055 86
all 1056
imp 1057 86
+ 411 571
+ 240 573
= 1059 1060
imp 1061 86
all 1062
imp 1063 86
imp 1064 86
all 1065
imp 1066 86
* 109 17
* 446 1068
+ 240 1069
= 1070 1051
imp 1071 86
all 1072
imp 1073 86
spec 1065 66 526
* 411 66
+ 124 1076
* 411 67
+ 109 1078
= 1077 1079
spec 1072 67 526
= 1070 1
* 411 17
* 1083 5
+ 124 1084
* 446 109
* 1086 17
+ 240 1087
= 1088 1
+ 240 1083
= 1090 1
= 881 1
* 1083 1
+ 109 1093
* 1086 5
+ 124 1095
= 1096 1
* 17 411
* 1 1098
+ 1099 109
* 446 132
+ 124 1101
= 1 1102
= 1102 1
+ 109 1099
+ 1 124
= 125 1106
spec 15 109 526
spec 1107 1099 1108
= 1102 125
= 1101 1
* 411 995
* 5 109
* 446 1113
= 1114 1
* 1 1083
* 5 1086
= 1117 56
* 1 446
= 552 1119
spec 63 411 526
spec 1120 17 1121
refl 1116
law 1123
subst 1118 1083 1098 1122 1124
* 1 411
* 1126 17
* 5 446
* 1128 1
* 5 552
= 1129 1130
spec 83 1 526
spec 82 411 1132
spec 1131 17 1133
* 541 17
* 550 109
= 1136 1002
spec 1120 1 1121
refl 1135
law 1139
subst 1137 541 1126 1138 1140
= 1 1136
* 550 1
* 446 56
= 1143 1144
* 571 1
* 476 56
= 1146 1147
all 1148
spec 83 411 526
spec 1149 1 1150
spec 1145 17 1151
subst 1142 1135 1112 1152 1140
subst 1115 1135 1127 1141 1153
subst 1115 1127 1116 1134 1154
subst 1115 1116 1099 1125 1155
= 1101 552
refl 1078
law 1158
subst 1157 67 995 1005 1159
subst 1111 1112 1099 1156 1160
refl 1079
law 1162
subst 1110 1078 1099 1161 1163
subst 1104 1105 1100 1109 1164
subst 1103 1079 1100 1165 1163
= 1096 125
= 1095 1
* 1098 1
* 109 446
* 1170 5
= 1171 1
* 17 1126
* 109 1128
= 1174 1
* 995 411
* 1113 1
* 5 283
= 1177 1178
spec 82 17 1132
spec 1179 411 1180
* 67 411
* 132 446
= 1183 1119
refl 1182
law 1185
subst 1184 67 995 1005 1186
= 1 1183
* 132 1
* 109 56
= 1189 1190
* 351 1
* 124 56
= 1192 1193
all 1194
spec 83 17 526
spec 1195 1 1196
spec 1191 411 1197
subst 1188 1182 1173 1198 1186
subst 1175 1182 1176 1187 1199
subst 1175 1176 1099 1181 1200
* 17 541
* 109 550
= 1203 283
refl 1202
law 1205
subst 1204 541 1126 1138 1206
* 1170 1
* 109 552
= 1208 1209
spec 1195 411 1196
spec 1210 1 1211
subst 1172 1202 1173 1207 1212
subst 1172 1173 1099 1201 1213
= 1095 61
refl 1093
law 1216
subst 1215 1083 1098 1122 1217
subst 1168 1169 1099 1214 1218
refl 1094
law 1220
subst 1167 1093 1099 1219 1221
subst 1097 1105 1100 1109 1222
subst 1097 1100 1079 1166 1223
+ 124 61
= 881 1225
= 1 1086
refl 1083
law 1228
subst 1227 1083 240 526 1229
refl 321
law 1231
subst 1226 240 1083 1230 1232
subst 1092 1094 1079 1224 1233
subst 1091 321 1079 1234 526
+ 240 995
= 1088 1236
refl 1085
law 1238
subst 1237 1083 240 526 1239
subst 1089 319 1079 1235 1240
* 5 1098
+ 1242 124
= 1 1088
+ 124 1242
+ 240 1
+ 1 240
= 1246 1247
spec 15 124 526
spec 1248 1242 1249
= 1088 1246
= 1087 1
* 1098 5
* 1170 17
= 1254 1
* 5 411
* 17 1256
* 17 446
* 109 1258
= 1259 1
* 5 17
* 1261 411
* 17 109
* 1263 1
* 17 283
= 1264 1265
all 1191
spec 83 5 526
spec 1267 17 1268
spec 1266 411 1269
* 66 411
* 1068 446
= 1272 1119
spec 1003 5 1004
refl 1271
law 1275
subst 1273 66 1261 1274 1276
= 1 1272
* 1068 1
* 109 67
= 1279 1280
spec 1195 5 1196
spec 1281 411 1282
subst 1278 1271 1257 1283 1276
subst 1260 1271 1262 1277 1284
subst 1260 1262 1242 1270 1285
* 17 539
* 446 17
* 109 1288
= 1289 283
spec 1120 5 1121
refl 1287
law 1292
subst 1290 539 1256 1291 1293
spec 1210 5 1211
subst 1255 1287 1257 1294 1295
subst 1255 1257 1242 1286 1296
= 1087 995
refl 1084
law 1299
subst 1298 1083 1098 1122 1300
subst 1252 1253 1242 1297 1301
subst 1251 1084 1242 1302 1239
subst 1089 1245 1243 1250 1303
subst 1244 1085 1243 1304 1239
= 1070 1246
= 1069 1
* 411 1261
* 446 1263
= 1309 1
* 5 1083
* 17 1086
= 1312 67
refl 1311
law 1314
subst 1313 1083 1098 1122 1315
* 1256 17
* 1258 1
* 17 552
= 1318 1319
spec 1267 411 1268
spec 1320 17 1321
* 539 17
* 1288 109
= 1324 1002
refl 1323
law 1326
subst 1325 539 1256 1291 1327
= 1 1324
* 1288 1
* 446 67
= 1330 1331
spec 1149 5 1150
spec 1332 17 1333
subst 1329 1323 1308 1334 1327
subst 1310 1323 1317 1328 1335
subst 1310 1317 1311 1322 1336
subst 1310 1311 1242 1316 1337
= 1069 552
refl 1076
law 1340
subst 1339 66 1261 1274 1341
subst 1307 1308 1242 1338 1342
refl 1077
law 1344
subst 1306 1076 1242 1343 1345
subst 1082 1245 1243 1250 1346
subst 1082 1243 1085 1305 1347
subst 1082 1085 1079 1241 1348
mp 1080 1081 1349
intro 1350
mp 1074 1075 1351
intro 1352
mp 1067 526 1353
intro 1354
gen 1355
mp 324 526 1356
intro 1357
dne 1358
mp 1058 526 1359
intro 1360
gen 1361
mp 327 526 1362
intro 1363
dne 1364
mp 1050 526 1365
intro 1366
gen 1367
mp 377 526 1368
intro 1369
dne 1370
intro 1371
intro 1372
gen 1373
gen 1374
gen 1375
gen 1376
mp 384 1042 1377
intro 1378
+ 124 320
= 329 1380
imp 1381 86
all 1382
imp 1383 86
imp 1384 86
all 1385
imp 1386 86
spec 887 1 526
= 354 352
spec 1382 5 526
* 240 17
+ 124 1391
= 1 1392
refl 352
law 1394
subst 1393 352 354 526 1395
mp 1389 1390 1396
intro 1397
mp 1384 1388 1398
intro 1399
mp 889 526 1400
intro 1401
gen 1402
mp 357 526 1403
intro 1404
dne 1405
mp 1387 526 1406
intro 1407
gen 1408
mp 360 526 1409
intro 1410
dne 1411
intro 1412
gen 1413
gen 1414
gen 1415
mp 374 1379 1416
intro 1417
= 540 1043
imp 1419 86
all 1420
imp 1421 86
imp 1422 86
all 1423
imp 1424 86
= 551 1051
imp 1426 86
all 1427
imp 1428 86
imp 1429 86
all 1430
imp 1431 86
= 572 1060
imp 1433 86
all 1434
imp 1435 86
imp 1436 86
all 1437
imp 1438 86
+ 476 602
+ 411 604
= 1440 1441
imp 1442 86
all 1443
imp 1444 86
imp 1445 86
all 1446
imp 1447 86
+ 124 17
* 476 1449
+ 446 1450
= 1451 1060
imp 1452 86
all 1453
imp 1454 86
spec 1446 143 526
* 446 143
+ 411 1457
* 446 25
+ 124 1459
= 1458 1460
spec 1453 25 526
= 1451 1
+ 411 1086
+ 1464 550
* 476 124
+ 446 1466
* 476 17
+ 1467 1468
= 1469 1
+ 240 1288
+ 1471 550
* 476 109
+ 411 1473
+ 1474 1468
= 1475 1
+ 890 1288
+ 411 1468
+ 1478 1473
= 1479 1
+ 1051 1288
+ 240 571
+ 1482 1473
= 1483 1
+ 1258 124
+ 1119 1485
* 476 143
+ 240 1487
= 1 1488
= 1488 1
+ 1119 1258
+ 124 1491
* 5 476
* 109 476
+ 1493 1494
+ 240 1495
= 1496 1
+ 124 1258
+ 1119 1498
+ 240 1494
+ 1493 1500
+ 1493 1
= 1501 1502
spec 1248 1258 1249
refl 1499
law 1505
subst 1503 1498 1485 1504 1506
+ 240 1502
+ 1493 1246
= 1508 1509
+ 411 8
+ 411 1
+ 5 1512
= 1511 1513
all 1514
spec 34 124 526
spec 1515 1119 1516
spec 1510 1258 1517
subst 1497 1499 1486 1507 1518
= 1488 1246
= 1487 1
* 446 42
+ 5 109
* 476 1523
= 1524 1
+ 552 1288
+ 571 1473
= 1527 1
+ 1119 1288
+ 1493 1473
= 1530 1502
* 1 476
= 573 1532
spec 63 446 526
spec 1533 17 1534
refl 1529
law 1536
subst 1531 1288 1258 1535 1537
+ 1 1473
= 1527 1539
spec 1533 1 1534
refl 1526
law 1542
subst 1540 552 1119 1541 1543
subst 1528 1529 1491 1538 1544
* 476 8
+ 571 573
= 1546 1547
* 601 8
+ 602 604
= 1549 1550
all 1551
spec 71 446 526
spec 1552 1 1553
spec 1548 17 1554
subst 1525 1526 1491 1545 1555
= 1487 573
+ 1 109
= 110 1558
spec 15 17 526
spec 1559 1 1560
refl 1459
law 1562
subst 1557 25 42 1561 1563
subst 1521 1522 1491 1556 1564
refl 1460
law 1566
subst 1520 1459 1491 1565 1567
subst 1490 1492 1486 1519 1568
subst 1489 1460 1486 1569 1567
+ 1119 124
+ 1571 1258
+ 1493 240
+ 1573 1494
= 1574 1
+ 1573 1
= 1576 1509
* 17 601
+ 1578 5
+ 1579 1
+ 1578 8
= 1580 1581
all 1582
spec 23 1119 526
spec 1583 124 1584
spec 1577 1258 1585
subst 1575 1499 1486 1507 1586
+ 1571 1288
+ 1573 1473
= 1589 1576
refl 1588
law 1591
subst 1590 1288 1258 1535 1592
= 1483 1539
= 1482 1
+ 124 1119
spec 1248 1119 1249
= 1482 1246
refl 1051
law 1599
subst 1598 552 1119 1541 1600
subst 1595 1596 1571 1597 1601
refl 1481
law 1603
subst 1594 1051 1571 1602 1604
subst 1484 1588 1572 1593 1605
subst 1484 1572 1486 1587 1606
subst 1484 1486 1460 1570 1607
= 1479 1539
refl 1477
law 1610
subst 1609 890 1051 526 1611
subst 1480 1481 1460 1608 1612
+ 1258 240
+ 1128 1614
= 1 1479
+ 1128 240
+ 1617 1258
* 17 476
+ 1619 411
+ 1620 1494
= 1621 1
+ 240 1258
+ 1128 1623
+ 411 1494
+ 1619 1625
+ 1619 1
= 1626 1627
+ 1 411
= 1512 1629
spec 15 240 526
spec 1630 1258 1631
refl 1624
law 1633
subst 1628 1623 1614 1632 1634
+ 1620 1
+ 1619 1512
= 1636 1637
* 109 601
+ 1639 5
+ 1640 1
+ 1639 8
= 1641 1642
all 1643
spec 23 1128 526
spec 1644 240 1645
spec 1638 1258 1646
subst 1622 1624 1615 1635 1647
+ 1617 1288
+ 1620 1473
= 1650 1636
refl 1649
law 1652
subst 1651 1288 1258 1535 1653
= 1478 1
+ 240 1128
spec 1630 1128 1631
= 1478 1512
spec 1533 5 1534
refl 890
law 1660
subst 1658 550 1128 1659 1661
subst 1655 1656 1617 1657 1662
subst 1609 890 1617 1663 1611
subst 1480 1649 1618 1654 1664
subst 1480 1618 1615 1648 1665
subst 1616 1477 1615 1666 1611
+ 1614 1128
+ 1494 411
+ 1669 1619
= 1670 1
+ 1258 1617
+ 1494 1627
+ 1494 1
+ 1619 1674
= 1673 1675
* 124 601
+ 1677 8
+ 1677 1
+ 5 1679
= 1678 1680
all 1681
spec 34 1258 526
spec 1682 1128 1683
spec 1676 240 1684
+ 1258 1656
+ 411 1619
+ 1494 1687
= 1688 1674
refl 1686
law 1690
subst 1689 1656 1617 1657 1691
+ 1669 1
+ 1494 1512
= 1693 1694
+ 1677 5
+ 1696 1
= 1697 1678
all 1698
spec 23 1258 526
spec 1699 240 1700
spec 1695 1128 1701
subst 1671 1686 1672 1692 1702
subst 1671 1672 1615 1685 1703
+ 1614 550
+ 1669 1468
= 1706 1693
refl 1705
law 1708
subst 1707 550 1128 1659 1709
+ 1 1468
= 1475 1711
= 1474 1
= 1474 1512
refl 1471
law 1715
subst 1714 1288 1258 1535 1716
subst 1713 1623 1614 1632 1717
refl 1472
law 1719
subst 1712 1471 1614 1718 1720
subst 1476 1705 1668 1710 1721
subst 1476 1668 1615 1704 1722
subst 1476 1615 1477 1667 1723
subst 1476 1477 1460 1613 1724
= 1469 1711
refl 1465
law 1727
subst 1726 1464 1471 526 1728
subst 1470 1472 1460 1725 1729
+ 1170 411
+ 1128 1731
= 1 1469
+ 1731 1128
* 124 476
+ 1735 446
+ 1736 1619
= 1737 1
+ 1128 411
+ 1170 1739
+ 1735 1627
+ 1735 1
+ 1619 1742
= 1741 1743
* 240 601
+ 1745 8
+ 1745 1
+ 5 1747
= 1746 1748
all 1749
spec 34 1170 526
spec 1750 1128 1751
spec 1744 411 1752
+ 411 1128
+ 1170 1754
+ 446 1619
+ 1735 1756
= 1757 1742
+ 446 1
+ 1 446
= 1759 1760
spec 15 411 526
spec 1761 1128 1762
refl 1755
law 1764
subst 1758 1754 1739 1763 1765
+ 1736 1
+ 1735 1759
= 1767 1768
+ 1745 5
+ 1770 1
= 1771 1746
all 1772
spec 23 1170 526
spec 1773 411 1774
spec 1769 1128 1775
subst 1738 1755 1740 1766 1776
subst 1738 1740 1732 1753 1777
+ 1731 550
+ 1736 1468
= 1780 1767
refl 1779
law 1782
subst 1781 550 1128 1659 1783
= 1467 1
+ 411 1170
spec 1761 1170 1762
= 1467 1759
spec 1533 109 1534
refl 1464
law 1790
subst 1788 1086 1170 1789 1791
subst 1785 1786 1731 1787 1792
subst 1726 1464 1731 1793 1728
subst 1470 1779 1734 1784 1794
subst 1470 1734 1732 1778 1795
subst 1733 1465 1732 1796 1728
+ 1128 1170
+ 411 1798
+ 1619 1735
+ 446 1800
= 1801 1
+ 1128 1786
+ 446 1735
+ 1619 1804
= 1805 1627
refl 1803
law 1807
subst 1806 1786 1731 1787 1808
+ 446 1627
+ 1619 1759
= 1810 1811
+ 476 8
+ 476 1
+ 5 1814
= 1813 1815
all 1816
spec 34 411 526
spec 1817 1128 1818
spec 1812 1170 1819
subst 1802 1803 1732 1809 1820
= 1451 1759
= 1450 1
* 446 1523
+ 17 124
* 476 1825
= 1826 1
+ 550 1086
+ 1468 1466
= 1829 1
+ 1128 1086
+ 1619 1466
= 1832 1627
refl 1831
law 1834
subst 1833 1086 1170 1789 1835
+ 1 1466
= 1829 1837
refl 1828
law 1839
subst 1838 550 1128 1659 1840
subst 1830 1831 1798 1836 1841
* 476 25
+ 1468 573
= 1843 1844
spec 1552 5 1553
spec 1845 109 1846
subst 1827 1828 1798 1842 1847
= 1450 573
spec 1107 5 1108
refl 1457
law 1851
subst 1849 143 1523 1850 1852
subst 1823 1824 1798 1848 1853
refl 1458
law 1855
subst 1822 1457 1798 1854 1856
subst 1463 1799 1732 1821 1857
subst 1463 1732 1465 1797 1858
subst 1463 1465 1460 1730 1859
mp 1461 1462 1860
intro 1861
mp 1455 1456 1862
intro 1863
mp 1448 526 1864
intro 1865
gen 1866
mp 1054 526 1867
intro 1868
dne 1869
mp 1439 526 1870
intro 1871
gen 1872
mp 1057 526 1873
intro 1874
dne 1875
mp 1432 526 1876
intro 1877
gen 1878
mp 324 526 1879
intro 1880
dne 1881
mp 1425 526 1882
intro 1883
gen 1884
mp 327 526 1885
intro 1886
dne 1887
intro 1888
intro 1889
gen 1890
gen 1891
gen 1892
gen 1893
mp 350 1418 1894
intro 1895
+ 109 130
= 353 1897
imp 1898 86
all 1899
imp 1900 86
= 353 130
imp 1902 86
all 1903
imp 1904 86
= 320 5
imp 1906 86
all 1907
imp 1908 86
+ 124 5
= 320 1910
imp 1911 86
all 1912
imp 1913 86
= 320 124
imp 1915 86
all 1916
imp 1917 86
imp 1914 1918
imp 1909 1919
= 541 5
imp 1921 86
all 1922
imp 1923 86
= 541 18
imp 1925 86
all 1926
imp 1927 86
= 541 17
imp 1929 86
all 1930
imp 1931 86
imp 1928 1932
imp 1924 1933
all 1934
spec 304 109 526
spec 1935 17 1936
spec 1920 132 1937
= 132 132
spec 1903 5 526
refl 132
law 1941
mp 1939 1940 1942
intro 1943
mp 1905 1938 1944
= 283 306
spec 1899 1 526
= 351 1
= 1 1897
refl 306
law 1950
subst 1949 306 307 526 1951
+ 0 351
= 1 1953
= 1953 1
+ 0 1002
spec 3 1002 526
= 1953 2
* 1 124
= 353 1959
spec 63 109 526
spec 1960 1 1961
refl 307
law 1963
subst 1958 283 1002 1962 1964
subst 1955 1956 1002 1957 1965
subst 1954 307 1002 1966 1964
subst 1948 1002 307 1967 1962
subst 1948 307 306 1952 1968
mp 1946 1947 1969
intro 1970
mp 1901 1945 1971
mp 378 526 1972
intro 1973
gen 1974
mp 310 526 1975
intro 1976
dne 1977
mp 287 526 1978
intro 1979
gen 1980
mp 313 526 1981
intro 1982
dne 1983
intro 1984
gen 1985
gen 1986
mp 317 1896 1987
intro 1988
+ 5 17
= 283 1990
imp 1991 86
all 1992
imp 1993 86
= 353 17
imp 1995 86
all 1996
imp 1997 86
= 353 18
imp 1999 86
all 2000
imp 2001 86
= 353 5
imp 2003 86
all 2004
imp 2005 86
imp 2002 2006
imp 1998 2007
= 320 17
imp 2009 86
all 2010
imp 2011 86
= 320 18
imp 2013 86
all 2014
imp 2015 86
imp 2016 1909
imp 2012 2017
all 2018
spec 299 17 526
spec 2019 1 2020
spec 2008 5 2021
mp 295 2022 526
= 25 42
spec 15 5 526
spec 2024 1 2025
subst 2006 8 13 2026 526
mp 1994 2023 2027
intro 2028
intro 2029
gen 2030
gen 2031
gen 2032
mp 305 1989 2033
intro 2034
+ 109 17
= 353 2036
imp 2037 86
all 2038
= 320 109
imp 2040 86
all 2041
imp 2042 86
+ 124 109
+ 2044 1
= 2045 124
imp 2046 86
all 2047
imp 2048 86
= 17 0
= 1 109
refl 17
law 2052
subst 2051 17 0 526 2053
spec 89 124 526
subst 1924 0 17 2054 2055
intro 2056
= 110 0
imp 2058 86
all 2059
imp 2060 86
spec 281 17 526
+ 109 124
+ 2063 1
+ 0 124
= 2064 2065
imp 2066 86
all 2067
imp 2068 86
+ 1910 1
+ 0 5
= 2070 2071
imp 2072 86
all 2073
imp 2074 86
= 125 0
imp 2076 86
all 2077
imp 2078 86
imp 2075 2079
+ 240 5
+ 2081 1
= 2082 18
imp 2083 86
all 2084
imp 2085 86
= 1246 17
imp 2087 86
all 2088
imp 2089 86
imp 2086 2090
all 2091
spec 151 17 526
spec 2092 0 2093
spec 2080 109 2094
= 2045 2065
imp 2096 86
all 2097
imp 2098 86
= 2064 2044
imp 2100 86
all 2101
imp 2102 86
+ 124 240
+ 2104 1
+ 240 124
= 2105 2106
imp 2107 86
all 2108
imp 2109 86
+ 2106 1
= 2111 5
imp 2112 86
all 2113
imp 2114 86
= 2105 5
imp 2116 86
all 2117
imp 2118 86
imp 2115 2119
imp 2110 2120
+ 0 109
+ 240 411
+ 2123 1
= 2124 17
imp 2125 86
all 2126
imp 2127 86
= 2124 5
imp 2129 86
all 2130
imp 2131 86
imp 105 2132
imp 2128 2133
all 2134
+ 17 109
spec 122 2136 526
spec 2135 2036 2137
spec 2121 2122 2138
= 2136 2036
= 2063 1
imp 2141 2119
spec 107 2136 526
spec 2142 2036 2143
= 1 2044
spec 1107 17 1108
refl 2036
law 2147
subst 2145 2036 2136 2146 2148
mp 2140 2144 2149
mp 2103 2139 2150
= 125 2065
imp 2152 86
all 2153
imp 2154 86
= 2111 240
imp 2156 86
all 2157
imp 2158 86
= 1246 5
imp 2160 86
all 2161
imp 2162 86
imp 2163 2115
imp 2159 2164
+ 411 240
+ 2166 1
= 2167 17
imp 2168 86
all 2169
imp 2170 86
= 2167 5
imp 2172 86
all 2173
imp 2174 86
imp 105 2175
imp 2171 2176
all 2177
spec 122 2036 526
spec 2178 109 2179
spec 2165 2122 2180
mp 2049 2181 526
= 109 2122
= 124 1
imp 2184 2163
spec 107 109 526
spec 2185 2122 2186
= 1 2065
spec 3 109 526
refl 2122
law 2190
subst 2188 2122 109 2189 2191
mp 2183 2187 2192
mp 2155 2182 2193
mp 2099 2151 2194
mp 2069 2095 2195
mp 2061 2062 2196
mp 2050 2057 2197
intro 2198
+ 318 1
= 2200 124
imp 2201 86
all 2202
imp 2203 86
= 2045 318
imp 2205 86
all 2206
imp 2207 86
= 2111 1083
imp 2209 86
all 2210
imp 2211 86
+ 1083 1
= 2213 5
imp 2214 86
all 2215
imp 2216 86
imp 2217 2115
imp 2212 2218
spec 2178 353 2179
spec 2219 109 2220
= 2036 353
= 2044 1
imp 2223 2115
spec 107 2036 526
spec 2224 353 2225
= 1 318
refl 353
law 2228
subst 2227 353 2036 526 2229
mp 2222 2226 2230
mp 2208 2221 2231
+ 1391 1
= 2233 124
imp 2234 86
all 2235
imp 2236 86
= 2200 1391
imp 2238 86
all 2239
imp 2240 86
* 411 109
= 2213 2242
imp 2243 86
all 2244
imp 2245 86
+ 2242 1
= 2247 5
imp 2248 86
all 2249
imp 2250 86
imp 2251 2217
imp 2246 2252
+ 1086 1
= 2254 17
imp 2255 86
all 2256
imp 2257 86
= 2254 5
imp 2259 86
all 2260
imp 2261 86
imp 105 2262
imp 2258 2263
all 2264
spec 122 353 526
spec 2265 351 2266
spec 2253 109 2267
= 1246 240
imp 2269 86
all 2270
imp 2271 86
= 1512 411
imp 2273 86
all 2274
imp 2275 86
= 2213 539
imp 2277 86
all 2278
imp 2279 86
imp 105 2280
imp 2276 2281
= 1759 446
imp 2283 86
all 2284
imp 2285 86
+ 1288 1
= 2287 550
imp 2288 86
all 2289
imp 2290 86
imp 105 2291
imp 2286 2292
all 2293
= 1814 109
imp 2295 86
all 2296
imp 2297 86
+ 1468 1
= 2299 132
imp 2300 86
all 2301
imp 2302 86
imp 105 2303
imp 2298 2304
all 2305
all 2306
spec 141 124 526
spec 2307 124 2308
spec 2294 1 2309
spec 2282 5 2310
spec 94 124 526
mp 2272 2311 2312
imp 118 86
= 8 109
imp 2315 86
all 2316
imp 2317 86
imp 2314 2318
spec 183 5 526
spec 2319 1 2320
mp 177 2321 526
mp 181 2313 2322
mp 2241 2268 2323
= 351 109
= 1391 1
imp 2326 2251
spec 107 351 526
spec 2327 109 2328
mp 2325 2329 526
mp 2237 2324 2330
mp 2204 2232 2331
mp 2049 2199 2332
mp 2043 526 2333
intro 2334
= 541 124
imp 2336 86
all 2337
imp 2338 86
spec 2337 1 526
= 1380 2044
+ 1 539
= 2342 1106
= 539 124
imp 2343 2344
+ 1 1288
= 2346 13
= 1288 5
imp 2347 2348
all 2349
spec 46 320 526
spec 2350 109 2351
spec 2345 124 2352
= 540 1
+ 1391 320
+ 2242 539
= 2356 1
* 240 25
* 411 143
= 2359 1
= 2359 541
refl 2358
law 2362
subst 2361 25 5 526 2363
subst 2360 318 2044 526 2364
= 1 2359
* 411 110
+ 2242 541
= 2367 2368
* 446 8
+ 550 552
= 2370 2371
all 2372
spec 71 240 526
spec 2373 17 2374
spec 2369 1 2375
subst 2366 2358 2355 2376 2363
subst 2357 2358 2044 2365 2377
= 540 2342
= 1 2242
refl 1391
law 2381
subst 2380 1391 124 526 2382
refl 1380
law 2384
subst 2379 124 1391 2383 2385
subst 2354 2355 2044 2378 2386
mp 2341 2353 2387
mp 2040 2340 2388
intro 2389
mp 2339 526 2390
intro 2391
gen 2392
mp 104 526 2393
intro 2394
dne 2395
mp 2043 526 2396
intro 2397
mp 177 2335 2398
intro 2399
dne 2400
mp 2043 526 2401
intro 2402
gen 2403
mp 2039 526 2404
intro 2405
dne 2406
mp 1998 526 2407
intro 2408
gen 2409
mp 286 526 2410
intro 2411
dne 2412
intro 2413
intro 2414
gen 2415
gen 2416
gen 2417
mp 300 2035 2418
intro 2419
spec 196 1 526
spec 195 0 2421
mp 280 2422 526
spec 99 1 526
mp 99 2423 2424
intro 2425
gen 2426
mp 282 2420 2427
intro 2428
imp 252 469
imp 295 2430
spec 230 5 526
spec 2431 1 2432
mp 267 526 526
intro 2434
intro 2435
mp 269 526 2436
intro 2437
dne 2438
mp 264 526 526
intro 2440
intro 2441
mp 266 2439 2442
intro 2443
dne 2444
spec 263 5 2445
mp 235 526 526
intro 2447
intro 2448
mp 260 526 2449
intro 2450
dne 2451
mp 235 2446 2452
mp 258 526 526
intro 2454
intro 2455
mp 260 526 2456
intro 2457
dne 2458
mp 239 526 526
intro 2460
intro 2461
mp 257 2459 2462
intro 2463
dne 2464
mp 239 2453 2465
mp 213 2433 2466
mp 255 526 526
intro 2468
intro 2469
mp 257 2459 2470
intro 2471
dne 2472
spec 254 1 2473
mp 269 526 784
intro 2475
dne 2476
mp 248 2474 2477
mp 266 2439 796
intro 2479
dne 2480
mp 252 2478 2481
mp 227 2467 2482
intro 2483
intro 2484
gen 2485
gen 2486
gen 2487
gen 2488
mp 276 2429 2489
intro 2490
= 5 0
imp 2492 86
imp 2318 469
imp 118 2494
spec 196 5 526
spec 2495 1 2496
imp 169 118
imp 295 2498
spec 216 5 526
spec 2499 1 2500
mp 213 2501 526
mp 169 2502 526
mp 105 2497 2503
spec 216 1 526
spec 215 5 2505
mp 227 2506 526
mp 2493 2507 526
mp 181 2504 2508
mp 101 526 2509
intro 2510
= 1 5
= 1 17
refl 5
law 2514
subst 2513 5 0 526 2515
subst 101 0 5 2516 526
intro 2517
= 48 17
imp 2519 86
all 2520
imp 2521 86
spec 222 5 526
subst 252 1 0 526 526
mp 2522 2523 2524
mp 2492 2518 2525
refl 1
law 2527
subst 2512 1 5 2526 2528
mp 101 526 2529
intro 2530
mp 169 2511 2531
intro 2532
dne 2533
mp 101 526 2534
intro 2535
subst 2512 1 0 526 2528
subst 469 0 1 2537 526
intro 2538
spec 222 1 526
subst 227 5 0 526 526
mp 221 2540 2541
mp 168 2539 2542
mp 101 526 2543
intro 2544
mp 2493 2536 2545
intro 2546
dne 2547
intro 2548
intro 2549
gen 2550
gen 2551
mp 231 2491 2552
intro 2553
spec 49 1 526
* 0 5
= 1 2556
refl 48
law 2558
subst 2557 48 5 526 2559
subst 469 48 0 2555 2560
mp 2492 526 2561
intro 2562
gen 2563
mp 220 526 2564
intro 2565
dne 2566
intro 2567
gen 2568
mp 223 2554 2569
intro 2570
+ 132 1
= 2572 17
imp 2573 86
all 2574
imp 2575 86
= 110 132
imp 2577 86
all 2578
imp 2579 86
= 125 130
imp 2581 86
all 2582
imp 2583 86
= 131 5
imp 2585 86
all 2586
imp 2587 86
= 125 5
imp 2589 86
all 2590
imp 2591 86
imp 2588 2592
imp 2584 2593
imp 105 2163
imp 2090 2595
all 2596
spec 122 17 526
spec 2597 67 2598
spec 2594 5 2599
= 125 351
imp 2601 86
all 2602
imp 2603 86
imp 202 2604
spec 208 17 526
spec 2605 1 2606
= 0 1
imp 2608 86
imp 2609 202
imp 99 2610
spec 192 0 526
spec 2611 1 2612
mp 99 2613 2424
refl 0
law 2615
subst 168 0 1 526 2616
mp 168 526 2617
intro 2618
mp 2609 2614 2619
mp 202 2607 2620
mp 2580 2600 2621
imp 994 2588
spec 107 67 526
spec 2623 5 2624
mp 210 2625 526
mp 2576 2622 2626
intro 2627
= 132 283
subst 2629 1 0 526 1014
subst 994 989 0 1022 2630
subst 469 67 0 2631 1015
mp 2492 526 2632
intro 2633
mp 169 2628 2634
mp 114 526 2635
intro 2636
gen 2637
mp 212 526 2638
intro 2639
dne 2640
intro 2641
intro 2642
gen 2643
gen 2644
mp 217 2571 2645
intro 2646
* 17 51
+ 2648 1
= 2649 66
imp 2650 86
all 2651
imp 2652 86
= 25 2648
imp 2654 86
all 2655
imp 2656 86
* 109 51
= 110 2658
imp 2659 86
all 2660
imp 2661 86
+ 2658 1
= 2663 5
imp 2664 86
all 2665
imp 2666 86
imp 2667 118
imp 2662 2668
= 125 17
imp 2670 86
all 2671
imp 2672 86
imp 105 2592
imp 2673 2674
all 2675
* 5 51
spec 122 5 526
spec 2676 2677 2678
spec 2669 56 2679
= 5 2677
imp 469 118
spec 107 5 526
spec 2682 2677 2683
= 1 2648
spec 53 5 526
refl 2677
law 2687
subst 2685 2677 5 2686 2688
mp 2681 2684 2689
mp 2657 2680 2690
= 25 17
imp 2692 86
all 2693
imp 2694 86
= 110 109
imp 2696 86
all 2697
imp 2698 86
= 2663 132
imp 2700 86
all 2701
imp 2702 86
imp 202 2703
imp 2699 2704
= 125 124
imp 2706 86
all 2707
imp 2708 86
= 131 351
imp 2710 86
all 2711
imp 2712 86
imp 105 2713
imp 2709 2714
all 2715
= 1246 109
imp 2717 86
all 2718
imp 2719 86
= 2233 132
imp 2721 86
all 2722
imp 2723 86
imp 105 2724
imp 2720 2725
all 2726
all 2727
spec 141 5 526
spec 2728 5 2729
spec 2716 51 2730
spec 2705 1 2731
spec 94 5 526
mp 2695 2732 2733
mp 202 2734 526
mp 2653 2691 2735
intro 2736
gen 2737
gen 2738
mp 209 2647 2739
intro 2740
= 154 17
imp 2742 86
all 2743
imp 2744 86
spec 166 5 526
s 109
+ 2747 1
= 2748 17
imp 2749 86
all 2750
imp 2751 86
= 2748 5
imp 2753 86
all 2754
imp 2755 86
imp 105 2756
imp 2752 2757
s 124
+ 2759 1
= 2760 17
imp 2761 86
all 2762
imp 2763 86
= 2760 5
imp 2765 86
all 2766
imp 2767 86
imp 105 2768
imp 2764 2769
all 2770
spec 122 6 526
spec 2771 1 2772
spec 2758 5 2773
imp 469 86
imp 2775 2756
imp 118 2776
spec 192 5 526
spec 2777 1 2778
mp 105 2779 526
mp 185 2780 526
mp 189 2774 2781
mp 181 2782 526
mp 2745 2746 2783
intro 2784
dne 2785
intro 2786
intro 2787
gen 2788
gen 2789
mp 197 2741 2790
intro 2791
spec 175 1 526
mp 169 2793 526
= 2760 109
imp 2795 86
all 2796
imp 2797 86
spec 2796 1 526
+ 2759 5
= 2800 1
= 1 1449
refl 143
law 2803
subst 2802 143 17 526 2804
subst 2051 17 143 2805 2053
= 2800 125
subst 2513 5 170 526 2515
+ 51 1558
+ 109 170
+ 124 6
= 1 2811
= 2811 1
+ 109 198
+ 51 5
+ 124 2815
= 2816 1
+ 51 110
+ 51 1910
= 2819 198
spec 1107 1 1108
refl 2818
law 2822
subst 2820 110 1558 2821 2823
+ 124 198
+ 51 125
= 2825 2826
+ 240 8
+ 5 1246
= 2828 2829
all 2830
spec 34 109 526
spec 2831 51 2832
spec 2827 1 2833
subst 2817 2818 2809 2824 2834
= 2811 125
= 6 1
+ 1 51
spec 15 1 526
spec 14 51 2839
+ 5 51
= 1 2841
= 2841 1
+ 1 0
s 2844
s 1017
= 2846 170
add0 1
law 2848
refl 2845
law 2850
subst 2847 2844 1 2849 2851
addS 1 0
law 2853
subst 2843 2845 170 2852 2854
refl 2838
law 2856
subst 2842 2838 170 2855 2857
subst 2837 2838 198 2840 2858
refl 2810
law 2860
subst 2836 170 198 2859 2861
subst 2813 2814 2809 2835 2862
subst 2812 2810 2809 2863 2861
+ 51 109
+ 2865 1
+ 51 124
+ 2867 5
= 2868 1
+ 2867 1
= 2870 2826
+ 2815 1
+ 51 8
= 2872 2873
all 2874
spec 23 51 526
spec 2875 109 2876
spec 2871 1 2877
subst 2869 2818 2809 2824 2878
= 2800 13
= 2759 1
+ 109 51
spec 1107 51 1108
+ 124 51
= 1 2884
= 2884 1
+ 109 0
s 2887
+ 124 0
s 2889
= 2890 170
add0 109
law 2892
refl 2888
law 2894
subst 2891 2887 109 2893 2895
addS 109 0
law 2897
subst 2886 2888 2747 2896 2898
refl 2882
law 2900
subst 2885 2882 2747 2899 2901
subst 2881 2882 2865 2883 2902
refl 2748
law 2904
subst 2880 2747 2865 2903 2905
subst 2801 2866 2809 2879 2906
subst 2801 2809 2810 2864 2907
subst 2807 170 5 2808 2908
subst 2801 143 17 2806 2909
mp 2749 2799 2910
intro 2911
mp 2798 526 2912
intro 2913
gen 2914
mp 173 2794 2915
intro 2916
dne 2917
mp 2752 526 2918
intro 2919
= 109 1
= 109 110
= 1 2887
+ 17 0
add0 17
law 2925
refl 2924
law 2927
subst 2923 2924 17 2926 2928
subst 2922 0 1 2537 2929
subst 2921 25 5 526 2930
mp 37 526 2931
intro 2932
dne 2933
mp 2752 526 2934
intro 2935
mp 169 2920 2936
intro 2937
dne 2938
mp 2752 526 2939
intro 2940
gen 2941
mp 104 526 2942
intro 2943
dne 2944
intro 2945
intro 2946
gen 2947
gen 2948
mp 193 2792 2949
intro 2950
imp 189 86
= 8 153
imp 2953 86
all 2954
imp 2955 86
imp 2952 2956
all 2957
imp 183 2958
all 2959
imp 99 86
imp 2961 280
all 2962
ind 183
mp 99 526 2424
intro 2965
dne 2966
intro 2967
gen 2968
mp 2963 2964 2969
= 25 2747
imp 2971 86
all 2972
imp 2973 86
= 8 2759
imp 2975 86
all 2976
imp 2977 86
spec 160 1 526
spec 159 17 2979
imp 2592 86
= 8 124
imp 2982 86
all 2983
imp 2984 86
imp 2981 2985
spec 2986 1 526
= 2760 6
imp 2988 86
all 2989
imp 2990 86
imp 2592 2991
spec 160 17 526
spec 2992 1 2993
mp 118 2994 526
subst 2768 170 5 2808 2995
mp 2752 526 2996
intro 2997
mp 2314 2987 2998
mp 2318 2980 2999
subst 2978 170 5 2808 3000
mp 2974 526 3001
intro 3002
gen 3003
mp 173 2794 3004
intro 3005
dne 3006
mp 2956 526 3007
intro 3008
= 8 2747
imp 3010 86
all 3011
imp 3012 86
spec 99 6 526
subst 3013 0 1 2537 3014
mp 2956 526 3015
intro 3016
mp 169 3009 3017
intro 3018
dne 3019
intro 3020
gen 3021
intro 3022
gen 3023
mp 2960 2970 3024
mp 184 2951 3025
intro 3026
= 170 0
imp 3028 86
= 6 170
imp 3030 86
all 3031
imp 3032 86
imp 3029 3033
imp 175 3034
all 3035
= 0 0
imp 3037 86
= 0 170
imp 3039 86
all 3040
imp 3041 86
imp 3038 3042
ind 175
mp 3037 526 2616
intro 3045
dne 3046
intro 3047
mp 3043 3044 3048
= 170 170
spec 3031 1 526
refl 170
law 3052
mp 3050 3051 3053
intro 3054
intro 3055
intro 3056
gen 3057
mp 3036 3049 3058
mp 176 3027 3059
intro 3060
nz 1
law 3062
+ 5 170
= 3064 1017
+ 1 6
= 3066 2844
= 6 0
imp 3067 3068
+ 1 153
= 3070 13
= 153 5
imp 3071 3072
all 3073
spec 46 170 526
spec 3074 0 3075
spec 3069 5 3076
+ 17 6
= 3078 1
+ 153 5
= 3080 1
= 1 2924
refl 1017
law 3083
subst 3082 1017 5 1019 3084
subst 3081 5 1017 3085 526
+ 51 13
= 1 3080
+ 51 17
+ 3089 5
= 3090 1
+ 51 18
= 3092 198
refl 2873
law 3094
subst 3093 8 13 2026 3095
+ 3089 1
+ 51 25
= 3097 3098
spec 2875 5 2876
spec 3099 1 3100
subst 3091 2873 3087 3096 3101
= 3080 13
= 153 1
spec 2024 51 2025
+ 17 51
= 1 3106
= 3106 1
s 2924
= 3109 170
refl 2846
law 3111
subst 3110 1017 5 1019 3112
addS 5 0
law 3114
subst 3108 2846 6 3113 3115
refl 2841
law 3117
subst 3107 2841 6 3116 3118
subst 3104 2841 2815 3105 3119
refl 7
law 3121
subst 3103 6 2815 3120 3122
subst 3081 2872 3087 3102 3123
subst 3088 7 3087 3124 3122
+ 5 198
+ 17 2815
= 3127 1
+ 17 198
= 3129 3098
+ 109 8
+ 5 110
= 3131 3132
all 3133
spec 34 5 526
spec 3134 51 3135
spec 3130 1 3136
subst 3128 2873 3087 3096 3137
= 3078 25
refl 3064
law 3140
subst 3139 170 198 2859 3141
subst 3079 3126 3087 3138 3142
subst 3079 3087 7 3125 3143
subst 3079 7 1017 3086 3144
mp 3065 3077 3145
mp 3028 3063 3146
mp 86 526 3147
intro 3148
gen 3149
mp 164 526 3150
intro 3151
dne 3152
intro 3153
gen 3154
mp 167 3061 3155
intro 3156
= 2748 153
imp 3158 86
all 3159
imp 3160 86
spec 3159 1 526
+ 2747 5
= 3163 170
= 1 143
refl 25
law 3166
subst 3165 25 5 526 3167
subst 2513 5 25 3168 2515
= 3163 1
+ 51 42
s 25
s 143
= 1 3173
= 3173 1
+ 42 51
+ 1523 51
= 3177 1
+ 1 3089
= 3126 2873
spec 34 1 526
spec 33 51 3181
spec 3180 17 3182
+ 1 3106
+ 5 2882
= 3185 8
spec 1559 51 1560
refl 3184
law 3188
subst 3186 3106 3089 3187 3189
+ 1523 1
= 3191 3132
spec 23 1 526
spec 22 17 3193
spec 3192 51 3194
subst 3178 3184 3179 3190 3195
subst 3178 3179 3171 3183 3196
s 42
= 1 3177
+ 42 0
s 3200
+ 1523 0
s 3202
= 3203 170
add0 42
law 3205
refl 3201
law 3207
subst 3204 3200 42 3206 3208
addS 42 0
law 3210
subst 3178 3201 3198 3209 3211
refl 3176
law 3213
subst 3199 3176 3198 3212 3214
= 3173 170
refl 3172
law 3217
subst 3216 25 42 1561 3218
subst 3175 3198 3176 3215 3219
subst 3175 3176 3171 3197 3220
subst 3174 3172 3171 3221 3218
+ 2865 5
= 3223 1
+ 51 143
= 3225 198
refl 3098
law 3227
subst 3226 25 42 1561 3228
= 2866 2818
spec 2875 17 2876
spec 3230 1 3231
subst 3224 3098 3171 3229 3232
= 3163 13
= 2747 1
= 1 2882
= 2882 1
= 2888 170
refl 3109
law 3239
subst 3238 2924 17 2926 3240
addS 17 0
law 3242
subst 3237 3109 153 3241 3243
refl 3106
law 3245
subst 3236 3106 153 3244 3246
subst 3235 3106 3089 3187 3247
refl 154
law 3249
subst 3234 153 3089 3248 3250
subst 3170 3097 3171 3233 3251
subst 3170 3171 3172 3222 3252
subst 3164 25 5 3169 3253
mp 155 3162 3254
intro 3255
mp 3161 526 3256
intro 3257
gen 3258
mp 104 526 3259
intro 3260
dne 3261
intro 3262
gen 3263
gen 3264
mp 161 3157 3265
intro 3266
spec 127 1 526
+ 110 5
= 3269 18
= 2070 110
= 1910 109
imp 3271 3272
+ 240 17
+ 3274 1
= 3275 8
= 3274 5
imp 3276 3277
all 3278
spec 40 110 526
spec 3279 17 3280
spec 3273 5 3281
+ 1910 17
= 3283 1
+ 1 1523
+ 1449 5
= 1 3286
= 3286 1
+ 1825 5
= 3289 1
+ 5 1558
spec 3134 1 3135
spec 32 109 3292
+ 17 1910
= 3294 25
refl 3132
law 3296
subst 3295 110 1558 2821 3297
+ 1825 1
+ 17 125
= 3299 3300
= 144 3131
all 3302
spec 23 5 526
spec 3303 109 3304
spec 3301 1 3305
subst 3290 3132 3291 3298 3306
subst 3290 3291 3285 3293 3307
= 3286 13
refl 144
law 3310
subst 3309 143 1523 1850 3311
subst 3288 3191 3285 3308 3312
subst 3287 144 3285 3313 3311
+ 1558 5
+ 5 124
+ 3316 17
= 3317 1
+ 1 143
+ 5 1449
= 3320 8
refl 3319
law 3322
subst 3321 143 1523 1850 3323
+ 3316 1
+ 5 125
= 3325 3326
spec 22 109 3193
spec 3327 5 3328
subst 3318 3319 3285 3324 3329
= 3283 42
refl 3269
law 3332
subst 3331 110 1558 2821 3333
subst 3284 3315 3285 3330 3334
subst 3284 3285 144 3314 3335
subst 3284 144 18 526 3336
mp 3270 3282 3337
mp 111 3268 3338
intro 3339
mp 129 526 3340
intro 3341
gen 3342
mp 147 526 3343
intro 3344
dne 3345
intro 3346
gen 3347
gen 3348
gen 3349
mp 152 3267 3350
intro 3351
* 240 109
+ 3353 1
= 3354 130
imp 3355 86
all 3356
imp 3357 86
* 411 124
+ 3359 1
= 3360 3353
imp 3361 86
all 3362
imp 3363 86
+ 1113 353
+ 3353 3365
= 3366 130
spec 3362 3365 526
* 17 124
+ 3369 61
+ 3359 3370
= 3371 1002
= 1 240
+ 411 17
= 1 3374
refl 2081
law 3376
subst 3375 2081 124 526 3377
refl 124
law 3379
subst 3373 124 2081 3378 3380
* 3374 5
+ 3369 3382
+ 3359 3383
* 3374 1
= 3384 3385
= 1 1910
refl 110
law 3388
subst 3387 110 17 526 3389
subst 2051 17 110 3390 2053
= 3384 1
* 1 240
* 109 240
+ 1113 3394
+ 3393 3395
+ 61 3396
* 2081 110
* 3374 1910
= 1 3399
= 3399 1
+ 5 240
* 3402 1558
+ 17 411
* 3404 3316
= 3405 1
+ 61 1113
+ 3393 3394
+ 3407 3408
+ 1261 3369
* 124 411
+ 1256 3411
+ 3410 3412
= 3413 1
+ 1113 3408
+ 61 3415
+ 3369 3412
+ 1261 3417
+ 1261 1
= 3418 3419
+ 1256 1
+ 3369 3421
+ 3369 1
+ 1256 3423
= 3422 3424
+ 3394 8
+ 3394 1
+ 5 3427
= 3426 3428
all 3429
spec 34 1113 526
spec 3430 3393 3431
spec 3425 3394 3432
refl 3416
law 3434
subst 3420 3415 3396 3433 3435
+ 3410 1
+ 1261 3423
= 3437 3438
+ 1263 5
+ 3440 1
+ 1263 8
= 3441 3442
all 3443
spec 23 61 526
spec 3444 1113 3445
spec 3439 3408 3446
subst 3414 3416 3397 3436 3447
* 5 1558
* 240 1558
+ 3449 3450
* 17 3316
* 411 3316
+ 3452 3453
= 3454 1
+ 3407 3450
+ 3410 3453
= 3457 3437
= 3453 1
+ 320 3353
+ 539 3359
= 3461 1
+ 3393 3353
+ 1256 3359
= 3464 3421
= 541 1126
spec 63 240 526
spec 3466 109 3467
refl 3463
law 3469
subst 3465 3353 3394 3468 3470
+ 1 3359
= 3461 3472
spec 3466 1 3467
refl 3460
law 3475
subst 3473 320 3393 3474 3476
subst 3462 3463 3408 3471 3477
* 411 8
+ 539 541
= 3479 3480
spec 2373 1 2374
spec 3481 109 3482
subst 3459 3460 3408 3478 3483
refl 3456
law 3485
subst 3458 3450 3408 3484 3486
+ 1 3453
= 3454 3488
= 3452 1
+ 56 1113
+ 66 3369
+ 1 3369
= 3492 3493
= 67 995
spec 63 5 526
spec 3495 1 3496
refl 3491
law 3498
subst 3494 56 61 3497 3499
* 109 8
+ 132 283
= 3501 3502
all 3503
spec 71 5 526
spec 3504 1 3505
spec 69 109 3506
subst 3490 3491 3407 3500 3507
refl 3451
law 3509
subst 3489 3449 3407 3508 3510
subst 3455 3456 3409 3487 3511
* 3404 1
+ 67 541
= 3513 3514
* 143 1
+ 283 56
= 3516 3517
all 3518
spec 77 5 526
spec 3519 240 3520
spec 3515 1558 3521
subst 3406 3451 3409 3512 3522
subst 3406 3409 3397 3448 3523
* 3402 110
* 3404 1910
= 3526 3513
refl 3525
law 3528
subst 3527 110 1558 2821 3529
* 1 1910
= 3399 3531
spec 1630 5 1631
refl 3398
law 3534
subst 3532 2081 3402 3533 3535
subst 3401 3525 3403 3530 3536
subst 3401 3403 3397 3524 3537
subst 3400 3398 3397 3538 3535
+ 3393 1113
+ 61 3540
+ 3394 3541
+ 1256 3369
+ 1261 3543
+ 3411 3544
= 3545 1
+ 3394 3540
+ 61 3547
+ 3411 3543
+ 1261 3549
= 3550 3419
= 3549 1
+ 3394 1113
+ 3393 3553
+ 3411 3369
+ 1256 3555
= 3556 3421
+ 3411 1
+ 1 3411
= 3558 3559
spec 15 3394 526
spec 3560 1113 3561
refl 3554
law 3563
subst 3557 3553 3395 3562 3564
+ 3411 3421
+ 1256 3558
= 3566 3567
* 240 446
+ 3569 8
+ 3569 1
+ 5 3571
= 3570 3572
all 3573
spec 34 3394 526
spec 3574 3393 3575
spec 3568 1113 3576
subst 3552 3554 3396 3565 3577
refl 3548
law 3579
subst 3551 3547 3396 3578 3580
+ 3411 3419
+ 1261 3558
= 3582 3583
spec 3574 61 3575
spec 3584 3540 3585
subst 3546 3548 3397 3581 3586
* 2081 1
+ 1113 3588
+ 3394 3589
+ 3411 3383
= 3591 3558
= 3383 1
+ 61 3393
+ 1113 3594
+ 1261 1256
+ 3369 3596
= 3597 1
+ 1113 3393
+ 61 3599
+ 3369 1256
+ 1261 3601
= 3602 3419
= 3423 3493
spec 15 1113 526
spec 3604 3393 3605
refl 3600
law 3607
subst 3603 3599 3540 3606 3608
+ 3369 3419
= 3610 3438
spec 3430 61 3431
spec 3611 3393 3612
subst 3598 3600 3541 3609 3613
= 3383 3423
= 3382 1
* 3402 1
* 3404 5
= 3618 1
+ 56 320
+ 66 539
= 3621 1
+ 61 320
+ 1261 539
= 3624 3419
refl 3623
law 3626
subst 3625 320 3393 3474 3627
= 3621 2342
refl 3620
law 3630
subst 3629 56 61 3497 3631
subst 3622 3623 3594 3628 3632
spec 3515 1 3521
subst 3619 3620 3594 3633 3634
= 3382 61
refl 3588
law 3637
subst 3636 2081 3402 3533 3638
subst 3616 3617 3594 3635 3639
refl 3589
law 3641
subst 3615 3588 3594 3640 3642
subst 3593 3595 3541 3614 3643
refl 3590
law 3645
subst 3592 3589 3541 3644 3646
+ 1 3383
= 3384 3648
+ 3353 3589
refl 3650
law 3651
subst 3649 3353 3394 3468 3652
subst 3392 3590 3542 3647 3653
subst 3392 3542 3397 3587 3654
subst 3392 3397 3398 3539 3655
subst 3386 110 17 3391 3656
subst 3372 2081 124 3381 3657
mp 3367 3368 3658
intro 3659
mp 3364 526 3660
intro 3661
gen 3662
mp 113 526 3663
intro 3664
dne 3665
mp 3358 526 3666
intro 3667
gen 3668
mp 128 526 3669
intro 3670
dne 3671
intro 3672
intro 3673
gen 3674
gen 3675
gen 3676
gen 3677
mp 142 3352 3678
intro 3679
+ 124 8
= 3681 17
spec 2718 8 526
+ 240 18
= 3684 1
= 3684 13
= 1 124
= 1 3274
refl 1910
law 3689
subst 3688 1910 109 526 3690
refl 109
law 3692
subst 3687 109 1910 3691 3693
+ 1 3316
+ 3274 5
= 1 3696
= 3696 1
+ 17 240
+ 3699 5
= 3700 1
+ 5 1106
spec 32 124 3292
+ 17 2081
= 3704 25
spec 1248 1 1249
refl 3326
law 3707
subst 3705 125 1106 3706 3708
+ 3699 1
+ 17 1246
= 3710 3711
spec 3303 124 3304
spec 3712 1 3713
subst 3701 3326 3702 3709 3714
subst 3701 3702 3695 3703 3715
= 3696 13
spec 1248 5 1249
refl 2070
law 3719
subst 3717 1910 3316 3718 3720
subst 3698 3325 3695 3716 3721
subst 3697 2070 3695 3722 3720
+ 124 13
+ 240 1990
= 3725 1
+ 1 1910
+ 5 3274
= 3728 8
refl 3727
law 3730
subst 3729 1910 3316 3718 3731
spec 1515 1 1516
spec 2830 5 3733
subst 3726 3727 3695 3732 3734
= 3684 1246
refl 3681
law 3737
subst 3736 8 13 2026 3738
subst 3685 3724 3695 3735 3739
subst 3685 3695 2070 3723 3740
subst 3686 1910 109 3694 3741
subst 3685 110 17 3391 3742
mp 3682 3683 3743
intro 3744
mp 2720 526 3745
intro 3746
gen 3747
mp 113 526 3748
intro 3749
dne 3750
mp 2673 526 3751
intro 3752
gen 3753
mp 113 526 3754
intro 3755
dne 3756
intro 3757
intro 3758
gen 3759
gen 3760
gen 3761
mp 123 3680 3762
intro 3763
= 1017 1
spec 103 0 526
= 2924 1
subst 3767 5 1 526 1019
mp 3765 3766 3768
intro 3769
intro 3770
gen 3771
gen 3772
mp 108 3764 3773
intro 3774
spec 97 1 526
spec 3 1 526
mp 3 3776 3777
intro 3778
gen 3779
mp 100 3775 3780
intro 3781
= 2844 1
spec 92 0 526
mp 3783 3784 2849
intro 3785
gen 3786
mp 95 3782 3787
intro 3788
* 1 0
= 3790 0
spec 87 0 526
mul0 1
law 3793
mp 3791 3792 3794
intro 3795
gen 3796
mp 90 3789 3797
intro 3798
* 66 170
* 5 170
* 17 3801
= 3800 3802
imp 81 3803
all 3804
* 56 0
* 5 3790
= 3806 3807
ind 81
* 66 0
= 3810 1
* 5 0
= 989 67
= 1 3812
refl 3790
law 3815
subst 3814 3790 0 3794 3816
refl 3812
law 3818
subst 3813 0 3790 3817 3819
= 1 989
mul0 5
law 3822
subst 3821 3812 0 3823 3819
subst 2608 3812 3807 3820 3824
mul0 56
law 3826
subst 3811 0 3807 3825 3827
mp 3808 3809 3828
* 1068 6
= 3830 1
+ 79 66
* 1068 5
+ 3833 1068
= 3834 1
+ 80 66
* 109 66
+ 3837 1068
= 3838 1
+ 56 5
* 17 3840
+ 66 17
* 109 3842
= 3843 283
* 17 6
= 1 3845
mulS 5 1
law 3847
refl 3801
law 3849
subst 3846 3801 3840 3848 3850
refl 3841
law 3852
subst 3844 3840 3801 3851 3853
= 1 3843
+ 66 1
* 109 3856
+ 3837 283
= 3857 3858
* 124 8
+ 351 353
= 3860 3861
all 3862
spec 71 17 526
spec 3863 56 3864
spec 3859 5 3865
subst 3855 3841 3836 3866 3853
subst 3839 3841 3802 3854 3867
+ 1 1068
= 3834 3869
refl 3832
law 3871
subst 3870 79 80 526 3872
subst 3835 3836 3802 3868 3873
mulS 66 1
law 3875
subst 3831 3832 3802 3874 3876
intro 3877
gen 3878
mp 3805 3829 3879
gen 3880
gen 3881
mp 84 3799 3882
intro 3883
* 2036 5
= 3885 1
* 1 18
* 5 2036
= 3888 1
+ 995 61
+ 1113 1261
= 3891 1
+ 67 61
+ 132 1261
= 3894 2572
spec 63 1 526
spec 62 5 3896
refl 3893
law 3898
subst 3895 61 56 3897 3899
+ 1 1261
= 3891 3901
spec 62 17 3896
refl 3890
law 3904
subst 3902 995 67 3903 3905
subst 3892 3893 74 3900 3906
* 5 110
+ 1113 56
= 3908 3909
spec 71 1 526
spec 70 17 3911
spec 3910 5 3912
subst 3889 3890 74 3907 3913
* 2036 1
* 1 2036
= 3915 3916
spec 63 18 526
spec 3917 1 3918
subst 3886 3887 74 3914 3919
gen 3920
gen 3921
gen 3922
mp 78 3884 3923
intro 3924
* 17 3064
* 17 170
+ 66 3927
= 3926 3928
imp 69 3929
all 3930
* 5 2844
+ 56 3812
= 3932 3933
ind 69
* 17 1017
= 3936 1
= 66 1
+ 56 0
+ 66 0
= 3940 3856
refl 3939
law 3942
subst 3941 0 3812 3824 3943
= 1 3940
add0 56
law 3946
subst 3945 3939 56 3947 3943
subst 3938 3939 3933 3944 3948
= 3936 67
refl 3932
law 3951
subst 3950 2844 1 2849 3952
subst 3937 56 3933 3949 3953
mp 3934 3935 3954
* 109 3078
= 3956 1
* 17 9
s 18
* 109 3959
= 3960 1
+ 65 17
* 109 18
+ 3963 109
= 3964 1
+ 68 17
+ 1068 132
+ 3967 109
= 3968 1
+ 67 17
+ 66 3970
+ 132 109
+ 1068 3972
+ 1068 1
= 3973 3974
* 109 6
= 1 3976
mulS 17 1
law 3978
refl 3927
law 3980
subst 3977 3927 3970 3979 3981
refl 3971
law 3983
subst 3975 3970 3927 3982 3984
+ 3967 1
+ 1068 2572
= 3986 3987
* 124 109
+ 3989 5
+ 3990 1
+ 3989 8
= 3991 3992
all 3993
spec 23 66 526
spec 3994 67 3995
spec 3988 17 3996
subst 3969 3971 3928 3985 3997
= 3964 1558
refl 3962
law 4000
subst 3999 65 68 526 4001
subst 3965 3966 3928 3998 4002
mulS 17 8
law 4004
subst 3961 3962 3928 4003 4005
= 3956 283
addS 5 1
law 4008
refl 3926
law 4010
subst 4007 3064 9 4009 4011
subst 3957 3958 3928 4006 4012
intro 4013
gen 4014
mp 3931 3955 4015
gen 4016
gen 4017
mp 72 3925 4018
intro 4019
* 170 5
= 3801 4021
imp 62 4022
all 4023
= 3790 48
ind 62
= 3812 1
subst 2557 48 0 2555 2559
subst 4027 0 48 4028 3794
mp 4025 4026 4029
= 3845 1
= 3842 1
+ 61 5
* 6 17
= 1 4034
spec 59 1 526
spec 58 5 4036
refl 4021
law 4038
subst 4035 4021 4033 4037 4039
= 3842 42
refl 3840
law 4042
subst 4041 56 61 526 4043
subst 4032 4033 4021 4040 4044
subst 4031 3840 4021 4045 3848
intro 4046
gen 4047
mp 4024 4030 4048
gen 4049
mp 64 4020 4050
intro 4051
* 6 170
+ 3801 170
= 4053 4054
imp 58 4055
all 4056
* 170 0
+ 3790 0
= 4058 4059
ind 58
* 6 0
= 4062 1
+ 3812 0
= 1 4064
add0 3790
law 4066
refl 4059
law 4068
subst 4065 4059 3790 4067 4069
subst 2608 3790 4059 4070 3817
mul0 170
law 4072
subst 4063 0 4059 4071 4073
mp 4060 4061 4074
* 153 6
= 4076 1
+ 55 6
* 153 5
+ 4079 153
= 4080 1
+ 57 6
+ 66 5
+ 4083 153
= 4084 1
+ 57 5
s 4086
+ 4083 17
s 4088
= 4089 1
+ 3840 1
s 4091
+ 3842 5
s 4093
= 4094 1
+ 3840 170
+ 3842 6
= 4097 3066
refl 4096
law 4099
subst 4098 3840 3801 3851 4100
= 1 4097
addS 3840 1
law 4103
subst 4102 4096 4092 4104 4100
subst 4095 4096 4054 4101 4105
= 4089 170
+ 4083 1
+ 3856 5
= 4108 4109
+ 1068 5
+ 4111 1
+ 3974 5
= 4112 4113
all 4114
spec 29 56 526
spec 4115 1 4116
spec 4110 5 4117
refl 4087
law 4119
subst 4107 4086 4091 4118 4120
subst 4090 4092 4054 4106 4121
addS 57 5
law 4123
subst 4085 4087 4054 4122 4124
= 4080 3070
refl 4078
law 4127
subst 4126 55 57 526 4128
subst 4081 4082 4054 4125 4129
mulS 6 1
law 4131
subst 4077 4078 4054 4130 4132
intro 4133
gen 4134
mp 4057 4075 4135
gen 4136
mp 60 4052 4137
intro 4138
= 2677 1
+ 3790 1
+ 3812 5
= 4142 1
= 4142 13
refl 4141
law 4145
subst 4144 3790 0 3794 4146
subst 4143 2 1 3777 4147
mulS 1 0
law 4149
subst 4140 4141 1 4148 4150
gen 4151
mp 54 4139 4152
intro 4153
* 0 170
= 4155 0
imp 49 4156
all 4157
* 0 0
= 4159 0
ind 49
mul0 0
law 4162
mp 4160 4161 4163
* 0 6
= 4165 1
+ 48 0
+ 2556 0
= 4168 1
add0 48
law 4170
subst 4169 48 0 526 4171
mulS 0 1
law 4173
subst 4166 4167 0 4172 4174
intro 4175
gen 4176
mp 4158 4164 4177
mp 50 4154 4178
intro 4179
= 110 25
= 109 17
imp 4181 4182
= 125 8
= 124 5
imp 4184 4185
all 4186
spec 40 17 526
spec 4187 5 4188
spec 4183 1 4189
= 143 1
= 1523 1
spec 14 5 2839
subst 4192 13 8 4193 526
subst 4191 42 8 4194 1561
mp 36 4190 4195
intro 4196
gen 4197
gen 4198
gen 4199
mp 47 4180 4200
intro 4201
+ 17 170
= 4203 3064
imp 4204 37
imp 38 4205
all 4206
= 1017 2844
imp 4208 101
ind 38
subst 3767 2844 1 2849 526
subst 469 1017 1 4211 3085
intro 4212
mp 4209 4210 4213
= 3172 9
inj 25 8
law 4216
+ 109 6
= 4218 1
subst 4219 3064 9 4009 526
= 1 4218
addS 17 1
law 4222
refl 4203
law 4224
subst 4221 4203 3172 4223 4225
subst 3175 4203 9 4220 4226
mp 4215 4217 4227
mp 36 526 4228
intro 4229
intro 4230
gen 4231
mp 4207 4214 4232
gen 4233
gen 4234
mp 41 4202 4235
intro 4236
+ 109 18
= 4238 1
+ 2036 5
= 4240 1
+ 1990 1
+ 2136 1
+ 17 110
= 4243 4244
spec 3303 17 3304
spec 4245 1 4246
= 4240 13
spec 1559 5 1560
refl 19
law 4250
subst 4248 18 1990 4249 4251
subst 4241 4242 31 4247 4252
= 1 4240
+ 2036 1
+ 109 25
= 4255 4256
= 2070 3681
all 4258
spec 23 17 526
spec 4259 5 4260
spec 4257 1 4261
subst 4254 19 20 4262 4251
subst 4239 19 31 4253 4263
gen 4264
gen 4265
gen 4266
mp 35 4237 4267
intro 4268
+ 17 13
+ 143 17
= 1 4271
spec 4259 1 4260
spec 3302 5 4273
refl 26
law 4275
subst 4272 26 4270 4274 4276
= 4238 110
refl 20
law 4279
subst 4278 8 13 2026 4280
subst 4239 4270 26 4277 4281
subst 4241 20 26 4282 4262
gen 4283
gen 4284
gen 4285
mp 30 4269 4286
intro 4287
+ 18 170
+ 17 3064
= 4289 4290
imp 21 4291
all 4292
+ 8 0
+ 5 2844
= 4294 4295
ind 21
+ 18 0
= 4298 1
= 18 25
= 1 1017
refl 2844
law 4302
subst 4301 2844 1 2849 4303
refl 8
law 4305
subst 4300 1 2844 4304 4306
add0 8
law 4308
subst 4299 8 4295 4307 4309
mp 4296 4297 4310
+ 2036 6
= 4312 1
s 19
s 4240
= 4315 1
s 20
s 4238
= 4318 1
+ 17 9
+ 109 3959
= 4321 110
= 1 3078
subst 4323 3064 9 4009 3141
refl 4320
law 4325
subst 4322 9 3064 4324 4326
= 1 4321
addS 17 8
law 4329
subst 4328 4320 4317 4330 4326
subst 4319 4320 4290 4327 4331
= 4315 170
refl 4314
law 4334
subst 4333 19 20 526 4335
subst 4316 4317 4290 4332 4336
addS 18 1
law 4338
subst 4313 4314 4290 4337 4339
intro 4340
gen 4341
mp 4293 4311 4342
gen 4343
gen 4344
mp 24 4288 4345
intro 4346
+ 170 5
= 3064 4348
imp 14 4349
all 4350
= 2844 2
ind 14
= 1 2071
refl 2
law 4355
subst 4354 2 1 3777 4356
subst 3765 1 2 4357 2849
mp 4352 4353 4358
= 3959 1
s 13
+ 6 17
= 1 4362
spec 11 1 526
spec 10 5 4364
refl 4348
law 4366
subst 4363 4348 4361 4365 4367
= 3959 170
refl 9
law 4370
subst 4369 8 13 526 4371
subst 4360 4361 4348 4368 4372
subst 3079 9 4348 4373 4009
intro 4374
gen 4375
mp 4351 4359 4376
gen 4377
mp 16 4347 4378
intro 4379
+ 6 170
s 3064
= 4381 4382
imp 10 4383
all 4384
+ 170 0
= 4386 2845
ind 10
+ 6 0
= 4389 1
subst 3030 1 2844 4304 3053
add0 170
law 4392
subst 4390 170 2845 4391 4393
mp 4387 4388 4394
+ 153 6
= 4396 1
s 7
s 3080
= 4399 1
s 9
s 3959
= 4402 170
refl 4401
law 4404
subst 4403 9 3064 4324 4405
= 4399 170
refl 4398
law 4408
subst 4407 7 9 526 4409
subst 4400 4401 4382 4406 4410
addS 6 1
law 4412
subst 4397 4398 4382 4411 4413
intro 4414
gen 4415
mp 4385 4395 4416
gen 4417
mp 12 4380 4418
intro 4419
+ 0 170
= 4421 170
imp 3 4422
all 4423
+ 0 0
= 4425 0
ind 3
add0 0
law 4428
mp 4426 4427 4429
+ 0 6
= 4431 1
s 2
s 2071
= 4434 170
refl 4433
law 4436
subst 4435 2 1 526 4437
addS 0 1
law 4439
subst 4432 4433 170 4438 4440
intro 4441
gen 4442
mp 4424 4430 4443
mp 4 4420 4444"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (n3 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (n3 = n4))))))))) :=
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
