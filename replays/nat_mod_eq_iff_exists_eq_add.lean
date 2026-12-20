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
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
v n4
* 10 3
+ 9 11
* 10 1
+ 0 13
= 12 14
imp 15 5
all 16
imp 17 5
imp 18 5
all 19
imp 20 5
* 9 1
+ 0 22
= 3 23
imp 24 5
all 25
imp 26 5
imp 21 27
imp 27 21
imp 29 5
imp 28 30
imp 31 5
imp 8 32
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
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 8 0
imp 188 76
all 189
imp 190 76
imp 191 158
all 192
* 99 1
= 194 17
imp 195 76
all 196
imp 197 76
= 194 18
imp 199 76
all 200
imp 201 76
= 194 5
imp 203 76
all 204
imp 205 76
imp 202 206
imp 198 207
all 208
all 209
all 210
imp 202 198
imp 206 212
all 213
all 214
all 215
+ 17 122
+ 0 194
= 217 218
imp 219 76
all 220
imp 221 76
imp 222 76
all 223
imp 224 76
= 63 5
imp 226 76
all 227
imp 228 76
imp 225 229
all 230
all 231
+ 17 114
v n5
* 234 5
+ 233 235
+ 17 99
* 234 1
+ 237 238
= 236 239
imp 240 76
all 241
imp 242 76
imp 243 76
all 244
imp 245 76
+ 114 235
+ 99 238
= 247 248
imp 249 76
all 250
imp 251 76
imp 252 76
all 253
imp 254 76
imp 246 255
all 256
all 257
all 258
all 259
* 114 5
+ 99 261
* 114 1
+ 17 263
= 262 264
imp 265 76
all 266
imp 267 76
imp 268 76
all 269
imp 270 76
+ 17 261
+ 99 263
= 272 273
imp 274 76
all 275
imp 276 76
imp 277 76
all 278
imp 279 76
imp 271 280
all 281
all 282
all 283
imp 255 246
all 285
all 286
all 287
all 288
imp 229 225
all 290
all 291
+ 99 17
+ 293 263
= 262 294
imp 295 76
all 296
imp 297 76
imp 298 76
all 299
imp 300 76
imp 301 206
imp 206 301
imp 303 76
imp 302 304
imp 305 76
all 306
all 307
all 308
+ 17 194
= 5 310
imp 311 76
all 312
imp 313 76
imp 314 271
imp 271 314
hyp
= 17 273
imp 318 76
all 319
imp 320 76
= 263 5
imp 322 76
all 323
+ 114 17
+ 325 238
= 247 326
imp 327 76
all 328
imp 329 76
imp 330 76
all 331
imp 332 76
imp 324 76
imp 333 334
imp 334 333
imp 336 76
imp 335 337
v n6
* 339 5
+ 234 340
+ 234 17
* 339 1
+ 342 343
= 341 344
imp 345 76
all 346
imp 347 76
imp 348 76
all 349
imp 350 76
= 238 5
imp 352 76
all 353
imp 354 76
imp 351 355
imp 355 351
imp 357 76
imp 356 358
imp 359 76
v n7
* 361 5
+ 99 362
* 361 1
+ 293 364
= 363 365
imp 366 76
all 367
imp 368 76
imp 369 76
all 370
imp 371 76
= 343 5
imp 373 76
all 374
imp 375 76
imp 372 376
imp 376 372
imp 378 76
imp 377 379
imp 380 76
all 381
spec 308 99 317
spec 382 17 383
spec 360 1 384
mp 335 317 317
intro 386
intro 387
mp 338 385 388
intro 389
dne 390
+ 17 343
= 341 392
imp 393 76
all 394
imp 395 76
imp 396 76
all 397
imp 398 76
= 1 133
refl 25
law 401
subst 400 25 5 317 402
subst 399 5 25 403 317
mp 333 391 404
+ 114 238
= 99 406
imp 407 76
all 408
imp 409 76
spec 408 1 317
= 99 1
= 325 115
= 1 235
refl 263
law 415
subst 414 263 5 317 416
refl 133
law 418
subst 413 5 263 417 419
= 1 325
subst 421 133 17 317 419
subst 412 133 273 420 422
mp 318 411 423
intro 424
mp 410 317 425
intro 426
gen 427
mp 324 405 428
intro 429
dne 430
mp 321 317 431
intro 432
gen 433
mp 94 317 434
intro 435
dne 436
intro 437
mp 316 317 438
= 1 17
refl 5
law 441
subst 440 5 310 317 442
= 263 261
imp 444 76
all 445
imp 446 76
* 234 17
+ 114 448
+ 449 238
= 247 450
imp 451 76
all 452
imp 453 76
imp 454 76
all 455
imp 456 76
imp 457 447
imp 447 457
imp 459 76
imp 458 460
spec 360 194 384
mp 459 317 317
intro 463
intro 464
mp 461 462 465
intro 466
dne 467
= 194 194
spec 445 1 317
refl 194
law 471
mp 469 470 472
intro 473
mp 447 468 474
subst 399 310 5 443 475
mp 255 317 476
intro 477
gen 478
mp 313 317 479
intro 480
dne 481
intro 482
mp 315 439 483
intro 484
intro 485
gen 486
gen 487
gen 488
intro 489
+ 0 263
= 272 491
imp 492 76
all 493
imp 494 76
imp 495 76
all 496
imp 497 76
+ 17 235
+ 0 238
= 499 500
imp 501 76
all 502
imp 503 76
imp 504 76
all 505
imp 506 76
imp 507 334
spec 231 17 317
spec 508 1 509
+ 293 261
+ 99 0
+ 512 263
= 511 513
imp 514 76
all 515
imp 516 76
imp 517 76
all 518
imp 519 76
+ 237 235
+ 17 0
+ 522 238
= 521 523
imp 524 76
all 525
imp 526 76
imp 527 76
all 528
imp 529 76
+ 99 235
= 531 500
imp 532 76
all 533
imp 534 76
imp 535 76
all 536
imp 537 76
imp 530 538
+ 233 340
+ 237 343
= 540 541
imp 542 76
all 543
imp 544 76
imp 545 76
all 546
imp 547 76
+ 114 340
+ 99 343
= 549 550
imp 551 76
all 552
imp 553 76
imp 554 76
all 555
imp 556 76
imp 548 557
all 558
+ 233 362
+ 237 364
= 560 561
imp 562 76
all 563
imp 564 76
imp 565 76
all 566
imp 567 76
+ 114 362
+ 99 364
= 569 570
imp 571 76
all 572
imp 573 76
imp 574 76
all 575
imp 576 76
imp 568 577
all 578
all 579
spec 259 17 317
spec 580 1 581
spec 559 0 582
spec 539 5 583
+ 114 99
+ 585 235
+ 17 238
= 586 587
imp 588 76
all 589
imp 590 76
imp 591 76
all 592
imp 593 76
+ 5 0
= 1 522
add0 5
law 597
refl 595
law 599
subst 596 595 5 598 600
= 499 406
imp 602 76
all 603
imp 604 76
imp 605 76
all 606
imp 607 76
refl 8
law 609
= 247 587
imp 611 76
all 612
imp 613 76
imp 614 76
all 615
imp 616 76
imp 617 608
+ 99 340
= 619 392
imp 620 76
all 621
imp 622 76
imp 623 76
all 624
imp 625 76
+ 17 340
= 627 550
imp 628 76
all 629
imp 630 76
imp 631 76
all 632
imp 633 76
imp 626 634
all 635
spec 283 17 317
spec 636 5 637
spec 618 8 638
mp 301 639 317
subst 608 8 8 610 640
subst 594 5 595 601 641
mp 520 584 642
mp 498 510 643
intro 644
mp 302 317 645
= 511 273
imp 647 76
all 648
imp 649 76
imp 650 76
all 651
imp 652 76
+ 585 238
= 499 654
imp 655 76
all 656
imp 657 76
imp 658 76
all 659
imp 660 76
imp 594 661
spec 636 8 637
spec 662 5 663
+ 114 0
+ 665 238
= 499 666
imp 667 76
all 668
imp 669 76
imp 670 76
all 671
imp 672 76
imp 538 530
imp 557 548
all 675
imp 577 568
all 677
all 678
spec 288 17 317
spec 679 1 680
spec 676 0 681
spec 674 5 682
imp 334 507
spec 291 17 317
spec 684 1 685
mp 206 686 317
mp 498 683 687
subst 673 8 8 610 688
subst 594 595 5 598 689
mp 653 664 690
intro 691
mp 303 646 692
intro 693
gen 694
gen 695
gen 696
mp 309 490 697
intro 698
= 262 491
imp 700 76
all 701
imp 702 76
imp 703 76
all 704
imp 705 76
* 99 0
+ 17 707
= 708 218
imp 709 76
all 710
imp 711 76
spec 704 0 317
* 17 0
+ 5 714
+ 0 63
= 715 716
spec 710 1 317
= 708 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 723
= 723 1
+ 0 722
spec 3 722 317
= 723 2
* 1 99
= 194 729
spec 59 17 317
spec 730 1 731
refl 716
law 733
subst 728 63 722 732 734
subst 725 726 722 727 735
subst 724 716 722 736 734
subst 721 722 716 737 732
= 1 122
refl 63
law 740
subst 739 63 5 317 741
subst 720 63 716 738 742
= 708 25
mul0 17
law 745
refl 715
law 747
subst 744 714 0 746 748
subst 719 595 5 598 749
subst 719 5 716 743 750
mp 717 718 751
intro 752
mp 712 713 753
intro 754
mp 706 317 755
intro 756
gen 757
mp 228 317 758
intro 759
dne 760
intro 761
gen 762
gen 763
mp 292 699 764
intro 765
+ 99 234
+ 767 340
+ 99 114
+ 769 343
= 768 770
imp 771 76
all 772
imp 773 76
imp 774 76
all 775
imp 776 76
+ 114 339
+ 778 362
+ 114 234
+ 780 364
= 779 781
imp 782 76
all 783
imp 784 76
imp 785 76
all 786
imp 787 76
* 339 17
+ 767 789
= 790 770
imp 791 76
all 792
imp 793 76
spec 786 5 317
spec 792 1 317
= 790 1
+ 17 247
+ 234 789
+ 99 799
= 800 1
+ 17 248
+ 99 549
= 803 1
* 1 234
+ 805 237
+ 769 340
= 1 807
= 807 1
+ 237 805
* 5 339
+ 769 811
= 812 1
+ 805 99
+ 17 814
+ 811 1
+ 99 816
+ 811 100
= 817 818
+ 114 8
+ 5 115
= 820 821
all 822
spec 34 17 317
spec 823 805 824
spec 819 99 825
+ 99 805
+ 17 827
+ 114 811
+ 99 829
= 830 100
+ 1 114
= 115 832
spec 15 99 317
spec 833 805 834
refl 828
law 836
subst 831 827 814 835 837
+ 769 1
+ 99 115
= 839 840
+ 114 5
+ 842 1
= 843 820
all 844
spec 23 17 317
spec 845 99 846
spec 841 805 847
subst 813 828 815 838 848
subst 813 815 806 826 849
= 807 839
* 1 339
= 343 852
spec 59 234 317
spec 853 1 854
refl 239
law 856
subst 851 238 805 855 857
subst 809 810 806 850 858
subst 808 239 806 859 857
= 803 100
= 549 1
= 549 115
refl 248
law 864
subst 863 238 805 855 865
subst 862 827 814 835 866
refl 802
law 868
subst 861 248 814 867 869
subst 804 815 806 826 870
subst 804 806 239 860 871
= 800 100
refl 798
law 874
subst 873 247 248 317 875
subst 801 802 239 872 876
* 5 234
+ 878 233
= 1 800
+ 878 114
+ 17 881
* 17 339
+ 883 1
+ 99 884
+ 883 100
= 885 886
spec 823 878 824
spec 887 114 888
= 799 1
+ 114 878
+ 234 1
+ 1 234
= 892 893
spec 15 114 317
spec 894 878 895
= 799 892
spec 853 5 854
refl 247
law 899
subst 897 235 878 898 900
subst 890 891 881 896 901
subst 873 247 881 902 875
subst 801 882 879 889 903
subst 880 798 879 904 875
+ 233 878
+ 767 883
= 907 1
+ 17 891
+ 234 883
+ 99 910
= 911 100
refl 909
law 913
subst 912 891 881 896 914
+ 767 1
+ 99 892
= 916 917
spec 845 114 846
spec 918 878 919
subst 908 909 882 915 920
subst 908 882 879 889 921
= 790 916
refl 236
law 924
subst 923 235 878 898 925
subst 797 906 879 922 926
subst 797 879 798 905 927
subst 797 798 239 877 928
mp 240 796 929
intro 930
mp 794 795 931
intro 932
mp 788 317 933
intro 934
gen 935
mp 251 317 936
intro 937
dne 938
mp 777 317 939
intro 940
gen 941
mp 254 317 942
intro 943
dne 944
intro 945
gen 946
gen 947
gen 948
gen 949
mp 289 766 950
intro 951
= 531 406
imp 953 76
all 954
imp 955 76
imp 956 76
all 957
imp 958 76
+ 234 343
= 549 960
imp 961 76
all 962
imp 963 76
imp 964 76
all 965
imp 966 76
spec 965 1 317
= 264 262
spec 954 5 317
= 1 449
refl 262
law 972
subst 971 262 264 317 973
mp 969 970 974
intro 975
mp 956 968 976
intro 977
mp 967 317 978
intro 979
gen 980
mp 267 317 981
intro 982
dne 983
mp 959 317 984
intro 985
gen 986
mp 270 317 987
intro 988
dne 989
intro 990
gen 991
gen 992
gen 993
mp 284 952 994
intro 995
+ 114 343
= 341 997
imp 998 76
all 999
imp 1000 76
imp 1001 76
all 1002
imp 1003 76
+ 339 362
+ 234 364
= 1005 1006
imp 1007 76
all 1008
imp 1009 76
imp 1010 76
all 1011
imp 1012 76
= 799 997
imp 1014 76
all 1015
imp 1016 76
spec 1011 5 317
spec 1015 1 317
= 798 802
+ 1 799
+ 1 549
= 1021 1022
= 799 549
imp 1023 1024
* 361 99
+ 339 1026
+ 1 1027
= 1028 13
= 1027 5
imp 1029 1030
all 1031
spec 46 247 317
spec 1032 248 1033
spec 1025 17 1034
= 1 803
subst 1036 802 806 871 869
subst 809 806 802 1037 859
subst 797 239 802 1038 317
= 1 790
subst 1040 236 879 927 925
subst 801 879 236 1041 904
subst 801 236 802 1039 1042
mp 1020 1035 1043
mp 249 1019 1044
intro 1045
mp 1017 1018 1046
intro 1047
mp 1013 317 1048
intro 1049
gen 1050
mp 242 317 1051
intro 1052
dne 1053
mp 1004 317 1054
intro 1055
gen 1056
mp 245 317 1057
intro 1058
dne 1059
intro 1060
gen 1061
gen 1062
gen 1063
gen 1064
mp 260 996 1065
intro 1066
= 263 99
imp 1068 76
all 1069
imp 1070 76
+ 99 120
= 263 1072
imp 1073 76
all 1074
imp 1075 76
= 263 120
imp 1077 76
all 1078
imp 1079 76
= 238 842
imp 1081 76
all 1082
imp 1083 76
= 238 114
imp 1085 76
all 1086
imp 1087 76
imp 1084 1088
imp 355 1089
= 343 18
imp 1091 76
all 1092
imp 1093 76
= 343 17
imp 1095 76
all 1096
imp 1097 76
imp 1094 1098
imp 376 1099
all 1100
spec 215 99 317
spec 1101 17 1102
spec 1090 122 1103
= 122 122
spec 1078 5 317
refl 122
law 1107
mp 1105 1106 1108
intro 1109
mp 1080 1104 1110
= 194 217
spec 1074 1 317
= 261 1
= 1 1072
refl 217
law 1116
subst 1115 217 218 317 1117
+ 0 261
= 1 1119
= 1119 1
+ 0 729
spec 3 729 317
= 1119 2
* 1 114
= 263 1125
spec 59 99 317
spec 1126 1 1127
refl 218
law 1129
subst 1124 194 729 1128 1130
subst 1121 1122 729 1123 1131
subst 1120 218 729 1132 1130
subst 1114 729 218 1133 1128
subst 1114 218 217 1118 1134
mp 1112 1113 1135
intro 1136
mp 1076 1111 1137
mp 1071 317 1138
intro 1139
gen 1140
mp 221 317 1141
intro 1142
dne 1143
mp 198 317 1144
intro 1145
gen 1146
mp 224 317 1147
intro 1148
dne 1149
intro 1150
gen 1151
gen 1152
mp 232 1067 1153
intro 1154
+ 5 17
= 194 1156
imp 1157 76
all 1158
imp 1159 76
= 263 17
imp 1161 76
all 1162
imp 1163 76
= 263 18
imp 1165 76
all 1166
imp 1167 76
imp 1168 334
imp 1164 1169
= 238 17
imp 1171 76
all 1172
imp 1173 76
= 238 18
imp 1175 76
all 1176
imp 1177 76
imp 1178 355
imp 1174 1179
all 1180
spec 210 17 317
spec 1181 1 1182
spec 1170 5 1183
mp 206 1184 317
= 25 42
spec 15 5 317
spec 1186 1 1187
subst 334 8 13 1188 317
mp 1160 1185 1189
intro 1190
intro 1191
gen 1192
gen 1193
gen 1194
mp 216 1155 1195
intro 1196
= 263 293
imp 1198 76
all 1199
= 238 99
imp 1201 76
all 1202
imp 1203 76
+ 585 1
= 1205 114
imp 1206 76
all 1207
imp 1208 76
= 17 0
= 1 99
refl 17
law 1212
subst 1211 17 0 317 1213
spec 79 114 317
subst 376 0 17 1214 1215
intro 1216
= 100 0
imp 1218 76
all 1219
imp 1220 76
spec 192 17 317
+ 0 114
= 839 1223
imp 1224 76
all 1225
imp 1226 76
+ 0 5
= 843 1228
imp 1229 76
all 1230
imp 1231 76
= 115 0
imp 1233 76
all 1234
imp 1235 76
imp 1232 1236
+ 234 5
+ 1238 1
= 1239 18
imp 1240 76
all 1241
imp 1242 76
= 892 17
imp 1244 76
all 1245
imp 1246 76
imp 1243 1247
all 1248
spec 141 17 317
spec 1249 0 1250
spec 1237 99 1251
= 1205 1223
imp 1253 76
all 1254
imp 1255 76
= 839 585
imp 1257 76
all 1258
imp 1259 76
+ 780 1
+ 234 114
= 1261 1262
imp 1263 76
all 1264
imp 1265 76
+ 1262 1
= 1267 5
imp 1268 76
all 1269
imp 1270 76
= 1261 5
imp 1272 76
all 1273
imp 1274 76
imp 1271 1275
imp 1266 1276
+ 0 99
+ 234 339
+ 1279 1
= 1280 17
imp 1281 76
all 1282
imp 1283 76
= 1280 5
imp 1285 76
all 1286
imp 1287 76
imp 95 1288
imp 1284 1289
all 1290
spec 112 237 317
spec 1291 293 1292
spec 1277 1278 1293
= 237 293
= 769 1
imp 1296 1275
spec 97 237 317
spec 1297 293 1298
= 1 585
spec 833 17 834
refl 293
law 1302
subst 1300 293 237 1301 1303
mp 1295 1299 1304
mp 1260 1294 1305
= 115 1223
imp 1307 76
all 1308
imp 1309 76
= 1267 234
imp 1311 76
all 1312
imp 1313 76
= 892 5
imp 1315 76
all 1316
imp 1317 76
imp 1318 1271
imp 1314 1319
+ 339 234
+ 1321 1
= 1322 17
imp 1323 76
all 1324
imp 1325 76
= 1322 5
imp 1327 76
all 1328
imp 1329 76
imp 95 1330
imp 1326 1331
all 1332
spec 112 293 317
spec 1333 99 1334
spec 1320 1278 1335
mp 1209 1336 317
= 99 1278
= 114 1
imp 1339 1318
spec 97 99 317
spec 1340 1278 1341
= 1 1223
spec 3 99 317
refl 1278
law 1345
subst 1343 1278 99 1344 1346
mp 1338 1342 1347
mp 1310 1337 1348
mp 1256 1306 1349
mp 1227 1252 1350
mp 1221 1222 1351
mp 1210 1217 1352
intro 1353
+ 235 1
= 1355 114
imp 1356 76
all 1357
imp 1358 76
= 1205 235
imp 1360 76
all 1361
imp 1362 76
= 1267 789
imp 1364 76
all 1365
imp 1366 76
+ 789 1
= 1368 5
imp 1369 76
all 1370
imp 1371 76
imp 1372 1271
imp 1367 1373
spec 1333 263 1334
spec 1374 99 1375
= 293 263
= 585 1
imp 1378 1271
spec 97 293 317
spec 1379 263 1380
subst 414 263 293 317 416
mp 1377 1381 1382
mp 1363 1376 1383
+ 448 1
= 1385 114
imp 1386 76
all 1387
imp 1388 76
= 1355 448
imp 1390 76
all 1391
imp 1392 76
* 339 99
= 1368 1394
imp 1395 76
all 1396
imp 1397 76
+ 1394 1
= 1399 5
imp 1400 76
all 1401
imp 1402 76
imp 1403 1372
imp 1398 1404
+ 1026 1
= 1406 17
imp 1407 76
all 1408
imp 1409 76
= 1406 5
imp 1411 76
all 1412
imp 1413 76
imp 95 1414
imp 1410 1415
all 1416
spec 112 263 317
spec 1417 261 1418
spec 1405 99 1419
= 892 234
imp 1421 76
all 1422
imp 1423 76
+ 339 1
= 1425 339
imp 1426 76
all 1427
imp 1428 76
= 1368 340
imp 1430 76
all 1431
imp 1432 76
imp 95 1433
imp 1429 1434
+ 361 1
= 1436 361
imp 1437 76
all 1438
imp 1439 76
* 361 17
+ 1441 1
= 1442 362
imp 1443 76
all 1444
imp 1445 76
imp 95 1446
imp 1440 1447
all 1448
v n8
+ 1450 1
= 1451 99
imp 1452 76
all 1453
imp 1454 76
* 1450 17
+ 1456 1
= 1457 122
imp 1458 76
all 1459
imp 1460 76
imp 95 1461
imp 1455 1462
all 1463
all 1464
spec 131 114 317
spec 1465 114 1466
spec 1449 1 1467
spec 1435 5 1468
spec 84 114 317
mp 1424 1469 1470
imp 108 76
= 8 99
imp 1473 76
all 1474
imp 1475 76
imp 1472 1476
spec 173 5 317
spec 1477 1 1478
mp 167 1479 317
mp 171 1471 1480
mp 1393 1420 1481
= 261 99
= 448 1
imp 1484 1403
spec 97 261 317
spec 1485 99 1486
mp 1483 1487 317
mp 1389 1482 1488
mp 1359 1384 1489
mp 1209 1354 1490
mp 1204 317 1491
intro 1492
= 343 114
imp 1494 76
all 1495
imp 1496 76
spec 1495 1 317
= 406 585
+ 1 340
= 1500 832
= 340 114
imp 1501 1502
+ 1 1441
= 1504 13
= 1441 5
imp 1505 1506
all 1507
spec 46 238 317
spec 1508 99 1509
spec 1503 114 1510
= 341 1
+ 448 238
+ 1394 340
= 1514 1
* 234 25
* 339 133
= 1517 1
= 1517 343
refl 1516
law 1520
subst 1519 25 5 317 1521
subst 1518 235 585 317 1522
= 1 1517
* 339 100
+ 1394 343
= 1525 1526
* 361 8
+ 362 364
= 1528 1529
all 1530
spec 67 234 317
spec 1531 17 1532
spec 1527 1 1533
subst 1524 1516 1513 1534 1521
subst 1515 1516 585 1523 1535
= 341 1500
= 1 1394
refl 448
law 1539
subst 1538 448 114 317 1540
refl 406
law 1542
subst 1537 114 448 1541 1543
subst 1512 1513 585 1536 1544
mp 1499 1511 1545
mp 1201 1498 1546
intro 1547
mp 1497 317 1548
intro 1549
gen 1550
mp 94 317 1551
intro 1552
dne 1553
mp 1204 317 1554
intro 1555
mp 167 1493 1556
intro 1557
dne 1558
mp 1204 317 1559
intro 1560
gen 1561
mp 1200 317 1562
intro 1563
dne 1564
mp 1164 317 1565
intro 1566
gen 1567
mp 197 317 1568
intro 1569
dne 1570
intro 1571
intro 1572
gen 1573
gen 1574
gen 1575
mp 211 1197 1576
intro 1577
spec 186 1 317
spec 185 0 1579
mp 191 1580 317
spec 89 1 317
mp 89 1581 1582
intro 1583
gen 1584
mp 193 1578 1585
intro 1586
= 144 17
imp 1588 76
all 1589
imp 1590 76
spec 156 5 317
s 99
+ 1593 1
= 1594 17
imp 1595 76
all 1596
imp 1597 76
= 1594 5
imp 1599 76
all 1600
imp 1601 76
imp 95 1602
imp 1598 1603
s 114
+ 1605 1
= 1606 17
imp 1607 76
all 1608
imp 1609 76
= 1606 5
imp 1611 76
all 1612
imp 1613 76
imp 95 1614
imp 1610 1615
all 1616
spec 112 6 317
spec 1617 1 1618
spec 1604 5 1619
imp 720 76
imp 1621 1602
imp 108 1622
spec 182 5 317
spec 1623 1 1624
mp 95 1625 317
mp 175 1626 317
mp 179 1620 1627
mp 171 1628 317
mp 1591 1592 1629
intro 1630
dne 1631
intro 1632
intro 1633
gen 1634
gen 1635
mp 187 1587 1636
intro 1637
spec 165 1 317
mp 159 1639 317
= 1606 99
imp 1641 76
all 1642
imp 1643 76
spec 1642 1 317
+ 1605 5
= 1646 1
subst 1211 17 133 422 1213
= 1646 115
subst 440 5 160 317 442
s 0
+ 1 99
+ 1651 1652
+ 99 160
+ 114 6
= 1 1655
= 1655 1
+ 1651 1
+ 99 1658
+ 1651 5
+ 114 1660
= 1661 1
+ 1651 100
+ 1651 842
= 1664 1658
spec 833 1 834
refl 1663
law 1667
subst 1665 100 1652 1666 1668
+ 114 1658
+ 1651 115
= 1670 1671
+ 234 8
+ 5 892
= 1673 1674
all 1675
spec 34 99 317
spec 1676 1651 1677
spec 1672 1 1678
subst 1662 1663 1653 1669 1679
= 1655 115
= 6 1
+ 1 1651
spec 15 1 317
spec 14 1651 1684
+ 5 1651
= 1 1686
= 1686 1
+ 1 0
s 1689
s 595
= 1691 160
add0 1
law 1693
refl 1690
law 1695
subst 1692 1689 1 1694 1696
addS 1 0
law 1698
subst 1688 1690 160 1697 1699
refl 1683
law 1701
subst 1687 1683 160 1700 1702
subst 1682 1683 1658 1685 1703
refl 1654
law 1705
subst 1681 160 1658 1704 1706
subst 1657 1659 1653 1680 1707
subst 1656 1654 1653 1708 1706
+ 1651 99
+ 1710 1
+ 1651 114
+ 1712 5
= 1713 1
+ 1712 1
= 1715 1671
+ 1660 1
+ 1651 8
= 1717 1718
all 1719
spec 23 1651 317
spec 1720 99 1721
spec 1716 1 1722
subst 1714 1663 1653 1669 1723
= 1646 13
= 1605 1
+ 99 1651
spec 833 1651 834
+ 114 1651
= 1 1729
= 1729 1
s 512
s 665
= 1733 160
add0 99
law 1735
refl 1732
law 1737
subst 1734 512 99 1736 1738
addS 99 0
law 1740
subst 1731 1732 1593 1739 1741
refl 1727
law 1743
subst 1730 1727 1593 1742 1744
subst 1726 1727 1710 1728 1745
refl 1594
law 1747
subst 1725 1593 1710 1746 1748
subst 1647 1711 1653 1724 1749
subst 1647 1653 1654 1709 1750
subst 1649 160 5 1650 1751
subst 1647 133 17 1648 1752
mp 1595 1645 1753
intro 1754
mp 1644 317 1755
intro 1756
gen 1757
mp 163 1640 1758
intro 1759
dne 1760
mp 1598 317 1761
intro 1762
= 99 100
= 1 5
refl 1
law 1766
subst 1765 1 0 317 1767
= 1 512
add0 17
law 1770
refl 522
law 1772
subst 1769 522 17 1771 1773
subst 1764 0 1 1768 1774
subst 412 25 5 317 1775
mp 37 317 1776
intro 1777
dne 1778
mp 1598 317 1779
intro 1780
mp 159 1763 1781
intro 1782
dne 1783
mp 1598 317 1784
intro 1785
gen 1786
mp 94 317 1787
intro 1788
dne 1789
intro 1790
intro 1791
gen 1792
gen 1793
mp 183 1638 1794
intro 1795
imp 179 76
= 8 143
imp 1798 76
all 1799
imp 1800 76
imp 1797 1801
all 1802
imp 173 1803
all 1804
imp 89 76
imp 1806 191
all 1807
ind 173
mp 89 317 1582
intro 1810
dne 1811
intro 1812
gen 1813
mp 1808 1809 1814
= 25 1593
imp 1816 76
all 1817
imp 1818 76
= 8 1605
imp 1820 76
all 1821
imp 1822 76
spec 150 1 317
spec 149 17 1824
= 115 5
imp 1826 76
all 1827
imp 1828 76
imp 1829 76
= 8 114
imp 1831 76
all 1832
imp 1833 76
imp 1830 1834
spec 1835 1 317
= 1606 6
imp 1837 76
all 1838
imp 1839 76
imp 1829 1840
spec 150 17 317
spec 1841 1 1842
mp 108 1843 317
subst 1614 160 5 1650 1844
mp 1598 317 1845
intro 1846
mp 1472 1836 1847
mp 1476 1825 1848
subst 1823 160 5 1650 1849
mp 1819 317 1850
intro 1851
gen 1852
mp 163 1640 1853
intro 1854
dne 1855
mp 1801 317 1856
intro 1857
= 8 1593
imp 1859 76
all 1860
imp 1861 76
spec 89 6 317
subst 1862 0 1 1768 1863
mp 1801 317 1864
intro 1865
mp 159 1858 1866
intro 1867
dne 1868
intro 1869
gen 1870
intro 1871
gen 1872
mp 1805 1815 1873
mp 174 1796 1874
intro 1875
= 160 0
imp 1877 76
= 6 160
imp 1879 76
all 1880
imp 1881 76
imp 1878 1882
imp 165 1883
all 1884
= 0 0
imp 1886 76
= 0 160
imp 1888 76
all 1889
imp 1890 76
imp 1887 1891
ind 165
refl 0
law 1894
mp 1886 317 1895
intro 1896
dne 1897
intro 1898
mp 1892 1893 1899
= 160 160
spec 1880 1 317
refl 160
law 1903
mp 1901 1902 1904
intro 1905
intro 1906
intro 1907
gen 1908
mp 1885 1900 1909
mp 166 1876 1910
intro 1911
nz 1
law 1913
+ 5 160
= 1915 595
+ 1 6
= 1917 1689
= 6 0
imp 1918 1919
+ 1 143
= 1921 13
= 143 5
imp 1922 1923
all 1924
spec 46 160 317
spec 1925 0 1926
spec 1920 5 1927
+ 17 6
= 1929 1
+ 143 5
= 1931 1
subst 1932 5 595 601 317
+ 1651 13
= 1 1931
+ 1651 17
+ 1936 5
= 1937 1
+ 1651 18
= 1939 1658
refl 1718
law 1941
subst 1940 8 13 1188 1942
+ 1936 1
+ 1651 25
= 1944 1945
spec 1720 5 1721
spec 1946 1 1947
subst 1938 1718 1934 1943 1948
= 1931 13
= 143 1
spec 1186 1651 1187
+ 17 1651
= 1 1953
= 1953 1
s 522
= 1956 160
refl 1691
law 1958
subst 1957 595 5 598 1959
addS 5 0
law 1961
subst 1955 1691 6 1960 1962
refl 1686
law 1964
subst 1954 1686 6 1963 1965
subst 1951 1686 1660 1952 1966
refl 7
law 1968
subst 1950 6 1660 1967 1969
subst 1932 1717 1934 1949 1970
subst 1935 7 1934 1971 1969
+ 5 1658
+ 17 1660
= 1974 1
+ 17 1658
= 1976 1945
+ 99 8
+ 5 100
= 1978 1979
all 1980
spec 34 5 317
spec 1981 1651 1982
spec 1977 1 1983
subst 1975 1718 1934 1943 1984
= 1929 25
refl 1915
law 1987
subst 1986 160 1658 1704 1988
subst 1930 1973 1934 1985 1989
subst 1930 1934 7 1972 1990
subst 1930 7 595 1933 1991
mp 1916 1928 1992
mp 1877 1914 1993
mp 76 317 1994
intro 1995
gen 1996
mp 154 317 1997
intro 1998
dne 1999
intro 2000
gen 2001
mp 157 1912 2002
intro 2003
= 1594 143
imp 2005 76
all 2006
imp 2007 76
spec 2006 1 317
+ 1593 5
= 2010 160
subst 440 5 25 403 442
= 2010 1
+ 1651 42
s 25
s 133
= 1 2016
= 2016 1
+ 42 1651
+ 5 99
+ 2020 1651
= 2021 1
+ 1 1936
= 1973 1718
spec 34 1 317
spec 33 1651 2025
spec 2024 17 2026
+ 1 1953
+ 5 1727
= 2029 8
= 100 1652
spec 15 17 317
spec 2031 1651 2032
refl 2028
law 2034
subst 2030 1953 1936 2033 2035
+ 2020 1
= 2037 1979
spec 23 1 317
spec 22 17 2039
spec 2038 1651 2040
subst 2022 2028 2023 2036 2041
subst 2022 2023 2014 2027 2042
s 42
= 1 2021
+ 42 0
s 2046
+ 2020 0
s 2048
= 2049 160
add0 42
law 2051
refl 2047
law 2053
subst 2050 2046 42 2052 2054
addS 42 0
law 2056
subst 2022 2047 2044 2055 2057
refl 2019
law 2059
subst 2045 2019 2044 2058 2060
= 2016 160
spec 2031 1 2032
refl 2015
law 2064
subst 2062 25 42 2063 2065
subst 2018 2044 2019 2061 2066
subst 2018 2019 2014 2043 2067
subst 2017 2015 2014 2068 2065
+ 1710 5
= 2070 1
+ 1651 133
= 2072 1658
refl 1945
law 2074
subst 2073 25 42 2063 2075
= 1711 1663
spec 1720 17 1721
spec 2077 1 2078
subst 2071 1945 2014 2076 2079
= 2010 13
= 1593 1
= 1 1727
= 1727 1
= 1732 160
refl 1956
law 2086
subst 2085 522 17 1771 2087
addS 17 0
law 2089
subst 2084 1956 143 2088 2090
refl 1953
law 2092
subst 2083 1953 143 2091 2093
subst 2082 1953 1936 2033 2094
refl 144
law 2096
subst 2081 143 1936 2095 2097
subst 2013 1944 2014 2080 2098
subst 2013 2014 2015 2069 2099
subst 2011 25 5 2012 2100
mp 145 2009 2101
intro 2102
mp 2008 317 2103
intro 2104
gen 2105
mp 94 317 2106
intro 2107
dne 2108
intro 2109
gen 2110
gen 2111
mp 151 2004 2112
intro 2113
spec 117 1 317
+ 100 5
= 2116 18
= 843 100
= 842 99
imp 2118 2119
+ 342 1
= 2121 8
= 342 5
imp 2122 2123
all 2124
spec 40 100 317
spec 2125 17 2126
spec 2120 5 2127
+ 842 17
= 2129 1
+ 1 2020
+ 325 5
= 1 2132
= 2132 1
+ 233 5
= 2135 1
+ 5 1652
spec 1981 1 1982
spec 32 99 2138
+ 17 842
= 2140 25
refl 1979
law 2142
subst 2141 100 1652 1666 2143
+ 233 1
+ 17 115
= 2145 2146
= 134 1978
all 2148
spec 23 5 317
spec 2149 99 2150
spec 2147 1 2151
subst 2136 1979 2137 2144 2152
subst 2136 2137 2131 2139 2153
= 2132 13
spec 833 5 834
refl 134
law 2157
subst 2155 133 2020 2156 2158
subst 2134 2037 2131 2154 2159
subst 2133 134 2131 2160 2158
+ 1652 5
+ 5 114
+ 2163 17
= 2164 1
+ 1 133
+ 5 325
= 2167 8
refl 2166
law 2169
subst 2168 133 2020 2156 2170
+ 2163 1
= 2172 821
spec 22 99 2039
spec 2173 5 2174
subst 2165 2166 2131 2171 2175
= 2129 42
refl 2116
law 2178
subst 2177 100 1652 1666 2179
subst 2130 2162 2131 2176 2180
subst 2130 2131 134 2161 2181
subst 2130 134 18 317 2182
mp 2117 2128 2183
mp 101 2115 2184
intro 2185
mp 119 317 2186
intro 2187
gen 2188
mp 137 317 2189
intro 2190
dne 2191
intro 2192
gen 2193
gen 2194
gen 2195
mp 142 2114 2196
intro 2197
* 234 99
+ 2199 1
= 2200 120
imp 2201 76
all 2202
imp 2203 76
* 339 114
+ 2205 1
= 2206 2199
imp 2207 76
all 2208
imp 2209 76
* 5 99
+ 2211 263
+ 2199 2212
= 2213 120
spec 2208 2212 317
* 17 114
+ 2216 57
+ 2205 2217
= 2218 729
= 1 234
+ 339 17
= 1 2221
refl 1238
law 2223
subst 2222 1238 114 317 2224
refl 114
law 2226
subst 2220 114 1238 2225 2227
* 2221 5
+ 2216 2229
+ 2205 2230
* 2221 1
= 2231 2232
= 1 842
refl 100
law 2235
subst 2234 100 17 317 2236
subst 1211 17 100 2237 1213
= 2231 1
* 99 234
+ 2211 2240
+ 805 2241
+ 57 2242
* 1238 100
* 2221 842
= 1 2245
= 2245 1
+ 5 234
* 2248 1652
+ 17 339
* 2250 2163
= 2251 1
+ 57 2211
+ 805 2240
+ 2253 2254
* 5 17
+ 2256 2216
* 114 339
+ 811 2258
+ 2257 2259
= 2260 1
+ 2211 2254
+ 57 2262
+ 2216 2259
+ 2256 2264
+ 2256 1
= 2265 2266
+ 2216 816
+ 2216 1
+ 811 2269
= 2268 2270
+ 2240 8
+ 2240 1
+ 5 2273
= 2272 2274
all 2275
spec 34 2211 317
spec 2276 805 2277
spec 2271 2240 2278
refl 2263
law 2280
subst 2267 2262 2242 2279 2281
+ 2257 1
+ 2256 2269
= 2283 2284
* 17 99
+ 2286 5
+ 2287 1
+ 2286 8
= 2288 2289
all 2290
spec 23 57 317
spec 2291 2211 2292
spec 2285 2254 2293
subst 2261 2263 2243 2282 2294
* 5 1652
* 234 1652
+ 2296 2297
* 17 2163
* 339 2163
+ 2299 2300
= 2301 1
+ 2253 2297
+ 2257 2300
= 2304 2283
= 2300 1
+ 238 2199
+ 340 2205
= 2308 1
+ 805 2199
+ 811 2205
= 2311 816
spec 853 99 854
refl 2310
law 2314
subst 2312 2199 2240 2313 2315
+ 1 2205
= 2308 2317
refl 2307
law 2319
subst 2318 238 805 855 2320
subst 2309 2310 2254 2316 2321
* 339 8
+ 340 343
= 2323 2324
spec 1531 1 1532
spec 2325 99 2326
subst 2306 2307 2254 2322 2327
refl 2303
law 2329
subst 2305 2297 2254 2328 2330
+ 1 2300
= 2301 2332
= 2299 1
+ 52 2211
+ 62 2216
+ 1 2216
= 2336 2337
= 63 722
spec 59 5 317
spec 2339 1 2340
refl 2335
law 2342
subst 2338 52 57 2341 2343
* 99 8
+ 122 194
= 2345 2346
all 2347
spec 67 5 317
spec 2348 1 2349
spec 65 99 2350
subst 2334 2335 2253 2344 2351
refl 2298
law 2353
subst 2333 2296 2253 2352 2354
subst 2302 2303 2255 2331 2355
* 2250 1
+ 63 343
= 2357 2358
* 133 1
+ 194 52
= 2360 2361
all 2362
spec 73 5 317
spec 2363 234 2364
spec 2359 1652 2365
subst 2252 2298 2255 2356 2366
subst 2252 2255 2243 2295 2367
* 2248 100
* 2250 842
= 2370 2357
refl 2369
law 2372
subst 2371 100 1652 1666 2373
* 1 842
= 2245 2375
+ 1 339
= 1425 2377
spec 15 234 317
spec 2378 5 2379
refl 2244
law 2381
subst 2376 1238 2248 2380 2382
subst 2247 2369 2249 2374 2383
subst 2247 2249 2243 2368 2384
subst 2246 2244 2243 2385 2382
+ 805 2211
+ 57 2387
+ 2240 2388
+ 811 2216
+ 2256 2390
+ 2258 2391
= 2392 1
+ 2240 2387
+ 57 2394
+ 2258 2390
+ 2256 2396
= 2397 2266
= 2396 1
+ 2240 2211
+ 805 2400
+ 2258 2216
+ 811 2402
= 2403 816
+ 2258 1
+ 1 2258
= 2405 2406
spec 15 2240 317
spec 2407 2211 2408
refl 2401
law 2410
subst 2404 2400 2241 2409 2411
+ 2258 816
+ 811 2405
= 2413 2414
* 234 361
+ 2416 8
+ 2416 1
+ 5 2418
= 2417 2419
all 2420
spec 34 2240 317
spec 2421 805 2422
spec 2415 2211 2423
subst 2399 2401 2242 2412 2424
refl 2395
law 2426
subst 2398 2394 2242 2425 2427
+ 2258 2266
+ 2256 2405
= 2429 2430
spec 2421 57 2422
spec 2431 2387 2432
subst 2393 2395 2243 2428 2433
* 1238 1
+ 2211 2435
+ 2240 2436
+ 2258 2230
= 2438 2405
= 2230 1
+ 57 805
+ 2211 2441
+ 2256 811
+ 2216 2443
= 2444 1
+ 2211 805
+ 57 2446
+ 2216 811
+ 2256 2448
= 2449 2266
= 2269 2337
spec 15 2211 317
spec 2451 805 2452
refl 2447
law 2454
subst 2450 2446 2387 2453 2455
+ 2216 2266
= 2457 2284
spec 2276 57 2277
spec 2458 805 2459
subst 2445 2447 2388 2456 2460
= 2230 2269
= 2229 1
* 2248 1
* 2250 5
= 2465 1
+ 52 238
+ 62 340
= 2468 1
+ 57 238
+ 2256 340
= 2471 2266
refl 2470
law 2473
subst 2472 238 805 855 2474
= 2468 1500
refl 2467
law 2477
subst 2476 52 57 2341 2478
subst 2469 2470 2441 2475 2479
spec 2359 1 2365
subst 2466 2467 2441 2480 2481
= 2229 57
refl 2435
law 2484
subst 2483 1238 2248 2380 2485
subst 2463 2464 2441 2482 2486
refl 2436
law 2488
subst 2462 2435 2441 2487 2489
subst 2440 2442 2388 2461 2490
refl 2437
law 2492
subst 2439 2436 2388 2491 2493
+ 1 2230
= 2231 2495
+ 2199 2436
refl 2497
law 2498
subst 2496 2199 2240 2313 2499
subst 2239 2437 2389 2494 2500
subst 2239 2389 2243 2434 2501
subst 2239 2243 2244 2386 2502
subst 2233 100 17 2238 2503
subst 2219 1238 114 2228 2504
mp 2214 2215 2505
intro 2506
mp 2210 317 2507
intro 2508
gen 2509
mp 103 317 2510
intro 2511
dne 2512
mp 2204 317 2513
intro 2514
gen 2515
mp 118 317 2516
intro 2517
dne 2518
intro 2519
intro 2520
gen 2521
gen 2522
gen 2523
gen 2524
mp 132 2198 2525
intro 2526
= 115 17
imp 2528 76
all 2529
imp 2530 76
= 892 99
imp 2532 76
all 2533
imp 2534 76
= 820 17
spec 2533 8 317
+ 234 18
= 2538 1
= 2538 13
= 1 114
= 1 342
refl 842
law 2543
subst 2542 842 99 317 2544
refl 99
law 2546
subst 2541 99 842 2545 2547
+ 1 2163
+ 342 5
= 1 2550
= 2550 1
+ 17 234
+ 2553 5
= 2554 1
+ 5 832
spec 32 114 2138
+ 17 1238
= 2558 25
spec 894 1 895
refl 821
law 2561
subst 2559 115 832 2560 2562
+ 2553 1
+ 17 892
= 2564 2565
spec 2149 114 2150
spec 2566 1 2567
subst 2555 821 2556 2563 2568
subst 2555 2556 2549 2557 2569
= 2550 13
spec 894 5 895
refl 843
law 2573
subst 2571 842 2163 2572 2574
subst 2552 2172 2549 2570 2575
subst 2551 843 2549 2576 2574
+ 114 13
+ 234 1156
= 2579 1
+ 1 842
+ 5 342
= 2582 8
refl 2581
law 2584
subst 2583 842 2163 2572 2585
+ 339 8
+ 5 1425
= 2587 2588
all 2589
spec 34 114 317
spec 2590 1 2591
spec 1675 5 2592
subst 2580 2581 2549 2586 2593
= 2538 892
refl 820
law 2596
subst 2595 8 13 1188 2597
subst 2539 2578 2549 2594 2598
subst 2539 2549 843 2577 2599
subst 2540 842 99 2548 2600
subst 2539 100 17 2238 2601
mp 2536 2537 2602
intro 2603
mp 2535 317 2604
intro 2605
gen 2606
mp 103 317 2607
intro 2608
dne 2609
mp 2531 317 2610
intro 2611
gen 2612
mp 103 317 2613
intro 2614
dne 2615
intro 2616
intro 2617
gen 2618
gen 2619
gen 2620
mp 113 2527 2621
intro 2622
= 595 1
spec 93 0 317
= 522 1
subst 2626 5 1 317 598
mp 2624 2625 2627
intro 2628
intro 2629
gen 2630
gen 2631
mp 98 2623 2632
intro 2633
spec 87 1 317
spec 3 1 317
mp 3 2635 2636
intro 2637
gen 2638
mp 90 2634 2639
intro 2640
= 1689 1
spec 82 0 317
mp 2642 2643 1694
intro 2644
gen 2645
mp 85 2641 2646
intro 2647
* 1 0
= 2649 0
spec 77 0 317
mul0 1
law 2652
mp 2650 2651 2653
intro 2654
gen 2655
mp 80 2648 2656
intro 2657
* 293 5
= 2659 1
* 1 18
* 5 293
= 2662 1
+ 722 57
+ 2211 2256
= 2665 1
+ 63 57
+ 122 2256
+ 122 1
= 2668 2669
spec 59 1 317
spec 58 5 2671
refl 2667
law 2673
subst 2670 57 52 2672 2674
+ 1 2256
= 2665 2676
spec 58 17 2671
refl 2664
law 2679
subst 2677 722 63 2678 2680
subst 2666 2667 70 2675 2681
* 5 100
+ 2211 52
= 2683 2684
spec 67 1 317
spec 66 17 2686
spec 2685 5 2687
subst 2663 2664 70 2682 2688
* 293 1
* 1 293
= 2690 2691
spec 59 18 317
spec 2692 1 2693
subst 2660 2661 70 2689 2694
gen 2695
gen 2696
gen 2697
mp 74 2658 2698
intro 2699
* 17 1915
* 17 160
+ 62 2702
= 2701 2703
imp 65 2704
all 2705
* 5 1689
* 5 0
+ 52 2708
= 2707 2709
ind 65
* 17 595
= 2712 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2716 2717
= 1 714
mul0 5
law 2720
refl 2708
law 2722
subst 2719 2708 0 2721 2723
refl 2715
law 2725
subst 2718 0 2708 2724 2726
= 1 2716
add0 52
law 2729
subst 2728 2715 52 2730 2726
subst 2714 2715 2709 2727 2731
= 2712 63
refl 2707
law 2734
subst 2733 1689 1 1694 2735
subst 2713 52 2709 2732 2736
mp 2710 2711 2737
* 99 1929
= 2739 1
* 17 9
s 18
* 99 2742
= 2743 1
+ 61 17
* 99 18
+ 2746 99
= 2747 1
+ 64 17
* 99 17
+ 2750 122
+ 2751 99
= 2752 1
+ 63 17
+ 62 2754
+ 122 99
+ 2750 2756
+ 2750 1
= 2757 2758
* 99 6
= 1 2760
mulS 17 1
law 2762
refl 2702
law 2764
subst 2761 2702 2754 2763 2765
refl 2755
law 2767
subst 2759 2754 2702 2766 2768
+ 2751 1
+ 2750 2669
= 2770 2771
* 114 99
+ 2773 5
+ 2774 1
+ 2773 8
= 2775 2776
all 2777
spec 23 62 317
spec 2778 63 2779
spec 2772 17 2780
subst 2753 2755 2703 2769 2781
= 2747 1652
refl 2745
law 2784
subst 2783 61 64 317 2785
subst 2748 2749 2703 2782 2786
mulS 17 8
law 2788
subst 2744 2745 2703 2787 2789
= 2739 194
addS 5 1
law 2792
refl 2701
law 2794
subst 2791 1915 9 2793 2795
subst 2740 2741 2703 2790 2796
intro 2797
gen 2798
mp 2706 2738 2799
gen 2800
gen 2801
mp 68 2700 2802
intro 2803
* 5 160
* 160 5
= 2805 2806
imp 58 2807
all 2808
= 2649 48
ind 58
= 2708 1
* 0 5
= 1 2813
spec 49 1 317
refl 48
law 2816
subst 2814 48 0 2815 2817
subst 2812 0 48 2818 2653
mp 2810 2811 2819
* 17 6
= 2821 1
+ 52 5
+ 62 17
= 2824 1
+ 57 5
* 6 17
= 1 2827
spec 55 1 317
spec 54 5 2829
refl 2806
law 2831
subst 2828 2806 2826 2830 2832
= 2824 42
refl 2823
law 2835
subst 2834 52 57 317 2836
subst 2825 2826 2806 2833 2837
mulS 5 1
law 2839
subst 2822 2823 2806 2838 2840
intro 2841
gen 2842
mp 2809 2820 2843
gen 2844
mp 60 2804 2845
intro 2846
* 6 160
+ 2805 160
= 2848 2849
imp 54 2850
all 2851
* 160 0
+ 2649 0
= 2853 2854
ind 54
* 6 0
= 2857 1
= 0 1
+ 2708 0
= 1 2860
add0 2649
law 2862
refl 2854
law 2864
subst 2861 2854 2649 2863 2865
= 1 2708
refl 2649
law 2868
subst 2867 2649 0 2653 2869
subst 2859 2649 2854 2866 2870
mul0 160
law 2872
subst 2858 0 2854 2871 2873
mp 2855 2856 2874
* 143 6
= 2876 1
+ 51 6
* 143 5
+ 2879 143
= 2880 1
+ 53 6
+ 62 5
+ 2883 143
= 2884 1
+ 53 5
s 2886
+ 2883 17
s 2888
= 2889 1
+ 2823 1
s 2891
+ 2824 5
s 2893
= 2894 1
+ 2823 160
+ 2824 6
= 2897 1917
= 1 2821
refl 2805
law 2900
subst 2899 2805 2823 2840 2901
refl 2896
law 2903
subst 2898 2823 2805 2902 2904
= 1 2897
addS 2823 1
law 2907
subst 2906 2896 2892 2908 2904
subst 2895 2896 2849 2905 2909
= 2889 160
+ 2883 1
+ 2717 5
= 2912 2913
+ 2750 5
+ 2915 1
+ 2758 5
= 2916 2917
all 2918
spec 29 52 317
spec 2919 1 2920
spec 2914 5 2921
refl 2887
law 2923
subst 2911 2886 2891 2922 2924
subst 2890 2892 2849 2910 2925
addS 53 5
law 2927
subst 2885 2887 2849 2926 2928
= 2880 1921
refl 2878
law 2931
subst 2930 51 53 317 2932
subst 2881 2882 2849 2929 2933
mulS 6 1
law 2935
subst 2877 2878 2849 2934 2936
intro 2937
gen 2938
mp 2852 2875 2939
gen 2940
mp 56 2847 2941
intro 2942
* 0 160
= 2944 0
imp 49 2945
all 2946
* 0 0
= 2948 0
ind 49
mul0 0
law 2951
mp 2949 2950 2952
* 0 6
= 2954 1
+ 48 0
+ 2813 0
= 2957 1
add0 48
law 2959
subst 2958 48 0 317 2960
mulS 0 1
law 2962
subst 2955 2956 0 2961 2963
intro 2964
gen 2965
mp 2947 2953 2966
mp 50 2943 2967
intro 2968
= 100 25
= 99 17
imp 2970 2971
= 115 8
= 114 5
imp 2973 2974
all 2975
spec 40 17 317
spec 2976 5 2977
spec 2972 1 2978
= 133 1
= 2020 1
spec 14 5 1684
subst 2981 13 8 2982 317
subst 2980 42 8 2983 2063
mp 36 2979 2984
intro 2985
gen 2986
gen 2987
gen 2988
mp 47 2969 2989
intro 2990
+ 17 160
= 2992 1915
imp 2993 37
imp 38 2994
all 2995
= 595 1689
imp 2997 91
ind 38
subst 2626 1689 1 1694 317
subst 720 595 1 3000 601
intro 3001
mp 2998 2999 3002
= 2015 9
inj 25 8
law 3005
+ 99 6
= 3007 1
subst 3008 1915 9 2793 317
= 1 3007
addS 17 1
law 3011
refl 2992
law 3013
subst 3010 2992 2015 3012 3014
subst 2018 2992 9 3009 3015
mp 3004 3006 3016
mp 36 317 3017
intro 3018
intro 3019
gen 3020
mp 2996 3003 3021
gen 3022
gen 3023
mp 41 2991 3024
intro 3025
+ 99 18
= 3027 1
+ 293 5
= 3029 1
+ 1156 1
+ 237 1
+ 17 100
= 3032 3033
spec 2149 17 2150
spec 3034 1 3035
= 3029 13
spec 2031 5 2032
refl 19
law 3039
subst 3037 18 1156 3038 3040
subst 3030 3031 31 3036 3041
= 1 3029
+ 293 1
+ 99 25
= 3044 3045
spec 845 5 846
spec 3046 1 3047
subst 3043 19 20 3048 3040
subst 3028 19 31 3042 3049
gen 3050
gen 3051
gen 3052
mp 35 3026 3053
intro 3054
+ 17 13
+ 133 17
= 1 3057
spec 845 1 846
spec 2148 5 3059
refl 26
law 3061
subst 3058 26 3056 3060 3062
= 3027 100
refl 20
law 3065
subst 3064 8 13 1188 3066
subst 3028 3056 26 3063 3067
subst 3030 20 26 3068 3048
gen 3069
gen 3070
gen 3071
mp 30 3055 3072
intro 3073
+ 18 160
+ 17 1915
= 3075 3076
imp 21 3077
all 3078
+ 8 0
+ 5 1689
= 3080 3081
ind 21
+ 18 0
= 3084 1
= 18 25
= 1 595
refl 1689
law 3088
subst 3087 1689 1 1694 3089
subst 3086 1 1689 3090 610
add0 8
law 3092
subst 3085 8 3081 3091 3093
mp 3082 3083 3094
+ 293 6
= 3096 1
s 19
s 3029
= 3099 1
s 20
s 3027
= 3102 1
+ 17 9
+ 99 2742
= 3105 100
= 1 1929
subst 3107 1915 9 2793 1988
refl 3104
law 3109
subst 3106 9 1915 3108 3110
= 1 3105
addS 17 8
law 3113
subst 3112 3104 3101 3114 3110
subst 3103 3104 3076 3111 3115
= 3099 160
refl 3098
law 3118
subst 3117 19 20 317 3119
subst 3100 3101 3076 3116 3120
addS 18 1
law 3122
subst 3097 3098 3076 3121 3123
intro 3124
gen 3125
mp 3079 3095 3126
gen 3127
gen 3128
mp 24 3074 3129
intro 3130
+ 160 5
= 1915 3132
imp 14 3133
all 3134
= 1689 2
ind 14
= 1 1228
refl 2
law 3139
subst 3138 2 1 2636 3140
subst 2624 1 2 3141 1694
mp 3136 3137 3142
= 2742 1
s 13
+ 6 17
= 1 3146
spec 11 1 317
spec 10 5 3148
refl 3132
law 3150
subst 3147 3132 3145 3149 3151
= 2742 160
refl 9
law 3154
subst 3153 8 13 317 3155
subst 3144 3145 3132 3152 3156
subst 1930 9 3132 3157 2793
intro 3158
gen 3159
mp 3135 3143 3160
gen 3161
mp 16 3131 3162
intro 3163
+ 6 160
s 1915
= 3165 3166
imp 10 3167
all 3168
+ 160 0
= 3170 1690
ind 10
+ 6 0
= 3173 1
subst 1879 1 1689 3090 1904
add0 160
law 3176
subst 3174 160 1690 3175 3177
mp 3171 3172 3178
+ 143 6
= 3180 1
s 7
s 1931
= 3183 1
s 9
s 2742
= 3186 160
refl 3185
law 3188
subst 3187 9 1915 3108 3189
= 3183 160
refl 3182
law 3192
subst 3191 7 9 317 3193
subst 3184 3185 3166 3190 3194
addS 6 1
law 3196
subst 3181 3182 3166 3195 3197
intro 3198
gen 3199
mp 3169 3179 3200
gen 3201
mp 12 3164 3202
intro 3203
+ 0 160
= 3205 160
imp 3 3206
all 3207
+ 0 0
= 3209 0
ind 3
add0 0
law 3212
mp 3210 3211 3213
+ 0 6
= 3215 1
s 2
s 1228
= 3218 160
refl 3217
law 3220
subst 3219 2 1 317 3221
addS 0 1
law 3223
subst 3216 3217 160 3222 3224
intro 3225
gen 3226
mp 3208 3214 3227
mp 4 3204 3228"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n1 + (n0 * n3))) → False)) → False)) → ((((∀ n3 : Nat, ((n2 = (n1 + (n0 * n3))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → (((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∃ n3 : Nat, (n2 = (n1 + (n0 * n3))))) ∧ ((∃ n3 : Nat, (n2 = (n1 + (n0 * n3)))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))))))))) :=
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
