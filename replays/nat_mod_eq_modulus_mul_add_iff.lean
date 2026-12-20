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
* 1 5
v n2
+ 6 7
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
+ 7 10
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
* 58 61
+ 118 17
+ 119 62
= 60 120
imp 121 65
all 122
imp 123 65
imp 124 65
all 125
imp 126 65
imp 87 127
imp 127 87
hyp
+ 119 59
= 131 73
imp 132 65
all 133
imp 134 65
imp 135 65
all 136
imp 137 65
v n6
* 139 5
+ 58 140
* 139 57
+ 142 61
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
* 61 5
+ 202 1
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
spec 170 1 238
mp 127 239 130
* 57 17
+ 241 5
* 57 0
+ 242 243
+ 5 96
= 244 245
imp 246 65
all 247
imp 248 65
spec 136 0 130
* 61 0
+ 203 251
+ 1 202
= 252 253
spec 247 5 130
= 244 1
* 5 61
+ 1 257
+ 5 241
= 1 259
= 259 8
* 1 57
= 96 262
spec 47 61 130
spec 263 5 264
refl 253
law 266
subst 261 202 257 265 267
subst 260 253 258 268 267
+ 258 0
add0 258
law 271
+ 258 251
* 17 57
+ 5 274
+ 275 243
+ 275 1
= 276 277
mul0 61
law 279
refl 273
law 281
subst 278 251 0 280 282
+ 1 243
= 244 284
= 242 1
+ 257 1
+ 274 1
+ 1 274
= 288 289
spec 15 257 130
spec 290 1 291
= 242 13
refl 203
law 294
subst 293 202 257 265 295
subst 286 287 258 292 296
refl 252
law 298
subst 285 203 258 297 299
subst 256 273 270 283 300
subst 256 270 258 272 301
subst 256 258 253 269 302
mp 254 255 303
intro 304
mp 249 250 305
intro 306
mp 138 240 307
intro 308
mp 129 130 309
+ 17 59
= 311 120
imp 312 65
all 313
imp 314 65
imp 315 65
all 316
imp 317 65
+ 61 144
= 141 319
imp 320 65
all 321
imp 322 65
imp 323 65
all 324
imp 325 65
+ 61 140
= 327 154
imp 328 65
all 329
imp 330 65
imp 331 65
all 332
imp 333 65
imp 334 168
imp 326 335
spec 201 1 237
spec 336 203 337
mp 87 338 130
+ 17 140
= 340 145
imp 341 65
all 342
imp 343 65
imp 344 65
all 345
imp 346 65
imp 161 347
+ 17 172
= 349 175
imp 350 65
all 351
imp 352 65
imp 353 65
all 354
imp 355 65
imp 191 356
all 357
spec 116 61 130
spec 358 203 359
spec 348 1 360
mp 138 361 307
mp 318 339 362
intro 363
mp 128 310 364
intro 365
gen 366
gen 367
gen 368
gen 369
intro 370
+ 57 62
= 72 372
imp 373 65
all 374
imp 375 65
imp 376 65
all 377
imp 378 65
+ 57 140
+ 58 144
= 380 381
imp 382 65
all 383
imp 384 65
imp 385 65
all 386
imp 387 65
spec 386 1 130
= 97 95
spec 374 5 130
* 58 17
+ 57 392
= 1 393
refl 95
law 395
subst 394 95 97 130 396
mp 390 391 397
intro 398
mp 376 389 399
intro 400
mp 388 130 401
intro 402
gen 403
mp 100 130 404
intro 405
dne 406
mp 379 130 407
intro 408
gen 409
mp 103 130 410
intro 411
dne 412
intro 413
gen 414
gen 415
gen 416
mp 117 371 417
intro 418
+ 57 174
= 173 420
imp 421 65
all 422
imp 423 65
imp 424 65
all 425
imp 426 65
+ 58 172
= 428 420
imp 429 65
all 430
imp 431 65
imp 432 65
all 433
+ 171 205
+ 58 207
= 435 436
imp 437 65
all 438
imp 439 65
imp 440 65
all 441
imp 442 65
v n9
* 444 5
+ 204 445
* 444 1
+ 139 447
= 446 448
imp 449 65
all 450
imp 451 65
imp 452 65
all 453
imp 454 65
+ 57 17
* 204 456
+ 171 457
= 458 436
imp 459 65
all 460
imp 461 65
+ 61 5
spec 453 463 130
* 171 463
+ 139 465
* 171 25
+ 57 467
= 466 468
spec 460 25 130
= 458 1
* 171 61
+ 139 472
+ 473 172
* 204 57
+ 171 475
* 204 17
+ 476 477
= 478 1
* 171 17
+ 58 480
+ 481 172
* 204 61
+ 139 483
+ 484 477
= 485 1
+ 428 480
+ 139 477
+ 488 483
= 489 1
+ 420 480
+ 58 205
+ 492 483
= 493 1
* 1 171
* 17 171
+ 496 57
+ 495 497
* 204 463
+ 58 499
= 1 500
= 500 1
+ 495 496
+ 57 503
* 5 204
* 61 204
+ 505 506
+ 58 507
= 508 1
+ 57 496
+ 495 510
+ 58 506
+ 505 512
+ 505 1
= 513 514
+ 58 1
+ 1 58
= 516 517
spec 15 57 130
spec 518 496 519
refl 511
law 521
subst 515 510 497 520 522
+ 58 514
+ 505 516
= 524 525
+ 139 8
+ 139 1
+ 5 528
= 527 529
all 530
spec 34 57 130
spec 531 495 532
spec 526 496 533
subst 509 511 498 523 534
= 500 516
= 499 1
+ 1 17
* 171 538
+ 5 61
* 204 540
= 541 1
+ 174 480
+ 205 483
= 544 1
+ 495 480
+ 505 483
= 547 514
* 1 204
= 207 549
spec 47 171 130
spec 550 17 551
refl 546
law 553
subst 548 480 496 552 554
+ 1 483
= 544 556
spec 550 1 551
refl 543
law 559
subst 557 174 495 558 560
subst 545 546 503 555 561
* 204 8
+ 205 207
= 563 564
* 444 8
+ 445 447
= 566 567
all 568
spec 55 171 130
spec 569 1 570
spec 565 17 571
subst 542 543 503 562 572
= 499 207
+ 61 1
+ 1 61
= 575 576
spec 15 17 130
spec 577 1 578
refl 467
law 580
subst 574 25 538 579 581
subst 537 539 503 573 582
refl 468
law 584
subst 536 467 503 583 585
subst 502 504 498 535 586
subst 501 468 498 587 585
+ 495 57
+ 589 496
+ 505 58
+ 591 506
= 592 1
+ 591 1
= 594 525
* 17 444
+ 596 5
+ 597 1
+ 596 8
= 598 599
all 600
spec 23 495 130
spec 601 57 602
spec 595 496 603
subst 593 511 498 523 604
+ 589 480
+ 591 483
= 607 594
refl 606
law 609
subst 608 480 496 552 610
= 493 556
= 492 1
+ 57 495
spec 518 495 519
= 492 516
refl 420
law 617
subst 616 174 495 558 618
subst 613 614 589 615 619
refl 491
law 621
subst 612 420 589 620 622
subst 494 606 590 611 623
subst 494 590 498 605 624
subst 494 498 468 588 625
= 489 556
refl 487
law 628
subst 627 428 420 130 629
subst 490 491 468 626 630
* 5 171
+ 496 58
+ 632 633
= 1 489
+ 632 58
+ 636 496
* 17 204
+ 638 139
+ 639 506
= 640 1
+ 58 496
+ 632 642
+ 139 506
+ 638 644
+ 638 1
= 645 646
+ 1 139
= 528 648
spec 15 58 130
spec 649 496 650
refl 643
law 652
subst 647 642 633 651 653
+ 639 1
+ 638 528
= 655 656
* 61 444
+ 658 5
+ 659 1
+ 658 8
= 660 661
all 662
spec 23 632 130
spec 663 58 664
spec 657 496 665
subst 641 643 634 654 666
+ 636 480
+ 639 483
= 669 655
refl 668
law 671
subst 670 480 496 552 672
= 488 1
+ 58 632
spec 649 632 650
= 488 528
spec 550 5 551
refl 428
law 679
subst 677 172 632 678 680
subst 674 675 636 676 681
subst 627 428 636 682 629
subst 490 668 637 673 683
subst 490 637 634 667 684
subst 635 487 634 685 629
+ 633 632
+ 506 139
+ 688 638
= 689 1
+ 496 636
+ 506 646
+ 506 1
+ 638 693
= 692 694
* 57 444
+ 696 8
+ 696 1
+ 5 698
= 697 699
all 700
spec 34 496 130
spec 701 632 702
spec 695 58 703
+ 496 675
+ 139 638
+ 506 706
= 707 693
refl 705
law 709
subst 708 675 636 676 710
+ 688 1
+ 506 528
= 712 713
+ 696 5
+ 715 1
= 716 697
all 717
spec 23 496 130
spec 718 58 719
spec 714 632 720
subst 690 705 691 711 721
subst 690 691 634 704 722
+ 633 172
+ 688 477
= 725 712
refl 724
law 727
subst 726 172 632 678 728
+ 1 477
= 485 730
= 484 1
= 484 528
refl 481
law 734
subst 733 480 496 552 735
subst 732 642 633 651 736
refl 482
law 738
subst 731 481 633 737 739
subst 486 724 687 729 740
subst 486 687 634 723 741
subst 486 634 487 686 742
subst 486 487 468 631 743
= 478 730
refl 474
law 746
subst 745 473 481 130 747
subst 479 482 468 744 748
* 61 171
+ 750 139
+ 632 751
= 1 478
+ 751 632
* 57 204
+ 755 171
+ 756 638
= 757 1
+ 632 139
+ 750 759
+ 755 646
+ 755 1
+ 638 762
= 761 763
* 58 444
+ 765 8
+ 765 1
+ 5 767
= 766 768
all 769
spec 34 750 130
spec 770 632 771
spec 764 139 772
+ 139 632
+ 750 774
+ 171 638
+ 755 776
= 777 762
+ 171 1
+ 1 171
= 779 780
spec 15 139 130
spec 781 632 782
refl 775
law 784
subst 778 774 759 783 785
+ 756 1
+ 755 779
= 787 788
+ 765 5
+ 790 1
= 791 766
all 792
spec 23 750 130
spec 793 139 794
spec 789 632 795
subst 758 775 760 786 796
subst 758 760 752 773 797
+ 751 172
+ 756 477
= 800 787
refl 799
law 802
subst 801 172 632 678 803
= 476 1
+ 139 750
spec 781 750 782
= 476 779
spec 550 61 551
refl 473
law 810
subst 808 472 750 809 811
subst 805 806 751 807 812
subst 745 473 751 813 747
subst 479 799 754 804 814
subst 479 754 752 798 815
subst 753 474 752 816 747
+ 632 750
+ 139 818
+ 638 755
+ 171 820
= 821 1
+ 632 806
+ 171 755
+ 638 824
= 825 646
refl 823
law 827
subst 826 806 751 807 828
+ 171 646
+ 638 779
= 830 831
+ 204 8
+ 204 1
+ 5 834
= 833 835
all 836
spec 34 139 130
spec 837 632 838
spec 832 750 839
subst 822 823 752 829 840
= 458 779
= 457 1
* 171 540
+ 17 57
* 204 845
= 846 1
+ 172 472
+ 477 475
= 849 1
+ 632 472
+ 638 475
= 852 646
refl 851
law 854
subst 853 472 750 809 855
+ 1 475
= 849 857
refl 848
law 859
subst 858 172 632 678 860
subst 850 851 818 856 861
* 204 25
+ 477 207
= 863 864
spec 569 5 570
spec 865 61 866
subst 847 848 818 862 867
= 457 207
+ 57 1
+ 1 57
= 870 871
spec 15 61 130
spec 872 5 873
refl 465
law 875
subst 869 463 540 874 876
subst 843 844 818 868 877
refl 466
law 879
subst 842 465 818 878 880
subst 471 819 752 841 881
subst 471 752 474 817 882
subst 471 474 468 749 883
mp 469 470 884
intro 885
mp 462 464 886
intro 887
mp 455 130 888
intro 889
gen 890
mp 431 130 891
intro 892
dne 893
mp 443 130 894
intro 895
gen 896
mp 434 130 897
intro 898
dne 899
mp 427 130 900
intro 901
gen 902
mp 67 130 903
intro 904
dne 905
mp 326 130 906
intro 907
gen 908
mp 70 130 909
intro 910
dne 911
intro 912
intro 913
gen 914
gen 915
gen 916
gen 917
mp 93 419 918
intro 919
s 1
+ 5 921
* 17 922
* 17 921
+ 50 924
= 923 925
imp 53 926
all 927
+ 1 0
* 5 929
* 5 0
+ 40 931
= 930 932
ind 53
+ 5 0
* 17 935
= 936 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 940 941
* 17 0
= 1 943
mul0 5
law 945
refl 931
law 947
subst 944 931 0 946 948
refl 939
law 950
subst 942 0 931 949 951
= 1 940
add0 40
law 954
subst 953 939 40 955 951
subst 938 939 932 952 956
= 936 51
add0 1
law 959
refl 930
law 961
subst 958 929 1 960 962
subst 937 40 932 957 963
mp 933 934 964
+ 17 6
* 61 966
= 967 1
* 17 9
s 18
* 61 970
= 971 1
+ 49 17
* 61 18
+ 974 61
= 975 1
+ 52 17
* 61 17
+ 978 202
+ 979 61
= 980 1
+ 51 17
+ 50 982
+ 202 61
+ 978 984
+ 978 1
= 985 986
* 61 6
= 1 988
mulS 17 1
law 990
refl 924
law 992
subst 989 924 982 991 993
refl 983
law 995
subst 987 982 924 994 996
+ 979 1
+ 978 203
= 998 999
* 57 61
+ 1001 5
+ 1002 1
+ 1001 8
= 1003 1004
all 1005
spec 23 50 130
spec 1006 51 1007
spec 1000 17 1008
subst 981 983 925 997 1009
= 975 576
refl 973
law 1012
subst 1011 49 52 130 1013
subst 976 977 925 1010 1014
mulS 17 8
law 1016
subst 972 973 925 1015 1017
* 61 1
= 967 1019
addS 5 1
law 1021
refl 923
law 1023
subst 1020 922 9 1022 1024
subst 968 969 925 1018 1025
intro 1026
gen 1027
mp 928 965 1028
gen 1029
gen 1030
mp 56 920 1031
intro 1032
* 5 921
* 921 5
= 1034 1035
imp 46 1036
all 1037
* 1 0
= 1039 36
ind 46
= 931 1
* 0 5
= 1 1043
spec 37 1 130
refl 36
law 1046
subst 1044 36 0 1045 1047
mul0 1
law 1049
subst 1042 0 36 1048 1050
mp 1040 1041 1051
* 17 6
= 1053 1
+ 40 5
+ 50 17
= 1056 1
+ 45 5
* 6 17
= 1 1059
spec 43 1 130
spec 42 5 1061
refl 1035
law 1063
subst 1060 1035 1058 1062 1064
= 1056 538
refl 1055
law 1067
subst 1066 40 45 130 1068
subst 1057 1058 1035 1065 1069
mulS 5 1
law 1071
subst 1054 1055 1035 1070 1072
intro 1073
gen 1074
mp 1038 1052 1075
gen 1076
mp 48 1033 1077
intro 1078
* 6 921
+ 1034 921
= 1080 1081
imp 42 1082
all 1083
* 921 0
+ 1039 0
= 1085 1086
ind 42
* 6 0
= 1089 1
= 0 1
+ 931 0
= 1 1092
add0 1039
law 1094
refl 1086
law 1096
subst 1093 1086 1039 1095 1097
= 1 931
refl 1039
law 1100
subst 1099 1039 0 1050 1101
subst 1091 1039 1086 1098 1102
mul0 921
law 1104
subst 1090 0 1086 1103 1105
mp 1087 1088 1106
s 17
* 1108 6
= 1109 1
+ 39 6
* 1108 5
+ 1112 1108
= 1113 1
+ 41 6
+ 50 5
+ 1116 1108
= 1117 1
+ 41 5
s 1119
+ 1116 17
s 1121
= 1122 1
+ 1055 1
s 1124
+ 1056 5
s 1126
= 1127 1
+ 1055 921
+ 1056 6
+ 1 6
= 1130 1131
= 1 1053
refl 1034
law 1134
subst 1133 1034 1055 1072 1135
refl 1129
law 1137
subst 1132 1055 1034 1136 1138
= 1 1130
addS 1055 1
law 1141
subst 1140 1129 1125 1142 1138
subst 1128 1129 1081 1139 1143
= 1122 921
+ 1116 1
+ 941 5
= 1146 1147
+ 978 5
+ 1149 1
+ 986 5
= 1150 1151
all 1152
spec 29 40 130
spec 1153 1 1154
spec 1148 5 1155
refl 1120
law 1157
subst 1145 1119 1124 1156 1158
subst 1123 1125 1081 1144 1159
addS 41 5
law 1161
subst 1118 1120 1081 1160 1162
+ 1 1108
= 1113 1164
refl 1111
law 1166
subst 1165 39 41 130 1167
subst 1114 1115 1081 1163 1168
mulS 6 1
law 1170
subst 1110 1111 1081 1169 1171
intro 1172
gen 1173
mp 1084 1107 1174
gen 1175
mp 44 1079 1176
intro 1177
* 0 921
= 1179 0
imp 37 1180
all 1181
* 0 0
= 1183 0
ind 37
mul0 0
law 1186
mp 1184 1185 1187
* 0 6
= 1189 1
+ 36 0
+ 1043 0
= 1192 1
add0 36
law 1194
subst 1193 36 0 130 1195
mulS 0 1
law 1197
subst 1190 1191 0 1196 1198
intro 1199
gen 1200
mp 1182 1188 1201
mp 38 1178 1202
intro 1203
+ 61 18
= 1205 1
+ 61 17
+ 1207 5
= 1208 1
+ 5 17
+ 1210 1
+ 17 61
+ 1212 1
+ 17 575
= 1213 1214
+ 463 1
+ 61 8
= 1216 1217
all 1218
spec 23 5 130
spec 1219 17 1220
spec 1215 1 1221
= 1208 13
spec 577 5 578
refl 19
law 1225
subst 1223 18 1210 1224 1226
subst 1209 1211 31 1222 1227
= 1 1208
+ 1207 1
+ 61 25
= 1230 1231
+ 57 5
+ 1233 1
+ 57 8
= 1234 1235
all 1236
spec 23 17 130
spec 1237 5 1238
spec 1232 1 1239
subst 1229 19 20 1240 1226
subst 1206 19 31 1228 1241
gen 1242
gen 1243
gen 1244
mp 35 1204 1245
intro 1246
+ 17 13
+ 463 17
= 1 1249
spec 1237 1 1238
spec 1218 5 1251
refl 26
law 1253
subst 1250 26 1248 1252 1254
= 1205 575
= 25 538
spec 15 5 130
spec 1257 1 1258
refl 20
law 1260
subst 1256 8 13 1259 1261
subst 1206 1248 26 1255 1262
subst 1209 20 26 1263 1240
gen 1264
gen 1265
gen 1266
mp 30 1247 1267
intro 1268
+ 18 921
+ 17 922
= 1270 1271
imp 21 1272
all 1273
+ 8 0
+ 5 929
= 1275 1276
ind 21
+ 18 0
= 1279 1
= 18 25
= 1 935
refl 929
law 1283
subst 1282 929 1 960 1284
refl 8
law 1286
subst 1281 1 929 1285 1287
add0 8
law 1289
subst 1280 8 1276 1288 1290
mp 1277 1278 1291
+ 1207 6
= 1293 1
s 19
s 1208
= 1296 1
s 20
s 1205
= 1299 1
+ 17 9
+ 61 970
= 1302 575
= 1 966
refl 922
law 1305
subst 1304 922 9 1022 1306
refl 1301
law 1308
subst 1303 9 922 1307 1309
= 1 1302
addS 17 8
law 1312
subst 1311 1301 1298 1313 1309
subst 1300 1301 1271 1310 1314
= 1296 921
refl 1295
law 1317
subst 1316 19 20 130 1318
subst 1297 1298 1271 1315 1319
addS 18 1
law 1321
subst 1294 1295 1271 1320 1322
intro 1323
gen 1324
mp 1274 1292 1325
gen 1326
gen 1327
mp 24 1269 1328
intro 1329
+ 921 5
= 922 1331
imp 14 1332
all 1333
= 929 2
ind 14
= 935 1
+ 0 5
= 1 1338
spec 3 1 130
refl 2
law 1341
subst 1339 2 1 1340 1342
subst 1337 1 2 1343 960
mp 1335 1336 1344
= 966 1
= 970 1
s 13
+ 6 17
= 1 1349
spec 11 1 130
spec 10 5 1351
refl 1331
law 1353
subst 1350 1331 1348 1352 1354
= 970 921
refl 9
law 1357
subst 1356 8 13 130 1358
subst 1347 1348 1331 1355 1359
subst 1346 9 1331 1360 1022
intro 1361
gen 1362
mp 1334 1345 1363
gen 1364
mp 16 1330 1365
intro 1366
+ 6 921
s 922
= 1368 1369
imp 10 1370
all 1371
+ 921 0
s 929
= 1373 1374
ind 10
+ 6 0
= 1377 1
= 6 921
refl 921
law 1380
subst 1379 1 929 1285 1381
add0 921
law 1383
subst 1378 921 1374 1382 1384
mp 1375 1376 1385
+ 1108 6
= 1387 1
s 7
+ 1108 5
s 1390
= 1391 1
s 9
s 970
= 1394 921
refl 1393
law 1396
subst 1395 9 922 1307 1397
= 1391 921
refl 1389
law 1400
subst 1399 7 9 130 1401
subst 1392 1393 1369 1398 1402
addS 6 1
law 1404
subst 1388 1389 1369 1403 1405
intro 1406
gen 1407
mp 1372 1386 1408
gen 1409
mp 12 1367 1410
intro 1411
+ 0 921
= 1413 921
imp 3 1414
all 1415
+ 0 0
= 1417 0
ind 3
add0 0
law 1420
mp 1418 1419 1421
+ 0 6
= 1423 1
s 2
s 1338
= 1426 921
refl 1425
law 1428
subst 1427 2 1 130 1429
addS 0 1
law 1431
subst 1424 1425 921 1430 1432
intro 1433
gen 1434
mp 1416 1422 1435
mp 4 1412 1436"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (((n0 * n2) + n3) + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (((n0 * n2) + n3) + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (((n0 * n2) + n3) + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (((n0 * n2) + n3) + (n0 * n5))))))))))) :=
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
