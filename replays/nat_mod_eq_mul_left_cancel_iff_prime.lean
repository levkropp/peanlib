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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n3
v n5
* 5 6
v n2
* 5 8
* 9 0
+ 7 10
v n4
* 5 12
v n0
* 9 14
+ 13 15
= 11 16
imp 17 3
all 18
imp 19 3
imp 20 3
all 21
imp 22 3
* 8 0
+ 6 24
* 8 14
+ 12 26
= 25 27
imp 28 3
all 29
imp 30 3
imp 31 3
all 32
imp 33 3
imp 23 34
imp 34 23
imp 36 3
imp 35 37
imp 38 3
imp 4 39
all 40
all 41
all 42
all 43"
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
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 25 5
imp 91 86
all 92
imp 93 86
s 17
+ 95 1
= 96 6
imp 97 86
all 98
imp 99 86
imp 94 100
all 101
all 102
= 1 0
imp 104 86
s 1
= 5 106
imp 107 86
all 108
imp 109 86
imp 105 110
all 111
imp 94 86
= 8 17
imp 114 86
all 115
imp 116 86
imp 113 117
all 118
all 119
= 8 0
imp 121 104
all 122
all 123
v n3
+ 125 1
= 126 17
imp 127 86
all 128
imp 129 86
* 17 106
* 5 106
= 131 132
imp 133 37
imp 130 134
all 135
all 136
all 137
all 134
all 139
all 140
= 5 0
imp 142 86
v n5
* 125 144
* 125 17
* 146 5
+ 145 147
v n4
* 125 149
* 146 1
+ 150 151
= 148 152
imp 153 86
all 154
imp 155 86
imp 156 86
all 157
imp 158 86
+ 144 66
+ 149 67
= 160 161
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
imp 167 86
imp 159 168
imp 143 169
all 170
all 171
all 172
all 173
* 144 5
+ 149 175
* 144 1
+ 125 177
= 176 178
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
imp 184 86
* 17 149
* 17 144
* 187 5
+ 186 188
* 17 125
* 187 1
+ 190 191
= 189 192
imp 193 86
all 194
imp 195 86
imp 196 86
all 197
imp 198 86
imp 185 199
all 200
all 201
all 202
all 203
imp 168 159
hyp
= 17 0
imp 207 86
v n6
* 149 209
* 149 17
* 211 5
+ 210 212
* 149 144
* 211 1
+ 214 215
= 213 216
imp 217 86
all 218
imp 219 86
imp 220 86
all 221
imp 222 86
+ 209 66
+ 144 67
= 224 225
imp 226 86
all 227
imp 228 86
imp 229 86
all 230
imp 231 86
imp 223 232
imp 208 233
v n7
* 125 235
+ 236 147
* 125 209
+ 238 151
= 237 239
imp 240 86
all 241
imp 242 86
imp 243 86
all 244
imp 245 86
+ 235 66
+ 209 67
= 247 248
imp 249 86
all 250
imp 251 86
imp 252 86
all 253
imp 254 86
imp 246 255
imp 143 256
all 257
v n8
* 125 259
+ 260 147
= 261 152
imp 262 86
all 263
imp 264 86
imp 265 86
all 266
imp 267 86
+ 259 66
= 269 161
imp 270 86
all 271
imp 272 86
imp 273 86
all 274
imp 275 86
imp 268 276
imp 143 277
all 278
all 279
spec 173 125 206
spec 280 17 281
spec 258 5 282
spec 234 1 283
mp 143 284 206
mp 159 285 206
intro 286
mp 169 206 287
* 125 5
+ 209 289
* 125 1
+ 144 291
= 290 292
imp 293 86
all 294
imp 295 86
imp 296 86
all 297
imp 298 86
* 17 209
* 190 5
+ 300 301
* 190 1
+ 187 303
= 302 304
imp 305 86
all 306
imp 307 86
imp 308 86
all 309
imp 310 86
imp 299 311
* 149 5
+ 235 313
* 149 1
+ 125 315
= 314 316
imp 317 86
all 318
imp 319 86
imp 320 86
all 321
imp 322 86
* 17 235
* 186 5
+ 324 325
* 186 1
+ 190 327
= 326 328
imp 329 86
all 330
imp 331 86
imp 332 86
all 333
imp 334 86
imp 323 335
all 336
spec 203 1 206
spec 202 125 338
spec 337 17 339
spec 312 5 340
mp 168 341 206
intro 342
mp 205 288 343
intro 344
intro 345
gen 346
gen 347
gen 348
gen 349
intro 350
* 238 5
+ 145 352
* 238 1
+ 150 354
= 353 355
imp 356 86
all 357
imp 358 86
imp 359 86
all 360
imp 361 86
* 149 235
* 363 5
+ 210 364
* 363 1
+ 214 366
= 365 367
imp 368 86
all 369
imp 370 86
imp 371 86
all 372
imp 373 86
* 238 17
+ 145 375
= 376 355
imp 377 86
all 378
imp 379 86
spec 372 5 206
spec 378 1 206
= 376 1
* 17 176
* 209 17
+ 144 385
* 125 386
= 387 1
* 17 178
* 209 5
+ 149 390
* 125 391
= 392 1
* 1 187
+ 394 190
+ 150 352
= 1 396
= 396 1
+ 190 394
+ 150 1
+ 1 150
= 400 401
spec 15 190 206
spec 402 394 403
= 396 400
= 352 1
* 1 144
* 17 407
* 5 209
* 125 409
= 410 1
* 1 17
* 412 144
* 5 125
* 414 1
* 5 291
= 415 416
spec 83 1 206
spec 82 17 418
spec 417 144 419
* 67 144
* 289 209
* 1 209
= 422 423
* 1 125
= 291 425
spec 63 17 206
spec 426 1 427
refl 421
law 429
subst 424 67 412 428 430
= 1 422
* 289 1
* 125 56
= 433 434
* 313 1
* 149 56
= 436 437
all 438
spec 83 17 206
spec 439 1 440
spec 435 144 441
subst 432 421 408 442 430
subst 411 421 413 431 443
subst 411 413 394 420 444
* 17 177
* 125 390
= 447 291
* 209 1
= 449 423
spec 63 144 206
spec 450 1 451
refl 446
law 453
subst 448 177 407 452 454
* 125 449
= 354 456
spec 439 144 440
spec 457 1 458
subst 406 446 408 455 459
subst 406 408 394 445 460
refl 192
law 462
subst 405 191 394 461 463
subst 398 399 395 404 464
subst 397 192 395 465 463
+ 407 125
* 17 467
+ 409 149
* 125 469
= 470 1
+ 408 190
+ 410 150
= 473 401
refl 472
law 475
subst 474 408 394 445 476
+ 409 1
* 125 478
+ 410 291
= 479 480
* 149 8
+ 313 315
= 482 483
all 484
spec 71 17 206
spec 485 407 486
spec 481 125 487
subst 471 472 395 477 488
= 392 291
= 391 1
+ 125 407
+ 149 1
+ 1 149
= 493 494
spec 15 125 206
spec 495 407 496
= 391 493
refl 178
law 499
subst 498 177 407 452 500
subst 491 492 467 497 501
refl 389
law 503
subst 490 178 467 502 504
subst 393 468 395 489 505
subst 393 395 192 466 506
= 387 291
refl 384
law 509
subst 508 176 178 206 510
subst 388 389 192 507 511
* 5 187
+ 513 186
= 1 387
* 5 144
+ 516 149
* 17 517
+ 300 144
* 125 519
= 520 1
* 17 516
+ 522 186
* 125 300
+ 524 145
+ 1 145
= 525 526
= 524 1
* 5 17
* 529 144
* 17 291
= 303 531
all 435
spec 83 5 206
spec 533 17 534
spec 532 144 535
* 66 144
* 146 209
= 538 423
spec 426 5 427
refl 537
law 541
subst 539 66 529 540 542
= 1 538
* 125 67
= 151 545
spec 439 5 440
spec 546 144 547
subst 544 537 522 548 542
subst 528 537 530 543 549
subst 528 530 513 536 550
refl 523
law 552
subst 527 522 513 551 553
+ 300 1
* 125 555
+ 524 291
= 556 557
spec 485 516 486
spec 558 149 559
subst 521 523 514 554 560
= 386 1
+ 149 516
+ 144 1
+ 1 144
= 564 565
spec 15 149 206
spec 566 516 567
= 386 564
spec 450 5 451
refl 176
law 571
subst 569 175 516 570 572
subst 562 563 517 568 573
subst 508 176 517 574 510
subst 388 518 514 561 575
subst 515 384 514 576 510
+ 186 513
+ 145 1
= 579 526
spec 15 186 206
spec 580 513 581
= 376 579
= 375 1
* 17 175
* 125 385
= 586 291
refl 585
law 588
subst 587 175 516 570 589
spec 457 5 458
subst 584 585 522 590 591
subst 584 522 513 551 592
refl 189
law 594
subst 583 188 513 593 595
subst 383 578 514 582 596
subst 383 514 384 577 597
subst 383 384 192 512 598
mp 193 382 599
intro 600
mp 380 381 601
intro 602
mp 374 206 603
intro 604
gen 605
mp 181 206 606
intro 607
dne 608
mp 362 206 609
intro 610
gen 611
mp 184 206 612
intro 613
dne 614
intro 615
gen 616
gen 617
gen 618
gen 619
mp 204 351 620
intro 621
+ 209 315
= 314 623
imp 624 86
all 625
imp 626 86
imp 627 86
all 628
imp 629 86
+ 209 146
= 631 292
imp 632 86
all 633
imp 634 86
spec 628 5 206
spec 633 1 206
= 149 106
imp 638 86
all 639
= 125 0
imp 641 86
spec 111 125 206
mp 642 643 206
+ 144 289
= 631 645
* 631 106
* 645 106
= 647 648
* 149 125
+ 235 650
* 651 106
+ 209 211
* 653 106
= 652 654
= 651 653
imp 655 656
* 144 149
+ 259 658
* 659 106
= 660 132
= 659 5
imp 661 662
all 663
spec 140 631 206
spec 664 645 665
spec 657 1 666
* 651 1
* 653 1
= 668 669
* 651 144
= 671 1
* 650 17
+ 210 673
* 645 149
* 144 235
* 658 125
+ 676 677
= 678 1
* 650 5
+ 214 680
* 144 209
* 658 17
+ 682 683
= 684 1
* 5 150
+ 686 214
* 653 144
= 1 688
= 688 1
+ 414 144
* 691 149
+ 186 209
* 693 144
= 694 1
* 414 149
+ 696 658
* 186 144
* 209 144
+ 698 699
= 700 1
+ 686 658
* 17 214
+ 703 699
+ 703 1
= 704 705
spec 450 149 451
refl 702
law 708
subst 706 658 214 707 709
+ 1 699
= 700 711
* 17 315
= 327 713
spec 533 125 534
spec 714 149 715
refl 697
law 717
subst 712 696 686 716 718
subst 701 702 687 710 719
* 693 1
+ 327 449
= 721 722
+ 145 5
* 724 1
* 145 1
+ 726 56
= 725 727
all 728
spec 77 414 206
spec 729 144 730
spec 723 149 731
subst 695 697 687 720 732
= 688 407
= 653 1
+ 144 414
+ 209 1
+ 1 209
= 737 738
spec 15 144 206
spec 739 414 740
= 653 737
* 1 149
= 315 743
spec 63 125 206
spec 744 5 745
refl 645
law 747
subst 742 289 414 746 748
subst 735 736 691 741 749
refl 675
law 751
subst 734 645 691 750 752
subst 690 692 687 733 753
subst 689 675 687 754 752
+ 214 686
+ 682 1
+ 1 682
= 757 758
spec 15 214 206
spec 759 686 760
= 684 757
= 683 1
* 150 5
* 214 17
= 765 1
* 5 149
* 125 767
* 149 187
= 769 1
* 289 149
* 211 144
= 772 407
refl 771
law 774
subst 773 289 414 746 775
= 1 772
* 149 67
= 215 778
* 175 1
* 144 56
= 780 781
all 782
spec 83 125 206
spec 783 5 784
spec 779 149 785
subst 777 771 768 786 775
subst 770 771 696 776 787
subst 770 696 686 716 788
* 125 313
* 144 17
* 149 791
= 792 315
= 177 407
spec 63 149 206
spec 794 5 795
refl 790
law 797
subst 793 313 767 796 798
* 214 1
* 149 177
= 800 801
spec 783 149 784
spec 802 5 803
subst 766 790 768 799 804
subst 766 768 686 789 805
= 683 412
spec 794 125 795
refl 680
law 809
subst 807 650 150 808 810
subst 763 764 686 806 811
refl 681
law 813
subst 762 680 686 812 814
subst 685 756 687 761 815
subst 685 687 675 755 816
subst 679 681 675 817 206
* 17 150
+ 819 210
= 1 678
+ 210 819
+ 676 1
+ 1 676
= 823 824
spec 15 210 206
spec 825 819 826
= 678 823
= 677 1
* 150 17
* 214 125
= 831 1
* 125 186
* 149 145
= 834 1
* 190 149
* 150 1
* 125 315
= 837 838
spec 439 125 440
spec 839 149 840
* 146 149
* 650 144
= 843 407
spec 744 17 745
refl 842
law 846
subst 844 146 190 845 847
= 1 843
* 650 1
* 149 291
= 850 851
spec 783 17 784
spec 852 149 853
subst 849 842 833 854 847
subst 835 842 836 848 855
subst 835 836 819 841 856
* 125 211
* 144 125
* 149 859
= 860 315
spec 794 17 795
refl 858
law 863
subst 861 211 186 862 864
spec 802 17 803
subst 832 858 833 865 866
subst 832 833 819 857 867
= 677 425
refl 673
law 870
subst 869 650 150 808 871
subst 829 830 819 868 872
refl 674
law 874
subst 828 673 819 873 875
subst 679 822 820 827 876
subst 821 674 820 877 875
+ 190 209
* 879 149
+ 150 235
* 881 144
= 882 1
* 209 149
+ 836 884
* 150 144
* 235 144
+ 886 887
= 888 1
+ 819 884
* 125 214
+ 891 887
+ 891 1
= 892 893
* 235 1
* 1 235
= 895 896
spec 63 209 206
spec 897 149 898
refl 890
law 900
subst 894 884 210 899 901
+ 1 887
= 888 903
refl 885
law 905
subst 904 836 819 841 906
subst 889 890 820 902 907
* 881 1
+ 837 895
= 909 910
+ 214 5
* 912 1
+ 800 56
= 913 914
all 915
spec 77 190 206
spec 916 209 917
spec 911 149 918
subst 883 885 820 908 919
= 671 407
= 651 1
+ 209 190
+ 235 1
+ 1 235
= 924 925
spec 15 209 206
spec 926 190 927
= 651 924
refl 631
law 930
subst 929 146 190 845 931
subst 922 923 879 928 932
* 631 149
refl 934
law 935
subst 921 631 879 933 936
subst 672 880 820 920 937
subst 672 820 674 878 938
subst 672 674 675 818 939
subst 670 149 106 206 940
mp 649 667 941
mp 646 206 942
intro 943
gen 944
mp 640 644 945
intro 946
dne 947
mp 162 637 948
intro 949
mp 635 636 950
intro 951
mp 630 206 952
intro 953
gen 954
mp 155 206 955
intro 956
dne 957
mp 299 206 958
intro 959
gen 960
mp 158 206 961
intro 962
dne 963
intro 964
intro 965
gen 966
gen 967
gen 968
gen 969
mp 174 622 970
intro 971
imp 130 86
= 1 17
= 132 131
= 25 125
imp 976 86
all 977
imp 978 86
= 126 149
imp 980 86
all 981
imp 982 86
* 125 106
= 131 984
= 17 125
imp 985 986
imp 983 987
= 493 17
imp 989 86
all 990
imp 991 86
= 984 132
= 125 5
imp 993 994
imp 992 995
all 996
spec 137 5 206
spec 997 17 998
spec 988 1 999
= 493 5
imp 1001 86
all 1002
imp 1003 86
imp 1004 86
= 8 149
imp 1006 86
all 1007
imp 1008 86
imp 1005 1009
spec 119 17 206
spec 1010 5 1011
mp 973 1012 206
mp 979 1000 1013
* 125 6
= 1 1015
refl 131
law 1017
subst 1016 131 132 206 1018
mp 975 1014 1019
refl 5
law 1021
subst 974 5 17 1020 1022
mp 37 206 1023
intro 1024
= 493 125
imp 1026 86
all 1027
imp 1028 86
= 984 131
= 125 17
imp 1030 1031
imp 1029 1032
= 564 17
imp 1034 86
all 1035
imp 1036 86
* 149 106
= 1038 132
= 149 5
imp 1039 1040
imp 1037 1041
all 1042
spec 137 17 206
spec 1043 5 1044
spec 1033 1 1045
mp 130 1046 206
mp 133 1047 206
mp 37 206 1048
intro 1049
mp 973 1025 1050
intro 1051
dne 1052
intro 1053
gen 1054
gen 1055
gen 1056
mp 141 972 1057
intro 1058
* 1 6
= 1060 0
= 149 1
= 149 493
= 1 5
refl 1
law 1065
subst 1064 1 0 206 1066
+ 149 0
= 1 1068
+ 125 0
add0 125
law 1071
refl 1070
law 1073
subst 1069 1070 125 1072 1074
subst 1063 0 1 1067 1075
subst 1062 126 17 206 1076
intro 1077
+ 61 1
= 1079 0
+ 529 1
= 1081 0
imp 1082 104
spec 123 61 206
spec 1083 1 1084
+ 529 5
= 1086 1
* 5 95
= 1 1088
mulS 1 5
law 1090
refl 1060
law 1092
subst 1089 1060 1079 1091 1093
subst 1087 1060 0 206 1094
mp 1080 1085 1095
mp 104 1078 1096
intro 1097
+ 1015 1060
+ 1015 0
= 1099 1100
+ 1 1088
+ 1 0
= 1102 1103
= 1088 0
imp 1104 1105
s 125
* 17 1107
+ 1 1108
= 1109 13
= 1108 5
imp 1110 1111
all 1112
spec 46 1060 206
spec 1113 0 1114
spec 1106 1015 1115
* 149 95
+ 1117 1088
= 1118 1
* 126 6
+ 149 5
* 1121 95
= 1122 1
* 17 6
* 125 95
= 1125 1
+ 1117 0
= 1 1127
add0 1015
law 1129
refl 1100
law 1131
subst 1128 1100 1015 1130 1132
= 1 1117
refl 1015
law 1135
subst 1134 1015 1124 206 1136
subst 1126 1015 1100 1133 1137
* 1 95
= 1122 1139
refl 1120
law 1141
subst 1140 126 17 206 1142
subst 1123 1124 1100 1138 1143
+ 414 125
+ 61 1145
+ 1 1146
= 1 1122
+ 1 125
+ 51 5
* 1149 1150
+ 5 149
+ 51 17
* 1152 1153
= 1154 1
+ 1 61
+ 1156 1145
+ 5 529
+ 1158 1
+ 5 1081
= 1159 1160
spec 23 1 206
spec 22 61 1162
spec 1161 1145 1163
* 1 1150
* 125 1150
+ 1165 1166
* 5 1153
* 149 1153
+ 1168 1169
= 1170 1
+ 1156 1166
+ 1158 1169
= 1173 1159
= 1169 1
+ 125 414
spec 495 414 496
* 125 51
+ 1178 289
* 149 51
+ 1180 211
= 1181 1
+ 125 289
+ 149 211
= 1184 493
refl 1183
law 1186
subst 1185 289 414 746 1187
+ 1 211
= 1181 1189
spec 53 125 206
refl 1179
law 1192
subst 1190 1178 125 1191 1193
subst 1182 1183 1176 1188 1194
+ 51 1
* 149 1196
+ 1180 315
= 1197 1198
* 144 8
+ 175 177
= 1200 1201
all 1202
spec 71 125 206
spec 1203 51 1204
spec 1199 5 1205
subst 1175 1179 1176 1195 1206
subst 1175 1176 1145 1177 1207
refl 1172
law 1209
subst 1174 1166 1145 1208 1210
+ 1 1169
= 1170 1212
= 1168 1
+ 52 61
* 5 51
+ 1216 529
+ 1 529
= 1217 1218
spec 53 1 206
refl 1215
law 1221
subst 1219 52 1 1220 1222
* 5 1196
+ 1216 56
= 1224 1225
spec 71 1 206
spec 70 51 1227
spec 1226 5 1228
subst 1214 1215 1156 1223 1229
refl 1167
law 1231
subst 1213 1165 1156 1230 1232
subst 1171 1172 1157 1211 1233
* 1152 1
+ 56 315
= 1235 1236
spec 77 1 206
spec 76 125 1238
spec 1237 1150 1239
subst 1155 1167 1157 1234 1240
subst 1155 1157 1147 1164 1241
* 1149 6
* 1152 95
= 1244 1235
= 95 1
+ 5 51
= 25 42
spec 15 5 206
spec 1248 51 1249
+ 17 51
= 1 1251
= 1251 1
+ 5 0
s 1254
+ 17 0
s 1256
= 1257 106
add0 5
law 1259
refl 1255
law 1261
subst 1258 1254 5 1260 1262
addS 5 0
law 1264
subst 1253 1255 6 1263 1265
refl 1247
law 1267
subst 1252 1247 6 1266 1268
subst 1246 1247 1150 1250 1269
refl 1243
law 1271
subst 1245 6 1150 1270 1272
spec 495 1 496
subst 1140 126 1149 1274 1142
subst 1123 1243 1151 1273 1275
subst 1123 1151 1147 1242 1276
subst 1148 1120 1147 1277 1142
+ 1145 1156
+ 186 149
+ 1280 1158
= 1281 1
+ 61 125
+ 1 1283
+ 414 1284
+ 529 149
+ 5 1286
+ 186 1287
= 1288 1
+ 414 1283
+ 1 1290
+ 186 1286
+ 5 1292
= 1293 8
+ 186 1081
+ 186 1
+ 529 1296
= 1295 1297
+ 145 8
+ 5 579
= 1299 1300
all 1301
spec 34 414 206
spec 1302 61 1303
spec 1298 125 1304
refl 1291
law 1306
subst 1294 1290 1146 1305 1307
+ 186 8
+ 5 1296
= 1309 1310
spec 1302 1 1303
spec 1311 1283 1312
subst 1289 1291 1147 1308 1313
+ 125 1156
+ 414 1315
+ 149 1158
+ 186 1317
= 1318 1296
= 1317 1
+ 125 61
+ 1 1321
+ 149 529
+ 5 1323
= 1324 8
spec 495 61 496
refl 1322
law 1327
subst 1325 1321 1283 1326 1328
+ 149 8
+ 5 493
= 1330 1331
+ 144 8
+ 5 564
= 1333 1334
all 1335
spec 34 125 206
spec 1336 1 1337
spec 1332 61 1338
subst 1320 1322 1284 1329 1339
refl 1316
law 1341
subst 1319 1315 1284 1340 1342
+ 1280 1
+ 186 493
= 1344 1345
+ 724 1
= 1347 1299
all 1348
spec 23 414 206
spec 1349 125 1350
spec 1346 1156 1351
subst 1282 1316 1285 1343 1352
subst 1282 1285 1147 1314 1353
+ 1145 1060
+ 1280 1088
= 1356 1344
= 1088 1
= 1088 56
subst 1359 6 1150 1270 1093
subst 1358 1165 1156 1230 1360
refl 1355
law 1362
subst 1357 1060 1156 1361 1363
= 1118 1102
= 1117 1
= 1117 315
subst 1367 6 1150 1270 1136
subst 1366 1166 1145 1208 1368
refl 1099
law 1370
subst 1365 1015 1145 1369 1371
subst 1119 1355 1279 1364 1372
subst 1119 1279 1147 1354 1373
subst 1119 1147 1120 1278 1374
subst 1119 1120 1100 1144 1375
mp 1101 1116 1376
mp 1061 1098 1377
mp 1031 206 1378
intro 1379
gen 1380
mp 129 206 1381
intro 1382
dne 1383
intro 1384
intro 1385
gen 1386
gen 1387
gen 1388
mp 138 1059 1389
intro 1390
+ 5 106
= 1392 0
= 106 0
imp 1393 1394
imp 122 1395
all 1396
= 1103 0
= 0 0
imp 1398 1399
ind 122
refl 0
law 1402
intro 1403
mp 1400 1401 1404
= 9 0
nz 8
law 1407
s 18
= 1409 1
+ 17 6
= 1 1411
addS 5 1
law 1413
refl 1392
law 1415
subst 1412 1392 9 1414 1416
subst 1410 1392 0 206 1417
mp 1406 1408 1418
intro 1419
dne 1420
intro 1421
intro 1422
gen 1423
mp 1397 1405 1424
gen 1425
mp 124 1391 1426
intro 1427
= 96 5
imp 1429 86
all 1430
imp 1431 86
imp 1432 86
= 8 95
imp 1434 86
all 1435
imp 1436 86
imp 1433 1437
all 1438
imp 119 1439
all 1440
imp 89 86
imp 121 86
all 1443
imp 1444 86
imp 1442 1445
all 1446
ind 119
spec 89 1 206
mp 89 206 1449
intro 1450
dne 1451
intro 1452
gen 1453
mp 1447 1448 1454
spec 111 1 206
mp 105 1456 206
= 25 1107
imp 1458 86
all 1459
imp 1460 86
s 149
= 8 1462
imp 1463 86
all 1464
imp 1465 86
subst 974 5 106 206 1022
= 8 125
imp 1468 86
all 1469
imp 1470 86
spec 102 1 206
spec 101 17 1472
= 126 5
imp 1474 86
all 1475
imp 1476 86
imp 1477 86
spec 1010 1 206
+ 1107 1
= 1480 17
imp 1481 86
all 1482
imp 1483 86
+ 1462 1
= 1485 5
imp 1486 86
all 1487
imp 1488 86
= 1485 6
imp 1490 86
all 1491
imp 1492 86
imp 1004 1493
spec 102 17 206
spec 1494 1 1495
mp 1477 1496 206
subst 1489 106 5 1467 1497
mp 1484 206 1498
intro 1499
mp 1478 1479 1500
mp 1471 1473 1501
subst 1466 106 5 1467 1502
mp 1461 206 1503
intro 1504
gen 1505
mp 109 1457 1506
intro 1507
dne 1508
mp 1437 206 1509
intro 1510
= 8 1107
imp 1512 86
all 1513
imp 1514 86
spec 89 6 206
subst 1515 0 1 1067 1516
mp 1437 206 1517
intro 1518
mp 105 1511 1519
intro 1520
dne 1521
intro 1522
gen 1523
intro 1524
gen 1525
mp 1441 1455 1526
mp 120 1428 1527
intro 1528
imp 1394 86
= 6 106
imp 1531 86
all 1532
imp 1533 86
imp 1530 1534
imp 111 1535
all 1536
imp 1399 86
= 0 106
imp 1539 86
all 1540
imp 1541 86
imp 1538 1542
ind 111
mp 1399 206 1403
intro 1545
dne 1546
intro 1547
mp 1543 1544 1548
= 106 106
spec 1532 1 206
refl 106
law 1552
mp 1550 1551 1553
intro 1554
intro 1555
intro 1556
gen 1557
mp 1537 1549 1558
mp 112 1529 1559
intro 1560
= 1480 95
imp 1562 86
all 1563
imp 1564 86
spec 1563 1 206
+ 1107 5
= 1567 106
+ 125 5
= 1 1569
refl 25
law 1571
subst 1570 25 5 206 1572
subst 974 5 25 1573 1022
= 1567 1
+ 51 42
s 25
s 1569
= 1 1578
= 1578 1
+ 42 51
+ 5 125
+ 1582 51
= 1583 1
+ 1 1153
+ 5 1196
+ 51 8
= 1586 1587
spec 34 1 206
spec 33 51 1589
spec 1588 17 1590
+ 1 1251
+ 125 51
+ 5 1593
= 1594 8
= 126 1149
spec 15 17 206
spec 1596 51 1597
refl 1592
law 1599
subst 1595 1251 1153 1598 1600
+ 1582 1
+ 5 126
= 1602 1603
spec 22 17 1162
spec 1604 51 1605
subst 1584 1592 1585 1601 1606
subst 1584 1585 1576 1591 1607
s 42
= 1 1583
+ 42 0
s 1611
+ 1582 0
s 1613
= 1614 106
add0 42
law 1616
refl 1612
law 1618
subst 1615 1611 42 1617 1619
addS 42 0
law 1621
subst 1584 1612 1609 1620 1622
refl 1581
law 1624
subst 1610 1581 1609 1623 1625
= 1578 106
spec 1596 1 1597
refl 1577
law 1629
subst 1627 25 42 1628 1630
subst 1580 1609 1581 1626 1631
subst 1580 1581 1576 1608 1632
subst 1579 1577 1576 1633 1630
+ 1153 1
+ 51 125
+ 1636 5
= 1637 1
+ 51 25
+ 51 1569
= 1640 1196
refl 1639
law 1642
subst 1641 25 42 1628 1643
+ 1636 1
+ 51 126
= 1645 1646
+ 1150 1
= 1648 1587
all 1649
spec 23 51 206
spec 1650 17 1651
spec 1647 1 1652
subst 1638 1639 1576 1644 1653
= 1567 13
= 1107 1
= 1 1593
= 1593 1
s 1070
= 1659 106
add0 17
law 1661
refl 1257
law 1663
subst 1660 1256 17 1662 1664
addS 17 0
law 1666
subst 1658 1257 95 1665 1667
refl 1251
law 1669
subst 1657 1251 95 1668 1670
subst 1656 1251 1153 1598 1671
refl 96
law 1673
subst 1655 95 1153 1672 1674
subst 1575 1635 1576 1654 1675
subst 1575 1576 1577 1634 1676
subst 1568 25 5 1574 1677
mp 97 1566 1678
intro 1679
mp 1565 206 1680
intro 1681
gen 1682
mp 93 206 1683
intro 1684
dne 1685
intro 1686
gen 1687
gen 1688
mp 103 1561 1689
intro 1690
spec 87 1 206
spec 3 1 206
mp 3 1692 1693
intro 1694
gen 1695
mp 90 1691 1696
intro 1697
* 66 106
* 17 132
= 1699 1700
imp 81 1701
all 1702
* 56 0
* 1 0
* 5 1705
= 1704 1706
ind 81
* 66 0
= 1709 1
= 0 1
* 5 0
* 17 0
= 1713 67
= 1 1712
mul0 1
law 1716
refl 1705
law 1718
subst 1715 1705 0 1717 1719
refl 1712
law 1721
subst 1714 0 1705 1720 1722
= 1 1713
mul0 5
law 1725
subst 1724 1712 0 1726 1722
subst 1711 1712 1706 1723 1727
mul0 56
law 1729
subst 1710 0 1706 1728 1730
mp 1707 1708 1731
* 146 6
= 1733 1
+ 79 66
+ 147 146
= 1736 1
+ 80 66
* 125 66
+ 1739 146
= 1740 1
+ 56 5
* 17 1742
+ 66 17
* 125 1744
= 1745 291
= 1 1124
mulS 5 1
law 1748
refl 132
law 1750
subst 1747 132 1742 1749 1751
refl 1743
law 1753
subst 1746 1742 132 1752 1754
= 1 1745
+ 66 1
* 125 1757
+ 1739 291
= 1758 1759
spec 485 56 486
spec 1760 5 1761
subst 1756 1743 1738 1762 1754
subst 1741 1743 1700 1755 1763
+ 1 146
= 1736 1765
refl 1735
law 1767
subst 1766 79 80 206 1768
subst 1737 1738 1700 1764 1769
mulS 66 1
law 1771
subst 1734 1735 1700 1770 1772
intro 1773
gen 1774
mp 1703 1732 1775
gen 1776
gen 1777
mp 84 1698 1778
intro 1779
+ 125 17
* 1781 5
= 1782 1
* 1 18
* 5 1781
= 1785 1
+ 412 61
+ 414 529
= 1788 1
+ 67 61
+ 289 529
+ 289 1
= 1791 1792
spec 63 1 206
spec 62 5 1794
refl 1790
law 1796
subst 1793 61 56 1795 1797
= 1788 1218
spec 62 17 1794
refl 1787
law 1801
subst 1799 412 67 1800 1802
subst 1789 1790 74 1798 1803
* 5 126
+ 414 56
= 1805 1806
spec 70 17 1227
spec 1807 5 1808
subst 1786 1787 74 1804 1809
* 1781 1
* 1 1781
= 1811 1812
spec 63 18 206
spec 1813 1 1814
subst 1783 1784 74 1810 1815
gen 1816
gen 1817
gen 1818
mp 78 1780 1819
intro 1820
* 17 1392
+ 66 131
= 1822 1823
imp 69 1824
all 1825
* 5 1103
+ 56 1712
= 1827 1828
ind 69
* 17 1254
= 1831 1
= 66 1
+ 56 0
+ 66 0
= 1835 1757
refl 1834
law 1837
subst 1836 0 1712 1727 1838
= 1 1835
add0 56
law 1841
subst 1840 1834 56 1842 1838
subst 1833 1834 1828 1839 1843
= 1831 67
add0 1
law 1846
refl 1827
law 1848
subst 1845 1103 1 1847 1849
subst 1832 56 1828 1844 1850
mp 1829 1830 1851
* 125 1411
= 1853 1
* 17 9
* 125 1409
= 1856 1
+ 65 17
* 125 18
+ 1859 125
= 1860 1
+ 68 17
+ 146 289
+ 1863 125
= 1864 1
+ 67 17
+ 66 1866
+ 289 125
+ 146 1868
+ 146 1
= 1869 1870
mulS 17 1
law 1872
subst 1016 131 1866 1873 1018
refl 1867
law 1875
subst 1871 1866 131 1874 1876
+ 1863 1
+ 146 1792
= 1878 1879
+ 650 5
+ 1881 1
+ 650 8
= 1882 1883
all 1884
spec 23 66 206
spec 1885 67 1886
spec 1880 17 1887
subst 1865 1867 1823 1877 1888
= 1860 1149
refl 1858
law 1891
subst 1890 65 68 206 1892
subst 1861 1862 1823 1889 1893
mulS 17 8
law 1895
subst 1857 1858 1823 1894 1896
= 1853 291
refl 1822
law 1899
subst 1898 1392 9 1414 1900
subst 1854 1855 1823 1897 1901
intro 1902
gen 1903
mp 1826 1852 1904
gen 1905
gen 1906
mp 72 1821 1907
intro 1908
* 106 5
= 132 1910
imp 62 1911
all 1912
= 1705 48
ind 62
= 1712 1
* 0 5
= 1 1917
spec 49 1 206
refl 48
law 1920
subst 1918 48 0 1919 1921
subst 1916 0 48 1922 1717
mp 1914 1915 1923
= 1124 1
= 1744 1
+ 61 5
* 6 17
= 1 1928
spec 59 1 206
spec 58 5 1930
refl 1910
law 1932
subst 1929 1910 1927 1931 1933
= 1744 42
refl 1742
law 1936
subst 1935 56 61 206 1937
subst 1926 1927 1910 1934 1938
subst 1925 1742 1910 1939 1749
intro 1940
gen 1941
mp 1913 1924 1942
gen 1943
mp 64 1909 1944
intro 1945
* 6 106
+ 132 106
= 1947 1948
imp 58 1949
all 1950
* 106 0
+ 1705 0
= 1952 1953
ind 58
* 6 0
= 1956 1
+ 1712 0
= 1 1958
add0 1705
law 1960
refl 1953
law 1962
subst 1959 1953 1705 1961 1963
subst 1711 1705 1953 1964 1720
mul0 106
law 1966
subst 1957 0 1953 1965 1967
mp 1954 1955 1968
* 95 6
= 1970 1
+ 55 6
* 95 5
+ 1973 95
= 1974 1
+ 57 6
+ 66 5
+ 1977 95
= 1978 1
+ 57 5
s 1980
+ 1977 17
s 1982
= 1983 1
+ 1742 1
s 1985
+ 1744 5
s 1987
= 1988 1
+ 1742 106
+ 1744 6
+ 1 6
= 1991 1992
refl 1990
law 1994
subst 1993 1742 132 1752 1995
= 1 1991
addS 1742 1
law 1998
subst 1997 1990 1986 1999 1995
subst 1989 1990 1948 1996 2000
= 1983 106
+ 1977 1
+ 1757 5
= 2003 2004
+ 146 5
+ 2006 1
+ 1870 5
= 2007 2008
all 2009
spec 29 56 206
spec 2010 1 2011
spec 2005 5 2012
refl 1981
law 2014
subst 2002 1980 1985 2013 2015
subst 1984 1986 1948 2001 2016
addS 57 5
law 2018
subst 1979 1981 1948 2017 2019
+ 1 95
= 1974 2021
refl 1972
law 2023
subst 2022 55 57 206 2024
subst 1975 1976 1948 2020 2025
mulS 6 1
law 2027
subst 1971 1972 1948 2026 2028
intro 2029
gen 2030
mp 1951 1969 2031
gen 2032
mp 60 1946 2033
intro 2034
= 1216 1
+ 1705 1
+ 1712 5
= 2038 1
= 2038 13
refl 2037
law 2041
subst 2040 1705 0 1717 2042
subst 2039 2 1 1693 2043
mulS 1 0
law 2045
subst 2036 2037 1 2044 2046
gen 2047
mp 54 2035 2048
intro 2049
* 0 106
= 2051 0
imp 49 2052
all 2053
* 0 0
= 2055 0
ind 49
mul0 0
law 2058
mp 2056 2057 2059
* 0 6
= 2061 1
+ 48 0
+ 1917 0
= 2064 1
add0 48
law 2066
subst 2065 48 0 206 2067
mulS 0 1
law 2069
subst 2062 2063 0 2068 2070
intro 2071
gen 2072
mp 2054 2060 2073
mp 50 2050 2074
intro 2075
= 126 25
imp 2077 1031
= 493 8
imp 2079 1040
all 2080
spec 40 17 206
spec 2081 5 2082
spec 2078 1 2083
= 1569 1
= 1582 1
spec 15 1 206
spec 14 5 2087
subst 2086 13 8 2088 206
subst 2085 42 8 2089 1628
mp 36 2084 2090
intro 2091
gen 2092
gen 2093
gen 2094
mp 47 2076 2095
intro 2096
+ 17 106
= 2098 1392
imp 2099 37
imp 38 2100
all 2101
= 1254 1103
= 5 1
imp 2103 2104
ind 38
= 17 1
= 1256 1
subst 2108 1103 1 1847 206
= 1 1256
refl 1254
law 2111
subst 2110 1254 5 1260 2112
subst 2107 1254 1 2109 2113
intro 2114
mp 2105 2106 2115
= 1577 9
inj 25 8
law 2118
+ 125 6
= 2120 1
subst 2121 1392 9 1414 206
= 1 2120
addS 17 1
law 2124
refl 2098
law 2126
subst 2123 2098 1577 2125 2127
subst 1580 2098 9 2122 2128
mp 2117 2119 2129
mp 36 206 2130
intro 2131
intro 2132
gen 2133
mp 2102 2116 2134
gen 2135
gen 2136
mp 41 2097 2137
intro 2138
+ 125 18
= 2140 1
+ 1781 5
= 2142 1
+ 5 17
+ 2144 1
+ 17 125
+ 2146 1
+ 17 126
= 2147 2148
+ 1569 1
+ 125 8
= 2150 2151
all 2152
spec 23 5 206
spec 2153 17 2154
spec 2149 1 2155
= 2142 13
spec 1596 5 1597
refl 19
law 2159
subst 2157 18 2144 2158 2160
subst 2143 2145 31 2156 2161
= 1 2142
+ 1781 1
+ 125 25
= 2164 2165
+ 1121 1
= 2167 1330
all 2168
spec 23 17 206
spec 2169 5 2170
spec 2166 1 2171
subst 2163 19 20 2172 2160
subst 2141 19 31 2162 2173
gen 2174
gen 2175
gen 2176
mp 35 2139 2177
intro 2178
+ 17 13
+ 1569 17
= 1 2181
spec 2169 1 2170
spec 2152 5 2183
refl 26
law 2185
subst 2182 26 2180 2184 2186
= 2140 126
spec 1248 1 1249
refl 20
law 2190
subst 2188 8 13 2189 2191
subst 2141 2180 26 2187 2192
subst 2143 20 26 2193 2172
gen 2194
gen 2195
gen 2196
mp 30 2179 2197
intro 2198
+ 18 106
+ 17 1392
= 2200 2201
imp 21 2202
all 2203
+ 8 0
+ 5 1103
= 2205 2206
ind 21
+ 18 0
= 2209 1
= 18 25
= 1 1254
refl 1103
law 2213
subst 2212 1103 1 1847 2214
refl 8
law 2216
subst 2211 1 1103 2215 2217
add0 8
law 2219
subst 2210 8 2206 2218 2220
mp 2207 2208 2221
+ 1781 6
= 2223 1
s 19
s 2142
= 2226 1
s 20
s 2140
= 2229 1
+ 17 9
+ 125 1409
= 2232 126
refl 2231
law 2234
subst 2233 9 1392 1417 2235
= 1 2232
addS 17 8
law 2238
subst 2237 2231 2228 2239 2235
subst 2230 2231 2201 2236 2240
= 2226 106
refl 2225
law 2243
subst 2242 19 20 206 2244
subst 2227 2228 2201 2241 2245
addS 18 1
law 2247
subst 2224 2225 2201 2246 2248
intro 2249
gen 2250
mp 2204 2222 2251
gen 2252
gen 2253
mp 24 2199 2254
intro 2255
+ 106 5
= 1392 2257
imp 14 2258
all 2259
= 1103 2
ind 14
= 1254 1
+ 0 5
= 1 2264
refl 2
law 2266
subst 2265 2 1 1693 2267
subst 2263 1 2 2268 1847
mp 2261 2262 2269
= 1411 1
s 13
+ 6 17
= 1 2273
spec 11 1 206
spec 10 5 2275
refl 2257
law 2277
subst 2274 2257 2272 2276 2278
= 1409 106
refl 9
law 2281
subst 2280 8 13 206 2282
subst 1410 2272 2257 2279 2283
subst 2271 9 2257 2284 1414
intro 2285
gen 2286
mp 2260 2270 2287
gen 2288
mp 16 2256 2289
intro 2290
+ 6 106
s 1392
= 2292 2293
imp 10 2294
all 2295
+ 106 0
s 1103
= 2297 2298
ind 10
+ 6 0
= 2301 1
subst 1531 1 1103 2215 1553
add0 106
law 2304
subst 2302 106 2298 2303 2305
mp 2299 2300 2306
+ 95 6
= 2308 1
s 7
+ 95 5
s 2311
= 2312 1
s 9
s 1409
= 2315 106
refl 2314
law 2317
subst 2316 9 1392 1417 2318
= 2312 106
refl 2310
law 2321
subst 2320 7 9 206 2322
subst 2313 2314 2293 2319 2323
addS 6 1
law 2325
subst 2309 2310 2293 2324 2326
intro 2327
gen 2328
mp 2296 2307 2329
gen 2330
mp 12 2291 2331
intro 2332
+ 0 106
= 2334 106
imp 3 2335
all 2336
+ 0 0
= 2338 0
ind 3
add0 0
law 2341
mp 2339 2340 2342
+ 0 6
= 2344 1
s 2
s 2264
= 2347 106
refl 2346
law 2349
subst 2348 2 1 206 2350
addS 0 1
law 2352
subst 2345 2346 106 2351 2353
intro 2354
gen 2355
mp 2337 2343 2356
mp 4 2333 2357"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 = 0) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n0) + ((n2 * n3) * n4)) = ((n2 * n1) + ((n2 * n3) * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 * n4)) = (n1 + (n3 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n3 * n4)) = (n1 + (n3 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n0) + ((n2 * n3) * n4)) = ((n2 * n1) + ((n2 * n3) * n5))) → False)) → False) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 = 0) → False) → (((∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n0) + ((n2 * n3) * n4)) = ((n2 * n1) + ((n2 * n3) * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 * n4)) = (n1 + (n3 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n3 * n4)) = (n1 + (n3 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n0) + ((n2 * n3) * n4)) = ((n2 * n1) + ((n2 * n3) * n5)))))))))))) :=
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
