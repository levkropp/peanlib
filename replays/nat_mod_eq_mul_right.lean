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
v n2
* 0 17
+ 18 3
* 5 17
+ 20 7
= 19 21
imp 22 10
all 23
imp 24 10
imp 25 10
all 26
imp 27 10
imp 16 28
all 29
all 30
all 31
all 32"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
* 17 8
* 17 5
* 17 1
+ 45 46
= 44 47
all 48
all 49
all 50
* 18 1
+ 46 35
= 52 53
all 54
all 55
all 56
* 45 1
* 17 35
= 58 59
all 60
all 61
all 62
v n4
v n5
* 65 5
+ 64 66
v n3
* 65 1
+ 68 69
= 67 70
bot
imp 71 72
all 73
imp 74 72
imp 75 72
all 76
hyp
* 65 68
v n6
* 80 5
+ 79 81
* 64 68
* 80 1
+ 83 84
= 82 85
imp 86 72
all 87
imp 88 72
imp 89 72
all 90
imp 91 72
* 80 64
v n7
* 94 5
+ 93 95
* 65 64
* 94 1
+ 97 98
= 96 99
imp 100 72
all 101
imp 102 72
imp 103 72
all 104
imp 105 72
* 68 17
* 80 107
+ 79 108
= 109 85
imp 110 72
all 111
imp 112 72
spec 104 45 78
* 64 17
* 65 45
+ 115 116
* 65 46
+ 107 118
= 117 119
spec 111 46 78
= 109 1
* 67 17
* 80 17
+ 65 124
* 125 68
= 126 1
* 70 17
+ 64 81
* 129 68
= 130 1
* 17 65
* 1 132
* 17 68
+ 133 134
* 68 5
* 80 136
+ 83 137
= 1 138
= 138 1
+ 134 133
* 68 64
+ 142 1
+ 1 142
= 143 144
spec 15 134 78
spec 145 133 146
+ 134 118
+ 142 137
= 149 143
= 137 1
* 1 17
* 65 152
* 5 68
* 80 154
= 155 1
* 65 17
* 1 157
* 80 68
* 5 159
= 160 35
* 1 80
= 84 162
spec 42 65 78
spec 163 17 164
refl 158
law 166
subst 161 157 132 165 167
* 1 65
* 169 17
* 5 80
* 171 1
* 5 84
= 172 173
spec 62 1 78
spec 61 65 175
spec 174 17 176
* 69 17
* 81 68
* 1 68
= 179 180
spec 163 1 164
refl 178
law 183
subst 181 69 169 182 184
= 1 179
* 81 1
* 80 35
= 187 188
* 95 1
* 94 35
= 190 191
all 192
spec 62 65 78
spec 193 1 194
spec 189 17 195
subst 186 178 153 196 184
subst 156 178 170 185 197
subst 156 170 158 177 198
subst 156 158 133 168 199
= 137 84
* 68 1
= 202 180
spec 42 17 78
spec 203 1 204
refl 118
law 206
subst 201 46 152 205 207
subst 151 153 133 200 208
refl 148
law 210
subst 150 118 133 209 211
+ 1 137
= 138 213
* 64 1
* 1 64
= 215 216
spec 42 68 78
spec 217 17 218
refl 119
law 220
subst 214 107 134 219 221
subst 140 148 141 212 222
subst 140 141 135 147 223
subst 139 119 135 224 221
+ 169 68
* 226 17
+ 171 64
* 228 68
= 229 1
+ 170 107
* 171 68
+ 232 83
= 233 1
+ 133 107
* 68 80
* 5 236
+ 237 83
+ 237 1
= 238 239
refl 235
law 241
subst 240 107 134 219 242
+ 1 83
= 233 244
= 232 1
subst 246 158 133 168 177
refl 231
law 248
subst 245 170 133 247 249
subst 234 235 135 243 250
* 228 1
+ 172 215
= 252 253
* 17 94
+ 255 5
* 256 1
* 255 1
+ 258 35
= 257 259
all 260
spec 56 169 78
spec 261 68 262
spec 254 17 263
subst 230 231 135 251 264
= 130 180
= 129 1
+ 68 169
+ 64 1
+ 1 64
= 269 270
spec 15 68 78
spec 271 169 272
= 129 269
refl 70
law 275
subst 274 69 169 182 276
subst 267 268 226 273 277
refl 128
law 279
subst 266 70 226 278 280
subst 131 227 135 265 281
subst 131 135 119 225 282
= 126 180
refl 123
law 285
subst 284 67 70 78 286
subst 127 128 119 283 287
* 5 132
* 17 64
+ 289 290
= 1 126
* 5 65
+ 293 64
* 294 17
* 17 80
+ 296 65
* 297 68
= 298 1
* 293 17
+ 300 115
* 296 68
+ 302 79
= 303 1
+ 289 115
* 17 236
+ 306 79
+ 306 1
= 307 308
= 69 169
spec 42 64 78
spec 310 17 311
refl 305
law 313
subst 309 115 290 312 314
+ 1 79
= 303 316
= 302 1
* 5 157
* 17 159
= 320 46
refl 319
law 322
subst 321 157 132 165 323
* 296 1
* 17 84
= 325 326
* 136 1
* 68 35
= 328 329
all 330
spec 62 5 78
spec 331 65 332
spec 327 17 333
subst 318 319 289 324 334
refl 301
law 336
subst 317 300 289 335 337
subst 304 305 291 315 338
* 297 1
+ 325 69
= 340 341
* 68 94
+ 343 5
* 344 1
* 343 1
+ 346 35
= 345 347
all 348
spec 56 293 78
spec 349 64 350
spec 342 17 351
subst 299 301 291 339 352
= 125 1
+ 64 293
+ 65 1
+ 1 65
= 356 357
spec 15 64 78
spec 358 293 359
= 125 356
spec 163 5 164
refl 67
law 363
subst 361 66 293 362 364
subst 354 355 294 360 365
subst 284 67 294 366 286
subst 127 295 291 353 367
subst 292 123 291 368 286
+ 290 289
* 68 65
+ 371 1
+ 1 371
= 372 373
spec 15 290 78
spec 374 289 375
+ 290 116
+ 371 108
= 378 372
= 108 1
* 5 17
* 65 381
* 80 134
= 383 1
* 66 17
* 124 68
= 386 180
refl 385
law 388
subst 387 66 293 362 389
= 1 386
* 124 1
* 80 46
= 392 393
spec 193 5 194
spec 394 17 395
subst 391 385 382 396 389
subst 384 385 300 390 397
subst 384 300 319 334 398
subst 384 319 289 324 399
= 108 84
spec 203 5 204
refl 116
law 403
subst 401 45 381 402 404
subst 380 382 289 400 405
refl 377
law 407
subst 379 116 289 406 408
+ 1 108
= 109 410
refl 117
law 412
subst 411 115 290 312 413
subst 122 377 370 409 414
subst 122 370 291 376 415
subst 122 291 123 369 416
subst 122 123 119 288 417
mp 120 121 418
intro 419
mp 113 114 420
intro 421
mp 106 78 422
intro 423
gen 424
mp 74 78 425
intro 426
dne 427
mp 92 78 428
intro 429
gen 430
mp 77 78 431
intro 432
dne 433
intro 434
gen 435
gen 436
gen 437
gen 438
intro 439
s 1
* 45 441
* 5 441
* 17 443
= 442 444
imp 60 445
all 446
* 35 0
* 1 0
* 5 449
= 448 450
ind 60
* 45 0
= 453 1
= 0 1
* 5 0
* 17 0
= 457 46
= 1 456
mul0 1
law 460
refl 449
law 462
subst 459 449 0 461 463
refl 456
law 465
subst 458 0 449 464 466
= 1 457
mul0 5
law 469
subst 468 456 0 470 466
subst 455 456 450 467 471
mul0 35
law 473
subst 454 0 450 472 474
mp 451 452 475
* 107 6
= 477 1
+ 58 45
* 107 5
+ 480 107
= 481 1
+ 59 45
* 68 45
+ 484 107
= 485 1
+ 35 5
* 17 487
+ 45 17
* 68 489
= 490 202
* 17 6
= 1 492
mulS 5 1
law 494
refl 443
law 496
subst 493 443 487 495 497
refl 488
law 499
subst 491 487 443 498 500
= 1 490
+ 45 1
* 68 503
+ 484 202
= 504 505
* 64 8
* 64 5
+ 508 215
= 507 509
all 510
spec 50 17 78
spec 511 35 512
spec 506 5 513
subst 502 488 483 514 500
subst 486 488 444 501 515
+ 1 107
= 481 517
refl 479
law 519
subst 518 58 59 78 520
subst 482 483 444 516 521
mulS 45 1
law 523
subst 478 479 444 522 524
intro 525
gen 526
mp 447 476 527
gen 528
gen 529
mp 63 440 530
intro 531
+ 68 17
* 533 5
= 534 1
* 1 18
* 5 533
= 537 1
+ 152 40
+ 154 381
= 540 1
+ 46 40
+ 136 381
+ 136 1
= 543 544
spec 42 1 78
spec 41 5 546
refl 542
law 548
subst 545 40 35 547 549
+ 1 381
= 540 551
spec 41 17 546
refl 539
law 554
subst 552 152 46 553 555
subst 541 542 53 550 556
+ 68 1
* 5 558
+ 154 35
= 559 560
spec 50 1 78
spec 49 17 562
spec 561 5 563
subst 538 539 53 557 564
* 533 1
* 1 533
= 566 567
spec 42 18 78
spec 568 1 569
subst 535 536 53 565 570
gen 571
gen 572
gen 573
mp 57 532 574
intro 575
+ 5 441
* 17 577
* 17 441
+ 45 579
= 578 580
imp 48 581
all 582
+ 1 0
* 5 584
+ 35 456
= 585 586
ind 48
+ 5 0
* 17 589
= 590 1
= 45 1
+ 35 0
+ 45 0
= 594 503
refl 593
law 596
subst 595 0 456 471 597
= 1 594
add0 35
law 600
subst 599 593 35 601 597
subst 592 593 586 598 602
= 590 46
add0 1
law 605
refl 585
law 607
subst 604 584 1 606 608
subst 591 35 586 603 609
mp 587 588 610
+ 17 6
* 68 612
= 613 1
* 17 9
s 18
* 68 616
= 617 1
+ 44 17
* 68 18
+ 620 68
= 621 1
+ 47 17
+ 107 136
+ 624 68
= 625 1
+ 46 17
+ 45 627
+ 136 68
+ 107 629
+ 107 1
= 630 631
* 68 6
= 1 633
mulS 17 1
law 635
refl 579
law 637
subst 634 579 627 636 638
refl 628
law 640
subst 632 627 579 639 641
+ 624 1
+ 107 544
= 643 644
+ 83 5
+ 646 1
+ 83 8
= 647 648
all 649
spec 23 45 78
spec 650 46 651
spec 645 17 652
subst 626 628 580 642 653
+ 1 68
= 621 655
refl 619
law 657
subst 656 44 47 78 658
subst 622 623 580 654 659
mulS 17 8
law 661
subst 618 619 580 660 662
= 613 202
addS 5 1
law 665
refl 578
law 667
subst 664 577 9 666 668
subst 614 615 580 663 669
intro 670
gen 671
mp 583 611 672
gen 673
gen 674
mp 51 576 675
intro 676
* 441 5
= 443 678
imp 41 679
all 680
= 449 31
ind 41
= 456 1
* 0 5
= 1 685
spec 32 1 78
refl 31
law 688
subst 686 31 0 687 689
subst 684 0 31 690 461
mp 682 683 691
= 492 1
= 489 1
+ 40 5
* 6 17
= 1 696
spec 38 1 78
spec 37 5 698
refl 678
law 700
subst 697 678 695 699 701
+ 1 17
= 489 703
refl 487
law 705
subst 704 35 40 78 706
subst 694 695 678 702 707
subst 693 487 678 708 495
intro 709
gen 710
mp 681 692 711
gen 712
mp 43 677 713
intro 714
* 6 441
+ 443 441
= 716 717
imp 37 718
all 719
* 441 0
+ 449 0
= 721 722
ind 37
* 6 0
= 725 1
+ 456 0
= 1 727
add0 449
law 729
refl 722
law 731
subst 728 722 449 730 732
subst 455 449 722 733 464
mul0 441
law 735
subst 726 0 722 734 736
mp 723 724 737
s 17
* 739 6
= 740 1
+ 34 6
* 739 5
+ 743 739
= 744 1
+ 36 6
+ 45 5
+ 747 739
= 748 1
+ 36 5
s 750
+ 747 17
s 752
= 753 1
+ 487 1
s 755
+ 489 5
s 757
= 758 1
+ 487 441
+ 489 6
+ 1 6
= 761 762
refl 760
law 764
subst 763 487 443 498 765
= 1 761
addS 487 1
law 768
subst 767 760 756 769 765
subst 759 760 717 766 770
= 753 441
+ 747 1
+ 503 5
= 773 774
+ 107 5
+ 776 1
+ 631 5
= 777 778
all 779
spec 29 35 78
spec 780 1 781
spec 775 5 782
refl 751
law 784
subst 772 750 755 783 785
subst 754 756 717 771 786
addS 36 5
law 788
subst 749 751 717 787 789
+ 1 739
= 744 791
refl 742
law 793
subst 792 34 36 78 794
subst 745 746 717 790 795
mulS 6 1
law 797
subst 741 742 717 796 798
intro 799
gen 800
mp 720 738 801
gen 802
mp 39 715 803
intro 804
* 0 441
= 806 0
imp 32 807
all 808
* 0 0
= 810 0
ind 32
mul0 0
law 813
mp 811 812 814
* 0 6
= 816 1
+ 31 0
+ 685 0
= 819 1
add0 31
law 821
subst 820 31 0 78 822
mulS 0 1
law 824
subst 817 818 0 823 825
intro 826
gen 827
mp 809 815 828
mp 33 805 829
intro 830
+ 533 5
= 832 1
+ 68 18
= 834 1
+ 17 13
+ 68 5
+ 837 17
= 1 838
+ 837 1
+ 68 8
= 840 841
+ 64 5
+ 843 1
+ 64 8
= 844 845
all 846
spec 23 17 78
spec 847 1 848
spec 842 5 849
refl 26
law 851
subst 839 26 836 850 852
= 834 558
= 25 703
spec 15 5 78
spec 855 1 856
refl 20
law 858
subst 854 8 13 857 859
subst 835 836 26 853 860
+ 533 1
+ 68 25
= 862 863
spec 847 5 848
spec 864 1 865
subst 833 20 26 861 866
gen 867
gen 868
gen 869
mp 30 831 870
intro 871
+ 18 441
+ 17 577
= 873 874
imp 21 875
all 876
+ 8 0
+ 5 584
= 878 879
ind 21
+ 18 0
= 882 1
= 18 25
= 1 589
refl 584
law 886
subst 885 584 1 606 887
refl 8
law 889
subst 884 1 584 888 890
add0 8
law 892
subst 883 8 879 891 893
mp 880 881 894
+ 533 6
= 896 1
s 19
s 832
= 899 1
s 20
s 834
= 902 1
+ 17 9
+ 68 616
= 905 558
= 1 612
refl 577
law 908
subst 907 577 9 666 909
refl 904
law 911
subst 906 9 577 910 912
= 1 905
addS 17 8
law 915
subst 914 904 901 916 912
subst 903 904 874 913 917
= 899 441
refl 898
law 920
subst 919 19 20 78 921
subst 900 901 874 918 922
addS 18 1
law 924
subst 897 898 874 923 925
intro 926
gen 927
mp 877 895 928
gen 929
gen 930
mp 24 872 931
intro 932
+ 441 5
= 577 934
imp 14 935
all 936
= 584 2
ind 14
= 589 1
+ 0 5
= 1 941
spec 3 1 78
refl 2
law 944
subst 942 2 1 943 945
subst 940 1 2 946 606
mp 938 939 947
= 612 1
= 616 1
s 13
+ 6 17
= 1 952
spec 11 1 78
spec 10 5 954
refl 934
law 956
subst 953 934 951 955 957
= 616 441
refl 9
law 960
subst 959 8 13 78 961
subst 950 951 934 958 962
subst 949 9 934 963 666
intro 964
gen 965
mp 937 948 966
gen 967
mp 16 933 968
intro 969
+ 6 441
s 577
= 971 972
imp 10 973
all 974
+ 441 0
s 584
= 976 977
ind 10
+ 6 0
= 980 1
= 6 441
refl 441
law 983
subst 982 1 584 888 984
add0 441
law 986
subst 981 441 977 985 987
mp 978 979 988
+ 739 6
= 990 1
s 7
+ 739 5
s 993
= 994 1
s 9
s 616
= 997 441
refl 996
law 999
subst 998 9 577 910 1000
= 994 441
refl 992
law 1003
subst 1002 7 9 78 1004
subst 995 996 972 1001 1005
addS 6 1
law 1007
subst 991 992 972 1006 1008
intro 1009
gen 1010
mp 975 989 1011
gen 1012
mp 12 970 1013
intro 1014
+ 0 441
= 1016 441
imp 3 1017
all 1018
+ 0 0
= 1020 0
ind 3
add0 0
law 1023
mp 1021 1022 1024
+ 0 6
= 1026 1
s 2
s 941
= 1029 441
refl 1028
law 1031
subst 1030 2 1 78 1032
addS 0 1
law 1034
subst 1027 1028 441 1033 1035
intro 1036
gen 1037
mp 1019 1025 1038
mp 4 1015 1039"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 * n3) + (n0 * n4)) = ((n2 * n3) + (n0 * n5))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n1 * n3) + (n0 * n4)) = ((n2 * n3) + (n0 * n5)))))))))) :=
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
