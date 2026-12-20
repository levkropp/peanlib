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
* 1 17
* 19 2
+ 18 20
* 5 17
* 19 6
+ 22 23
= 21 24
imp 25 10
all 26
imp 27 10
imp 28 10
all 29
imp 30 10
imp 16 31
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
* 80 68
* 81 5
+ 79 82
* 64 68
* 81 1
+ 84 85
= 83 86
imp 87 72
all 88
imp 89 72
imp 90 72
all 91
imp 92 72
* 80 64
v n7
* 95 64
* 96 5
+ 94 97
* 65 64
* 96 1
+ 99 100
= 98 101
imp 102 72
all 103
imp 104 72
imp 105 72
all 106
imp 107 72
* 81 17
+ 79 109
= 110 86
imp 111 72
all 112
imp 113 72
spec 106 5 78
* 64 17
* 65 17
* 117 5
+ 116 118
* 68 17
* 117 1
+ 120 121
= 119 122
spec 112 1 78
= 110 1
* 67 17
* 80 17
+ 65 127
* 128 68
= 129 1
* 70 17
* 80 5
+ 64 132
* 133 68
= 134 1
* 17 65
* 1 136
* 17 68
+ 137 138
+ 84 82
= 1 140
= 140 1
+ 138 137
* 68 64
+ 144 1
+ 1 144
= 145 146
spec 15 138 78
spec 147 137 148
+ 138 121
+ 144 82
= 151 145
= 82 1
* 136 1
* 68 80
* 155 5
= 156 1
* 1 65
* 17 158
* 5 80
* 68 160
= 161 1
* 1 17
* 163 65
* 5 68
* 165 1
* 68 1
* 5 167
= 166 168
spec 62 1 78
spec 61 17 170
spec 169 65 171
* 46 65
* 68 5
* 174 80
* 1 80
= 175 176
* 1 68
= 167 178
spec 42 17 78
spec 179 1 180
refl 173
law 182
subst 177 46 163 181 183
= 1 175
* 174 1
* 68 35
= 186 187
* 64 5
* 189 1
* 64 35
= 190 191
all 192
spec 62 17 78
spec 193 1 194
spec 188 65 195
subst 185 173 159 196 183
subst 162 173 164 184 197
subst 162 164 137 172 198
* 17 69
* 68 132
= 201 167
* 80 1
= 203 176
spec 42 65 78
spec 204 1 205
refl 200
law 207
subst 202 69 158 206 208
* 155 1
* 68 203
= 210 211
spec 193 65 194
spec 212 1 213
subst 157 200 159 209 214
subst 157 159 137 199 215
= 82 40
spec 204 17 205
refl 121
law 219
subst 217 117 136 218 220
subst 153 154 137 216 221
refl 150
law 223
subst 152 121 137 222 224
+ 1 82
= 140 226
* 64 1
* 1 64
= 228 229
spec 42 68 78
spec 230 17 231
refl 122
law 233
subst 227 120 138 232 234
subst 142 150 143 225 235
subst 142 143 139 149 236
subst 141 122 139 237 234
+ 158 68
* 239 17
+ 160 64
* 241 68
= 242 1
* 158 17
+ 244 120
* 160 68
+ 246 84
= 247 1
+ 137 120
* 5 155
+ 250 84
+ 250 1
= 251 252
refl 249
law 254
subst 253 120 138 232 255
+ 1 84
= 247 257
= 246 1
* 1 117
* 5 81
= 261 35
refl 260
law 263
subst 262 117 136 218 264
* 160 1
* 5 203
= 266 267
spec 61 65 170
spec 268 17 269
subst 259 260 137 265 270
refl 245
law 272
subst 258 244 137 271 273
subst 248 249 139 256 274
* 241 1
+ 266 228
= 276 277
* 17 95
+ 279 5
* 280 1
* 279 1
+ 282 35
= 281 283
all 284
spec 56 158 78
spec 285 68 286
spec 278 17 287
subst 243 245 139 275 288
= 134 178
= 133 1
+ 68 158
+ 64 1
+ 1 64
= 293 294
spec 15 68 78
spec 295 158 296
= 133 293
refl 70
law 299
subst 298 69 158 206 300
subst 291 292 239 297 301
refl 131
law 303
subst 290 70 239 302 304
subst 135 240 139 289 305
subst 135 139 122 238 306
= 129 178
refl 126
law 309
subst 308 67 70 78 310
subst 130 131 122 307 311
* 5 136
* 17 64
+ 313 314
= 1 129
* 5 65
+ 317 64
* 318 17
* 17 80
+ 320 65
* 321 68
= 322 1
* 317 17
+ 324 116
* 320 68
+ 326 79
= 327 1
+ 313 116
* 17 155
+ 330 79
+ 330 1
= 331 332
= 69 158
spec 42 64 78
spec 334 17 335
refl 329
law 337
subst 333 116 314 336 338
+ 1 79
= 327 340
= 326 1
* 5 117
* 17 81
= 344 46
refl 343
law 346
subst 345 117 136 218 347
* 320 1
* 17 203
= 349 350
all 188
spec 62 5 78
spec 352 65 353
spec 351 17 354
subst 342 343 313 348 355
refl 325
law 357
subst 341 324 313 356 358
subst 328 329 315 339 359
* 321 1
+ 349 69
= 361 362
* 68 95
+ 364 5
* 365 1
* 364 1
+ 367 35
= 366 368
all 369
spec 56 317 78
spec 370 64 371
spec 363 17 372
subst 323 325 315 360 373
= 128 1
+ 64 317
+ 65 1
+ 1 65
= 377 378
spec 15 64 78
spec 379 317 380
= 128 377
spec 204 5 205
refl 67
law 384
subst 382 66 317 383 385
subst 375 376 318 381 386
subst 308 67 318 387 310
subst 130 319 315 374 388
subst 316 126 315 389 310
+ 314 313
* 68 65
+ 392 1
+ 1 392
= 393 394
spec 15 314 78
spec 395 313 396
+ 314 118
+ 392 109
= 399 393
= 109 1
* 136 5
* 155 17
= 403 1
* 17 317
* 68 320
= 406 1
* 5 17
* 408 65
* 138 1
* 17 167
= 410 411
spec 352 17 353
spec 412 65 413
* 45 65
* 120 80
= 416 176
spec 179 5 180
refl 415
law 419
subst 417 45 408 418 420
= 1 416
* 120 1
* 68 46
= 423 424
spec 193 5 194
spec 425 65 426
subst 422 415 405 427 420
subst 407 415 409 421 428
subst 407 409 313 414 429
* 17 66
* 68 127
= 432 167
refl 431
law 434
subst 433 66 317 383 435
spec 212 5 213
subst 404 431 405 436 437
subst 404 405 313 430 438
= 109 163
refl 118
law 441
subst 440 117 136 218 442
subst 401 402 313 439 443
refl 398
law 445
subst 400 118 313 444 446
+ 1 109
= 110 448
refl 119
law 450
subst 449 116 314 336 451
subst 125 398 391 447 452
subst 125 391 315 397 453
subst 125 315 126 390 454
subst 125 126 122 312 455
mp 123 124 456
intro 457
mp 114 115 458
intro 459
mp 108 78 460
intro 461
gen 462
mp 74 78 463
intro 464
dne 465
mp 93 78 466
intro 467
gen 468
mp 77 78 469
intro 470
dne 471
intro 472
gen 473
gen 474
gen 475
gen 476
intro 477
s 1
* 45 479
* 5 479
* 17 481
= 480 482
imp 60 483
all 484
* 35 0
* 1 0
* 5 487
= 486 488
ind 60
* 45 0
= 491 1
= 0 1
* 5 0
* 17 0
= 495 46
= 1 494
mul0 1
law 498
refl 487
law 500
subst 497 487 0 499 501
refl 494
law 503
subst 496 0 487 502 504
= 1 495
mul0 5
law 507
subst 506 494 0 508 504
subst 493 494 488 505 509
mul0 35
law 511
subst 492 0 488 510 512
mp 489 490 513
* 120 6
= 515 1
+ 58 45
* 120 5
+ 518 120
= 519 1
+ 59 45
* 68 45
+ 522 120
= 523 1
+ 35 5
* 17 525
+ 45 17
* 68 527
= 528 167
* 17 6
= 1 530
mulS 5 1
law 532
refl 481
law 534
subst 531 481 525 533 535
refl 526
law 537
subst 529 525 481 536 538
= 1 528
+ 45 1
* 68 541
+ 522 167
= 542 543
* 64 8
+ 189 228
= 545 546
all 547
spec 50 17 78
spec 548 35 549
spec 544 5 550
subst 540 526 521 551 538
subst 524 526 482 539 552
+ 1 120
= 519 554
refl 517
law 556
subst 555 58 59 78 557
subst 520 521 482 553 558
mulS 45 1
law 560
subst 516 517 482 559 561
intro 562
gen 563
mp 485 514 564
gen 565
gen 566
mp 63 478 567
intro 568
+ 68 17
* 570 5
= 571 1
* 1 18
* 5 570
= 574 1
+ 163 40
+ 165 408
= 577 1
+ 46 40
+ 174 408
+ 174 1
= 580 581
spec 42 1 78
spec 41 5 583
refl 579
law 585
subst 582 40 35 584 586
+ 1 408
= 577 588
spec 41 17 583
refl 576
law 591
subst 589 163 46 590 592
subst 578 579 53 587 593
+ 68 1
* 5 595
+ 165 35
= 596 597
spec 50 1 78
spec 49 17 599
spec 598 5 600
subst 575 576 53 594 601
* 570 1
* 1 570
= 603 604
spec 42 18 78
spec 605 1 606
subst 572 573 53 602 607
gen 608
gen 609
gen 610
mp 57 569 611
intro 612
+ 5 479
* 17 614
* 17 479
+ 45 616
= 615 617
imp 48 618
all 619
+ 1 0
* 5 621
+ 35 494
= 622 623
ind 48
+ 5 0
* 17 626
= 627 1
= 45 1
+ 35 0
+ 45 0
= 631 541
refl 630
law 633
subst 632 0 494 509 634
= 1 631
add0 35
law 637
subst 636 630 35 638 634
subst 629 630 623 635 639
= 627 46
add0 1
law 642
refl 622
law 644
subst 641 621 1 643 645
subst 628 35 623 640 646
mp 624 625 647
+ 17 6
* 68 649
= 650 1
* 17 9
s 18
* 68 653
= 654 1
+ 44 17
* 68 18
+ 657 68
= 658 1
+ 47 17
+ 120 174
+ 661 68
= 662 1
+ 46 17
+ 45 664
+ 174 68
+ 120 666
+ 120 1
= 667 668
* 68 6
= 1 670
mulS 17 1
law 672
refl 616
law 674
subst 671 616 664 673 675
refl 665
law 677
subst 669 664 616 676 678
+ 661 1
+ 120 581
= 680 681
+ 84 5
+ 683 1
+ 84 8
= 684 685
all 686
spec 23 45 78
spec 687 46 688
spec 682 17 689
subst 663 665 617 679 690
+ 1 68
= 658 692
refl 656
law 694
subst 693 44 47 78 695
subst 659 660 617 691 696
mulS 17 8
law 698
subst 655 656 617 697 699
= 650 167
addS 5 1
law 702
refl 615
law 704
subst 701 614 9 703 705
subst 651 652 617 700 706
intro 707
gen 708
mp 620 648 709
gen 710
gen 711
mp 51 613 712
intro 713
* 479 5
= 481 715
imp 41 716
all 717
= 487 31
ind 41
= 494 1
* 0 5
= 1 722
spec 32 1 78
refl 31
law 725
subst 723 31 0 724 726
subst 721 0 31 727 499
mp 719 720 728
= 530 1
= 527 1
+ 40 5
* 6 17
= 1 733
spec 38 1 78
spec 37 5 735
refl 715
law 737
subst 734 715 732 736 738
+ 1 17
= 527 740
refl 525
law 742
subst 741 35 40 78 743
subst 731 732 715 739 744
subst 730 525 715 745 533
intro 746
gen 747
mp 718 729 748
gen 749
mp 43 714 750
intro 751
* 6 479
+ 481 479
= 753 754
imp 37 755
all 756
* 479 0
+ 487 0
= 758 759
ind 37
* 6 0
= 762 1
+ 494 0
= 1 764
add0 487
law 766
refl 759
law 768
subst 765 759 487 767 769
subst 493 487 759 770 502
mul0 479
law 772
subst 763 0 759 771 773
mp 760 761 774
s 17
* 776 6
= 777 1
+ 34 6
* 776 5
+ 780 776
= 781 1
+ 36 6
+ 45 5
+ 784 776
= 785 1
+ 36 5
s 787
+ 784 17
s 789
= 790 1
+ 525 1
s 792
+ 527 5
s 794
= 795 1
+ 525 479
+ 527 6
+ 1 6
= 798 799
refl 797
law 801
subst 800 525 481 536 802
= 1 798
addS 525 1
law 805
subst 804 797 793 806 802
subst 796 797 754 803 807
= 790 479
+ 784 1
+ 541 5
= 810 811
+ 120 5
+ 813 1
+ 668 5
= 814 815
all 816
spec 29 35 78
spec 817 1 818
spec 812 5 819
refl 788
law 821
subst 809 787 792 820 822
subst 791 793 754 808 823
addS 36 5
law 825
subst 786 788 754 824 826
+ 1 776
= 781 828
refl 779
law 830
subst 829 34 36 78 831
subst 782 783 754 827 832
mulS 6 1
law 834
subst 778 779 754 833 835
intro 836
gen 837
mp 757 775 838
gen 839
mp 39 752 840
intro 841
* 0 479
= 843 0
imp 32 844
all 845
* 0 0
= 847 0
ind 32
mul0 0
law 850
mp 848 849 851
* 0 6
= 853 1
+ 31 0
+ 722 0
= 856 1
add0 31
law 858
subst 857 31 0 78 859
mulS 0 1
law 861
subst 854 855 0 860 862
intro 863
gen 864
mp 846 852 865
mp 33 842 866
intro 867
+ 570 5
= 869 1
+ 68 18
= 871 1
+ 17 13
+ 68 5
+ 874 17
= 1 875
+ 874 1
+ 68 8
= 877 878
+ 64 5
+ 880 1
+ 64 8
= 881 882
all 883
spec 23 17 78
spec 884 1 885
spec 879 5 886
refl 26
law 888
subst 876 26 873 887 889
= 871 595
= 25 740
spec 15 5 78
spec 892 1 893
refl 20
law 895
subst 891 8 13 894 896
subst 872 873 26 890 897
+ 570 1
+ 68 25
= 899 900
spec 884 5 885
spec 901 1 902
subst 870 20 26 898 903
gen 904
gen 905
gen 906
mp 30 868 907
intro 908
+ 18 479
+ 17 614
= 910 911
imp 21 912
all 913
+ 8 0
+ 5 621
= 915 916
ind 21
+ 18 0
= 919 1
= 18 25
= 1 626
refl 621
law 923
subst 922 621 1 643 924
refl 8
law 926
subst 921 1 621 925 927
add0 8
law 929
subst 920 8 916 928 930
mp 917 918 931
+ 570 6
= 933 1
s 19
s 869
= 936 1
s 20
s 871
= 939 1
+ 17 9
+ 68 653
= 942 595
= 1 649
refl 614
law 945
subst 944 614 9 703 946
refl 941
law 948
subst 943 9 614 947 949
= 1 942
addS 17 8
law 952
subst 951 941 938 953 949
subst 940 941 911 950 954
= 936 479
refl 935
law 957
subst 956 19 20 78 958
subst 937 938 911 955 959
addS 18 1
law 961
subst 934 935 911 960 962
intro 963
gen 964
mp 914 932 965
gen 966
gen 967
mp 24 909 968
intro 969
+ 479 5
= 614 971
imp 14 972
all 973
= 621 2
ind 14
= 626 1
+ 0 5
= 1 978
spec 3 1 78
refl 2
law 981
subst 979 2 1 980 982
subst 977 1 2 983 643
mp 975 976 984
= 649 1
= 653 1
s 13
+ 6 17
= 1 989
spec 11 1 78
spec 10 5 991
refl 971
law 993
subst 990 971 988 992 994
= 653 479
refl 9
law 997
subst 996 8 13 78 998
subst 987 988 971 995 999
subst 986 9 971 1000 703
intro 1001
gen 1002
mp 974 985 1003
gen 1004
mp 16 970 1005
intro 1006
+ 6 479
s 614
= 1008 1009
imp 10 1010
all 1011
+ 479 0
s 621
= 1013 1014
ind 10
+ 6 0
= 1017 1
= 6 479
refl 479
law 1020
subst 1019 1 621 925 1021
add0 479
law 1023
subst 1018 479 1014 1022 1024
mp 1015 1016 1025
+ 776 6
= 1027 1
s 7
+ 776 5
s 1030
= 1031 1
s 9
s 653
= 1034 479
refl 1033
law 1036
subst 1035 9 614 947 1037
= 1031 479
refl 1029
law 1040
subst 1039 7 9 78 1041
subst 1032 1033 1009 1038 1042
addS 6 1
law 1044
subst 1028 1029 1009 1043 1045
intro 1046
gen 1047
mp 1012 1026 1048
gen 1049
mp 12 1007 1050
intro 1051
+ 0 479
= 1053 479
imp 3 1054
all 1055
+ 0 0
= 1057 0
ind 3
add0 0
law 1060
mp 1058 1059 1061
+ 0 6
= 1063 1
s 2
s 978
= 1066 479
refl 1065
law 1068
subst 1067 2 1 78 1069
addS 0 1
law 1071
subst 1064 1065 479 1070 1072
intro 1073
gen 1074
mp 1056 1062 1075
mp 4 1052 1076"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 * n3) + ((n0 * n3) * n4)) = ((n2 * n3) + ((n0 * n3) * n5))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n1 * n3) + ((n0 * n3) * n4)) = ((n2 * n3) + ((n0 * n3) * n5)))))))))) :=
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
