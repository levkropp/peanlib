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
v n2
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
s 1
+ 17 6
= 18 2
imp 19 10
all 20
imp 21 10
z
= 2 23
= 6 5
imp 24 25
s 23
+ 27 6
= 28 1
imp 29 10
all 30
imp 31 10
s 2
+ 33 6
= 34 1
imp 35 10
all 36
imp 37 10
+ 7 2
= 39 0
imp 40 10
all 41
imp 42 10
imp 43 10
imp 38 44
imp 45 10
imp 32 46
imp 47 10
imp 26 48
imp 49 10
= 6 1
imp 50 51
all 52
imp 22 53
imp 16 54
all 55
all 56
all 57"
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
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
= 25 66
imp 217 80
all 218
imp 219 80
imp 216 220
all 221
all 222
= 67 5
imp 224 80
all 225
imp 226 80
imp 188 104
imp 227 228
all 229
all 230
= 8 0
imp 232 80
all 233
imp 234 80
imp 235 187
all 236
* 108 1
= 238 17
imp 239 80
all 240
imp 241 80
= 238 18
imp 243 80
all 244
imp 245 80
= 238 5
imp 247 80
all 248
imp 249 80
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 144
+ 0 238
= 261 262
imp 263 80
all 264
imp 265 80
imp 266 80
all 267
imp 268 80
imp 269 227
all 270
all 271
+ 17 123
v n5
* 274 5
+ 273 275
+ 17 108
* 274 1
+ 277 278
= 276 279
imp 280 80
all 281
imp 282 80
imp 283 80
all 284
imp 285 80
+ 123 275
+ 108 278
= 287 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
imp 286 295
all 296
all 297
all 298
all 299
* 123 5
+ 108 301
* 123 1
+ 17 303
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
all 309
imp 310 80
+ 17 301
+ 108 303
= 312 313
imp 314 80
all 315
imp 316 80
imp 317 80
all 318
imp 319 80
imp 311 320
all 321
all 322
all 323
imp 295 286
all 325
all 326
all 327
all 328
imp 227 269
all 330
all 331
+ 108 17
+ 333 303
= 302 334
imp 335 80
all 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 341 250
imp 250 341
imp 343 80
imp 342 344
imp 345 80
all 346
all 347
all 348
+ 277 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 182 354
imp 311 355
all 356
all 357
all 358
= 7 17
imp 360 80
all 361
imp 362 80
imp 196 363
all 364
all 365
+ 5 108
= 165 367
imp 368 80
all 369
imp 370 80
imp 371 104
imp 311 372
all 373
all 374
all 375
= 165 108
imp 377 80
all 378
imp 379 80
= 7 108
imp 381 80
all 382
imp 383 80
imp 384 100
imp 380 385
imp 311 386
all 387
all 388
all 389
+ 108 275
+ 17 278
= 391 392
imp 393 80
all 394
imp 395 80
imp 396 80
all 397
imp 398 80
= 287 392
imp 400 80
all 401
imp 402 80
imp 403 80
all 404
imp 405 80
imp 399 406
imp 295 407
all 408
all 409
all 410
all 411
imp 216 193
all 413
= 212 6
imp 415 80
all 416
imp 417 80
all 418
s 108
= 7 420
imp 421 80
all 422
imp 423 80
* 420 1
+ 425 5
= 426 17
imp 427 80
all 428
imp 429 80
imp 430 80
imp 424 431
imp 432 80
imp 433 80
all 434
imp 435 80
all 436
all 437
+ 66 1
= 439 108
imp 440 80
imp 384 441
imp 442 80
imp 443 80
all 444
imp 445 80
imp 446 80
all 447
imp 448 80
imp 216 449
all 450
all 451
= 17 0
= 5 0
imp 453 454
= 212 108
imp 456 80
all 457
imp 458 80
= 7 123
imp 460 80
all 461
imp 462 80
* 108 17
+ 464 1
= 465 123
imp 466 80
imp 463 467
imp 468 80
imp 469 80
all 470
imp 471 80
imp 459 472
imp 473 80
imp 455 474
imp 475 80
imp 443 476
all 477
all 478
all 479
all 480
imp 454 187
= 212 17
imp 483 80
all 484
imp 485 80
imp 486 446
imp 487 80
imp 482 488
imp 489 80
imp 490 80
all 491
imp 492 80
all 493
all 494
s 123
+ 496 1
s 274
= 497 498
imp 499 80
all 500
imp 501 80
* 496 5
+ 503 108
= 504 274
* 496 1
+ 506 17
= 507 274
imp 508 200
imp 505 509
imp 502 510
all 511
all 512
all 513
all 514
all 515
all 516
+ 420 1
= 518 274
imp 519 80
all 520
imp 521 80
* 123 108
+ 523 17
= 524 274
imp 525 80
imp 522 526
imp 527 80
= 7 274
imp 529 80
all 530
imp 531 80
+ 301 1
= 533 274
imp 534 80
imp 532 535
imp 536 80
= 108 5
= 17 1
imp 539 80
imp 538 540
imp 541 80
imp 537 542
imp 528 543
all 544
all 545
all 546
all 547
all 548
all 549
= 1 108
imp 453 551
+ 238 5
= 553 123
imp 554 80
all 555
imp 556 80
imp 557 80
imp 384 558
imp 559 80
imp 459 560
imp 561 80
imp 552 562
imp 563 80
imp 564 443
imp 476 565
imp 459 566
all 567
all 568
all 569
all 570
imp 564 440
imp 476 572
all 573
all 574
all 575
all 576
= 1 17
imp 454 578
+ 67 5
= 580 108
imp 581 80
all 582
imp 583 80
imp 584 80
imp 363 585
imp 586 80
imp 486 587
imp 588 80
imp 579 589
imp 590 80
+ 123 238
= 261 592
imp 593 80
all 594
imp 595 80
imp 596 80
all 597
imp 598 80
imp 591 599
all 600
all 601
all 602
= 518 17
imp 604 80
all 605
imp 606 80
= 165 123
imp 608 80
all 609
imp 610 80
imp 463 100
imp 611 612
imp 399 613
all 614
hyp
spec 389 5 616
spec 615 1 617
spec 387 17 618
+ 274 144
= 620 592
imp 621 80
all 622
imp 623 80
imp 624 80
all 625
imp 626 80
+ 274 238
= 261 628
imp 629 80
all 630
imp 631 80
imp 632 80
all 633
imp 634 80
v n6
+ 636 303
= 302 637
imp 638 80
all 639
imp 640 80
imp 641 80
all 642
imp 643 80
+ 636 301
= 645 304
imp 646 80
all 647
imp 648 80
imp 649 80
all 650
imp 651 80
imp 652 311
imp 644 653
* 636 5
+ 123 655
* 636 1
+ 108 657
= 656 658
imp 659 80
all 660
imp 661 80
imp 662 80
all 663
imp 664 80
+ 108 655
+ 17 657
= 666 667
imp 668 80
all 669
imp 670 80
imp 671 80
all 672
imp 673 80
= 656 667
imp 675 80
all 676
imp 677 80
imp 678 80
all 679
imp 680 80
imp 674 681
imp 665 682
all 683
all 684
spec 411 5 616
spec 685 1 686
spec 409 108 687
spec 654 17 688
imp 454 551
= 580 123
imp 691 80
all 692
imp 693 80
imp 694 80
imp 363 695
imp 696 80
imp 486 697
imp 698 80
imp 690 699
imp 700 80
= 1 123
imp 453 702
= 553 274
imp 704 80
all 705
imp 706 80
imp 707 80
imp 384 708
imp 709 80
imp 459 710
imp 711 80
imp 703 712
imp 713 80
= 312 637
imp 715 80
all 716
imp 717 80
imp 718 80
all 719
imp 720 80
imp 714 721
= 1 274
imp 454 723
= 580 636
imp 725 80
all 726
imp 727 80
imp 728 80
imp 363 729
imp 730 80
imp 486 731
imp 732 80
imp 724 733
imp 734 80
v n7
+ 736 238
= 261 737
imp 738 80
all 739
imp 740 80
imp 741 80
all 742
imp 743 80
imp 735 744
all 745
spec 602 108 616
spec 746 5 747
spec 722 1 748
mp 701 749 616
mp 635 689 750
mp 627 751 616
mp 599 619 752
mp 698 616 616
intro 754
intro 755
mp 700 616 756
intro 757
dne 758
= 212 420
imp 760 80
all 761
imp 762 80
= 212 496
imp 764 80
all 765
imp 766 80
= 497 5
imp 768 80
all 769
imp 770 80
imp 771 216
imp 767 772
imp 104 216
imp 486 774
all 775
spec 121 51 616
spec 776 164 777
spec 773 5 778
= 2 108
imp 780 80
all 781
imp 782 80
imp 93 418
spec 171 0 616
spec 784 17 785
spec 93 17 616
mp 783 786 787
mp 763 779 788
mp 607 789 616
mp 486 759 790
mp 363 616 616
intro 792
intro 793
mp 696 791 794
intro 795
dne 796
mp 363 753 797
mp 607 798 616
intro 799
gen 800
intro 801
intro 802
gen 803
gen 804
gen 805
intro 806
imp 453 187
+ 144 1
= 809 123
imp 810 80
imp 463 811
imp 812 80
imp 813 80
all 814
imp 815 80
imp 459 816
imp 817 80
imp 808 818
imp 819 80
imp 820 80
all 821
= 439 274
imp 823 80
imp 384 824
imp 825 80
imp 826 80
all 827
imp 828 80
imp 486 829
imp 830 80
imp 482 831
imp 832 80
imp 833 80
all 834
imp 835 80
spec 494 17 616
spec 836 5 837
+ 274 303
= 302 839
imp 840 80
all 841
imp 842 80
imp 843 80
all 844
imp 845 80
spec 844 1 616
+ 5 67
* 17 0
+ 108 849
= 848 850
spec 594 0 616
= 261 1
+ 144 17
= 854 1
* 108 0
+ 123 856
= 1 857
= 857 1
+ 108 0
add0 108
law 861
= 857 124
mul0 17
law 864
refl 850
law 866
subst 863 849 0 865 867
subst 859 860 108 862 868
subst 858 850 108 869 867
= 5 108
imp 453 871
+ 238 17
= 873 123
imp 874 80
all 875
imp 876 80
imp 877 80
imp 380 878
imp 879 80
imp 459 880
imp 881 80
imp 872 882
imp 883 80
= 108 0
imp 885 454
= 212 123
imp 887 80
all 888
imp 889 80
= 143 274
imp 891 80
imp 532 892
imp 893 80
imp 894 80
all 895
imp 896 80
imp 890 897
imp 898 80
imp 886 899
imp 900 80
imp 885 702
+ 303 5
= 903 274
imp 904 80
all 905
imp 906 80
imp 907 80
imp 463 908
imp 909 80
imp 890 910
imp 911 80
imp 902 912
imp 913 80
imp 914 810
imp 901 915
= 123 0
imp 917 454
= 212 274
imp 919 80
all 920
imp 921 80
= 7 636
imp 923 80
all 924
imp 925 80
* 274 17
+ 927 1
= 928 636
imp 929 80
imp 926 930
imp 931 80
imp 932 80
all 933
imp 934 80
imp 922 935
imp 936 80
imp 918 937
imp 938 80
imp 917 723
+ 278 5
= 941 636
imp 942 80
all 943
imp 944 80
imp 945 80
imp 532 946
imp 947 80
imp 922 948
imp 949 80
imp 940 950
imp 951 80
imp 952 534
imp 939 953
all 954
= 465 736
imp 956 80
imp 463 957
imp 958 80
imp 959 80
all 960
imp 961 80
imp 459 962
imp 963 80
imp 455 964
imp 965 80
= 1 636
imp 453 967
= 553 736
imp 969 80
all 970
imp 971 80
imp 972 80
imp 384 973
imp 974 80
imp 459 975
imp 976 80
imp 968 977
imp 978 80
= 439 636
imp 979 980
imp 966 981
all 982
all 983
spec 576 108 616
spec 984 17 985
spec 955 1 986
spec 916 5 987
mp 820 988 616
mp 884 989 616
subst 855 108 850 870 990
* 1 17
+ 992 5
= 1 854
= 854 42
* 1 108
= 238 996
spec 63 17 616
spec 997 1 998
refl 580
law 1000
subst 995 67 992 999 1001
subst 994 580 993 1002 1001
+ 5 992
= 25 42
spec 15 5 616
spec 1005 992 1006
= 261 25
refl 848
law 1009
subst 1008 67 992 999 1010
subst 853 1004 993 1007 1011
subst 853 993 580 1003 1012
subst 853 580 850 991 1013
mp 851 852 1014
intro 1015
mp 596 847 1016
intro 1017
mp 846 616 1018
intro 1019
gen 1020
mp 822 838 1021
intro 1022
dne 1023
intro 1024
gen 1025
gen 1026
gen 1027
mp 603 807 1028
intro 1029
imp 453 80
imp 885 453
+ 523 1
= 1033 274
imp 1034 80
imp 532 1035
imp 1036 80
imp 1037 80
all 1038
imp 1039 80
imp 890 1040
imp 1041 80
imp 1032 1042
imp 1043 80
imp 914 469
imp 1044 1045
imp 890 1046
imp 952 537
imp 939 1048
imp 922 1049
all 1050
imp 980 80
imp 384 1052
imp 1053 80
imp 979 1054
imp 966 1055
imp 459 1056
all 1057
all 1058
spec 570 108 616
spec 1059 17 1060
spec 1051 5 1061
spec 1047 1 1062
= 0 17
imp 1064 80
= 0 1
imp 1066 80
imp 1067 216
imp 93 1068
spec 206 0 616
spec 1069 17 1070
mp 783 1071 787
refl 0
law 1073
subst 187 0 17 616 1074
mp 453 616 1075
intro 1076
mp 1065 1072 1077
mp 459 1063 1078
mp 476 1079 616
mp 564 1080 616
mp 440 616 616
intro 1082
intro 1083
mp 442 1081 1084
intro 1085
dne 1086
mp 440 616 1087
intro 1088
+ 464 5
= 1090 1
mp 552 616 616
intro 1092
intro 1093
mp 563 616 1094
intro 1095
dne 1096
mp 453 1097 616
spec 3 1 616
= 1090 13
= 464 1
* 0 5
spec 49 5 616
= 464 992
refl 66
law 1105
subst 1104 17 0 616 1106
subst 1101 1102 0 1103 1107
refl 439
law 1109
subst 1100 66 0 1108 1110
subst 1091 2 1 1099 1111
subst 1091 1 108 1098 1112
mp 440 616 1113
intro 1114
mp 1031 1089 1115
intro 1116
dne 1117
intro 1118
intro 1119
gen 1120
gen 1121
gen 1122
gen 1123
mp 577 1030 1124
intro 1125
mp 473 616 616
intro 1127
intro 1128
mp 475 616 1129
intro 1130
dne 1131
mp 459 1132 616
= 1090 123
imp 1134 80
imp 611 1135
imp 1136 80
+ 303 17
= 1138 274
imp 1139 80
all 1140
imp 1141 80
imp 1142 80
imp 611 1143
imp 1144 80
imp 522 1140
imp 1146 80
* 274 123
+ 1148 1
= 1149 636
imp 1150 80
imp 926 1151
imp 1152 80
= 108 1
= 5 17
imp 1155 80
imp 1154 1156
= 165 274
imp 1158 80
all 1159
imp 1160 80
+ 523 5
= 1162 274
imp 1163 80
imp 1161 1164
imp 1165 80
= 518 636
imp 1167 80
all 1168
imp 1169 80
+ 1148 17
= 1171 636
imp 1172 80
imp 1170 1173
imp 1174 80
+ 275 1
= 1176 636
imp 1177 80
imp 926 1178
imp 1179 80
= 123 5
imp 1181 540
imp 1182 80
imp 1180 1183
imp 1175 1184
= 497 736
imp 1186 80
all 1187
imp 1188 80
* 636 274
+ 1190 108
= 1191 736
imp 1192 80
imp 1189 1193
imp 1194 80
= 7 736
imp 1196 80
all 1197
imp 1198 80
+ 655 1
= 1200 736
imp 1201 80
imp 1199 1202
imp 1203 80
= 274 5
imp 1154 80
imp 1205 1206
imp 1207 80
imp 1204 1208
imp 1195 1209
all 1210
v n8
= 518 1212
imp 1213 80
all 1214
imp 1215 80
* 736 636
+ 1217 17
= 1218 1212
imp 1219 80
imp 1216 1220
imp 1221 80
= 7 1212
imp 1223 80
all 1224
imp 1225 80
* 736 5
+ 1227 1
= 1228 1212
imp 1229 80
imp 1226 1230
imp 1231 80
= 636 5
imp 1233 540
imp 1234 80
imp 1232 1235
imp 1222 1236
all 1237
all 1238
v n9
= 518 1240
imp 1241 80
all 1242
imp 1243 80
* 1212 108
+ 1245 17
= 1246 1240
imp 1247 80
imp 1244 1248
imp 1249 80
= 7 1240
imp 1251 80
all 1252
imp 1253 80
* 1212 5
+ 1255 1
= 1256 1240
imp 1257 80
imp 1254 1258
imp 1259 80
imp 1260 542
imp 1250 1261
all 1262
all 1263
all 1264
v n10
= 524 1266
imp 1267 80
imp 522 1268
imp 1269 80
= 533 1266
imp 1271 80
imp 532 1272
imp 1273 80
imp 1274 542
imp 1270 1275
all 1276
all 1277
all 1278
all 1279
spec 549 274 616
spec 1280 123 1281
spec 1265 108 1282
spec 1239 5 1283
spec 1211 1 1284
spec 1185 17 1285
mp 1166 1286 616
mp 1147 1287 616
mp 1155 616 616
intro 1289
intro 1290
mp 1157 1288 1291
intro 1292
dne 1293
subst 1153 5 17 1294 616
intro 1295
mp 522 616 616
mp 1139 1297 616
intro 1298
mp 1147 1296 1299
mp 528 616 1300
intro 1301
gen 1302
mp 1141 616 1303
intro 1304
dne 1305
intro 1306
mp 1142 616 616
intro 1308
intro 1309
mp 1144 616 1310
intro 1311
dne 1312
mp 1142 1307 1313
intro 1314
mp 611 616 616
intro 1316
intro 1317
mp 1144 616 1318
intro 1319
dne 1320
mp 611 1315 1321
intro 1322
= 5 123
imp 885 1324
imp 890 1145
imp 1326 80
imp 1325 1327
mp 1326 616 616
intro 1329
intro 1330
mp 1328 616 1331
intro 1332
dne 1333
mp 890 1334 616
mp 1145 1323 1335
intro 1336
mp 466 616 616
intro 1338
intro 1339
mp 468 616 1340
intro 1341
dne 1342
mp 466 1337 1343
intro 1344
mp 463 616 616
intro 1346
intro 1347
mp 468 616 1348
intro 1349
dne 1350
mp 463 1345 1351
intro 1352
mp 469 1353 616
mp 1137 616 1354
intro 1355
gen 1356
mp 471 1133 1357
intro 1358
dne 1359
intro 1360
intro 1361
intro 1362
gen 1363
gen 1364
gen 1365
gen 1366
mp 571 1126 1367
intro 1368
= 274 189
imp 1370 80
all 1371
spec 413 123 616
spec 773 123 778
mp 763 1374 788
intro 1297
intro 1376
mp 527 616 1377
intro 1378
dne 1379
mp 522 1375 1380
mp 922 1373 1381
= 123 17
imp 538 80
imp 1383 1384
imp 1385 80
= 497 6
imp 1387 80
all 1388
imp 1389 80
* 189 123
+ 1391 108
= 1392 636
imp 1393 80
imp 1390 1394
imp 1395 80
* 189 17
+ 1397 5
= 1398 636
imp 1399 80
imp 169 1400
imp 1401 80
= 109 274
imp 1403 80
all 1404
imp 1405 80
+ 274 1
= 1407 108
imp 1408 80
all 1409
imp 1410 80
+ 636 1
= 1412 5
imp 1413 80
all 1414
imp 1415 80
= 8 636
imp 1417 80
all 1418
imp 1419 80
= 274 1
imp 1420 1421
imp 1416 1422
spec 210 123 616
spec 1423 17 1424
= 518 164
imp 1426 80
all 1427
imp 1428 80
* 6 108
+ 1430 17
= 1431 736
+ 55 123
= 1433 736
= 8 123
imp 1435 80
all 1436
imp 1437 80
imp 1434 1438
imp 1432 1439
imp 1429 1440
= 497 420
imp 1442 80
all 1443
imp 1444 80
* 164 5
+ 1446 108
= 1447 1212
* 164 1
+ 1449 274
= 1450 1212
imp 1451 200
imp 1448 1452
imp 1445 1453
all 1454
+ 498 1
= 1456 496
imp 1457 80
all 1458
imp 1459 80
* 420 5
+ 1461 123
= 1462 1240
+ 425 17
= 1464 1240
imp 1465 200
imp 1463 1466
imp 1460 1467
all 1468
all 1469
= 504 1266
= 507 1266
imp 1472 200
imp 1471 1473
imp 502 1474
all 1475
all 1476
all 1477
v n11
= 504 1479
= 507 1479
imp 1481 200
imp 1480 1482
imp 502 1483
all 1484
all 1485
all 1486
all 1487
spec 516 636 616
spec 1488 1 1489
spec 1478 5 1490
spec 1470 108 1491
spec 1455 17 1492
spec 1441 123 1493
mp 169 1494 616
mp 1399 1495 616
mp 1393 1496 616
mp 1411 1425 1497
= 1456 164
imp 1499 80
all 1500
imp 1501 80
* 6 274
+ 1503 123
= 1504 736
+ 55 17
= 1506 736
imp 1507 1420
imp 1505 1508
imp 1502 1509
s 636
+ 1511 1
= 1512 420
imp 1513 80
all 1514
imp 1515 80
+ 1446 274
= 1517 1212
+ 1449 108
= 1519 1212
imp 1520 200
imp 1518 1521
imp 1516 1522
all 1523
s 736
+ 1525 1
= 1526 496
imp 1527 80
all 1528
imp 1529 80
+ 1461 636
= 1531 1240
imp 1532 1466
imp 1530 1533
all 1534
all 1535
spec 1478 108 1490
spec 1536 5 1537
spec 1524 123 1538
spec 1510 17 1539
mp 1390 1540 616
mp 1393 1541 616
mp 1399 1542 616
mp 1406 1498 1543
mp 1383 616 1544
+ 1391 5
= 1392 1546
+ 1 123
= 1548 42
imp 1549 1383
+ 1 274
= 1551 13
imp 1552 1205
all 1553
spec 46 108 616
spec 1554 5 1555
spec 1550 1391 1556
= 1504 1
= 736 1
= 1431 1506
refl 123
law 1561
subst 723 123 17 1544 1562
refl 1398
law 1564
subst 1560 17 123 1563 1565
= 1 1431
subst 1567 1398 636 616 1565
subst 1559 1398 1546 1566 1568
subst 1558 636 1546 1569 616
mp 1547 1557 1570
mp 538 1545 1571
intro 1572
intro 1573
mp 1399 616 616
intro 1575
intro 1576
mp 1401 616 1577
intro 1578
dne 1579
mp 1399 1574 1580
intro 1581
mp 169 616 616
intro 1583
intro 1584
mp 1401 616 1585
intro 1586
dne 1587
mp 169 1582 1588
intro 1589
= 518 5
imp 1591 80
all 1592
imp 1593 80
+ 996 17
= 1595 736
imp 1596 80
imp 1594 1597
imp 1598 80
subst 1599 274 189 616 616
mp 1402 1590 1600
intro 1601
mp 1393 616 616
intro 1603
intro 1604
mp 1395 616 1605
intro 1606
dne 1607
mp 1393 1602 1608
intro 1609
mp 1390 616 616
intro 1611
intro 1612
mp 1395 616 1613
intro 1614
dne 1615
mp 1390 1610 1616
intro 1617
= 1456 5
imp 1619 80
all 1620
imp 1621 80
* 1 274
+ 1623 123
= 1624 736
imp 1625 80
imp 1622 1626
imp 1627 80
subst 1628 274 189 616 616
mp 1396 1618 1629
mp 1386 616 1630
intro 1631
gen 1632
mp 1372 1382 1633
intro 1634
dne 1635
intro 1636
intro 1637
gen 1638
gen 1639
gen 1640
gen 1641
gen 1642
gen 1643
mp 550 1369 1644
intro 1645
* 498 17
+ 1647 123
s 1648
+ 1649 1
= 1650 1648
imp 1651 80
all 1652
imp 1653 80
spec 177 504 616
* 498 5
+ 1656 108
+ 1657 1
= 1658 1648
imp 1659 80
all 1660
imp 1661 80
= 1650 1657
imp 1663 80
all 1664
imp 1665 80
* 1511 108
+ 1667 274
s 1668
+ 1669 1
* 1511 17
+ 1671 123
= 1670 1672
imp 1673 80
all 1674
imp 1675 80
+ 1672 1
= 1677 5
imp 1678 80
all 1679
imp 1680 80
= 1670 5
imp 1682 80
all 1683
imp 1684 80
imp 1681 1685
imp 1676 1686
* 1525 123
+ 1688 636
s 1689
+ 1690 1
= 1691 17
imp 1692 80
all 1693
imp 1694 80
= 1691 5
imp 1696 80
all 1697
imp 1698 80
imp 104 1699
imp 1695 1700
all 1701
s 504
spec 121 1703 616
spec 1702 507 1704
spec 1687 504 1705
+ 1647 498
+ 1707 1
= 1708 1657
imp 1709 80
all 1710
imp 1711 80
= 1650 1707
imp 1713 80
all 1714
imp 1715 80
+ 1667 1511
= 1670 1717
imp 1718 80
all 1719
imp 1720 80
+ 1717 1
= 1722 5
imp 1723 80
all 1724
imp 1725 80
imp 1726 1685
imp 1721 1727
+ 503 496
spec 1702 1729 1704
spec 1728 507 1730
+ 1647 496
+ 1732 1
= 1733 1707
imp 1734 80
all 1735
imp 1736 80
= 1650 1732
imp 1738 80
all 1739
imp 1740 80
+ 1667 498
= 1670 1742
imp 1743 80
all 1744
imp 1745 80
+ 1742 1
= 1747 5
imp 1748 80
all 1749
imp 1750 80
imp 1751 1685
imp 1746 1752
+ 503 420
spec 1702 1754 1704
spec 1753 1729 1755
= 1703 1754
= 1649 1
imp 1758 1685
spec 106 1703 616
spec 1759 1754 1760
= 1 1732
addS 503 108
law 1763
refl 1754
law 1765
subst 1762 1754 1703 1764 1766
mp 1757 1761 1767
mp 1741 1756 1768
+ 1647 1
= 1770 1647
imp 1771 80
all 1772
imp 1773 80
+ 1667 1
= 1775 1667
imp 1776 80
all 1777
imp 1778 80
+ 1667 5
= 1747 1780
imp 1781 80
all 1782
imp 1783 80
imp 1622 1784
imp 1779 1785
+ 1688 1
= 1787 1688
imp 1788 80
all 1789
imp 1790 80
+ 1688 17
+ 1792 1
+ 1688 5
= 1793 1794
imp 1795 80
all 1796
imp 1797 80
imp 104 1798
imp 1791 1799
all 1800
s 1212
* 1802 274
+ 1803 1
= 1804 108
imp 1805 80
all 1806
imp 1807 80
+ 1803 17
+ 1809 1
= 1810 131
imp 1811 80
all 1812
imp 1813 80
imp 104 1814
imp 1808 1815
all 1816
all 1817
spec 140 503 616
spec 1818 503 1819
spec 1801 420 1820
spec 1786 496 1821
spec 88 503 616
mp 1774 1822 1823
mp 502 1824 616
mp 1737 1769 1825
mp 1716 1731 1826
+ 1656 1
= 1828 1657
imp 1829 80
all 1830
imp 1831 80
= 1708 1656
imp 1833 80
all 1834
imp 1835 80
= 1722 1671
imp 1837 80
all 1838
imp 1839 80
+ 1671 1
= 1841 5
imp 1842 80
all 1843
imp 1844 80
imp 1845 1726
imp 1840 1846
+ 1688 1525
+ 1848 1
= 1849 17
imp 1850 80
all 1851
imp 1852 80
= 1849 5
imp 1854 80
all 1855
imp 1856 80
imp 104 1857
imp 1853 1858
all 1859
spec 121 1729 616
spec 1860 506 1861
spec 1847 507 1862
* 498 164
+ 1864 1
= 1865 1656
imp 1866 80
all 1867
imp 1868 80
= 1708 1864
imp 1870 80
all 1871
imp 1872 80
* 1511 420
= 1722 1874
imp 1875 80
all 1876
imp 1877 80
+ 1874 1
= 1879 5
imp 1880 80
all 1881
imp 1882 80
imp 1883 1726
imp 1878 1884
* 496 6
spec 1860 1886 1861
spec 1885 506 1887
= 1729 1886
= 1707 1
imp 1890 1726
spec 106 1729 616
spec 1891 1886 1892
= 1 1864
mulS 496 5
law 1895
refl 1886
law 1897
subst 1894 1886 1729 1896 1898
mp 1889 1893 1899
mp 1873 1888 1900
= 1456 498
imp 1902 80
all 1903
imp 1904 80
= 1512 1511
imp 1906 80
all 1907
imp 1908 80
* 1511 5
= 1879 1910
imp 1911 80
all 1912
imp 1913 80
imp 1594 1914
imp 1909 1915
= 1526 1525
imp 1917 80
all 1918
imp 1919 80
* 1525 17
+ 1921 1
* 1525 5
= 1922 1923
imp 1924 80
all 1925
imp 1926 80
imp 104 1927
imp 1920 1928
all 1929
+ 1802 1
= 1931 108
imp 1932 80
all 1933
imp 1934 80
* 1802 17
+ 1936 1
= 1937 144
imp 1938 80
all 1939
imp 1940 80
imp 104 1941
imp 1935 1942
all 1943
all 1944
spec 153 496 616
spec 1945 496 1946
spec 1930 6 1947
spec 1916 1 1948
spec 88 496 616
mp 1905 1949 1950
mp 182 1951 616
mp 1869 1901 1952
mp 1836 1863 1953
= 507 507
spec 1830 17 616
refl 507
law 1957
mp 1955 1956 1958
intro 1959
mp 1832 1954 1960
mp 1712 1827 1961
mp 1666 1706 1962
= 507 504
= 1657 1
imp 1965 1681
spec 106 507 616
spec 1966 504 1967
= 1 1648
refl 504
law 1970
subst 1969 504 274 616 1971
subst 1965 274 504 1972 616
mp 1964 1968 1973
mp 1662 1963 1974
mp 1654 1655 1975
intro 1976
imp 200 80
spec 365 1 616
spec 364 5 1979
mp 1978 1980 616
mp 182 1977 1981
intro 1982
dne 1983
intro 1984
intro 1985
intro 1986
gen 1987
gen 1988
gen 1989
gen 1990
gen 1991
gen 1992
mp 517 1646 1993
intro 1994
= 439 123
imp 1996 80
imp 384 1997
imp 1998 80
imp 1999 80
all 2000
imp 2001 80
imp 2002 80
all 2003
imp 2004 80
imp 216 2005
spec 451 5 616
spec 2006 1 2007
spec 1069 1 1070
spec 93 1 616
mp 93 2009 2010
subst 187 0 1 616 1074
mp 187 616 2012
intro 2013
mp 1067 2011 2014
mp 216 2008 2015
imp 822 80
imp 885 187
imp 537 80
all 2019
imp 2020 80
imp 890 2021
imp 2022 80
imp 2018 2023
imp 2024 80
imp 2025 80
all 2026
imp 2027 80
spec 2026 5 616
imp 469 1044
imp 537 939
all 2031
imp 1054 966
all 2033
all 2034
spec 480 108 616
spec 2035 17 2036
spec 2032 5 2037
spec 2030 1 2038
mp 443 2039 616
mp 476 2029 2040
intro 2041
mp 2028 616 2042
intro 2043
gen 2044
mp 445 616 2045
intro 2046
dne 2047
mp 2017 616 2048
intro 2049
gen 2050
mp 448 2016 2051
intro 2052
dne 2053
mp 493 616 2054
intro 2055
= 0 0
imp 187 2057
* 5 0
+ 2059 1
= 2060 17
imp 2061 80
imp 363 2062
imp 2063 80
imp 2064 80
all 2065
imp 2066 80
imp 216 2067
imp 2068 80
imp 2058 2069
imp 2070 80
spec 491 0 616
intro 1074
mp 2058 616 2073
imp 216 1067
spec 185 0 616
spec 2075 1 2076
mp 216 2077 616
= 1 5
refl 1
law 2080
subst 2079 1 0 616 2081
mp 1066 2078 2082
intro 2083
dne 2084
intro 2085
mp 2068 2074 2086
intro 2087
mp 2071 2072 2088
intro 2089
mp 493 616 2090
intro 2091
mp 188 2056 2092
intro 2093
dne 2094
gen 2095
gen 2096
mp 495 1995 2097
intro 2098
spec 2075 17 2076
= 212 164
imp 2101 80
all 2102
imp 2103 80
imp 182 216
imp 2104 2105
spec 776 189 777
spec 2106 17 2107
spec 784 1 785
mp 93 2109 2010
mp 418 2108 2110
mp 384 616 616
intro 2112
intro 2113
mp 442 616 2114
intro 2115
dne 2116
mp 384 2111 2117
mp 459 2100 2118
refl 17
law 2120
subst 551 17 0 616 2121
mp 1064 2119 2122
intro 2123
dne 2124
intro 2125
mp 455 616 2126
spec 470 1 616
mp 443 2128 616
intro 2129
intro 2130
mp 473 2127 2131
intro 2132
intro 2133
gen 2134
gen 2135
gen 2136
gen 2137
mp 481 2099 2138
intro 2139
spec 413 1 616
mp 216 2141 616
imp 816 80
all 2143
imp 2144 80
imp 829 80
all 2146
imp 2147 80
refl 5
law 2149
subst 578 5 189 616 2150
= 7 164
imp 2152 80
all 2153
imp 2154 80
+ 1449 5
= 2156 123
imp 2157 80
all 2158
imp 2159 80
imp 2160 80
imp 2155 2161
imp 2162 80
imp 2163 80
all 2164
spec 437 1 616
spec 436 17 2166
= 7 496
imp 2168 80
all 2169
imp 2170 80
+ 1461 1
= 2172 274
imp 2173 80
imp 2171 2174
imp 2175 80
imp 2176 80
all 2177
imp 2178 80
imp 2179 80
all 2180
imp 2181 80
= 7 498
imp 2183 80
all 2184
imp 2185 80
+ 503 1
= 2187 636
imp 2188 80
imp 2186 2189
imp 2190 80
imp 2191 80
all 2192
imp 2193 80
imp 2194 80
all 2195
imp 2196 80
spec 2195 1 616
= 165 420
imp 2199 80
all 2200
imp 2201 80
imp 2202 2158
imp 2203 80
spec 2177 5 616
mp 2202 616 616
mp 2157 2206 616
intro 2207
mp 2204 2205 2208
intro 2209
mp 2179 2198 2210
intro 2211
mp 2197 616 2212
intro 2213
gen 2214
mp 2159 616 2215
intro 2216
dne 2217
intro 2218
mp 2160 616 616
intro 2220
intro 2221
mp 2162 616 2222
intro 2223
dne 2224
mp 2160 2219 2225
intro 2226
mp 2155 616 616
intro 2228
intro 2229
mp 2162 616 2230
intro 2231
dne 2232
mp 2155 2227 2233
intro 2234
mp 2163 2235 616
mp 2182 616 2236
intro 2237
gen 2238
mp 2165 2167 2239
intro 2240
dne 2241
subst 2148 189 5 2151 2242
mp 2145 616 2243
intro 2244
gen 2245
mp 192 2142 2246
intro 2247
dne 2248
intro 2249
gen 2250
gen 2251
mp 452 2140 2252
intro 2253
= 426 164
imp 2255 80
all 2256
imp 2257 80
imp 2258 80
imp 424 2259
imp 2260 80
imp 2261 80
all 2262
imp 2263 80
imp 436 2264
all 2265
= 2156 0
imp 2267 80
all 2268
imp 2269 80
imp 2270 80
imp 2155 2271
imp 2272 80
imp 2273 80
all 2274
imp 2275 80
ind 436
+ 55 0
= 2278 0
imp 2279 80
all 2280
imp 2281 80
imp 2282 80
imp 418 2283
imp 2284 80
spec 2274 0 616
spec 418 1 616
mp 418 616 2287
* 189 0
+ 2289 0
= 2290 0
spec 2280 0 616
* 6 0
+ 2293 0
= 2294 1
mul0 189
law 2296
add0 2289
law 2298
subst 2295 2289 0 2297 2299
mp 2291 2292 2300
intro 2301
mp 2282 2288 2302
intro 2303
mp 2285 2286 2304
intro 2305
mp 2276 2277 2306
+ 506 5
= 2308 420
imp 2309 80
all 2310
imp 2311 80
imp 2312 80
imp 2171 2313
imp 2314 80
imp 2315 80
all 2316
imp 2317 80
mp 430 616 616
intro 2319
intro 2320
mp 432 616 2321
intro 2322
dne 2323
* 498 1
+ 2325 5
= 2326 496
imp 2327 80
all 2328
imp 2329 80
imp 2330 80
imp 2186 2331
imp 2332 80
imp 2333 80
all 2334
imp 2335 80
= 6 420
imp 2337 80
s 164
+ 2339 1
= 2340 496
imp 2341 80
all 2342
imp 2343 80
+ 506 164
= 2345 420
imp 2346 80
all 2347
imp 2348 80
imp 2349 80
imp 2344 2350
imp 2351 80
spec 2334 6 616
= 165 496
imp 2354 80
all 2355
imp 2356 80
= 164 1
imp 2358 80
s 420
+ 2360 1
= 2361 5
imp 2362 80
all 2363
imp 2364 80
imp 2359 2365
imp 1594 2366
spec 206 6 616
spec 2367 420 2368
mp 2357 2369 616
mp 2338 2370 616
mp 2344 616 2371
+ 425 6
= 2373 164
spec 2347 1 616
+ 503 164
= 2376 1
s 426
+ 503 17
s 2379
= 2380 189
refl 2378
law 2382
subst 2381 426 17 616 2383
addS 425 5
law 2385
subst 2377 2378 164 2384 2386
mp 2374 2375 2387
intro 2388
mp 2349 2372 2389
intro 2390
mp 2352 2353 2391
intro 2392
mp 2336 616 2393
intro 2394
+ 506 0
= 2396 420
imp 2397 80
all 2398
imp 2399 80
imp 2400 80
imp 767 2401
imp 2402 80
spec 2334 0 616
spec 418 108 616
mp 767 616 2405
* 420 189
+ 2407 0
= 2408 164
spec 2398 189 616
+ 1886 0
= 2411 1
+ 425 420
= 1729 1
+ 61 1
+ 61 164
= 2415 2416
= 1 496
= 1 164
refl 6
law 2420
subst 2419 6 420 616 2421
refl 420
law 2423
subst 2418 420 6 2422 2424
+ 55 6
refl 2426
law 2427
subst 2417 6 420 2425 2428
subst 2414 2373 164 2387 2429
mulS 420 1
law 2431
add0 2407
law 2433
subst 2412 2407 2413 2432 2434
subst 2412 2413 164 2430 2435
mp 2409 2410 2436
intro 2437
mp 2400 2406 2438
intro 2439
mp 2403 2404 2440
intro 2441
mp 2336 616 2442
intro 2443
mp 2338 2395 2444
intro 2445
dne 2446
mp 2336 616 2447
intro 2448
gen 2449
mp 429 2324 2450
intro 2451
dne 2452
intro 2453
mp 424 616 616
intro 2455
intro 2456
mp 432 616 2457
intro 2458
dne 2459
mp 424 2454 2460
mp 2318 616 2461
intro 2462
gen 2463
mp 435 616 2464
intro 2465
dne 2466
intro 2467
gen 2468
mp 2266 2307 2469
gen 2470
mp 438 2254 2471
intro 2472
gen 2110
mp 419 2473 2474
intro 2475
spec 194 1 616
mp 188 2477 2084
intro 2478
gen 2479
mp 414 2476 2480
intro 2481
+ 274 655
= 2483 658
imp 2484 80
all 2485
imp 2486 80
imp 2487 80
all 2488
imp 2489 80
+ 636 1227
* 736 1
+ 123 2492
= 2491 2493
imp 2494 80
all 2495
imp 2496 80
imp 2497 80
all 2498
imp 2499 80
+ 274 1227
= 2501 2493
imp 2502 80
all 2503
imp 2504 80
imp 2505 80
all 2506
+ 736 1255
* 1212 1
+ 274 2509
= 2508 2510
imp 2511 80
all 2512
imp 2513 80
imp 2514 80
all 2515
imp 2516 80
* 1240 5
+ 1212 2518
* 1240 1
+ 636 2520
= 2519 2521
imp 2522 80
all 2523
imp 2524 80
imp 2525 80
all 2526
imp 2527 80
* 1212 129
+ 736 2529
= 2530 2510
imp 2531 80
all 2532
imp 2533 80
spec 2526 131 616
* 736 131
+ 636 2536
* 736 25
+ 123 2538
= 2537 2539
spec 2532 25 616
= 2530 1
* 736 108
+ 636 2543
+ 2544 1227
* 1212 123
+ 736 2546
* 1212 17
+ 2547 2548
= 2549 1
* 736 17
+ 274 2551
+ 2552 1227
+ 636 1245
+ 2554 2548
= 2555 1
+ 2501 2551
+ 636 2548
+ 2558 1245
= 2559 1
+ 2493 2551
+ 274 1255
+ 2562 1245
= 2563 1
* 1 736
* 17 736
+ 2566 123
+ 2565 2567
* 1212 131
+ 274 2569
= 1 2570
= 2570 1
+ 2565 2566
+ 123 2573
* 5 1212
* 108 1212
+ 2575 2576
+ 274 2577
= 2578 1
+ 123 2566
+ 2565 2580
+ 274 2576
+ 2575 2582
+ 2575 1
= 2583 2584
= 1407 1551
spec 15 123 616
spec 2586 2566 2587
refl 2581
law 2589
subst 2585 2580 2567 2588 2590
+ 274 2584
+ 2575 1407
= 2592 2593
+ 636 8
+ 5 1412
= 2595 2596
all 2597
spec 34 123 616
spec 2598 2565 2599
spec 2594 2566 2600
subst 2579 2581 2568 2591 2601
= 2570 1407
= 2569 1
* 736 42
* 1212 367
= 2606 1
+ 2492 2551
+ 1255 1245
= 2609 1
+ 2565 2551
+ 2575 1245
= 2612 2584
* 1 1212
= 2509 2614
spec 63 736 616
spec 2615 17 2616
refl 2611
law 2618
subst 2613 2551 2566 2617 2619
+ 1 1245
= 2609 2621
spec 2615 1 2616
refl 2608
law 2624
subst 2622 2492 2565 2623 2625
subst 2610 2611 2573 2620 2626
* 1212 8
+ 1255 2509
= 2628 2629
* 1240 8
+ 2518 2520
= 2631 2632
all 2633
spec 71 736 616
spec 2634 1 2635
spec 2630 17 2636
subst 2607 2608 2573 2627 2637
= 2569 2509
+ 1 108
= 109 2640
spec 15 17 616
spec 2641 1 2642
refl 2538
law 2644
subst 2639 25 42 2643 2645
subst 2604 2605 2573 2638 2646
refl 2539
law 2648
subst 2603 2538 2573 2647 2649
subst 2572 2574 2568 2602 2650
subst 2571 2539 2568 2651 2649
+ 2565 123
+ 2653 2566
+ 2575 274
+ 2655 2576
= 2656 1
+ 2655 1
= 2658 2593
* 17 1240
+ 2660 5
+ 2661 1
+ 2660 8
= 2662 2663
all 2664
spec 23 2565 616
spec 2665 123 2666
spec 2659 2566 2667
subst 2657 2581 2568 2591 2668
+ 2653 2551
+ 2655 1245
= 2671 2658
refl 2670
law 2673
subst 2672 2551 2566 2617 2674
= 2563 2621
= 2562 1
+ 123 2565
spec 2586 2565 2587
= 2562 1407
refl 2493
law 2681
subst 2680 2492 2565 2623 2682
subst 2677 2678 2653 2679 2683
refl 2561
law 2685
subst 2676 2493 2653 2684 2686
subst 2564 2670 2654 2675 2687
subst 2564 2654 2568 2669 2688
subst 2564 2568 2539 2652 2689
= 2559 2621
refl 2557
law 2692
subst 2691 2501 2493 616 2693
subst 2560 2561 2539 2690 2694
* 5 736
+ 2566 274
+ 2696 2697
= 1 2559
+ 2696 274
+ 2700 2566
* 17 1212
+ 2702 636
+ 2703 2576
= 2704 1
+ 274 2566
+ 2696 2706
+ 636 2576
+ 2702 2708
+ 2702 1
= 2709 2710
+ 1 636
= 1412 2712
spec 15 274 616
spec 2713 2566 2714
refl 2707
law 2716
subst 2711 2706 2697 2715 2717
+ 2703 1
+ 2702 1412
= 2719 2720
* 108 1240
+ 2722 5
+ 2723 1
+ 2722 8
= 2724 2725
all 2726
spec 23 2696 616
spec 2727 274 2728
spec 2721 2566 2729
subst 2705 2707 2698 2718 2730
+ 2700 2551
+ 2703 1245
= 2733 2719
refl 2732
law 2735
subst 2734 2551 2566 2617 2736
= 2558 1
+ 274 2696
spec 2713 2696 2714
= 2558 1412
spec 2615 5 2616
refl 2501
law 2743
subst 2741 1227 2696 2742 2744
subst 2738 2739 2700 2740 2745
subst 2691 2501 2700 2746 2693
subst 2560 2732 2701 2737 2747
subst 2560 2701 2698 2731 2748
subst 2699 2557 2698 2749 2693
+ 2697 2696
+ 2576 636
+ 2752 2702
= 2753 1
+ 2566 2700
+ 2576 2710
+ 2576 1
+ 2702 2757
= 2756 2758
* 123 1240
+ 2760 8
+ 2760 1
+ 5 2762
= 2761 2763
all 2764
spec 34 2566 616
spec 2765 2696 2766
spec 2759 274 2767
+ 2566 2739
+ 636 2702
+ 2576 2770
= 2771 2757
refl 2769
law 2773
subst 2772 2739 2700 2740 2774
+ 2752 1
+ 2576 1412
= 2776 2777
+ 2760 5
+ 2779 1
= 2780 2761
all 2781
spec 23 2566 616
spec 2782 274 2783
spec 2778 2696 2784
subst 2754 2769 2755 2775 2785
subst 2754 2755 2698 2768 2786
+ 2697 1227
+ 2752 2548
= 2789 2776
refl 2788
law 2791
subst 2790 1227 2696 2742 2792
+ 1 2548
= 2555 2794
= 2554 1
= 2554 1412
refl 2552
law 2798
subst 2797 2551 2566 2617 2799
subst 2796 2706 2697 2715 2800
refl 2553
law 2802
subst 2795 2552 2697 2801 2803
subst 2556 2788 2751 2793 2804
subst 2556 2751 2698 2787 2805
subst 2556 2698 2557 2750 2806
subst 2556 2557 2539 2695 2807
= 2549 2794
refl 2545
law 2810
subst 2809 2544 2552 616 2811
subst 2550 2553 2539 2808 2812
* 108 736
+ 2814 636
+ 2696 2815
= 1 2549
+ 2815 2696
* 123 1212
+ 2819 736
+ 2820 2702
= 2821 1
+ 2696 636
+ 2814 2823
+ 2819 2710
+ 2819 1
+ 2702 2826
= 2825 2827
* 274 1240
+ 2829 8
+ 2829 1
+ 5 2831
= 2830 2832
all 2833
spec 34 2814 616
spec 2834 2696 2835
spec 2828 636 2836
+ 636 2696
+ 2814 2838
+ 736 2702
+ 2819 2840
= 2841 2826
+ 736 1
+ 1 736
= 2843 2844
spec 15 636 616
spec 2845 2696 2846
refl 2839
law 2848
subst 2842 2838 2823 2847 2849
+ 2820 1
+ 2819 2843
= 2851 2852
+ 2829 5
+ 2854 1
= 2855 2830
all 2856
spec 23 2814 616
spec 2857 636 2858
spec 2853 2696 2859
subst 2822 2839 2824 2850 2860
subst 2822 2824 2816 2837 2861
+ 2815 1227
+ 2820 2548
= 2864 2851
refl 2863
law 2866
subst 2865 1227 2696 2742 2867
= 2547 1
+ 636 2814
spec 2845 2814 2846
= 2547 2843
spec 2615 108 2616
refl 2544
law 2874
subst 2872 2543 2814 2873 2875
subst 2869 2870 2815 2871 2876
subst 2809 2544 2815 2877 2811
subst 2550 2863 2818 2868 2878
subst 2550 2818 2816 2862 2879
subst 2817 2545 2816 2880 2811
+ 2696 2814
+ 636 2882
+ 2702 2819
+ 736 2884
= 2885 1
+ 2696 2870
+ 736 2819
+ 2702 2888
= 2889 2710
refl 2887
law 2891
subst 2890 2870 2815 2871 2892
+ 736 2710
+ 2702 2843
= 2894 2895
+ 1212 8
+ 1212 1
+ 5 2898
= 2897 2899
all 2900
spec 34 636 616
spec 2901 2696 2902
spec 2896 2814 2903
subst 2886 2887 2816 2893 2904
= 2530 2843
= 2529 1
* 736 367
* 1212 273
= 2909 1
+ 1227 2543
+ 2548 2546
= 2912 1
+ 2696 2543
+ 2702 2546
= 2915 2710
refl 2914
law 2917
subst 2916 2543 2814 2873 2918
+ 1 2546
= 2912 2920
refl 2911
law 2922
subst 2921 1227 2696 2742 2923
subst 2913 2914 2882 2919 2924
* 1212 25
+ 2548 2509
= 2926 2927
spec 2634 5 2635
spec 2928 108 2929
subst 2910 2911 2882 2925 2930
= 2529 2509
= 124 1548
spec 15 108 616
spec 2933 5 2934
refl 2536
law 2936
subst 2932 131 367 2935 2937
subst 2907 2908 2882 2931 2938
refl 2537
law 2940
subst 2906 2536 2882 2939 2941
subst 2542 2883 2816 2905 2942
subst 2542 2816 2545 2881 2943
subst 2542 2545 2539 2813 2944
mp 2540 2541 2945
intro 2946
mp 2534 2535 2947
intro 2948
mp 2528 616 2949
intro 2950
gen 2951
mp 2504 616 2952
intro 2953
dne 2954
mp 2517 616 2955
intro 2956
gen 2957
mp 2507 616 2958
intro 2959
dne 2960
mp 2500 616 2961
intro 2962
gen 2963
mp 291 616 2964
intro 2965
dne 2966
mp 2490 616 2967
intro 2968
gen 2969
mp 294 616 2970
intro 2971
dne 2972
intro 2973
intro 2974
gen 2975
gen 2976
gen 2977
gen 2978
mp 412 2482 2979
intro 2980
= 8 108
imp 2982 80
all 2983
imp 2984 80
imp 2985 539
imp 117 2986
spec 210 5 616
spec 2987 1 2988
+ 5 123
= 518 2990
imp 2991 80
all 2992
imp 2993 80
imp 2994 117
imp 406 2995
+ 5 274
= 165 2997
imp 2998 80
all 2999
imp 3000 80
imp 3001 104
imp 674 3002
all 3003
spec 375 17 616
spec 3004 5 3005
spec 2996 1 3006
mp 311 3007 616
= 109 367
imp 3009 80
all 3010
imp 3011 80
= 518 123
imp 3013 80
all 3014
imp 3015 80
= 124 5
imp 3017 80
all 3018
imp 3019 80
imp 3020 1594
imp 3016 3021
= 497 17
imp 3023 80
all 3024
imp 3025 80
imp 104 771
imp 3026 3027
all 3028
spec 121 6 616
spec 3029 17 3030
spec 3022 42 3031
mp 380 3032 616
spec 3010 1 616
mp 1005 3034 2643
intro 3035
mp 3012 3033 3036
mp 371 3008 3037
mp 104 2989 3038
= 7 277
imp 3040 80
all 3041
imp 3042 80
= 165 2990
imp 3044 80
all 3045
imp 3046 80
imp 3047 104
imp 399 3048
spec 3004 1 3005
spec 3049 5 3050
+ 17 275
+ 123 278
= 3052 3053
imp 3054 80
all 3055
imp 3056 80
imp 3057 80
all 3058
imp 3059 80
imp 406 3060
+ 17 655
= 3062 658
imp 3063 80
all 3064
imp 3065 80
imp 3066 80
all 3067
imp 3068 80
imp 674 3069
all 3070
spec 323 17 616
spec 3071 5 3072
spec 3061 1 3073
mp 311 3074 616
mp 320 3051 3075
= 109 277
imp 3077 80
all 3078
imp 3079 80
imp 3020 182
imp 611 3081
+ 5 17
imp 104 1594
imp 607 3084
all 3085
spec 121 189 616
spec 3086 17 3087
spec 3082 3083 3088
mp 384 3089 616
= 18 3083
spec 3078 5 616
spec 2641 5 2642
mp 3091 3092 3093
intro 3094
mp 3080 3090 3095
mp 3043 3076 3096
mp 200 3039 3097
intro 3098
intro 3099
intro 3100
gen 3101
gen 3102
gen 3103
mp 390 2981 3104
intro 3105
= 165 17
imp 3107 80
all 3108
imp 3109 80
spec 177 5 616
+ 367 1
= 3112 17
imp 3113 80
all 3114
imp 3115 80
= 518 273
imp 3117 80
all 3118
imp 3119 80
+ 273 1
= 3121 5
imp 3122 80
all 3123
imp 3124 80
imp 3125 1594
imp 3120 3126
spec 3029 42 3030
spec 3127 5 3128
mp 371 3129 616
imp 182 3125
imp 399 3131
+ 17 274
+ 3133 1
= 3134 5
imp 3135 80
all 3136
imp 3137 80
imp 182 3138
imp 674 3139
all 3140
spec 358 17 616
spec 3141 1 3142
spec 3132 5 3143
mp 320 3144 3075
imp 117 80
imp 3146 384
spec 365 5 616
spec 3147 1 3148
mp 196 3149 616
mp 363 3145 3150
mp 3116 3130 3151
mp 3110 3111 3152
intro 3153
dne 3154
intro 3155
intro 3156
gen 3157
gen 3158
gen 3159
mp 376 3106 3160
intro 3161
imp 2079 80
spec 206 1 616
spec 205 5 3164
imp 3146 2985
spec 202 5 616
spec 3166 1 3167
mp 196 3168 616
mp 200 3165 3169
imp 539 117
spec 106 5 616
spec 3171 1 3172
subst 2079 1 5 616 2081
mp 100 3173 3174
mp 104 616 3175
intro 3176
mp 3163 3170 3177
intro 3178
gen 3179
gen 3180
mp 366 3162 3181
intro 3182
= 25 164
imp 3184 80
all 3185
imp 3186 80
= 109 420
imp 3188 80
all 3189
imp 3190 80
imp 1594 117
imp 3191 3192
= 124 17
imp 3194 80
all 3195
imp 3196 80
imp 104 3020
imp 3197 3198
all 3199
spec 121 5 616
spec 3200 6 3201
spec 3193 1 3202
spec 98 5 616
mp 3187 3203 3204
mp 182 3205 616
+ 108 123
+ 3207 1
= 3208 17
imp 3209 80
all 3210
imp 3211 80
= 155 17
imp 3213 80
all 3214
imp 3215 80
= 3208 131
imp 3217 80
all 3218
imp 3219 80
+ 123 274
+ 3221 1
= 3222 129
imp 3223 80
all 3224
imp 3225 80
= 130 5
imp 3227 80
all 3228
imp 3229 80
= 3222 5
imp 3231 80
all 3232
imp 3233 80
imp 3230 3234
imp 3226 3235
+ 274 636
+ 3237 1
= 3238 17
imp 3239 80
all 3240
imp 3241 80
= 3238 5
imp 3243 80
all 3244
imp 3245 80
imp 104 3246
imp 3242 3247
all 3248
spec 121 277 616
spec 3249 25 3250
spec 3236 5 3251
= 109 108
imp 3253 80
all 3254
imp 3255 80
= 124 123
imp 3257 80
all 3258
imp 3259 80
= 1407 5
imp 3261 80
all 3262
imp 3263 80
+ 123 5
= 3222 3265
imp 3266 80
all 3267
imp 3268 80
imp 3264 3269
imp 3260 3270
= 1407 274
imp 3272 80
all 3273
imp 3274 80
+ 274 17
+ 3276 1
+ 274 5
= 3277 3278
imp 3279 80
all 3280
imp 3281 80
imp 104 3282
imp 3275 3283
all 3284
= 1412 108
imp 3286 80
all 3287
imp 3288 80
+ 636 17
+ 3290 1
= 3291 131
imp 3292 80
all 3293
imp 3294 80
imp 104 3295
imp 3289 3296
all 3297
all 3298
spec 140 17 616
spec 3299 17 3300
spec 3285 108 3301
spec 3271 1 3302
spec 88 17 616
mp 3256 3303 3304
= 303 5
imp 3306 80
all 3307
imp 3308 80
= 278 5
imp 3310 80
all 3311
imp 3312 80
imp 188 3264
imp 3313 3314
spec 230 108 616
spec 3315 1 3316
+ 129 278
= 287 3318
imp 3319 80
all 3320
imp 3321 80
imp 3322 80
all 3323
imp 3324 80
imp 3325 3309
imp 3309 3325
imp 3327 80
imp 3326 3328
+ 3276 657
= 2483 3330
imp 3331 80
all 3332
imp 3333 80
imp 3334 80
all 3335
imp 3336 80
imp 3337 3313
imp 3313 3337
imp 3339 80
imp 3338 3340
imp 3341 80
+ 108 1227
+ 333 2492
= 3343 3344
imp 3345 80
all 3346
imp 3347 80
imp 3348 80
all 3349
imp 3350 80
= 657 5
imp 3352 80
all 3353
imp 3354 80
imp 3351 3355
imp 3355 3351
imp 3357 80
imp 3356 3358
imp 3359 80
all 3360
spec 348 108 616
spec 3361 17 3362
spec 3342 1 3363
mp 3326 616 616
intro 3365
intro 3366
mp 3329 3364 3367
intro 3368
dne 3369
= 2483 667
imp 3371 80
all 3372
imp 3373 80
imp 3374 80
all 3375
imp 3376 80
= 1 131
refl 25
law 3379
subst 3378 25 5 616 3380
subst 3377 5 25 3381 616
mp 3325 3370 3382
mp 3309 3317 3383
mp 188 3384 616
mp 3020 3305 3385
mp 3220 3252 3386
= 131 1
imp 3388 3230
spec 106 25 616
spec 3389 5 3390
mp 101 3391 616
mp 3216 3387 3392
intro 3393
imp 771 1206
spec 185 17 616
spec 3395 5 3396
mp 607 3397 616
+ 17 0
= 860 1
= 860 109
refl 3399
law 3402
subst 3401 0 1 2082 3403
subst 3400 25 5 616 3404
= 1 860
add0 17
law 3407
subst 3406 3399 17 3408 3403
subst 1154 3399 5 3405 3409
mp 37 3398 3410
intro 3411
mp 188 3394 3412
mp 3212 616 3413
intro 3414
gen 3415
mp 103 3206 3416
intro 3417
dne 3418
intro 3419
intro 3420
gen 3421
gen 3422
gen 3423
mp 359 3183 3424
intro 3425
+ 0 303
= 312 3427
imp 3428 80
all 3429
imp 3430 80
imp 3431 80
all 3432
imp 3433 80
+ 0 278
= 3052 3435
imp 3436 80
all 3437
imp 3438 80
imp 3439 80
all 3440
imp 3441 80
imp 3442 3309
spec 271 17 616
spec 3443 1 3444
+ 333 301
+ 860 303
= 3446 3447
imp 3448 80
all 3449
imp 3450 80
imp 3451 80
all 3452
imp 3453 80
+ 277 275
+ 3399 278
= 3455 3456
imp 3457 80
all 3458
imp 3459 80
imp 3460 80
all 3461
imp 3462 80
= 391 3435
imp 3464 80
all 3465
imp 3466 80
imp 3467 80
all 3468
imp 3469 80
imp 3463 3470
+ 273 655
+ 277 657
= 3472 3473
imp 3474 80
all 3475
imp 3476 80
imp 3477 80
all 3478
imp 3479 80
imp 3480 665
all 3481
+ 273 1227
+ 277 2492
= 3483 3484
imp 3485 80
all 3486
imp 3487 80
imp 3488 80
all 3489
imp 3490 80
+ 123 1227
+ 108 2492
= 3492 3493
imp 3494 80
all 3495
imp 3496 80
imp 3497 80
all 3498
imp 3499 80
imp 3491 3500
all 3501
all 3502
spec 299 17 616
spec 3503 1 3504
spec 3482 0 3505
spec 3471 5 3506
+ 123 108
+ 3508 275
= 3509 392
imp 3510 80
all 3511
imp 3512 80
imp 3513 80
all 3514
imp 3515 80
+ 5 0
= 1 3399
add0 5
law 3519
refl 3517
law 3521
subst 3518 3517 5 3520 3522
refl 8
law 3524
spec 3061 8 3073
mp 341 3526 616
subst 3060 8 8 3525 3527
subst 3516 5 3517 3523 3528
mp 3454 3507 3529
mp 3434 3445 3530
intro 3531
mp 342 616 3532
= 3446 313
imp 3534 80
all 3535
imp 3536 80
imp 3537 80
all 3538
imp 3539 80
+ 3508 278
= 3052 3541
imp 3542 80
all 3543
imp 3544 80
imp 3545 80
all 3546
imp 3547 80
imp 3516 3548
spec 3071 8 3072
spec 3549 5 3550
+ 123 0
+ 3552 278
= 3052 3553
imp 3554 80
all 3555
imp 3556 80
imp 3557 80
all 3558
imp 3559 80
imp 3470 3463
imp 665 3480
all 3562
imp 3500 3491
all 3564
all 3565
spec 328 17 616
spec 3566 1 3567
spec 3563 0 3568
spec 3561 5 3569
imp 3309 3442
spec 331 17 616
spec 3571 1 3572
mp 250 3573 616
mp 3434 3570 3574
subst 3560 8 8 3525 3575
subst 3516 3517 5 3520 3576
mp 3540 3551 3577
intro 3578
mp 343 3533 3579
intro 3580
gen 3581
gen 3582
gen 3583
mp 349 3426 3584
intro 3585
= 302 3427
imp 3587 80
all 3588
imp 3589 80
imp 3590 80
all 3591
imp 3592 80
+ 17 856
= 3594 262
imp 3595 80
all 3596
imp 3597 80
spec 3591 0 616
+ 5 849
+ 0 67
= 3600 3601
spec 3596 1 616
= 3594 1
= 144 1
+ 0 144
= 1 3606
= 3606 1
+ 0 992
spec 3 992 616
= 3606 2
refl 3601
law 3612
subst 3611 67 992 999 3613
subst 3608 3609 992 3610 3614
subst 3607 3601 992 3615 3613
subst 3605 992 3601 3616 999
= 1 144
refl 67
law 3619
subst 3618 67 5 616 3620
subst 539 67 3601 3617 3621
= 3594 25
refl 3600
law 3624
subst 3623 849 0 865 3625
subst 3604 3517 5 3520 3626
subst 3604 5 3601 3622 3627
mp 3602 3603 3628
intro 3629
mp 3598 3599 3630
intro 3631
mp 3593 616 3632
intro 3633
gen 3634
mp 226 616 3635
intro 3636
dne 3637
intro 3638
gen 3639
gen 3640
mp 332 3586 3641
intro 3642
+ 108 274
+ 3644 655
+ 3207 657
= 3645 3646
imp 3647 80
all 3648
imp 3649 80
imp 3650 80
all 3651
imp 3652 80
+ 123 636
+ 3654 1227
+ 3221 2492
= 3655 3656
imp 3657 80
all 3658
imp 3659 80
imp 3660 80
all 3661
imp 3662 80
* 636 17
+ 3644 3664
= 3665 3646
imp 3666 80
all 3667
imp 3668 80
spec 3661 5 616
spec 3667 1 616
= 3665 1
+ 17 287
+ 274 3664
+ 108 3674
= 3675 1
+ 17 288
+ 108 656
= 3678 1
+ 1623 277
+ 3207 655
= 1 3681
= 3681 1
+ 277 1623
* 5 636
+ 3207 3685
= 3686 1
+ 1623 108
+ 17 3688
+ 3685 1
+ 108 3690
+ 3685 109
= 3691 3692
+ 123 8
+ 5 124
= 3694 3695
all 3696
spec 34 17 616
spec 3697 1623 3698
spec 3693 108 3699
+ 108 1623
+ 17 3701
+ 123 3685
+ 108 3703
= 3704 109
spec 2933 1623 2934
refl 3702
law 3707
subst 3705 3701 3688 3706 3708
+ 108 124
= 3208 3710
+ 3265 1
= 3712 3694
all 3713
spec 23 17 616
spec 3714 108 3715
spec 3711 1623 3716
subst 3687 3702 3689 3709 3717
subst 3687 3689 3680 3700 3718
= 3681 3208
* 1 636
= 657 3721
spec 63 274 616
spec 3722 1 3723
refl 279
law 3725
subst 3720 278 1623 3724 3726
subst 3683 3684 3680 3719 3727
subst 3682 279 3680 3728 3726
= 3678 109
= 656 1
= 656 124
refl 288
law 3733
subst 3732 278 1623 3724 3734
subst 3731 3701 3688 3706 3735
refl 3677
law 3737
subst 3730 288 3688 3736 3738
subst 3679 3689 3680 3700 3739
subst 3679 3680 279 3729 3740
= 3675 109
refl 3673
law 3743
subst 3742 287 288 616 3744
subst 3676 3677 279 3741 3745
* 5 274
+ 3747 273
= 1 3675
+ 3747 123
+ 17 3750
* 17 636
+ 3752 1
+ 108 3753
+ 3752 109
= 3754 3755
spec 3697 3747 3698
spec 3756 123 3757
= 3674 1
+ 123 3747
spec 2586 3747 2587
= 3674 1407
spec 3722 5 3723
refl 287
law 3764
subst 3762 275 3747 3763 3765
subst 3759 3760 3750 3761 3766
subst 3742 287 3750 3767 3744
subst 3676 3751 3748 3758 3768
subst 3749 3673 3748 3769 3744
+ 273 3747
+ 3644 3752
= 3772 1
+ 17 3760
+ 274 3752
+ 108 3775
= 3776 109
refl 3774
law 3778
subst 3777 3760 3750 3761 3779
+ 3644 1
+ 108 1407
= 3781 3782
spec 3714 123 3715
spec 3783 3747 3784
subst 3773 3774 3751 3780 3785
subst 3773 3751 3748 3758 3786
= 3665 3781
refl 276
law 3789
subst 3788 275 3747 3763 3790
subst 3672 3771 3748 3787 3791
subst 3672 3748 3673 3770 3792
subst 3672 3673 279 3746 3793
mp 280 3671 3794
intro 3795
mp 3669 3670 3796
intro 3797
mp 3663 616 3798
intro 3799
gen 3800
mp 291 616 3801
intro 3802
dne 3803
mp 3653 616 3804
intro 3805
gen 3806
mp 294 616 3807
intro 3808
dne 3809
intro 3810
gen 3811
gen 3812
gen 3813
gen 3814
mp 329 3643 3815
intro 3816
= 391 3053
imp 3818 80
all 3819
imp 3820 80
imp 3821 80
all 3822
imp 3823 80
+ 274 657
= 656 3825
imp 3826 80
all 3827
imp 3828 80
imp 3829 80
all 3830
imp 3831 80
spec 3830 1 616
= 304 302
spec 3819 5 616
+ 123 927
= 1 3836
refl 302
law 3838
subst 3837 302 304 616 3839
mp 3834 3835 3840
intro 3841
mp 3821 3833 3842
intro 3843
mp 3832 616 3844
intro 3845
gen 3846
mp 307 616 3847
intro 3848
dne 3849
mp 3824 616 3850
intro 3851
gen 3852
mp 310 616 3853
intro 3854
dne 3855
intro 3856
gen 3857
gen 3858
gen 3859
mp 324 3817 3860
intro 3861
+ 123 657
= 2483 3863
imp 3864 80
all 3865
imp 3866 80
imp 3867 80
all 3868
imp 3869 80
+ 274 2492
= 2491 3871
imp 3872 80
all 3873
imp 3874 80
imp 3875 80
all 3876
imp 3877 80
= 3674 3863
imp 3879 80
all 3880
imp 3881 80
spec 3876 5 616
spec 3880 1 616
= 3673 3677
+ 1 3674
+ 1 656
= 3886 3887
= 3674 656
imp 3888 3889
+ 1 2544
= 3891 13
= 2544 5
imp 3892 3893
all 3894
spec 46 287 616
spec 3895 288 3896
spec 3890 17 3897
= 1 3678
subst 3899 3677 3680 3740 3738
subst 3683 3680 3677 3900 3728
subst 3672 279 3677 3901 616
= 1 3665
subst 3903 276 3748 3792 3790
subst 3676 3748 276 3904 3769
subst 3676 276 3677 3902 3905
mp 3885 3898 3906
mp 289 3884 3907
intro 3908
mp 3882 3883 3909
intro 3910
mp 3878 616 3911
intro 3912
gen 3913
mp 282 616 3914
intro 3915
dne 3916
mp 3870 616 3917
intro 3918
gen 3919
mp 285 616 3920
intro 3921
dne 3922
intro 3923
gen 3924
gen 3925
gen 3926
gen 3927
mp 300 3862 3928
intro 3929
= 303 108
imp 3931 80
all 3932
imp 3933 80
+ 108 142
= 303 3935
imp 3936 80
all 3937
imp 3938 80
= 303 142
imp 3940 80
all 3941
imp 3942 80
= 278 3265
imp 3944 80
all 3945
imp 3946 80
= 278 123
imp 3948 80
all 3949
imp 3950 80
imp 3947 3951
imp 3313 3952
= 657 18
imp 3954 80
all 3955
imp 3956 80
= 657 17
imp 3958 80
all 3959
imp 3960 80
imp 3957 3961
imp 3355 3962
all 3963
spec 259 108 616
spec 3964 17 3965
spec 3953 144 3966
= 144 144
spec 3941 5 616
refl 144
law 3970
mp 3968 3969 3971
intro 3972
mp 3943 3967 3973
= 238 261
spec 3937 1 616
= 301 1
= 1 3935
refl 261
law 3979
subst 3978 261 262 616 3980
+ 0 301
= 1 3982
= 3982 1
+ 0 996
spec 3 996 616
= 3982 2
* 1 123
= 303 3988
spec 63 108 616
spec 3989 1 3990
refl 262
law 3992
subst 3987 238 996 3991 3993
subst 3984 3985 996 3986 3994
subst 3983 262 996 3995 3993
subst 3977 996 262 3996 3991
subst 3977 262 261 3981 3997
mp 3975 3976 3998
intro 3999
mp 3939 3974 4000
mp 3934 616 4001
intro 4002
gen 4003
mp 265 616 4004
intro 4005
dne 4006
mp 242 616 4007
intro 4008
gen 4009
mp 268 616 4010
intro 4011
dne 4012
intro 4013
gen 4014
gen 4015
mp 272 3930 4016
intro 4017
= 238 3083
imp 4019 80
all 4020
imp 4021 80
= 303 17
imp 4023 80
all 4024
imp 4025 80
= 303 18
imp 4027 80
all 4028
imp 4029 80
imp 4030 3309
imp 4026 4031
= 278 17
imp 4033 80
all 4034
imp 4035 80
= 278 18
imp 4037 80
all 4038
imp 4039 80
imp 4040 3313
imp 4036 4041
all 4042
spec 254 17 616
spec 4043 1 4044
spec 4032 5 4045
mp 250 4046 616
spec 1005 1 1006
subst 3309 8 13 4048 616
mp 4022 4047 4049
intro 4050
intro 4051
gen 4052
gen 4053
gen 4054
mp 260 4018 4055
intro 4056
= 303 333
imp 4058 80
all 4059
= 278 108
imp 4061 80
all 4062
imp 4063 80
+ 3508 1
= 4065 123
imp 4066 80
all 4067
imp 4068 80
spec 83 123 616
subst 3355 0 17 2122 4070
intro 4071
= 109 0
imp 4073 80
all 4074
imp 4075 80
spec 236 17 616
+ 0 123
= 3208 4078
imp 4079 80
all 4080
imp 4081 80
+ 0 5
= 3712 4083
imp 4084 80
all 4085
imp 4086 80
= 124 0
imp 4088 80
all 4089
imp 4090 80
imp 4087 4091
+ 3278 1
= 4093 18
imp 4094 80
all 4095
imp 4096 80
= 1407 17
imp 4098 80
all 4099
imp 4100 80
imp 4097 4101
all 4102
spec 162 17 616
spec 4103 0 4104
spec 4092 108 4105
= 4065 4078
imp 4107 80
all 4108
imp 4109 80
= 3208 3508
imp 4111 80
all 4112
imp 4113 80
+ 274 123
= 3222 4115
imp 4116 80
all 4117
imp 4118 80
+ 4115 1
= 4120 5
imp 4121 80
all 4122
imp 4123 80
imp 4124 3234
imp 4119 4125
+ 0 108
spec 3249 333 3250
spec 4126 4127 4128
= 277 333
= 3207 1
imp 4131 3234
spec 106 277 616
spec 4132 333 4133
= 1 3508
spec 2933 17 2934
refl 333
law 4137
subst 4135 333 277 4136 4138
mp 4130 4134 4139
mp 4114 4129 4140
= 124 4078
imp 4142 80
all 4143
imp 4144 80
= 4120 274
imp 4146 80
all 4147
imp 4148 80
imp 3264 4124
imp 4149 4150
+ 636 274
+ 4152 1
= 4153 17
imp 4154 80
all 4155
imp 4156 80
= 4153 5
imp 4158 80
all 4159
imp 4160 80
imp 104 4161
imp 4157 4162
all 4163
spec 121 333 616
spec 4164 108 4165
spec 4151 4127 4166
mp 4069 4167 616
= 108 4127
= 123 1
imp 4170 3264
spec 106 108 616
spec 4171 4127 4172
= 1 4078
spec 3 108 616
refl 4127
law 4176
subst 4174 4127 108 4175 4177
mp 4169 4173 4178
mp 4145 4168 4179
mp 4110 4141 4180
mp 4082 4106 4181
mp 4076 4077 4182
mp 453 4072 4183
intro 4184
= 1176 123
imp 4186 80
all 4187
imp 4188 80
= 4065 275
imp 4190 80
all 4191
imp 4192 80
= 4120 3664
imp 4194 80
all 4195
imp 4196 80
+ 3664 1
= 4198 5
imp 4199 80
all 4200
imp 4201 80
imp 4202 4124
imp 4197 4203
spec 4164 303 4165
spec 4204 108 4205
= 333 303
= 3508 1
imp 4208 4124
spec 106 333 616
spec 4209 303 4210
= 1 275
refl 303
law 4213
subst 4212 303 333 616 4214
mp 4207 4211 4215
mp 4193 4206 4216
= 928 123
imp 4218 80
all 4219
imp 4220 80
= 1176 927
imp 4222 80
all 4223
imp 4224 80
* 636 108
= 4198 4226
imp 4227 80
all 4228
imp 4229 80
+ 4226 1
= 4231 5
imp 4232 80
all 4233
imp 4234 80
imp 4235 4202
imp 4230 4236
+ 2543 1
= 4238 17
imp 4239 80
all 4240
imp 4241 80
= 4238 5
imp 4243 80
all 4244
imp 4245 80
imp 104 4246
imp 4242 4247
all 4248
spec 121 303 616
spec 4249 301 4250
spec 4237 108 4251
= 1412 636
imp 4253 80
all 4254
imp 4255 80
= 4198 655
imp 4257 80
all 4258
imp 4259 80
imp 104 4260
imp 4256 4261
= 2843 736
imp 4263 80
all 4264
imp 4265 80
+ 2551 1
= 4267 1227
imp 4268 80
all 4269
imp 4270 80
imp 104 4271
imp 4266 4272
all 4273
= 2898 108
imp 4275 80
all 4276
imp 4277 80
+ 2548 1
= 4279 144
imp 4280 80
all 4281
imp 4282 80
imp 104 4283
imp 4278 4284
all 4285
all 4286
spec 153 123 616
spec 4287 123 4288
spec 4274 1 4289
spec 4262 5 4290
spec 88 123 616
mp 3275 4291 4292
mp 200 4293 3169
mp 4225 4252 4294
= 301 108
= 927 1
imp 4297 4235
spec 106 301 616
spec 4298 108 4299
mp 4296 4300 616
mp 4221 4295 4301
mp 4189 4217 4302
mp 4069 4185 4303
mp 4064 616 4304
intro 4305
= 657 123
imp 4307 80
all 4308
imp 4309 80
spec 4308 1 616
= 3053 3508
+ 1 655
= 4313 1548
= 655 123
imp 4314 4315
+ 1 2551
= 4317 13
= 2551 5
imp 4318 4319
all 4320
spec 46 278 616
spec 4321 108 4322
spec 4316 123 4323
= 2483 1
+ 927 278
+ 4226 655
= 4327 1
* 274 25
* 636 131
= 4330 1
= 4330 657
refl 4329
law 4333
subst 4332 25 5 616 4334
subst 4331 275 3508 616 4335
= 1 4330
* 636 109
+ 4226 657
= 4338 4339
* 736 8
+ 1227 2492
= 4341 4342
all 4343
spec 71 274 616
spec 4344 17 4345
spec 4340 1 4346
subst 4337 4329 4326 4347 4334
subst 4328 4329 3508 4336 4348
= 2483 4313
= 1 4226
refl 927
law 4352
subst 4351 927 123 616 4353
refl 3053
law 4355
subst 4350 123 927 4354 4356
subst 4325 4326 3508 4349 4357
mp 4312 4324 4358
mp 4061 4311 4359
intro 4360
mp 4310 616 4361
intro 4362
gen 4363
mp 103 616 4364
intro 4365
dne 4366
mp 4064 616 4367
intro 4368
mp 196 4306 4369
intro 4370
dne 4371
mp 4064 616 4372
intro 4373
gen 4374
mp 4060 616 4375
intro 4376
dne 4377
mp 4026 616 4378
intro 4379
gen 4380
mp 241 616 4381
intro 4382
dne 4383
intro 4384
intro 4385
gen 4386
gen 4387
gen 4388
mp 255 4057 4389
intro 4390
spec 210 1 616
spec 209 0 4392
mp 235 4393 616
mp 93 4394 2010
intro 4395
gen 4396
mp 237 4391 4397
intro 4398
= 809 17
imp 4400 80
all 4401
imp 4402 80
= 109 144
imp 4404 80
all 4405
imp 4406 80
= 124 142
imp 4408 80
all 4409
imp 4410 80
= 143 5
imp 4412 80
all 4413
imp 4414 80
imp 4415 3020
imp 4411 4416
imp 104 3264
imp 4101 4418
all 4419
spec 121 17 616
spec 4420 67 4421
spec 4417 5 4422
= 124 301
imp 4424 80
all 4425
imp 4426 80
imp 216 4427
spec 222 17 616
spec 4428 1 4429
mp 216 4430 2015
mp 4407 4423 4431
imp 3605 4415
spec 106 67 616
spec 4433 5 4434
mp 224 4435 616
mp 4403 4432 4436
intro 4437
= 144 238
subst 4439 1 0 616 3620
subst 3605 849 0 865 4440
subst 539 67 0 4441 3621
mp 454 616 4442
intro 4443
mp 188 4438 4444
mp 113 616 4445
intro 4446
gen 4447
mp 226 616 4448
intro 4449
dne 4450
intro 4451
intro 4452
gen 4453
gen 4454
mp 231 4399 4455
intro 4456
* 17 51
+ 4458 1
= 4459 66
imp 4460 80
all 4461
imp 4462 80
= 25 4458
imp 4464 80
all 4465
imp 4466 80
* 108 51
= 109 4468
imp 4469 80
all 4470
imp 4471 80
+ 4468 1
= 4473 5
imp 4474 80
all 4475
imp 4476 80
imp 4477 117
imp 4472 4478
* 5 51
spec 3200 4480 3201
spec 4479 56 4481
= 5 4480
spec 3171 4480 3172
= 1 4458
spec 53 5 616
refl 4480
law 4487
subst 4485 4480 5 4486 4488
mp 4483 4484 4489
mp 4467 4482 4490
= 25 17
imp 4492 80
all 4493
imp 4494 80
= 4473 144
imp 4496 80
all 4497
imp 4498 80
imp 216 4499
imp 3256 4500
= 143 301
imp 4502 80
all 4503
imp 4504 80
imp 104 4505
imp 3260 4506
all 4507
= 928 144
imp 4509 80
all 4510
imp 4511 80
imp 104 4512
imp 1411 4513
all 4514
all 4515
spec 153 5 616
spec 4516 5 4517
spec 4508 51 4518
spec 4501 1 4519
spec 88 5 616
mp 4495 4520 4521
mp 216 4522 616
mp 4463 4491 4523
intro 4524
gen 4525
gen 4526
mp 223 4457 4527
intro 4528
spec 3029 1 3030
spec 3085 5 4530
imp 540 1594
imp 117 4532
spec 206 5 616
spec 4533 1 4534
mp 104 4535 616
mp 183 4536 616
mp 182 4531 4537
mp 200 4538 616
mp 3110 3111 4539
intro 4540
dne 4541
intro 4542
intro 4543
gen 4544
gen 4545
mp 211 4529 4546
intro 4547
mp 188 2477 616
= 497 108
imp 4550 80
all 4551
imp 4552 80
spec 4551 1 616
+ 496 5
= 4555 1
= 1 129
refl 131
law 4558
subst 4557 131 17 616 4559
subst 551 17 131 4560 2121
= 4555 124
+ 51 2640
+ 108 189
+ 123 6
= 1 4565
= 4565 1
+ 108 212
+ 51 5
+ 123 4569
= 4570 1
+ 51 109
+ 51 3265
= 4573 212
spec 2933 1 2934
refl 4572
law 4576
subst 4574 109 2640 4575 4577
+ 123 212
+ 51 124
= 4579 4580
+ 274 8
+ 5 1407
= 4582 4583
all 4584
spec 34 108 616
spec 4585 51 4586
spec 4581 1 4587
subst 4571 4572 4563 4578 4588
= 4565 124
= 6 1
+ 1 51
spec 15 1 616
spec 14 51 4593
+ 5 51
= 1 4595
= 4595 1
+ 1 0
s 4598
s 3517
= 4600 189
add0 1
law 4602
refl 4599
law 4604
subst 4601 4598 1 4603 4605
addS 1 0
law 4607
subst 4597 4599 189 4606 4608
refl 4592
law 4610
subst 4596 4592 189 4609 4611
subst 4591 4592 212 4594 4612
refl 4564
law 4614
subst 4590 189 212 4613 4615
subst 4567 4568 4563 4589 4616
subst 4566 4564 4563 4617 4615
+ 51 108
+ 4619 1
+ 51 123
+ 4621 5
= 4622 1
+ 4621 1
= 4624 4580
+ 4569 1
+ 51 8
= 4626 4627
all 4628
spec 23 51 616
spec 4629 108 4630
spec 4625 1 4631
subst 4623 4572 4563 4578 4632
= 4555 13
= 496 1
+ 108 51
spec 2933 51 2934
+ 123 51
= 1 4638
= 4638 1
s 860
s 3552
= 4642 189
refl 4641
law 4644
subst 4643 860 108 862 4645
addS 108 0
law 4647
subst 4640 4641 420 4646 4648
refl 4636
law 4650
subst 4639 4636 420 4649 4651
subst 4635 4636 4619 4637 4652
refl 518
law 4654
subst 4634 420 4619 4653 4655
subst 4556 4620 4563 4633 4656
subst 4556 4563 4564 4618 4657
subst 4562 189 5 2151 4658
subst 4556 131 17 4561 4659
mp 604 4554 4660
intro 4661
mp 4553 616 4662
intro 4663
gen 4664
mp 192 4549 4665
intro 4666
dne 4667
mp 607 616 4668
intro 4669
= 108 109
subst 4671 0 1 2082 3409
subst 1154 25 5 616 4672
mp 37 616 4673
intro 4674
dne 4675
mp 607 616 4676
intro 4677
mp 188 4670 4678
intro 4679
dne 4680
mp 607 616 4681
intro 4682
gen 4683
mp 103 616 4684
intro 4685
dne 4686
intro 4687
intro 4688
gen 4689
gen 4690
mp 207 4548 4691
intro 4692
imp 182 80
= 8 164
imp 4695 80
all 4696
imp 4697 80
imp 4694 4698
all 4699
imp 202 4700
all 4701
imp 93 80
imp 4703 235
all 4704
ind 202
mp 93 616 2010
intro 4707
dne 4708
intro 4709
gen 4710
mp 4705 4706 4711
= 25 420
imp 4713 80
all 4714
imp 4715 80
= 8 496
imp 4717 80
all 4718
imp 4719 80
spec 171 1 616
spec 170 17 4721
imp 3020 80
imp 4723 1438
spec 4724 1 616
imp 3020 1390
spec 171 17 616
spec 4726 1 4727
mp 117 4728 616
subst 771 189 5 2151 4729
mp 607 616 4730
intro 4731
mp 3146 4725 4732
mp 2985 4722 4733
subst 4720 189 5 2151 4734
mp 4716 616 4735
intro 4736
gen 4737
mp 192 4549 4738
intro 4739
dne 4740
mp 4698 616 4741
intro 4742
= 8 420
imp 4744 80
all 4745
imp 4746 80
spec 93 6 616
subst 4747 0 1 2082 4748
mp 4698 616 4749
intro 4750
mp 188 4743 4751
intro 4752
dne 4753
intro 4754
gen 4755
intro 4756
gen 4757
mp 4702 4712 4758
mp 203 4693 4759
intro 4760
= 189 0
imp 4762 80
= 6 189
imp 4764 80
all 4765
imp 4766 80
imp 4763 4767
imp 194 4768
all 4769
imp 2057 80
= 0 189
imp 4772 80
all 4773
imp 4774 80
imp 4771 4775
ind 194
mp 2057 616 1074
intro 4778
dne 4779
intro 4780
mp 4776 4777 4781
= 189 189
spec 4765 1 616
refl 189
law 4785
mp 4783 4784 4786
intro 4787
intro 4788
intro 4789
gen 4790
mp 4770 4782 4791
mp 195 4761 4792
intro 4793
mp 182 4531 616
spec 106 1 616
spec 105 5 4796
subst 578 5 1 616 2150
mp 2079 4797 4798
mp 200 4795 4799
mp 3110 3111 4800
intro 4801
intro 4802
gen 4803
gen 4804
mp 186 4794 4805
intro 4806
nz 1
law 4808
+ 5 189
= 4810 3517
+ 1 6
= 4812 4598
= 6 0
imp 4813 4814
+ 1 164
= 4816 13
= 164 5
imp 4817 4818
all 4819
spec 46 189 616
spec 4820 0 4821
spec 4815 5 4822
+ 17 6
= 4824 1
+ 164 5
= 4826 1
subst 4827 5 3517 3523 616
+ 51 13
= 1 4826
+ 51 17
+ 4831 5
= 4832 1
+ 51 18
= 4834 212
refl 4627
law 4836
subst 4835 8 13 4048 4837
+ 4831 1
+ 51 25
= 4839 4840
spec 4629 5 4630
spec 4841 1 4842
subst 4833 4627 4829 4838 4843
= 4826 13
spec 1005 51 1006
+ 17 51
= 1 4847
= 4847 1
s 3399
= 4850 189
refl 4600
law 4852
subst 4851 3517 5 3520 4853
addS 5 0
law 4855
subst 4849 4600 6 4854 4856
refl 4595
law 4858
subst 4848 4595 6 4857 4859
subst 2358 4595 4569 4846 4860
refl 7
law 4862
subst 4845 6 4569 4861 4863
subst 4827 4626 4829 4844 4864
subst 4830 7 4829 4865 4863
+ 5 212
+ 17 4569
= 4868 1
+ 17 212
= 4870 4840
+ 108 8
+ 5 109
= 4872 4873
all 4874
spec 34 5 616
spec 4875 51 4876
spec 4871 1 4877
subst 4869 4627 4829 4838 4878
= 4824 25
refl 4810
law 4881
subst 4880 189 212 4613 4882
subst 4825 4867 4829 4879 4883
subst 4825 4829 7 4866 4884
subst 4825 7 3517 4828 4885
mp 4811 4823 4886
mp 4762 4809 4887
mp 80 616 4888
intro 4889
gen 4890
mp 175 616 4891
intro 4892
dne 4893
intro 4894
gen 4895
mp 178 4807 4896
intro 4897
spec 1427 1 616
+ 420 5
= 4900 189
subst 578 5 25 3381 2150
= 4900 1
+ 51 42
s 25
s 131
= 1 4906
= 4906 1
+ 42 51
+ 367 51
= 4910 1
+ 1 4831
= 4867 4627
spec 34 1 616
spec 33 51 4914
spec 4913 17 4915
+ 1 4847
+ 5 4636
= 4918 8
spec 2641 51 2642
refl 4917
law 4921
subst 4919 4847 4831 4920 4922
= 3112 4873
spec 23 1 616
spec 22 17 4925
spec 4924 51 4926
subst 4911 4917 4912 4923 4927
subst 4911 4912 4904 4916 4928
s 42
= 1 4910
+ 42 0
s 4932
+ 367 0
s 4934
= 4935 189
add0 42
law 4937
refl 4933
law 4939
subst 4936 4932 42 4938 4940
addS 42 0
law 4942
subst 4911 4933 4930 4941 4943
refl 4909
law 4945
subst 4931 4909 4930 4944 4946
= 4906 189
refl 4905
law 4949
subst 4948 25 42 2643 4950
subst 4908 4930 4909 4947 4951
subst 4908 4909 4904 4929 4952
subst 4907 4905 4904 4953 4950
+ 4619 5
= 4955 1
+ 51 131
= 4957 212
refl 4840
law 4959
subst 4958 25 42 2643 4960
= 4620 4572
spec 4629 17 4630
spec 4962 1 4963
subst 4956 4840 4904 4961 4964
= 4900 13
= 420 1
= 1 4636
= 4636 1
= 4641 189
refl 4850
law 4971
subst 4970 3399 17 3408 4972
addS 17 0
law 4974
subst 4969 4850 164 4973 4975
refl 4847
law 4977
subst 4968 4847 164 4976 4978
subst 4967 4847 4831 4920 4979
refl 165
law 4981
subst 4966 164 4831 4980 4982
subst 4903 4839 4904 4965 4983
subst 4903 4904 4905 4954 4984
subst 4901 25 5 4902 4985
mp 166 4899 4986
intro 4987
mp 1429 616 4988
intro 4989
gen 4990
mp 103 616 4991
intro 4992
dne 4993
intro 4994
gen 4995
gen 4996
mp 172 4898 4997
intro 4998
spec 126 1 616
+ 109 5
= 5001 18
= 3712 109
= 3265 108
imp 5003 5004
= 3277 8
= 3276 5
imp 5006 5007
all 5008
spec 40 109 616
spec 5009 17 5010
spec 5005 5 5011
+ 3265 17
= 5013 1
+ 1 367
+ 129 5
= 1 5016
= 5016 1
+ 273 5
= 5019 1
+ 5 2640
spec 4875 1 4876
spec 32 108 5022
+ 17 3265
= 5024 25
refl 4873
law 5026
subst 5025 109 2640 4575 5027
+ 17 124
= 3121 5029
= 155 4872
all 5031
spec 23 5 616
spec 5032 108 5033
spec 5030 1 5034
subst 5020 4873 5021 5028 5035
subst 5020 5021 5015 5023 5036
= 5016 13
refl 155
law 5039
subst 5038 131 367 2935 5040
subst 5018 3112 5015 5037 5041
subst 5017 155 5015 5042 5040
+ 2640 5
+ 2990 17
= 5045 1
+ 1 131
+ 5 129
= 5048 8
refl 5047
law 5050
subst 5049 131 367 2935 5051
+ 2990 1
= 5053 3695
spec 22 108 4925
spec 5054 5 5055
subst 5046 5047 5015 5052 5056
= 5013 42
refl 5001
law 5059
subst 5058 109 2640 4575 5060
subst 5014 5044 5015 5057 5061
subst 5014 5015 155 5043 5062
subst 5014 155 18 616 5063
mp 5002 5012 5064
mp 110 5000 5065
intro 5066
mp 128 616 5067
intro 5068
gen 5069
mp 158 616 5070
intro 5071
dne 5072
intro 5073
gen 5074
gen 5075
gen 5076
mp 163 4999 5077
intro 5078
* 274 108
+ 5080 1
= 5081 142
imp 5082 80
all 5083
imp 5084 80
* 636 123
+ 5086 1
= 5087 5080
imp 5088 80
all 5089
imp 5090 80
* 5 108
+ 5092 303
+ 5080 5093
= 5094 142
spec 5089 5093 616
* 17 123
+ 5097 61
+ 5086 5098
= 5099 996
= 1 3290
refl 3278
law 5102
subst 5101 3278 123 616 5103
subst 723 123 3278 5104 1562
* 3290 5
+ 5097 5106
+ 5086 5107
* 3290 1
= 5108 5109
= 1 3265
refl 109
law 5112
subst 5111 109 17 616 5113
subst 551 17 109 5114 2121
= 5108 1
* 108 274
+ 5092 5117
+ 1623 5118
+ 61 5119
* 3278 109
* 3290 3265
= 1 5122
= 5122 1
* 2997 2640
+ 17 636
* 5126 2990
= 5127 1
+ 61 5092
+ 1623 5117
+ 5129 5130
* 5 17
+ 5132 5097
* 123 636
+ 3685 5134
+ 5133 5135
= 5136 1
+ 5092 5130
+ 61 5138
+ 5097 5135
+ 5132 5140
+ 5132 1
= 5141 5142
+ 5097 3690
+ 5097 1
+ 3685 5145
= 5144 5146
+ 5117 8
+ 5117 1
+ 5 5149
= 5148 5150
all 5151
spec 34 5092 616
spec 5152 1623 5153
spec 5147 5117 5154
refl 5139
law 5156
subst 5143 5138 5119 5155 5157
+ 5133 1
+ 5132 5145
= 5159 5160
* 17 108
+ 5162 5
+ 5163 1
+ 5162 8
= 5164 5165
all 5166
spec 23 61 616
spec 5167 5092 5168
spec 5161 5130 5169
subst 5137 5139 5120 5158 5170
* 5 2640
* 274 2640
+ 5172 5173
* 17 2990
* 636 2990
+ 5175 5176
= 5177 1
+ 5129 5173
+ 5133 5176
= 5180 5159
= 5176 1
+ 278 5080
+ 655 5086
= 5184 1
+ 1623 5080
+ 3685 5086
= 5187 3690
spec 3722 108 3723
refl 5186
law 5190
subst 5188 5080 5117 5189 5191
+ 1 5086
= 5184 5193
refl 5183
law 5195
subst 5194 278 1623 3724 5196
subst 5185 5186 5130 5192 5197
* 636 8
+ 655 657
= 5199 5200
spec 4344 1 4345
spec 5201 108 5202
subst 5182 5183 5130 5198 5203
refl 5179
law 5205
subst 5181 5173 5130 5204 5206
+ 1 5176
= 5177 5208
= 5175 1
+ 56 5092
+ 66 5097
+ 1 5097
= 5212 5213
= 67 992
spec 63 5 616
spec 5215 1 5216
refl 5211
law 5218
subst 5214 56 61 5217 5219
* 108 8
+ 144 238
= 5221 5222
all 5223
spec 71 5 616
spec 5224 1 5225
spec 69 108 5226
subst 5210 5211 5129 5220 5227
refl 5174
law 5229
subst 5209 5172 5129 5228 5230
subst 5178 5179 5131 5207 5231
* 5126 1
+ 67 657
= 5233 5234
* 131 1
+ 238 56
= 5236 5237
all 5238
spec 77 5 616
spec 5239 274 5240
spec 5235 2640 5241
subst 5128 5174 5131 5232 5242
subst 5128 5131 5120 5171 5243
* 2997 109
* 5126 3265
= 5246 5233
refl 5245
law 5248
subst 5247 109 2640 4575 5249
* 1 3265
= 5122 5251
spec 2713 5 2714
refl 5121
law 5254
subst 5252 3278 2997 5253 5255
subst 5124 5245 5125 5250 5256
subst 5124 5125 5120 5244 5257
subst 5123 5121 5120 5258 5255
+ 1623 5092
+ 61 5260
+ 5117 5261
+ 3685 5097
+ 5132 5263
+ 5134 5264
= 5265 1
+ 5117 5260
+ 61 5267
+ 5134 5263
+ 5132 5269
= 5270 5142
= 5269 1
+ 5117 5092
+ 1623 5273
+ 5134 5097
+ 3685 5275
= 5276 3690
+ 5134 1
+ 1 5134
= 5278 5279
spec 15 5117 616
spec 5280 5092 5281
refl 5274
law 5283
subst 5277 5273 5118 5282 5284
+ 5134 3690
+ 3685 5278
= 5286 5287
* 274 736
+ 5289 8
+ 5289 1
+ 5 5291
= 5290 5292
all 5293
spec 34 5117 616
spec 5294 1623 5295
spec 5288 5092 5296
subst 5272 5274 5119 5285 5297
refl 5268
law 5299
subst 5271 5267 5119 5298 5300
+ 5134 5142
+ 5132 5278
= 5302 5303
spec 5294 61 5295
spec 5304 5260 5305
subst 5266 5268 5120 5301 5306
* 3278 1
+ 5092 5308
+ 5117 5309
+ 5134 5107
= 5311 5278
= 5107 1
+ 61 1623
+ 5092 5314
+ 5132 3685
+ 5097 5316
= 5317 1
+ 5092 1623
+ 61 5319
+ 5097 3685
+ 5132 5321
= 5322 5142
= 5145 5213
spec 15 5092 616
spec 5324 1623 5325
refl 5320
law 5327
subst 5323 5319 5260 5326 5328
+ 5097 5142
= 5330 5160
spec 5152 61 5153
spec 5331 1623 5332
subst 5318 5320 5261 5329 5333
= 5107 5145
= 5106 1
* 2997 1
* 5126 5
= 5338 1
+ 56 278
+ 66 655
= 5341 1
+ 61 278
+ 5132 655
= 5344 5142
refl 5343
law 5346
subst 5345 278 1623 3724 5347
= 5341 4313
refl 5340
law 5350
subst 5349 56 61 5217 5351
subst 5342 5343 5314 5348 5352
spec 5235 1 5241
subst 5339 5340 5314 5353 5354
= 5106 61
refl 5308
law 5357
subst 5356 3278 2997 5253 5358
subst 5336 5337 5314 5355 5359
refl 5309
law 5361
subst 5335 5308 5314 5360 5362
subst 5313 5315 5261 5334 5363
refl 5310
law 5365
subst 5312 5309 5261 5364 5366
+ 1 5107
= 5108 5368
+ 5080 5309
refl 5370
law 5371
subst 5369 5080 5117 5189 5372
subst 5116 5310 5262 5367 5373
subst 5116 5262 5120 5307 5374
subst 5116 5120 5121 5259 5375
subst 5110 109 17 5115 5376
subst 5100 3278 123 5105 5377
mp 5095 5096 5378
intro 5379
mp 5091 616 5380
intro 5381
gen 5382
mp 112 616 5383
intro 5384
dne 5385
mp 5085 616 5386
intro 5387
gen 5388
mp 127 616 5389
intro 5390
dne 5391
intro 5392
intro 5393
gen 5394
gen 5395
gen 5396
gen 5397
mp 154 5079 5398
intro 5399
+ 274 108
+ 5401 1
= 5402 129
imp 5403 80
all 5404
imp 5405 80
+ 636 123
+ 5407 1
= 5408 5401
imp 5409 80
all 5410
imp 5411 80
+ 5401 8
= 5413 129
spec 5410 8 616
+ 5407 18
= 5416 2640
= 5416 3291
= 5416 1
+ 5 3644
+ 1 5420
+ 3278 109
+ 3290 3265
= 1 5423
= 5423 1
+ 2997 2640
+ 5126 2990
= 5427 1
+ 1 3644
+ 5 5429
spec 32 3644 5022
+ 274 2640
+ 5 5432
+ 636 2990
+ 17 5434
= 5435 25
= 5434 1
+ 1 5401
+ 5 5407
= 5439 8
spec 2713 108 2714
refl 5438
law 5442
subst 5440 5401 3644 5441 5443
+ 736 8
+ 5 2843
= 5445 5446
all 5447
spec 34 274 616
spec 5448 1 5449
spec 2597 108 5450
subst 5437 5438 5429 5444 5451
refl 5433
law 5453
subst 5436 5432 5429 5452 5454
+ 5126 1
+ 17 1412
= 5456 5457
spec 5032 274 5033
spec 5458 2640 5459
subst 5428 5433 5430 5455 5460
subst 5428 5430 5421 5431 5461
+ 2997 109
+ 5126 3265
= 5464 5456
refl 5463
law 5466
subst 5465 109 2640 4575 5467
+ 1 3265
= 5423 5469
refl 5422
law 5471
subst 5470 3278 2997 5253 5472
subst 5425 5463 5426 5468 5473
subst 5425 5426 5421 5462 5474
subst 5424 5422 5421 5475 5472
+ 3644 13
+ 3654 3083
= 5478 1
+ 1 2997
+ 108 5480
+ 5 5126
+ 123 5482
= 5483 1
+ 108 2997
+ 1 5485
+ 123 5126
+ 5 5487
= 5488 8
+ 123 25
= 5490 5029
spec 4585 5 4586
spec 5491 274 5492
refl 5486
law 5494
subst 5489 5485 5420 5493 5495
spec 4585 1 4586
spec 3696 2997 5497
subst 5484 5486 5421 5496 5498
+ 274 13
+ 108 5500
+ 636 3083
+ 123 5502
= 5503 124
= 5502 1
+ 1 3278
+ 5 3290
= 5507 8
refl 5506
law 5509
subst 5508 3278 2997 5253 5510
spec 2597 5 5450
subst 5505 5506 5480 5511 5512
refl 5501
law 5514
subst 5504 5500 5480 5513 5515
+ 3654 1
+ 123 1412
= 5517 5518
= 4093 4582
all 5520
spec 23 108 616
spec 5521 274 5522
spec 5519 13 5523
subst 5479 5501 5481 5516 5524
subst 5479 5481 5421 5499 5525
+ 3644 8
+ 3654 18
= 5528 5517
refl 5527
law 5530
subst 5529 8 13 4048 5531
+ 1 18
= 5416 5533
refl 5413
law 5535
subst 5534 5401 3644 5441 5536
subst 5419 5527 5477 5532 5537
subst 5419 5477 5421 5526 5538
subst 5419 5421 5422 5476 5539
subst 5418 109 17 5115 5540
subst 5417 3278 123 5105 5541
mp 5414 5415 5542
intro 5543
mp 5412 616 5544
intro 5545
gen 5546
mp 112 616 5547
intro 5548
dne 5549
mp 5406 616 5550
intro 5551
gen 5552
mp 127 616 5553
intro 5554
dne 5555
intro 5556
intro 5557
gen 5558
gen 5559
gen 5560
gen 5561
mp 141 5400 5562
intro 5563
= 3694 17
spec 1409 8 616
+ 274 18
= 5567 1
= 5567 13
= 1 3276
refl 3265
law 5571
subst 5570 3265 108 616 5572
refl 108
law 5574
subst 702 108 3265 5573 5575
+ 1 2990
+ 3276 5
= 1 5578
= 5578 1
+ 3133 5
= 5581 1
+ 5 1548
spec 32 123 5022
+ 17 3278
= 5585 25
spec 2586 1 2587
refl 3695
law 5588
subst 5586 124 1548 5587 5589
+ 17 1407
= 3134 5591
spec 5032 123 5033
spec 5592 1 5593
subst 5582 3695 5583 5590 5594
subst 5582 5583 5577 5584 5595
= 5578 13
spec 2586 5 2587
refl 3712
law 5599
subst 5597 3265 2990 5598 5600
subst 5580 5053 5577 5596 5601
subst 5579 3712 5577 5602 5600
+ 123 13
+ 274 3083
= 5605 1
+ 5 3276
= 5607 8
refl 5469
law 5609
subst 5608 3265 2990 5598 5610
spec 2598 1 2599
spec 4584 5 5612
subst 5606 5469 5577 5611 5613
= 5567 1407
refl 3694
law 5616
subst 5615 8 13 4048 5617
subst 5568 5604 5577 5614 5618
subst 5568 5577 3712 5603 5619
subst 5569 3265 108 5576 5620
subst 5568 109 17 5115 5621
mp 5565 5566 5622
intro 5623
mp 1411 616 5624
intro 5625
gen 5626
mp 112 616 5627
intro 5628
dne 5629
mp 3197 616 5630
intro 5631
gen 5632
mp 112 616 5633
intro 5634
dne 5635
intro 5636
intro 5637
gen 5638
gen 5639
gen 5640
mp 122 5564 5641
intro 5642
= 3517 1
spec 102 0 616
= 3399 1
subst 5646 5 1 616 3520
mp 5644 5645 5647
intro 5648
intro 5649
gen 5650
gen 5651
mp 107 5643 5652
intro 5653
= 4592 189
spec 96 51 616
= 1 6
subst 5657 189 212 4613 4786
subst 4597 212 189 5658 4594
mp 5655 5656 5659
intro 5660
gen 5661
mp 99 5654 5662
intro 5663
spec 91 1 616
mp 3 5665 1099
intro 5666
gen 5667
mp 94 5664 5668
intro 5669
= 4598 1
spec 86 0 616
mp 5671 5672 4603
intro 5673
gen 5674
mp 89 5670 5675
intro 5676
* 1 0
= 5678 0
spec 81 0 616
mul0 1
law 5681
mp 5679 5680 5682
intro 5683
gen 5684
mp 84 5677 5685
intro 5686
* 333 5
= 5688 1
* 1 18
* 5 333
= 5691 1
+ 992 61
+ 5092 5132
= 5694 1
+ 67 61
+ 144 5132
= 5697 809
spec 63 1 616
spec 62 5 5699
refl 5696
law 5701
subst 5698 61 56 5700 5702
+ 1 5132
= 5694 5704
spec 62 17 5699
refl 5693
law 5707
subst 5705 992 67 5706 5708
subst 5695 5696 74 5703 5709
* 5 109
+ 5092 56
= 5711 5712
spec 71 1 616
spec 70 17 5714
spec 5713 5 5715
subst 5692 5693 74 5710 5716
* 333 1
* 1 333
= 5718 5719
spec 63 18 616
spec 5720 1 5721
subst 5689 5690 74 5717 5722
gen 5723
gen 5724
gen 5725
mp 78 5687 5726
intro 5727
* 17 4810
* 17 189
+ 66 5730
= 5729 5731
imp 69 5732
all 5733
* 5 4598
+ 56 2059
= 5735 5736
ind 69
* 17 3517
= 5739 1
= 66 1
+ 56 0
+ 66 0
= 5743 439
= 1 849
mul0 5
law 5746
refl 2059
law 5748
subst 5745 2059 0 5747 5749
refl 5742
law 5751
subst 5744 0 2059 5750 5752
= 1 5743
add0 56
law 5755
subst 5754 5742 56 5756 5752
subst 5741 5742 5736 5753 5757
= 5739 67
refl 5735
law 5760
subst 5759 4598 1 4603 5761
subst 5740 56 5736 5758 5762
mp 5737 5738 5763
* 108 4824
= 5765 1
* 17 9
s 18
* 108 5768
= 5769 1
+ 65 17
* 108 18
+ 5772 108
= 5773 1
+ 68 17
+ 464 144
+ 5776 108
= 5777 1
+ 67 17
+ 66 5779
+ 144 108
+ 464 5781
= 5782 465
* 108 6
= 1 5784
mulS 17 1
law 5786
refl 5730
law 5788
subst 5785 5730 5779 5787 5789
refl 5780
law 5791
subst 5783 5779 5730 5790 5792
+ 5776 1
+ 464 809
= 5794 5795
+ 1162 1
+ 523 8
= 5797 5798
all 5799
spec 23 66 616
spec 5800 67 5801
spec 5796 17 5802
subst 5778 5780 5731 5793 5803
= 5773 2640
refl 5771
law 5806
subst 5805 65 68 616 5807
subst 5774 5775 5731 5804 5808
mulS 17 8
law 5810
subst 5770 5771 5731 5809 5811
= 5765 238
addS 5 1
law 5814
refl 5729
law 5816
subst 5813 4810 9 5815 5817
subst 5766 5767 5731 5812 5818
intro 5819
gen 5820
mp 5734 5764 5821
gen 5822
gen 5823
mp 72 5728 5824
intro 5825
* 5 189
* 189 5
= 5827 5828
imp 62 5829
all 5830
= 5678 48
ind 62
= 2059 1
= 1 1102
spec 49 1 616
refl 48
law 5837
subst 5835 48 0 5836 5838
subst 5834 0 48 5839 5682
mp 5832 5833 5840
* 17 6
= 5842 1
+ 56 5
+ 66 17
= 5845 1
+ 61 5
* 6 17
= 1 5848
spec 59 1 616
spec 58 5 5850
refl 5828
law 5852
subst 5849 5828 5847 5851 5853
= 5845 42
refl 5844
law 5856
subst 5855 56 61 616 5857
subst 5846 5847 5828 5854 5858
mulS 5 1
law 5860
subst 5843 5844 5828 5859 5861
intro 5862
gen 5863
mp 5831 5841 5864
gen 5865
mp 64 5826 5866
intro 5867
* 6 189
+ 5827 189
= 5869 5870
imp 58 5871
all 5872
+ 5678 0
= 2289 5874
ind 58
= 2293 1
+ 2059 0
= 1 5878
add0 5678
law 5880
refl 5874
law 5882
subst 5879 5874 5678 5881 5883
= 1 2059
refl 5678
law 5886
subst 5885 5678 0 5682 5887
subst 1066 5678 5874 5884 5888
subst 5877 0 5874 5889 2297
mp 5875 5876 5890
* 164 6
= 5892 1
+ 1446 164
= 5894 1
+ 57 6
+ 66 5
+ 5897 164
= 5898 1
+ 57 5
s 5900
+ 5897 17
s 5902
= 5903 1
+ 5844 1
s 5905
+ 5845 5
s 5907
= 5908 1
+ 5844 189
+ 5845 6
= 5911 4812
= 1 5842
refl 5827
law 5914
subst 5913 5827 5844 5861 5915
refl 5910
law 5917
subst 5912 5844 5827 5916 5918
= 1 5911
addS 5844 1
law 5921
subst 5920 5910 5906 5922 5918
subst 5909 5910 5870 5919 5923
= 5903 189
+ 5897 1
+ 439 5
= 5926 5927
+ 1090 1
+ 465 5
= 5929 5930
all 5931
spec 29 56 616
spec 5932 1 5933
spec 5928 5 5934
refl 5901
law 5936
subst 5925 5900 5905 5935 5937
subst 5904 5906 5870 5924 5938
addS 57 5
law 5940
subst 5899 5901 5870 5939 5941
= 5894 4816
subst 5943 55 57 616 2428
subst 5895 5896 5870 5942 5944
mulS 6 1
law 5946
subst 5893 2426 5870 5945 5947
intro 5948
gen 5949
mp 5873 5891 5950
gen 5951
mp 60 5868 5952
intro 5953
= 4480 1
+ 5678 1
+ 2059 5
= 5957 1
= 5957 13
refl 5956
law 5960
subst 5959 5678 0 5682 5961
subst 5958 2 1 1099 5962
mulS 1 0
law 5964
subst 5955 5956 1 5963 5965
gen 5966
mp 54 5954 5967
intro 5968
* 0 189
= 5970 0
imp 49 5971
all 5972
* 0 0
= 5974 0
ind 49
mul0 0
law 5977
mp 5975 5976 5978
* 0 6
= 5980 1
+ 48 0
+ 1102 0
= 5983 1
add0 48
law 5985
subst 5984 48 0 616 5986
mulS 0 1
law 5988
subst 5981 5982 0 5987 5989
intro 5990
gen 5991
mp 5973 5979 5992
mp 50 5969 5993
intro 5994
= 109 25
= 108 17
imp 5996 5997
= 124 8
imp 5999 1181
all 6000
spec 40 17 616
spec 6001 5 6002
spec 5998 1 6003
= 367 1
spec 14 5 4593
subst 6005 13 8 6006 616
subst 3388 42 8 6007 2643
mp 36 6004 6008
intro 6009
gen 6010
gen 6011
gen 6012
mp 47 5995 6013
intro 6014
+ 17 189
= 6016 4810
imp 6017 37
imp 38 6018
all 6019
= 3517 4598
imp 6021 100
ind 38
subst 5646 4598 1 4603 616
subst 539 3517 1 6024 3523
intro 6025
mp 6022 6023 6026
= 4905 9
inj 25 8
law 6029
+ 108 6
= 6031 1
subst 6032 4810 9 5815 616
= 1 6031
addS 17 1
law 6035
refl 6016
law 6037
subst 6034 6016 4905 6036 6038
subst 4908 6016 9 6033 6039
mp 6028 6030 6040
mp 36 616 6041
intro 6042
intro 6043
gen 6044
mp 6020 6027 6045
gen 6046
gen 6047
mp 41 6015 6048
intro 6049
+ 108 18
= 6051 1
+ 333 5
= 6053 1
+ 3083 1
+ 17 109
= 350 6056
spec 5032 17 5033
spec 6057 1 6058
= 6053 13
refl 19
law 6061
subst 6060 18 3083 3093 6062
subst 6054 6055 31 6059 6063
= 1 6053
+ 333 1
+ 108 25
= 6066 6067
spec 3714 5 3715
spec 6068 1 6069
subst 6065 19 20 6070 6062
subst 6052 19 31 6064 6071
gen 6072
gen 6073
gen 6074
mp 35 6050 6075
intro 6076
+ 17 13
+ 131 17
= 1 6079
spec 3714 1 3715
spec 5031 5 6081
refl 26
law 6083
subst 6080 26 6078 6082 6084
= 6051 109
refl 20
law 6087
subst 6086 8 13 4048 6088
subst 6052 6078 26 6085 6089
subst 6054 20 26 6090 6070
gen 6091
gen 6092
gen 6093
mp 30 6077 6094
intro 6095
+ 18 189
+ 17 4810
= 6097 6098
imp 21 6099
all 6100
+ 8 0
+ 5 4598
= 6102 6103
ind 21
+ 18 0
= 6106 1
= 18 25
= 1 3517
refl 4598
law 6110
subst 6109 4598 1 4603 6111
subst 6108 1 4598 6112 3525
add0 8
law 6114
subst 6107 8 6103 6113 6115
mp 6104 6105 6116
+ 333 6
= 6118 1
s 19
s 6053
= 6121 1
s 20
s 6051
= 6124 1
+ 17 9
+ 108 5768
= 6127 109
= 1 4824
subst 6129 4810 9 5815 4882
refl 6126
law 6131
subst 6128 9 4810 6130 6132
= 1 6127
addS 17 8
law 6135
subst 6134 6126 6123 6136 6132
subst 6125 6126 6098 6133 6137
= 6121 189
refl 6120
law 6140
subst 6139 19 20 616 6141
subst 6122 6123 6098 6138 6142
addS 18 1
law 6144
subst 6119 6120 6098 6143 6145
intro 6146
gen 6147
mp 6101 6117 6148
gen 6149
gen 6150
mp 24 6096 6151
intro 6152
+ 189 5
= 4810 6154
imp 14 6155
all 6156
= 4598 2
ind 14
= 1 4083
refl 2
law 6161
subst 6160 2 1 1099 6162
subst 5644 1 2 6163 4603
mp 6158 6159 6164
= 5768 1
s 13
+ 6 17
= 1 6168
spec 11 1 616
spec 10 5 6170
refl 6154
law 6172
subst 6169 6154 6167 6171 6173
= 5768 189
refl 9
law 6176
subst 6175 8 13 616 6177
subst 6166 6167 6154 6174 6178
subst 4825 9 6154 6179 5815
intro 6180
gen 6181
mp 6157 6165 6182
gen 6183
mp 16 6153 6184
intro 6185
+ 6 189
s 4810
= 6187 6188
imp 10 6189
all 6190
+ 189 0
= 6192 4599
ind 10
+ 6 0
= 6195 1
subst 4764 1 4598 6112 4786
add0 189
law 6198
subst 6196 189 4599 6197 6199
mp 6193 6194 6200
+ 164 6
= 6202 1
s 7
s 4826
= 6205 1
s 9
s 5768
= 6208 189
refl 6207
law 6210
subst 6209 9 4810 6130 6211
= 6205 189
refl 6204
law 6214
subst 6213 7 9 616 6215
subst 6206 6207 6188 6212 6216
addS 6 1
law 6218
subst 6203 6204 6188 6217 6219
intro 6220
gen 6221
mp 6191 6201 6222
gen 6223
mp 12 6186 6224
intro 6225
+ 0 189
= 6227 189
imp 3 6228
all 6229
+ 0 0
= 6231 0
ind 3
add0 0
law 6234
mp 6232 6233 6235
+ 0 6
= 6237 1
s 2
s 4083
= 6240 189
refl 6239
law 6242
subst 6241 2 1 616 6243
addS 0 1
law 6245
subst 6238 6239 189 6244 6246
intro 6247
gen 6248
mp 6230 6236 6249
mp 4 6226 6250"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 4 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + (n2 * n3)) = (n1 + (n2 * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → (∀ n3 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((n2 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n0 + (n2 * n3)) = (n1 + (n2 * n4))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∀ n3 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ (∃ n4 : Nat, (((n2 * n4) + n3) = n0))))) → (n3 = n1)))))))) :=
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
