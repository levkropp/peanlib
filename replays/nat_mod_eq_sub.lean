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
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
v n3
= 10 11
imp 12 5
all 13
imp 14 5
v n5
v n6
* 17 9
+ 16 18
* 17 1
+ 3 20
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
all 26
imp 27 5
+ 11 18
+ 0 20
= 29 30
imp 31 5
all 32
imp 33 5
imp 34 5
all 35
imp 36 5
+ 3 1
= 38 17
imp 39 5
all 40
imp 41 5
+ 11 9
= 43 16
imp 42 44
+ 17 1
= 46 3
imp 47 5
all 48
imp 49 5
z
= 9 51
imp 50 52
imp 53 5
imp 45 54
imp 55 5
+ 11 1
= 57 16
imp 58 5
all 59
imp 60 5
imp 61 4
+ 16 1
= 63 11
imp 64 5
all 65
imp 66 5
= 1 51
imp 67 68
imp 69 5
imp 62 70
imp 71 5
v n8
* 73 9
+ 11 74
* 73 1
+ 0 76
= 75 77
imp 78 5
all 79
imp 80 5
imp 81 5
all 82
imp 83 5
imp 72 84
imp 56 85
all 86
all 87
imp 37 88
imp 28 89
imp 15 90
imp 8 91
all 92
all 93
all 94
all 95
all 96"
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
v n4
+ 17 69
v n5
* 71 5
+ 70 72
v n3
+ 17 74
* 71 1
+ 75 76
= 73 77
bot
imp 78 79
all 80
imp 81 79
imp 82 79
all 83
imp 84 79
+ 69 72
+ 74 76
= 86 87
imp 88 79
all 89
imp 90 79
imp 91 79
all 92
imp 93 79
imp 85 94
all 95
all 96
all 97
all 98
+ 74 72
+ 17 76
= 100 101
imp 102 79
all 103
imp 104 79
imp 105 79
all 106
imp 107 79
= 86 101
imp 109 79
all 110
imp 111 79
imp 112 79
all 113
imp 114 79
imp 108 115
imp 94 116
all 117
all 118
all 119
all 120
+ 69 17
+ 122 72
+ 74 17
+ 124 76
= 123 125
imp 126 79
all 127
imp 128 79
imp 129 79
all 130
imp 131 79
imp 94 132
all 133
all 134
all 135
all 136
* 69 5
+ 74 138
* 69 1
+ 17 140
= 139 141
imp 142 79
all 143
imp 144 79
imp 145 79
all 146
imp 147 79
+ 17 138
+ 74 140
= 149 150
imp 151 79
all 152
imp 153 79
imp 154 79
all 155
imp 156 79
imp 148 157
all 158
all 159
all 160
v n6
* 162 5
+ 71 163
* 162 1
+ 69 165
= 164 166
imp 167 79
all 168
imp 169 79
imp 170 79
all 171
imp 172 79
+ 71 74
+ 174 163
+ 122 165
= 175 176
imp 177 79
all 178
imp 179 79
imp 180 79
all 181
imp 182 79
+ 74 163
+ 17 165
= 184 185
imp 186 79
all 187
imp 188 79
imp 189 79
all 190
imp 191 79
imp 183 192
imp 173 193
all 194
all 195
all 196
all 197
all 198
v n8
* 200 5
+ 174 201
* 200 1
+ 122 203
= 202 204
imp 205 79
all 206
imp 207 79
imp 208 79
all 209
imp 210 79
+ 71 201
+ 69 203
= 212 213
imp 214 79
all 215
imp 216 79
imp 217 79
all 218
imp 219 79
v n9
* 221 5
+ 162 222
* 221 1
+ 71 224
= 223 225
imp 226 79
all 227
imp 228 79
imp 229 79
all 230
imp 231 79
+ 162 69
+ 233 222
+ 71 17
+ 235 224
= 234 236
imp 237 79
all 238
imp 239 79
imp 240 79
all 241
imp 242 79
+ 69 222
+ 17 224
= 244 245
imp 246 79
all 247
imp 248 79
imp 249 79
all 250
imp 251 79
imp 243 252
imp 232 253
v n7
v n10
* 256 5
+ 255 257
* 256 1
+ 162 259
= 258 260
imp 261 79
all 262
imp 263 79
imp 264 79
all 265
imp 266 79
+ 255 74
+ 268 257
+ 162 17
+ 270 259
= 269 271
imp 272 79
all 273
imp 274 79
imp 275 79
all 276
imp 277 79
+ 74 257
+ 17 259
= 279 280
imp 281 79
all 282
imp 283 79
imp 284 79
all 285
imp 286 79
imp 278 287
imp 267 288
all 289
v n11
* 291 5
+ 200 292
* 291 1
+ 69 294
= 293 295
imp 296 79
all 297
imp 298 79
imp 299 79
all 300
imp 301 79
+ 200 74
+ 303 292
+ 122 294
= 304 305
imp 306 79
all 307
imp 308 79
imp 309 79
all 310
imp 311 79
+ 74 292
+ 17 294
= 313 314
imp 315 79
all 316
imp 317 79
imp 318 79
all 319
imp 320 79
imp 312 321
imp 302 322
all 323
all 324
v n12
* 326 5
+ 71 327
* 326 1
+ 69 329
= 328 330
imp 331 79
all 332
imp 333 79
imp 334 79
all 335
imp 336 79
+ 174 327
+ 122 329
= 338 339
imp 340 79
all 341
imp 342 79
imp 343 79
all 344
imp 345 79
+ 74 327
+ 17 329
= 347 348
imp 349 79
all 350
imp 351 79
imp 352 79
all 353
imp 354 79
imp 346 355
imp 337 356
all 357
all 358
all 359
hyp
spec 198 162 361
spec 360 74 362
spec 325 17 363
spec 290 5 364
spec 254 1 365
mp 220 366 361
= 234 245
imp 368 79
all 369
imp 370 79
imp 371 79
all 372
imp 373 79
+ 74 5
= 1 375
+ 74 1
= 377 71
imp 378 79
all 379
imp 380 79
= 25 69
imp 381 382
+ 71 1
= 384 74
imp 385 79
all 386
imp 387 79
= 1 0
imp 388 389
imp 390 79
imp 383 391
mp 383 361 361
intro 393
intro 394
mp 392 361 395
intro 396
dne 397
mp 381 398 361
refl 25
law 400
subst 376 25 69 399 401
+ 17 222
+ 255 224
= 403 404
imp 405 79
all 406
imp 407 79
imp 408 79
all 409
imp 410 79
= 1 122
+ 69 1
= 413 162
imp 414 79
all 415
imp 416 79
= 375 71
imp 417 418
+ 162 1
= 420 69
imp 421 79
all 422
imp 423 79
= 5 0
imp 424 425
imp 426 79
imp 419 427
mp 419 361 361
intro 429
intro 430
mp 428 361 431
intro 432
dne 433
mp 417 434 361
refl 375
law 436
subst 412 375 71 435 437
subst 411 71 375 438 361
subst 374 69 25 402 439
mp 211 367 440
intro 441
intro 442
gen 443
gen 444
intro 445
intro 446
intro 447
intro 448
gen 449
gen 450
gen 451
gen 452
gen 453
intro 454
+ 69 74
+ 456 163
= 457 176
imp 458 79
all 459
imp 460 79
imp 461 79
all 462
imp 463 79
* 255 5
+ 70 465
* 255 1
+ 75 467
= 466 468
imp 469 79
all 470
imp 471 79
imp 472 79
all 473
imp 474 79
+ 69 465
+ 74 467
= 476 477
imp 478 79
all 479
imp 480 79
imp 481 79
all 482
imp 483 79
imp 475 484
+ 17 71
+ 486 201
+ 75 203
= 487 488
imp 489 79
all 490
imp 491 79
imp 492 79
all 493
imp 494 79
+ 74 203
= 212 496
imp 497 79
all 498
imp 499 79
imp 500 79
all 501
imp 502 79
imp 495 503
all 504
+ 70 222
+ 75 224
= 506 507
imp 508 79
all 509
imp 510 79
imp 511 79
all 512
imp 513 79
+ 74 224
= 244 515
imp 516 79
all 517
imp 518 79
imp 519 79
all 520
imp 521 79
imp 514 522
all 523
all 524
spec 98 69 361
spec 525 5 526
spec 505 1 527
spec 485 17 528
+ 174 165
= 457 530
imp 531 79
all 532
imp 533 79
imp 534 79
all 535
imp 536 79
+ 71 69
+ 538 465
+ 233 467
= 539 540
imp 541 79
all 542
imp 543 79
imp 544 79
all 545
imp 546 79
+ 233 465
+ 17 467
= 548 549
imp 550 79
all 551
imp 552 79
imp 553 79
all 554
imp 555 79
= 539 549
imp 557 79
all 558
imp 559 79
imp 560 79
all 561
imp 562 79
imp 556 563
imp 547 564
+ 162 71
+ 566 201
= 567 496
imp 568 79
all 569
imp 570 79
imp 571 79
all 572
imp 573 79
+ 74 201
+ 17 203
= 575 576
imp 577 79
all 578
imp 579 79
imp 580 79
all 581
imp 582 79
= 567 576
imp 584 79
all 585
imp 586 79
imp 587 79
all 588
imp 589 79
imp 583 590
imp 574 591
all 592
+ 74 222
= 594 245
imp 595 79
all 596
imp 597 79
imp 598 79
all 599
imp 600 79
imp 601 252
imp 522 602
all 603
all 604
spec 120 69 361
spec 605 18 606
spec 593 375 607
spec 565 25 608
+ 69 163
+ 71 165
= 610 611
imp 612 79
all 613
imp 614 79
imp 615 79
all 616
imp 617 79
+ 71 465
+ 162 467
= 619 620
imp 621 79
all 622
imp 623 79
imp 624 79
all 625
imp 626 79
+ 235 465
+ 270 467
= 628 629
imp 630 79
all 631
imp 632 79
imp 633 79
all 634
imp 635 79
imp 627 636
+ 162 201
= 638 496
imp 639 79
all 640
imp 641 79
imp 642 79
all 643
imp 644 79
+ 270 201
+ 124 203
= 646 647
imp 648 79
all 649
imp 650 79
imp 651 79
all 652
imp 653 79
imp 645 654
all 655
+ 122 222
+ 124 224
= 657 658
imp 659 79
all 660
imp 661 79
imp 662 79
all 663
imp 664 79
imp 522 665
all 666
all 667
spec 136 69 361
spec 668 17 669
spec 656 74 670
spec 637 5 671
+ 162 465
= 673 549
imp 674 79
all 675
imp 676 79
imp 677 79
all 678
imp 679 79
+ 17 465
= 681 620
imp 682 79
all 683
imp 684 79
imp 685 79
all 686
imp 687 79
imp 680 688
+ 17 201
= 690 496
imp 691 79
all 692
imp 693 79
imp 694 79
all 695
imp 696 79
imp 583 697
all 698
spec 160 69 361
spec 699 74 700
spec 689 17 701
mp 173 702 361
mp 618 672 703
mp 537 609 704
mp 183 705 361
mp 464 529 706
intro 707
intro 708
gen 709
gen 710
gen 711
gen 712
gen 713
mp 199 455 714
intro 715
+ 69 76
= 100 717
imp 718 79
all 719
imp 720 79
imp 721 79
all 722
imp 723 79
spec 616 1 361
= 141 139
spec 719 5 361
* 71 17
+ 69 728
= 1 729
refl 139
law 731
subst 730 139 141 361 732
mp 726 727 733
intro 734
mp 721 725 735
intro 736
mp 618 361 737
intro 738
gen 739
mp 144 361 740
intro 741
dne 742
mp 724 361 743
intro 744
gen 745
mp 147 361 746
intro 747
dne 748
intro 749
gen 750
gen 751
gen 752
mp 161 716 753
intro 754
+ 456 165
= 175 756
imp 757 79
all 758
imp 759 79
imp 760 79
all 761
imp 762 79
+ 538 467
= 548 764
imp 765 79
all 766
imp 767 79
imp 768 79
all 769
imp 770 79
* 162 17
+ 174 772
= 773 756
imp 774 79
all 775
imp 776 79
spec 769 5 361
spec 775 1 361
= 773 1
+ 86 17
+ 71 772
+ 782 74
= 783 1
+ 87 17
+ 610 74
= 786 1
* 1 71
+ 788 75
= 1 457
= 457 1
+ 75 788
+ 74 69
* 5 162
+ 793 794
= 795 1
+ 788 74
+ 17 797
+ 794 1
+ 74 799
+ 794 377
= 800 801
+ 69 8
+ 5 413
= 803 804
all 805
spec 34 17 361
spec 806 788 807
spec 802 74 808
+ 74 788
+ 17 810
+ 69 794
+ 74 812
= 813 377
+ 1 69
= 413 815
spec 15 74 361
spec 816 788 817
refl 811
law 819
subst 814 810 797 818 820
+ 793 1
+ 74 413
= 822 823
+ 69 5
+ 825 1
= 826 803
all 827
spec 23 17 361
spec 828 74 829
spec 824 788 830
subst 796 811 798 821 831
subst 796 798 789 809 832
+ 793 163
= 834 822
* 1 162
= 165 836
spec 59 71 361
spec 837 1 838
refl 77
law 840
subst 835 76 788 839 841
+ 1 163
= 457 843
spec 816 17 817
refl 125
law 846
subst 844 124 75 845 847
subst 791 77 792 842 848
subst 791 792 789 833 849
subst 790 125 789 850 847
+ 797 17
+ 794 69
+ 853 74
= 854 1
+ 788 124
+ 794 456
= 857 799
refl 856
law 859
subst 858 124 75 845 860
+ 853 1
+ 794 413
= 862 863
* 17 255
+ 865 5
+ 866 1
+ 865 8
= 867 868
all 869
spec 23 788 361
spec 870 74 871
spec 864 17 872
subst 855 856 789 861 873
+ 1 74
= 786 875
= 610 1
= 610 413
refl 87
law 879
subst 878 76 788 839 880
subst 877 810 797 818 881
refl 785
law 883
subst 876 87 797 882 884
subst 787 852 789 874 885
subst 787 789 125 851 886
= 783 875
refl 781
law 889
subst 888 86 87 361 890
subst 784 785 125 887 891
* 5 71
+ 893 70
= 1 783
+ 893 69
+ 896 17
* 17 162
+ 898 71
+ 899 74
= 900 1
+ 893 122
+ 898 174
+ 898 1
= 903 904
+ 1 71
= 384 906
spec 15 69 361
spec 907 17 908
refl 902
law 910
subst 905 122 70 909 911
+ 899 1
+ 898 384
= 913 914
* 74 255
+ 916 5
+ 917 1
+ 916 8
= 918 919
all 920
spec 23 893 361
spec 921 69 922
spec 915 17 923
subst 901 902 894 912 924
= 782 1
+ 69 893
spec 907 893 908
= 782 384
spec 837 5 838
refl 86
law 931
subst 929 72 893 930 932
subst 926 927 896 928 933
subst 888 86 896 934 890
subst 784 897 894 925 935
subst 895 781 894 936 890
+ 70 893
+ 74 71
+ 939 898
= 940 1
+ 17 896
+ 74 904
+ 898 377
= 943 944
spec 806 893 807
spec 945 69 946
+ 17 927
+ 71 898
+ 74 949
= 950 377
refl 948
law 952
subst 951 927 896 928 953
+ 939 1
+ 74 384
= 955 956
spec 828 69 829
spec 957 893 958
subst 941 948 942 954 959
subst 941 942 894 947 960
+ 939 772
= 962 955
refl 73
law 964
subst 963 72 893 930 965
+ 1 772
= 773 967
refl 123
law 969
subst 968 122 70 909 970
subst 780 73 938 966 971
subst 780 938 894 961 972
subst 780 894 781 937 973
subst 780 781 125 892 974
mp 126 779 975
intro 976
mp 777 778 977
intro 978
mp 771 361 979
intro 980
gen 981
mp 90 361 982
intro 983
dne 984
mp 763 361 985
intro 986
gen 987
mp 93 361 988
intro 989
dne 990
intro 991
gen 992
gen 993
gen 994
gen 995
mp 137 755 996
intro 997
+ 74 165
= 164 999
imp 1000 79
all 1001
imp 1002 79
imp 1003 79
all 1004
imp 1005 79
+ 69 467
= 673 1007
imp 1008 79
all 1009
imp 1010 79
imp 1011 79
all 1012
imp 1013 79
= 619 1007
imp 1015 79
all 1016
imp 1017 79
imp 1018 79
all 1019
+ 255 201
+ 71 203
= 1021 1022
imp 1023 79
all 1024
imp 1025 79
imp 1026 79
all 1027
imp 1028 79
+ 200 222
+ 162 224
= 1030 1031
imp 1032 79
all 1033
imp 1034 79
imp 1035 79
all 1036
imp 1037 79
* 200 122
+ 255 1039
= 1040 1022
imp 1041 79
all 1042
imp 1043 79
spec 1036 375 361
* 255 375
+ 162 1046
* 255 25
+ 69 1048
= 1047 1049
spec 1042 25 361
= 1040 1
* 255 74
+ 162 1053
+ 1054 465
* 200 69
+ 255 1056
* 200 17
+ 1057 1058
= 1059 1
* 255 17
+ 71 1061
+ 1062 465
* 200 74
+ 162 1064
+ 1065 1058
= 1066 1
+ 619 1061
+ 162 1058
+ 1069 1064
= 1070 1
+ 1007 1061
+ 212 1064
= 1073 1
* 1 255
+ 865 69
+ 1075 1076
* 200 375
+ 71 1078
= 1 1079
= 1079 1
+ 1075 865
+ 69 1082
* 5 200
* 74 200
+ 1084 1085
+ 71 1086
= 1087 1
+ 69 865
+ 1075 1089
+ 71 1085
+ 1084 1091
+ 1084 1
= 1092 1093
spec 907 865 908
refl 1090
law 1096
subst 1094 1089 1076 1095 1097
+ 71 1093
+ 1084 384
= 1099 1100
+ 162 8
+ 5 420
= 1102 1103
all 1104
spec 34 69 361
spec 1105 1075 1106
spec 1101 865 1107
subst 1088 1090 1077 1098 1108
= 1079 384
= 1078 1
* 255 42
+ 5 74
* 200 1113
= 1114 1
+ 467 1061
+ 201 1064
= 1117 1
+ 1075 1061
+ 1084 1064
= 1120 1093
* 1 200
= 203 1122
spec 59 255 361
spec 1123 17 1124
refl 1119
law 1126
subst 1121 1061 865 1125 1127
+ 1 1064
= 1117 1129
spec 1123 1 1124
refl 1116
law 1132
subst 1130 467 1075 1131 1133
subst 1118 1119 1082 1128 1134
* 200 8
+ 201 203
= 1136 1137
* 221 8
+ 222 224
= 1139 1140
all 1141
spec 67 255 361
spec 1142 1 1143
spec 1138 17 1144
subst 1115 1116 1082 1135 1145
= 1078 203
= 377 875
spec 15 17 361
spec 1148 1 1149
refl 1048
law 1151
subst 1147 25 42 1150 1152
subst 1111 1112 1082 1146 1153
refl 1049
law 1155
subst 1110 1048 1082 1154 1156
subst 1081 1083 1077 1109 1157
subst 1080 1049 1077 1158 1156
+ 1075 69
+ 1160 865
+ 1084 71
+ 1162 1085
= 1163 1
+ 1162 1
= 1165 1100
* 17 221
+ 1167 5
+ 1168 1
+ 1167 8
= 1169 1170
all 1171
spec 23 1075 361
spec 1172 69 1173
spec 1166 865 1174
subst 1164 1090 1077 1098 1175
+ 1160 1061
+ 1162 1064
= 1178 1165
refl 1177
law 1180
subst 1179 1061 865 1125 1181
= 1073 1129
= 212 1
+ 69 1075
spec 907 1075 908
= 212 384
refl 1007
law 1188
subst 1187 467 1075 1131 1189
subst 1184 1185 1160 1186 1190
refl 1072
law 1192
subst 1183 1007 1160 1191 1193
subst 1074 1177 1161 1182 1194
subst 1074 1161 1077 1176 1195
subst 1074 1077 1049 1159 1196
= 1070 1129
refl 1068
law 1199
subst 1198 619 1007 361 1200
subst 1071 1072 1049 1197 1201
* 5 255
+ 865 71
+ 1203 1204
= 1 1070
+ 1203 71
+ 1207 865
* 17 200
+ 1209 162
+ 1210 1085
= 1211 1
+ 71 865
+ 1203 1213
+ 162 1085
+ 1209 1215
+ 1209 1
= 1216 1217
+ 1 162
= 420 1219
spec 15 71 361
spec 1220 865 1221
refl 1214
law 1223
subst 1218 1213 1204 1222 1224
+ 1210 1
+ 1209 420
= 1226 1227
* 74 221
+ 1229 5
+ 1230 1
+ 1229 8
= 1231 1232
all 1233
spec 23 1203 361
spec 1234 71 1235
spec 1228 865 1236
subst 1212 1214 1205 1225 1237
+ 1207 1061
+ 1210 1064
= 1240 1226
refl 1239
law 1242
subst 1241 1061 865 1125 1243
= 1069 1
+ 71 1203
spec 1220 1203 1221
= 1069 420
spec 1123 5 1124
refl 619
law 1250
subst 1248 465 1203 1249 1251
subst 1245 1246 1207 1247 1252
subst 1198 619 1207 1253 1200
subst 1071 1239 1208 1244 1254
subst 1071 1208 1205 1238 1255
subst 1206 1068 1205 1256 1200
+ 1204 1203
+ 1085 162
+ 1259 1209
= 1260 1
+ 865 1207
+ 1085 1217
+ 1085 1
+ 1209 1264
= 1263 1265
* 69 221
+ 1267 8
+ 1267 1
+ 5 1269
= 1268 1270
all 1271
spec 34 865 361
spec 1272 1203 1273
spec 1266 71 1274
+ 865 1246
+ 162 1209
+ 1085 1277
= 1278 1264
refl 1276
law 1280
subst 1279 1246 1207 1247 1281
+ 1259 1
+ 1085 420
= 1283 1284
+ 1267 5
+ 1286 1
= 1287 1268
all 1288
spec 23 865 361
spec 1289 71 1290
spec 1285 1203 1291
subst 1261 1276 1262 1282 1292
subst 1261 1262 1205 1275 1293
+ 1204 465
+ 1259 1058
= 1296 1283
refl 1295
law 1298
subst 1297 465 1203 1249 1299
+ 1 1058
= 1066 1301
= 1065 1
= 1065 420
refl 1062
law 1305
subst 1304 1061 865 1125 1306
subst 1303 1213 1204 1222 1307
refl 1063
law 1309
subst 1302 1062 1204 1308 1310
subst 1067 1295 1258 1300 1311
subst 1067 1258 1205 1294 1312
subst 1067 1205 1068 1257 1313
subst 1067 1068 1049 1202 1314
= 1059 1301
refl 1055
law 1317
subst 1316 1054 1062 361 1318
subst 1060 1063 1049 1315 1319
+ 916 162
+ 1203 1321
= 1 1059
+ 1321 1203
* 69 200
+ 1325 255
+ 1326 1209
= 1327 1
+ 1203 162
+ 916 1329
+ 1325 1217
+ 1325 1
+ 1209 1332
= 1331 1333
* 71 221
+ 1335 8
+ 1335 1
+ 5 1337
= 1336 1338
all 1339
spec 34 916 361
spec 1340 1203 1341
spec 1334 162 1342
+ 162 1203
+ 916 1344
+ 255 1209
+ 1325 1346
= 1347 1332
+ 255 1
+ 1 255
= 1349 1350
spec 15 162 361
spec 1351 1203 1352
refl 1345
law 1354
subst 1348 1344 1329 1353 1355
+ 1326 1
+ 1325 1349
= 1357 1358
+ 1335 5
+ 1360 1
= 1361 1336
all 1362
spec 23 916 361
spec 1363 162 1364
spec 1359 1203 1365
subst 1328 1345 1330 1356 1366
subst 1328 1330 1322 1343 1367
+ 1321 465
+ 1326 1058
= 1370 1357
refl 1369
law 1372
subst 1371 465 1203 1249 1373
= 1057 1
+ 162 916
spec 1351 916 1352
= 1057 1349
spec 1123 74 1124
refl 1054
law 1380
subst 1378 1053 916 1379 1381
subst 1375 1376 1321 1377 1382
subst 1316 1054 1321 1383 1318
subst 1060 1369 1324 1374 1384
subst 1060 1324 1322 1368 1385
subst 1323 1055 1322 1386 1318
+ 1203 916
+ 162 1388
+ 1209 1325
+ 255 1390
= 1391 1
+ 1203 1376
+ 255 1325
+ 1209 1394
= 1395 1217
refl 1393
law 1397
subst 1396 1376 1321 1377 1398
+ 255 1217
+ 1209 1349
= 1400 1401
+ 200 8
+ 200 1
+ 5 1404
= 1403 1405
all 1406
spec 34 162 361
spec 1407 1203 1408
spec 1402 916 1409
subst 1392 1393 1322 1399 1410
= 1040 1349
= 1039 1
* 255 1113
* 200 70
= 1415 1
+ 465 1053
+ 1058 1056
= 1418 1
+ 1203 1053
+ 1209 1056
= 1421 1217
refl 1420
law 1423
subst 1422 1053 916 1379 1424
+ 1 1056
= 1418 1426
refl 1417
law 1428
subst 1427 465 1203 1249 1429
subst 1419 1420 1388 1425 1430
* 200 25
+ 1058 203
= 1432 1433
spec 1142 5 1143
spec 1434 74 1435
subst 1416 1417 1388 1431 1436
= 1039 203
spec 816 5 817
refl 1046
law 1440
subst 1438 375 1113 1439 1441
subst 1413 1414 1388 1437 1442
refl 1047
law 1444
subst 1412 1046 1388 1443 1445
subst 1052 1389 1322 1411 1446
subst 1052 1322 1055 1387 1447
subst 1052 1055 1049 1320 1448
mp 1050 1051 1449
intro 1450
mp 1044 1045 1451
intro 1452
mp 1038 361 1453
intro 1454
gen 1455
mp 1017 361 1456
intro 1457
dne 1458
mp 1029 361 1459
intro 1460
gen 1461
mp 1020 361 1462
intro 1463
dne 1464
mp 1014 361 1465
intro 1466
gen 1467
mp 90 361 1468
intro 1469
dne 1470
mp 1006 361 1471
intro 1472
gen 1473
mp 93 361 1474
intro 1475
dne 1476
intro 1477
intro 1478
gen 1479
gen 1480
gen 1481
gen 1482
mp 121 998 1483
intro 1484
+ 71 467
= 673 1486
imp 1487 79
all 1488
imp 1489 79
imp 1490 79
all 1491
imp 1492 79
= 782 166
imp 1494 79
all 1495
imp 1496 79
spec 1491 5 361
spec 1495 1 361
+ 17 86
+ 17 87
= 1500 1501
+ 1 782
+ 1 610
= 1503 1504
= 782 610
imp 1505 1506
+ 1 1054
= 1508 13
= 1054 5
imp 1509 1510
all 1511
spec 46 86 361
spec 1512 87 1513
spec 1507 17 1514
+ 74 782
= 1516 1
= 962 1
= 834 1
+ 74 610
= 1 1520
= 1520 1
= 1520 377
refl 1501
law 1524
subst 1523 87 797 882 1525
subst 1522 798 789 809 1526
subst 1521 1501 789 1527 1525
subst 1519 792 789 833 842
subst 1519 789 1501 1528 1529
subst 1518 77 1501 1530 361
= 1 962
subst 1518 938 894 961 966
subst 1532 73 894 1533 965
= 1516 377
refl 1500
law 1536
subst 1535 86 896 934 1537
subst 1517 942 894 947 1538
subst 1517 894 73 1534 1539
subst 1517 73 1501 1531 1540
mp 1502 1515 1541
mp 88 1499 1542
intro 1543
mp 1497 1498 1544
intro 1545
mp 1493 361 1546
intro 1547
gen 1548
mp 81 361 1549
intro 1550
dne 1551
mp 173 361 1552
intro 1553
gen 1554
mp 84 361 1555
intro 1556
dne 1557
intro 1558
gen 1559
gen 1560
gen 1561
gen 1562
mp 99 1485 1563
intro 1564
s 1
+ 5 1566
* 17 1567
* 17 1566
+ 62 1569
= 1568 1570
imp 65 1571
all 1572
+ 1 0
* 5 1574
* 5 0
+ 52 1576
= 1575 1577
ind 65
+ 5 0
* 17 1580
= 1581 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1585 1586
* 17 0
= 1 1588
mul0 5
law 1590
refl 1576
law 1592
subst 1589 1576 0 1591 1593
refl 1584
law 1595
subst 1587 0 1576 1594 1596
= 1 1585
add0 52
law 1599
subst 1598 1584 52 1600 1596
subst 1583 1584 1577 1597 1601
= 1581 63
add0 1
law 1604
refl 1575
law 1606
subst 1603 1574 1 1605 1607
subst 1582 52 1577 1602 1608
mp 1578 1579 1609
+ 17 6
* 74 1611
= 1612 1
* 17 9
s 18
* 74 1615
= 1616 1
+ 61 17
* 74 18
+ 1619 74
= 1620 1
+ 64 17
* 74 17
* 74 5
+ 1623 1624
+ 1625 74
= 1626 1
+ 63 17
+ 62 1628
+ 1624 74
+ 1623 1630
+ 1623 1
= 1631 1632
* 74 6
= 1 1634
mulS 17 1
law 1636
refl 1569
law 1638
subst 1635 1569 1628 1637 1639
refl 1629
law 1641
subst 1633 1628 1569 1640 1642
+ 1625 1
+ 1624 1
+ 1623 1645
= 1644 1646
* 69 74
+ 1648 5
+ 1649 1
+ 1648 8
= 1650 1651
all 1652
spec 23 62 361
spec 1653 63 1654
spec 1647 17 1655
subst 1627 1629 1570 1643 1656
= 1620 875
refl 1618
law 1659
subst 1658 61 64 361 1660
subst 1621 1622 1570 1657 1661
mulS 17 8
law 1663
subst 1617 1618 1570 1662 1664
* 74 1
= 1612 1666
addS 5 1
law 1668
refl 1568
law 1670
subst 1667 1567 9 1669 1671
subst 1613 1614 1570 1665 1672
intro 1673
gen 1674
mp 1573 1610 1675
gen 1676
gen 1677
mp 68 1565 1678
intro 1679
* 5 1566
* 1566 5
= 1681 1682
imp 58 1683
all 1684
* 1 0
= 1686 48
ind 58
= 1576 1
* 0 5
= 1 1690
spec 49 1 361
refl 48
law 1693
subst 1691 48 0 1692 1694
mul0 1
law 1696
subst 1689 0 48 1695 1697
mp 1687 1688 1698
* 17 6
= 1700 1
+ 52 5
+ 62 17
= 1703 1
+ 57 5
* 6 17
= 1 1706
spec 55 1 361
spec 54 5 1708
refl 1682
law 1710
subst 1707 1682 1705 1709 1711
= 1703 42
refl 1702
law 1714
subst 1713 52 57 361 1715
subst 1704 1705 1682 1712 1716
mulS 5 1
law 1718
subst 1701 1702 1682 1717 1719
intro 1720
gen 1721
mp 1685 1699 1722
gen 1723
mp 60 1680 1724
intro 1725
* 6 1566
+ 1681 1566
= 1727 1728
imp 54 1729
all 1730
* 1566 0
+ 1686 0
= 1732 1733
ind 54
* 6 0
= 1736 1
= 0 1
+ 1576 0
= 1 1739
add0 1686
law 1741
refl 1733
law 1743
subst 1740 1733 1686 1742 1744
= 1 1576
refl 1686
law 1747
subst 1746 1686 0 1697 1748
subst 1738 1686 1733 1745 1749
mul0 1566
law 1751
subst 1737 0 1733 1750 1752
mp 1734 1735 1753
s 17
* 1755 6
= 1756 1
+ 51 6
* 1755 5
+ 1759 1755
= 1760 1
+ 53 6
+ 62 5
+ 1763 1755
= 1764 1
+ 53 5
s 1766
+ 1763 17
s 1768
= 1769 1
+ 1702 1
s 1771
+ 1703 5
s 1773
= 1774 1
+ 1702 1566
+ 1703 6
+ 1 6
= 1777 1778
= 1 1700
refl 1681
law 1781
subst 1780 1681 1702 1719 1782
refl 1776
law 1784
subst 1779 1702 1681 1783 1785
= 1 1777
addS 1702 1
law 1788
subst 1787 1776 1772 1789 1785
subst 1775 1776 1728 1786 1790
= 1769 1566
+ 1763 1
+ 1586 5
= 1793 1794
+ 1623 5
+ 1796 1
+ 1632 5
= 1797 1798
all 1799
spec 29 52 361
spec 1800 1 1801
spec 1795 5 1802
refl 1767
law 1804
subst 1792 1766 1771 1803 1805
subst 1770 1772 1728 1791 1806
addS 53 5
law 1808
subst 1765 1767 1728 1807 1809
+ 1 1755
= 1760 1811
refl 1758
law 1813
subst 1812 51 53 361 1814
subst 1761 1762 1728 1810 1815
mulS 6 1
law 1817
subst 1757 1758 1728 1816 1818
intro 1819
gen 1820
mp 1731 1754 1821
gen 1822
mp 56 1726 1823
intro 1824
* 0 1566
= 1826 0
imp 49 1827
all 1828
* 0 0
= 1830 0
ind 49
mul0 0
law 1833
mp 1831 1832 1834
* 0 6
= 1836 1
+ 48 0
+ 1690 0
= 1839 1
add0 48
law 1841
subst 1840 48 0 361 1842
mulS 0 1
law 1844
subst 1837 1838 0 1843 1845
intro 1846
gen 1847
mp 1829 1835 1848
mp 50 1825 1849
intro 1850
= 377 25
= 74 17
imp 1852 1853
= 413 8
= 69 5
imp 1855 1856
all 1857
spec 40 17 361
spec 1858 5 1859
spec 1854 1 1860
= 375 1
= 1113 1
spec 15 1 361
spec 14 5 1864
subst 1863 13 8 1865 361
subst 1862 42 8 1866 1150
mp 36 1861 1867
intro 1868
gen 1869
gen 1870
gen 1871
mp 47 1851 1872
intro 1873
+ 17 1566
= 1875 1567
imp 1876 37
imp 38 1877
all 1878
= 1580 1574
= 5 1
imp 1880 1881
ind 38
= 17 1
+ 17 0
= 1885 1
subst 1886 1574 1 1605 361
= 1 1885
add0 5
law 1889
refl 1580
law 1891
subst 1888 1580 5 1890 1892
subst 1884 1580 1 1887 1893
intro 1894
mp 1882 1883 1895
s 25
= 1897 9
inj 25 8
law 1899
s 375
= 1901 1
+ 74 6
= 1903 1
subst 1904 1567 9 1669 361
= 1 1903
addS 17 1
law 1907
refl 1875
law 1909
subst 1906 1875 1897 1908 1910
subst 1902 1875 9 1905 1911
mp 1898 1900 1912
mp 36 361 1913
intro 1914
intro 1915
gen 1916
mp 1879 1896 1917
gen 1918
gen 1919
mp 41 1874 1920
intro 1921
+ 74 18
= 1923 1
+ 124 5
= 1925 1
+ 5 17
+ 1927 1
+ 75 1
+ 17 377
= 1929 1930
+ 375 1
+ 74 8
= 1932 1933
all 1934
spec 23 5 361
spec 1935 17 1936
spec 1931 1 1937
= 1925 13
spec 1148 5 1149
refl 19
law 1941
subst 1939 18 1927 1940 1942
subst 1926 1928 31 1938 1943
= 1 1925
+ 124 1
+ 74 25
= 1946 1947
spec 828 5 829
spec 1948 1 1949
subst 1945 19 20 1950 1942
subst 1924 19 31 1944 1951
gen 1952
gen 1953
gen 1954
mp 35 1922 1955
intro 1956
+ 17 13
+ 375 17
= 1 1959
spec 828 1 829
spec 1934 5 1961
refl 26
law 1963
subst 1960 26 1958 1962 1964
= 1923 377
= 25 42
spec 15 5 361
spec 1967 1 1968
refl 20
law 1970
subst 1966 8 13 1969 1971
subst 1924 1958 26 1965 1972
subst 1926 20 26 1973 1950
gen 1974
gen 1975
gen 1976
mp 30 1957 1977
intro 1978
+ 18 1566
+ 17 1567
= 1980 1981
imp 21 1982
all 1983
+ 8 0
+ 5 1574
= 1985 1986
ind 21
+ 18 0
= 1989 1
= 18 25
= 1 1580
refl 1574
law 1993
subst 1992 1574 1 1605 1994
refl 8
law 1996
subst 1991 1 1574 1995 1997
add0 8
law 1999
subst 1990 8 1986 1998 2000
mp 1987 1988 2001
+ 124 6
= 2003 1
s 19
s 1925
= 2006 1
s 20
s 1923
= 2009 1
+ 17 9
+ 74 1615
= 2012 377
= 1 1611
refl 1567
law 2015
subst 2014 1567 9 1669 2016
refl 2011
law 2018
subst 2013 9 1567 2017 2019
= 1 2012
addS 17 8
law 2022
subst 2021 2011 2008 2023 2019
subst 2010 2011 1981 2020 2024
= 2006 1566
refl 2005
law 2027
subst 2026 19 20 361 2028
subst 2007 2008 1981 2025 2029
addS 18 1
law 2031
subst 2004 2005 1981 2030 2032
intro 2033
gen 2034
mp 1984 2002 2035
gen 2036
gen 2037
mp 24 1979 2038
intro 2039
+ 1566 5
= 1567 2041
imp 14 2042
all 2043
= 1574 2
ind 14
= 1580 1
+ 0 5
= 1 2048
spec 3 1 361
refl 2
law 2051
subst 2049 2 1 2050 2052
subst 2047 1 2 2053 1605
mp 2045 2046 2054
= 1611 1
= 1615 1
s 13
+ 6 17
= 1 2059
spec 11 1 361
spec 10 5 2061
refl 2041
law 2063
subst 2060 2041 2058 2062 2064
= 1615 1566
refl 9
law 2067
subst 2066 8 13 361 2068
subst 2057 2058 2041 2065 2069
subst 2056 9 2041 2070 1669
intro 2071
gen 2072
mp 2044 2055 2073
gen 2074
mp 16 2040 2075
intro 2076
+ 6 1566
s 1567
= 2078 2079
imp 10 2080
all 2081
+ 1566 0
s 1574
= 2083 2084
ind 10
+ 6 0
= 2087 1
= 6 1566
refl 1566
law 2090
subst 2089 1 1574 1995 2091
add0 1566
law 2093
subst 2088 1566 2084 2092 2094
mp 2085 2086 2095
+ 1755 6
= 2097 1
s 7
+ 1755 5
s 2100
= 2101 1
s 9
s 1615
= 2104 1566
refl 2103
law 2106
subst 2105 9 1567 2017 2107
= 2101 1566
refl 2099
law 2110
subst 2109 7 9 361 2111
subst 2102 2103 2079 2108 2112
addS 6 1
law 2114
subst 2098 2099 2079 2113 2115
intro 2116
gen 2117
mp 2082 2096 2118
gen 2119
mp 12 2077 2120
intro 2121
+ 0 1566
= 2123 1566
imp 3 2124
all 2125
+ 0 0
= 2127 0
ind 3
add0 0
law 2130
mp 2128 2129 2131
+ 0 6
= 2133 1
s 2
s 2048
= 2136 1566
refl 2135
law 2138
subst 2137 2 1 361 2139
addS 0 1
law 2141
subst 2134 2135 1566 2140 2142
intro 2143
gen 2144
mp 2126 2132 2145
mp 4 2122 2146"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 15
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 15 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, (((n3 + n7) = n1) → False)) → False) → ((n3 + n5) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = n3) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n4 + n7) = n2) → False)) → False) → ((n4 + n6) = n2)) → ((((∀ n7 : Nat, (((n2 + n7) = n4) → False)) → False) → (n6 = 0)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + (n0 * n7)) = (n6 + (n0 * n8))) → False)) → False) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n3 + n5) = n1)) → ((∃ n5 : Nat, ((n4 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n4 + (n0 * n6))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, ((n3 + n7) = n1)) → ((n3 + n5) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n3)) → (n5 = 0))) → ((((∃ n7 : Nat, ((n4 + n7) = n2)) → ((n4 + n6) = n2)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n4)) → (n6 = 0))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n5 + (n0 * n7)) = (n6 + (n0 * n8)))))))))))))))))) :=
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
