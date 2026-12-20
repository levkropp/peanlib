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
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
+ 9 1
v n2
= 10 11
imp 12 5
all 13
imp 14 5
imp 15 4
+ 11 1
= 17 9
imp 18 5
all 19
imp 20 5
z
= 1 22
imp 21 23
imp 24 5
imp 16 25
imp 26 5
v n5
* 28 3
+ 9 29
* 28 1
+ 11 31
= 30 32
imp 33 5
all 34
imp 35 5
imp 36 5
all 37
imp 38 5
imp 27 39
all 40
* 9 3
+ 0 42
* 9 1
+ 11 44
= 43 45
imp 46 5
all 47
imp 48 5
imp 49 5
all 50
imp 51 5
imp 41 52
imp 52 41
imp 54 5
imp 53 55
imp 56 5
imp 8 57
all 58
all 59
all 60"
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
= 2 5
bot
imp 73 74
all 75
imp 76 74
all 77
v n3
+ 79 1
= 80 17
imp 81 74
all 82
imp 83 74
= 25 5
imp 85 74
all 86
imp 87 74
= 80 5
imp 89 74
all 90
imp 91 74
imp 88 92
imp 84 93
all 94
all 95
all 96
s 17
+ 98 1
= 99 6
imp 100 74
all 101
imp 102 74
imp 88 103
all 104
all 105
= 7 5
imp 107 74
all 108
imp 109 74
imp 110 74
all 111
= 1 0
imp 113 74
s 1
= 5 115
imp 116 74
all 117
imp 118 74
imp 114 119
all 120
imp 88 74
= 8 17
imp 123 74
all 124
imp 125 74
imp 122 126
all 127
all 128
= 5 1
imp 130 74
= 99 5
imp 132 74
all 133
imp 134 74
imp 131 135
imp 88 136
all 137
all 138
imp 126 130
imp 88 140
all 141
all 142
= 25 79
imp 144 74
all 145
imp 146 74
imp 147 123
imp 84 113
imp 149 74
imp 148 150
imp 151 74
imp 152 74
all 153
imp 154 74
all 155
all 156
v n4
v n5
* 159 5
+ 158 160
* 159 1
+ 79 162
= 161 163
imp 164 74
all 165
imp 166 74
imp 167 74
all 168
imp 169 74
+ 79 160
+ 17 162
= 171 172
imp 173 74
all 174
imp 175 74
imp 176 74
all 177
imp 178 74
= 161 172
imp 180 74
all 181
imp 182 74
imp 183 74
all 184
imp 185 74
imp 179 186
imp 170 187
all 188
all 189
all 190
all 191
* 158 5
+ 79 193
* 158 1
+ 17 195
= 194 196
imp 197 74
all 198
imp 199 74
imp 200 74
all 201
imp 202 74
+ 17 193
+ 79 195
= 204 205
imp 206 74
all 207
imp 208 74
imp 209 74
all 210
imp 211 74
imp 203 212
all 213
all 214
all 215
+ 158 1
= 217 17
imp 218 74
all 219
imp 220 74
imp 221 89
= 25 158
imp 223 74
all 224
imp 225 74
imp 226 113
imp 227 74
imp 222 228
imp 229 74
imp 230 186
all 231
imp 203 232
imp 232 203
hyp
imp 230 74
all 236
spec 156 1 235
spec 155 17 238
+ 17 160
= 240 163
imp 241 74
all 242
imp 243 74
imp 244 74
all 245
imp 246 74
v n6
* 248 5
+ 159 249
* 248 1
+ 79 251
= 250 252
imp 253 74
all 254
imp 255 74
imp 256 74
all 257
imp 258 74
+ 79 249
+ 17 251
= 260 261
imp 262 74
all 263
imp 264 74
imp 265 74
all 266
imp 267 74
= 250 261
imp 269 74
all 270
imp 271 74
imp 272 74
all 273
imp 274 74
imp 268 275
imp 259 276
v n7
* 278 5
+ 248 279
* 278 1
+ 79 281
= 280 282
imp 283 74
all 284
imp 285 74
imp 286 74
all 287
imp 288 74
+ 79 279
+ 17 281
= 290 291
imp 292 74
all 293
imp 294 74
imp 295 74
all 296
imp 297 74
= 280 291
imp 299 74
all 300
imp 301 74
imp 302 74
all 303
imp 304 74
imp 298 305
imp 289 306
all 307
v n8
* 309 5
+ 158 310
* 309 1
+ 79 312
= 311 313
imp 314 74
all 315
imp 316 74
imp 317 74
all 318
imp 319 74
+ 79 310
+ 17 312
= 321 322
imp 323 74
all 324
imp 325 74
imp 326 74
all 327
imp 328 74
= 311 322
imp 330 74
all 331
imp 332 74
imp 333 74
all 334
imp 335 74
imp 329 336
imp 320 337
all 338
all 339
spec 191 79 235
spec 340 17 341
spec 308 1 342
spec 277 5 343
+ 159 1
= 345 79
imp 346 74
all 347
imp 348 74
imp 349 218
= 80 159
imp 351 74
all 352
imp 353 74
imp 354 113
imp 355 74
imp 350 356
imp 357 74
imp 358 275
spec 359 1 235
mp 230 360 235
mp 186 344 361
* 158 51
+ 5 363
= 364 196
imp 365 74
all 366
imp 367 74
spec 245 51 235
* 79 51
+ 1 370
* 79 0
+ 5 372
= 371 373
spec 366 0 235
= 364 1
+ 158 5
= 377 1
* 158 0
+ 17 379
= 1 380
= 380 1
+ 5 0
add0 5
law 384
= 380 25
mul0 79
law 387
refl 373
law 389
subst 386 372 0 388 390
subst 382 383 5 385 391
subst 381 373 5 392 390
mp 222 235 235
intro 394
intro 395
mp 229 235 396
intro 397
dne 398
mp 221 399 235
subst 378 5 373 393 400
+ 1 79
= 1 377
+ 1 158
= 217 404
spec 15 79 235
spec 405 1 406
refl 80
law 408
subst 403 80 402 407 409
= 364 8
spec 53 79 235
refl 371
law 413
subst 411 370 79 412 414
subst 376 402 80 410 415
subst 376 80 373 401 416
mp 374 375 417
intro 418
mp 368 369 419
intro 420
mp 247 362 421
mp 170 235 422
intro 423
gen 424
mp 237 239 425
intro 426
dne 427
intro 428
mp 234 235 429
+ 158 251
= 250 431
imp 432 74
all 433
imp 434 74
imp 435 74
all 436
imp 437 74
+ 158 249
= 439 261
imp 440 74
all 441
imp 442 74
imp 443 74
all 444
imp 445 74
imp 446 275
imp 438 447
spec 308 5 342
spec 448 1 449
mp 170 450 235
+ 17 249
= 452 252
imp 453 74
all 454
imp 455 74
imp 456 74
all 457
imp 458 74
imp 268 459
+ 17 279
= 461 282
imp 462 74
all 463
imp 464 74
imp 465 74
all 466
imp 467 74
imp 298 468
all 469
spec 215 79 235
spec 470 1 471
spec 460 5 472
mp 247 473 421
mp 179 451 474
intro 475
gen 476
intro 477
mp 233 430 478
intro 479
intro 480
gen 481
gen 482
gen 483
intro 484
+ 158 162
= 171 486
imp 487 74
all 488
imp 489 74
imp 490 74
all 491
imp 492 74
+ 159 251
= 439 494
imp 495 74
all 496
imp 497 74
imp 498 74
all 499
imp 500 74
spec 499 1 235
= 196 194
spec 488 5 235
* 159 17
+ 158 505
= 1 506
refl 194
law 508
subst 507 194 196 235 509
mp 503 504 510
intro 511
mp 490 502 512
intro 513
mp 501 235 514
intro 515
gen 516
mp 199 235 517
intro 518
dne 519
mp 493 235 520
intro 521
gen 522
mp 202 235 523
intro 524
dne 525
intro 526
gen 527
gen 528
gen 529
mp 216 485 530
intro 531
+ 158 281
= 280 533
imp 534 74
all 535
imp 536 74
imp 537 74
all 538
imp 539 74
+ 159 279
= 541 533
imp 542 74
all 543
imp 544 74
imp 545 74
all 546
+ 278 310
+ 159 312
= 548 549
imp 550 74
all 551
imp 552 74
imp 553 74
all 554
imp 555 74
v n9
* 557 5
+ 309 558
* 557 1
+ 248 560
= 559 561
imp 562 74
all 563
imp 564 74
imp 565 74
all 566
imp 567 74
+ 158 17
* 309 569
+ 278 570
= 571 549
imp 572 74
all 573
imp 574 74
+ 79 5
spec 566 576 235
* 278 576
+ 248 578
* 278 25
+ 158 580
= 579 581
spec 573 25 235
= 571 1
* 278 79
+ 248 585
+ 586 279
* 309 158
+ 278 588
* 309 17
+ 589 590
= 591 1
* 278 17
+ 159 593
+ 594 279
* 309 79
+ 248 596
+ 597 590
= 598 1
+ 541 593
+ 248 590
+ 601 596
= 602 1
+ 533 593
+ 159 310
+ 605 596
= 606 1
* 1 278
* 17 278
+ 609 158
+ 608 610
* 309 576
+ 159 612
= 1 613
= 613 1
+ 608 609
+ 158 616
* 5 309
* 79 309
+ 618 619
+ 159 620
= 621 1
+ 158 609
+ 608 623
+ 159 619
+ 618 625
+ 618 1
= 626 627
+ 1 159
= 345 629
spec 15 158 235
spec 630 609 631
refl 624
law 633
subst 628 623 610 632 634
+ 159 627
+ 618 345
= 636 637
+ 248 8
+ 248 1
+ 5 640
= 639 641
all 642
spec 34 158 235
spec 643 608 644
spec 638 609 645
subst 622 624 611 635 646
= 613 345
= 612 1
* 278 42
+ 5 79
* 309 651
= 652 1
+ 281 593
+ 310 596
= 655 1
+ 608 593
+ 618 596
= 658 627
* 1 309
= 312 660
spec 63 278 235
spec 661 17 662
refl 657
law 664
subst 659 593 609 663 665
+ 1 596
= 655 667
spec 661 1 662
refl 654
law 670
subst 668 281 608 669 671
subst 656 657 616 666 672
* 309 8
+ 310 312
= 674 675
* 557 8
+ 558 560
= 677 678
all 679
spec 71 278 235
spec 680 1 681
spec 676 17 682
subst 653 654 616 673 683
= 612 312
= 80 402
spec 15 17 235
spec 686 1 687
refl 580
law 689
subst 685 25 42 688 690
subst 649 650 616 684 691
refl 581
law 693
subst 648 580 616 692 694
subst 615 617 611 647 695
subst 614 581 611 696 694
+ 608 158
+ 698 609
+ 618 159
+ 700 619
= 701 1
+ 700 1
= 703 637
* 17 557
+ 705 5
+ 706 1
+ 705 8
= 707 708
all 709
spec 23 608 235
spec 710 158 711
spec 704 609 712
subst 702 624 611 635 713
+ 698 593
+ 700 596
= 716 703
refl 715
law 718
subst 717 593 609 663 719
= 606 667
= 605 1
+ 158 608
spec 630 608 631
= 605 345
refl 533
law 726
subst 725 281 608 669 727
subst 722 723 698 724 728
refl 604
law 730
subst 721 533 698 729 731
subst 607 715 699 720 732
subst 607 699 611 714 733
subst 607 611 581 697 734
= 602 667
refl 600
law 737
subst 736 541 533 235 738
subst 603 604 581 735 739
* 5 278
+ 609 159
+ 741 742
= 1 602
+ 741 159
+ 745 609
* 17 309
+ 747 248
+ 748 619
= 749 1
+ 159 609
+ 741 751
+ 248 619
+ 747 753
+ 747 1
= 754 755
+ 1 248
= 640 757
spec 15 159 235
spec 758 609 759
refl 752
law 761
subst 756 751 742 760 762
+ 748 1
+ 747 640
= 764 765
* 79 557
+ 767 5
+ 768 1
+ 767 8
= 769 770
all 771
spec 23 741 235
spec 772 159 773
spec 766 609 774
subst 750 752 743 763 775
+ 745 593
+ 748 596
= 778 764
refl 777
law 780
subst 779 593 609 663 781
= 601 1
+ 159 741
spec 758 741 759
= 601 640
spec 661 5 662
refl 541
law 788
subst 786 279 741 787 789
subst 783 784 745 785 790
subst 736 541 745 791 738
subst 603 777 746 782 792
subst 603 746 743 776 793
subst 744 600 743 794 738
+ 742 741
+ 619 248
+ 797 747
= 798 1
+ 609 745
+ 619 755
+ 619 1
+ 747 802
= 801 803
* 158 557
+ 805 8
+ 805 1
+ 5 807
= 806 808
all 809
spec 34 609 235
spec 810 741 811
spec 804 159 812
+ 609 784
+ 248 747
+ 619 815
= 816 802
refl 814
law 818
subst 817 784 745 785 819
+ 797 1
+ 619 640
= 821 822
+ 805 5
+ 824 1
= 825 806
all 826
spec 23 609 235
spec 827 159 828
spec 823 741 829
subst 799 814 800 820 830
subst 799 800 743 813 831
+ 742 279
+ 797 590
= 834 821
refl 833
law 836
subst 835 279 741 787 837
+ 1 590
= 598 839
= 597 1
= 597 640
refl 594
law 843
subst 842 593 609 663 844
subst 841 751 742 760 845
refl 595
law 847
subst 840 594 742 846 848
subst 599 833 796 838 849
subst 599 796 743 832 850
subst 599 743 600 795 851
subst 599 600 581 740 852
= 591 839
refl 587
law 855
subst 854 586 594 235 856
subst 592 595 581 853 857
* 79 278
+ 859 248
+ 741 860
= 1 591
+ 860 741
* 158 309
+ 864 278
+ 865 747
= 866 1
+ 741 248
+ 859 868
+ 864 755
+ 864 1
+ 747 871
= 870 872
* 159 557
+ 874 8
+ 874 1
+ 5 876
= 875 877
all 878
spec 34 859 235
spec 879 741 880
spec 873 248 881
+ 248 741
+ 859 883
+ 278 747
+ 864 885
= 886 871
+ 278 1
+ 1 278
= 888 889
spec 15 248 235
spec 890 741 891
refl 884
law 893
subst 887 883 868 892 894
+ 865 1
+ 864 888
= 896 897
+ 874 5
+ 899 1
= 900 875
all 901
spec 23 859 235
spec 902 248 903
spec 898 741 904
subst 867 884 869 895 905
subst 867 869 861 882 906
+ 860 279
+ 865 590
= 909 896
refl 908
law 911
subst 910 279 741 787 912
= 589 1
+ 248 859
spec 890 859 891
= 589 888
spec 661 79 662
refl 586
law 919
subst 917 585 859 918 920
subst 914 915 860 916 921
subst 854 586 860 922 856
subst 592 908 863 913 923
subst 592 863 861 907 924
subst 862 587 861 925 856
+ 741 859
+ 248 927
+ 747 864
+ 278 929
= 930 1
+ 741 915
+ 278 864
+ 747 933
= 934 755
refl 932
law 936
subst 935 915 860 916 937
+ 278 755
+ 747 888
= 939 940
+ 309 8
+ 309 1
+ 5 943
= 942 944
all 945
spec 34 248 235
spec 946 741 947
spec 941 859 948
subst 931 932 861 938 949
= 571 888
= 570 1
* 278 651
+ 17 158
* 309 954
= 955 1
+ 279 585
+ 590 588
= 958 1
+ 741 585
+ 747 588
= 961 755
refl 960
law 963
subst 962 585 859 918 964
+ 1 588
= 958 966
refl 957
law 968
subst 967 279 741 787 969
subst 959 960 927 965 970
* 309 25
+ 590 312
= 972 973
spec 680 5 681
spec 974 79 975
subst 956 957 927 971 976
= 570 312
spec 405 5 406
refl 578
law 980
subst 978 576 651 979 981
subst 952 953 927 977 982
refl 579
law 984
subst 951 578 927 983 985
subst 584 928 861 950 986
subst 584 861 587 926 987
subst 584 587 581 858 988
mp 582 583 989
intro 990
mp 575 577 991
intro 992
mp 568 235 993
intro 994
gen 995
mp 544 235 996
intro 997
dne 998
mp 556 235 999
intro 1000
gen 1001
mp 547 235 1002
intro 1003
dne 1004
mp 540 235 1005
intro 1006
gen 1007
mp 166 235 1008
intro 1009
dne 1010
mp 259 235 1011
intro 1012
gen 1013
mp 169 235 1014
intro 1015
dne 1016
intro 1017
intro 1018
gen 1019
gen 1020
gen 1021
gen 1022
mp 192 532 1023
intro 1024
imp 92 74
= 8 79
imp 1027 74
all 1028
imp 1029 74
imp 1026 1030
spec 128 5 235
spec 1031 1 1032
mp 122 1033 235
= 80 158
imp 1035 74
all 1036
imp 1037 74
imp 1038 144
= 217 79
imp 1040 74
all 1041
imp 1042 74
imp 1043 113
imp 1044 74
imp 1039 1045
imp 1046 74
imp 1047 74
all 1048
imp 1049 74
spec 1048 1 235
intro 235
mp 148 235 1052
mp 84 235 235
intro 1054
dne 1055
intro 1056
mp 149 1053 1057
intro 1058
mp 152 1051 1059
intro 1060
mp 1050 235 1061
intro 1062
gen 1063
mp 125 1034 1064
intro 1065
dne 1066
mp 155 235 1067
intro 1068
+ 1 0
= 1070 5
imp 126 1071
= 0 0
imp 88 1073
imp 1074 74
imp 1072 1075
imp 1076 74
spec 153 0 235
= 383 1
spec 142 1 235
spec 141 5 1080
mp 126 1081 235
mp 88 1082 235
add0 1
law 1084
subst 1079 1 5 1083 1085
intro 1086
mp 1072 235 1087
refl 0
law 1089
intro 1090
mp 1074 1088 1091
intro 1092
mp 1077 1078 1093
intro 1094
mp 155 235 1095
intro 1096
mp 122 1069 1097
intro 1098
dne 1099
gen 1100
gen 1101
mp 157 1025 1102
intro 1103
= 99 17
imp 1105 74
all 1106
imp 1107 74
spec 111 5 235
s 79
+ 1110 1
= 1111 17
imp 1112 74
all 1113
imp 1114 74
= 1111 5
imp 1116 74
all 1117
imp 1118 74
imp 88 1119
imp 1115 1120
s 158
+ 1122 1
= 1123 17
imp 1124 74
all 1125
imp 1126 74
= 1123 5
imp 1128 74
all 1129
imp 1130 74
imp 88 1131
imp 1127 1132
all 1133
spec 96 6 235
spec 1134 1 1135
spec 1121 5 1136
= 17 1
imp 1138 74
imp 1139 1119
imp 92 1140
spec 138 5 235
spec 1141 1 1142
mp 88 1143 235
mp 131 1144 235
mp 135 1137 1145
mp 126 1146 235
mp 1108 1109 1147
intro 1148
dne 1149
intro 1150
intro 1151
gen 1152
gen 1153
mp 143 1104 1154
intro 1155
spec 120 1 235
mp 114 1157 235
= 1123 79
imp 1159 74
all 1160
imp 1161 74
spec 1160 1 235
+ 1122 5
= 1164 1
= 1 79
= 1 569
refl 576
law 1168
subst 1167 576 17 235 1169
refl 17
law 1171
subst 1166 17 576 1170 1172
= 1164 217
= 1 17
refl 5
law 1176
subst 1175 5 115 235 1177
+ 51 402
+ 79 115
+ 158 6
= 1 1181
= 1181 1
+ 51 1
+ 79 1184
+ 51 5
+ 158 1186
= 1187 1
+ 51 80
+ 51 377
= 1190 1184
refl 1189
law 1192
subst 1191 80 402 407 1193
+ 158 1184
+ 51 217
= 1195 1196
+ 159 8
+ 5 345
= 1198 1199
all 1200
spec 34 79 235
spec 1201 51 1202
spec 1197 1 1203
subst 1188 1189 1179 1194 1204
= 1181 217
= 6 1
+ 1 51
spec 15 1 235
spec 14 51 1209
+ 5 51
= 1 1211
= 1211 1
s 1070
s 383
= 1215 115
refl 1214
law 1217
subst 1216 1070 1 1085 1218
addS 1 0
law 1220
subst 1213 1214 115 1219 1221
refl 1208
law 1223
subst 1212 1208 115 1222 1224
subst 1207 1208 1184 1210 1225
refl 1180
law 1227
subst 1206 115 1184 1226 1228
subst 1183 1185 1179 1205 1229
subst 1182 1180 1179 1230 1228
+ 51 79
+ 1232 1
+ 51 158
+ 1234 5
= 1235 1
+ 1234 1
= 1237 1196
+ 1186 1
+ 51 8
= 1239 1240
all 1241
spec 23 51 235
spec 1242 79 1243
spec 1238 1 1244
subst 1236 1189 1179 1194 1245
= 1164 13
= 1122 1
+ 79 51
spec 405 51 406
+ 158 51
= 1 1251
= 1251 1
+ 79 0
s 1254
+ 158 0
s 1256
= 1257 115
add0 79
law 1259
refl 1255
law 1261
subst 1258 1254 79 1260 1262
addS 79 0
law 1264
subst 1253 1255 1110 1263 1265
refl 1249
law 1267
subst 1252 1249 1110 1266 1268
subst 1248 1249 1232 1250 1269
refl 1111
law 1271
subst 1247 1110 1232 1270 1272
subst 1165 1233 1179 1246 1273
subst 1165 1179 1180 1231 1274
subst 1174 115 5 1178 1275
subst 1165 576 17 1173 1276
mp 1112 1163 1277
intro 1278
mp 1162 235 1279
intro 1280
gen 1281
mp 118 1158 1282
intro 1283
dne 1284
mp 1115 235 1285
intro 1286
= 79 1
= 79 80
= 1 5
refl 1
law 1291
subst 1290 1 0 235 1292
= 1 1254
+ 17 0
add0 17
law 1296
refl 1295
law 1298
subst 1294 1295 17 1297 1299
subst 1289 0 1 1293 1300
subst 1288 25 5 235 1301
mp 37 235 1302
intro 1303
dne 1304
mp 1115 235 1305
intro 1306
mp 114 1287 1307
intro 1308
dne 1309
mp 1115 235 1310
intro 1311
gen 1312
mp 87 235 1313
intro 1314
dne 1315
intro 1316
intro 1317
gen 1318
gen 1319
mp 139 1156 1320
intro 1321
imp 135 74
= 8 98
imp 1324 74
all 1325
imp 1326 74
imp 1323 1327
all 1328
imp 128 1329
all 1330
imp 77 74
= 8 0
imp 1333 74
all 1334
imp 1335 74
imp 1332 1336
all 1337
ind 128
spec 77 1 235
mp 77 235 1340
intro 1341
dne 1342
intro 1343
gen 1344
mp 1338 1339 1345
= 25 1110
imp 1347 74
all 1348
imp 1349 74
= 8 1122
imp 1351 74
all 1352
imp 1353 74
spec 105 1 235
spec 104 17 1355
= 217 5
imp 1357 74
all 1358
imp 1359 74
imp 1360 74
= 8 158
imp 1362 74
all 1363
imp 1364 74
imp 1361 1365
spec 1366 1 235
= 1123 6
imp 1368 74
all 1369
imp 1370 74
imp 1360 1371
spec 105 17 235
spec 1372 1 1373
mp 92 1374 235
subst 1131 115 5 1178 1375
mp 1115 235 1376
intro 1377
mp 1026 1367 1378
mp 1030 1356 1379
subst 1354 115 5 1178 1380
mp 1350 235 1381
intro 1382
gen 1383
mp 118 1158 1384
intro 1385
dne 1386
mp 1327 235 1387
intro 1388
= 8 1110
imp 1390 74
all 1391
imp 1392 74
spec 77 6 235
subst 1393 0 1 1293 1394
mp 1327 235 1395
intro 1396
mp 114 1389 1397
intro 1398
dne 1399
intro 1400
gen 1401
intro 1402
gen 1403
mp 1331 1346 1404
mp 129 1322 1405
intro 1406
= 115 0
imp 1408 74
= 6 115
imp 1410 74
all 1411
imp 1412 74
imp 1409 1413
imp 120 1414
all 1415
imp 1073 74
= 0 115
imp 1418 74
all 1419
imp 1420 74
imp 1417 1421
ind 120
mp 1073 235 1090
intro 1424
dne 1425
intro 1426
mp 1422 1423 1427
= 115 115
spec 1411 1 235
refl 115
law 1431
mp 1429 1430 1432
intro 1433
intro 1434
intro 1435
gen 1436
mp 1416 1428 1437
mp 121 1407 1438
intro 1439
nz 1
law 1441
+ 5 115
= 1443 383
+ 1 6
= 1445 1070
= 6 0
imp 1446 1447
+ 1 98
= 1449 13
= 98 5
imp 1450 1451
all 1452
spec 46 115 235
spec 1453 0 1454
spec 1448 5 1455
+ 17 6
= 1457 1
+ 98 5
= 1459 1
= 1 1295
refl 383
law 1462
subst 1461 383 5 385 1463
subst 1460 5 383 1464 235
+ 51 13
= 1 1459
+ 51 17
+ 1468 5
= 1469 1
+ 51 18
= 1471 1184
= 25 42
spec 15 5 235
spec 1473 1 1474
refl 1240
law 1476
subst 1472 8 13 1475 1477
+ 1468 1
+ 51 25
= 1479 1480
spec 1242 5 1243
spec 1481 1 1482
subst 1470 1240 1466 1478 1483
= 1459 13
= 98 1
spec 1473 51 1474
+ 17 51
= 1 1488
= 1488 1
s 1295
= 1491 115
refl 1215
law 1493
subst 1492 383 5 385 1494
addS 5 0
law 1496
subst 1490 1215 6 1495 1497
refl 1211
law 1499
subst 1489 1211 6 1498 1500
subst 1486 1211 1186 1487 1501
refl 7
law 1503
subst 1485 6 1186 1502 1504
subst 1460 1239 1466 1484 1505
subst 1467 7 1466 1506 1504
+ 5 1184
+ 17 1186
= 1509 1
+ 17 1184
= 1511 1480
+ 79 8
+ 5 80
= 1513 1514
all 1515
spec 34 5 235
spec 1516 51 1517
spec 1512 1 1518
subst 1510 1240 1466 1478 1519
= 1457 25
refl 1443
law 1522
subst 1521 115 1184 1226 1523
subst 1458 1508 1466 1520 1524
subst 1458 1466 7 1507 1525
subst 1458 7 383 1465 1526
mp 1444 1456 1527
mp 1408 1442 1528
mp 74 235 1529
intro 1530
gen 1531
mp 109 235 1532
intro 1533
dne 1534
intro 1535
gen 1536
mp 112 1440 1537
intro 1538
= 1111 98
imp 1540 74
all 1541
imp 1542 74
spec 1541 1 235
+ 1110 5
= 1545 115
= 1 576
refl 25
law 1548
subst 1547 25 5 235 1549
subst 1175 5 25 1550 1177
= 1545 1
+ 51 42
s 25
s 576
= 1 1555
= 1555 1
+ 42 51
+ 651 51
= 1559 1
+ 1 1468
= 1508 1240
spec 34 1 235
spec 33 51 1563
spec 1562 17 1564
+ 1 1488
+ 5 1249
= 1567 8
spec 686 51 687
refl 1566
law 1570
subst 1568 1488 1468 1569 1571
+ 651 1
= 1573 1514
spec 23 1 235
spec 22 17 1575
spec 1574 51 1576
subst 1560 1566 1561 1572 1577
subst 1560 1561 1553 1565 1578
s 42
= 1 1559
+ 42 0
s 1582
+ 651 0
s 1584
= 1585 115
add0 42
law 1587
refl 1583
law 1589
subst 1586 1582 42 1588 1590
addS 42 0
law 1592
subst 1560 1583 1580 1591 1593
refl 1558
law 1595
subst 1581 1558 1580 1594 1596
= 1555 115
refl 1554
law 1599
subst 1598 25 42 688 1600
subst 1557 1580 1558 1597 1601
subst 1557 1558 1553 1579 1602
subst 1556 1554 1553 1603 1600
+ 1232 5
= 1605 1
+ 51 576
= 1607 1184
refl 1480
law 1609
subst 1608 25 42 688 1610
= 1233 1189
spec 1242 17 1243
spec 1612 1 1613
subst 1606 1480 1553 1611 1614
= 1545 13
= 1110 1
= 1 1249
= 1249 1
= 1255 115
refl 1491
law 1621
subst 1620 1295 17 1297 1622
addS 17 0
law 1624
subst 1619 1491 98 1623 1625
refl 1488
law 1627
subst 1618 1488 98 1626 1628
subst 1617 1488 1468 1569 1629
refl 99
law 1631
subst 1616 98 1468 1630 1632
subst 1552 1479 1553 1615 1633
subst 1552 1553 1554 1604 1634
subst 1546 25 5 1551 1635
mp 100 1544 1636
intro 1637
mp 1543 235 1638
intro 1639
gen 1640
mp 87 235 1641
intro 1642
dne 1643
intro 1644
gen 1645
gen 1646
mp 106 1539 1647
intro 1648
+ 158 8
= 1650 17
spec 347 8 235
+ 159 18
= 1653 1
subst 403 80 17 235 409
subst 1166 17 80 1655 1172
= 1653 13
= 1 158
+ 159 17
= 1 1659
refl 377
law 1661
subst 1660 377 79 235 1662
refl 79
law 1664
subst 1658 79 377 1663 1665
+ 5 158
+ 1 1667
+ 377 1
+ 1659 5
= 1 1670
= 1670 1
+ 1667 1
+ 17 159
+ 1674 5
= 1675 1
+ 5 404
spec 1516 1 1517
spec 32 158 1678
+ 5 217
+ 159 5
+ 17 1681
= 1682 25
spec 630 1 631
refl 1680
law 1685
subst 1683 217 404 1684 1686
+ 1674 1
+ 17 345
= 1688 1689
+ 576 1
= 1691 1513
all 1692
spec 23 5 235
spec 1693 158 1694
spec 1690 1 1695
subst 1676 1680 1677 1687 1696
subst 1676 1677 1668 1679 1697
= 1670 13
spec 630 5 631
refl 1669
law 1701
subst 1699 377 1667 1700 1702
subst 1672 1673 1668 1698 1703
subst 1671 1669 1668 1704 1702
+ 158 13
+ 5 17
+ 159 1707
= 1708 1
+ 1 377
+ 5 1659
= 1711 8
refl 1710
law 1713
subst 1712 377 1667 1700 1714
spec 643 1 644
spec 1200 5 1716
subst 1709 1710 1668 1715 1717
= 1653 345
refl 1650
law 1720
subst 1719 8 13 1475 1721
subst 1654 1706 1668 1718 1722
subst 1654 1668 1669 1705 1723
subst 1657 377 79 1666 1724
subst 1654 80 17 1656 1725
mp 1651 1652 1726
intro 1727
mp 349 235 1728
intro 1729
gen 1730
mp 83 235 1731
intro 1732
dne 1733
mp 221 235 1734
intro 1735
gen 1736
mp 83 235 1737
intro 1738
dne 1739
intro 1740
intro 1741
gen 1742
gen 1743
gen 1744
mp 97 1649 1745
intro 1746
spec 75 1 235
spec 3 1 235
mp 3 1748 1749
intro 1750
gen 1751
mp 78 1747 1752
intro 1753
* 17 1443
* 17 115
+ 66 1756
= 1755 1757
imp 69 1758
all 1759
* 5 1070
* 5 0
+ 56 1762
= 1761 1763
ind 69
* 17 383
= 1766 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1770 1771
* 17 0
= 1 1773
mul0 5
law 1775
refl 1762
law 1777
subst 1774 1762 0 1776 1778
refl 1769
law 1780
subst 1772 0 1762 1779 1781
= 1 1770
add0 56
law 1784
subst 1783 1769 56 1785 1781
subst 1768 1769 1763 1782 1786
= 1766 67
refl 1761
law 1789
subst 1788 1070 1 1085 1790
subst 1767 56 1763 1787 1791
mp 1764 1765 1792
* 79 1457
= 1794 1
* 17 9
s 18
* 79 1797
= 1798 1
+ 65 17
* 79 18
+ 1801 79
= 1802 1
+ 68 17
* 79 17
* 79 5
+ 1805 1806
+ 1807 79
= 1808 1
+ 67 17
+ 66 1810
+ 1806 79
+ 1805 1812
+ 1805 1
= 1813 1814
* 79 6
= 1 1816
mulS 17 1
law 1818
refl 1756
law 1820
subst 1817 1756 1810 1819 1821
refl 1811
law 1823
subst 1815 1810 1756 1822 1824
+ 1807 1
+ 1806 1
+ 1805 1827
= 1826 1828
* 158 79
+ 1830 5
+ 1831 1
+ 1830 8
= 1832 1833
all 1834
spec 23 66 235
spec 1835 67 1836
spec 1829 17 1837
subst 1809 1811 1757 1825 1838
= 1802 402
refl 1800
law 1841
subst 1840 65 68 235 1842
subst 1803 1804 1757 1839 1843
mulS 17 8
law 1845
subst 1799 1800 1757 1844 1846
* 79 1
= 1794 1848
addS 5 1
law 1850
refl 1755
law 1852
subst 1849 1443 9 1851 1853
subst 1795 1796 1757 1847 1854
intro 1855
gen 1856
mp 1760 1793 1857
gen 1858
gen 1859
mp 72 1754 1860
intro 1861
* 5 115
* 115 5
= 1863 1864
imp 62 1865
all 1866
* 1 0
= 1868 48
ind 62
= 1762 1
* 0 5
= 1 1872
spec 49 1 235
refl 48
law 1875
subst 1873 48 0 1874 1876
mul0 1
law 1878
subst 1871 0 48 1877 1879
mp 1869 1870 1880
* 17 6
= 1882 1
+ 56 5
+ 66 17
= 1885 1
+ 61 5
* 6 17
= 1 1888
spec 59 1 235
spec 58 5 1890
refl 1864
law 1892
subst 1889 1864 1887 1891 1893
= 1885 42
refl 1884
law 1896
subst 1895 56 61 235 1897
subst 1886 1887 1864 1894 1898
mulS 5 1
law 1900
subst 1883 1884 1864 1899 1901
intro 1902
gen 1903
mp 1867 1881 1904
gen 1905
mp 64 1862 1906
intro 1907
* 6 115
+ 1863 115
= 1909 1910
imp 58 1911
all 1912
* 115 0
+ 1868 0
= 1914 1915
ind 58
* 6 0
= 1918 1
= 0 1
+ 1762 0
= 1 1921
add0 1868
law 1923
refl 1915
law 1925
subst 1922 1915 1868 1924 1926
= 1 1762
refl 1868
law 1929
subst 1928 1868 0 1879 1930
subst 1920 1868 1915 1927 1931
mul0 115
law 1933
subst 1919 0 1915 1932 1934
mp 1916 1917 1935
* 98 6
= 1937 1
+ 55 6
* 98 5
+ 1940 98
= 1941 1
+ 57 6
+ 66 5
+ 1944 98
= 1945 1
+ 57 5
s 1947
+ 1944 17
s 1949
= 1950 1
+ 1884 1
s 1952
+ 1885 5
s 1954
= 1955 1
+ 1884 115
+ 1885 6
= 1958 1445
= 1 1882
refl 1863
law 1961
subst 1960 1863 1884 1901 1962
refl 1957
law 1964
subst 1959 1884 1863 1963 1965
= 1 1958
addS 1884 1
law 1968
subst 1967 1957 1953 1969 1965
subst 1956 1957 1910 1966 1970
= 1950 115
+ 1944 1
+ 1771 5
= 1973 1974
+ 1805 5
+ 1976 1
+ 1814 5
= 1977 1978
all 1979
spec 29 56 235
spec 1980 1 1981
spec 1975 5 1982
refl 1948
law 1984
subst 1972 1947 1952 1983 1985
subst 1951 1953 1910 1971 1986
addS 57 5
law 1988
subst 1946 1948 1910 1987 1989
= 1941 1449
refl 1939
law 1992
subst 1991 55 57 235 1993
subst 1942 1943 1910 1990 1994
mulS 6 1
law 1996
subst 1938 1939 1910 1995 1997
intro 1998
gen 1999
mp 1913 1936 2000
gen 2001
mp 60 1908 2002
intro 2003
* 5 51
= 2005 1
+ 1868 1
+ 1762 5
= 2008 1
= 2008 13
refl 2007
law 2011
subst 2010 1868 0 1879 2012
subst 2009 2 1 1749 2013
mulS 1 0
law 2015
subst 2006 2007 1 2014 2016
gen 2017
mp 54 2004 2018
intro 2019
* 0 115
= 2021 0
imp 49 2022
all 2023
* 0 0
= 2025 0
ind 49
mul0 0
law 2028
mp 2026 2027 2029
* 0 6
= 2031 1
+ 48 0
+ 1872 0
= 2034 1
add0 48
law 2036
subst 2035 48 0 235 2037
mulS 0 1
law 2039
subst 2032 2033 0 2038 2040
intro 2041
gen 2042
mp 2024 2030 2043
mp 50 2020 2044
intro 2045
= 80 25
= 79 17
imp 2047 2048
= 217 8
= 158 5
imp 2050 2051
all 2052
spec 40 17 235
spec 2053 5 2054
spec 2049 1 2055
= 576 1
= 651 1
spec 14 5 1209
subst 2058 13 8 2059 235
subst 2057 42 8 2060 688
mp 36 2056 2061
intro 2062
gen 2063
gen 2064
gen 2065
mp 47 2046 2066
intro 2067
+ 17 115
= 2069 1443
imp 2070 37
imp 38 2071
all 2072
= 383 1070
imp 2074 130
ind 38
= 1295 1
subst 2077 1070 1 1085 235
subst 1138 383 1 2078 1464
intro 2079
mp 2075 2076 2080
= 1554 9
inj 25 8
law 2083
+ 79 6
= 2085 1
subst 2086 1443 9 1851 235
= 1 2085
addS 17 1
law 2089
refl 2069
law 2091
subst 2088 2069 1554 2090 2092
subst 1557 2069 9 2087 2093
mp 2082 2084 2094
mp 36 235 2095
intro 2096
intro 2097
gen 2098
mp 2073 2081 2099
gen 2100
gen 2101
mp 41 2068 2102
intro 2103
+ 79 18
= 2105 1
+ 79 17
+ 2107 5
= 2108 1
+ 1707 1
+ 17 79
+ 2111 1
+ 17 80
= 2112 2113
spec 1693 17 1694
spec 2114 1 2115
= 2108 13
spec 686 5 687
refl 19
law 2119
subst 2117 18 1707 2118 2120
subst 2109 2110 31 2116 2121
= 1 2108
+ 2107 1
+ 79 25
= 2124 2125
= 1669 1650
all 2127
spec 23 17 235
spec 2128 5 2129
spec 2126 1 2130
subst 2123 19 20 2131 2120
subst 2106 19 31 2122 2132
gen 2133
gen 2134
gen 2135
mp 35 2104 2136
intro 2137
+ 17 13
+ 576 17
= 1 2140
spec 2128 1 2129
spec 1692 5 2142
refl 26
law 2144
subst 2141 26 2139 2143 2145
= 2105 80
refl 20
law 2148
subst 2147 8 13 1475 2149
subst 2106 2139 26 2146 2150
subst 2109 20 26 2151 2131
gen 2152
gen 2153
gen 2154
mp 30 2138 2155
intro 2156
+ 18 115
+ 17 1443
= 2158 2159
imp 21 2160
all 2161
+ 8 0
+ 5 1070
= 2163 2164
ind 21
+ 18 0
= 2167 1
= 18 25
= 1 383
refl 1070
law 2171
subst 2170 1070 1 1085 2172
refl 8
law 2174
subst 2169 1 1070 2173 2175
add0 8
law 2177
subst 2168 8 2164 2176 2178
mp 2165 2166 2179
+ 2107 6
= 2181 1
s 19
s 2108
= 2184 1
s 20
s 2105
= 2187 1
+ 17 9
+ 79 1797
= 2190 80
= 1 1457
subst 2192 1443 9 1851 1523
refl 2189
law 2194
subst 2191 9 1443 2193 2195
= 1 2190
addS 17 8
law 2198
subst 2197 2189 2186 2199 2195
subst 2188 2189 2159 2196 2200
= 2184 115
refl 2183
law 2203
subst 2202 19 20 235 2204
subst 2185 2186 2159 2201 2205
addS 18 1
law 2207
subst 2182 2183 2159 2206 2208
intro 2209
gen 2210
mp 2162 2180 2211
gen 2212
gen 2213
mp 24 2157 2214
intro 2215
+ 115 5
= 1443 2217
imp 14 2218
all 2219
= 1070 2
ind 14
+ 0 5
= 1 2223
refl 2
law 2225
subst 2224 2 1 1749 2226
subst 1079 1 2 2227 1085
mp 2221 2222 2228
= 1797 1
s 13
+ 6 17
= 1 2232
spec 11 1 235
spec 10 5 2234
refl 2217
law 2236
subst 2233 2217 2231 2235 2237
= 1797 115
refl 9
law 2240
subst 2239 8 13 235 2241
subst 2230 2231 2217 2238 2242
subst 1458 9 2217 2243 1851
intro 2244
gen 2245
mp 2220 2229 2246
gen 2247
mp 16 2216 2248
intro 2249
+ 6 115
s 1443
= 2251 2252
imp 10 2253
all 2254
+ 115 0
= 2256 1214
ind 10
+ 6 0
= 2259 1
subst 1410 1 1070 2173 1432
add0 115
law 2262
subst 2260 115 1214 2261 2263
mp 2257 2258 2264
+ 98 6
= 2266 1
s 7
s 1459
= 2269 1
s 9
s 1797
= 2272 115
refl 2271
law 2274
subst 2273 9 1443 2193 2275
= 2269 115
refl 2268
law 2278
subst 2277 7 9 235 2279
subst 2270 2271 2252 2276 2280
addS 6 1
law 2282
subst 2267 2268 2252 2281 2283
intro 2284
gen 2285
mp 2255 2265 2286
gen 2287
mp 12 2250 2288
intro 2289
+ 0 115
= 2291 115
imp 3 2292
all 2293
+ 0 0
= 2295 0
ind 3
add0 0
law 2298
mp 2296 2297 2299
+ 0 6
= 2301 1
s 2
s 2223
= 2304 115
refl 2303
law 2306
subst 2305 2 1 235 2307
addS 0 1
law 2309
subst 2302 2303 115 2308 2310
intro 2311
gen 2312
mp 2294 2300 2313
mp 4 2290 2314"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → ((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n2) → False)) → False) → ((n0 + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n2) → False)) → False) → ((n0 + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n2)) → (((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n2)) → ((n0 + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n0)) → (n3 = 0))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4)))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n2)) → ((n0 + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n0)) → (n3 = 0))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5))))))))))))) :=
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
