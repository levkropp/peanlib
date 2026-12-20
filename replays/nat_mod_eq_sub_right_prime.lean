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
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
= 2 9
imp 10 5
all 11
imp 12 5
imp 8 13
imp 13 8
imp 15 5
imp 14 16
imp 17 5
v n5
* 19 9
+ 0 20
* 19 1
+ 3 22
= 21 23
imp 24 5
all 25
imp 26 5
imp 27 5
all 28
imp 29 5
+ 19 1
v n4
= 31 32
imp 33 5
all 34
imp 35 5
+ 32 9
= 37 0
imp 36 38
+ 32 1
= 40 19
imp 41 5
all 42
imp 43 5
z
= 9 45
imp 44 46
imp 47 5
imp 39 48
imp 49 5
= 31 0
imp 51 5
all 52
imp 53 5
= 40 3
imp 54 55
= 2 19
imp 57 5
all 58
imp 59 5
= 1 45
imp 60 61
imp 62 5
imp 56 63
imp 64 5
v n7
* 66 9
+ 0 67
* 66 1
+ 3 69
= 68 70
imp 71 5
all 72
imp 73 5
imp 74 5
all 75
imp 76 5
imp 65 77
imp 50 78
all 79
all 80
imp 30 81
imp 18 82
all 83
all 84
all 85
all 86"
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
= 2 5
bot
imp 69 70
all 71
imp 72 70
all 73
= 25 5
imp 75 70
all 76
imp 77 70
s 17
+ 79 1
= 80 6
imp 81 70
all 82
imp 83 70
imp 78 84
all 85
all 86
= 1 0
imp 88 70
s 1
= 5 90
imp 91 70
all 92
imp 93 70
imp 89 94
all 95
imp 78 70
= 8 17
imp 98 70
all 99
imp 100 70
imp 97 101
all 102
all 103
v n3
* 105 5
+ 17 106
* 105 1
+ 17 108
= 107 109
imp 110 70
all 111
imp 112 70
imp 113 70
all 114
imp 115 70
all 116
all 117
v n4
+ 17 119
v n5
* 121 5
+ 120 122
+ 17 105
* 121 1
+ 124 125
= 123 126
imp 127 70
all 128
imp 129 70
imp 130 70
all 131
imp 132 70
+ 119 122
+ 105 125
= 134 135
imp 136 70
all 137
imp 138 70
imp 139 70
all 140
imp 141 70
imp 133 142
all 143
all 144
all 145
all 146
+ 105 122
+ 17 125
= 148 149
imp 150 70
all 151
imp 152 70
imp 153 70
all 154
imp 155 70
= 134 149
imp 157 70
all 158
imp 159 70
imp 160 70
all 161
imp 162 70
imp 156 163
imp 142 164
all 165
all 166
all 167
all 168
+ 119 17
+ 170 122
+ 105 17
+ 172 125
= 171 173
imp 174 70
all 175
imp 176 70
imp 177 70
all 178
imp 179 70
imp 142 180
all 181
all 182
all 183
all 184
* 119 5
+ 105 186
* 119 1
+ 17 188
= 187 189
imp 190 70
all 191
imp 192 70
imp 193 70
all 194
imp 195 70
+ 17 186
+ 105 188
= 197 198
imp 199 70
all 200
imp 201 70
imp 202 70
all 203
imp 204 70
imp 196 205
all 206
all 207
all 208
v n6
* 210 5
+ 121 211
* 210 1
+ 119 213
= 212 214
imp 215 70
all 216
imp 217 70
imp 218 70
all 219
imp 220 70
+ 121 105
+ 222 211
+ 170 213
= 223 224
imp 225 70
all 226
imp 227 70
imp 228 70
all 229
imp 230 70
+ 105 211
+ 17 213
= 232 233
imp 234 70
all 235
imp 236 70
imp 237 70
all 238
imp 239 70
imp 231 240
imp 221 241
all 242
all 243
all 244
all 245
all 246
+ 121 1
= 248 119
imp 249 70
all 250
imp 251 70
imp 252 70
v n7
* 254 5
+ 105 255
* 254 1
+ 17 257
= 256 258
imp 259 70
all 260
imp 261 70
imp 262 70
all 263
imp 264 70
hyp
v n8
* 267 5
+ 119 268
* 267 1
+ 17 270
= 269 271
imp 272 70
all 273
imp 274 70
imp 275 70
all 276
imp 277 70
= 17 1
= 1 5
+ 105 1
= 281 121
imp 282 70
all 283
imp 284 70
= 248 105
imp 286 70
all 287
imp 288 70
+ 119 1
= 290 17
imp 289 291
imp 285 88
imp 293 70
imp 292 294
mp 293 266 266
intro 296
intro 297
mp 295 266 298
intro 299
dne 300
imp 289 70
+ 210 1
= 303 5
imp 304 70
all 305
imp 306 70
imp 307 70
= 8 210
imp 309 70
all 310
imp 311 70
imp 308 312
spec 103 119 266
spec 313 17 314
imp 252 289
imp 289 252
imp 317 70
imp 316 318
mp 317 266 266
intro 320
intro 321
mp 319 266 322
intro 323
dne 324
mp 289 325 266
mp 252 266 326
intro 327
mp 302 315 328
mp 285 301 329
refl 1
law 331
subst 280 1 0 330 332
= 290 121
imp 334 70
all 335
imp 336 70
+ 119 5
= 338 105
imp 252 339
= 5 0
imp 337 341
imp 342 70
imp 340 343
mp 342 266 266
intro 345
intro 346
mp 344 266 347
intro 348
dne 349
spec 313 105 314
mp 253 351 266
mp 337 350 352
subst 279 0 1 333 353
+ 17 268
= 355 271
imp 356 70
all 357
imp 358 70
imp 359 70
all 360
imp 361 70
spec 117 121 266
spec 362 5 363
subst 278 5 1 354 364
mp 265 266 365
intro 366
+ 210 105
+ 368 255
+ 210 17
+ 370 257
= 369 371
imp 372 70
all 373
imp 374 70
imp 375 70
all 376
imp 377 70
+ 210 255
+ 210 257
= 379 380
imp 381 70
all 382
imp 383 70
imp 384 70
all 385
imp 386 70
+ 254 268
+ 254 270
= 388 389
imp 390 70
all 391
imp 392 70
imp 393 70
all 394
imp 395 70
+ 254 119
+ 397 268
+ 254 17
+ 399 270
= 398 400
imp 401 70
all 402
imp 403 70
imp 404 70
all 405
imp 406 70
imp 407 278
imp 396 408
v n9
* 410 5
+ 267 411
* 410 1
+ 267 413
= 412 414
imp 415 70
all 416
imp 417 70
imp 418 70
all 419
imp 420 70
+ 267 105
+ 422 411
+ 267 17
+ 424 413
= 423 425
imp 426 70
all 427
imp 428 70
imp 429 70
all 430
imp 431 70
+ 105 411
+ 17 413
= 433 434
imp 435 70
all 436
imp 437 70
imp 438 70
all 439
imp 440 70
imp 432 441
imp 421 442
all 443
v n10
* 445 5
+ 410 446
* 445 1
+ 119 448
= 447 449
imp 450 70
all 451
imp 452 70
imp 453 70
all 454
imp 455 70
+ 410 105
+ 457 446
+ 170 448
= 458 459
imp 460 70
all 461
imp 462 70
imp 463 70
all 464
imp 465 70
+ 105 446
+ 17 448
= 467 468
imp 469 70
all 470
imp 471 70
imp 472 70
all 473
imp 474 70
imp 466 475
imp 456 476
all 477
all 478
v n11
* 480 5
+ 121 481
* 480 1
+ 119 483
= 482 484
imp 485 70
all 486
imp 487 70
imp 488 70
all 489
imp 490 70
+ 222 481
+ 170 483
= 492 493
imp 494 70
all 495
imp 496 70
imp 497 70
all 498
imp 499 70
+ 105 481
+ 17 483
= 501 502
imp 503 70
all 504
imp 505 70
imp 506 70
all 507
imp 508 70
imp 500 509
imp 491 510
all 511
all 512
all 513
spec 246 121 266
spec 514 119 515
spec 479 119 516
spec 444 5 517
spec 409 1 518
spec 362 119 363
mp 387 519 520
= 398 271
imp 522 70
all 523
imp 524 70
imp 525 70
all 526
imp 527 70
+ 121 5
= 1 529
mp 292 266 266
intro 531
intro 532
mp 295 266 533
intro 534
dne 535
mp 316 266 266
intro 537
intro 538
mp 319 266 539
intro 540
dne 541
mp 252 542 266
mp 289 536 543
refl 290
law 545
subst 530 290 17 544 546
+ 121 270
= 355 548
imp 549 70
all 550
imp 551 70
imp 552 70
all 553
imp 554 70
+ 121 17
= 1 556
mp 340 266 266
intro 558
intro 559
mp 344 266 560
intro 561
dne 562
mp 252 563 266
refl 338
law 565
subst 557 338 105 564 566
subst 555 105 338 567 266
subst 528 17 290 547 568
mp 378 521 569
mp 265 266 570
intro 571
mp 253 367 572
intro 573
dne 574
intro 575
intro 576
gen 577
gen 578
intro 579
intro 580
gen 581
gen 582
gen 583
gen 584
intro 585
+ 119 105
+ 587 211
= 588 224
imp 589 70
all 590
imp 591 70
imp 592 70
all 593
imp 594 70
+ 120 255
+ 124 257
= 596 597
imp 598 70
all 599
imp 600 70
imp 601 70
all 602
imp 603 70
+ 119 255
+ 105 257
= 605 606
imp 607 70
all 608
imp 609 70
imp 610 70
all 611
imp 612 70
imp 604 613
+ 17 121
+ 615 268
+ 124 270
= 616 617
imp 618 70
all 619
imp 620 70
imp 621 70
all 622
imp 623 70
+ 121 268
+ 105 270
= 625 626
imp 627 70
all 628
imp 629 70
imp 630 70
all 631
imp 632 70
imp 624 633
all 634
+ 120 411
+ 124 413
= 636 637
imp 638 70
all 639
imp 640 70
imp 641 70
all 642
imp 643 70
+ 119 411
+ 105 413
= 645 646
imp 647 70
all 648
imp 649 70
imp 650 70
all 651
imp 652 70
imp 644 653
all 654
all 655
spec 146 119 266
spec 656 5 657
spec 635 1 658
spec 614 17 659
+ 222 213
= 588 661
imp 662 70
all 663
imp 664 70
imp 665 70
all 666
imp 667 70
+ 121 119
+ 669 255
+ 210 119
+ 671 257
= 670 672
imp 673 70
all 674
imp 675 70
imp 676 70
all 677
imp 678 70
+ 671 255
= 680 258
imp 681 70
all 682
imp 683 70
imp 684 70
all 685
imp 686 70
= 670 258
imp 688 70
all 689
imp 690 70
imp 691 70
all 692
imp 693 70
imp 687 694
imp 679 695
+ 210 121
+ 697 268
= 698 626
imp 699 70
all 700
imp 701 70
imp 702 70
all 703
imp 704 70
+ 105 268
= 706 271
imp 707 70
all 708
imp 709 70
imp 710 70
all 711
imp 712 70
= 698 271
imp 714 70
all 715
imp 716 70
imp 717 70
all 718
imp 719 70
imp 713 720
imp 705 721
all 722
+ 105 5
= 645 434
imp 725 70
all 726
imp 727 70
imp 728 70
all 729
imp 730 70
imp 441 731
imp 653 732
all 733
all 734
spec 168 119 266
spec 735 18 736
spec 723 724 737
spec 696 25 738
+ 119 211
+ 121 213
= 740 741
imp 742 70
all 743
imp 744 70
imp 745 70
all 746
imp 747 70
+ 121 255
= 749 380
imp 750 70
all 751
imp 752 70
imp 753 70
all 754
imp 755 70
+ 556 255
= 757 371
imp 758 70
all 759
imp 760 70
imp 761 70
all 762
imp 763 70
imp 756 764
+ 210 268
= 766 626
imp 767 70
all 768
imp 769 70
imp 770 70
all 771
imp 772 70
+ 370 268
+ 172 270
= 774 775
imp 776 70
all 777
imp 778 70
imp 779 70
all 780
imp 781 70
imp 773 782
all 783
+ 170 411
+ 172 413
= 785 786
imp 787 70
all 788
imp 789 70
imp 790 70
all 791
imp 792 70
imp 653 793
all 794
all 795
spec 184 119 266
spec 796 17 797
spec 784 105 798
spec 765 5 799
= 379 258
imp 801 70
all 802
imp 803 70
imp 804 70
all 805
imp 806 70
+ 17 255
= 808 380
imp 809 70
all 810
imp 811 70
imp 812 70
all 813
imp 814 70
imp 807 815
= 355 626
imp 817 70
all 818
imp 819 70
imp 820 70
all 821
imp 822 70
imp 713 823
all 824
spec 208 119 266
spec 825 105 826
spec 816 17 827
mp 221 828 266
mp 748 800 829
mp 668 739 830
mp 231 831 266
mp 595 660 832
intro 833
intro 834
gen 835
gen 836
gen 837
gen 838
gen 839
mp 247 586 840
intro 841
+ 119 125
= 148 843
imp 844 70
all 845
imp 846 70
imp 847 70
all 848
imp 849 70
spec 746 1 266
= 189 187
spec 845 5 266
* 121 17
+ 119 854
= 1 855
refl 187
law 857
subst 856 187 189 266 858
mp 852 853 859
intro 860
mp 847 851 861
intro 862
mp 748 266 863
intro 864
gen 865
mp 192 266 866
intro 867
dne 868
mp 850 266 869
intro 870
gen 871
mp 195 266 872
intro 873
dne 874
intro 875
gen 876
gen 877
gen 878
mp 209 842 879
intro 880
+ 587 213
= 223 882
imp 883 70
all 884
imp 885 70
imp 886 70
all 887
imp 888 70
+ 669 257
= 680 890
imp 891 70
all 892
imp 893 70
imp 894 70
all 895
imp 896 70
* 210 17
+ 222 898
= 899 882
imp 900 70
all 901
imp 902 70
spec 895 5 266
spec 901 1 266
= 899 1
+ 134 17
+ 121 898
+ 908 105
= 909 1
+ 135 17
+ 740 105
= 912 1
* 1 121
+ 914 124
= 1 588
= 588 1
+ 124 914
+ 105 119
* 5 210
+ 919 920
= 921 1
+ 914 105
+ 17 923
+ 920 1
+ 105 925
+ 920 281
= 926 927
+ 119 8
+ 5 290
= 929 930
all 931
spec 34 17 266
spec 932 914 933
spec 928 105 934
+ 105 914
+ 17 936
+ 119 920
+ 105 938
= 939 281
+ 1 119
= 290 941
spec 15 105 266
spec 942 914 943
refl 937
law 945
subst 940 936 923 944 946
+ 919 1
+ 105 290
= 948 949
+ 338 1
= 951 929
all 952
spec 23 17 266
spec 953 105 954
spec 950 914 955
subst 922 937 924 947 956
subst 922 924 915 935 957
+ 919 211
= 959 948
* 1 210
= 213 961
spec 59 121 266
spec 962 1 963
refl 126
law 965
subst 960 125 914 964 966
+ 1 211
= 588 968
spec 942 17 943
refl 173
law 971
subst 969 172 124 970 972
subst 917 126 918 967 973
subst 917 918 915 958 974
subst 916 173 915 975 972
+ 923 17
+ 920 119
+ 978 105
= 979 1
+ 914 172
+ 920 587
= 982 925
refl 981
law 984
subst 983 172 124 970 985
+ 978 1
+ 920 290
= 987 988
* 17 254
+ 990 5
+ 991 1
+ 990 8
= 992 993
all 994
spec 23 914 266
spec 995 105 996
spec 989 17 997
subst 980 981 915 986 998
+ 1 105
= 912 1000
= 740 1
= 740 290
refl 135
law 1004
subst 1003 125 914 964 1005
subst 1002 936 923 944 1006
refl 911
law 1008
subst 1001 135 923 1007 1009
subst 913 977 915 999 1010
subst 913 915 173 976 1011
= 909 1000
refl 907
law 1014
subst 1013 134 135 266 1015
subst 910 911 173 1012 1016
* 5 121
+ 1018 120
= 1 909
+ 1018 119
+ 1021 17
* 17 210
+ 1023 121
+ 1024 105
= 1025 1
+ 1018 170
+ 1023 222
+ 1023 1
= 1028 1029
+ 1 121
= 248 1031
spec 15 119 266
spec 1032 17 1033
refl 1027
law 1035
subst 1030 170 120 1034 1036
+ 1024 1
+ 1023 248
= 1038 1039
* 105 254
+ 1041 5
+ 1042 1
+ 1041 8
= 1043 1044
all 1045
spec 23 1018 266
spec 1046 119 1047
spec 1040 17 1048
subst 1026 1027 1019 1037 1049
= 908 1
+ 119 1018
spec 1032 1018 1033
= 908 248
spec 962 5 963
refl 134
law 1056
subst 1054 122 1018 1055 1057
subst 1051 1052 1021 1053 1058
subst 1013 134 1021 1059 1015
subst 910 1022 1019 1050 1060
subst 1020 907 1019 1061 1015
+ 120 1018
+ 105 121
+ 1064 1023
= 1065 1
+ 17 1021
+ 105 1029
+ 1023 281
= 1068 1069
spec 932 1018 933
spec 1070 119 1071
+ 17 1052
+ 121 1023
+ 105 1074
= 1075 281
refl 1073
law 1077
subst 1076 1052 1021 1053 1078
+ 1064 1
+ 105 248
= 1080 1081
spec 953 119 954
spec 1082 1018 1083
subst 1066 1073 1067 1079 1084
subst 1066 1067 1019 1072 1085
+ 1064 898
= 1087 1080
refl 123
law 1089
subst 1088 122 1018 1055 1090
+ 1 898
= 899 1092
refl 171
law 1094
subst 1093 170 120 1034 1095
subst 906 123 1063 1091 1096
subst 906 1063 1019 1086 1097
subst 906 1019 907 1062 1098
subst 906 907 173 1017 1099
mp 174 905 1100
intro 1101
mp 903 904 1102
intro 1103
mp 897 266 1104
intro 1105
gen 1106
mp 138 266 1107
intro 1108
dne 1109
mp 889 266 1110
intro 1111
gen 1112
mp 141 266 1113
intro 1114
dne 1115
intro 1116
gen 1117
gen 1118
gen 1119
gen 1120
mp 185 881 1121
intro 1122
+ 105 213
= 212 1124
imp 1125 70
all 1126
imp 1127 70
imp 1128 70
all 1129
imp 1130 70
+ 119 257
= 379 1132
imp 1133 70
all 1134
imp 1135 70
imp 1136 70
all 1137
imp 1138 70
= 749 1132
imp 1140 70
all 1141
imp 1142 70
imp 1143 70
all 1144
= 388 548
imp 1146 70
all 1147
imp 1148 70
imp 1149 70
all 1150
imp 1151 70
+ 210 413
= 412 1153
imp 1154 70
all 1155
imp 1156 70
imp 1157 70
all 1158
imp 1159 70
* 267 170
+ 254 1161
= 1162 548
imp 1163 70
all 1164
imp 1165 70
spec 1158 724 266
* 254 724
+ 210 1168
* 254 25
+ 119 1170
= 1169 1171
spec 1164 25 266
= 1162 1
* 254 105
+ 210 1175
+ 1176 255
* 267 119
+ 254 1178
* 267 17
+ 1179 1180
= 1181 1
* 254 17
+ 121 1183
+ 1184 255
* 267 105
+ 210 1186
+ 1187 1180
= 1188 1
+ 749 1183
+ 210 1180
+ 1191 1186
= 1192 1
+ 1132 1183
+ 625 1186
= 1195 1
* 1 254
+ 990 119
+ 1197 1198
* 267 724
+ 121 1200
= 1 1201
= 1201 1
+ 1197 990
+ 119 1204
* 5 267
* 105 267
+ 1206 1207
+ 121 1208
= 1209 1
+ 119 990
+ 1197 1211
+ 121 1207
+ 1206 1213
+ 1206 1
= 1214 1215
spec 1032 990 1033
refl 1212
law 1218
subst 1216 1211 1198 1217 1219
+ 121 1215
+ 1206 248
= 1221 1222
+ 210 8
+ 5 303
= 1224 1225
all 1226
spec 34 119 266
spec 1227 1197 1228
spec 1223 990 1229
subst 1210 1212 1199 1220 1230
= 1201 248
= 1200 1
* 254 42
+ 5 105
* 267 1235
= 1236 1
+ 257 1183
+ 268 1186
= 1239 1
+ 1197 1183
+ 1206 1186
= 1242 1215
* 1 267
= 270 1244
spec 59 254 266
spec 1245 17 1246
refl 1241
law 1248
subst 1243 1183 990 1247 1249
+ 1 1186
= 1239 1251
spec 1245 1 1246
refl 1238
law 1254
subst 1252 257 1197 1253 1255
subst 1240 1241 1204 1250 1256
* 267 8
+ 268 270
= 1258 1259
* 410 8
+ 411 413
= 1261 1262
all 1263
spec 67 254 266
spec 1264 1 1265
spec 1260 17 1266
subst 1237 1238 1204 1257 1267
= 1200 270
= 281 1000
spec 15 17 266
spec 1270 1 1271
refl 1170
law 1273
subst 1269 25 42 1272 1274
subst 1233 1234 1204 1268 1275
refl 1171
law 1277
subst 1232 1170 1204 1276 1278
subst 1203 1205 1199 1231 1279
subst 1202 1171 1199 1280 1278
+ 1197 119
+ 1282 990
+ 1206 121
+ 1284 1207
= 1285 1
+ 1284 1
= 1287 1222
* 17 410
+ 1289 5
+ 1290 1
+ 1289 8
= 1291 1292
all 1293
spec 23 1197 266
spec 1294 119 1295
spec 1288 990 1296
subst 1286 1212 1199 1220 1297
+ 1282 1183
+ 1284 1186
= 1300 1287
refl 1299
law 1302
subst 1301 1183 990 1247 1303
= 1195 1251
= 625 1
+ 119 1197
spec 1032 1197 1033
= 625 248
refl 1132
law 1310
subst 1309 257 1197 1253 1311
subst 1306 1307 1282 1308 1312
refl 1194
law 1314
subst 1305 1132 1282 1313 1315
subst 1196 1299 1283 1304 1316
subst 1196 1283 1199 1298 1317
subst 1196 1199 1171 1281 1318
= 1192 1251
refl 1190
law 1321
subst 1320 749 1132 266 1322
subst 1193 1194 1171 1319 1323
* 5 254
+ 990 121
+ 1325 1326
= 1 1192
+ 1325 121
+ 1329 990
* 17 267
+ 1331 210
+ 1332 1207
= 1333 1
+ 121 990
+ 1325 1335
+ 210 1207
+ 1331 1337
+ 1331 1
= 1338 1339
+ 1 210
= 303 1341
spec 15 121 266
spec 1342 990 1343
refl 1336
law 1345
subst 1340 1335 1326 1344 1346
+ 1332 1
+ 1331 303
= 1348 1349
* 105 410
+ 1351 5
+ 1352 1
+ 1351 8
= 1353 1354
all 1355
spec 23 1325 266
spec 1356 121 1357
spec 1350 990 1358
subst 1334 1336 1327 1347 1359
+ 1329 1183
+ 1332 1186
= 1362 1348
refl 1361
law 1364
subst 1363 1183 990 1247 1365
= 1191 1
+ 121 1325
spec 1342 1325 1343
= 1191 303
spec 1245 5 1246
refl 749
law 1372
subst 1370 255 1325 1371 1373
subst 1367 1368 1329 1369 1374
subst 1320 749 1329 1375 1322
subst 1193 1361 1330 1366 1376
subst 1193 1330 1327 1360 1377
subst 1328 1190 1327 1378 1322
+ 1326 1325
+ 1207 210
+ 1381 1331
= 1382 1
+ 990 1329
+ 1207 1339
+ 1207 1
+ 1331 1386
= 1385 1387
* 119 410
+ 1389 8
+ 1389 1
+ 5 1391
= 1390 1392
all 1393
spec 34 990 266
spec 1394 1325 1395
spec 1388 121 1396
+ 990 1368
+ 210 1331
+ 1207 1399
= 1400 1386
refl 1398
law 1402
subst 1401 1368 1329 1369 1403
+ 1381 1
+ 1207 303
= 1405 1406
+ 1389 5
+ 1408 1
= 1409 1390
all 1410
spec 23 990 266
spec 1411 121 1412
spec 1407 1325 1413
subst 1383 1398 1384 1404 1414
subst 1383 1384 1327 1397 1415
+ 1326 255
+ 1381 1180
= 1418 1405
refl 1417
law 1420
subst 1419 255 1325 1371 1421
+ 1 1180
= 1188 1423
= 1187 1
= 1187 303
refl 1184
law 1427
subst 1426 1183 990 1247 1428
subst 1425 1335 1326 1344 1429
refl 1185
law 1431
subst 1424 1184 1326 1430 1432
subst 1189 1417 1380 1422 1433
subst 1189 1380 1327 1416 1434
subst 1189 1327 1190 1379 1435
subst 1189 1190 1171 1324 1436
= 1181 1423
refl 1177
law 1439
subst 1438 1176 1184 266 1440
subst 1182 1185 1171 1437 1441
+ 1041 210
+ 1325 1443
= 1 1181
+ 1443 1325
* 119 267
+ 1447 254
+ 1448 1331
= 1449 1
+ 1325 210
+ 1041 1451
+ 1447 1339
+ 1447 1
+ 1331 1454
= 1453 1455
* 121 410
+ 1457 8
+ 1457 1
+ 5 1459
= 1458 1460
all 1461
spec 34 1041 266
spec 1462 1325 1463
spec 1456 210 1464
+ 210 1325
+ 1041 1466
+ 254 1331
+ 1447 1468
= 1469 1454
+ 254 1
+ 1 254
= 1471 1472
spec 15 210 266
spec 1473 1325 1474
refl 1467
law 1476
subst 1470 1466 1451 1475 1477
+ 1448 1
+ 1447 1471
= 1479 1480
+ 1457 5
+ 1482 1
= 1483 1458
all 1484
spec 23 1041 266
spec 1485 210 1486
spec 1481 1325 1487
subst 1450 1467 1452 1478 1488
subst 1450 1452 1444 1465 1489
+ 1443 255
+ 1448 1180
= 1492 1479
refl 1491
law 1494
subst 1493 255 1325 1371 1495
= 1179 1
+ 210 1041
spec 1473 1041 1474
= 1179 1471
spec 1245 105 1246
refl 1176
law 1502
subst 1500 1175 1041 1501 1503
subst 1497 1498 1443 1499 1504
subst 1438 1176 1443 1505 1440
subst 1182 1491 1446 1496 1506
subst 1182 1446 1444 1490 1507
subst 1445 1177 1444 1508 1440
+ 1325 1041
+ 210 1510
+ 1331 1447
+ 254 1512
= 1513 1
+ 1325 1498
+ 254 1447
+ 1331 1516
= 1517 1339
refl 1515
law 1519
subst 1518 1498 1443 1499 1520
+ 254 1339
+ 1331 1471
= 1522 1523
+ 267 8
+ 267 1
+ 5 1526
= 1525 1527
all 1528
spec 34 210 266
spec 1529 1325 1530
spec 1524 1041 1531
subst 1514 1515 1444 1521 1532
= 1162 1471
= 1161 1
* 254 1235
* 267 120
= 1537 1
+ 255 1175
+ 1180 1178
= 1540 1
+ 1325 1175
+ 1331 1178
= 1543 1339
refl 1542
law 1545
subst 1544 1175 1041 1501 1546
+ 1 1178
= 1540 1548
refl 1539
law 1550
subst 1549 255 1325 1371 1551
subst 1541 1542 1510 1547 1552
* 267 25
+ 1180 270
= 1554 1555
spec 1264 5 1265
spec 1556 105 1557
subst 1538 1539 1510 1553 1558
= 1161 270
spec 942 5 943
refl 1168
law 1562
subst 1560 724 1235 1561 1563
subst 1535 1536 1510 1559 1564
refl 1169
law 1566
subst 1534 1168 1510 1565 1567
subst 1174 1511 1444 1533 1568
subst 1174 1444 1177 1509 1569
subst 1174 1177 1171 1442 1570
mp 1172 1173 1571
intro 1572
mp 1166 1167 1573
intro 1574
mp 1160 266 1575
intro 1576
gen 1577
mp 1142 266 1578
intro 1579
dne 1580
mp 1152 266 1581
intro 1582
gen 1583
mp 1145 266 1584
intro 1585
dne 1586
mp 1139 266 1587
intro 1588
gen 1589
mp 138 266 1590
intro 1591
dne 1592
mp 1131 266 1593
intro 1594
gen 1595
mp 141 266 1596
intro 1597
dne 1598
intro 1599
intro 1600
gen 1601
gen 1602
gen 1603
gen 1604
mp 169 1123 1605
intro 1606
+ 121 257
= 379 1608
imp 1609 70
all 1610
imp 1611 70
imp 1612 70
all 1613
imp 1614 70
= 908 214
imp 1616 70
all 1617
imp 1618 70
spec 1613 5 266
spec 1617 1 266
+ 17 134
+ 17 135
= 1622 1623
+ 1 908
+ 1 740
= 1625 1626
= 908 740
imp 1627 1628
+ 1 1176
= 1630 13
= 1176 5
imp 1631 1632
all 1633
spec 46 134 266
spec 1634 135 1635
spec 1629 17 1636
+ 105 908
= 1638 1
= 1087 1
= 959 1
+ 105 740
= 1 1642
= 1642 1
= 1642 281
refl 1623
law 1646
subst 1645 135 923 1007 1647
subst 1644 924 915 935 1648
subst 1643 1623 915 1649 1647
subst 1641 918 915 958 967
subst 1641 915 1623 1650 1651
subst 1640 126 1623 1652 266
= 1 1087
subst 1640 1063 1019 1086 1091
subst 1654 123 1019 1655 1090
= 1638 281
refl 1622
law 1658
subst 1657 134 1021 1059 1659
subst 1639 1067 1019 1072 1660
subst 1639 1019 123 1656 1661
subst 1639 123 1623 1653 1662
mp 1624 1637 1663
mp 136 1621 1664
intro 1665
mp 1619 1620 1666
intro 1667
mp 1615 266 1668
intro 1669
gen 1670
mp 129 266 1671
intro 1672
dne 1673
mp 221 266 1674
intro 1675
gen 1676
mp 132 266 1677
intro 1678
dne 1679
intro 1680
gen 1681
gen 1682
gen 1683
gen 1684
mp 147 1607 1685
intro 1686
* 17 0
+ 5 1688
+ 5 63
= 1689 1690
imp 1691 70
all 1692
imp 1693 70
spec 114 0 266
* 5 0
+ 1 1696
= 1697 1697
spec 1692 0 266
refl 1697
law 1700
mp 1698 1699 1701
intro 1702
mp 1694 1695 1703
intro 1704
gen 1705
gen 1706
mp 118 1687 1707
intro 1708
= 80 5
imp 1710 70
all 1711
imp 1712 70
imp 1713 70
= 8 79
imp 1715 70
all 1716
imp 1717 70
imp 1714 1718
all 1719
imp 103 1720
all 1721
imp 73 70
= 8 0
imp 1724 70
all 1725
imp 1726 70
imp 1723 1727
all 1728
ind 103
spec 73 1 266
mp 73 266 1731
intro 1732
dne 1733
intro 1734
gen 1735
mp 1729 1730 1736
spec 95 1 266
mp 89 1738 266
s 105
= 25 1740
imp 1741 70
all 1742
imp 1743 70
s 119
= 8 1745
imp 1746 70
all 1747
imp 1748 70
= 1 17
refl 5
law 1751
subst 1750 5 90 266 1752
= 8 105
imp 1754 70
all 1755
imp 1756 70
spec 86 1 266
spec 85 17 1758
= 281 5
imp 1760 70
all 1761
imp 1762 70
imp 1763 70
= 290 5
imp 1765 70
all 1766
imp 1767 70
imp 1768 70
= 8 119
imp 1770 70
all 1771
imp 1772 70
imp 1769 1773
spec 1774 1 266
+ 1740 1
= 1776 17
imp 1777 70
all 1778
imp 1779 70
+ 1745 1
= 1781 5
imp 1782 70
all 1783
imp 1784 70
= 1781 6
imp 1786 70
all 1787
imp 1788 70
imp 1768 1789
spec 86 17 266
spec 1790 1 1791
mp 1763 1792 266
subst 1785 90 5 1753 1793
mp 1780 266 1794
intro 1795
mp 1764 1775 1796
mp 1757 1759 1797
subst 1749 90 5 1753 1798
mp 1744 266 1799
intro 1800
gen 1801
mp 93 1739 1802
intro 1803
dne 1804
mp 1718 266 1805
intro 1806
= 8 1740
imp 1808 70
all 1809
imp 1810 70
subst 280 1 0 266 332
spec 73 6 266
subst 1811 0 1 1812 1813
mp 1718 266 1814
intro 1815
mp 89 1807 1816
intro 1817
dne 1818
intro 1819
gen 1820
intro 1821
gen 1822
mp 1722 1737 1823
mp 104 1709 1824
intro 1825
= 90 0
imp 1827 70
= 6 90
imp 1829 70
all 1830
imp 1831 70
imp 1828 1832
imp 95 1833
all 1834
= 0 0
imp 1836 70
= 0 90
imp 1838 70
all 1839
imp 1840 70
imp 1837 1841
ind 95
refl 0
law 1844
mp 1836 266 1845
intro 1846
dne 1847
intro 1848
mp 1842 1843 1849
= 90 90
spec 1830 1 266
refl 90
law 1853
mp 1851 1852 1854
intro 1855
intro 1856
intro 1857
gen 1858
mp 1835 1850 1859
mp 96 1826 1860
intro 1861
= 1776 79
imp 1863 70
all 1864
imp 1865 70
spec 1864 1 266
+ 1740 5
= 1868 90
= 1 724
refl 25
law 1871
subst 1870 25 5 266 1872
subst 1750 5 25 1873 1752
= 1868 1
s 0
+ 1876 42
s 25
s 724
= 1 1879
= 1879 1
+ 42 1876
+ 1235 1876
= 1883 1
+ 1876 17
+ 1 1885
+ 1876 1
+ 5 1887
+ 1876 8
= 1888 1889
spec 34 1 266
spec 33 1876 1891
spec 1890 17 1892
+ 17 1876
+ 1 1894
+ 105 1876
+ 5 1896
= 1897 8
spec 1270 1876 1271
refl 1895
law 1900
subst 1898 1894 1885 1899 1901
+ 1235 1
+ 5 281
= 1903 1904
spec 23 1 266
spec 22 17 1906
spec 1905 1876 1907
subst 1884 1895 1886 1902 1908
subst 1884 1886 1877 1893 1909
s 42
= 1 1883
+ 42 0
s 1913
+ 1235 0
s 1915
= 1916 90
add0 42
law 1918
refl 1914
law 1920
subst 1917 1913 42 1919 1921
addS 42 0
law 1923
subst 1884 1914 1911 1922 1924
refl 1882
law 1926
subst 1912 1882 1911 1925 1927
= 1879 90
refl 1878
law 1930
subst 1929 25 42 1272 1931
subst 1881 1911 1882 1928 1932
subst 1881 1882 1877 1910 1933
subst 1880 1878 1877 1934 1931
+ 1885 1
+ 1876 105
+ 1937 5
= 1938 1
+ 1876 25
+ 1876 724
= 1941 1887
refl 1940
law 1943
subst 1942 25 42 1272 1944
+ 1937 1
+ 1876 281
= 1946 1947
+ 1876 5
+ 1949 1
= 1950 1889
all 1951
spec 23 1876 266
spec 1952 17 1953
spec 1948 1 1954
subst 1939 1940 1877 1945 1955
= 1868 13
= 1740 1
= 1 1896
= 1896 1
+ 17 0
s 1961
+ 105 0
s 1963
= 1964 90
add0 17
law 1966
refl 1962
law 1968
subst 1965 1961 17 1967 1969
addS 17 0
law 1971
subst 1960 1962 79 1970 1972
refl 1894
law 1974
subst 1959 1894 79 1973 1975
subst 1958 1894 1885 1899 1976
refl 80
law 1978
subst 1957 79 1885 1977 1979
subst 1875 1936 1877 1956 1980
subst 1875 1877 1878 1935 1981
subst 1869 25 5 1874 1982
mp 81 1867 1983
intro 1984
mp 1866 266 1985
intro 1986
gen 1987
mp 77 266 1988
intro 1989
dne 1990
intro 1991
gen 1992
gen 1993
mp 87 1862 1994
intro 1995
spec 71 1 266
spec 3 1 266
mp 3 1997 1998
intro 1999
gen 2000
mp 74 1996 2001
intro 2002
+ 5 90
* 17 2004
* 17 90
+ 62 2006
= 2005 2007
imp 65 2008
all 2009
+ 1 0
* 5 2011
+ 52 1696
= 2012 2013
ind 65
+ 5 0
* 17 2016
= 2017 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2021 2022
= 1 1688
mul0 5
law 2025
refl 1696
law 2027
subst 2024 1696 0 2026 2028
refl 2020
law 2030
subst 2023 0 1696 2029 2031
= 1 2021
add0 52
law 2034
subst 2033 2020 52 2035 2031
subst 2019 2020 2013 2032 2036
= 2017 63
add0 1
law 2039
refl 2012
law 2041
subst 2038 2011 1 2040 2042
subst 2018 52 2013 2037 2043
mp 2014 2015 2044
+ 17 6
* 105 2046
= 2047 1
* 17 9
s 18
* 105 2050
= 2051 1
+ 61 17
* 105 18
+ 2054 105
= 2055 1
+ 64 17
* 105 17
+ 2058 106
+ 2059 105
= 2060 1
+ 63 17
+ 62 2062
+ 106 105
+ 2058 2064
+ 2058 1
= 2065 2066
* 105 6
= 1 2068
mulS 17 1
law 2070
refl 2006
law 2072
subst 2069 2006 2062 2071 2073
refl 2063
law 2075
subst 2067 2062 2006 2074 2076
+ 2059 1
+ 106 1
+ 2058 2079
= 2078 2080
* 119 105
+ 2082 5
+ 2083 1
+ 2082 8
= 2084 2085
all 2086
spec 23 62 266
spec 2087 63 2088
spec 2081 17 2089
subst 2061 2063 2007 2077 2090
= 2055 1000
refl 2053
law 2093
subst 2092 61 64 266 2094
subst 2056 2057 2007 2091 2095
mulS 17 8
law 2097
subst 2052 2053 2007 2096 2098
= 2047 108
addS 5 1
law 2101
refl 2005
law 2103
subst 2100 2004 9 2102 2104
subst 2048 2049 2007 2099 2105
intro 2106
gen 2107
mp 2010 2045 2108
gen 2109
gen 2110
mp 68 2003 2111
intro 2112
* 5 90
* 90 5
= 2114 2115
imp 58 2116
all 2117
* 1 0
= 2119 48
ind 58
= 1696 1
* 0 5
= 1 2123
spec 49 1 266
refl 48
law 2126
subst 2124 48 0 2125 2127
mul0 1
law 2129
subst 2122 0 48 2128 2130
mp 2120 2121 2131
* 17 6
= 2133 1
+ 52 5
+ 62 17
= 2136 1
+ 57 5
* 6 17
= 1 2139
spec 55 1 266
spec 54 5 2141
refl 2115
law 2143
subst 2140 2115 2138 2142 2144
= 2136 42
refl 2135
law 2147
subst 2146 52 57 266 2148
subst 2137 2138 2115 2145 2149
mulS 5 1
law 2151
subst 2134 2135 2115 2150 2152
intro 2153
gen 2154
mp 2118 2132 2155
gen 2156
mp 60 2113 2157
intro 2158
* 6 90
+ 2114 90
= 2160 2161
imp 54 2162
all 2163
* 90 0
+ 2119 0
= 2165 2166
ind 54
* 6 0
= 2169 1
= 0 1
+ 1696 0
= 1 2172
add0 2119
law 2174
refl 2166
law 2176
subst 2173 2166 2119 2175 2177
= 1 1696
refl 2119
law 2180
subst 2179 2119 0 2130 2181
subst 2171 2119 2166 2178 2182
mul0 90
law 2184
subst 2170 0 2166 2183 2185
mp 2167 2168 2186
* 79 6
= 2188 1
+ 51 6
* 79 5
+ 2191 79
= 2192 1
+ 53 6
+ 62 5
+ 2195 79
= 2196 1
+ 53 5
s 2198
+ 2195 17
s 2200
= 2201 1
+ 2135 1
s 2203
+ 2136 5
s 2205
= 2206 1
+ 2135 90
+ 2136 6
+ 1 6
= 2209 2210
= 1 2133
refl 2114
law 2213
subst 2212 2114 2135 2152 2214
refl 2208
law 2216
subst 2211 2135 2114 2215 2217
= 1 2209
addS 2135 1
law 2220
subst 2219 2208 2204 2221 2217
subst 2207 2208 2161 2218 2222
= 2201 90
+ 2195 1
+ 2022 5
= 2225 2226
+ 2058 5
+ 2228 1
+ 2066 5
= 2229 2230
all 2231
spec 29 52 266
spec 2232 1 2233
spec 2227 5 2234
refl 2199
law 2236
subst 2224 2198 2203 2235 2237
subst 2202 2204 2161 2223 2238
addS 53 5
law 2240
subst 2197 2199 2161 2239 2241
+ 1 79
= 2192 2243
refl 2190
law 2245
subst 2244 51 53 266 2246
subst 2193 2194 2161 2242 2247
mulS 6 1
law 2249
subst 2189 2190 2161 2248 2250
intro 2251
gen 2252
mp 2164 2187 2253
gen 2254
mp 56 2159 2255
intro 2256
* 0 90
= 2258 0
imp 49 2259
all 2260
* 0 0
= 2262 0
ind 49
mul0 0
law 2265
mp 2263 2264 2266
* 0 6
= 2268 1
+ 48 0
+ 2123 0
= 2271 1
add0 48
law 2273
subst 2272 48 0 266 2274
mulS 0 1
law 2276
subst 2269 2270 0 2275 2277
intro 2278
gen 2279
mp 2261 2267 2280
mp 50 2257 2281
intro 2282
= 281 25
= 105 17
imp 2284 2285
= 290 8
= 119 5
imp 2287 2288
all 2289
spec 40 17 266
spec 2290 5 2291
spec 2286 1 2292
= 724 1
= 1235 1
spec 15 1 266
spec 14 5 2296
subst 2295 13 8 2297 266
subst 2294 42 8 2298 1272
mp 36 2293 2299
intro 2300
gen 2301
gen 2302
gen 2303
mp 47 2283 2304
intro 2305
+ 17 90
= 2307 2004
imp 2308 37
imp 38 2309
all 2310
= 2016 2011
= 5 1
imp 2312 2313
ind 38
= 1961 1
subst 2316 2011 1 2040 266
= 1 1961
add0 5
law 2319
refl 2016
law 2321
subst 2318 2016 5 2320 2322
subst 279 2016 1 2317 2323
intro 2324
mp 2314 2315 2325
= 1878 9
inj 25 8
law 2328
+ 105 6
= 2330 1
subst 2331 2004 9 2102 266
= 1 2330
addS 17 1
law 2334
refl 2307
law 2336
subst 2333 2307 1878 2335 2337
subst 1881 2307 9 2332 2338
mp 2327 2329 2339
mp 36 266 2340
intro 2341
intro 2342
gen 2343
mp 2311 2326 2344
gen 2345
gen 2346
mp 41 2306 2347
intro 2348
+ 105 18
= 2350 1
+ 172 5
= 2352 1
+ 5 17
+ 2354 1
+ 124 1
+ 17 281
= 2356 2357
+ 724 1
+ 105 8
= 2359 2360
all 2361
spec 23 5 266
spec 2362 17 2363
spec 2358 1 2364
= 2352 13
spec 1270 5 1271
refl 19
law 2368
subst 2366 18 2354 2367 2369
subst 2353 2355 31 2365 2370
= 1 2352
+ 172 1
+ 105 25
= 2373 2374
spec 953 5 954
spec 2375 1 2376
subst 2372 19 20 2377 2369
subst 2351 19 31 2371 2378
gen 2379
gen 2380
gen 2381
mp 35 2349 2382
intro 2383
+ 17 13
+ 724 17
= 1 2386
spec 953 1 954
spec 2361 5 2388
refl 26
law 2390
subst 2387 26 2385 2389 2391
= 2350 281
= 25 42
spec 15 5 266
spec 2394 1 2395
refl 20
law 2397
subst 2393 8 13 2396 2398
subst 2351 2385 26 2392 2399
subst 2353 20 26 2400 2377
gen 2401
gen 2402
gen 2403
mp 30 2384 2404
intro 2405
+ 18 90
+ 17 2004
= 2407 2408
imp 21 2409
all 2410
+ 8 0
+ 5 2011
= 2412 2413
ind 21
+ 18 0
= 2416 1
= 18 25
= 1 2016
refl 2011
law 2420
subst 2419 2011 1 2040 2421
refl 8
law 2423
subst 2418 1 2011 2422 2424
add0 8
law 2426
subst 2417 8 2413 2425 2427
mp 2414 2415 2428
+ 172 6
= 2430 1
s 19
s 2352
= 2433 1
s 20
s 2350
= 2436 1
+ 17 9
+ 105 2050
= 2439 281
= 1 2046
refl 2004
law 2442
subst 2441 2004 9 2102 2443
refl 2438
law 2445
subst 2440 9 2004 2444 2446
= 1 2439
addS 17 8
law 2449
subst 2448 2438 2435 2450 2446
subst 2437 2438 2408 2447 2451
= 2433 90
refl 2432
law 2454
subst 2453 19 20 266 2455
subst 2434 2435 2408 2452 2456
addS 18 1
law 2458
subst 2431 2432 2408 2457 2459
intro 2460
gen 2461
mp 2411 2429 2462
gen 2463
gen 2464
mp 24 2406 2465
intro 2466
+ 90 5
= 2004 2468
imp 14 2469
all 2470
= 2011 2
ind 14
= 2016 1
+ 0 5
= 1 2475
refl 2
law 2477
subst 2476 2 1 1998 2478
subst 2474 1 2 2479 2040
mp 2472 2473 2480
= 2046 1
= 2050 1
s 13
+ 6 17
= 1 2485
spec 11 1 266
spec 10 5 2487
refl 2468
law 2489
subst 2486 2468 2484 2488 2490
= 2050 90
refl 9
law 2493
subst 2492 8 13 266 2494
subst 2483 2484 2468 2491 2495
subst 2482 9 2468 2496 2102
intro 2497
gen 2498
mp 2471 2481 2499
gen 2500
mp 16 2467 2501
intro 2502
+ 6 90
s 2004
= 2504 2505
imp 10 2506
all 2507
+ 90 0
s 2011
= 2509 2510
ind 10
+ 6 0
= 2513 1
subst 1829 1 2011 2422 1854
add0 90
law 2516
subst 2514 90 2510 2515 2517
mp 2511 2512 2518
+ 79 6
= 2520 1
s 7
+ 79 5
s 2523
= 2524 1
s 9
s 2050
= 2527 90
refl 2526
law 2529
subst 2528 9 2004 2444 2530
= 2524 90
refl 2522
law 2533
subst 2532 7 9 266 2534
subst 2525 2526 2505 2531 2535
addS 6 1
law 2537
subst 2521 2522 2505 2536 2538
intro 2539
gen 2540
mp 2508 2519 2541
gen 2542
mp 12 2503 2543
intro 2544
+ 0 90
= 2546 90
imp 3 2547
all 2548
+ 0 0
= 2550 0
ind 3
add0 0
law 2553
mp 2551 2552 2554
+ 0 6
= 2556 1
s 2
s 2475
= 2559 90
refl 2558
law 2561
subst 2560 2 1 266 2562
addS 0 1
law 2564
subst 2557 2558 90 2563 2565
intro 2566
gen 2567
mp 2549 2555 2568
mp 4 2545 2569"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 18
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 18 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((n1 + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n3) → False)) → False) → ((n1 + n5) = n3)) → ((((∀ n6 : Nat, (((n3 + n6) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n0 * n6)) = (n5 + (n0 * n7))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n2)) → (∃ n4 : Nat, ((n1 + n4) = n3))) ∧ ((∃ n4 : Nat, ((n1 + n4) = n3)) → (∃ n4 : Nat, ((n1 + n4) = n2)))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n1 + n6) = n2)) → ((n1 + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n4 = 0))) → ((((∃ n6 : Nat, ((n1 + n6) = n3)) → ((n1 + n5) = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = n1)) → (n5 = 0))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n0 * n6)) = (n5 + (n0 * n7))))))))))))))) :=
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
