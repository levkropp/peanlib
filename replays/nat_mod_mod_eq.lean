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
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
* 22 0
+ 4 34
v n4
* 22 3
+ 36 37
= 35 38
imp 39 10
all 40
imp 41 10
imp 42 10
all 43
imp 44 10
imp 33 45
all 46
all 47
all 48"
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
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 190 6
imp 197 76
all 198
imp 199 76
all 200
s 94
= 7 202
imp 203 76
all 204
imp 205 76
* 202 1
+ 207 5
= 208 17
imp 209 76
all 210
imp 211 76
imp 212 76
imp 206 213
imp 214 76
imp 215 76
all 216
imp 217 76
all 218
all 219
= 7 94
imp 221 76
all 222
imp 223 76
+ 62 1
= 225 94
imp 226 76
imp 224 227
imp 228 76
imp 229 76
all 230
imp 231 76
imp 232 76
all 233
imp 234 76
imp 194 235
all 236
all 237
= 17 0
= 5 0
imp 239 240
= 190 94
imp 242 76
all 243
imp 244 76
= 7 109
imp 246 76
all 247
imp 248 76
* 94 17
+ 250 1
= 251 109
imp 252 76
imp 249 253
imp 254 76
imp 255 76
all 256
imp 257 76
imp 245 258
imp 259 76
imp 241 260
imp 261 76
imp 229 262
all 263
all 264
all 265
all 266
imp 240 164
= 190 17
imp 269 76
all 270
imp 271 76
imp 272 232
imp 273 76
imp 268 274
imp 275 76
imp 276 76
all 277
imp 278 76
all 279
all 280
= 7 17
imp 282 76
all 283
imp 284 76
imp 173 285
all 286
all 287
s 109
+ 289 1
v n5
s 291
= 290 292
imp 293 76
all 294
imp 295 76
* 289 5
+ 297 94
= 298 291
* 289 1
+ 300 17
= 301 291
imp 302 177
imp 299 303
imp 296 304
all 305
all 306
all 307
all 308
all 309
all 310
+ 202 1
= 312 291
imp 313 76
all 314
imp 315 76
* 109 94
+ 317 17
= 318 291
imp 319 76
imp 316 320
imp 321 76
= 7 291
imp 323 76
all 324
imp 325 76
* 109 5
+ 327 1
= 328 291
imp 329 76
imp 326 330
imp 331 76
= 94 5
= 17 1
imp 334 76
imp 333 335
imp 336 76
imp 332 337
imp 322 338
all 339
all 340
all 341
all 342
all 343
all 344
= 1 94
imp 239 346
* 94 1
+ 348 5
= 349 109
imp 350 76
all 351
imp 352 76
imp 353 76
imp 224 354
imp 355 76
imp 245 356
imp 357 76
imp 347 358
imp 359 76
imp 360 229
imp 262 361
imp 245 362
all 363
all 364
all 365
all 366
imp 360 226
imp 262 368
all 369
all 370
all 371
all 372
imp 239 164
+ 130 1
= 375 109
imp 376 76
imp 249 377
imp 378 76
imp 379 76
all 380
imp 381 76
imp 245 382
imp 383 76
imp 374 384
imp 385 76
imp 386 76
all 387
= 225 291
imp 389 76
imp 224 390
imp 391 76
imp 392 76
all 393
imp 394 76
imp 272 395
imp 396 76
imp 268 397
imp 398 76
imp 399 76
all 400
imp 401 76
hyp
spec 280 17 403
spec 402 5 404
+ 94 327
* 109 1
+ 291 407
= 406 408
imp 409 76
all 410
imp 411 76
imp 412 76
all 413
imp 414 76
+ 17 130
+ 109 348
= 416 417
imp 418 76
all 419
imp 420 76
spec 413 1 403
+ 5 63
* 17 0
+ 94 424
= 423 425
spec 419 0 403
= 416 1
+ 63 5
+ 130 17
= 430 1
* 94 0
+ 109 432
= 1 433
= 433 1
+ 94 0
add0 94
law 437
= 433 110
mul0 17
law 440
refl 425
law 442
subst 439 424 0 441 443
subst 435 436 94 438 444
subst 434 425 94 445 443
= 5 94
imp 239 447
= 142 94
imp 449 76
all 450
imp 451 76
+ 348 17
= 453 109
imp 454 76
all 455
imp 456 76
imp 457 76
imp 452 458
imp 459 76
imp 245 460
imp 461 76
imp 448 462
imp 463 76
= 94 0
imp 465 240
= 190 109
imp 467 76
all 468
imp 469 76
= 129 291
imp 471 76
imp 326 472
imp 473 76
imp 474 76
all 475
imp 476 76
imp 470 477
imp 478 76
imp 466 479
imp 480 76
= 1 109
imp 465 482
+ 407 5
= 484 291
imp 485 76
all 486
imp 487 76
imp 488 76
imp 249 489
imp 490 76
imp 470 491
imp 492 76
imp 483 493
imp 494 76
imp 495 376
imp 481 496
= 109 0
imp 498 240
= 190 291
imp 500 76
all 501
imp 502 76
v n6
= 7 504
imp 505 76
all 506
imp 507 76
* 291 17
+ 509 1
= 510 504
imp 511 76
imp 508 512
imp 513 76
imp 514 76
all 515
imp 516 76
imp 503 517
imp 518 76
imp 499 519
imp 520 76
= 1 291
imp 498 522
* 291 1
+ 524 5
= 525 504
imp 526 76
all 527
imp 528 76
imp 529 76
imp 326 530
imp 531 76
imp 503 532
imp 533 76
imp 523 534
imp 535 76
imp 536 329
imp 521 537
all 538
v n7
= 251 540
imp 541 76
imp 249 542
imp 543 76
imp 544 76
all 545
imp 546 76
imp 245 547
imp 548 76
imp 241 549
imp 550 76
= 1 504
imp 239 552
= 349 540
imp 554 76
all 555
imp 556 76
imp 557 76
imp 224 558
imp 559 76
imp 245 560
imp 561 76
imp 553 562
imp 563 76
= 225 504
imp 564 565
imp 551 566
all 567
all 568
spec 372 94 403
spec 569 17 570
spec 539 1 571
spec 497 5 572
mp 386 573 403
mp 464 574 403
subst 431 94 425 446 575
* 1 17
+ 577 5
= 1 430
= 430 42
* 1 94
= 348 581
spec 59 17 403
spec 582 1 583
refl 429
law 585
subst 580 63 577 584 586
subst 579 429 578 587 586
+ 5 577
= 25 42
spec 15 5 403
spec 590 577 591
= 416 25
refl 423
law 594
subst 593 63 577 584 595
subst 428 589 578 592 596
subst 428 578 429 588 597
subst 428 429 425 576 598
mp 426 427 599
intro 600
mp 421 422 601
intro 602
mp 415 403 603
intro 604
gen 605
mp 388 405 606
intro 607
dne 608
intro 609
gen 610
gen 611
gen 612
intro 613
imp 239 76
imp 465 239
+ 317 1
= 617 291
imp 618 76
imp 326 619
imp 620 76
imp 621 76
all 622
imp 623 76
imp 470 624
imp 625 76
imp 616 626
imp 627 76
imp 495 255
imp 628 629
imp 470 630
imp 536 332
imp 521 632
imp 503 633
all 634
imp 565 76
imp 224 636
imp 637 76
imp 564 638
imp 551 639
imp 245 640
all 641
all 642
spec 366 94 403
spec 643 17 644
spec 635 5 645
spec 631 1 646
= 0 17
imp 648 76
= 2 94
imp 650 76
all 651
imp 652 76
= 0 1
imp 654 76
imp 655 194
imp 84 656
spec 183 0 403
spec 657 17 658
spec 84 17 403
mp 653 659 660
refl 0
law 662
subst 164 0 17 403 663
mp 239 403 664
intro 665
mp 649 661 666
mp 245 647 667
mp 262 668 403
mp 360 669 403
mp 226 403 403
intro 671
intro 672
mp 228 670 673
intro 674
dne 675
mp 226 403 676
intro 677
+ 250 5
= 679 1
mp 347 403 403
intro 681
intro 682
mp 359 403 683
intro 684
dne 685
mp 239 686 403
spec 3 1 403
= 679 13
= 250 1
* 0 5
spec 49 5 403
= 250 577
refl 62
law 694
subst 693 17 0 403 695
subst 690 691 0 692 696
refl 225
law 698
subst 689 62 0 697 699
subst 680 2 1 688 700
subst 680 1 94 687 701
mp 226 403 702
intro 703
mp 615 678 704
intro 705
dne 706
intro 707
intro 708
gen 709
gen 710
gen 711
gen 712
mp 373 614 713
intro 714
mp 259 403 403
intro 716
intro 717
mp 261 403 718
intro 719
dne 720
mp 245 721 403
= 142 109
imp 723 76
all 724
imp 725 76
= 679 109
imp 727 76
imp 726 728
imp 729 76
+ 407 17
= 731 291
imp 732 76
all 733
imp 734 76
imp 735 76
imp 726 736
imp 737 76
imp 316 733
imp 739 76
* 291 109
+ 741 1
= 742 504
imp 743 76
imp 508 744
imp 745 76
= 94 1
= 5 17
imp 748 76
imp 747 749
= 142 291
imp 751 76
all 752
imp 753 76
+ 317 5
= 755 291
imp 756 76
imp 754 757
imp 758 76
= 312 504
imp 760 76
all 761
imp 762 76
+ 741 17
= 764 504
imp 765 76
imp 763 766
imp 767 76
* 291 5
+ 769 1
= 770 504
imp 771 76
imp 508 772
imp 773 76
= 109 5
imp 775 335
imp 776 76
imp 774 777
imp 768 778
= 290 540
imp 780 76
all 781
imp 782 76
* 504 291
+ 784 94
= 785 540
imp 786 76
imp 783 787
imp 788 76
= 7 540
imp 790 76
all 791
imp 792 76
* 504 5
+ 794 1
= 795 540
imp 796 76
imp 793 797
imp 798 76
= 291 5
imp 747 76
imp 800 801
imp 802 76
imp 799 803
imp 789 804
all 805
v n8
= 312 807
imp 808 76
all 809
imp 810 76
* 540 504
+ 812 17
= 813 807
imp 814 76
imp 811 815
imp 816 76
= 7 807
imp 818 76
all 819
imp 820 76
* 540 5
+ 822 1
= 823 807
imp 824 76
imp 821 825
imp 826 76
= 504 5
imp 828 335
imp 829 76
imp 827 830
imp 817 831
all 832
all 833
v n9
= 312 835
imp 836 76
all 837
imp 838 76
* 807 94
+ 840 17
= 841 835
imp 842 76
imp 839 843
imp 844 76
= 7 835
imp 846 76
all 847
imp 848 76
* 807 5
+ 850 1
= 851 835
imp 852 76
imp 849 853
imp 854 76
imp 855 337
imp 845 856
all 857
all 858
all 859
v n10
= 318 861
imp 862 76
imp 316 863
imp 864 76
= 328 861
imp 866 76
imp 326 867
imp 868 76
imp 869 337
imp 865 870
all 871
all 872
all 873
all 874
spec 344 291 403
spec 875 109 876
spec 860 94 877
spec 834 5 878
spec 806 1 879
spec 779 17 880
mp 759 881 403
mp 740 882 403
mp 748 403 403
intro 884
intro 885
mp 750 883 886
intro 887
dne 888
subst 746 5 17 889 403
intro 890
mp 316 403 403
mp 732 892 403
intro 893
mp 740 891 894
mp 322 403 895
intro 896
gen 897
mp 734 403 898
intro 899
dne 900
intro 901
mp 735 403 403
intro 903
intro 904
mp 737 403 905
intro 906
dne 907
mp 735 902 908
intro 909
mp 726 403 403
intro 911
intro 912
mp 737 403 913
intro 914
dne 915
mp 726 910 916
intro 917
= 5 109
imp 465 919
imp 470 738
imp 921 76
imp 920 922
mp 921 403 403
intro 924
intro 925
mp 923 403 926
intro 927
dne 928
mp 470 929 403
mp 738 918 930
intro 931
mp 252 403 403
intro 933
intro 934
mp 254 403 935
intro 936
dne 937
mp 252 932 938
intro 939
mp 249 403 403
intro 941
intro 942
mp 254 403 943
intro 944
dne 945
mp 249 940 946
intro 947
mp 255 948 403
mp 730 403 949
intro 950
gen 951
mp 257 722 952
intro 953
dne 954
intro 955
intro 956
intro 957
gen 958
gen 959
gen 960
gen 961
mp 367 715 962
intro 963
= 291 166
imp 965 76
all 966
spec 195 109 403
= 190 202
imp 969 76
all 970
imp 971 76
= 190 289
imp 973 76
all 974
imp 975 76
= 290 5
imp 977 76
all 978
imp 979 76
imp 980 194
imp 976 981
imp 90 194
imp 272 983
all 984
spec 107 189 403
spec 985 141 986
spec 982 109 987
imp 84 200
spec 148 0 403
spec 989 17 990
mp 653 991 660
mp 972 988 992
intro 892
intro 994
mp 321 403 995
intro 996
dne 997
mp 316 993 998
mp 503 968 999
= 109 17
imp 333 76
imp 1001 1002
imp 1003 76
= 290 6
imp 1005 76
all 1006
imp 1007 76
* 166 109
+ 1009 94
= 1010 504
imp 1011 76
imp 1008 1012
imp 1013 76
* 166 17
+ 1015 5
= 1016 504
imp 1017 76
imp 146 1018
imp 1019 76
= 95 291
imp 1021 76
all 1022
imp 1023 76
+ 291 1
= 1025 94
imp 1026 76
all 1027
imp 1028 76
+ 504 1
= 1030 5
imp 1031 76
all 1032
imp 1033 76
= 8 504
imp 1035 76
all 1036
imp 1037 76
= 291 1
imp 1038 1039
imp 1034 1040
spec 187 109 403
spec 1041 17 1042
= 312 141
imp 1044 76
all 1045
imp 1046 76
* 6 94
+ 1048 17
= 1049 540
+ 51 109
= 1051 540
= 8 109
imp 1053 76
all 1054
imp 1055 76
imp 1052 1056
imp 1050 1057
imp 1047 1058
= 290 202
imp 1060 76
all 1061
imp 1062 76
* 141 5
+ 1064 94
= 1065 807
* 141 1
+ 1067 291
= 1068 807
imp 1069 177
imp 1066 1070
imp 1063 1071
all 1072
+ 292 1
= 1074 289
imp 1075 76
all 1076
imp 1077 76
* 202 5
+ 1079 109
= 1080 835
+ 207 17
= 1082 835
imp 1083 177
imp 1081 1084
imp 1078 1085
all 1086
all 1087
= 298 861
= 301 861
imp 1090 177
imp 1089 1091
imp 296 1092
all 1093
all 1094
all 1095
v n11
= 298 1097
= 301 1097
imp 1099 177
imp 1098 1100
imp 296 1101
all 1102
all 1103
all 1104
all 1105
spec 310 504 403
spec 1106 1 1107
spec 1096 5 1108
spec 1088 94 1109
spec 1073 17 1110
spec 1059 109 1111
mp 146 1112 403
mp 1017 1113 403
mp 1011 1114 403
mp 1029 1043 1115
= 1074 141
imp 1117 76
all 1118
imp 1119 76
* 6 291
+ 1121 109
= 1122 540
+ 51 17
= 1124 540
imp 1125 1038
imp 1123 1126
imp 1120 1127
s 504
+ 1129 1
= 1130 202
imp 1131 76
all 1132
imp 1133 76
+ 1064 291
= 1135 807
+ 1067 94
= 1137 807
imp 1138 177
imp 1136 1139
imp 1134 1140
all 1141
s 540
+ 1143 1
= 1144 289
imp 1145 76
all 1146
imp 1147 76
+ 1079 504
= 1149 835
imp 1150 1084
imp 1148 1151
all 1152
all 1153
spec 1096 94 1108
spec 1154 5 1155
spec 1142 109 1156
spec 1128 17 1157
mp 1008 1158 403
mp 1011 1159 403
mp 1017 1160 403
mp 1024 1116 1161
mp 1001 403 1162
+ 1009 5
= 1010 1164
+ 1 109
= 1166 42
imp 1167 1001
+ 1 291
= 1169 13
imp 1170 800
all 1171
spec 46 94 403
spec 1172 5 1173
spec 1168 1009 1174
= 1122 1
= 540 1
= 1049 1124
refl 109
law 1179
subst 522 109 17 1162 1180
refl 1016
law 1182
subst 1178 17 109 1181 1183
= 1 1049
subst 1185 1016 504 403 1183
subst 1177 1016 1164 1184 1186
subst 1176 504 1164 1187 403
mp 1165 1175 1188
mp 333 1163 1189
intro 1190
intro 1191
mp 1017 403 403
intro 1193
intro 1194
mp 1019 403 1195
intro 1196
dne 1197
mp 1017 1192 1198
intro 1199
mp 146 403 403
intro 1201
intro 1202
mp 1019 403 1203
intro 1204
dne 1205
mp 146 1200 1206
intro 1207
= 312 5
imp 1209 76
all 1210
imp 1211 76
+ 581 17
= 1213 540
imp 1214 76
imp 1212 1215
imp 1216 76
subst 1217 291 166 403 403
mp 1020 1208 1218
intro 1219
mp 1011 403 403
intro 1221
intro 1222
mp 1013 403 1223
intro 1224
dne 1225
mp 1011 1220 1226
intro 1227
mp 1008 403 403
intro 1229
intro 1230
mp 1013 403 1231
intro 1232
dne 1233
mp 1008 1228 1234
intro 1235
= 1074 5
imp 1237 76
all 1238
imp 1239 76
* 1 291
+ 1241 109
= 1242 540
imp 1243 76
imp 1240 1244
imp 1245 76
subst 1246 291 166 403 403
mp 1014 1236 1247
mp 1004 403 1248
intro 1249
gen 1250
mp 967 1000 1251
intro 1252
dne 1253
intro 1254
intro 1255
gen 1256
gen 1257
gen 1258
gen 1259
gen 1260
gen 1261
mp 345 964 1262
intro 1263
* 292 17
+ 1265 109
s 1266
+ 1267 1
= 1268 1266
imp 1269 76
all 1270
imp 1271 76
spec 154 298 403
* 292 5
+ 1274 94
+ 1275 1
= 1276 1266
imp 1277 76
all 1278
imp 1279 76
= 1268 1275
imp 1281 76
all 1282
imp 1283 76
* 1129 94
+ 1285 291
s 1286
+ 1287 1
* 1129 17
+ 1289 109
= 1288 1290
imp 1291 76
all 1292
imp 1293 76
+ 1290 1
= 1295 5
imp 1296 76
all 1297
imp 1298 76
= 1288 5
imp 1300 76
all 1301
imp 1302 76
imp 1299 1303
imp 1294 1304
* 1143 109
+ 1306 504
s 1307
+ 1308 1
= 1309 17
imp 1310 76
all 1311
imp 1312 76
= 1309 5
imp 1314 76
all 1315
imp 1316 76
imp 90 1317
imp 1313 1318
all 1319
s 298
spec 107 1321 403
spec 1320 301 1322
spec 1305 298 1323
+ 1265 292
+ 1325 1
= 1326 1275
imp 1327 76
all 1328
imp 1329 76
= 1268 1325
imp 1331 76
all 1332
imp 1333 76
+ 1285 1129
= 1288 1335
imp 1336 76
all 1337
imp 1338 76
+ 1335 1
= 1340 5
imp 1341 76
all 1342
imp 1343 76
imp 1344 1303
imp 1339 1345
+ 297 289
spec 1320 1347 1322
spec 1346 301 1348
+ 1265 289
+ 1350 1
= 1351 1325
imp 1352 76
all 1353
imp 1354 76
= 1268 1350
imp 1356 76
all 1357
imp 1358 76
+ 1285 292
= 1288 1360
imp 1361 76
all 1362
imp 1363 76
+ 1360 1
= 1365 5
imp 1366 76
all 1367
imp 1368 76
imp 1369 1303
imp 1364 1370
+ 297 202
spec 1320 1372 1322
spec 1371 1347 1373
= 1321 1372
= 1267 1
imp 1376 1303
spec 92 1321 403
spec 1377 1372 1378
= 1 1350
addS 297 94
law 1381
refl 1372
law 1383
subst 1380 1372 1321 1382 1384
mp 1375 1379 1385
mp 1359 1374 1386
+ 1265 1
= 1388 1265
imp 1389 76
all 1390
imp 1391 76
+ 1285 1
= 1393 1285
imp 1394 76
all 1395
imp 1396 76
+ 1285 5
= 1365 1398
imp 1399 76
all 1400
imp 1401 76
imp 1240 1402
imp 1397 1403
+ 1306 1
= 1405 1306
imp 1406 76
all 1407
imp 1408 76
+ 1306 17
+ 1410 1
+ 1306 5
= 1411 1412
imp 1413 76
all 1414
imp 1415 76
imp 90 1416
imp 1409 1417
all 1418
s 807
* 1420 291
+ 1421 1
= 1422 94
imp 1423 76
all 1424
imp 1425 76
+ 1421 17
+ 1427 1
= 1428 117
imp 1429 76
all 1430
imp 1431 76
imp 90 1432
imp 1426 1433
all 1434
all 1435
spec 126 297 403
spec 1436 297 1437
spec 1419 202 1438
spec 1404 289 1439
spec 79 297 403
mp 1392 1440 1441
mp 296 1442 403
mp 1355 1387 1443
mp 1334 1349 1444
+ 1274 1
= 1446 1275
imp 1447 76
all 1448
imp 1449 76
= 1326 1274
imp 1451 76
all 1452
imp 1453 76
= 1340 1289
imp 1455 76
all 1456
imp 1457 76
+ 1289 1
= 1459 5
imp 1460 76
all 1461
imp 1462 76
imp 1463 1344
imp 1458 1464
+ 1306 1143
+ 1466 1
= 1467 17
imp 1468 76
all 1469
imp 1470 76
= 1467 5
imp 1472 76
all 1473
imp 1474 76
imp 90 1475
imp 1471 1476
all 1477
spec 107 1347 403
spec 1478 300 1479
spec 1465 301 1480
* 292 141
+ 1482 1
= 1483 1274
imp 1484 76
all 1485
imp 1486 76
= 1326 1482
imp 1488 76
all 1489
imp 1490 76
* 1129 202
= 1340 1492
imp 1493 76
all 1494
imp 1495 76
+ 1492 1
= 1497 5
imp 1498 76
all 1499
imp 1500 76
imp 1501 1344
imp 1496 1502
* 289 6
spec 1478 1504 1479
spec 1503 300 1505
= 1347 1504
= 1325 1
imp 1508 1344
spec 92 1347 403
spec 1509 1504 1510
= 1 1482
mulS 289 5
law 1513
refl 1504
law 1515
subst 1512 1504 1347 1514 1516
mp 1507 1511 1517
mp 1491 1506 1518
= 1074 292
imp 1520 76
all 1521
imp 1522 76
= 1130 1129
imp 1524 76
all 1525
imp 1526 76
* 1129 5
= 1497 1528
imp 1529 76
all 1530
imp 1531 76
imp 1212 1532
imp 1527 1533
= 1144 1143
imp 1535 76
all 1536
imp 1537 76
* 1143 17
+ 1539 1
* 1143 5
= 1540 1541
imp 1542 76
all 1543
imp 1544 76
imp 90 1545
imp 1538 1546
all 1547
+ 1420 1
= 1549 94
imp 1550 76
all 1551
imp 1552 76
* 1420 17
+ 1554 1
= 1555 130
imp 1556 76
all 1557
imp 1558 76
imp 90 1559
imp 1553 1560
all 1561
all 1562
spec 139 289 403
spec 1563 289 1564
spec 1548 6 1565
spec 1534 1 1566
spec 79 289 403
mp 1523 1567 1568
mp 159 1569 403
mp 1487 1519 1570
mp 1454 1481 1571
= 301 301
spec 1448 17 403
refl 301
law 1575
mp 1573 1574 1576
intro 1577
mp 1450 1572 1578
mp 1330 1445 1579
mp 1284 1324 1580
= 301 298
= 1275 1
imp 1583 1299
spec 92 301 403
spec 1584 298 1585
= 1 1266
refl 298
law 1588
subst 1587 298 291 403 1589
subst 1583 291 298 1590 403
mp 1582 1586 1591
mp 1280 1581 1592
mp 1272 1273 1593
intro 1594
imp 177 76
spec 287 1 403
spec 286 5 1597
mp 1596 1598 403
mp 159 1595 1599
intro 1600
dne 1601
intro 1602
intro 1603
intro 1604
gen 1605
gen 1606
gen 1607
gen 1608
gen 1609
gen 1610
mp 311 1264 1611
intro 1612
= 1 5
imp 1614 76
spec 183 1 403
spec 182 5 1616
imp 103 76
= 8 94
imp 1619 76
all 1620
imp 1621 76
imp 1618 1622
spec 179 5 403
spec 1623 1 1624
mp 173 1625 403
mp 177 1617 1626
imp 334 103
spec 92 5 403
spec 1628 1 1629
refl 1
law 1631
subst 1614 1 5 403 1632
mp 86 1630 1633
mp 90 403 1634
intro 1635
mp 1615 1627 1636
intro 1637
gen 1638
gen 1639
mp 288 1613 1640
intro 1641
= 225 109
imp 1643 76
imp 224 1644
imp 1645 76
imp 1646 76
all 1647
imp 1648 76
imp 1649 76
all 1650
imp 1651 76
imp 194 1652
spec 237 5 403
spec 1653 1 1654
spec 657 1 658
spec 84 1 403
mp 84 1656 1657
subst 164 0 1 403 663
mp 164 403 1659
intro 1660
mp 655 1658 1661
mp 194 1655 1662
imp 388 76
imp 465 164
imp 332 76
all 1666
imp 1667 76
imp 470 1668
imp 1669 76
imp 1665 1670
imp 1671 76
imp 1672 76
all 1673
imp 1674 76
spec 1673 5 403
imp 255 628
imp 332 521
all 1678
imp 638 551
all 1680
all 1681
spec 266 94 403
spec 1682 17 1683
spec 1679 5 1684
spec 1677 1 1685
mp 229 1686 403
mp 262 1676 1687
intro 1688
mp 1675 403 1689
intro 1690
gen 1691
mp 231 403 1692
intro 1693
dne 1694
mp 1664 403 1695
intro 1696
gen 1697
mp 234 1663 1698
intro 1699
dne 1700
mp 279 403 1701
intro 1702
= 0 0
imp 164 1704
* 5 0
+ 1706 1
= 1707 17
imp 1708 76
imp 285 1709
imp 1710 76
imp 1711 76
all 1712
imp 1713 76
imp 194 1714
imp 1715 76
imp 1705 1716
imp 1717 76
spec 277 0 403
intro 663
mp 1705 403 1720
imp 194 655
spec 162 0 403
spec 1722 1 1723
mp 194 1724 403
subst 1614 1 0 403 1632
mp 654 1725 1726
intro 1727
dne 1728
intro 1729
mp 1715 1721 1730
intro 1731
mp 1718 1719 1732
intro 1733
mp 279 403 1734
intro 1735
mp 165 1703 1736
intro 1737
dne 1738
gen 1739
gen 1740
mp 281 1642 1741
intro 1742
spec 1722 17 1723
= 190 141
imp 1745 76
all 1746
imp 1747 76
imp 159 194
imp 1748 1749
spec 985 166 986
spec 1750 17 1751
spec 989 1 990
mp 84 1753 1657
mp 200 1752 1754
mp 224 403 403
intro 1756
intro 1757
mp 228 403 1758
intro 1759
dne 1760
mp 224 1755 1761
mp 245 1744 1762
refl 17
law 1764
subst 346 17 0 403 1765
mp 648 1763 1766
intro 1767
dne 1768
intro 1769
mp 241 403 1770
spec 256 1 403
mp 229 1772 403
intro 1773
intro 1774
mp 259 1771 1775
intro 1776
intro 1777
gen 1778
gen 1779
gen 1780
gen 1781
mp 267 1743 1782
intro 1783
spec 195 1 403
mp 194 1785 403
imp 382 76
all 1787
imp 1788 76
imp 395 76
all 1790
imp 1791 76
= 1 17
refl 5
law 1794
subst 1793 5 166 403 1795
= 7 141
imp 1797 76
all 1798
imp 1799 76
+ 1067 5
= 1801 109
imp 1802 76
all 1803
imp 1804 76
imp 1805 76
imp 1800 1806
imp 1807 76
imp 1808 76
all 1809
spec 219 1 403
spec 218 17 1811
= 7 289
imp 1813 76
all 1814
imp 1815 76
+ 1079 1
= 1817 291
imp 1818 76
imp 1816 1819
imp 1820 76
imp 1821 76
all 1822
imp 1823 76
imp 1824 76
all 1825
imp 1826 76
= 7 292
imp 1828 76
all 1829
imp 1830 76
+ 297 1
= 1832 504
imp 1833 76
imp 1831 1834
imp 1835 76
imp 1836 76
all 1837
imp 1838 76
imp 1839 76
all 1840
imp 1841 76
spec 1840 1 403
= 142 202
imp 1844 76
all 1845
imp 1846 76
imp 1847 1803
imp 1848 76
spec 1822 5 403
mp 1847 403 403
mp 1802 1851 403
intro 1852
mp 1849 1850 1853
intro 1854
mp 1824 1843 1855
intro 1856
mp 1842 403 1857
intro 1858
gen 1859
mp 1804 403 1860
intro 1861
dne 1862
intro 1863
mp 1805 403 403
intro 1865
intro 1866
mp 1807 403 1867
intro 1868
dne 1869
mp 1805 1864 1870
intro 1871
mp 1800 403 403
intro 1873
intro 1874
mp 1807 403 1875
intro 1876
dne 1877
mp 1800 1872 1878
intro 1879
mp 1808 1880 403
mp 1827 403 1881
intro 1882
gen 1883
mp 1810 1812 1884
intro 1885
dne 1886
subst 1792 166 5 1796 1887
mp 1789 403 1888
intro 1889
gen 1890
mp 169 1786 1891
intro 1892
dne 1893
intro 1894
gen 1895
gen 1896
mp 238 1784 1897
intro 1898
= 208 141
imp 1900 76
all 1901
imp 1902 76
imp 1903 76
imp 206 1904
imp 1905 76
imp 1906 76
all 1907
imp 1908 76
imp 218 1909
all 1910
= 1801 0
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
imp 1800 1916
imp 1917 76
imp 1918 76
all 1919
imp 1920 76
ind 218
+ 51 0
= 1923 0
imp 1924 76
all 1925
imp 1926 76
imp 1927 76
imp 200 1928
imp 1929 76
spec 1919 0 403
spec 200 1 403
mp 200 403 1932
* 166 0
+ 1934 0
= 1935 0
spec 1925 0 403
* 6 0
+ 1938 0
= 1939 1
mul0 166
law 1941
add0 1934
law 1943
subst 1940 1934 0 1942 1944
mp 1936 1937 1945
intro 1946
mp 1927 1933 1947
intro 1948
mp 1930 1931 1949
intro 1950
mp 1921 1922 1951
+ 300 5
= 1953 202
imp 1954 76
all 1955
imp 1956 76
imp 1957 76
imp 1816 1958
imp 1959 76
imp 1960 76
all 1961
imp 1962 76
mp 212 403 403
intro 1964
intro 1965
mp 214 403 1966
intro 1967
dne 1968
* 292 1
+ 1970 5
= 1971 289
imp 1972 76
all 1973
imp 1974 76
imp 1975 76
imp 1831 1976
imp 1977 76
imp 1978 76
all 1979
imp 1980 76
= 6 202
imp 1982 76
s 141
+ 1984 1
= 1985 289
imp 1986 76
all 1987
imp 1988 76
+ 300 141
= 1990 202
imp 1991 76
all 1992
imp 1993 76
imp 1994 76
imp 1989 1995
imp 1996 76
spec 1979 6 403
= 142 289
imp 1999 76
all 2000
imp 2001 76
= 141 1
imp 2003 76
s 202
+ 2005 1
= 2006 5
imp 2007 76
all 2008
imp 2009 76
imp 2004 2010
imp 1212 2011
spec 183 6 403
spec 2012 202 2013
mp 2002 2014 403
mp 1983 2015 403
mp 1989 403 2016
+ 207 6
= 2018 141
spec 1992 1 403
+ 297 141
= 2021 1
s 208
+ 297 17
s 2024
= 2025 166
refl 2023
law 2027
subst 2026 208 17 403 2028
addS 207 5
law 2030
subst 2022 2023 141 2029 2031
mp 2019 2020 2032
intro 2033
mp 1994 2017 2034
intro 2035
mp 1997 1998 2036
intro 2037
mp 1981 403 2038
intro 2039
+ 300 0
= 2041 202
imp 2042 76
all 2043
imp 2044 76
imp 2045 76
imp 976 2046
imp 2047 76
spec 1979 0 403
spec 200 94 403
mp 976 403 2050
* 202 166
+ 2052 0
= 2053 141
spec 2043 166 403
+ 1504 0
= 2056 1
+ 207 202
= 1347 1
+ 57 1
+ 57 141
= 2060 2061
= 1 289
= 1 141
refl 6
law 2065
subst 2064 6 202 403 2066
refl 202
law 2068
subst 2063 202 6 2067 2069
+ 51 6
refl 2071
law 2072
subst 2062 6 202 2070 2073
subst 2059 2018 141 2032 2074
mulS 202 1
law 2076
add0 2052
law 2078
subst 2057 2052 2058 2077 2079
subst 2057 2058 141 2075 2080
mp 2054 2055 2081
intro 2082
mp 2045 2051 2083
intro 2084
mp 2048 2049 2085
intro 2086
mp 1981 403 2087
intro 2088
mp 1983 2040 2089
intro 2090
dne 2091
mp 1981 403 2092
intro 2093
gen 2094
mp 211 1969 2095
intro 2096
dne 2097
intro 2098
mp 206 403 403
intro 2100
intro 2101
mp 214 403 2102
intro 2103
dne 2104
mp 206 2099 2105
mp 1963 403 2106
intro 2107
gen 2108
mp 217 403 2109
intro 2110
dne 2111
intro 2112
gen 2113
mp 1911 1952 2114
gen 2115
mp 220 1899 2116
intro 2117
gen 1754
mp 201 2118 2119
intro 2120
spec 171 1 403
mp 165 2122 1728
intro 2123
gen 2124
mp 196 2121 2125
intro 2126
= 142 17
imp 2128 76
all 2129
imp 2130 76
spec 154 5 403
= 312 17
imp 2133 76
all 2134
imp 2135 76
imp 90 1212
imp 2136 2137
= 290 17
imp 2139 76
all 2140
imp 2141 76
imp 90 980
imp 2142 2143
all 2144
spec 107 6 403
spec 2145 1 2146
spec 2138 5 2147
imp 335 1212
imp 103 2149
spec 183 5 403
spec 2150 1 2151
mp 90 2152 403
mp 160 2153 403
mp 159 2148 2154
mp 177 2155 403
mp 2131 2132 2156
intro 2157
dne 2158
intro 2159
intro 2160
gen 2161
gen 2162
mp 188 2127 2163
intro 2164
mp 165 2122 403
= 290 94
imp 2167 76
all 2168
imp 2169 76
spec 2168 1 403
+ 289 5
= 2172 1
= 1 115
refl 117
law 2175
subst 2174 117 17 403 2176
subst 346 17 117 2177 1765
= 2172 110
+ 1 94
+ 189 2180
+ 94 166
+ 109 6
= 1 2183
= 2183 1
+ 94 190
+ 189 5
+ 109 2187
= 2188 1
+ 189 95
+ 109 5
+ 189 2191
= 2192 190
= 110 1166
spec 15 94 403
spec 2194 1 2195
refl 2190
law 2197
subst 2193 95 2180 2196 2198
+ 109 190
+ 189 110
= 2200 2201
+ 291 8
+ 5 1025
= 2203 2204
all 2205
spec 34 94 403
spec 2206 189 2207
spec 2202 1 2208
subst 2189 2190 2181 2199 2209
= 2183 110
= 6 1
+ 1 189
spec 15 1 403
spec 14 189 2214
+ 5 189
= 1 2216
= 2216 1
+ 1 0
s 2219
+ 5 0
s 2221
= 2222 166
add0 1
law 2224
refl 2220
law 2226
subst 2223 2219 1 2225 2227
addS 1 0
law 2229
subst 2218 2220 166 2228 2230
refl 2213
law 2232
subst 2217 2213 166 2231 2233
subst 2212 2213 190 2215 2234
refl 2182
law 2236
subst 2211 166 190 2235 2237
subst 2185 2186 2181 2210 2238
subst 2184 2182 2181 2239 2237
+ 189 94
+ 2241 1
+ 189 109
+ 2243 5
= 2244 1
+ 2243 1
= 2246 2201
+ 2187 1
+ 189 8
= 2248 2249
all 2250
spec 23 189 403
spec 2251 94 2252
spec 2247 1 2253
subst 2245 2190 2181 2199 2254
= 2172 13
= 289 1
+ 94 189
spec 2194 189 2195
+ 109 189
= 1 2260
= 2260 1
s 436
+ 109 0
s 2264
= 2265 166
refl 2263
law 2267
subst 2266 436 94 438 2268
addS 94 0
law 2270
subst 2262 2263 202 2269 2271
refl 2258
law 2273
subst 2261 2258 202 2272 2274
subst 2257 2258 2241 2259 2275
refl 312
law 2277
subst 2256 202 2241 2276 2278
subst 2173 2242 2181 2255 2279
subst 2173 2181 2182 2240 2280
subst 2179 166 5 1796 2281
subst 2173 117 17 2178 2282
mp 2133 2171 2283
intro 2284
mp 2170 403 2285
intro 2286
gen 2287
mp 169 2166 2288
intro 2289
dne 2290
mp 2136 403 2291
intro 2292
= 94 95
= 1 436
+ 17 0
add0 17
law 2297
refl 2296
law 2299
subst 2295 2296 17 2298 2300
subst 2294 0 1 1726 2301
subst 747 25 5 403 2302
mp 37 403 2303
intro 2304
dne 2305
mp 2136 403 2306
intro 2307
mp 165 2293 2308
intro 2309
dne 2310
mp 2136 403 2311
intro 2312
gen 2313
mp 89 403 2314
intro 2315
dne 2316
intro 2317
intro 2318
gen 2319
gen 2320
mp 184 2165 2321
intro 2322
imp 159 76
= 8 141
imp 2325 76
all 2326
imp 2327 76
imp 2324 2328
all 2329
imp 179 2330
all 2331
imp 84 76
= 8 0
imp 2334 76
all 2335
imp 2336 76
imp 2333 2337
all 2338
ind 179
mp 84 403 1657
intro 2341
dne 2342
intro 2343
gen 2344
mp 2339 2340 2345
= 25 202
imp 2347 76
all 2348
imp 2349 76
= 8 289
imp 2351 76
all 2352
imp 2353 76
spec 148 1 403
spec 147 17 2355
= 110 5
imp 2357 76
all 2358
imp 2359 76
imp 2360 76
imp 2361 1056
spec 2362 1 403
imp 2360 1008
spec 148 17 403
spec 2364 1 2365
mp 103 2366 403
subst 980 166 5 1796 2367
mp 2136 403 2368
intro 2369
mp 1618 2363 2370
mp 1622 2356 2371
subst 2354 166 5 1796 2372
mp 2350 403 2373
intro 2374
gen 2375
mp 169 2166 2376
intro 2377
dne 2378
mp 2328 403 2379
intro 2380
= 8 202
imp 2382 76
all 2383
imp 2384 76
spec 84 6 403
subst 2385 0 1 1726 2386
mp 2328 403 2387
intro 2388
mp 165 2381 2389
intro 2390
dne 2391
intro 2392
gen 2393
intro 2394
gen 2395
mp 2332 2346 2396
mp 180 2323 2397
intro 2398
= 166 0
imp 2400 76
= 6 166
imp 2402 76
all 2403
imp 2404 76
imp 2401 2405
imp 171 2406
all 2407
imp 1704 76
= 0 166
imp 2410 76
all 2411
imp 2412 76
imp 2409 2413
ind 171
mp 1704 403 663
intro 2416
dne 2417
intro 2418
mp 2414 2415 2419
= 166 166
spec 2403 1 403
refl 166
law 2423
mp 2421 2422 2424
intro 2425
intro 2426
intro 2427
gen 2428
mp 2408 2420 2429
mp 172 2399 2430
intro 2431
mp 159 2148 403
spec 92 1 403
spec 91 5 2434
subst 1793 5 1 403 1795
mp 1614 2435 2436
mp 177 2433 2437
mp 2131 2132 2438
intro 2439
intro 2440
gen 2441
gen 2442
mp 163 2432 2443
intro 2444
nz 1
law 2446
+ 5 166
= 2448 2221
+ 1 6
= 2450 2219
= 6 0
imp 2451 2452
+ 1 141
= 2454 13
= 141 5
imp 2455 2456
all 2457
spec 46 166 403
spec 2458 0 2459
spec 2453 5 2460
+ 17 6
= 2462 1
+ 141 5
= 2464 1
= 1 2296
add0 5
law 2467
refl 2221
law 2469
subst 2466 2221 5 2468 2470
subst 2465 5 2221 2471 403
+ 189 13
= 1 2464
+ 189 17
+ 2475 5
= 2476 1
+ 189 18
= 2478 190
spec 590 1 591
refl 2249
law 2481
subst 2479 8 13 2480 2482
+ 2475 1
+ 189 25
= 2484 2485
spec 2251 5 2252
spec 2486 1 2487
subst 2477 2249 2473 2483 2488
= 2464 13
spec 590 189 591
+ 17 189
= 1 2492
= 2492 1
s 2296
= 2495 166
refl 2222
law 2497
subst 2496 2221 5 2468 2498
addS 5 0
law 2500
subst 2494 2222 6 2499 2501
refl 2216
law 2503
subst 2493 2216 6 2502 2504
subst 2003 2216 2187 2491 2505
refl 7
law 2507
subst 2490 6 2187 2506 2508
subst 2465 2248 2473 2489 2509
subst 2474 7 2473 2510 2508
+ 5 190
+ 17 2187
= 2513 1
+ 17 190
= 2515 2485
+ 94 8
+ 5 95
= 2517 2518
all 2519
spec 34 5 403
spec 2520 189 2521
spec 2516 1 2522
subst 2514 2249 2473 2483 2523
= 2462 25
refl 2448
law 2526
subst 2525 166 190 2235 2527
subst 2463 2512 2473 2524 2528
subst 2463 2473 7 2511 2529
subst 2463 7 2221 2472 2530
mp 2449 2461 2531
mp 2400 2447 2532
mp 76 403 2533
intro 2534
gen 2535
mp 152 403 2536
intro 2537
dne 2538
intro 2539
gen 2540
mp 155 2445 2541
intro 2542
spec 1045 1 403
+ 202 5
= 2545 166
= 1 117
refl 25
law 2548
subst 2547 25 5 403 2549
subst 1793 5 25 2550 1795
= 2545 1
+ 189 42
s 25
s 117
= 1 2555
= 2555 1
+ 42 189
+ 5 94
+ 2559 189
= 2560 1
+ 1 2475
= 2512 2249
spec 34 1 403
spec 33 189 2564
spec 2563 17 2565
+ 1 2492
+ 5 2258
= 2568 8
= 95 2180
spec 15 17 403
spec 2570 189 2571
refl 2567
law 2573
subst 2569 2492 2475 2572 2574
+ 2559 1
= 2576 2518
spec 23 1 403
spec 22 17 2578
spec 2577 189 2579
subst 2561 2567 2562 2575 2580
subst 2561 2562 2553 2566 2581
s 42
= 1 2560
+ 42 0
s 2585
+ 2559 0
s 2587
= 2588 166
add0 42
law 2590
refl 2586
law 2592
subst 2589 2585 42 2591 2593
addS 42 0
law 2595
subst 2561 2586 2583 2594 2596
refl 2558
law 2598
subst 2584 2558 2583 2597 2599
= 2555 166
spec 2570 1 2571
refl 2554
law 2603
subst 2601 25 42 2602 2604
subst 2557 2583 2558 2600 2605
subst 2557 2558 2553 2582 2606
subst 2556 2554 2553 2607 2604
+ 2241 5
= 2609 1
+ 189 117
= 2611 190
refl 2485
law 2613
subst 2612 25 42 2602 2614
= 2242 2190
spec 2251 17 2252
spec 2616 1 2617
subst 2610 2485 2553 2615 2618
= 2545 13
= 202 1
= 1 2258
= 2258 1
= 2263 166
refl 2495
law 2625
subst 2624 2296 17 2298 2626
addS 17 0
law 2628
subst 2623 2495 141 2627 2629
refl 2492
law 2631
subst 2622 2492 141 2630 2632
subst 2621 2492 2475 2572 2633
refl 142
law 2635
subst 2620 141 2475 2634 2636
subst 2552 2484 2553 2619 2637
subst 2552 2553 2554 2608 2638
subst 2546 25 5 2551 2639
mp 143 2544 2640
intro 2641
mp 1047 403 2642
intro 2643
gen 2644
mp 89 403 2645
intro 2646
dne 2647
intro 2648
gen 2649
gen 2650
mp 149 2543 2651
intro 2652
* 291 94
+ 2654 1
= 2655 128
imp 2656 76
all 2657
imp 2658 76
* 504 109
+ 2660 1
= 2661 2654
imp 2662 76
all 2663
imp 2664 76
* 5 94
+ 2666 407
+ 2654 2667
= 2668 128
spec 2663 2667 403
* 17 109
+ 2671 57
+ 2660 2672
= 2673 581
+ 291 5
+ 504 17
= 1 2676
refl 2675
law 2678
subst 2677 2675 109 403 2679
subst 522 109 2675 2680 1180
* 2676 5
+ 2671 2682
+ 2660 2683
* 2676 1
= 2684 2685
= 1 2191
refl 95
law 2688
subst 2687 95 17 403 2689
subst 346 17 95 2690 1765
= 2684 1
* 94 291
+ 2666 2693
+ 1241 2694
+ 57 2695
* 2675 95
* 2676 2191
= 1 2698
= 2698 1
+ 5 291
* 2701 2180
+ 17 504
+ 5 109
* 2703 2704
= 2705 1
+ 57 2666
+ 1241 2693
+ 2707 2708
* 5 17
+ 2710 2671
* 5 504
* 109 504
+ 2712 2713
+ 2711 2714
= 2715 1
+ 2666 2708
+ 57 2717
+ 2671 2714
+ 2710 2719
+ 2710 1
= 2720 2721
+ 2712 1
+ 2671 2723
+ 2671 1
+ 2712 2725
= 2724 2726
+ 2693 8
+ 2693 1
+ 5 2729
= 2728 2730
all 2731
spec 34 2666 403
spec 2732 1241 2733
spec 2727 2693 2734
refl 2718
law 2736
subst 2722 2717 2695 2735 2737
+ 2711 1
+ 2710 2725
= 2739 2740
* 17 94
+ 2742 5
+ 2743 1
+ 2742 8
= 2744 2745
all 2746
spec 23 57 403
spec 2747 2666 2748
spec 2741 2708 2749
subst 2716 2718 2696 2738 2750
* 5 2180
* 291 2180
+ 2752 2753
* 17 2704
* 504 2704
+ 2755 2756
= 2757 1
+ 2707 2753
+ 2711 2756
= 2760 2739
= 2756 1
+ 524 2654
+ 794 2660
= 2764 1
+ 1241 2654
+ 2712 2660
= 2767 2723
* 504 1
* 1 504
= 2769 2770
spec 59 291 403
spec 2771 94 2772
refl 2766
law 2774
subst 2768 2654 2693 2773 2775
+ 1 2660
= 2764 2777
spec 2771 1 2772
refl 2763
law 2780
subst 2778 524 1241 2779 2781
subst 2765 2766 2708 2776 2782
* 504 8
+ 794 2769
= 2784 2785
* 540 8
* 540 1
+ 822 2788
= 2787 2789
all 2790
spec 67 291 403
spec 2791 1 2792
spec 2786 94 2793
subst 2762 2763 2708 2783 2794
refl 2759
law 2796
subst 2761 2753 2708 2795 2797
+ 1 2756
= 2757 2799
= 2755 1
+ 52 2666
+ 62 2671
+ 1 2671
= 2803 2804
= 63 577
spec 59 5 403
spec 2806 1 2807
refl 2802
law 2809
subst 2805 52 57 2808 2810
* 94 8
+ 130 348
= 2812 2813
all 2814
spec 67 5 403
spec 2815 1 2816
spec 65 94 2817
subst 2801 2802 2707 2811 2818
refl 2754
law 2820
subst 2800 2752 2707 2819 2821
subst 2758 2759 2709 2798 2822
* 2703 1
+ 63 2769
= 2824 2825
* 117 1
+ 348 52
= 2827 2828
all 2829
spec 73 5 403
spec 2830 291 2831
spec 2826 2180 2832
subst 2706 2754 2709 2823 2833
subst 2706 2709 2696 2751 2834
* 2701 95
* 2703 2191
= 2837 2824
refl 2836
law 2839
subst 2838 95 2180 2196 2840
* 1 2191
= 2698 2842
+ 1 504
= 1030 2844
spec 15 291 403
spec 2845 5 2846
refl 2697
law 2848
subst 2843 2675 2701 2847 2849
subst 2700 2836 2702 2841 2850
subst 2700 2702 2696 2835 2851
subst 2699 2697 2696 2852 2849
+ 1241 2666
+ 57 2854
+ 2693 2855
+ 2712 2671
+ 2710 2857
+ 2713 2858
= 2859 1
+ 2693 2854
+ 57 2861
+ 2713 2857
+ 2710 2863
= 2864 2721
= 2863 1
+ 2693 2666
+ 1241 2867
+ 2713 2671
+ 2712 2869
= 2870 2723
+ 2713 1
+ 1 2713
= 2872 2873
spec 15 2693 403
spec 2874 2666 2875
refl 2868
law 2877
subst 2871 2867 2694 2876 2878
+ 2713 2723
+ 2712 2872
= 2880 2881
* 291 540
+ 2883 8
+ 2883 1
+ 5 2885
= 2884 2886
all 2887
spec 34 2693 403
spec 2888 1241 2889
spec 2882 2666 2890
subst 2866 2868 2695 2879 2891
refl 2862
law 2893
subst 2865 2861 2695 2892 2894
+ 2713 2721
+ 2710 2872
= 2896 2897
spec 2888 57 2889
spec 2898 2854 2899
subst 2860 2862 2696 2895 2900
* 2675 1
+ 2666 2902
+ 2693 2903
+ 2713 2683
= 2905 2872
= 2683 1
+ 57 1241
+ 2666 2908
+ 2710 2712
+ 2671 2910
= 2911 1
+ 2666 1241
+ 57 2913
+ 2671 2712
+ 2710 2915
= 2916 2721
= 2725 2804
spec 15 2666 403
spec 2918 1241 2919
refl 2914
law 2921
subst 2917 2913 2854 2920 2922
+ 2671 2721
= 2924 2740
spec 2732 57 2733
spec 2925 1241 2926
subst 2912 2914 2855 2923 2927
= 2683 2725
= 2682 1
* 2701 1
* 2703 5
= 2932 1
+ 52 524
+ 62 794
= 2935 1
+ 57 524
+ 2710 794
= 2938 2721
refl 2937
law 2940
subst 2939 524 1241 2779 2941
+ 1 794
= 2935 2943
refl 2934
law 2945
subst 2944 52 57 2808 2946
subst 2936 2937 2908 2942 2947
spec 2826 1 2832
subst 2933 2934 2908 2948 2949
= 2682 57
refl 2902
law 2952
subst 2951 2675 2701 2847 2953
subst 2930 2931 2908 2950 2954
refl 2903
law 2956
subst 2929 2902 2908 2955 2957
subst 2907 2909 2855 2928 2958
refl 2904
law 2960
subst 2906 2903 2855 2959 2961
+ 1 2683
= 2684 2963
+ 2654 2903
refl 2965
law 2966
subst 2964 2654 2693 2773 2967
subst 2692 2904 2856 2962 2968
subst 2692 2856 2696 2901 2969
subst 2692 2696 2697 2853 2970
subst 2686 95 17 2691 2971
subst 2674 2675 109 2681 2972
mp 2669 2670 2973
intro 2974
mp 2665 403 2975
intro 2976
gen 2977
mp 98 403 2978
intro 2979
dne 2980
mp 2659 403 2981
intro 2982
gen 2983
mp 113 403 2984
intro 2985
dne 2986
intro 2987
intro 2988
gen 2989
gen 2990
gen 2991
gen 2992
mp 140 2653 2993
intro 2994
+ 291 94
+ 2996 1
= 2997 115
imp 2998 76
all 2999
imp 3000 76
+ 504 109
+ 3002 1
= 3003 2996
imp 3004 76
all 3005
imp 3006 76
+ 2996 8
= 3008 115
spec 3005 8 403
+ 3002 18
= 3011 2180
+ 2676 1
= 3011 3013
= 3011 1
+ 94 291
+ 5 3016
+ 1 3017
+ 2675 95
+ 2676 2191
= 1 3020
= 3020 1
+ 2701 2180
+ 2703 2704
= 3024 1
+ 1 3016
+ 5 3026
spec 2520 1 2521
spec 32 3016 3028
+ 291 2180
+ 5 3030
+ 504 2704
+ 17 3032
= 3033 25
= 3032 1
+ 1 2996
+ 5 3002
= 3037 8
spec 2845 94 2846
refl 3036
law 3040
subst 3038 2996 3016 3039 3041
+ 504 8
+ 5 1030
= 3043 3044
+ 540 8
+ 540 1
+ 5 3047
= 3046 3048
all 3049
spec 34 291 403
spec 3050 1 3051
spec 3045 94 3052
subst 3035 3036 3026 3042 3053
refl 3031
law 3055
subst 3034 3030 3026 3054 3056
+ 2703 1
+ 17 1030
= 3058 3059
+ 117 1
= 3061 2517
all 3062
spec 23 5 403
spec 3063 291 3064
spec 3060 2180 3065
subst 3025 3031 3027 3057 3066
subst 3025 3027 3018 3029 3067
+ 2701 95
+ 2703 2191
= 3070 3058
refl 3069
law 3072
subst 3071 95 2180 2196 3073
+ 1 2191
= 3020 3075
refl 3019
law 3077
subst 3076 2675 2701 2847 3078
subst 3022 3069 3023 3074 3079
subst 3022 3023 3018 3068 3080
subst 3021 3019 3018 3081 3078
+ 3016 13
+ 109 504
+ 5 17
+ 3084 3085
= 3086 1
+ 1 2701
+ 94 3088
+ 5 2703
+ 109 3090
= 3091 1
+ 94 2701
+ 1 3093
+ 109 2703
+ 5 3095
= 3096 8
+ 109 25
+ 17 110
= 3098 3099
spec 2206 5 2207
spec 3100 291 3101
refl 3094
law 3103
subst 3097 3093 3017 3102 3104
+ 109 8
+ 5 110
= 3106 3107
spec 2206 1 2207
spec 3108 2701 3109
subst 3092 3094 3018 3105 3110
+ 291 13
+ 94 3112
+ 504 3085
+ 109 3114
= 3115 110
= 3114 1
+ 1 2675
+ 5 2676
= 3119 8
refl 3118
law 3121
subst 3120 2675 2701 2847 3122
spec 3045 5 3052
subst 3117 3118 3088 3123 3124
refl 3113
law 3126
subst 3116 3112 3088 3125 3127
+ 3084 1
+ 109 1030
= 3129 3130
+ 2675 1
= 3132 2203
all 3133
spec 23 94 403
spec 3134 291 3135
spec 3131 13 3136
subst 3087 3113 3089 3128 3137
subst 3087 3089 3018 3111 3138
+ 3016 8
+ 3084 18
= 3141 3129
refl 3140
law 3143
subst 3142 8 13 2480 3144
+ 1 18
= 3011 3146
refl 3008
law 3148
subst 3147 2996 3016 3039 3149
subst 3015 3140 3083 3145 3150
subst 3015 3083 3018 3139 3151
subst 3015 3018 3019 3082 3152
subst 3014 95 17 2691 3153
subst 3012 2675 109 2681 3154
mp 3009 3010 3155
intro 3156
mp 3007 403 3157
intro 3158
gen 3159
mp 98 403 3160
intro 3161
dne 3162
mp 3001 403 3163
intro 3164
gen 3165
mp 113 403 3166
intro 3167
dne 3168
intro 3169
intro 3170
gen 3171
gen 3172
gen 3173
gen 3174
mp 127 2995 3175
intro 3176
= 110 17
imp 3178 76
all 3179
imp 3180 76
= 3106 17
spec 1027 8 403
+ 291 18
= 3184 1
= 3184 13
+ 291 17
= 1 3187
refl 2191
law 3189
subst 3188 2191 94 403 3190
refl 94
law 3192
subst 482 94 2191 3191 3193
+ 1 2704
+ 2191 1
+ 3187 5
= 1 3197
= 3197 1
+ 2704 1
+ 17 291
+ 3201 5
= 3202 1
+ 5 1166
spec 32 109 3028
+ 17 2675
= 3206 25
= 1025 1169
spec 15 109 403
spec 3208 1 3209
refl 3107
law 3211
subst 3207 110 1166 3210 3212
+ 3201 1
+ 17 1025
= 3214 3215
spec 3063 109 3064
spec 3216 1 3217
subst 3203 3107 3204 3213 3218
subst 3203 3204 3195 3205 3219
= 3197 13
spec 3208 5 3209
refl 3196
law 3223
subst 3221 2191 2704 3222 3224
subst 3199 3200 3195 3220 3225
subst 3198 3196 3195 3226 3224
+ 109 13
+ 291 3085
= 3229 1
+ 5 3187
= 3231 8
refl 3075
law 3233
subst 3232 2191 2704 3222 3234
all 3045
spec 34 109 403
spec 3236 1 3237
spec 2205 5 3238
subst 3230 3075 3195 3235 3239
= 3184 1025
refl 3106
law 3242
subst 3241 8 13 2480 3243
subst 3185 3228 3195 3240 3244
subst 3185 3195 3196 3227 3245
subst 3186 2191 94 3194 3246
subst 3185 95 17 2691 3247
mp 3182 3183 3248
intro 3249
mp 1029 403 3250
intro 3251
gen 3252
mp 98 403 3253
intro 3254
dne 3255
mp 3181 403 3256
intro 3257
gen 3258
mp 98 403 3259
intro 3260
dne 3261
intro 3262
intro 3263
gen 3264
gen 3265
gen 3266
mp 108 3177 3267
intro 3268
= 2221 1
spec 88 0 403
= 2296 1
subst 3272 5 1 403 2468
mp 3270 3271 3273
intro 3274
intro 3275
gen 3276
gen 3277
mp 93 3269 3278
intro 3279
spec 82 1 403
mp 3 3281 688
intro 3282
gen 3283
mp 85 3280 3284
intro 3285
= 2219 1
spec 77 0 403
mp 3287 3288 2225
intro 3289
gen 3290
mp 80 3286 3291
intro 3292
+ 94 17
* 3294 5
= 3295 1
* 1 18
* 5 3294
= 3298 1
+ 577 57
+ 2666 2710
= 3301 1
+ 63 57
+ 130 2710
= 3304 375
spec 59 1 403
spec 58 5 3306
refl 3303
law 3308
subst 3305 57 52 3307 3309
+ 1 2710
= 3301 3311
spec 58 17 3306
refl 3300
law 3314
subst 3312 577 63 3313 3315
subst 3302 3303 70 3310 3316
* 5 95
+ 2666 52
= 3318 3319
spec 67 1 403
spec 66 17 3321
spec 3320 5 3322
subst 3299 3300 70 3317 3323
* 3294 1
* 1 3294
= 3325 3326
spec 59 18 403
spec 3327 1 3328
subst 3296 3297 70 3324 3329
gen 3330
gen 3331
gen 3332
mp 74 3293 3333
intro 3334
* 17 2448
* 17 166
+ 62 3337
= 3336 3338
imp 65 3339
all 3340
* 5 2219
+ 52 1706
= 3342 3343
ind 65
* 17 2221
= 3346 1
= 62 1
+ 52 0
+ 62 0
= 3350 225
= 1 424
mul0 5
law 3353
refl 1706
law 3355
subst 3352 1706 0 3354 3356
refl 3349
law 3358
subst 3351 0 1706 3357 3359
= 1 3350
add0 52
law 3362
subst 3361 3349 52 3363 3359
subst 3348 3349 3343 3360 3364
= 3346 63
refl 3342
law 3367
subst 3366 2219 1 2225 3368
subst 3347 52 3343 3365 3369
mp 3344 3345 3370
* 94 2462
= 3372 1
* 17 9
s 18
* 94 3375
= 3376 1
+ 61 17
* 94 18
+ 3379 94
= 3380 1
+ 64 17
+ 250 130
+ 3383 94
= 3384 1
+ 63 17
+ 62 3386
+ 130 94
+ 250 3388
= 3389 251
* 94 6
= 1 3391
mulS 17 1
law 3393
refl 3337
law 3395
subst 3392 3337 3386 3394 3396
refl 3387
law 3398
subst 3390 3386 3337 3397 3399
+ 3383 1
+ 250 375
= 3401 3402
+ 755 1
+ 317 8
= 3404 3405
all 3406
spec 23 62 403
spec 3407 63 3408
spec 3403 17 3409
subst 3385 3387 3338 3400 3410
= 3380 2180
refl 3378
law 3413
subst 3412 61 64 403 3414
subst 3381 3382 3338 3411 3415
mulS 17 8
law 3417
subst 3377 3378 3338 3416 3418
= 3372 348
addS 5 1
law 3421
refl 3336
law 3423
subst 3420 2448 9 3422 3424
subst 3373 3374 3338 3419 3425
intro 3426
gen 3427
mp 3341 3371 3428
gen 3429
gen 3430
mp 68 3335 3431
intro 3432
* 5 166
* 166 5
= 3434 3435
imp 58 3436
all 3437
* 1 0
= 3439 48
ind 58
= 1706 1
= 1 691
spec 49 1 403
refl 48
law 3445
subst 3443 48 0 3444 3446
mul0 1
law 3448
subst 3442 0 48 3447 3449
mp 3440 3441 3450
* 17 6
= 3452 1
+ 52 5
+ 62 17
= 3455 1
+ 57 5
* 6 17
= 1 3458
spec 55 1 403
spec 54 5 3460
refl 3435
law 3462
subst 3459 3435 3457 3461 3463
= 3455 42
refl 3454
law 3466
subst 3465 52 57 403 3467
subst 3456 3457 3435 3464 3468
mulS 5 1
law 3470
subst 3453 3454 3435 3469 3471
intro 3472
gen 3473
mp 3438 3451 3474
gen 3475
mp 60 3433 3476
intro 3477
* 6 166
+ 3434 166
= 3479 3480
imp 54 3481
all 3482
+ 3439 0
= 1934 3484
ind 54
= 1938 1
+ 1706 0
= 1 3488
add0 3439
law 3490
refl 3484
law 3492
subst 3489 3484 3439 3491 3493
= 1 1706
refl 3439
law 3496
subst 3495 3439 0 3449 3497
subst 654 3439 3484 3494 3498
subst 3487 0 3484 3499 1942
mp 3485 3486 3500
* 141 6
= 3502 1
+ 1064 141
= 3504 1
+ 53 6
+ 62 5
+ 3507 141
= 3508 1
+ 53 5
s 3510
+ 3507 17
s 3512
= 3513 1
+ 3454 1
s 3515
+ 3455 5
s 3517
= 3518 1
+ 3454 166
+ 3455 6
= 3521 2450
= 1 3452
refl 3434
law 3524
subst 3523 3434 3454 3471 3525
refl 3520
law 3527
subst 3522 3454 3434 3526 3528
= 1 3521
addS 3454 1
law 3531
subst 3530 3520 3516 3532 3528
subst 3519 3520 3480 3529 3533
= 3513 166
+ 3507 1
+ 225 5
= 3536 3537
+ 679 1
+ 251 5
= 3539 3540
all 3541
spec 29 52 403
spec 3542 1 3543
spec 3538 5 3544
refl 3511
law 3546
subst 3535 3510 3515 3545 3547
subst 3514 3516 3480 3534 3548
addS 53 5
law 3550
subst 3509 3511 3480 3549 3551
= 3504 2454
subst 3553 51 53 403 2073
subst 3505 3506 3480 3552 3554
mulS 6 1
law 3556
subst 3503 2071 3480 3555 3557
intro 3558
gen 3559
mp 3483 3501 3560
gen 3561
mp 56 3478 3562
intro 3563
* 0 166
= 3565 0
imp 49 3566
all 3567
* 0 0
= 3569 0
ind 49
mul0 0
law 3572
mp 3570 3571 3573
* 0 6
= 3575 1
+ 48 0
+ 691 0
= 3578 1
add0 48
law 3580
subst 3579 48 0 403 3581
mulS 0 1
law 3583
subst 3576 3577 0 3582 3584
intro 3585
gen 3586
mp 3568 3574 3587
mp 50 3564 3588
intro 3589
= 95 25
= 94 17
imp 3591 3592
= 110 8
imp 3594 775
all 3595
spec 40 17 403
spec 3596 5 3597
spec 3593 1 3598
= 117 1
= 2559 1
spec 14 5 2214
subst 3601 13 8 3602 403
subst 3600 42 8 3603 2602
mp 36 3599 3604
intro 3605
gen 3606
gen 3607
gen 3608
mp 47 3590 3609
intro 3610
+ 17 166
= 3612 2448
imp 3613 37
imp 38 3614
all 3615
= 2221 2219
imp 3617 86
ind 38
subst 3272 2219 1 2225 403
subst 334 2221 1 3620 2471
intro 3621
mp 3618 3619 3622
= 2554 9
inj 25 8
law 3625
+ 94 6
= 3627 1
subst 3628 2448 9 3422 403
= 1 3627
addS 17 1
law 3631
refl 3612
law 3633
subst 3630 3612 2554 3632 3634
subst 2557 3612 9 3629 3635
mp 3624 3626 3636
mp 36 403 3637
intro 3638
intro 3639
gen 3640
mp 3616 3623 3641
gen 3642
gen 3643
mp 41 3611 3644
intro 3645
+ 94 18
= 3647 1
+ 3294 5
= 3649 1
+ 3085 1
+ 17 94
+ 3652 1
+ 17 95
= 3653 3654
spec 3063 17 3064
spec 3655 1 3656
= 3649 13
spec 2570 5 2571
refl 19
law 3660
subst 3658 18 3085 3659 3661
subst 3650 3651 31 3657 3662
= 1 3649
+ 3294 1
+ 94 25
= 3665 3666
= 3196 3106
all 3668
spec 23 17 403
spec 3669 5 3670
spec 3667 1 3671
subst 3664 19 20 3672 3661
subst 3648 19 31 3663 3673
gen 3674
gen 3675
gen 3676
mp 35 3646 3677
intro 3678
+ 17 13
+ 117 17
= 1 3681
spec 3669 1 3670
spec 3062 5 3683
refl 26
law 3685
subst 3682 26 3680 3684 3686
= 3647 95
refl 20
law 3689
subst 3688 8 13 2480 3690
subst 3648 3680 26 3687 3691
subst 3650 20 26 3692 3672
gen 3693
gen 3694
gen 3695
mp 30 3679 3696
intro 3697
+ 18 166
+ 17 2448
= 3699 3700
imp 21 3701
all 3702
+ 8 0
+ 5 2219
= 3704 3705
ind 21
+ 18 0
= 3708 1
= 18 25
= 1 2221
refl 2219
law 3712
subst 3711 2219 1 2225 3713
refl 8
law 3715
subst 3710 1 2219 3714 3716
add0 8
law 3718
subst 3709 8 3705 3717 3719
mp 3706 3707 3720
+ 3294 6
= 3722 1
s 19
s 3649
= 3725 1
s 20
s 3647
= 3728 1
+ 17 9
+ 94 3375
= 3731 95
= 1 2462
subst 3733 2448 9 3422 2527
refl 3730
law 3735
subst 3732 9 2448 3734 3736
= 1 3731
addS 17 8
law 3739
subst 3738 3730 3727 3740 3736
subst 3729 3730 3700 3737 3741
= 3725 166
refl 3724
law 3744
subst 3743 19 20 403 3745
subst 3726 3727 3700 3742 3746
addS 18 1
law 3748
subst 3723 3724 3700 3747 3749
intro 3750
gen 3751
mp 3703 3721 3752
gen 3753
gen 3754
mp 24 3698 3755
intro 3756
+ 166 5
= 2448 3758
imp 14 3759
all 3760
= 2219 2
ind 14
+ 0 5
= 1 3764
refl 2
law 3766
subst 3765 2 1 688 3767
subst 3270 1 2 3768 2225
mp 3762 3763 3769
= 3375 1
s 13
+ 6 17
= 1 3773
spec 11 1 403
spec 10 5 3775
refl 3758
law 3777
subst 3774 3758 3772 3776 3778
= 3375 166
refl 9
law 3781
subst 3780 8 13 403 3782
subst 3771 3772 3758 3779 3783
subst 2463 9 3758 3784 3422
intro 3785
gen 3786
mp 3761 3770 3787
gen 3788
mp 16 3757 3789
intro 3790
+ 6 166
s 2448
= 3792 3793
imp 10 3794
all 3795
+ 166 0
= 3797 2220
ind 10
+ 6 0
= 3800 1
subst 2402 1 2219 3714 2424
add0 166
law 3803
subst 3801 166 2220 3802 3804
mp 3798 3799 3805
+ 141 6
= 3807 1
s 7
s 2464
= 3810 1
s 9
s 3375
= 3813 166
refl 3812
law 3815
subst 3814 9 2448 3734 3816
= 3810 166
refl 3809
law 3819
subst 3818 7 9 403 3820
subst 3811 3812 3793 3817 3821
addS 6 1
law 3823
subst 3808 3809 3793 3822 3824
intro 3825
gen 3826
mp 3796 3806 3827
gen 3828
mp 12 3791 3829
intro 3830
+ 0 166
= 3832 166
imp 3 3833
all 3834
+ 0 0
= 3836 0
ind 3
add0 0
law 3839
mp 3837 3838 3840
+ 0 6
= 3842 1
s 2
s 3764
= 3845 166
refl 3844
law 3847
subst 3846 2 1 403 3848
addS 0 1
law 3850
subst 3843 3844 166 3849 3851
intro 3852
gen 3853
mp 3835 3841 3854
mp 4 3831 3855"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n1 * n3)) = (n0 + (n1 * n4))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n1 * n3)) = (n0 + (n1 * n4))))))))) :=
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
