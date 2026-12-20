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
  peanis_table% "z
s 0
s 1
= 2 0
v n1
v n2
= 4 5
imp 3 6
v n0
+ 1 8
= 9 2
bot
imp 10 11
all 12
imp 13 11
s 5
+ 15 8
= 16 2
imp 17 11
all 18
imp 19 11
* 2 8
+ 21 5
v n3
= 22 23
imp 24 11
all 25
imp 26 11
imp 27 11
imp 20 28
imp 29 11
imp 14 30
imp 31 11
imp 7 32
imp 33 11
+ 5 1
= 8 35
imp 3 36
s 4
+ 38 8
= 39 2
imp 40 11
all 41
imp 42 11
+ 21 4
+ 23 1
= 44 45
imp 46 11
all 47
imp 48 11
imp 49 11
imp 43 50
imp 51 11
imp 14 52
imp 53 11
imp 37 54
imp 55 11
+ 4 8
= 57 1
imp 56 58
imp 34 59
all 60
all 61
all 62"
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
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
= 111 5
= 17 1
+ 111 17
= 217 8
imp 216 218
imp 215 219
all 220
all 221
all 222
all 223
imp 172 107
all 225
all 226
+ 51 1
= 228 6
imp 229 83
all 230
imp 231 83
all 232
s 51
= 234 0
= 1 5
imp 235 236
= 228 234
imp 238 83
all 239
imp 240 83
= 7 234
imp 242 83
all 243
imp 244 83
* 234 1
+ 246 5
= 247 17
imp 248 83
all 249
imp 250 83
imp 251 83
imp 245 252
imp 253 83
imp 241 254
imp 255 83
imp 237 256
imp 257 83
= 1 51
imp 191 259
imp 258 260
all 261
all 262
+ 1 1
= 5 264
imp 265 83
all 266
imp 267 83
= 246 5
imp 269 83
all 270
imp 271 83
imp 268 272
imp 272 268
imp 274 83
imp 273 275
imp 276 83
all 277
= 8 0
imp 279 83
all 280
imp 281 83
imp 282 190
all 283
* 111 1
= 285 17
imp 286 83
all 287
imp 288 83
= 285 18
imp 290 83
all 291
imp 292 83
= 285 5
imp 294 83
all 295
imp 296 83
imp 293 297
imp 289 298
all 299
all 300
all 301
imp 293 289
imp 297 303
all 304
all 305
all 306
+ 17 147
+ 0 285
= 308 309
imp 310 83
all 311
imp 312 83
imp 313 83
all 314
imp 315 83
= 70 5
imp 317 83
all 318
imp 319 83
imp 316 320
all 321
all 322
* 126 5
+ 111 324
* 126 1
+ 17 326
= 325 327
imp 328 83
all 329
imp 330 83
imp 331 83
all 332
imp 333 83
+ 17 324
+ 111 326
= 335 336
imp 337 83
all 338
imp 339 83
imp 340 83
all 341
imp 342 83
imp 334 343
all 344
all 345
all 346
= 228 5
imp 348 83
all 349
imp 350 83
imp 351 196
all 352
s 111
= 7 354
imp 355 83
all 356
imp 357 83
* 354 1
+ 359 5
= 360 17
imp 361 83
all 362
imp 363 83
imp 364 83
imp 358 365
imp 366 83
imp 367 83
all 368
imp 369 83
all 370
all 371
= 7 111
imp 373 83
all 374
imp 375 83
+ 69 1
= 377 111
imp 378 83
imp 376 379
imp 380 83
imp 381 83
all 382
imp 383 83
imp 384 83
all 385
imp 386 83
imp 351 387
all 388
all 389
= 17 0
= 5 0
imp 391 392
= 228 111
imp 394 83
all 395
imp 396 83
= 7 126
imp 398 83
all 399
imp 400 83
* 111 17
+ 402 1
= 403 126
imp 404 83
imp 401 405
imp 406 83
imp 407 83
all 408
imp 409 83
imp 397 410
imp 411 83
imp 393 412
imp 413 83
imp 381 414
all 415
all 416
all 417
all 418
imp 392 190
= 228 17
imp 421 83
all 422
imp 423 83
imp 424 384
imp 425 83
imp 420 426
imp 427 83
imp 428 83
all 429
imp 430 83
all 431
all 432
= 7 17
imp 434 83
all 435
imp 436 83
imp 199 437
all 438
all 439
s 126
+ 441 1
v n5
s 443
= 442 444
imp 445 83
all 446
imp 447 83
* 441 5
+ 449 111
= 450 443
* 441 1
+ 452 17
= 453 443
imp 454 203
imp 451 455
imp 448 456
all 457
all 458
all 459
all 460
all 461
all 462
+ 354 1
= 464 443
imp 465 83
all 466
imp 467 83
* 126 111
+ 469 17
= 470 443
imp 471 83
imp 468 472
imp 473 83
= 7 443
imp 475 83
all 476
imp 477 83
+ 324 1
= 479 443
imp 480 83
imp 478 481
imp 482 83
imp 216 83
imp 215 484
imp 485 83
imp 483 486
imp 474 487
all 488
all 489
all 490
all 491
all 492
all 493
= 1 111
imp 391 495
+ 285 5
= 497 126
imp 498 83
all 499
imp 500 83
imp 501 83
imp 376 502
imp 503 83
imp 397 504
imp 505 83
imp 496 506
imp 507 83
imp 508 381
imp 414 509
imp 397 510
all 511
all 512
all 513
all 514
imp 508 378
imp 414 516
all 517
all 518
all 519
all 520
= 1 17
imp 392 522
+ 70 5
= 524 111
imp 525 83
all 526
imp 527 83
imp 528 83
imp 437 529
imp 530 83
imp 424 531
imp 532 83
imp 523 533
imp 534 83
+ 126 285
= 308 536
imp 537 83
all 538
imp 539 83
imp 540 83
all 541
imp 542 83
imp 535 543
all 544
all 545
all 546
imp 381 508
all 548
all 549
all 550
all 551
imp 535 83
all 553
imp 554 83
all 555
all 556
= 25 69
imp 558 83
all 559
imp 560 83
imp 351 561
all 562
all 563
imp 191 107
imp 320 565
all 566
all 567
+ 17 126
* 443 5
+ 569 570
+ 17 111
* 443 1
+ 572 573
= 571 574
imp 575 83
all 576
imp 577 83
imp 578 83
all 579
imp 580 83
+ 126 570
+ 111 573
= 582 583
imp 584 83
all 585
imp 586 83
imp 587 83
all 588
imp 589 83
imp 581 590
all 591
all 592
all 593
all 594
imp 590 581
all 596
all 597
all 598
all 599
imp 320 316
all 601
all 602
+ 217 326
= 325 604
imp 605 83
all 606
imp 607 83
imp 608 83
all 609
imp 610 83
imp 611 297
imp 297 611
imp 613 83
imp 612 614
imp 615 83
all 616
all 617
all 618
+ 572 1
= 620 5
imp 621 83
all 622
imp 623 83
imp 185 624
imp 334 625
all 626
all 627
all 628
+ 5 111
= 168 630
imp 631 83
all 632
imp 633 83
imp 634 107
imp 334 635
all 636
all 637
all 638
= 168 111
imp 640 83
all 641
imp 642 83
imp 376 103
imp 643 644
imp 334 645
all 646
all 647
all 648
+ 111 570
+ 17 573
= 650 651
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
= 582 651
imp 659 83
all 660
imp 661 83
imp 662 83
all 663
imp 664 83
imp 658 665
imp 590 666
all 667
all 668
all 669
all 670
+ 17 285
= 308 672
imp 673 83
all 674
imp 675 83
imp 676 83
all 677
imp 678 83
all 679
all 680
* 0 5
+ 111 682
+ 17 48
= 683 684
imp 685 83
all 686
imp 687 83
imp 688 83
all 689
imp 690 83
imp 691 103
imp 103 691
imp 693 83
imp 692 694
imp 695 83
all 696
all 697
= 126 0
= 5 111
imp 699 700
= 228 443
imp 702 83
all 703
imp 704 83
= 168 443
imp 706 83
all 707
imp 708 83
+ 573 17
= 710 126
imp 711 83
all 712
imp 713 83
imp 714 83
imp 709 715
imp 716 83
imp 705 717
imp 718 83
imp 701 719
imp 720 83
imp 699 522
+ 573 5
= 723 111
imp 724 83
all 725
imp 726 83
imp 727 83
imp 478 728
imp 729 83
imp 705 730
imp 731 83
imp 722 732
imp 733 83
v n6
* 735 5
+ 443 736
* 735 1
+ 126 738
= 737 739
imp 740 83
all 741
imp 742 83
imp 743 83
all 744
imp 745 83
imp 746 103
imp 103 746
imp 748 83
imp 747 749
imp 750 83
imp 734 751
imp 721 752
all 753
all 754
all 755
all 756
all 757
imp 391 700
+ 285 17
= 760 126
imp 761 83
all 762
imp 763 83
imp 764 83
imp 643 765
imp 766 83
imp 397 767
imp 768 83
imp 759 769
imp 770 83
imp 508 103
imp 771 772
all 773
all 774
all 775
all 776
= 524 0
imp 778 83
all 779
imp 780 83
imp 781 83
imp 437 782
imp 783 83
imp 424 784
imp 785 83
imp 420 786
imp 787 83
imp 788 190
all 789
all 790
= 70 111
imp 792 83
all 793
imp 794 83
imp 190 795
imp 795 190
imp 797 83
imp 796 798
imp 799 83
imp 535 800
all 801
all 802
all 803
+ 126 69
+ 111 70
= 805 806
imp 807 83
all 808
imp 809 83
imp 810 83
all 811
imp 812 83
imp 392 495
= 524 126
imp 815 83
all 816
imp 817 83
imp 818 83
imp 437 819
imp 820 83
imp 424 821
imp 822 83
imp 814 823
imp 824 83
imp 825 522
all 826
imp 185 827
imp 813 828
all 829
all 830
all 831
imp 258 190
all 833
imp 268 834
imp 834 268
imp 836 83
imp 835 837
imp 838 83
all 839
imp 268 83
imp 258 259
all 842
imp 841 843
imp 843 841
imp 845 83
imp 844 846
imp 847 83
all 848
= 51 264
imp 850 83
all 851
imp 852 83
imp 853 83
* 234 5
+ 111 855
+ 17 246
= 856 857
imp 858 83
all 859
imp 860 83
imp 861 83
all 862
imp 863 83
= 17 264
imp 865 83
all 866
imp 867 83
imp 868 268
imp 268 868
imp 870 83
imp 869 871
imp 872 83
imp 864 873
imp 873 864
imp 875 83
imp 874 876
imp 877 83
all 878
all 879
+ 132 570
+ 217 573
= 881 882
imp 883 83
all 884
imp 885 83
imp 886 83
all 887
imp 888 83
imp 889 590
all 890
all 891
all 892
all 893
imp 590 889
all 895
all 896
all 897
all 898
= 18 264
imp 900 83
all 901
imp 902 83
imp 903 873
imp 873 903
imp 905 83
imp 904 906
imp 907 83
all 908
all 909
+ 5 51
= 911 264
imp 912 83
all 913
imp 914 83
imp 915 841
imp 841 915
imp 917 83
imp 916 918
imp 919 83
all 920
= 111 264
imp 922 83
all 923
imp 924 83
imp 925 83
= 8 51
hyp
= 18 1
+ 51 0
add0 51
law 931
= 5 51
= 17 51
= 18 228
imp 103 935
imp 934 936
= 126 5
= 132 8
imp 216 939
imp 938 940
all 941
all 942
spec 223 5 928
spec 943 1 944
spec 221 51 945
spec 937 0 946
= 5 17
imp 235 948
= 168 234
imp 950 83
all 951
imp 952 83
+ 246 17
= 954 111
imp 955 83
all 956
imp 957 83
imp 958 83
imp 953 959
imp 960 83
imp 241 961
imp 962 83
imp 949 963
imp 964 83
imp 235 495
= 247 126
imp 967 83
all 968
imp 969 83
imp 970 83
imp 245 971
imp 972 83
imp 241 973
imp 974 83
imp 966 975
imp 976 83
imp 977 259
all 978
imp 926 979
imp 979 926
imp 981 83
imp 980 982
spec 848 17 928
mp 980 928 928
intro 985
intro 986
mp 983 984 987
intro 988
dne 989
mp 926 990 928
spec 978 5 991
mp 965 992 928
mp 933 947 993
+ 17 51
= 1 995
imp 235 996
+ 111 51
= 247 998
imp 999 83
all 1000
imp 1001 83
imp 1002 83
imp 245 1003
imp 1004 83
imp 241 1005
imp 1006 83
imp 997 1007
imp 1008 83
= 1 998
imp 235 1010
+ 126 51
= 247 1012
imp 1013 83
all 1014
imp 1015 83
imp 1016 83
imp 245 1017
imp 1018 83
imp 241 1019
imp 1020 83
imp 1011 1021
imp 1022 83
imp 1023 190
= 998 264
imp 1025 83
all 1026
imp 1027 83
all 1024
imp 1028 1029
imp 1029 1028
imp 1031 83
imp 1030 1032
spec 839 995 928
mp 1030 928 928
intro 1035
intro 1036
mp 1033 1034 1037
intro 1038
dne 1039
imp 1028 926
imp 926 1028
imp 1042 83
imp 1041 1043
spec 920 17 928
mp 1042 928 928
intro 1046
intro 1047
mp 1044 1045 1048
intro 1049
dne 1050
mp 926 1051 928
mp 1028 1040 1052
spec 1024 1 1053
mp 1009 1054 928
mp 190 994 1055
subst 929 930 51 932 1056
mp 927 928 1057
intro 1058
+ 0 51
spec 3 51 928
= 18 2
imp 103 1062
imp 391 1063
spec 221 0 945
spec 1064 51 1065
imp 977 190
all 1067
imp 925 1068
imp 1068 925
imp 1070 83
imp 1069 1071
spec 839 17 928
mp 1069 928 928
intro 1074
intro 1075
mp 1072 1073 1076
intro 1077
dne 1078
mp 925 1079 928
spec 1067 5 1080
mp 965 1081 928
mp 392 1066 1082
imp 1023 259
imp 1028 83
all 1084
imp 1085 1086
imp 1086 1085
imp 1088 83
imp 1087 1089
spec 848 995 928
mp 1087 928 928
intro 1092
intro 1093
mp 1090 1091 1094
intro 1095
dne 1096
mp 1041 928 928
intro 1098
intro 1099
mp 1044 1045 1100
intro 1101
dne 1102
mp 1028 1103 928
mp 925 1104 928
intro 1105
mp 1085 1097 1106
spec 1084 1 1107
mp 1009 1108 928
mp 259 1083 1109
subst 929 1060 51 1061 1110
mp 927 928 1111
intro 1112
mp 926 1059 1113
intro 1114
dne 1115
intro 1116
intro 1117
gen 1118
gen 1119
gen 1120
intro 1121
imp 268 853
imp 853 268
imp 1124 83
imp 1123 1125
imp 1126 83
imp 915 1127
imp 1127 915
imp 1129 83
imp 1128 1130
spec 909 1 928
spec 908 51 1132
mp 1128 928 928
intro 1134
intro 1135
mp 1131 1133 1136
intro 1137
dne 1138
mp 915 1139 928
mp 1123 928 928
intro 1141
intro 1142
mp 1126 1140 1143
intro 1144
dne 1145
mp 268 1146 928
mp 853 928 1147
intro 1148
intro 1149
mp 916 928 1150
mp 1129 928 928
intro 1152
intro 1153
mp 1131 1133 1154
intro 1155
dne 1156
mp 268 928 928
intro 1158
dne 1159
intro 1160
mp 1123 928 1161
mp 853 928 928
intro 1163
dne 1164
intro 1165
mp 1124 1162 1166
intro 1167
mp 1127 1157 1168
intro 1169
mp 917 1151 1170
intro 1171
gen 1172
mp 921 1122 1173
intro 1174
+ 126 855
= 1176 857
imp 1177 83
all 1178
imp 1179 83
imp 1180 83
all 1181
imp 1182 83
imp 925 268
imp 268 925
imp 1185 83
imp 1184 1186
imp 1187 83
imp 1183 1188
imp 1188 1183
imp 1190 83
imp 1189 1191
imp 1192 83
spec 879 5 928
spec 1193 1 1194
mp 874 928 928
intro 1196
intro 1197
mp 877 1195 1198
intro 1199
dne 1200
+ 217 855
+ 17 17
+ 1203 246
= 1202 1204
imp 1205 83
all 1206
imp 1207 83
imp 1208 83
all 1209
imp 1210 83
+ 132 855
+ 217 246
= 1212 1213
imp 1214 83
all 1215
imp 1216 83
imp 1217 83
all 1218
imp 1219 83
+ 111 246
= 1176 1221
imp 1222 83
all 1223
imp 1224 83
imp 1225 83
all 1226
imp 1227 83
imp 1220 1228
+ 443 17
+ 1230 855
= 1231 1213
imp 1232 83
all 1233
imp 1234 83
imp 1235 83
all 1236
imp 1237 83
+ 443 855
= 1239 1221
imp 1240 83
all 1241
imp 1242 83
imp 1243 83
all 1244
imp 1245 83
imp 1238 1246
all 1247
all 1229
all 1249
spec 893 234 928
spec 1250 5 1251
spec 1248 1 1252
spec 1229 1 1253
+ 0 855
= 1255 1204
imp 1256 83
all 1257
imp 1258 83
imp 1259 83
all 1260
imp 1261 83
+ 0 246
= 1202 1263
imp 1264 83
all 1265
imp 1266 83
imp 1267 83
all 1268
imp 1269 83
+ 126 111
+ 1271 855
= 1272 1263
imp 1273 83
all 1274
imp 1275 83
imp 1276 83
all 1277
imp 1278 83
= 1255 857
imp 1280 83
all 1281
imp 1282 83
imp 1283 83
all 1284
imp 1285 83
= 1272 857
imp 1287 83
all 1288
imp 1289 83
imp 1290 83
all 1291
imp 1292 83
imp 1286 1293
imp 1279 1294
+ 443 126
+ 1296 855
= 1297 1221
imp 1298 83
all 1299
imp 1300 83
imp 1301 83
all 1302
imp 1303 83
= 1297 857
imp 1305 83
all 1306
imp 1307 83
imp 1308 83
all 1309
imp 1310 83
imp 864 1311
imp 1304 1312
all 1313
imp 864 1183
imp 1228 1315
all 1316
all 1317
spec 670 234 928
spec 1318 8 1319
spec 1314 0 1320
spec 1295 264 1321
= 246 18
imp 1323 83
all 1324
imp 1325 83
+ 17 855
= 1327 1263
imp 1328 83
all 1329
imp 1330 83
imp 1331 83
all 1332
imp 1333 83
imp 272 1334
spec 602 234 928
spec 1335 8 1336
imp 903 1326
imp 1326 903
imp 1339 83
imp 1338 1340
spec 277 8 928
mp 1338 928 928
intro 1343
intro 1344
mp 1341 1342 1345
intro 1346
dne 1347
mp 903 1348 928
mp 1326 1337 1349
mp 1270 1322 1350
+ 1203 855
= 1352 1263
imp 1353 83
all 1354
imp 1355 83
imp 1356 83
all 1357
imp 1358 83
+ 111 111
+ 1360 855
= 1361 857
imp 1362 83
all 1363
imp 1364 83
imp 1365 83
all 1366
imp 1367 83
+ 1360 246
= 1327 1369
imp 1370 83
all 1371
imp 1372 83
imp 1373 83
all 1374
imp 1375 83
imp 1368 1376
= 1327 1221
imp 1378 83
all 1379
imp 1380 83
imp 1381 83
all 1382
imp 1383 83
imp 864 1384
all 1385
spec 346 234 928
spec 1386 264 1387
spec 1377 0 1388
+ 5 5
= 246 1390
imp 1391 83
all 1392
imp 1393 83
spec 1335 264 1336
= 1390 264
imp 1396 83
all 1397
imp 1398 83
imp 1399 1394
imp 1394 1399
imp 1401 83
imp 1400 1402
spec 277 264 928
mp 1400 928 928
intro 1405
intro 1406
mp 1403 1404 1407
intro 1408
dne 1409
= 264 264
spec 1397 1 928
refl 264
law 1413
mp 1411 1412 1414
intro 1415
mp 1399 1410 1416
mp 1394 1395 1417
mp 1359 1389 1418
mp 1262 1351 1419
mp 1211 1254 1420
mp 864 1201 1421
intro 1422
mp 904 928 1423
mp 1339 928 928
intro 1425
intro 1426
mp 1341 1342 1427
intro 1428
dne 1429
imp 1334 272
spec 322 234 928
spec 1431 8 1432
= 1272 1369
imp 1434 83
all 1435
imp 1436 83
imp 1437 83
all 1438
imp 1439 83
imp 1368 1293
imp 1440 1441
spec 1314 264 1320
spec 1442 0 1443
imp 1228 1220
imp 1246 1238
all 1446
all 1445
all 1448
spec 898 234 928
spec 1449 5 1450
spec 1447 1 1451
spec 1445 1 1452
mp 875 928 928
intro 1454
intro 1455
mp 877 1195 1456
intro 1457
dne 1458
mp 873 1459 928
mp 864 1453 1460
mp 1211 1444 1461
mp 1359 1462 1418
mp 1270 1433 1463
mp 1326 1430 1464
intro 1465
mp 905 1424 1466
intro 1467
gen 1468
gen 1469
mp 910 1175 1470
intro 1471
+ 443 111
+ 1473 736
+ 1271 738
= 1474 1475
imp 1476 83
all 1477
imp 1478 83
imp 1479 83
all 1480
imp 1481 83
+ 735 126
v n7
* 1484 5
+ 1483 1485
* 1484 1
+ 1296 1487
= 1486 1488
imp 1489 83
all 1490
imp 1491 83
imp 1492 83
all 1493
imp 1494 83
* 735 17
+ 1473 1496
= 1497 1475
imp 1498 83
all 1499
imp 1500 83
spec 1493 5 928
spec 1499 1 928
= 1497 1
+ 582 17
+ 443 1496
+ 1506 111
= 1507 1
+ 583 17
+ 126 736
+ 1510 111
= 1511 1
* 1 443
+ 1513 572
+ 1271 736
= 1 1515
= 1515 1
+ 572 1513
+ 111 126
* 5 735
+ 1519 1520
= 1521 1
+ 1513 111
+ 17 1523
+ 1520 1
+ 111 1525
+ 1520 112
= 1526 1527
+ 126 8
+ 5 127
= 1529 1530
all 1531
spec 34 17 928
spec 1532 1513 1533
spec 1528 111 1534
+ 111 1513
+ 17 1536
+ 126 1520
+ 111 1538
= 1539 112
+ 1 126
= 127 1541
spec 15 111 928
spec 1542 1513 1543
refl 1537
law 1545
subst 1540 1536 1523 1544 1546
+ 1519 1
+ 111 127
= 1548 1549
+ 126 5
+ 1551 1
= 1552 1529
all 1553
spec 23 17 928
spec 1554 111 1555
spec 1550 1513 1556
subst 1522 1537 1524 1547 1557
subst 1522 1524 1514 1535 1558
+ 1519 736
= 1560 1548
* 1 735
= 738 1562
spec 66 443 928
spec 1563 1 1564
refl 574
law 1566
subst 1561 573 1513 1565 1567
+ 1 736
= 1515 1569
spec 1542 17 1543
refl 882
law 1572
subst 1570 217 572 1571 1573
subst 1517 574 1518 1568 1574
subst 1517 1518 1514 1559 1575
subst 1516 882 1514 1576 1573
+ 1523 17
+ 1520 126
+ 1579 111
= 1580 1
+ 1513 217
+ 1520 1271
= 1583 1525
refl 1582
law 1585
subst 1584 217 572 1571 1586
+ 1579 1
+ 1520 127
= 1588 1589
* 17 1484
+ 1591 5
+ 1592 1
+ 1591 8
= 1593 1594
all 1595
spec 23 1513 928
spec 1596 111 1597
spec 1590 17 1598
subst 1581 1582 1514 1587 1599
+ 1 111
= 1511 1601
= 1510 1
= 1510 127
refl 583
law 1605
subst 1604 573 1513 1565 1606
subst 1603 1536 1523 1544 1607
refl 1509
law 1609
subst 1602 583 1523 1608 1610
subst 1512 1578 1514 1600 1611
subst 1512 1514 882 1577 1612
= 1507 1601
refl 1505
law 1615
subst 1614 582 583 928 1616
subst 1508 1509 882 1613 1617
* 5 443
+ 1619 569
= 1 1507
+ 1619 126
+ 1622 17
* 17 735
+ 1624 443
+ 1625 111
= 1626 1
+ 1619 132
+ 1624 1473
+ 1624 1
= 1629 1630
+ 443 1
+ 1 443
= 1632 1633
spec 15 126 928
spec 1634 17 1635
refl 1628
law 1637
subst 1631 132 569 1636 1638
+ 1625 1
+ 1624 1632
= 1640 1641
* 111 1484
+ 1643 5
+ 1644 1
+ 1643 8
= 1645 1646
all 1647
spec 23 1619 928
spec 1648 126 1649
spec 1642 17 1650
subst 1627 1628 1620 1639 1651
= 1506 1
+ 126 1619
spec 1634 1619 1635
= 1506 1632
spec 1563 5 1564
refl 582
law 1658
subst 1656 570 1619 1657 1659
subst 1653 1654 1622 1655 1660
subst 1614 582 1622 1661 1616
subst 1508 1623 1620 1652 1662
subst 1621 1505 1620 1663 1616
+ 569 1619
+ 111 443
+ 1666 1624
= 1667 1
+ 17 1622
+ 111 1630
+ 1624 112
= 1670 1671
spec 1532 1619 1533
spec 1672 126 1673
+ 17 1654
+ 443 1624
+ 111 1676
= 1677 112
refl 1675
law 1679
subst 1678 1654 1622 1655 1680
+ 1666 1
+ 111 1632
= 1682 1683
spec 1554 126 1555
spec 1684 1619 1685
subst 1668 1675 1669 1681 1686
subst 1668 1669 1620 1674 1687
+ 1666 1496
= 1689 1682
refl 571
law 1691
subst 1690 570 1619 1657 1692
+ 1 1496
= 1497 1694
refl 881
law 1696
subst 1695 132 569 1636 1697
subst 1504 571 1665 1693 1698
subst 1504 1665 1620 1688 1699
subst 1504 1620 1505 1664 1700
subst 1504 1505 882 1618 1701
mp 883 1503 1702
intro 1703
mp 1501 1502 1704
intro 1705
mp 1495 928 1706
intro 1707
gen 1708
mp 586 928 1709
intro 1710
dne 1711
mp 1482 928 1712
intro 1713
gen 1714
mp 589 928 1715
intro 1716
dne 1717
intro 1718
gen 1719
gen 1720
gen 1721
gen 1722
mp 899 1472 1723
intro 1724
+ 735 1485
+ 443 1487
= 1726 1727
imp 1728 83
all 1729
imp 1730 83
imp 1731 83
all 1732
imp 1733 83
= 1506 739
imp 1735 83
all 1736
imp 1737 83
spec 1732 5 928
spec 1736 1 928
+ 17 582
+ 17 583
= 1741 1742
+ 1 1506
+ 1 1510
= 1744 1745
= 1506 1510
imp 1746 1747
* 1484 111
+ 735 1749
+ 1 1750
= 1751 13
= 1750 5
imp 1752 1753
all 1754
spec 46 582 928
spec 1755 583 1756
spec 1748 17 1757
+ 111 1506
= 1759 1
+ 111 1510
= 1 1761
= 1761 1
= 1761 112
refl 1742
law 1765
subst 1764 583 1523 1608 1766
subst 1763 1524 1514 1535 1767
subst 1762 1742 1514 1768 1766
subst 1517 1514 1742 1769 1576
subst 1504 882 1742 1770 928
= 1 1497
subst 1772 881 1620 1700 1697
= 1759 112
refl 1741
law 1775
subst 1774 582 1622 1661 1776
subst 1760 1669 1620 1674 1777
subst 1760 1620 881 1773 1778
subst 1760 881 1742 1771 1779
mp 1743 1758 1780
mp 584 1740 1781
intro 1782
mp 1738 1739 1783
intro 1784
mp 1734 928 1785
intro 1786
gen 1787
mp 885 928 1788
intro 1789
dne 1790
mp 746 928 1791
intro 1792
gen 1793
mp 888 928 1794
intro 1795
dne 1796
intro 1797
gen 1798
gen 1799
gen 1800
gen 1801
mp 894 1725 1802
intro 1803
spec 277 1 928
mp 274 928 928
intro 1806
intro 1807
mp 276 1805 1808
intro 1809
dne 1810
spec 1431 1 1432
= 856 1263
imp 1813 83
all 1814
imp 1815 83
imp 1816 83
all 1817
imp 1818 83
+ 126 246
= 856 1820
imp 1821 83
all 1822
imp 1823 83
imp 1824 83
all 1825
imp 1826 83
imp 1183 864
imp 1827 1828
spec 1318 1 1319
spec 1317 5 1830
spec 1829 0 1831
= 1327 1820
imp 1833 83
all 1834
imp 1835 83
imp 1836 83
all 1837
imp 1838 83
imp 1183 1839
spec 1386 5 1387
spec 1840 1 1841
mp 864 1842 928
mp 1384 1832 1843
= 246 17
imp 1845 83
all 1846
imp 1847 83
spec 1335 5 1336
imp 868 1848
imp 1848 868
imp 1851 83
imp 1850 1852
spec 277 5 928
mp 1850 928 928
intro 1855
intro 1856
mp 1853 1854 1857
intro 1858
dne 1859
mp 868 1860 928
mp 1848 1849 1861
mp 1819 1844 1862
mp 1334 1812 1863
mp 272 1811 1864
intro 1865
mp 869 928 1866
mp 1851 928 928
intro 1868
intro 1869
mp 1853 1854 1870
intro 1871
dne 1872
spec 1431 5 1432
= 1239 857
imp 1875 83
all 1876
imp 1877 83
imp 1878 83
all 1879
imp 1880 83
imp 864 1881
imp 1246 1882
all 1883
spec 1318 5 1319
spec 1884 1 1885
spec 1316 0 1886
spec 1386 1 1387
spec 1385 5 1888
mp 1384 1889 1843
mp 864 1887 1890
spec 1335 1 1336
mp 273 928 928
intro 1893
intro 1894
mp 276 1805 1895
intro 1896
dne 1897
mp 268 1898 928
mp 272 1892 1899
mp 1334 1891 1900
mp 1819 1874 1901
mp 1848 1873 1902
intro 1903
mp 870 1867 1904
intro 1905
intro 1906
mp 874 928 1907
imp 868 83
+ 51 855
= 1910 857
imp 1911 83
all 1912
imp 1913 83
imp 1914 83
all 1915
imp 1916 83
+ 51 246
= 856 1918
imp 1919 83
all 1920
imp 1921 83
imp 1922 83
all 1923
imp 1924 83
= 1176 1918
imp 1926 83
all 1927
imp 1928 83
imp 1929 83
all 1930
imp 1931 83
imp 1917 1183
imp 1932 1933
spec 1884 51 1885
spec 1934 1 1935
imp 235 522
= 247 111
imp 1938 83
all 1939
imp 1940 83
imp 1941 83
imp 245 1942
imp 1943 83
imp 241 1944
imp 1945 83
imp 1937 1946
imp 1947 83
imp 1948 83
all 1949
imp 825 83
all 1951
imp 1952 83
spec 556 5 928
spec 1953 234 1954
spec 978 1 991
mp 1948 1956 928
spec 1385 17 1888
+ 443 246
= 1327 1959
imp 1960 83
all 1961
imp 1962 83
imp 1963 83
all 1964
imp 1965 83
imp 977 1966
= 1 126
imp 392 1968
= 524 443
imp 1970 83
all 1971
imp 1972 83
imp 1973 83
imp 437 1974
imp 1975 83
imp 424 1976
imp 1977 83
imp 1969 1978
imp 1979 83
+ 735 285
= 308 1981
imp 1982 83
all 1983
imp 1984 83
imp 1985 83
all 1986
imp 1987 83
imp 1980 1988
all 1989
spec 546 17 928
spec 1990 234 1991
spec 1967 1 1992
mp 1948 1993 928
mp 1839 1958 1994
subst 1881 1 51 1957 1995
mp 1932 928 1996
intro 1997
gen 1998
mp 1950 1955 1999
intro 2000
dne 2001
mp 1925 1936 2002
= 1327 1918
imp 2004 83
all 2005
imp 2006 83
imp 2007 83
all 2008
imp 2009 83
spec 1385 51 1888
imp 258 83
all 2012
spec 556 1 928
spec 555 234 2014
imp 1948 259
all 2016
imp 1909 2017
imp 2017 1909
imp 2019 83
imp 2018 2020
spec 848 5 928
mp 2018 928 928
intro 2023
intro 2024
mp 2021 2022 2025
intro 2026
dne 2027
imp 925 868
imp 868 925
imp 2030 83
imp 2029 2031
mp 2030 928 928
intro 2033
intro 2034
mp 2032 928 2035
intro 2036
dne 2037
mp 868 2038 928
mp 925 928 2039
intro 2040
mp 1909 2028 2041
spec 2016 1 2042
mp 258 2043 928
imp 1948 1839
+ 443 285
= 308 2046
imp 2047 83
all 2048
imp 2049 83
imp 2050 83
all 2051
imp 2052 83
imp 825 2053
all 2054
spec 546 5 928
spec 2055 234 2056
spec 2045 1 2057
mp 258 2058 928
mp 1384 1889 2059
subst 1183 1 51 2044 2060
mp 1925 928 2061
intro 2062
gen 2063
mp 2013 2015 2064
intro 2065
dne 2066
mp 2010 2011 2067
mp 1917 2003 2068
mp 864 928 2069
intro 2070
= 1176 1263
imp 2072 83
all 2073
imp 2074 83
imp 2075 83
all 2076
imp 2077 83
imp 1286 1183
imp 2078 2079
spec 1884 0 1885
spec 2080 1 2081
mp 1819 2082 1862
spec 1385 0 1888
mp 869 928 928
intro 2085
intro 2086
mp 872 928 2087
intro 2088
dne 2089
mp 868 2090 928
mp 268 1898 2091
mp 272 1892 2092
mp 1334 2084 2093
mp 1286 2083 2094
mp 864 928 2095
intro 2096
mp 1909 2071 2097
intro 2098
dne 2099
intro 2100
mp 875 1908 2101
intro 2102
gen 2103
gen 2104
mp 880 1804 2105
intro 2106
imp 235 259
= 247 51
imp 2109 83
all 2110
imp 2111 83
imp 2112 83
imp 245 2113
imp 2114 83
imp 241 2115
imp 2116 83
imp 2108 2117
imp 2118 83
imp 2119 259
all 2120
imp 854 2121
imp 2121 854
imp 2123 83
imp 2122 2124
spec 848 51 928
mp 2123 928 928
intro 2127
intro 2128
mp 2125 2126 2129
intro 2130
dne 2131
+ 234 1
= 2133 234
imp 2134 83
all 2135
imp 2136 83
= 1910 1918
imp 2138 83
all 2139
imp 2140 83
imp 2141 83
all 2142
imp 2143 83
+ 51 69
+ 51 70
= 2145 2146
imp 2147 83
all 2148
imp 2149 83
imp 2150 83
all 2151
imp 2152 83
= 2133 5
imp 2154 83
all 2155
imp 2156 83
imp 392 259
= 524 51
imp 2159 83
all 2160
imp 2161 83
imp 2162 83
imp 437 2163
imp 2164 83
imp 424 2165
imp 2166 83
imp 2158 2167
imp 2168 83
imp 2169 259
all 2170
imp 2157 2171
imp 2153 2172
= 2145 806
imp 2174 83
all 2175
imp 2176 83
imp 2177 83
all 2178
imp 2179 83
imp 2169 522
all 2181
imp 185 2182
imp 2180 2183
all 2184
spec 831 51 928
spec 2185 51 2186
spec 2173 234 2187
= 1327 857
imp 2189 83
all 2190
imp 2191 83
imp 2192 83
all 2193
imp 2194 83
spec 680 234 928
spec 2195 51 2196
mp 2144 2188 2197
+ 234 0
= 2199 234
spec 2135 0 928
= 2199 1
+ 51 51
= 1 234
= 1 2203
= 2203 1
s 930
= 2207 192
refl 2207
law 2209
subst 2208 930 51 932 2210
addS 51 0
law 2212
subst 2206 2207 234 2211 2213
refl 2203
law 2215
subst 2205 2203 234 2214 2216
refl 234
law 2218
subst 2204 234 2203 2217 2219
+ 2203 0
add0 2203
law 2222
+ 1 0
= 2199 2224
refl 2199
law 2226
subst 2225 234 2203 2217 2227
subst 2202 2221 2203 2223 2228
subst 2202 2203 234 2220 2229
mp 2200 2201 2230
intro 2231
mp 2137 2198 2232
mp 2121 2132 2233
mp 854 2107 2234
intro 2235
imp 1948 260
spec 262 5 928
spec 2237 1 2238
mp 258 2239 928
imp 190 1848
imp 1848 190
imp 2242 83
imp 2241 2243
= 246 111
imp 2245 83
all 2246
imp 2247 83
imp 190 2248
imp 2248 190
imp 2250 83
imp 2249 2251
imp 2252 83
imp 1948 2253
= 70 126
imp 2255 83
all 2256
imp 2257 83
imp 190 2258
imp 2258 190
imp 2260 83
imp 2259 2261
imp 2262 83
imp 825 2263
all 2264
spec 803 5 928
spec 2265 234 2266
spec 2254 1 2267
mp 258 2268 928
mp 2241 928 928
intro 2270
intro 2271
mp 2244 2269 2272
intro 2273
dne 2274
mp 190 2275 928
mp 1848 1873 2276
mp 868 928 2277
intro 2278
mp 191 2240 2279
intro 2280
gen 2281
intro 2282
mp 844 928 2283
= 0 51
= 228 51
imp 2286 83
all 2287
imp 2288 83
= 0 1
imp 2290 83
imp 351 2291
spec 188 0 928
spec 2292 51 2293
spec 232 0 928
mp 2289 2294 2295
spec 2016 1 928
mp 258 2297 928
imp 1948 190
all 2299
imp 868 2300
imp 2300 868
imp 2302 83
imp 2301 2303
spec 839 5 928
mp 2301 928 928
intro 2306
intro 2307
mp 2304 2305 2308
intro 2309
dne 2310
mp 868 2311 928
spec 2299 1 2312
mp 258 2313 928
refl 1
law 2315
subst 236 1 0 2314 2316
subst 2290 1 51 2298 2317
mp 2285 2296 2318
mp 83 928 2319
intro 2320
gen 2321
mp 2013 2015 2322
intro 2323
dne 2324
intro 2325
intro 2326
mp 845 2284 2327
intro 2328
gen 2329
mp 849 2236 2330
intro 2331
+ 111 69
+ 0 70
= 2333 2334
imp 2335 83
all 2336
imp 2337 83
imp 2338 83
all 2339
imp 2340 83
imp 535 190
all 2342
imp 351 2343
imp 2341 2344
spec 831 1 928
spec 830 0 2346
spec 2345 234 2347
mp 1334 2348 1900
= 2203 234
spec 239 51 928
mp 2350 2351 2220
intro 2352
mp 241 2349 2353
intro 2354
mp 835 928 2355
spec 2299 1 928
mp 258 2357 928
subst 1183 1 0 2358 2060
mp 1819 928 2359
intro 2360
gen 2361
mp 2013 2015 2362
intro 2363
dne 2364
mp 1334 1812 2365
mp 272 1811 2366
intro 2367
mp 836 2356 2368
intro 2369
gen 2370
mp 840 2332 2371
intro 2372
= 464 17
imp 2374 83
all 2375
imp 2376 83
= 168 126
imp 2378 83
all 2379
imp 2380 83
imp 401 103
imp 2381 2382
imp 658 2383
all 2384
spec 648 5 928
spec 2385 1 2386
spec 646 17 2387
+ 443 147
= 2389 536
imp 2390 83
all 2391
imp 2392 83
imp 2393 83
all 2394
imp 2395 83
+ 735 326
= 325 2397
imp 2398 83
all 2399
imp 2400 83
imp 2401 83
all 2402
imp 2403 83
+ 735 324
= 2405 327
imp 2406 83
all 2407
imp 2408 83
imp 2409 83
all 2410
imp 2411 83
imp 2412 334
imp 2404 2413
+ 111 738
= 1510 2415
imp 2416 83
all 2417
imp 2418 83
imp 2419 83
all 2420
imp 2421 83
+ 111 736
+ 17 738
= 2423 2424
imp 2425 83
all 2426
imp 2427 83
imp 2428 83
all 2429
imp 2430 83
= 1510 2424
imp 2432 83
all 2433
imp 2434 83
imp 2435 83
all 2436
imp 2437 83
imp 2431 2438
imp 2422 2439
all 2440
all 2441
spec 670 5 928
spec 2442 1 2443
spec 668 111 2444
spec 2414 17 2445
imp 391 1968
= 497 443
imp 2448 83
all 2449
imp 2450 83
imp 2451 83
imp 376 2452
imp 2453 83
imp 397 2454
imp 2455 83
imp 2447 2456
imp 2457 83
= 335 2397
imp 2459 83
all 2460
imp 2461 83
imp 2462 83
all 2463
imp 2464 83
imp 2458 2465
= 1 443
imp 392 2467
= 524 735
imp 2469 83
all 2470
imp 2471 83
imp 2472 83
imp 437 2473
imp 2474 83
imp 424 2475
imp 2476 83
imp 2468 2477
imp 2478 83
+ 1484 285
= 308 2480
imp 2481 83
all 2482
imp 2483 83
imp 2484 83
all 2485
imp 2486 83
imp 2479 2487
all 2488
spec 546 111 928
spec 2489 5 2490
spec 2466 1 2491
mp 825 2492 928
mp 2053 2446 2493
mp 2396 2494 928
mp 543 2388 2495
mp 822 928 928
intro 2497
intro 2498
mp 824 928 2499
intro 2500
dne 2501
= 228 354
imp 2503 83
all 2504
imp 2505 83
= 228 441
imp 2507 83
all 2508
imp 2509 83
= 442 5
imp 2511 83
all 2512
imp 2513 83
imp 2514 351
imp 2510 2515
imp 107 351
imp 424 2517
all 2518
spec 124 51 928
spec 2519 167 2520
spec 2516 5 2521
= 2 111
imp 2523 83
all 2524
imp 2525 83
imp 96 232
spec 174 0 928
spec 2527 17 2528
spec 96 17 928
mp 2526 2529 2530
mp 2506 2522 2531
mp 2377 2532 928
mp 424 2502 2533
mp 437 928 928
intro 2535
intro 2536
mp 820 2534 2537
intro 2538
dne 2539
mp 437 2496 2540
mp 2377 2541 928
intro 2542
gen 2543
intro 2544
intro 2545
gen 2546
gen 2547
gen 2548
mp 832 2373 2549
intro 2550
+ 126 147
= 2552 309
imp 2553 83
all 2554
imp 2555 83
imp 2556 83
all 2557
imp 2558 83
+ 0 326
= 335 2560
imp 2561 83
all 2562
imp 2563 83
imp 2564 83
all 2565
imp 2566 83
imp 2567 297
spec 322 5 928
spec 2568 17 2569
+ 443 324
= 2571 327
imp 2572 83
all 2573
imp 2574 83
imp 2575 83
all 2576
imp 2577 83
+ 17 570
= 2579 583
imp 2580 83
all 2581
imp 2582 83
imp 2583 83
all 2584
imp 2585 83
imp 658 2586
all 2587
spec 346 5 928
spec 2588 1 2589
spec 344 17 2590
+ 443 326
= 335 2592
imp 2593 83
all 2594
imp 2595 83
imp 2596 83
all 2597
imp 2598 83
imp 508 2599
spec 1990 5 1991
spec 2600 1 2601
mp 535 2602 928
mp 543 2591 2603
subst 2578 1 0 928 2604
mp 2559 2570 2605
intro 2606
mp 796 928 2607
imp 391 190
= 497 0
imp 2610 83
all 2611
imp 2612 83
imp 2613 83
imp 376 2614
imp 2615 83
imp 397 2616
imp 2617 83
imp 2609 2618
imp 2619 83
imp 2620 83
all 2621
imp 788 83
all 2623
imp 2624 83
spec 556 0 928
spec 2625 5 2626
= 111 0
imp 2628 190
= 228 126
imp 2630 83
all 2631
imp 2632 83
+ 326 5
= 2634 0
imp 2635 83
all 2636
imp 2637 83
imp 2638 83
imp 401 2639
imp 2640 83
imp 2633 2641
imp 2642 83
imp 2629 2643
imp 2644 83
imp 2645 190
spec 790 17 928
spec 2646 1 2647
mp 2620 2648 928
= 2571 2560
imp 2650 83
all 2651
imp 2652 83
imp 2653 83
all 2654
imp 2655 83
imp 2656 103
imp 103 2656
imp 2658 83
imp 2657 2659
= 17 126
imp 2628 2661
= 464 126
imp 2663 83
all 2664
imp 2665 83
+ 326 111
= 2667 443
imp 2668 83
all 2669
imp 2670 83
imp 2671 83
imp 2666 2672
imp 2673 83
imp 2633 2674
imp 2675 83
imp 2662 2676
imp 2677 83
+ 735 570
+ 0 573
= 2679 2680
imp 2681 83
all 2682
imp 2683 83
imp 2684 83
all 2685
imp 2686 83
imp 2687 216
imp 216 2687
imp 2689 83
imp 2688 2690
imp 2691 83
imp 2645 2692
imp 2678 2693
= 5 443
imp 699 2695
= 710 735
imp 2697 83
all 2698
imp 2699 83
imp 2700 83
imp 709 2701
imp 2702 83
imp 705 2703
imp 2704 83
imp 2696 2705
imp 2706 83
imp 699 190
= 723 0
imp 2709 83
all 2710
imp 2711 83
imp 2712 83
imp 478 2713
imp 2714 83
imp 705 2715
imp 2716 83
imp 2708 2717
imp 2718 83
+ 1484 736
+ 0 738
= 2720 2721
imp 2722 83
all 2723
imp 2724 83
imp 2725 83
all 2726
imp 2727 83
imp 2728 103
imp 103 2728
imp 2730 83
imp 2729 2731
imp 2732 83
imp 2719 2733
imp 2707 2734
all 2735
= 443 0
= 5 735
imp 2737 2738
= 228 735
imp 2740 83
all 2741
imp 2742 83
= 168 735
imp 2744 83
all 2745
imp 2746 83
+ 738 17
= 2748 1484
imp 2749 83
all 2750
imp 2751 83
imp 2752 83
imp 2747 2753
imp 2754 83
imp 2743 2755
imp 2756 83
imp 2739 2757
imp 2758 83
imp 2737 522
= 7 735
imp 2761 83
all 2762
imp 2763 83
+ 738 5
= 2765 111
imp 2766 83
all 2767
imp 2768 83
imp 2769 83
imp 2764 2770
imp 2771 83
imp 2743 2772
imp 2773 83
imp 2760 2774
imp 2775 83
v n8
+ 2777 1485
+ 126 1487
= 2778 2779
imp 2780 83
all 2781
imp 2782 83
imp 2783 83
all 2784
imp 2785 83
imp 2786 103
imp 103 2786
imp 2788 83
imp 2787 2789
imp 2790 83
imp 2776 2791
imp 2759 2792
all 2793
all 2794
= 735 0
imp 2796 700
= 228 1484
imp 2798 83
all 2799
imp 2800 83
= 168 1484
imp 2802 83
all 2803
imp 2804 83
+ 1487 17
= 2806 126
imp 2807 83
all 2808
imp 2809 83
imp 2810 83
imp 2805 2811
imp 2812 83
imp 2801 2813
imp 2814 83
imp 2797 2815
imp 2816 83
imp 2796 522
= 7 1484
imp 2819 83
all 2820
imp 2821 83
+ 1487 5
= 2823 111
imp 2824 83
all 2825
imp 2826 83
imp 2827 83
imp 2822 2828
imp 2829 83
imp 2801 2830
imp 2831 83
imp 2818 2832
imp 2833 83
* 2777 5
+ 443 2835
* 2777 1
+ 126 2837
= 2836 2838
imp 2839 83
all 2840
imp 2841 83
imp 2842 83
all 2843
imp 2844 83
imp 2845 103
imp 103 2845
imp 2847 83
imp 2846 2848
imp 2849 83
imp 2834 2850
imp 2817 2851
all 2852
all 2853
all 2854
spec 757 17 928
spec 2855 111 2856
spec 2795 0 2857
spec 2736 5 2858
spec 2694 1 2859
mp 771 2860 928
mp 2620 2861 928
mp 2657 928 928
intro 2863
intro 2864
mp 2660 2862 2865
intro 2866
dne 2867
= 285 126
imp 2869 83
all 2870
imp 2871 83
= 326 5
imp 2873 83
all 2874
imp 2875 83
= 2579 2680
imp 2877 83
all 2878
imp 2879 83
imp 2880 83
all 2881
imp 2882 83
imp 2876 2883
spec 602 17 928
spec 2884 111 2885
mp 2872 2886 928
mp 2656 2868 2887
subst 216 1 0 2649 2888
mp 392 928 2889
intro 2890
gen 2891
mp 2622 2627 2892
intro 2893
dne 2894
intro 2895
mp 797 2608 2896
intro 2897
intro 2898
gen 2899
gen 2900
gen 2901
mp 804 2551 2902
intro 2903
= 0 0
imp 392 2905
+ 70 0
= 2907 0
imp 2908 83
all 2909
imp 2910 83
imp 2911 83
imp 424 2912
imp 2913 83
imp 424 2914
imp 2915 83
imp 2906 2916
imp 2917 83
= 760 0
imp 2919 83
all 2920
imp 2921 83
imp 2922 83
imp 643 2923
imp 2924 83
imp 397 2925
imp 2926 83
imp 393 2927
imp 2928 83
imp 2620 103
imp 2929 2930
imp 2628 392
+ 326 17
= 2933 0
imp 2934 83
all 2935
imp 2936 83
imp 2937 83
imp 2381 2938
imp 2939 83
imp 2633 2940
imp 2941 83
imp 2932 2942
imp 2943 83
imp 2645 103
imp 2944 2945
all 2946
all 2931
all 2948
spec 776 0 928
spec 2949 5 2950
spec 2947 1 2951
spec 2931 0 2952
mp 788 2953 928
refl 0
law 2955
intro 2956
mp 2906 928 2957
mp 424 928 928
* 5 0
+ 2960 0
= 2961 0
spec 2909 0 928
* 17 0
+ 2964 0
= 2965 1
+ 0 0
add0 0
law 2968
= 2965 2224
mul0 5
law 2971
refl 2961
law 2973
subst 2970 2960 0 2972 2974
subst 2966 2967 0 2969 2975
mp 2962 2963 2976
intro 2977
mp 2911 2959 2978
intro 2979
intro 2980
mp 2915 2958 2981
intro 2982
mp 2918 2954 2983
intro 2984
gen 2985
gen 2986
mp 791 2904 2987
intro 2988
imp 391 83
imp 2666 762
imp 2991 83
= 2933 443
imp 2993 83
all 2994
imp 2995 83
imp 2996 83
imp 2381 2997
imp 2998 83
= 111 17
imp 468 2994
imp 3001 83
imp 3000 83
imp 103 3003
= 442 443
imp 3005 83
all 3006
imp 3007 83
+ 324 111
= 3009 443
imp 3010 83
imp 3008 3011
imp 3012 83
+ 444 1
= 3014 735
imp 3015 83
all 3016
imp 3017 83
* 443 17
+ 3019 126
= 3020 735
imp 3021 83
imp 3018 3022
imp 3023 83
+ 570 1
= 3025 735
imp 3026 83
imp 2764 3027
imp 3028 83
= 126 1
imp 3030 83
imp 37 3031
imp 3032 83
imp 3029 3033
imp 3024 3034
s 735
+ 3036 1
= 3037 1484
imp 3038 83
all 3039
imp 3040 83
* 735 111
+ 3042 443
= 3043 1484
imp 3044 83
imp 3041 3045
imp 3046 83
+ 736 1
= 3048 1484
imp 3049 83
imp 2822 3050
imp 3051 83
= 443 1
imp 3053 83
imp 215 3054
imp 3055 83
imp 3052 3056
imp 3047 3057
all 3058
= 464 2777
imp 3060 83
all 3061
imp 3062 83
* 1484 126
+ 3064 17
= 3065 2777
imp 3066 83
imp 3063 3067
imp 3068 83
= 7 2777
imp 3070 83
all 3071
imp 3072 83
+ 1485 1
= 3074 2777
imp 3075 83
imp 3073 3076
imp 3077 83
imp 938 484
imp 3079 83
imp 3078 3080
imp 3069 3081
all 3082
all 3083
v n9
= 464 3085
imp 3086 83
all 3087
imp 3088 83
* 2777 111
+ 3090 17
= 3091 3085
imp 3092 83
imp 3089 3093
imp 3094 83
= 7 3085
imp 3096 83
all 3097
imp 3098 83
+ 2835 1
= 3100 3085
imp 3101 83
imp 3099 3102
imp 3103 83
imp 3104 486
imp 3095 3105
all 3106
all 3107
all 3108
v n10
= 470 3110
imp 3111 83
imp 468 3112
imp 3113 83
= 479 3110
imp 3115 83
imp 478 3116
imp 3117 83
imp 3118 486
imp 3114 3119
all 3120
all 3121
all 3122
all 3123
spec 493 443 928
spec 3124 126 3125
spec 3109 5 3126
spec 3084 111 3127
spec 3059 1 3128
spec 3035 17 3129
mp 3013 3130 928
mp 3002 3131 928
mp 3000 928 928
intro 3133
intro 3134
mp 3004 3132 3135
intro 3136
dne 3137
intro 3138
mp 468 928 928
mp 2993 3140 928
intro 3141
mp 3002 3139 3142
mp 3000 928 3143
intro 3144
gen 3145
mp 2995 928 3146
intro 3147
dne 3148
intro 3149
mp 2996 928 928
intro 3151
intro 3152
mp 2998 928 3153
intro 3154
dne 3155
mp 2996 3150 3156
intro 3157
mp 2381 928 928
intro 3159
intro 3160
mp 2998 928 3161
intro 3162
dne 3163
mp 2381 3158 3164
intro 3165
= 5 126
imp 2628 3167
imp 2633 2999
imp 3169 83
imp 3168 3170
mp 3169 928 928
intro 3172
intro 3173
mp 3171 928 3174
intro 3175
dne 3176
= 0 111
imp 3178 83
= 2 126
imp 3180 83
all 3181
imp 3182 83
imp 2291 351
imp 96 3184
spec 209 0 928
spec 3185 111 3186
spec 96 111 928
mp 3183 3187 3188
subst 190 0 111 928 2956
mp 2628 928 3190
intro 3191
mp 3179 3189 3192
mp 2633 3177 3193
mp 2999 3166 3194
intro 3195
mp 2666 928 928
mp 761 3197 928
intro 3198
mp 2992 3196 3199
mp 37 928 3200
intro 3201
gen 3202
mp 763 928 3203
intro 3204
dne 3205
intro 3206
mp 764 928 928
intro 3208
intro 3209
mp 766 928 3210
intro 3211
dne 3212
mp 764 3207 3213
intro 3214
mp 643 928 928
intro 3216
intro 3217
mp 766 928 3218
intro 3219
dne 3220
mp 643 3215 3221
intro 3222
mp 768 928 928
intro 3224
intro 3225
mp 770 928 3226
intro 3227
dne 3228
= 0 17
imp 3230 83
spec 3185 17 3186
mp 2526 3232 2530
subst 190 0 17 928 2956
mp 391 928 3234
intro 3235
mp 3231 3233 3236
mp 397 3229 3237
mp 767 3223 3238
mp 103 928 3239
intro 3240
mp 496 928 928
intro 3242
intro 3243
mp 507 928 3244
intro 3245
dne 3246
mp 391 3247 928
subst 236 1 111 3248 2316
mp 759 928 928
intro 3250
intro 3251
mp 770 928 3252
intro 3253
dne 3254
mp 391 3255 928
subst 216 111 1 3249 3256
mp 103 928 3257
intro 3258
mp 2990 3241 3259
intro 3260
dne 3261
intro 3262
intro 3263
gen 3264
gen 3265
gen 3266
gen 3267
mp 777 2989 3268
intro 3269
imp 699 83
+ 126 1485
+ 17 1487
= 3272 3273
imp 3274 83
all 3275
imp 3276 83
imp 3277 83
all 3278
imp 3279 83
= 464 735
imp 3281 83
all 3282
imp 3283 83
imp 2764 216
imp 3284 3285
imp 3280 3286
+ 111 2835
+ 17 2837
= 3288 3289
imp 3290 83
all 3291
imp 3292 83
imp 3293 83
all 3294
imp 3295 83
imp 2822 103
imp 2805 3297
imp 3296 3298
all 3299
spec 648 126 928
spec 3300 5 3301
spec 3287 1 3302
= 737 2424
imp 3304 83
all 3305
imp 3306 83
imp 3307 83
all 3308
imp 3309 83
+ 443 738
= 2423 3311
imp 3312 83
all 3313
imp 3314 83
imp 3315 83
all 3316
imp 3317 83
+ 735 1487
= 3272 3319
imp 3320 83
all 3321
imp 3322 83
imp 3323 83
all 3324
imp 3325 83
= 1726 3273
imp 3327 83
all 3328
imp 3329 83
imp 3330 83
all 3331
imp 3332 83
imp 3333 3280
imp 3326 3334
+ 111 2837
= 2836 3336
imp 3337 83
all 3338
imp 3339 83
imp 3340 83
all 3341
imp 3342 83
= 2836 3289
imp 3344 83
all 3345
imp 3346 83
imp 3347 83
all 3348
imp 3349 83
imp 3296 3350
imp 3343 3351
all 3352
* 3085 5
+ 126 3354
* 3085 1
+ 111 3356
= 3355 3357
imp 3358 83
all 3359
imp 3360 83
imp 3361 83
all 3362
imp 3363 83
+ 111 3354
+ 17 3356
= 3365 3366
imp 3367 83
all 3368
imp 3369 83
imp 3370 83
all 3371
imp 3372 83
= 3355 3366
imp 3374 83
all 3375
imp 3376 83
imp 3377 83
all 3378
imp 3379 83
imp 3373 3380
imp 3364 3381
all 3382
all 3383
spec 670 126 928
spec 3384 5 3385
spec 3353 111 3386
spec 3335 1 3387
imp 2737 1968
= 2765 443
imp 3390 83
all 3391
imp 3392 83
imp 3393 83
imp 2764 3394
imp 3395 83
imp 2743 3396
imp 3397 83
imp 3389 3398
imp 3399 83
+ 17 1485
= 3401 3319
imp 3402 83
all 3403
imp 3404 83
imp 3405 83
all 3406
imp 3407 83
imp 3400 3408
spec 2489 126 2490
spec 3409 5 3410
mp 721 3411 928
mp 3318 3388 3412
+ 443 1485
= 3414 3273
imp 3415 83
all 3416
imp 3417 83
imp 3418 83
all 3419
imp 3420 83
imp 3421 3333
imp 1734 3422
+ 1484 2835
= 3424 3336
imp 3425 83
all 3426
imp 3427 83
imp 3428 83
all 3429
imp 3430 83
= 3424 3289
imp 3432 83
all 3433
imp 3434 83
imp 3435 83
all 3436
imp 3437 83
imp 3296 3438
imp 3431 3439
all 3440
spec 3384 111 3385
spec 3441 17 3442
spec 3423 1 3443
mp 746 3444 928
+ 17 736
= 3446 739
imp 3447 83
all 3448
imp 3449 83
imp 3450 83
all 3451
imp 3452 83
+ 111 1485
= 3454 3273
imp 3455 83
all 3456
imp 3457 83
imp 3458 83
all 3459
imp 3460 83
+ 111 1487
= 3401 3462
imp 3463 83
all 3464
imp 3465 83
imp 3466 83
all 3467
imp 3468 83
imp 3461 3469
+ 17 2835
= 3471 3336
imp 3472 83
all 3473
imp 3474 83
imp 3475 83
all 3476
imp 3477 83
imp 3296 3478
all 3479
spec 346 126 928
spec 3480 1 3481
spec 3470 17 3482
imp 2737 495
= 2765 126
imp 3485 83
all 3486
imp 3487 83
imp 3488 83
imp 2764 3489
imp 3490 83
imp 2743 3491
imp 3492 83
imp 3484 3493
imp 3494 83
= 3401 1727
imp 3496 83
all 3497
imp 3498 83
imp 3499 83
all 3500
imp 3501 83
imp 3495 3502
spec 1990 126 1991
spec 3503 1 3504
mp 734 3505 928
mp 3453 3483 3506
mp 2438 3445 3507
mp 3310 3413 3508
mp 2431 3303 3509
mp 718 928 928
intro 3511
intro 3512
mp 720 928 3513
intro 3514
dne 3515
= 0 126
imp 3517 83
= 2 443
imp 3519 83
all 3520
imp 3521 83
spec 3185 126 3186
spec 96 126 928
mp 3522 3523 3524
subst 190 0 126 928 2956
mp 699 928 3526
intro 3527
mp 3518 3525 3528
mp 705 3516 3529
mp 709 928 928
intro 3531
intro 3532
mp 716 3530 3533
intro 3534
dne 3535
mp 709 3510 3536
mp 731 928 928
intro 3538
intro 3539
mp 733 928 3540
intro 3541
dne 3542
mp 705 3543 3529
mp 478 928 928
intro 3545
intro 3546
mp 729 3544 3547
intro 3548
dne 3549
mp 478 3537 3550
mp 103 928 3551
intro 3552
mp 722 928 928
intro 3554
intro 3555
mp 733 928 3556
intro 3557
dne 3558
mp 699 3559 928
subst 236 1 17 3560 2316
+ 443 682
+ 126 48
= 3562 3563
imp 3564 83
all 3565
imp 3566 83
imp 3567 83
all 3568
imp 3569 83
imp 3570 3000
imp 3000 3570
imp 3572 83
imp 3571 3573
+ 735 682
= 3575 684
imp 3576 83
all 3577
imp 3578 83
imp 3579 83
all 3580
imp 3581 83
imp 3582 3030
imp 3030 3582
imp 3584 83
imp 3583 3585
imp 3586 83
spec 697 111 928
spec 3587 17 3588
mp 3571 928 928
intro 3590
intro 3591
mp 3574 3589 3592
intro 3593
dne 3594
+ 735 69
+ 443 70
= 3596 3597
imp 3598 83
all 3599
imp 3600 83
imp 3601 83
all 3602
imp 3603 83
subst 3604 126 0 928 928
mp 3570 3595 3605
subst 3030 17 1 3561 3606
mp 701 928 928
intro 3608
intro 3609
mp 720 928 3610
intro 3611
dne 3612
mp 699 3613 928
subst 216 111 1 3607 3614
mp 103 928 3615
intro 3616
mp 3271 3553 3617
intro 3618
dne 3619
intro 3620
mp 747 928 3621
= 2423 739
imp 3623 83
all 3624
imp 3625 83
imp 3626 83
all 3627
imp 3628 83
= 737 2415
imp 3630 83
all 3631
imp 3632 83
imp 3633 83
all 3634
imp 3635 83
= 1726 2779
imp 3637 83
all 3638
imp 3639 83
imp 3640 83
all 3641
imp 3642 83
imp 3280 3333
imp 3643 3644
spec 3441 5 3442
spec 3645 17 3646
= 3401 2779
imp 3648 83
all 3649
imp 3650 83
imp 3651 83
all 3652
imp 3653 83
imp 3280 3654
spec 3480 5 3481
spec 3655 111 3656
mp 3318 3657 3412
mp 3636 3647 3658
refl 5
law 3660
subst 522 5 1 928 3661
subst 3502 1 5 3662 3506
mp 3629 3659 3663
intro 3664
mp 748 3622 3665
intro 3666
intro 3667
intro 3668
gen 3669
gen 3670
gen 3671
gen 3672
gen 3673
mp 758 3270 3674
intro 3675
* 0 17
+ 126 3677
= 3678 1
= 683 1
+ 17 0
add0 17
law 3682
= 683 112
spec 49 1 928
refl 684
law 3686
subst 3684 48 0 3685 3687
subst 3680 3681 17 3683 3688
subst 3679 684 17 3689 928
= 1 3678
+ 111 0
add0 111
law 3693
= 3678 127
spec 49 5 928
refl 683
law 3697
subst 3695 682 0 3696 3698
subst 3679 3692 111 3694 3699
subst 3691 683 111 3700 3698
subst 3030 683 17 3690 3701
mp 3000 928 3702
intro 3703
gen 3704
mp 687 928 3705
intro 3706
dne 3707
mp 37 928 3708
intro 3709
gen 3710
mp 690 928 3711
intro 3712
dne 3713
intro 3714
mp 692 928 3715
+ 126 682
= 3717 684
imp 3718 83
all 3719
imp 3720 83
imp 3721 83
all 3722
imp 3723 83
+ 17 682
= 3725 684
imp 3726 83
all 3727
imp 3728 83
imp 3729 83
all 3730
imp 3731 83
spec 680 0 928
spec 3732 5 3733
subst 3724 5 1 928 3734
intro 3735
mp 693 3716 3736
intro 3737
gen 3738
gen 3739
mp 698 3676 3740
intro 3741
+ 5 2964
+ 5 70
= 3743 3744
imp 3745 83
all 3746
imp 3747 83
spec 677 0 928
+ 1 2960
= 3750 3750
spec 3746 0 928
refl 3750
law 3753
mp 3751 3752 3754
intro 3755
mp 3748 3749 3756
intro 3757
gen 3758
gen 3759
mp 681 3742 3760
intro 3761
= 3414 2779
imp 3763 83
all 3764
imp 3765 83
imp 3766 83
all 3767
+ 443 2837
= 3424 3769
imp 3770 83
all 3771
imp 3772 83
imp 3773 83
all 3774
imp 3775 83
+ 2777 3354
+ 735 3356
= 3777 3778
imp 3779 83
all 3780
imp 3781 83
imp 3782 83
all 3783
imp 3784 83
* 2777 132
+ 1484 3786
= 3787 3769
imp 3788 83
all 3789
imp 3790 83
spec 3783 134 928
* 1484 134
+ 735 3793
* 1484 25
+ 126 3795
= 3794 3796
spec 3789 25 928
= 3787 1
+ 1750 1485
* 2777 126
+ 1484 3801
* 2777 17
+ 3802 3803
= 3804 1
* 1484 17
+ 443 3806
+ 3807 1485
+ 735 3090
+ 3809 3803
= 3810 1
+ 3414 3806
+ 735 3803
+ 3813 3090
= 3814 1
+ 2779 3806
+ 2836 3090
= 3817 1
* 1 1484
+ 1591 126
+ 3819 3820
* 2777 134
+ 443 3822
= 1 3823
= 3823 1
+ 3819 1591
+ 126 3826
* 5 2777
* 111 2777
+ 3828 3829
+ 443 3830
= 3831 1
+ 126 1591
+ 3819 3833
+ 443 3829
+ 3828 3835
+ 3828 1
= 3836 3837
spec 1634 1591 1635
refl 3834
law 3840
subst 3838 3833 3820 3839 3841
+ 443 3837
+ 3828 1632
= 3843 3844
+ 735 8
+ 735 1
+ 5 3847
= 3846 3848
all 3849
spec 34 126 928
spec 3850 3819 3851
spec 3845 1591 3852
subst 3832 3834 3821 3842 3853
= 3823 1632
= 3822 1
* 1484 42
* 2777 630
= 3858 1
+ 1487 3806
+ 2835 3090
= 3861 1
+ 3819 3806
+ 3828 3090
= 3864 3837
* 1 2777
= 2837 3866
spec 66 1484 928
spec 3867 17 3868
refl 3863
law 3870
subst 3865 3806 1591 3869 3871
+ 1 3090
= 3861 3873
spec 3867 1 3868
refl 3860
law 3876
subst 3874 1487 3819 3875 3877
subst 3862 3863 3826 3872 3878
* 2777 8
+ 2835 2837
= 3880 3881
* 3085 8
+ 3354 3356
= 3883 3884
all 3885
spec 74 1484 928
spec 3886 1 3887
spec 3882 17 3888
subst 3859 3860 3826 3879 3889
= 3822 2837
= 112 1601
spec 15 17 928
spec 3892 1 3893
refl 3795
law 3895
subst 3891 25 42 3894 3896
subst 3856 3857 3826 3890 3897
refl 3796
law 3899
subst 3855 3795 3826 3898 3900
subst 3825 3827 3821 3854 3901
subst 3824 3796 3821 3902 3900
+ 3819 126
+ 3904 1591
+ 3828 443
+ 3906 3829
= 3907 1
+ 3906 1
= 3909 3844
* 17 3085
+ 3911 5
+ 3912 1
+ 3911 8
= 3913 3914
all 3915
spec 23 3819 928
spec 3916 126 3917
spec 3910 1591 3918
subst 3908 3834 3821 3842 3919
+ 3904 3806
+ 3906 3090
= 3922 3909
refl 3921
law 3924
subst 3923 3806 1591 3869 3925
= 3817 3873
= 2836 1
+ 126 3819
spec 1634 3819 1635
= 2836 1632
refl 2779
law 3932
subst 3931 1487 3819 3875 3933
subst 3928 3929 3904 3930 3934
refl 3816
law 3936
subst 3927 2779 3904 3935 3937
subst 3818 3921 3905 3926 3938
subst 3818 3905 3821 3920 3939
subst 3818 3821 3796 3903 3940
= 3814 3873
refl 3812
law 3943
subst 3942 3414 2779 928 3944
subst 3815 3816 3796 3941 3945
* 5 1484
+ 1591 443
+ 3947 3948
= 1 3814
+ 3947 443
+ 3951 1591
* 17 2777
+ 3953 735
+ 3954 3829
= 3955 1
+ 443 1591
+ 3947 3957
+ 735 3829
+ 3953 3959
+ 3953 1
= 3960 3961
+ 1 735
= 3847 3963
spec 15 443 928
spec 3964 1591 3965
refl 3958
law 3967
subst 3962 3957 3948 3966 3968
+ 3954 1
+ 3953 3847
= 3970 3971
* 111 3085
+ 3973 5
+ 3974 1
+ 3973 8
= 3975 3976
all 3977
spec 23 3947 928
spec 3978 443 3979
spec 3972 1591 3980
subst 3956 3958 3949 3969 3981
+ 3951 3806
+ 3954 3090
= 3984 3970
refl 3983
law 3986
subst 3985 3806 1591 3869 3987
= 3813 1
+ 443 3947
spec 3964 3947 3965
= 3813 3847
spec 3867 5 3868
refl 3414
law 3994
subst 3992 1485 3947 3993 3995
subst 3989 3990 3951 3991 3996
subst 3942 3414 3951 3997 3944
subst 3815 3983 3952 3988 3998
subst 3815 3952 3949 3982 3999
subst 3950 3812 3949 4000 3944
+ 3948 3947
+ 3829 735
+ 4003 3953
= 4004 1
+ 1591 3951
+ 3829 3961
+ 3829 1
+ 3953 4008
= 4007 4009
* 126 3085
+ 4011 8
+ 4011 1
+ 5 4013
= 4012 4014
all 4015
spec 34 1591 928
spec 4016 3947 4017
spec 4010 443 4018
+ 1591 3990
+ 735 3953
+ 3829 4021
= 4022 4008
refl 4020
law 4024
subst 4023 3990 3951 3991 4025
+ 4003 1
+ 3829 3847
= 4027 4028
+ 4011 5
+ 4030 1
= 4031 4012
all 4032
spec 23 1591 928
spec 4033 443 4034
spec 4029 3947 4035
subst 4005 4020 4006 4026 4036
subst 4005 4006 3949 4019 4037
+ 3948 1485
+ 4003 3803
= 4040 4027
refl 4039
law 4042
subst 4041 1485 3947 3993 4043
+ 1 3803
= 3810 4045
= 3809 1
= 3809 3847
refl 3807
law 4049
subst 4048 3806 1591 3869 4050
subst 4047 3957 3948 3966 4051
refl 3808
law 4053
subst 4046 3807 3948 4052 4054
subst 3811 4039 4002 4044 4055
subst 3811 4002 3949 4038 4056
subst 3811 3949 3812 4001 4057
subst 3811 3812 3796 3946 4058
= 3804 4045
refl 3800
law 4061
subst 4060 1750 3807 928 4062
subst 3805 3808 3796 4059 4063
+ 1643 735
+ 3947 4065
= 1 3804
+ 4065 3947
* 126 2777
+ 4069 1484
+ 4070 3953
= 4071 1
+ 3947 735
+ 1643 4073
+ 4069 3961
+ 4069 1
+ 3953 4076
= 4075 4077
* 443 3085
+ 4079 8
+ 4079 1
+ 5 4081
= 4080 4082
all 4083
spec 34 1643 928
spec 4084 3947 4085
spec 4078 735 4086
+ 735 3947
+ 1643 4088
+ 1484 3953
+ 4069 4090
= 4091 4076
+ 1484 1
+ 1 1484
= 4093 4094
spec 15 735 928
spec 4095 3947 4096
refl 4089
law 4098
subst 4092 4088 4073 4097 4099
+ 4070 1
+ 4069 4093
= 4101 4102
+ 4079 5
+ 4104 1
= 4105 4080
all 4106
spec 23 1643 928
spec 4107 735 4108
spec 4103 3947 4109
subst 4072 4089 4074 4100 4110
subst 4072 4074 4066 4087 4111
+ 4065 1485
+ 4070 3803
= 4114 4101
refl 4113
law 4116
subst 4115 1485 3947 3993 4117
= 3802 1
+ 735 1643
spec 4095 1643 4096
= 3802 4093
spec 3867 111 3868
refl 1750
law 4124
subst 4122 1749 1643 4123 4125
subst 4119 4120 4065 4121 4126
subst 4060 1750 4065 4127 4062
subst 3805 4113 4068 4118 4128
subst 3805 4068 4066 4112 4129
subst 4067 3800 4066 4130 4062
+ 3947 1643
+ 735 4132
+ 3953 4069
+ 1484 4134
= 4135 1
+ 3947 4120
+ 1484 4069
+ 3953 4138
= 4139 3961
refl 4137
law 4141
subst 4140 4120 4065 4121 4142
+ 1484 3961
+ 3953 4093
= 4144 4145
+ 2777 8
+ 2777 1
+ 5 4148
= 4147 4149
all 4150
spec 34 735 928
spec 4151 3947 4152
spec 4146 1643 4153
subst 4136 4137 4066 4143 4154
= 3787 4093
= 3786 1
* 1484 630
* 2777 569
= 4159 1
+ 1485 1749
+ 3803 3801
= 4162 1
+ 3947 1749
+ 3953 3801
= 4165 3961
refl 4164
law 4167
subst 4166 1749 1643 4123 4168
+ 1 3801
= 4162 4170
refl 4161
law 4172
subst 4171 1485 3947 3993 4173
subst 4163 4164 4132 4169 4174
* 2777 25
+ 3803 2837
= 4176 4177
spec 3886 5 3887
spec 4178 111 4179
subst 4160 4161 4132 4175 4180
= 3786 2837
spec 1542 5 1543
refl 3793
law 4184
subst 4182 134 630 4183 4185
subst 4157 4158 4132 4181 4186
refl 3794
law 4188
subst 4156 3793 4132 4187 4189
subst 3799 4133 4066 4155 4190
subst 3799 4066 3800 4131 4191
subst 3799 3800 3796 4064 4192
mp 3797 3798 4193
intro 4194
mp 3791 3792 4195
intro 4196
mp 3785 928 4197
intro 4198
gen 4199
mp 3765 928 4200
intro 4201
dne 4202
mp 3776 928 4203
intro 4204
gen 4205
mp 3768 928 4206
intro 4207
dne 4208
mp 3643 928 4209
intro 4210
gen 4211
mp 586 928 4212
intro 4213
dne 4214
mp 3636 928 4215
intro 4216
gen 4217
mp 589 928 4218
intro 4219
dne 4220
intro 4221
intro 4222
gen 4223
gen 4224
gen 4225
gen 4226
mp 671 3762 4227
intro 4228
= 8 111
imp 4230 83
all 4231
imp 4232 83
imp 4233 216
imp 120 4234
spec 213 5 928
spec 4235 1 4236
+ 5 126
= 464 4238
imp 4239 83
all 4240
imp 4241 83
imp 4242 120
imp 665 4243
+ 5 443
= 168 4245
imp 4246 83
all 4247
imp 4248 83
imp 4249 107
imp 2431 4250
all 4251
spec 638 17 928
spec 4252 5 4253
spec 4244 1 4254
mp 334 4255 928
= 112 630
imp 4257 83
all 4258
imp 4259 83
= 127 5
imp 4261 83
all 4262
imp 4263 83
= 464 5
imp 4265 83
all 4266
imp 4267 83
imp 4264 4268
imp 2666 4269
= 442 17
imp 4271 83
all 4272
imp 4273 83
imp 107 2514
imp 4274 4275
all 4276
spec 124 6 928
spec 4277 17 4278
spec 4270 42 4279
mp 643 4280 928
= 25 42
spec 4258 1 928
mp 4282 4283 3894
intro 4284
mp 4260 4281 4285
mp 634 4256 4286
mp 107 4237 4287
= 7 572
imp 4289 83
all 4290
imp 4291 83
= 168 4238
imp 4293 83
all 4294
imp 4295 83
imp 4296 107
imp 658 4297
spec 4252 1 4253
spec 4298 5 4299
+ 126 573
= 2579 4301
imp 4302 83
all 4303
imp 4304 83
imp 4305 83
all 4306
imp 4307 83
imp 665 4308
= 3446 2415
imp 4310 83
all 4311
imp 4312 83
imp 4313 83
all 4314
imp 4315 83
imp 2431 4316
all 4317
spec 346 17 928
spec 4318 5 4319
spec 4309 1 4320
mp 334 4321 928
mp 343 4300 4322
= 112 572
imp 4324 83
all 4325
imp 4326 83
imp 4264 185
imp 2381 4328
+ 5 17
imp 107 4268
imp 2377 4331
all 4332
spec 124 192 928
spec 4333 17 4334
spec 4329 4330 4335
mp 376 4336 928
= 18 4330
spec 4325 5 928
spec 3892 5 3893
mp 4338 4339 4340
intro 4341
mp 4327 4337 4342
mp 4292 4323 4343
mp 203 4288 4344
intro 4345
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
mp 649 4229 4351
intro 4352
= 168 17
imp 4354 83
all 4355
imp 4356 83
spec 180 5 928
+ 630 1
= 4359 17
imp 4360 83
all 4361
imp 4362 83
= 464 569
imp 4364 83
all 4365
imp 4366 83
+ 569 1
= 4368 5
imp 4369 83
all 4370
imp 4371 83
imp 4372 4268
imp 4367 4373
spec 4277 42 4278
spec 4374 5 4375
mp 634 4376 928
imp 185 4372
imp 658 4378
+ 17 443
+ 4380 1
= 4381 5
imp 4382 83
all 4383
imp 4384 83
imp 185 4385
imp 2431 4386
all 4387
spec 628 17 928
spec 4388 1 4389
spec 4379 5 4390
mp 343 4391 4322
imp 120 83
imp 4393 376
spec 439 5 928
spec 4394 1 4395
mp 199 4396 928
mp 437 4392 4397
mp 4363 4377 4398
mp 4357 4358 4399
intro 4400
dne 4401
intro 4402
intro 4403
gen 4404
gen 4405
gen 4406
mp 639 4353 4407
intro 4408
= 25 167
imp 4410 83
all 4411
imp 4412 83
= 112 354
imp 4414 83
all 4415
imp 4416 83
imp 4268 120
imp 4417 4418
= 127 17
imp 4420 83
all 4421
imp 4422 83
imp 107 4264
imp 4423 4424
all 4425
spec 124 5 928
spec 4426 6 4427
spec 4419 1 4428
spec 101 5 928
mp 4413 4429 4430
mp 185 4431 928
= 1548 17
imp 4433 83
all 4434
imp 4435 83
= 158 17
imp 4437 83
all 4438
imp 4439 83
= 1548 134
imp 4441 83
all 4442
imp 4443 83
+ 126 443
+ 4445 1
= 4446 132
imp 4447 83
all 4448
imp 4449 83
= 133 5
imp 4451 83
all 4452
imp 4453 83
= 4446 5
imp 4455 83
all 4456
imp 4457 83
imp 4454 4458
imp 4450 4459
+ 443 735
+ 4461 1
= 4462 17
imp 4463 83
all 4464
imp 4465 83
= 4462 5
imp 4467 83
all 4468
imp 4469 83
imp 107 4470
imp 4466 4471
all 4472
spec 124 572 928
spec 4473 25 4474
spec 4460 5 4475
= 112 111
imp 4477 83
all 4478
imp 4479 83
= 127 126
imp 4481 83
all 4482
imp 4483 83
= 1632 5
imp 4485 83
all 4486
imp 4487 83
= 4446 1551
imp 4489 83
all 4490
imp 4491 83
imp 4488 4492
imp 4484 4493
= 1632 443
imp 4495 83
all 4496
imp 4497 83
+ 1230 1
+ 443 5
= 4499 4500
imp 4501 83
all 4502
imp 4503 83
imp 107 4504
imp 4498 4505
all 4506
= 3847 111
imp 4508 83
all 4509
imp 4510 83
+ 735 17
+ 4512 1
= 4513 134
imp 4514 83
all 4515
imp 4516 83
imp 107 4517
imp 4511 4518
all 4519
all 4520
spec 143 17 928
spec 4521 17 4522
spec 4507 111 4523
spec 4494 1 4524
spec 91 17 928
mp 4480 4525 4526
= 573 5
imp 4528 83
all 4529
imp 4530 83
imp 191 4488
imp 4531 4532
spec 567 111 928
spec 4533 1 4534
+ 132 573
= 582 4536
imp 4537 83
all 4538
imp 4539 83
imp 4540 83
all 4541
imp 4542 83
imp 4543 2876
imp 2876 4543
imp 4545 83
imp 4544 4546
+ 1230 738
= 737 4548
imp 4549 83
all 4550
imp 4551 83
imp 4552 83
all 4553
imp 4554 83
imp 4555 4531
imp 4531 4555
imp 4557 83
imp 4556 4558
imp 4559 83
+ 217 1487
= 3454 4561
imp 4562 83
all 4563
imp 4564 83
imp 4565 83
all 4566
imp 4567 83
= 738 5
imp 4569 83
all 4570
imp 4571 83
imp 4568 4572
imp 4572 4568
imp 4574 83
imp 4573 4575
imp 4576 83
all 4577
spec 618 111 928
spec 4578 17 4579
spec 4560 1 4580
mp 4544 928 928
intro 4582
intro 4583
mp 4547 4581 4584
intro 4585
dne 4586
= 1 134
refl 25
law 4589
subst 4588 25 5 928 4590
subst 3310 5 25 4591 928
mp 4543 4587 4592
mp 2876 4535 4593
mp 191 4594 928
mp 4264 4527 4595
mp 4444 4476 4596
= 134 1
imp 4598 4454
spec 109 25 928
spec 4599 5 4600
mp 104 4601 928
mp 4440 4597 4602
intro 4603
= 111 1
imp 4605 83
imp 2514 4606
spec 188 17 928
spec 4607 5 4608
mp 2377 4609 928
= 3692 1
= 3692 112
subst 236 1 0 928 2316
refl 3681
law 4614
subst 4612 0 1 4613 4615
subst 4611 25 5 928 4616
= 1 3692
subst 4618 3681 17 3683 4615
subst 4605 3681 5 4617 4619
mp 37 4610 4620
intro 4621
mp 191 4604 4622
mp 4436 928 4623
intro 4624
gen 4625
mp 106 4432 4626
intro 4627
dne 4628
intro 4629
intro 4630
gen 4631
gen 4632
gen 4633
mp 629 4409 4634
intro 4635
imp 2883 2876
spec 322 17 928
spec 4637 1 4638
+ 217 324
+ 3692 326
= 4640 4641
imp 4642 83
all 4643
imp 4644 83
imp 4645 83
all 4646
imp 4647 83
+ 572 570
+ 3681 573
= 4649 4650
imp 4651 83
all 4652
imp 4653 83
imp 4654 83
all 4655
imp 4656 83
= 650 2680
imp 4658 83
all 4659
imp 4660 83
imp 4661 83
all 4662
imp 4663 83
imp 4657 4664
+ 569 736
+ 572 738
= 4666 4667
imp 4668 83
all 4669
imp 4670 83
imp 4671 83
all 4672
imp 4673 83
imp 4674 2422
all 4675
+ 569 1485
+ 572 1487
= 4677 4678
imp 4679 83
all 4680
imp 4681 83
imp 4682 83
all 4683
imp 4684 83
= 3272 3462
imp 4686 83
all 4687
imp 4688 83
imp 4689 83
all 4690
imp 4691 83
imp 4685 4692
all 4693
all 4694
spec 594 17 928
spec 4695 1 4696
spec 4676 0 4697
spec 4665 5 4698
+ 1271 570
= 4700 651
imp 4701 83
all 4702
imp 4703 83
imp 4704 83
all 4705
imp 4706 83
+ 5 0
= 1 3681
add0 5
law 4710
refl 4708
law 4712
subst 4709 4708 5 4711 4713
refl 8
law 4715
spec 4309 8 4320
mp 611 4717 928
subst 4308 8 8 4716 4718
subst 4707 5 4708 4714 4719
mp 4648 4699 4720
mp 2567 4639 4721
intro 4722
mp 612 928 4723
= 4640 336
imp 4725 83
all 4726
imp 4727 83
imp 4728 83
all 4729
imp 4730 83
+ 1271 573
= 2579 4732
imp 4733 83
all 4734
imp 4735 83
imp 4736 83
all 4737
imp 4738 83
imp 4707 4739
spec 4318 8 4319
spec 4740 5 4741
+ 126 0
+ 4743 573
= 2579 4744
imp 4745 83
all 4746
imp 4747 83
imp 4748 83
all 4749
imp 4750 83
imp 4664 4657
imp 2422 4674
all 4753
imp 4692 4685
all 4755
all 4756
spec 599 17 928
spec 4757 1 4758
spec 4754 0 4759
spec 4752 5 4760
spec 2884 1 2885
mp 297 4762 928
mp 2567 4761 4763
subst 4751 8 8 4716 4764
subst 4707 4708 5 4711 4765
mp 4731 4742 4766
intro 4767
mp 613 4724 4768
intro 4769
gen 4770
gen 4771
gen 4772
mp 619 4636 4773
intro 4774
= 325 2560
imp 4776 83
all 4777
imp 4778 83
imp 4779 83
all 4780
imp 4781 83
* 111 0
+ 17 4783
= 4784 309
imp 4785 83
all 4786
imp 4787 83
spec 4780 0 928
= 3743 2334
spec 4786 1 928
= 4784 1
= 147 1
* 1 17
+ 0 147
= 1 4795
= 4795 1
+ 0 4794
spec 3 4794 928
= 4795 2
* 1 111
= 285 4801
spec 66 17 928
spec 4802 1 4803
refl 2334
law 4805
subst 4800 70 4794 4804 4806
subst 4797 4798 4794 4799 4807
subst 4796 2334 4794 4808 4806
subst 4793 4794 2334 4809 4804
= 1 147
refl 70
law 4812
subst 4811 70 5 928 4813
subst 216 70 2334 4810 4814
= 4784 25
mul0 17
law 4817
refl 3743
law 4819
subst 4816 2964 0 4818 4820
subst 4792 4708 5 4711 4821
subst 4792 5 2334 4815 4822
mp 4790 4791 4823
intro 4824
mp 4788 4789 4825
intro 4826
mp 4782 928 4827
intro 4828
gen 4829
mp 319 928 4830
intro 4831
dne 4832
intro 4833
gen 4834
gen 4835
mp 603 4775 4836
intro 4837
+ 1666 736
+ 1519 738
= 4839 4840
imp 4841 83
all 4842
imp 4843 83
imp 4844 83
all 4845
imp 4846 83
+ 126 735
+ 4848 1485
+ 4445 1487
= 4849 4850
imp 4851 83
all 4852
imp 4853 83
imp 4854 83
all 4855
imp 4856 83
= 1689 4840
imp 4858 83
all 4859
imp 4860 83
spec 4855 5 928
spec 4859 1 928
= 1689 1
= 1 1560
= 1560 1
subst 4866 1518 1514 1559 1568
subst 4865 574 1514 4867 1567
subst 1763 1514 574 4868 1768
subst 1774 582 583 928 1776
subst 1760 1742 574 4869 4870
= 1 1759
subst 4872 1741 1620 1778 1776
subst 4864 1665 1620 1688 1693
subst 4864 1620 1741 4873 4874
subst 4864 1741 574 4871 4875
mp 575 4863 4876
intro 4877
mp 4861 4862 4878
intro 4879
mp 4857 928 4880
intro 4881
gen 4882
mp 586 928 4883
intro 4884
dne 4885
mp 4847 928 4886
intro 4887
gen 4888
mp 589 928 4889
intro 4890
dne 4891
intro 4892
gen 4893
gen 4894
gen 4895
gen 4896
mp 600 4838 4897
intro 4898
subst 4866 1514 1742 1769 4867
subst 4864 574 1742 4900 928
= 1 1689
subst 4902 571 1620 4874 1692
subst 1760 1620 571 4903 1778
subst 1760 571 1742 4901 4904
mp 1743 1758 4905
mp 584 1740 4906
intro 4907
mp 1738 1739 4908
intro 4909
mp 1734 928 4910
intro 4911
gen 4912
mp 577 928 4913
intro 4914
dne 4915
mp 746 928 4916
intro 4917
gen 4918
mp 580 928 4919
intro 4920
dne 4921
intro 4922
gen 4923
gen 4924
gen 4925
gen 4926
mp 595 4899 4927
intro 4928
+ 147 1
= 4930 17
imp 4931 83
all 4932
imp 4933 83
= 112 147
imp 4935 83
all 4936
imp 4937 83
= 127 145
imp 4939 83
all 4940
imp 4941 83
= 146 5
imp 4943 83
all 4944
imp 4945 83
imp 4946 4264
imp 4942 4947
= 1632 17
imp 4949 83
all 4950
imp 4951 83
imp 107 4488
imp 4952 4953
all 4954
spec 124 17 928
spec 4955 70 4956
spec 4948 5 4957
= 127 324
imp 4959 83
all 4960
imp 4961 83
imp 351 4962
spec 563 17 928
spec 4963 1 4964
spec 3185 1 3186
spec 96 1 928
mp 96 4966 4967
subst 190 0 1 928 2956
mp 190 928 4969
intro 4970
mp 2291 4968 4971
mp 351 4965 4972
mp 4938 4958 4973
imp 4793 4946
spec 109 70 928
spec 4975 5 4976
mp 317 4977 928
mp 4934 4974 4978
intro 4979
= 147 285
subst 4981 1 0 928 4813
subst 4793 2964 0 4818 4982
subst 216 70 0 4983 4814
mp 392 928 4984
intro 4985
mp 191 4980 4986
mp 116 928 4987
intro 4988
gen 4989
mp 319 928 4990
intro 4991
dne 4992
intro 4993
intro 4994
gen 4995
gen 4996
mp 568 4929 4997
intro 4998
* 17 51
+ 5000 1
= 5001 69
imp 5002 83
all 5003
imp 5004 83
= 25 5000
imp 5006 83
all 5007
imp 5008 83
* 111 51
= 112 5010
imp 5011 83
all 5012
imp 5013 83
+ 5010 1
= 5015 5
imp 5016 83
all 5017
imp 5018 83
imp 5019 120
imp 5014 5020
* 5 51
spec 4426 5022 4427
spec 5021 59 5023
= 5 5022
imp 216 120
spec 109 5 928
spec 5026 5022 5027
= 1 5000
spec 53 5 928
refl 5022
law 5031
subst 5029 5022 5 5030 5032
mp 5025 5028 5033
mp 5009 5024 5034
= 25 17
imp 5036 83
all 5037
imp 5038 83
= 5015 147
imp 5040 83
all 5041
imp 5042 83
imp 351 5043
imp 4480 5044
= 146 324
imp 5046 83
all 5047
imp 5048 83
imp 107 5049
imp 4484 5050
all 5051
= 1632 111
imp 5053 83
all 5054
imp 5055 83
+ 3019 1
= 5057 147
imp 5058 83
all 5059
imp 5060 83
imp 107 5061
imp 5056 5062
all 5063
all 5064
spec 156 5 928
spec 5065 5 5066
spec 5052 51 5067
spec 5045 1 5068
spec 91 5 928
mp 5039 5069 5070
mp 351 5071 928
mp 5005 5035 5072
intro 5073
gen 5074
gen 5075
mp 564 4999 5076
intro 5077
= 377 126
imp 5079 83
imp 376 5080
imp 5081 83
imp 5082 83
all 5083
imp 5084 83
imp 5085 83
all 5086
imp 5087 83
imp 351 5088
spec 389 5 928
spec 5089 1 5090
mp 351 5091 4972
imp 508 83
all 5093
imp 5094 83
imp 2628 1968
= 2634 443
imp 5097 83
all 5098
imp 5099 83
imp 5100 83
imp 401 5101
imp 5102 83
imp 2633 5103
imp 5104 83
imp 5096 5105
imp 5106 83
imp 5107 83
all 5108
imp 5109 83
spec 5108 1 928
imp 407 5107
imp 699 2467
= 723 735
imp 5114 83
all 5115
imp 5116 83
imp 5117 83
imp 478 5118
imp 5119 83
imp 705 5120
imp 5121 83
imp 5113 5122
imp 5123 83
imp 483 5124
all 5125
= 377 735
imp 5127 83
imp 376 5128
imp 5129 83
= 1 735
imp 391 5131
= 497 1484
imp 5133 83
all 5134
imp 5135 83
imp 5136 83
imp 376 5137
imp 5138 83
imp 397 5139
imp 5140 83
imp 5132 5141
imp 5142 83
imp 5130 5143
all 5144
all 5145
spec 551 111 928
spec 5146 17 5147
spec 5126 5 5148
spec 5112 1 5149
mp 381 5150 928
mp 508 5111 5151
intro 5152
mp 5110 928 5153
intro 5154
gen 5155
mp 383 928 5156
intro 5157
dne 5158
mp 5095 928 5159
intro 5160
gen 5161
mp 386 5092 5162
intro 5163
dne 5164
mp 555 928 5165
intro 5166
= 5 5
imp 190 5168
+ 59 17
= 5170 17
imp 5171 83
all 5172
imp 5173 83
imp 5174 83
imp 185 5175
imp 5176 83
imp 351 5177
imp 5178 83
imp 5169 5179
imp 5180 83
spec 553 5 928
intro 3661
mp 5169 928 5183
spec 2292 1 2293
mp 351 5185 928
mp 2290 5186 4613
intro 5187
dne 5188
intro 5189
mp 5178 5184 5190
intro 5191
mp 5181 5182 5192
intro 5193
mp 555 928 5194
intro 5195
mp 191 5167 5196
intro 5197
dne 5198
gen 5199
gen 5200
mp 557 5078 5201
intro 5202
spec 2292 17 2293
= 228 167
imp 5205 83
all 5206
imp 5207 83
imp 185 351
imp 5208 5209
spec 2519 192 2520
spec 5210 17 5211
spec 2527 1 2528
mp 96 5213 4967
mp 232 5212 5214
mp 376 928 928
intro 5216
intro 5217
mp 380 928 5218
intro 5219
dne 5220
mp 376 5215 5221
mp 397 5204 5222
refl 17
law 5224
subst 495 17 0 928 5225
mp 3230 5223 5226
intro 5227
dne 5228
intro 5229
mp 496 928 5230
mp 376 928 5221
spec 499 5 928
mp 378 928 928
intro 5234
intro 5235
mp 380 928 5236
intro 5237
dne 5238
mp 378 5233 5239
intro 5240
mp 501 5232 5241
intro 5242
intro 5243
mp 505 5231 5244
intro 5245
intro 5246
gen 5247
gen 5248
gen 5249
gen 5250
mp 552 5203 5251
intro 5252
= 4930 126
imp 5254 83
imp 401 5255
imp 5256 83
imp 5257 83
all 5258
imp 5259 83
imp 397 5260
imp 5261 83
imp 2609 5262
imp 5263 83
imp 5264 83
all 5265
= 377 443
imp 5267 83
imp 376 5268
imp 5269 83
imp 5270 83
all 5271
imp 5272 83
imp 424 5273
imp 5274 83
imp 420 5275
imp 5276 83
imp 5277 83
all 5278
imp 5279 83
spec 432 17 928
spec 5280 5 5281
= 325 2592
imp 5283 83
all 5284
imp 5285 83
imp 5286 83
all 5287
imp 5288 83
spec 5287 1 928
+ 111 2964
= 3744 5291
spec 538 0 928
= 308 1
+ 147 17
= 5295 1
+ 126 4783
= 1 5297
= 5297 1
= 5297 127
refl 5291
law 5301
subst 5300 2964 0 4818 5302
subst 5299 3692 111 3694 5303
subst 5298 5291 111 5304 5302
= 146 443
imp 5306 83
imp 478 5307
imp 5308 83
imp 5309 83
all 5310
imp 5311 83
imp 2633 5312
imp 5313 83
imp 2932 5314
imp 5315 83
imp 5107 5254
imp 5316 5317
imp 699 392
= 5057 735
imp 5320 83
imp 2764 5321
imp 5322 83
imp 5323 83
all 5324
imp 5325 83
imp 705 5326
imp 5327 83
imp 5319 5328
imp 5329 83
imp 5124 480
imp 5330 5331
all 5332
= 403 1484
imp 5334 83
imp 401 5335
imp 5336 83
imp 5337 83
all 5338
imp 5339 83
imp 397 5340
imp 5341 83
imp 393 5342
imp 5343 83
imp 5143 5127
imp 5344 5345
all 5346
all 5347
spec 520 111 928
spec 5348 17 5349
spec 5333 1 5350
spec 5318 5 5351
mp 5264 5352 928
mp 771 5353 928
subst 5296 111 5291 5305 5354
+ 4794 5
= 1 5295
= 5295 42
refl 524
law 5359
subst 5358 70 4794 4804 5360
subst 5357 524 5356 5361 5360
+ 5 4794
spec 15 5 928
spec 4282 4794 5364
= 308 25
refl 3744
law 5367
subst 5366 70 4794 4804 5368
subst 5294 5363 5356 5365 5369
subst 5294 5356 524 5362 5370
subst 5294 524 5291 5355 5371
mp 5292 5293 5372
intro 5373
mp 540 5290 5374
intro 5375
mp 5289 928 5376
intro 5377
gen 5378
mp 5266 5282 5379
intro 5380
dne 5381
intro 5382
gen 5383
gen 5384
gen 5385
mp 547 5253 5386
intro 5387
imp 2628 391
+ 469 1
= 5390 443
imp 5391 83
imp 478 5392
imp 5393 83
imp 5394 83
all 5395
imp 5396 83
imp 2633 5397
imp 5398 83
imp 5389 5399
imp 5400 83
imp 5107 407
imp 5401 5402
imp 2633 5403
imp 5124 483
imp 5330 5405
imp 705 5406
all 5407
imp 5143 5130
imp 5344 5409
imp 397 5410
all 5411
all 5412
spec 514 111 928
spec 5413 17 5414
spec 5408 5 5415
spec 5404 1 5416
mp 397 5417 3237
mp 414 5418 928
mp 508 5419 928
mp 380 5420 5236
intro 5421
dne 5422
mp 378 928 5423
intro 5424
+ 402 5
= 5426 1
spec 3 1 928
= 5426 13
= 402 1
= 402 4794
refl 69
law 5432
subst 5431 17 0 928 5433
subst 5430 682 0 3696 5434
refl 377
law 5436
subst 5429 69 0 5435 5437
subst 5427 2 1 5428 5438
subst 5427 1 111 3248 5439
mp 378 928 5440
intro 5441
mp 2990 5425 5442
intro 5443
dne 5444
intro 5445
intro 5446
gen 5447
gen 5448
gen 5449
gen 5450
mp 521 5388 5451
intro 5452
mp 411 928 928
intro 5454
intro 5455
mp 413 928 5456
intro 5457
dne 5458
mp 397 5459 928
= 5426 126
imp 5461 83
imp 2381 5462
imp 5463 83
* 443 126
+ 5465 1
= 5466 735
imp 5467 83
imp 2764 5468
imp 5469 83
imp 948 83
imp 4605 5471
+ 469 5
= 5473 443
imp 5474 83
imp 709 5475
imp 5476 83
+ 5465 17
= 5478 735
imp 5479 83
imp 3284 5480
imp 5481 83
imp 3029 3080
imp 5482 5483
= 442 1484
imp 5485 83
all 5486
imp 5487 83
* 735 443
+ 5489 111
= 5490 1484
imp 5491 83
imp 5488 5492
imp 5493 83
= 443 5
imp 5495 4606
imp 5496 83
imp 3052 5497
imp 5494 5498
all 5499
* 1484 735
+ 5501 17
= 5502 2777
imp 5503 83
imp 3063 5504
imp 5505 83
= 735 5
imp 5507 484
imp 5508 83
imp 3078 5509
imp 5506 5510
all 5511
all 5512
spec 3109 111 3126
spec 5513 5 5514
spec 5500 1 5515
spec 5484 17 5516
mp 5477 5517 928
mp 3002 5518 928
mp 948 928 928
intro 5520
intro 5521
mp 5472 5519 5522
intro 5523
dne 5524
subst 5470 5 17 5525 928
intro 5526
mp 3002 5527 3142
mp 474 928 5528
intro 5529
gen 5530
mp 2995 928 5531
intro 5532
dne 5533
intro 5534
mp 2996 5535 3156
intro 5536
mp 2381 5537 3164
intro 5538
mp 2633 3177 928
mp 2999 5539 5540
intro 5541
mp 404 928 928
intro 5543
intro 5544
mp 406 928 5545
intro 5546
dne 5547
mp 404 5542 5548
intro 5549
mp 401 928 928
intro 5551
intro 5552
mp 406 928 5553
intro 5554
dne 5555
mp 401 5550 5556
intro 5557
mp 407 5558 928
mp 5464 928 5559
intro 5560
gen 5561
mp 409 5460 5562
intro 5563
dne 5564
intro 5565
intro 5566
intro 5567
gen 5568
gen 5569
gen 5570
gen 5571
mp 515 5453 5572
intro 5573
= 443 192
imp 5575 83
all 5576
spec 352 126 928
spec 2516 126 2521
mp 2506 5579 2531
intro 3140
intro 5581
mp 473 928 5582
intro 5583
dne 5584
mp 468 5580 5585
mp 705 5578 5586
= 126 17
imp 215 83
imp 5588 5589
imp 5590 83
= 442 6
imp 5592 83
all 5593
imp 5594 83
* 192 126
+ 5596 111
= 5597 735
imp 5598 83
imp 5595 5599
imp 5600 83
* 192 17
+ 5602 5
= 5603 735
imp 5604 83
imp 172 5605
imp 5606 83
= 112 443
imp 5608 83
all 5609
imp 5610 83
= 3847 5
imp 5612 83
all 5613
imp 5614 83
= 8 735
imp 5616 83
all 5617
imp 5618 83
imp 5619 3053
imp 5615 5620
spec 213 126 928
spec 5621 17 5622
= 464 167
imp 5624 83
all 5625
imp 5626 83
* 6 111
+ 5628 17
= 5629 1484
+ 58 126
= 5631 1484
= 8 126
imp 5633 83
all 5634
imp 5635 83
imp 5632 5636
imp 5630 5637
imp 5627 5638
= 442 354
imp 5640 83
all 5641
imp 5642 83
* 167 5
+ 5644 111
= 5645 2777
* 167 1
+ 5647 443
= 5648 2777
imp 5649 203
imp 5646 5650
imp 5643 5651
all 5652
= 3014 441
imp 5654 83
all 5655
imp 5656 83
* 354 5
+ 5658 126
= 5659 3085
+ 359 17
= 5661 3085
imp 5662 203
imp 5660 5663
imp 5657 5664
all 5665
all 5666
= 450 3110
= 453 3110
imp 5669 203
imp 5668 5670
imp 448 5671
all 5672
all 5673
all 5674
v n11
= 450 5676
= 453 5676
imp 5678 203
imp 5677 5679
imp 448 5680
all 5681
all 5682
all 5683
all 5684
spec 462 735 928
spec 5685 1 5686
spec 5675 5 5687
spec 5667 111 5688
spec 5653 17 5689
spec 5639 126 5690
mp 172 5691 928
mp 5604 5692 928
mp 5598 5693 928
mp 5056 5623 5694
= 3014 167
imp 5696 83
all 5697
imp 5698 83
* 6 443
+ 5700 126
= 5701 1484
+ 58 17
= 5703 1484
imp 5704 5619
imp 5702 5705
imp 5699 5706
= 3037 354
imp 5708 83
all 5709
imp 5710 83
+ 5644 443
= 5712 2777
+ 5647 111
= 5714 2777
imp 5715 203
imp 5713 5716
imp 5711 5717
all 5718
s 1484
+ 5720 1
= 5721 441
imp 5722 83
all 5723
imp 5724 83
+ 5658 735
= 5726 3085
imp 5727 5663
imp 5725 5728
all 5729
all 5730
spec 5675 111 5687
spec 5731 5 5732
spec 5719 126 5733
spec 5707 17 5734
mp 5595 5735 928
mp 5598 5736 928
mp 5604 5737 928
mp 5611 5695 5738
mp 5588 928 5739
+ 5596 5
= 5597 5741
= 1541 42
imp 5743 5588
= 1633 13
imp 5745 5495
all 5746
spec 46 111 928
spec 5747 5 5748
spec 5744 5596 5749
= 5701 1
= 1484 1
= 5629 5703
refl 126
law 5754
subst 2467 126 17 5739 5755
refl 5603
law 5757
subst 5753 17 126 5756 5758
= 1 5629
subst 5760 5603 735 928 5758
subst 5752 5603 5741 5759 5761
subst 5751 735 5741 5762 928
mp 5742 5750 5763
mp 215 5740 5764
intro 5765
intro 5766
mp 5604 928 928
intro 5768
intro 5769
mp 5606 928 5770
intro 5771
dne 5772
mp 5604 5767 5773
intro 5774
mp 172 928 928
intro 5776
intro 5777
mp 5606 928 5778
intro 5779
dne 5780
mp 172 5775 5781
intro 5782
+ 4801 17
= 5784 1484
imp 5785 83
imp 4268 5786
imp 5787 83
subst 5788 443 192 928 928
mp 5607 5783 5789
intro 5790
mp 5598 928 928
intro 5792
intro 5793
mp 5600 928 5794
intro 5795
dne 5796
mp 5598 5791 5797
intro 5798
mp 5595 928 928
intro 5800
intro 5801
mp 5600 928 5802
intro 5803
dne 5804
mp 5595 5799 5805
intro 5806
= 3014 5
imp 5808 83
all 5809
imp 5810 83
+ 1513 126
= 5812 1484
imp 5813 83
imp 5811 5814
imp 5815 83
subst 5816 443 192 928 928
mp 5601 5807 5817
mp 5591 928 5818
intro 5819
gen 5820
mp 5577 5587 5821
intro 5822
dne 5823
intro 5824
intro 5825
gen 5826
gen 5827
gen 5828
gen 5829
gen 5830
gen 5831
mp 494 5574 5832
intro 5833
* 444 17
+ 5835 126
s 5836
+ 5837 1
= 5838 5836
imp 5839 83
all 5840
imp 5841 83
spec 180 450 928
* 444 5
+ 5844 111
+ 5845 1
= 5846 5836
imp 5847 83
all 5848
imp 5849 83
= 5838 5845
imp 5851 83
all 5852
imp 5853 83
* 3036 111
+ 5855 443
s 5856
+ 5857 1
* 3036 17
+ 5859 126
= 5858 5860
imp 5861 83
all 5862
imp 5863 83
+ 5860 1
= 5865 5
imp 5866 83
all 5867
imp 5868 83
= 5858 5
imp 5870 83
all 5871
imp 5872 83
imp 5869 5873
imp 5864 5874
* 5720 126
+ 5876 735
s 5877
+ 5878 1
= 5879 17
imp 5880 83
all 5881
imp 5882 83
= 5879 5
imp 5884 83
all 5885
imp 5886 83
imp 107 5887
imp 5883 5888
all 5889
s 450
spec 124 5891 928
spec 5890 453 5892
spec 5875 450 5893
+ 5835 444
+ 5895 1
= 5896 5845
imp 5897 83
all 5898
imp 5899 83
= 5838 5895
imp 5901 83
all 5902
imp 5903 83
+ 5855 3036
= 5858 5905
imp 5906 83
all 5907
imp 5908 83
+ 5905 1
= 5910 5
imp 5911 83
all 5912
imp 5913 83
imp 5914 5873
imp 5909 5915
+ 449 441
spec 5890 5917 5892
spec 5916 453 5918
+ 5835 441
+ 5920 1
= 5921 5895
imp 5922 83
all 5923
imp 5924 83
= 5838 5920
imp 5926 83
all 5927
imp 5928 83
+ 5855 444
= 5858 5930
imp 5931 83
all 5932
imp 5933 83
+ 5930 1
= 5935 5
imp 5936 83
all 5937
imp 5938 83
imp 5939 5873
imp 5934 5940
+ 449 354
spec 5890 5942 5892
spec 5941 5917 5943
= 5891 5942
= 5837 1
imp 5946 5873
spec 109 5891 928
spec 5947 5942 5948
= 1 5920
addS 449 111
law 5951
refl 5942
law 5953
subst 5950 5942 5891 5952 5954
mp 5945 5949 5955
mp 5929 5944 5956
+ 5835 1
= 5958 5835
imp 5959 83
all 5960
imp 5961 83
+ 5855 1
= 5963 5855
imp 5964 83
all 5965
imp 5966 83
+ 5855 5
= 5935 5968
imp 5969 83
all 5970
imp 5971 83
imp 5811 5972
imp 5967 5973
+ 5876 1
= 5975 5876
imp 5976 83
all 5977
imp 5978 83
+ 5876 17
+ 5980 1
+ 5876 5
= 5981 5982
imp 5983 83
all 5984
imp 5985 83
imp 107 5986
imp 5979 5987
all 5988
s 2777
* 5990 443
+ 5991 1
= 5992 111
imp 5993 83
all 5994
imp 5995 83
+ 5991 17
+ 5997 1
= 5998 134
imp 5999 83
all 6000
imp 6001 83
imp 107 6002
imp 5996 6003
all 6004
all 6005
spec 143 449 928
spec 6006 449 6007
spec 5989 354 6008
spec 5974 441 6009
spec 91 449 928
mp 5962 6010 6011
mp 448 6012 928
mp 5925 5957 6013
mp 5904 5919 6014
+ 5844 1
= 6016 5845
imp 6017 83
all 6018
imp 6019 83
= 5896 5844
imp 6021 83
all 6022
imp 6023 83
= 5910 5859
imp 6025 83
all 6026
imp 6027 83
+ 5859 1
= 6029 5
imp 6030 83
all 6031
imp 6032 83
imp 6033 5914
imp 6028 6034
+ 5876 5720
+ 6036 1
= 6037 17
imp 6038 83
all 6039
imp 6040 83
= 6037 5
imp 6042 83
all 6043
imp 6044 83
imp 107 6045
imp 6041 6046
all 6047
spec 124 5917 928
spec 6048 452 6049
spec 6035 453 6050
* 444 167
+ 6052 1
= 6053 5844
imp 6054 83
all 6055
imp 6056 83
= 5896 6052
imp 6058 83
all 6059
imp 6060 83
* 3036 354
= 5910 6062
imp 6063 83
all 6064
imp 6065 83
+ 6062 1
= 6067 5
imp 6068 83
all 6069
imp 6070 83
imp 6071 5914
imp 6066 6072
* 441 6
spec 6048 6074 6049
spec 6073 452 6075
= 5917 6074
= 5895 1
imp 6078 5914
spec 109 5917 928
spec 6079 6074 6080
= 1 6052
mulS 441 5
law 6083
refl 6074
law 6085
subst 6082 6074 5917 6084 6086
mp 6077 6081 6087
mp 6061 6076 6088
= 3014 444
imp 6090 83
all 6091
imp 6092 83
= 3037 3036
imp 6094 83
all 6095
imp 6096 83
* 3036 5
= 6067 6098
imp 6099 83
all 6100
imp 6101 83
imp 4268 6102
imp 6097 6103
= 5721 5720
imp 6105 83
all 6106
imp 6107 83
* 5720 17
+ 6109 1
* 5720 5
= 6110 6111
imp 6112 83
all 6113
imp 6114 83
imp 107 6115
imp 6108 6116
all 6117
+ 5990 1
= 6119 111
imp 6120 83
all 6121
imp 6122 83
* 5990 17
+ 6124 1
= 6125 147
imp 6126 83
all 6127
imp 6128 83
imp 107 6129
imp 6123 6130
all 6131
all 6132
spec 156 441 928
spec 6133 441 6134
spec 6118 6 6135
spec 6104 1 6136
spec 91 441 928
mp 6093 6137 6138
mp 185 6139 928
mp 6057 6089 6140
mp 6024 6051 6141
= 453 453
spec 6018 17 928
refl 453
law 6145
mp 6143 6144 6146
intro 6147
mp 6020 6142 6148
mp 5900 6015 6149
mp 5854 5894 6150
= 453 450
= 5845 1
imp 6153 5869
spec 109 453 928
spec 6154 450 6155
= 1 5836
refl 450
law 6158
subst 6157 450 443 928 6159
subst 6153 443 450 6160 928
mp 6152 6156 6161
mp 5850 6151 6162
mp 5842 5843 6163
intro 6164
imp 203 83
spec 439 1 928
spec 438 5 6167
mp 6166 6168 928
mp 185 6165 6169
intro 6170
dne 6171
intro 6172
intro 6173
intro 6174
gen 6175
gen 6176
gen 6177
gen 6178
gen 6179
gen 6180
mp 463 5834 6181
intro 6182
imp 236 83
spec 209 1 928
spec 208 5 6185
imp 4393 4233
spec 205 5 928
spec 6187 1 6188
mp 199 6189 928
mp 203 6186 6190
spec 5026 1 5027
subst 236 1 5 928 2316
mp 103 6192 6193
mp 107 928 6194
intro 6195
mp 6184 6191 6196
intro 6197
gen 6198
gen 6199
mp 440 6183 6200
intro 6201
imp 5266 83
imp 483 83
all 6204
imp 6205 83
imp 2633 6206
imp 6207 83
imp 2629 6208
imp 6209 83
imp 6210 83
all 6211
imp 6212 83
spec 6211 5 928
imp 407 5401
imp 483 5330
all 6216
imp 5130 5344
all 6218
all 6219
spec 418 111 928
spec 6220 17 6221
spec 6217 5 6222
spec 6215 1 6223
mp 381 6224 928
mp 414 6214 6225
intro 6226
mp 6213 928 6227
intro 6228
gen 6229
mp 383 928 6230
intro 6231
dne 6232
mp 6203 928 6233
intro 6234
gen 6235
mp 386 5092 6236
intro 6237
dne 6238
mp 431 928 6239
intro 6240
imp 190 2905
+ 2960 1
= 6243 17
imp 6244 83
imp 437 6245
imp 6246 83
imp 6247 83
all 6248
imp 6249 83
imp 351 6250
imp 6251 83
imp 6242 6252
imp 6253 83
spec 429 0 928
mp 6242 928 2957
mp 6251 6256 5190
intro 6257
mp 6254 6255 6258
intro 6259
mp 431 928 6260
intro 6261
mp 191 6241 6262
intro 6263
dne 6264
gen 6265
gen 6266
mp 433 6202 6267
intro 6268
mp 393 928 5230
spec 408 1 928
mp 381 6271 928
intro 6272
intro 6273
mp 411 6270 6274
intro 6275
intro 6276
gen 6277
gen 6278
gen 6279
gen 6280
mp 419 6269 6281
intro 6282
spec 352 1 928
mp 351 6284 928
imp 5260 83
all 6286
imp 6287 83
imp 5273 83
all 6289
imp 6290 83
subst 522 5 192 928 3661
= 7 167
imp 6293 83
all 6294
imp 6295 83
+ 5647 5
= 6297 126
imp 6298 83
all 6299
imp 6300 83
imp 6301 83
imp 6296 6302
imp 6303 83
imp 6304 83
all 6305
spec 371 1 928
spec 370 17 6307
= 7 441
imp 6309 83
all 6310
imp 6311 83
+ 5658 1
= 6313 443
imp 6314 83
imp 6312 6315
imp 6316 83
imp 6317 83
all 6318
imp 6319 83
imp 6320 83
all 6321
imp 6322 83
= 7 444
imp 6324 83
all 6325
imp 6326 83
+ 449 1
= 6328 735
imp 6329 83
imp 6327 6330
imp 6331 83
imp 6332 83
all 6333
imp 6334 83
imp 6335 83
all 6336
imp 6337 83
spec 6336 1 928
= 168 354
imp 6340 83
all 6341
imp 6342 83
imp 6343 6299
imp 6344 83
spec 6318 5 928
mp 6343 928 928
mp 6298 6347 928
intro 6348
mp 6345 6346 6349
intro 6350
mp 6320 6339 6351
intro 6352
mp 6338 928 6353
intro 6354
gen 6355
mp 6300 928 6356
intro 6357
dne 6358
intro 6359
mp 6301 928 928
intro 6361
intro 6362
mp 6303 928 6363
intro 6364
dne 6365
mp 6301 6360 6366
intro 6367
mp 6296 928 928
intro 6369
intro 6370
mp 6303 928 6371
intro 6372
dne 6373
mp 6296 6368 6374
intro 6375
mp 6304 6376 928
mp 6323 928 6377
intro 6378
gen 6379
mp 6306 6308 6380
intro 6381
dne 6382
subst 6291 192 5 6292 6383
mp 6288 928 6384
intro 6385
gen 6386
mp 195 6285 6387
intro 6388
dne 6389
intro 6390
gen 6391
gen 6392
mp 390 6283 6393
intro 6394
= 360 167
imp 6396 83
all 6397
imp 6398 83
imp 6399 83
imp 358 6400
imp 6401 83
imp 6402 83
all 6403
imp 6404 83
imp 370 6405
all 6406
= 6297 0
imp 6408 83
all 6409
imp 6410 83
imp 6411 83
imp 6296 6412
imp 6413 83
imp 6414 83
all 6415
imp 6416 83
ind 370
+ 58 0
= 6419 0
imp 6420 83
all 6421
imp 6422 83
imp 6423 83
imp 232 6424
imp 6425 83
spec 6415 0 928
spec 232 1 928
mp 232 928 6428
* 192 0
+ 6430 0
= 6431 0
spec 6421 0 928
* 6 0
+ 6434 0
= 6435 1
mul0 192
law 6437
add0 6430
law 6439
subst 6436 6430 0 6438 6440
mp 6432 6433 6441
intro 6442
mp 6423 6429 6443
intro 6444
mp 6426 6427 6445
intro 6446
mp 6417 6418 6447
+ 452 5
= 6449 354
imp 6450 83
all 6451
imp 6452 83
imp 6453 83
imp 6312 6454
imp 6455 83
imp 6456 83
all 6457
imp 6458 83
mp 364 928 928
intro 6460
intro 6461
mp 366 928 6462
intro 6463
dne 6464
* 444 1
+ 6466 5
= 6467 441
imp 6468 83
all 6469
imp 6470 83
imp 6471 83
imp 6327 6472
imp 6473 83
imp 6474 83
all 6475
imp 6476 83
= 6 354
imp 6478 83
s 167
+ 6480 1
= 6481 441
imp 6482 83
all 6483
imp 6484 83
+ 452 167
= 6486 354
imp 6487 83
all 6488
imp 6489 83
imp 6490 83
imp 6485 6491
imp 6492 83
spec 6475 6 928
= 168 441
imp 6495 83
all 6496
imp 6497 83
= 167 1
imp 6499 83
s 354
+ 6501 1
= 6502 5
imp 6503 83
all 6504
imp 6505 83
imp 6500 6506
imp 4268 6507
spec 209 6 928
spec 6508 354 6509
mp 6498 6510 928
mp 6479 6511 928
mp 6485 928 6512
+ 359 6
= 6514 167
spec 6488 1 928
+ 449 167
= 6517 1
s 360
+ 449 17
s 6520
= 6521 192
refl 6519
law 6523
subst 6522 360 17 928 6524
addS 359 5
law 6526
subst 6518 6519 167 6525 6527
mp 6515 6516 6528
intro 6529
mp 6490 6513 6530
intro 6531
mp 6493 6494 6532
intro 6533
mp 6477 928 6534
intro 6535
+ 452 0
= 6537 354
imp 6538 83
all 6539
imp 6540 83
imp 6541 83
imp 2510 6542
imp 6543 83
spec 6475 0 928
spec 232 111 928
mp 2510 928 6546
* 354 192
+ 6548 0
= 6549 167
spec 6539 192 928
+ 6074 0
= 6552 1
+ 359 354
= 5917 1
+ 64 1
+ 64 167
= 6556 6557
= 1 441
= 1 167
refl 6
law 6561
subst 6560 6 354 928 6562
refl 354
law 6564
subst 6559 354 6 6563 6565
+ 58 6
refl 6567
law 6568
subst 6558 6 354 6566 6569
subst 6555 6514 167 6528 6570
mulS 354 1
law 6572
add0 6548
law 6574
subst 6553 6548 6554 6573 6575
subst 6553 6554 167 6571 6576
mp 6550 6551 6577
intro 6578
mp 6541 6547 6579
intro 6580
mp 6544 6545 6581
intro 6582
mp 6477 928 6583
intro 6584
mp 6479 6536 6585
intro 6586
dne 6587
mp 6477 928 6588
intro 6589
gen 6590
mp 363 6465 6591
intro 6592
dne 6593
intro 6594
mp 358 928 928
intro 6596
intro 6597
mp 366 928 6598
intro 6599
dne 6600
mp 358 6595 6601
mp 6459 928 6602
intro 6603
gen 6604
mp 369 928 6605
intro 6606
dne 6607
intro 6608
gen 6609
mp 6407 6448 6610
gen 6611
mp 372 6395 6612
intro 6613
spec 197 1 928
mp 191 6615 5188
intro 6616
gen 6617
mp 353 6614 6618
intro 6619
= 650 4301
imp 6621 83
all 6622
imp 6623 83
imp 6624 83
all 6625
imp 6626 83
= 1510 3311
imp 6628 83
all 6629
imp 6630 83
imp 6631 83
all 6632
imp 6633 83
spec 6632 1 928
= 327 325
spec 6622 5 928
+ 126 3019
= 1 6638
refl 325
law 6640
subst 6639 325 327 928 6641
mp 6636 6637 6642
intro 6643
mp 6624 6635 6644
intro 6645
mp 6634 928 6646
intro 6647
gen 6648
mp 330 928 6649
intro 6650
dne 6651
mp 6627 928 6652
intro 6653
gen 6654
mp 333 928 6655
intro 6656
dne 6657
intro 6658
gen 6659
gen 6660
gen 6661
mp 347 6620 6662
intro 6663
= 326 111
imp 6665 83
all 6666
imp 6667 83
+ 111 145
= 326 6669
imp 6670 83
all 6671
imp 6672 83
= 326 145
imp 6674 83
all 6675
imp 6676 83
= 573 1551
imp 6678 83
all 6679
imp 6680 83
= 573 126
imp 6682 83
all 6683
imp 6684 83
imp 6681 6685
imp 4531 6686
= 738 18
imp 6688 83
all 6689
imp 6690 83
= 738 17
imp 6692 83
all 6693
imp 6694 83
imp 6691 6695
imp 4572 6696
all 6697
spec 306 111 928
spec 6698 17 6699
spec 6687 147 6700
= 147 147
spec 6675 5 928
refl 147
law 6704
mp 6702 6703 6705
intro 6706
mp 6677 6701 6707
= 285 308
spec 6671 1 928
= 324 1
= 1 6669
refl 308
law 6713
subst 6712 308 309 928 6714
+ 0 324
= 1 6716
= 6716 1
+ 0 4801
spec 3 4801 928
= 6716 2
* 1 126
= 326 6722
spec 66 111 928
spec 6723 1 6724
refl 309
law 6726
subst 6721 285 4801 6725 6727
subst 6718 6719 4801 6720 6728
subst 6717 309 4801 6729 6727
subst 6711 4801 309 6730 6725
subst 6711 309 308 6715 6731
mp 6709 6710 6732
intro 6733
mp 6673 6708 6734
mp 6668 928 6735
intro 6736
gen 6737
mp 312 928 6738
intro 6739
dne 6740
mp 289 928 6741
intro 6742
gen 6743
mp 315 928 6744
intro 6745
dne 6746
intro 6747
gen 6748
gen 6749
mp 323 6664 6750
intro 6751
= 285 4330
imp 6753 83
all 6754
imp 6755 83
= 326 17
imp 6757 83
all 6758
imp 6759 83
= 326 18
imp 6761 83
all 6762
imp 6763 83
imp 6764 2876
imp 6760 6765
= 573 17
imp 6767 83
all 6768
imp 6769 83
= 573 18
imp 6771 83
all 6772
imp 6773 83
imp 6774 4531
imp 6770 6775
all 6776
spec 301 17 928
spec 6777 1 6778
spec 6766 5 6779
mp 297 6780 928
spec 4282 1 5364
subst 2876 8 13 6782 928
mp 6756 6781 6783
intro 6784
intro 6785
gen 6786
gen 6787
gen 6788
mp 307 6752 6789
intro 6790
= 326 217
imp 6792 83
all 6793
= 573 111
imp 6795 83
all 6796
imp 6797 83
+ 1271 1
= 6799 126
imp 6800 83
all 6801
imp 6802 83
spec 86 126 928
subst 4572 0 17 5226 6804
intro 6805
= 112 0
imp 6807 83
all 6808
imp 6809 83
spec 283 17 928
+ 0 126
= 1548 6812
imp 6813 83
all 6814
imp 6815 83
+ 0 5
= 1552 6817
imp 6818 83
all 6819
imp 6820 83
= 127 0
imp 6822 83
all 6823
imp 6824 83
imp 6821 6825
+ 4500 1
= 6827 18
imp 6828 83
all 6829
imp 6830 83
imp 6831 4952
all 6832
spec 165 17 928
spec 6833 0 6834
spec 6826 111 6835
= 6799 6812
imp 6837 83
all 6838
imp 6839 83
= 1548 1271
imp 6841 83
all 6842
imp 6843 83
= 4446 1296
imp 6845 83
all 6846
imp 6847 83
+ 1296 1
= 6849 5
imp 6850 83
all 6851
imp 6852 83
imp 6853 4458
imp 6848 6854
+ 0 111
spec 4473 217 4474
spec 6855 6856 6857
= 572 217
= 1519 1
imp 6860 4458
spec 109 572 928
spec 6861 217 6862
= 1 1271
refl 217
law 6865
subst 6864 217 572 1571 6866
mp 6859 6863 6867
mp 6844 6858 6868
= 127 6812
imp 6870 83
all 6871
imp 6872 83
= 6849 443
imp 6874 83
all 6875
imp 6876 83
imp 4488 6853
imp 6877 6878
+ 735 443
+ 6880 1
= 6881 17
imp 6882 83
all 6883
imp 6884 83
= 6881 5
imp 6886 83
all 6887
imp 6888 83
imp 107 6889
imp 6885 6890
all 6891
spec 124 217 928
spec 6892 111 6893
spec 6879 6856 6894
mp 6803 6895 928
= 111 6856
imp 3030 4488
spec 109 111 928
spec 6898 6856 6899
= 1 6812
spec 3 111 928
refl 6856
law 6903
subst 6901 6856 111 6902 6904
mp 6897 6900 6905
mp 6873 6896 6906
mp 6840 6869 6907
mp 6816 6836 6908
mp 6810 6811 6909
mp 391 6806 6910
intro 6911
= 3025 126
imp 6913 83
all 6914
imp 6915 83
= 6799 570
imp 6917 83
all 6918
imp 6919 83
= 6849 1496
imp 6921 83
all 6922
imp 6923 83
+ 1496 1
= 6925 5
imp 6926 83
all 6927
imp 6928 83
imp 6929 6853
imp 6924 6930
spec 6892 326 6893
spec 6931 111 6932
= 217 326
= 1271 1
imp 6935 6853
spec 109 217 928
spec 6936 326 6937
= 1 570
refl 326
law 6940
subst 6939 326 217 928 6941
mp 6934 6938 6942
mp 6920 6933 6943
= 5057 126
imp 6945 83
all 6946
imp 6947 83
= 3025 3019
imp 6949 83
all 6950
imp 6951 83
= 6925 3042
imp 6953 83
all 6954
imp 6955 83
+ 3042 1
= 6957 5
imp 6958 83
all 6959
imp 6960 83
imp 6961 6929
imp 6956 6962
+ 1749 1
= 6964 17
imp 6965 83
all 6966
imp 6967 83
= 6964 5
imp 6969 83
all 6970
imp 6971 83
imp 107 6972
imp 6968 6973
all 6974
spec 124 326 928
spec 6975 324 6976
spec 6963 111 6977
= 3847 735
imp 6979 83
all 6980
imp 6981 83
= 6925 736
imp 6983 83
all 6984
imp 6985 83
imp 107 6986
imp 6982 6987
= 4093 1484
imp 6989 83
all 6990
imp 6991 83
+ 3806 1
= 6993 1485
imp 6994 83
all 6995
imp 6996 83
imp 107 6997
imp 6992 6998
all 6999
= 4148 111
imp 7001 83
all 7002
imp 7003 83
+ 3803 1
= 7005 147
imp 7006 83
all 7007
imp 7008 83
imp 107 7009
imp 7004 7010
all 7011
all 7012
spec 156 126 928
spec 7013 126 7014
spec 7000 1 7015
spec 6988 5 7016
spec 91 126 928
mp 4498 7017 7018
mp 203 7019 6190
mp 6952 6978 7020
= 324 111
= 3019 1
imp 7023 6961
spec 109 324 928
spec 7024 111 7025
mp 7022 7026 928
mp 6948 7021 7027
mp 6916 6944 7028
mp 6803 6912 7029
mp 6798 928 7030
intro 7031
= 738 126
imp 7033 83
all 7034
imp 7035 83
spec 7034 1 928
= 4301 1271
= 1569 1541
= 736 126
imp 7039 7040
+ 1 3806
= 7042 13
= 3806 5
imp 7043 7044
all 7045
spec 46 573 928
spec 7046 111 7047
spec 7041 126 7048
= 737 1
+ 3019 573
+ 3042 736
= 7052 1
* 443 25
* 735 134
= 7055 1
= 7055 738
refl 7054
law 7058
subst 7057 25 5 928 7059
subst 7056 570 1271 928 7060
= 1 7055
* 735 112
+ 3042 738
= 7063 7064
* 1484 8
+ 1485 1487
= 7066 7067
all 7068
spec 74 443 928
spec 7069 17 7070
spec 7065 1 7071
subst 7062 7054 7051 7072 7059
subst 7053 7054 1271 7061 7073
= 737 1569
= 1 3042
refl 3019
law 7077
subst 7076 3019 126 928 7078
refl 4301
law 7080
subst 7075 126 3019 7079 7081
subst 7050 7051 1271 7074 7082
mp 7038 7049 7083
mp 6795 7037 7084
intro 7085
mp 7036 928 7086
intro 7087
gen 7088
mp 106 928 7089
intro 7090
dne 7091
mp 6798 928 7092
intro 7093
mp 199 7032 7094
intro 7095
dne 7096
mp 6798 928 7097
intro 7098
gen 7099
mp 6794 928 7100
intro 7101
dne 7102
mp 6760 928 7103
intro 7104
gen 7105
mp 288 928 7106
intro 7107
dne 7108
intro 7109
intro 7110
gen 7111
gen 7112
gen 7113
mp 302 6791 7114
intro 7115
spec 213 1 928
spec 212 0 7117
mp 282 7118 928
mp 96 7119 4967
intro 7120
gen 7121
mp 284 7116 7122
intro 7123
spec 1846 1 928
= 855 1
subst 522 5 264 928 3661
* 2203 1
* 2203 5
= 7129 1
+ 55 55
* 51 5
+ 7132 7132
= 7133 1
+ 1 55
+ 5 7132
= 7136 8
spec 56 1 928
refl 7135
law 7139
subst 7137 55 1 7138 7140
+ 1 7132
= 7133 7142
refl 7131
law 7144
subst 7143 55 1 7138 7145
subst 7134 7135 264 7141 7146
= 7128 7131
+ 51 5
* 7149 1
+ 55 59
= 7150 7151
all 7152
spec 80 51 928
spec 7153 51 7154
spec 7148 1 7155
subst 7130 7131 264 7147 7156
= 855 64
refl 246
law 7159
subst 7158 234 2203 2217 7160
subst 7126 7128 264 7157 7161
subst 7126 264 5 7127 7162
mp 269 7125 7163
intro 7164
mp 1848 928 7165
intro 7166
gen 7167
mp 267 928 7168
intro 7169
dne 7170
intro 7171
mp 273 928 7172
spec 866 1 928
= 1 855
subst 7175 246 5 928 7160
subst 216 246 264 7162 7176
mp 265 7174 7177
intro 7178
mp 868 928 7179
intro 7180
gen 7181
mp 271 928 7182
intro 7183
dne 7184
intro 7185
mp 274 7173 7186
intro 7187
gen 7188
mp 278 7124 7189
intro 7190
imp 927 83
all 7192
imp 7193 83
spec 212 51 7117
spec 226 1 928
spec 225 51 7196
mp 255 928 928
intro 7198
intro 7199
mp 257 928 7200
intro 7201
dne 7202
spec 232 51 928
mp 241 7203 7204
mp 245 928 928
intro 7206
intro 7207
mp 253 7205 7208
intro 7209
dne 7210
mp 245 7197 7211
mp 7194 7195 7212
mp 351 7213 4972
intro 7214
intro 7215
gen 7216
gen 7217
mp 263 7191 7218
intro 7219
gen 5214
mp 233 7220 7221
intro 7222
+ 995 1
= 7224 911
imp 7225 83
all 7226
imp 7227 83
= 1552 18
imp 7229 83
all 7230
imp 7231 83
imp 7232 4423
all 7233
spec 165 5 928
spec 7234 1 7235
spec 163 51 7236
= 168 911
imp 7238 83
all 7239
imp 7240 83
= 7224 167
imp 7242 83
all 7243
imp 7244 83
+ 998 1
= 7246 354
imp 7247 83
all 7248
imp 7249 83
= 7246 5
imp 7251 83
all 7252
imp 7253 83
imp 4268 7254
imp 7250 7255
+ 1 51
+ 1012 1
= 7258 17
imp 7259 83
all 7260
imp 7261 83
= 7258 5
imp 7263 83
all 7264
imp 7265 83
imp 107 7266
imp 7262 7267
all 7268
spec 124 911 928
spec 7269 6 7270
spec 7256 7257 7271
= 911 6
= 995 1
imp 7274 7254
spec 109 911 928
spec 7275 6 7276
spec 4282 51 5364
s 4708
s 3681
= 7280 192
refl 7279
law 7282
subst 7281 4708 5 4711 7283
addS 5 0
law 7285
subst 7274 7279 6 7284 7286
refl 911
law 7288
subst 996 911 6 7287 7289
subst 6499 911 7149 7278 7290
subst 6560 6 7149 7291 6562
subst 7274 7149 6 7292 7278
mp 7273 7277 7293
mp 7245 7272 7294
= 7 911
imp 7296 83
all 7297
imp 7298 83
imp 185 4268
imp 5627 7300
spec 4277 192 4278
spec 7301 7257 7302
mp 172 7303 928
= 192 7257
= 6 1
imp 7306 185
spec 109 192 928
spec 7307 7257 7308
= 1 911
spec 15 1 928
spec 14 51 7311
refl 7257
law 7313
subst 7310 7257 228 7312 7314
= 911 1
s 2224
= 7279 192
add0 1
law 7319
refl 7317
law 7321
subst 7318 2224 1 7320 7322
addS 1 0
law 7324
subst 7316 7317 192 7323 7325
subst 7310 7257 192 7326 7314
subst 7306 7257 228 7312 7327
subst 7306 228 7257 7315 7328
mp 7305 7309 7329
mp 7299 7304 7330
mp 7241 7295 7331
mp 7228 7237 7332
intro 7333
gen 7334
gen 7335
mp 227 7223 7336
intro 7337
= 572 25
refl 4330
law 7340
subst 7339 17 1 928 7341
= 1271 1601
subst 7343 111 5 928 6866
subst 6935 4330 8 7342 7344
intro 7345
intro 7346
gen 7347
gen 7348
gen 7349
gen 7350
mp 224 7338 7351
intro 7352
spec 4277 1 4278
spec 4332 5 7354
imp 484 4268
imp 120 7356
spec 209 5 928
spec 7357 1 7358
mp 107 7359 928
mp 186 7360 928
mp 185 7355 7361
mp 203 7362 928
mp 4357 4358 7363
intro 7364
dne 7365
intro 7366
intro 7367
gen 7368
gen 7369
mp 214 7353 7370
intro 7371
mp 191 6615 928
= 442 111
imp 7374 83
all 7375
imp 7376 83
spec 7375 1 928
+ 441 5
= 7379 1
= 1 132
refl 134
law 7382
subst 7381 134 17 928 7383
subst 495 17 134 7384 5225
= 7379 127
+ 51 1601
+ 111 192
+ 126 6
= 1 7389
= 7389 1
+ 111 228
+ 126 7149
= 7393 1
+ 51 112
+ 51 1551
= 7396 228
spec 1542 1 1543
refl 7395
law 7399
subst 7397 112 1601 7398 7400
+ 126 228
+ 51 127
= 7402 7403
+ 443 8
+ 5 1632
= 7405 7406
all 7407
spec 34 111 928
spec 7408 51 7409
spec 7404 1 7410
subst 7394 7395 7387 7401 7411
= 7389 127
refl 7388
law 7414
subst 7413 192 228 7328 7415
subst 7391 7392 7387 7412 7416
subst 7390 7388 7387 7417 7415
+ 51 111
+ 7419 1
+ 51 126
+ 7421 5
= 7422 1
+ 7421 1
= 7424 7403
+ 7149 1
+ 51 8
= 7426 7427
all 7428
spec 23 51 928
spec 7429 111 7430
spec 7425 1 7431
subst 7423 7395 7387 7401 7432
= 7379 13
= 441 1
spec 1542 51 1543
= 1 1012
= 1012 1
s 3692
s 4743
= 7440 192
refl 7439
law 7442
subst 7441 3692 111 3694 7443
addS 111 0
law 7445
subst 7438 7439 354 7444 7446
refl 998
law 7448
subst 7437 998 354 7447 7449
subst 7435 998 7419 7436 7450
refl 464
law 7452
subst 7434 354 7419 7451 7453
subst 7380 7420 7387 7433 7454
subst 7380 7387 7388 7418 7455
subst 7386 192 5 6292 7456
subst 7380 134 17 7385 7457
mp 2374 7378 7458
intro 7459
mp 7377 928 7460
intro 7461
gen 7462
mp 195 7373 7463
intro 7464
dne 7465
mp 2377 928 7466
intro 7467
= 111 112
subst 7469 0 1 4613 4619
subst 4605 25 5 928 7470
mp 37 928 7471
intro 7472
dne 7473
mp 2377 928 7474
intro 7475
mp 191 7468 7476
intro 7477
dne 7478
mp 2377 928 7479
intro 7480
gen 7481
mp 106 928 7482
intro 7483
dne 7484
intro 7485
intro 7486
gen 7487
gen 7488
mp 210 7372 7489
intro 7490
imp 185 83
= 8 167
imp 7493 83
all 7494
imp 7495 83
imp 7492 7496
all 7497
imp 205 7498
all 7499
imp 96 83
imp 7501 282
all 7502
ind 205
mp 96 928 4967
intro 7505
dne 7506
intro 7507
gen 7508
mp 7503 7504 7509
= 25 354
imp 7511 83
all 7512
imp 7513 83
= 8 441
imp 7515 83
all 7516
imp 7517 83
spec 174 1 928
spec 173 17 7519
imp 4264 83
imp 7521 5636
spec 7522 1 928
imp 4264 5595
spec 174 17 928
spec 7524 1 7525
mp 120 7526 928
subst 2514 192 5 6292 7527
mp 2377 928 7528
intro 7529
mp 4393 7523 7530
mp 4233 7520 7531
subst 7518 192 5 6292 7532
mp 7514 928 7533
intro 7534
gen 7535
mp 195 7373 7536
intro 7537
dne 7538
mp 7496 928 7539
intro 7540
= 8 354
imp 7542 83
all 7543
imp 7544 83
spec 96 6 928
subst 7545 0 1 4613 7546
mp 7496 928 7547
intro 7548
mp 191 7541 7549
intro 7550
dne 7551
intro 7552
gen 7553
intro 7554
gen 7555
mp 7500 7510 7556
mp 206 7491 7557
intro 7558
= 192 0
imp 7560 83
= 6 192
imp 7562 83
all 7563
imp 7564 83
imp 7561 7565
imp 197 7566
all 7567
imp 2905 83
= 0 192
imp 7570 83
all 7571
imp 7572 83
imp 7569 7573
ind 197
mp 2905 928 2956
intro 7576
dne 7577
intro 7578
mp 7574 7575 7579
= 192 192
spec 7563 1 928
refl 192
law 7583
mp 7581 7582 7584
intro 7585
intro 7586
intro 7587
gen 7588
mp 7568 7580 7589
mp 198 7559 7590
intro 7591
mp 185 7355 928
spec 109 1 928
spec 108 5 7594
mp 236 7595 3662
mp 203 7593 7596
mp 4357 4358 7597
intro 7598
intro 7599
gen 7600
gen 7601
mp 189 7592 7602
intro 7603
nz 1
law 7605
+ 5 192
= 7607 4708
+ 1 6
= 7609 2224
= 6 0
imp 7610 7611
+ 1 167
= 7613 13
= 167 5
imp 7614 7615
all 7616
spec 46 192 928
spec 7617 0 7618
spec 7612 5 7619
+ 17 6
= 7621 1
+ 167 5
= 7623 1
subst 7624 5 4708 4714 928
+ 51 13
= 1 7623
+ 51 17
+ 7628 5
= 7629 1
+ 51 18
= 7631 228
refl 7427
law 7633
subst 7632 8 13 6782 7634
+ 7628 1
+ 51 25
= 7636 7637
spec 7429 5 7430
spec 7638 1 7639
subst 7630 7427 7626 7635 7640
= 7623 13
refl 7
law 7643
subst 7642 6 7149 7291 7644
subst 7624 7426 7626 7641 7645
subst 7627 7 7626 7646 7644
+ 5 228
+ 17 7149
= 7649 1
+ 17 228
= 7651 7637
+ 111 8
+ 5 112
= 7653 7654
all 7655
spec 34 5 928
spec 7656 51 7657
spec 7652 1 7658
subst 7650 7427 7626 7635 7659
= 7621 25
refl 7607
law 7662
subst 7661 192 228 7328 7663
subst 7622 7648 7626 7660 7664
subst 7622 7626 7 7647 7665
subst 7622 7 4708 7625 7666
mp 7608 7620 7667
mp 7560 7606 7668
mp 83 928 7669
intro 7670
gen 7671
mp 178 928 7672
intro 7673
dne 7674
intro 7675
gen 7676
mp 181 7604 7677
intro 7678
spec 5625 1 928
+ 354 5
= 7681 192
subst 522 5 25 4591 3661
= 7681 1
+ 51 42
s 25
s 134
= 1 7687
= 7687 1
+ 42 51
+ 630 51
= 7691 1
+ 1 7628
= 7648 7427
spec 34 1 928
spec 33 51 7695
spec 7694 17 7696
+ 1 995
+ 5 998
= 7699 8
spec 3892 51 3893
refl 7698
law 7702
subst 7700 995 7628 7701 7703
= 4359 7654
spec 23 1 928
spec 22 17 7706
spec 7705 51 7707
subst 7692 7698 7693 7704 7708
subst 7692 7693 7685 7697 7709
s 42
= 1 7691
+ 42 0
s 7713
+ 630 0
s 7715
= 7716 192
add0 42
law 7718
refl 7714
law 7720
subst 7717 7713 42 7719 7721
addS 42 0
law 7723
subst 7692 7714 7711 7722 7724
refl 7690
law 7726
subst 7712 7690 7711 7725 7727
= 7687 192
refl 7686
law 7730
subst 7729 25 42 3894 7731
subst 7689 7711 7690 7728 7732
subst 7689 7690 7685 7710 7733
subst 7688 7686 7685 7734 7731
+ 7419 5
= 7736 1
+ 51 134
= 7738 228
refl 7637
law 7740
subst 7739 25 42 3894 7741
= 7420 7395
spec 7429 17 7430
spec 7743 1 7744
subst 7737 7637 7685 7742 7745
= 7681 13
= 354 1
= 998 1
= 7439 192
refl 7280
law 7751
subst 7750 3681 17 3683 7752
addS 17 0
law 7754
subst 7749 7280 167 7753 7755
refl 995
law 7757
subst 1010 995 167 7756 7758
subst 7748 995 7628 7701 7759
refl 168
law 7761
subst 7747 167 7628 7760 7762
subst 7684 7636 7685 7746 7763
subst 7684 7685 7686 7735 7764
subst 7682 25 5 7683 7765
mp 169 7680 7766
intro 7767
mp 5627 928 7768
intro 7769
gen 7770
mp 106 928 7771
intro 7772
dne 7773
intro 7774
gen 7775
gen 7776
mp 175 7679 7777
intro 7778
spec 129 1 928
+ 112 5
= 7781 18
= 1552 112
= 1551 111
imp 7783 7784
= 4499 8
= 1230 5
imp 7786 7787
all 7788
spec 40 112 928
spec 7789 17 7790
spec 7785 5 7791
+ 1551 17
= 7793 1
+ 1 630
+ 132 5
= 1 7796
= 7796 1
+ 569 5
= 7799 1
+ 5 1601
spec 7656 1 7657
spec 32 111 7802
+ 17 1551
= 7804 25
refl 7654
law 7806
subst 7805 112 1601 7398 7807
+ 17 127
= 4368 7809
= 158 7653
all 7811
spec 23 5 928
spec 7812 111 7813
spec 7810 1 7814
subst 7800 7654 7801 7808 7815
subst 7800 7801 7795 7803 7816
= 7796 13
refl 158
law 7819
subst 7818 134 630 4183 7820
subst 7798 4359 7795 7817 7821
subst 7797 158 7795 7822 7820
+ 1601 5
+ 4238 17
= 7825 1
+ 1 134
+ 5 132
= 7828 8
refl 7827
law 7830
subst 7829 134 630 4183 7831
+ 4238 1
= 7833 1530
spec 22 111 7706
spec 7834 5 7835
subst 7826 7827 7795 7832 7836
= 7793 42
refl 7781
law 7839
subst 7838 112 1601 7398 7840
subst 7794 7824 7795 7837 7841
subst 7794 7795 158 7823 7842
subst 7794 158 18 928 7843
mp 7782 7792 7844
mp 113 7780 7845
intro 7846
mp 131 928 7847
intro 7848
gen 7849
mp 161 928 7850
intro 7851
dne 7852
intro 7853
gen 7854
gen 7855
gen 7856
mp 166 7779 7857
intro 7858
* 443 111
+ 7860 1
= 7861 145
imp 7862 83
all 7863
imp 7864 83
* 735 126
+ 7866 1
= 7867 7860
imp 7868 83
all 7869
imp 7870 83
* 5 111
+ 7872 326
+ 7860 7873
= 7874 145
spec 7869 7873 928
* 17 126
+ 7877 64
+ 7866 7878
= 7879 4801
= 1 4512
refl 4500
law 7882
subst 7881 4500 126 928 7883
subst 2467 126 4500 7884 5755
* 4512 5
+ 7877 7886
+ 7866 7887
* 4512 1
= 7888 7889
= 1 1551
refl 112
law 7892
subst 7891 112 17 928 7893
subst 495 17 112 7894 5225
= 7888 1
* 111 443
+ 7872 7897
+ 1513 7898
+ 64 7899
* 4500 112
* 4512 1551
= 1 7902
= 7902 1
* 4245 1601
+ 17 735
* 7906 4238
= 7907 1
+ 64 7872
+ 1513 7897
+ 7909 7910
* 5 17
+ 7912 7877
* 126 735
+ 1520 7914
+ 7913 7915
= 7916 1
+ 7872 7910
+ 64 7918
+ 7877 7915
+ 7912 7920
+ 7912 1
= 7921 7922
+ 7877 1525
+ 7877 1
+ 1520 7925
= 7924 7926
+ 7897 8
+ 7897 1
+ 5 7929
= 7928 7930
all 7931
spec 34 7872 928
spec 7932 1513 7933
spec 7927 7897 7934
refl 7919
law 7936
subst 7923 7918 7899 7935 7937
+ 7913 1
+ 7912 7925
= 7939 7940
* 17 111
+ 7942 5
+ 7943 1
+ 7942 8
= 7944 7945
all 7946
spec 23 64 928
spec 7947 7872 7948
spec 7941 7910 7949
subst 7917 7919 7900 7938 7950
* 5 1601
* 443 1601
+ 7952 7953
* 17 4238
* 735 4238
+ 7955 7956
= 7957 1
+ 7909 7953
+ 7913 7956
= 7960 7939
= 7956 1
+ 573 7860
+ 736 7866
= 7964 1
+ 1513 7860
+ 1520 7866
= 7967 1525
spec 1563 111 1564
refl 7966
law 7970
subst 7968 7860 7897 7969 7971
+ 1 7866
= 7964 7973
refl 7963
law 7975
subst 7974 573 1513 1565 7976
subst 7965 7966 7910 7972 7977
* 735 8
+ 736 738
= 7979 7980
spec 7069 1 7070
spec 7981 111 7982
subst 7962 7963 7910 7978 7983
refl 7959
law 7985
subst 7961 7953 7910 7984 7986
+ 1 7956
= 7957 7988
= 7955 1
+ 59 7872
+ 69 7877
+ 1 7877
= 7992 7993
= 70 4794
spec 66 5 928
spec 7995 1 7996
refl 7991
law 7998
subst 7994 59 64 7997 7999
* 111 8
+ 147 285
= 8001 8002
all 8003
spec 74 5 928
spec 8004 1 8005
spec 72 111 8006
subst 7990 7991 7909 8000 8007
refl 7954
law 8009
subst 7989 7952 7909 8008 8010
subst 7958 7959 7911 7987 8011
* 7906 1
+ 70 738
= 8013 8014
* 134 1
+ 285 59
= 8016 8017
all 8018
spec 80 5 928
spec 8019 443 8020
spec 8015 1601 8021
subst 7908 7954 7911 8012 8022
subst 7908 7911 7900 7951 8023
* 4245 112
* 7906 1551
= 8026 8013
refl 8025
law 8028
subst 8027 112 1601 7398 8029
* 1 1551
= 7902 8031
spec 3964 5 3965
refl 7901
law 8034
subst 8032 4500 4245 8033 8035
subst 7904 8025 7905 8030 8036
subst 7904 7905 7900 8024 8037
subst 7903 7901 7900 8038 8035
+ 1513 7872
+ 64 8040
+ 7897 8041
+ 1520 7877
+ 7912 8043
+ 7914 8044
= 8045 1
+ 7897 8040
+ 64 8047
+ 7914 8043
+ 7912 8049
= 8050 7922
= 8049 1
+ 7897 7872
+ 1513 8053
+ 7914 7877
+ 1520 8055
= 8056 1525
+ 7914 1
+ 1 7914
= 8058 8059
spec 15 7897 928
spec 8060 7872 8061
refl 8054
law 8063
subst 8057 8053 7898 8062 8064
+ 7914 1525
+ 1520 8058
= 8066 8067
* 443 1484
+ 8069 8
+ 8069 1
+ 5 8071
= 8070 8072
all 8073
spec 34 7897 928
spec 8074 1513 8075
spec 8068 7872 8076
subst 8052 8054 7899 8065 8077
refl 8048
law 8079
subst 8051 8047 7899 8078 8080
+ 7914 7922
+ 7912 8058
= 8082 8083
spec 8074 64 8075
spec 8084 8040 8085
subst 8046 8048 7900 8081 8086
* 4500 1
+ 7872 8088
+ 7897 8089
+ 7914 7887
= 8091 8058
= 7887 1
+ 64 1513
+ 7872 8094
+ 7912 1520
+ 7877 8096
= 8097 1
+ 7872 1513
+ 64 8099
+ 7877 1520
+ 7912 8101
= 8102 7922
= 7925 7993
spec 15 7872 928
spec 8104 1513 8105
refl 8100
law 8107
subst 8103 8099 8040 8106 8108
+ 7877 7922
= 8110 7940
spec 7932 64 7933
spec 8111 1513 8112
subst 8098 8100 8041 8109 8113
= 7887 7925
= 7886 1
* 4245 1
* 7906 5
= 8118 1
+ 59 573
+ 69 736
= 8121 1
+ 64 573
+ 7912 736
= 8124 7922
refl 8123
law 8126
subst 8125 573 1513 1565 8127
= 8121 1569
refl 8120
law 8130
subst 8129 59 64 7997 8131
subst 8122 8123 8094 8128 8132
spec 8015 1 8021
subst 8119 8120 8094 8133 8134
= 7886 64
refl 8088
law 8137
subst 8136 4500 4245 8033 8138
subst 8116 8117 8094 8135 8139
refl 8089
law 8141
subst 8115 8088 8094 8140 8142
subst 8093 8095 8041 8114 8143
refl 8090
law 8145
subst 8092 8089 8041 8144 8146
+ 1 7887
= 7888 8148
+ 7860 8089
refl 8150
law 8151
subst 8149 7860 7897 7969 8152
subst 7896 8090 8042 8147 8153
subst 7896 8042 7900 8087 8154
subst 7896 7900 7901 8039 8155
subst 7890 112 17 7895 8156
subst 7880 4500 126 7885 8157
mp 7875 7876 8158
intro 8159
mp 7871 928 8160
intro 8161
gen 8162
mp 115 928 8163
intro 8164
dne 8165
mp 7865 928 8166
intro 8167
gen 8168
mp 130 928 8169
intro 8170
dne 8171
intro 8172
intro 8173
gen 8174
gen 8175
gen 8176
gen 8177
mp 157 7859 8178
intro 8179
+ 1473 1
= 8181 132
imp 8182 83
all 8183
imp 8184 83
+ 1483 1
= 8186 1473
imp 8187 83
all 8188
imp 8189 83
+ 1473 8
= 8191 132
spec 8188 8 928
+ 1483 18
= 8194 1601
= 8194 4513
= 8194 1
+ 5 1666
+ 1 8198
+ 4500 112
+ 4512 1551
= 1 8201
= 8201 1
+ 4245 1601
+ 7906 4238
= 8205 1
+ 1 1666
+ 5 8207
spec 32 1666 7802
+ 443 1601
+ 5 8210
+ 735 4238
+ 17 8212
= 8213 25
= 8212 1
+ 1 1473
+ 5 1483
= 8217 8
spec 3964 111 3965
refl 8216
law 8220
subst 8218 1473 1666 8219 8221
+ 1484 8
+ 5 4093
= 8223 8224
all 8225
spec 34 443 928
spec 8226 1 8227
spec 3849 111 8228
subst 8215 8216 8207 8222 8229
refl 8211
law 8231
subst 8214 8210 8207 8230 8232
+ 7906 1
+ 17 3847
= 8234 8235
spec 7812 443 7813
spec 8236 1601 8237
subst 8206 8211 8208 8233 8238
subst 8206 8208 8199 8209 8239
+ 4245 112
+ 7906 1551
= 8242 8234
refl 8241
law 8244
subst 8243 112 1601 7398 8245
+ 1 1551
= 8201 8247
refl 8200
law 8249
subst 8248 4500 4245 8033 8250
subst 8203 8241 8204 8246 8251
subst 8203 8204 8199 8240 8252
subst 8202 8200 8199 8253 8250
+ 1666 13
+ 4848 4330
= 8256 1
+ 1 4245
+ 111 8258
+ 5 7906
+ 126 8260
= 8261 1
+ 111 4245
+ 1 8263
+ 126 7906
+ 5 8265
= 8266 8
+ 126 25
= 8268 7809
spec 7408 5 7409
spec 8269 443 8270
refl 8264
law 8272
subst 8267 8263 8198 8271 8273
spec 7408 1 7409
spec 1531 4245 8275
subst 8262 8264 8199 8274 8276
+ 443 13
+ 111 8278
+ 735 4330
+ 126 8280
= 8281 127
= 8280 1
+ 1 4500
+ 5 4512
= 8285 8
refl 8284
law 8287
subst 8286 4500 4245 8033 8288
spec 3849 5 8228
subst 8283 8284 8258 8289 8290
refl 8279
law 8292
subst 8282 8278 8258 8291 8293
+ 4848 1
+ 126 3847
= 8295 8296
= 6827 7405
all 8298
spec 23 111 928
spec 8299 443 8300
spec 8297 13 8301
subst 8257 8279 8259 8294 8302
subst 8257 8259 8199 8277 8303
+ 1666 8
+ 4848 18
= 8306 8295
refl 8305
law 8308
subst 8307 8 13 6782 8309
+ 1 18
= 8194 8311
refl 8191
law 8313
subst 8312 1473 1666 8219 8314
subst 8197 8305 8255 8310 8315
subst 8197 8255 8199 8304 8316
subst 8197 8199 8200 8254 8317
subst 8196 112 17 7895 8318
subst 8195 4500 126 7885 8319
mp 8192 8193 8320
intro 8321
mp 8190 928 8322
intro 8323
gen 8324
mp 115 928 8325
intro 8326
dne 8327
mp 8185 928 8328
intro 8329
gen 8330
mp 130 928 8331
intro 8332
dne 8333
intro 8334
intro 8335
gen 8336
gen 8337
gen 8338
gen 8339
mp 144 8180 8340
intro 8341
= 1529 17
spec 5054 8 928
+ 443 18
= 8345 1
= 8345 13
= 1 1230
refl 1551
law 8349
subst 8348 1551 111 928 8350
refl 111
law 8352
subst 1968 111 1551 8351 8353
+ 1 4238
+ 1230 5
= 1 8356
= 8356 1
+ 4380 5
= 8359 1
+ 5 1541
spec 32 126 7802
+ 17 4500
= 8363 25
spec 1634 1 1635
refl 1530
law 8366
subst 8364 127 1541 8365 8367
+ 17 1632
= 4381 8369
spec 7812 126 7813
spec 8370 1 8371
subst 8360 1530 8361 8368 8372
subst 8360 8361 8355 8362 8373
= 8356 13
spec 1634 5 1635
refl 1552
law 8377
subst 8375 1551 4238 8376 8378
subst 8358 7833 8355 8374 8379
subst 8357 1552 8355 8380 8378
+ 126 13
+ 443 4330
= 8383 1
+ 5 1230
= 8385 8
refl 8247
law 8387
subst 8386 1551 4238 8376 8388
spec 3850 1 3851
spec 7407 5 8390
subst 8384 8247 8355 8389 8391
= 8345 1632
refl 1529
law 8394
subst 8393 8 13 6782 8395
subst 8346 8382 8355 8392 8396
subst 8346 8355 1552 8381 8397
subst 8347 1551 111 8354 8398
subst 8346 112 17 7895 8399
mp 8343 8344 8400
intro 8401
mp 5056 928 8402
intro 8403
gen 8404
mp 115 928 8405
intro 8406
dne 8407
mp 4423 928 8408
intro 8409
gen 8410
mp 115 928 8411
intro 8412
dne 8413
intro 8414
intro 8415
gen 8416
gen 8417
gen 8418
mp 125 8342 8419
intro 8420
= 4708 1
spec 105 0 928
= 3681 1
subst 8424 5 1 928 4711
mp 8422 8423 8425
intro 8426
intro 8427
gen 8428
gen 8429
mp 110 8421 8430
intro 8431
= 7257 192
spec 99 51 928
= 1 6
subst 8435 192 228 7328 7584
subst 7316 228 192 8436 7312
mp 8433 8434 8437
intro 8438
gen 8439
mp 102 8432 8440
intro 8441
spec 94 1 928
mp 3 8443 5428
intro 8444
gen 8445
mp 97 8442 8446
intro 8447
= 2224 1
spec 89 0 928
mp 8449 8450 7320
intro 8451
gen 8452
mp 92 8448 8453
intro 8454
* 1 0
= 8456 0
spec 84 0 928
mul0 1
law 8459
mp 8457 8458 8460
intro 8461
gen 8462
mp 87 8455 8463
intro 8464
* 217 5
= 8466 1
* 1 18
* 5 217
= 8469 1
+ 4794 64
+ 7872 7912
= 8472 1
+ 70 64
+ 147 7912
= 8475 4930
spec 66 1 928
spec 65 5 8477
refl 8474
law 8479
subst 8476 64 59 8478 8480
+ 1 7912
= 8472 8482
spec 65 17 8477
refl 8471
law 8485
subst 8483 4794 70 8484 8486
subst 8473 8474 77 8481 8487
* 5 112
+ 7872 59
= 8489 8490
spec 74 1 928
spec 73 17 8492
spec 8491 5 8493
subst 8470 8471 77 8488 8494
* 217 1
* 1 217
= 8496 8497
spec 66 18 928
spec 8498 1 8499
subst 8467 8468 77 8495 8500
gen 8501
gen 8502
gen 8503
mp 81 8465 8504
intro 8505
* 17 7607
* 17 192
+ 69 8508
= 8507 8509
imp 72 8510
all 8511
* 5 2224
+ 59 2960
= 8513 8514
ind 72
* 17 4708
= 8517 1
= 69 1
+ 59 0
+ 69 0
= 8521 377
= 1 2964
refl 2960
law 8524
subst 8523 2960 0 2972 8525
refl 8520
law 8527
subst 8522 0 2960 8526 8528
= 1 8521
add0 59
law 8531
subst 8530 8520 59 8532 8528
subst 8519 8520 8514 8529 8533
= 8517 70
refl 8513
law 8536
subst 8535 2224 1 7320 8537
subst 8518 59 8514 8534 8538
mp 8515 8516 8539
* 111 7621
= 8541 1
* 17 9
s 18
* 111 8544
= 8545 1
+ 68 17
* 111 18
+ 8548 111
= 8549 1
+ 71 17
+ 402 147
+ 8552 111
= 8553 1
+ 70 17
+ 69 8555
+ 147 111
+ 402 8557
= 8558 403
* 111 6
= 1 8560
mulS 17 1
law 8562
refl 8508
law 8564
subst 8561 8508 8555 8563 8565
refl 8556
law 8567
subst 8559 8555 8508 8566 8568
+ 8552 1
+ 402 4930
= 8570 8571
+ 5473 1
+ 469 8
= 8573 8574
all 8575
spec 23 69 928
spec 8576 70 8577
spec 8572 17 8578
subst 8554 8556 8509 8569 8579
= 8549 1601
refl 8547
law 8582
subst 8581 68 71 928 8583
subst 8550 8551 8509 8580 8584
mulS 17 8
law 8586
subst 8546 8547 8509 8585 8587
= 8541 285
addS 5 1
law 8590
refl 8507
law 8592
subst 8589 7607 9 8591 8593
subst 8542 8543 8509 8588 8594
intro 8595
gen 8596
mp 8512 8540 8597
gen 8598
gen 8599
mp 75 8506 8600
intro 8601
* 5 192
* 192 5
= 8603 8604
imp 65 8605
all 8606
= 8456 48
ind 65
= 2960 1
= 1 682
refl 48
law 8612
subst 8611 48 0 3685 8613
subst 8610 0 48 8614 8460
mp 8608 8609 8615
* 17 6
= 8617 1
+ 59 5
+ 69 17
= 8620 1
+ 64 5
* 6 17
= 1 8623
spec 62 1 928
spec 61 5 8625
refl 8604
law 8627
subst 8624 8604 8622 8626 8628
= 8620 42
refl 8619
law 8631
subst 8630 59 64 928 8632
subst 8621 8622 8604 8629 8633
mulS 5 1
law 8635
subst 8618 8619 8604 8634 8636
intro 8637
gen 8638
mp 8607 8616 8639
gen 8640
mp 67 8602 8641
intro 8642
* 6 192
+ 8603 192
= 8644 8645
imp 61 8646
all 8647
+ 8456 0
= 6430 8649
ind 61
= 6434 1
= 1 2961
add0 8456
law 8654
refl 8649
law 8656
subst 8653 8649 8456 8655 8657
= 1 2960
refl 8456
law 8660
subst 8659 8456 0 8460 8661
subst 2290 8456 8649 8658 8662
subst 8652 0 8649 8663 6438
mp 8650 8651 8664
* 167 6
= 8666 1
+ 5644 167
= 8668 1
+ 60 6
+ 69 5
+ 8671 167
= 8672 1
+ 60 5
s 8674
+ 8671 17
s 8676
= 8677 1
+ 8619 1
s 8679
+ 8620 5
s 8681
= 8682 1
+ 8619 192
+ 8620 6
= 8685 7609
= 1 8617
refl 8603
law 8688
subst 8687 8603 8619 8636 8689
refl 8684
law 8691
subst 8686 8619 8603 8690 8692
= 1 8685
addS 8619 1
law 8695
subst 8694 8684 8680 8696 8692
subst 8683 8684 8645 8693 8697
= 8677 192
+ 8671 1
+ 377 5
= 8700 8701
+ 5426 1
+ 403 5
= 8703 8704
all 8705
spec 29 59 928
spec 8706 1 8707
spec 8702 5 8708
refl 8675
law 8710
subst 8699 8674 8679 8709 8711
subst 8678 8680 8645 8698 8712
addS 60 5
law 8714
subst 8673 8675 8645 8713 8715
= 8668 7613
subst 8717 58 60 928 6569
subst 8669 8670 8645 8716 8718
mulS 6 1
law 8720
subst 8667 6567 8645 8719 8721
intro 8722
gen 8723
mp 8648 8665 8724
gen 8725
mp 63 8643 8726
intro 8727
* 51 192
= 8729 192
imp 56 8730
all 8731
* 51 0
= 8733 0
ind 56
mul0 51
law 8736
mp 8734 8735 8737
* 51 6
= 8739 1
+ 55 51
+ 7132 51
= 8742 1
+ 55 0
s 8744
+ 7132 0
s 8746
= 8747 1
s 55
s 7132
= 8750 192
refl 8749
law 8752
subst 8751 55 1 928 8753
= 8747 192
add0 55
law 8756
refl 8745
law 8758
subst 8755 8744 55 8757 8759
subst 8748 8749 192 8754 8760
addS 55 0
law 8762
subst 8743 8745 192 8761 8763
mulS 51 1
law 8765
subst 8740 8741 192 8764 8766
intro 8767
gen 8768
mp 8732 8738 8769
mp 57 8728 8770
intro 8771
= 5022 1
+ 8456 1
+ 2960 5
= 8775 1
= 8775 13
refl 8774
law 8778
subst 8777 8456 0 8460 8779
subst 8776 2 1 5428 8780
mulS 1 0
law 8782
subst 8773 8774 1 8781 8783
gen 8784
mp 54 8772 8785
intro 8786
* 0 192
= 8788 0
imp 49 8789
all 8790
* 0 0
= 8792 0
ind 49
mul0 0
law 8795
mp 8793 8794 8796
* 0 6
= 8798 1
+ 48 0
+ 682 0
= 8801 1
add0 48
law 8803
subst 8802 48 0 928 8804
mulS 0 1
law 8806
subst 8799 8800 0 8805 8807
intro 8808
gen 8809
mp 8791 8797 8810
mp 50 8787 8811
intro 8812
= 112 25
imp 8814 3000
= 127 8
imp 8816 938
all 8817
spec 40 17 928
spec 8818 5 8819
spec 8815 1 8820
= 630 1
spec 14 5 7311
subst 8822 13 8 8823 928
subst 4598 42 8 8824 3894
mp 36 8821 8825
intro 8826
gen 8827
gen 8828
gen 8829
mp 47 8813 8830
intro 8831
+ 17 192
= 8833 7607
imp 8834 37
imp 38 8835
all 8836
= 4708 2224
imp 8838 103
ind 38
subst 8424 2224 1 7320 928
subst 216 4708 1 8841 4714
intro 8842
mp 8839 8840 8843
= 7686 9
inj 25 8
law 8846
+ 111 6
= 8848 1
subst 8849 7607 9 8591 928
= 1 8848
addS 17 1
law 8852
refl 8833
law 8854
subst 8851 8833 7686 8853 8855
subst 7689 8833 9 8850 8856
mp 8845 8847 8857
mp 36 928 8858
intro 8859
intro 8860
gen 8861
mp 8837 8844 8862
gen 8863
gen 8864
mp 41 8832 8865
intro 8866
+ 111 18
= 8868 1
+ 217 5
= 8870 1
+ 4330 1
+ 17 112
= 620 8873
spec 7812 17 7813
spec 8874 1 8875
= 8870 13
refl 19
law 8878
subst 8877 18 4330 4340 8879
subst 8871 8872 31 8876 8880
= 1 8870
+ 217 1
+ 111 25
= 8883 8884
spec 1554 5 1555
spec 8885 1 8886
subst 8882 19 20 8887 8879
subst 8869 19 31 8881 8888
gen 8889
gen 8890
gen 8891
mp 35 8867 8892
intro 8893
+ 17 13
+ 134 17
= 1 8896
spec 1554 1 1555
spec 7811 5 8898
refl 26
law 8900
subst 8897 26 8895 8899 8901
= 8868 112
refl 20
law 8904
subst 8903 8 13 6782 8905
subst 8869 8895 26 8902 8906
subst 8871 20 26 8907 8887
gen 8908
gen 8909
gen 8910
mp 30 8894 8911
intro 8912
+ 18 192
+ 17 7607
= 8914 8915
imp 21 8916
all 8917
+ 8 0
+ 5 2224
= 8919 8920
ind 21
+ 18 0
= 8923 1
= 18 25
= 1 4708
refl 2224
law 8927
subst 8926 2224 1 7320 8928
subst 8925 1 2224 8929 4716
add0 8
law 8931
subst 8924 8 8920 8930 8932
mp 8921 8922 8933
+ 217 6
= 8935 1
s 19
s 8870
= 8938 1
s 20
s 8868
= 8941 1
+ 17 9
+ 111 8544
= 8944 112
= 1 7621
subst 8946 7607 9 8591 7663
refl 8943
law 8948
subst 8945 9 7607 8947 8949
= 1 8944
addS 17 8
law 8952
subst 8951 8943 8940 8953 8949
subst 8942 8943 8915 8950 8954
= 8938 192
refl 8937
law 8957
subst 8956 19 20 928 8958
subst 8939 8940 8915 8955 8959
addS 18 1
law 8961
subst 8936 8937 8915 8960 8962
intro 8963
gen 8964
mp 8918 8934 8965
gen 8966
gen 8967
mp 24 8913 8968
intro 8969
+ 192 5
= 7607 8971
imp 14 8972
all 8973
= 2224 2
ind 14
= 1 6817
refl 2
law 8978
subst 8977 2 1 5428 8979
subst 8422 1 2 8980 7320
mp 8975 8976 8981
= 8544 1
s 13
+ 6 17
= 1 8985
spec 11 1 928
spec 10 5 8987
refl 8971
law 8989
subst 8986 8971 8984 8988 8990
= 8544 192
refl 9
law 8993
subst 8992 8 13 928 8994
subst 8983 8984 8971 8991 8995
subst 7622 9 8971 8996 8591
intro 8997
gen 8998
mp 8974 8982 8999
gen 9000
mp 16 8970 9001
intro 9002
+ 6 192
s 7607
= 9004 9005
imp 10 9006
all 9007
+ 192 0
= 9009 7317
ind 10
+ 6 0
= 9012 1
subst 7562 1 2224 8929 7584
add0 192
law 9015
subst 9013 192 7317 9014 9016
mp 9010 9011 9017
+ 167 6
= 9019 1
s 7
s 7623
= 9022 1
s 9
s 8544
= 9025 192
refl 9024
law 9027
subst 9026 9 7607 8947 9028
= 9022 192
refl 9021
law 9031
subst 9030 7 9 928 9032
subst 9023 9024 9005 9029 9033
addS 6 1
law 9035
subst 9020 9021 9005 9034 9036
intro 9037
gen 9038
mp 9008 9018 9039
gen 9040
mp 12 9003 9041
intro 9042
+ 0 192
= 9044 192
imp 3 9045
all 9046
= 2967 0
ind 3
mp 9048 9049 2969
+ 0 6
= 9051 1
s 2
s 6817
= 9054 192
refl 9053
law 9056
subst 9055 2 1 928 9057
addS 0 1
law 9059
subst 9052 9053 192 9058 9060
intro 9061
gen 9062
mp 9047 9050 9063
mp 4 9043 9064"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 5 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((n1 + n2) = (Nat.succ 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n1) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (n0 + (Nat.succ 0))))))) → ((n1 + n2) = (Nat.succ 0))))))) :=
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
