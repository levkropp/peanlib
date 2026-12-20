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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
+ 5 0
v n4
= 6 7
imp 8 3
all 9
imp 10 3
v n2
+ 5 12
v n3
= 13 14
imp 11 15
+ 7 0
= 17 5
imp 18 3
all 19
imp 20 3
= 12 1
imp 21 22
imp 23 3
imp 16 24
imp 25 3
s 5
+ 27 0
v n1
* 5 29
s 30
= 28 31
imp 32 3
all 33
imp 34 3
* 0 31
+ 36 5
= 12 37
imp 38 3
all 39
imp 40 3
imp 41 3
imp 35 42
imp 43 3
s 12
+ 45 0
v n7
= 46 47
imp 48 3
all 49
imp 50 3
s 29
+ 52 0
* 45 14
s 54
= 53 55
imp 56 3
all 57
imp 58 3
* 0 55
+ 60 29
= 7 61
imp 62 3
all 63
imp 64 3
imp 65 3
imp 59 66
imp 67 3
* 45 29
s 69
+ 70 0
s 45
* 72 14
s 73
= 71 74
imp 75 3
all 76
imp 77 3
* 0 74
+ 79 69
= 7 80
imp 81 3
all 82
imp 83 3
imp 84 3
imp 78 85
imp 86 3
imp 68 87
imp 51 88
all 89
all 90
s 7
+ 92 0
v n5
s 94
* 95 29
s 96
= 93 97
imp 98 3
all 99
imp 100 3
* 0 97
+ 102 7
= 12 103
imp 104 3
all 105
imp 106 3
imp 107 3
imp 101 108
imp 109 3
imp 110 3
imp 91 111
imp 112 3
imp 113 3
imp 44 114
imp 115 3
imp 116 3
all 117
imp 118 3
imp 119 3
all 120
imp 121 3
v n8
= 46 123
imp 124 3
all 125
imp 126 3
imp 127 88
all 128
all 129
s 14
+ 131 0
v n6
s 133
* 134 29
s 135
= 132 136
imp 137 3
all 138
imp 139 3
* 0 136
+ 141 14
= 12 142
imp 143 3
all 144
imp 145 3
imp 146 3
imp 140 147
imp 148 3
imp 149 3
imp 130 150
imp 151 3
imp 152 3
imp 44 153
imp 154 3
imp 155 3
all 156
imp 157 3
imp 158 3
all 159
imp 160 3
* 14 29
= 162 0
imp 161 163
imp 122 164
imp 26 165
all 166
all 167
all 168
imp 4 169
all 170"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
* 168 5
s 362
+ 363 1
s 168
* 365 112
s 366
= 364 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 362
= 127 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
imp 292 380
imp 361 381
all 382
all 383
+ 246 1
= 385 344
imp 386 89
all 387
imp 388 89
+ 349 112
= 17 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 389 395
imp 396 89
imp 397 89
imp 384 398
imp 399 89
imp 400 89
imp 357 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
= 1 51
imp 409 410
all 411
+ 51 1
= 413 6
imp 414 89
all 415
imp 416 89
all 417
= 264 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 263 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
imp 301 292
all 431
all 432
all 433
all 434
imp 292 89
all 436
imp 437 89
all 438
all 439
all 440
v n6
s 442
= 169 443
imp 444 89
all 445
imp 446 89
imp 447 381
all 448
all 449
s 223
* 451 5
s 452
= 385 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 112
= 17 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
imp 466 89
imp 450 467
imp 468 89
imp 469 89
imp 357 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
v n7
= 169 479
imp 480 89
all 481
imp 482 89
imp 483 381
all 484
all 485
* 226 5
s 487
= 385 488
imp 489 89
all 490
imp 491 89
* 1 488
+ 493 112
= 17 494
imp 495 89
all 496
imp 497 89
imp 498 89
imp 492 499
imp 500 89
imp 501 89
imp 486 502
imp 503 89
imp 504 89
imp 357 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
* 168 1
= 5 514
imp 515 89
imp 513 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 478 521
all 522
all 523
= 224 488
imp 525 89
all 526
imp 527 89
+ 493 127
= 17 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 528 534
imp 535 89
imp 536 89
imp 486 537
imp 538 89
imp 539 89
imp 357 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 513 104
imp 548 549
all 550
all 551
all 552
= 413 17
imp 554 89
all 555
imp 556 89
= 413 5
imp 558 89
all 559
imp 560 89
= 413 69
imp 562 89
all 563
imp 564 89
imp 561 565
imp 557 566
all 567
all 568
* 112 1
= 570 17
imp 571 89
all 572
imp 573 89
= 570 69
imp 575 89
all 576
imp 577 89
imp 574 578
all 579
all 580
all 581
imp 173 108
all 583
all 584
= 25 69
imp 586 89
all 587
imp 588 89
imp 561 589
all 590
all 591
= 8 112
imp 593 89
all 594
imp 595 89
= 59 17
imp 597 89
all 598
imp 599 89
imp 596 600
imp 561 601
all 602
imp 121 89
imp 603 604
imp 605 89
imp 606 89
imp 561 607
imp 608 89
imp 609 89
all 610
imp 611 89
all 612
all 613
imp 561 197
all 615
* 5 5
* 5 617
s 618
= 58 619
imp 620 89
all 621
imp 622 89
imp 561 623
all 624
* 112 17
* 626 59
* 148 70
= 627 628
all 629
all 630
all 631
all 632
= 413 127
imp 634 89
all 635
imp 636 89
= 8 127
imp 638 89
all 639
imp 640 89
= 59 225
imp 642 89
all 643
imp 644 89
imp 641 645
imp 561 646
all 647
= 25 112
imp 649 89
all 650
imp 651 89
* 168 225
s 653
* 654 5
* 246 225
s 656
* 657 1
s 658
= 655 659
imp 660 89
all 661
imp 662 89
imp 663 89
all 664
imp 665 89
imp 219 666
imp 652 667
imp 648 668
imp 637 669
all 670
all 671
all 672
all 673
s 70
* 5 675
+ 676 1
* 17 677
s 678
s 69
* 680 675
= 679 681
all 682
all 683
all 684
= 59 112
imp 686 89
all 687
imp 688 89
imp 204 689
imp 561 690
all 691
= 7 112
imp 693 89
all 694
imp 695 89
* 6 127
s 697
* 698 1
* 308 17
s 700
= 699 701
imp 702 89
all 703
imp 704 89
imp 696 705
all 706
imp 707 89
all 708
imp 709 89
imp 692 710
imp 557 711
all 712
all 713
s 251
+ 626 5
* 715 716
+ 17 717
* 1 716
+ 719 17
* 720 246
+ 721 5
= 718 722
all 723
all 724
all 725
all 726
* 308 1
= 728 5
imp 729 89
all 730
imp 731 89
+ 225 5
= 733 314
imp 734 89
all 735
imp 736 89
imp 737 89
imp 312 738
imp 739 89
imp 732 740
imp 321 741
all 742
all 743
all 744
all 745
all 746
= 413 112
imp 748 89
all 749
imp 750 89
= 59 127
imp 752 89
all 753
imp 754 89
imp 596 755
imp 561 756
all 757
= 5 314
imp 759 89
all 760
imp 761 89
imp 762 89
imp 312 763
imp 764 89
= 169 225
imp 766 89
all 767
imp 768 89
* 168 442
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 479 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
= 112 777
imp 785 89
all 786
imp 787 89
imp 788 89
imp 775 789
imp 790 89
imp 784 791
imp 769 792
all 793
all 794
imp 795 89
imp 765 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 596 801
imp 758 802
imp 751 803
all 804
all 805
all 806
all 807
imp 292 641
all 809
all 810
all 811
all 812
= 128 5
imp 814 89
all 815
imp 816 89
* 168 127
s 818
= 7 819
imp 820 89
all 821
imp 822 89
* 1 819
+ 824 5
= 112 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 823 830
imp 831 89
imp 784 832
imp 769 833
all 834
all 835
imp 836 89
all 837
imp 838 89
imp 817 839
imp 603 840
imp 561 841
all 842
all 843
all 844
all 845
s 231
= 385 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 112
= 17 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 169 442
imp 861 89
all 862
imp 863 89
* 168 479
s 865
= 7 866
imp 867 89
all 868
imp 869 89
v n8
* 1 866
+ 872 5
= 871 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 870 878
imp 879 89
imp 880 292
imp 864 881
all 882
all 883
imp 884 89
imp 860 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 89
all 891
imp 892 89
all 893
all 894
all 895
all 896
* 168 871
s 898
= 7 899
imp 900 89
all 901
imp 902 89
v n9
* 1 899
+ 905 5
= 904 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 903 911
imp 912 89
imp 913 784
imp 769 914
all 915
all 916
= 169 112
imp 918 89
all 919
imp 920 89
= 225 825
imp 922 89
all 923
imp 924 89
imp 925 89
imp 823 926
imp 927 89
imp 928 784
imp 921 929
imp 917 930
all 931
all 932
all 933
all 934
all 935
all 936
all 937
imp 864 381
all 939
all 940
imp 860 89
imp 941 942
imp 943 89
imp 944 89
imp 357 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
* 223 112
s 954
+ 955 1
= 956 453
imp 957 89
all 958
imp 959 89
+ 458 954
= 17 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 960 966
imp 967 89
imp 968 89
imp 450 969
imp 970 89
imp 971 89
imp 357 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 953 980
all 981
all 982
s 479
= 169 984
imp 985 89
all 986
imp 987 89
imp 988 381
all 989
all 990
s 226
* 992 5
s 993
= 385 994
imp 995 89
all 996
imp 997 89
* 1 994
+ 999 112
= 17 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 998 1005
imp 1006 89
imp 1007 89
imp 991 1008
imp 1009 89
imp 1010 89
imp 357 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
= 1 362
imp 1019 1020
imp 548 1021
all 1022
all 1023
all 1024
= 146 1
= 1 5
= 169 871
imp 1028 89
all 1029
imp 1030 89
imp 1031 381
all 1032
all 1033
+ 226 1
* 443 5
s 1036
= 1035 1037
imp 1038 89
all 1039
imp 1040 89
* 1 1037
+ 1042 225
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1041 1048
imp 1049 89
imp 1050 89
imp 1034 1051
imp 1052 89
imp 1053 89
imp 357 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
s 871
= 169 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 381
all 1068
all 1069
s 443
* 1071 5
s 1072
= 385 1073
imp 1074 89
all 1075
imp 1076 89
* 1 1073
+ 1078 112
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1086 89
imp 1070 1087
imp 1088 89
imp 1089 89
imp 357 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
* 246 17
= 1 1099
imp 1098 1100
imp 1062 1101
= 169 904
imp 1103 89
all 1104
imp 1105 89
imp 1106 381
all 1107
all 1108
* 984 5
s 1110
= 224 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 127
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1124 89
imp 1109 1125
imp 1126 89
imp 1127 89
imp 357 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
s 904
= 169 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 381
all 1142
all 1143
s 984
* 1145 5
s 1146
= 385 1147
imp 1148 89
all 1149
imp 1150 89
* 1 1147
+ 1152 112
= 17 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
imp 1160 89
imp 1144 1161
imp 1162 89
imp 1163 89
imp 357 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
= 1 231
imp 1172 1173
imp 1136 1174
all 1175
hyp
spec 1024 17 1177
spec 1176 5 1178
spec 1102 1 1179
mp 548 1180 1177
imp 769 381
all 1182
all 1183
* 246 5
s 1185
= 224 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 127
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1184 1200
imp 1201 89
imp 1202 89
imp 357 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
= 1 246
= 246 1
+ 51 17
= 1214 112
imp 637 1215
= 128 51
imp 1217 89
all 1218
imp 1219 89
= 17 0
imp 1220 1221
imp 1222 89
imp 1216 1223
mp 1216 1177 1177
intro 1225
intro 1226
mp 1224 1177 1227
intro 1228
dne 1229
= 0 112
imp 1231 89
= 2 127
imp 1233 89
all 1234
imp 1235 89
= 0 1
imp 1237 89
imp 1238 561
imp 97 1239
spec 210 0 1177
spec 1240 112 1241
spec 97 112 1177
mp 1236 1242 1243
= 112 0
refl 0
law 1246
subst 191 0 112 1177 1247
mp 1245 1177 1248
intro 1249
mp 1232 1244 1250
mp 637 1230 1251
+ 17 51
+ 1 112
= 113 1254
spec 15 17 1177
spec 1255 51 1256
+ 112 51
= 1 1258
= 1258 1
+ 17 0
s 1261
+ 112 0
s 1263
= 1264 193
add0 17
law 1266
refl 1262
law 1268
subst 1265 1261 17 1267 1269
addS 17 0
law 1271
subst 1260 1262 168 1270 1272
refl 1253
law 1274
subst 1259 1253 168 1273 1275
subst 1213 1253 1214 1257 1276
subst 1213 1214 112 1252 1277
refl 168
law 1279
subst 1212 168 112 1278 1280
subst 1211 112 168 1281 1177
mp 1019 1181 1282
refl 1
law 1284
subst 1027 1 362 1283 1285
* 1 17
= 146 1287
refl 148
law 1289
subst 1288 112 168 1281 1290
subst 1026 362 1 1286 1291
intro 1292
intro 1293
intro 1294
gen 1295
gen 1296
gen 1297
intro 1298
gen 1299
intro 1300
* 226 127
s 1302
+ 1303 1
= 1304 994
imp 1305 89
all 1306
imp 1307 89
+ 999 1302
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1308 1314
imp 1315 89
imp 1316 89
imp 991 1317
imp 1318 89
imp 1319 89
imp 357 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 224 1073
imp 1329 89
all 1330
imp 1331 89
+ 1078 127
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 89
imp 1070 1341
imp 1342 89
imp 1343 89
imp 357 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1098 104
imp 1352 1353
= 224 1147
imp 1355 89
all 1356
imp 1357 89
+ 1152 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1144 1367
imp 1368 89
imp 1369 89
imp 357 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1172 104
imp 1378 1379
all 1380
spec 552 168 1177
spec 1381 1 1382
spec 1354 362 1383
mp 1019 1384 1177
= 385 1037
imp 1386 89
all 1387
imp 1388 89
+ 1042 112
= 17 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1389 1395
imp 1396 89
imp 1397 89
imp 1034 1398
imp 1399 89
imp 1400 89
imp 357 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
* 443 112
s 1410
+ 1411 1
= 1412 1073
imp 1413 89
all 1414
imp 1415 89
+ 1078 1410
= 17 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1416 1422
imp 1423 89
imp 1424 89
imp 1070 1425
imp 1426 89
imp 1427 89
imp 357 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1409 1436
spec 982 17 1177
spec 1437 5 1438
mp 548 1439 1177
mp 1328 1385 1440
intro 1441
intro 1442
gen 1443
gen 1444
gen 1445
mp 1025 1301 1446
intro 1447
* 443 225
s 1449
+ 1450 1
= 1451 1073
imp 1452 89
all 1453
imp 1454 89
+ 1078 1449
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1455 1461
imp 1462 89
imp 1463 89
imp 1070 1464
imp 1465 89
imp 1466 89
imp 357 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
= 7 654
imp 1476 89
all 1477
imp 1478 89
* 1 654
+ 1480 5
= 442 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1479 1486
imp 1487 89
imp 1488 292
imp 1067 1489
all 1490
all 1491
imp 1492 89
imp 1463 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 784 292
imp 1141 1501
all 1502
all 1503
imp 1504 89
imp 1160 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 904 873
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 870 1518
imp 1519 89
imp 1520 292
imp 864 1521
all 1522
all 1523
imp 1524 89
imp 860 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
all 1533
all 1534
spec 896 5 1177
spec 1535 1 1536
spec 894 246 1537
spec 1513 1099 1538
* 984 442
s 1540
+ 1541 1
= 1542 1147
imp 1543 89
all 1544
imp 1545 89
+ 1152 1540
= 17 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1546 1552
imp 1553 89
imp 1554 89
imp 1144 1555
imp 1556 89
imp 1557 89
imp 357 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
v n10
s 1567
= 169 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 381
all 1573
all 1574
* 1063 479
s 1576
+ 1577 1
s 1063
* 1579 5
s 1580
= 1578 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 1576
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
imp 1594 89
imp 1575 1595
imp 1596 89
imp 1597 89
imp 357 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
= 112 350
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 348 1611
imp 1612 89
= 225 285
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 283 1618
imp 1619 89
= 225 373
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 371 1625
imp 1626 89
imp 1620 1627
imp 1141 1628
all 1629
all 1630
= 112 1547
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1546 1636
imp 1637 89
imp 1638 89
imp 1631 1639
imp 1640 89
imp 1641 89
imp 1613 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
spec 1604 5 1177
spec 1645 1 1177
* 51 112
s 1650
= 342 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 51
= 127 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
= 413 443
imp 1665 89
all 1666
imp 1667 89
= 413 984
imp 1669 89
all 1670
imp 1671 89
* 51 127
s 1673
= 7 1674
imp 1675 89
all 1676
imp 1677 89
* 1 1674
+ 1679 5
= 225 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1678 1685
imp 1686 89
* 51 17
s 1688
= 7 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 5
= 112 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1687 1702
imp 1672 1703
spec 1491 0 1177
spec 1704 51 1705
spec 417 225 1177
mp 1668 1706 1707
mp 1664 1708 1177
mp 357 1177 1709
= 5 479
imp 1711 89
* 365 225
s 1713
= 364 1714
imp 1715 89
all 1716
imp 1717 89
* 1 1714
+ 1719 362
= 442 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1718 1725
imp 1726 89
+ 365 1
= 1728 1063
imp 1729 89
all 1730
imp 1731 89
s 246
+ 1733 1
= 1734 1137
imp 1735 89
all 1736
imp 1737 89
* 1733 442
s 1739
= 7 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 5
= 479 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
* 1733 127
s 1754
= 7 1755
imp 1756 89
all 1757
imp 1758 89
* 1 1755
+ 1760 5
= 225 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1759 1766
imp 1767 89
imp 1753 1768
imp 1738 1769
imp 880 1488
imp 1572 1771
all 1772
spec 1773 6 1177
spec 1770 58 1774
= 385 5
imp 1776 89
all 1777
imp 1778 89
= 1734 6
imp 1780 89
all 1781
imp 1782 89
imp 1779 1783
spec 175 6 1177
spec 1784 479 1785
mp 1031 1786 1177
mp 1732 1775 1787
= 385 904
imp 1789 89
all 1790
imp 1791 89
* 246 442
s 1793
= 7 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 5
= 479 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
+ 1186 1
= 1808 1740
imp 1809 89
all 1810
imp 1811 89
+ 1745 1185
= 479 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1819 89
imp 1807 1820
imp 1792 1821
= 169 1567
imp 1823 89
all 1824
imp 1825 89
* 365 479
s 1827
= 364 1828
imp 1829 89
all 1830
imp 1831 89
* 1 1828
+ 1833 362
= 871 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1832 1839
imp 1840 89
imp 880 1841
imp 1826 1842
all 1843
spec 1844 5 1177
spec 1822 1 1845
mp 1031 1846 1177
all 1773
v n11
s 1849
= 169 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 914
all 1855
all 1856
= 385 1137
imp 1858 89
all 1859
imp 1860 89
imp 333 1807
imp 1861 1862
imp 1857 1863
v n12
s 1865
= 169 1866
imp 1867 89
all 1868
imp 1869 89
* 168 904
s 1871
= 7 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 5
= 1567 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
imp 1885 880
imp 1870 1886
all 1887
all 1888
imp 1488 880
imp 1572 1890
imp 1889 1891
all 1892
* 168 1567
s 1894
= 7 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 5
= 1849 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
imp 1908 913
imp 769 1909
all 1910
all 1911
imp 784 913
imp 921 1913
imp 1912 1914
all 1915
all 1916
* 168 1849
s 1918
= 7 1919
imp 1920 89
all 1921
imp 1922 89
* 1 1919
+ 1924 5
= 1865 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1923 1930
imp 1931 89
= 1567 777
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 775 1937
imp 1938 89
imp 1932 1939
imp 769 1940
all 1941
all 1942
= 871 825
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 823 1948
imp 1949 89
imp 1950 1885
imp 921 1951
imp 1943 1952
all 1953
all 1954
all 1955
* 168 1865
s 1957
= 7 1958
imp 1959 89
all 1960
imp 1961 89
v n13
* 1 1958
+ 1964 5
= 1963 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1962 1970
imp 1971 89
imp 1972 784
imp 769 1973
all 1974
all 1975
imp 928 1908
imp 921 1977
imp 1976 1978
all 1979
all 1980
all 1981
all 1982
v n14
= 1984 906
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 903 1989
imp 1990 89
imp 1991 784
imp 769 1992
all 1993
all 1994
= 1865 777
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 775 2000
imp 2001 89
imp 928 2002
imp 921 2003
imp 1995 2004
all 2005
all 2006
all 2007
all 2008
all 2009
spec 937 225 1177
spec 2010 127 2011
spec 1983 112 2012
spec 1956 17 2013
spec 1917 984 2014
spec 1893 5 2015
spec 1864 1 2016
mp 1848 2017 1177
mp 1067 2018 1177
mp 292 2019 1177
mp 1488 1847 2020
mp 1727 1788 2021
intro 2022
= 25 871
imp 2024 89
all 2025
imp 2026 89
= 17 1
imp 2028 89
imp 2029 1779
imp 121 2030
spec 210 5 1177
spec 2031 479 2032
= 385 6
imp 2034 89
all 2035
imp 2036 89
imp 2037 121
spec 584 5 1177
spec 2038 479 2039
mp 1067 2040 1177
mp 2027 2033 2041
mp 1712 2042 1177
mp 1031 2023 2043
mp 380 1177 2044
intro 2045
* 6 17
s 2047
+ 2048 1
s 6
* 2050 127
s 2051
= 2049 2052
imp 2053 89
all 2054
imp 2055 89
* 1 2052
+ 2057 2047
= 225 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2056 2063
imp 2064 89
= 1 17
refl 5
law 2067
subst 2066 5 479 1177 2068
* 1137 5
s 2070
+ 2071 1
s 1137
* 2073 127
s 2074
= 2072 2075
imp 2076 89
all 2077
imp 2078 89
* 1 2075
+ 2080 2070
= 225 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
* 1063 112
s 2089
= 7 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 5
= 127 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
+ 984 1
= 2104 2090
imp 2105 89
all 2106
imp 2107 89
+ 2095 479
= 127 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2108 2114
imp 2115 89
+ 1063 1
* 1137 127
s 2118
= 2117 2119
imp 2120 89
all 2121
imp 2122 89
* 1 2119
+ 2124 871
= 225 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2123 2130
imp 2131 89
= 7 2119
imp 2133 89
all 2134
imp 2135 89
+ 2124 5
= 225 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
= 479 1
imp 2144 2145
imp 2132 2146
* 1568 225
s 2148
= 169 2149
imp 2150 89
all 2151
imp 2152 89
* 1 2149
+ 2154 17
= 442 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2153 2160
imp 2161 89
= 7 2149
imp 2163 89
all 2164
imp 2165 89
+ 2154 5
= 442 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
imp 2174 104
imp 2162 2175
all 2176
= 169 1794
imp 2178 89
all 2179
imp 2180 89
+ 1799 17
= 479 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 1807 104
imp 2189 2190
all 2191
all 2192
= 871 314
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 312 2198
imp 2199 89
= 871 326
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 325 2205
imp 2206 89
imp 2207 104
imp 2200 2208
all 2209
all 2210
all 2211
spec 339 112 1177
spec 2212 17 2213
spec 2193 479 2214
spec 2177 442 2215
spec 2147 1 2216
* 1063 225
s 2218
= 2104 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 479
= 442 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
= 2117 1063
imp 2233 89
all 2234
imp 2235 89
+ 1137 1
= 2237 1137
imp 2238 89
all 2239
imp 2240 89
* 1137 442
s 2242
= 7 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 5
= 479 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
imp 2256 2144
imp 2241 2257
spec 1773 479 1177
spec 2258 442 2259
spec 92 984 1177
mp 2236 2260 2261
mp 2232 2262 1177
mp 2116 2217 2263
= 169 698
imp 2265 89
all 2266
imp 2267 89
* 1 698
+ 2269 17
= 225 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
subst 2277 5 479 1177 1177
mp 2103 2264 2278
subst 2088 442 1 2279 1177
subst 2065 479 5 2069 2280
mp 380 1177 2281
intro 2282
mp 1712 2046 2283
intro 2284
dne 2285
intro 2286
intro 2287
gen 2288
gen 2289
mp 1070 1177 2290
mp 1463 2291 1177
intro 2292
mp 1466 1710 2293
intro 2294
mp 1469 1649 2295
intro 2296
mp 1647 1648 2297
intro 2298
intro 2299
mp 1492 1177 1177
intro 2301
intro 2302
mp 1494 1177 2303
intro 2304
dne 2305
mp 1492 2300 2306
intro 2307
mp 1463 1177 1177
intro 2309
intro 2310
mp 1494 1177 2311
intro 2312
dne 2313
mp 1463 2308 2314
intro 2315
mp 1495 2316 1177
mp 1606 1177 2317
intro 2318
gen 2319
mp 1497 1177 2320
intro 2321
dne 2322
mp 1566 1177 2323
intro 2324
gen 2325
mp 1500 1539 2326
intro 2327
dne 2328
intro 2329
mp 860 1177 1177
intro 2331
intro 2332
mp 943 1177 2333
intro 2334
dne 2335
mp 860 2330 2336
intro 2337
mp 941 1177 1177
intro 2339
intro 2340
mp 943 1177 2341
intro 2342
dne 2343
mp 941 2338 2344
intro 2345
mp 944 1177 1177
intro 2347
intro 2348
mp 946 1177 2349
intro 2350
dne 2351
mp 944 2346 2352
intro 2353
mp 357 1177 1177
intro 2355
intro 2356
mp 946 1177 2357
intro 2358
dne 2359
mp 357 2354 2360
intro 2361
mp 947 2362 1177
mp 1475 1177 2363
intro 2364
gen 2365
mp 949 1177 2366
intro 2367
dne 2368
mp 1328 1177 2369
intro 2370
gen 2371
mp 952 1177 2372
intro 2373
dne 2374
intro 2375
gen 2376
gen 2377
mp 983 1448 2378
intro 2379
* 246 479
s 2381
= 7 2382
imp 2383 89
all 2384
imp 2385 89
* 1 2382
+ 2387 5
= 871 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
imp 2395 89
all 2396
imp 913 89
all 2398
imp 2399 89
= 1567 285
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 283 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
all 2410
spec 440 442 1177
spec 2411 225 2412
spec 2400 5 2413
= 169 2382
imp 2415 89
all 2416
imp 2417 89
+ 2387 17
= 871 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
* 223 871
s 2427
= 7 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 5
= 904 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
= 169 657
imp 2442 89
all 2443
imp 2444 89
* 1 657
+ 2446 17
= 442 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2445 2452
imp 2453 89
= 7 657
imp 2455 89
all 2456
imp 2457 89
+ 2446 5
= 442 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2458 2464
imp 2465 89
* 223 442
s 2467
= 169 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 17
= 479 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
= 7 2468
imp 2482 89
all 2483
imp 2484 89
+ 2473 5
= 479 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 2493 104
imp 2481 2494
* 226 479
s 2496
= 169 2497
imp 2498 89
all 2499
imp 2500 89
* 1 2497
+ 2502 17
= 871 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2501 2508
imp 2509 89
= 7 2497
imp 2511 89
all 2512
imp 2513 89
+ 2502 5
= 871 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 2522 104
imp 2510 2523
all 2524
* 246 871
s 2526
= 169 2527
imp 2528 89
all 2529
imp 2530 89
* 1 2527
+ 2532 17
= 904 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2531 2538
imp 2539 89
= 7 2527
imp 2541 89
all 2542
imp 2543 89
+ 2532 5
= 904 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2544 2550
imp 2551 89
imp 2552 104
imp 2540 2553
all 2554
all 2555
= 1567 314
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 312 2561
imp 2562 89
= 1567 326
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
imp 325 2568
imp 2569 89
imp 2570 104
imp 2563 2571
all 2572
all 2573
all 2574
spec 339 225 1177
spec 2575 127 2576
spec 2556 17 2577
spec 2525 1 2578
spec 2495 5 2579
= 385 127
imp 2581 89
all 2582
imp 2583 89
= 224 225
imp 2585 89
all 2586
imp 2587 89
imp 2441 2493
imp 2588 2589
imp 864 1886
all 2591
spec 2592 17 1177
spec 2590 1 2593
mp 2584 2594 1177
mp 2395 2595 1177
mp 2466 2580 2596
mp 2454 2597 1177
subst 2441 1 5 2598 1177
mp 2426 1177 2599
intro 2600
gen 2601
mp 2397 2414 2602
intro 2603
dne 2604
intro 2605
intro 2606
intro 2607
gen 2608
gen 2609
gen 2610
gen 2611
gen 2612
gen 2613
gen 2614
mp 938 2380 2615
intro 2616
imp 641 600
imp 561 2618
all 2619
+ 225 17
+ 2621 1
= 2622 5
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
imp 2629 89
imp 561 2630
imp 2631 89
imp 2632 89
all 2633
+ 442 112
+ 2635 1
= 2636 5
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 603 2641
imp 2642 89
imp 2643 89
imp 561 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
spec 613 113 1177
spec 2649 5 2650
imp 913 292
imp 483 2652
all 2653
all 2654
imp 2655 89
imp 536 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 880 832
imp 864 2665
all 2666
all 2667
imp 2668 89
all 2669
+ 225 1
= 2671 5
imp 2672 89
all 2673
imp 2674 89
= 8 225
imp 2676 89
all 2677
imp 2678 89
imp 2679 600
imp 561 2680
all 2681
+ 442 1
= 2683 5
imp 2684 89
all 2685
imp 2686 89
imp 913 832
imp 483 2688
all 2689
all 2690
imp 2691 89
all 2692
imp 2693 89
imp 2687 2694
imp 2682 2695
imp 561 2696
+ 479 1
= 2698 5
imp 2699 89
all 2700
imp 2701 89
imp 1885 832
imp 769 2703
all 2704
all 2705
imp 2706 89
all 2707
imp 2708 89
imp 2702 2709
imp 603 2710
imp 561 2711
all 2712
+ 871 1
= 2714 5
imp 2715 89
all 2716
imp 2717 89
= 1849 777
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 775 2723
imp 2724 89
imp 2725 832
imp 769 2726
all 2727
all 2728
imp 2729 89
all 2730
imp 2731 89
imp 2718 2732
imp 603 2733
imp 561 2734
all 2735
all 2736
spec 845 127 1177
spec 2737 112 2738
spec 2713 17 2739
spec 2697 1 2740
mp 561 2741 1177
mp 2620 2742 1177
= 2671 2621
imp 2744 89
all 2745
imp 2746 89
= 2683 2635
imp 2748 89
all 2749
imp 2750 89
imp 2640 2687
imp 2751 2752
= 2698 17
imp 2754 89
all 2755
imp 2756 89
imp 108 2702
imp 2757 2758
all 2759
+ 127 5
spec 125 127 1177
spec 2760 2761 2762
spec 2753 1 2763
= 2761 2761
spec 2745 5 1177
refl 2761
law 2767
mp 2765 2766 2768
intro 2769
mp 2747 2764 2770
mp 2626 2771 1177
mp 2675 2743 2772
imp 1885 292
imp 1031 2774
all 2775
all 2776
imp 2777 89
imp 1050 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
* 226 112
s 2787
= 224 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 127
= 5 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
= 127 1481
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 1479 2806
imp 2807 89
= 112 1481
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 1479 2813
imp 2814 89
imp 2808 2815
imp 483 2816
all 2817
all 2818
imp 2819 89
imp 2801 2820
imp 2821 89
imp 2822 89
all 2823
imp 2679 689
imp 561 2825
all 2826
= 8 442
imp 2828 89
all 2829
imp 2830 89
imp 2831 755
imp 561 2832
all 2833
* 443 127
s 2835
= 169 2836
imp 2837 89
all 2838
imp 2839 89
* 1 2836
+ 2841 17
= 5 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2840 2847
imp 2848 89
= 225 777
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 775 2854
imp 2855 89
imp 2856 791
imp 1031 2857
all 2858
all 2859
imp 2860 89
imp 2849 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 596 2866
imp 2834 2867
imp 751 2868
imp 596 645
imp 561 2870
all 2871
= 5 2447
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2445 2877
imp 2878 89
= 442 873
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 870 2884
imp 2885 89
= 112 873
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 870 2891
imp 2892 89
imp 2886 2893
imp 769 2894
all 2895
all 2896
imp 2897 89
imp 2879 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 641 2903
imp 2872 2904
imp 637 2905
all 2906
spec 807 1 1177
spec 806 5 2908
spec 2907 112 2909
spec 2869 17 2910
mp 557 2911 1177
mp 2827 2912 1177
= 2636 17
imp 2914 89
all 2915
imp 2916 89
= 113 2635
imp 2918 89
all 2919
imp 2920 89
+ 479 127
= 128 2922
imp 2923 89
all 2924
imp 2925 89
+ 2922 1
= 2927 5
imp 2928 89
all 2929
imp 2930 89
imp 2931 817
imp 2926 2932
= 2671 17
imp 2934 89
all 2935
imp 2936 89
imp 108 2675
imp 2937 2938
all 2939
spec 125 17 1177
spec 2940 2621 2941
spec 2933 5 2942
+ 17 225
= 2944 2621
spec 2919 225 1177
spec 1255 225 1256
mp 2945 2946 2947
intro 2948
mp 2921 2943 2949
mp 2917 2950 1177
mp 117 2913 2951
+ 443 1
= 2953 1111
imp 2954 89
all 2955
imp 2956 89
+ 1116 442
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2964 89
imp 1908 292
imp 1106 2966
all 2967
all 2968
imp 2969 89
imp 2965 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
spec 2976 1 1177
imp 913 2815
imp 483 2980
all 2981
all 2982
imp 2983 89
imp 2801 2984
imp 2985 89
spec 2781 17 1177
mp 2801 1177 1177
= 385 871
imp 2989 89
all 2990
imp 2991 89
= 225 1800
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 1798 2997
imp 2998 89
= 127 1800
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 1798 3004
imp 3005 89
imp 2999 3006
imp 2992 3007
= 225 873
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 870 3013
imp 3014 89
imp 2886 3015
imp 1106 3016
all 3017
spec 3018 5 1177
spec 3008 1 3019
mp 483 3020 1177
* 246 904
s 3022
= 7 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 5
= 1567 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
imp 3036 2999
imp 2992 3037
imp 1908 2886
imp 1106 3039
all 3040
spec 3041 5 1177
spec 3038 1 3042
mp 483 3043 1177
mp 913 3044 1177
mp 2808 3021 3045
intro 3046
intro 3047
gen 3048
gen 3049
mp 2983 2988 3050
intro 3051
mp 2986 2987 3052
intro 3053
mp 2783 2979 3054
intro 3055
intro 3056
mp 2819 1177 1177
intro 3058
intro 3059
mp 2821 1177 3060
intro 3061
dne 3062
mp 2819 3057 3063
intro 3064
intro 2988
intro 3066
mp 2821 1177 3067
intro 3068
dne 3069
mp 2801 3065 3070
intro 3071
mp 2822 3072 1177
mp 2978 1177 3073
intro 3074
gen 3075
mp 2824 2952 3076
intro 3077
dne 3078
mp 2786 1177 3079
intro 3080
gen 3081
mp 2670 2773 3082
intro 3083
dne 3084
intro 3085
mp 2626 1177 1177
intro 3087
intro 3088
mp 2628 1177 3089
intro 3090
dne 3091
mp 2626 3086 3092
intro 3093
mp 2620 1177 1177
intro 3095
intro 3096
mp 2628 1177 3097
intro 3098
dne 3099
mp 2620 3094 3100
intro 3101
mp 2629 1177 1177
intro 3103
intro 3104
mp 2631 1177 3105
intro 3106
dne 3107
mp 2629 3102 3108
intro 3109
mp 561 1177 1177
intro 3111
intro 3112
mp 2631 1177 3113
intro 3114
dne 3115
mp 561 3110 3116
intro 3117
mp 2632 3118 1177
mp 2664 1177 3119
intro 3120
gen 3121
mp 2634 2651 3122
intro 3123
dne 3124
gen 3125
gen 3126
gen 3127
gen 3128
mp 897 2617 3129
intro 3130
= 169 127
imp 3132 89
all 3133
imp 3134 89
imp 880 2815
imp 3135 3136
all 3137
all 3138
imp 3139 89
all 3140
imp 3141 89
imp 596 3142
all 3143
= 25 17
imp 3145 89
all 3146
imp 3147 89
spec 3143 5 1177
spec 92 5 1177
mp 3148 3149 3150
intro 3151
= 169 223
imp 3153 89
all 3154
imp 3155 89
imp 3156 3136
all 3157
all 3158
imp 3159 89
all 3160
imp 3161 89
imp 696 3162
imp 3143 3163
all 3164
= 2 17
imp 3166 89
all 3167
imp 3168 89
imp 361 833
all 3170
all 3171
imp 3172 89
all 3173
imp 3174 89
imp 3169 3175
ind 3143
= 0 285
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 283 3182
imp 3183 89
imp 1488 3184
imp 361 3185
all 3186
all 3187
spec 3173 0 1177
= 169 17
imp 3190 89
all 3191
imp 3192 89
spec 181 5 1177
= 385 0
imp 3195 89
all 3196
imp 3197 89
imp 97 1779
imp 3198 3199
= 224 17
imp 3201 89
all 3202
imp 3203 89
= 224 5
imp 3205 89
all 3206
imp 3207 89
imp 108 3208
imp 3204 3209
all 3210
spec 125 6 1177
spec 3211 0 3212
spec 3200 5 3213
mp 361 3214 1177
spec 97 5 1177
mp 3169 3215 3216
mp 3193 3194 3217
intro 3218
dne 3219
intro 3220
intro 3221
gen 3222
gen 3223
mp 3188 3189 3224
intro 3225
intro 3226
mp 3176 3177 3227
mp 596 1177 1177
= 169 226
imp 3230 89
all 3231
imp 3232 89
imp 913 791
imp 3233 3234
all 3235
all 3236
imp 3237 89
all 3238
imp 3239 89
imp 1807 89
all 3241
imp 880 89
all 3243
imp 3244 89
= 904 285
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 283 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
all 3255
spec 440 225 1177
spec 3256 127 3257
spec 3245 5 3258
imp 1885 2893
imp 447 3260
all 3261
all 3262
imp 3263 89
all 3264
imp 3265 89
* 223 225
s 3267
= 169 3268
imp 3269 89
all 3270
imp 3271 89
* 1 3268
+ 3273 17
= 5 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3272 3279
imp 3280 89
imp 3015 2893
imp 864 3282
all 3283
all 3284
imp 3285 89
imp 3281 3286
imp 3287 89
imp 3288 89
all 3289
= 413 225
imp 3291 89
all 3292
imp 3293 89
= 59 442
imp 3295 89
all 3296
imp 3297 89
imp 2679 3298
imp 561 3299
all 3300
* 226 442
s 3302
= 169 3303
imp 3304 89
all 3305
imp 3306 89
* 1 3303
+ 3308 17
= 5 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3307 3314
imp 3315 89
= 442 906
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 903 3321
imp 3322 89
= 112 906
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 903 3328
imp 3329 89
imp 3323 3330
imp 483 3331
all 3332
all 3333
imp 3334 89
imp 3316 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 2679 3340
imp 3301 3341
imp 3294 3342
= 413 442
imp 3344 89
all 3345
imp 3346 89
= 59 479
imp 3348 89
all 3349
imp 3350 89
imp 596 3351
imp 561 3352
all 3353
= 5 2419
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 2418 3359
imp 3360 89
= 479 1878
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 1876 3366
imp 3367 89
= 112 1878
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 1876 3373
imp 3374 89
imp 3368 3375
imp 769 3376
all 3377
all 3378
imp 3379 89
imp 3361 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 2831 3385
imp 3354 3386
imp 3347 3387
all 3388
= 871 777
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 775 3394
imp 3395 89
imp 3396 791
imp 769 3397
all 3398
all 3399
imp 3400 89
imp 765 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 596 3406
imp 758 3407
imp 751 3408
all 3409
all 3410
spec 807 5 1177
spec 3411 112 3412
spec 3389 17 3413
spec 3343 1 3414
mp 637 3415 1177
= 8 479
imp 3417 89
all 3418
imp 3419 89
imp 3420 3298
imp 561 3421
spec 3422 1 1177
mp 561 3423 1177
= 128 442
imp 3425 89
all 3426
imp 3427 89
= 25 225
imp 3429 89
all 3430
imp 3431 89
imp 2675 108
imp 3432 3433
spec 125 1 1177
spec 124 112 3435
spec 3434 225 3436
mp 641 3437 1177
mp 3428 3438 1177
mp 2831 3424 3439
intro 3440
intro 3441
gen 3442
mp 648 3416 3443
= 2698 127
imp 3445 89
all 3446
imp 3447 89
imp 2718 108
imp 2027 3449
spec 124 442 3435
spec 3450 112 3451
* 223 479
s 3453
= 7 3454
imp 3455 89
all 3456
imp 3457 89
* 1 3454
+ 3459 5
= 871 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3458 3465
imp 3466 89
= 8 871
imp 3468 89
all 3469
imp 3470 89
imp 3467 3471
= 8 904
imp 3473 89
all 3474
imp 3475 89
imp 913 3476
all 3477
= 8 1567
imp 3479 89
all 3480
imp 3481 89
imp 2407 3482
all 3483
all 3484
spec 812 442 1177
spec 3485 225 3486
spec 3478 17 3487
spec 3472 1 3488
mp 1807 3489 1177
mp 3420 3452 3490
mp 3448 3491 1177
mp 641 3444 3492
imp 1908 3330
imp 988 3494
all 3495
all 3496
imp 3497 89
all 3498
imp 3499 89
spec 3498 1 1177
= 5 225
imp 3502 89
= 385 479
imp 3504 89
all 3505
imp 3506 89
= 442 2545
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 2544 3512
imp 3513 89
= 127 2545
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 2544 3519
imp 3520 89
imp 3514 3521
imp 3507 3522
= 225 1878
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 1876 3528
imp 3529 89
imp 3368 3530
imp 1031 3531
all 3532
spec 3533 5 1177
spec 3523 1 3534
mp 864 3535 1177
* 246 1567
s 3537
= 7 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 5
= 1849 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
imp 3551 3514
imp 3507 3552
imp 1932 3368
imp 1031 3554
all 3555
spec 3556 5 1177
spec 3553 1 3557
mp 864 3558 1177
mp 1885 3559 1177
mp 3015 3536 3560
intro 3561
= 25 442
imp 3563 89
all 3564
imp 3565 89
spec 2031 225 2032
spec 2038 225 2039
mp 447 3568 1177
mp 3566 3567 3569
mp 3503 3570 1177
mp 864 3562 3571
mp 2893 1177 3572
intro 3573
* 6 871
s 3575
= 169 3576
imp 3577 89
all 3578
imp 3579 89
* 1 3576
+ 3581 17
= 127 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3580 3587
imp 3588 89
subst 2066 5 225 1177 2068
* 443 904
s 3591
= 7 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 5
= 1567 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
* 984 871
s 3606
= 7 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 5
= 127 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
= 224 3592
imp 3621 89
all 3622
imp 3623 89
+ 3597 127
= 1567 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3624 3630
imp 3631 89
* 984 1567
s 3633
= 1035 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 225
= 1849 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
= 7 3634
imp 3648 89
all 3649
imp 3650 89
+ 3639 5
= 1849 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3651 3657
imp 3658 89
= 127 1
imp 3659 3660
imp 3647 3661
* 1063 1849
s 3663
= 169 3664
imp 3665 89
all 3666
imp 3667 89
* 1 3664
+ 3669 17
= 1865 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3668 3675
imp 3676 89
= 7 3664
imp 3678 89
all 3679
imp 3680 89
+ 3669 5
= 1865 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3681 3687
imp 3688 89
imp 3689 104
imp 3677 3690
all 3691
* 246 1865
s 3693
= 169 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 17
= 1963 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
= 7 3694
imp 3708 89
all 3709
imp 3710 89
+ 3699 5
= 1963 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
imp 3719 104
imp 3707 3720
all 3721
all 3722
= 1984 314
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 312 3728
imp 3729 89
= 1984 326
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 325 3735
imp 3736 89
imp 3737 104
imp 3730 3738
all 3739
all 3740
all 3741
spec 339 904 1177
spec 3742 871 3743
spec 3723 225 3744
spec 3692 112 3745
spec 3662 1 3746
mp 3632 3747 1177
mp 3605 3748 1177
subst 3620 112 1 3749 1177
intro 3750
* 6 1567
s 3752
= 169 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 17
= 1849 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
= 1 442
refl 225
law 3768
subst 3767 225 5 3590 3769
subst 3766 5 225 3770 1177
mp 3605 3751 3771
subst 3589 225 5 3590 3772
mp 2893 1177 3773
intro 3774
mp 3503 3574 3775
intro 3776
dne 3777
intro 3778
intro 3779
gen 3780
gen 3781
mp 3263 3501 3782
intro 3783
intro 3784
mp 3285 1177 1177
intro 3786
intro 3787
mp 3287 1177 3788
intro 3789
dne 3790
mp 3285 3785 3791
intro 3792
mp 3281 1177 1177
intro 3794
intro 3795
mp 3287 1177 3796
intro 3797
dne 3798
mp 3281 3793 3799
intro 3800
mp 3288 3801 1177
mp 3500 1177 3802
intro 3803
gen 3804
mp 3290 3493 3805
intro 3806
dne 3807
mp 3266 1177 3808
intro 3809
gen 3810
mp 3242 3259 3811
intro 3812
dne 3813
mp 3240 1177 3814
intro 3815
gen 3816
mp 3141 3229 3817
intro 3818
dne 3819
intro 3820
= 25 168
imp 3822 89
all 3823
imp 3824 89
imp 186 108
imp 3825 3826
spec 124 193 3435
spec 3827 17 3828
spec 102 1 1177
mp 102 3829 3830
mp 696 3831 1177
mp 596 3821 3832
intro 3833
intro 3834
gen 3835
mp 3165 3228 3836
mp 3144 3152 3837
intro 3838
intro 3839
intro 3840
gen 3841
gen 3842
gen 3843
gen 3844
mp 846 3131 3845
intro 3846
mp 289 1177 1177
intro 3848
intro 3849
mp 291 1177 3850
intro 3851
dne 3852
+ 5 284
= 3854 127
spec 3430 284 1177
* 5 308
+ 17 3857
= 3858 1
= 1 225
refl 127
law 3861
subst 3860 127 285 1177 3862
= 25 42
spec 15 5 1177
spec 3864 284 3865
subst 3859 285 127 3863 3866
mp 3855 3856 3867
intro 3868
mp 3432 1177 3869
intro 3870
gen 3871
mp 288 3853 3872
intro 3873
dne 3874
intro 3875
gen 3876
gen 3877
gen 3878
gen 3879
mp 813 3847 3880
intro 3881
= 7 127
imp 3883 89
all 3884
imp 3885 89
* 6 225
s 3887
* 3888 1
* 3268 17
s 3890
= 3889 3891
imp 3892 89
all 3893
imp 3894 89
imp 3886 3895
all 3896
imp 3897 89
all 3898
imp 204 645
imp 561 3900
all 3901
* 6 442
s 3903
* 3904 1
* 1794 17
s 3906
= 3905 3907
imp 3908 89
all 3909
imp 3910 89
imp 696 3911
all 3912
imp 3913 89
all 3914
imp 3915 89
imp 3902 3916
imp 637 3917
spec 713 17 1177
spec 3918 5 3919
mp 751 3920 1177
mp 758 3921 1177
= 385 3268
imp 3923 89
all 3924
imp 3925 89
+ 3273 112
= 5 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3926 3932
imp 3933 89
imp 880 2893
imp 864 3935
all 3936
all 3937
imp 3938 89
imp 3934 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
* 308 5
s 3945
* 307 225
+ 3947 17
* 3946 3948
+ 225 3949
= 3950 314
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 312 3955
imp 3956 89
* 3303 112
s 3958
* 3302 479
+ 3960 127
* 3959 3961
+ 479 3962
= 3963 777
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 775 3968
imp 3969 89
imp 784 3970
imp 769 3971
all 3972
all 3973
imp 3974 89
imp 3957 3975
imp 3976 89
s 293
* 278 127
+ 3979 5
* 3978 3980
+ 127 3981
spec 3942 3982 1177
= 25 307
imp 3984 89
all 3985
imp 3986 89
imp 121 2037
spec 175 5 1177
spec 3988 278 3989
= 128 307
imp 3991 89
all 3992
imp 3993 89
= 25 127
imp 3995 89
all 3996
imp 3997 89
= 113 225
imp 3999 89
all 4000
imp 4001 89
imp 2675 121
imp 4002 4003
= 128 17
imp 4005 89
all 4006
imp 4007 89
imp 108 817
imp 4008 4009
all 4010
spec 125 5 1177
spec 4011 112 4012
spec 4004 278 4013
mp 3998 4014 1177
+ 1673 1
= 4016 307
imp 4017 89
all 4018
imp 4019 89
= 128 1673
imp 4021 89
all 4022
imp 4023 89
* 51 225
= 2671 4025
imp 4026 89
all 4027
imp 4028 89
+ 4025 1
= 4030 5
imp 4031 89
all 4032
imp 4033 89
imp 4034 2675
imp 4029 4035
= 2683 17
imp 4037 89
all 4038
imp 4039 89
imp 108 2687
imp 4040 4041
all 4042
spec 125 112 1177
spec 4043 1650 4044
spec 4036 278 4045
= 112 1650
imp 3660 2675
spec 110 112 1177
spec 4048 1650 4049
= 1 1673
spec 56 112 1177
refl 1650
law 4053
subst 4051 1650 112 4052 4054
mp 4047 4050 4055
mp 4024 4046 4056
= 128 127
imp 4058 89
all 4059
imp 4060 89
= 413 246
imp 4062 89
all 4063
imp 4064 89
= 413 223
imp 4066 89
all 4067
imp 4068 89
= 4030 231
imp 4070 89
all 4071
imp 4072 89
imp 2675 4073
imp 4069 4074
= 413 226
imp 4076 89
all 4077
imp 4078 89
+ 1688 1
= 4080 487
imp 4081 89
all 4082
imp 4083 89
imp 108 4084
imp 4079 4085
all 4086
= 4080 148
imp 4088 89
all 4089
imp 4090 89
imp 108 4091
imp 751 4092
all 4093
all 4094
spec 157 51 1177
spec 4095 168 4096
spec 4087 112 4097
spec 4075 112 4098
spec 417 17 1177
mp 4065 4099 4100
spec 92 112 1177
mp 4061 4101 4102
mp 4020 4057 4103
mp 3994 4015 4104
mp 3987 3990 4105
mp 312 1177 4106
* 1 3980
+ 4108 127
* 4109 279
+ 4110 5
= 3982 4111
spec 3952 4109 1177
s 728
* 4114 3948
+ 225 4115
* 1 3948
+ 4117 225
* 4118 308
+ 4119 17
= 4116 4120
* 3268 1
s 4122
* 3267 442
+ 4124 5
* 4123 4125
+ 442 4126
* 1 4125
+ 4128 442
* 4129 3268
+ 4130 5
= 4127 4131
all 4132
* 3303 1
s 4134
* 3302 17
+ 4136 5
* 4135 4137
+ 17 4138
* 1 4137
+ 4140 17
* 4141 3303
+ 4142 5
= 4139 4143
all 4144
all 4145
spec 726 278 1177
spec 4146 127 4147
spec 4133 5 4148
spec 4121 1 4149
mp 4112 4113 4150
intro 4151
mp 3954 4107 4152
intro 4153
mp 3957 1177 4154
* 771 1
= 4156 3962
imp 4157 89
all 4158
imp 4159 89
* 2382 1
= 4161 5
imp 4162 89
all 4163
imp 4164 89
+ 871 5
= 4166 2419
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 2418 4171
imp 4172 89
imp 4165 4173
imp 2426 4174
+ 4124 112
* 3891 4176
= 169 2428
imp 4178 89
all 4179
imp 4180 89
+ 2433 17
= 904 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
* 2428 1
= 4190 5
imp 4191 89
all 4192
imp 4193 89
+ 904 5
= 4195 4182
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4181 4200
imp 4201 89
imp 4194 4202
imp 4189 4203
all 4204
= 169 3023
imp 4206 89
all 4207
imp 4208 89
+ 3028 17
= 1567 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4209 4215
imp 4216 89
* 3023 1
= 4218 5
imp 4219 89
all 4220
imp 4221 89
+ 1567 5
= 4223 4210
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4209 4228
imp 4229 89
imp 4222 4230
imp 4217 4231
all 4232
all 4233
= 1849 314
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 312 4239
imp 4240 89
+ 1849 5
= 4242 314
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 312 4247
imp 4248 89
imp 732 4249
imp 4241 4250
all 4251
all 4252
all 4253
spec 746 442 1177
spec 4254 225 4255
spec 4234 5 4256
spec 4205 1 4257
spec 4175 4177 4258
mp 784 4259 1177
= 4156 3959
imp 4261 89
all 4262
imp 4263 89
* 443 479
s 4265
* 4266 127
s 4267
= 4161 4268
imp 4269 89
all 4270
imp 4271 89
* 4268 5
= 4161 4273
imp 4274 89
all 4275
imp 4276 89
imp 4272 4277
= 4190 17
imp 4279 89
all 4280
imp 4281 89
= 4190 69
imp 4283 89
all 4284
imp 4285 89
imp 4282 4286
all 4287
spec 581 3888 1177
spec 4288 3891 4289
spec 4278 4176 4290
= 7 442
imp 4292 89
all 4293
imp 4294 89
* 6 479
s 4296
* 4297 1
= 4298 4268
imp 4299 89
all 4300
imp 4301 89
imp 4295 4302
spec 4303 5 1177
mp 769 4304 1177
mp 4264 4291 4305
mp 4160 4260 4306
intro 4307
intro 4308
gen 4309
gen 4310
mp 3974 4155 4311
intro 4312
mp 3977 3983 4313
intro 4314
mp 3944 1177 4315
intro 4316
gen 4317
mp 3899 3922 4318
intro 4319
dne 4320
intro 4321
intro 4322
intro 4323
gen 4324
gen 4325
gen 4326
gen 4327
mp 808 3882 4328
intro 4329
mp 312 1177 1177
intro 4331
intro 4332
mp 320 1177 4333
intro 4334
dne 4335
mp 312 1177 4336
mp 318 1177 1177
intro 4338
intro 4339
mp 320 1177 4340
intro 4341
dne 4342
+ 442 17
= 4344 3927
imp 4345 89
all 4346
imp 4347 89
= 4122 17
imp 4349 89
all 4350
+ 479 112
+ 3308 127
= 4352 4353
imp 4354 89
all 4355
imp 4356 89
* 8 3268
+ 4358 112
= 4344 4359
spec 4355 8 1177
* 18 3303
+ 4362 127
= 1254 4363
* 5 3268
+ 4365 112
= 1 479
refl 442
law 4368
subst 4367 442 4366 1177 4369
* 17 3303
+ 4371 127
+ 4372 1
= 4373 4363
= 1 112
* 3303 5
= 1 4376
refl 4122
law 4378
subst 4377 4122 17 1177 4379
refl 17
law 4381
subst 4375 17 4122 4380 4382
+ 4372 4376
= 4384 1
* 127 225
* 1 4386
* 1 225
* 5 4386
* 5 225
+ 4390 112
+ 4389 4391
+ 5 4392
+ 4388 4393
+ 4387 4394
+ 1 4395
= 1 4363
= 4363 1
+ 4389 4390
+ 5 4399
+ 4388 4400
+ 4387 4401
+ 1 4402
+ 4403 112
* 225 442
* 5 4405
* 5 442
* 17 4405
* 17 442
+ 4408 4409
+ 17 4410
+ 4407 4411
+ 4406 4412
+ 5 4413
+ 4414 127
= 4415 1
+ 4402 112
+ 1 4417
+ 4413 127
+ 5 4419
= 4420 8
= 4419 1
+ 4401 112
+ 4387 4423
+ 4412 127
+ 4406 4425
+ 4406 1
= 4426 4427
= 4425 1
+ 4400 112
+ 4388 4430
+ 4411 127
+ 4407 4432
+ 4407 1
= 4433 4434
= 4432 1
+ 4399 112
+ 5 4437
+ 4410 127
+ 17 4439
= 4440 25
+ 4410 1
+ 4409 1
+ 4408 4443
= 4442 4444
* 442 479
* 112 4446
+ 4447 5
+ 4448 1
+ 4447 8
= 4449 4450
all 4451
spec 23 4389 1177
spec 4452 4390 4453
spec 4445 112 4454
refl 4438
law 4456
subst 4441 4437 4392 4455 4457
+ 4411 1
+ 17 4442
= 4459 4460
+ 112 8
= 159 4462
all 4463
spec 23 5 1177
spec 4464 4399 4465
spec 4461 112 4466
subst 4436 4438 4393 4458 4467
refl 4431
law 4469
subst 4435 4430 4393 4468 4470
+ 4412 1
+ 4407 4459
= 4472 4473
* 17 479
+ 4475 5
+ 4476 1
+ 4475 8
= 4477 4478
all 4479
spec 23 4388 1177
spec 4480 4400 4481
spec 4474 112 4482
subst 4429 4431 4394 4471 4483
refl 4424
law 4485
subst 4428 4423 4394 4484 4486
+ 4413 1
+ 4406 4472
= 4488 4489
* 17 4446
+ 4491 5
+ 4492 1
+ 4491 8
= 4493 4494
all 4495
spec 23 4387 1177
spec 4496 4401 4497
spec 4490 112 4498
subst 4422 4424 4395 4487 4499
refl 4418
law 4501
subst 4421 4417 4395 4500 4502
+ 4414 1
+ 5 4488
= 4504 4505
spec 23 1 1177
spec 22 4402 4507
spec 4506 112 4508
subst 4416 4418 4396 4503 4509
+ 1 127
= 4363 4511
= 4362 1
+ 4386 225
+ 51 4514
* 13 4515
+ 5 17
+ 4405 442
+ 51 4518
* 4517 4519
= 4520 1
+ 4387 4388
+ 1 4522
+ 4523 4400
+ 4406 4407
+ 5 4525
+ 4526 4411
= 4527 1
+ 4522 4400
+ 1 4529
+ 4525 4411
+ 5 4531
= 4532 8
+ 4525 1
+ 4406 4434
= 4534 4535
spec 4496 4388 4497
spec 4536 4400 4537
refl 4530
law 4539
subst 4533 4529 4402 4538 4540
+ 4526 1
+ 5 4534
= 4542 4543
spec 22 4522 4507
spec 4544 4400 4545
subst 4528 4530 4403 4541 4546
* 1 4515
* 5 4515
+ 4548 4549
* 5 4519
* 17 4519
+ 4551 4552
= 4553 1
+ 4523 4549
+ 4526 4552
= 4556 4542
= 4552 1
* 5 51
* 5 4514
+ 4559 4560
* 17 51
* 17 4518
+ 4562 4563
= 4564 1
+ 5 4560
+ 17 4563
= 4567 25
+ 4405 1
* 17 4569
+ 4408 70
= 4570 4571
* 112 8
+ 148 570
= 4573 4574
all 4575
spec 74 5 1177
spec 4576 4386 4577
spec 4572 225 4578
refl 4566
law 4580
subst 4568 4560 4399 4579 4581
+ 1 4563
= 4564 4583
spec 53 5 1177
refl 4561
law 4586
subst 4584 4559 5 4585 4587
subst 4565 4566 4400 4582 4588
* 17 413
+ 4562 70
= 4590 4591
spec 4576 51 4577
spec 4592 4514 4593
subst 4558 4561 4400 4589 4594
refl 4555
law 4596
subst 4557 4549 4400 4595 4597
+ 1 4552
= 4553 4599
= 4551 1
* 1 4514
+ 52 4602
* 5 4518
+ 4559 4604
= 4605 1
+ 1 4602
+ 5 4604
= 4608 8
* 5 4569
+ 4406 59
= 4610 4611
spec 74 1 1177
spec 73 4386 4613
spec 4612 225 4614
refl 4607
law 4616
subst 4609 4602 4522 4615 4617
+ 1 4604
= 4605 4619
spec 53 1 1177
refl 4603
law 4622
subst 4620 52 1 4621 4623
subst 4606 4607 4523 4618 4624
* 5 413
+ 4559 59
= 4626 4627
spec 73 51 4613
spec 4628 4514 4629
subst 4601 4603 4523 4625 4630
refl 4550
law 4632
subst 4600 4548 4523 4631 4633
subst 4554 4555 4524 4598 4634
* 4517 1
+ 59 70
= 4636 4637
spec 80 1 1177
spec 79 5 4639
spec 4638 4515 4640
subst 4521 4550 4524 4635 4641
subst 4521 4524 4403 4547 4642
* 13 3268
* 4517 3303
= 4645 4636
= 3303 1
+ 4514 51
+ 4518 51
= 4649 1
+ 51 225
+ 4386 4651
+ 4405 413
+ 51 4569
= 4653 4654
+ 4446 8
+ 4446 1
+ 5 4657
= 4656 4658
all 4659
spec 34 4386 1177
spec 4660 51 4661
spec 4655 225 4662
+ 225 51
+ 4386 4664
+ 442 51
+ 4405 4666
= 4667 4569
+ 1 442
= 2683 4669
spec 15 225 1177
spec 4670 51 4671
refl 4665
law 4673
subst 4668 4664 4651 4672 4674
+ 4518 1
+ 4405 2683
= 4676 4677
+ 4446 5
+ 4679 1
= 4680 4656
all 4681
spec 23 4386 1177
spec 4682 225 4683
spec 4678 51 4684
subst 4650 4665 4652 4675 4685
subst 4650 4652 4515 4663 4686
s 4514
= 1 4649
+ 4514 0
s 4690
+ 4518 0
s 4692
= 4693 193
add0 4514
law 4695
refl 4691
law 4697
subst 4694 4690 4514 4696 4698
addS 4514 0
law 4700
subst 4650 4691 4688 4699 4701
refl 4648
law 4703
subst 4689 4648 4688 4702 4704
= 3303 193
= 3302 1
+ 51 127
* 4708 225
* 4651 442
= 4710 1
+ 225 4386
spec 4670 4386 4671
+ 4025 4386
* 51 442
+ 4715 4405
+ 1 4405
= 4716 4717
spec 56 225 1177
refl 4714
law 4720
subst 4718 4025 225 4719 4721
* 4651 1
* 225 1
+ 55 4724
= 4723 4725
+ 51 5
* 4727 1
+ 55 59
= 4728 4729
all 4730
spec 80 51 1177
spec 4731 127 4732
spec 4726 225 4733
subst 4711 4714 4712 4722 4734
subst 4711 4712 4514 4713 4735
* 1 442
= 3302 4737
= 226 1
+ 127 51
+ 1 225
= 2671 4741
spec 15 127 1177
spec 4742 51 4743
= 1 4664
= 4664 1
+ 127 0
s 4747
+ 225 0
s 4749
= 4750 193
add0 127
law 4752
refl 4748
law 4754
subst 4751 4747 127 4753 4755
addS 127 0
law 4757
subst 4746 4748 223 4756 4758
refl 4740
law 4760
subst 4745 4740 223 4759 4761
subst 4739 4740 4708 4744 4762
refl 3267
law 4764
subst 4738 223 4708 4763 4765
subst 4707 4709 4514 4736 4766
refl 3268
law 4768
subst 4706 3267 4514 4767 4769
subst 4647 4688 4648 4705 4770
subst 4647 4648 4515 4687 4771
refl 4644
law 4773
subst 4646 3268 4515 4772 4774
= 4362 3308
spec 3864 1 3865
refl 4358
law 4778
subst 4776 8 13 4777 4779
subst 4513 4644 4516 4775 4780
subst 4513 4516 4403 4643 4781
refl 4359
law 4783
subst 4512 4358 4403 4782 4784
subst 4398 4404 4396 4510 4785
subst 4397 4359 4396 4786 4784
+ 4393 4523
+ 4409 127
+ 4408 4789
+ 17 4790
+ 4791 4526
= 4792 1
+ 4388 4392
+ 4387 4794
+ 1 4795
+ 5 4796
+ 4407 4790
+ 4406 4798
+ 5 4799
+ 17 4800
= 4801 1
+ 5 4795
+ 1 4803
+ 17 4799
+ 5 4805
= 4806 8
= 4805 1
+ 5 4794
+ 4387 4809
+ 17 4798
+ 4406 4811
= 4812 4427
+ 17 4434
+ 4407 25
= 4814 4815
+ 5 113
= 4462 4817
all 4818
spec 34 5 1177
spec 4819 4388 4820
spec 4816 4392 4821
refl 4810
law 4823
subst 4813 4809 4394 4822 4824
+ 17 4427
+ 4406 25
= 4826 4827
spec 4819 4387 4820
spec 4828 4794 4829
subst 4808 4810 4395 4825 4830
refl 4804
law 4832
subst 4807 4803 4395 4831 4833
spec 4819 1 4820
spec 32 4795 4835
subst 4802 4804 4396 4834 4836
+ 4392 4523
+ 5 4838
+ 4790 4526
+ 17 4840
= 4841 25
= 4840 1
+ 4388 4391
+ 4387 4844
+ 1 4845
+ 4389 4846
+ 4407 4789
+ 4406 4848
+ 5 4849
+ 4408 4850
= 4851 1
+ 4389 4845
+ 1 4853
+ 4408 4849
+ 5 4855
= 4856 8
= 4855 1
+ 4389 4844
+ 4387 4859
+ 4408 4848
+ 4406 4861
= 4862 4427
+ 4408 4434
+ 4408 1
+ 4407 4865
= 4864 4866
+ 4447 1
+ 5 4868
= 4450 4869
all 4870
spec 34 4389 1177
spec 4871 4388 4872
spec 4867 4391 4873
refl 4860
law 4875
subst 4863 4859 4794 4874 4876
+ 4408 4427
+ 4406 4865
= 4878 4879
spec 4871 4387 4872
spec 4880 4844 4881
subst 4858 4860 4795 4877 4882
refl 4854
law 4884
subst 4857 4853 4795 4883 4885
+ 4408 8
+ 5 4865
= 4887 4888
spec 4871 1 4872
spec 4889 4845 4890
subst 4852 4854 4796 4886 4891
+ 4391 4523
+ 4389 4893
+ 4789 4526
+ 4408 4895
= 4896 4865
= 4895 1
+ 4388 112
+ 4387 4899
+ 1 4900
+ 4390 4901
+ 4407 127
+ 4406 4903
+ 5 4904
+ 4409 4905
= 4906 1
+ 4390 4900
+ 1 4908
+ 4409 4904
+ 5 4910
= 4911 8
= 4910 1
+ 4390 4899
+ 4387 4914
+ 4409 4903
+ 4406 4916
= 4917 4427
+ 4409 4434
+ 4407 4443
= 4919 4920
* 112 479
+ 4922 8
+ 4922 1
+ 5 4924
= 4923 4925
all 4926
spec 34 4390 1177
spec 4927 4388 4928
spec 4921 112 4929
refl 4915
law 4931
subst 4918 4914 4844 4930 4932
+ 4409 4427
+ 4406 4443
= 4934 4935
spec 4927 4387 4928
spec 4936 4899 4937
subst 4913 4915 4845 4933 4938
refl 4909
law 4940
subst 4912 4908 4845 4939 4941
+ 4409 8
+ 5 4443
= 4943 4944
spec 4927 1 4928
spec 4945 4900 4946
subst 4907 4909 4846 4942 4947
+ 112 4523
+ 4390 4949
+ 127 4526
+ 4409 4951
= 4952 4443
= 4951 1
+ 112 4522
+ 1 4955
+ 127 4525
+ 5 4957
= 4958 8
= 4957 1
+ 112 4388
+ 4387 4961
+ 127 4407
+ 4406 4963
= 4964 4427
= 128 4511
spec 15 112 1177
spec 4966 4388 4967
refl 4962
law 4969
subst 4965 4961 4899 4968 4970
+ 127 4427
+ 4406 128
= 4972 4973
+ 225 8
+ 5 2671
= 4975 4976
all 4977
spec 34 112 1177
spec 4978 4387 4979
spec 4974 4388 4980
subst 4960 4962 4900 4971 4981
refl 4956
law 4983
subst 4959 4955 4900 4982 4984
+ 127 8
+ 5 128
= 4986 4987
spec 4978 1 4979
spec 4988 4522 4989
subst 4954 4956 4901 4985 4990
refl 4950
law 4992
subst 4953 4949 4901 4991 4993
+ 4789 1
+ 4409 128
= 4995 4996
+ 4922 5
+ 4998 1
= 4999 4923
all 5000
spec 23 4390 1177
spec 5001 112 5002
spec 4997 4523 5003
subst 4898 4950 4902 4994 5004
subst 4898 4902 4846 4948 5005
refl 4894
law 5007
subst 4897 4893 4846 5006 5008
+ 4790 1
+ 4408 4995
= 5010 5011
spec 4452 4391 4453
spec 5012 4523 5013
subst 4843 4894 4847 5009 5014
subst 4843 4847 4796 4892 5015
refl 4839
law 5017
subst 4842 4838 4796 5016 5018
+ 4791 1
+ 17 5010
= 5020 5021
spec 4464 4392 4465
spec 5022 4523 5023
subst 4793 4839 4797 5019 5024
subst 4793 4797 4396 4837 5025
+ 4393 4122
+ 4791 4376
= 5028 5020
= 4376 1
* 4515 1
* 4519 5
= 5032 1
* 4514 1
+ 55 5034
* 4518 5
+ 343 5036
= 5037 1
+ 1 5034
+ 5 5036
= 5040 8
= 5036 1
* 4386 1
+ 5043 4724
* 4405 5
* 442 5
+ 5045 5046
= 5047 1
+ 4387 4724
+ 4406 5046
= 5050 4427
* 442 1
= 5052 4737
spec 66 225 1177
spec 5053 1 5054
refl 5049
law 5056
subst 5051 4724 4388 5055 5057
+ 1 5046
= 5047 5059
= 5045 1
* 127 4388
* 225 4407
= 5063 1
* 1 127
* 5065 225
* 4390 1
* 5 4724
= 5067 5068
spec 86 1 1177
spec 85 127 5070
spec 5069 225 5071
* 127 1
* 5073 225
* 225 5
* 5075 442
= 5076 4737
= 4724 4388
spec 66 127 1177
spec 5078 1 5079
refl 5074
law 5081
subst 5077 5073 5065 5080 5082
= 1 5076
* 5075 1
* 225 59
= 5085 5086
* 5046 1
* 442 59
= 5088 5089
all 5090
spec 86 127 1177
spec 5091 1 5092
spec 5087 225 5093
subst 5084 5074 5062 5094 5082
subst 5064 5074 5066 5083 5095
subst 5064 5066 4387 5072 5096
* 127 4724
* 225 5046
= 5099 4724
refl 5098
law 5101
subst 5100 4724 4388 5055 5102
* 4405 1
* 225 5052
= 5104 5105
spec 5091 225 5092
spec 5106 1 5107
subst 5061 5098 5062 5103 5108
subst 5061 5062 4387 5097 5109
refl 5044
law 5111
subst 5060 5043 4387 5110 5112
subst 5048 5049 4522 5058 5113
* 4518 1
+ 5104 5052
= 5115 5116
* 4679 1
* 4446 1
+ 5119 59
= 5118 5120
all 5121
spec 80 4386 1177
spec 5122 225 5123
spec 5117 1 5124
subst 5042 5044 4522 5114 5125
refl 5039
law 5127
subst 5041 5034 4522 5126 5128
+ 1 5036
= 5037 5130
spec 56 1 1177
refl 5035
law 5133
subst 5131 55 1 5132 5134
subst 5038 5039 4523 5129 5135
* 4519 1
+ 55 5115
= 5137 5138
spec 4731 4514 4732
spec 5139 1 5140
subst 5033 5035 4523 5136 5141
= 4376 64
subst 5143 3268 4515 4772 4379
subst 5030 5031 4523 5142 5144
refl 5027
law 5146
subst 5029 4122 4523 5145 5147
+ 1 4376
= 4384 5149
= 4372 1
= 4372 4511
= 4371 1
= 4371 70
refl 4365
law 5155
subst 5154 3268 4515 4772 5156
subst 5153 4549 4400 4595 5157
refl 4366
law 5159
subst 5152 4365 4400 5158 5160
subst 5151 4430 4393 4468 5161
+ 4366 4122
refl 5163
law 5164
subst 5150 4366 4393 5162 5165
subst 4385 5027 4788 5148 5166
subst 4385 4788 4396 5026 5167
subst 4385 4396 4359 4787 5168
subst 4374 4122 17 4383 5169
subst 4364 4366 442 4370 5170
mp 4360 4361 5171
intro 5172
mp 4357 1177 5173
intro 5174
gen 5175
mp 4351 1177 5176
intro 5177
dne 5178
mp 4348 1177 5179
intro 5180
gen 5181
mp 317 4343 5182
intro 5183
dne 5184
mp 737 4337 5185
intro 5186
intro 5187
intro 5188
gen 5189
gen 5190
gen 5191
gen 5192
gen 5193
mp 747 4330 5194
intro 5195
* 127 112
+ 5197 17
* 847 5198
+ 112 5199
= 5200 1
* 5 112
* 1 5202
* 17 112
* 1 5204
* 112 112
* 17 5206
* 1 5207
+ 17 5204
+ 5 5209
+ 5208 5210
+ 5205 5211
+ 5203 5212
+ 64 5213
* 5 5198
+ 5215 112
* 5216 223
+ 5217 17
= 1 5218
= 5218 1
+ 5208 5209
+ 5205 5221
+ 5203 5222
+ 64 5223
+ 5224 5
* 5 17
* 17 127
* 5 5227
* 112 127
* 5 5229
* 127 127
* 112 5231
* 5 5232
+ 112 5229
+ 5233 5234
+ 5230 5235
+ 5228 5236
+ 5226 5237
+ 5238 17
= 5239 1
+ 5223 5
+ 64 5241
+ 5237 17
+ 5226 5243
+ 5226 1
= 5244 5245
= 5243 1
+ 5222 5
+ 5203 5248
+ 5236 17
+ 5228 5250
+ 5228 1
= 5251 5252
= 5250 1
+ 5221 5
+ 5205 5255
+ 5235 17
+ 5230 5257
+ 5230 1
= 5258 5259
= 5257 1
+ 5209 5
+ 5208 5262
+ 5234 17
+ 5233 5264
+ 5233 1
= 5265 5266
= 5264 1
+ 5 5204
+ 17 5269
+ 112 25
+ 17 113
= 5271 5272
all 4988
spec 34 17 1177
spec 5274 5 5275
spec 5273 5204 5276
+ 5204 5
+ 17 5278
+ 5229 17
+ 112 5280
= 5281 113
+ 5229 1
+ 1 5229
= 5283 5284
spec 15 5204 1177
spec 5285 5 5286
refl 5279
law 5288
subst 5282 5278 5269 5287 5289
+ 5234 1
+ 112 5283
= 5291 5292
+ 2761 1
= 5294 4986
all 5295
spec 23 17 1177
spec 5296 5204 5297
spec 5293 5 5298
subst 5268 5279 5270 5290 5299
subst 5268 5270 5210 5277 5300
refl 5263
law 5302
subst 5267 5262 5210 5301 5303
+ 5235 1
+ 5233 5291
= 5305 5306
* 225 225
* 127 5308
* 17 5309
+ 5310 5
+ 5311 1
+ 5310 8
= 5312 5313
all 5314
spec 23 5208 1177
spec 5315 5209 5316
spec 5307 5 5317
subst 5261 5263 5211 5304 5318
refl 5256
law 5320
subst 5260 5255 5211 5319 5321
+ 5236 1
+ 5230 5305
= 5323 5324
* 17 4386
+ 5326 5
+ 5327 1
+ 5326 8
= 5328 5329
all 5330
spec 23 5205 1177
spec 5331 5221 5332
spec 5325 5 5333
subst 5254 5256 5212 5322 5334
refl 5249
law 5336
subst 5253 5248 5212 5335 5337
+ 5237 1
+ 5228 5323
= 5339 5340
* 112 225
* 17 5342
+ 5343 5
+ 5344 1
+ 5343 8
= 5345 5346
all 5347
spec 23 5203 1177
spec 5348 5222 5349
spec 5341 5 5350
subst 5247 5249 5213 5338 5351
refl 5242
law 5353
subst 5246 5241 5213 5352 5354
+ 5238 1
+ 5226 5339
= 5356 5357
+ 5278 1
+ 5204 8
= 5359 5360
all 5361
spec 23 64 1177
spec 5362 5223 5363
spec 5358 5 5364
subst 5240 5242 5214 5355 5365
= 5218 42
= 5217 1
+ 5205 17
+ 64 5369
+ 51 112
* 5370 5371
+ 5230 112
+ 5226 5373
* 5374 4708
= 5375 1
+ 64 5203
+ 5377 5222
+ 5226 5228
+ 5379 1
+ 5226 5252
= 5380 5381
spec 5362 5203 5363
spec 5382 5222 5383
* 64 5371
* 5369 5371
+ 5385 5386
* 5226 4708
* 5373 4708
+ 5388 5389
= 5390 1
+ 5377 5386
+ 5379 5389
= 5393 5380
= 5389 1
+ 5205 5208
+ 5396 5209
+ 5230 5233
+ 5398 1
+ 5230 5266
= 5399 5400
spec 5331 5208 5332
spec 5401 5209 5402
* 5205 5371
* 17 5371
+ 5404 5405
* 5230 4708
* 112 4708
+ 5407 5408
= 5409 1
+ 5396 5405
+ 5398 5408
= 5412 5399
= 5408 1
+ 4562 5204
* 112 51
+ 5416 5229
= 5417 5284
spec 53 17 1177
refl 5415
law 5420
subst 5418 4562 17 5419 5421
* 112 413
+ 5416 570
= 5423 5424
* 127 8
* 127 5
+ 5427 5073
= 5426 5428
all 5429
spec 74 17 1177
spec 5430 51 5431
spec 5425 112 5432
subst 5414 5415 5209 5422 5433
refl 5411
law 5435
subst 5413 5405 5209 5434 5436
+ 1 5408
= 5409 5438
= 5407 1
* 5205 51
* 5205 112
+ 5441 5442
* 5230 51
* 5230 127
+ 5444 5445
= 5446 1
+ 5205 5442
+ 5230 5445
= 5449 5259
= 5445 1
* 5204 112
* 1 5452
* 5229 127
* 5 5454
= 5455 59
* 5229 1
* 112 5073
= 5457 5458
* 5427 1
* 127 59
= 5460 5461
all 5462
spec 86 17 1177
spec 5463 112 5464
spec 5459 112 5465
refl 5453
law 5467
subst 5456 5452 5207 5466 5468
* 5230 1
* 5 5457
= 5470 5471
spec 85 5204 5070
spec 5472 112 5473
subst 5451 5453 5208 5469 5474
refl 5448
law 5476
subst 5450 5442 5208 5475 5477
+ 1 5445
= 5446 5479
spec 53 5205 1177
refl 5443
law 5482
subst 5480 5441 5205 5481 5483
subst 5447 5448 5396 5478 5484
* 5230 413
+ 5444 5470
= 5486 5487
* 5326 8
* 5326 5
* 5326 1
+ 5490 5491
= 5489 5492
all 5493
spec 74 5205 1177
spec 5494 51 5495
spec 5488 112 5496
subst 5440 5443 5396 5485 5497
refl 5406
law 5499
subst 5439 5404 5396 5498 5500
subst 5410 5411 5397 5437 5501
* 5373 1
+ 5470 570
= 5503 5504
* 5327 1
+ 5491 59
= 5506 5507
all 5508
spec 80 5205 1177
spec 5509 17 5510
spec 5505 5371 5511
subst 5395 5406 5397 5502 5512
subst 5395 5397 5222 5403 5513
refl 5392
law 5515
subst 5394 5386 5222 5514 5516
+ 1 5389
= 5390 5518
= 5388 1
* 64 51
* 64 112
+ 5521 5522
* 5226 51
* 5226 127
+ 5524 5525
= 5526 1
+ 64 5522
+ 5226 5525
= 5529 5245
* 5226 1
* 5 70
= 5531 5532
spec 85 5 5070
spec 5533 112 5534
refl 5528
law 5536
subst 5530 5522 5203 5535 5537
+ 1 5525
= 5526 5539
spec 53 64 1177
refl 5523
law 5542
subst 5540 5521 64 5541 5543
subst 5527 5528 5377 5538 5544
* 5226 413
+ 5524 5531
= 5546 5547
* 5204 8
* 5204 5
* 5204 1
+ 5550 5551
= 5549 5552
all 5553
spec 74 64 1177
spec 5554 51 5555
spec 5548 112 5556
subst 5520 5523 5377 5545 5557
refl 5387
law 5559
subst 5519 5385 5377 5558 5560
subst 5391 5392 5378 5517 5561
* 5374 1
+ 5531 5503
= 5563 5564
* 5278 1
+ 5551 59
= 5566 5567
all 5568
spec 80 64 1177
spec 5569 5369 5570
spec 5565 5371 5571
subst 5376 5387 5378 5562 5572
subst 5376 5378 5224 5384 5573
* 5370 246
* 5374 223
= 5576 5563
= 223 1
spec 4966 51 4967
= 1 4740
= 4740 1
= 4748 193
add0 112
law 5583
refl 1264
law 5585
subst 5582 1263 112 5584 5586
addS 112 0
law 5588
subst 5581 1264 246 5587 5589
refl 1258
law 5591
subst 5580 1258 246 5590 5592
subst 5578 1258 5371 5579 5593
refl 5575
law 5595
subst 5577 246 5371 5594 5596
* 1 223
= 5217 5598
= 5216 1
+ 64 5205
+ 5601 17
+ 5226 5230
+ 5603 1
+ 5226 5259
= 5604 5605
spec 5362 5205 5363
spec 5606 17 5607
= 5216 1254
= 5215 1
* 1 5269
* 5 25
+ 5226 59
= 5612 5613
spec 73 5 4613
spec 5614 5204 5615
= 5215 59
= 5198 1
= 5198 42
= 5073 5065
spec 66 112 1177
spec 5620 17 5621
refl 716
law 5623
subst 5619 626 5204 5622 5624
subst 5618 5278 5269 5287 5625
refl 719
law 5627
subst 5617 716 5269 5626 5628
subst 5610 5611 5601 5616 5629
refl 720
law 5631
subst 5609 719 5601 5630 5632
subst 5600 5602 5370 5608 5633
refl 721
law 5635
subst 5599 720 5370 5634 5636
subst 5368 5575 5372 5597 5637
subst 5368 5372 5224 5574 5638
refl 722
law 5640
subst 5367 721 5224 5639 5641
subst 5220 5225 5214 5366 5642
subst 5219 722 5214 5643 5641
+ 5208 5269
+ 5205 5645
+ 5203 5646
+ 64 5647
+ 17 5648
+ 17 5229
+ 5233 5650
+ 5230 5651
+ 5228 5652
+ 5226 5653
+ 112 5654
= 5655 1
+ 17 5647
+ 64 5657
+ 112 5653
+ 5226 5659
= 5660 5245
= 5659 1
+ 17 5646
+ 5203 5663
+ 112 5652
+ 5228 5665
= 5666 5252
= 5665 1
+ 17 5645
+ 5205 5669
+ 112 5651
+ 5230 5671
= 5672 5259
= 5671 1
+ 5208 5270
+ 112 5650
+ 5233 5676
= 5677 5266
refl 5675
law 5679
subst 5678 5270 5210 5277 5680
+ 112 5266
+ 5233 113
= 5682 5683
spec 5274 5208 5275
spec 5684 5269 5685
subst 5674 5675 5211 5681 5686
refl 5670
law 5688
subst 5673 5669 5211 5687 5689
+ 112 5259
+ 5230 113
= 5691 5692
spec 5274 5205 5275
spec 5693 5645 5694
subst 5668 5670 5212 5690 5695
refl 5664
law 5697
subst 5667 5663 5212 5696 5698
+ 112 5252
+ 5228 113
= 5700 5701
spec 5274 5203 5275
spec 5702 5646 5703
subst 5662 5664 5213 5699 5704
refl 5658
law 5706
subst 5661 5657 5213 5705 5707
+ 112 5245
+ 5226 113
= 5709 5710
spec 5274 64 5275
spec 5711 5647 5712
subst 5656 5658 5214 5708 5713
= 5200 113
= 5199 1
* 1 112
+ 1 5717
+ 51 5718
* 5719 5269
* 5 127
+ 5 5721
+ 51 5722
* 5723 5650
= 5724 1
+ 5203 5396
+ 64 5726
+ 5269 5727
+ 5228 5398
+ 5226 5729
+ 5650 5730
= 5731 1
+ 5208 5204
+ 5205 5733
+ 5203 5734
+ 64 5735
+ 5 5736
+ 5233 5229
+ 5230 5738
+ 5228 5739
+ 5226 5740
+ 17 5741
= 5742 1
+ 5 5735
+ 64 5744
+ 17 5740
+ 5226 5746
= 5747 5245
= 5746 1
+ 5 5734
+ 5203 5750
+ 17 5739
+ 5228 5752
= 5753 5252
= 5752 1
+ 5 5733
+ 5205 5756
+ 17 5738
+ 5230 5758
= 5759 5259
+ 17 5266
+ 5233 25
= 5761 5762
spec 4819 5208 4820
spec 5763 5204 5764
refl 5757
law 5766
subst 5760 5756 5645 5765 5767
+ 17 5259
+ 5230 25
= 5769 5770
spec 4819 5205 4820
spec 5771 5733 5772
subst 5755 5757 5646 5768 5773
refl 5751
law 5775
subst 5754 5750 5646 5774 5776
+ 17 5252
+ 5228 25
= 5778 5779
spec 4819 5203 4820
spec 5780 5734 5781
subst 5749 5751 5647 5777 5782
refl 5745
law 5784
subst 5748 5744 5647 5783 5785
+ 17 5245
+ 5226 25
= 5787 5788
spec 4819 64 4820
spec 5789 5735 5790
subst 5743 5745 5648 5786 5791
+ 5204 5727
+ 5 5793
+ 5229 5730
+ 17 5795
= 5796 25
= 5795 1
+ 5204 5726
+ 64 5799
+ 5229 5729
+ 5226 5801
= 5802 5245
= 5801 1
+ 5204 5396
+ 5203 5805
+ 5229 5398
+ 5228 5807
= 5808 5252
= 5807 1
+ 5204 5208
+ 5205 5811
+ 5229 5233
+ 5230 5813
= 5814 5259
spec 5285 5208 5286
refl 5812
law 5817
subst 5815 5811 5733 5816 5818
+ 5229 5259
+ 5230 5283
= 5820 5821
+ 4386 8
+ 4386 1
+ 5 5824
= 5823 5825
all 5826
spec 34 5204 1177
spec 5827 5205 5828
spec 5822 5208 5829
subst 5810 5812 5734 5819 5830
refl 5806
law 5832
subst 5809 5805 5734 5831 5833
+ 5229 5252
+ 5228 5283
= 5835 5836
spec 5827 5203 5828
spec 5837 5396 5838
subst 5804 5806 5735 5834 5839
refl 5800
law 5841
subst 5803 5799 5735 5840 5842
+ 5229 5245
+ 5226 5283
= 5844 5845
spec 5827 64 5828
spec 5846 5726 5847
subst 5798 5800 5736 5843 5848
refl 5794
law 5850
subst 5797 5793 5736 5849 5851
+ 5650 1
+ 17 5283
= 5853 5854
spec 4464 5204 4465
spec 5855 5727 5856
subst 5732 5794 5737 5852 5857
subst 5732 5737 5648 5792 5858
* 51 5269
* 5718 5269
+ 5860 5861
* 51 5650
* 5722 5650
+ 5863 5864
= 5865 1
+ 5269 5861
+ 5650 5864
= 5868 5853
= 5864 1
+ 5203 5208
+ 5601 5871
+ 5228 5233
+ 5603 5873
= 5874 1
+ 5205 5871
+ 64 5876
+ 5230 5873
+ 5226 5878
= 5879 5245
+ 5230 5252
+ 5228 5259
= 5881 5882
+ 5326 1
+ 5 5884
= 5329 5885
all 5886
spec 34 5205 1177
spec 5887 5203 5888
spec 5883 5208 5889
refl 5877
law 5891
subst 5880 5876 5726 5890 5892
spec 5606 5871 5607
subst 5875 5877 5727 5893 5894
* 5717 5269
+ 5611 5896
* 5 5650
* 5721 5650
+ 5898 5899
= 5900 1
+ 5601 5896
+ 5603 5899
= 5903 5604
= 5899 1
* 5717 5
* 5717 5204
+ 5906 5907
* 5721 17
* 5721 5229
+ 5909 5910
= 5911 1
+ 5203 5907
+ 5228 5910
= 5914 5252
= 5910 1
* 112 5204
* 1 5917
* 127 5229
* 5 5919
= 5920 59
= 5919 1
* 626 112
* 5197 127
= 5924 5065
refl 5923
law 5926
subst 5925 626 5204 5622 5927
= 1 5924
* 5197 1
* 127 570
= 5930 5931
all 5087
spec 86 112 1177
spec 5933 17 5934
spec 5932 112 5935
subst 5929 5923 5917 5936 5927
subst 5922 5923 5452 5928 5937
subst 5922 5452 5207 5466 5938
refl 5918
law 5940
subst 5921 5917 5207 5939 5941
* 5721 1
* 5 5073
= 5943 5944
spec 85 112 5070
spec 5945 5204 5946
subst 5916 5918 5208 5942 5947
refl 5913
law 5949
subst 5915 5907 5208 5948 5950
+ 1 5910
= 5911 5952
= 5909 1
* 1 148
* 5 146
= 5956 59
spec 5620 5 5621
refl 5955
law 5959
subst 5957 148 5202 5958 5960
spec 5945 5 5946
subst 5954 5955 5203 5961 5962
refl 5908
law 5964
subst 5953 5906 5203 5963 5965
subst 5912 5913 5871 5951 5966
* 5721 25
+ 5909 5943
= 5968 5969
* 17 225
* 5971 8
* 5971 5
* 5971 1
+ 5973 5974
= 5972 5975
all 5976
spec 74 5717 1177
spec 5977 5 5978
spec 5970 5204 5979
subst 5905 5908 5871 5967 5980
refl 5902
law 5982
subst 5904 5896 5871 5981 5983
+ 1 5899
= 5900 5985
refl 5897
law 5987
subst 5986 5611 5601 5616 5988
subst 5901 5902 5872 5984 5989
* 5722 1
+ 59 5943
= 5991 5992
spec 79 5717 4639
spec 5993 5269 5994
subst 5870 5897 5872 5990 5995
subst 5870 5872 5727 5895 5996
refl 5867
law 5998
subst 5869 5861 5727 5997 5999
+ 1 5864
= 5865 6001
= 5863 1
* 51 5204
+ 343 6004
* 51 5229
+ 1688 6006
= 6007 1
+ 5 6004
+ 17 6006
= 6010 25
spec 56 5204 1177
refl 6009
law 6013
subst 6011 6004 5204 6012 6014
+ 1 6006
= 6007 6016
spec 56 5 1177
refl 6005
law 6019
subst 6017 343 5 6018 6020
subst 6008 6009 5269 6015 6021
* 51 25
+ 1688 55
= 6023 6024
* 51 8
+ 343 55
= 6026 6027
all 6028
spec 74 51 1177
spec 6029 5 6030
spec 6025 5204 6031
subst 6003 6005 5269 6022 6032
refl 5862
law 6034
subst 6002 5860 5269 6033 6035
subst 5866 5867 5728 6000 6036
* 5723 1
+ 55 5991
= 6038 6039
spec 4731 5718 4732
spec 6040 5269 6041
subst 5725 5862 5728 6037 6042
subst 5725 5728 5648 5859 6043
* 5719 716
* 5723 5198
= 6046 6038
refl 6045
law 6048
subst 6047 716 5269 5626 6049
* 1 5198
= 5199 6051
= 847 1
+ 5718 51
+ 5722 51
= 6055 1
+ 51 5717
+ 1 6057
+ 5 413
+ 51 8
= 6059 6060
spec 34 1 1177
spec 33 51 6062
spec 6061 5717 6063
+ 5717 51
+ 1 6065
+ 5721 51
+ 5 6067
= 6068 8
+ 5721 1
+ 1 5721
= 6070 6071
spec 15 5717 1177
spec 6072 51 6073
refl 6066
law 6075
subst 6069 6065 6057 6074 6076
+ 5722 1
+ 5 6070
= 6078 6079
spec 22 5717 4507
spec 6080 51 6081
subst 6056 6066 6058 6077 6082
subst 6056 6058 5719 6064 6083
s 5718
= 1 6055
+ 5718 0
s 6087
+ 5722 0
s 6089
= 6090 193
add0 5718
law 6092
refl 6088
law 6094
subst 6091 6087 5718 6093 6095
addS 5718 0
law 6097
subst 6056 6088 6085 6096 6098
refl 6054
law 6100
subst 6086 6054 6085 6099 6101
= 847 193
= 231 1
* 5371 1
* 4708 5
= 6106 1
+ 55 570
+ 343 5427
= 6109 1
+ 1 570
+ 5 5427
= 6112 8
spec 5620 1 5621
refl 6111
law 6115
subst 6113 570 5717 6114 6116
+ 1 5427
= 6109 6118
refl 6108
law 6120
subst 6119 55 1 5132 6121
subst 6110 6111 5718 6117 6122
* 4708 1
+ 55 5073
= 6124 6125
spec 4731 112 4732
spec 6126 1 6127
subst 6107 6108 5718 6123 6128
= 231 64
refl 251
law 6131
subst 6130 246 5371 5594 6132
subst 6104 6105 5718 6129 6133
refl 715
law 6135
subst 6103 251 5718 6134 6136
subst 6053 6085 6054 6102 6137
subst 6053 6054 5719 6084 6138
refl 717
law 6140
subst 6052 715 5719 6139 6141
subst 5716 6045 5720 6050 6142
subst 5716 5720 5648 6044 6143
refl 718
law 6145
subst 5715 717 5648 6144 6146
subst 5201 5649 5214 5714 6147
subst 5201 5214 722 5644 6148
gen 6149
gen 6150
gen 6151
gen 6152
mp 727 5196 6153
intro 6154
imp 696 3895
all 6156
imp 6157 89
all 6158
imp 6159 89
imp 204 6160
all 6161
spec 6161 1 1177
spec 92 1 1177
mp 92 6163 6164
intro 6165
imp 263 3895
all 6167
imp 6168 89
all 6169
imp 6170 89
imp 219 6171
imp 6161 6172
all 6173
= 7 0
imp 6175 89
all 6176
imp 6177 89
imp 6178 705
all 6179
imp 6180 89
all 6181
imp 6182 89
imp 97 6183
ind 6161
* 6 112
s 6186
* 6187 1
* 279 0
s 6189
= 6188 6190
imp 6191 89
all 6192
imp 6193 89
imp 6178 6194
all 6195
spec 6181 0 1177
spec 181 1 1177
imp 97 186
imp 361 6199
= 385 17
imp 6201 89
all 6202
imp 6203 89
imp 108 1779
imp 6204 6205
all 6206
spec 125 193 1177
spec 6207 0 6208
spec 6200 1 6209
mp 6178 6210 1177
spec 97 1 1177
mp 97 6211 6212
mp 180 6198 6213
intro 6214
dne 6215
intro 6216
gen 6217
mp 6196 6197 6218
intro 6219
intro 6220
mp 6184 6185 6221
spec 3827 5 3828
mp 102 6223 3830
mp 219 6224 1177
mp 204 1177 6225
= 7 223
imp 6227 89
all 6228
imp 6229 89
* 3303 17
s 6231
= 3905 6232
imp 6233 89
all 6234
imp 6235 89
imp 6230 6236
all 6237
imp 6238 89
all 6239
imp 6240 89
* 657 5
= 6242 4123
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
= 113 112
imp 6249 89
all 6250
imp 6251 89
* 771 5
= 6253 4135
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 3886 6260
imp 4061 6261
imp 3301 6262
imp 3294 6263
imp 2831 3351
imp 561 6265
all 6266
* 866 5
s 4161
= 6268 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 219 6276
imp 3432 6277
imp 6267 6278
imp 3347 6279
all 6280
= 413 479
imp 6282 89
all 6283
imp 6284 89
= 59 871
imp 6286 89
all 6287
imp 6288 89
imp 641 6289
imp 561 6290
all 6291
* 899 5
* 2527 1
s 6294
= 6293 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 219 6302
imp 652 6303
imp 6292 6304
imp 6285 6305
all 6306
all 6307
spec 673 112 1177
spec 6308 17 6309
spec 6281 17 6310
spec 6264 5 6311
mp 637 6312 1177
mp 648 6313 1177
spec 92 17 1177
mp 6252 6314 6315
mp 921 6316 1177
= 7 226
imp 6318 89
all 6319
imp 6320 89
* 4266 17
s 6322
= 4298 6323
imp 6324 89
all 6325
imp 6326 89
imp 6321 6327
all 6328
imp 6329 89
all 6330
imp 6331 89
= 7 443
imp 6333 89
all 6334
imp 6335 89
* 3576 1
* 3607 17
s 6338
= 6337 6339
imp 6340 89
all 6341
imp 6342 89
imp 6336 6343
all 6344
imp 6345 89
all 6346
imp 6347 89
* 127 6323
+ 6349 17
* 4266 6350
s 6351
= 4298 6352
imp 6353 89
all 6354
imp 6355 89
imp 6321 6356
all 6357
* 17 4123
+ 6359 1
spec 6346 6360 1177
* 899 1
= 6362 5
imp 6363 89
all 6364
imp 6365 89
s 4376
* 3959 6367
* 112 6367
+ 6369 5
* 3303 6370
s 6371
= 1 6352
* 4266 1
s 6374
* 127 6375
+ 6376 1
* 4266 6377
s 6378
* 4268 6375
= 6379 6380
* 3607 1
s 6382
* 5 6383
+ 6384 1
* 3607 6385
s 6386
* 3607 5
s 6388
* 6389 6383
= 6387 6390
all 6391
spec 684 3303 1177
spec 6392 112 6393
spec 6381 5 6394
refl 6372
law 6396
subst 6373 6372 6368 6395 6397
= 1 127
imp 6399 89
* 4268 6323
= 4298 6401
imp 6402 89
all 6403
imp 6404 89
* 3607 225
s 6406
= 6362 6407
imp 6408 89
all 6409
imp 6410 89
* 6407 5
= 6362 6412
imp 6413 89
all 6414
imp 6415 89
imp 6411 6416
= 4218 17
imp 6418 89
all 6419
imp 6420 89
= 4218 69
imp 6422 89
all 6423
imp 6424 89
imp 6421 6425
all 6426
* 193 442
s 6428
spec 581 6429 1177
spec 6427 3959 6430
spec 6417 6367 6431
= 7 225
imp 6433 89
all 6434
imp 6435 89
= 6337 6407
imp 6437 89
all 6438
imp 6439 89
imp 4295 6440
spec 6441 1 1177
spec 210 1 1177
spec 209 127 6443
spec 584 1 1177
spec 583 127 6445
mp 6321 6446 1177
mp 2679 6444 6447
mp 6400 6448 1177
mp 6436 6442 6449
mp 4302 6432 6450
mp 6405 1177 6451
intro 6452
* 3607 112
s 6454
* 6407 6455
= 6337 6456
imp 6457 89
all 6458
imp 6459 89
subst 1027 1 127 1177 1285
* 443 871
s 6462
* 6463 1
= 6464 5
imp 6465 89
all 6466
imp 6467 89
* 6367 3959
= 1 6401
* 4268 1
* 1 4268
= 6471 6472
spec 66 3959 1177
spec 6473 6367 6474
refl 6368
law 6476
subst 6470 6368 6469 6475 6477
* 2497 1
= 6479 6323
imp 6480 89
all 6481
imp 6482 89
= 6464 6455
imp 6484 89
all 6485
imp 6486 89
* 6455 5
= 6464 6488
imp 6489 89
all 6490
imp 6491 89
imp 6487 6492
* 984 904
s 6494
* 6495 1
= 6496 17
imp 6497 89
all 6498
imp 6499 89
= 6496 69
imp 6501 89
all 6502
imp 6503 89
imp 6500 6504
all 6505
spec 581 2468 1177
spec 6506 6367 6507
spec 6493 3959 6508
* 2468 17
= 6510 6367
spec 6481 17 1177
mp 6511 6512 1177
intro 6513
mp 6483 6509 6514
subst 6468 6469 6368 6478 6515
subst 6460 127 1 6461 6516
mp 6405 1177 6517
intro 6518
mp 6400 6453 6519
intro 6520
dne 6521
subst 6366 6368 6372 6398 6522
intro 6523
gen 6524
mp 6358 6361 6525
intro 6526
mp 6348 1177 6527
intro 6528
gen 6529
mp 6245 1177 6530
intro 6531
dne 6532
mp 6332 1177 6533
intro 6534
gen 6535
mp 6248 6317 6536
intro 6537
dne 6538
mp 6241 1177 6539
intro 6540
gen 6541
mp 6159 6226 6542
intro 6543
dne 6544
intro 6545
intro 6546
gen 6547
mp 6174 6222 6548
mp 6162 6166 6549
intro 6550
intro 6551
gen 6552
gen 6553
mp 714 6155 6554
intro 6555
s 148
* 17 6557
+ 6558 5
* 112 6559
s 6560
= 6561 1
* 17 17
* 5 6563
* 1 6564
+ 1287 5226
+ 6565 6566
+ 51 6567
s 626
* 6569 6557
= 1 6570
= 6570 1
+ 51 5226
+ 51 1287
* 6573 6574
+ 51 5204
+ 51 5202
* 6576 6577
= 6578 1
+ 6565 5226
+ 6574 6580
* 5 5207
+ 6582 5204
+ 6577 6583
= 6584 1
+ 1287 6580
+ 51 6586
+ 5202 6583
+ 51 6588
= 6589 413
+ 6582 1
+ 5202 6591
+ 5202 1
+ 6582 6593
= 6592 6594
+ 5227 8
+ 5227 1
+ 5 6597
= 6596 6598
all 6599
spec 34 1287 1177
spec 6600 6565 6601
spec 6595 5226 6602
refl 6587
law 6604
subst 6590 6586 6567 6603 6605
+ 6577 1
+ 51 6593
= 6607 6608
+ 4727 1
= 6610 6060
all 6611
spec 23 51 1177
spec 6612 1287 6613
spec 6609 6580 6614
subst 6585 6587 6568 6606 6615
* 51 6574
* 5226 6574
+ 6617 6618
* 51 6577
* 5204 6577
+ 6620 6621
= 6622 1
+ 6574 6618
+ 6577 6621
= 6625 6607
= 6621 1
+ 5226 6565
+ 5204 1
+ 1 5204
= 6629 6630
spec 15 5226 1177
spec 6631 6565 6632
* 5226 1287
+ 5524 6634
* 5204 51
* 5204 5202
+ 6636 6637
= 6638 1
+ 5226 6634
+ 5204 6637
= 6641 6629
= 6637 1
* 1 6563
* 5 6644
* 5 5206
* 17 6646
= 6647 1
* 64 6563
spec 5533 6563 5534
* 59 6563
* 69 5206
* 1 5206
= 6652 6653
= 70 1287
spec 66 5 1177
spec 6655 1 6656
refl 6651
law 6658
subst 6654 59 64 6657 6659
= 1 6652
* 148 1
* 112 59
= 6662 6663
all 6664
spec 86 5 1177
spec 6665 1 6666
spec 84 6563 6667
subst 6661 6651 6645 6668 6659
subst 6648 6651 6649 6660 6669
subst 6648 6649 6565 6650 6670
* 17 1287
* 5 6672
* 112 5202
* 17 6674
= 6675 70
= 6674 1
* 1287 17
* 5202 1
* 5 570
= 6679 6680
spec 85 17 5070
spec 6681 17 6682
* 70 17
* 148 112
= 6685 5717
= 570 5717
spec 66 17 1177
spec 6687 1 6688
refl 6684
law 6690
subst 6686 70 1287 6689 6691
= 1 6685
spec 5463 1 5464
spec 6664 17 6694
subst 6693 6684 6672 6695 6691
subst 6677 6684 6678 6692 6696
subst 6677 6678 6644 6683 6697
refl 6673
law 6699
subst 6676 6672 6644 6698 6700
* 17 570
= 5551 6702
spec 6665 17 6666
spec 6703 1287 6704
subst 6643 6673 6645 6701 6705
subst 6643 6645 6565 6671 6706
refl 6640
law 6708
subst 6642 6634 6565 6707 6709
+ 1 6637
= 6638 6711
spec 53 5226 1177
refl 6635
law 6714
subst 6712 5524 5226 6713 6715
subst 6639 6640 6628 6710 6716
* 5204 413
+ 6636 5551
= 6718 6719
* 5229 8
* 5229 5
+ 6722 5457
= 6721 6723
all 6724
spec 74 5226 1177
spec 6725 51 6726
spec 6720 1287 6727
subst 6627 6635 6628 6717 6728
subst 6627 6628 6580 6633 6729
refl 6624
law 6731
subst 6626 6618 6580 6730 6732
+ 1 6621
= 6622 6734
= 6620 1
* 51 51
* 51 1287
+ 6737 6738
* 51 5202
+ 6737 6740
= 6741 1
+ 51 6738
+ 51 6740
= 6744 413
spec 56 1287 1177
refl 6743
law 6747
subst 6745 6738 1287 6746 6748
+ 1 6740
= 6741 6750
spec 56 51 1177
refl 6739
law 6753
subst 6751 6737 51 6752 6754
subst 6742 6743 6574 6749 6755
* 51 413
+ 6737 55
= 6757 6758
spec 6029 51 6030
spec 6759 1287 6760
subst 6736 6739 6574 6756 6761
refl 6619
law 6763
subst 6735 6617 6574 6762 6764
subst 6623 6624 6581 6733 6765
* 6576 1
+ 55 5551
= 6767 6768
spec 4731 5226 4732
spec 6769 6574 6770
subst 6579 6619 6581 6766 6771
subst 6579 6581 6568 6616 6772
* 6573 675
* 6576 6557
= 6775 6767
= 6557 1
+ 1287 51
+ 1 5202
= 6593 6779
spec 15 1287 1177
spec 6780 51 6781
s 1287
+ 5202 51
= 1 6784
= 6784 1
+ 1287 0
s 6787
+ 5202 0
s 6789
= 6790 193
add0 1287
law 6792
refl 6788
law 6794
subst 6791 6787 1287 6793 6795
addS 1287 0
law 6797
subst 6786 6788 6783 6796 6798
refl 6778
law 6800
subst 6785 6778 6783 6799 6801
= 6557 193
refl 675
law 6804
subst 6803 70 1287 6689 6805
subst 6777 6783 6778 6802 6806
subst 6777 6778 6574 6782 6807
refl 6774
law 6809
subst 6776 675 6574 6808 6810
* 1 6557
= 6570 6812
= 6569 1
+ 5226 51
spec 6631 51 6632
s 5226
+ 5204 51
= 1 6818
= 6818 1
+ 5226 0
s 6821
+ 5204 0
s 6823
= 6824 193
add0 5226
law 6826
refl 6822
law 6828
subst 6825 6821 5226 6827 6829
addS 5226 0
law 6831
subst 6820 6822 6817 6830 6832
refl 6815
law 6834
subst 6819 6815 6817 6833 6835
= 6569 193
spec 6687 5 6688
refl 680
law 6839
subst 6837 69 5226 6838 6840
subst 6814 6817 6815 6836 6841
subst 6814 6815 6573 6816 6842
refl 681
law 6844
subst 6813 680 6573 6843 6845
subst 6572 6774 6575 6811 6846
subst 6572 6575 6568 6773 6847
subst 6571 681 6568 6848 6845
+ 6567 51
+ 5202 5204
+ 6582 6851
+ 6852 51
= 6853 1
+ 51 6566
+ 6565 6855
+ 6582 413
+ 51 6591
= 6857 6858
* 17 5232
+ 6860 8
+ 6860 1
+ 5 6862
= 6861 6863
all 6864
spec 34 6565 1177
spec 6865 51 6866
spec 6859 6566 6867
+ 6566 51
+ 6565 6869
+ 6851 51
+ 6582 6871
= 6872 6591
= 6871 1
+ 1287 6573
+ 5202 413
= 6876 6608
spec 6600 51 6601
spec 6877 5226 6878
+ 1287 6815
+ 5202 6818
= 6881 6593
refl 6880
law 6883
subst 6882 6815 6573 6816 6884
+ 6851 1
+ 5202 6629
= 6886 6887
+ 5227 5
+ 6889 1
= 6890 6596
all 6891
spec 23 1287 1177
spec 6892 5226 6893
spec 6888 51 6894
subst 6874 6880 6875 6885 6895
subst 6874 6875 6855 6879 6896
refl 6870
law 6898
subst 6873 6869 6855 6897 6899
+ 6852 1
+ 6582 6886
= 6901 6902
+ 6860 5
+ 6904 1
= 6905 6861
all 6906
spec 23 6565 1177
spec 6907 6566 6908
spec 6903 51 6909
subst 6854 6870 6856 6900 6910
subst 6854 6856 6568 6868 6911
s 6567
= 1 6853
+ 6567 0
s 6915
+ 6852 0
s 6917
= 6918 193
add0 6567
law 6920
refl 6916
law 6922
subst 6919 6915 6567 6921 6923
addS 6567 0
law 6925
subst 6854 6916 6913 6924 6926
refl 6850
law 6928
subst 6914 6850 6913 6927 6929
= 6561 193
= 6560 1
* 1 5226
+ 6933 5
+ 1 6934
* 17 6935
* 5 5204
+ 6937 17
+ 5 6938
* 112 6939
= 6940 1
* 17 6934
+ 70 6942
* 112 6938
+ 148 6944
= 6945 1
+ 1287 6942
+ 5202 6944
= 6948 6593
= 6944 1
* 17 6933
+ 6951 69
* 112 6937
+ 6953 626
= 6954 1
+ 6565 69
+ 6582 626
= 6957 6591
refl 6956
law 6959
subst 6958 69 5226 6838 6960
+ 1 626
= 6954 6962
= 6953 1
* 17 5226
* 1 6965
* 5 5917
= 6967 59
= 5917 1
* 5226 17
spec 6703 17 6704
* 69 17
= 5923 5717
refl 6972
law 6974
subst 6973 69 5226 6838 6975
= 1 5923
* 626 1
* 112 70
= 6978 6979
spec 5463 5 5464
spec 6980 17 6981
subst 6977 6972 6965 6982 6975
subst 6969 6972 6970 6976 6983
subst 6969 6970 6564 6971 6984
refl 6966
law 6986
subst 6968 6965 6564 6985 6987
* 1287 5226
spec 6681 5226 6682
* 70 5226
* 148 5204
= 6992 5205
refl 6991
law 6994
subst 6993 70 1287 6689 6995
= 1 6992
spec 6664 5226 6694
subst 6997 6991 6951 6998 6995
subst 6964 6991 6989 6996 6999
subst 6964 6989 6966 6990 7000
subst 6964 6966 6565 6988 7001
refl 6952
law 7003
subst 6963 6951 6565 7002 7004
subst 6955 6956 6580 6961 7005
+ 6937 1
* 112 7007
+ 6953 570
= 7008 7009
spec 5430 6933 5431
spec 7010 5 7011
subst 6950 6952 6580 7006 7012
refl 6947
law 7014
subst 6949 6942 6580 7013 7015
+ 1 6944
= 6945 7017
refl 6943
law 7019
subst 7018 70 1287 6689 7020
subst 6946 6947 6586 7016 7021
spec 5430 1 5431
spec 4575 6934 7023
subst 6941 6943 6586 7022 7024
subst 6941 6586 6567 6603 7025
= 6560 570
= 6559 1
+ 6934 1
+ 6938 5
= 7030 1
+ 6933 13
+ 6937 8
+ 5 7007
= 7033 7034
* 17 5229
+ 7036 8
+ 7036 1
+ 5 7038
= 7037 7039
all 7040
spec 34 6933 1177
spec 7041 1 7042
spec 7035 5 7043
+ 6933 8
+ 6937 18
= 7046 7007
refl 7045
law 7048
subst 7047 8 13 4777 7049
+ 6938 1
+ 6937 25
= 7051 7052
+ 7036 5
+ 7054 1
= 7055 7037
all 7056
spec 23 6933 1177
spec 7057 5 7058
spec 7053 1 7059
subst 7031 7045 7032 7050 7060
subst 7031 7032 6935 7044 7061
= 6559 13
= 6558 1
* 5 6574
* 17 6577
= 7066 1
+ 5 6933
spec 3864 6933 3865
* 5 1287
+ 4559 7070
* 17 5202
+ 4562 7072
= 7073 1
+ 5 7070
+ 17 7072
= 7076 25
= 7072 1
* 64 17
spec 5533 17 5534
* 59 17
* 69 112
= 7082 5717
refl 7081
law 7084
subst 7083 59 64 6657 7085
= 1 7082
spec 84 17 6667
subst 7087 7081 7070 7088 7085
subst 7078 7081 7079 7086 7089
subst 7078 7079 6933 7080 7090
refl 7075
law 7092
subst 7077 7070 6933 7091 7093
+ 1 7072
= 7073 7095
refl 7071
law 7097
subst 7096 4559 5 4585 7098
subst 7074 7075 7068 7094 7099
spec 4592 1287 4593
subst 7067 7071 7068 7100 7101
subst 7067 7068 6934 7069 7102
= 6558 70
refl 676
law 7105
subst 7104 675 6574 6808 7106
subst 7064 7065 6934 7103 7107
refl 677
law 7109
subst 7063 676 6934 7108 7110
subst 7028 7029 6935 7062 7111
refl 678
law 7113
subst 7027 677 6935 7112 7114
subst 6932 6936 6567 7026 7115
refl 679
law 7117
subst 6931 678 6567 7116 7118
subst 6562 6913 6850 6930 7119
subst 6562 6850 6568 6912 7120
subst 6562 6568 681 6849 7121
gen 7122
gen 7123
gen 7124
mp 685 6556 7125
intro 7126
* 1794 5
* 2468 1
s 7129
= 7128 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
= 58 225
imp 7138 89
all 7139
spec 3300 193 1177
spec 417 1 1177
mp 417 7141 7142
= 113 127
imp 7144 89
all 7145
imp 7146 89
imp 817 186
imp 3135 7148
spec 6207 17 6208
spec 7149 112 7150
+ 193 5
= 7152 17
spec 694 5 1177
+ 6 17
= 7155 1
+ 51 13
+ 168 5
= 1 7158
= 7158 1
+ 1214 5
= 7161 1
+ 51 18
= 7163 413
refl 6060
law 7165
subst 7164 8 13 4777 7166
+ 1214 1
+ 51 25
= 7168 7169
spec 6612 5 6613
spec 7170 1 7171
subst 7162 6060 7157 7167 7172
= 7158 13
= 168 1
+ 5 51
spec 3864 51 3865
= 1 1253
= 1253 1
+ 5 0
s 7180
= 1262 193
add0 5
law 7183
refl 7181
law 7185
subst 7182 7180 5 7184 7186
addS 5 0
law 7188
subst 7179 7181 6 7187 7189
refl 7176
law 7191
subst 7178 7176 6 7190 7192
subst 7175 7176 4727 7177 7193
refl 7
law 7195
subst 7174 6 4727 7194 7196
subst 7160 6610 7157 7173 7197
subst 7159 7 7157 7198 7196
+ 413 5
spec 6612 1 6613
spec 6611 5 7201
= 7155 42
= 6 1
+ 1 51
spec 15 1 1177
spec 14 51 7206
= 1 7176
= 7176 1
+ 1 0
s 7210
= 7181 193
add0 1
law 7213
refl 7211
law 7215
subst 7212 7210 1 7214 7216
addS 1 0
law 7218
subst 7209 7211 193 7217 7219
refl 7205
law 7221
subst 7208 7205 193 7220 7222
subst 7204 7205 413 7207 7223
refl 7152
law 7225
subst 7203 193 413 7224 7226
subst 7156 7200 7157 7202 7227
subst 7156 7157 7 7199 7228
subst 7156 7 17 1177 7229
mp 7153 7154 7230
intro 7231
mp 696 7151 7232
mp 7147 7233 1177
mp 3886 7143 7234
* 3454 5
s 6479
= 7236 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
* 1794 1
* 1793 1793
* 1793 7246
s 7247
= 7245 7248
imp 7249 89
all 7250
= 413 1793
imp 7252 89
all 7253
imp 7254 89
spec 624 653 1177
= 413 231
imp 7257 89
all 7258
imp 7259 89
imp 561 7260
imp 4069 7261
spec 568 168 1177
spec 7262 225 7263
mp 4065 7264 4100
mp 3347 7265 1177
mp 7255 7256 7266
* 226 871
s 7268
* 7269 5
s 6464
= 7270 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
* 223 17
* 223 3453
* 7279 7280
+ 7281 5
* 3454 7282
= 7283 7237
imp 7284 89
all 7285
imp 7286 89
* 246 1793
* 1185 7288
+ 7289 1
spec 7276 7290 1177
* 1794 7290
* 2468 7289
s 7293
= 7292 7294
spec 7285 7289 1177
= 7283 1
* 1794 7289
+ 7298 7245
* 3454 7281
+ 7300 7236
= 7301 1
+ 7298 7248
* 3453 3453
* 3453 7304
s 7305
+ 7300 7306
= 7307 1
* 770 7289
s 7309
+ 7298 7310
* 2381 7281
s 7312
+ 7300 7313
= 7314 1
+ 1794 770
* 7316 7289
s 7317
+ 3454 2381
* 7319 7281
s 7320
* 1 7281
s 7322
= 7321 7323
= 1 2497
= 2497 1
+ 246 168
* 7327 442
s 7328
+ 223 246
* 7330 479
s 7331
= 7332 1
+ 1793 770
s 7334
= 1 7319
+ 3454 1
+ 3453 1
s 7338
= 7337 7339
spec 11 1793 1177
spec 7340 770 7341
refl 7316
law 7343
subst 7336 7316 7335 7342 7344
= 7332 193
* 7330 1
+ 234 251
= 7347 7348
+ 226 5
* 7350 1
* 226 1
+ 7352 59
= 7351 7353
all 7354
spec 80 246 1177
spec 7355 168 7356
spec 7349 442 7357
refl 7329
law 7359
subst 7346 7328 7334 7358 7360
subst 7333 7335 7316 7345 7361
* 1 479
s 7363
= 2497 7364
+ 246 17
s 7366
= 1 7330
addS 246 17
law 7369
refl 7327
law 7371
subst 7368 7327 7367 7370 7372
= 226 193
+ 223 112
= 1 7375
refl 7366
law 7377
subst 7376 7366 127 1177 7378
refl 223
law 7380
subst 7374 127 7366 7379 7381
subst 4739 7367 7327 7373 7382
refl 2468
law 7384
subst 7365 223 7327 7383 7385
subst 7326 7329 7316 7362 7386
subst 7325 2468 7316 7387 7385
refl 7318
law 7389
subst 7324 7316 2468 7388 7390
+ 7298 7309
s 7392
+ 7300 7312
s 7394
= 7395 193
= 1 7320
* 7319 1
* 3454 1
* 2381 1
+ 7399 7400
= 7398 7401
+ 7269 5
* 7403 1
* 7269 1
+ 7405 59
= 7404 7406
all 7407
spec 80 1794 1177
spec 7408 770 7409
spec 7402 7289 7410
refl 7317
law 7412
subst 7397 7317 7392 7411 7413
refl 7393
law 7415
subst 7396 7392 7317 7414 7416
addS 7298 7309
law 7418
subst 7315 7393 7318 7417 7419
subst 7315 7318 7294 7391 7420
+ 7300 193
= 7307 7422
= 1 7312
= 7312 1
* 168 1185
* 442 7288
* 7426 7427
* 479 7280
* 1 7429
= 7430 7305
* 246 7279
= 1 7432
= 7432 1
* 246 362
* 223 1099
= 7436 234
refl 7435
law 7438
subst 7437 362 442 1177 7439
+ 6937 5202
+ 5226 7441
+ 5 7442
= 1 7436
= 7436 1
+ 5 5226
* 5371 7446
* 4708 5209
= 7448 1
+ 7446 7441
+ 5209 1
+ 17 6629
= 7451 7452
spec 4464 5226 4465
spec 7453 7441 7454
* 51 7446
* 112 7446
+ 7456 7457
* 51 5209
* 127 5209
+ 7459 7460
= 7461 1
+ 7446 7457
+ 5209 7460
= 7464 7451
= 7460 1
+ 5202 6937
+ 1 5227
= 6597 7468
spec 15 5202 1177
spec 7469 6937 7470
* 112 5226
+ 148 7472
* 127 5204
+ 146 7474
= 7475 1
+ 5202 7472
+ 5227 7474
= 7478 6597
= 7474 1
* 5 626
* 17 5197
= 7482 70
refl 7481
law 7484
subst 7483 626 5204 5622 7485
* 5202 17
* 5227 1
* 17 5073
= 7488 7489
spec 6665 112 6666
spec 7490 17 7491
* 148 17
* 146 112
= 7494 5717
refl 7493
law 7496
subst 7495 148 5202 5958 7497
= 1 7494
* 146 1
* 127 70
= 7500 7501
spec 5933 5 5934
spec 7502 17 7503
subst 7499 7493 7472 7504 7497
subst 7480 7493 7487 7498 7505
subst 7480 7487 7481 7492 7506
subst 7480 7481 6937 7486 7507
refl 7477
law 7509
subst 7479 7472 6937 7508 7510
+ 1 7474
= 7475 7512
refl 7473
law 7514
subst 7513 148 5202 5958 7515
subst 7476 7477 7467 7511 7516
* 127 25
+ 146 5073
= 7518 7519
* 225 8
+ 5075 4724
= 7521 7522
all 7523
spec 74 112 1177
spec 7524 5 7525
spec 7520 5226 7526
subst 7466 7473 7467 7517 7527
subst 7466 7467 7441 7471 7528
refl 7463
law 7530
subst 7465 7457 7441 7529 7531
+ 1 7460
= 7461 7533
= 7459 1
* 51 5226
+ 343 7536
+ 1688 6004
= 7538 1
+ 5 7536
+ 17 6004
= 7541 25
spec 56 5226 1177
refl 7540
law 7544
subst 7542 7536 5226 7543 7545
+ 1 6004
= 7538 7547
refl 7537
law 7549
subst 7548 343 5 6018 7550
subst 7539 7540 7446 7546 7551
spec 6025 5226 6031
subst 7535 7537 7446 7552 7553
refl 7458
law 7555
subst 7534 7456 7446 7554 7556
subst 7462 7463 7450 7532 7557
spec 6126 7446 6127
subst 7449 7458 7450 7558 7559
subst 7449 7450 7443 7455 7560
* 5371 362
* 4708 1099
= 7563 6124
= 1099 1
* 1214 5
* 5371 17
= 7567 1
+ 343 69
+ 1688 626
= 7570 1
+ 5 69
+ 17 626
= 7573 25
refl 7572
law 7575
subst 7574 69 5226 6838 7576
= 7570 6962
refl 7569
law 7579
subst 7578 343 5 6018 7580
subst 7571 7572 7446 7577 7581
= 6105 6108
spec 4731 17 4732
spec 7583 5 7584
subst 7568 7569 7446 7582 7585
= 1099 1287
refl 362
law 7588
subst 7587 168 1214 1277 7589
subst 7565 7566 7446 7586 7590
refl 7562
law 7592
subst 7564 362 7446 7591 7593
* 1 1099
= 7436 7595
subst 7596 246 5371 5594 7439
subst 7445 7562 7447 7594 7597
subst 7445 7447 7443 7561 7598
subst 7444 7435 7443 7599 7439
+ 5 5202
* 1214 7601
+ 17 5227
* 5371 7603
= 7604 1
+ 5226 6937
+ 7601 7606
+ 5204 7036
+ 7603 7608
= 7609 1
+ 5202 7606
+ 5 7611
+ 5227 7608
+ 17 7613
= 7614 25
= 7613 1
+ 5226 7467
+ 5227 7036
+ 5204 7618
= 7619 6629
refl 7617
law 7621
subst 7620 7467 7441 7471 7622
+ 5227 6629
+ 5204 6597
= 7624 7625
+ 5342 8
+ 5342 1
+ 5 7628
= 7627 7629
all 7630
spec 34 5202 1177
spec 7631 5226 7632
spec 7626 6937 7633
subst 7616 7617 7442 7623 7634
refl 7612
law 7636
subst 7615 7611 7442 7635 7637
+ 7603 1
+ 17 6597
= 7639 7640
spec 4464 5202 4465
spec 7641 7606 7642
subst 7610 7612 7443 7638 7643
* 51 7601
* 17 7601
+ 7645 7646
* 51 7603
* 112 7603
+ 7648 7649
= 7650 1
+ 7601 7646
+ 7603 7649
= 7653 7639
= 7649 1
+ 69 7072
* 112 5227
+ 626 7657
= 7658 1
+ 5226 7072
+ 5204 7657
= 7661 6629
= 7657 1
* 5226 112
spec 6703 112 6704
* 626 127
= 7666 5065
refl 7082
law 7668
subst 7667 69 5226 6838 7669
= 1 7666
spec 6980 112 6981
subst 7671 7082 7072 7672 7669
subst 7663 7082 7664 7670 7673
subst 7663 7664 6937 7665 7674
refl 7660
law 7676
subst 7662 7072 6937 7675 7677
+ 1 7657
= 7658 7679
refl 7656
law 7681
subst 7680 69 5226 6838 7682
subst 7659 7660 7606 7678 7683
* 112 25
+ 626 570
= 7685 7686
spec 5430 5 5431
spec 7687 5202 7688
subst 7655 7656 7606 7684 7689
refl 7652
law 7691
subst 7654 7646 7606 7690 7692
+ 1 7649
= 7650 7694
= 7648 1
+ 343 6740
* 51 5227
+ 1688 7698
= 7699 1
+ 5 6740
+ 17 7698
= 7702 25
spec 56 5202 1177
refl 7701
law 7705
subst 7703 6740 5202 7704 7706
+ 1 7698
= 7699 7708
refl 7697
law 7710
subst 7709 343 5 6018 7711
subst 7700 7701 7601 7707 7712
spec 6025 5202 6031
subst 7696 7697 7601 7713 7714
refl 7647
law 7716
subst 7695 7645 7601 7715 7717
subst 7651 7652 7607 7693 7718
spec 7583 7601 7584
subst 7605 7647 7607 7719 7720
subst 7605 7607 7443 7644 7721
* 1214 1185
* 5371 7279
= 7724 6105
= 7279 1
* 5371 5
* 4708 17
= 7728 1
+ 343 148
+ 1688 146
= 7731 1
+ 5 148
+ 17 146
= 7734 25
refl 7733
law 7736
subst 7735 148 5202 5958 7737
+ 1 146
= 7731 7739
refl 7730
law 7741
subst 7740 343 5 6018 7742
subst 7732 7733 7601 7738 7743
spec 6126 5 6127
subst 7729 7730 7601 7744 7745
= 7279 1287
refl 1185
law 7748
subst 7747 246 5371 5594 7749
subst 7726 7727 7601 7746 7750
refl 7723
law 7752
subst 7725 1185 7601 7751 7753
* 1 7279
= 7432 7755
refl 7426
law 7757
subst 7756 168 1214 1277 7758
subst 7434 7723 7602 7754 7759
subst 7434 7602 7443 7722 7760
subst 7434 7443 7435 7600 7761
subst 7434 7435 1793 7440 7762
subst 7433 7426 1793 7763 7758
* 3453 1
= 7765 7305
= 1 7429
= 7429 1
* 442 246
* 7769 1793
* 479 223
* 7771 3453
* 1 3453
= 7772 7773
* 479 1
= 7775 7363
spec 66 442 1177
spec 7776 246 7777
refl 7770
law 7779
subst 7774 7769 1793 7778 7780
= 1 7772
* 7771 1
* 479 234
= 7783 7784
* 871 5
* 7786 1
* 871 59
= 7787 7788
all 7789
spec 86 442 1177
spec 7790 246 7791
spec 7785 1793 7792
subst 7782 7770 7427 7793 7780
subst 7768 7770 7246 7781 7794
refl 7427
law 7796
subst 7767 7427 7246 7795 7797
refl 7247
law 7799
subst 7766 7246 7427 7798 7800
subst 7431 1793 7426 7764 7801
* 7279 1
* 2381 7803
* 7432 7775
= 7804 7805
* 2427 59
* 871 1
* 231 7808
= 7807 7809
all 7810
* 226 17
* 7812 59
* 487 70
= 7813 7814
all 7815
all 7816
spec 632 168 1177
spec 7817 442 7818
spec 7811 1185 7819
spec 7806 7288 7820
subst 7425 7428 7247 7802 7821
refl 7309
law 7823
subst 7424 7309 7247 7822 7824
refl 7303
law 7826
subst 7423 7247 7309 7825 7827
subst 7308 7311 7294 7421 7828
+ 7300 1
= 7301 7830
refl 7299
law 7832
subst 7831 7245 7248 1177 7833
subst 7302 7303 7294 7829 7834
+ 7281 1
* 3454 7836
+ 7300 7399
= 7837 7838
* 7269 8
+ 7270 7405
= 7840 7841
all 7842
spec 74 1794 1177
spec 7843 7289 7844
spec 7839 1 7845
subst 7297 7299 7294 7835 7846
mp 7295 7296 7847
intro 7848
mp 7287 7291 7849
intro 7850
mp 7278 1177 7851
intro 7852
gen 7853
mp 7251 7267 7854
intro 7855
dne 7856
mp 7244 1177 7857
intro 7858
gen 7859
mp 7140 7235 7860
intro 7861
dne 7862
mp 7137 1177 7863
intro 7864
gen 7865
mp 218 1177 7866
intro 7867
dne 7868
intro 7869
intro 7870
intro 7871
intro 7872
gen 7873
gen 7874
gen 7875
gen 7876
mp 674 7127 7877
intro 7878
* 5197 69
= 7880 1
* 112 83
* 112 69
* 127 7883
= 7884 1
* 112 5532
* 146 148
= 1 7887
spec 7502 70 7503
refl 628
law 7890
subst 7888 628 7886 7889 7891
= 7884 5073
= 7883 1
* 17 148
= 1 7895
= 7895 1
= 7895 70
refl 5532
law 7899
subst 7898 70 1287 6689 7900
subst 7897 7070 6933 7091 7901
subst 7896 5532 6933 7902 7900
* 17 64
= 7472 1
* 1 69
= 7481 59
refl 7906
law 7908
subst 7907 69 5226 6838 7909
* 1287 5
spec 6681 5 6682
* 70 5
= 7493 1287
refl 7913
law 7915
subst 7914 70 1287 6689 7916
= 1 7493
spec 6664 5 6694
subst 7918 7913 7904 7919 7916
subst 7905 7913 7911 7917 7920
subst 7905 7911 7906 7912 7921
subst 7905 7906 6933 7910 7922
= 7883 570
refl 83
law 7925
subst 7924 59 64 6657 7926
subst 7894 7904 6933 7923 7927
subst 7894 6933 5532 7903 7928
refl 7882
law 7930
subst 7893 83 5532 7929 7931
subst 7885 7886 628 7892 7932
spec 5932 59 5935
subst 7881 7882 628 7933 7934
gen 7935
gen 7936
gen 7937
gen 7938
mp 633 7879 7939
intro 7940
spec 615 1 1177
mp 561 7942 1177
* 17 6563
s 7944
= 514 7945
imp 7946 89
all 7947
imp 7948 89
s 59
* 6 7950
= 7951 619
spec 7947 7950 1177
s 64
* 193 7954
* 1 1
* 1 7956
s 7957
= 7955 7958
subst 2066 5 193 1177 2068
* 6 5
s 7961
* 2050 7962
= 7963 1
+ 7956 7957
+ 7956 7965
+ 7956 7966
+ 1 7967
+ 1 7968
+ 1 7969
+ 51 7970
+ 51 7971
* 193 193
* 193 7973
s 7974
* 6 6
* 6 7976
s 7977
= 1 7978
= 7978 1
+ 7971 51
+ 617 618
+ 617 7982
+ 617 7983
+ 5 7984
+ 5 7985
+ 5 7986
+ 51 7987
+ 7988 51
= 7989 1
+ 7970 51
+ 51 7991
+ 7987 51
+ 51 7993
= 7994 413
= 7993 1
+ 51 7969
+ 1 7997
spec 6061 7969 6063
+ 7969 51
+ 1 8000
+ 7986 51
+ 5 8002
= 8003 8
= 8002 1
+ 51 7968
+ 1 8006
spec 6061 7968 6063
+ 7968 51
+ 1 8009
+ 7985 51
+ 5 8011
= 8012 8
= 8011 1
+ 51 7967
+ 1 8015
spec 6061 7967 6063
+ 7967 51
+ 1 8018
+ 7984 51
+ 5 8020
= 8021 8
= 8020 1
+ 51 7966
+ 7956 8024
+ 617 413
+ 617 1
+ 51 8027
= 8026 8028
+ 6563 8
+ 6563 1
+ 5 8031
= 8030 8032
all 8033
spec 34 7956 1177
spec 8034 51 8035
spec 8029 7966 8036
+ 7966 51
+ 7956 8038
+ 7983 51
+ 617 8040
= 8041 8027
= 8040 1
+ 51 7965
+ 7956 8044
spec 8029 7965 8036
+ 7965 51
+ 7956 8047
+ 7982 51
+ 617 8049
= 8050 8027
= 8049 1
+ 51 7957
+ 7956 8053
spec 8029 7957 8036
+ 7957 51
+ 7956 8056
+ 618 51
+ 617 8058
= 8059 8027
+ 618 1
+ 1 618
= 8061 8062
spec 15 7957 1177
spec 8063 51 8064
refl 8057
law 8066
subst 8060 8056 8053 8065 8067
+ 7982 1
+ 617 8061
= 8069 8070
+ 6563 5
+ 8072 1
= 8073 8030
all 8074
spec 23 7956 1177
spec 8075 7957 8076
spec 8071 51 8077
subst 8052 8057 8054 8068 8078
subst 8052 8054 8044 8055 8079
refl 8048
law 8081
subst 8051 8047 8044 8080 8082
+ 7983 1
+ 617 8069
= 8084 8085
spec 8075 7965 8076
spec 8086 51 8087
subst 8043 8048 8045 8083 8088
subst 8043 8045 8024 8046 8089
refl 8039
law 8091
subst 8042 8038 8024 8090 8092
+ 7984 1
+ 617 8084
= 8094 8095
spec 8075 7966 8076
spec 8096 51 8097
subst 8023 8039 8025 8093 8098
subst 8023 8025 8015 8037 8099
refl 8019
law 8101
subst 8022 8018 8015 8100 8102
+ 7985 1
+ 5 8094
= 8104 8105
spec 22 7967 4507
spec 8106 51 8107
subst 8014 8019 8016 8103 8108
subst 8014 8016 8006 8017 8109
refl 8010
law 8111
subst 8013 8009 8006 8110 8112
+ 7986 1
+ 5 8104
= 8114 8115
spec 22 7968 4507
spec 8116 51 8117
subst 8005 8010 8007 8113 8118
subst 8005 8007 7997 8008 8119
refl 8001
law 8121
subst 8004 8000 7997 8120 8122
+ 7987 1
+ 5 8114
= 8124 8125
spec 22 7969 4507
spec 8126 51 8127
subst 7996 8001 7998 8123 8128
subst 7996 7998 7971 7999 8129
refl 7992
law 8131
subst 7995 7991 7971 8130 8132
+ 7988 1
+ 51 8124
= 8134 8135
spec 6612 7970 6613
spec 8136 51 8137
subst 7990 7992 7972 8133 8138
s 7971
= 1 7989
+ 7971 0
s 8142
+ 7988 0
s 8144
= 8145 193
add0 7971
law 8147
refl 8143
law 8149
subst 8146 8142 7971 8148 8150
addS 7971 0
law 8152
subst 7990 8143 8140 8151 8153
refl 7981
law 8155
subst 8141 7981 8140 8154 8156
= 7978 193
= 7977 1
+ 1 7956
+ 1 8160
+ 51 8161
* 413 8162
+ 5 617
+ 5 8164
+ 51 8165
* 4727 8166
= 8167 1
+ 1 7966
+ 8162 8169
+ 5 7983
+ 8166 8171
= 8172 1
+ 8161 8169
+ 51 8174
+ 8165 8171
+ 51 8176
= 8177 413
= 8176 1
+ 8160 8169
+ 1 8180
+ 8164 8171
+ 5 8182
= 8183 8
= 8182 1
+ 7956 8169
+ 1 8186
+ 617 8171
+ 5 8188
= 8189 8
+ 617 8
+ 5 8027
= 8191 8192
spec 8034 1 8035
spec 8193 7966 8194
refl 8187
law 8196
subst 8190 8186 7968 8195 8197
+ 8164 1
= 8199 8192
spec 22 7956 4507
spec 8200 8169 8201
subst 8185 8187 7969 8198 8202
refl 8181
law 8204
subst 8184 8180 7969 8203 8205
+ 8165 1
+ 5 8199
= 8207 8208
spec 22 8160 4507
spec 8209 8169 8210
subst 8179 8181 7970 8206 8211
refl 8175
law 8213
subst 8178 8174 7970 8212 8214
+ 8166 1
+ 51 8207
= 8216 8217
spec 6612 8161 6613
spec 8218 8169 8219
subst 8173 8175 7971 8215 8220
* 51 8162
* 1 8162
+ 8222 8223
* 51 8166
* 5 8166
+ 8225 8226
= 8227 1
+ 8162 8223
+ 8166 8226
= 8230 8216
= 8226 1
* 1 8161
+ 52 8233
* 5 8165
+ 4559 8235
= 8236 1
+ 1 8233
+ 5 8235
= 8239 8
= 8235 1
* 1 8160
+ 7956 8242
* 5 8164
+ 617 8244
= 8245 8027
* 5 8
+ 617 59
= 8247 8248
spec 73 1 4613
spec 8249 7956 8250
refl 8243
law 8252
subst 8246 8242 7965 8251 8253
spec 8249 8160 8250
subst 8241 8243 7966 8254 8255
refl 8238
law 8257
subst 8240 8233 7966 8256 8258
+ 1 8235
= 8236 8260
refl 8234
law 8262
subst 8261 52 1 4621 8263
subst 8237 8238 8169 8259 8264
spec 4628 8161 4629
subst 8232 8234 8169 8265 8266
refl 8229
law 8268
subst 8231 8223 8169 8267 8269
+ 1 8226
= 8227 8271
= 8225 1
* 51 8161
+ 6737 8274
* 51 8165
+ 6737 8276
= 8277 1
+ 51 8274
+ 51 8276
= 8280 413
= 8276 1
* 51 8160
+ 55 8283
* 51 8164
+ 343 8285
= 8286 1
+ 1 8283
+ 5 8285
= 8289 8
= 8285 1
* 51 7956
+ 55 8292
* 51 617
+ 343 8294
= 8295 1
+ 1 8292
+ 5 8294
= 8298 8
spec 56 7956 1177
refl 8297
law 8301
subst 8299 8292 7956 8300 8302
+ 1 8294
= 8295 8304
refl 8293
law 8306
subst 8305 55 1 5132 8307
subst 8296 8297 8160 8303 8308
spec 6029 1 6030
spec 6028 7956 8310
subst 8291 8293 8160 8309 8311
refl 8288
law 8313
subst 8290 8283 8160 8312 8314
+ 1 8285
= 8286 8316
refl 8284
law 8318
subst 8317 55 1 5132 8319
subst 8287 8288 8161 8315 8320
spec 6028 8160 8310
subst 8282 8284 8161 8321 8322
refl 8279
law 8324
subst 8281 8274 8161 8323 8325
+ 1 8276
= 8277 8327
refl 8275
law 8329
subst 8328 6737 51 6752 8330
subst 8278 8279 8162 8326 8331
spec 6759 8161 6760
subst 8273 8275 8162 8332 8333
refl 8224
law 8335
subst 8272 8222 8162 8334 8336
subst 8228 8229 8170 8270 8337
spec 4731 1 4732
spec 4730 8162 8339
subst 8168 8224 8170 8338 8340
subst 8168 8170 7971 8221 8341
* 413 7973
* 4727 7976
= 8344 4728
= 7976 1
* 413 413
* 4727 4727
= 8348 1
+ 413 8160
spec 6611 8160 7201
* 1 413
+ 6757 8352
* 51 4727
* 5 4727
+ 8354 8355
= 8356 1
+ 413 8352
+ 4727 8355
= 8359 6610
= 8355 1
+ 52 7956
+ 4559 617
+ 1 617
= 8363 8364
refl 8362
law 8366
subst 8365 52 1 4621 8367
spec 4628 1 4629
subst 8361 8362 8160 8368 8369
refl 8358
law 8371
subst 8360 8352 8160 8370 8372
+ 1 8355
= 8356 8374
= 8354 1
+ 6737 343
= 8377 1
+ 51 55
+ 51 343
= 8380 413
refl 8379
law 8382
subst 8381 55 1 5132 8383
+ 1 343
= 8377 8385
refl 6758
law 8387
subst 8386 6737 51 6752 8388
subst 8378 8379 413 8384 8389
spec 6759 1 6760
subst 8376 6758 413 8390 8391
refl 8353
law 8393
subst 8375 6757 413 8392 8394
subst 8357 8358 8350 8373 8395
spec 4730 413 8339
subst 8349 8353 8350 8396 8397
subst 8349 8350 8162 8351 8398
* 413 193
* 4727 6
= 8401 4728
refl 8400
law 8403
subst 8402 193 413 7224 8404
* 1 6
= 7976 8406
refl 7973
law 8408
subst 8407 193 413 7224 8409
subst 8346 8400 8347 8405 8410
subst 8346 8347 8162 8399 8411
refl 8343
law 8413
subst 8345 7973 8162 8412 8414
* 1 7976
= 7977 8416
refl 7974
law 8418
subst 8417 193 413 7224 8419
subst 8159 8343 8163 8415 8420
subst 8159 8163 7971 8342 8421
refl 7975
law 8423
subst 8158 7974 7971 8422 8424
subst 7980 8140 7981 8157 8425
subst 7980 7981 7972 8139 8426
subst 7979 7975 7972 8427 8424
+ 51 413
+ 51 8160
* 8429 8430
+ 51 4727
+ 51 8164
* 8432 8433
= 8434 1
+ 1 8169
+ 51 8436
+ 8430 8437
+ 5 8171
+ 51 8439
+ 8433 8440
= 8441 1
+ 8160 8437
+ 51 8443
+ 8164 8440
+ 51 8445
= 8446 413
= 8445 1
+ 7956 8437
+ 1 8449
+ 617 8440
+ 5 8451
= 8452 8
= 8451 1
+ 7956 8436
+ 51 8455
+ 617 8439
+ 51 8457
= 8458 413
= 8457 1
spec 8193 8169 8194
subst 8460 8187 7969 8198 8461
refl 8456
law 8463
subst 8459 8455 7969 8462 8464
spec 8029 8436 8036
subst 8454 8456 7997 8465 8466
refl 8450
law 8468
subst 8453 8449 7997 8467 8469
spec 8200 8437 8201
subst 8448 8450 7998 8470 8471
subst 8448 7998 7971 7999 8472
refl 8444
law 8474
subst 8447 8443 7971 8473 8475
+ 8433 1
+ 51 8199
= 8477 8478
spec 6612 8160 6613
spec 8479 8437 8480
subst 8442 8444 7972 8476 8481
* 51 8430
* 413 8430
+ 8483 8484
* 51 8433
* 4727 8433
+ 8486 8487
= 8488 1
+ 8430 8484
+ 8433 8487
= 8491 8477
= 8487 1
+ 1 7965
+ 8430 8494
+ 5 7982
+ 8433 8496
= 8497 1
+ 8160 8494
+ 51 8499
+ 8164 8496
+ 51 8501
= 8502 413
= 8501 1
+ 7956 8494
+ 1 8505
+ 617 8496
+ 5 8507
= 8508 8
spec 8193 7965 8194
refl 8506
law 8511
subst 8509 8505 8169 8510 8512
spec 8200 8494 8201
subst 8504 8506 8436 8513 8514
refl 8500
law 8516
subst 8503 8499 8436 8515 8517
spec 8479 8494 8480
subst 8498 8500 8437 8518 8519
* 1 8430
+ 8483 8521
* 5 8433
+ 8486 8523
= 8524 1
+ 8430 8521
+ 8433 8523
= 8527 8477
= 8523 1
+ 52 8242
+ 4559 8244
= 8531 1
+ 1 8242
+ 5 8244
= 8534 8
refl 8533
law 8536
subst 8535 8242 7965 8251 8537
+ 1 8244
= 8531 8539
refl 8530
law 8541
subst 8540 52 1 4621 8542
subst 8532 8533 8494 8538 8543
spec 4628 8160 4629
subst 8529 8530 8494 8544 8545
refl 8526
law 8547
subst 8528 8521 8494 8546 8548
+ 1 8523
= 8524 8550
= 8486 1
+ 6737 8283
+ 6737 8285
= 8554 1
+ 51 8283
+ 51 8285
= 8557 413
refl 8556
law 8559
subst 8558 8283 8160 8312 8560
= 8554 8316
refl 8553
law 8563
subst 8562 6737 51 6752 8564
subst 8555 8556 8430 8561 8565
spec 6759 8160 6760
subst 8552 8553 8430 8566 8567
refl 8522
law 8569
subst 8551 8483 8430 8568 8570
subst 8525 8526 8495 8549 8571
spec 4730 8430 8339
subst 8493 8522 8495 8572 8573
subst 8493 8495 8437 8520 8574
refl 8490
law 8576
subst 8492 8484 8437 8575 8577
+ 1 8487
= 8488 8579
refl 8485
law 8581
subst 8580 8483 8430 8568 8582
subst 8489 8490 8438 8578 8583
* 8432 1
+ 55 4728
= 8585 8586
spec 4731 413 4732
spec 8587 8430 8588
subst 8435 8485 8438 8584 8589
subst 8435 8438 7972 8482 8590
* 193 1
s 8592
* 8429 8593
* 8432 7962
= 8595 8585
= 7962 1
+ 8160 51
+ 8164 51
= 8599 1
+ 51 7956
+ 1 8601
spec 6061 7956 6063
+ 7956 51
+ 1 8604
+ 617 51
+ 5 8606
= 8607 8
= 8027 8364
spec 15 7956 1177
spec 8609 51 8610
refl 8605
law 8612
subst 8608 8604 8601 8611 8613
spec 8200 51 8201
subst 8600 8605 8602 8614 8615
subst 8600 8602 8430 8603 8616
s 8160
= 1 8599
+ 8160 0
s 8620
+ 8164 0
s 8622
= 8623 193
add0 8160
law 8625
refl 8621
law 8627
subst 8624 8620 8160 8626 8628
addS 8160 0
law 8630
subst 8600 8621 8618 8629 8631
refl 8598
law 8633
subst 8619 8598 8618 8632 8634
= 7962 193
= 7961 1
* 413 1
* 4727 5
= 8639 1
+ 55 7956
+ 343 617
= 8642 8364
refl 8641
law 8644
subst 8643 55 1 5132 8645
spec 4730 1 8339
subst 8640 8641 8160 8646 8647
= 7961 64
refl 8592
law 8650
subst 8649 193 413 7224 8651
subst 8637 8638 8160 8648 8652
refl 8593
law 8654
subst 8636 8592 8160 8653 8655
subst 8597 8618 8598 8635 8656
subst 8597 8598 8430 8617 8657
refl 8594
law 8659
subst 8596 8593 8430 8658 8660
* 1 7962
= 7963 8662
s 193
= 2050 1
+ 413 51
+ 4727 51
= 8667 1
+ 51 7205
+ 51 7176
= 8670 413
refl 8669
law 8672
subst 8671 7205 413 7207 8673
spec 6611 51 7201
subst 8668 8669 8429 8674 8675
s 413
= 1 8667
+ 413 0
s 8679
+ 4727 0
s 8681
= 8682 193
add0 413
law 8684
refl 8680
law 8686
subst 8683 8679 413 8685 8687
addS 413 0
law 8689
subst 8668 8680 8677 8688 8690
refl 8666
law 8692
subst 8678 8666 8677 8691 8693
= 2050 193
refl 8664
law 8696
subst 8695 193 413 7224 8697
subst 8665 8677 8666 8694 8698
subst 8665 8666 8429 8676 8699
* 8664 8593
refl 8701
law 8702
subst 8663 8664 8429 8700 8703
subst 7964 8594 8431 8661 8704
subst 7964 8431 7972 8591 8705
subst 7964 7972 7975 8428 8706
subst 7959 193 5 7960 8707
mp 7952 7953 8708
intro 8709
mp 7949 1177 8710
intro 8711
gen 8712
mp 196 7943 8713
intro 8714
dne 8715
intro 8716
gen 8717
mp 625 7941 8718
intro 8719
spec 198 1 1177
imp 561 1238
spec 189 0 1177
spec 8722 1 8723
mp 561 8724 1177
subst 1027 1 0 1177 1285
mp 1237 8725 8726
intro 8727
mp 192 8721 8728
intro 8729
gen 8730
mp 616 8720 8731
intro 8732
= 8 246
imp 8734 89
all 8735
imp 8736 89
imp 8737 600
imp 561 8738
all 8739
imp 8740 604
imp 8741 89
imp 8742 89
imp 561 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 612 8748
all 8749
= 8 0
imp 8751 89
all 8752
imp 8753 89
imp 8754 600
imp 561 8755
all 8756
imp 8757 200
imp 8758 89
imp 8759 89
imp 561 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
ind 612
= 59 168
imp 8767 89
all 8768
imp 8769 89
imp 8754 8770
imp 561 8771
all 8772
imp 102 89
imp 8773 8774
imp 8775 89
imp 8776 89
imp 417 8777
imp 8778 89
spec 8763 193 1177
mp 417 1177 7142
= 413 0
imp 8782 89
all 8783
imp 8784 89
spec 181 0 1177
imp 108 561
imp 557 8787
all 8788
spec 125 51 1177
spec 8789 1 8790
spec 8788 0 8791
mp 561 8792 1177
mp 8754 8793 1177
mp 8785 8786 8794
intro 8795
dne 8796
intro 8797
intro 8798
gen 8799
mp 8773 1177 8800
mp 102 8801 3830
intro 8802
mp 8776 8781 8803
intro 8804
mp 8779 8780 8805
intro 8806
mp 8765 8766 8807
= 8 223
imp 8809 89
all 8810
imp 8811 89
imp 8812 600
imp 561 8813
all 8814
imp 817 89
imp 8815 8816
imp 8817 89
imp 8818 89
imp 561 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
* 5 168
= 413 8825
imp 8826 89
all 8827
imp 8828 89
* 17 246
= 59 8830
imp 8831 89
all 8832
imp 8833 89
imp 8737 8834
imp 561 8835
all 8836
= 113 8825
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8837 8842
imp 8843 89
imp 8844 89
imp 8829 8845
imp 8846 89
spec 8822 8406 1177
= 413 168
imp 8849 89
all 8850
imp 8851 89
spec 568 1 1177
spec 567 6 8853
mp 561 8854 1177
spec 417 5 1177
mp 8852 8855 8856
mp 8829 1177 8857
= 1 168
imp 8859 89
= 70 112
imp 8861 89
all 8862
imp 8863 89
= 70 148
imp 8865 89
all 8866
imp 8867 89
imp 8864 8868
spec 581 1 1177
spec 580 5 8870
spec 8869 168 8871
imp 641 689
imp 561 8873
spec 8874 1 1177
mp 561 8875 1177
spec 583 17 6445
spec 209 168 6443
mp 8737 8878 1177
mp 8860 8879 1177
mp 263 8877 8880
mp 596 8876 8881
mp 600 8872 8882
mp 8834 1177 8883
intro 8884
= 64 8825
spec 8832 5 1177
= 1287 8830
subst 1027 1 168 1177 1285
* 1 246
= 251 8890
spec 66 168 1177
spec 8891 5 8892
subst 8888 168 1 8889 8893
mp 8886 8887 8894
intro 8895
mp 8834 1177 8896
intro 8897
mp 8860 8885 8898
intro 8899
dne 8900
intro 8901
intro 8902
gen 8903
mp 8837 1177 8904
= 8 8825
imp 8906 89
all 8907
imp 8908 89
spec 2940 1 2941
spec 4010 8406 8910
mp 121 8911 1177
spec 591 1 1177
spec 590 6 8913
mp 8852 8914 8856
mp 8909 8912 8915
mp 8841 8905 8916
intro 8917
mp 8844 8858 8918
intro 8919
mp 8847 8848 8920
intro 8921
intro 8922
mp 121 1177 1177
intro 8924
intro 8925
mp 605 1177 8926
intro 8927
dne 8928
mp 121 8923 8929
intro 8930
mp 603 1177 1177
intro 8932
intro 8933
mp 605 1177 8934
intro 8935
dne 8936
mp 603 8931 8937
intro 8938
mp 606 1177 1177
intro 8940
intro 8941
mp 608 1177 8942
intro 8943
dne 8944
mp 606 8939 8945
intro 8946
mp 608 1177 3113
intro 8948
dne 8949
mp 561 8947 8950
intro 8951
mp 609 8952 1177
mp 8824 1177 8953
intro 8954
gen 8955
mp 611 1177 8956
intro 8957
dne 8958
intro 8959
gen 8960
mp 8750 8808 8961
gen 8962
mp 614 8733 8963
intro 8964
+ 4562 1
= 8966 69
imp 8967 89
all 8968
imp 8969 89
= 25 4562
imp 8971 89
all 8972
imp 8973 89
= 113 5416
imp 8975 89
all 8976
imp 8977 89
+ 5416 1
= 8979 5
imp 8980 89
all 8981
imp 8982 89
imp 8983 121
imp 8978 8984
spec 4011 4559 4012
spec 8985 59 8986
= 5 4559
imp 2028 121
spec 110 5 1177
spec 8989 4559 8990
= 1 4562
refl 4559
law 8993
subst 8992 4559 5 4585 8994
mp 8988 8991 8995
mp 8974 8987 8996
= 8979 148
imp 8998 89
all 8999
imp 9000 89
imp 561 9001
imp 6252 9002
= 147 5427
imp 9004 89
all 9005
imp 9006 89
imp 108 9007
imp 4061 9008
all 9009
= 2671 112
imp 9011 89
all 9012
imp 9013 89
* 225 17
+ 9015 1
= 9016 148
imp 9017 89
all 9018
imp 9019 89
imp 108 9020
imp 9014 9021
all 9022
all 9023
spec 157 5 1177
spec 9024 5 9025
spec 9010 51 9026
spec 9003 1 9027
mp 3148 9028 3150
mp 561 9029 1177
mp 8970 8997 9030
intro 9031
gen 9032
gen 9033
mp 592 8965 9034
intro 9035
+ 1253 1
= 9037 7176
imp 9038 89
all 9039
imp 9040 89
= 5294 18
imp 9042 89
all 9043
imp 9044 89
imp 9045 4008
all 9046
spec 166 5 1177
spec 9047 1 9048
spec 164 51 9049
= 169 7176
imp 9051 89
all 9052
imp 9053 89
= 9037 168
imp 9055 89
all 9056
imp 9057 89
+ 1258 1
= 9059 246
imp 9060 89
all 9061
imp 9062 89
= 9059 5
imp 9064 89
all 9065
imp 9066 89
imp 1779 9067
imp 9063 9068
+ 4740 1
= 9070 17
imp 9071 89
all 9072
imp 9073 89
= 9070 5
imp 9075 89
all 9076
imp 9077 89
imp 108 9078
imp 9074 9079
all 9080
spec 125 7176 1177
spec 9081 6 9082
spec 9069 7205 9083
= 7176 6
imp 7179 9067
spec 110 7176 1177
spec 9086 6 9087
refl 6
law 9089
subst 8859 6 4727 7194 9090
subst 7179 4727 6 9091 7177
mp 9085 9088 9092
mp 9058 9084 9093
= 7 7176
imp 9095 89
all 9096
imp 9097 89
= 385 168
imp 9099 89
all 9100
imp 9101 89
imp 186 1779
imp 9102 9103
spec 3211 193 3212
spec 9104 7205 9105
mp 173 9106 1177
= 193 7205
imp 7204 186
spec 110 193 1177
spec 9109 7205 9110
subst 7208 7205 413 7207 7222
subst 7204 413 7205 9112 7224
mp 9108 9111 9113
mp 9098 9107 9114
mp 9054 9094 9115
mp 9041 9050 9116
intro 9117
gen 9118
gen 9119
mp 585 9036 9120
intro 9121
= 5073 626
imp 9123 89
all 9124
imp 9125 89
* 112 64
= 9127 69
spec 9124 64 1177
* 127 5226
= 9130 1
* 570 5
* 5427 17
= 9133 1287
refl 9132
law 9135
subst 9134 570 17 1177 9136
= 1 9133
spec 5933 1 5934
spec 5462 5 9139
subst 9138 9132 9127 9140 9136
subst 9131 9132 69 9137 9141
mp 9128 9129 9142
intro 9143
mp 9126 1177 9144
intro 9145
gen 9146
mp 573 1177 9147
intro 9148
dne 9149
intro 9150
gen 9151
gen 9152
gen 9153
mp 582 9122 9154
intro 9155
+ 6737 1
= 9157 69
imp 9158 89
all 9159
imp 9160 89
= 413 6737
imp 9162 89
all 9163
imp 9164 89
= 9157 5
imp 9166 89
all 9167
imp 9168 89
imp 9169 561
imp 9165 9170
spec 8789 6737 8790
spec 9171 59 9172
= 51 6737
= 51 1
imp 9175 561
spec 110 51 1177
spec 9176 6737 9177
= 1 6737
refl 6737
law 9180
subst 9179 6737 51 6752 9181
mp 9174 9178 9182
mp 9165 9173 9183
= 9157 148
imp 9185 89
all 9186
imp 9187 89
imp 561 9188
imp 751 9189
= 4080 5427
imp 9191 89
all 9192
imp 9193 89
imp 108 9194
imp 637 9195
all 9196
spec 4095 5 4096
spec 9197 51 9198
spec 9190 1 9199
mp 557 9200 1177
mp 561 9201 1177
mp 9161 9184 9202
intro 9203
intro 9204
gen 9205
gen 9206
mp 569 9156 9207
intro 9208
= 224 994
imp 9210 89
all 9211
imp 9212 89
+ 999 127
= 17 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9213 9219
imp 9220 89
imp 9221 89
imp 991 9222
imp 9223 89
imp 9224 89
imp 357 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 1019 104
imp 9233 9234
all 9235
all 9236
imp 552 9237
all 9238
= 224 344
imp 9240 89
all 9241
imp 9242 89
+ 349 127
= 17 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9243 9249
imp 9250 89
imp 9251 89
imp 384 9252
imp 9253 89
imp 9254 89
imp 357 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 409 104
imp 9263 9264
all 9265
all 9266
ind 552
spec 411 1 1177
mp 409 9269 1177
subst 1027 1 51 9270 1285
spec 411 5 1177
mp 9263 9272 1177
subst 2028 51 1 9271 9273
intro 9274
intro 9275
gen 9276
gen 9277
mp 9267 9268 9278
= 17 251
imp 9280 89
imp 1409 9281
imp 9282 89
imp 9283 89
all 9284
= 385 1111
imp 9286 89
all 9287
imp 9288 89
+ 1116 112
= 17 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9289 9295
imp 9296 89
imp 9297 89
imp 1109 9298
imp 9299 89
imp 9300 89
imp 357 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
= 5 234
imp 9310 89
imp 9309 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 1098 9316
spec 523 17 1177
spec 9317 5 9318
mp 9233 9319 1177
= 17 234
imp 9321 89
imp 9309 9322
imp 9323 89
imp 9324 89
all 9325
imp 1826 381
all 9327
all 9328
* 1063 5
s 9330
= 385 9331
imp 9332 89
all 9333
imp 9334 89
* 1 9331
+ 9336 112
= 17 9337
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 9335 9342
imp 9343 89
imp 9344 89
imp 9329 9345
imp 9346 89
imp 9347 89
imp 357 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
= 5 7352
imp 9357 89
imp 9356 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 1172 9363
spec 523 112 1177
spec 9364 5 9365
mp 1352 9366 1177
= 112 17
= 7812 1
mp 9321 1177 1177
intro 9370
intro 9371
mp 9323 1177 9372
intro 9373
dne 9374
subst 4375 17 234 9375 4382
= 7812 7352
= 1035 9331
imp 9378 89
all 9379
imp 9380 89
+ 9336 225
= 17 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9381 9387
imp 9388 89
imp 9389 89
imp 9329 9390
imp 9391 89
imp 9392 89
imp 357 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9356 2028
imp 9401 9402
= 169 1849
imp 9404 89
all 9405
imp 9406 89
imp 9407 381
all 9408
all 9409
= 224 2071
imp 9411 89
all 9412
imp 9413 89
* 1 2071
+ 9415 127
= 17 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9414 9421
imp 9422 89
imp 9423 89
imp 9410 9424
imp 9425 89
imp 9426 89
imp 357 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
= 385 2071
imp 9436 89
all 9437
imp 9438 89
+ 9415 112
= 17 9440
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
imp 9439 9445
imp 9446 89
imp 9447 89
imp 9410 9448
imp 9449 89
imp 9450 89
imp 357 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 104
imp 9435 9460
all 9461
spec 9462 5 1177
spec 9403 1 9463
= 112 231
imp 9465 89
imp 1136 9466
mp 1136 1177 1177
intro 9468
intro 9469
mp 9467 1177 9470
intro 9471
dne 9472
mp 1136 9464 9473
mp 9309 1177 1177
intro 9475
intro 9476
mp 9323 1177 9477
intro 9478
dne 9479
mp 9309 9474 9480
refl 231
law 9482
subst 9377 5 1 9481 9483
subst 9369 234 17 9376 9484
mp 9465 1177 1177
intro 9486
intro 9487
mp 9467 1177 9488
intro 9489
dne 9490
subst 3660 231 17 9485 9491
mp 9368 1177 9492
intro 9493
gen 9494
mp 9326 9367 9495
intro 9496
dne 9497
mp 37 1177 9498
intro 9499
gen 9500
mp 9285 9320 9501
intro 9502
dne 9503
intro 9504
intro 9505
gen 9506
gen 9507
intro 9508
gen 9509
mp 9239 9279 9510
mp 553 9209 9511
intro 9512
imp 9285 89
= 112 234
imp 9515 89
imp 9309 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
s 7812
= 7 9522
imp 9523 89
all 9524
imp 9525 89
* 1 9522
+ 9527 5
= 112 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 9526 9533
imp 9534 89
imp 9535 89
all 9536
imp 1620 89
all 9538
imp 9539 89
all 9540
spec 440 5 1177
spec 9541 1 9542
spec 438 112 9543
= 127 7352
imp 9545 89
imp 9356 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
spec 9549 1 1177
= 127 350
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 348 9557
imp 9558 89
= 442 285
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
imp 283 9564
imp 9565 89
= 442 373
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 371 9571
imp 9572 89
imp 9566 9573
imp 1031 9574
all 9575
all 9576
= 169 1037
imp 9578 89
all 9579
imp 9580 89
+ 1042 17
= 127 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9581 9587
imp 9588 89
imp 9589 89
imp 9577 9590
imp 9591 89
imp 9592 89
imp 9559 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
spec 9307 17 1177
= 342 1689
imp 9600 89
all 9601
imp 9602 89
+ 1694 51
= 112 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9603 9609
imp 9610 89
* 365 127
s 9612
= 364 9613
imp 9614 89
all 9615
imp 9616 89
* 1 9613
+ 9618 362
= 225 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9617 9624
imp 9625 89
imp 928 9626
imp 483 9627
all 9628
all 9629
imp 9630 9536
imp 9631 89
imp 9632 89
imp 9611 9633
imp 9634 89
spec 9596 5 1177
mp 9611 1177 1177
= 385 1063
imp 9638 89
all 9639
imp 9640 89
* 1733 225
s 9642
= 1808 9643
imp 9644 89
all 9645
imp 9646 89
* 1 9643
+ 9648 1185
= 442 9649
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 9647 9654
imp 9655 89
imp 2466 9656
imp 9641 9657
* 365 442
s 9659
= 364 9660
imp 9661 89
all 9662
imp 9663 89
* 1 9660
+ 9665 362
= 479 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9664 9671
imp 9672 89
imp 784 9673
imp 1141 9674
all 9675
spec 9676 5 1177
spec 9658 1 9677
= 2698 984
imp 9679 89
all 9680
imp 9681 89
imp 2718 1779
imp 2992 9683
spec 3211 442 3212
spec 9684 443 9685
mp 483 9686 1177
spec 102 442 1177
mp 9682 9687 9688
mp 988 9678 9689
mp 928 9690 1177
intro 9691
intro 9692
gen 9693
gen 9694
mp 9630 1177 9695
mp 9535 9696 1177
intro 9697
mp 9632 9637 9698
intro 9699
mp 9635 9636 9700
intro 9701
mp 9598 9599 9702
intro 9703
mp 9309 1177 9704
+ 488 1
* 992 17
s 9707
= 9706 9708
imp 9709 89
all 9710
imp 9711 89
* 1 9708
+ 9713 487
= 112 9714
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 9712 9719
imp 9720 89
= 224 9708
imp 9722 89
all 9723
imp 9724 89
+ 9713 127
= 112 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9725 9731
imp 9732 89
* 1071 112
s 9734
= 1035 9735
imp 9736 89
all 9737
imp 9738 89
* 1 9735
+ 9740 225
= 127 9741
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 9739 9746
imp 9747 89
= 7 9735
imp 9749 89
all 9750
imp 9751 89
+ 9740 5
= 127 9753
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 9752 9758
imp 9759 89
imp 9760 3660
imp 9748 9761
* 1145 127
s 9763
= 169 9764
imp 9765 89
all 9766
imp 9767 89
* 1 9764
+ 9769 17
= 225 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9768 9775
imp 9776 89
= 7 9764
imp 9778 89
all 9779
imp 9780 89
+ 9769 5
= 225 9782
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 9781 9787
imp 9788 89
imp 9789 104
imp 9777 9790
all 9791
imp 2466 104
imp 2454 9793
all 9794
all 9795
= 479 314
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 312 9801
imp 9802 89
= 479 326
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 325 9808
imp 9809 89
imp 9810 104
imp 9803 9811
all 9812
all 9813
all 9814
spec 339 17 1177
spec 9815 5 9816
spec 9796 223 9817
spec 9792 112 9818
spec 9762 234 9819
mp 9733 9820 1177
= 1035 226
imp 9822 89
all 9823
imp 9824 89
= 2953 443
imp 9826 89
all 9827
imp 9828 89
= 7 1411
imp 9830 89
all 9831
imp 9832 89
* 1 1411
+ 9834 5
= 127 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9833 9840
imp 9841 89
+ 1037 1
= 9843 9735
imp 9844 89
all 9845
imp 9846 89
+ 9740 1036
= 127 9848
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9847 9853
imp 9854 89
imp 9842 9855
imp 9829 9856
imp 988 9627
all 9858
spec 9859 127 1177
spec 9857 1 9860
spec 92 223 1177
mp 9825 9861 9862
mp 9535 9863 1177
mp 9721 9821 9864
mp 9515 9705 9865
intro 9866
mp 9518 9552 9867
intro 9868
mp 9551 1177 9869
intro 9870
gen 9871
mp 9537 9544 9872
intro 9873
dne 9874
intro 9875
mp 466 1177 1177
intro 9877
intro 9878
mp 468 1177 9879
intro 9880
dne 9881
mp 466 9876 9882
intro 9883
mp 450 1177 1177
intro 9885
intro 9886
mp 468 1177 9887
intro 9888
dne 9889
mp 450 9884 9890
intro 9891
mp 469 1177 1177
intro 9893
intro 9894
mp 471 1177 9895
intro 9896
dne 9897
mp 469 9892 9898
intro 9899
mp 471 1177 2357
intro 9901
dne 9902
mp 357 9900 9903
intro 9904
mp 472 9905 1177
mp 9521 1177 9906
intro 9907
gen 9908
mp 474 1177 9909
intro 9910
dne 9911
mp 9514 1177 9912
intro 9913
gen 9914
mp 477 1177 9915
intro 9916
dne 9917
intro 9918
gen 9919
gen 9920
mp 524 9513 9921
intro 9922
imp 301 89
all 9924
+ 728 5
= 9926 17
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 325 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
* 193 5
spec 429 9937 1177
spec 9936 17 9938
imp 333 89
all 9940
imp 9941 89
spec 9940 1 1177
= 9926 225
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 325 9948
imp 9949 89
imp 9950 333
* 654 1
+ 9952 5
= 9953 442
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 1479 9958
imp 9959 89
imp 9960 1488
all 9961
= 294 479
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 283 9967
imp 9968 89
= 479 285
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 283 9974
imp 9975 89
imp 9969 9976
all 9977
all 9978
spec 434 112 1177
spec 9979 17 9980
spec 9962 5 9981
spec 9951 1 9982
mp 301 9983 1177
mp 292 9943 9984
intro 9985
mp 9942 1177 9986
intro 9987
gen 9988
mp 9925 9939 9989
intro 9990
dne 9991
gen 9992
gen 9993
gen 9994
mp 441 9923 9995
intro 9996
mp 283 1177 1177
intro 9998
intro 9999
mp 300 1177 10000
intro 10001
dne 10002
mp 283 1177 10003
mp 298 1177 1177
intro 10005
intro 10006
mp 300 1177 10007
intro 10008
dne 10009
spec 316 1 1177
= 225 1
+ 3945 17
= 10013 42
= 728 313
spec 66 279 1177
spec 10015 1 10016
refl 294
law 10018
subst 10014 293 284 10017 10019
= 1 10013
subst 10021 294 127 1177 10019
subst 10012 294 285 10020 10022
mp 286 10011 10023
intro 10024
mp 318 1177 10025
intro 10026
gen 10027
mp 297 10010 10028
intro 10029
dne 10030
mp 289 10004 10031
intro 10032
intro 10033
gen 10034
gen 10035
gen 10036
gen 10037
mp 435 9997 10038
intro 10039
= 264 168
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 263 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 428 10050
all 10051
= 7 168
imp 10053 89
all 10054
imp 10055 89
+ 514 5
= 10057 0
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 10056 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
ind 428
+ 58 0
= 10069 0
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 417 10074
imp 10075 89
spec 10065 0 1177
* 193 0
+ 10078 0
= 10079 0
spec 10071 0 1177
* 6 0
+ 10082 0
= 10083 1
mul0 193
law 10085
add0 10078
law 10087
subst 10084 10078 0 10086 10088
mp 10080 10081 10089
intro 10090
mp 10073 8781 10091
intro 10092
mp 10076 10077 10093
intro 10094
mp 10067 10068 10095
+ 234 5
= 10097 246
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 6230 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
mp 422 1177 1177
intro 10108
intro 10109
mp 424 1177 10110
intro 10111
dne 10112
+ 7352 5
= 10114 223
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 6321 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
= 6 246
imp 10125 89
= 1728 223
imp 10127 89
all 10128
imp 10129 89
+ 234 168
= 10131 246
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10130 10136
imp 10137 89
spec 10122 6 1177
imp 7175 89
= 1734 5
imp 10141 89
all 10142
imp 10143 89
imp 10140 10144
imp 1779 10145
spec 210 6 1177
spec 10146 246 10147
mp 3156 10148 1177
mp 10126 10149 1177
mp 10130 1177 10150
+ 251 6
= 10152 168
spec 10133 1 1177
+ 231 168
= 10155 1
s 264
+ 231 17
s 10158
= 10159 193
refl 10157
law 10161
subst 10160 264 17 1177 10162
addS 251 5
law 10164
subst 10156 10157 168 10163 10165
mp 10153 10154 10166
intro 10167
mp 10135 10151 10168
intro 10169
mp 10138 10139 10170
intro 10171
mp 10124 1177 10172
intro 10173
+ 234 0
= 10175 246
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 4069 10180
imp 10181 89
spec 10122 0 1177
spec 417 112 1177
mp 4069 1177 10184
* 246 193
+ 10186 0
= 10187 168
spec 10177 193 1177
* 223 6
+ 10190 0
= 10191 1
+ 251 246
+ 231 223
= 10194 1
+ 64 1
+ 64 168
= 10196 10197
= 1 223
subst 8859 6 246 1177 9090
refl 246
law 10201
subst 10199 246 6 10200 10202
+ 58 6
refl 10204
law 10205
subst 10198 6 246 10203 10206
subst 10195 10152 168 10166 10207
mulS 246 1
law 10209
add0 10186
law 10211
subst 10192 10186 10193 10210 10212
subst 10192 10193 168 10208 10213
mp 10188 10189 10214
intro 10215
mp 10179 10185 10216
intro 10217
mp 10182 10183 10218
intro 10219
mp 10124 1177 10220
intro 10221
mp 10126 10174 10222
intro 10223
dne 10224
mp 10124 1177 10225
intro 10226
gen 10227
mp 421 10113 10228
intro 10229
dne 10230
intro 10231
mp 263 1177 1177
intro 10233
intro 10234
mp 424 1177 10235
intro 10236
dne 10237
mp 263 10232 10238
mp 10107 1177 10239
intro 10240
gen 10241
mp 427 1177 10242
intro 10243
dne 10244
intro 10245
gen 10246
mp 10052 10096 10247
gen 10248
mp 430 10040 10249
intro 10250
imp 97 417
spec 175 0 1177
spec 10252 1 10253
mp 97 10254 6212
gen 10255
mp 418 10251 10256
intro 10257
= 5 51
= 17 51
= 224 1689
imp 10261 89
all 10262
imp 10263 89
+ 1694 127
= 112 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10264 10270
imp 10271 89
= 112 1
imp 1702 10273
imp 10272 10274
= 169 1651
imp 10276 89
all 10277
imp 10278 89
+ 1656 17
= 127 10280
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 10279 10285
imp 10286 89
= 7 1651
imp 10288 89
all 10289
imp 10290 89
+ 1656 5
= 127 10292
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 10291 10297
imp 10298 89
imp 10299 104
imp 10287 10300
all 10301
= 442 314
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 312 10307
imp 10308 89
= 442 326
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 325 10314
imp 10315 89
imp 10316 104
imp 10309 10317
all 10318
all 10319
all 10320
spec 339 5 1177
spec 10321 1 10322
spec 337 0 10323
spec 10302 17 10324
spec 10275 51 10325
mp 397 10326 1177
mp 357 10327 1177
intro 10328
mp 397 1177 1177
intro 10330
intro 10331
mp 399 1177 10332
intro 10333
dne 10334
mp 397 10329 10335
intro 10336
mp 384 1177 1177
intro 10338
intro 10339
mp 399 1177 10340
intro 10341
dne 10342
mp 384 10337 10343
intro 10344
mp 400 1177 1177
intro 10346
intro 10347
mp 402 1177 10348
intro 10349
dne 10350
mp 400 10345 10351
intro 10352
mp 402 1177 2357
intro 10354
dne 10355
mp 357 10353 10356
intro 10357
mp 403 10358 1177
mp 10260 1177 10359
intro 10360
gen 10361
mp 405 1177 10362
intro 10363
dne 10364
mp 10259 1177 10365
intro 10366
gen 10367
mp 408 1177 10368
intro 10369
dne 10370
intro 10371
gen 10372
mp 412 10258 10373
intro 10374
+ 728 17
= 10376 225
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 312 10381
imp 10382 89
+ 4122 112
= 10384 442
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 3926 10389
imp 10390 89
= 7 3268
imp 10392 89
all 10393
imp 10394 89
+ 4122 5
= 10396 442
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10395 10401
imp 10402 89
imp 10403 2028
imp 10391 10404
+ 4134 17
= 10406 479
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 3307 10411
imp 10412 89
= 7 3303
imp 10414 89
all 10415
imp 10416 89
+ 4134 5
= 10418 479
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10417 10423
imp 10424 89
imp 10425 104
imp 10413 10426
all 10427
= 252 871
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 250 10433
imp 10434 89
= 264 871
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 263 10440
imp 10441 89
imp 10442 104
imp 10435 10443
all 10444
all 10445
spec 276 127 1177
spec 10446 278 10447
spec 10428 5 10448
spec 10405 1 10449
+ 3273 5
= 442 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10395 10456
imp 10457 89
imp 10458 10403
+ 4156 5
= 10460 479
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 775 10465
imp 10466 89
imp 784 10467
all 10468
= 871 285
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 283 10474
imp 10475 89
= 294 871
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 283 10481
imp 10482 89
imp 10476 10483
all 10484
all 10485
spec 305 127 1177
spec 10486 112 10487
spec 10469 17 10488
spec 10459 5 10489
mp 321 10490 1177
mp 10383 10450 10491
spec 10459 1 10489
mp 333 10493 1177
mp 9950 10492 10494
intro 10495
intro 10496
gen 10497
gen 10498
gen 10499
gen 10500
gen 10501
mp 340 10375 10502
intro 10503
mp 291 1177 10000
intro 10505
dne 10506
mp 283 1177 10507
spec 10378 1 1177
= 10013 1
subst 10510 285 127 3863 10020
mp 295 10509 10511
intro 10512
mp 10380 1177 10513
intro 10514
gen 10515
mp 288 3853 10516
intro 10517
dne 10518
mp 298 10508 10519
intro 10520
intro 10521
gen 10522
gen 10523
gen 10524
gen 10525
mp 306 10504 10526
intro 10527
imp 236 89
all 10529
= 232 10158
= 4511 1254
= 127 112
imp 10532 10533
= 4741 13
= 225 5
imp 10535 10536
all 10537
spec 46 112 1177
spec 10538 17 10539
spec 10534 231 10540
+ 7812 127
= 10542 1
= 442 1
+ 7352 112
+ 7812 112
= 10545 10546
imp 596 2028
imp 121 10548
spec 214 5 1177
spec 10549 1 10550
= 385 226
imp 10552 89
all 10553
imp 10554 89
= 224 443
imp 10556 89
all 10557
imp 10558 89
+ 487 112
= 10560 442
+ 7352 127
= 10562 442
imp 10563 204
imp 10561 10564
imp 10559 10565
= 1035 984
imp 10567 89
all 10568
imp 10569 89
+ 1036 127
= 10571 479
* 443 1
+ 10573 225
= 10574 479
imp 10575 204
imp 10572 10576
imp 10570 10577
all 10578
= 2953 1063
imp 10580 89
all 10581
imp 10582 89
+ 1110 225
= 10584 871
* 984 1
+ 10586 17
= 10587 871
imp 10588 204
imp 10585 10589
imp 10583 10590
all 10591
all 10592
= 224 1137
imp 10594 89
all 10595
imp 10596 89
+ 9330 112
= 10598 904
* 1063 1
+ 10600 17
= 10601 904
imp 10602 204
imp 10599 10603
imp 10597 10604
all 10605
all 10606
all 10607
= 232 1567
= 235 1567
imp 10610 204
imp 10609 10611
imp 230 10612
all 10613
all 10614
all 10615
all 10616
spec 244 225 1177
spec 10617 127 10618
spec 10608 17 10619
spec 10593 112 10620
spec 10579 1 10621
spec 10566 5 10622
mp 10555 10623 1177
mp 236 10624 1177
mp 233 10625 1177
mp 108 10551 10626
= 1035 443
imp 10628 89
all 10629
imp 10630 89
= 10542 442
= 10545 442
imp 10633 596
imp 10632 10634
imp 10631 10635
= 2953 984
imp 10637 89
all 10638
imp 10639 89
+ 1036 225
= 10641 479
+ 10573 127
= 10643 479
imp 10644 204
imp 10642 10645
imp 10640 10646
all 10647
= 2104 1063
imp 10649 89
all 10650
imp 10651 89
+ 1110 442
= 10653 871
imp 10654 10589
imp 10652 10655
all 10656
all 10657
spec 10608 112 10619
spec 10658 17 10659
spec 10648 5 10660
spec 10636 1 10661
mp 230 10662 1177
mp 233 10663 1177
mp 236 10664 1177
mp 204 10627 10665
subst 2066 5 1 10666 2068
subst 1027 1 5 10667 1285
refl 10158
law 10669
subst 10547 5 1 10668 10670
= 1 10560
refl 235
law 10673
subst 10672 235 225 1177 10674
subst 10544 235 10158 10671 10675
subst 10543 225 10158 10676 1177
mp 10531 10541 10677
mp 9368 1177 10678
intro 10679
gen 10680
mp 10530 1177 10681
intro 10682
dne 10683
mp 37 1177 10684
intro 10685
gen 10686
mp 255 1177 10687
intro 10688
dne 10689
intro 10690
mp 268 1177 1177
intro 10692
intro 10693
mp 270 1177 10694
intro 10695
dne 10696
mp 268 10691 10697
intro 10698
mp 270 1177 10235
intro 10700
dne 10701
mp 263 10699 10702
intro 10703
mp 271 10704 1177
intro 10705
mp 256 1177 1177
intro 10707
intro 10708
mp 258 1177 10709
intro 10710
dne 10711
mp 256 10706 10712
intro 10713
mp 250 1177 1177
intro 10715
intro 10716
mp 258 1177 10717
intro 10718
dne 10719
mp 250 10714 10720
intro 10721
mp 259 10722 1177
intro 10723
intro 10724
gen 10725
gen 10726
gen 10727
gen 10728
mp 277 10528 10729
intro 10730
s 10542
+ 10732 1
= 10733 10542
imp 10734 89
all 10735
imp 10736 89
spec 181 232 1177
+ 10560 1
= 10739 10542
imp 10740 89
all 10741
imp 10742 89
= 10733 10560
imp 10744 89
all 10745
imp 10746 89
+ 1410 225
s 10748
+ 10749 1
* 443 17
+ 10751 127
= 10750 10752
imp 10753 89
all 10754
imp 10755 89
+ 10752 1
= 10757 5
imp 10758 89
all 10759
imp 10760 89
= 10750 5
imp 10762 89
all 10763
imp 10764 89
imp 10761 10765
imp 10756 10766
* 984 127
+ 10768 442
s 10769
+ 10770 1
= 10771 17
imp 10772 89
all 10773
imp 10774 89
= 10771 5
imp 10776 89
all 10777
imp 10778 89
imp 108 10779
imp 10775 10780
all 10781
s 232
spec 125 10783 1177
spec 10782 235 10784
spec 10767 232 10785
+ 7812 226
+ 10787 1
= 10788 10560
imp 10789 89
all 10790
imp 10791 89
= 10733 10787
imp 10793 89
all 10794
imp 10795 89
+ 1410 443
= 10750 10797
imp 10798 89
all 10799
imp 10800 89
+ 10797 1
= 10802 5
imp 10803 89
all 10804
imp 10805 89
imp 10806 10765
imp 10801 10807
spec 10782 10194 10784
spec 10808 235 10809
+ 7812 223
+ 10811 1
= 10812 10787
imp 10813 89
all 10814
imp 10815 89
= 10733 10811
imp 10817 89
all 10818
imp 10819 89
+ 1410 226
= 10750 10821
imp 10822 89
all 10823
imp 10824 89
+ 10821 1
= 10826 5
imp 10827 89
all 10828
imp 10829 89
imp 10830 10765
imp 10825 10831
+ 231 246
spec 10782 10833 10784
spec 10832 10194 10834
= 10783 10833
= 10732 1
imp 10837 10765
spec 110 10783 1177
spec 10838 10833 10839
= 1 10811
addS 231 112
law 10842
refl 10833
law 10844
subst 10841 10833 10783 10843 10845
mp 10836 10840 10846
mp 10820 10835 10847
+ 7812 1
= 10849 7812
imp 10850 89
all 10851
imp 10852 89
+ 1410 1
= 10854 1410
imp 10855 89
all 10856
imp 10857 89
= 1035 5
imp 10859 89
all 10860
imp 10861 89
+ 1410 5
= 10826 10863
imp 10864 89
all 10865
imp 10866 89
imp 10862 10867
imp 10858 10868
+ 10768 1
= 10870 10768
imp 10871 89
all 10872
imp 10873 89
+ 10768 17
+ 10875 1
+ 10768 5
= 10876 10877
imp 10878 89
all 10879
imp 10880 89
imp 108 10881
imp 10874 10882
all 10883
+ 2218 1
= 10885 112
imp 10886 89
all 10887
imp 10888 89
+ 2218 17
+ 10890 1
= 10891 135
imp 10892 89
all 10893
imp 10894 89
imp 108 10895
imp 10889 10896
all 10897
all 10898
spec 144 231 1177
spec 10899 231 10900
spec 10884 246 10901
spec 10869 223 10902
spec 92 231 1177
mp 10853 10903 10904
mp 230 10905 1177
mp 10816 10848 10906
mp 10796 10810 10907
+ 487 1
= 10909 10560
imp 10910 89
all 10911
imp 10912 89
= 10788 487
imp 10914 89
all 10915
imp 10916 89
= 10802 10751
imp 10918 89
all 10919
imp 10920 89
+ 10751 1
= 10922 5
imp 10923 89
all 10924
imp 10925 89
imp 10926 10806
imp 10921 10927
+ 10768 984
+ 10929 1
= 10930 17
imp 10931 89
all 10932
imp 10933 89
= 10930 5
imp 10935 89
all 10936
imp 10937 89
imp 108 10938
imp 10934 10939
all 10940
spec 125 10194 1177
spec 10941 234 10942
spec 10928 235 10943
* 226 168
+ 10945 1
= 10946 487
imp 10947 89
all 10948
imp 10949 89
= 10788 10945
imp 10951 89
all 10952
imp 10953 89
* 443 246
= 10802 10955
imp 10956 89
all 10957
imp 10958 89
+ 10955 1
= 10960 5
imp 10961 89
all 10962
imp 10963 89
imp 10964 10806
imp 10959 10965
spec 10941 10190 10942
spec 10966 234 10967
= 10194 10190
= 10787 1
imp 10970 10806
spec 110 10194 1177
spec 10971 10190 10972
= 1 10945
mulS 223 5
law 10975
refl 10190
law 10977
subst 10974 10190 10194 10976 10978
mp 10969 10973 10979
mp 10954 10968 10980
= 10960 1036
imp 10982 89
all 10983
imp 10984 89
imp 1779 10985
imp 9829 10986
= 2104 984
imp 10988 89
all 10989
imp 10990 89
* 984 17
+ 10992 1
= 10993 1110
imp 10994 89
all 10995
imp 10996 89
imp 108 10997
imp 10991 10998
all 10999
= 2117 112
imp 11001 89
all 11002
imp 11003 89
* 1063 17
+ 11005 1
= 11006 148
imp 11007 89
all 11008
imp 11009 89
imp 108 11010
imp 11004 11011
all 11012
all 11013
spec 157 223 1177
spec 11014 223 11015
spec 11000 6 11016
spec 10987 1 11017
mp 9825 11018 9862
mp 186 11019 1177
mp 10950 10981 11020
mp 10917 10944 11021
= 235 235
spec 10911 17 1177
mp 11023 11024 10674
intro 11025
mp 10913 11022 11026
mp 10792 10908 11027
mp 10747 10786 11028
= 235 232
= 10560 1
imp 11031 10761
spec 110 235 1177
spec 11032 232 11033
= 1 10542
refl 232
law 11036
subst 11035 232 225 1177 11037
subst 11031 225 232 11038 1177
mp 11030 11034 11039
mp 10743 11029 11040
mp 10737 10738 11041
intro 11042
imp 204 89
spec 221 1 1177
spec 220 5 11045
mp 11044 11046 1177
mp 186 11043 11047
intro 11048
dne 11049
intro 11050
intro 11051
intro 11052
gen 11053
gen 11054
gen 11055
gen 11056
gen 11057
gen 11058
mp 245 10731 11059
intro 11060
imp 1027 89
spec 209 5 6443
imp 604 596
spec 206 5 1177
spec 11064 1 11065
mp 200 11066 1177
mp 204 11063 11067
spec 8989 1 8990
subst 1027 1 5 1177 1285
mp 104 11069 11070
mp 108 1177 11071
intro 11072
mp 11062 11068 11073
intro 11074
gen 11075
gen 11076
mp 222 11061 11077
intro 11078
spec 3211 1 3212
spec 6206 5 11080
spec 2031 1 2032
mp 108 11082 1177
mp 187 11083 1177
mp 186 11081 11084
mp 204 11085 1177
mp 3193 3194 11086
intro 11087
dne 11088
intro 11089
intro 11090
gen 11091
gen 11092
mp 215 11079 11093
intro 11094
mp 192 8721 1177
= 224 112
imp 11097 89
all 11098
imp 11099 89
spec 11098 1 1177
+ 223 5
= 11102 1
= 1 133
refl 135
law 11105
subst 11104 135 17 1177 11106
subst 4375 17 135 11107 4382
= 11102 128
+ 51 1254
+ 112 193
+ 127 6
= 1 11112
= 11112 1
+ 112 413
+ 127 4727
= 11116 1
+ 51 113
+ 51 2761
= 11119 413
spec 4966 1 4967
refl 11118
law 11122
subst 11120 113 1254 11121 11123
+ 127 413
+ 51 128
= 11125 11126
spec 4978 51 4979
spec 11127 1 11128
subst 11117 11118 11110 11124 11129
= 11112 128
refl 11111
law 11132
subst 11131 193 413 7224 11133
subst 11114 11115 11110 11130 11134
subst 11113 11111 11110 11135 11133
+ 5371 1
+ 4708 5
= 11138 1
+ 4708 1
= 11140 11126
spec 6612 112 6613
spec 11141 1 11142
subst 11139 11118 11110 11124 11143
= 11102 13
refl 385
law 11146
subst 11145 246 5371 5594 11147
subst 11103 11137 11110 11144 11148
subst 11103 11110 11111 11136 11149
subst 11109 193 5 7960 11150
subst 11103 135 17 11108 11151
mp 6201 11101 11152
intro 11153
mp 11100 1177 11154
intro 11155
gen 11156
mp 196 11096 11157
intro 11158
dne 11159
mp 6204 1177 11160
intro 11161
= 112 113
= 1 1263
refl 1261
law 11165
subst 11164 1261 17 1267 11166
subst 11163 0 1 8726 11167
subst 10273 25 5 1177 11168
mp 37 1177 11169
intro 11170
dne 11171
mp 6204 1177 11172
intro 11173
mp 192 11162 11174
intro 11175
dne 11176
mp 6204 1177 11177
intro 11178
gen 11179
mp 107 1177 11180
intro 11181
dne 11182
intro 11183
intro 11184
gen 11185
gen 11186
mp 211 11095 11187
intro 11188
imp 186 89
= 8 168
imp 11191 89
all 11192
imp 11193 89
imp 11190 11194
all 11195
imp 206 11196
all 11197
imp 97 89
imp 11199 8754
all 11200
ind 206
mp 97 1177 6212
intro 11203
dne 11204
intro 11205
gen 11206
mp 11201 11202 11207
= 25 246
imp 11209 89
all 11210
imp 11211 89
spec 175 1 1177
spec 174 17 11213
imp 8816 641
spec 11215 1 1177
= 224 6
imp 11217 89
all 11218
imp 11219 89
imp 817 11220
spec 175 17 1177
spec 11221 1 11222
mp 121 11223 1177
subst 3208 193 5 7960 11224
mp 6204 1177 11225
intro 11226
mp 604 11216 11227
mp 596 11214 11228
subst 8812 193 5 7960 11229
mp 11212 1177 11230
intro 11231
gen 11232
mp 196 11096 11233
intro 11234
dne 11235
mp 11194 1177 11236
intro 11237
spec 97 6 1177
subst 8737 0 1 8726 11239
mp 11194 1177 11240
intro 11241
mp 192 11238 11242
intro 11243
dne 11244
intro 11245
gen 11246
intro 11247
gen 11248
mp 11198 11208 11249
mp 207 11189 11250
intro 11251
= 193 0
imp 11253 89
= 6 193
imp 11255 89
all 11256
imp 11257 89
imp 11254 11258
imp 198 11259
all 11260
= 0 0
imp 11262 89
= 0 193
imp 11264 89
all 11265
imp 11266 89
imp 11263 11267
ind 198
mp 11262 1177 1247
intro 11270
dne 11271
intro 11272
mp 11268 11269 11273
= 193 193
spec 11256 1 1177
refl 193
law 11277
mp 11275 11276 11278
intro 11279
intro 11280
intro 11281
gen 11282
mp 11261 11274 11283
mp 199 11252 11284
intro 11285
mp 186 11081 1177
spec 110 1 1177
spec 109 5 11288
subst 2066 5 1 1177 2068
mp 1027 11289 11290
mp 204 11287 11291
mp 3193 3194 11292
intro 11293
intro 11294
gen 11295
gen 11296
mp 190 11286 11297
intro 11298
nz 1
law 11300
+ 5 193
= 11302 7180
+ 1 6
= 11304 7210
= 6 0
imp 11305 11306
+ 1 168
= 11308 13
= 168 5
imp 11309 11310
all 11311
spec 46 193 1177
spec 11312 0 11313
spec 11307 5 11314
+ 17 6
= 11316 1
= 1 1261
refl 7180
law 11319
subst 11318 7180 5 7184 11320
subst 7160 5 7180 11321 1177
+ 17 4727
= 11323 1
+ 17 413
= 11325 7169
spec 4819 51 4820
spec 11326 1 11327
subst 11324 6060 7157 7167 11328
= 11316 25
refl 11302
law 11331
subst 11330 193 413 7224 11332
subst 11317 6059 7157 11329 11333
subst 11317 7157 7 7199 11334
subst 11317 7 7180 11322 11335
mp 11303 11315 11336
mp 11253 11301 11337
mp 89 1177 11338
intro 11339
gen 11340
mp 179 1177 11341
intro 11342
dne 11343
intro 11344
gen 11345
mp 182 11299 11346
intro 11347
spec 9100 1 1177
+ 246 5
= 11350 193
= 1 135
refl 25
law 11353
subst 11352 25 5 1177 11354
subst 2066 5 25 11355 2068
= 11350 1
+ 51 42
s 25
s 135
= 1 11360
= 11360 1
+ 42 51
+ 5 112
+ 11364 51
= 11365 1
+ 1 1214
spec 6061 17 6063
+ 1 1253
+ 5 1258
= 11370 8
refl 11369
law 11372
subst 11371 1253 1214 1257 11373
+ 11364 1
= 11375 4817
spec 22 17 4507
spec 11376 51 11377
subst 11366 11369 11367 11374 11378
subst 11366 11367 11358 11368 11379
s 42
= 1 11365
+ 42 0
s 11383
+ 11364 0
s 11385
= 11386 193
add0 42
law 11388
refl 11384
law 11390
subst 11387 11383 42 11389 11391
addS 42 0
law 11393
subst 11366 11384 11381 11392 11394
refl 11363
law 11396
subst 11382 11363 11381 11395 11397
= 11360 193
spec 1255 1 1256
refl 11359
law 11401
subst 11399 25 42 11400 11402
subst 11362 11381 11363 11398 11403
subst 11362 11363 11358 11380 11404
subst 11361 11359 11358 11405 11402
+ 5371 5
= 11407 1
+ 51 135
= 11409 413
refl 7169
law 11411
subst 11410 25 42 11400 11412
= 11137 11118
spec 6612 17 6613
spec 11414 1 11415
subst 11408 7169 11358 11413 11416
= 11350 13
refl 169
law 11419
subst 11418 168 1214 1277 11420
subst 11357 7168 11358 11417 11421
subst 11357 11358 11359 11406 11422
subst 11351 25 5 11356 11423
mp 170 11349 11424
intro 11425
mp 9102 1177 11426
intro 11427
gen 11428
mp 107 1177 11429
intro 11430
dne 11431
intro 11432
gen 11433
gen 11434
mp 176 11348 11435
intro 11436
spec 130 1 1177
+ 113 5
= 11439 18
= 5294 113
= 2761 112
imp 11441 11442
= 2622 8
= 2621 5
imp 11444 11445
all 11446
spec 40 113 1177
spec 11447 17 11448
spec 11443 5 11449
+ 2761 17
= 11451 1
+ 1 11364
+ 133 5
= 1 11454
= 11454 1
+ 17 127
+ 11457 5
= 11458 1
+ 5 1254
spec 32 112 4835
+ 17 2761
= 11462 25
refl 4817
law 11464
subst 11463 113 1254 11121 11465
+ 11457 1
+ 17 128
= 11467 11468
spec 4464 112 4465
spec 11469 1 11470
subst 11459 4817 11460 11466 11471
subst 11459 11460 11453 11461 11472
= 11454 13
spec 4966 5 4967
refl 159
law 11476
subst 11474 135 11364 11475 11477
subst 11456 11375 11453 11473 11478
subst 11455 159 11453 11479 11477
+ 1254 5
+ 5 127
+ 11482 17
= 11483 1
+ 1 135
+ 5 133
= 11486 8
refl 11485
law 11488
subst 11487 135 11364 11475 11489
+ 11482 1
= 11491 4987
spec 22 112 4507
spec 11492 5 11493
subst 11484 11485 11453 11490 11494
= 11451 42
refl 11439
law 11497
subst 11496 113 1254 11121 11498
subst 11452 11481 11453 11495 11499
subst 11452 11453 159 11480 11500
subst 11452 159 18 1177 11501
mp 11440 11450 11502
mp 114 11438 11503
intro 11504
mp 132 1177 11505
intro 11506
gen 11507
mp 162 1177 11508
intro 11509
dne 11510
intro 11511
gen 11512
gen 11513
gen 11514
mp 167 11437 11515
intro 11516
* 225 112
+ 11518 1
= 11519 146
imp 11520 89
all 11521
imp 11522 89
* 442 127
+ 11524 1
= 11525 11518
imp 11526 89
all 11527
imp 11528 89
+ 5202 5073
+ 11518 11530
= 11531 146
spec 11527 11530 1177
+ 5227 64
+ 11524 11534
= 11535 5717
= 1 4344
refl 733
law 11538
subst 11537 733 127 1177 11539
subst 3860 127 733 11540 3862
* 4344 5
+ 5227 11542
+ 11524 11543
* 4344 1
= 11544 11545
= 1 2761
refl 113
law 11548
subst 11547 113 17 1177 11549
subst 4375 17 113 11550 4382
= 11544 1
+ 5202 5342
+ 4388 11553
+ 64 11554
* 733 113
* 4344 2761
= 1 11557
= 11557 1
+ 5 225
* 11560 1254
+ 17 442
* 11562 11482
= 11563 1
+ 64 5202
+ 4388 5342
+ 11565 11566
+ 5226 5227
* 127 442
+ 4407 11569
+ 11568 11570
= 11571 1
+ 5202 11566
+ 64 11573
+ 5227 11570
+ 5226 11575
= 11576 5245
+ 5227 4434
+ 4407 6597
= 11578 11579
spec 7631 4388 7632
spec 11580 5342 11581
refl 11574
law 11583
subst 11577 11573 11554 11582 11584
+ 11568 1
+ 5226 6597
= 11586 11587
spec 5362 5202 5363
spec 11588 11566 11589
subst 11572 11574 11555 11585 11590
* 5 1254
* 225 1254
+ 11592 11593
* 17 11482
* 442 11482
+ 11595 11596
= 11597 1
+ 11565 11593
+ 11568 11596
= 11600 11586
= 11596 1
+ 4724 11518
+ 5046 11524
= 11604 1
+ 4388 11518
+ 4407 11524
= 11607 4434
spec 5053 112 5054
refl 11606
law 11610
subst 11608 11518 5342 11609 11611
+ 1 11524
= 11604 11613
refl 11603
law 11615
subst 11614 4724 4388 5055 11616
subst 11605 11606 11566 11612 11617
* 442 8
+ 5046 5052
= 11619 11620
* 479 8
* 479 5
+ 11623 7775
= 11622 11624
all 11625
spec 74 225 1177
spec 11626 1 11627
spec 11621 112 11628
subst 11602 11603 11566 11618 11629
refl 11599
law 11631
subst 11601 11593 11566 11630 11632
+ 1 11596
= 11597 11634
= 11595 1
+ 59 5202
+ 69 5227
= 11638 7468
refl 11637
law 11640
subst 11639 59 64 6657 11641
spec 4576 1 4577
spec 72 112 11643
subst 11636 11637 11565 11642 11644
refl 11594
law 11646
subst 11635 11592 11565 11645 11647
subst 11598 11599 11567 11633 11648
* 11562 1
+ 70 5052
= 11650 11651
* 135 1
+ 570 59
= 11653 11654
all 11655
spec 80 5 1177
spec 11656 225 11657
spec 11652 1254 11658
subst 11564 11594 11567 11649 11659
subst 11564 11567 11555 11591 11660
* 11560 113
* 11562 2761
= 11663 11650
refl 11662
law 11665
subst 11664 113 1254 11121 11666
* 1 2761
= 11557 11668
spec 4670 5 4671
refl 11556
law 11671
subst 11669 733 11560 11670 11672
subst 11559 11662 11561 11667 11673
subst 11559 11561 11555 11661 11674
subst 11558 11556 11555 11675 11672
+ 4388 5202
+ 64 11677
+ 5342 11678
+ 4407 5227
+ 5226 11680
+ 11569 11681
= 11682 1
+ 5342 11677
+ 64 11684
+ 11569 11680
+ 5226 11686
= 11687 5245
= 11686 1
+ 5342 5202
+ 4388 11690
+ 11569 5227
+ 4407 11692
= 11693 4434
+ 11569 1
+ 1 11569
= 11695 11696
spec 15 5342 1177
spec 11697 5202 11698
refl 11691
law 11700
subst 11694 11690 11553 11699 11701
+ 11569 4434
+ 4407 11695
= 11703 11704
* 225 479
+ 11706 8
+ 11706 1
+ 5 11708
= 11707 11709
all 11710
spec 34 5342 1177
spec 11711 4388 11712
spec 11705 5202 11713
subst 11689 11691 11554 11702 11714
refl 11685
law 11716
subst 11688 11684 11554 11715 11717
+ 11569 5245
+ 5226 11695
= 11719 11720
spec 11711 64 11712
spec 11721 11677 11722
subst 11683 11685 11555 11718 11723
* 733 1
+ 5202 11725
+ 5342 11726
+ 11569 11543
= 11728 11695
= 11543 1
+ 64 4388
+ 5202 11731
+ 5226 4407
+ 5227 11733
= 11734 1
+ 5202 4388
+ 64 11736
+ 5227 4407
+ 5226 11738
= 11739 5245
spec 7469 4388 7470
refl 11737
law 11742
subst 11740 11736 11677 11741 11743
+ 5227 5245
= 11745 11587
spec 7631 64 7632
spec 11746 4388 11747
subst 11735 11737 11678 11744 11748
= 11543 6597
= 11542 1
* 11560 1
* 11562 5
= 11753 1
+ 59 4724
+ 69 5046
= 11756 1
+ 64 4724
+ 5226 5046
= 11759 5245
refl 11758
law 11761
subst 11760 4724 4388 5055 11762
= 11756 5059
refl 11755
law 11765
subst 11764 59 64 6657 11766
subst 11757 11758 11731 11763 11767
spec 11652 1 11658
subst 11754 11755 11731 11768 11769
= 11542 64
refl 11725
law 11772
subst 11771 733 11560 11670 11773
subst 11751 11752 11731 11770 11774
refl 11726
law 11776
subst 11750 11725 11731 11775 11777
subst 11730 11732 11678 11749 11778
refl 11727
law 11780
subst 11729 11726 11678 11779 11781
+ 1 11543
= 11544 11783
+ 11518 11726
refl 11785
law 11786
subst 11784 11518 5342 11609 11787
subst 11552 11727 11679 11782 11788
subst 11552 11679 11555 11724 11789
subst 11552 11555 11556 11676 11790
subst 11546 113 17 11551 11791
subst 11536 733 127 11541 11792
mp 11532 11533 11793
intro 11794
mp 11529 1177 11795
intro 11796
gen 11797
mp 116 1177 11798
intro 11799
dne 11800
mp 11523 1177 11801
intro 11802
gen 11803
mp 131 1177 11804
intro 11805
dne 11806
intro 11807
intro 11808
gen 11809
gen 11810
gen 11811
gen 11812
mp 158 11517 11813
intro 11814
+ 225 112
+ 11816 1
= 11817 133
imp 11818 89
all 11819
imp 11820 89
+ 442 127
+ 11822 1
= 11823 11816
imp 11824 89
all 11825
imp 11826 89
+ 11816 8
= 11828 133
spec 11825 8 1177
+ 11822 18
= 11831 1254
+ 4344 1
= 11831 11833
= 11831 1
+ 112 225
+ 5 11836
+ 1 11837
+ 733 113
+ 4344 2761
= 1 11840
= 11840 1
+ 11560 1254
+ 11562 11482
= 11844 1
+ 1 11836
+ 5 11846
spec 32 11836 4835
+ 225 1254
+ 5 11849
+ 442 11482
+ 17 11851
= 11852 25
= 11851 1
+ 1 11816
+ 5 11822
= 11856 8
spec 4670 112 4671
refl 11855
law 11859
subst 11857 11816 11836 11858 11860
+ 442 8
+ 5 2683
= 11862 11863
+ 479 8
+ 5 2698
= 11865 11866
all 11867
spec 34 225 1177
spec 11868 1 11869
spec 11864 112 11870
subst 11854 11855 11846 11861 11871
refl 11850
law 11873
subst 11853 11849 11846 11872 11874
+ 11562 1
+ 17 2683
= 11876 11877
spec 4464 225 4465
spec 11878 1254 11879
subst 11845 11850 11847 11875 11880
subst 11845 11847 11838 11848 11881
+ 11560 113
+ 11562 2761
= 11884 11876
refl 11883
law 11886
subst 11885 113 1254 11121 11887
+ 1 2761
= 11840 11889
refl 11839
law 11891
subst 11890 733 11560 11670 11892
subst 11842 11883 11843 11888 11893
subst 11842 11843 11838 11882 11894
subst 11841 11839 11838 11895 11892
+ 11836 13
+ 127 442
+ 11898 4517
= 11899 1
+ 1 11560
+ 112 11901
+ 5 11562
+ 127 11903
= 11904 1
+ 112 11560
+ 1 11906
+ 127 11562
+ 5 11908
= 11909 8
+ 127 25
= 11911 11468
spec 4978 5 4979
spec 11912 225 11913
refl 11907
law 11915
subst 11910 11906 11837 11914 11916
spec 4988 11560 4989
subst 11905 11907 11838 11917 11918
+ 225 13
+ 112 11920
+ 442 4517
+ 127 11922
= 11923 128
= 11922 1
+ 1 733
+ 5 4344
= 11927 8
refl 11926
law 11929
subst 11928 733 11560 11670 11930
spec 11864 5 11870
subst 11925 11926 11901 11931 11932
refl 11921
law 11934
subst 11924 11920 11901 11933 11935
+ 11898 1
+ 127 2683
= 11937 11938
+ 733 1
= 11940 4975
all 11941
spec 23 112 1177
spec 11942 225 11943
spec 11939 13 11944
subst 11900 11921 11902 11936 11945
subst 11900 11902 11838 11919 11946
+ 11836 8
+ 11898 18
= 11949 11937
refl 11948
law 11951
subst 11950 8 13 4777 11952
+ 1 18
= 11831 11954
refl 11828
law 11956
subst 11955 11816 11836 11858 11957
subst 11835 11948 11897 11953 11958
subst 11835 11897 11838 11947 11959
subst 11835 11838 11839 11896 11960
subst 11834 113 17 11551 11961
subst 11832 733 127 11541 11962
mp 11829 11830 11963
intro 11964
mp 11827 1177 11965
intro 11966
gen 11967
mp 116 1177 11968
intro 11969
dne 11970
mp 11821 1177 11971
intro 11972
gen 11973
mp 131 1177 11974
intro 11975
dne 11976
intro 11977
intro 11978
gen 11979
gen 11980
gen 11981
gen 11982
mp 145 11815 11983
intro 11984
= 4986 17
spec 9012 8 1177
+ 225 18
= 11988 1
= 11988 13
= 1 2621
subst 11991 2761 112 1177 2768
refl 112
law 11993
subst 6399 112 2761 11992 11994
+ 1 11482
+ 2621 5
= 1 11997
= 11997 1
+ 2944 5
= 12000 1
+ 5 4511
spec 32 127 4835
+ 17 733
= 12004 25
spec 4742 1 4743
refl 4987
law 12007
subst 12005 128 4511 12006 12008
+ 2944 1
+ 17 2671
= 12010 12011
spec 4464 127 4465
spec 12012 1 12013
subst 12001 4987 12002 12009 12014
subst 12001 12002 11996 12003 12015
= 11997 13
spec 4742 5 4743
refl 5294
law 12019
subst 12017 2761 11482 12018 12020
subst 11999 11491 11996 12016 12021
subst 11998 5294 11996 12022 12020
+ 127 13
+ 225 4517
= 12025 1
+ 5 2621
= 12027 8
refl 11889
law 12029
subst 12028 2761 11482 12018 12030
all 11864
spec 34 127 1177
spec 12032 1 12033
spec 4977 5 12034
subst 12026 11889 11996 12031 12035
= 11988 2671
refl 4986
law 12038
subst 12037 8 13 4777 12039
subst 11989 12024 11996 12036 12040
subst 11989 11996 5294 12023 12041
subst 11990 2761 112 11995 12042
subst 11989 113 17 11551 12043
mp 11986 11987 12044
intro 12045
mp 9014 1177 12046
intro 12047
gen 12048
mp 116 1177 12049
intro 12050
dne 12051
mp 4008 1177 12052
intro 12053
gen 12054
mp 116 1177 12055
intro 12056
dne 12057
intro 12058
intro 12059
gen 12060
gen 12061
gen 12062
mp 126 11985 12063
intro 12064
= 7180 1
spec 106 0 1177
= 1261 1
subst 12068 5 1 1177 7184
mp 12066 12067 12069
intro 12070
intro 12071
gen 12072
gen 12073
mp 111 12065 12074
intro 12075
= 7205 193
spec 100 51 1177
= 1 6
subst 12079 193 413 7224 11278
subst 7209 413 193 12080 7207
mp 12077 12078 12081
intro 12082
gen 12083
mp 103 12076 12084
intro 12085
spec 95 1 1177
spec 3 1 1177
mp 3 12087 12088
intro 12089
gen 12090
mp 98 12086 12091
intro 12092
= 7210 1
spec 90 0 1177
mp 12094 12095 7214
intro 12096
gen 12097
mp 93 12093 12098
intro 12099
* 69 193
* 5 193
* 17 12102
= 12101 12103
imp 84 12104
all 12105
* 59 0
* 1 0
* 5 12108
= 12107 12109
ind 84
* 69 0
= 12112 1
* 5 0
* 17 0
= 12115 70
= 1 12114
mul0 1
law 12118
refl 12108
law 12120
subst 12117 12108 0 12119 12121
refl 12114
law 12123
subst 12116 0 12108 12122 12124
= 1 12115
mul0 5
law 12127
subst 12126 12114 0 12128 12124
subst 1237 12114 12109 12125 12129
mul0 59
law 12131
subst 12113 0 12109 12130 12132
mp 12110 12111 12133
* 626 6
= 12135 1
+ 82 69
* 626 5
+ 12138 626
= 12139 1
+ 83 69
+ 7883 626
= 12142 1
+ 59 5
* 17 12144
+ 69 17
* 112 12146
= 12147 570
* 17 6
= 1 12149
mulS 5 1
law 12151
refl 12102
law 12153
subst 12150 12102 12144 12152 12154
refl 12145
law 12156
subst 12148 12144 12102 12155 12157
= 1 12147
+ 69 1
* 112 12160
+ 7883 570
= 12161 12162
spec 5430 59 5431
spec 12163 5 12164
subst 12159 12145 12141 12165 12157
subst 12143 12145 12103 12158 12166
= 12139 6962
refl 12137
law 12169
subst 12168 82 83 1177 12170
subst 12140 12141 12103 12167 12171
mulS 69 1
law 12173
subst 12136 12137 12103 12172 12174
intro 12175
gen 12176
mp 12106 12134 12177
gen 12178
gen 12179
mp 87 12100 12180
intro 12181
+ 112 17
* 12183 5
= 12184 1
* 1 18
* 5 12183
= 12187 1
+ 1287 64
+ 5202 5226
= 12190 1
+ 70 64
+ 148 5226
+ 148 1
= 12193 12194
spec 66 1 1177
spec 65 5 12196
refl 12192
law 12198
subst 12195 64 59 12197 12199
+ 1 5226
= 12190 12201
spec 65 17 12196
refl 12189
law 12204
subst 12202 1287 70 12203 12205
subst 12191 12192 77 12200 12206
* 5 113
+ 5202 59
= 12208 12209
spec 73 17 4613
spec 12210 5 12211
subst 12188 12189 77 12207 12212
* 12183 1
* 1 12183
= 12214 12215
spec 66 18 1177
spec 12216 1 12217
subst 12185 12186 77 12213 12218
gen 12219
gen 12220
gen 12221
mp 81 12182 12222
intro 12223
* 17 11302
* 17 193
+ 69 12226
= 12225 12227
imp 72 12228
all 12229
* 5 7210
+ 59 12114
= 12231 12232
ind 72
* 17 7180
= 12235 1
= 69 1
+ 59 0
+ 69 0
= 12239 12160
refl 12238
law 12241
subst 12240 0 12114 12129 12242
= 1 12239
add0 59
law 12245
subst 12244 12238 59 12246 12242
subst 12237 12238 12232 12243 12247
= 12235 70
refl 12231
law 12250
subst 12249 7210 1 7214 12251
subst 12236 59 12232 12248 12252
mp 12233 12234 12253
* 112 11316
= 12255 1
* 17 9
s 18
* 112 12258
= 12259 1
+ 68 17
* 112 18
+ 12262 112
= 12263 1
+ 71 17
+ 626 148
+ 12266 112
= 12267 1
+ 70 17
+ 69 12269
+ 148 112
+ 626 12271
+ 626 1
= 12272 12273
* 112 6
= 1 12275
mulS 17 1
law 12277
refl 12226
law 12279
subst 12276 12226 12269 12278 12280
refl 12270
law 12282
subst 12274 12269 12226 12281 12283
+ 12266 1
+ 626 12194
= 12285 12286
+ 5197 5
+ 12288 1
+ 5197 8
= 12289 12290
all 12291
spec 23 69 1177
spec 12292 70 12293
spec 12287 17 12294
subst 12268 12270 12227 12284 12295
= 12263 1254
refl 12261
law 12298
subst 12297 68 71 1177 12299
subst 12264 12265 12227 12296 12300
mulS 17 8
law 12302
subst 12260 12261 12227 12301 12303
= 12255 570
addS 5 1
law 12306
refl 12225
law 12308
subst 12305 11302 9 12307 12309
subst 12256 12257 12227 12304 12310
intro 12311
gen 12312
mp 12230 12254 12313
gen 12314
gen 12315
mp 75 12224 12316
intro 12317
= 12102 9937
imp 65 12319
all 12320
= 12108 48
ind 65
= 12114 1
* 0 5
= 1 12325
spec 49 1 1177
refl 48
law 12328
subst 12326 48 0 12327 12329
subst 12324 0 48 12330 12119
mp 12322 12323 12331
= 12149 1
= 12146 1
+ 64 5
= 1 2047
spec 62 1 1177
spec 61 5 12337
refl 9937
law 12339
subst 12336 9937 12335 12338 12340
= 12146 42
refl 12144
law 12343
subst 12342 59 64 1177 12344
subst 12334 12335 9937 12341 12345
subst 12333 12144 9937 12346 12152
intro 12347
gen 12348
mp 12321 12332 12349
gen 12350
mp 67 12318 12351
intro 12352
* 6 193
+ 12102 193
= 12354 12355
imp 61 12356
all 12357
+ 12108 0
= 10078 12359
ind 61
= 10082 1
+ 12114 0
= 1 12363
add0 12108
law 12365
refl 12359
law 12367
subst 12364 12359 12108 12366 12368
subst 1237 12108 12359 12369 12122
subst 12362 0 12359 12370 10086
mp 12360 12361 12371
* 168 6
= 12373 1
+ 362 168
= 12375 1
+ 60 6
+ 69 5
+ 12378 168
= 12379 1
+ 60 5
s 12381
+ 12378 17
s 12383
= 12384 1
+ 12144 1
s 12386
+ 12146 5
s 12388
= 12389 1
+ 12144 193
+ 12146 6
= 12392 11304
refl 12391
law 12394
subst 12393 12144 12102 12155 12395
= 1 12392
addS 12144 1
law 12398
subst 12397 12391 12387 12399 12395
subst 12390 12391 12355 12396 12400
= 12384 193
+ 12378 1
+ 12160 5
= 12403 12404
+ 716 1
+ 12273 5
= 12406 12407
all 12408
spec 29 59 1177
spec 12409 1 12410
spec 12405 5 12411
refl 12382
law 12413
subst 12402 12381 12386 12412 12414
subst 12385 12387 12355 12401 12415
addS 60 5
law 12417
subst 12380 12382 12355 12416 12418
= 12375 11308
subst 12420 58 60 1177 10206
subst 12376 12377 12355 12419 12421
mulS 6 1
law 12423
subst 12374 10204 12355 12422 12424
intro 12425
gen 12426
mp 12358 12372 12427
gen 12428
mp 63 12353 12429
intro 12430
* 51 193
= 12432 193
imp 56 12433
all 12434
* 51 0
= 12436 0
ind 56
mul0 51
law 12439
mp 12437 12438 12440
* 51 6
= 12442 1
+ 55 51
+ 343 51
= 12445 1
+ 55 0
s 12447
+ 343 0
s 12449
= 12450 1
s 55
= 344 193
refl 12452
law 12454
subst 12453 55 1 1177 12455
= 12450 193
add0 55
law 12458
refl 12448
law 12460
subst 12457 12447 55 12459 12461
subst 12451 12452 193 12456 12462
addS 55 0
law 12464
subst 12446 12448 193 12463 12465
mulS 51 1
law 12467
subst 12443 12444 193 12466 12468
intro 12469
gen 12470
mp 12435 12441 12471
mp 57 12431 12472
intro 12473
= 4559 1
+ 12108 1
+ 12114 5
= 12477 1
= 12477 13
refl 12476
law 12480
subst 12479 12108 0 12119 12481
subst 12478 2 1 12088 12482
mulS 1 0
law 12484
subst 12475 12476 1 12483 12485
gen 12486
mp 54 12474 12487
intro 12488
* 0 193
= 12490 0
imp 49 12491
all 12492
* 0 0
= 12494 0
ind 49
mul0 0
law 12497
mp 12495 12496 12498
* 0 6
= 12500 1
+ 48 0
+ 12325 0
= 12503 1
add0 48
law 12505
subst 12504 48 0 1177 12506
mulS 0 1
law 12508
subst 12501 12502 0 12507 12509
intro 12510
gen 12511
mp 12493 12499 12512
mp 50 12489 12513
intro 12514
= 113 25
imp 12516 9368
= 128 8
= 127 5
imp 12518 12519
all 12520
spec 40 17 1177
spec 12521 5 12522
spec 12517 1 12523
= 135 1
= 11364 1
spec 14 5 7206
subst 12526 13 8 12527 1177
subst 12525 42 8 12528 11400
mp 36 12524 12529
intro 12530
gen 12531
gen 12532
gen 12533
mp 47 12515 12534
intro 12535
+ 17 193
= 12537 11302
imp 12538 37
imp 38 12539
all 12540
= 7180 7210
imp 12542 104
ind 38
subst 12068 7210 1 7214 1177
subst 2028 7180 1 12545 11321
intro 12546
mp 12543 12544 12547
= 11359 9
inj 25 8
law 12550
+ 112 6
= 12552 1
subst 12553 11302 9 12307 1177
= 1 12552
addS 17 1
law 12556
refl 12537
law 12558
subst 12555 12537 11359 12557 12559
subst 11362 12537 9 12554 12560
mp 12549 12551 12561
mp 36 1177 12562
intro 12563
intro 12564
gen 12565
mp 12541 12548 12566
gen 12567
gen 12568
mp 41 12536 12569
intro 12570
+ 112 18
= 12572 1
+ 12183 5
= 12574 1
+ 4517 1
+ 17 112
+ 12577 1
= 12578 5272
spec 4464 17 4465
spec 12579 1 12580
= 12574 13
spec 1255 5 1256
refl 19
law 12584
subst 12582 18 4517 12583 12585
subst 12575 12576 31 12581 12586
= 1 12574
+ 12183 1
= 12589 5271
spec 5296 5 5297
spec 12590 1 12591
subst 12588 19 20 12592 12585
subst 12573 19 31 12587 12593
gen 12594
gen 12595
gen 12596
mp 35 12571 12597
intro 12598
+ 17 13
+ 135 17
= 1 12601
spec 5296 1 5297
spec 4463 5 12603
refl 26
law 12605
subst 12602 26 12600 12604 12606
= 12572 113
refl 20
law 12609
subst 12608 8 13 4777 12610
subst 12573 12600 26 12607 12611
subst 12575 20 26 12612 12592
gen 12613
gen 12614
gen 12615
mp 30 12599 12616
intro 12617
+ 18 193
+ 17 11302
= 12619 12620
imp 21 12621
all 12622
+ 8 0
+ 5 7210
= 12624 12625
ind 21
+ 18 0
= 12628 1
= 18 25
= 1 7180
refl 7210
law 12632
subst 12631 7210 1 7214 12633
refl 8
law 12635
subst 12630 1 7210 12634 12636
add0 8
law 12638
subst 12629 8 12625 12637 12639
mp 12626 12627 12640
+ 12183 6
= 12642 1
s 19
s 12574
= 12645 1
s 20
s 12572
= 12648 1
+ 17 9
+ 112 12258
= 12651 113
= 1 11316
subst 12653 11302 9 12307 11332
refl 12650
law 12655
subst 12652 9 11302 12654 12656
= 1 12651
addS 17 8
law 12659
subst 12658 12650 12647 12660 12656
subst 12649 12650 12620 12657 12661
= 12645 193
refl 12644
law 12664
subst 12663 19 20 1177 12665
subst 12646 12647 12620 12662 12666
addS 18 1
law 12668
subst 12643 12644 12620 12667 12669
intro 12670
gen 12671
mp 12623 12641 12672
gen 12673
gen 12674
mp 24 12618 12675
intro 12676
= 11302 7152
imp 14 12678
all 12679
= 7210 2
ind 14
+ 0 5
= 1 12683
refl 2
law 12685
subst 12684 2 1 12088 12686
subst 12066 1 2 12687 7214
mp 12681 12682 12688
= 12258 1
s 13
= 1 7155
spec 11 1 1177
spec 10 5 12693
subst 12692 7152 12691 12694 7226
= 12258 193
refl 9
law 12697
subst 12696 8 13 1177 12698
subst 12690 12691 7152 12695 12699
subst 11317 9 7152 12700 12307
intro 12701
gen 12702
mp 12680 12689 12703
gen 12704
mp 16 12677 12705
intro 12706
+ 6 193
s 11302
= 12708 12709
imp 10 12710
all 12711
+ 193 0
= 12713 7211
ind 10
+ 6 0
= 12716 1
subst 11255 1 7210 12634 11278
add0 193
law 12719
subst 12717 193 7211 12718 12720
mp 12714 12715 12721
+ 168 6
= 12723 1
s 7
s 7158
= 12726 1
s 9
s 12258
= 12729 193
refl 12728
law 12731
subst 12730 9 11302 12654 12732
= 12726 193
refl 12725
law 12735
subst 12734 7 9 1177 12736
subst 12727 12728 12709 12733 12737
addS 6 1
law 12739
subst 12724 12725 12709 12738 12740
intro 12741
gen 12742
mp 12712 12722 12743
gen 12744
mp 12 12707 12745
intro 12746
+ 0 193
= 12748 193
imp 3 12749
all 12750
+ 0 0
= 12752 0
ind 3
add0 0
law 12755
mp 12753 12754 12756
+ 0 6
= 12758 1
s 2
s 12683
= 12761 193
refl 12760
law 12763
subst 12762 2 1 1177 12764
addS 0 1
law 12766
subst 12759 12760 193 12765 12767
intro 12768
gen 12769
mp 12751 12757 12770
mp 4 12747 12771"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 * n2) = n3))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → ((n0 * n2) = n3))))))))) :=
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
